module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Utkarsh, Daniel M. Abrams,
   "Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence",
   arXiv:2511.14931 (v1), https://arxiv.org/abs/2511.14931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14931.GaussianAIC
public import Papers.arxiv_2511_14931.SignalVariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum

/-!
# Sampling-Rate Crossovers and Errata Analysis for Exponential Decay

Discrete sampling-rate analysis of Akaike Information Criterion (AIC) model selection for the
first-order relaxation model $\dot{x} = -\lambda x$ ($x(t) = x_0 e^{-\lambda t}$) sampled at $M$
equally spaced times $t_j = j / f$ ($j = 0, \dots, M - 1$), formalized under standard Lean axioms
for `arXiv:2511.14931v1`.

We establish:
1. Exact geometric-series formulas for the first two discrete sample moments and empirical variance
   of `sampledDecay`, together with continuum Riemann-sum convergence to `signalVarianceG Λ` as
   $M \to \infty$ at fixed dimensionless window $\Lambda = \lambda M / f \neq 0$.
2. Low-frequency / long-window asymptotics: convergence of $\mathrm{Var}[e^{-j\lambda/f}]$ to
   $f / (2 M \lambda)$ and $\Delta\mathrm{RSS}$ to $x_0^2 f / (2\lambda)$ in the intermediate
   sparse regime $\lambda / f \to 0$, $\lambda M / f \to \infty$; contrast with the fixed-$M$
   ultra-sparse limit $f \to 0^+$ where $\mathrm{Var}[e^{-j\lambda/f}] \to (M - 1) / M^2 > 0$
   for $M \ge 2$; and exact sign/root characterizations of the lower crossover
   `decayLowerCrossoverFreq`.
3. High-frequency / short-window asymptotics: exact discrete linear-trend variance
   $(M^2 - 1)\delta^2 / 12$, convergence of $\mathrm{Var}[e^{-j\lambda/f}] / (\lambda / f)^2$ to
   $(M^2 - 1) / 12$ as $f \to \infty$, unapproximated pure-noise selection as $f \to \infty$, exact
   sign/root characterizations of the upper crossover `decayUpperCrossoverFreq` and critical sample
   size `decayCriticalSampleSize`, and the intermediate selection band.
4. Compiling witnesses for the statement discrepancies in printed Eq. (3) and Eq. (4) whenever
   $x_0 \neq 1$.

## Main declarations

- `Papers.arxiv_2511_14931.sampleMean_sampledDecay_one`,
  `Papers.arxiv_2511_14931.sampleMean_sq_sampledDecay_one`,
  `Papers.arxiv_2511_14931.empiricalVariance_sampledDecay_one_eq`: exact discrete moments and
  empirical variance of uniformly sampled unit-amplitude exponential decay.
- `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_signalVarianceG`: continuum
  limit of discrete empirical variance to `signalVarianceG Λ`.
- `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_intermediate_sparse`,
  `Papers.arxiv_2511_14931.tendsto_deltaRSS_sampledDecay_intermediate_sparse`,
  `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_ultra_sparse`: sparse-sampling
  asymptotic versus fixed-$M$ ultra-sparse limit.
- `Papers.arxiv_2511_14931.decayLowFreqDeltaAIC`,
  `Papers.arxiv_2511_14931.decayLowerCrossoverFreq`: low-frequency approximate
  $\Delta\mathrm{AIC}$ and lower crossover frequency with root/sign characterizations and benchmark
  evaluation.
- `Papers.arxiv_2511_14931.empiricalVariance_linear_trend`,
  `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledDecay_high_freq`,
  `Papers.arxiv_2511_14931.tendsto_highFreq_deltaAIC_exact`,
  `Papers.arxiv_2511_14931.eventually_highFreq_pureNoise_selected`: discrete linear-trend
  variance, high-frequency scaling limit, and exact asymptotic pure-noise selection.
- `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC`,
  `Papers.arxiv_2511_14931.decayUpperCrossoverFreq`,
  `Papers.arxiv_2511_14931.decayCriticalSampleSize`: repaired high-frequency approximate
  $\Delta\mathrm{AIC}$, upper crossover frequency, critical sample size, and intermediate band.
- `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_upperCrossover_ne_zero`,
  `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_criticalSampleSize_ne_zero`,
  `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_upperCrossover_witness`,
  `Papers.arxiv_2511_14931.decayHighFreqDeltaAIC_printed_criticalSampleSize_witness`: parametric
  families and concrete parameter witnesses for the Eq. (3) and Eq. (4) discrepancies.

## Source correspondence

From `Utkarsh.tex` (`arXiv:2511.14931v1`):

- Section II `\label{sec:sampling}`, `\label{eq:decay}` (lines 72--116):
  - Eq. `\label{eq:decaycrosslow}` (lines 85--89, Fig. 1 caption line 102):
    `decayLowerCrossoverFreq`, `decayLowerCrossoverFreq_fig1_benchmark`.
  - Eq. `\label{eq:decaycrosshigh}` (lines 91--95) and intermediate band (lines 97, 102):
    `decayUpperCrossoverFreq`, `decayLowerCrossoverFreq_lt_decayUpperCrossoverFreq_iff`,
    `decay_selected_in_intermediate_freq_band`,
    `decayLowerCrossoverFreq_fig1_lt_decayUpperCrossoverFreq`.
  - Line 110 and Eq. `\label{eq:mcrossoverdecay}` (lines 109--115): `decayCriticalSampleSize`.
- Appendix A.1 `\label{app:freqcrossover}` (lines 221--295):
  - Low-frequency regime (lines 258--275):
    `tendsto_empiricalVariance_sampledDecay_intermediate_sparse`,
    `tendsto_deltaRSS_sampledDecay_intermediate_sparse`,
    `decayLowFreqDeltaAIC`.
  - High-frequency regime (lines 279--295): `empiricalVariance_linear_trend`,
    `tendsto_empiricalVariance_sampledDecay_high_freq`, `decayHighFreqDeltaAIC`,
    `decayUpperCrossoverFreq`.

## Formalization Notes

Three statement discrepancies in `Utkarsh.tex`
(`arXiv:2511.14931v1`) are made precise here:

1. **Eq. (3) (`\label{eq:decaycrosshigh}`, line 93)**: prints $x_0^2$ in the numerator of
   $f_c^{(2)}$, whereas Appendix A.1.2 (line 292) and solving
   $4 - x_0^2 M^3 \lambda^2 / (12 f^2 \sigma^2) = 0$ yield $|x_0|$ (equal to $x_0$ for $x_0 > 0$).
   At the Fig. 1 parameter choice $x_0 = 1$, $x_0^2 = x_0 = 1$ masks the difference, whereas for
   every $x_0 > 0$ with $x_0 \neq 1$, evaluating `decayHighFreqDeltaAIC` at the printed Eq. (3)
   formula yields $4(1 - x_0^{-2}) \neq 0$ (`decayHighFreqDeltaAIC_printed_upperCrossover_witness`).
2. **Eq. (4) (`\label{eq:mcrossoverdecay}`, line 112)**: line 110 states
   $f = M^{3/2} \lambda x_0 / (4\sqrt{3}\sigma)$, while Eq. (4) prints $x_0^2$ in the denominator
   of $M_c$ instead of $|x_0|$ (so the printed expression gives $f / x_0 \neq f$ when inserted into
   line 110 and evaluates `decayHighFreqDeltaAIC` to $4(1 - x_0^{-2}) \neq 0$ for all $x_0 > 0$,
   $x_0 \neq 1$; see `decayHighFreqDeltaAIC_printed_criticalSampleSize_witness`).
3. **Low-frequency regime (lines 85 and 258--263)**: Section II (line 85) and Appendix A.1.1
   (line 258) state $\mathrm{Var}[e^{-j\lambda/f}] \approx f / (2 M \lambda)$ for $f \ll \lambda$.
   For fixed $M \ge 2$ on sample indices $j = 0, \dots, M - 1$, the $j = 0$ sample stays equal to
   $1$ as $f \to 0^+$, so $\mathrm{Var}[e^{-j\lambda/f}] \to (M - 1)/M^2 > 0$ while
   $f / (2 M \lambda) \to 0$ (`tendsto_empiricalVariance_sampledDecay_ultra_sparse`). The
   approximation $\mathrm{Var}[e^{-j\lambda/f}] \sim f / (2 M \lambda)$ holds instead in the
   intermediate sparse regime $\lambda \ll f \ll M\lambda$, i.e., $\lambda / f \to 0$ and
   $M \lambda / f \to \infty$ (`tendsto_empiricalVariance_sampledDecay_intermediate_sparse`).
-/

public section

namespace Papers.arxiv_2511_14931

/-! ### Helper Limits and Continuity -/

private lemma tendsto_one_sub_exp_neg_div_zero :
    Filter.Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.exp (0 + t) - Real.exp 0))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hderiv : HasDerivAt Real.exp 1 0 := by
      simpa using Real.hasDerivAt_exp (0 : ℝ)
    exact (hasDerivAt_iff_tendsto_slope_zero).mp hderiv
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Filter.Tendsto (fun x : ℝ ↦ -x) (nhds (0 : ℝ)) (nhds (-0)) :=
        continuous_neg.tendsto (0 : ℝ)
      rw [neg_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_compl_singleton_iff] at hx ⊢
      exact neg_ne_zero.mpr hx
  have hcomp := hslope.comp hneg
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [Function.comp_apply, zero_add, Real.exp_zero, smul_eq_mul]
  ring

private lemma continuous_empiricalVariance (M : ℕ) :
    Continuous (fun y : Fin M → ℝ ↦ empiricalVariance y) := by
  have hrew : (fun y : Fin M → ℝ ↦ empiricalVariance y) =
      fun y : Fin M → ℝ ↦
        (∑ j : Fin M, (y j - (∑ k : Fin M, y k) / (Fintype.card (Fin M) : ℝ)) ^ 2) /
          (Fintype.card (Fin M) : ℝ) := by
    ext y
    rw [empiricalVariance_def, Statistics.totalSumSquares_def, Statistics.sampleMean_def]
  rw [hrew]
  continuity

/-! ### 1. Exact Discrete Moments and Continuum Convergence of `sampledDecay` -/

section DiscreteMoments

private lemma sq_sampledDecay_one (M : ℕ) (lam f : ℝ) (j : Fin M) :
    (sampledDecay M 1 lam f j) ^ 2 = sampledDecay M 1 (2 * lam) f j := by
  rw [sampledDecay_apply, sampledDecay_apply, one_mul, one_mul, sq, ← Real.exp_add]
  congr 1
  ring

/-- Exact closed form for the sample mean of unit-amplitude uniformly sampled exponential decay
$e^{-\lambda j / f}$ over $j = 0, \dots, M - 1$ ($M > 0$, $f \neq 0$, $\lambda \neq 0$). -/
theorem sampleMean_sampledDecay_one {M : ℕ} (hM : 0 < M) {lam f : ℝ}
    (hf : f ≠ 0) (hlam : lam ≠ 0) :
    Statistics.sampleMean (sampledDecay M 1 lam f) =
      (1 - Real.exp (-(M : ℝ) * (lam / f))) /
        ((M : ℝ) * (1 - Real.exp (-(lam / f)))) := by
  let r : ℝ := Real.exp (-(lam / f))
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg_ne : -(lam / f) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hlam hf)
  have hr_ne : r ≠ 1 := fun hr ↦ harg_ne (by simpa [r] using congrArg Real.log hr)
  have hr_sub_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  have hterm : ∀ j : Fin M, sampledDecay M 1 lam f j = r ^ (j : ℕ) := by
    intro j
    rw [sampledDecay_apply, one_mul]
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : ∑ j : Fin M, sampledDecay M 1 lam f j = (r ^ M - 1) / (r - 1) := by
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ r ^ j), geom_sum_eq hr_ne M]
  have hrM : r ^ M = Real.exp (-(M : ℝ) * (lam / f)) := by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [Statistics.sampleMean_def, Fintype.card_fin, hsum, hrM]
  have hneg : (Real.exp (-(M : ℝ) * (lam / f)) - 1) / (r - 1) =
      (1 - Real.exp (-(M : ℝ) * (lam / f))) / (1 - r) := by
    field_simp [hr_sub_ne]
    ring
  have hr1 : 1 - Real.exp (-(lam / f)) ≠ 0 := hr_sub_ne
  rw [hneg]
  dsimp only [r]
  field_simp [hM_ne, hr1]

/-- Exact closed form for the second sample moment of unit-amplitude uniformly sampled exponential
decay $(e^{-\lambda j / f})^2$ over $j = 0, \dots, M - 1$ ($M > 0$, $f \neq 0$, $\lambda \neq 0$).
-/
theorem sampleMean_sq_sampledDecay_one {M : ℕ} (hM : 0 < M) {lam f : ℝ}
    (hf : f ≠ 0) (hlam : lam ≠ 0) :
    Statistics.sampleMean (fun j : Fin M ↦ (sampledDecay M 1 lam f j) ^ 2) =
      (1 - Real.exp (-2 * (M : ℝ) * (lam / f))) /
        ((M : ℝ) * (1 - Real.exp (-2 * (lam / f)))) := by
  have hfun : (fun j : Fin M ↦ (sampledDecay M 1 lam f j) ^ 2) = sampledDecay M 1 (2 * lam) f := by
    ext j
    exact sq_sampledDecay_one M lam f j
  rw [hfun, sampleMean_sampledDecay_one hM hf (mul_ne_zero two_ne_zero hlam)]
  have he1 : -(M : ℝ) * (2 * lam / f) = -2 * (M : ℝ) * (lam / f) := by ring
  have he2 : -(2 * lam / f) = -2 * (lam / f) := by ring
  rw [he1, he2]

/-- Exact closed form for the finite-sample empirical variance of unit-amplitude uniformly sampled
exponential decay $e^{-\lambda j / f}$ over $j = 0, \dots, M - 1$
($M > 0$, $f \neq 0$, $\lambda \neq 0$). -/
theorem empiricalVariance_sampledDecay_one_eq {M : ℕ} (hM : 0 < M) {lam f : ℝ}
    (hf : f ≠ 0) (hlam : lam ≠ 0) :
    empiricalVariance (sampledDecay M 1 lam f) =
      (1 - Real.exp (-2 * (M : ℝ) * (lam / f))) /
          ((M : ℝ) * (1 - Real.exp (-2 * (lam / f)))) -
        ((1 - Real.exp (-(M : ℝ) * (lam / f))) /
          ((M : ℝ) * (1 - Real.exp (-(lam / f))))) ^ 2 := by
  have hne : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [empiricalVariance_eq_sampleMean_sq_sub_sq_sampleMean,
    sampleMean_sq_sampledDecay_one hM hf hlam, sampleMean_sampledDecay_one hM hf hlam]

/-- Exact closed form for the finite-sample empirical variance of amplitude-$x_0$ uniformly sampled
exponential decay $x_0 e^{-\lambda j / f}$ over $j = 0, \dots, M - 1$. -/
theorem empiricalVariance_sampledDecay_eq {M : ℕ} (hM : 0 < M) (x₀ : ℝ) {lam f : ℝ}
    (hf : f ≠ 0) (hlam : lam ≠ 0) :
    empiricalVariance (sampledDecay M x₀ lam f) =
      x₀ ^ 2 *
        ((1 - Real.exp (-2 * (M : ℝ) * (lam / f))) /
            ((M : ℝ) * (1 - Real.exp (-2 * (lam / f)))) -
          ((1 - Real.exp (-(M : ℝ) * (lam / f))) /
            ((M : ℝ) * (1 - Real.exp (-(lam / f))))) ^ 2) := by
  rw [empiricalVariance_sampledDecay, empiricalVariance_sampledDecay_one_eq hM hf hlam]

/-- Continuum Riemann-sum convergence: holding the dimensionless observation window
$\Lambda = \lambda M / f \neq 0$ fixed, the discrete empirical variance of $M$ uniform samples of
$e^{-\lambda t}$ converges to `signalVarianceG Λ` as $M \to \infty$. -/
theorem tendsto_empiricalVariance_sampledDecay_signalVarianceG {lam Λ : ℝ}
    (hlam : lam ≠ 0) (hΛ : Λ ≠ 0) :
    Filter.Tendsto
      (fun M : ℕ ↦ empiricalVariance (sampledDecay M 1 lam (lam * (M : ℝ) / Λ)))
      Filter.atTop (nhds (signalVarianceG Λ)) := by
  have hdiv : ∀ c : ℝ, c ≠ 0 →
      Filter.Tendsto (fun M : ℕ ↦ c / (M : ℝ)) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    intro c hc
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun M : ℕ ↦ c * ((M : ℝ))⁻¹) Filter.atTop (nhds (c * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h0
      exact h0.congr fun M ↦ by rw [div_eq_mul_inv]
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
      rw [Set.mem_compl_singleton_iff]
      exact div_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))
  have hratio1 :
      Filter.Tendsto (fun M : ℕ ↦ (1 - Real.exp (-(Λ / (M : ℝ)))) / (Λ / (M : ℝ)))
        Filter.atTop (nhds 1) :=
    tendsto_one_sub_exp_neg_div_zero.comp (hdiv Λ hΛ)
  have hratio2 :
      Filter.Tendsto (fun M : ℕ ↦ (1 - Real.exp (-(2 * Λ / (M : ℝ)))) / (2 * Λ / (M : ℝ)))
        Filter.atTop (nhds 1) :=
    tendsto_one_sub_exp_neg_div_zero.comp (hdiv (2 * Λ) (mul_ne_zero two_ne_zero hΛ))
  let rhs : ℕ → ℝ := fun M ↦
    (1 - Real.exp (-2 * Λ)) / (2 * Λ * ((1 - Real.exp (-(2 * Λ / (M : ℝ)))) / (2 * Λ / (M : ℝ)))) -
      ((1 - Real.exp (-Λ)) / (Λ * ((1 - Real.exp (-(Λ / (M : ℝ)))) / (Λ / (M : ℝ))))) ^ 2
  have hEq :
      rhs =ᶠ[Filter.atTop]
        fun M : ℕ ↦ empiricalVariance (sampledDecay M 1 lam (lam * (M : ℝ) / Λ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    have hM_pos : 0 < M := by omega
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hf_ne : lam * (M : ℝ) / Λ ≠ 0 := div_ne_zero (mul_ne_zero hlam hM_ne) hΛ
    rw [empiricalVariance_sampledDecay_one_eq hM_pos hf_ne hlam]
    have hlamf : lam / (lam * (M : ℝ) / Λ) = Λ / (M : ℝ) := by
      field_simp [hlam, hM_ne, hΛ]
    have hMlamf2 : -2 * (M : ℝ) * (lam / (lam * (M : ℝ) / Λ)) = -2 * Λ := by
      rw [hlamf]
      field_simp [hM_ne]
    have hMlamf1 : -(M : ℝ) * (lam / (lam * (M : ℝ) / Λ)) = -Λ := by
      rw [hlamf]
      field_simp [hM_ne]
    rw [hMlamf2, hMlamf1, hlamf, show -2 * (Λ / (M : ℝ)) = -(2 * Λ / (M : ℝ)) by ring]
    dsimp only [rhs]
    have h1 : 2 * Λ * ((1 - Real.exp (-(2 * Λ / (M : ℝ)))) / (2 * Λ / (M : ℝ))) =
        (M : ℝ) * (1 - Real.exp (-(2 * Λ / (M : ℝ)))) := by
      field_simp [hΛ, hM_ne]
    have h2 : Λ * ((1 - Real.exp (-(Λ / (M : ℝ)))) / (Λ / (M : ℝ))) =
        (M : ℝ) * (1 - Real.exp (-(Λ / (M : ℝ)))) := by
      field_simp [hΛ, hM_ne]
    rw [h1, h2]
  have hlim :
      Filter.Tendsto rhs Filter.atTop (nhds (signalVarianceG Λ)) := by
    rw [signalVarianceG_of_ne_zero hΛ]
    have hlim1 :
        Filter.Tendsto
          (fun M : ℕ ↦
            (1 - Real.exp (-Λ)) / (Λ * ((1 - Real.exp (-(Λ / (M : ℝ)))) / (Λ / (M : ℝ)))))
          Filter.atTop (nhds ((1 - Real.exp (-Λ)) / (Λ * 1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hratio1) (mul_ne_zero hΛ one_ne_zero)
    have hlim2 :
        Filter.Tendsto
          (fun M : ℕ ↦
            (1 - Real.exp (-2 * Λ)) /
              (2 * Λ * ((1 - Real.exp (-(2 * Λ / (M : ℝ)))) / (2 * Λ / (M : ℝ)))))
          Filter.atTop (nhds ((1 - Real.exp (-2 * Λ)) / (2 * Λ * 1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hratio2)
        (mul_ne_zero (mul_ne_zero two_ne_zero hΛ) one_ne_zero)
    have hlim_sub := hlim2.sub (hlim1.pow 2)
    simpa only [mul_one] using hlim_sub
  exact hlim.congr' hEq

end DiscreteMoments

/-! ### 2. Low-Frequency / Long-Window Regime -/

section LowFrequencyRegime

/-- Intermediate-sparse discrete asymptotic: when the step size $\lambda / f_n \to 0$ and the
dimensionless observation window $\Lambda_n = M_n \lambda / f_n \to \infty$ (i.e.
$\lambda \ll f_n \ll M_n \lambda$), $\mathrm{Var}[e^{-j\lambda/f_n}]$ is asymptotically
equivalent to $f_n / (2 M_n \lambda)$. -/
theorem tendsto_empiricalVariance_sampledDecay_intermediate_sparse
    {lam : ℝ} (hlam : 0 < lam) {M : ℕ → ℕ} (hM : ∀ n, 0 < M n)
    {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (hstep : Filter.Tendsto (fun n ↦ lam / f n) Filter.atTop (nhds 0))
    (hwin : Filter.Tendsto (fun n ↦ (M n : ℝ) * lam / f n) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ empiricalVariance (sampledDecay (M n) 1 lam (f n)) /
        (f n / (2 * (M n : ℝ) * lam)))
      Filter.atTop (nhds 1) := by
  let δ : ℕ → ℝ := fun n ↦ lam / f n
  let Λ : ℕ → ℝ := fun n ↦ (M n : ℝ) * lam / f n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hlam (hf n)
  have hδ_within : Filter.Tendsto δ Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstep
      (Filter.Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr (hδ_pos n).ne')
  have h2δ_within : Filter.Tendsto (fun n ↦ 2 * δ n) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hstep
    · exact Filter.Eventually.of_forall fun n ↦
        Set.mem_compl_singleton_iff.mpr (mul_pos two_pos (hδ_pos n)).ne'
  have hq1 : Filter.Tendsto (fun n ↦ (1 - Real.exp (-δ n)) / δ n) Filter.atTop (nhds 1) :=
    tendsto_one_sub_exp_neg_div_zero.comp hδ_within
  have hq2 : Filter.Tendsto (fun n ↦ (1 - Real.exp (-(2 * δ n))) / (2 * δ n))
      Filter.atTop (nhds 1) :=
    tendsto_one_sub_exp_neg_div_zero.comp h2δ_within
  have hexp1 : Filter.Tendsto (fun n ↦ Real.exp (-Λ n)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hwin)
  have hexp2 : Filter.Tendsto (fun n ↦ Real.exp (-2 * Λ n)) Filter.atTop (nhds 0) := by
    have h2Λ : Filter.Tendsto (fun n ↦ -2 * Λ n) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (hwin.const_mul_atTop zero_lt_two)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp h2Λ
  have hinvΛ : Filter.Tendsto (fun n ↦ 2 / Λ n) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n ↦ (2 : ℝ) * (Λ n)⁻¹) Filter.atTop (nhds (2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hwin)
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by rw [div_eq_mul_inv]
  let rhs : ℕ → ℝ := fun n ↦
    (1 - Real.exp (-2 * Λ n)) / ((1 - Real.exp (-(2 * δ n))) / (2 * δ n)) -
      (2 / Λ n) * ((1 - Real.exp (-Λ n)) / ((1 - Real.exp (-δ n)) / δ n)) ^ 2
  have hEq :
      rhs =ᶠ[Filter.atTop]
        fun n ↦ empiricalVariance (sampledDecay (M n) 1 lam (f n)) /
          (f n / (2 * (M n : ℝ) * lam)) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    have hM_ne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM n).ne'
    have hf_ne : f n ≠ 0 := (hf n).ne'
    have hδ_ne : δ n ≠ 0 := (hδ_pos n).ne'
    have hq1_ne : 1 - Real.exp (-δ n) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hδ_pos n))))
    have hq2_ne : 1 - Real.exp (-(2 * δ n)) ≠ 0 :=
      sub_ne_zero.mpr
        (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos two_pos (hδ_pos n)))))
    rw [empiricalVariance_sampledDecay_one_eq (hM n) hf_ne hlam.ne']
    have hMlam : (M n : ℝ) * (lam / f n) = Λ n := by
      dsimp only [Λ]
      ring
    have h2Mlam : -2 * (M n : ℝ) * (lam / f n) = -2 * Λ n := by
      dsimp only [Λ]
      ring
    have h2lam : -2 * (lam / f n) = -(2 * δ n) := by
      dsimp only [δ]
      ring
    have h1lam : -(M n : ℝ) * (lam / f n) = -Λ n := by
      rw [← hMlam]
      ring
    have h1lam' : -(lam / f n) = -δ n := rfl
    rw [h2Mlam, h2lam, h1lam, h1lam']
    dsimp only [rhs]
    have hΛδ : Λ n = (M n : ℝ) * δ n := by
      dsimp only [Λ, δ]
      ring
    have hf_eq : f n / (2 * (M n : ℝ) * lam) = 1 / (2 * Λ n) := by
      dsimp only [Λ]
      field_simp [hM_ne, hlam.ne', hf_ne]
    rw [hf_eq, hΛδ]
    field_simp [hM_ne, hδ_ne, hq1_ne, hq2_ne]
  have hnum2 : Filter.Tendsto (fun n ↦ 1 - Real.exp (-2 * Λ n)) Filter.atTop (nhds 1) := by
    simpa only [Pi.sub_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp2
  have hlim1 :
      Filter.Tendsto
        (fun n ↦ (1 - Real.exp (-2 * Λ n)) / ((1 - Real.exp (-(2 * δ n))) / (2 * δ n)))
        Filter.atTop (nhds 1) := by
    have hdiv := hnum2.div hq2 one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hnum1 : Filter.Tendsto (fun n ↦ 1 - Real.exp (-Λ n)) Filter.atTop (nhds 1) := by
    simpa only [Pi.sub_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp1
  have hlim2 :
      Filter.Tendsto
        (fun n ↦ (2 / Λ n) * ((1 - Real.exp (-Λ n)) / ((1 - Real.exp (-δ n)) / δ n)) ^ 2)
        Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto
        (fun n ↦ ((1 - Real.exp (-Λ n)) / ((1 - Real.exp (-δ n)) / δ n)) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa only [Pi.pow_apply, Pi.div_apply, div_one, one_pow] using
        (hnum1.div hq1 one_ne_zero).pow 2
    simpa only [Pi.mul_apply, mul_one] using hinvΛ.mul hq
  have hlim : Filter.Tendsto rhs Filter.atTop (nhds 1) := by
    simpa only [Pi.sub_apply, sub_zero] using hlim1.sub hlim2
  exact hlim.congr' hEq

/-- In the same intermediate sparse regime $\lambda / f_n \to 0$, $M_n \lambda / f_n \to \infty$,
for any nonzero amplitude $x_0 \neq 0$,
$\Delta\mathrm{RSS} = M_n x_0^2 \mathrm{Var}[e^{-j\lambda/f_n}]$ is asymptotically equivalent to
$x_0^2 f_n / (2\lambda)$. -/
theorem tendsto_deltaRSS_sampledDecay_intermediate_sparse
    {x₀ lam : ℝ} (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) {M : ℕ → ℕ} (hM : ∀ n, 0 < M n)
    {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (hstep : Filter.Tendsto (fun n ↦ lam / f n) Filter.atTop (nhds 0))
    (hwin : Filter.Tendsto (fun n ↦ (M n : ℝ) * lam / f n) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ ((M n : ℝ) * x₀ ^ 2 * empiricalVariance (sampledDecay (M n) 1 lam (f n))) /
        (x₀ ^ 2 * f n / (2 * lam)))
      Filter.atTop (nhds 1) := by
  refine (tendsto_empiricalVariance_sampledDecay_intermediate_sparse hlam hM hf hstep hwin).congr'
    ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hM_ne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM n).ne'
  have hf_ne : f n ≠ 0 := (hf n).ne'
  field_simp [hx₀, hlam.ne', hM_ne, hf_ne]

/-- Ultra-sparse discrete limit at fixed $M \ge 2$: as $f \to 0^+$ with $\lambda > 0$, the discrete
empirical variance over $j = 0, \dots, M - 1$ tends to the strictly positive constant
$(M - 1) / M^2$ (because the $j = 0$ sample stays $1$ while all $j \ge 1$ samples decay to $0$). -/
theorem tendsto_empiricalVariance_sampledDecay_ultra_sparse
    {M : ℕ} (hM : 2 ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun f : ℝ ↦ empiricalVariance (sampledDecay M 1 lam f))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((M : ℝ) - 1) / (M : ℝ) ^ 2)) := by
  have hM_pos : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hdiv_atTop : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun f : ℝ ↦ c / f) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    intro c hc
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr fun f ↦ by rw [div_eq_mul_inv]
  have hexp_zero : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun f : ℝ ↦ Real.exp (-c * (lam / f)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro c hc
    have hlin : Filter.Tendsto (fun f : ℝ ↦ -(c * lam) / f)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      have hpos : 0 < c * lam := mul_pos hc hlam
      exact (Filter.tendsto_neg_atTop_atBot.comp (hdiv_atTop (c * lam) hpos)).congr
        fun f ↦ by dsimp only [Function.comp_apply]; ring
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun f ↦ by
      dsimp only [Function.comp_apply]
      congr 1
      ring
  have h1 : Filter.Tendsto (fun f : ℝ ↦ Real.exp (-(lam / f)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hexp_zero 1 zero_lt_one
  have h2 : Filter.Tendsto (fun f : ℝ ↦ Real.exp (-2 * (lam / f)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hexp_zero 2 zero_lt_two
  have hM1 : Filter.Tendsto (fun f : ℝ ↦ Real.exp (-(M : ℝ) * (lam / f)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [neg_mul] using hexp_zero (M : ℝ) (Nat.cast_pos.mpr hM_pos)
  have hM2 : Filter.Tendsto (fun f : ℝ ↦ Real.exp (-2 * (M : ℝ) * (lam / f)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_assoc] using hexp_zero (2 * (M : ℝ)) (mul_pos zero_lt_two (Nat.cast_pos.mpr hM_pos))
  let rhs : ℝ → ℝ := fun f ↦
    (1 - Real.exp (-2 * (M : ℝ) * (lam / f))) / ((M : ℝ) * (1 - Real.exp (-2 * (lam / f)))) -
      ((1 - Real.exp (-(M : ℝ) * (lam / f))) / ((M : ℝ) * (1 - Real.exp (-(lam / f))))) ^ 2
  have hEq :
      rhs =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun f : ℝ ↦ empiricalVariance (sampledDecay M 1 lam f) := by
    filter_upwards [self_mem_nhdsWithin] with f hf
    rw [Set.mem_Ioi] at hf
    exact (empiricalVariance_sampledDecay_one_eq hM_pos hf.ne' hlam.ne').symm
  have hlim1 :
      Filter.Tendsto
        (fun f : ℝ ↦ (1 - Real.exp (-(M : ℝ) * (lam / f))) /
          ((M : ℝ) * (1 - Real.exp (-(lam / f)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (M : ℝ))) := by
    have hnum : Filter.Tendsto (fun f : ℝ ↦ 1 - Real.exp (-(M : ℝ) * (lam / f)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [Pi.sub_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hM1
    have hden : Filter.Tendsto (fun f : ℝ ↦ (M : ℝ) * (1 - Real.exp (-(lam / f))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M : ℝ)) := by
      simpa only [Pi.mul_apply, Pi.sub_apply, sub_zero, mul_one] using
        (tendsto_const_nhds (x := (M : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    exact (hnum.div hden hM_ne).congr fun _ ↦ rfl
  have hlim2 :
      Filter.Tendsto
        (fun f : ℝ ↦ (1 - Real.exp (-2 * (M : ℝ) * (lam / f))) /
          ((M : ℝ) * (1 - Real.exp (-2 * (lam / f)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (M : ℝ))) := by
    have hnum : Filter.Tendsto (fun f : ℝ ↦ 1 - Real.exp (-2 * (M : ℝ) * (lam / f)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [Pi.sub_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hM2
    have hden : Filter.Tendsto (fun f : ℝ ↦ (M : ℝ) * (1 - Real.exp (-2 * (lam / f))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M : ℝ)) := by
      simpa only [Pi.mul_apply, Pi.sub_apply, sub_zero, mul_one] using
        (tendsto_const_nhds (x := (M : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
    exact (hnum.div hden hM_ne).congr fun _ ↦ rfl
  have hlim_eq : 1 / (M : ℝ) - (1 / (M : ℝ)) ^ 2 = ((M : ℝ) - 1) / (M : ℝ) ^ 2 := by
    field_simp [hM_ne]
  have hlim : Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((M : ℝ) - 1) / (M : ℝ) ^ 2)) := by
    rw [← hlim_eq]
    exact (hlim2.sub (hlim1.pow 2)).congr fun _ ↦ rfl
  exact hlim.congr' hEq

/-- For $M \ge 2$, the fixed-$M$ ultra-sparse limit $(M - 1) / M^2$ is strictly positive. -/
lemma ultra_sparse_limit_pos {M : ℕ} (hM : 2 ≤ M) :
    0 < ((M : ℝ) - 1) / (M : ℝ) ^ 2 := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hnum : 0 < (M : ℝ) - 1 := by linarith
  positivity

/-- In contrast, the low-frequency approximation $f / (2 M \lambda)$ tends to $0$ as $f \to 0^+$. -/
lemma tendsto_ultra_sparse_approx_zero (M : ℕ) (lam : ℝ) :
    Filter.Tendsto (fun f : ℝ ↦ f / (2 * (M : ℝ) * lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  simpa using (continuous_id'.div_const (2 * (M : ℝ) * lam)).tendsto (0 : ℝ)

/-- Consequently, at fixed $M \ge 2$ and $\lambda > 0$, the ratio of the true discrete variance
$\mathrm{Var}[e^{-j\lambda/f}]$ to $f / (2 M \lambda)$ diverges to $+\infty$ as $f \to 0^+$, rather
than converging to $1$. -/
theorem tendsto_empiricalVariance_sampledDecay_div_ultra_sparse
    {M : ℕ} (hM : 2 ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto
      (fun f : ℝ ↦ empiricalVariance (sampledDecay M 1 lam f) /
        (f / (2 * (M : ℝ) * lam)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hpos_lim : 0 < ((M : ℝ) - 1) / (M : ℝ) ^ 2 := ultra_sparse_limit_pos hM
  have hc : 0 < 2 * (M : ℝ) * lam := by positivity
  have hden_gt : Filter.Tendsto (fun f : ℝ ↦ f / (2 * (M : ℝ) * lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_ultra_sparse_approx_zero M lam
    · filter_upwards [self_mem_nhdsWithin] with f hf
      rw [Set.mem_Ioi] at hf ⊢
      exact div_pos hf hc
  have hinv : Filter.Tendsto (fun f : ℝ ↦ (f / (2 * (M : ℝ) * lam))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  have hmul := (tendsto_empiricalVariance_sampledDecay_ultra_sparse hM hlam).pos_mul_atTop
    hpos_lim hinv
  exact hmul.congr fun f ↦ (div_eq_mul_inv _ _).symm

/-- Low-frequency approximate AIC difference $\Delta\mathrm{AIC}_{\mathrm{low}} =
4 - x_0^2 f / (2 \lambda \sigma^2)$. -/
noncomputable def decayLowFreqDeltaAIC (x₀ lam σ f : ℝ) : ℝ :=
  4 - (x₀ ^ 2 * f / (2 * lam)) / σ ^ 2

/-- Unfolding identity for `decayLowFreqDeltaAIC`. -/
lemma decayLowFreqDeltaAIC_def (x₀ lam σ f : ℝ) :
    decayLowFreqDeltaAIC x₀ lam σ f = 4 - (x₀ ^ 2 * f / (2 * lam)) / σ ^ 2 := by
  rfl

/-- Lower crossover sampling frequency $f_c^{(1)} = 8 \lambda \sigma^2 / x_0^2$ separating the
low-frequency pure-noise regime ($f < f_c^{(1)}$) from the decay-selected regime. -/
noncomputable def decayLowerCrossoverFreq (x₀ lam σ : ℝ) : ℝ :=
  8 * lam * σ ^ 2 / x₀ ^ 2

/-- Unfolding identity for `decayLowerCrossoverFreq`. -/
lemma decayLowerCrossoverFreq_def (x₀ lam σ : ℝ) :
    decayLowerCrossoverFreq x₀ lam σ = 8 * lam * σ ^ 2 / x₀ ^ 2 := by
  rfl

/-- Strict positivity of `decayLowerCrossoverFreq` for $x_0 \neq 0$, $\lambda > 0$, $\sigma > 0$. -/
lemma decayLowerCrossoverFreq_pos {x₀ lam σ : ℝ} (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) :
    0 < decayLowerCrossoverFreq x₀ lam σ := by
  rw [decayLowerCrossoverFreq_def]
  have hx₂ : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  positivity

private lemma decayLowFreqDeltaAIC_eq_factor {x₀ lam σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (f : ℝ) :
    decayLowFreqDeltaAIC x₀ lam σ f =
      (x₀ ^ 2 / (2 * lam * σ ^ 2)) * (decayLowerCrossoverFreq x₀ lam σ - f) := by
  rw [decayLowFreqDeltaAIC_def, decayLowerCrossoverFreq_def]
  field_simp [hx₀, hlam.ne', hσ.ne']
  ring

/-- Exact root characterization: `decayLowFreqDeltaAIC x₀ lam σ f = 0` holds if and only if
`f = decayLowerCrossoverFreq x₀ lam σ`. -/
theorem decayLowFreqDeltaAIC_eq_zero_iff {x₀ lam σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (f : ℝ) :
    decayLowFreqDeltaAIC x₀ lam σ f = 0 ↔ f = decayLowerCrossoverFreq x₀ lam σ := by
  rw [decayLowFreqDeltaAIC_eq_factor hx₀ hlam hσ]
  have hc : x₀ ^ 2 / (2 * lam * σ ^ 2) ≠ 0 := by
    have hx₂ : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    positivity
  rw [mul_eq_zero, or_iff_right hc, sub_eq_zero, eq_comm]

/-- Exact decay-selection sign characterization: `decayLowFreqDeltaAIC x₀ lam σ f < 0` holds if
and only if `decayLowerCrossoverFreq x₀ lam σ < f`. -/
theorem decayLowFreqDeltaAIC_lt_zero_iff {x₀ lam σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (f : ℝ) :
    decayLowFreqDeltaAIC x₀ lam σ f < 0 ↔ decayLowerCrossoverFreq x₀ lam σ < f := by
  rw [decayLowFreqDeltaAIC_eq_factor hx₀ hlam hσ]
  have hc : 0 < x₀ ^ 2 / (2 * lam * σ ^ 2) := by
    have hx₂ : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    positivity
  have hneg : ∀ y : ℝ, (x₀ ^ 2 / (2 * lam * σ ^ 2)) * y < 0 ↔ y < 0 := fun y ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  rw [hneg, sub_neg]

/-- Exact pure-noise-selection sign characterization: `0 < decayLowFreqDeltaAIC x₀ lam σ f` holds
if and only if `f < decayLowerCrossoverFreq x₀ lam σ`. -/
theorem decayLowFreqDeltaAIC_pos_iff {x₀ lam σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (f : ℝ) :
    0 < decayLowFreqDeltaAIC x₀ lam σ f ↔ f < decayLowerCrossoverFreq x₀ lam σ := by
  rw [decayLowFreqDeltaAIC_eq_factor hx₀ hlam hσ]
  have hc : 0 < x₀ ^ 2 / (2 * lam * σ ^ 2) := by
    have hx₂ : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    positivity
  rw [mul_pos_iff_of_pos_left hc, sub_pos]

/-- Benchmark evaluation: for $(x_0, \lambda, \sigma) = (1, 1/10, 5/2)$, the lower crossover
frequency equals $5$. -/
theorem decayLowerCrossoverFreq_fig1_benchmark :
    decayLowerCrossoverFreq 1 (1 / 10) (5 / 2) = 5 := by
  rw [decayLowerCrossoverFreq_def]
  norm_num

end LowFrequencyRegime

/-! ### 3. High-Frequency / Short-Window Regime, Critical Sample Size, and Errata Witnesses -/

section HighFrequencyRegime

private lemma sum_range_cast_nat (M : ℕ) :
    ∑ j ∈ Finset.range M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_nat (M : ℕ) :
    ∑ j ∈ Finset.range M, (j : ℝ) ^ 2 =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact finite-sample empirical variance of a linear trend $j \mapsto 1 - j \delta$ on
$j = 0, \dots, M - 1$ ($M > 0$) equals $(M^2 - 1) \delta^2 / 12$. -/
theorem empiricalVariance_linear_trend {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    empiricalVariance (fun j : Fin M ↦ 1 - (j : ℝ) * δ) = ((M : ℝ) ^ 2 - 1) / 12 * δ ^ 2 := by
  have hne : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hshift :
      (fun j : Fin M ↦ 1 - (j : ℝ) * δ) = fun j : Fin M ↦ (-δ) * (j : ℝ) + 1 := by
    ext j
    ring
  rw [hshift, empiricalVariance_add_const, empiricalVariance_mul_left,
    empiricalVariance_eq_sampleMean_sq_sub_sq_sampleMean]
  have hmean1 : Statistics.sampleMean (fun j : Fin M ↦ (j : ℝ)) = ((M : ℝ) - 1) / 2 := by
    rw [Statistics.sampleMean_def, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ)) M, sum_range_cast_nat]
    field_simp [hM_ne]
  have hmean2 :
      Statistics.sampleMean (fun j : Fin M ↦ ((j : ℝ)) ^ 2) =
        ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
    rw [Statistics.sampleMean_def, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ) ^ 2) M, sum_range_sq_cast_nat]
    field_simp [hM_ne]
  rw [hmean1, hmean2]
  field_simp
  ring

/-- High-frequency discrete asymptotic at fixed $M > 0$ ($\lambda \neq 0$): as $f \to \infty$,
$\mathrm{Var}[e^{-j\lambda/f}] / (\lambda / f)^2 \to (M^2 - 1) / 12$. -/
theorem tendsto_empiricalVariance_sampledDecay_high_freq
    {M : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : lam ≠ 0) :
    Filter.Tendsto
      (fun f : ℝ ↦ empiricalVariance (sampledDecay M 1 lam f) / (lam / f) ^ 2)
      Filter.atTop (nhds (((M : ℝ) ^ 2 - 1) / 12)) := by
  let quot : ℝ → Fin M → ℝ := fun δ j ↦ (Real.exp (-(j : ℝ) * δ) - 1) / δ
  have hquot_lim :
      Filter.Tendsto quot (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (fun j : Fin M ↦ -(j : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro j
    dsimp only [quot]
    by_cases hj : (j : ℕ) = 0
    · have hj0 : (j : ℝ) = 0 := by exact_mod_cast hj
      simp [hj0]
    · have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
      have hmul : Filter.Tendsto (fun δ : ℝ ↦ (j : ℝ) * δ)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (tendsto_const_nhds.mul (continuous_id'.tendsto (0 : ℝ))).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          rw [Set.mem_compl_singleton_iff] at hδ ⊢
          exact mul_ne_zero hj_ne hδ
      have hcomp := (tendsto_one_sub_exp_neg_div_zero.comp hmul).mul_const (-(j : ℝ))
      have hlim_val : (1 : ℝ) * -(j : ℝ) = -(j : ℝ) := one_mul _
      rw [hlim_val] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [Set.mem_compl_singleton_iff] at hδ
      dsimp only [Function.comp_apply]
      rw [show -((j : ℝ) * δ) = -(j : ℝ) * δ by ring]
      field_simp [hj_ne, hδ]
      ring
  have hvar_lim :
      Filter.Tendsto (fun δ : ℝ ↦ empiricalVariance (quot δ))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (((M : ℝ) ^ 2 - 1) / 12)) := by
    have htarget : empiricalVariance (fun j : Fin M ↦ -(j : ℝ)) = ((M : ℝ) ^ 2 - 1) / 12 := by
      have hfun : (fun j : Fin M ↦ -(j : ℝ)) = fun j : Fin M ↦ (1 - (j : ℝ) * 1) - 1 := by
        ext j
        ring
      rw [hfun, show (fun j : Fin M ↦ (1 - (j : ℝ) * 1) - 1) =
        fun j : Fin M ↦ (1 - (j : ℝ) * 1) + (-1) by ext j; ring,
        empiricalVariance_add_const, empiricalVariance_linear_trend hM 1]
      ring
    rw [← htarget]
    exact ((continuous_empiricalVariance M).tendsto _).comp hquot_lim
  have hδ_lim :
      Filter.Tendsto (fun f : ℝ ↦ lam / f) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun f : ℝ ↦ lam * f⁻¹) Filter.atTop (nhds (lam * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      rw [mul_zero] at h0
      exact h0.congr fun f ↦ (div_eq_mul_inv lam f).symm
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with f hf
      rw [Set.mem_compl_singleton_iff]
      exact div_ne_zero hlam hf.ne'
  refine (hvar_lim.comp hδ_lim).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with f _
  dsimp only [Function.comp_apply, quot]
  have hfun :
      (fun j : Fin M ↦ (Real.exp (-(j : ℝ) * (lam / f)) - 1) / (lam / f)) =
        fun j : Fin M ↦ (lam / f)⁻¹ * (sampledDecay M 1 lam f j + (-1)) := by
    ext j
    rw [sampledDecay_apply, one_mul, show -(j : ℝ) * (lam / f) = -lam * (j : ℝ) / f by ring]
    ring
  rw [hfun, empiricalVariance_mul_left, empiricalVariance_add_const, inv_pow, mul_comm,
    ← div_eq_mul_inv]

/-- Unapproximated high-frequency pure-noise limit: for any $M \in \mathbb{N}$ and
$x_0, \lambda, \sigma \in \mathbb{R}$, the exact noiseless AIC difference
$4 - M \mathrm{Var}[x_0 e^{-\lambda j / f}] / \sigma^2$ converges to $4$ as $f \to \infty$. -/
theorem tendsto_highFreq_deltaAIC_exact (M : ℕ) (x₀ lam σ : ℝ) :
    Filter.Tendsto
      (fun f : ℝ ↦ 4 - (M : ℝ) * empiricalVariance (sampledDecay M x₀ lam f) / σ ^ 2)
      Filter.atTop (nhds 4) := by
  have htraj :
      Filter.Tendsto (fun f : ℝ ↦ sampledDecay M x₀ lam f)
        Filter.atTop (nhds (fun _ : Fin M ↦ x₀)) := by
    rw [tendsto_pi_nhds]
    intro j
    have h0 : Filter.Tendsto (fun f : ℝ ↦ (-lam * (j : ℝ)) * f⁻¹)
        Filter.atTop (nhds ((-lam * (j : ℝ)) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h0
    have hexp : Filter.Tendsto (fun f : ℝ ↦ x₀ * Real.exp (-lam * (j : ℝ) / f))
        Filter.atTop (nhds (x₀ * Real.exp 0)) :=
      tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto 0).comp (h0.congr fun f ↦ (div_eq_mul_inv _ f).symm))
    rw [Real.exp_zero, mul_one] at hexp
    exact hexp.congr fun f ↦ (sampledDecay_apply M x₀ lam f j).symm
  have hvar :
      Filter.Tendsto (fun f : ℝ ↦ empiricalVariance (sampledDecay M x₀ lam f))
        Filter.atTop (nhds 0) := by
    have hlim := ((continuous_empiricalVariance M).tendsto (fun _ : Fin M ↦ x₀)).comp htraj
    rwa [empiricalVariance_const] at hlim
  have hsub :
      Filter.Tendsto
        (fun f : ℝ ↦ 4 - (M : ℝ) * empiricalVariance (sampledDecay M x₀ lam f) / σ ^ 2)
        Filter.atTop (nhds (4 - (M : ℝ) * 0 / σ ^ 2)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hvar).div_const (σ ^ 2))
  simpa using hsub

/-- Consequently, for any $M \in \mathbb{N}$ and $x_0, \lambda, \sigma \in \mathbb{R}$, the exact
noiseless AIC difference $4 - M \mathrm{Var}[x_0 e^{-\lambda j / f}] / \sigma^2$ is eventually
strictly positive (favoring pure noise) as $f \to \infty$. -/
theorem eventually_highFreq_pureNoise_selected (M : ℕ) (x₀ lam σ : ℝ) :
    ∀ᶠ f : ℝ in Filter.atTop,
      0 < 4 - (M : ℝ) * empiricalVariance (sampledDecay M x₀ lam f) / σ ^ 2 :=
  (tendsto_highFreq_deltaAIC_exact M x₀ lam σ).eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 4))

/-- Exact bridge connecting `aicDecay` and `aicNoise` at common noise standard deviation $\sigma$
for noiseless shifted decay observations $x_j = x_0 e^{-\lambda j / f} + \mu$ ($M > 0$). -/
theorem aicDecay_sub_aicNoise_noiseless_sampledDecay {M : ℕ} (hM : 0 < M)
    (x₀ lam μ σ f : ℝ) :
    let x : Fin M → ℝ := fun j ↦ sampledDecay M x₀ lam f j + μ
    aicDecay M x x₀ lam μ σ f - aicNoise M x (Statistics.sampleMean x) σ =
      4 - (M : ℝ) * empiricalVariance (sampledDecay M x₀ lam f) / σ ^ 2 := by
  intro x
  rw [aicDecay_sub_aicNoise_same_sigma, deltaRSS_noiseless_sampledDecay hM x₀ lam μ f,
    mul_assoc (M : ℝ) (x₀ ^ 2), ← empiricalVariance_sampledDecay M x₀ lam f]

/-- Consequently, for $M > 0$, on noiseless shifted decay observations
$x_j = x_0 e^{-\lambda j / f} + \mu$ at common noise scale $\sigma$, `aicNoise` is eventually
strictly smaller than `aicDecay` as $f \to \infty$. -/
theorem eventually_aicNoise_lt_aicDecay_high_freq {M : ℕ} (hM : 0 < M)
    (x₀ lam μ σ : ℝ) :
    ∀ᶠ f : ℝ in Filter.atTop,
      let x : Fin M → ℝ := fun j ↦ sampledDecay M x₀ lam f j + μ
      aicNoise M x (Statistics.sampleMean x) σ < aicDecay M x x₀ lam μ σ f := by
  refine (eventually_highFreq_pureNoise_selected M x₀ lam σ).mono fun f hf ↦ ?_
  intro x
  have hbridge := aicDecay_sub_aicNoise_noiseless_sampledDecay hM x₀ lam μ σ f
  dsimp only at hbridge
  linarith

/-- High-frequency approximate AIC difference $\Delta\mathrm{AIC}_{\mathrm{high}} =
4 - x_0^2 M^3 \lambda^2 / (12 f^2 \sigma^2)$. -/
noncomputable def decayHighFreqDeltaAIC (M x₀ lam σ f : ℝ) : ℝ :=
  4 - (x₀ ^ 2 * M ^ 3 * lam ^ 2 / (12 * f ^ 2)) / σ ^ 2

/-- Unfolding identity for `decayHighFreqDeltaAIC`. -/
lemma decayHighFreqDeltaAIC_def (M x₀ lam σ f : ℝ) :
    decayHighFreqDeltaAIC M x₀ lam σ f =
      4 - (x₀ ^ 2 * M ^ 3 * lam ^ 2 / (12 * f ^ 2)) / σ ^ 2 := by
  rfl

/-- Upper crossover sampling frequency $f_c^{(2)} = M^{3/2} \lambda |x_0| / (4\sqrt{3}\sigma)$
separating the decay-selected regime from the high-frequency pure-noise regime ($f > f_c^{(2)}$).
-/
noncomputable def decayUpperCrossoverFreq (M x₀ lam σ : ℝ) : ℝ :=
  M ^ ((3 : ℝ) / 2) * lam * |x₀| / (4 * Real.sqrt 3 * σ)

/-- Unfolding identity for `decayUpperCrossoverFreq`. -/
lemma decayUpperCrossoverFreq_def (M x₀ lam σ : ℝ) :
    decayUpperCrossoverFreq M x₀ lam σ =
      M ^ ((3 : ℝ) / 2) * lam * |x₀| / (4 * Real.sqrt 3 * σ) := by
  rfl

/-- Simplified formula for `decayUpperCrossoverFreq` when $x_0 > 0$. -/
lemma decayUpperCrossoverFreq_of_pos (M : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (lam σ : ℝ) :
    decayUpperCrossoverFreq M x₀ lam σ =
      M ^ ((3 : ℝ) / 2) * lam * x₀ / (4 * Real.sqrt 3 * σ) := by
  rw [decayUpperCrossoverFreq_def, abs_of_pos hx₀]

/-- Strict positivity of `decayUpperCrossoverFreq` for $M > 0$, $x_0 \neq 0$, $\lambda > 0$,
$\sigma > 0$. -/
lemma decayUpperCrossoverFreq_pos {M x₀ lam σ : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) :
    0 < decayUpperCrossoverFreq M x₀ lam σ := by
  rw [decayUpperCrossoverFreq_def]
  have hxabs : 0 < |x₀| := abs_pos.mpr hx₀
  have hrpow : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  positivity

/-- Critical sample size $M_c = (4\sqrt{3}\sigma f / (\lambda |x_0|))^{2/3}$ required at fixed
sampling frequency $f$ for the observation window $M / f$ to detect exponential decay. -/
noncomputable def decayCriticalSampleSize (x₀ lam σ f : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * σ * f / (lam * |x₀|)) ^ ((2 : ℝ) / 3)

/-- Unfolding identity for `decayCriticalSampleSize`. -/
lemma decayCriticalSampleSize_def (x₀ lam σ f : ℝ) :
    decayCriticalSampleSize x₀ lam σ f =
      (4 * Real.sqrt 3 * σ * f / (lam * |x₀|)) ^ ((2 : ℝ) / 3) := by
  rfl

/-- Simplified formula for `decayCriticalSampleSize` when $x_0 > 0$. -/
lemma decayCriticalSampleSize_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (lam σ f : ℝ) :
    decayCriticalSampleSize x₀ lam σ f =
      (4 * Real.sqrt 3 * σ * f / (lam * x₀)) ^ ((2 : ℝ) / 3) := by
  rw [decayCriticalSampleSize_def, abs_of_pos hx₀]

/-- Strict positivity of `decayCriticalSampleSize` for $x_0 \neq 0$, $\lambda > 0$, $\sigma > 0$,
$f > 0$. -/
lemma decayCriticalSampleSize_pos {x₀ lam σ f : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    0 < decayCriticalSampleSize x₀ lam σ f := by
  rw [decayCriticalSampleSize_def]
  have hxabs : 0 < |x₀| := abs_pos.mpr hx₀
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma decayUpperCrossoverFreq_sq {M : ℝ} (hM : 0 < M) (x₀ lam σ : ℝ) :
    (decayUpperCrossoverFreq M x₀ lam σ) ^ 2 =
      M ^ 3 * lam ^ 2 * x₀ ^ 2 / (48 * σ ^ 2) := by
  rw [decayUpperCrossoverFreq_def, div_pow, mul_pow, mul_pow]
  have hrpow : (M ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = M ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM.le]
    norm_num
  have hsqrt : (4 * Real.sqrt 3 * σ) ^ 2 = 48 * σ ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (4 * Real.sqrt 3 * σ) ^ 2 = 16 * (Real.sqrt 3 ^ 2) * σ ^ 2 := by ring
      _ = 48 * σ ^ 2 := by rw [h3]; ring
  rw [hrpow, sq_abs, hsqrt]

private lemma decayHighFreqDeltaAIC_eq_freq_factor {M x₀ lam σ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) {f : ℝ} (hf : f ≠ 0) :
    decayHighFreqDeltaAIC M x₀ lam σ f =
      4 * (f - decayUpperCrossoverFreq M x₀ lam σ) *
        (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2 := by
  have hF2 := decayUpperCrossoverFreq_sq hM x₀ lam σ
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [decayHighFreqDeltaAIC_def]
  have hnum : (x₀ ^ 2 * M ^ 3 * lam ^ 2 / (12 * f ^ 2)) / σ ^ 2 =
      4 * (decayUpperCrossoverFreq M x₀ lam σ) ^ 2 / f ^ 2 := by
    rw [hF2]
    field_simp [hσ2, hf]
    ring
  rw [hnum]
  field_simp [hf]
  ring

private lemma decayCriticalSampleSize_cube {x₀ lam σ f : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    (decayCriticalSampleSize x₀ lam σ f) ^ 3 =
      48 * σ ^ 2 * f ^ 2 / (lam ^ 2 * x₀ ^ 2) := by
  have hxabs : 0 < |x₀| := abs_pos.mpr hx₀
  have hbase_pos : 0 < 4 * Real.sqrt 3 * σ * f / (lam * |x₀|) := by positivity
  rw [decayCriticalSampleSize_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_pos.le]
  norm_num
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  ring

private lemma decayHighFreqDeltaAIC_eq_sampleSize_factor {x₀ lam σ f : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) (M : ℝ) :
    decayHighFreqDeltaAIC M x₀ lam σ f =
      4 * ((decayCriticalSampleSize x₀ lam σ f) ^ 3 - M ^ 3) /
        (decayCriticalSampleSize x₀ lam σ f) ^ 3 := by
  have hMc3 := decayCriticalSampleSize_cube hx₀ hlam hσ hf
  have hMc_pos : 0 < decayCriticalSampleSize x₀ lam σ f :=
    decayCriticalSampleSize_pos hx₀ hlam hσ hf
  have hMc3_ne : (decayCriticalSampleSize x₀ lam σ f) ^ 3 ≠ 0 := pow_ne_zero 3 hMc_pos.ne'
  rw [decayHighFreqDeltaAIC_def]
  have hterm : (x₀ ^ 2 * M ^ 3 * lam ^ 2 / (12 * f ^ 2)) / σ ^ 2 =
      4 * M ^ 3 / (decayCriticalSampleSize x₀ lam σ f) ^ 3 := by
    rw [hMc3]
    field_simp [hx₀, hlam.ne', hσ.ne', hf.ne']
    ring
  rw [hterm]
  field_simp [hMc3_ne]

/-- Exact root characterization in sampling frequency $f > 0$:
`decayHighFreqDeltaAIC M x₀ lam σ f = 0` holds if and only if
`f = decayUpperCrossoverFreq M x₀ lam σ`. -/
theorem decayHighFreqDeltaAIC_eq_zero_iff {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    decayHighFreqDeltaAIC M x₀ lam σ f = 0 ↔ f = decayUpperCrossoverFreq M x₀ lam σ := by
  rw [decayHighFreqDeltaAIC_eq_freq_factor hM hσ hf.ne']
  have hF_pos := decayUpperCrossoverFreq_pos hM hx₀ hlam hσ
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf.ne'
  have hsum_ne : f + decayUpperCrossoverFreq M x₀ lam σ ≠ 0 := (add_pos hf hF_pos).ne'
  rw [div_eq_zero_iff, or_iff_left hf2, mul_eq_zero, or_iff_left hsum_ne,
    mul_eq_zero, or_iff_right (by norm_num : (4 : ℝ) ≠ 0), sub_eq_zero]

/-- Exact decay-selection sign characterization in sampling frequency $f > 0$:
`decayHighFreqDeltaAIC M x₀ lam σ f < 0` holds if and only if
`f < decayUpperCrossoverFreq M x₀ lam σ`. -/
theorem decayHighFreqDeltaAIC_lt_zero_iff {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    decayHighFreqDeltaAIC M x₀ lam σ f < 0 ↔ f < decayUpperCrossoverFreq M x₀ lam σ := by
  rw [decayHighFreqDeltaAIC_eq_freq_factor hM hσ hf.ne']
  have hF_pos := decayUpperCrossoverFreq_pos hM hx₀ hlam hσ
  have hc : 0 < 4 * (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2 := by positivity
  have hrew :
      4 * (f - decayUpperCrossoverFreq M x₀ lam σ) *
          (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2 =
        (4 * (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2) *
          (f - decayUpperCrossoverFreq M x₀ lam σ) := by
    ring
  have hneg : ∀ y : ℝ,
      (4 * (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2) * y < 0 ↔ y < 0 := fun y ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  rw [hrew, hneg, sub_neg]

/-- Exact pure-noise-selection sign characterization in sampling frequency $f > 0$:
`0 < decayHighFreqDeltaAIC M x₀ lam σ f` holds if and only if
`decayUpperCrossoverFreq M x₀ lam σ < f`. -/
theorem decayHighFreqDeltaAIC_pos_iff {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    0 < decayHighFreqDeltaAIC M x₀ lam σ f ↔ decayUpperCrossoverFreq M x₀ lam σ < f := by
  rw [decayHighFreqDeltaAIC_eq_freq_factor hM hσ hf.ne']
  have hF_pos := decayUpperCrossoverFreq_pos hM hx₀ hlam hσ
  have hc : 0 < 4 * (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2 := by positivity
  have hrew :
      4 * (f - decayUpperCrossoverFreq M x₀ lam σ) *
          (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2 =
        (4 * (f + decayUpperCrossoverFreq M x₀ lam σ) / f ^ 2) *
          (f - decayUpperCrossoverFreq M x₀ lam σ) := by
    ring
  rw [hrew, mul_pos_iff_of_pos_left hc, sub_pos]

/-- Exact root characterization in sample size $M > 0$:
`decayHighFreqDeltaAIC M x₀ lam σ f = 0` holds if and only if
`M = decayCriticalSampleSize x₀ lam σ f`. -/
theorem decayHighFreqDeltaAIC_eq_zero_iff_sampleSize {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    decayHighFreqDeltaAIC M x₀ lam σ f = 0 ↔ M = decayCriticalSampleSize x₀ lam σ f := by
  rw [decayHighFreqDeltaAIC_eq_sampleSize_factor hx₀ hlam hσ hf]
  have hMc_pos := decayCriticalSampleSize_pos hx₀ hlam hσ hf
  have hMc3_ne : (decayCriticalSampleSize x₀ lam σ f) ^ 3 ≠ 0 := pow_ne_zero 3 hMc_pos.ne'
  rw [div_eq_zero_iff, or_iff_left hMc3_ne, mul_eq_zero,
    or_iff_right (by norm_num : (4 : ℝ) ≠ 0), sub_eq_zero]
  constructor
  · intro heq
    exact ((pow_left_inj₀ hMc_pos.le hM.le (by norm_num)).mp heq).symm
  · intro heq
    rw [heq]

/-- Exact decay-selection sign characterization in sample size $M > 0$:
`decayHighFreqDeltaAIC M x₀ lam σ f < 0` holds if and only if
`decayCriticalSampleSize x₀ lam σ f < M`. -/
theorem decayHighFreqDeltaAIC_lt_zero_iff_sampleSize {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    decayHighFreqDeltaAIC M x₀ lam σ f < 0 ↔ decayCriticalSampleSize x₀ lam σ f < M := by
  rw [decayHighFreqDeltaAIC_eq_sampleSize_factor hx₀ hlam hσ hf]
  have hMc_pos := decayCriticalSampleSize_pos hx₀ hlam hσ hf
  have hMc3_pos : 0 < (decayCriticalSampleSize x₀ lam σ f) ^ 3 := pow_pos hMc_pos 3
  have hdiv : ∀ y : ℝ, y / (decayCriticalSampleSize x₀ lam σ f) ^ 3 < 0 ↔ y < 0 := fun y ↦
    ⟨fun h ↦ by
      by_contra hle
      push Not at hle
      exact absurd (div_nonneg hle hMc3_pos.le) (not_le.mpr h),
     fun h ↦ div_neg_of_neg_of_pos h hMc3_pos⟩
  have hm : 4 * ((decayCriticalSampleSize x₀ lam σ f) ^ 3 - M ^ 3) < 0 ↔
      (decayCriticalSampleSize x₀ lam σ f) ^ 3 < M ^ 3 := by
    constructor
    · intro h; linarith
    · intro h; linarith
  rw [hdiv, hm]
  exact pow_lt_pow_iff_left₀ hMc_pos.le hM.le (by norm_num)

/-- Exact pure-noise-selection sign characterization in sample size $M > 0$:
`0 < decayHighFreqDeltaAIC M x₀ lam σ f` holds if and only if
`M < decayCriticalSampleSize x₀ lam σ f`. -/
theorem decayHighFreqDeltaAIC_pos_iff_sampleSize {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    0 < decayHighFreqDeltaAIC M x₀ lam σ f ↔ M < decayCriticalSampleSize x₀ lam σ f := by
  rw [decayHighFreqDeltaAIC_eq_sampleSize_factor hx₀ hlam hσ hf]
  have hMc_pos := decayCriticalSampleSize_pos hx₀ hlam hσ hf
  have hMc3_pos : 0 < (decayCriticalSampleSize x₀ lam σ f) ^ 3 := pow_pos hMc_pos 3
  have hdiv : ∀ y : ℝ, 0 < y / (decayCriticalSampleSize x₀ lam σ f) ^ 3 ↔ 0 < y := fun y ↦
    ⟨fun h ↦ by
      by_contra hle
      push Not at hle
      exact absurd (div_nonpos_of_nonpos_of_nonneg hle hMc3_pos.le) (not_le.mpr h),
     fun h ↦ div_pos h hMc3_pos⟩
  have hm : 0 < 4 * ((decayCriticalSampleSize x₀ lam σ f) ^ 3 - M ^ 3) ↔
      M ^ 3 < (decayCriticalSampleSize x₀ lam σ f) ^ 3 := by
    constructor
    · intro h; linarith
    · intro h; linarith
  rw [hdiv, hm]
  exact pow_lt_pow_iff_left₀ hM.le hMc_pos.le (by norm_num)

/-- Exact algebraic condition for a nonempty intermediate decay-selection frequency band
$f_c^{(1)} < f_c^{(2)}$: $3072 \sigma^6 < M^3 x_0^6$. -/
theorem decayLowerCrossoverFreq_lt_decayUpperCrossoverFreq_iff {M x₀ lam σ : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) :
    decayLowerCrossoverFreq x₀ lam σ < decayUpperCrossoverFreq M x₀ lam σ ↔
      3072 * σ ^ 6 < M ^ 3 * x₀ ^ 6 := by
  have hf1_pos := decayLowerCrossoverFreq_pos hx₀ hlam hσ
  have hf2_pos := decayUpperCrossoverFreq_pos hM hx₀ hlam hσ
  have hsq_iff :
      decayLowerCrossoverFreq x₀ lam σ < decayUpperCrossoverFreq M x₀ lam σ ↔
        (decayLowerCrossoverFreq x₀ lam σ) ^ 2 < (decayUpperCrossoverFreq M x₀ lam σ) ^ 2 := by
    have h2 := pow_lt_pow_iff_left₀ hf1_pos.le hf2_pos.le (by norm_num : 2 ≠ 0)
    exact h2.symm
  rw [hsq_iff, decayLowerCrossoverFreq_def, decayUpperCrossoverFreq_sq hM x₀ lam σ]
  have hx4 : 0 < x₀ ^ 4 := by positivity
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have h1 : (8 * lam * σ ^ 2 / x₀ ^ 2) ^ 2 = 64 * lam ^ 2 * σ ^ 4 / x₀ ^ 4 := by ring
  rw [h1, div_lt_div_iff₀ hx4 (by positivity)]
  have hrew1 : 64 * lam ^ 2 * σ ^ 4 * (48 * σ ^ 2) = lam ^ 2 * (3072 * σ ^ 6) := by ring
  have hrew2 : M ^ 3 * lam ^ 2 * x₀ ^ 2 * x₀ ^ 4 = lam ^ 2 * (M ^ 3 * x₀ ^ 6) := by ring
  rw [hrew1, hrew2, mul_lt_mul_iff_right₀ hlam2]

/-- In the open intermediate frequency band $(f_c^{(1)}, f_c^{(2)})$ ($f > 0$), both the
low-frequency and high-frequency approximate AIC differences are strictly negative, favoring the
exponential-decay model. -/
theorem decay_selected_in_intermediate_freq_band {M x₀ lam σ f : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ) (hf : 0 < f) :
    (decayLowFreqDeltaAIC x₀ lam σ f < 0 ∧ decayHighFreqDeltaAIC M x₀ lam σ f < 0) ↔
      f ∈ Set.Ioo (decayLowerCrossoverFreq x₀ lam σ) (decayUpperCrossoverFreq M x₀ lam σ) := by
  rw [decayLowFreqDeltaAIC_lt_zero_iff hx₀ hlam hσ f,
    decayHighFreqDeltaAIC_lt_zero_iff hM hx₀ hlam hσ hf, Set.mem_Ioo]

/-- Whenever $3072 \sigma^6 < M^3 x_0^6$, there exists a positive sampling frequency in the
intermediate selection band where both the low-frequency and high-frequency approximate AIC
differences are strictly negative. -/
theorem exists_decay_selected_in_intermediate_freq_band {M x₀ lam σ : ℝ}
    (hM : 0 < M) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hσ : 0 < σ)
    (hband : 3072 * σ ^ 6 < M ^ 3 * x₀ ^ 6) :
    ∃ f : ℝ, 0 < f ∧
      decayLowFreqDeltaAIC x₀ lam σ f < 0 ∧ decayHighFreqDeltaAIC M x₀ lam σ f < 0 := by
  have hlt : decayLowerCrossoverFreq x₀ lam σ < decayUpperCrossoverFreq M x₀ lam σ :=
    (decayLowerCrossoverFreq_lt_decayUpperCrossoverFreq_iff hM hx₀ hlam hσ).mpr hband
  have hf1_pos := decayLowerCrossoverFreq_pos hx₀ hlam hσ
  have hf2_pos := decayUpperCrossoverFreq_pos hM hx₀ hlam hσ
  let f : ℝ := (decayLowerCrossoverFreq x₀ lam σ + decayUpperCrossoverFreq M x₀ lam σ) / 2
  have hf_pos : 0 < f := by
    dsimp only [f]
    linarith
  refine ⟨f, hf_pos, (decay_selected_in_intermediate_freq_band hM hx₀ hlam hσ hf_pos).mpr ⟨?_, ?_⟩⟩
  · dsimp only [f]
    linarith
  · dsimp only [f]
    linarith

/-- Benchmark evaluation: for $(M, x_0, \lambda, \sigma) = (2000, 1, 1/10, 5/2)$, the lower
crossover frequency is strictly below the upper crossover frequency. -/
theorem decayLowerCrossoverFreq_fig1_lt_decayUpperCrossoverFreq :
    decayLowerCrossoverFreq 1 (1 / 10) (5 / 2) <
      decayUpperCrossoverFreq 2000 1 (1 / 10) (5 / 2) := by
  rw [decayLowerCrossoverFreq_lt_decayUpperCrossoverFreq_iff
    (by norm_num) one_ne_zero (by norm_num) (by norm_num)]
  norm_num

/-! #### Errata Witnesses for Quadratic-$x_0$ Upper Crossover and Critical Sample Size -/

/-- Evaluating `decayHighFreqDeltaAIC` at the quadratic-$x_0$ upper-crossover expression
$M^{3/2} \lambda x_0^2 / (4 \sqrt{3} \sigma)$ yields $4(1 - x_0^{-2})$. -/
theorem decayHighFreqDeltaAIC_printed_upperCrossover {M x₀ lam σ : ℝ}
    (hM : 0 < M) (hx₀ : 0 < x₀) (hlam : 0 < lam) (hσ : 0 < σ) :
    decayHighFreqDeltaAIC M x₀ lam σ
        (M ^ ((3 : ℝ) / 2) * lam * x₀ ^ 2 / (4 * Real.sqrt 3 * σ)) =
      4 * (1 - 1 / x₀ ^ 2) := by
  let fp : ℝ := M ^ ((3 : ℝ) / 2) * lam * x₀ ^ 2 / (4 * Real.sqrt 3 * σ)
  have hfp_eq : fp = x₀ * decayUpperCrossoverFreq M x₀ lam σ := by
    rw [decayUpperCrossoverFreq_of_pos M hx₀]
    dsimp only [fp]
    ring
  have hfp_sq : fp ^ 2 = x₀ ^ 2 * (M ^ 3 * lam ^ 2 * x₀ ^ 2 / (48 * σ ^ 2)) := by
    rw [hfp_eq, mul_pow, decayUpperCrossoverFreq_sq hM x₀ lam σ]
  rw [decayHighFreqDeltaAIC_def]
  change 4 - (x₀ ^ 2 * M ^ 3 * lam ^ 2 / (12 * fp ^ 2)) / σ ^ 2 = 4 * (1 - 1 / x₀ ^ 2)
  rw [hfp_sq]
  field_simp [hM.ne', hx₀.ne', hlam.ne', hσ.ne']
  ring

/-- For all $M > 0$, $\lambda > 0$, $\sigma > 0$, and $x_0 > 0$ with $x_0 \neq 1$, the
quadratic-$x_0$ upper-crossover expression fails the zero-crossover condition
`decayHighFreqDeltaAIC = 0`. -/
theorem decayHighFreqDeltaAIC_printed_upperCrossover_ne_zero {M x₀ lam σ : ℝ}
    (hM : 0 < M) (hx₀ : 0 < x₀) (hx₁ : x₀ ≠ 1) (hlam : 0 < lam) (hσ : 0 < σ) :
    decayHighFreqDeltaAIC M x₀ lam σ
        (M ^ ((3 : ℝ) / 2) * lam * x₀ ^ 2 / (4 * Real.sqrt 3 * σ)) ≠ 0 := by
  rw [decayHighFreqDeltaAIC_printed_upperCrossover hM hx₀ hlam hσ]
  have hsq_ne : x₀ ^ 2 ≠ 1 := by
    intro hsq
    have heq : (x₀ - 1) * (x₀ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp heq with h1 | h2
    · exact hx₁ (sub_eq_zero.mp h1)
    · linarith
  intro heq
  have h1 : 1 - 1 / x₀ ^ 2 = 0 := (mul_eq_zero.mp heq).resolve_left (by norm_num)
  have h2 : 1 / x₀ ^ 2 = 1 := by linarith
  have hsq : x₀ ^ 2 = 1 := by
    field_simp [hx₀.ne'] at h2
    linarith
  exact hsq_ne hsq

/-- Concrete witness $(M, x_0, \lambda, \sigma) = (12, 2, 1, 8)$ showing the quadratic-$x_0$
upper-crossover formula evaluates to $3$ (whereas the true upper crossover is $3/2$), giving
`decayHighFreqDeltaAIC 12 2 1 8 3 = 3 ≠ 0`. -/
theorem decayHighFreqDeltaAIC_printed_upperCrossover_witness :
    let fp : ℝ := (12 : ℝ) ^ ((3 : ℝ) / 2) * 1 * 2 ^ 2 / (4 * Real.sqrt 3 * 8)
    fp = 3 ∧ decayUpperCrossoverFreq 12 2 1 8 = 3 / 2 ∧
      decayHighFreqDeltaAIC 12 2 1 8 fp = 3 ∧ decayHighFreqDeltaAIC 12 2 1 8 fp ≠ 0 := by
  intro fp
  have h12 : (12 : ℝ) ^ ((3 : ℝ) / 2) = 24 * Real.sqrt 3 := by
    have hrw : (12 : ℝ) = 4 * 3 := by norm_num
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      have heq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [heq, ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrw, Real.mul_rpow (by norm_num) (by norm_num), h4, h3]
    ring
  have hfp_val : fp = 3 := by
    dsimp only [fp]
    rw [h12]
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsqrt_ne]
    norm_num
  have htrue_val : decayUpperCrossoverFreq 12 2 1 8 = 3 / 2 := by
    rw [decayUpperCrossoverFreq_of_pos 12 (by norm_num), h12]
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsqrt_ne]
    norm_num
  have hd_val : decayHighFreqDeltaAIC 12 2 1 8 fp = 3 := by
    rw [decayHighFreqDeltaAIC_printed_upperCrossover (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hfp_val, htrue_val, hd_val, ?_⟩
  rw [hd_val]
  norm_num

/-- Evaluating `decayHighFreqDeltaAIC` at the quadratic-$x_0$ critical-sample-size expression
$(4\sqrt{3}\sigma f / (\lambda x_0^2))^{2/3}$ yields $4(1 - x_0^{-2})$. -/
theorem decayHighFreqDeltaAIC_printed_criticalSampleSize {f lam σ x₀ : ℝ}
    (hf : 0 < f) (hlam : 0 < lam) (hσ : 0 < σ) (hx₀ : 0 < x₀) :
    decayHighFreqDeltaAIC ((4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2)) ^ ((2 : ℝ) / 3))
        x₀ lam σ f =
      4 * (1 - 1 / x₀ ^ 2) := by
  let Mp : ℝ := (4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2)) ^ ((2 : ℝ) / 3)
  have hbase_pos : 0 < 4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2) := by positivity
  have hMp3 : Mp ^ 3 = 48 * σ ^ 2 * f ^ 2 / (lam ^ 2 * x₀ ^ 4) := by
    dsimp only [Mp]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_pos.le]
    norm_num
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [decayHighFreqDeltaAIC_def]
  change 4 - (x₀ ^ 2 * Mp ^ 3 * lam ^ 2 / (12 * f ^ 2)) / σ ^ 2 = 4 * (1 - 1 / x₀ ^ 2)
  rw [hMp3]
  field_simp [hf.ne', hlam.ne', hσ.ne', hx₀.ne']
  ring

/-- Evaluating `decayUpperCrossoverFreq` at the quadratic-$x_0$ sample-size formula yields
$f / x_0$, failing the defining crossover relation $f = f_c^{(2)}(M_c)$ whenever $x_0 \neq 1$. -/
theorem decayUpperCrossoverFreq_printed_criticalSampleSize_eq {f lam σ x₀ : ℝ}
    (hf : 0 < f) (hlam : 0 < lam) (hσ : 0 < σ) (hx₀ : 0 < x₀) :
    decayUpperCrossoverFreq ((4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2)) ^ ((2 : ℝ) / 3))
        x₀ lam σ =
      f / x₀ := by
  have hbase_pos : 0 < 4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2) := by positivity
  rw [decayUpperCrossoverFreq_of_pos _ hx₀, ← Real.rpow_mul hbase_pos.le]
  norm_num
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsqrt_ne, hlam.ne', hσ.ne', hx₀.ne']

/-- For all $f > 0$, $\lambda > 0$, $\sigma > 0$, and $x_0 > 0$ with $x_0 \neq 1$, the
quadratic-$x_0$ sample-size formula fails both `decayHighFreqDeltaAIC = 0` and
$f = f_c^{(2)}(M_c)$. -/
theorem decayHighFreqDeltaAIC_printed_criticalSampleSize_ne_zero {f lam σ x₀ : ℝ}
    (hf : 0 < f) (hlam : 0 < lam) (hσ : 0 < σ) (hx₀ : 0 < x₀) (hx₁ : x₀ ≠ 1) :
    decayHighFreqDeltaAIC ((4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2)) ^ ((2 : ℝ) / 3))
        x₀ lam σ f ≠ 0 ∧
      f ≠ decayUpperCrossoverFreq ((4 * Real.sqrt 3 * σ * f / (lam * x₀ ^ 2)) ^ ((2 : ℝ) / 3))
        x₀ lam σ := by
  constructor
  · rw [decayHighFreqDeltaAIC_printed_criticalSampleSize hf hlam hσ hx₀]
    have hsq_ne : x₀ ^ 2 ≠ 1 := by
      intro hsq
      have heq : (x₀ - 1) * (x₀ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp heq with h1 | h2
      · exact hx₁ (sub_eq_zero.mp h1)
      · linarith
    intro heq
    have h1 : 1 - 1 / x₀ ^ 2 = 0 := (mul_eq_zero.mp heq).resolve_left (by norm_num)
    have h2 : 1 / x₀ ^ 2 = 1 := by linarith
    have hsq : x₀ ^ 2 = 1 := by
      field_simp [hx₀.ne'] at h2
      linarith
    exact hsq_ne hsq
  · rw [decayUpperCrossoverFreq_printed_criticalSampleSize_eq hf hlam hσ hx₀]
    intro heq
    have hmul : f * x₀ = f := by
      calc
        f * x₀ = (f / x₀) * x₀ := by rw [← heq]
        _ = f := div_mul_cancel₀ f hx₀.ne'
    have hmul' : f * x₀ = f * 1 := by simpa using hmul
    exact hx₁ (mul_left_cancel₀ hf.ne' hmul')

/-- Concrete witness $(x_0, \lambda, \sigma, f) = (2, 1, 8, 10)$ showing the quadratic-$x_0$
critical-sample-size formula yields `decayHighFreqDeltaAIC Mc 2 1 8 10 = 3 ≠ 0` and
`decayUpperCrossoverFreq Mc 2 1 8 = 5 ≠ 10`. -/
theorem decayHighFreqDeltaAIC_printed_criticalSampleSize_witness :
    let Mc : ℝ := (4 * Real.sqrt 3 * 8 * 10 / (1 * 2 ^ 2)) ^ ((2 : ℝ) / 3)
    decayHighFreqDeltaAIC Mc 2 1 8 10 = 3 ∧ decayHighFreqDeltaAIC Mc 2 1 8 10 ≠ 0 ∧
      decayUpperCrossoverFreq Mc 2 1 8 = 5 ∧ (10 : ℝ) ≠ decayUpperCrossoverFreq Mc 2 1 8 := by
  intro Mc
  have hd_val : decayHighFreqDeltaAIC Mc 2 1 8 10 = 3 := by
    rw [decayHighFreqDeltaAIC_printed_criticalSampleSize (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  have hfreq_val : decayUpperCrossoverFreq Mc 2 1 8 = 5 := by
    rw [decayUpperCrossoverFreq_printed_criticalSampleSize_eq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hd_val, ?_, hfreq_val, ?_⟩
  · rw [hd_val]
    norm_num
  · rw [hfreq_val]
    norm_num

end HighFrequencyRegime

end Papers.arxiv_2511_14931

end
