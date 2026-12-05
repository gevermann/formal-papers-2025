module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, Ying Wang, "Detecting transitions from steady states to chaos with gamma distribution",
arXiv:2506.10724, https://arxiv.org/abs/2506.10724. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_10724.DeterministicDynamics
public import Papers.arxiv_2506_10724.GammaProperties

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Ricker Equilibrium and Zero-Variance Chaos Transition

This module formalizes the equilibrium analysis for the stochastic Ricker difference equation
$X_{t+1} = X_t e^{r (1 - X_t)} \varepsilon_t$ when $X_t \sim \mathrm{Gamma}(k, \theta)$ ($k > 0$,
$\theta > 0$) and $\varepsilon_t$ is independent of $X_t$ with $\mathbb{E}[\varepsilon_t] = 1$.

## Main declarations

* `Papers.arxiv_2506_10724.rickerEquilibriumResidual`,
  `Papers.arxiv_2506_10724.rickerMaxVar`, `Papers.arxiv_2506_10724.rickerPeakGrowthRate`:
  residual function $2 e^{r / (k + 1)} - ((1 + v) e^{2 r})^{1 / (k + 2)} - 1$, maximum feasible
  noise variance, and unique global maximizer $r_{\max}(k, v)$, with continuity,
  differentiability, unimodality, and exact peak identity.
* `Papers.arxiv_2506_10724.lt_of_integrable_pow_mul_exp_gammaScaleMeasure`: converse Laplace-power
  integrability threshold `-θ⁻¹ < s` for `gammaScaleMeasure k θ`.
* `Papers.arxiv_2506_10724.ricker_equilibrium_residual_eq_zero`,
  `Papers.arxiv_2506_10724.ricker_equilibrium_bounds`: derivation of all moment integrability,
  exponential threshold positivity (`1 + r θ > 0`, `1 + 2 r θ > 0`), parameter relations, the
  equilibrium equation, and parameter bounds from stationary mean and variance alone.
* `Papers.arxiv_2506_10724.rickerNoiseMeasure`,
  `Papers.arxiv_2506_10724.exists_stochasticRicker_equilibrium`,
  `Papers.arxiv_2506_10724.exists_stochasticRicker_equilibrium_zero`: product-space realization
  of any feasible solution `(k, v, r)` as a genuine nonnegative stochastic Ricker equilibrium.
* `Papers.arxiv_2506_10724.rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.two_lt_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.strictAntiOn_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.tendsto_rickerZeroVarRoot_atTop`,
  `Papers.arxiv_2506_10724.tendsto_rickerZeroVarRoot_nhdsGT_zero`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_rickerMap_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.isLiYorkeChaoticOn_rickerMap_rickerZeroVarRoot_of_le_one`:
  zero-variance root analysis, strict decrease to `2` as `k → ∞`, divergence to `+∞` as `k → 0⁺`,
  Lyapunov instability for all `k > 0`, and Li--Yorke chaos on `[0, R_r(1 / r)]` for `0 < k ≤ 1`.

## Source correspondence

`chaos4-15.tex` (`arXiv:2506.10724v1`):

* Section 3.2 (Theorem 3, equation (24), lines 288--297):
  `Papers.arxiv_2506_10724.rickerEquilibriumResidual`,
  `Papers.arxiv_2506_10724.rickerMaxVar`, `Papers.arxiv_2506_10724.rickerPeakGrowthRate`,
  `Papers.arxiv_2506_10724.ricker_equilibrium_residual_eq_zero`,
  `Papers.arxiv_2506_10724.ricker_equilibrium_bounds`,
  `Papers.arxiv_2506_10724.exists_stochasticRicker_equilibrium`.
* Section 3.2.1 (equation (25), Figure 2, lines 299--318):
  `Papers.arxiv_2506_10724.rickerEquilibriumResidual_zero_var_zero`,
  `Papers.arxiv_2506_10724.rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.eq_zero_or_eq_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.two_lt_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.strictAntiOn_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.tendsto_rickerZeroVarRoot_atTop`,
  `Papers.arxiv_2506_10724.tendsto_rickerZeroVarRoot_nhdsGT_zero`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_rickerMap_rickerZeroVarRoot`,
  `Papers.arxiv_2506_10724.isLiYorkeChaoticOn_rickerMap_rickerZeroVarRoot_of_le_one`.
-/

public section

namespace Papers.arxiv_2506_10724

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

/-! ### Section 1: Residual Function, Peak Growth Rate, and Maximum Feasible Variance -/

section ResidualAPI

/-- The stochastic Ricker equilibrium residual
`2 * exp (r / (k + 1)) - ((1 + v) * exp (2 * r)) ^ (1 / (k + 2)) - 1`. -/
noncomputable def rickerEquilibriumResidual (k v r : ℝ) : ℝ :=
  2 * Real.exp (r / (k + 1)) - ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2)) - 1

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerEquilibriumResidual`. -/
theorem rickerEquilibriumResidual_def (k v r : ℝ) :
    rickerEquilibriumResidual k v r =
      2 * Real.exp (r / (k + 1)) - ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2)) - 1 := by
  unfold rickerEquilibriumResidual; rfl

/-- Maximum feasible perturbation variance `rickerMaxVar k` for a given Gamma shape `k > 0`:
`(k / (k + 1)) ^ k * ((k + 2) / (k + 1)) ^ (k + 2) - 1`. -/
noncomputable def rickerMaxVar (k : ℝ) : ℝ :=
  (k / (k + 1)) ^ k * ((k + 2) / (k + 1)) ^ (k + 2) - 1

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerMaxVar`. -/
theorem rickerMaxVar_def (k : ℝ) :
    rickerMaxVar k = (k / (k + 1)) ^ k * ((k + 2) / (k + 1)) ^ (k + 2) - 1 := by
  unfold rickerMaxVar; rfl

/-- Unique global maximizer `rickerPeakGrowthRate k v` of `r ↦ rickerEquilibriumResidual k v r`. -/
noncomputable def rickerPeakGrowthRate (k v : ℝ) : ℝ :=
  (k + 1) * (k + 2) / k * Real.log ((k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1)))

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerPeakGrowthRate`. -/
theorem rickerPeakGrowthRate_def (k v : ℝ) :
    rickerPeakGrowthRate k v =
      (k + 1) * (k + 2) / k * Real.log ((k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1))) := by
  unfold rickerPeakGrowthRate; rfl

private lemma ricker_rpow_factor {k v r : ℝ} (hv : 0 ≤ v) :
    ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2)) =
      (1 + v) ^ (1 / (k + 2)) * Real.exp (2 * r / (k + 2)) := by
  rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

/-- Factored form of `rickerEquilibriumResidual k v r` for `0 ≤ v`. -/
theorem rickerEquilibriumResidual_eq_sub_rpow {k v r : ℝ} (hv : 0 ≤ v) :
    rickerEquilibriumResidual k v r =
      2 * Real.exp (r / (k + 1)) - (1 + v) ^ (1 / (k + 2)) * Real.exp (2 * r / (k + 2)) - 1 := by
  rw [rickerEquilibriumResidual_def, ricker_rpow_factor hv]

/-- Continuity of `r ↦ rickerEquilibriumResidual k v r` for `0 < k` and `0 ≤ v`. -/
theorem continuous_rickerEquilibriumResidual {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    Continuous (rickerEquilibriumResidual k v) := by
  rw [show rickerEquilibriumResidual k v = fun r ↦
    2 * Real.exp (r / (k + 1)) - (1 + v) ^ (1 / (k + 2)) * Real.exp (2 * r / (k + 2)) - 1 from
    funext fun r ↦ rickerEquilibriumResidual_eq_sub_rpow hv]
  have hk0 : k ≠ 0 := hk.ne'; fun_prop

/-- Derivative of `r ↦ rickerEquilibriumResidual k v r` for `0 < k` and `0 ≤ v`. -/
theorem hasDerivAt_rickerEquilibriumResidual {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) (r : ℝ) :
    HasDerivAt (rickerEquilibriumResidual k v)
      (2 / (k + 1) * Real.exp (r / (k + 1)) -
        2 / (k + 2) * ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2))) r := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [show rickerEquilibriumResidual k v = fun t ↦
    2 * Real.exp (t / (k + 1)) - (1 + v) ^ (1 / (k + 2)) * Real.exp (2 * t / (k + 2)) - 1 from
    funext fun t ↦ rickerEquilibriumResidual_eq_sub_rpow hv, ricker_rpow_factor hv]
  have hd1 := (((hasDerivAt_id' r).div_const (k + 1)).exp).const_mul 2
  have hd2 := ((((hasDerivAt_id' r).const_mul 2).div_const (k + 2)).exp).const_mul
    ((1 + v) ^ (1 / (k + 2)))
  exact ((hd1.sub hd2).sub_const 1).congr_deriv (by ring)

private lemma rickerResidual_deriv_factor {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    let d := 2 / (k + 1) * Real.exp (r / (k + 1)) -
      2 / (k + 2) * ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2))
    (r < rickerPeakGrowthRate k v → 0 < d) ∧ (rickerPeakGrowthRate k v < r → d < 0) := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hpow_ne : (1 + v) ^ (1 / (k + 2)) ≠ 0 := (Real.rpow_pos_of_pos hv1 _).ne'
  have hfact : 2 / (k + 1) * Real.exp (r / (k + 1)) -
      2 / (k + 2) * ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2)) =
      2 / (k + 1) * Real.exp (r / (k + 1)) * (1 - (k + 1) * (1 + v) ^ (1 / (k + 2)) / (k + 2) *
        Real.exp (k * r / ((k + 1) * (k + 2)))) := by
    rw [ricker_rpow_factor hv, show Real.exp (2 * r / (k + 2)) =
      Real.exp (r / (k + 1)) * Real.exp (k * r / ((k + 1) * (k + 2))) by
        rw [← Real.exp_add]; congr 1; field_simp [hk1.ne', hk2.ne']; ring]
    field_simp [hk1.ne', hk2.ne']
  have hpeak : Real.exp (k * rickerPeakGrowthRate k v / ((k + 1) * (k + 2))) =
      (k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1)) := by
    rw [rickerPeakGrowthRate_def, show k * ((k + 1) * (k + 2) / k *
        Real.log ((k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1)))) / ((k + 1) * (k + 2)) =
      Real.log ((k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1))) by field_simp [hk.ne', hk1.ne',
        hk2.ne'], Real.exp_log (by positivity)]
  have hid : (k + 1) * (1 + v) ^ (1 / (k + 2)) / (k + 2) *
      ((k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1))) = 1 := by
    field_simp [hk1.ne', hk2.ne', hpow_ne]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩ <;> rw [hfact]
  · refine mul_pos (by positivity) (sub_pos.mpr ?_)
    have hexp : Real.exp (k * r / ((k + 1) * (k + 2))) <
        (k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1)) := by
      rw [← hpeak, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr hk) (by positivity)
    linarith [mul_lt_mul_of_pos_left hexp (by positivity : 0 < (k + 1) * (1 + v) ^ (1 / (k + 2)) /
      (k + 2)), hid]
  · refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ?_)
    have hexp : (k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1)) <
        Real.exp (k * r / ((k + 1) * (k + 2))) := by
      rw [← hpeak, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr hk) (by positivity)
    linarith [mul_lt_mul_of_pos_left hexp (by positivity : 0 < (k + 1) * (1 + v) ^ (1 / (k + 2)) /
      (k + 2)), hid]

/-- Strict monotonicity of `r ↦ rickerEquilibriumResidual k v r` on
`(-∞, rickerPeakGrowthRate k v]`. -/
theorem strictMonoOn_rickerEquilibriumResidual_Iic {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    StrictMonoOn (rickerEquilibriumResidual k v) (Iic (rickerPeakGrowthRate k v)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic _)
    (continuous_rickerEquilibriumResidual hk hv).continuousOn
    (fun r _ ↦ (hasDerivAt_rickerEquilibriumResidual hk hv r).hasDerivWithinAt)
    fun _ hr ↦ (rickerResidual_deriv_factor hk hv).1
      (mem_Iio.mp (interior_Iic (a := rickerPeakGrowthRate k v) ▸ hr))

/-- Strict anti-monotonicity of `r ↦ rickerEquilibriumResidual k v r` on
`[rickerPeakGrowthRate k v, ∞)`. -/
theorem strictAntiOn_rickerEquilibriumResidual_Ici {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    StrictAntiOn (rickerEquilibriumResidual k v) (Ici (rickerPeakGrowthRate k v)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (continuous_rickerEquilibriumResidual hk hv).continuousOn
    (fun r _ ↦ (hasDerivAt_rickerEquilibriumResidual hk hv r).hasDerivWithinAt)
    fun _ hr ↦ (rickerResidual_deriv_factor hk hv).2
      (mem_Ioi.mp (interior_Ici (a := rickerPeakGrowthRate k v) ▸ hr))

/-- Strict uniqueness of the global maximum of `r ↦ rickerEquilibriumResidual k v r` at
`rickerPeakGrowthRate k v` for `0 < k` and `0 ≤ v`. -/
theorem rickerEquilibriumResidual_lt_peak {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v)
    (hr : r ≠ rickerPeakGrowthRate k v) :
    rickerEquilibriumResidual k v r < rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · exact strictMonoOn_rickerEquilibriumResidual_Iic hk hv hlt.le le_rfl hlt
  · exact strictAntiOn_rickerEquilibriumResidual_Ici hk hv le_rfl hgt.le hgt

/-- Global upper bound of `r ↦ rickerEquilibriumResidual k v r` by its value at
`rickerPeakGrowthRate k v` for `0 < k` and `0 ≤ v`. -/
theorem rickerEquilibriumResidual_le_peak {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) (r : ℝ) :
    rickerEquilibriumResidual k v r ≤ rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) := by
  rcases eq_or_ne r (rickerPeakGrowthRate k v) with rfl | hne
  · exact le_rfl
  · exact (rickerEquilibriumResidual_lt_peak hk hv hne).le

/-- Exact value of the global maximum of `r ↦ rickerEquilibriumResidual k v r`:
`((1 + rickerMaxVar k) / (1 + v)) ^ (1 / k) - 1`. -/
theorem rickerEquilibriumResidual_peak_eq {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) =
      ((1 + rickerMaxVar k) / (1 + v)) ^ (1 / k) - 1 := by
  have hk0 : k ≠ 0 := hk.ne'
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hv1 : 0 < 1 + v := by linarith
  set A : ℝ := (k + 2) / ((1 + v) ^ (1 / (k + 2)) * (k + 1))
  have hA : 0 < A := by positivity
  have hexp_1 : Real.exp (rickerPeakGrowthRate k v / (k + 1)) = A ^ ((k + 2) / k) := by
    rw [rickerPeakGrowthRate_def,
      show (k + 1) * (k + 2) / k * Real.log A / (k + 1) = Real.log A * ((k + 2) / k) by
        field_simp [hk1.ne'], Real.exp_mul, Real.exp_log hA]
  have hexp_2 : Real.exp (2 * rickerPeakGrowthRate k v / (k + 2)) =
      Real.exp (rickerPeakGrowthRate k v / (k + 1)) * A := by
    rw [show Real.exp (2 * rickerPeakGrowthRate k v / (k + 2)) =
      Real.exp (rickerPeakGrowthRate k v / (k + 1)) *
        Real.exp (k * rickerPeakGrowthRate k v / ((k + 1) * (k + 2))) by
      rw [← Real.exp_add]; congr 1; field_simp [hk1.ne', hk2.ne']; ring,
      rickerPeakGrowthRate_def, show k * ((k + 1) * (k + 2) / k * Real.log A) /
        ((k + 1) * (k + 2)) = Real.log A by field_simp [hk0, hk1.ne', hk2.ne'], Real.exp_log hA]
  have hcA : (1 + v) ^ (1 / (k + 2)) * A = (k + 2) / (k + 1) := by
    dsimp only [A]; field_simp [hk1.ne', (Real.rpow_pos_of_pos hv1 _).ne']
  have hcombine : 2 * Real.exp (rickerPeakGrowthRate k v / (k + 1)) -
      (1 + v) ^ (1 / (k + 2)) * Real.exp (2 * rickerPeakGrowthRate k v / (k + 2)) =
      (k / (k + 1)) * A ^ ((k + 2) / k) := by
    rw [hexp_2, hexp_1]
    calc 2 * A ^ ((k + 2) / k) - (1 + v) ^ (1 / (k + 2)) * (A ^ ((k + 2) / k) * A)
        = (2 - (1 + v) ^ (1 / (k + 2)) * A) * A ^ ((k + 2) / k) := by ring
      _ = (k / (k + 1)) * A ^ ((k + 2) / k) := by rw [hcA]; field_simp [hk1.ne']; ring
  have hA_pow : A ^ (k + 2) = ((k + 2) / (k + 1)) ^ (k + 2) / (1 + v) := by
    dsimp only [A]
    rw [Real.div_rpow hk2.le (by positivity), Real.mul_rpow (Real.rpow_nonneg hv1.le _) hk1.le,
      ← Real.rpow_mul hv1.le, one_div_mul_cancel hk2.ne', Real.rpow_one,
      Real.div_rpow hk2.le hk1.le]
    field_simp [(Real.rpow_pos_of_pos hk1 (k + 2)).ne', hv1.ne']
  have hpow_k : ((k / (k + 1)) * A ^ ((k + 2) / k)) ^ k = (1 + rickerMaxVar k) / (1 + v) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA.le _),
      ← Real.rpow_mul hA.le, div_mul_cancel₀ _ hk0, hA_pow, rickerMaxVar_def]
    ring
  rw [rickerEquilibriumResidual_eq_sub_rpow hv, hcombine, ← hpow_k,
    ← Real.rpow_mul (by positivity : 0 ≤ (k / (k + 1)) * A ^ ((k + 2) / k)),
    mul_one_div_cancel hk0, Real.rpow_one]

private lemma rickerPeakGrowthRate_zero_pos {k : ℝ} (hk : 0 < k) :
    0 < rickerPeakGrowthRate k 0 := by
  have hk1 : 0 < k + 1 := by linarith
  rw [rickerPeakGrowthRate_def]; simp only [add_zero, Real.one_rpow, one_mul]
  exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hk1).mpr (by linarith)))

/-- For every `k > 0`, `0 < rickerMaxVar k`. -/
theorem rickerMaxVar_pos {k : ℝ} (hk : 0 < k) : 0 < rickerMaxVar k := by
  have hres0 : rickerEquilibriumResidual k 0 0 = 0 := by
    rw [rickerEquilibriumResidual_def]; norm_num
  have hpeak_gt : 0 < rickerEquilibriumResidual k 0 (rickerPeakGrowthRate k 0) :=
    calc (0 : ℝ) = rickerEquilibriumResidual k 0 0 := hres0.symm
      _ < rickerEquilibriumResidual k 0 (rickerPeakGrowthRate k 0) :=
          rickerEquilibriumResidual_lt_peak hk le_rfl (rickerPeakGrowthRate_zero_pos hk).ne
  rw [rickerEquilibriumResidual_peak_eq hk le_rfl, add_zero, div_one] at hpeak_gt
  have hbase_nn : 0 ≤ 1 + rickerMaxVar k := by rw [rickerMaxVar_def]; ring_nf; positivity
  by_contra hle; push Not at hle
  linarith [Real.rpow_le_one hbase_nn (by linarith : 1 + rickerMaxVar k ≤ 1)
    (by positivity : 0 ≤ 1 / k)]

/-- Characterization of nonnegativity of the peak residual:
`0 ≤ rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) ↔ v ≤ rickerMaxVar k`
for `0 < k` and `0 ≤ v`. -/
theorem zero_le_rickerEquilibriumResidual_peak_iff {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    0 ≤ rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) ↔ v ≤ rickerMaxVar k := by
  rw [rickerEquilibriumResidual_peak_eq hk hv, sub_nonneg]
  have hm_pos : 0 < 1 + rickerMaxVar k := by linarith [rickerMaxVar_pos hk]
  have hv1 : 0 < 1 + v := by linarith
  refine ⟨fun h ↦ ?_, fun h ↦ Real.one_le_rpow ((one_le_div hv1).mpr (by linarith))
    (one_div_pos.mpr hk).le⟩
  have hpow := Real.rpow_le_rpow (by positivity) h hk.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hk.ne', Real.rpow_one,
    Real.one_rpow, one_le_div hv1] at hpow
  linarith

/-- Strict positivity characterization of the peak residual:
`0 < rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) ↔ v < rickerMaxVar k`. -/
theorem zero_lt_rickerEquilibriumResidual_peak_iff {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    0 < rickerEquilibriumResidual k v (rickerPeakGrowthRate k v) ↔ v < rickerMaxVar k := by
  rw [rickerEquilibriumResidual_peak_eq hk hv, sub_pos]
  have hm_pos : 0 < 1 + rickerMaxVar k := by linarith [rickerMaxVar_pos hk]
  have hv1 : 0 < 1 + v := by linarith
  rw [Real.one_lt_rpow_iff_of_pos (by positivity)]
  refine ⟨?_, fun h ↦ Or.inl ⟨(one_lt_div hv1).mpr (by linarith), one_div_pos.mpr hk⟩⟩
  rintro (⟨h1, _⟩ | ⟨_, hneg⟩)
  · rw [one_lt_div hv1] at h1; linarith
  · linarith [one_div_pos.mpr hk]

/-- For `0 < k`, `0 ≤ v`, and `r < 0`, the equilibrium residual is strictly negative. -/
theorem rickerEquilibriumResidual_neg_of_neg {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v)
    (hr : r < 0) : rickerEquilibriumResidual k v r < 0 := by
  have hk2 : 0 < k + 2 := by linarith
  have hrpow_ge := le_mul_of_one_le_left (Real.exp_pos (2 * r / (k + 2))).le
    (Real.one_le_rpow (by linarith : 1 ≤ 1 + v) (by positivity : 0 ≤ 1 / (k + 2)))
  have hle_zero : rickerEquilibriumResidual k v r ≤ rickerEquilibriumResidual k 0 r := by
    rw [rickerEquilibriumResidual_eq_sub_rpow hv, rickerEquilibriumResidual_eq_sub_rpow le_rfl]
    simp only [add_zero, Real.one_rpow, one_mul]; linarith
  have hpeak0 := rickerPeakGrowthRate_zero_pos hk
  have hlt0 := strictMonoOn_rickerEquilibriumResidual_Iic hk le_rfl (hr.le.trans hpeak0.le)
    hpeak0.le hr
  have h0 : rickerEquilibriumResidual k 0 0 = 0 := by rw [rickerEquilibriumResidual_def]; norm_num
  linarith

/-- Any root `r` of `rickerEquilibriumResidual k v r = 0` with `0 < k` and `0 ≤ v` satisfies
`0 ≤ r`. -/
theorem nonneg_of_rickerEquilibriumResidual_eq_zero {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v)
    (hres : rickerEquilibriumResidual k v r = 0) : 0 ≤ r := by
  by_contra hr; push Not at hr; exact (rickerEquilibriumResidual_neg_of_neg hk hv hr).ne hres

/-- Any root `r` of `rickerEquilibriumResidual k v r = 0` with `0 < k` and `0 < v` satisfies
`0 < r`. -/
theorem pos_of_rickerEquilibriumResidual_eq_zero {k v r : ℝ} (hk : 0 < k) (hv : 0 < v)
    (hres : rickerEquilibriumResidual k v r = 0) : 0 < r := by
  refine (nonneg_of_rickerEquilibriumResidual_eq_zero hk hv.le hres).lt_of_ne' fun hr0 ↦ ?_
  subst hr0; rw [rickerEquilibriumResidual_def] at hres
  have h1v := Real.one_lt_rpow (by linarith : 1 < 1 + v) (one_div_pos.mpr (by linarith : 0 < k + 2))
  simp only [zero_div, Real.exp_zero, mul_zero, mul_one] at hres; linarith

/-- Any root `r` of `rickerEquilibriumResidual k v r = 0` with `0 < k` and `0 ≤ v` satisfies
`v ≤ rickerMaxVar k`. -/
theorem le_rickerMaxVar_of_rickerEquilibriumResidual_eq_zero {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v)
    (hres : rickerEquilibriumResidual k v r = 0) : v ≤ rickerMaxVar k := by
  rw [← zero_le_rickerEquilibriumResidual_peak_iff hk hv, ← hres]
  exact rickerEquilibriumResidual_le_peak hk hv r

end ResidualAPI

/-! ### Section 2: Laplace-Power Integrability Converse and Theorem 3 -/

section EquilibriumTheorem

/-- **Laplace-power integrability converse for the Gamma law**: if `x ↦ x ^ n * exp (-(s * x))` is
integrable under `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`), then `-θ⁻¹ < s`. -/
theorem lt_of_integrable_pow_mul_exp_gammaScaleMeasure {k θ s : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    {n : ℕ}
    (hint : Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(s * x))) (gammaScaleMeasure k θ)) :
    -θ⁻¹ < s := by
  have hprob := isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hae_pos : ∀ᵐ x ∂gammaScaleMeasure k θ, 0 < x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_lt.mp hx) (gammaScaleMeasure_Iic_zero k θ)
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (gammaScaleMeasure k θ) := by
    refine Integrable.mono' ((integrable_const (Real.exp |s|)).add hint.norm) (by fun_prop) ?_
    filter_upwards [hae_pos] with x hx
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le n) (Real.exp_pos _).le)]
    rcases le_or_gt 1 x with hx1 | hx1
    · have hmul : Real.exp (-s * x) ≤ x ^ n * Real.exp (-(s * x)) := by
        rw [show -s * x = -(s * x) by ring]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hx1)
      linarith [Real.exp_pos |s|]
    · have hexp_le : Real.exp (-s * x) ≤ Real.exp |s| := Real.exp_le_exp.mpr <|
        calc -s * x ≤ |s| * x := mul_le_mul_of_nonneg_right (neg_le_abs s) hx.le
          _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hx1.le (abs_nonneg s)
          _ = |s| := mul_one _
      linarith [mul_nonneg (pow_nonneg hx.le n) (Real.exp_pos (-(s * x))).le]
  rw [gammaScaleMeasure_def] at hexp_int
  by_contra hnot; push Not at hnot
  exact TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure hk (inv_pos.mpr hθ)
    (by linarith) hexp_int

private lemma ricker_one_add_mul_pos_of_lt {θ s : ℝ} (hθ : 0 < θ) (hs : -θ⁻¹ < s) :
    0 < 1 + s * θ := by
  have hmul := mul_lt_mul_of_pos_right hs hθ
  rw [neg_mul, inv_mul_cancel₀ hθ.ne'] at hmul; linarith

private lemma rickerMap_eq_exp_mul (r x : ℝ) :
    rickerMap r x = Real.exp r * (x * Real.exp (-(r * x))) := by
  rw [rickerMap_apply, show r * (1 - x) = r + -(r * x) by ring, Real.exp_add]; ring

private lemma rickerMap_sq_eq_exp_mul (r x : ℝ) :
    rickerMap r x ^ 2 = Real.exp (2 * r) * (x ^ 2 * Real.exp (-((2 * r) * x))) := by
  rw [rickerMap_apply, mul_pow, ← Real.exp_nat_mul]; push_cast
  rw [show 2 * (r * (1 - x)) = 2 * r + -((2 * r) * x) by ring, Real.exp_add]; ring

section EquilibriumDeductions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X X₁ ε : Ω → ℝ} {k θ r : ℝ}

private lemma ae_pos_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) : ∀ᵐ ω ∂μ, 0 < X ω := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hnull : gammaScaleMeasure k θ (Iic 0) = 0 := gammaScaleMeasure_Iic_zero k θ
  rw [← hX, Measure.map_apply_of_aemeasurable hXm measurableSet_Iic] at hnull
  rw [ae_iff]; exact measure_mono_null (fun ω hω ↦ not_lt.mp hω) hnull

private lemma integrable_of_integral_ne_zero {f : Ω → ℝ} (hf : ∫ ω, f ω ∂μ ≠ 0) :
    Integrable f μ := by
  by_contra hnot; exact hf (integral_undef hnot)

private lemma not_ae_eq_zero_of_integral_ne_zero {f : Ω → ℝ} (hf : ∫ ω, f ω ∂μ ≠ 0) :
    ¬ f =ᵐ[μ] 0 := fun h0 ↦ hf (by simp [integral_congr_ae h0])

private lemma integral_rickerMap_of_map_eq (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hr : 0 < 1 + r * θ) :
    ∫ ω, rickerMap r (X ω) ∂μ = Real.exp r * (k * θ / (1 + r * θ) ^ (k + 1)) := by
  have hr_lt : -θ⁻¹ < r := by
    have hmul := mul_lt_mul_of_pos_right (by linarith : -1 < r * θ) (inv_pos.mpr hθ)
    rw [neg_one_mul, mul_assoc, mul_inv_cancel₀ hθ.ne', mul_one] at hmul; exact hmul
  rw [show (fun ω ↦ rickerMap r (X ω)) =
    fun ω ↦ Real.exp r * (X ω * Real.exp (-(r * X ω))) from funext fun ω ↦ rickerMap_eq_exp_mul r _,
    integral_const_mul, integral_mul_exp_of_map_eq_gammaScaleMeasure hk hθ hr_lt hX]

private lemma integral_rickerMap_sq_of_map_eq (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (h2r : 0 < 1 + 2 * r * θ) :
    ∫ ω, rickerMap r (X ω) ^ 2 ∂μ =
      Real.exp (2 * r) * (k * (k + 1) * θ ^ 2 / (1 + 2 * r * θ) ^ (k + 2)) := by
  have h2r_lt : -θ⁻¹ < 2 * r := by
    have hmul := mul_lt_mul_of_pos_right (by linarith : -1 < (2 * r) * θ) (inv_pos.mpr hθ)
    rw [neg_one_mul, mul_assoc, mul_inv_cancel₀ hθ.ne', mul_one] at hmul; exact hmul
  rw [show (fun ω ↦ rickerMap r (X ω) ^ 2) =
    fun ω ↦ Real.exp (2 * r) * (X ω ^ 2 * Real.exp (-((2 * r) * X ω))) from
    funext fun ω ↦ rickerMap_sq_eq_exp_mul r _,
    integral_const_mul, integral_sq_mul_exp_of_map_eq_gammaScaleMeasure hk hθ h2r_lt hX,
    show (2 * r) * θ = 2 * r * θ by ring]

/-- Under a stochastic Ricker equilibrium, `X₁` is automatically integrable. -/
theorem integrable_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) :
    Integrable X₁ μ := by
  refine integrable_of_integral_ne_zero ?_
  rw [hmean, integral_of_map_eq_gammaScaleMeasure hk hθ hX]; positivity

/-- Under a stochastic Ricker equilibrium, `0 < 1 + r * θ` automatically. -/
theorem one_add_mul_pos_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) : 0 < 1 + r * θ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hε_int := integrable_of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hε_ne := not_ae_eq_zero_of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hR_int : Integrable (fun ω ↦ rickerMap r (X ω)) μ :=
    (hindep.comp (measurable_rickerMap r) measurable_id).integrable_left_of_integrable_op
      (· * ·) 1 one_ne_zero (fun x y ↦ by simp)
      ((integrable_of_ricker_equilibrium hk hθ hX hmean).congr hstep)
      ((measurable_rickerMap r).comp_aemeasurable hXm).aestronglyMeasurable hε_int.1 hε_ne
  have hR_map : Integrable (rickerMap r) (gammaScaleMeasure k θ) := by
    rw [← hX]
    exact (integrable_map_measure (measurable_rickerMap r).aestronglyMeasurable hXm).2
      hR_int
  have hlap_int : Integrable (fun x : ℝ ↦ x ^ 1 * Real.exp (-(r * x))) (gammaScaleMeasure k θ) :=
    (hR_map.const_mul (Real.exp (-r))).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [rickerMap_eq_exp_mul, pow_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul])
  exact ricker_one_add_mul_pos_of_lt hθ
    (lt_of_integrable_pow_mul_exp_gammaScaleMeasure hk hθ hlap_int)

/-- First-moment equilibrium identity for the stochastic Ricker model:
`1 + r * θ = Real.exp (r / (k + 1))`. -/
theorem one_add_mul_eq_exp_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) :
    1 + r * θ = Real.exp (r / (k + 1)) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hε_int := integrable_of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have h1r := one_add_mul_pos_of_ricker_equilibrium hk hθ hX hindep hε_mean hstep hmean
  have hfact : ∫ ω, X₁ ω ∂μ = (∫ ω, rickerMap r (X ω) ∂μ) * ∫ ω, ε ω ∂μ := by
    rw [integral_congr_ae hstep]
    exact (hindep.comp (measurable_rickerMap r)
      measurable_id).integral_fun_mul_eq_mul_integral
      ((measurable_rickerMap r).comp_aemeasurable hXm).aestronglyMeasurable hε_int.1
  rw [hfact, hε_mean, mul_one, integral_rickerMap_of_map_eq hk hθ hX h1r,
    integral_of_map_eq_gammaScaleMeasure hk hθ hX] at hmean
  have hkθ : k * θ ≠ 0 := (mul_pos hk hθ).ne'
  have h1pow : (1 + r * θ) ^ (k + 1) ≠ 0 := (Real.rpow_pos_of_pos h1r _).ne'
  have hpow_eq : (1 + r * θ) ^ (k + 1) = Real.exp r := by
    have hdiv := congrArg (· / (k * θ)) hmean
    rw [show Real.exp r * (k * θ / (1 + r * θ) ^ (k + 1)) / (k * θ) =
        Real.exp r / (1 + r * θ) ^ (k + 1) by field_simp [hkθ], div_self hkθ] at hdiv
    exact ((div_eq_one_iff_eq h1pow).mp hdiv).symm
  calc 1 + r * θ = ((1 + r * θ) ^ (k + 1)) ^ (1 / (k + 1)) := by
        rw [← Real.rpow_mul h1r.le, mul_one_div_cancel (by linarith : k + 1 ≠ 0), Real.rpow_one]
    _ = (Real.exp r) ^ (1 / (k + 1)) := by rw [hpow_eq]
    _ = Real.exp (r / (k + 1)) := by rw [← Real.exp_mul]; congr 1; ring

variable [IsProbabilityMeasure μ]

/-- Under a stochastic Ricker equilibrium, `X₁ ∈ L²(μ)` automatically. -/
theorem memLp_two_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ)
    (hvar : Var[X₁; μ] = Var[X; μ]) : MemLp X₁ 2 μ := by
  refine memLp_two_of_variance_ne_zero (integrable_of_ricker_equilibrium hk hθ hX hmean).1 ?_
  rw [hvar, variance_of_map_eq_gammaScaleMeasure hk hθ hX]; positivity

private lemma ricker_sq_integrable_parts (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    Integrable (fun ω ↦ rickerMap r (X ω) ^ 2) μ ∧ Integrable (fun ω ↦ ε ω ^ 2) μ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hε_int := integrable_of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hε_ne := not_ae_eq_zero_of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hsq_int : Integrable (fun ω ↦ rickerMap r (X ω) ^ 2 * ε ω ^ 2) μ :=
    ((memLp_two_of_ricker_equilibrium hk hθ hX hmean hvar).ae_eq hstep).integrable_sq.congr
      (ae_of_all _ fun ω ↦ by ring)
  have hindep_sq := (hindep.comp (measurable_rickerMap r) measurable_id).comp
    (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hR_asm := (((measurable_rickerMap r).comp_aemeasurable hXm).pow_const
    2).aestronglyMeasurable
  have hε_asm := (hε_int.1.aemeasurable.pow_const 2).aestronglyMeasurable
  have hR_ne : ¬ (fun ω ↦ rickerMap r (X ω) ^ 2) =ᵐ[μ] 0 := by
    intro h0
    have hfalse : ∀ᵐ ω ∂μ, False := by
      filter_upwards [ae_pos_of_map_eq_gammaScaleMeasure hk hθ hX, h0] with ω hω hω0
      exact (sq_pos_of_pos (rickerMap_pos r hω)).ne' hω0
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans (by simpa using ae_iff.mp hfalse))
  have hε_sq_ne : ¬ (fun ω ↦ ε ω ^ 2) =ᵐ[μ] 0 := fun h0 ↦ hε_ne <| by
    filter_upwards [h0] with ω hω; exact sq_eq_zero_iff.mp hω
  exact ⟨hindep_sq.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp) hsq_int hR_asm hε_asm hε_sq_ne,
    hindep_sq.integrable_right_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp) hsq_int hR_asm hε_asm hR_ne⟩

/-- Under a stochastic Ricker equilibrium, the perturbation `ε` belongs to `L²(μ)`. -/
theorem memLp_two_noise_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    MemLp ε 2 μ :=
  (memLp_two_iff_integrable_sq
    (integrable_of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)).1).2
    (ricker_sq_integrable_parts hk hθ hX hindep hε_mean hstep hmean hvar).2

/-- Under a stochastic Ricker equilibrium, `0 < 1 + 2 * r * θ` automatically. -/
theorem one_add_two_mul_pos_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    0 < 1 + 2 * r * θ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hR_sq_map : Integrable (fun x ↦ rickerMap r x ^ 2) (gammaScaleMeasure k θ) := by
    rw [← hX]
    exact (integrable_map_measure ((measurable_rickerMap r).pow_const
      2).aestronglyMeasurable hXm).2
      (ricker_sq_integrable_parts hk hθ hX hindep hε_mean hstep hmean hvar).1
  have hlap_int : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-((2 * r) * x)))
      (gammaScaleMeasure k θ) :=
    (hR_sq_map.const_mul (Real.exp (-(2 * r)))).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [rickerMap_sq_eq_exp_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul])
  linarith [ricker_one_add_mul_pos_of_lt hθ
    (lt_of_integrable_pow_mul_exp_gammaScaleMeasure hk hθ hlap_int)]

/-- Second-moment equilibrium identity for the stochastic Ricker model:
`1 + 2 * r * θ = ((1 + Var[ε; μ]) * Real.exp (2 * r)) ^ (1 / (k + 2))`. -/
theorem one_add_two_mul_eq_of_ricker_equilibrium (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    1 + 2 * r * θ = ((1 + Var[ε; μ]) * Real.exp (2 * r)) ^ (1 / (k + 2)) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hX₁_L2 := memLp_two_of_ricker_equilibrium hk hθ hX hmean hvar
  have hε_L2 := memLp_two_noise_of_ricker_equilibrium hk hθ hX hindep hε_mean hstep hmean hvar
  have h12r := one_add_two_mul_pos_of_ricker_equilibrium hk hθ hX hindep hε_mean hstep hmean hvar
  have hX₁_sq : ∫ ω, X₁ ω ^ 2 ∂μ = k * (k + 1) * θ ^ 2 := by
    have hv1 := variance_eq_sub hX₁_L2; simp only [Pi.pow_apply] at hv1
    rw [hvar, hmean, variance_of_map_eq_gammaScaleMeasure hk hθ hX,
      integral_of_map_eq_gammaScaleMeasure hk hθ hX] at hv1
    linarith
  have hε_sq : ∫ ω, ε ω ^ 2 ∂μ = 1 + Var[ε; μ] := by
    have hvε := variance_eq_sub hε_L2; simp only [Pi.pow_apply] at hvε
    rw [hε_mean, one_pow] at hvε; linarith
  have hfact_sq : ∫ ω, X₁ ω ^ 2 ∂μ =
      (∫ ω, rickerMap r (X ω) ^ 2 ∂μ) * ∫ ω, ε ω ^ 2 ∂μ := by
    rw [integral_congr_ae (by filter_upwards [hstep] with ω hω; rw [hω, mul_pow])]
    exact ((hindep.comp (measurable_rickerMap r) measurable_id).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      (((measurable_rickerMap r).comp_aemeasurable hXm).pow_const 2).aestronglyMeasurable
      (hε_L2.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
  rw [hX₁_sq, integral_rickerMap_sq_of_map_eq hk hθ hX h12r, hε_sq] at hfact_sq
  have hconst_ne : k * (k + 1) * θ ^ 2 ≠ 0 := (by positivity : 0 < k * (k + 1) * θ ^ 2).ne'
  have h12r_pow : (1 + 2 * r * θ) ^ (k + 2) ≠ 0 := (Real.rpow_pos_of_pos h12r _).ne'
  have hpow_eq : (1 + 2 * r * θ) ^ (k + 2) = (1 + Var[ε; μ]) * Real.exp (2 * r) := by
    have hdiv := congrArg (· / (k * (k + 1) * θ ^ 2)) hfact_sq
    rw [show Real.exp (2 * r) * (k * (k + 1) * θ ^ 2 / (1 + 2 * r * θ) ^ (k + 2)) *
        (1 + Var[ε; μ]) / (k * (k + 1) * θ ^ 2) =
        (1 + Var[ε; μ]) * Real.exp (2 * r) / (1 + 2 * r * θ) ^ (k + 2) by
      field_simp [hconst_ne], div_self hconst_ne, eq_comm, div_eq_one_iff_eq h12r_pow] at hdiv
    exact hdiv.symm
  calc 1 + 2 * r * θ = ((1 + 2 * r * θ) ^ (k + 2)) ^ (1 / (k + 2)) := by
        rw [← Real.rpow_mul h12r.le, mul_one_div_cancel (by linarith : k + 2 ≠ 0), Real.rpow_one]
    _ = ((1 + Var[ε; μ]) * Real.exp (2 * r)) ^ (1 / (k + 2)) := by rw [hpow_eq]

/-- **Equilibrium growth-rate equation for the stochastic Ricker model**: if `X` has law
`gammaScaleMeasure k θ` (`0 < k`, `0 < θ`), `ε` is independent of `X` with `∫ ω, ε ω ∂μ = 1`,
`X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω`, and both mean and variance are preserved from
`X` to `X₁`, then `rickerEquilibriumResidual k Var[ε; μ] r = 0`. -/
theorem ricker_equilibrium_residual_eq_zero (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    rickerEquilibriumResidual k Var[ε; μ] r = 0 := by
  rw [rickerEquilibriumResidual_def,
    ← one_add_mul_eq_exp_of_ricker_equilibrium hk hθ hX hindep hε_mean hstep hmean,
    ← one_add_two_mul_eq_of_ricker_equilibrium hk hθ hX hindep hε_mean hstep hmean hvar]
  ring

/-- **Parameter bounds at a stochastic Ricker equilibrium**: under the equilibrium hypotheses,
`0 ≤ r`, `0 ≤ Var[ε; μ] ≤ rickerMaxVar k`, and `0 < r` whenever `0 < Var[ε; μ]`. -/
theorem ricker_equilibrium_bounds (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    0 ≤ r ∧ 0 ≤ Var[ε; μ] ∧ Var[ε; μ] ≤ rickerMaxVar k ∧ (0 < Var[ε; μ] → 0 < r) := by
  have hres := ricker_equilibrium_residual_eq_zero hk hθ hX hindep hε_mean hstep hmean hvar
  have hvn : 0 ≤ Var[ε; μ] := variance_nonneg ε μ
  exact ⟨nonneg_of_rickerEquilibriumResidual_eq_zero hk hvn hres, hvn,
    le_rickerMaxVar_of_rickerEquilibriumResidual_eq_zero hk hvn hres,
    fun hv_pos ↦ pos_of_rickerEquilibriumResidual_eq_zero hk hv_pos hres⟩

end EquilibriumDeductions

end EquilibriumTheorem

/-! ### Section 3: Product-Space Realizability of Stochastic Ricker Equilibria -/

section Realizability

/-- Two-point nonnegative probability measure on `[0, ∞)` with mean `1` and variance `v ≥ 0`,
putting mass `v / (1 + v)` at `0` and mass `1 / (1 + v)` at `1 + v`. -/
noncomputable def rickerNoiseMeasure (v : ℝ) : Measure ℝ :=
  ENNReal.ofReal (v / (1 + v)) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / (1 + v)) • Measure.dirac (1 + v)

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerNoiseMeasure`. -/
theorem rickerNoiseMeasure_def (v : ℝ) :
    rickerNoiseMeasure v =
      ENNReal.ofReal (v / (1 + v)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / (1 + v)) • Measure.dirac (1 + v) := by
  unfold rickerNoiseMeasure; rfl

/-- For `0 ≤ v`, `rickerNoiseMeasure v` is a probability measure. -/
theorem isProbabilityMeasure_rickerNoiseMeasure {v : ℝ} (hv : 0 ≤ v) :
    IsProbabilityMeasure (rickerNoiseMeasure v) := by
  refine ⟨?_⟩
  rw [rickerNoiseMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hv1 : 0 < 1 + v := by linarith
  rw [← ENNReal.ofReal_add (div_nonneg hv hv1.le) (one_div_pos.mpr hv1).le,
    show v / (1 + v) + 1 / (1 + v) = 1 by field_simp [hv1.ne']; ring, ENNReal.ofReal_one]

/-- For `0 ≤ v`, `rickerNoiseMeasure v` is supported on `[0, ∞)`. -/
theorem ae_nonneg_rickerNoiseMeasure {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ y ∂rickerNoiseMeasure v, 0 ≤ y := by
  rw [ae_iff, rickerNoiseMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show {y : ℝ | ¬0 ≤ y} = Iio 0 by ext y; simp,
    Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (lt_irrefl 0), Set.indicator_of_notMem (by simp; linarith)]
  simp

private lemma integrable_of_rickerNoiseMeasure {v : ℝ} {f : ℝ → ℝ} :
    Integrable f (rickerNoiseMeasure v) := by
  rw [rickerNoiseMeasure_def]
  exact Integrable.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

private lemma integral_rickerNoiseMeasure {v : ℝ} (hv : 0 ≤ v) (f : ℝ → ℝ) :
    ∫ y, f y ∂rickerNoiseMeasure v = (v / (1 + v)) * f 0 + (1 / (1 + v)) * f (1 + v) := by
  have hv1 : 0 < 1 + v := by linarith
  rw [rickerNoiseMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hv hv1.le),
    ENNReal.toReal_ofReal (one_div_pos.mpr hv1).le]

/-- For any `v`, `id` belongs to `L²(rickerNoiseMeasure v)`. -/
theorem memLp_two_rickerNoiseMeasure (v : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (rickerNoiseMeasure v) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 integrable_of_rickerNoiseMeasure

/-- For `0 ≤ v`, the mean of `rickerNoiseMeasure v` is `1`. -/
theorem integral_id_rickerNoiseMeasure {v : ℝ} (hv : 0 ≤ v) :
    ∫ y, y ∂rickerNoiseMeasure v = 1 := by
  have hv1 : 0 < 1 + v := by linarith
  change ∫ y, id y ∂rickerNoiseMeasure v = 1
  rw [integral_rickerNoiseMeasure hv id]
  simp only [id_eq, mul_zero, zero_add]
  field_simp [hv1.ne']

/-- For `0 ≤ v`, the variance of `rickerNoiseMeasure v` is `v`. -/
theorem variance_id_rickerNoiseMeasure {v : ℝ} (hv : 0 ≤ v) :
    Var[id; rickerNoiseMeasure v] = v := by
  have hprob := isProbabilityMeasure_rickerNoiseMeasure hv
  have hv1 : 0 < 1 + v := by linarith
  rw [variance_eq_sub (memLp_two_rickerNoiseMeasure v)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_rickerNoiseMeasure hv (fun y ↦ y ^ 2), integral_id_rickerNoiseMeasure hv]
  field_simp [hv1.ne']; ring

/-- **Product-space realization of positive stochastic Ricker equilibria**: for `k > 0`, `v ≥ 0`,
and `r > 0` satisfying `rickerEquilibriumResidual k v r = 0`, setting
`θ = (Real.exp (r / (k + 1)) - 1) / r` gives `0 < θ`, and `(gammaScaleMeasure k θ).prod
(rickerNoiseMeasure v)` realizes a nonnegative stochastic Ricker equilibrium with noise variance
`v`. -/
theorem exists_stochasticRicker_equilibrium {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v) (hr : 0 < r)
    (hres : rickerEquilibriumResidual k v r = 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      ∃ X X₁ ε : ℝ × ℝ → ℝ,
        Measure.map X μ = gammaScaleMeasure k θ ∧
        IndepFun X ε μ ∧
        (0 ≤ᵐ[μ] ε) ∧
        (∫ ω, ε ω ∂μ = 1) ∧
        Var[ε; μ] = v ∧
        X₁ = (fun ω ↦ rickerMap r (X ω) * ε ω) ∧
        (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧
        Var[X₁; μ] = Var[X; μ] := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  let θ : ℝ := (Real.exp (r / (k + 1)) - 1) / r
  have hθ : 0 < θ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hr hk1))) hr
  have h1r : 1 + r * θ = Real.exp (r / (k + 1)) := by dsimp only [θ]; field_simp [hr.ne']; ring
  have h12r : 1 + 2 * r * θ = ((1 + v) * Real.exp (2 * r)) ^ (1 / (k + 2)) := by
    rw [rickerEquilibriumResidual_def] at hres; linarith
  have h1r_pos : 0 < 1 + r * θ := by rw [h1r]; exact Real.exp_pos _
  have h12r_pos : 0 < 1 + 2 * r * θ := by linarith [mul_pos hr hθ]
  have hp1 := isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hp2 := isProbabilityMeasure_rickerNoiseMeasure hv
  let μ : Measure (ℝ × ℝ) := (gammaScaleMeasure k θ).prod (rickerNoiseMeasure v)
  have hpμ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let X : ℝ × ℝ → ℝ := Prod.fst; let ε : ℝ × ℝ → ℝ := Prod.snd
  let X₁ : ℝ × ℝ → ℝ := fun ω ↦ rickerMap r (X ω) * ε ω
  have hmapX : Measure.map X μ = gammaScaleMeasure k θ := measurePreserving_fst.map_eq
  have hmapε : Measure.map ε μ = rickerNoiseMeasure v := measurePreserving_snd.map_eq
  have hindep : IndepFun X ε μ := indepFun_prod measurable_id measurable_id
  have hε_nn : 0 ≤ᵐ[μ] ε := by
    change ∀ᵐ ω ∂μ, 0 ≤ ε ω
    rw [← ae_map_iff measurable_snd.aemeasurable measurableSet_Ici, hmapε]
    exact ae_nonneg_rickerNoiseMeasure hv
  have hε_mean : ∫ ω, ε ω ∂μ = 1 := by
    change ∫ ω : ℝ × ℝ, id (Prod.snd ω) ∂μ = 1
    rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id, hmapε]
    exact integral_id_rickerNoiseMeasure hv
  have hε_var : Var[ε; μ] = v := by
    rw [← variance_id_map measurable_snd.aemeasurable, hmapε, variance_id_rickerNoiseMeasure hv]
  have hR_int : Integrable (fun ω ↦ rickerMap r (X ω)) μ := by
    have hγ : Integrable (rickerMap r) (gammaScaleMeasure k θ) := by
      rw [show rickerMap r = fun x ↦ Real.exp r * (x * Real.exp (-(r * x))) from
        funext fun x ↦ rickerMap_eq_exp_mul r x]
      exact ((integrable_pow_mul_exp_gammaScaleMeasure (s := r) hk hθ
        (by linarith [inv_pos.mpr hθ]) 1).congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [pow_one])).const_mul _
    rw [← hmapX] at hγ; exact hγ.comp_aemeasurable measurable_fst.aemeasurable
  have hR_sq_int : Integrable (fun ω ↦ rickerMap r (X ω) ^ 2) μ := by
    have hγ : Integrable (fun x ↦ rickerMap r x ^ 2) (gammaScaleMeasure k θ) := by
      rw [show (fun x ↦ rickerMap r x ^ 2) =
        fun x ↦ Real.exp (2 * r) * (x ^ 2 * Real.exp (-((2 * r) * x))) from
        funext fun x ↦ rickerMap_sq_eq_exp_mul r x]
      exact (integrable_pow_mul_exp_gammaScaleMeasure (s := 2 * r) hk hθ
        (by linarith [inv_pos.mpr hθ]) 2).const_mul _
    rw [← hmapX] at hγ; exact hγ.comp_aemeasurable measurable_fst.aemeasurable
  have hε_int : Integrable ε μ := by
    have h := integrable_of_rickerNoiseMeasure (v := v) (f := id)
    rw [← hmapε] at h; exact h.comp_aemeasurable measurable_snd.aemeasurable
  have hε_sq_int : Integrable (fun ω ↦ ε ω ^ 2) μ := by
    have h := integrable_of_rickerNoiseMeasure (v := v) (f := fun y ↦ y ^ 2)
    rw [← hmapε] at h; exact h.comp_aemeasurable measurable_snd.aemeasurable
  have hR_indep := hindep.comp (measurable_rickerMap r) measurable_id
  have hindep_sq := hR_indep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ := by
    have hfact := hR_indep.integral_fun_mul_eq_mul_integral hR_int.1 hε_int.1
    simp only [Function.comp_apply, id_eq] at hfact
    have hpow : (1 + r * θ) ^ (k + 1) = Real.exp r := by
      rw [h1r, ← Real.exp_mul]; congr 1; field_simp [hk1.ne']
    change ∫ ω, rickerMap r (X ω) * ε ω ∂μ = ∫ ω, X ω ∂μ
    rw [hfact, integral_rickerMap_of_map_eq hk hθ hmapX h1r_pos, hpow, hε_mean, mul_one,
      integral_of_map_eq_gammaScaleMeasure hk hθ hmapX]
    field_simp [(Real.exp_pos r).ne']
  have hX₁_L2 : MemLp X₁ 2 μ :=
    (memLp_two_iff_integrable_sq (((measurable_rickerMap r).comp measurable_fst).mul
      measurable_snd).aestronglyMeasurable).2 <|
      (hindep_sq.integrable_mul hR_sq_int hε_sq_int).congr (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply, id_eq, Pi.mul_apply, X₁]; ring)
  have hvar : Var[X₁; μ] = Var[X; μ] := by
    rw [variance_eq_sub hX₁_L2, hmean, variance_of_map_eq_gammaScaleMeasure hk hθ hmapX,
      integral_of_map_eq_gammaScaleMeasure hk hθ hmapX]
    simp only [Pi.pow_apply]
    have hsq_fact : ∫ ω, X₁ ω ^ 2 ∂μ =
        (∫ ω, rickerMap r (X ω) ^ 2 ∂μ) * ∫ ω, ε ω ^ 2 ∂μ := by
      have hsq := hindep_sq.integral_fun_mul_eq_mul_integral hR_sq_int.1 hε_sq_int.1
      simp only [Function.comp_apply, id_eq] at hsq
      rw [show (fun ω ↦ X₁ ω ^ 2) = fun ω ↦ rickerMap r (X ω) ^ 2 * ε ω ^ 2 by
        ext ω; dsimp only [X₁]; ring]
      exact hsq
    have hpow : (1 + 2 * r * θ) ^ (k + 2) = (1 + v) * Real.exp (2 * r) := by
      rw [h12r, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk2.ne', Real.rpow_one]
    have hv1 : 1 + v ≠ 0 := by linarith
    have hε_sq_eval : ∫ ω, ε ω ^ 2 ∂μ = 1 + v := by
      have hm := (integral_map (μ := μ) measurable_snd.aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
      rw [hmapε, integral_rickerNoiseMeasure hv (fun y ↦ y ^ 2)] at hm
      dsimp only [ε]; rw [hm]; field_simp [hv1]; ring
    rw [hsq_fact, integral_rickerMap_sq_of_map_eq hk hθ hmapX h12r_pos, hpow, hε_sq_eval]
    field_simp [hv1, (Real.exp_pos (2 * r)).ne']; ring
  exact ⟨θ, hθ, μ, hpμ, X, X₁, ε, hmapX, hindep, hε_nn, hε_mean, hε_var, rfl, hmean, hvar⟩

/-- Realization of the trivial equilibrium `(r = 0, v = 0)` for any `k > 0` and `θ > 0`, using
the deterministic noise measure `Measure.dirac 1`. -/
theorem exists_stochasticRicker_equilibrium_zero {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      ∃ X X₁ ε : ℝ × ℝ → ℝ,
        Measure.map X μ = gammaScaleMeasure k θ ∧
        IndepFun X ε μ ∧
        (0 ≤ᵐ[μ] ε) ∧
        (∫ ω, ε ω ∂μ = 1) ∧
        Var[ε; μ] = 0 ∧
        X₁ = (fun ω ↦ rickerMap 0 (X ω) * ε ω) ∧
        (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧
        Var[X₁; μ] = Var[X; μ] := by
  have hp1 := isProbabilityMeasure_gammaScaleMeasure hk hθ
  let μ : Measure (ℝ × ℝ) := (gammaScaleMeasure k θ).prod (Measure.dirac (1 : ℝ))
  have hpμ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let X : ℝ × ℝ → ℝ := Prod.fst; let ε : ℝ × ℝ → ℝ := Prod.snd
  let X₁ : ℝ × ℝ → ℝ := fun ω ↦ rickerMap 0 (X ω) * ε ω
  have hmapX : Measure.map X μ = gammaScaleMeasure k θ := measurePreserving_fst.map_eq
  have hmapε : Measure.map ε μ = Measure.dirac (1 : ℝ) := measurePreserving_snd.map_eq
  have hε_ae : ∀ᵐ ω ∂μ, ε ω = 1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hmapε.symm ▸ (by simp : ∀ᵐ y ∂Measure.dirac (1 : ℝ),
      y = 1))
  have hX₁_ae : X₁ =ᵐ[μ] X := by
    filter_upwards [hε_ae] with ω hω
    change rickerMap 0 (X ω) * ε ω = X ω
    rw [rickerMap_apply, zero_mul, Real.exp_zero, mul_one, hω, mul_one]
  refine ⟨μ, hpμ, X, X₁, ε, hmapX, indepFun_prod measurable_id measurable_id, ?_, ?_, ?_, rfl,
    integral_congr_ae hX₁_ae, variance_congr hX₁_ae⟩
  · filter_upwards [hε_ae] with ω hω; change 0 ≤ ε ω; rw [hω]; exact zero_le_one
  · rw [integral_congr_ae hε_ae, integral_const]; simp
  · rw [← variance_id_map measurable_snd.aemeasurable, hmapε, variance_dirac]

end Realizability

/-! ### Section 4: Zero-Variance Analysis (`Var[ε; μ] = 0`) and Transition to Chaos -/

section ZeroVariance

/-- At `v = 0`, `r = 0` is always a trivial root of `rickerEquilibriumResidual k 0 r = 0`. -/
theorem rickerEquilibriumResidual_zero_var_zero (k : ℝ) :
    rickerEquilibriumResidual k 0 0 = 0 := by
  rw [rickerEquilibriumResidual_def]; norm_num

/-- Closed form of the zero-variance Ricker equilibrium residual:
`rickerEquilibriumResidual k 0 r = 2 * Real.exp (r / (k + 1)) - Real.exp (2 * r / (k + 2)) - 1`. -/
theorem rickerEquilibriumResidual_zero_var_eq (k r : ℝ) :
    rickerEquilibriumResidual k 0 r =
      2 * Real.exp (r / (k + 1)) - Real.exp (2 * r / (k + 2)) - 1 := by
  rw [rickerEquilibriumResidual_eq_sub_rpow le_rfl]; simp

/-- Unique positive root `rickerZeroVarRoot k` of `rickerEquilibriumResidual k 0 r = 0` for `k > 0`,
defined canonically as `sSup {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k 0 r}`. -/
noncomputable def rickerZeroVarRoot (k : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k 0 r}

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerZeroVarRoot`. -/
theorem rickerZeroVarRoot_def (k : ℝ) :
    rickerZeroVarRoot k = sSup {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k 0 r} := by
  unfold rickerZeroVarRoot; rfl

private lemma zero_var_root_spec {k : ℝ} (hk : 0 < k) :
    ∃ rstar : ℝ, rickerPeakGrowthRate k 0 < rstar ∧ rickerEquilibriumResidual k 0 rstar = 0 ∧
      rickerZeroVarRoot k = rstar ∧
      {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k 0 r} = Icc 0 rstar := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  let R : ℝ := (k + 1) * (k + 2) / k
  have hlog_lt : Real.log ((k + 2) / (k + 1)) < 1 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr
      (((div_lt_iff₀ hk1).mpr (by linarith)).trans Real.exp_one_gt_two)
  have hpeak_lt_R : rickerPeakGrowthRate k 0 < R := by
    rw [rickerPeakGrowthRate_def]; simp only [add_zero, Real.one_rpow, one_mul]
    simpa [R] using mul_lt_mul_of_pos_left hlog_lt (by positivity : 0 < R)
  have hR_neg : rickerEquilibriumResidual k 0 R < 0 := by
    rw [rickerEquilibriumResidual_zero_var_eq, show 2 * R / (k + 2) = R / (k + 1) + 1 by
      dsimp only [R]; field_simp [hk.ne', hk1.ne', hk2.ne']; ring, Real.exp_add]
    nlinarith [Real.exp_one_gt_two, Real.exp_pos (R / (k + 1))]
  have hpeak_pos := rickerPeakGrowthRate_zero_pos hk
  have hpeak_val : 0 < rickerEquilibriumResidual k 0 (rickerPeakGrowthRate k 0) :=
    calc (0 : ℝ) = rickerEquilibriumResidual k 0 0 :=
          (rickerEquilibriumResidual_zero_var_zero k).symm
      _ < rickerEquilibriumResidual k 0 (rickerPeakGrowthRate k 0) :=
          rickerEquilibriumResidual_lt_peak hk le_rfl hpeak_pos.ne
  obtain ⟨rstar, hr_mem, hr_eq⟩ := intermediate_value_Icc' hpeak_lt_R.le
    (continuous_rickerEquilibriumResidual hk le_rfl).continuousOn ⟨hR_neg.le, hpeak_val.le⟩
  have hr_gt : rickerPeakGrowthRate k 0 < rstar := hr_mem.1.lt_of_ne fun h ↦ by
    rw [← h] at hr_eq; exact hpeak_val.ne' hr_eq
  have hset : {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k 0 r} = Icc 0 rstar := by
    ext r; simp only [mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨hr0, hr_res⟩ ↦ ⟨hr0, ?_⟩, fun ⟨hr0, hr_le⟩ ↦ ⟨hr0, ?_⟩⟩
    · by_contra hgt; push Not at hgt
      linarith [strictAntiOn_rickerEquilibriumResidual_Ici hk le_rfl hr_gt.le
        (hr_gt.le.trans hgt.le) hgt]
    · rcases le_or_gt r (rickerPeakGrowthRate k 0) with hle_p | hgt_p
      · linarith [(strictMonoOn_rickerEquilibriumResidual_Iic hk le_rfl).monotoneOn
          hpeak_pos.le hle_p hr0, rickerEquilibriumResidual_zero_var_zero k]
      · linarith [(strictAntiOn_rickerEquilibriumResidual_Ici hk le_rfl).antitoneOn
          hgt_p.le hr_gt.le hr_le]
  exact ⟨rstar, hr_gt, hr_eq,
    by rw [rickerZeroVarRoot_def, hset, csSup_Icc (hpeak_pos.trans hr_gt).le], hset⟩

/-- For `k > 0`, `rickerPeakGrowthRate k 0 < rickerZeroVarRoot k`. -/
theorem rickerPeakGrowthRate_lt_rickerZeroVarRoot {k : ℝ} (hk : 0 < k) :
    rickerPeakGrowthRate k 0 < rickerZeroVarRoot k := by
  obtain ⟨_, hpeak_lt, _, hroot, _⟩ := zero_var_root_spec hk; rwa [hroot]

/-- For `k > 0`, `0 < rickerZeroVarRoot k`. -/
theorem rickerZeroVarRoot_pos {k : ℝ} (hk : 0 < k) : 0 < rickerZeroVarRoot k :=
  (rickerPeakGrowthRate_zero_pos hk).trans (rickerPeakGrowthRate_lt_rickerZeroVarRoot hk)

/-- For `k > 0`, `rickerZeroVarRoot k` is a root of `rickerEquilibriumResidual k 0`. -/
theorem rickerEquilibriumResidual_rickerZeroVarRoot {k : ℝ} (hk : 0 < k) :
    rickerEquilibriumResidual k 0 (rickerZeroVarRoot k) = 0 := by
  obtain ⟨_, _, hres, hroot, _⟩ := zero_var_root_spec hk; rwa [hroot]

/-- For `k > 0` and `0 < r`, `r < rickerZeroVarRoot k ↔ 0 < rickerEquilibriumResidual k 0 r`. -/
theorem lt_rickerZeroVarRoot_iff {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    r < rickerZeroVarRoot k ↔ 0 < rickerEquilibriumResidual k 0 r := by
  have hpeak_lt := rickerPeakGrowthRate_lt_rickerZeroVarRoot hk
  have hres_root := rickerEquilibriumResidual_rickerZeroVarRoot hk
  refine ⟨fun hlt ↦ ?_, fun hpos ↦ ?_⟩
  · rcases le_or_gt r (rickerPeakGrowthRate k 0) with hp | hp
    · exact calc (0 : ℝ) = rickerEquilibriumResidual k 0 0 :=
            (rickerEquilibriumResidual_zero_var_zero k).symm
        _ < rickerEquilibriumResidual k 0 r :=
            strictMonoOn_rickerEquilibriumResidual_Iic hk le_rfl
              (rickerPeakGrowthRate_zero_pos hk).le hp hr
    · exact calc (0 : ℝ) = rickerEquilibriumResidual k 0 (rickerZeroVarRoot k) := hres_root.symm
        _ < rickerEquilibriumResidual k 0 r :=
            strictAntiOn_rickerEquilibriumResidual_Ici hk le_rfl hp.le hpeak_lt.le hlt
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith
    · linarith [strictAntiOn_rickerEquilibriumResidual_Ici hk le_rfl hpeak_lt.le
        (hpeak_lt.le.trans hgt.le) hgt]

/-- For `k > 0` and `0 ≤ r`, `r ≤ rickerZeroVarRoot k ↔ 0 ≤ rickerEquilibriumResidual k 0 r`. -/
theorem le_rickerZeroVarRoot_iff {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) :
    r ≤ rickerZeroVarRoot k ↔ 0 ≤ rickerEquilibriumResidual k 0 r := by
  obtain ⟨rstar, _, _, hroot, hset⟩ := zero_var_root_spec hk
  have hmem : r ∈ {x : ℝ | 0 ≤ x ∧ 0 ≤ rickerEquilibriumResidual k 0 x} ↔ r ∈ Icc 0 rstar := by
    rw [hset]
  simp only [mem_ofPred_eq, mem_Icc, hr, true_and] at hmem
  rw [hroot]; exact hmem.symm

/-- For `k > 0` and `0 < r`, `rickerZeroVarRoot k < r ↔ rickerEquilibriumResidual k 0 r < 0`. -/
theorem rickerZeroVarRoot_lt_iff {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    rickerZeroVarRoot k < r ↔ rickerEquilibriumResidual k 0 r < 0 := by
  rw [← not_le, ← not_le, le_rickerZeroVarRoot_iff hk hr.le]

/-- Complete classification of zeros of `rickerEquilibriumResidual k 0 r` for `k > 0`:
`rickerEquilibriumResidual k 0 r = 0 ↔ r = 0 ∨ r = rickerZeroVarRoot k`. -/
theorem eq_zero_or_eq_rickerZeroVarRoot {k r : ℝ} (hk : 0 < k) :
    rickerEquilibriumResidual k 0 r = 0 ↔ r = 0 ∨ r = rickerZeroVarRoot k := by
  refine ⟨fun hres ↦ ?_, by rintro (rfl | rfl); exacts [rickerEquilibriumResidual_zero_var_zero k,
    rickerEquilibriumResidual_rickerZeroVarRoot hk]⟩
  rcases eq_or_lt_of_le (nonneg_of_rickerEquilibriumResidual_eq_zero hk le_rfl hres) with
    rfl | hr_pos
  · exact Or.inl rfl
  · right
    rcases eq_or_lt_of_le ((le_rickerZeroVarRoot_iff hk hr_pos.le).mpr hres.ge) with heq | hlt
    · exact heq
    · exact absurd ((lt_rickerZeroVarRoot_iff hk hr_pos).mp hlt) (by linarith)

private lemma log_one_add_gt_aux {t : ℝ} (ht : 0 < t) :
    t * (1 - t) / (1 + t) < Real.log (1 + t) := by
  let ψ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - u * (1 - u) / (1 + u)
  have hcont : ContinuousOn ψ (Ici 0) :=
    ContinuousOn.sub ((continuousOn_const.add continuousOn_id).log fun u hu ↦
      (by linarith [mem_Ici.mp hu] : (0 : ℝ) < 1 + u).ne')
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
        (continuousOn_const.add continuousOn_id) fun u hu ↦
        (by linarith [mem_Ici.mp hu] : (0 : ℝ) < 1 + u).ne')
  have hderiv : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt ψ ((u ^ 2 + 3 * u) / (1 + u) ^ 2) (interior (Ici (0 : ℝ))) u := by
    intro u hu; rw [interior_Ici, mem_Ioi] at hu
    have hu1 : 1 + u ≠ 0 := by linarith
    refine ((((hasDerivAt_id' u).const_add 1).log hu1).sub
      (((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).div
        ((hasDerivAt_id' u).const_add 1) hu1)).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.div_apply]; field_simp [hu1]; ring
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcont hderiv fun u hu ↦ by
    rw [interior_Ici, mem_Ioi] at hu
    have hu1 : 0 < 1 + u := by linarith
    positivity
  have h0 : ψ 0 = 0 := by dsimp only [ψ]; norm_num
  have hpos := hmono (le_refl (0 : ℝ)) ht.le ht
  rw [h0] at hpos; dsimp only [ψ] at hpos; linarith

/-- **Strict lower bound `2 < rickerZeroVarRoot k` for all `k > 0`**. -/
theorem two_lt_rickerZeroVarRoot {k : ℝ} (hk : 0 < k) : 2 < rickerZeroVarRoot k := by
  rw [lt_rickerZeroVarRoot_iff hk two_pos, rickerEquilibriumResidual_zero_var_eq]
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.exp (2 * t) - Real.exp (4 * t / (1 + t)) - 1
  have hcont : ContinuousOn φ (Ici 0) :=
    ((ContinuousOn.mul continuousOn_const (by fun_prop)).sub
      (continuous_exp.comp_continuousOn ((continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add continuousOn_id) fun u hu ↦
        (by linarith [mem_Ici.mp hu] : (0 : ℝ) < 1 + u).ne'))).sub continuousOn_const
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt φ (4 * Real.exp (2 * t) - 4 / (1 + t) ^ 2 * Real.exp (4 * t / (1 + t)))
        (interior (Ici (0 : ℝ))) t := by
    intro t ht; rw [interior_Ici, mem_Ioi] at ht
    have ht1 : 1 + t ≠ 0 := by linarith
    refine ((((((hasDerivAt_id' t).const_mul 2).exp).const_mul 2).sub
      (((hasDerivAt_id' t).const_mul 4).div ((hasDerivAt_id' t).const_add 1) ht1).exp).sub_const
      1).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp only [Pi.div_apply]; field_simp [ht1]; ring
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcont hderiv fun t ht ↦ by
    rw [interior_Ici, mem_Ioi] at ht
    have ht1 : 0 < 1 + t := by linarith
    have hlog := log_one_add_gt_aux ht
    have harg : 4 * t / (1 + t) < 2 * t + 2 * Real.log (1 + t) := by
      have hid : 4 * t / (1 + t) - 2 * t = 2 * (t * (1 - t) / (1 + t)) := by
        field_simp [ht1.ne']; ring
      linarith
    have hexp_2log : Real.exp (Real.log (1 + t) * 2) = (1 + t) ^ 2 := by
      rw [mul_comm, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log ht1]
    have hexp_lt : Real.exp (4 * t / (1 + t)) < (1 + t) ^ 2 * Real.exp (2 * t) := by
      calc Real.exp (4 * t / (1 + t)) < Real.exp (2 * t + 2 * Real.log (1 + t)) :=
            Real.exp_lt_exp.mpr harg
        _ = Real.exp (2 * t) * Real.exp (Real.log (1 + t) * 2) := by
            rw [Real.exp_add, mul_comm 2 (Real.log (1 + t))]
        _ = (1 + t) ^ 2 * Real.exp (2 * t) := by rw [hexp_2log]; ring
    have hdiv_lt := (div_lt_iff₀ (sq_pos_of_pos ht1)).mpr (by linarith :
      Real.exp (4 * t / (1 + t)) < Real.exp (2 * t) * (1 + t) ^ 2)
    linarith [show 4 / (1 + t) ^ 2 * Real.exp (4 * t / (1 + t)) =
      4 * (Real.exp (4 * t / (1 + t)) / (1 + t) ^ 2) by ring]
  have h0 : φ 0 = 0 := by dsimp only [φ]; norm_num
  have ht_pos : 0 < 1 / (k + 1) := one_div_pos.mpr (by linarith)
  have hval := hmono (le_refl (0 : ℝ)) ht_pos.le ht_pos
  rw [h0] at hval
  have heq : φ (1 / (k + 1)) = 2 * Real.exp (2 / (k + 1)) - Real.exp (2 * 2 / (k + 2)) - 1 := by
    dsimp only [φ]
    rw [show 2 * (1 / (k + 1)) = 2 / (k + 1) by ring,
      show 4 * (1 / (k + 1)) / (1 + 1 / (k + 1)) = 2 * 2 / (k + 2) by
        field_simp [(by linarith : k + 1 ≠ 0), (by linarith : k + 2 ≠ 0)]; ring]
  linarith

private lemma log_two_exp_sub_one_gt_id {u : ℝ} (hu : 0 < u) :
    u < Real.log (2 * Real.exp u - 1) := by
  have heu : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  conv_lhs => rw [← Real.log_exp u]
  exact Real.log_lt_log (Real.exp_pos u) (by linarith)

private lemma strictAntiOn_log_two_exp_sub_one_div :
    StrictAntiOn (fun u ↦ Real.log (2 * Real.exp u - 1) / u) (Ioi 0) := by
  let h : ℝ → ℝ := fun u ↦ (2 * Real.exp u - 1) * Real.log (2 * Real.exp u - 1) - 2 * u * Real.exp u
  have hh_cont : ContinuousOn h (Ici 0) :=
    ContinuousOn.sub (ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun u hu ↦ by
      simp; linarith [Real.one_le_exp (mem_Ici.mp hu)])) (by fun_prop)
  have hh_deriv : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt h (2 * Real.exp u * (Real.log (2 * Real.exp u - 1) - u))
        (interior (Ici (0 : ℝ))) u := by
    intro u hu; rw [interior_Ici, mem_Ioi] at hu
    have hpos : 0 < 2 * Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
    have hd_arg := (((hasDerivAt_id' u).exp).const_mul 2).sub_const 1
    refine ((hd_arg.mul (hd_arg.log hpos.ne')).sub
      (((hasDerivAt_id' u).const_mul 2).mul (hasDerivAt_id' u).exp)).congr_deriv (by
        field_simp [hpos.ne']; ring) |>.hasDerivWithinAt
  have hh_mono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hh_cont hh_deriv fun u hu ↦ by
    rw [interior_Ici, mem_Ioi] at hu
    exact mul_pos (mul_pos two_pos (Real.exp_pos u)) (sub_pos.mpr (log_two_exp_sub_one_gt_id hu))
  have hh0 : h 0 = 0 := by dsimp only [h]; norm_num
  have hg_cont : ContinuousOn (fun u ↦ Real.log (2 * Real.exp u - 1) / u) (Ioi 0) := fun u hu ↦
    (((continuous_const.mul continuous_exp).sub continuous_const).continuousAt.log (by
      simp; linarith [Real.one_lt_exp_iff.mpr (mem_Ioi.mp hu)])).div
      continuousAt_id (mem_Ioi.mp hu).ne' |>.continuousWithinAt
  let g' : ℝ → ℝ := fun u ↦ (2 * u * Real.exp u / (2 * Real.exp u - 1) -
    Real.log (2 * Real.exp u - 1)) / u ^ 2
  have hg_deriv : ∀ u ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt (fun x ↦ Real.log (2 * Real.exp x - 1) / x) (g' u)
        (interior (Ioi (0 : ℝ))) u := by
    intro u hu; rw [interior_Ioi, mem_Ioi] at hu
    have hpos : 0 < 2 * Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
    refine ((((((hasDerivAt_id' u).exp).const_mul 2).sub_const 1).log hpos.ne').div
      (hasDerivAt_id' u) hu.ne').congr_deriv (by
        dsimp only [g']; field_simp [hu.ne', hpos.ne']) |>.hasDerivWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) hg_cont hg_deriv fun u hu ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hu
  have hpos : 0 < 2 * Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
  have hh_pos : 0 < h u := by rw [← hh0]; exact hh_mono (le_refl (0 : ℝ)) hu.le hu
  dsimp only [g', h] at hh_pos ⊢
  exact div_neg_of_neg_of_pos (sub_lt_zero.mpr ((div_lt_iff₀ hpos).mpr (by linarith)))
    (sq_pos_of_pos hu)

private lemma sqrt_mul_log_two_sub_one_lt {z : ℝ} (hz : 1 < z) :
    Real.sqrt (2 * z - 1) * Real.log (2 * z - 1) < 2 * Real.sqrt z * Real.log z := by
  let m : ℝ → ℝ := fun x ↦ (Real.log x + 2) / Real.sqrt x
  have hm_cont : ContinuousOn m (Ici 1) :=
    ContinuousOn.div ((continuousOn_id.log fun x hx ↦
      (by linarith [mem_Ici.mp hx] : (0 : ℝ) < x).ne').add continuousOn_const)
      continuousOn_id.sqrt fun x hx ↦ (Real.sqrt_pos.mpr (by linarith [mem_Ici.mp hx])).ne'
  have hm_deriv : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt m (-Real.log x / (2 * x * Real.sqrt x)) (interior (Ici (1 : ℝ))) x := by
    intro x hx; rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    refine ((((hasDerivAt_id' x).log hx0.ne').add_const 2).div
      (Real.hasDerivAt_sqrt hx0.ne') hsq).congr_deriv (by
        field_simp [hx0.ne', hsq]; rw [Real.sq_sqrt hx0.le]; ring) |>.hasDerivWithinAt
  have hm_anti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1) hm_cont hm_deriv fun x hx ↦ by
    rw [interior_Ici, mem_Ioi] at hx
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos hx))
      (mul_pos (mul_pos two_pos (by linarith)) (Real.sqrt_pos.mpr (by linarith)))
  let ψ : ℝ → ℝ := fun x ↦
    2 * Real.sqrt x * Real.log x - Real.sqrt (2 * x - 1) * Real.log (2 * x - 1)
  have hψ_cont : ContinuousOn ψ (Ici 1) :=
    ContinuousOn.sub ((continuousOn_const.mul continuousOn_id.sqrt).mul
      (continuousOn_id.log fun x hx ↦ (by linarith [mem_Ici.mp hx] : (0 : ℝ) < x).ne'))
      (ContinuousOn.mul ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sqrt
        (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).log fun x hx ↦
          (by linarith [mem_Ici.mp hx] : 0 < 2 * x - 1).ne'))
  have hψ_deriv : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt ψ (m x - m (2 * x - 1)) (interior (Ici (1 : ℝ))) x := by
    intro x hx; rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have h2x0 : 0 < 2 * x - 1 := by linarith
    have hsq1 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hsq2 : Real.sqrt (2 * x - 1) ≠ 0 := (Real.sqrt_pos.mpr h2x0).ne'
    have hd_a : HasDerivAt (fun y ↦ 2 * Real.sqrt y * Real.log y) (m x) x := by
      refine (((Real.hasDerivAt_sqrt hx0.ne').const_mul 2).mul
        ((hasDerivAt_id' x).log hx0.ne')).congr_deriv ?_
      dsimp only [m]; field_simp [hx0.ne', hsq1]; rw [Real.sq_sqrt hx0.le]; ring
    have hlin := ((hasDerivAt_id' x).const_mul 2).sub_const 1
    have hd_b : HasDerivAt (fun y ↦ Real.sqrt (2 * y - 1) * Real.log (2 * y - 1))
        (m (2 * x - 1)) x := by
      refine (((Real.hasDerivAt_sqrt h2x0.ne').comp x hlin).mul
        (hlin.log h2x0.ne')).congr_deriv ?_
      dsimp only [m, Function.comp_apply]; field_simp [h2x0.ne', hsq2]; rw [Real.sq_sqrt h2x0.le]
      ring
    exact (hd_a.sub hd_b).hasDerivWithinAt
  have hψ_mono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1) hψ_cont hψ_deriv fun x hx ↦ by
    rw [interior_Ici, mem_Ioi] at hx
    exact sub_pos.mpr (hm_anti hx.le (by linarith : (1 : ℝ) ≤ 2 * x - 1) (by linarith))
  have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; norm_num
  have hpos := hψ_mono (le_refl (1 : ℝ)) hz.le hz
  rw [hψ1] at hpos; dsimp only [ψ] at hpos; linarith

private lemma strictAntiOn_inv_rickerZeroVarRoot_u :
    StrictAntiOn (fun u ↦ 2 / Real.log (2 * Real.exp u - 1) - 1 / u) (Ioi 0) := by
  have hcont : ContinuousOn (fun u ↦ 2 / Real.log (2 * Real.exp u - 1) - 1 / u) (Ioi 0) :=
    fun u hu ↦ ((continuousAt_const.div (((continuous_const.mul continuous_exp).sub
      continuous_const).continuousAt.log (by
        simp; linarith [Real.one_lt_exp_iff.mpr (mem_Ioi.mp hu)]))
      ((mem_Ioi.mp hu).trans (log_two_exp_sub_one_gt_id (mem_Ioi.mp hu))).ne').sub
      (continuousAt_const.div continuousAt_id (mem_Ioi.mp hu).ne')).continuousWithinAt
  let f' : ℝ → ℝ := fun u ↦ ((2 * Real.exp u - 1) * (Real.log (2 * Real.exp u - 1)) ^ 2 -
      4 * u ^ 2 * Real.exp u) /
    ((2 * Real.exp u - 1) * (Real.log (2 * Real.exp u - 1)) ^ 2 * u ^ 2)
  have hderiv : ∀ u ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt (fun x ↦ 2 / Real.log (2 * Real.exp x - 1) - 1 / x) (f' u)
        (interior (Ioi (0 : ℝ))) u := by
    intro u hu; rw [interior_Ioi, mem_Ioi] at hu
    have harg_pos : 0 < 2 * Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
    have hL_pos : 0 < Real.log (2 * Real.exp u - 1) := hu.trans (log_two_exp_sub_one_gt_id hu)
    have hd_log := (((((hasDerivAt_id' u).exp).const_mul 2).sub_const 1)).log harg_pos.ne'
    refine (((hasDerivAt_const u (2 : ℝ)).div hd_log hL_pos.ne').sub
      ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id' u) hu.ne')).congr_deriv (by
        dsimp only [f']; field_simp [hu.ne', harg_pos.ne', hL_pos.ne']; ring) |>.hasDerivWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) hcont hderiv fun u hu ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hu
  have harg_pos : 0 < 2 * Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
  have hL_pos : 0 < Real.log (2 * Real.exp u - 1) := hu.trans (log_two_exp_sub_one_gt_id hu)
  have hnn1 := mul_nonneg (Real.sqrt_nonneg (2 * Real.exp u - 1)) hL_pos.le
  have hpos2 : 0 < 2 * Real.sqrt (Real.exp u) * Real.log (Real.exp u) :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Real.exp_pos u)))
      (Real.log_pos (Real.one_lt_exp_iff.mpr hu))
  have hsq := sq_lt_sq' (by linarith) (sqrt_mul_log_two_sub_one_lt (Real.one_lt_exp_iff.mpr hu))
  rw [mul_pow, Real.sq_sqrt harg_pos.le, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos u).le,
    Real.log_exp, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  dsimp only [f']
  exact div_neg_of_neg_of_pos (by linarith)
    (mul_pos (mul_pos harg_pos (sq_pos_of_pos hL_pos)) (sq_pos_of_pos hu))

/-- **Strict decrease of `rickerZeroVarRoot k` with respect to `k` on `(0, ∞)`**: for
`0 < k₁ < k₂`, `rickerZeroVarRoot k₂ < rickerZeroVarRoot k₁`. -/
theorem strictAntiOn_rickerZeroVarRoot : StrictAntiOn rickerZeroVarRoot (Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hk₁_pos : 0 < k₁ := mem_Ioi.mp hk₁
  have hk₂_pos : 0 < k₂ := mem_Ioi.mp hk₂
  let r₁ : ℝ := rickerZeroVarRoot k₁; let r₂ : ℝ := rickerZeroVarRoot k₂
  let u₁ : ℝ := r₁ / (k₁ + 1); let u₂ : ℝ := r₂ / (k₂ + 1)
  have hr₁_pos : 0 < r₁ := rickerZeroVarRoot_pos hk₁_pos
  have hr₂_pos : 0 < r₂ := rickerZeroVarRoot_pos hk₂_pos
  have hu₁_pos : 0 < u₁ := div_pos hr₁_pos (by linarith)
  have hu₂_pos : 0 < u₂ := div_pos hr₂_pos (by linarith)
  have hlog_eq : ∀ {k r : ℝ}, 0 < k → r = rickerZeroVarRoot k →
      Real.log (2 * Real.exp (r / (k + 1)) - 1) = 2 * r / (k + 2) := by
    intro k r hk hr
    have hres := rickerEquilibriumResidual_rickerZeroVarRoot hk
    rw [← hr, rickerEquilibriumResidual_zero_var_eq] at hres
    rw [show 2 * Real.exp (r / (k + 1)) - 1 = Real.exp (2 * r / (k + 2)) by linarith, Real.log_exp]
  have hL₁ : Real.log (2 * Real.exp u₁ - 1) = 2 * r₁ / (k₁ + 2) := hlog_eq hk₁_pos rfl
  have hL₂ : Real.log (2 * Real.exp u₂ - 1) = 2 * r₂ / (k₂ + 2) := hlog_eq hk₂_pos rfl
  have hg₁ : Real.log (2 * Real.exp u₁ - 1) / u₁ = 2 * (k₁ + 1) / (k₁ + 2) := by
    rw [hL₁]; dsimp only [u₁]
    field_simp [hr₁_pos.ne', (by linarith : k₁ + 1 ≠ 0), (by linarith : k₁ + 2 ≠ 0)]
  have hg₂ : Real.log (2 * Real.exp u₂ - 1) / u₂ = 2 * (k₂ + 1) / (k₂ + 2) := by
    rw [hL₂]; dsimp only [u₂]
    field_simp [hr₂_pos.ne', (by linarith : k₂ + 1 ≠ 0), (by linarith : k₂ + 2 ≠ 0)]
  have hg_lt : Real.log (2 * Real.exp u₁ - 1) / u₁ < Real.log (2 * Real.exp u₂ - 1) / u₂ := by
    rw [hg₁, hg₂, div_lt_div_iff₀ (by linarith : 0 < k₁ + 2) (by linarith : 0 < k₂ + 2)]; nlinarith
  have hu_lt : u₂ < u₁ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hg_lt; exact lt_irrefl _ hg_lt
    · linarith [strictAntiOn_log_two_exp_sub_one_div hu₁_pos hu₂_pos hlt]
  have hinv_lt := strictAntiOn_inv_rickerZeroVarRoot_u hu₂_pos hu₁_pos hu_lt
  have hinv_eq : ∀ {k r : ℝ}, 0 < k → 0 < r → Real.log (2 * Real.exp (r / (k + 1)) - 1) =
      2 * r / (k + 2) → 2 / Real.log (2 * Real.exp (r / (k + 1)) - 1) - 1 / (r / (k + 1)) =
      1 / r := by
    intro k r hk hr hL
    rw [hL]; field_simp [hr.ne', (by linarith : k + 1 ≠ 0), (by linarith : k + 2 ≠ 0)]; ring
  dsimp only at hinv_lt
  change 2 / Real.log (2 * Real.exp (r₁ / (k₁ + 1)) - 1) - 1 / (r₁ / (k₁ + 1)) <
      2 / Real.log (2 * Real.exp (r₂ / (k₂ + 1)) - 1) - 1 / (r₂ / (k₂ + 1)) at hinv_lt
  rw [hinv_eq hk₁_pos hr₁_pos hL₁, hinv_eq hk₂_pos hr₂_pos hL₂] at hinv_lt
  exact (one_div_lt_one_div hr₁_pos hr₂_pos).mp hinv_lt

/-- **Asymptotic limit as `k → ∞`**: `rickerZeroVarRoot k → 2` as `k → ∞`. -/
theorem tendsto_rickerZeroVarRoot_atTop :
    Tendsto rickerZeroVarRoot atTop (𝓝 2) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact ha.trans (two_lt_rickerZeroVarRoot hk)
  · have hb_pos : 0 < b := lt_trans two_pos hb
    have hlead : 0 < b * (b - 2) := mul_pos hb_pos (sub_pos.mpr hb)
    let K := max 2 (max (2 * b) ((10 * b + 2 * b ^ 2 + 4 * b ^ 3 + 1) / (b * (b - 2))))
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk2_ge : (2 : ℝ) ≤ k := le_trans (le_max_left _ _) hk
    have hk_pos : 0 < k := by linarith
    have hk1 : 0 < k + 1 := by linarith
    have hk2 : 0 < k + 2 := by linarith
    have hx_nn : 0 ≤ b / (k + 1) := div_nonneg hb_pos.le hk1.le
    have hexp_x := Real.exp_bound' hx_nn ((div_le_one hk1).mpr
      (by linarith [le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)])) (n := 3)
      (by decide)
    have hupper : Real.exp (b / (k + 1)) ≤
        1 + b / (k + 1) + (b / (k + 1)) ^ 2 / 2 + (b / (k + 1)) ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp_x
      norm_num [Nat.factorial] at hexp_x; linarith [pow_nonneg hx_nn 3]
    have hsum_y := Real.sum_le_exp_of_nonneg
      (div_nonneg (by positivity) hk2.le : 0 ≤ 2 * b / (k + 2)) 3
    have hlower : 1 + 2 * b / (k + 2) + (2 * b / (k + 2)) ^ 2 / 2 ≤
        Real.exp (2 * b / (k + 2)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum_y
      norm_num [Nat.factorial] at hsum_y; linarith
    have hquad_k : 10 * b + 2 * b ^ 2 + 4 * b ^ 3 + 1 ≤ k * (b * (b - 2)) :=
      (div_le_iff₀ hlead).mp (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
    have hpoly_pos : 0 < b * (b - 2) * k ^ 2 - 6 * b * k - (4 * b + 2 * b ^ 2) -
        2 * b ^ 3 * (k + 2) ^ 2 / (k + 1) := by
      have hratio : (k + 2) ^ 2 / (k + 1) ≤ 2 * k := by rw [div_le_iff₀ hk1]; nlinarith
      have h2b3 := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * b ^ 3)
      have hk_mul := mul_le_mul_of_nonneg_right hquad_k hk_pos.le
      nlinarith [show 2 * b ^ 3 * (k + 2) ^ 2 / (k + 1) =
        2 * b ^ 3 * ((k + 2) ^ 2 / (k + 1)) by ring]
    have hid : 2 * (1 + b / (k + 1) + (b / (k + 1)) ^ 2 / 2 + (b / (k + 1)) ^ 3) -
        (1 + 2 * b / (k + 2) + (2 * b / (k + 2)) ^ 2 / 2) - 1 =
        -(b * (b - 2) * k ^ 2 - 6 * b * k - (4 * b + 2 * b ^ 2) -
          2 * b ^ 3 * (k + 2) ^ 2 / (k + 1)) / ((k + 1) ^ 2 * (k + 2) ^ 2) := by
      field_simp [hk1.ne', hk2.ne']; ring
    have hdiff_neg := hid ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr hpoly_pos)
      (by positivity : 0 < (k + 1) ^ 2 * (k + 2) ^ 2)
    rw [rickerZeroVarRoot_lt_iff hk_pos hb_pos, rickerEquilibriumResidual_zero_var_eq]; linarith

/-- **Divergence as `k → 0⁺`**: `rickerZeroVarRoot k → +∞` as `k → 0⁺`. -/
theorem tendsto_rickerZeroVarRoot_nhdsGT_zero :
    Tendsto rickerZeroVarRoot (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hcont : ContinuousAt (fun k ↦ rickerEquilibriumResidual k 0 M') 0 := by
    rw [show (fun k ↦ rickerEquilibriumResidual k 0 M') =
      fun k ↦ 2 * Real.exp (M' / (k + 1)) - Real.exp (2 * M' / (k + 2)) - 1 from
      funext fun k ↦ rickerEquilibriumResidual_zero_var_eq k M']
    have h1 : (0 : ℝ) + 1 ≠ 0 := by norm_num
    have h2 : (0 : ℝ) + 2 ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have hval0 : rickerEquilibriumResidual 0 0 M' = Real.exp M' - 1 := by
    rw [rickerEquilibriumResidual_zero_var_eq]; norm_num; ring
  have hlim : Tendsto (fun k ↦ rickerEquilibriumResidual k 0 M') (𝓝[>] 0)
      (𝓝 (Real.exp M' - 1)) := by
    rw [← hval0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Ioi_mem_nhds
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hM'_pos)))] with k hk hres
  exact (le_max_left M 1).trans ((lt_rickerZeroVarRoot_iff hk hM'_pos).mpr hres).le

/-- **Deterministic Lyapunov instability at `Var[ε] = 0`**: for every Gamma shape `k > 0`, the
carrying-capacity equilibrium `x* = 1` of the deterministic Ricker map at `r = rickerZeroVarRoot k`
is not discrete-time Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_rickerMap_rickerZeroVarRoot {k : ℝ} (hk : 0 < k) :
    ¬ Dynamics.IsDiscreteLyapunovStable (rickerMap (rickerZeroVarRoot k)) 1 :=
  not_isDiscreteLyapunovStable_rickerMap (two_lt_rickerZeroVarRoot hk)

private lemma seven_halves_le_rickerZeroVarRoot_one : 7 / 2 ≤ rickerZeroVarRoot 1 := by
  rw [le_rickerZeroVarRoot_iff one_pos (by norm_num), rickerEquilibriumResidual_zero_var_eq]
  have he1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < (2719 / 1000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_34 : (211 / 100 : ℝ) ≤ Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    norm_num [Nat.factorial] at hsum; linarith
  have hexp_74 : (573 / 100 : ℝ) ≤ Real.exp ((7 / 2 : ℝ) / (1 + 1)) := by
    rw [show Real.exp ((7 / 2 : ℝ) / (1 + 1)) = Real.exp 1 * Real.exp (3 / 4) by
      rw [← Real.exp_add]; congr 1; norm_num]
    nlinarith
  have hexp_13 : Real.exp (1 / 3) ≤ (1397 / 1000 : ℝ) := by
    have hbd := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
      (n := 4) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hbd
    norm_num [Nat.factorial] at hbd; linarith
  have hexp_73 : Real.exp (2 * (7 / 2 : ℝ) / (1 + 2)) ≤ (1033 / 100 : ℝ) := by
    rw [show Real.exp (2 * (7 / 2 : ℝ) / (1 + 2)) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 3) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num]
    have he1_sq : Real.exp 1 * Real.exp 1 ≤ (2719 / 1000 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos (1 / 3)]
  linarith

/-- For `0 < k ≤ 1`, `7 / 2 ≤ rickerZeroVarRoot k`. -/
theorem seven_halves_le_rickerZeroVarRoot_of_le_one {k : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) :
    7 / 2 ≤ rickerZeroVarRoot k :=
  seven_halves_le_rickerZeroVarRoot_one.trans
    (strictAntiOn_rickerZeroVarRoot.antitoneOn hk₀ (by norm_num : (1 : ℝ) ∈ Ioi 0) hk₁)

/-- **Li--Yorke chaos and positive topological entropy at `Var[ε] = 0` for `0 < k ≤ 1`**: whenever
`0 < k ≤ 1`, the positive equilibrium growth rate `r = rickerZeroVarRoot k` satisfies `r ≥ 7 / 2`,
so the deterministic Ricker map `rickerMap r` has cover entropy at least `(log 2) / 3` and
is Li--Yorke chaotic on `[0, R_r(1 / r)]`. -/
theorem isLiYorkeChaoticOn_rickerMap_rickerZeroVarRoot_of_le_one
    {k : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) :
    ((Real.log 2 / 3 : ℝ) : EReal) ≤
        Dynamics.coverEntropy (rickerMap (rickerZeroVarRoot k))
          (Icc 0 (rickerMap (rickerZeroVarRoot k) (1 / rickerZeroVarRoot k))) ∧
      Dynamics.IsLiYorkeChaoticOn (rickerMap (rickerZeroVarRoot k))
        (Icc 0 (rickerMap (rickerZeroVarRoot k) (1 / rickerZeroVarRoot k))) :=
  isLiYorkeChaoticOn_rickerMap (seven_halves_le_rickerZeroVarRoot_of_le_one hk₀ hk₁)

end ZeroVariance

end Papers.arxiv_2506_10724
