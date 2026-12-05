module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_11280.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2501_11280.Regularizers

/-!
# Empirical Bayes Estimator for Isotropic Ridge Regression

Exact marginal likelihood $Z_{\mathrm{ridge}}(\lambda)$, strict quasiconcavity, and empirical Bayes
estimator $\hat{\lambda}_{\mathrm{ridge}}$ under $\Phi = I_m$ (Eq. (6),
`\label{eq: empirical Bayes estimator for ridge}`, Section 2.2 of Yoshida and Watanabe,
`main.tex`).

## Main declarations

- `Papers.arxiv_2501_11280.marginalLikelihoodRidge_one_eq`: closed-form Gaussian evaluation
  $Z_{\mathrm{ridge}}(\lambda) = (2\pi)^{-m/2} (\lambda / (\lambda + 1))^{m/2}
    \exp\bigl(-\frac{\lambda}{2(\lambda + 1)}\|y\|_2^2\bigr)$ for $\Phi = I_m$ and $\lambda > 0$.
- `Papers.arxiv_2501_11280.hasDerivAt_marginalLikelihoodRidge_one`: exact first derivative with
  sign governed by $m - \lambda(\|y\|_2^2 - m)$.
- `Papers.arxiv_2501_11280.quasiconcaveOn_marginalLikelihoodRidge_one`: quasiconcavity of
  $Z_{\mathrm{ridge}}$ on $(0, \infty)$ under $\Phi = I_m$.
- `Papers.arxiv_2501_11280.eb_ridge_divergent_of_norm_le`: if $\|y\|_2 \le \sqrt{m}$ ($m \ge 1$),
  $Z_{\mathrm{ridge}}$ is strictly increasing on $(0, \infty)$ and
  $\hat{\lambda}_{\mathrm{ridge}} = \infty$ (`IsEBDivergentMax`).
- `Papers.arxiv_2501_11280.eb_ridge_unique_maximizer_of_norm_gt`: if $\|y\|_2 > \sqrt{m}$
  ($m \ge 1$), $\hat{\lambda}_{\mathrm{ridge}} = m / (\|y\|_2^2 - m)$ is the unique global maximizer
  on $(0, \infty)$ and the unique stationary point (`deriv Z_ridge λ^* = 0`).

## Source correspondence (`main.tex`)

- Eq. (6) (`\label{eq: empirical Bayes estimator for ridge}`, lines 210–218, 233–236):
  `marginalLikelihoodRidge_one_eq`, `quasiconcaveOn_marginalLikelihoodRidge_one`,
  `eb_ridge_divergent_of_norm_le`, `eb_ridge_unique_maximizer_of_norm_gt`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Closed-form evaluation of `Z_ridge` at `Φ = I_m` -/

private lemma integral_one_dim_ridge (y₀ lam : ℝ) (hlam : 0 < lam) :
    ∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * (y₀ - w) ^ 2 - (1 / 2 : ℝ) * lam * w ^ 2) =
      Real.sqrt (2 * Real.pi / (lam + 1)) *
        Real.exp (-(lam / (2 * (lam + 1))) * y₀ ^ 2) := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hsq : ∀ w : ℝ,
      -(1 / 2 : ℝ) * (y₀ - w) ^ 2 - (1 / 2 : ℝ) * lam * w ^ 2 =
        -(lam / (2 * (lam + 1))) * y₀ ^ 2 +
          -((lam + 1) / 2) * (w - y₀ / (lam + 1)) ^ 2 := fun w ↦ by
    field_simp [hlam1.ne']
    ring
  have heq : (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (y₀ - w) ^ 2 - (1 / 2 : ℝ) * lam * w ^ 2)) =
      fun w : ℝ ↦ Real.exp (-(lam / (2 * (lam + 1))) * y₀ ^ 2) *
        Real.exp (-((lam + 1) / 2) * (w + (-y₀ / (lam + 1))) ^ 2) := by
    ext w
    rw [hsq w, Real.exp_add]
    congr 2
    ring
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ Real.exp (-((lam + 1) / 2) * u ^ 2)) (-y₀ / (lam + 1))
  rw [heq, MeasureTheory.integral_const_mul, hshift, integral_gaussian ((lam + 1) / 2)]
  have hdiv : Real.pi / ((lam + 1) / 2) = 2 * Real.pi / (lam + 1) := by
    field_simp [hlam1.ne']
  rw [hdiv, mul_comm]

/-- Closed-form Gaussian evaluation of the marginal likelihood `Z_ridge(λ)` under `Φ = I_m` and
`λ > 0`:
`Z_ridge(λ) = (2π)^(-m/2) * (λ / (λ + 1))^(m/2) * exp (-(λ / (2 * (λ + 1))) * ‖y‖_2^2)`. -/
theorem marginalLikelihoodRidge_one_eq {m : ℕ} (y : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 < lam) :
    marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) lam =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * (lam / (lam + 1)) ^ ((m : ℝ) / 2) *
        Real.exp (-(lam / (2 * (lam + 1))) * ‖y‖ ^ 2) := by
  have hlam1 : 0 < lam + 1 := by linarith
  rw [marginalLikelihoodRidge_def, marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss,
    priorNormConst_eq_rpow_mul (isHomogeneousReg_ridgeReg m) hlam, priorNormConst_ridgeReg_one]
  have h_int : (∫ w : EuclideanSpace ℝ (Fin m),
        Real.exp (-mapLoss y (1 : Matrix (Fin m) (Fin m) ℝ) ridgeReg lam w)) =
      (2 * Real.pi / (lam + 1)) ^ ((m : ℝ) / 2) *
        Real.exp (-(lam / (2 * (lam + 1))) * ‖y‖ ^ 2) := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
    have heq : (fun x : Fin m → ℝ ↦
        Real.exp (-mapLoss y (1 : Matrix (Fin m) (Fin m) ℝ) ridgeReg lam
          ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x))) =
        fun x : Fin m → ℝ ↦ ∏ i : Fin m,
          Real.exp (-(1 / 2 : ℝ) * (y.ofLp i - x i) ^ 2 - (1 / 2 : ℝ) * lam * (x i) ^ 2) := by
      ext x
      have hid : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ)
          (MeasurableEquiv.toLp 2 (Fin m → ℝ) x) = MeasurableEquiv.toLp 2 (Fin m → ℝ) x := by
        ext i
        simp [Matrix.toEuclideanLin]
      simp only [MeasurableEquiv.symm_symm, ← Real.exp_sum, mapLoss_def, ridgeReg_def, hid]
      congr 1
      simp only [PiLp.norm_sq_eq_of_L2, MeasurableEquiv.coe_toLp, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (i : Fin m) (u : ℝ) ↦
        Real.exp (-(1 / 2 : ℝ) * (y.ofLp i - u) ^ 2 - (1 / 2 : ℝ) * lam * u ^ 2))]
    simp_rw [integral_one_dim_ridge _ lam hlam, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, ← Real.exp_sum]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
      congr 1
      ring
    · congr 1
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
  rw [h_int]
  have h_pref : (2 * Real.pi) ^ (-(m : ℝ) / 2) /
      (lam ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2)) *
      (2 * Real.pi / (lam + 1)) ^ ((m : ℝ) / 2) =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * (lam / (lam + 1)) ^ ((m : ℝ) / 2) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h_div_rpow : (2 * Real.pi / (lam + 1)) ^ ((m : ℝ) / 2) =
        (2 * Real.pi) ^ ((m : ℝ) / 2) / (lam + 1) ^ ((m : ℝ) / 2) :=
      Real.div_rpow h2pi_pos.le hlam1.le _
    have h_lam_rpow : (lam / (lam + 1)) ^ ((m : ℝ) / 2) =
        lam ^ ((m : ℝ) / 2) / (lam + 1) ^ ((m : ℝ) / 2) :=
      Real.div_rpow hlam.le hlam1.le _
    have h_inv_lam : (lam ^ (-(m : ℝ) / 2))⁻¹ = lam ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_neg hlam.le]
      congr 1
      ring
    have h2pi_ne : (2 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi_pos _).ne'
    rw [h_div_rpow, h_lam_rpow]
    calc
      (2 * Real.pi) ^ (-(m : ℝ) / 2) / (lam ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2)) *
          ((2 * Real.pi) ^ ((m : ℝ) / 2) / (lam + 1) ^ ((m : ℝ) / 2))
          = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
              ((lam ^ (-(m : ℝ) / 2))⁻¹ / (lam + 1) ^ ((m : ℝ) / 2)) *
              ((2 * Real.pi) ^ ((m : ℝ) / 2) / (2 * Real.pi) ^ ((m : ℝ) / 2)) := by ring
      _ = (2 * Real.pi) ^ (-(m : ℝ) / 2) * (lam ^ ((m : ℝ) / 2) / (lam + 1) ^ ((m : ℝ) / 2)) := by
          rw [div_self h2pi_ne, mul_one, h_inv_lam]
  rw [← mul_assoc, h_pref]

/-! ### Derivative, quasiconcavity, and Eq. (6) characterization -/

/-- Exact derivative of `Z_ridge(λ)` on `(0, ∞)` under `Φ = I_m`:
`Z_ridge'(λ) = Z_ridge(λ) * (m - λ * (‖y‖_2^2 - m)) / (2 * λ * (λ + 1)^2)`. -/
theorem hasDerivAt_marginalLikelihoodRidge_one {m : ℕ} (y : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ))
      (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) lam *
        (((m : ℝ) - lam * (‖y‖ ^ 2 - (m : ℝ))) / (2 * lam * (lam + 1) ^ 2))) lam := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hquot_pos : 0 < lam / (lam + 1) := div_pos hlam hlam1
  let g : ℝ → ℝ := fun t ↦
    (2 * Real.pi) ^ (-(m : ℝ) / 2) * (t / (t + 1)) ^ ((m : ℝ) / 2) *
      Real.exp (-(t / (2 * (t + 1))) * ‖y‖ ^ 2)
  have heq : marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) =ᶠ[𝓝 lam] g := by
    filter_upwards [eventually_gt_nhds hlam] with t ht
    exact marginalLikelihoodRidge_one_eq y ht
  have hd_rat : HasDerivAt (fun t : ℝ ↦ t / (t + 1)) (1 / (lam + 1) ^ 2) lam := by
    have h : HasDerivAt (fun t : ℝ ↦ t / (t + 1))
        ((1 * (lam + 1) - lam * (1 + 0)) / (lam + 1) ^ 2) lam :=
      (hasDerivAt_id lam).div ((hasDerivAt_id lam).add (hasDerivAt_const lam 1)) hlam1.ne'
    exact h.congr_deriv (by ring)
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ (t / (t + 1)) ^ ((m : ℝ) / 2))
      ((lam / (lam + 1)) ^ ((m : ℝ) / 2 - 1) * (((m : ℝ) / 2) * (1 / (lam + 1) ^ 2))) lam :=
    (hd_rat.rpow_const (Or.inl hquot_pos.ne')).congr_deriv (by ring)
  have hd_exp_arg : HasDerivAt (fun t : ℝ ↦ -(t / (2 * (t + 1))) * ‖y‖ ^ 2)
      (-(1 / (2 * (lam + 1) ^ 2)) * ‖y‖ ^ 2) lam := by
    have h1 : (fun t : ℝ ↦ -(t / (2 * (t + 1))) * ‖y‖ ^ 2) =
        fun t : ℝ ↦ (t / (t + 1)) * (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
      ext t
      rw [← div_div]
      ring
    rw [h1]
    refine (hd_rat.mul_const _).congr_deriv ?_
    rw [show (1 : ℝ) / (2 * (lam + 1) ^ 2) = (1 / (lam + 1) ^ 2) / 2 by rw [div_div, mul_comm]]
    ring
  have hd_g : HasDerivAt g
      (g lam * (((m : ℝ) - lam * (‖y‖ ^ 2 - (m : ℝ))) / (2 * lam * (lam + 1) ^ 2))) lam := by
    have hprod := (hd_rpow.const_mul ((2 * Real.pi) ^ (-(m : ℝ) / 2))).mul hd_exp_arg.exp
    refine hprod.congr_deriv ?_
    have hrpow_split : (lam / (lam + 1)) ^ ((m : ℝ) / 2 - 1) =
        (lam / (lam + 1)) ^ ((m : ℝ) / 2) * ((lam + 1) / lam) := by
      rw [Real.rpow_sub hquot_pos, Real.rpow_one, div_eq_mul_inv, inv_div]
    dsimp only [g]
    rw [hrpow_split]
    field_simp [hlam.ne', hlam1.ne']
    ring
  rw [marginalLikelihoodRidge_one_eq y hlam]
  exact hd_g.congr_of_eventuallyEq heq

/-- Limit of `Z_ridge(λ)` as `λ → +∞` under `Φ = I_m`:
`lim_{λ → ∞} Z_ridge(λ) = (2π)^(-m/2) * exp (-‖y‖_2^2 / 2)`. -/
theorem tendsto_marginalLikelihoodRidge_one_atTop {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) atTop
      (𝓝 ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2))) := by
  have hrat : Tendsto (fun lam : ℝ ↦ lam / (lam + 1)) atTop (𝓝 1) := by
    have heq : ∀ᶠ lam : ℝ in atTop, lam / (lam + 1) = 1 / (1 + 1 / lam) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [hlam.ne', (by linarith : lam + 1 ≠ 0)]
    have ht : Tendsto (fun lam : ℝ ↦ 1 / (1 + 1 / lam)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    rw [add_zero, div_one] at ht
    exact ht.congr' (EventuallyEq.symm heq)
  have hrpow : Tendsto (fun lam : ℝ ↦ (lam / (lam + 1)) ^ ((m : ℝ) / 2)) atTop (𝓝 1) := by
    have ht := (Real.continuousAt_rpow_const 1 ((m : ℝ) / 2) (Or.inl one_ne_zero)).tendsto.comp hrat
    rw [Real.one_rpow] at ht
    exact ht
  have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam / (2 * (lam + 1))) * ‖y‖ ^ 2)) atTop
      (𝓝 (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2))) := by
    have ht : Tendsto (fun lam : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (lam / (lam + 1)) * ‖y‖ ^ 2))
        atTop (𝓝 (Real.exp (-(1 / 2 : ℝ) * 1 * ‖y‖ ^ 2))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul hrat).mul tendsto_const_nhds)
    rw [mul_one] at ht
    refine ht.congr fun lam ↦ ?_
    congr 1
    rw [show lam / (2 * (lam + 1)) = (lam / (lam + 1)) / 2 by rw [div_div, mul_comm]]
    ring
  have hprod := (tendsto_const_nhds (x := (2 * Real.pi) ^ (-(m : ℝ) / 2)).mul hrpow).mul hexp
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (marginalLikelihoodRidge_one_eq y hlam).symm

/-- Eq. (6), ARD branch (`‖y‖_2 ≤ √m`, `m ≥ 1`): `Z_ridge` is strictly increasing on `(0, ∞)` and
its empirical Bayes maximizer diverges (`IsEBDivergentMax`). -/
theorem eb_ridge_divergent_of_norm_le {m : ℕ} (hm : 0 < m) (y : EuclideanSpace ℝ (Fin m))
    (hy : ‖y‖ ≤ Real.sqrt (m : ℝ)) :
    StrictMonoOn (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) (Ioi 0) ∧
      IsEBDivergentMax (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hy_sq : ‖y‖ ^ 2 ≤ (m : ℝ) := by
    have h1 : ‖y‖ ^ 2 ≤ Real.sqrt (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg y) hy 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg m)] at h1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hderiv_pos : ∀ lam ∈ Ioi (0 : ℝ),
      0 < deriv (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) lam := by
    intro lam hlam
    have hlam_pos : 0 < lam := hlam
    rw [(hasDerivAt_marginalLikelihoodRidge_one y hlam_pos).deriv]
    have hZ_pos : 0 < marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) lam := by
      rw [marginalLikelihoodRidge_def]
      exact (isHomogeneousReg_ridgeReg m).marginalLikelihood_pos y 1 hlam_pos
    have hnum_pos : 0 < (m : ℝ) - lam * (‖y‖ ^ 2 - (m : ℝ)) := by
      have hnonpos : lam * (‖y‖ ^ 2 - (m : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith)
      linarith
    exact mul_pos hZ_pos (div_pos hnum_pos (by positivity))
  have hcont : ContinuousOn (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) (Ioi 0) :=
    fun lam hlam ↦
      (hasDerivAt_marginalLikelihoodRidge_one y
        hlam).differentiableAt.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun lam hlam ↦ by
      rw [interior_Ioi] at hlam
      exact hderiv_pos lam hlam
  refine ⟨hmono, isEBDivergentMax_iff.mpr
    ⟨(2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2),
      tendsto_marginalLikelihoodRidge_one_atTop y, fun lam hlam ↦ ?_⟩⟩
  have hlt : marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) lam <
      marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) (lam + 1) :=
    hmono hlam (by linarith : 0 < lam + 1) (by linarith)
  have hle : marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) (lam + 1) ≤
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    refine ge_of_tendsto (tendsto_marginalLikelihoodRidge_one_atTop y) ?_
    filter_upwards [eventually_ge_atTop (lam + 1)] with t ht
    exact hmono.monotoneOn (by linarith : (0 : ℝ) < lam + 1) (by linarith : (0 : ℝ) < t) ht
  exact hlt.trans_le hle

/-- Eq. (6), finite maximizer branch (`‖y‖_2 > √m`, `m ≥ 1`): `λ̂_ridge = m / (‖y‖_2^2 - m)` is the
unique global maximizer of `Z_ridge` on `(0, ∞)` and the unique root of `deriv Z_ridge = 0` on
`(0, ∞)`. -/
theorem eb_ridge_unique_maximizer_of_norm_gt {m : ℕ} (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin m)) (hy : Real.sqrt (m : ℝ) < ‖y‖) :
    let lamStar := (m : ℝ) / (‖y‖ ^ 2 - (m : ℝ))
    IsEBUniqueMaximizer (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) lamStar ∧
      (∀ lam > 0,
        deriv (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) lam = 0 ↔
          lam = lamStar) := by
  intro lamStar
  have hy_sq : (m : ℝ) < ‖y‖ ^ 2 := by
    have h1 : Real.sqrt (m : ℝ) ^ 2 < ‖y‖ ^ 2 :=
      pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (Nat.cast_nonneg m)] at h1
  have hdiff_pos : 0 < ‖y‖ ^ 2 - (m : ℝ) := sub_pos.mpr hy_sq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstar_pos : 0 < lamStar := div_pos hm_pos hdiff_pos
  let Z := marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)
  have hcont : ContinuousOn Z (Ioi 0) := fun lam hlam ↦
    (hasDerivAt_marginalLikelihoodRidge_one y hlam).differentiableAt.continuousAt.continuousWithinAt
  have hmono_left : StrictMonoOn Z (Ioc 0 lamStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 lamStar)
      (hcont.mono Ioc_subset_Ioi_self) fun lam hlam ↦ ?_
    rw [interior_Ioc] at hlam
    rcases hlam with ⟨hlam0, hlam_lt⟩
    rw [(hasDerivAt_marginalLikelihoodRidge_one y hlam0).deriv]
    have hZ_pos : 0 < Z lam := by
      dsimp only [Z]
      rw [marginalLikelihoodRidge_def]
      exact (isHomogeneousReg_ridgeReg m).marginalLikelihood_pos y 1 hlam0
    have hnum_pos : 0 < (m : ℝ) - lam * (‖y‖ ^ 2 - (m : ℝ)) := by
      have hmul : lam * (‖y‖ ^ 2 - (m : ℝ)) < (m : ℝ) := (lt_div_iff₀ hdiff_pos).mp hlam_lt
      linarith
    exact mul_pos hZ_pos (div_pos hnum_pos (by positivity))
  have hanti_right : StrictAntiOn Z (Ici lamStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici lamStar)
      (hcont.mono (Ici_subset_Ioi.mpr hstar_pos)) fun lam hlam ↦ ?_
    rw [interior_Ici] at hlam
    have hlam0 : 0 < lam := hstar_pos.trans hlam
    rw [(hasDerivAt_marginalLikelihoodRidge_one y hlam0).deriv]
    have hZ_pos : 0 < Z lam := by
      dsimp only [Z]
      rw [marginalLikelihoodRidge_def]
      exact (isHomogeneousReg_ridgeReg m).marginalLikelihood_pos y 1 hlam0
    have hnum_neg : (m : ℝ) - lam * (‖y‖ ^ 2 - (m : ℝ)) < 0 := by
      have hmul : (m : ℝ) < lam * (‖y‖ ^ 2 - (m : ℝ)) := (div_lt_iff₀ hdiff_pos).mp hlam
      linarith
    exact mul_neg_of_pos_of_neg hZ_pos (div_neg_of_neg_of_pos hnum_neg (by positivity))
  refine ⟨isEBUniqueMaximizer_iff.mpr ⟨hstar_pos, fun lam hlam ↦ ?_, fun lam hlam hge ↦ ?_⟩,
    fun lam hlam ↦ ?_⟩
  · rcases le_or_gt lam lamStar with hle | hgt
    · exact hmono_left.monotoneOn ⟨hlam, hle⟩ ⟨hstar_pos, le_rfl⟩ hle
    · exact hanti_right.antitoneOn (le_refl lamStar) hgt.le hgt.le
  · rcases lt_trichotomy lam lamStar with hlt | heq | hgt
    · exact absurd (hmono_left ⟨hlam, hlt.le⟩ ⟨hstar_pos, le_rfl⟩ hlt) hge.not_gt
    · exact heq
    · exact absurd (hanti_right (le_refl lamStar) hgt.le hgt) hge.not_gt
  · rw [(hasDerivAt_marginalLikelihoodRidge_one y hlam).deriv]
    have hZ_ne : marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ) lam ≠ 0 := by
      rw [marginalLikelihoodRidge_def]
      exact ((isHomogeneousReg_ridgeReg m).marginalLikelihood_pos y 1 hlam).ne'
    have hden_ne : 2 * lam * (lam + 1) ^ 2 ≠ 0 := by positivity
    rw [mul_eq_zero, div_eq_zero_iff]
    simp only [hZ_ne, hden_ne, false_or, or_false, sub_eq_zero]
    constructor
    · intro h
      dsimp only [lamStar]
      exact ((eq_div_iff hdiff_pos.ne').mpr h.symm)
    · rintro rfl
      dsimp only [lamStar]
      exact (div_mul_cancel₀ _ hdiff_pos.ne').symm

/-- Reusable unimodality-to-quasiconcavity criterion on `(0, ∞)`: a function monotone on
`(0, s]` and antitone on `[s, ∞)` is quasiconcave on `(0, ∞)`. -/
theorem quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn {f : ℝ → ℝ} {s : ℝ}
    (hmono : MonotoneOn f (Ioc 0 s)) (hanti : AntitoneOn f (Ici s)) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_Ioi 0, fun x hx z hz a b ha hb hab ↦ ?_⟩
  set u := a • x + b • z
  have hu_pos : 0 < u := convex_Ioi 0 hx hz ha hb hab
  have hu_eq : u = a * x + b * z := rfl
  have hmin : min x z ≤ u := by
    have h1 : a * min x z + b * min x z ≤ a * x + b * z :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left x z) ha)
        (mul_le_mul_of_nonneg_left (min_le_right x z) hb)
    have h2 : a * min x z + b * min x z = min x z := by
      calc
        a * min x z + b * min x z = (a + b) * min x z := by ring
        _ = min x z := by rw [hab, one_mul]
    linarith
  have hmax : u ≤ max x z := by
    have h1 : a * x + b * z ≤ a * max x z + b * max x z :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left x z) ha)
        (mul_le_mul_of_nonneg_left (le_max_right x z) hb)
    have h2 : a * max x z + b * max x z = max x z := by
      calc
        a * max x z + b * max x z = (a + b) * max x z := by ring
        _ = max x z := by rw [hab, one_mul]
    linarith
  rcases le_or_gt u s with hu_le | hu_gt
  · have hmin_pos : 0 < min x z := lt_min hx hz
    have hZ_le : f (min x z) ≤ f u := hmono ⟨hmin_pos, hmin.trans hu_le⟩ ⟨hu_pos, hu_le⟩ hmin
    rcases min_cases x z with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
    · exact (min_le_left (f x) (f z)).trans (h_eq ▸ hZ_le)
    · exact (min_le_right (f x) (f z)).trans (h_eq ▸ hZ_le)
  · have hZ_le : f (max x z) ≤ f u := hanti hu_gt.le (hu_gt.le.trans hmax) hmax
    rcases max_cases x z with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
    · exact (min_le_left (f x) (f z)).trans (h_eq ▸ hZ_le)
    · exact (min_le_right (f x) (f z)).trans (h_eq ▸ hZ_le)

/-- Quasiconcavity of `Z_ridge` on `(0, ∞)` under `Φ = I_m` (Section 2.2, line 235). -/
theorem quasiconcaveOn_marginalLikelihoodRidge_one {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ))
      (marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hconst : EqOn (marginalLikelihoodRidge y (1 : Matrix (Fin 0) (Fin 0) ℝ))
        (fun _ ↦ 1) (Ioi 0) := by
      intro lam hlam
      rw [marginalLikelihoodRidge_one_eq y hlam]
      simp [Subsingleton.elim y 0]
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_Ioi 0, fun x hx z hz a b ha hb hab ↦ ?_⟩
    have hmem : a • x + b • z ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hz ha hb hab
    rw [hconst hx, hconst hz, hconst hmem]
    simp
  · rcases le_or_gt ‖y‖ (Real.sqrt (m : ℝ)) with hy | hy
    · exact (eb_ridge_divergent_of_norm_le hm y hy).1.monotoneOn.quasiconcaveOn (convex_Ioi 0)
    · set lamStar := (m : ℝ) / (‖y‖ ^ 2 - (m : ℝ))
      have hy_sq : (m : ℝ) < ‖y‖ ^ 2 := by
        have h1 : Real.sqrt (m : ℝ) ^ 2 < ‖y‖ ^ 2 :=
          pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (Nat.cast_nonneg m)] at h1
      have hdiff_pos : 0 < ‖y‖ ^ 2 - (m : ℝ) := sub_pos.mpr hy_sq
      have hstar_pos : 0 < lamStar := div_pos (Nat.cast_pos.mpr hm) hdiff_pos
      let Z := marginalLikelihoodRidge y (1 : Matrix (Fin m) (Fin m) ℝ)
      have hcont : ContinuousOn Z (Ioi 0) := fun lam hlam ↦
        (hasDerivAt_marginalLikelihoodRidge_one y
          hlam).differentiableAt.continuousAt.continuousWithinAt
      have hmono : MonotoneOn Z (Ioc 0 lamStar) := by
        refine (strictMonoOn_of_deriv_pos (convex_Ioc 0 lamStar)
          (hcont.mono Ioc_subset_Ioi_self) fun lam hlam ↦ ?_).monotoneOn
        rw [interior_Ioc] at hlam
        have hlam0 : 0 < lam := hlam.1
        rw [(hasDerivAt_marginalLikelihoodRidge_one y hlam0).deriv]
        have hZ_pos : 0 < Z lam := by
          dsimp only [Z]
          rw [marginalLikelihoodRidge_def]
          exact (isHomogeneousReg_ridgeReg m).marginalLikelihood_pos y 1 hlam0
        have hmul : lam * (‖y‖ ^ 2 - (m : ℝ)) < (m : ℝ) := (lt_div_iff₀ hdiff_pos).mp hlam.2
        exact mul_pos hZ_pos (div_pos (by linarith) (by positivity))
      have hanti : AntitoneOn Z (Ici lamStar) := by
        refine (strictAntiOn_of_deriv_neg (convex_Ici lamStar)
          (hcont.mono (Ici_subset_Ioi.mpr hstar_pos)) fun lam hlam ↦ ?_).antitoneOn
        rw [interior_Ici] at hlam
        have hlam0 : 0 < lam := hstar_pos.trans hlam
        rw [(hasDerivAt_marginalLikelihoodRidge_one y hlam0).deriv]
        have hZ_pos : 0 < Z lam := by
          dsimp only [Z]
          rw [marginalLikelihoodRidge_def]
          exact (isHomogeneousReg_ridgeReg m).marginalLikelihood_pos y 1 hlam0
        have hmul : (m : ℝ) < lam * (‖y‖ ^ 2 - (m : ℝ)) := (div_lt_iff₀ hdiff_pos).mp hlam
        exact mul_neg_of_pos_of_neg hZ_pos (div_neg_of_neg_of_pos (by linarith) (by positivity))
      exact quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn hmono hanti

end Papers.arxiv_2501_11280

end
