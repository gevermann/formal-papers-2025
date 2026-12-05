module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_2507_17697.LinearModelConsistency

import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Rescaled Variances and Dirac Collapse in the Linear Model

This module formalizes the rescaled variance convergence and variational Dirac collapse in the
two-parameter linear Gaussian model with unknown log-variance from Janis Keck, *Frequentist
Asymptotics of Variational Laplace* (`arXiv:2507.17697`):

1. **Rescaled variances**: convergence in probability $n \sigma_\theta^{(n)} \to
   e^{\lambda_0} / a^2$ and $n \sigma_\lambda^{(n)} \to 2$ (matching
   $\mathcal{I}(\theta_0, \lambda_0)^{-1}$ entrywise).
2. **Dirac collapse**: weak convergence of deterministic variational Gaussians to
   $\delta_{(\theta_0, \lambda_0)}$ via Lévy's continuity theorem, and convergence in probability
   of bounded continuous expectations under the random variational Gaussian.

## Main declarations

* `Papers.arxiv_2507_17697.linear_vl_rescaled_sigmaTheta_tendsto`,
  `Papers.arxiv_2507_17697.linear_vl_rescaled_sigmaLambda_tendsto`,
  `Papers.arxiv_2507_17697.linear_vl_rescaled_cov_entry_tendsto`: rescaled variance limits
  matching $\mathcal{I}(\theta_0, \lambda_0)^{-1}$.
* `Papers.arxiv_2507_17697.linear_vl_variational_tendsto_dirac`,
  `Papers.arxiv_2507_17697.linear_vl_variational_integral_bcf_isLittleOP`: deterministic and
  probabilistic Dirac collapse of variational Gaussian distributions.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):

* Variational Dirac limit and rescaled variances, `\label{sigmaconv}` (L943–952, L1825–1838):
  `linear_vl_variational_tendsto_dirac`, `linear_vl_variational_integral_bcf_isLittleOP`,
  `linear_vl_rescaled_sigmaTheta_tendsto`, `linear_vl_rescaled_sigmaLambda_tendsto`,
  `linear_vl_rescaled_cov_entry_tendsto`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 3. Rescaled Variances and Dirac Collapse of Variational Densities (L945–952, L1825–1838) -/

section RescaledVariancesAndDirac

section RescaledVariances

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {fp : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

/-- Rescaled $\theta$-variance limit (Eq. L951, L1828):
$n \sigma_\theta^{(n)} - e^{\lambda_0} / a^2 = o_P(1)$. -/
theorem linear_vl_rescaled_sigmaTheta_tendsto (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ (n : ℝ) * (fp n ω).2.1 - Real.exp lam₀ / a ^ 2) := by
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  have hexp_cons : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) - Real.exp lam₀) :=
    isLittleOP_sub_of_continuousAt Real.continuous_exp.continuousAt
      (linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp)
  have hexp_div : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) / (n : ℝ)) :=
    isLittleOP_div_nat_of_isBigOP (isBigOP_of_isLittleOP_sub_const hexp_cons)
  have hnum : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) * s_θ ^ 2 - Real.exp lam₀ * s_θ ^ 2) :=
    (hexp_cons.const_mul (s_θ ^ 2)).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hden : IsLittleOP P (fun n ω ↦
      (a ^ 2 * s_θ ^ 2 + Real.exp (μ_lam n ω) / (n : ℝ)) - a ^ 2 * s_θ ^ 2) :=
    hexp_div.congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hden_ne : a ^ 2 * s_θ ^ 2 ≠ 0 := by positivity
  have hquot := isLittleOP_div_sub_div hden_ne hnum hden
  have hlim : Real.exp lam₀ * s_θ ^ 2 / (a ^ 2 * s_θ ^ 2) = Real.exp lam₀ / a ^ 2 := by
    field_simp [hs_θ.ne', ha]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have h2 : (fp n ω).2.1 = linearUpdateSigmaTheta a s_θ n (μ_lam n ω) :=
    ((isLinearVLFixedPoint_iff ..).mp hfp').2.1
  rw [h2, linearUpdateSigmaTheta_def]
  have hden1 : 0 < a ^ 2 * s_θ ^ 2 + Real.exp (μ_lam n ω) / (n : ℝ) := by positivity
  have hden2 : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (μ_lam n ω) := by positivity
  field_simp [hn_pos.ne', hden1.ne', hden2.ne']

/-- Rescaled $\lambda$-variance limit (Eq. L951, `\label{sigmaconv}` L1834):
$n \sigma_\lambda^{(n)} - 2 = o_P(1)$. -/
theorem linear_vl_rescaled_sigmaLambda_tendsto (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ (n : ℝ) * (fp n ω).2.2.2 - 2) := by
  let μ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).1
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  have hexp_cons : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) - Real.exp lam₀) :=
    isLittleOP_sub_of_continuousAt Real.continuous_exp.continuousAt
      (linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp)
  have hexp_div : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) / (n : ℝ)) :=
    isLittleOP_div_nat_of_isBigOP (isBigOP_of_isLittleOP_sub_const hexp_cons)
  have hnum : IsLittleOP P (fun n ω ↦
      2 * Real.exp (μ_lam n ω) * s_lam ^ 2 - 2 * Real.exp lam₀ * s_lam ^ 2) :=
    (hexp_cons.const_mul (2 * s_lam ^ 2)).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hS_op := linear_vl_residualSqMean_isLittleOP ha hs_θ hs_lam hindep hlaw hfp
  have hden : IsLittleOP P (fun n ω ↦
      ((∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) * s_lam ^ 2 +
        2 * Real.exp (μ_lam n ω) / (n : ℝ)) - Real.exp lam₀ * s_lam ^ 2) := by
    refine ((hS_op.const_mul (s_lam ^ 2)).add (hexp_div.const_mul 2)).congr'
      (Eventually.of_forall fun _ ↦ ?_)
    funext ω; dsimp [μ_θ]; ring
  have hden_ne : Real.exp lam₀ * s_lam ^ 2 ≠ 0 := by positivity
  have hquot := isLittleOP_div_sub_div hden_ne hnum hden
  have hlim : 2 * Real.exp lam₀ * s_lam ^ 2 / (Real.exp lam₀ * s_lam ^ 2) = 2 := by
    field_simp [(Real.exp_pos lam₀).ne', hs_lam.ne']
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have h4 : (fp n ω).2.2.2 = linearUpdateSigmaLambda a s_lam n (fun i ↦ y i ω)
      (μ_θ n ω) (μ_lam n ω) := ((isLinearVLFixedPoint_iff ..).mp hfp').2.2.2
  rw [h4, linearUpdateSigmaLambda_def]
  have hS_nn : 0 ≤ ∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden1 : 0 < (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) * s_lam ^ 2 +
      2 * Real.exp (μ_lam n ω) / (n : ℝ) := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) * s_lam ^ 2 := by
      positivity
    have : 0 < 2 * Real.exp (μ_lam n ω) / (n : ℝ) := by positivity
    linarith
  have hden2 : 0 < (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) * s_lam ^ 2 +
      2 * Real.exp (μ_lam n ω) := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) * s_lam ^ 2 := by positivity
    linarith [Real.exp_pos (μ_lam n ω)]
  field_simp [hn_pos.ne', hden1.ne', hden2.ne']

/-- Entrywise rescaled variational covariance convergence (Eq. L950–952):
$n \mathrm{diag}(\sigma_\theta^{(n)}, \sigma_\lambda^{(n)}) - \mathcal{I}(\theta_0,
\lambda_0)^{-1} = o_P(1)$ entrywise. -/
theorem linear_vl_rescaled_cov_entry_tendsto (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    (i j : Fin 2) :
    IsLittleOP P (fun n ω ↦
      ((n : ℝ) • Matrix.diagonal ![(fp n ω).2.1, (fp n ω).2.2.2]) i j -
        linearFisherInfoInv a lam₀ i j) := by
  rw [linearFisherInfoInv_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      sub_zero]
  · exact linear_vl_rescaled_sigmaTheta_tendsto ha hs_θ hs_lam hindep hlaw hfp
  · exact isLittleOP_const tendsto_const_nhds
  · exact isLittleOP_const tendsto_const_nhds
  · exact linear_vl_rescaled_sigmaLambda_tendsto ha hs_θ hs_lam hindep hlaw hfp

end RescaledVariances

private lemma posSemidef_diagonal_pair {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    (Matrix.diagonal ![s₁, s₂]).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> [exact hs₁; exact hs₂]

/-- Deterministic Dirac collapse of variational Gaussians (Eq. L945): if
$(\mu_\theta^{(n)}, \sigma_\theta^{(n)}, \mu_\lambda^{(n)}, \sigma_\lambda^{(n)}) \to
(\theta_0, 0, \lambda_0, 0)$ with $\sigma_\theta^{(n)}, \sigma_\lambda^{(n)} \ge 0$, then
$\mathcal{N}((\mu_\theta^{(n)}, \mu_\lambda^{(n)}), \mathrm{diag}(\sigma_\theta^{(n)},
\sigma_\lambda^{(n)}))$ converges weakly in `ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))` to
$\delta_{(\theta_0, \lambda_0)}$ via Lévy's continuity theorem. -/
theorem linear_vl_variational_tendsto_dirac {μ_θ σ_θ μ_lam σ_lam : ℕ → ℝ} {θ₀ lam₀ : ℝ}
    (hμ_θ : Tendsto μ_θ atTop (𝓝 θ₀)) (hσ_θ : Tendsto σ_θ atTop (𝓝 0))
    (hμ_lam : Tendsto μ_lam atTop (𝓝 lam₀)) (hσ_lam : Tendsto σ_lam atTop (𝓝 0))
    (hσ_θ_nn : ∀ n, 0 ≤ σ_θ n) (hσ_lam_nn : ∀ n, 0 ≤ σ_lam n) :
    Tendsto
      (fun n ↦ (multivariateGaussian (WithLp.toLp 2 ![μ_θ n, μ_lam n])
        (Matrix.diagonal ![σ_θ n, σ_lam n])).toProbabilityMeasure)
      atTop
      (𝓝 (Measure.dirac (WithLp.toLp 2 ![θ₀, lam₀])).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hchar_n (n : ℕ) :
      charFun (multivariateGaussian (WithLp.toLp 2 ![μ_θ n, μ_lam n])
          (Matrix.diagonal ![σ_θ n, σ_lam n])) t =
        Complex.exp (↑(t 0 * μ_θ n + t 1 * μ_lam n) * Complex.I -
          ↑(t 0 ^ 2 * σ_θ n + t 1 ^ 2 * σ_lam n) / 2) := by
    rw [charFun_multivariateGaussian (posSemidef_diagonal_pair (hσ_θ_nn n) (hσ_lam_nn n)) t]
    have hin : ⟪t, WithLp.toLp 2 ![μ_θ n, μ_lam n]⟫ = t 0 * μ_θ n + t 1 * μ_lam n := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hquad : t.ofLp ⬝ᵥ (Matrix.diagonal ![σ_θ n, σ_lam n]).mulVec t.ofLp =
        t 0 ^ 2 * σ_θ n + t 1 ^ 2 * σ_lam n := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hin, hquad]
  have hchar_lim : charFun (Measure.dirac (WithLp.toLp 2 ![θ₀, lam₀])) t =
      Complex.exp (↑(t 0 * θ₀ + t 1 * lam₀) * Complex.I) := by
    rw [← TauCeti.Probability.multivariateGaussian_zero_right,
      charFun_multivariateGaussian Matrix.PosSemidef.zero t]
    have hin : ⟪t, WithLp.toLp 2 ![θ₀, lam₀]⟫ = t 0 * θ₀ + t 1 * lam₀ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp [hin]
  simp_rw [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk, hchar_n, hchar_lim]
  have hre1 : Tendsto (fun n ↦ t 0 * μ_θ n + t 1 * μ_lam n) atTop (𝓝 (t 0 * θ₀ + t 1 * lam₀)) :=
    (hμ_θ.const_mul (t 0)).add (hμ_lam.const_mul (t 1))
  have hre2 : Tendsto (fun n ↦ t 0 ^ 2 * σ_θ n + t 1 ^ 2 * σ_lam n) atTop (𝓝 0) := by
    simpa using (hσ_θ.const_mul (t 0 ^ 2)).add (hσ_lam.const_mul (t 1 ^ 2))
  have hc1 : Tendsto (fun n ↦ (↑(t 0 * μ_θ n + t 1 * μ_lam n) : ℂ) * Complex.I)
      atTop (𝓝 ((↑(t 0 * θ₀ + t 1 * lam₀) : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp hre1).mul_const Complex.I
  have hc2 : Tendsto (fun n ↦ (↑(t 0 ^ 2 * σ_θ n + t 1 ^ 2 * σ_lam n) : ℂ) / 2)
      atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hre2).div_const (2 : ℂ)
  have hsub : Tendsto (fun n ↦ (↑(t 0 * μ_θ n + t 1 * μ_lam n) : ℂ) * Complex.I -
      (↑(t 0 ^ 2 * σ_θ n + t 1 ^ 2 * σ_lam n) : ℂ) / 2)
      atTop (𝓝 ((↑(t 0 * θ₀ + t 1 * lam₀) : ℂ) * Complex.I)) := by
    simpa using hc1.sub hc2
  exact (Complex.continuous_exp.tendsto _).comp hsub

/-- Probabilistic Dirac collapse of the random Variational Laplace distribution (Eq. L945): for
every bounded continuous test function $g : \mathbb{R}^2 \to \mathbb{R}$,
$\int g \, d\mathcal{N}((\mu_\theta^{(n)}, \mu_\lambda^{(n)}),
\mathrm{diag}(\sigma_\theta^{(n)}, \sigma_\lambda^{(n)})) - g(\theta_0, \lambda_0) = o_P(1)$.
-/
theorem linear_vl_variational_integral_bcf_isLittleOP
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
    {fp : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}
    (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ) :
    IsLittleOP P (fun n ω ↦
      (∫ x, g x ∂multivariateGaussian (WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1])
        (Matrix.diagonal ![(fp n ω).2.1, (fp n ω).2.2.2])) -
        g (WithLp.toLp 2 ![θ₀, lam₀])) := by
  let q_pm : ℝ × ℝ × ℝ × ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun p ↦
    (multivariateGaussian (WithLp.toLp 2 ![p.1, p.2.2.1])
      (Matrix.diagonal ![max 0 p.2.1, max 0 p.2.2.2])).toProbabilityMeasure
  let G : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ ∫ x, g x ∂(q_pm p : Measure (EuclideanSpace ℝ (Fin 2)))
  let p₀ : ℝ × ℝ × ℝ × ℝ := (θ₀, 0, lam₀, 0)
  have hq_cont : ContinuousAt q_pm p₀ := by
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro u hu
    have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ₀) :=
      continuous_fst.continuousAt.tendsto.comp hu
    have h2 : Tendsto (fun n ↦ max (0 : ℝ) (u n).2.1) atTop (𝓝 0) := by
      have h2' : Tendsto (fun n ↦ (u n).2.1) atTop (𝓝 0) :=
        (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max h2'
    have h3 : Tendsto (fun n ↦ (u n).2.2.1) atTop (𝓝 lam₀) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hu
    have h4 : Tendsto (fun n ↦ max (0 : ℝ) (u n).2.2.2) atTop (𝓝 0) := by
      have h4' : Tendsto (fun n ↦ (u n).2.2.2) atTop (𝓝 0) :=
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hu
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max h4'
    have hdirac := linear_vl_variational_tendsto_dirac h1 h2 h3 h4
      (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _)
    have hp₀ : q_pm p₀ = (Measure.dirac (WithLp.toLp 2 ![θ₀, lam₀])).toProbabilityMeasure := by
      rw [Measure.toProbabilityMeasure_inj]
      have h0 : (Matrix.diagonal ![max (0 : ℝ) 0, max (0 : ℝ) 0] :
          Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h0, TauCeti.Probability.multivariateGaussian_zero_right]
    rwa [hp₀]
  have hG_cont : ContinuousAt G p₀ :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt.comp hq_cont
  have hfp_cons := (prop3_linear_vl_consistent ha hs_θ hs_lam hindep hlaw hfp).1
  have hG_op := isLittleOP_sub_of_continuousAt hG_cont hfp_cons
  have hG_p₀ : G p₀ = g (WithLp.toLp 2 ![θ₀, lam₀]) := by
    dsimp [G, q_pm, p₀]
    have h0 : (Matrix.diagonal ![max (0 : ℝ) 0, max (0 : ℝ) 0] :
        Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h0, TauCeti.Probability.multivariateGaussian_zero_right, integral_dirac]
  rw [hG_p₀] at hG_op
  refine hG_op.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have hσ1 : max 0 (fp n ω).2.1 = (fp n ω).2.1 :=
    max_eq_right (hfp'.sigmaTheta_pos hs_θ.ne').le
  have hσ2 : max 0 (fp n ω).2.2.2 = (fp n ω).2.2.2 :=
    max_eq_right (hfp'.sigmaLambda_pos hs_lam.ne').le
  dsimp [G, q_pm]
  rw [hσ1, hσ2]

end RescaledVariancesAndDirac

end Papers.arxiv_2507_17697
