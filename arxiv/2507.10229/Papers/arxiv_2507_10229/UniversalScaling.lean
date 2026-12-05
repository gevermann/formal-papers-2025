module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Quantized Orbital Angular
   Momentum from Discrete Chaotic Phase Surfaces", arXiv:2507.10229 (v1),
   https://arxiv.org/abs/2507.10229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10229.DiscreteChaos
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Universal Scaling, Gaussian OAM Spectrum, and Statistical Mechanics Analogies

This module formalizes the discretized Gaussian bias distribution, the resulting Gaussian OAM
power spectrum and universal scaling profile $F(\xi) = \exp(-\xi^2)$, the full-lattice
continuous-limit convergence via Poisson summation, the Boltzmann / partition-function statistical
mechanics reformulation with temperature limits, and the internal forbidden level benchmark setup.

## Main declarations

- `Papers.arxiv_2507_10229.gaussianBiasWeight`,
  `Papers.arxiv_2507_10229.discreteGaussianNorm`, and
  `Papers.arxiv_2507_10229.discreteGaussianPMF`: discretized Gaussian bias distribution
  $p_k = \mathcal{N} \exp(-(k - \mu_\alpha)^2 / (2\sigma_\alpha^2))$ supported on a finite set
  $S \subset \mathbb{Z}$, with normalization proofs `sum_discreteGaussianPMF_eq_one` and
  `tsum_discreteGaussianPMF_eq_one`.
- `Papers.arxiv_2507_10229.coherentOamPower_discreteGaussian` and
  `Papers.arxiv_2507_10229.coherentOamPower_latticeGaussian`: closed-form coherent OAM power
  spectrum $\langle P(\ell) \rangle = \lVert E_0 \rVert^2 e^{-v} \mathcal{N}^2
  \exp(-(\ell - \mu_\alpha)^2 / \sigma_\alpha^2)$ on finite support $S$ and on the full integer
  lattice $\mathbb{Z}$ via `TauCeti.Probability.discreteGaussianWeightReal`.
- `Papers.arxiv_2507_10229.dimensionlessOamCoord`,
  `Papers.arxiv_2507_10229.universalProfile`,
  `Papers.arxiv_2507_10229.discreteGaussian_exact_profile`,
  `Papers.arxiv_2507_10229.discreteGaussian_continuousNorm_ratio`,
  `Papers.arxiv_2507_10229.universalProfile_continuous_limit`,
  `Papers.arxiv_2507_10229.integral_gaussianBiasWeightReal`,
  `Papers.arxiv_2507_10229.abs_gaussianLatticeSum_div_sub_one_le`,
  `Papers.arxiv_2507_10229.tendsto_gaussianLatticeSum_div_continuousNorm`, and
  `Papers.arxiv_2507_10229.tendsto_latticeGaussian_universalProfile_prefactor`: dimensionless
  scaling variable $\xi = (\ell - \mu_\alpha)/\sigma_\alpha$, universal profile
  $F(\xi) = \exp(-\xi^2)$, Poisson-summation error bound, and continuous-limit convergence
  $\mathcal{N} \sim (\sigma_\alpha \sqrt{2\pi})^{-1}$ as $\sigma_\alpha \to \infty$.
- `Papers.arxiv_2507_10229.boltzmannEnergy`,
  `Papers.arxiv_2507_10229.partitionFunction`,
  `Papers.arxiv_2507_10229.discreteGaussianPMF_eq_boltzmann`,
  `Papers.arxiv_2507_10229.tendsto_discreteGaussianPMF_atTop`,
  `Papers.arxiv_2507_10229.tendsto_discreteGaussianPMF_nhdsGT_zero_of_unique_min`, and
  `Papers.arxiv_2507_10229.tendsto_discreteGaussianPMF_nhdsGT_zero_of_ne_unique_min`: Boltzmann
  distribution, partition-function formulation $p_k = \exp(-E_k) / Z$, high-temperature uniform
  spread ($\sigma_\alpha \to \infty$), and low-temperature ground-state concentration
  ($\sigma_\alpha \to 0^+$).
- `Papers.arxiv_2507_10229.benchmarkAllowedSet`,
  `Papers.arxiv_2507_10229.benchmark_allowed_pos`, and
  `Papers.arxiv_2507_10229.benchmark_internal_forbidden`: the internal forbidden level test on
  $S = \{-2, 0, 2, 4\}$ with $\mu_\alpha = 1$, $\sigma_\alpha = 2$, and $v = 1/4$, showing
  strict positivity on $\{-2, 0, 2, 4\}$ and exact vanishing on internal modes $\{-1, 1, 3\}$.

## Source correspondence

Formalizes Section 4 (`Universal Scaling and the OAM Spectrum`, equations `eq:gaussian_bias`,
`eq:gaussian_spectrum`, `eq:dimensionless_var`, `eq:universal_profile`, lines 247--303), Section 5
(`Statistical Mechanics Analogies`, lines 305--318), and Section 8.1 (`Simulation Framework and
the Internal Forbidden Level Test`, lines 400--405) of `arXiv:2507.10229v1`
(`CT_11.tex`).
-/

public section

open MeasureTheory ProbabilityTheory Set

open scoped Real

namespace Papers.arxiv_2507_10229

/-! ### Discretized Gaussian Bias Distributions -/

/-- Unnormalized Gaussian bias weight $\exp(-(k - \mu_\alpha)^2 / (2\sigma_\alpha^2))$ at integer
azimuthal mode $k \in \mathbb{Z}$. -/
@[expose] noncomputable def gaussianBiasWeight (μ_α σ_α : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-((k : ℝ) - μ_α) ^ 2 / (2 * σ_α ^ 2))

/-- Defining equation for `gaussianBiasWeight`. -/
lemma gaussianBiasWeight_def (μ_α σ_α : ℝ) (k : ℤ) :
    gaussianBiasWeight μ_α σ_α k = Real.exp (-((k : ℝ) - μ_α) ^ 2 / (2 * σ_α ^ 2)) :=
  rfl

/-- Strict positivity of the Gaussian bias weight at every integer mode $k \in \mathbb{Z}$. -/
theorem gaussianBiasWeight_pos (μ_α σ_α : ℝ) (k : ℤ) :
    0 < gaussianBiasWeight μ_α σ_α k :=
  Real.exp_pos _

/-- Discrete Gaussian normalization constant
$\mathcal{N} = \left(\sum_{k \in S} \exp(-(k - \mu_\alpha)^2 / (2\sigma_\alpha^2))\right)^{-1}$
over a finite allowed mode set $S \subset \mathbb{Z}$. -/
@[expose] noncomputable def discreteGaussianNorm (S : Finset ℤ) (μ_α σ_α : ℝ) : ℝ :=
  (∑ k ∈ S, gaussianBiasWeight μ_α σ_α k)⁻¹

/-- Defining equation for `discreteGaussianNorm`. -/
lemma discreteGaussianNorm_def (S : Finset ℤ) (μ_α σ_α : ℝ) :
    discreteGaussianNorm S μ_α σ_α = (∑ k ∈ S, gaussianBiasWeight μ_α σ_α k)⁻¹ :=
  rfl

/-- Strict positivity of `discreteGaussianNorm` whenever the allowed mode set $S$ is nonempty. -/
theorem discreteGaussianNorm_pos {S : Finset ℤ} (hS : S.Nonempty) (μ_α σ_α : ℝ) :
    0 < discreteGaussianNorm S μ_α σ_α := by
  rw [discreteGaussianNorm_def]
  exact inv_pos.mpr (Finset.sum_pos (fun k _ ↦ gaussianBiasWeight_pos μ_α σ_α k) hS)

/-- Discretized Gaussian bias probability mass function
$p_\ell = \mathcal{N} \exp(-(\ell - \mu_\alpha)^2 / (2\sigma_\alpha^2))$ for $\ell \in S$, and
$p_\ell = 0$ for $\ell \notin S$. -/
@[expose] noncomputable def discreteGaussianPMF (S : Finset ℤ) (μ_α σ_α : ℝ) (l : ℤ) : ℝ :=
  if l ∈ S then discreteGaussianNorm S μ_α σ_α * gaussianBiasWeight μ_α σ_α l else 0

/-- Defining equation for `discreteGaussianPMF`. -/
lemma discreteGaussianPMF_def (S : Finset ℤ) (μ_α σ_α : ℝ) (l : ℤ) :
    discreteGaussianPMF S μ_α σ_α l =
      if l ∈ S then discreteGaussianNorm S μ_α σ_α * gaussianBiasWeight μ_α σ_α l else 0 :=
  rfl

/-- Non-negativity of the discretized Gaussian bias distribution at every integer mode. -/
theorem discreteGaussianPMF_nonneg (S : Finset ℤ) (μ_α σ_α : ℝ) (l : ℤ) :
    0 ≤ discreteGaussianPMF S μ_α σ_α l := by
  rw [discreteGaussianPMF_def]
  split_ifs
  · rw [discreteGaussianNorm_def]
    refine mul_nonneg ?_ (gaussianBiasWeight_pos μ_α σ_α l).le
    exact inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ (gaussianBiasWeight_pos μ_α σ_α k).le)
  · exact le_rfl

/-- Characterization of strictly positive bias probabilities: for nonempty $S$,
$p_\ell > 0 \iff \ell \in S$. -/
theorem discreteGaussianPMF_pos_iff {S : Finset ℤ} (hS : S.Nonempty) (μ_α σ_α : ℝ) (l : ℤ) :
    0 < discreteGaussianPMF S μ_α σ_α l ↔ l ∈ S := by
  rw [discreteGaussianPMF_def]
  split_ifs with hl
  · exact ⟨fun _ ↦ hl,
      fun _ ↦ mul_pos (discreteGaussianNorm_pos hS μ_α σ_α) (gaussianBiasWeight_pos μ_α σ_α l)⟩
  · exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ absurd h hl⟩

/-- Vanishing of the discretized Gaussian bias PMF outside the allowed mode set $S$. -/
theorem discreteGaussianPMF_eq_zero_of_not_mem {S : Finset ℤ} {l : ℤ} (hl : l ∉ S)
    (μ_α σ_α : ℝ) :
    discreteGaussianPMF S μ_α σ_α l = 0 := by
  rw [discreteGaussianPMF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- Characterization of zero bias probabilities: for nonempty $S$,
$p_\ell = 0 \iff \ell \notin S$. -/
theorem discreteGaussianPMF_eq_zero_iff {S : Finset ℤ} (hS : S.Nonempty) (μ_α σ_α : ℝ) (l : ℤ) :
    discreteGaussianPMF S μ_α σ_α l = 0 ↔ l ∉ S := by
  rw [← not_iff_not, not_not, ← discreteGaussianPMF_pos_iff hS μ_α σ_α l]
  exact ⟨fun h ↦ lt_of_le_of_ne (discreteGaussianPMF_nonneg S μ_α σ_α l) (Ne.symm h),
    fun h ↦ h.ne'⟩

/-- Normalization of the discretized Gaussian bias distribution over its support $S$:
$\sum_{k \in S} p_k = 1$. -/
theorem sum_discreteGaussianPMF_eq_one {S : Finset ℤ} (hS : S.Nonempty) (μ_α σ_α : ℝ) :
    ∑ k ∈ S, discreteGaussianPMF S μ_α σ_α k = 1 := by
  have hsum_pos : 0 < ∑ k ∈ S, gaussianBiasWeight μ_α σ_α k :=
    Finset.sum_pos (fun k _ ↦ gaussianBiasWeight_pos μ_α σ_α k) hS
  have hrew :
      ∑ k ∈ S, discreteGaussianPMF S μ_α σ_α k =
        discreteGaussianNorm S μ_α σ_α * ∑ k ∈ S, gaussianBiasWeight μ_α σ_α k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [discreteGaussianPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  rw [hrew, discreteGaussianNorm_def, inv_mul_cancel₀ hsum_pos.ne']

/-- Total probability mass of the discretized Gaussian bias distribution over all
$\ell \in \mathbb{Z}$: $\sum_{\ell \in \mathbb{Z}} p_\ell = 1$. -/
theorem tsum_discreteGaussianPMF_eq_one {S : Finset ℤ} (hS : S.Nonempty) (μ_α σ_α : ℝ) :
    ∑' k : ℤ, discreteGaussianPMF S μ_α σ_α k = 1 := by
  rw [tsum_eq_sum fun k hk ↦ discreteGaussianPMF_eq_zero_of_not_mem hk μ_α σ_α]
  exact sum_discreteGaussianPMF_eq_one hS μ_α σ_α

/-! ### Gaussian OAM Power Spectrum and Universal Profile -/

private lemma exp_bias_sq_eq (μ_α σ_α : ℝ) (l : ℤ) :
    (gaussianBiasWeight μ_α σ_α l) ^ 2 = Real.exp (-((l : ℝ) - μ_α) ^ 2 / σ_α ^ 2) := by
  rw [gaussianBiasWeight_def, ← Real.exp_nat_mul]
  congr 1
  by_cases hσ : σ_α = 0
  · simp [hσ]
  · push_cast
    field_simp [hσ]

/-- Coherent OAM power spectrum for a discretized Gaussian bias distribution supported on $S$:
$\langle P(\ell) \rangle = \lVert E_0 \rVert^2 e^{-v} \mathcal{N}^2
\exp(-(\ell - \mu_\alpha)^2 / \sigma_\alpha^2)$ for every allowed mode $\ell \in S$. -/
theorem coherentOamPower_discreteGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {S : Finset ℤ} {μ_α σ_α : ℝ} {v : NNReal}
    (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = discreteGaussianPMF S μ_α σ_α k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : l ∈ S) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * (discreteGaussianNorm S μ_α σ_α) ^ 2 *
        Real.exp (-((l : ℝ) - μ_α) ^ 2 / σ_α ^ 2) := by
  have hl_pos : 0 < discreteGaussianPMF S μ_α σ_α l :=
    (discreteGaussianPMF_pos_iff ⟨l, hl⟩ μ_α σ_α l).mpr hl
  rw [oamLevelStructure_allowed P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl_pos,
    discreteGaussianPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h, mul_pow, exp_bias_sq_eq]
  ring

/-- Exact vanishing of coherent OAM power outside the support $S$ of a discretized Gaussian bias
distribution. -/
theorem coherentOamPower_discreteGaussian_forbidden {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {S : Finset ℤ} {μ_α σ_α : ℝ} {v : NNReal}
    (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = discreteGaussianPMF S μ_α σ_α k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : l ∉ S) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r = 0 :=
  oamLevelStructure_forbidden P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep
    (discreteGaussianPMF_eq_zero_of_not_mem hl μ_α σ_α)

/-- Dimensionless OAM scaling coordinate $\xi = (\ell - \mu_\alpha) / \sigma_\alpha$. -/
@[expose] noncomputable def dimensionlessOamCoord (μ_α σ_α : ℝ) (l : ℤ) : ℝ :=
  ((l : ℝ) - μ_α) / σ_α

/-- Defining equation for `dimensionlessOamCoord`. -/
lemma dimensionlessOamCoord_def (μ_α σ_α : ℝ) (l : ℤ) :
    dimensionlessOamCoord μ_α σ_α l = ((l : ℝ) - μ_α) / σ_α :=
  rfl

/-- Universal OAM power profile $F(\xi) = \exp(-\xi^2)$. -/
@[expose] noncomputable def universalProfile (ξ : ℝ) : ℝ :=
  Real.exp (-ξ ^ 2)

/-- Defining equation for `universalProfile`. -/
lemma universalProfile_def (ξ : ℝ) :
    universalProfile ξ = Real.exp (-ξ ^ 2) :=
  rfl

/-- Strict positivity of the universal profile $F(\xi) = \exp(-\xi^2)$. -/
theorem universalProfile_pos (ξ : ℝ) : 0 < universalProfile ξ :=
  Real.exp_pos _

/-- Peak normalization $F(0) = 1$ of the universal profile at the spectral center $\xi = 0$. -/
theorem universalProfile_zero : universalProfile 0 = 1 := by
  simp [universalProfile_def]

/-- Reflection symmetry $F(-\xi) = F(\xi)$ of the universal profile. -/
theorem universalProfile_even (ξ : ℝ) : universalProfile (-ξ) = universalProfile ξ := by
  simp [universalProfile_def]

/-- Upper bound $F(\xi) \le 1$ across all dimensionless coordinates $\xi \in \mathbb{R}$. -/
theorem universalProfile_le_one (ξ : ℝ) : universalProfile ξ ≤ 1 := by
  rw [universalProfile_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ξ]

/-- Exact universal profile factorization of the discrete Gaussian OAM power spectrum:
$\langle P(\ell) \rangle = \lVert E_0 \rVert^2 e^{-v} \mathcal{N}^2 F(\xi)$ for $\ell \in S$. -/
theorem discreteGaussian_exact_profile {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {S : Finset ℤ} {μ_α σ_α : ℝ} {v : NNReal}
    (l : ℤ) (r : ℝ)
    (hσ : σ_α ≠ 0)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = discreteGaussianPMF S μ_α σ_α k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : l ∈ S) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * (discreteGaussianNorm S μ_α σ_α) ^ 2 *
        universalProfile (dimensionlessOamCoord μ_α σ_α l) := by
  rw [coherentOamPower_discreteGaussian P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl,
    universalProfile_def, dimensionlessOamCoord_def]
  congr 2
  field_simp [hσ]

/-- Normalized spectral ratio relative to the continuous Gaussian prefactor
$\lVert E_0 \rVert^2 e^{-v} / (2\pi\sigma_\alpha^2)$:
$\frac{\langle P(\ell) \rangle}{\lVert E_0 \rVert^2 e^{-v} / (2\pi\sigma_\alpha^2)}
= (2\pi\sigma_\alpha^2 \mathcal{N}^2) F(\xi)$. -/
theorem discreteGaussian_continuousNorm_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E₀ : ℂ} (hE₀ : E₀ ≠ 0)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {S : Finset ℤ} {μ_α σ_α : ℝ} {v : NNReal}
    (l : ℤ) (r : ℝ)
    (hσ : σ_α ≠ 0)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = discreteGaussianPMF S μ_α σ_α k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : l ∈ S) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r /
        (‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) / (2 * Real.pi * σ_α ^ 2)) =
      (2 * Real.pi * σ_α ^ 2 * (discreteGaussianNorm S μ_α σ_α) ^ 2) *
        universalProfile (dimensionlessOamCoord μ_α σ_α l) := by
  rw [discreteGaussian_exact_profile P E₀ l r hσ hα_meas hα_prob hδ_meas hδ_law hindep hl]
  have hE₀_norm : ‖E₀‖ ≠ 0 := norm_ne_zero_iff.mpr hE₀
  have hexp_ne : Real.exp (-(v : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hE₀_norm, hexp_ne, hpi_ne, hσ]

/-- Continuous-limit cancellation: when $\mathcal{N} = (\sigma_\alpha \sqrt{2\pi})^{-1}$ with
$\sigma_\alpha > 0$, the prefactor $2\pi\sigma_\alpha^2 \mathcal{N}^2$ equals $1$ and the
normalized spectrum collapses identically to $F(\xi)$. -/
theorem universalProfile_continuous_limit {σ_α 𝒩 : ℝ} (hσ : 0 < σ_α)
    (h𝒩 : 𝒩 = (σ_α * Real.sqrt (2 * Real.pi))⁻¹) (ξ : ℝ) :
    (2 * Real.pi * σ_α ^ 2 * 𝒩 ^ 2) * universalProfile ξ = universalProfile ξ := by
  have hsqrt : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt (by positivity)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h𝒩, inv_pow, mul_pow, hsqrt]
  field_simp [hσ.ne', hpi_ne]

/-- Continuous Gaussian normalization integral
$\int_{-\infty}^{\infty} \exp(-(x - \mu_\alpha)^2 / (2\sigma_\alpha^2))\, dx
= \sigma_\alpha \sqrt{2\pi}$ for $\sigma_\alpha > 0$. -/
theorem integral_gaussianBiasWeightReal {μ_α σ_α : ℝ} (hσ : 0 < σ_α) :
    ∫ x : ℝ, Real.exp (-(x - μ_α) ^ 2 / (2 * σ_α ^ 2)) = σ_α * Real.sqrt (2 * Real.pi) := by
  have hshift :
      (∫ x : ℝ, Real.exp (-(x - μ_α) ^ 2 / (2 * σ_α ^ 2))) =
        ∫ x : ℝ, Real.exp (-(1 / (2 * σ_α ^ 2)) * x ^ 2) := by
    have hcongr :
        (∫ x : ℝ, Real.exp (-(x - μ_α) ^ 2 / (2 * σ_α ^ 2))) =
          ∫ x : ℝ, Real.exp (-(1 / (2 * σ_α ^ 2)) * (x - μ_α) ^ 2) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      congr 1
      rw [one_div, div_eq_mul_inv, neg_mul, mul_comm, neg_mul]
    rw [hcongr]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun x : ℝ ↦ Real.exp (-(1 / (2 * σ_α ^ 2)) * x ^ 2)) μ_α
  rw [hshift, integral_gaussian (1 / (2 * σ_α ^ 2))]
  have harg : Real.pi / (1 / (2 * σ_α ^ 2)) = (2 * Real.pi) * σ_α ^ 2 := by
    rw [one_div, div_inv_eq_mul]
    ring
  rw [harg, Real.sqrt_mul (by positivity) (σ_α ^ 2), Real.sqrt_sq hσ.le, mul_comm]

/-- Coherent OAM power spectrum for the canonical discrete Gaussian distribution
`TauCeti.Probability.discreteGaussianWeightReal` over the full integer lattice $\mathbb{Z}$:
$\langle P(\ell) \rangle = \lVert E_0 \rVert^2 e^{-v} Z(\mu_\alpha, \sigma_\alpha)^{-2} F(\xi)$. -/
theorem coherentOamPower_latticeGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {μ_α σ_α : ℝ} {v : NNReal}
    (l : ℤ) (r : ℝ)
    (hσ : σ_α ≠ 0)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} =
      TauCeti.Probability.discreteGaussianWeightReal μ_α σ_α k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * (Real.gaussianLatticeSum μ_α σ_α)⁻¹ ^ 2 *
        universalProfile (dimensionlessOamCoord μ_α σ_α l) := by
  have hl_pos : 0 < TauCeti.Probability.discreteGaussianWeightReal μ_α σ_α l :=
    TauCeti.Probability.discreteGaussianWeightReal_pos μ_α hσ l
  rw [oamLevelStructure_allowed P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl_pos,
    TauCeti.Probability.discreteGaussianWeightReal_def, div_eq_mul_inv, mul_pow,
    ← gaussianBiasWeight_def, exp_bias_sq_eq, universalProfile_def, dimensionlessOamCoord_def]
  have hexp_eq :
      Real.exp (-((l : ℝ) - μ_α) ^ 2 / σ_α ^ 2) =
        Real.exp (-(((l : ℝ) - μ_α) / σ_α) ^ 2) := by
    congr 1
    field_simp [hσ]
  rw [hexp_eq]
  ring

/-- Poisson-summation error bound for the full-lattice discrete Gaussian partition function
relative to its continuous limit $\sigma_\alpha \sqrt{2\pi}$:
$\left|\frac{Z(\mu_\alpha, \sigma_\alpha)}{\sigma_\alpha \sqrt{2\pi}} - 1\right|
\le \frac{2 e^{-2\pi^2 \sigma_\alpha^2}}{1 - e^{-2\pi^2 \sigma_\alpha^2}}$ for
$\sigma_\alpha > 0$. -/
theorem abs_gaussianLatticeSum_div_sub_one_le (μ_α : ℝ) {σ_α : ℝ} (hσ : 0 < σ_α) :
    |Real.gaussianLatticeSum μ_α σ_α / (σ_α * Real.sqrt (2 * Real.pi)) - 1| ≤
      2 * (Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2) /
        (1 - Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2))) := by
  set q : ℝ := Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2)
  let f : ℕ → ℝ := fun n ↦
    Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2 * (n + 1 : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * (n + 1 : ℝ) * μ_α)
  have hnorm_pos : 0 < σ_α * Real.sqrt (2 * Real.pi) :=
    mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hcos_series :
      Real.gaussianLatticeSum μ_α σ_α =
        (σ_α * Real.sqrt (2 * Real.pi)) * (1 + 2 * ∑' n : ℕ, f n) := by
    rw [Real.gaussianLatticeSum_eq_cosineSeries μ_α σ_α, abs_of_pos hσ,
      mul_comm (Real.sqrt _)]
  have hdiff :
      Real.gaussianLatticeSum μ_α σ_α / (σ_α * Real.sqrt (2 * Real.pi)) - 1 =
        2 * ∑' n : ℕ, f n := by
    rw [hcos_series, mul_div_cancel_left₀ _ hnorm_pos.ne', add_sub_cancel_left]
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi ^ 2 * σ_α ^ 2 := by positivity
    linarith
  have hg_sum : Summable (fun n : ℕ ↦ q * q ^ n) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left q
  have hbound : ∀ n : ℕ, |f n| ≤ q * q ^ n := by
    intro n
    dsimp only [f]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos_le : |Real.cos (2 * Real.pi * (n + 1 : ℝ) * μ_α)| ≤ 1 :=
      Real.abs_cos_le_one _
    have hexp_le :
        Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2 * (n + 1 : ℝ) ^ 2) ≤ q * q ^ n := by
      have harg_eq :
          q * q ^ n = Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2 * (n + 1 : ℝ)) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [harg_eq, Real.exp_le_exp]
      have hn_sq : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hcoeff : 0 ≤ 2 * Real.pi ^ 2 * σ_α ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hn_sq hcoeff
      linarith
    calc
      Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2 * (n + 1 : ℝ) ^ 2) *
          |Real.cos (2 * Real.pi * (n + 1 : ℝ) * μ_α)|
        ≤ Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2 * (n + 1 : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hcos_le (Real.exp_pos _).le
      _ = Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2 * (n + 1 : ℝ) ^ 2) := mul_one _
      _ ≤ q * q ^ n := hexp_le
  have hf_sum : Summable f :=
    hg_sum.of_norm_bounded hbound
  have htsum_le : |∑' n : ℕ, f n| ≤ ∑' n : ℕ, q * q ^ n := by
    calc
      |∑' n : ℕ, f n| ≤ ∑' n : ℕ, |f n| := norm_tsum_le_tsum_norm hf_sum.norm
      _ ≤ ∑' n : ℕ, q * q ^ n := hf_sum.abs.tsum_le_tsum hbound hg_sum
  refine htsum_le.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one, div_eq_mul_inv]

/-- Continuous-limit convergence of the lattice Gaussian normalization ratio:
$Z(\mu_\alpha, \sigma_\alpha) / (\sigma_\alpha \sqrt{2\pi}) \to 1$ as $\sigma_\alpha \to \infty$. -/
theorem tendsto_gaussianLatticeSum_div_continuousNorm (μ_α : ℝ) :
    Filter.Tendsto
      (fun σ_α : ℝ ↦ Real.gaussianLatticeSum μ_α σ_α / (σ_α * Real.sqrt (2 * Real.pi)))
      Filter.atTop (nhds 1) := by
  have hq :
      Filter.Tendsto (fun σ_α : ℝ ↦ Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2))
        Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hcoeff : -2 * Real.pi ^ 2 < 0 := by
      have hpos : 0 < 2 * Real.pi ^ 2 := by positivity
      linarith
    simpa [mul_assoc] using
      (Filter.Tendsto.const_mul_atTop_of_neg hcoeff
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hbound_tend :
      Filter.Tendsto
        (fun σ_α : ℝ ↦
          2 * (Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2) /
            (1 - Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2))))
        Filter.atTop (nhds 0) := by
    have hdiv :
        Filter.Tendsto
          (fun σ_α : ℝ ↦
            Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2) /
              (1 - Real.exp (-2 * Real.pi ^ 2 * σ_α ^ 2)))
          Filter.atTop (nhds (0 / (1 - 0))) :=
      hq.div (tendsto_const_nhds.sub hq) (by norm_num)
    simpa using hdiv.const_mul 2
  have habs_tend :
      Filter.Tendsto
        (fun σ_α : ℝ ↦
          |Real.gaussianLatticeSum μ_α σ_α / (σ_α * Real.sqrt (2 * Real.pi)) - 1|)
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (Filter.Eventually.of_forall fun σ_α ↦ abs_nonneg _) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ_α hσ
    exact abs_gaussianLatticeSum_div_sub_one_le μ_α hσ
  exact tendsto_iff_norm_sub_tendsto_zero.mpr habs_tend

/-- Continuous-limit convergence of the universal profile prefactor:
$2\pi \sigma_\alpha^2 Z(\mu_\alpha, \sigma_\alpha)^{-2} \to 1$ as $\sigma_\alpha \to \infty$. -/
theorem tendsto_latticeGaussian_universalProfile_prefactor (μ_α : ℝ) :
    Filter.Tendsto
      (fun σ_α : ℝ ↦ 2 * Real.pi * σ_α ^ 2 * (Real.gaussianLatticeSum μ_α σ_α)⁻¹ ^ 2)
      Filter.atTop (nhds 1) := by
  have hrew :
      (fun σ_α : ℝ ↦ 2 * Real.pi * σ_α ^ 2 * (Real.gaussianLatticeSum μ_α σ_α)⁻¹ ^ 2) =
        fun σ_α : ℝ ↦
          ((Real.gaussianLatticeSum μ_α σ_α / (σ_α * Real.sqrt (2 * Real.pi)))⁻¹) ^ 2 := by
    ext σ_α
    rw [inv_div, div_pow, mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, inv_pow]
    ring
  rw [hrew]
  simpa using ((tendsto_gaussianLatticeSum_div_continuousNorm μ_α).inv₀ one_ne_zero).pow 2

/-! ### Statistical Mechanics Analogies -/

/-- Effective Boltzmann energy $E_k = (k - \mu_\alpha)^2 / (2\sigma_\alpha^2)$ of azimuthal bias
mode $k \in \mathbb{Z}$ (with $k_B T = 1$). -/
@[expose] noncomputable def boltzmannEnergy (μ_α σ_α : ℝ) (k : ℤ) : ℝ :=
  ((k : ℝ) - μ_α) ^ 2 / (2 * σ_α ^ 2)

/-- Defining equation for `boltzmannEnergy`. -/
lemma boltzmannEnergy_def (μ_α σ_α : ℝ) (k : ℤ) :
    boltzmannEnergy μ_α σ_α k = ((k : ℝ) - μ_α) ^ 2 / (2 * σ_α ^ 2) :=
  rfl

/-- Non-negativity of the effective Boltzmann energy $E_k \ge 0$. -/
theorem boltzmannEnergy_nonneg (μ_α σ_α : ℝ) (k : ℤ) :
    0 ≤ boltzmannEnergy μ_α σ_α k := by
  rw [boltzmannEnergy_def]
  positivity

/-- Identification of the Gaussian bias weight with the Boltzmann factor $\exp(-E_k)$. -/
theorem gaussianBiasWeight_eq_exp_neg_boltzmannEnergy (μ_α σ_α : ℝ) (k : ℤ) :
    gaussianBiasWeight μ_α σ_α k = Real.exp (-boltzmannEnergy μ_α σ_α k) := by
  rw [gaussianBiasWeight_def, boltzmannEnergy_def, neg_div]

/-- Canonical partition function $Z = \sum_{k \in S} \exp(-E_k)$ over the discrete state space
$S \subset \mathbb{Z}$. -/
@[expose] noncomputable def partitionFunction (S : Finset ℤ) (μ_α σ_α : ℝ) : ℝ :=
  ∑ k ∈ S, Real.exp (-boltzmannEnergy μ_α σ_α k)

/-- Defining equation for `partitionFunction`. -/
lemma partitionFunction_def (S : Finset ℤ) (μ_α σ_α : ℝ) :
    partitionFunction S μ_α σ_α = ∑ k ∈ S, Real.exp (-boltzmannEnergy μ_α σ_α k) :=
  rfl

/-- Strict positivity of the partition function $Z > 0$ for any nonempty state space $S$. -/
theorem partitionFunction_pos {S : Finset ℤ} (hS : S.Nonempty) (μ_α σ_α : ℝ) :
    0 < partitionFunction S μ_α σ_α := by
  rw [partitionFunction_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS

/-- Relation $\mathcal{N} = Z^{-1}$ between the Gaussian normalization constant and the canonical
partition function. -/
theorem discreteGaussianNorm_eq_inv_partitionFunction (S : Finset ℤ) (μ_α σ_α : ℝ) :
    discreteGaussianNorm S μ_α σ_α = (partitionFunction S μ_α σ_α)⁻¹ := by
  rw [discreteGaussianNorm_def, partitionFunction_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact gaussianBiasWeight_eq_exp_neg_boltzmannEnergy μ_α σ_α k

/-- Canonical Boltzmann distribution identity $p_k = \exp(-E_k) / Z$ for every state $k \in S$. -/
theorem discreteGaussianPMF_eq_boltzmann {S : Finset ℤ} {k : ℤ} (hk : k ∈ S) (μ_α σ_α : ℝ) :
    discreteGaussianPMF S μ_α σ_α k =
      Real.exp (-boltzmannEnergy μ_α σ_α k) / partitionFunction S μ_α σ_α := by
  rw [discreteGaussianPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
    discreteGaussianNorm_eq_inv_partitionFunction,
    gaussianBiasWeight_eq_exp_neg_boltzmannEnergy, inv_mul_eq_div]

private lemma discreteGaussianPMF_eq_div_erase {S : Finset ℤ} {k₀ k : ℤ}
    (hk₀ : k₀ ∈ S) (hk : k ∈ S) (μ_α σ_α : ℝ) :
    discreteGaussianPMF S μ_α σ_α k =
      (gaussianBiasWeight μ_α σ_α k / gaussianBiasWeight μ_α σ_α k₀) /
        (1 + ∑ j ∈ S.erase k₀,
          gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀) := by
  rw [discreteGaussianPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
    discreteGaussianNorm_def, inv_mul_eq_div,
    ← Finset.add_sum_erase S (fun j ↦ gaussianBiasWeight μ_α σ_α j) hk₀]
  have hk₀_ne : gaussianBiasWeight μ_α σ_α k₀ ≠ 0 :=
    (gaussianBiasWeight_pos μ_α σ_α k₀).ne'
  rw [← Finset.sum_div, ← div_self hk₀_ne, ← add_div, div_div_div_cancel_right₀ hk₀_ne]

private lemma tendsto_ratio_discreteGaussian_nhdsGT_zero {μ_α : ℝ} {k₀ j : ℤ}
    (hmin : |((k₀ : ℝ) - μ_α)| < |((j : ℝ) - μ_α)|) :
    Filter.Tendsto
      (fun σ_α : ℝ ↦ gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set Δ : ℝ := ((j : ℝ) - μ_α) ^ 2 - ((k₀ : ℝ) - μ_α) ^ 2
  have hΔ : 0 < Δ := by
    have hsq : ((k₀ : ℝ) - μ_α) ^ 2 < ((j : ℝ) - μ_α) ^ 2 := sq_lt_sq.mpr hmin
    dsimp only [Δ]
    linarith
  have hrew :
      (fun σ_α : ℝ ↦ gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀) =
        fun σ_α : ℝ ↦ Real.exp (-Δ * (2 * σ_α ^ 2)⁻¹) := by
    ext σ_α
    rw [gaussianBiasWeight_def, gaussianBiasWeight_def, ← Real.exp_sub]
    congr 1
    dsimp only [Δ]
    ring
  rw [hrew]
  refine Real.tendsto_exp_atBot.comp ?_
  have hden0 :
      Filter.Tendsto (fun σ_α : ℝ ↦ 2 * σ_α ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous fun σ_α : ℝ ↦ 2 * σ_α ^ 2 := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hden :
      Filter.Tendsto (fun σ_α : ℝ ↦ 2 * σ_α ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hden0, Filter.eventually_of_mem self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦
        Set.mem_Ioi.mpr (by positivity)⟩
  exact (tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ} {l : Filter ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- High-temperature uniform spread of the discretized Gaussian bias distribution: as
$\sigma_\alpha \to \infty$, $p_k \to 1 / |S|$ for every mode $k \in S$. -/
theorem tendsto_discreteGaussianPMF_atTop {S : Finset ℤ} (hS : S.Nonempty) (μ_α : ℝ)
    {k : ℤ} (hk : k ∈ S) :
    Filter.Tendsto (fun σ_α : ℝ ↦ discreteGaussianPMF S μ_α σ_α k)
      Filter.atTop (nhds (1 / (S.card : ℝ))) := by
  have hrew :
      (fun σ_α : ℝ ↦ discreteGaussianPMF S μ_α σ_α k) =
        fun σ_α : ℝ ↦
          gaussianBiasWeight μ_α σ_α k / ∑ j ∈ S, gaussianBiasWeight μ_α σ_α j := by
    ext σ_α
    rw [discreteGaussianPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      discreteGaussianNorm_def, inv_mul_eq_div]
  rw [hrew]
  have hweight :
      ∀ j : ℤ,
        Filter.Tendsto (fun σ_α : ℝ ↦ gaussianBiasWeight μ_α σ_α j)
          Filter.atTop (nhds 1) := by
    intro j
    have harg :
        Filter.Tendsto (fun σ_α : ℝ ↦ -((j : ℝ) - μ_α) ^ 2 / (2 * σ_α ^ 2))
          Filter.atTop (nhds 0) := by
      have hden :
          Filter.Tendsto (fun σ_α : ℝ ↦ 2 * σ_α ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hden).const_mul (-((j : ℝ) - μ_α) ^ 2)
    have hexp :
        Filter.Tendsto (fun σ_α : ℝ ↦ Real.exp (-((j : ℝ) - μ_α) ^ 2 / (2 * σ_α ^ 2)))
          Filter.atTop (nhds (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp harg
    simpa [gaussianBiasWeight_def] using hexp
  have hsum :
      Filter.Tendsto (fun σ_α : ℝ ↦ ∑ j ∈ S, gaussianBiasWeight μ_α σ_α j)
        Filter.atTop (nhds (S.card : ℝ)) := by
    simpa using tendsto_finset_sum_real S fun j _ ↦ hweight j
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  exact (hweight k).div hsum hcard_ne

/-- Low-temperature ground-state concentration of the discretized Gaussian bias distribution: when
$k_0 \in S$ uniquely minimizes $|k - \mu_\alpha|$ over $S$, $p_{k_0} \to 1$ as
$\sigma_\alpha \to 0^+$. -/
theorem tendsto_discreteGaussianPMF_nhdsGT_zero_of_unique_min
    {S : Finset ℤ} (μ_α : ℝ) {k₀ : ℤ} (hk₀ : k₀ ∈ S)
    (hmin : ∀ k ∈ S, k ≠ k₀ → |((k₀ : ℝ) - μ_α)| < |((k : ℝ) - μ_α)|) :
    Filter.Tendsto (fun σ_α : ℝ ↦ discreteGaussianPMF S μ_α σ_α k₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hrew :
      (fun σ_α : ℝ ↦ discreteGaussianPMF S μ_α σ_α k₀) =
        fun σ_α : ℝ ↦
          1 / (1 + ∑ j ∈ S.erase k₀,
            gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀) := by
    ext σ_α
    rw [discreteGaussianPMF_eq_div_erase hk₀ hk₀ μ_α σ_α,
      div_self (gaussianBiasWeight_pos μ_α σ_α k₀).ne']
  rw [hrew]
  have hsum :
      Filter.Tendsto
        (fun σ_α : ℝ ↦
          ∑ j ∈ S.erase k₀, gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_finset_sum_real (S.erase k₀) fun j hj ↦
      tendsto_ratio_discreteGaussian_nhdsGT_zero
        (hmin j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  convert (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hsum)
    (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
  norm_num

/-- Low-temperature suppression of excited modes in the discretized Gaussian bias distribution:
when $k_0 \in S$ uniquely minimizes $|k - \mu_\alpha|$ over $S$, $p_k \to 0$ as
$\sigma_\alpha \to 0^+$ for every $k \in S$ with $k \ne k_0$. -/
theorem tendsto_discreteGaussianPMF_nhdsGT_zero_of_ne_unique_min
    {S : Finset ℤ} (μ_α : ℝ) {k₀ : ℤ} (hk₀ : k₀ ∈ S)
    (hmin : ∀ k ∈ S, k ≠ k₀ → |((k₀ : ℝ) - μ_α)| < |((k : ℝ) - μ_α)|)
    {k : ℤ} (hk : k ∈ S) (hkk₀ : k ≠ k₀) :
    Filter.Tendsto (fun σ_α : ℝ ↦ discreteGaussianPMF S μ_α σ_α k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hrew :
      (fun σ_α : ℝ ↦ discreteGaussianPMF S μ_α σ_α k) =
        fun σ_α : ℝ ↦
          (gaussianBiasWeight μ_α σ_α k / gaussianBiasWeight μ_α σ_α k₀) /
            (1 + ∑ j ∈ S.erase k₀,
              gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀) := by
    ext σ_α
    exact discreteGaussianPMF_eq_div_erase hk₀ hk μ_α σ_α
  rw [hrew]
  have hnum :
      Filter.Tendsto
        (fun σ_α : ℝ ↦ gaussianBiasWeight μ_α σ_α k / gaussianBiasWeight μ_α σ_α k₀)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_ratio_discreteGaussian_nhdsGT_zero (hmin k hk hkk₀)
  have hsum :
      Filter.Tendsto
        (fun σ_α : ℝ ↦
          ∑ j ∈ S.erase k₀, gaussianBiasWeight μ_α σ_α j / gaussianBiasWeight μ_α σ_α k₀)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_finset_sum_real (S.erase k₀) fun j hj ↦
      tendsto_ratio_discreteGaussian_nhdsGT_zero
        (hmin j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  convert hnum.div (tendsto_const_nhds.add hsum) (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
  norm_num

/-! ### Internal Forbidden Level Benchmark -/

/-- Allowed integer azimuthal mode set $S = \{-2, 0, 2, 4\}$ used in the internal forbidden level
benchmark, creating interior gaps at $\ell \in \{-1, 1, 3\}$. -/
@[expose] def benchmarkAllowedSet : Finset ℤ :=
  {-2, 0, 2, 4}

/-- Defining equation for `benchmarkAllowedSet`. -/
lemma benchmarkAllowedSet_def : benchmarkAllowedSet = {-2, 0, 2, 4} :=
  rfl

/-- Every internal gap mode $\ell \in \{-1, 1, 3\}$ lies outside `benchmarkAllowedSet`. -/
theorem benchmark_internal_not_mem {l : ℤ} (hl : l ∈ ({-1, 1, 3} : Finset ℤ)) :
    l ∉ benchmarkAllowedSet := by
  revert l hl
  decide

/-- Strict positivity of coherent OAM power on all allowed modes $\ell \in \{-2, 0, 2, 4\}$ in the
internal forbidden level benchmark ($S = \{-2, 0, 2, 4\}$, $\mu_\alpha = 1$, $\sigma_\alpha = 2$,
$v = 1/4$, $E_0 \ne 0$). -/
theorem benchmark_allowed_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E₀ : ℂ} (hE₀ : E₀ ≠ 0)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} (r : ℝ)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = discreteGaussianPMF {-2, 0, 2, 4} 1 2 k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 (1 / 4 : NNReal))
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    {l : ℤ} (hl : l ∈ ({-2, 0, 2, 4} : Finset ℤ)) :
    0 < coherentOamPower P E₀ (discreteChaoticPhase α δ) l r := by
  have hl_pos : 0 < discreteGaussianPMF {-2, 0, 2, 4} 1 2 l :=
    (discreteGaussianPMF_pos_iff ⟨l, hl⟩ 1 2 l).mpr hl
  exact oamLevelStructure_allowed_pos P hE₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl_pos

/-- Exact vanishing of coherent OAM power on all internal forbidden modes $\ell \in \{-1, 1, 3\}$
lying strictly inside the span $[-2, 4]$ of $S = \{-2, 0, 2, 4\}$. -/
theorem benchmark_internal_forbidden {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} (r : ℝ)
    (hα_meas : Measurable α)
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = discreteGaussianPMF {-2, 0, 2, 4} 1 2 k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 (1 / 4 : NNReal))
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    {l : ℤ} (hl : l ∈ ({-1, 1, 3} : Finset ℤ)) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r = 0 :=
  coherentOamPower_discreteGaussian_forbidden P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep
    (benchmark_internal_not_mem hl)

end Papers.arxiv_2507_10229
