module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.ExamplesIteratedKernel
public import Papers.arxiv_2502_07911.MultivariateCutoff
public import Papers.arxiv_2502_07911.MultivariateWasserstein
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2502_07911.DistanceProperties
import Papers.arxiv_2502_07911.ExamplesConvolution
import Papers.arxiv_2502_07911.ExamplesIteratedGaussianCov
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Iterated Gaussian Ornstein–Uhlenbeck Convergence, Cut-Off, and Non-Vacuity Witness

This module formalizes the asymptotic mixing and cut-off theorems of Subsection 4.5
(Proposition 4.5) of `arXiv:2502.07911v1` under standard Lean axioms, proving Wasserstein-$p$
($p \ge 1$) and total variation convergence $S_t \to \mathcal{N}(0, \Sigma)$, instantiating the
multivariate window and profile cut-off theorems (Theorems 3.2, 3.4, 3.5, and 3.6) with unit scale
$\sigma \equiv 1$, and exhibiting a concrete non-degenerate harmonic Gaussian driver witness.

## Main declarations

- **Asymptotic mixing (Proposition 4.5)**: `tendsto_wassersteinDist_iteratedGaussianOU`,
  `tendsto_probTvDist_iteratedGaussianOU`.
- **Cut-off instantiations (Proposition 4.5)**: `iteratedGaussianOU_cutoff_tv`,
  `iteratedGaussianOU_cutoff_wasserstein`.
- **Concrete witness**: `iteratedGaussianOU_posDef_witness`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), Subsection 4.5
(lines 777–814):
- Integration by parts carries a $-$ sign on the drift integral, giving $-$ signs on the two
  single-integral cross terms in `iteratedOULimitCov`, and the change of variables $u = t - s$,
  $v = t - w$ gives $\mathcal{R}_D(v - u)$ in the double integral.
- While $\mathcal{W}_p$ convergence and cut-off hold for every positive-semidefinite limiting
  covariance $\Sigma$, total variation convergence and cut-off require positive definiteness
  `(iteratedOULimitCov Λ R).PosDef` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Asymptotic Mixing and Cut-Off for Iterated Gaussian OU Processes -/

section IteratedGaussianOU

variable {m : ℕ}

/-- Convergence in Wasserstein-$p$ distance ($p \ge 1$) of the iterated Gaussian Ornstein–Uhlenbeck
convolution $S_t \to \mathcal{N}(0, \Sigma)$ (`foup_arxiv.tex`, Proposition 4.5). -/
theorem tendsto_wassersteinDist_iteratedGaussianOU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable) {p : ℝ} (hp : 1 ≤ p)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) :
    Tendsto (fun t : ℝ ↦ wassersteinDist p (P.map (pathwiseStochasticConv Λ D t))
      (multivariateGaussian 0 (iteratedOULimitCov Λ R))) atTop (𝓝 0) := by
  have hcov_lim := tendsto_covMatrix_pathwiseStochasticConv_atTop hΛ hGP hmean hcont hcov
  have hpsd_lim := posSemidef_iteratedOULimitCov hΛ hGP hmean hcont hcov
  have hpsd_ev : ∀ᶠ t : ℝ in atTop,
      (TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t))).PosSemidef := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨hG, _⟩ := hasGaussianLaw_pathwiseStochasticConv hΛ hGP hmean hcont hcov ht
    have := hG.isGaussian_map
    exact TauCeti.posSemidef_covMatrix _ IsGaussian.memLp_two_id
  have hw := tendsto_wassersteinDist_multivariateGaussian (l := atTop) hp
    (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin m)))) hcov_lim hpsd_ev hpsd_lim
  refine hw.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [← map_pathwiseStochasticConv_eq_multivariateGaussian hΛ hGP hmean hcont hcov ht]

/-- Convergence in total variation distance of the iterated Gaussian Ornstein–Uhlenbeck convolution
$S_t \to \mathcal{N}(0, \Sigma)$ when $\Sigma$ is positive definite (`foup_arxiv.tex`,
Proposition 4.5 with positive-definiteness assumption on $\Sigma$). -/
theorem tendsto_probTvDist_iteratedGaussianOU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    (hSigma : (iteratedOULimitCov Λ R).PosDef) :
    Tendsto (fun t : ℝ ↦ probTvDist (P.map (pathwiseStochasticConv Λ D t))
      (multivariateGaussian 0 (iteratedOULimitCov Λ R))) atTop (𝓝 0) := by
  have hcov_lim := tendsto_covMatrix_pathwiseStochasticConv_atTop hΛ hGP hmean hcont hcov
  have hsym : ∀ᶠ t : ℝ in atTop,
      (TauCeti.covMatrix (P.map (pathwiseStochasticConv Λ D t))).IsSymm := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨hG, _⟩ := hasGaussianLaw_pathwiseStochasticConv hΛ hGP hmean hcont hcov ht
    have := hG.isGaussian_map
    exact Matrix.isHermitian_iff_isSymm.mp (TauCeti.isHermitian_covMatrix _)
  have htv := tendsto_probTvDist_multivariateGaussian (l := atTop)
    (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin m)))) hcov_lim hsym hSigma
  refine htv.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [← map_pathwiseStochasticConv_eq_multivariateGaussian hΛ hGP hmean hcont hcov ht]

/-- Total variation window and profile cut-off for a linear process driven by a centered,
sample-continuous, stationary Gaussian process with positive-definite limiting covariance
$\Sigma$ (`foup_arxiv.tex`, Proposition 4.5, Theorems 3.2 and 3.4 with $\sigma \equiv 1$ and
$Z \sim \mathcal{N}(0, \Sigma)$). -/
theorem iteratedGaussianOU_cutoff_tv {ΩX Ω : Type*} [MeasurableSpace ΩX] [MeasurableSpace Ω]
    {PX : Measure ΩX} [IsProbabilityMeasure PX] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {R : ℝ → Matrix (Fin m) (Fin m) ℝ} {wF : ℝ → ℝ} {w : ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    (hSigma : (iteratedOULimitCov Λ R).PosDef)
    (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hLaw : HasLinearProcessLaw Λ x PX X P (pathwiseStochasticConv Λ D))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let σ : ℝ → ℝ := fun _ ↦ 1
    let PZ : Measure (EuclideanSpace ℝ (Fin m)) := multivariateGaussian 0 (iteratedOULimitCov Λ R)
    let Z : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := id
    ((∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z)) ∧
     Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
     Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0)) ∧
    ((∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z))) ↔
     (∀ ρ : ℝ, 0 < ρ → ∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x,
      rvTvDist PZ (fun ω ↦ ρ • v₁ + Z ω) PZ Z = rvTvDist PZ (fun ω ↦ ρ • v₂ + Z ω) PZ Z)) := by
  have := hGP.isProbabilityMeasure
  intro σ PZ Z
  have hS_meas : ∀ t ≥ 0, AEMeasurable (pathwiseStochasticConv Λ D t) P := fun t ht ↦
    (hasGaussianLaw_pathwiseStochasticConv hΛ hGP hmean hcont hcov ht).1.aemeasurable
  have hZ_meas : AEMeasurable Z PZ := measurable_id.aemeasurable
  have hZ_ac : PZ.map Z ≪ volume := by
    rw [Measure.map_id]
    simpa only [PZ, TauCeti.Probability.multivariateGaussian_eq_withDensity hSigma 0] using
      withDensity_absolutelyContinuous volume _
  have hσ := isAsymptoticCutoffScale_const (zero_lt_one : (0 : ℝ) < 1)
  have hS_tv : Tendsto (fun t ↦ rvTvDist P (fun ω ↦ (σ t)⁻¹ • pathwiseStochasticConv Λ D t ω)
      PZ Z) atTop (𝓝 0) := by
    have htv := tendsto_probTvDist_iteratedGaussianOU hΛ hGP hmean hcont hcov hSigma
    refine htv.congr fun t ↦ ?_
    simp [σ, PZ, rvTvDist_def, Z, Measure.map_id]
  exact ⟨window_cutoff_tv hΛ hx hX hS_meas hZ_meas hZ_ac hσ hLaw hS_tv hw_pos hw,
    profile_cutoff_tv_iff hΛ hx hX hS_meas hZ_meas hZ_ac hσ hLaw hS_tv hw_pos hw⟩

/-- Wasserstein-$p$ ($p \ge 1$) window and profile cut-off for a linear process driven by a
centered, sample-continuous, stationary Gaussian process (`foup_arxiv.tex`, Proposition 4.5,
Theorems 3.5 and 3.6 with $\sigma \equiv 1$ and $Z \sim \mathcal{N}(0, \Sigma)$). -/
theorem iteratedGaussianOU_cutoff_wasserstein {ΩX Ω : Type*} [MeasurableSpace ΩX]
    [MeasurableSpace Ω] {PX : Measure ΩX} {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {R : ℝ → Matrix (Fin m) (Fin m) ℝ} {wF : ℝ → ℝ} {w : ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hLaw : HasLinearProcessLaw Λ x PX X P (pathwiseStochasticConv Λ D))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let σ : ℝ → ℝ := fun _ ↦ 1
    let PZ : Measure (EuclideanSpace ℝ (Fin m)) := multivariateGaussian 0 (iteratedOULimitCov Λ R)
    let Z : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := id
    ((∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vHat‖)) ∧
     Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
     Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
       (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0)) ∧
    ((∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w) * ‖v‖))) ↔
     (∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x, ‖v₁‖ = ‖v₂‖)) := by
  have := hGP.isProbabilityMeasure
  intro σ PZ Z
  have hS_lp : ∀ t ≥ 0, MemLp (pathwiseStochasticConv Λ D t) (ENNReal.ofReal p) P := fun t ht ↦ by
    obtain ⟨hG, _⟩ := hasGaussianLaw_pathwiseStochasticConv hΛ hGP hmean hcont hcov ht
    have := hG.isGaussian_map
    exact (memLp_map_measure_iff aestronglyMeasurable_id hG.aemeasurable).mp
      (IsGaussian.memLp_id _ (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  have hZ_lp : MemLp Z (ENNReal.ofReal p) PZ :=
    IsGaussian.memLp_id PZ (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hσ := isAsymptoticCutoffScale_const (zero_lt_one : (0 : ℝ) < 1)
  have hS_wp : Tendsto (fun t ↦ rvWassersteinDist p P
      (fun ω ↦ (σ t)⁻¹ • pathwiseStochasticConv Λ D t ω) PZ Z) atTop (𝓝 0) := by
    have hwp := tendsto_wassersteinDist_iteratedGaussianOU hΛ hp hGP hmean hcont hcov
    refine hwp.congr fun t ↦ ?_
    simp [σ, PZ, rvWassersteinDist_def, Z, Measure.map_id]
  exact ⟨window_cutoff_wasserstein hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS_wp hw_pos hw,
    profile_cutoff_wasserstein_iff_norm hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS_wp hw_pos hw⟩

/-! ### 2. Concrete Harmonic Gaussian Driver Witness -/

/-- Concrete non-vacuity witness for Proposition 4.5 (`iteratedGaussianOU_cutoff_tv` and
`iteratedGaussianOU_cutoff_wasserstein`): in dimension $m = 1$ with $\Lambda = 1$ and stationary
centered harmonic Gaussian driver $D_t(\omega) = (\omega_0 \cos t + \omega_1 \sin t) e_0$
($\omega \sim \mathcal{N}(0, I_2)$, $\mathcal{R}_D(s) = (\cos s)$), the repaired limiting
covariance is $\Sigma = (1/2) \succ 0$, yielding $S_t \to \mathcal{N}(0, 1/2)$ in total variation
and Wasserstein-$p$ ($p \ge 1$). -/
theorem iteratedGaussianOU_posDef_witness :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 ![Real.cos t * ω 0 + Real.sin t * ω 1]
    let R : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Real.cos s • 1
    (-Λ).IsHurwitzStable ∧ x ≠ 0 ∧ IsGaussianProcess D P ∧
      (∀ t : ℝ, ∫ ω, D t ω ∂P = 0) ∧ (∀ ω, Continuous (fun s ↦ D s ω)) ∧
      (∀ s t : ℝ, ∀ i j : Fin 1, cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) ∧
      iteratedOULimitCov Λ R = (1 / 2 : ℝ) • 1 ∧ (iteratedOULimitCov Λ R).PosDef ∧
      (∀ p : ℝ, 1 ≤ p → Tendsto (fun t ↦ wassersteinDist p (P.map (pathwiseStochasticConv Λ D t))
        (multivariateGaussian 0 (iteratedOULimitCov Λ R))) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ probTvDist (P.map (pathwiseStochasticConv Λ D t))
        (multivariateGaussian 0 (iteratedOULimitCov Λ R))) atTop (𝓝 0) := by
  intro Λ x P D R
  let K := iteratedOUKernel Λ
  have hΛ : (-Λ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hx : x ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp [x] at this
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let L (t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Real.cos t • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      Real.sin t • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e₀
  have hD_eq (t : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : D t ω = L t ω := by
    ext i; fin_cases i; simp [D, L, e₀, smul_eq_mul]
  have hD_smul (t : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
      D t ω = (Real.cos t * ω 0 + Real.sin t * ω 1) • e₀ := by
    ext i; fin_cases i; simp [D, e₀, smul_eq_mul]
  have hGP : IsGaussianProcess D P :=
    ⟨fun I ↦ ((IsGaussian.hasGaussianLaw_id (μ := P)).map_fun
      (ContinuousLinearMap.pi fun t : I ↦ L t.1)).congr
      (Eventually.of_forall fun ω ↦ funext fun t ↦ (hD_eq t.1 ω).symm)⟩
  have hmean (t : ℝ) : ∫ ω, D t ω ∂P = 0 := by
    simp_rw [hD_eq t]
    rw [(L t).integral_comp_id_comm (IsGaussian.integrable_id (μ := P)),
      integral_id_stdGaussian, map_zero]
  have hcont (ω : EuclideanSpace ℝ (Fin 2)) : Continuous (fun s ↦ D s ω) := by
    simp_rw [hD_smul]
    exact (((Real.continuous_cos.mul continuous_const).add
      (Real.continuous_sin.mul continuous_const)).smul continuous_const)
  have hcov (s t : ℝ) (i j : Fin 1) :
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j := by
    fin_cases i; fin_cases j
    have hP1 : P = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      multivariateGaussian_zero_one.symm
    have hcoord (k : Fin 2) : MemLp (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω k) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (IsGaussian.memLp_two_id (μ := P))
    have hc_kl (k l : Fin 2) :
        cov[fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω k, fun ω ↦ ω l; P] =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) k l := by
      rw [hP1]; exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one k l
    simp only [D, R, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Fin.isValue]
    change cov[(fun ω : EuclideanSpace ℝ (Fin 2) ↦ Real.cos s * ω 0) +
        fun ω ↦ Real.sin s * ω 1,
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ Real.cos t * ω 0) +
        fun ω ↦ Real.sin t * ω 1; P] = Real.cos (s - t)
    rw [covariance_add_left ((hcoord 0).const_mul _) ((hcoord 1).const_mul _)
        (((hcoord 0).const_mul _).add ((hcoord 1).const_mul _)),
      covariance_add_right ((hcoord 0).const_mul _) ((hcoord 0).const_mul _)
        ((hcoord 1).const_mul _),
      covariance_add_right ((hcoord 1).const_mul _) ((hcoord 0).const_mul _)
        ((hcoord 1).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc_kl]
    simp [Real.cos_sub]
    ring
  have hexp_one (u : ℝ) :
      NormedSpace.exp (-u • Λ) = Real.exp (-u) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.exp_smul_one (-u)
  have hK_eq (u : ℝ) : K u = Real.exp (-u) • 1 := by
    rw [show K u = iteratedOUKernel Λ u from rfl, iteratedOUKernel_def, hexp_one u,
      show Λ = 1 from rfl, one_mul]
  have hint_exp_abs : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (0 : ℝ)) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0
  have hint_exp_cos : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos u = 1 / 2 := by
    let f (u : ℝ) : ℝ := -(Real.exp (-u) * (Real.cos u - Real.sin u)) / 2
    have hderiv (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) :
        HasDerivAt f (Real.exp (-u) * Real.cos u) u := by
      have hd := (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).mul
        ((Real.hasDerivAt_cos u).sub (Real.hasDerivAt_sin u))).neg.div_const 2
      refine hd.congr_deriv ?_
      simp only [Function.comp_def, Pi.sub_apply]; ring
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.cos u) (Ioi (0 : ℝ)) volume :=
      hint_exp_abs.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one u))
    have hlim : Tendsto f atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ ?_) (tendsto_const_mul_exp_neg_atTop (1 : ℝ) one_pos))
      rw [Real.norm_eq_abs, show f u = -(Real.exp (-u) * (Real.cos u - Real.sin u)) / 2 from rfl,
        abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), neg_one_mul]
      have h2 : |Real.cos u - Real.sin u| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one u, Real.abs_sin_le_one u])
      linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-u)).le]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 hlim]
    simp [f]; norm_num
  have hint_exp_sin : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin u = 1 / 2 := by
    let f (u : ℝ) : ℝ := -(Real.exp (-u) * (Real.sin u + Real.cos u)) / 2
    have hderiv (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) :
        HasDerivAt f (Real.exp (-u) * Real.sin u) u := by
      have hd := (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).mul
        ((Real.hasDerivAt_sin u).add (Real.hasDerivAt_cos u))).neg.div_const 2
      refine hd.congr_deriv ?_
      simp only [Function.comp_def, Pi.add_apply]; ring
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.sin u) (Ioi (0 : ℝ)) volume :=
      hint_exp_abs.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one u))
    have hlim : Tendsto f atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ ?_) (tendsto_const_mul_exp_neg_atTop (1 : ℝ) one_pos))
      rw [Real.norm_eq_abs, show f u = -(Real.exp (-u) * (Real.sin u + Real.cos u)) / 2 from rfl,
        abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), neg_one_mul]
      have h2 : |Real.sin u + Real.cos u| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one u, Real.abs_cos_le_one u])
      linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-u)).le]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 hlim]
    simp [f]; norm_num
  have hSigma_eq : iteratedOULimitCov Λ R = (1 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [iteratedOULimitCov_def, Matrix.of_apply]
    change R 0 0 0 - (∫ u in Ioi (0 : ℝ), (R u * (K u)ᵀ) 0 0) -
      (∫ u in Ioi (0 : ℝ), (K u * R (-u)) 0 0) +
      (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 0) =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    have h0 : R 0 0 0 = 1 := by simp [R]
    have h1 : (∫ u in Ioi (0 : ℝ), (R u * (K u)ᵀ) 0 0) = 1 / 2 := by
      have heq : (fun u : ℝ ↦ (R u * (K u)ᵀ) 0 0) = fun u ↦ Real.exp (-u) * Real.cos u :=
        funext fun u ↦ by simp [R, hK_eq u]
      rw [heq, hint_exp_cos]
    have h2 : (∫ u in Ioi (0 : ℝ), (K u * R (-u)) 0 0) = 1 / 2 := by
      have heq : (fun u : ℝ ↦ (K u * R (-u)) 0 0) = fun u ↦ Real.exp (-u) * Real.cos u :=
        funext fun u ↦ by simp [R, hK_eq u, Real.cos_neg]; ring
      rw [heq, hint_exp_cos]
    have h3 : (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
        (K u * R (v - u) * (K v)ᵀ) 0 0) = 1 / 2 := by
      have hint_c : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.cos u) (Ioi (0 : ℝ)) volume :=
        hint_exp_abs.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one u))
      have hint_s : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.sin u) (Ioi (0 : ℝ)) volume :=
        hint_exp_abs.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one u))
      have hin (v : ℝ) : (∫ u in Ioi (0 : ℝ), (K u * R (v - u) * (K v)ᵀ) 0 0) =
          (Real.exp (-v) * Real.cos v) * (1 / 2) + (Real.exp (-v) * Real.sin v) * (1 / 2) := by
        have heq : (fun u : ℝ ↦ (K u * R (v - u) * (K v)ᵀ) 0 0) =
            fun u ↦ (Real.exp (-v) * Real.cos v) * (Real.exp (-u) * Real.cos u) +
              (Real.exp (-v) * Real.sin v) * (Real.exp (-u) * Real.sin u) :=
          funext fun u ↦ by
            simp only [R, hK_eq u, hK_eq v, Matrix.mul_apply, Matrix.transpose_apply,
              Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
              Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Real.cos_sub]
            ring
        rw [heq, integral_add (hint_c.const_mul _) (hint_s.const_mul _), integral_const_mul,
          integral_const_mul, hint_exp_cos, hint_exp_sin]
      simp_rw [hin, integral_add (hint_c.mul_const _) (hint_s.mul_const _), integral_mul_const,
        hint_exp_cos, hint_exp_sin]
      norm_num
    rw [h0, h1, h2, h3]; simp; norm_num
  have hSigma_pd : (iteratedOULimitCov Λ R).PosDef := by
    rw [hSigma_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, star_trivial, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    have hv_sq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
    linarith
  exact ⟨hΛ, hx, hGP, hmean, hcont, hcov, hSigma_eq, hSigma_pd,
    fun p hp ↦ tendsto_wassersteinDist_iteratedGaussianOU hΛ hp hGP hmean hcont hcov,
    tendsto_probTvDist_iteratedGaussianOU hΛ hGP hmean hcont hcov hSigma_pd⟩

end IteratedGaussianOU

end Papers.arxiv_2502_07911

end
