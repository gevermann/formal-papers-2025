module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.MarkovReflection
public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Stationary Ornstein–Uhlenbeck Process, Spectrum, and Heisenberg Uncertainty

Formalization of Section 4.2.1 of Christian Ferko and James Halverson,
*"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Stationary Ornstein–Uhlenbeck process (`ouCov`, `ouLaw`, `ouProcess`, `ouStationaryPDF`),
  Källén–Lehmann and covariance-kernel representations, Schwinger functions, pathwise SDE
  consistency, and `IsMQM`, `IsEuclideanInvariant`, `IsMarkovProcess`, `IsReflectionPositive`,
  `IsMixing`, and `IsOSQuantumModel`.
- OU / SHO Hamiltonian dictionary (`ouHamiltonian`, `shoHamiltonian`, `ouFokkerPlanck`),
  non-self-adjointness witness, similarity transforms, Hermite spectrum
  $E_n^{\mathrm{OU}} = \theta n$ (`ouEigenfunction`), discrete commutator (`ouDiscreteCommutator`),
  momentum second-moment limits, and Heisenberg uncertainty saturation (`ou_hup_saturation`).

## Source correspondence & errata
- `main.tex` (`arXiv:2504.05462v1`), Section 4.2.1 (lines 900–1220):
  Eq. (4.14) `\label{ou_stationary}`, Eqs. (4.14)–(4.17) `\label{ou_ham}`–`\label{ham_relation}`,
  Eq. (4.19) `\label{OU_two_point}`, Eq. (4.21) `\label{Ct_defn}`, Eqs. (4.22)–(4.23)
  `\label{psq_defn}`–`\label{pdefn}`, Table 1 `\label{tab:hup}`, Eqs. (4.24)–(4.33)
  `\label{fokker_planck_defn}`–`\label{L_to_H}`, and Hermite spectrum. Errata: None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2504_05462

/-! ### 1. Stationary Ornstein–Uhlenbeck Process (Section 4.2.1) -/

section OrnsteinUhlenbeckProcess

/-- Stationary Ornstein–Uhlenbeck two-point covariance kernel
$K_{\theta,\sigma}(t, s) = \frac{\sigma^2}{2\theta} e^{-\theta |t - s|}$ (eq. 4.19). -/
noncomputable def ouCov (θ σ t s : ℝ) : ℝ :=
  (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t - s|)

/-- Definitional unfolding of `ouCov`. -/
theorem ouCov_def (θ σ : ℝ) :
    ouCov θ σ = fun t s ↦ (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t - s|) := rfl

/-- Pointwise evaluation of `ouCov`. -/
@[simp, grind =] theorem ouCov_apply (θ σ t s : ℝ) :
    ouCov θ σ t s = (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t - s|) := rfl

/-- The Ornstein–Uhlenbeck covariance kernel admits a single-mass Källén–Lehmann spectral
representation with spectral measure $\rho = \frac{\sigma^2}{2\theta} \delta_\theta$ for
$\theta > 0$. -/
theorem isKallenLehmannTwoPoint_ouCov {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    IsKallenLehmannTwoPoint (ouCov θ σ) := by
  let ρ : Measure ℝ := (ENNReal.ofReal (σ ^ 2 / (2 * θ))) • Measure.dirac θ
  have hfin : IsFiniteMeasure ρ := ⟨by simp [ρ]⟩
  refine ⟨ρ, hfin, ?_, ?_⟩
  · dsimp [ρ]
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (Set.notMem_Iio.mpr hθ.le), smul_zero]
  · intro t s
    dsimp [ρ, ouCov]
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (div_nonneg (sq_nonneg σ) (by positivity)), smul_eq_mul]

/-- The Ornstein–Uhlenbeck covariance kernel is positive semidefinite for $\theta > 0$. -/
theorem isCovarianceKernel_ouCov {θ σ : ℝ} (hθ : 0 < θ) :
    ProbabilityTheory.IsCovarianceKernel (ouCov θ σ) :=
  (isKallenLehmannTwoPoint_ouCov hθ σ).isCovarianceKernel

/-- Canonical stationary Ornstein–Uhlenbeck path measure on `ℝ → ℝ` with mean $0$ and covariance
`ouCov θ σ` for $\theta > 0$. -/
noncomputable def ouLaw (θ σ : ℝ) (hθ : 0 < θ) : Measure (ℝ → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw 0 (ouCov θ σ) (isCovarianceKernel_ouCov hθ)

/-- Definitional unfolding of `ouLaw`. -/
theorem ouLaw_def (θ σ : ℝ) (hθ : 0 < θ) :
    ouLaw θ σ hθ =
      ProbabilityTheory.gaussianProcessLaw 0 (ouCov θ σ) (isCovarianceKernel_ouCov hθ) := rfl

instance instIsProbabilityMeasure_ouLaw (θ σ : ℝ) (hθ : 0 < θ) :
    IsProbabilityMeasure (ouLaw θ σ hθ) := by
  rw [ouLaw_def]; infer_instance

/-- Canonical coordinate Ornstein–Uhlenbeck process $X_t(\omega) = \omega(t)$ on `ℝ → ℝ`. -/
def ouProcess (t : ℝ) (ω : ℝ → ℝ) : ℝ := ω t

/-- Definitional unfolding of `ouProcess`. -/
theorem ouProcess_def : ouProcess = fun (t : ℝ) (ω : ℝ → ℝ) ↦ ω t := rfl

/-- Pointwise evaluation of `ouProcess`. -/
@[simp, grind =] theorem ouProcess_apply (t : ℝ) (ω : ℝ → ℝ) : ouProcess t ω = ω t := rfl

/-- Measurability of each time-slice of `ouProcess`. -/
theorem measurable_ouProcess (t : ℝ) : Measurable (ouProcess t) :=
  measurable_pi_apply t

/-- `ouProcess` is a Gaussian stochastic process under `ouLaw θ σ hθ`. -/
theorem isGaussianProcess_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsGaussianProcess ouProcess (ouLaw θ σ hθ) := by
  rw [ouLaw_def, ouProcess_def]
  exact isGaussianProcess_eval_gaussianProcessLaw 0 (ouCov θ σ) (isCovarianceKernel_ouCov hθ)

/-- Every one-dimensional marginal `ouProcess t` under `ouLaw θ σ hθ` has law
$\mathcal{N}(0, \sigma^2 / (2\theta))$. -/
theorem hasLaw_ouProcess (θ σ : ℝ) (hθ : 0 < θ) (t : ℝ) :
    HasLaw (ouProcess t) (gaussianReal 0 (σ ^ 2 / (2 * θ)).toNNReal) (ouLaw θ σ hθ) := by
  have h := hasLaw_eval_gaussianProcessLaw 0 (ouCov θ σ) (isCovarianceKernel_ouCov hθ) t
  have hdiag : ouCov θ σ t t = σ ^ 2 / (2 * θ) := by simp [ouCov_apply]
  simpa only [ouLaw_def, ouProcess_def, Pi.zero_apply, hdiag] using h

/-- Stationary probability density $\mathbb{P}_s(x) = \sqrt{\frac{\theta}{\pi \sigma^2}}
\exp(-\frac{\theta x^2}{\sigma^2})$ of the Ornstein–Uhlenbeck process (eq. 4.14). -/
noncomputable def ouStationaryPDF (θ σ x : ℝ) : ℝ :=
  Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-(θ * x ^ 2) / σ ^ 2)

/-- Definitional unfolding of `ouStationaryPDF`. -/
theorem ouStationaryPDF_def (θ σ : ℝ) :
    ouStationaryPDF θ σ =
      fun x ↦ Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-(θ * x ^ 2) / σ ^ 2) := rfl

/-- Pointwise evaluation of `ouStationaryPDF`. -/
@[simp, grind =] theorem ouStationaryPDF_apply (θ σ x : ℝ) :
    ouStationaryPDF θ σ x =
      Real.sqrt (θ / (Real.pi * σ ^ 2)) * Real.exp (-(θ * x ^ 2) / σ ^ 2) := rfl

/-- Equality of `ouStationaryPDF θ σ x` with `gaussianPDFReal 0 (σ ^ 2 / (2 * θ)).toNNReal x` for
$\theta > 0$ and $\sigma > 0$ (eq. 4.14). -/
theorem ouStationaryPDF_eq_gaussianPDFReal {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (x : ℝ) :
    ouStationaryPDF θ σ x =
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 / (2 * θ)).toNNReal x := by
  rw [ouStationaryPDF_apply, gaussianPDFReal_def]
  dsimp only
  have hv : ((σ ^ 2 / (2 * θ)).toNNReal : ℝ) = σ ^ 2 / (2 * θ) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hv, sub_zero]
  have h1 : (Real.sqrt (2 * Real.pi * (σ ^ 2 / (2 * θ))))⁻¹ =
      Real.sqrt (θ / (Real.pi * σ ^ 2)) := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp [hθ.ne', hσ.ne']
  have h2 : -(x ^ 2) / (2 * (σ ^ 2 / (2 * θ))) = -(θ * x ^ 2) / σ ^ 2 := by
    field_simp [hθ.ne', hσ.ne']
  rw [h1, h2]

/-- The marginal distribution of `ouProcess t` under `ouLaw θ σ hθ` has Lebesgue density
`ouStationaryPDF θ σ` (eq. 4.14). -/
theorem map_ouProcess_eq_withDensity {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (t : ℝ) :
    (ouLaw θ σ hθ).map (ouProcess t) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouStationaryPDF θ σ x)) := by
  have hv_pos : 0 < σ ^ 2 / (2 * θ) := by positivity
  have hv_ne : (σ ^ 2 / (2 * θ)).toNNReal ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hv_pos.le, NNReal.coe_zero] at this
    linarith
  rw [(hasLaw_ouProcess θ σ hθ t).map_eq, gaussianReal_of_var_ne_zero 0 hv_ne, gaussianPDF_def]
  congr 1; ext x
  rw [ouStationaryPDF_eq_gaussianPDFReal hθ hσ x]

/-- Exact one-point expectation of `ouProcess`: $\langle X_t \rangle = 0$. -/
theorem integral_ouProcess (θ σ : ℝ) (hθ : 0 < θ) (t : ℝ) :
    ∫ ω, ouProcess t ω ∂ouLaw θ σ hθ = 0 := by
  rw [ouLaw_def, ouProcess_def]
  exact integral_eval_gaussianProcessLaw 0 (ouCov θ σ) (isCovarianceKernel_ouCov hθ) t

/-- Exact two-point covariance of `ouProcess` under `ouLaw θ σ hθ`. -/
@[simp] theorem covariance_ouProcess (θ σ : ℝ) (hθ : 0 < θ) (t s : ℝ) :
    cov[ouProcess t, ouProcess s; ouLaw θ σ hθ] =
      (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t - s|) := by
  rw [ouLaw_def, ouProcess_def,
    covariance_eval_gaussianProcessLaw 0 (ouCov θ σ) (isCovarianceKernel_ouCov hθ) t s,
    ouCov_apply]

/-- Exact two-point Schwinger function of the stationary Ornstein–Uhlenbeck process (eq. 4.19):
$G^{(2)}(t, s) = \frac{\sigma^2}{2\theta} \exp(-\theta |t - s|)$. -/
theorem schwinger_two_ouProcess (θ σ : ℝ) (hθ : 0 < θ) (t s : ℝ) :
    schwinger ouProcess (ouLaw θ σ hθ) ![t, s] =
      (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t - s|) := by
  have ht := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval t).memLp_two
  have hs := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval s).memLp_two
  have hcov := covariance_eq_sub ht hs
  rw [covariance_ouProcess θ σ hθ t s, integral_ouProcess θ σ hθ t, integral_ouProcess θ σ hθ s,
    mul_zero, sub_zero] at hcov
  rw [schwinger_two_eq]
  simpa [Pi.mul_apply] using hcov.symm

/-- Two-point cluster decomposition for the stationary Ornstein–Uhlenbeck process:
$\lim_{\tau \to \infty} G^{(2)}(t_0 + \tau, s_0) = 0$. -/
theorem hasTwoPointClusterDecomposition_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    HasTwoPointClusterDecomposition ouProcess (ouLaw θ σ hθ) := by
  intro t₀ s₀
  have heq : (fun τ : ℝ ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t₀ + τ, s₀] -
      (∫ ω, ouProcess (t₀ + τ) ω ∂ouLaw θ σ hθ) * (∫ ω, ouProcess s₀ ω ∂ouLaw θ σ hθ)) =
      fun τ : ℝ ↦ (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t₀ + τ - s₀|) := by
    ext τ
    rw [schwinger_two_ouProcess θ σ hθ, integral_ouProcess θ σ hθ, integral_ouProcess θ σ hθ,
      mul_zero, sub_zero]
  rw [heq]
  have h1 : Tendsto (fun τ : ℝ ↦ t₀ + τ - s₀) atTop atTop := by
    have ht : Tendsto (fun τ : ℝ ↦ τ + (t₀ - s₀)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine ht.congr fun τ ↦ by ring
  have h2 : Tendsto (fun τ : ℝ ↦ |t₀ + τ - s₀|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp h1
  have hlin : Tendsto (fun τ : ℝ ↦ -θ * |t₀ + τ - s₀|) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ) h2
  simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (σ ^ 2 / (2 * θ))

/-- On `[0, ∞)`, the restriction of `ouLaw θ σ hθ` has the exact stationary Gaussian 1D marginal
$\mathcal{N}(0, \sigma^2 / (2\theta))$ matching the first coordinate of
`ProbabilityTheory.stationaryIndependentOU2D θ 1 (σ ^ 2) 1`. -/
theorem ouLaw_nnreg_marginal_eq_stationaryIndependentOU2D_fst {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (u : ℝ≥0) :
    ((ouLaw θ σ hθ).map (fun ω (v : ℝ≥0) ↦ ω (v : ℝ))).map (fun η : ℝ≥0 → ℝ ↦ η u) =
      (stationaryOU2DMeasure θ 1 (σ ^ 2) 1).map
        (fun ω ↦ (stationaryIndependentOU2D θ 1 (σ ^ 2) 1 ω u).1) := by
  have hm_res : Measurable (fun (ω : ℝ → ℝ) (v : ℝ≥0) ↦ ω (v : ℝ)) :=
    measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (v : ℝ)
  have h1 :
      ((ouLaw θ σ hθ).map (fun ω (v : ℝ≥0) ↦ ω (v : ℝ))).map (fun η : ℝ≥0 → ℝ ↦ η u) =
        gaussianReal 0 (σ ^ 2 / (2 * θ)).toNNReal := by
    rw [Measure.map_map (measurable_pi_apply u) hm_res]; exact (hasLaw_ouProcess θ σ hθ u).map_eq
  have hm_ou2d : Measurable (fun ω ↦ stationaryIndependentOU2D θ 1 (σ ^ 2) 1 ω u) :=
    (ContinuousMap.measurable_eval u).comp (measurable_stationaryIndependentOU2D θ 1 (σ ^ 2) 1)
  have h2 :
      (stationaryOU2DMeasure θ 1 (σ ^ 2) 1).map
          (fun ω ↦ (stationaryIndependentOU2D θ 1 (σ ^ 2) 1 ω u).1) =
        gaussianReal 0 (σ ^ 2 / (2 * θ)).toNNReal := by
    have hlaw := hasLaw_stationaryIndependentOU2D_eval hθ zero_lt_one (sq_pos_of_pos hσ)
      zero_lt_one u
    change (stationaryOU2DMeasure θ 1 (σ ^ 2) 1).map
      (Prod.fst ∘ (fun ω ↦ stationaryIndependentOU2D θ 1 (σ ^ 2) 1 ω u)) = _
    rw [← Measure.map_map measurable_fst hm_ou2d, hlaw.map_eq]
    exact (measurePreserving_fst (μ := gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * θ))))
      (ν := gaussianReal 0 (Real.toNNReal (1 / (2 * 1))))).map_eq
  exact h1.trans h2.symm

/-- On `[0, ∞)`, the restriction of `ouLaw θ σ hθ` has the exact same auto-covariance kernel as
the first coordinate of the pathwise stationary OU SDE solution
`ProbabilityTheory.stationaryIndependentOU2D θ 1 (σ ^ 2) 1`. -/
theorem ouLaw_nnreg_covariance_eq_stationaryIndependentOU2D_fst {θ σ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (u v : ℝ≥0) :
    cov[fun η : ℝ≥0 → ℝ ↦ η u, fun η : ℝ≥0 → ℝ ↦ η v;
        (ouLaw θ σ hθ).map (fun ω (w : ℝ≥0) ↦ ω (w : ℝ))] =
      cov[fun ω ↦ (stationaryIndependentOU2D θ 1 (σ ^ 2) 1 ω u).1,
        fun ω ↦ (stationaryIndependentOU2D θ 1 (σ ^ 2) 1 ω v).1;
        stationaryOU2DMeasure θ 1 (σ ^ 2) 1] := by
  have hm : Measurable (fun (ω : ℝ → ℝ) (w : ℝ≥0) ↦ ω (w : ℝ)) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (w : ℝ)
  rw [covariance_map (measurable_pi_apply u).aestronglyMeasurable
      (measurable_pi_apply v).aestronglyMeasurable hm.aemeasurable,
    covariance_stationaryIndependentOU2D_fst hθ (sq_pos_of_pos hσ) u v]
  change cov[ouProcess u, ouProcess v; ouLaw θ σ hθ] = _
  rw [covariance_ouProcess θ σ hθ, abs_sub_comm]

/-- Mean-square increment formula for the stationary Ornstein–Uhlenbeck process:
$\langle (X_t - X_s)^2 \rangle = \frac{\sigma^2}{\theta} (1 - e^{-\theta |t - s|})$. -/
theorem integral_sq_sub_ouProcess (θ σ : ℝ) (hθ : 0 < θ) (t s : ℝ) :
    ∫ ω, (ouProcess t ω - ouProcess s ω) ^ 2 ∂ouLaw θ σ hθ =
      (σ ^ 2 / θ) * (1 - Real.exp (-θ * |t - s|)) := by
  have ht := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval t).memLp_two
  have hs := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval s).memLp_two
  have hts : Integrable (fun ω ↦ ouProcess t ω * ouProcess s ω) (ouLaw θ σ hθ) :=
    ht.integrable_mul hs
  have h1 : Integrable (fun ω ↦ ouProcess t ω ^ 2 - 2 * (ouProcess t ω * ouProcess s ω))
      (ouLaw θ σ hθ) := ht.integrable_sq.sub (hts.const_mul 2)
  have hpt : (fun ω ↦ (ouProcess t ω - ouProcess s ω) ^ 2) =
      fun ω ↦ (ouProcess t ω ^ 2 - 2 * (ouProcess t ω * ouProcess s ω)) + ouProcess s ω ^ 2 := by
    ext ω; ring
  rw [hpt, integral_add h1 hs.integrable_sq, integral_sub ht.integrable_sq (hts.const_mul 2),
    integral_const_mul]
  have hdiag (r : ℝ) : ∫ ω, ouProcess r ω ^ 2 ∂ouLaw θ σ hθ = σ ^ 2 / (2 * θ) := by
    simpa [pow_two, schwinger_two_eq] using schwinger_two_ouProcess θ σ hθ r r
  have hcross : ∫ ω, ouProcess t ω * ouProcess s ω ∂ouLaw θ σ hθ =
      (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |t - s|) := by
    rw [← schwinger_two_eq, schwinger_two_ouProcess θ σ hθ t s]
  rw [hdiag t, hdiag s, hcross]; ring

/-- The stationary Ornstein–Uhlenbeck process is a minimal quantum mechanical model (`IsMQM`). -/
theorem isMQM_ouProcess (θ σ : ℝ) (hθ : 0 < θ) : IsMQM ouProcess (ouLaw θ σ hθ) := by
  rw [isMQM_iff]
  refine ⟨inferInstance, measurable_ouProcess,
    fun t ↦ ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval t).memLp_two, fun s ↦ ?_⟩
  simp_rw [integral_sq_sub_ouProcess θ σ hθ _ s]
  have hc : Continuous (fun t : ℝ ↦ (σ ^ 2 / θ) * (1 - Real.exp (-θ * |t - s|))) := by fun_prop
  simpa using hc.tendsto s

private lemma ou_map_time_reparam {θ σ : ℝ} (hθ : 0 < θ) (φ : ℝ → ℝ)
    (hcov : ∀ u v, |φ u - φ v| = |u - v|) {n : ℕ} (t : Fin n → ℝ) :
    (ouLaw θ σ hθ).map (fun ω (i : Fin n) ↦ ouProcess (t i) ω) =
      (ouLaw θ σ hθ).map (fun ω (i : Fin n) ↦ ouProcess (φ (t i)) ω) := by
  let Y : ℝ → (ℝ → ℝ) → ℝ := fun u ω ↦ ouProcess (φ u) ω
  have hY_meas : ∀ u, Measurable (Y u) := fun u ↦ measurable_ouProcess (φ u)
  have hY_cov : ∀ u v, cov[Y u, Y v; ouLaw θ σ hθ] = ouCov θ σ u v := fun u v ↦ by
    change cov[ouProcess (φ u), ouProcess (φ v); ouLaw θ σ hθ] = _
    rw [covariance_ouProcess θ σ hθ, ouCov_apply, hcov]
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas
    ((isGaussianProcess_ouProcess θ σ hθ).comp_right φ)
    (fun u ↦ integral_ouProcess θ σ hθ (φ u)) hY_cov
  have hmap_eq : (ouLaw θ σ hθ).map (fun ω u ↦ ouProcess (φ u) ω) = ouLaw θ σ hθ := by
    rw [hmap]; rfl
  have hproj : Measurable (fun (η : ℝ → ℝ) (i : Fin n) ↦ η (t i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (t i)
  have heq := congrArg (Measure.map (fun (η : ℝ → ℝ) (i : Fin n) ↦ η (t i))) hmap_eq
  rw [Measure.map_map hproj (measurable_pi_iff.mpr hY_meas)] at heq
  exact heq.symm

/-- The stationary Ornstein–Uhlenbeck process is stationary (`IsStationary`). -/
theorem isStationary_ouProcess (θ σ : ℝ) (hθ : 0 < θ) : IsStationary ouProcess (ouLaw θ σ hθ) :=
  isStationary_iff.mpr fun τ _ t ↦
    ou_map_time_reparam hθ (fun u ↦ u + τ) (fun u v ↦ by congr 1; ring) t

/-- The stationary Ornstein–Uhlenbeck process is time-reflection symmetric (`IsTimeSymmetric`). -/
theorem isTimeSymmetric_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsTimeSymmetric ouProcess (ouLaw θ σ hθ) :=
  isTimeSymmetric_iff.mpr fun _ t ↦ ou_map_time_reparam hθ Neg.neg
    (fun u v ↦ by rw [← abs_neg]; congr 1; ring) t

/-- The stationary Ornstein–Uhlenbeck process is Euclidean invariant (`IsEuclideanInvariant`,
Osterwalder–Schrader axiom `(E1)`). -/
theorem isEuclideanInvariant_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsEuclideanInvariant ouProcess (ouLaw θ σ hθ) :=
  isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
    ⟨isStationary_ouProcess θ σ hθ, isTimeSymmetric_ouProcess θ σ hθ⟩

private lemma ou_cov_residual_zero {θ σ u s r : ℝ} (hθ : 0 < θ) (hrs : r ≤ s) (hsu : s ≤ u) :
    cov[ouProcess u, ouProcess r; ouLaw θ σ hθ] -
      Real.exp (-θ * (u - s)) * cov[ouProcess s, ouProcess r; ouLaw θ σ hθ] = 0 := by
  rw [covariance_ouProcess θ σ hθ u r, covariance_ouProcess θ σ hθ s r,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    mul_left_comm (Real.exp (-θ * (u - s))), ← Real.exp_add]
  have he : -θ * (u - s) + -θ * (s - r) = -θ * (u - r) := by ring
  rw [he, sub_self]

/-- The stationary Ornstein–Uhlenbeck process satisfies the Markov property (`IsMarkovProcess`). -/
theorem isMarkovProcess_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsMarkovProcess ouProcess (ouLaw θ σ hθ) := by
  refine IsMarkovProcess.of_pastSigma measurable_ouProcess fun s u hsu g hg ⟨C, hC⟩ ↦ ?_
  let α : ℝ := Real.exp (-θ * (u - s))
  let Z : (ℝ → ℝ) → ℝ := fun ω ↦ ouProcess u ω - α * ouProcess s ω
  have hZ_meas : Measurable Z := (measurable_ouProcess u).sub ((measurable_ouProcess s).const_mul α)
  have hXY_gauss : IsGaussianProcess
      (Sum.elim (fun (_ : Unit) ↦ Z) (fun (r : Set.Iic s) ↦ ouProcess r.1)) (ouLaw θ σ hθ) := by
    classical
    refine (isGaussianProcess_ouProcess θ σ hθ).of_isGaussianProcess fun idx ↦ ?_
    rcases idx with _ | r
    · refine ⟨{s, u}, ContinuousLinearMap.proj (R := ℝ) (ι := ({s, u} : Finset ℝ)) ⟨u, by simp⟩ -
        α • ContinuousLinearMap.proj (R := ℝ) (ι := ({s, u} : Finset ℝ)) ⟨s, by simp⟩,
        fun _ ↦ by simp [Z]⟩
    · refine ⟨{r.1}, ContinuousLinearMap.proj (R := ℝ) (ι := ({r.1} : Finset ℝ)) ⟨r.1, by simp⟩,
        fun _ ↦ by simp⟩
  have hcov_zero (_ : Unit) (r : Set.Iic s) : cov[Z, ouProcess r.1; ouLaw θ σ hθ] = 0 := by
    have h1 := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval u).memLp_two
    have h2 := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval s).memLp_two
    have hr := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval r.1).memLp_two
    change cov[fun ω ↦ ouProcess u ω - α * ouProcess s ω, ouProcess r.1; ouLaw θ σ hθ] = 0
    rw [covariance_fun_sub_left h1 (h2.const_mul α) hr, covariance_const_mul_left]
    exact ou_cov_residual_zero hθ r.2 hsu.le
  have hind_sigma : Indep (MeasurableSpace.comap (fun ω (_ : Unit) ↦ Z ω) inferInstance)
      (MeasurableSpace.comap (fun ω (r : Set.Iic s) ↦ ouProcess r.1 ω) inferInstance)
      (ouLaw θ σ hθ) :=
    (IndepFun_iff_Indep _ _ _).mp (IsGaussianProcess.indepFun_of_covariance_eq_zero hXY_gauss
      (fun _ ↦ hZ_meas.aemeasurable) (fun r ↦ (measurable_ouProcess r.1).aemeasurable) hcov_zero)
  have hZ_le : MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun ω (_ : Unit) ↦ Z ω) inferInstance := by
    rw [show Z = (fun y : Unit → ℝ ↦ y ()) ∘ (fun ω (_ : Unit) ↦ Z ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
  have hpast_le : pastSigma ouProcess s ≤
      MeasurableSpace.comap (fun ω (r : Set.Iic s) ↦ ouProcess r.1 ω) inferInstance := by
    rw [pastSigma_def]
    refine iSup₂_le fun r hr ↦ ?_
    rw [timeSigma_def, show ouProcess r =
      (fun y : Set.Iic s → ℝ ↦ y ⟨r, hr⟩) ∘ (fun ω (q : Set.Iic s) ↦ ouProcess q.1 ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨r, hr⟩ : Set.Iic s)).comap_le
  have h_sm : StronglyMeasurable[timeSigma ouProcess s ⊔ MeasurableSpace.comap Z inferInstance]
      (fun ω ↦ g (ouProcess u ω)) := by
    rw [show ouProcess u = fun ω ↦ α * ouProcess s ω + Z ω from by ext ω; simp [Z]]
    have hs_m : @Measurable (ℝ → ℝ) ℝ
        (timeSigma ouProcess s ⊔ MeasurableSpace.comap Z inferInstance) inferInstance
        (ouProcess s) :=
      (@measurable_iff_comap_le _ _ _ inferInstance _).mpr
        (by rw [← timeSigma_def ouProcess s]; exact le_sup_left)
    have hZ_m : @Measurable (ℝ → ℝ) ℝ
        (timeSigma ouProcess s ⊔ MeasurableSpace.comap Z inferInstance) inferInstance Z :=
      (@measurable_iff_comap_le _ _ _ inferInstance _).mpr le_sup_right
    exact (hg.comp ((hs_m.const_mul α).add hZ_m)).stronglyMeasurable
  have hint : Integrable (fun ω ↦ g (ouProcess u ω)) (ouLaw θ σ hθ) :=
    Integrable.mono' (integrable_const (max C 0))
      (hg.comp (measurable_ouProcess u)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hC _).trans (le_max_left C 0))
  exact
    (indep_of_indep_of_le hind_sigma hZ_le hpast_le).symm.condExp_eq_of_le_of_stronglyMeasurable_sup
      (timeSigma_le_pastSigma ouProcess le_rfl)
      (pastSigma_le_ambient measurable_ouProcess s) hZ_meas.comap_le h_sm hint

/-- The stationary Ornstein–Uhlenbeck process is reflection positive (`IsReflectionPositive`,
Osterwalder–Schrader axiom `(E4)`). -/
theorem isReflectionPositive_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsReflectionPositive ouProcess (ouLaw θ σ hθ) :=
  (isMarkovProcess_ouProcess θ σ hθ).isReflectionPositive_of_isTimeSymmetric
    measurable_ouProcess (isTimeSymmetric_ouProcess θ σ hθ)

private lemma hasCompactSupport_uniform_bound {α : Type*} [TopologicalSpace α] {g : α → ℝ}
    (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  by_cases hne : (tsupport g).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := hg_supp.exists_isMaxOn hne hg_cont.abs.continuousOn
    refine ⟨|g x₀|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact hx₀ hx
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact abs_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport g := by rw [hne]; exact Set.notMem_empty x
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  simp

private lemma isMixing_ouProcess_zero_dim {p q : ℕ} {t : Fin p → ℝ} {s : Fin q → ℝ}
    {P : Measure (ℝ → ℝ)} [IsProbabilityMeasure P]
    {f : (Fin p → ℝ) → ℝ} {g : (Fin q → ℝ) → ℝ} (h0 : p = 0 ∨ q = 0) :
    Tendsto (fun τ : ℝ ↦
        (∫ ω, f (fun i ↦ ouProcess (t i) ω) * g (fun j ↦ ouProcess (s j + τ) ω) ∂P) -
          (∫ ω, f (fun i ↦ ouProcess (t i) ω) ∂P) *
            (∫ ω, g (fun j ↦ ouProcess (s j + τ) ω) ∂P))
      atTop (𝓝 0) := by
  rcases h0 with rfl | rfl
  · have hz : (fun τ : ℝ ↦ (∫ ω, f (fun i ↦ ouProcess (t i) ω) *
        g (fun j ↦ ouProcess (s j + τ) ω) ∂P) - (∫ ω, f (fun i ↦ ouProcess (t i) ω) ∂P) *
        (∫ ω, g (fun j ↦ ouProcess (s j + τ) ω) ∂P)) = fun _ ↦ 0 := by
      ext τ; simp_rw [show ∀ ω, f (fun i ↦ ouProcess (t i) ω) = f 0 from fun _ ↦
        congrArg f (Subsingleton.elim _ 0)]
      rw [integral_const_mul, integral_const, probReal_univ, one_smul, sub_self]
    rw [hz]; exact tendsto_const_nhds
  · have hz : (fun τ : ℝ ↦ (∫ ω, f (fun i ↦ ouProcess (t i) ω) *
        g (fun j ↦ ouProcess (s j + τ) ω) ∂P) - (∫ ω, f (fun i ↦ ouProcess (t i) ω) ∂P) *
        (∫ ω, g (fun j ↦ ouProcess (s j + τ) ω) ∂P)) = fun _ ↦ 0 := by
      ext τ; simp_rw [show ∀ ω, g (fun j ↦ ouProcess (s j + τ) ω) = g 0 from fun _ ↦
        congrArg g (Subsingleton.elim _ 0)]
      rw [integral_mul_const, integral_const, probReal_univ, one_smul, sub_self]
    rw [hz]; exact tendsto_const_nhds

/-- The stationary Ornstein–Uhlenbeck process is cylindrical mixing (`IsMixing`,
Osterwalder–Schrader axiom `(E3)`). -/
theorem isMixing_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsMixing ouProcess (ouLaw θ σ hθ) := by
  classical
  rw [isMixing_iff]
  intro p q t s f g hf ⟨C, hC⟩ hg ⟨D, hD⟩
  let P := ouLaw θ σ hθ
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact isMixing_ouProcess_zero_dim (Or.inl rfl)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact isMixing_ouProcess_zero_dim (Or.inr rfl)
  let T : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ t
  have ht_le_T (i : Fin p) : t i ≤ T := Finset.le_sup' t (Finset.mem_univ i)
  let sMin : ℝ := Finset.univ.inf' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ s
  have hsMin_le (j : Fin q) : sMin ≤ s j := Finset.inf'_le s (Finset.mem_univ j)
  let μ₀ : Measure ℝ := gaussianReal 0 (σ ^ 2 / (2 * θ)).toNNReal
  let Q : Measure ((ℝ → ℝ) × ℝ) := P.prod μ₀
  have hmp₁ := measurePreserving_fst (μ := P) (ν := μ₀)
  have hmp₂ := measurePreserving_snd (μ := P) (ν := μ₀)
  let ν : Measure (Fin q → ℝ) := P.map (fun ω j ↦ ouProcess (s j) ω)
  have hν_map (τ : ℝ) : P.map (fun ω j ↦ ouProcess (s j + τ) ω) = ν :=
    (isStationary_ouProcess θ σ hθ τ q s).symm
  let C₀ := max C 0; let D₀ := max D 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hC_le (x) : |f x| ≤ C₀ := (hC x).trans (le_max_left C 0)
  have hD_le (y) : |g y| ≤ D₀ := (hD y).trans (le_max_left D 0)
  have hg_int_ν : Integrable g ν := Integrable.mono' (integrable_const D₀) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hD_le y)
  let L₁ : ℝ := ∫ p : (ℝ → ℝ) × ℝ, |p.1 T - p.2| ∂Q
  have hL₁_int : Integrable (fun p : (ℝ → ℝ) × ℝ ↦ |p.1 T - p.2|) Q :=
    ((hmp₁.integrable_comp (measurable_ouProcess T).aestronglyMeasurable).2
      ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval T).integrable |>.sub
      ((hmp₂.integrable_comp aestronglyMeasurable_id).2
        ((memLp_id_gaussianReal 1).integrable le_rfl))).abs
  have hL₁ : 0 ≤ L₁ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨g₀, hg₀_supp, hg₀_l1, hg₀_cont, _⟩ :=
    hg_int_ν.exists_hasCompactSupport_integral_sub_le (ε := ε / (4 * (C₀ + 1))) (by positivity)
  obtain ⟨M₀, hM₀, hM₀_le⟩ := hasCompactSupport_uniform_bound hg₀_supp hg₀_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuous_iff.mp
    (hg₀_supp.uniformContinuous_of_continuous hg₀_cont)) (ε / (4 * (C₀ + 1))) (by positivity)
  let τ₀ := T - sMin + (1 / θ) * Real.log (4 * (C₀ + 1) * (2 * M₀ + 1) * (L₁ + 1) / (δ * ε) + 1)
  refine ⟨τ₀, fun τ hτ ↦ ?_⟩
  have h_sMin_tau : T ≤ sMin + τ := by
    have hlog := Real.log_nonneg (le_add_of_nonneg_left (by positivity) :
      1 ≤ 4 * (C₀ + 1) * (2 * M₀ + 1) * (L₁ + 1) / (δ * ε) + 1)
    linarith [mul_nonneg (one_div_nonneg.mpr hθ.le) hlog]
  have hT_le_s (j : Fin q) : T ≤ s j + τ := h_sMin_tau.trans (by linarith [hsMin_le j])
  let α : Fin q → ℝ := fun j ↦ Real.exp (-θ * (s j + τ - T))
  let U : ((ℝ → ℝ) × ℝ) → (Fin p → ℝ) := fun ωz i ↦ ouProcess (t i) ωz.1
  let Xτ : ((ℝ → ℝ) × ℝ) → (Fin q → ℝ) := fun ωz j ↦ ouProcess (s j + τ) ωz.1
  let Rτ : (ℝ → ℝ) → (Fin q → ℝ) := fun ω j ↦ ouProcess (s j + τ) ω - α j * ouProcess T ω
  let Yτ : ((ℝ → ℝ) × ℝ) → (Fin q → ℝ) := fun ωz j ↦ Rτ ωz.1 j + α j * ωz.2
  have hU_meas : Measurable U :=
    Measurable.of_eval fun i ↦ (measurable_ouProcess _).comp measurable_fst
  have hXτ_meas : Measurable Xτ :=
    Measurable.of_eval fun j ↦ (measurable_ouProcess _).comp measurable_fst
  have hRτ_meas : Measurable Rτ := Measurable.of_eval fun j ↦
    (measurable_ouProcess _).sub ((measurable_ouProcess T).const_mul (α j))
  have hYτ_meas : Measurable Yτ := Measurable.of_eval fun j ↦
    (((measurable_pi_apply j).comp hRτ_meas).comp measurable_fst).add
      (measurable_snd.const_mul (α j))
  have hUR_gauss : IsGaussianProcess
      (Sum.elim (fun i : Fin p ↦ ouProcess (t i)) (fun j : Fin q ↦ fun ω ↦ Rτ ω j)) P := by
    refine (isGaussianProcess_ouProcess θ σ hθ).of_isGaussianProcess fun idx ↦ ?_
    rcases idx with i | j
    · refine ⟨{t i}, ContinuousLinearMap.proj (R := ℝ) (ι := ({t i} : Finset ℝ)) ⟨t i, by simp⟩,
        fun _ ↦ by simp⟩
    · refine ⟨{T, s j + τ},
        ContinuousLinearMap.proj (R := ℝ) (ι := ({T, s j + τ} : Finset ℝ)) ⟨s j + τ, by simp⟩ -
        α j • ContinuousLinearMap.proj (R := ℝ) (ι := ({T, s j + τ} : Finset ℝ)) ⟨T, by simp⟩,
        fun _ ↦ by simp [Rτ]⟩
  have hUR_cov (i : Fin p) (j : Fin q) : cov[ouProcess (t i), fun ω ↦ Rτ ω j; P] = 0 := by
    have hti := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (t i)).memLp_two
    have hsj := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (s j + τ)).memLp_two
    have hT := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval T).memLp_two
    change cov[ouProcess (t i), fun ω ↦ ouProcess (s j + τ) ω - α j * ouProcess T ω; P] = 0
    rw [covariance_fun_sub_right hti hsj (hT.const_mul (α j)), covariance_const_mul_right,
      covariance_comm (ouProcess (t i)), covariance_comm (ouProcess (t i))]
    exact ou_cov_residual_zero hθ (ht_le_T i) (hT_le_s j)
  have hUR_indep : IndepFun (fun ω i ↦ ouProcess (t i) ω) Rτ P :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hUR_gauss
      (fun i ↦ (measurable_ouProcess (t i)).aemeasurable)
      (fun j ↦ ((measurable_pi_apply j).comp hRτ_meas).aemeasurable) hUR_cov
  have hUY_indep : IndepFun U Yτ Q := by
    have h_pair_indep : IndepFun U (fun ωz : (ℝ → ℝ) × ℝ ↦ (Rτ ωz.1, ωz.2)) Q := by
      have hm_pair : Measurable (fun ωz : (ℝ → ℝ) × ℝ ↦ (Rτ ωz.1, ωz.2)) :=
        (hRτ_meas.comp measurable_fst).prodMk measurable_snd
      rw [indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hm_pair.aemeasurable]
      let Φ : (ℝ → ℝ) → (Fin p → ℝ) × (Fin q → ℝ) := fun ω ↦ (fun i ↦ ouProcess (t i) ω, Rτ ω)
      have hΦ_meas : Measurable Φ :=
        (Measurable.of_eval fun i ↦ measurable_ouProcess (t i)).prodMk hRτ_meas
      have hUR_map : P.map Φ = (P.map (fun ω i ↦ ouProcess (t i) ω)).prod (P.map Rτ) :=
        (indepFun_iff_map_prod_eq_prod_map_map
          (Measurable.of_eval fun i ↦ measurable_ouProcess (t i)).aemeasurable
          hRτ_meas.aemeasurable).mp hUR_indep
      have hmap_l : Q.map (fun ωz : (ℝ → ℝ) × ℝ ↦ (U ωz, (Rτ ωz.1, ωz.2))) =
          (((P.map (fun ω i ↦ ouProcess (t i) ω)).prod (P.map Rτ)).prod μ₀).map
            MeasurableEquiv.prodAssoc := by
        change Q.map (MeasurableEquiv.prodAssoc ∘ Prod.map Φ id) = _
        rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hΦ_meas.prodMap measurable_id)]
        dsimp [Q]; rw [← Measure.map_prod_map P μ₀ hΦ_meas measurable_id, hUR_map, Measure.map_id]
        rfl
      have hQU : Q.map U = P.map (fun ω i ↦ ouProcess (t i) ω) := by
        change (P.prod μ₀).map ((fun ω i ↦ ouProcess (t i) ω) ∘ Prod.fst) = _
        rw [← Measure.map_map (Measurable.of_eval fun i ↦ measurable_ouProcess (t i))
          measurable_fst, hmp₁.map_eq]
      have hQR : Q.map (fun ωz : (ℝ → ℝ) × ℝ ↦ (Rτ ωz.1, ωz.2)) = (P.map Rτ).prod μ₀ := by
        change (P.prod μ₀).map (Prod.map Rτ id) = _
        rw [← Measure.map_prod_map P μ₀ hRτ_meas measurable_id, Measure.map_id]
      rw [hmap_l, hQU, hQR]
      exact (MeasureTheory.measurePreserving_prodAssoc (P.map fun ω i ↦ ouProcess (t i) ω)
        (P.map Rτ) μ₀).map_eq
    exact h_pair_indep.comp measurable_id (Measurable.of_eval fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).add (measurable_snd.const_mul (α j)))
  have hYτ_law : Q.map Yτ = ν := by
    rw [← hν_map τ]
    let I : Finset ℝ := insert T (Finset.univ.image fun j ↦ s j + τ)
    have hI_gauss : HasGaussianLaw (fun ωz : (ℝ → ℝ) × ℝ ↦ I.restrict ωz.1) Q :=
      ⟨((Finset.measurable_restrict I).comp measurable_fst).aemeasurable, by
        change IsGaussian (Q.map (I.restrict ∘ Prod.fst))
        rw [← Measure.map_map (Finset.measurable_restrict I) measurable_fst, hmp₁.map_eq]
        exact ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw I).isGaussian_map⟩
    have hZ_gauss : HasGaussianLaw (fun ωz : (ℝ → ℝ) × ℝ ↦ ωz.2) Q :=
      ⟨measurable_snd.aemeasurable, by rw [hmp₂.map_eq]; infer_instance⟩
    have hIZ_gauss := ((indepFun_prod_fst_snd P μ₀).comp (Finset.measurable_restrict I)
      measurable_id).hasGaussianLaw hI_gauss hZ_gauss
    let L₀ : (I → ℝ) × ℝ →L[ℝ] (Fin q → ℝ) :=
      { toFun := fun p j ↦
          (p.1 ⟨s j + τ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ -
            α j * p.1 ⟨T, Finset.mem_insert_self T _⟩) + α j * p.2
        map_add' := fun _ _ ↦ by ext j; simp; ring
        map_smul' := fun _ _ ↦ by ext j; simp; ring }
    have hYτ_gauss : HasGaussianLaw Yτ Q :=
      (show Yτ = L₀ ∘ (fun ωz : (ℝ → ℝ) × ℝ ↦ (I.restrict ωz.1, ωz.2)) by
        ext ωz j; simp [L₀, Yτ, Rτ, Finset.restrict_def]) ▸ hIZ_gauss.map L₀
    let X_P : (ℝ → ℝ) → (Fin q → ℝ) := fun ω j ↦ ouProcess (s j + τ) ω
    have hXP_gauss : HasGaussianLaw X_P P := by
      let L₁ : (I → ℝ) →L[ℝ] (Fin q → ℝ) :=
        { toFun := fun p j ↦
            p ⟨s j + τ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
          map_add' := fun _ _ ↦ by ext j; simp
          map_smul' := fun _ _ ↦ by ext j; simp }
      exact (show X_P = L₁ ∘ (fun ω ↦ I.restrict ω) by
        ext ω j; simp [L₁, X_P, Finset.restrict_def]) ▸
        ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw I).map L₁
    have hYτ_eval_int (j : Fin q) : ∫ ωz, Yτ ωz j ∂Q = 0 := by
      have h1 : Integrable (fun ωz : (ℝ → ℝ) × ℝ ↦ ouProcess (s j + τ) ωz.1) (P.prod μ₀) :=
        (hmp₁.integrable_comp (measurable_ouProcess _).aestronglyMeasurable).2
          ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (s j + τ)).integrable
      have h2 : Integrable (fun ωz : (ℝ → ℝ) × ℝ ↦ α j * ouProcess T ωz.1) (P.prod μ₀) :=
        (hmp₁.integrable_comp ((measurable_ouProcess T).const_mul _).aestronglyMeasurable).2
          (((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval T).integrable.const_mul (α j))
      have h3 : Integrable (fun ωz : (ℝ → ℝ) × ℝ ↦ α j * ωz.2) (P.prod μ₀) :=
        (hmp₂.integrable_comp (measurable_id.const_mul _).aestronglyMeasurable).2
          (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul (α j))
      rw [show Q = P.prod μ₀ from rfl,
        show (fun ωz : (ℝ → ℝ) × ℝ ↦ Yτ ωz j) =
            fun ωz ↦ (ouProcess (s j + τ) ωz.1 - α j * ouProcess T ωz.1) + α j * ωz.2 from rfl,
        integral_add (f := fun ωz : (ℝ → ℝ) × ℝ ↦ ouProcess (s j + τ) ωz.1 - α j * ouProcess T ωz.1)
          (g := fun ωz : (ℝ → ℝ) × ℝ ↦ α j * ωz.2) (h1.sub h2) h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul,
        ← integral_map measurable_fst.aemeasurable (measurable_ouProcess _).aestronglyMeasurable,
        ← integral_map measurable_fst.aemeasurable (measurable_ouProcess T).aestronglyMeasurable,
        show (∫ a : (ℝ → ℝ) × ℝ, a.2 ∂(P.prod μ₀)) = ∫ a : (ℝ → ℝ) × ℝ, id (Prod.snd a) ∂(P.prod μ₀)
          from rfl,
        ← integral_map (f := id) measurable_snd.aemeasurable aestronglyMeasurable_id,
        hmp₁.map_eq, hmp₂.map_eq, integral_ouProcess θ σ hθ, integral_ouProcess θ σ hθ]
      dsimp [μ₀]
      rw [integral_id_gaussianReal]
      ring
    have hYτ_cov (i j : Fin q) :
        cov[fun ωz ↦ Yτ ωz i, fun ωz ↦ Yτ ωz j; Q] = cov[fun ω ↦ X_P ω i, fun ω ↦ X_P ω j; P] := by
      have hR_lp (k : Fin q) : MemLp (fun ωz : (ℝ → ℝ) × ℝ ↦ Rτ ωz.1 k) 2 Q :=
        (((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (s k + τ)).memLp_two.sub
          (((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval T).memLp_two.const_mul
            (α k))).comp_measurePreserving hmp₁
      have hZ_lp (k : Fin q) : MemLp (fun ωz : (ℝ → ℝ) × ℝ ↦ α k * ωz.2) 2 Q :=
        ((memLp_id_gaussianReal 2).const_mul (α k)).comp_measurePreserving hmp₂
      have hRZ (k l : Fin q) :
          IndepFun (fun ωz : (ℝ → ℝ) × ℝ ↦ Rτ ωz.1 k) (fun ωz : (ℝ → ℝ) × ℝ ↦ α l * ωz.2) Q :=
        (indepFun_prod_fst_snd P μ₀).comp ((measurable_pi_apply k).comp hRτ_meas)
          (measurable_id.const_mul (α l))
      change cov[(fun ωz ↦ Rτ ωz.1 i) + (fun ωz ↦ α i * ωz.2),
        (fun ωz ↦ Rτ ωz.1 j) + (fun ωz ↦ α j * ωz.2); Q] = _
      rw [covariance_add_left (hR_lp i) (hZ_lp i) ((hR_lp j).add (hZ_lp j)),
        covariance_add_right (hR_lp i) (hR_lp j) (hZ_lp j),
        covariance_add_right (hZ_lp i) (hR_lp j) (hZ_lp j),
        (hRZ i j).covariance_eq_zero (hR_lp i) (hZ_lp j),
        (hRZ j i).symm.covariance_eq_zero (hZ_lp i) (hR_lp j), add_zero, zero_add]
      have hcov_RR :
          cov[fun ωz : (ℝ → ℝ) × ℝ ↦ Rτ ωz.1 i, fun ωz : (ℝ → ℝ) × ℝ ↦ Rτ ωz.1 j; Q] =
            cov[fun ω ↦ X_P ω i, fun ω ↦ X_P ω j; P] - α i * α j * (σ ^ 2 / (2 * θ)) := by
        have hcov_fst :
            cov[fun ωz : (ℝ → ℝ) × ℝ ↦ Rτ ωz.1 i, fun ωz : (ℝ → ℝ) × ℝ ↦ Rτ ωz.1 j; P.prod μ₀] =
              cov[fun ω ↦ Rτ ω i, fun ω ↦ Rτ ω j; P] := by
          change cov[((fun f : Fin q → ℝ ↦ f i) ∘ Rτ) ∘ Prod.fst,
            ((fun f : Fin q → ℝ ↦ f j) ∘ Rτ) ∘ Prod.fst; P.prod μ₀] = _
          rw [← covariance_map
            ((measurable_pi_apply i).comp hRτ_meas).aestronglyMeasurable
            ((measurable_pi_apply j).comp hRτ_meas).aestronglyMeasurable
            measurable_fst.aemeasurable, hmp₁.map_eq]
          rfl
        rw [show Q = P.prod μ₀ from rfl, hcov_fst]
        have hi := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (s i + τ)).memLp_two
        have hj := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (s j + τ)).memLp_two
        have hT := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval T).memLp_two
        change cov[ouProcess (s i + τ) - fun ω ↦ α i * ouProcess T ω,
          ouProcess (s j + τ) - fun ω ↦ α j * ouProcess T ω; P] = _
        have hcov_eq : cov[ouProcess (s i + τ), ouProcess (s j + τ); P] =
            cov[fun ω ↦ X_P ω i, fun ω ↦ X_P ω j; P] := rfl
        rw [covariance_sub_left (μ := P) hi (hT.const_mul (α i)) (hj.sub (hT.const_mul (α j))),
          covariance_sub_right (μ := P) hi hj (hT.const_mul (α j)),
          covariance_sub_right (μ := P) (hT.const_mul (α i)) hj (hT.const_mul (α j)),
          covariance_const_mul_left, covariance_const_mul_right,
          covariance_const_mul_left, covariance_const_mul_right,
          covariance_ouProcess θ σ hθ (s i + τ) T, covariance_ouProcess θ σ hθ T (s j + τ),
          covariance_ouProcess θ σ hθ T T, abs_of_nonneg (by linarith [hT_le_s i]),
          abs_sub_comm T (s j + τ), abs_of_nonneg (by linarith [hT_le_s j]), hcov_eq]
        dsimp [α]
        simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
        ring
      have hcov_ZZ :
          cov[fun ωz : (ℝ → ℝ) × ℝ ↦ α i * ωz.2, fun ωz : (ℝ → ℝ) × ℝ ↦ α j * ωz.2; Q] =
            α i * α j * (σ ^ 2 / (2 * θ)) := by
        have hcov_snd :
            cov[fun ωz : (ℝ → ℝ) × ℝ ↦ ωz.2, fun ωz ↦ ωz.2; P.prod μ₀] = cov[id, id; μ₀] := by
          change cov[id ∘ Prod.snd, id ∘ Prod.snd; P.prod μ₀] = cov[id, id; μ₀]
          rw [← covariance_map aestronglyMeasurable_id aestronglyMeasurable_id
            measurable_snd.aemeasurable, hmp₂.map_eq]
        rw [show Q = P.prod μ₀ from rfl, covariance_const_mul_left, covariance_const_mul_right,
          hcov_snd, covariance_self aemeasurable_id, variance_id_gaussianReal,
          Real.coe_toNNReal _ (by positivity)]
        ring
      rw [hcov_RR, hcov_ZZ, sub_add_cancel]
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    have hL_eq (x : Fin q → ℝ) : L x = ∑ j : Fin q, L (Pi.single j 1) * x j := by
      have hx : x = ∑ j : Fin q, x j • Pi.single j 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    have hmeanY : ∫ ωz, L (Yτ ωz) ∂Q = 0 := by
      rw [show (fun ωz ↦ L (Yτ ωz)) = fun ωz ↦ ∑ j : Fin q, L (Pi.single j 1) * Yτ ωz j from
            funext fun _ ↦ hL_eq _,
        integral_finsetSum _ fun j _ ↦ ((hYτ_gauss.eval j).integrable.const_mul _)]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hYτ_eval_int j, mul_zero]
    have hmeanX : ∫ ω, L (X_P ω) ∂P = 0 := by
      rw [show (fun ω ↦ L (X_P ω)) = fun ω ↦ ∑ j : Fin q, L (Pi.single j 1) * X_P ω j from
            funext fun _ ↦ hL_eq _,
        integral_finsetSum _ fun j _ ↦ ((hXP_gauss.eval j).integrable.const_mul _)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, integral_ouProcess θ σ hθ (s j + τ), mul_zero]
    have hvarY : Var[L ∘ Yτ; Q] = Var[L ∘ X_P; P] := by
      change Var[fun ωz ↦ L (Yτ ωz); Q] = Var[fun ω ↦ L (X_P ω); P]
      rw [show (fun ωz ↦ L (Yτ ωz)) = ∑ j : Fin q, fun ωz ↦ L (Pi.single j 1) * Yτ ωz j by
            ext ωz; simp only [Finset.sum_apply]; exact hL_eq _,
        show (fun ω ↦ L (X_P ω)) = ∑ j : Fin q, fun ω ↦ L (Pi.single j 1) * X_P ω j by
            ext ω; simp only [Finset.sum_apply]; exact hL_eq _,
        variance_sum (fun j ↦ (hYτ_gauss.eval j).memLp_two.const_mul _),
        variance_sum (fun j ↦ (hXP_gauss.eval j).memLp_two.const_mul _)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right, hYτ_cov i j]
    change charFunDual (Q.map Yτ) L = charFunDual (P.map X_P) L
    rw [hYτ_gauss.charFunDual_map_eq L, hXP_gauss.charFunDual_map_eq L]
    change Complex.exp ((∫ ωz, L (Yτ ωz) ∂Q : ℝ) * Complex.I - Var[L ∘ Yτ; Q] / 2) =
      Complex.exp ((∫ ω, L (X_P ω) ∂P : ℝ) * Complex.I - Var[L ∘ X_P; P] / 2)
    rw [hmeanY, hmeanX, hvarY]
  have hQ_U : Q.map U = P.map (fun ω i ↦ ouProcess (t i) ω) := by
    change (P.prod μ₀).map ((fun ω i ↦ ouProcess (t i) ω) ∘ Prod.fst) = _
    rw [← Measure.map_map (Measurable.of_eval fun i ↦ measurable_ouProcess (t i)) measurable_fst,
      hmp₁.map_eq]
  have hQ_Xτ : Q.map Xτ = ν := by
    change (P.prod μ₀).map ((fun ω j ↦ ouProcess (s j + τ) ω) ∘ Prod.fst) = _
    rw [← Measure.map_map (Measurable.of_eval fun j ↦ measurable_ouProcess (s j + τ))
      measurable_fst, hmp₁.map_eq, hν_map τ]
  have h_prod_eq :
      (∫ ω, f (fun i ↦ ouProcess (t i) ω) * g (fun j ↦ ouProcess (s j + τ) ω) ∂P) =
        ∫ ωz, f (U ωz) * g (Xτ ωz) ∂Q := by
    have h_step :
        (∫ ω, f (fun i ↦ ouProcess (t i) ω) * g (fun j ↦ ouProcess (s j + τ) ω)
          ∂((P.prod μ₀).map Prod.fst)) =
          ∫ ωz, f (U ωz) * g (Xτ ωz) ∂(P.prod μ₀) :=
      integral_map measurable_fst.aemeasurable
        ((hf.comp (Measurable.of_eval fun i ↦ measurable_ouProcess (t i))).mul
          (hg.comp
            (Measurable.of_eval fun j ↦ measurable_ouProcess (s j + τ)))).aestronglyMeasurable
    rw [← hmp₁.map_eq]; exact h_step
  have h_fact_eq :
      (∫ ω, f (fun i ↦ ouProcess (t i) ω) ∂P) * (∫ ω, g (fun j ↦ ouProcess (s j + τ) ω) ∂P) =
        ∫ ωz, f (U ωz) * g (Yτ ωz) ∂Q := by
    have hmul := IndepFun.integral_fun_mul_eq_mul_integral (hUY_indep.comp hf hg)
      (hf.comp hU_meas).aestronglyMeasurable (hg.comp hYτ_meas).aestronglyMeasurable
    simp only [Function.comp_apply] at hmul
    rw [hmul, ← integral_map hU_meas.aemeasurable hf.aestronglyMeasurable, hQ_U,
      integral_map (Measurable.of_eval fun i ↦ measurable_ouProcess (t i)).aemeasurable
        hf.aestronglyMeasurable,
      ← integral_map hYτ_meas.aemeasurable hg.aestronglyMeasurable, hYτ_law, ← hν_map τ,
      integral_map (Measurable.of_eval fun j ↦ measurable_ouProcess (s j + τ)).aemeasurable
        hg.aestronglyMeasurable]
  have hdiff_int :
      (∫ ω, f (fun i ↦ ouProcess (t i) ω) * g (fun j ↦ ouProcess (s j + τ) ω) ∂P) -
          (∫ ω, f (fun i ↦ ouProcess (t i) ω) ∂P) *
            (∫ ω, g (fun j ↦ ouProcess (s j + τ) ω) ∂P) =
        ∫ ωz, f (U ωz) * (g (Xτ ωz) - g (Yτ ωz)) ∂Q := by
    have h1 : Integrable (fun ωz ↦ f (U ωz) * g (Xτ ωz)) Q :=
      Integrable.mono' (integrable_const (C₀ * D₀))
        ((hf.comp hU_meas).mul (hg.comp hXτ_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ωz ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC_le _) (hD_le _) (abs_nonneg _) hC₀)
    have h2 : Integrable (fun ωz ↦ f (U ωz) * g (Yτ ωz)) Q :=
      Integrable.mono' (integrable_const (C₀ * D₀))
        ((hf.comp hU_meas).mul (hg.comp hYτ_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ωz ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC_le _) (hD_le _) (abs_nonneg _) hC₀)
    rw [h_prod_eq, h_fact_eq, ← integral_sub h1 h2]; congr 1; ext ωz; ring
  rw [Real.dist_eq, sub_zero, hdiff_int]
  have hm_sub : Measurable (fun y : Fin q → ℝ ↦ |g y - g₀ y|) :=
    continuous_abs.measurable.comp (hg.sub hg₀_cont.measurable)
  have hg_sub_int_ν : Integrable (fun y : Fin q → ℝ ↦ |g y - g₀ y|) ν :=
    (hg_int_ν.sub (Integrable.mono' (integrable_const M₀) hg₀_cont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM₀_le y))).abs
  have h_fg0_X : Integrable (fun ωz ↦ |g (Xτ ωz) - g₀ (Xτ ωz)|) Q := by
    change Integrable ((fun y ↦ |g y - g₀ y|) ∘ Xτ) Q
    rw [← integrable_map_measure hm_sub.aestronglyMeasurable hXτ_meas.aemeasurable, hQ_Xτ]
    exact hg_sub_int_ν
  have h_fg0_Y : Integrable (fun ωz ↦ |g (Yτ ωz) - g₀ (Yτ ωz)|) Q := by
    change Integrable ((fun y ↦ |g y - g₀ y|) ∘ Yτ) Q
    rw [← integrable_map_measure hm_sub.aestronglyMeasurable hYτ_meas.aemeasurable, hYτ_law]
    exact hg_sub_int_ν
  have h_g0_diff_int : Integrable (fun ωz ↦ |g₀ (Xτ ωz) - g₀ (Yτ ωz)|) Q :=
    Integrable.mono' (integrable_const (2 * M₀))
      (continuous_abs.measurable.comp ((hg₀_cont.measurable.comp hXτ_meas).sub
        (hg₀_cont.measurable.comp hYτ_meas))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ωz ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hM₀_le (Xτ ωz), hM₀_le (Yτ ωz)]))
  have h_abs_le :
      |∫ ωz, f (U ωz) * (g (Xτ ωz) - g (Yτ ωz)) ∂Q| ≤
        C₀ * (∫ ωz, |g (Xτ ωz) - g₀ (Xτ ωz)| ∂Q + ∫ ωz, |g (Yτ ωz) - g₀ (Yτ ωz)| ∂Q +
          ∫ ωz, |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ∂Q) := by
    have h12 : Integrable (fun ωz ↦ |g (Xτ ωz) - g₀ (Xτ ωz)| + |g (Yτ ωz) - g₀ (Yτ ωz)|) Q :=
      h_fg0_X.add h_fg0_Y
    calc |∫ ωz, f (U ωz) * (g (Xτ ωz) - g (Yτ ωz)) ∂Q|
        ≤ ∫ ωz, ‖f (U ωz) * (g (Xτ ωz) - g (Yτ ωz))‖ ∂Q := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ωz ↦ f (U ωz) * (g (Xτ ωz) - g (Yτ ωz)))
      _ ≤ ∫ ωz, C₀ * ((|g (Xτ ωz) - g₀ (Xτ ωz)| + |g (Yτ ωz) - g₀ (Yτ ωz)|) +
            |g₀ (Xτ ωz) - g₀ (Yτ ωz)|) ∂Q := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((h12.add h_g0_diff_int).const_mul C₀) (Filter.Eventually.of_forall fun ωz ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := abs_sub_le (g (Xτ ωz)) (g₀ (Xτ ωz)) (g (Yτ ωz))
          have h2 := abs_sub_le (g₀ (Xτ ωz)) (g₀ (Yτ ωz)) (g (Yτ ωz))
          rw [abs_sub_comm (g₀ (Yτ ωz)) (g (Yτ ωz))] at h2
          exact mul_le_mul (hC_le _) (by linarith) (abs_nonneg _) hC₀
      _ = C₀ * (∫ ωz, |g (Xτ ωz) - g₀ (Xτ ωz)| ∂Q + ∫ ωz, |g (Yτ ωz) - g₀ (Yτ ωz)| ∂Q +
            ∫ ωz, |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ∂Q) := by
          rw [integral_const_mul]; congr 1
          rw [integral_add h12 h_g0_diff_int, integral_add h_fg0_X h_fg0_Y]
  have hI_X : ∫ ωz, |g (Xτ ωz) - g₀ (Xτ ωz)| ∂Q ≤ ε / (4 * (C₀ + 1)) := by
    change ∫ ωz, (fun y ↦ |g y - g₀ y|) (Xτ ωz) ∂Q ≤ _
    rw [← integral_map hXτ_meas.aemeasurable hm_sub.aestronglyMeasurable, hQ_Xτ]
    simpa only [Real.norm_eq_abs] using hg₀_l1
  have hI_Y : ∫ ωz, |g (Yτ ωz) - g₀ (Yτ ωz)| ∂Q ≤ ε / (4 * (C₀ + 1)) := by
    change ∫ ωz, (fun y ↦ |g y - g₀ y|) (Yτ ωz) ∂Q ≤ _
    rw [← integral_map hYτ_meas.aemeasurable hm_sub.aestronglyMeasurable, hYτ_law]
    simpa only [Real.norm_eq_abs] using hg₀_l1
  let α₀ : ℝ := Real.exp (-θ * (sMin + τ - T))
  have hα₀_pos : 0 < α₀ := Real.exp_pos _
  have hdist_le (ωz : (ℝ → ℝ) × ℝ) : dist (Xτ ωz) (Yτ ωz) ≤ α₀ * |ωz.1 T - ωz.2| := by
    rw [dist_pi_le_iff (mul_nonneg hα₀_pos.le (abs_nonneg _))]
    intro j
    rw [Real.dist_eq, show Xτ ωz j - Yτ ωz j = α j * (ωz.1 T - ωz.2) by dsimp [Xτ, Yτ, Rτ]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith [hsMin_le j]) (neg_nonpos.mpr hθ.le))) (abs_nonneg _)
  let A : Set ((ℝ → ℝ) × ℝ) := {ωz | δ ≤ α₀ * |ωz.1 T - ωz.2|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_const.mul (continuous_abs.measurable.comp
      (((measurable_pi_apply T).comp measurable_fst).sub measurable_snd)))
  have h_pt_g0 (ωz : (ℝ → ℝ) × ℝ) :
      |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ≤ ε / (4 * (C₀ + 1)) + A.indicator (fun _ ↦ 2 * M₀) ωz := by
    by_cases hmem : ωz ∈ A
    · rw [Set.indicator_of_mem hmem]
      have hsub : |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ≤ 2 * M₀ :=
        (abs_sub (g₀ (Xτ ωz)) (g₀ (Yτ ωz))).trans (by linarith [hM₀_le (Xτ ωz), hM₀_le (Yτ ωz)])
      have heps : 0 ≤ ε / (4 * (C₀ + 1)) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hmem, add_zero]
      exact (hδ (lt_of_le_of_lt (hdist_le ωz) (not_le.mp hmem))).le
  have h_markov : Q.real A ≤ α₀ * L₁ / δ := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (μ := Q)
      (Filter.Eventually.of_forall fun ωz : (ℝ → ℝ) × ℝ ↦
        mul_nonneg hα₀_pos.le (abs_nonneg (ωz.1 T - ωz.2))) (hL₁_int.const_mul α₀) δ
    rw [integral_const_mul] at hmul; exact (le_div_iff₀ hδ_pos).mpr (by linarith [hmul])
  have hα₀_small : α₀ < δ * ε / (4 * (C₀ + 1) * (2 * M₀ + 1) * (L₁ + 1)) := by
    let K : ℝ := 4 * (C₀ + 1) * (2 * M₀ + 1) * (L₁ + 1) / (δ * ε)
    have h1 : (1 / θ) * Real.log (K + 1) ≤ sMin + τ - T := by dsimp [τ₀, K] at hτ ⊢; linarith
    have h2 : Real.log (K + 1) ≤ θ * (sMin + τ - T) := by
      have hm := mul_le_mul_of_nonneg_left h1 hθ.le
      rwa [← mul_assoc, mul_one_div_cancel hθ.ne', one_mul] at hm
    have h3 : α₀ ≤ (K + 1)⁻¹ := by
      calc α₀ = Real.exp (-(θ * (sMin + τ - T))) := by dsimp [α₀]; ring_nf
        _ ≤ Real.exp (-Real.log (K + 1)) := Real.exp_le_exp.mpr (neg_le_neg h2)
        _ = (K + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    have h4 := inv_strictAnti₀ (by positivity : 0 < K) (lt_add_one K)
    rw [show K⁻¹ = δ * ε / (4 * (C₀ + 1) * (2 * M₀ + 1) * (L₁ + 1)) by dsimp [K]; rw [inv_div]]
      at h4
    exact lt_of_le_of_lt h3 h4
  have hpos_C1 : 0 < C₀ + 1 := by positivity
  have hI_g0 : ∫ ωz, |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ∂Q ≤ ε / (2 * (C₀ + 1)) := by
    have hle1 := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((integrable_const (α := (ℝ → ℝ) × ℝ) (μ := Q) (ε / (4 * (C₀ + 1)))).add
        ((integrable_const (α := (ℝ → ℝ) × ℝ) (μ := Q) (2 * M₀)).indicator hA_meas))
      (Filter.Eventually.of_forall h_pt_g0)
    simp only [Pi.add_apply] at hle1
    rw [integral_add (integrable_const (α := (ℝ → ℝ) × ℝ) (μ := Q) (ε / (4 * (C₀ + 1))))
        ((integrable_const (α := (ℝ → ℝ) × ℝ) (μ := Q) (2 * M₀)).indicator hA_meas),
      integral_const, probReal_univ, one_smul, integral_indicator hA_meas,
      MeasureTheory.setIntegral_const, smul_eq_mul] at hle1
    have h2M : Q.real A * (2 * M₀) ≤ ε / (4 * (C₀ + 1)) := by
      have h_mul1 := mul_le_mul_of_nonneg_right h_markov (by positivity : 0 ≤ 2 * M₀)
      have h_mul2 : (α₀ * L₁ / δ) * (2 * M₀) ≤ (α₀ * (L₁ + 1) / δ) * (2 * M₀ + 1) :=
        mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hα₀_pos.le) hδ_pos.le)
          (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
      have hlt := mul_lt_mul_of_pos_right hα₀_small
        (by positivity : 0 < (L₁ + 1) * (2 * M₀ + 1) / δ)
      have hrhs : (δ * ε / (4 * (C₀ + 1) * (2 * M₀ + 1) * (L₁ + 1))) *
          ((L₁ + 1) * (2 * M₀ + 1) / δ) = ε / (4 * (C₀ + 1)) := by
        field_simp [hδ_pos.ne', hpos_C1.ne',
          (show 0 < 2 * M₀ + 1 by positivity).ne', (show 0 < L₁ + 1 by positivity).ne']
      have heq_mul : α₀ * (L₁ + 1) / δ * (2 * M₀ + 1) =
          α₀ * ((L₁ + 1) * (2 * M₀ + 1) / δ) := by ring
      linarith
    calc ∫ ωz, |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ∂Q
        ≤ ε / (4 * (C₀ + 1)) + Q.real A * (2 * M₀) := hle1
      _ ≤ ε / (4 * (C₀ + 1)) + ε / (4 * (C₀ + 1)) := by linarith
      _ = ε / (2 * (C₀ + 1)) := by field_simp [hpos_C1.ne']; ring
  have hsum_le :
      C₀ * (∫ ωz, |g (Xτ ωz) - g₀ (Xτ ωz)| ∂Q + ∫ ωz, |g (Yτ ωz) - g₀ (Yτ ωz)| ∂Q +
        ∫ ωz, |g₀ (Xτ ωz) - g₀ (Yτ ωz)| ∂Q) ≤ C₀ * (ε / (C₀ + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    calc _ ≤ ε / (4 * (C₀ + 1)) + ε / (4 * (C₀ + 1)) + ε / (2 * (C₀ + 1)) := by linarith
      _ = ε / (C₀ + 1) := by field_simp [hpos_C1.ne']; ring
  have hfinal : C₀ * (ε / (C₀ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hpos_C1]; nlinarith
  exact lt_of_le_of_lt (h_abs_le.trans hsum_le) hfinal

/-- The stationary Ornstein–Uhlenbeck process satisfies all Osterwalder–Schrader axioms
(`IsOSQuantumModel`). -/
theorem isOSQuantumModel_ouProcess (θ σ : ℝ) (hθ : 0 < θ) :
    IsOSQuantumModel ouProcess (ouLaw θ σ hθ) :=
  isOSQuantumModel_iff.mpr
    ⟨isMQM_ouProcess θ σ hθ, isEuclideanInvariant_ouProcess θ σ hθ,
      isMixing_ouProcess θ σ hθ, isReflectionPositive_ouProcess θ σ hθ⟩

end OrnsteinUhlenbeckProcess

/-! ### 2. OU / SHO Dictionary, Fokker–Planck Similarity Transform, Spectrum & HUP -/

section OUSpectrumAndHUP

/-- Ornstein–Uhlenbeck Schrödinger Hamiltonian
$H_{\mathrm{OU}} \psi(x) = -\frac{\sigma^2}{2} \psi''(x) + \frac{\theta^2}{2\sigma^2} x^2 \psi(x)
- \frac{\theta}{2} \psi(x)$ (eq. 4.14). -/
noncomputable def ouHamiltonian (θ σ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(σ ^ 2 / 2) * deriv (deriv ψ) x + (θ ^ 2 / (2 * σ ^ 2)) * x ^ 2 * ψ x - (θ / 2) * ψ x

/-- Definitional unfolding of `ouHamiltonian`. -/
theorem ouHamiltonian_def (θ σ : ℝ) (ψ : ℝ → ℝ) :
    ouHamiltonian θ σ ψ = fun x ↦
      -(σ ^ 2 / 2) * deriv (deriv ψ) x + (θ ^ 2 / (2 * σ ^ 2)) * x ^ 2 * ψ x - (θ / 2) * ψ x :=
  rfl

/-- Pointwise evaluation of `ouHamiltonian`. -/
@[simp, grind =] theorem ouHamiltonian_apply (θ σ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    ouHamiltonian θ σ ψ x =
      -(σ ^ 2 / 2) * deriv (deriv ψ) x + (θ ^ 2 / (2 * σ ^ 2)) * x ^ 2 * ψ x - (θ / 2) * ψ x :=
  rfl

/-- Simple harmonic oscillator Hamiltonian
$H_{\mathrm{SHO}} \psi(x) = -\frac{\hbar^2}{2m} \psi''(x) + \frac{1}{2} m \omega^2 x^2 \psi(x)$
(eq. 4.15). -/
noncomputable def shoHamiltonian (m ω ħ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + (1 / 2) * m * ω ^ 2 * x ^ 2 * ψ x

/-- Definitional unfolding of `shoHamiltonian`. -/
theorem shoHamiltonian_def (m ω ħ : ℝ) (ψ : ℝ → ℝ) :
    shoHamiltonian m ω ħ ψ = fun x ↦
      -(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + (1 / 2) * m * ω ^ 2 * x ^ 2 * ψ x := rfl

/-- Pointwise evaluation of `shoHamiltonian`. -/
@[simp, grind =] theorem shoHamiltonian_apply (m ω ħ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    shoHamiltonian m ω ħ ψ x =
      -(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + (1 / 2) * m * ω ^ 2 * x ^ 2 * ψ x := rfl

/-- Exact OU/SHO Hamiltonian dictionary (eqs. 4.16–4.17): under $\theta = \omega$ and
$\sigma^2 = \hbar / m$,
$H_{\mathrm{OU}} \psi = \frac{1}{\hbar}(H_{\mathrm{SHO}} \psi - \frac{1}{2} \hbar \omega \psi)$. -/
theorem ouHamiltonian_eq_shoHamiltonian {θ σ m ω ħ : ℝ} (hθ : θ = ω) (hσ : σ ^ 2 = ħ / m)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (ψ : ℝ → ℝ) (x : ℝ) :
    ouHamiltonian θ σ ψ x =
      (1 / ħ) * (shoHamiltonian m ω ħ ψ x - (1 / 2) * ħ * ω * ψ x) := by
  rw [ouHamiltonian_apply, shoHamiltonian_apply, hθ, hσ]
  field_simp [hħ, hm]

/-- Ornstein–Uhlenbeck Fokker–Planck differential operator
$\mathcal{L} f(x) = \frac{\sigma^2}{2} f''(x) + \theta (x f)'(x)$ (eq. 4.24). -/
noncomputable def ouFokkerPlanck (θ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (σ ^ 2 / 2) * deriv (deriv f) x + θ * deriv (fun y ↦ y * f y) x

/-- Definitional unfolding of `ouFokkerPlanck`. -/
theorem ouFokkerPlanck_def (θ σ : ℝ) (f : ℝ → ℝ) :
    ouFokkerPlanck θ σ f = fun x ↦
      (σ ^ 2 / 2) * deriv (deriv f) x + θ * deriv (fun y ↦ y * f y) x := rfl

/-- Pointwise evaluation of `ouFokkerPlanck`. -/
@[simp, grind =] theorem ouFokkerPlanck_apply (θ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ouFokkerPlanck θ σ f x =
      (σ ^ 2 / 2) * deriv (deriv f) x + θ * deriv (fun y ↦ y * f y) x := rfl

/-- Explicit non-self-adjointness witness for `ouFokkerPlanck 1 1` (eq. 4.25):
for $f(x) = e^{-x^2}$ and $g(x) = x^2 e^{-x^2}$, $\langle f, \mathcal{L} g \rangle =
\frac{1}{2}\sqrt{\pi/2} > 0$ whereas $\langle \mathcal{L} f, g \rangle = 0$. -/
theorem not_self_adjoint_ouFokkerPlanck :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
      MemLp f 2 volume ∧ MemLp g 2 volume ∧
      (∫ x, f x * ouFokkerPlanck 1 1 g x) ≠ (∫ x, ouFokkerPlanck 1 1 f x * g x) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (-x ^ 2)
  have hf_smooth : ContDiff ℝ ⊤ f := (contDiff_id.pow 2).neg.exp
  have hg_smooth : ContDiff ℝ ⊤ g := (contDiff_id.pow 2).mul hf_smooth
  have hexp_d (y : ℝ) : HasDerivAt f (-2 * y * Real.exp (-y ^ 2)) y := by
    have hd := ((hasDerivAt_pow 2 y).const_mul (-1 : ℝ)).exp
    simp only [neg_one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
    convert hd using 1; ring
  have hf_deriv_eq : deriv f = fun y : ℝ ↦ -2 * y * Real.exp (-y ^ 2) :=
    funext fun y ↦ (hexp_d y).deriv
  have hL_f (x : ℝ) : ouFokkerPlanck 1 1 f x = 0 := by
    have h1 : HasDerivAt (deriv f) ((-2 + 4 * x ^ 2) * Real.exp (-x ^ 2)) x := by
      rw [hf_deriv_eq]
      convert ((hasDerivAt_id' x).const_mul (-2 : ℝ)).mul (hexp_d x) using 1; simp only [f]; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y * f y) ((1 - 2 * x ^ 2) * Real.exp (-x ^ 2)) x := by
      convert (hasDerivAt_id' x).mul (hexp_d x) using 1; simp only [f]; ring
    rw [ouFokkerPlanck_apply, h1.deriv, h2.deriv]; ring
  have hg_deriv_eq : deriv g = fun y : ℝ ↦ (2 * y - 2 * y ^ 3) * Real.exp (-y ^ 2) :=
    funext fun y ↦ (by convert (hasDerivAt_pow 2 y).mul (hexp_d y) using 1; simp only [f]; ring :
      HasDerivAt g _ y).deriv
  have hL_g (x : ℝ) : ouFokkerPlanck 1 1 g x = (1 - 2 * x ^ 2) * Real.exp (-x ^ 2) := by
    have hsum_eq : (fun y : ℝ ↦ (1 ^ 2 / 2) * deriv g y + 1 * (y * g y)) =
        fun y : ℝ ↦ y * f y := by ext y; rw [hg_deriv_eq]; simp only [f, g]; ring
    have hdd : DifferentiableAt ℝ (deriv g) x := by
      rw [hg_deriv_eq]
      exact ((differentiableAt_id.const_mul 2).sub ((differentiableAt_pow 3).const_mul 2)).mul
        ((differentiableAt_pow 2).neg.exp)
    have hcomb : HasDerivAt (fun y : ℝ ↦ (1 ^ 2 / 2) * deriv g y + 1 * (y * g y))
        ((1 ^ 2 / 2) * deriv (deriv g) x + 1 * deriv (fun y ↦ y * g y) x) x :=
      (hdd.hasDerivAt.const_mul _).add
        ((differentiableAt_id.mul (hg_smooth.differentiable (by norm_num) x)).hasDerivAt.const_mul
          1)
    have hcomb2 : HasDerivAt (fun y ↦ y * f y) ((1 - 2 * x ^ 2) * Real.exp (-x ^ 2)) x := by
      convert (hasDerivAt_id' x).mul (hexp_d x) using 1; simp only [f]; ring
    rw [hsum_eq] at hcomb; rw [ouFokkerPlanck_apply, ← hcomb.deriv, hcomb2.deriv]
  have h_pdf_eq (x : ℝ) : Real.exp (-2 * x ^ 2) =
      Real.sqrt (Real.pi / 2) * ProbabilityTheory.gaussianPDFReal 0 (1 / 4 : ℝ≥0) x := by
    rw [gaussianPDFReal_def]; dsimp only
    have hs : Real.sqrt (Real.pi / 2) * (Real.sqrt (2 * Real.pi * (1 / 4)))⁻¹ = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
    rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num, sub_zero,
      show -(x ^ 2) / (2 * (1 / 4 : ℝ)) = -2 * x ^ 2 by ring, ← mul_assoc, hs, one_mul]
  have h_lhs : ∫ x, f x * ouFokkerPlanck 1 1 g x = Real.sqrt (Real.pi / 2) / 2 := by
    have hpt (x : ℝ) : f x * ouFokkerPlanck 1 1 g x =
        Real.sqrt (Real.pi / 2) *
          (ProbabilityTheory.gaussianPDFReal 0 (1 / 4 : ℝ≥0) x • (1 - 2 * x ^ 2)) := by
      rw [hL_g x, smul_eq_mul]; simp only [f]
      calc Real.exp (-x ^ 2) * ((1 - 2 * x ^ 2) * Real.exp (-x ^ 2))
          = (1 - 2 * x ^ 2) * Real.exp (-2 * x ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ = _ := by rw [h_pdf_eq x]; ring
    simp_rw [hpt]; rw [integral_const_mul, ← integral_gaussianReal_eq_integral_smul (by norm_num)]
    rw [integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ 2 * x ^ 2)
          (integrable_const (1 : ℝ))
          (((memLp_id_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0)) 2).integrable_sq).const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        show ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (1 / 4 : ℝ≥0) = 1 / 4 from by
          simpa using TauCeti.Probability.integral_sq_gaussianReal 0 (1 / 4 : ℝ≥0)]
    norm_num; ring
  have hf_lp : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq hf_smooth.continuous.aestronglyMeasurable]
    have hsq : (fun x : ℝ ↦ f x ^ 2) =
        fun x ↦ Real.sqrt (Real.pi / 2) * ProbabilityTheory.gaussianPDFReal 0 (1 / 4 : ℝ≥0) x := by
      ext x; rw [← h_pdf_eq x]; simp only [f]; rw [pow_two, ← Real.exp_add]; congr 1; ring
    exact hsq ▸ (integrable_gaussianPDFReal 0 (1 / 4 : ℝ≥0)).const_mul _
  have hg_lp : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hg_smooth.continuous.aestronglyMeasurable]
    have hm4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 (1 / 4 : ℝ≥0)) := by
      have h4 := (memLp_id_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0)) 4).integrable_norm_rpow
        (by norm_num) (by simp)
      refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs]
      simpa using (pow_abs x 4).trans (abs_eq_self.mpr ((by decide : Even 4).pow_nonneg x))
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hm4
    have hsq : (fun x : ℝ ↦ g x ^ 2) =
        fun x ↦ Real.sqrt (Real.pi / 2) *
          (x ^ 4 * (ProbabilityTheory.gaussianPDF 0 (1 / 4 : ℝ≥0) x).toReal) := by
      ext x; rw [toReal_gaussianPDF]; simp only [g]
      calc (x ^ 2 * Real.exp (-x ^ 2)) ^ 2
          = x ^ 4 * (Real.exp (-x ^ 2) * Real.exp (-x ^ 2)) := by
            rw [mul_pow, pow_two (Real.exp (-x ^ 2))]; ring
        _ = x ^ 4 * Real.exp (-2 * x ^ 2) := by rw [← Real.exp_add]; congr 2; ring
        _ = _ := by rw [h_pdf_eq x]; ring
    exact hsq ▸ hm4.const_mul _
  refine ⟨f, g, hf_smooth, hg_smooth, hf_lp, hg_lp, ?_⟩
  simp_rw [hL_f, zero_mul, integral_zero, h_lhs]
  exact ne_of_gt (div_pos (Real.sqrt_pos.mpr (by positivity)) zero_lt_two)

/-- Integrating-factor similarity identity (eqs. 4.30–4.32): for
$f(x) = e^{-(\theta/(2\sigma^2))x^2}\psi(x)$ with $\psi \in C^2$,
$\mathcal{L} f(x) = -e^{-(\theta/(2\sigma^2))x^2} H_{\mathrm{OU}}\psi(x)$. -/
theorem ouFokkerPlanck_exp_mul {θ σ : ℝ} (hσ : σ ≠ 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    ouFokkerPlanck θ σ (fun y ↦ Real.exp (-(θ / (2 * σ ^ 2)) * y ^ 2) * ψ y) x =
      -Real.exp (-(θ / (2 * σ ^ 2)) * x ^ 2) * ouHamiltonian θ σ ψ x := by
  let a : ℝ := θ / (2 * σ ^ 2); let E : ℝ → ℝ := fun y ↦ Real.exp (-a * y ^ 2)
  have hE_deriv (y : ℝ) : HasDerivAt E (-2 * a * y * E y) y := by
    convert ((hasDerivAt_pow 2 y).const_mul (-a)).exp using 1; dsimp [E]; ring
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hdψ_diff : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have h1_eq : deriv (fun z ↦ E z * ψ z) = fun y ↦ E y * (deriv ψ y - 2 * a * y * ψ y) :=
    funext fun y ↦ by
      have hd := (hE_deriv y).mul (hψ_diff y).hasDerivAt
      change deriv (E * ψ) y = _; rw [hd.deriv]; ring
  have h2 : HasDerivAt (deriv (fun z ↦ E z * ψ z)) (E x * (deriv (deriv ψ) x -
      4 * a * x * deriv ψ x + (4 * a ^ 2 * x ^ 2 - 2 * a) * ψ x)) x := by
    rw [h1_eq]
    have hprod : HasDerivAt (fun y ↦ 2 * a * y * ψ y) (2 * a * ψ x + 2 * a * x * deriv ψ x) x := by
      convert ((hasDerivAt_id' x).const_mul (2 * a)).mul (hψ_diff x).hasDerivAt using 1; ring
    convert (hE_deriv x).mul ((hdψ_diff x).hasDerivAt.fun_sub hprod) using 1; ring
  have h3 : HasDerivAt (fun y ↦ y * (E y * ψ y))
      (E x * (ψ x + x * deriv ψ x - 2 * a * x ^ 2 * ψ x)) x := by
    have hEψ : HasDerivAt (fun y ↦ E y * ψ y) (E x * (deriv ψ x - 2 * a * x * ψ x)) x := by
      convert (hE_deriv x).mul (hψ_diff x).hasDerivAt using 1; ring
    convert (hasDerivAt_id' x).mul hEψ using 1; ring
  rw [ouFokkerPlanck_apply, h2.deriv, h3.deriv, ouHamiltonian_apply]; dsimp [a, E]
  field_simp [hσ]; ring

/-- Similarity conjugation between $H_{\mathrm{OU}}$ and $\mathcal{L}$ via the stationary density
$\mathbb{P}_s$ (eq. 4.33):
$H_{\mathrm{OU}} \psi = -\mathbb{P}_s^{-1/2} \mathcal{L}(\mathbb{P}_s^{1/2} \psi)$. -/
theorem ouHamiltonian_eq_inv_sqrt_ouFokkerPlanck {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    ouHamiltonian θ σ ψ x =
      -(ouStationaryPDF θ σ x) ^ (-(1 / 2 : ℝ)) *
        ouFokkerPlanck θ σ (fun y ↦ (ouStationaryPDF θ σ y) ^ (1 / 2 : ℝ) * ψ y) x := by
  let c : ℝ := (Real.sqrt (θ / (Real.pi * σ ^ 2))) ^ (1 / 2 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _
  have h_rpow (y : ℝ) :
      (ouStationaryPDF θ σ y) ^ (1 / 2 : ℝ) = c * Real.exp (-(θ / (2 * σ ^ 2)) * y ^ 2) := by
    rw [ouStationaryPDF_apply, Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le,
      ← Real.exp_mul]; congr 2; ring
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(θ / (2 * σ ^ 2)) * y ^ 2) * ψ y
  have hg_smooth : ContDiff ℝ 2 g := ((contDiff_const.mul (contDiff_id.pow 2)).exp).mul hψ
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by norm_num)
  have h_pull1 : deriv (fun y ↦ c * g y) = fun y ↦ c * deriv g y :=
    funext fun y ↦ deriv_const_mul c (hg_diff y)
  have h_pull2 : deriv (deriv (fun y ↦ c * g y)) x = c * deriv (deriv g) x := by
    rw [h_pull1]; exact deriv_const_mul c (hg_smooth.differentiable_deriv_two x)
  have h_pull3 : deriv (fun y ↦ y * (c * g y)) x = c * deriv (fun y ↦ y * g y) x := by
    rw [show (fun y ↦ y * (c * g y)) = fun y ↦ c * (y * g y) by ext y; ring]
    exact deriv_const_mul c (differentiableAt_id.mul (hg_diff x))
  have h_fun : (fun y ↦ (ouStationaryPDF θ σ y) ^ (1 / 2 : ℝ) * ψ y) = fun y ↦ c * g y := by
    ext y; rw [h_rpow y, mul_assoc]
  rw [h_fun, ouFokkerPlanck_apply, h_pull2, h_pull3,
    show (σ ^ 2 / 2) * (c * deriv (deriv g) x) + θ * (c * deriv (fun y ↦ y * g y) x) =
      c * ouFokkerPlanck θ σ g x by rw [ouFokkerPlanck_apply]; ring,
    ouFokkerPlanck_exp_mul hσ.ne' hψ x, Real.rpow_neg (by rw [ouStationaryPDF_apply]; positivity),
    h_rpow x, mul_inv]
  have hexp_ne : Real.exp (-(θ / (2 * σ ^ 2)) * x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hc_pos.ne', hexp_ne]

/-- Normalized $n$-th eigenfunction $\psi_n^{\mathrm{OU}}(x) = \sqrt{\frac{\sqrt{\theta}}{\sigma}}
\,\psi_n\!\left(\frac{\sqrt{\theta}}{\sigma} x\right)$ of the Ornstein–Uhlenbeck Hamiltonian. -/
noncomputable def ouEigenfunction (θ σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt θ / σ) * TauCeti.hermiteFunction n ((Real.sqrt θ / σ) * x)

theorem ouEigenfunction_def (θ σ : ℝ) (n : ℕ) :
    ouEigenfunction θ σ n = fun x ↦
      Real.sqrt (Real.sqrt θ / σ) * TauCeti.hermiteFunction n ((Real.sqrt θ / σ) * x) := rfl

@[simp, grind =] theorem ouEigenfunction_apply (θ σ : ℝ) (n : ℕ) (x : ℝ) :
    ouEigenfunction θ σ n x =
      Real.sqrt (Real.sqrt θ / σ) * TauCeti.hermiteFunction n ((Real.sqrt θ / σ) * x) := rfl

/-- Exact eigenvalue equation $H_{\mathrm{OU}} \psi_n^{\mathrm{OU}} = \theta n \psi_n^{\mathrm{OU}}$
for $\theta > 0$ and $\sigma > 0$. -/
theorem ouHamiltonian_ouEigenfunction {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    ouHamiltonian θ σ (ouEigenfunction θ σ n) x = (θ * (n : ℝ)) * ouEigenfunction θ σ n x := by
  let c : ℝ := Real.sqrt θ / σ; let a : ℝ := Real.sqrt c
  let h : ℝ → ℝ := fun y ↦ TauCeti.hermiteFunction n (c * y)
  have hh_diff (y : ℝ) : DifferentiableAt ℝ h y :=
    ((TauCeti.hasDerivAt_hermiteFunction n (c * y)).differentiableAt).comp y
      (differentiableAt_id.const_mul c)
  have hdh_eq : deriv h = fun y ↦ c * deriv (TauCeti.hermiteFunction n) (c * y) :=
    funext fun y ↦ by rw [deriv_comp_mul_left, smul_eq_mul]
  have hdh_diff : DifferentiableAt ℝ (deriv h) x := by
    rw [hdh_eq]
    exact (((TauCeti.hasDerivAt_deriv_hermiteFunction n (c * x)).differentiableAt).comp x
      (differentiableAt_id.const_mul c)).const_mul c
  have hpull1 : deriv (fun y ↦ a * h y) = fun y ↦ a * deriv h y :=
    funext fun y ↦ deriv_const_mul a (hh_diff y)
  have hpull2 : deriv (deriv (fun y ↦ a * h y)) x = a * deriv (deriv h) x := by
    rw [hpull1]; exact deriv_const_mul a hdh_diff
  rw [ouHamiltonian_apply]
  change -(σ ^ 2 / 2) * deriv (deriv (fun y ↦ a * h y)) x +
      (θ ^ 2 / (2 * σ ^ 2)) * x ^ 2 * (a * h x) - (θ / 2) * (a * h x) = (θ * (n : ℝ)) * (a * h x)
  rw [hpull2, show deriv (deriv h) x =
      c ^ 2 * ((c * x) ^ 2 - (2 * (n : ℝ) + 1)) * TauCeti.hermiteFunction n (c * x) from
    TauCeti.deriv_deriv_hermiteFunction_comp_mul n c x]
  dsimp [h]
  rw [mul_pow, show c ^ 2 = θ / σ ^ 2 from by dsimp [c]; rw [div_pow, Real.sq_sqrt hθ.le]]
  field_simp [hσ.ne']; ring

/-- Exact SHO eigenvalue equation under the OU/SHO parameter dictionary:
$H_{\mathrm{SHO}} \psi_n^{\mathrm{OU}} = \hbar \omega (n + \frac{1}{2}) \psi_n^{\mathrm{OU}}$. -/
theorem shoHamiltonian_ouEigenfunction {m ω ħ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ)
    (n : ℕ) (x : ℝ) :
    shoHamiltonian m ω ħ (ouEigenfunction ω (Real.sqrt (ħ / m)) n) x =
      (ħ * ω * ((n : ℝ) + 1 / 2)) * ouEigenfunction ω (Real.sqrt (ħ / m)) n x := by
  have hσ_pos : 0 < Real.sqrt (ħ / m) := Real.sqrt_pos.mpr (by positivity)
  have h_dict := ouHamiltonian_eq_shoHamiltonian (θ := ω) (σ := Real.sqrt (ħ / m))
    rfl (Real.sq_sqrt (by positivity)) hħ.ne' hm.ne' (ouEigenfunction ω (Real.sqrt (ħ / m)) n) x
  rw [ouHamiltonian_ouEigenfunction hω hσ_pos n x] at h_dict
  have h_mul := congrArg (ħ * ·) h_dict; field_simp [hħ.ne'] at h_mul; linarith

/-- Orthonormality of the Ornstein–Uhlenbeck eigenfunctions in $L^2(\mathbb{R})$:
$\int \psi_m^{\mathrm{OU}}(x) \psi_n^{\mathrm{OU}}(x)\,dx = \delta_{mn}$. -/
theorem integral_ouEigenfunction_mul {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (m n : ℕ) :
    ∫ x, ouEigenfunction θ σ m x * ouEigenfunction θ σ n x = if m = n then 1 else 0 := by
  let c : ℝ := Real.sqrt θ / σ; have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr hθ) hσ
  have hpt : (fun x ↦ ouEigenfunction θ σ m x * ouEigenfunction θ σ n x) =
      fun x ↦ c * (TauCeti.hermiteFunction m (c * x) * TauCeti.hermiteFunction n (c * x)) := by
    ext x; rw [ouEigenfunction_apply, ouEigenfunction_apply]
    calc (Real.sqrt c * TauCeti.hermiteFunction m (c * x)) *
          (Real.sqrt c * TauCeti.hermiteFunction n (c * x))
        = (Real.sqrt c * Real.sqrt c) *
            (TauCeti.hermiteFunction m (c * x) * TauCeti.hermiteFunction n (c * x)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hc_pos.le]
  rw [hpt, integral_const_mul, Measure.integral_comp_mul_left
      (fun u ↦ TauCeti.hermiteFunction m u * TauCeti.hermiteFunction n u) c,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m n, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc_pos), ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- The squared ground-state eigenfunction $(\psi_0^{\mathrm{OU}})^2$ equals the stationary
Ornstein–Uhlenbeck probability density $\mathbb{P}_s$. -/
theorem ouEigenfunction_zero_sq {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (x : ℝ) :
    ouEigenfunction θ σ 0 x ^ 2 = ouStationaryPDF θ σ x := by
  let c : ℝ := Real.sqrt θ / σ; have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr hθ) hσ
  rw [ouEigenfunction_apply, TauCeti.hermiteFunction_zero, ouStationaryPDF_apply]
  have h3 : (Real.exp (-((c * x) ^ 2 / 2))) ^ 2 = Real.exp (-(θ * x ^ 2) / σ ^ 2) := by
    rw [pow_two, ← Real.exp_add]; congr 1; dsimp [c]
    rw [mul_pow, div_pow, Real.sq_sqrt hθ.le]; ring
  have h4 : c / Real.sqrt Real.pi = Real.sqrt (θ / (Real.pi * σ ^ 2)) := by
    dsimp [c]; rw [div_div]
    conv_lhs => rw [← Real.sqrt_sq hσ.le, ← Real.sqrt_mul (sq_nonneg σ) Real.pi,
      mul_comm (σ ^ 2) Real.pi, ← Real.sqrt_div hθ.le]
  calc (Real.sqrt c * (Real.exp (-((c * x) ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi))) ^ 2
      = (Real.sqrt c) ^ 2 / (Real.sqrt (Real.sqrt Real.pi)) ^ 2 *
          (Real.exp (-((c * x) ^ 2 / 2))) ^ 2 := by ring
    _ = (c / Real.sqrt Real.pi) * Real.exp (-(θ * x ^ 2) / σ ^ 2) := by
          rw [Real.sq_sqrt hc_pos.le, Real.sq_sqrt (Real.sqrt_nonneg _), h3]
    _ = _ := by rw [h4]

/-- Discretized path-integral commutator
$C(t) = X_t \frac{X_t - X_{t - \Delta t}}{\Delta t} - X_t \frac{X_{t + \Delta t} - X_t}{\Delta t}$
for a stochastic process $X$ (eq. 4.21 `\label{Ct_defn}`). -/
noncomputable def ouDiscreteCommutator {Ω : Type*} (X : ℝ → Ω → ℝ) (Δt t : ℝ) (ω : Ω) : ℝ :=
  X t ω * ((X t ω - X (t - Δt) ω) / Δt) - X t ω * ((X (t + Δt) ω - X t ω) / Δt)

theorem ouDiscreteCommutator_def {Ω : Type*} (X : ℝ → Ω → ℝ) (Δt t : ℝ) :
    ouDiscreteCommutator X Δt t = fun ω ↦
      X t ω * ((X t ω - X (t - Δt) ω) / Δt) - X t ω * ((X (t + Δt) ω - X t ω) / Δt) := rfl

@[simp, grind =] theorem ouDiscreteCommutator_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (Δt t : ℝ)
    (ω : Ω) :
    ouDiscreteCommutator X Δt t ω =
      X t ω * ((X t ω - X (t - Δt) ω) / Δt) - X t ω * ((X (t + Δt) ω - X t ω) / Δt) := rfl

private lemma ou_two_point {θ σ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    ∫ ω, ouProcess a ω * ouProcess b ω ∂ouLaw θ σ hθ =
      (σ ^ 2 / (2 * θ)) * Real.exp (-θ * |a - b|) := by
  rw [← schwinger_two_eq, schwinger_two_ouProcess θ σ hθ]

/-- Exact finite-$\Delta t$ expectation of the discretized commutator in the stationary OU process
(eq. 4.21):
$\langle C(t) \rangle = \frac{\sigma^2}{\theta} \frac{1 - e^{-\theta \Delta t}}{\Delta t}$. -/
theorem integral_ouDiscreteCommutator {θ σ : ℝ} (hθ : 0 < θ) {Δt : ℝ} (hΔt : 0 < Δt) (t : ℝ) :
    ∫ ω, ouDiscreteCommutator ouProcess Δt t ω ∂ouLaw θ σ hθ =
      (σ ^ 2 / θ) * ((1 - Real.exp (-θ * Δt)) / Δt) := by
  let P := ouLaw θ σ hθ
  have ht := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval t).memLp_two
  have htm := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (t - Δt)).memLp_two
  have htp := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (t + Δt)).memLp_two
  have h1 : Integrable (fun ω ↦ ouProcess t ω * ouProcess t ω) P := ht.integrable_mul ht
  have h2 : Integrable (fun ω ↦ ouProcess t ω * ouProcess (t - Δt) ω) P := ht.integrable_mul htm
  have h3 : Integrable (fun ω ↦ ouProcess t ω * ouProcess (t + Δt) ω) P := ht.integrable_mul htp
  rw [show (fun ω ↦ ouDiscreteCommutator ouProcess Δt t ω) =
      fun ω ↦ ((2 * (ouProcess t ω * ouProcess t ω) - ouProcess t ω * ouProcess (t - Δt) ω) -
        ouProcess t ω * ouProcess (t + Δt) ω) / Δt from by
        ext ω; rw [ouDiscreteCommutator_apply]; ring,
    integral_div,
    integral_sub (f := fun ω ↦ 2 * (ouProcess t ω * ouProcess t ω) -
        ouProcess t ω * ouProcess (t - Δt) ω)
      (g := fun ω ↦ ouProcess t ω * ouProcess (t + Δt) ω) ((h1.const_mul 2).sub h2) h3,
    integral_sub (f := fun ω ↦ 2 * (ouProcess t ω * ouProcess t ω))
      (g := fun ω ↦ ouProcess t ω * ouProcess (t - Δt) ω) (h1.const_mul 2) h2,
    integral_const_mul, ou_two_point hθ t t, ou_two_point hθ t (t - Δt), ou_two_point hθ t (t + Δt),
    sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
    show t - (t - Δt) = Δt by ring, show t - (t + Δt) = -Δt by ring, abs_neg, abs_of_pos hΔt]
  ring

private lemma tendsto_one_sub_exp_neg_mul_div (θ : ℝ) :
    Tendsto (fun Δt : ℝ ↦ (1 - Real.exp (-θ * Δt)) / Δt) (𝓝[>] 0) (𝓝 θ) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-θ * x)) θ 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id' (0 : ℝ)).const_mul (-θ)).exp) using 1; simp
  simpa [slope_def_field, div_eq_inv_mul] using
    hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt hx)

/-- Continuum limit of the discrete commutator expectation in the stationary OU process (eq. 4.21):
$\lim_{\Delta t \to 0^+} \langle C(t) \rangle = \sigma^2$. -/
theorem tendsto_integral_ouDiscreteCommutator {θ σ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    Tendsto (fun Δt ↦ ∫ ω, ouDiscreteCommutator ouProcess Δt t ω ∂ouLaw θ σ hθ)
      (𝓝[>] 0) (𝓝 (σ ^ 2)) := by
  have hlim : Tendsto (fun Δt : ℝ ↦ (σ ^ 2 / θ) * ((1 - Real.exp (-θ * Δt)) / Δt))
      (𝓝[>] 0) (𝓝 ((σ ^ 2 / θ) * θ)) :=
    (tendsto_one_sub_exp_neg_mul_div θ).const_mul (σ ^ 2 / θ)
  rw [div_mul_cancel₀ _ hθ.ne'] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun Δt hΔt ↦
    (integral_ouDiscreteCommutator hθ hΔt t).symm)

/-- First momentum moment in the stationary OU process: $\langle p(t) \rangle = 0$ (eq. 4.23). -/
theorem deriv_integral_ouProcess (θ σ : ℝ) (hθ : 0 < θ) (t : ℝ) :
    deriv (fun s ↦ ∫ ω, ouProcess s ω ∂ouLaw θ σ hθ) t = 0 := by
  simp_rw [integral_ouProcess θ σ hθ]; exact deriv_const t (0 : ℝ)

private lemma deriv_schwinger_ouProcess_right {θ σ : ℝ} (hθ : 0 < θ) (t : ℝ) {h : ℝ}
    (hh : 0 < h) {k : ℝ} (hk : 0 < k) :
    deriv (fun k' ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t + h, t - k']) k =
      -(σ ^ 2 / 2) * Real.exp (-θ * (h + k)) := by
  have hev : (fun k' ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t + h, t - k']) =ᶠ[𝓝 k]
      fun k' ↦ (σ ^ 2 / (2 * θ)) * Real.exp (-θ * (h + k')) := by
    filter_upwards [isOpen_Ioi.mem_nhds hk] with k' hk'
    rw [schwinger_two_ouProcess θ σ hθ, show (t + h) - (t - k') = h + k' by ring,
      abs_of_pos (add_pos hh hk')]
  have hlin : HasDerivAt (fun k' : ℝ ↦ -θ * (h + k')) (-θ) k := by
    convert ((hasDerivAt_id' k).const_add h).const_mul (-θ) using 1; ring
  have hd : HasDerivAt (fun k' ↦ (σ ^ 2 / (2 * θ)) * Real.exp (-θ * (h + k')))
      (-(σ ^ 2 / 2) * Real.exp (-θ * (h + k))) k := by
    convert (hlin.exp).const_mul (σ ^ 2 / (2 * θ)) using 1; field_simp [hθ.ne']
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Mixed derivative of the OU two-point function at positive offsets $h, k > 0$ (eq. 4.22):
$\partial_h \partial_k G^{(2)}(t + h, t - k) = \frac{\sigma^2 \theta}{2} e^{-\theta (h + k)}$. -/
theorem deriv_deriv_schwinger_ouProcess {θ σ : ℝ} (hθ : 0 < θ) (t : ℝ) {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) :
    deriv (fun h' ↦ deriv (fun k' ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t + h', t - k']) k) h =
      (σ ^ 2 * θ / 2) * Real.exp (-θ * (h + k)) := by
  have hev :
      (fun h' ↦ deriv (fun k' ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t + h', t - k']) k) =ᶠ[𝓝 h]
        fun h' ↦ -(σ ^ 2 / 2) * Real.exp (-θ * (h' + k)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hh] with h' hh'
    exact deriv_schwinger_ouProcess_right hθ t hh' hk
  have hlin : HasDerivAt (fun h' : ℝ ↦ -θ * (h' + k)) (-θ) h := by
    convert ((hasDerivAt_id' h).add_const k).const_mul (-θ) using 1; ring
  have hd : HasDerivAt (fun h' ↦ -(σ ^ 2 / 2) * Real.exp (-θ * (h' + k)))
      ((σ ^ 2 * θ / 2) * Real.exp (-θ * (h + k))) h := by
    convert (hlin.exp).const_mul (-(σ ^ 2 / 2)) using 1; ring
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Second momentum moment via the mixed derivative limit (eq. 4.22):
$\lim_{(h, k) \to (0^+, 0^+)} \partial_h \partial_k G^{(2)}(t + h, t - k) =
\frac{\sigma^2 \theta}{2}$. -/
theorem tendsto_deriv_deriv_schwinger_ouProcess {θ σ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
        deriv (fun h' ↦ deriv (fun k' ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t + h', t - k']) p.2)
          p.1)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (σ ^ 2 * θ / 2)) := by
  have hev : (fun p : ℝ × ℝ ↦
        deriv (fun h' ↦ deriv (fun k' ↦ schwinger ouProcess (ouLaw θ σ hθ) ![t + h', t - k']) p.2)
          p.1) =ᶠ[𝓝[>] 0 ×ˢ 𝓝[>] 0]
      fun p : ℝ × ℝ ↦ (σ ^ 2 * θ / 2) * Real.exp (-θ * (p.1 + p.2)) := by
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact deriv_deriv_schwinger_ouProcess hθ t hp.1 hp.2
  have h0 := (by fun_prop :
      Continuous fun p : ℝ × ℝ ↦ (σ ^ 2 * θ / 2) * Real.exp (-θ * (p.1 + p.2))).tendsto (0, 0)
  rw [nhds_prod_eq] at h0
  exact (by simpa using h0.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds) :
    Tendsto (fun p : ℝ × ℝ ↦ (σ ^ 2 * θ / 2) * Real.exp (-θ * (p.1 + p.2)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (σ ^ 2 * θ / 2))).congr' hev.symm

/-- Finite-difference estimator for the squared momentum $p(t)^2$ (line 1042):
$(X(t + \Delta t) X(t - \Delta t) - X(t + \Delta t) X(t) - X(t) X(t - \Delta t) + X(t)^2) /
\Delta t^2$. -/
noncomputable def ouFiniteDiffMomentumSq {Ω : Type*} (X : ℝ → Ω → ℝ) (Δt t : ℝ) (ω : Ω) : ℝ :=
  (X (t + Δt) ω * X (t - Δt) ω - X (t + Δt) ω * X t ω -
    X t ω * X (t - Δt) ω + X t ω ^ 2) / Δt ^ 2

theorem ouFiniteDiffMomentumSq_def {Ω : Type*} (X : ℝ → Ω → ℝ) (Δt t : ℝ) :
    ouFiniteDiffMomentumSq X Δt t = fun ω ↦
      (X (t + Δt) ω * X (t - Δt) ω - X (t + Δt) ω * X t ω -
        X t ω * X (t - Δt) ω + X t ω ^ 2) / Δt ^ 2 := rfl

@[simp, grind =] theorem ouFiniteDiffMomentumSq_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (Δt t : ℝ)
    (ω : Ω) :
    ouFiniteDiffMomentumSq X Δt t ω =
      (X (t + Δt) ω * X (t - Δt) ω - X (t + Δt) ω * X t ω -
        X t ω * X (t - Δt) ω + X t ω ^ 2) / Δt ^ 2 := rfl

/-- Exact finite-$\Delta t$ expectation of `ouFiniteDiffMomentumSq` in the stationary OU process
(line 1042). -/
theorem integral_ouFiniteDiffMomentumSq {θ σ : ℝ} (hθ : 0 < θ) {Δt : ℝ} (hΔt : 0 < Δt) (t : ℝ) :
    ∫ ω, ouFiniteDiffMomentumSq ouProcess Δt t ω ∂ouLaw θ σ hθ =
      (σ ^ 2 / (2 * θ)) * (Real.exp (-2 * θ * Δt) - 2 * Real.exp (-θ * Δt) + 1) / Δt ^ 2 := by
  have ht := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval t).memLp_two
  have htm := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (t - Δt)).memLp_two
  have htp := ((isGaussianProcess_ouProcess θ σ hθ).hasGaussianLaw_eval (t + Δt)).memLp_two
  have hpt : (fun ω ↦ ouFiniteDiffMomentumSq ouProcess Δt t ω) = fun ω ↦
      ((ouProcess (t + Δt) ω * ouProcess (t - Δt) ω - ouProcess (t + Δt) ω * ouProcess t ω) -
        ouProcess t ω * ouProcess (t - Δt) ω + ouProcess t ω ^ 2) / Δt ^ 2 := by
    ext ω; rw [ouFiniteDiffMomentumSq_apply]
  rw [hpt, integral_div,
    integral_add (f := fun ω ↦
        ouProcess (t + Δt) ω * ouProcess (t - Δt) ω - ouProcess (t + Δt) ω * ouProcess t ω -
          ouProcess t ω * ouProcess (t - Δt) ω)
      (g := fun ω ↦ ouProcess t ω ^ 2)
      (((htp.integrable_mul htm).sub (htp.integrable_mul ht)).sub (ht.integrable_mul htm))
      ht.integrable_sq,
    integral_sub (f := fun ω ↦
        ouProcess (t + Δt) ω * ouProcess (t - Δt) ω - ouProcess (t + Δt) ω * ouProcess t ω)
      (g := fun ω ↦ ouProcess t ω * ouProcess (t - Δt) ω)
      ((htp.integrable_mul htm).sub (htp.integrable_mul ht)) (ht.integrable_mul htm),
    integral_sub (f := fun ω ↦ ouProcess (t + Δt) ω * ouProcess (t - Δt) ω)
      (g := fun ω ↦ ouProcess (t + Δt) ω * ouProcess t ω)
      (htp.integrable_mul htm) (htp.integrable_mul ht)]
  simp_rw [pow_two]
  rw [ou_two_point hθ (t + Δt) (t - Δt), ou_two_point hθ (t + Δt) t, ou_two_point hθ t (t - Δt),
    ou_two_point hθ t t, show (t + Δt) - (t - Δt) = 2 * Δt by ring, show (t + Δt) - t = Δt by ring,
    show t - (t - Δt) = Δt by ring, sub_self, abs_zero, abs_of_pos hΔt,
    abs_of_pos (by positivity : 0 < 2 * Δt), mul_zero, Real.exp_zero, mul_one,
    show -θ * (2 * Δt) = -2 * θ * Δt by ring]
  ring

/-- Continuum limit of the finite-difference squared momentum expectation (line 1042):
$\lim_{\Delta t \to 0^+} \langle p(t)^2 \rangle_{\Delta t} = \frac{\sigma^2 \theta}{2}$. -/
theorem tendsto_integral_ouFiniteDiffMomentumSq {θ σ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    Tendsto (fun Δt ↦ ∫ ω, ouFiniteDiffMomentumSq ouProcess Δt t ω ∂ouLaw θ σ hθ)
      (𝓝[>] 0) (𝓝 (σ ^ 2 * θ / 2)) := by
  have hev : (fun Δt ↦ ∫ ω, ouFiniteDiffMomentumSq ouProcess Δt t ω ∂ouLaw θ σ hθ) =ᶠ[𝓝[>] 0]
      fun Δt ↦ (σ ^ 2 / (2 * θ)) * ((1 - Real.exp (-θ * Δt)) / Δt) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with Δt hΔt
    rw [integral_ouFiniteDiffMomentumSq hθ hΔt t, show Real.exp (-2 * θ * Δt) =
      Real.exp (-θ * Δt) ^ 2 from by rw [pow_two, ← Real.exp_add]; congr 1; ring]; ring
  refine Tendsto.congr' hev.symm ?_
  rw [show σ ^ 2 * θ / 2 = (σ ^ 2 / (2 * θ)) * θ ^ 2 from by field_simp [hθ.ne']]
  exact ((tendsto_one_sub_exp_neg_mul_div θ).pow 2).const_mul (σ ^ 2 / (2 * θ))

/-- Heisenberg uncertainty product saturation in the stationary Ornstein–Uhlenbeck process
(Table 1 `\label{tab:hup}`):
$(\Delta x)^2 = \frac{\sigma^2}{2\theta}$, $(\Delta p)^2 = \frac{\sigma^2 \theta}{2}$, and
$(\Delta x)^2 (\Delta p)^2 = \frac{\sigma^4}{4}$ (which equals $\frac{\hbar^2}{4}$ for $m = 1$). -/
theorem ou_hup_saturation {θ σ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    Var[ouProcess t; ouLaw θ σ hθ] = σ ^ 2 / (2 * θ) ∧
      Tendsto (fun Δt ↦ ∫ ω, ouFiniteDiffMomentumSq ouProcess Δt t ω ∂ouLaw θ σ hθ)
        (𝓝[>] 0) (𝓝 (σ ^ 2 * θ / 2)) ∧ (σ ^ 2 / (2 * θ)) * (σ ^ 2 * θ / 2) = σ ^ 4 / 4 := by
  refine ⟨?_, tendsto_integral_ouFiniteDiffMomentumSq hθ t, by field_simp [hθ.ne']; ring⟩
  rw [← covariance_self (measurable_ouProcess t).aemeasurable, covariance_ouProcess θ σ hθ]; simp

end OUSpectrumAndHUP

end Papers.arxiv_2504_05462
