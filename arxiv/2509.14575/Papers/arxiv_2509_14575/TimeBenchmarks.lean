module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrew Qing He, Wei Cai, "Learning Neural Pushforward Samplers for Distributions from
Fokker-Planck Equations by Weak Adversarial Training", arXiv:2509.14575,
https://arxiv.org/abs/2509.14575. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2509_14575.TimeDependent
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Time-Dependent Ornstein–Uhlenbeck Analytical Benchmarks (1D, 10D, 100D, and Arbitrary `n`-D)

This module formalizes the time-dependent Ornstein–Uhlenbeck analytical solutions (mean/variance
ODEs and limits, `n`-D Gaussian density normalization, strong Fokker–Planck PDE satisfaction,
space-time strong-to-weak duality against `temporalSinPlaneWaveFamily n`, and global `ℝ≥0∞`
minimax optimality), the Section 3.6.2 linear-initial pushforward map, and the smooth strictly
elliptic sign and diffusion-scaling counterexamples from Sections 3.6–3.7 of He and Cai
(`arXiv:2509.14575`).

## Main declarations

- `Papers.arxiv_2509_14575.ouTimeMean`, `Papers.arxiv_2509_14575.ouTimeVar`,
  `Papers.arxiv_2509_14575.tendsto_ouTimeMean_atTop`,
  `Papers.arxiv_2509_14575.tendsto_ouTimeVar_atTop`,
  `Papers.arxiv_2509_14575.hasDerivAt_ouTimeMean`,
  `Papers.arxiv_2509_14575.hasDerivAt_ouTimeVar`.
- `Papers.arxiv_2509_14575.ouTimeDensityND`,
  `Papers.arxiv_2509_14575.ouTimeDensityND_zero_eq`,
  `Papers.arxiv_2509_14575.isProbabilityDensity_ouTimeDensityND`,
  `Papers.arxiv_2509_14575.timeFpeStrongOp_ouTimeDensityND_eq_zero`,
  `Papers.arxiv_2509_14575.isTimeFPEStrongSolution_ouTimeDensityND`,
  `Papers.arxiv_2509_14575.isTimeFPEWeakMeasureSolution_ouTimeDensityND`,
  `Papers.arxiv_2509_14575.worstCaseTimePopulationWeakLoss_ouTimeDensityND_eq_zero`.
- `Papers.arxiv_2509_14575.linearInitTimePushforward`,
  `Papers.arxiv_2509_14575.linearInitTimePushforward_zero`,
  `Papers.arxiv_2509_14575.map_linearInitTimePushforward_zero`.
- `Papers.arxiv_2509_14575.timeWeakForm_sign_elliptic_counterexample`,
  `Papers.arxiv_2509_14575.ouTime1D_halfDiff_counterexample`.

## Source correspondence

From `main.tex` (Sections 3.6 and 3.7):
- Section 3.6.1, Eqs. (40)–(41) & Section 3.7.2, Eqs. (44)–(45): `ouTimeMean`, `ouTimeVar`,
  `tendsto_ouTimeMean_atTop`, `tendsto_ouTimeVar_atTop`, `hasDerivAt_ouTimeMean`,
  `hasDerivAt_ouTimeVar`, `ouTimeDensityND`, `ouTimeDensityND_zero_eq`,
  `isProbabilityDensity_ouTimeDensityND`, `timeFpeStrongOp_ouTimeDensityND_eq_zero`,
  `isTimeFPEStrongSolution_ouTimeDensityND`, `isTimeFPEWeakMeasureSolution_ouTimeDensityND`,
  `worstCaseTimePopulationWeakLoss_ouTimeDensityND_eq_zero`, `ouTime1D_halfDiff_counterexample`.
- Section 3.6.2, Eq. (43): `linearInitTimePushforward`, `linearInitTimePushforward_zero`,
  `map_linearInitTimePushforward_zero`.
- Section 2.3.1, Eq. (11) & Section 2.3.4, Eq. (20):
  `timeWeakForm_sign_elliptic_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`: Entry 2 (`timeWeakForm_sign_elliptic_counterexample`) and
Entry 3 (`ouTime1D_halfDiff_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2509_14575

open ProbabilityTheory MeasureTheory Matrix Filter
open scoped BigOperators ENNReal NNReal Topology ContDiff

section HelpersOU

private lemma differentiable_coordPartial_of_contDiff_nd {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) : Differentiable ℝ (coordPartial i f) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hcp : coordPartial i f =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ f y) :=
    funext fun y ↦ by rw [coordPartial_apply, (hdf y).lineDeriv_eq_fderiv]; rfl
  rw [hcp]; exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf2

private lemma coordPartial_const_mul_nd {n : ℕ} (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : coordPartial i (fun y ↦ c * f y) x = c * coordPartial i f x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]; exact deriv_const_mul_field c
private lemma coordPartial_affine_coord {n : ℕ} (i : Fin n) (a b : ℝ) (x : Fin n → ℝ) :
    coordPartial i (fun y : Fin n → ℝ ↦ a * (y i - b)) x = a := by
  rw [coordPartial_eq_deriv_update]
  have hf : (fun u : ℝ ↦ a * (Function.update x i u i - b)) = fun u ↦ a * (u - b) :=
    funext fun _ ↦ by simp
  rw [hf, (((hasDerivAt_id' (x i)).sub_const b).const_mul a).congr_deriv (mul_one a) |>.deriv]
private lemma coordPartial2_offdiag_smul_one {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    coordPartial i (coordPartial j
      (fun y ↦ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * f y)) x = 0 := by
  have hz1 : (fun y : Fin n → ℝ ↦ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * f y) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp [hij]
  have hz2 : coordPartial j (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun y ↦ coordPartial_const j 0 y
  rw [hz1, hz2, coordPartial_const]
private lemma integrable_sq_mul_exp_neg_mul_sq_nd {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-b * u ^ 2)) volume := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
private lemma integrable_nd_prod_of_1d {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i : Fin n, Integrable (f i) volume) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) volume := by
  rw [MeasureTheory.volume_pi]; exact MeasureTheory.Integrable.fintype_prod hf

end HelpersOU

section TimeDependentOU

/-- Time-dependent Ornstein–Uhlenbeck mean `m_i(t) = μ_{0,i} e^{-θ t} + μ_i (1 - e^{-θ t})`. -/
noncomputable def ouTimeMean (θ μ₀ μ t : ℝ) : ℝ :=
  μ₀ * Real.exp (-θ * t) + μ * (1 - Real.exp (-θ * t))

lemma ouTimeMean_def (θ μ₀ μ : ℝ) :
    ouTimeMean θ μ₀ μ = fun t ↦ μ₀ * Real.exp (-θ * t) + μ * (1 - Real.exp (-θ * t)) := rfl

@[simp, grind =] lemma ouTimeMean_apply (θ μ₀ μ t : ℝ) :
    ouTimeMean θ μ₀ μ t = μ₀ * Real.exp (-θ * t) + μ * (1 - Real.exp (-θ * t)) := rfl

/-- Time-dependent Ornstein–Uhlenbeck variance `v(t) = σ₀² e^{-2θt} + (σ²/(2θ))(1 - e^{-2θt})`. -/
noncomputable def ouTimeVar (θ σ₀ σ t : ℝ) : ℝ :=
  σ₀ ^ 2 * Real.exp (-2 * θ * t) + (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))

lemma ouTimeVar_def (θ σ₀ σ : ℝ) : ouTimeVar θ σ₀ σ = fun t ↦
    σ₀ ^ 2 * Real.exp (-2 * θ * t) + (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) := rfl

@[simp, grind =] lemma ouTimeVar_apply (θ σ₀ σ t : ℝ) : ouTimeVar θ σ₀ σ t =
    σ₀ ^ 2 * Real.exp (-2 * θ * t) + (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) := rfl

/-- At `t = 0`, `ouTimeMean` equals `μ₀`. -/
lemma ouTimeMean_zero (θ μ₀ μ : ℝ) : ouTimeMean θ μ₀ μ 0 = μ₀ := by simp [ouTimeMean_apply]

/-- At `t = 0`, `ouTimeVar` equals `σ₀²`. -/
lemma ouTimeVar_zero (θ σ₀ σ : ℝ) : ouTimeVar θ σ₀ σ 0 = σ₀ ^ 2 := by simp [ouTimeVar_apply]

/-- For `θ > 0`, `σ₀ > 0`, `t ≥ 0`, `ouTimeVar θ σ₀ σ t > 0`. -/
lemma ouTimeVar_pos {θ σ₀ σ t : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀) (ht : 0 ≤ t) :
    0 < ouTimeVar θ σ₀ σ t := by
  rw [ouTimeVar_apply]
  have h1 : 0 < σ₀ ^ 2 * Real.exp (-2 * θ * t) := mul_pos (sq_pos_of_pos hσ₀) (Real.exp_pos _)
  have h2 : 0 ≤ (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  linarith

/-- Uniform positive lower and upper bounds on `ouTimeVar θ σ₀ σ t` for `t ≥ 0` when `θ > 0`. -/
lemma ouTimeVar_bounds {θ σ₀ σ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    min (σ₀ ^ 2) (σ ^ 2 / (2 * θ)) ≤ ouTimeVar θ σ₀ σ t ∧
      ouTimeVar θ σ₀ σ t ≤ max (σ₀ ^ 2) (σ ^ 2 / (2 * θ)) := by
  rw [ouTimeVar_apply]; set e : ℝ := Real.exp (-2 * θ * t)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1' : 0 ≤ 1 - e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  exact ⟨by linarith [mul_le_mul_of_nonneg_right (min_le_left (σ₀ ^ 2) (σ ^ 2 / (2 * θ))) he0,
      mul_le_mul_of_nonneg_right (min_le_right (σ₀ ^ 2) (σ ^ 2 / (2 * θ))) he1'],
    by linarith [mul_le_mul_of_nonneg_right (le_max_left (σ₀ ^ 2) (σ ^ 2 / (2 * θ))) he0,
      mul_le_mul_of_nonneg_right (le_max_right (σ₀ ^ 2) (σ ^ 2 / (2 * θ))) he1']⟩

/-- Exponential relaxation `ouTimeMean θ μ₀ μ t → μ` as `t → ∞` whenever `θ > 0`. -/
theorem tendsto_ouTimeMean_atTop {θ : ℝ} (hθ : 0 < θ) (μ₀ μ : ℝ) :
    Tendsto (ouTimeMean θ μ₀ μ) atTop (𝓝 μ) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-θ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hθ tendsto_id)
  rw [ouTimeMean_def]
  simpa only [mul_zero, sub_zero, mul_one, zero_add] using
    (hexp.const_mul μ₀).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul μ)

/-- Exponential relaxation `ouTimeVar θ σ₀ σ t → σ² / (2θ)` as `t → ∞` whenever `θ > 0`. -/
theorem tendsto_ouTimeVar_atTop {θ : ℝ} (hθ : 0 < θ) (σ₀ σ : ℝ) :
    Tendsto (ouTimeVar θ σ₀ σ) atTop (𝓝 (σ ^ 2 / (2 * θ))) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * θ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul, mul_assoc] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (by positivity : 0 < 2 * θ) tendsto_id)
  rw [ouTimeVar_def]
  simpa only [mul_zero, sub_zero, mul_one, zero_add] using
    (hexp.const_mul (σ₀ ^ 2)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (σ ^ 2 / (2 * θ)))

/-- ODE satisfied by `ouTimeMean`: `d/dt m(t) = -θ (m(t) - μ)`. -/
lemma hasDerivAt_ouTimeMean (θ μ₀ μ t : ℝ) :
    HasDerivAt (ouTimeMean θ μ₀ μ) (-θ * (ouTimeMean θ μ₀ μ t - μ)) t := by
  have hrew : ouTimeMean θ μ₀ μ = fun s ↦ μ + (μ₀ - μ) * Real.exp (-θ * s) :=
    funext fun s ↦ by dsimp only [ouTimeMean]; ring
  rw [hrew]
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-θ * s)) (-θ * Real.exp (-θ * t)) t :=
    (((hasDerivAt_id' t).const_mul (-θ)).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  exact ((hd_exp.const_mul (μ₀ - μ)).const_add μ).congr_deriv (by dsimp only [ouTimeMean]; ring)

/-- ODE satisfied by `ouTimeVar`: `d/dt v(t) = -2 θ v(t) + σ²`. -/
lemma hasDerivAt_ouTimeVar {θ : ℝ} (hθ : θ ≠ 0) (σ₀ σ t : ℝ) :
    HasDerivAt (ouTimeVar θ σ₀ σ) (-2 * θ * ouTimeVar θ σ₀ σ t + σ ^ 2) t := by
  have hrew : ouTimeVar θ σ₀ σ =
      fun s ↦ σ ^ 2 / (2 * θ) + (σ₀ ^ 2 - σ ^ 2 / (2 * θ)) * Real.exp (-2 * θ * s) :=
    funext fun s ↦ by dsimp only [ouTimeVar]; ring
  rw [hrew]
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * θ * s))
      (-2 * θ * Real.exp (-2 * θ * t)) t :=
    (((hasDerivAt_id' t).const_mul (-2 * θ)).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  refine ((hd_exp.const_mul (σ₀ ^ 2 - σ ^ 2 / (2 * θ))).const_add (σ ^ 2 / (2 * θ))).congr_deriv ?_
  dsimp only [ouTimeVar]; field_simp [hθ]; ring

/-- Closed-form `n`-dimensional time-dependent Ornstein–Uhlenbeck Gaussian density. -/
noncomputable def ouTimeDensityND {n : ℕ} (θ σ₀ σ : ℝ) (μ₀ μ : Fin n → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (Real.sqrt (2 * Real.pi * ouTimeVar θ σ₀ σ t))⁻¹ *
    Real.exp (-((x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t))

lemma ouTimeDensityND_def {n : ℕ} (θ σ₀ σ : ℝ) (μ₀ μ : Fin n → ℝ) :
    ouTimeDensityND θ σ₀ σ μ₀ μ = fun t x ↦
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi * ouTimeVar θ σ₀ σ t))⁻¹ *
        Real.exp (-((x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t)) := rfl

@[simp, grind =] lemma ouTimeDensityND_apply {n : ℕ} (θ σ₀ σ : ℝ) (μ₀ μ : Fin n → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : ouTimeDensityND θ σ₀ σ μ₀ μ t x =
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi * ouTimeVar θ σ₀ σ t))⁻¹ *
        Real.exp (-((x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t)) := rfl

/-- Initial condition at `t = 0`: `ouTimeDensityND` equals the factorized `𝒩(μ₀, σ₀² I)` density. -/
theorem ouTimeDensityND_zero_eq {n : ℕ} (θ σ₀ σ : ℝ) (μ₀ μ : Fin n → ℝ) (x : Fin n → ℝ) :
    ouTimeDensityND θ σ₀ σ μ₀ μ 0 x =
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi * σ₀ ^ 2))⁻¹ *
        Real.exp (-((x i - μ₀ i) ^ 2) / (2 * σ₀ ^ 2)) := by
  simp only [ouTimeDensityND_apply, ouTimeMean_zero, ouTimeVar_zero]

/-- Unit probability-density normalization `IsProbabilityDensity` for `ouTimeDensityND`. -/
theorem isProbabilityDensity_ouTimeDensityND {n : ℕ} {θ σ₀ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (σ : ℝ) (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityDensity (ouTimeDensityND θ σ₀ σ μ₀ μ t) := by
  have hv_pos : 0 < ouTimeVar θ σ₀ σ t := ouTimeVar_pos hθ hσ₀ ht
  refine ⟨fun x ↦ Finset.prod_nonneg fun _ _ ↦ by positivity, ?_⟩
  simp_rw [ouTimeDensityND_apply]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n ↦ ℝ)
    (fun i u ↦ (Real.sqrt (2 * Real.pi * ouTimeVar θ σ₀ σ t))⁻¹ *
      Real.exp (-((u - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t)))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [integral_const_mul, integral_sub_right_eq_self
    (f := fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * ouTimeVar θ σ₀ σ t))) (ouTimeMean θ (μ₀ i) (μ i) t)]
  have hexp : (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * ouTimeVar θ σ₀ σ t))) =
      fun u ↦ Real.exp (-(1 / (2 * ouTimeVar θ σ₀ σ t)) * u ^ 2) := funext fun u ↦ by ring_nf
  rw [hexp, integral_gaussian (1 / (2 * ouTimeVar θ σ₀ σ t)),
    ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  have hprod : (2 * Real.pi * ouTimeVar θ σ₀ σ t)⁻¹ *
      (Real.pi / (1 / (2 * ouTimeVar θ σ₀ σ t))) = 1 := by field_simp [Real.pi_ne_zero, hv_pos.ne']
  rw [hprod, Real.sqrt_one]

private noncomputable def ouFactor (θ σ₀ σ μ₀ μ t xi : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ouTimeVar θ σ₀ σ t))⁻¹ *
    Real.exp (-((xi - ouTimeMean θ μ₀ μ t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t))
private noncomputable def ouFactorTimeLogDeriv (θ σ₀ σ μ₀i μi t xi : ℝ) : ℝ :=
  (-2 * θ * ouTimeVar θ σ₀ σ t + σ ^ 2) *
      (-(1 / (2 * ouTimeVar θ σ₀ σ t)) +
        (xi - ouTimeMean θ μ₀i μi t) ^ 2 / (2 * (ouTimeVar θ σ₀ σ t) ^ 2)) +
    ((xi - ouTimeMean θ μ₀i μi t) / ouTimeVar θ σ₀ σ t) * (-θ * (ouTimeMean θ μ₀i μi t - μi))
private lemma hasDerivAt_ouFactor_time {θ σ₀ σ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (μ₀i μi : ℝ) {t : ℝ} (ht : 0 ≤ t) (xi : ℝ) :
    HasDerivAt (fun s ↦ ouFactor θ σ₀ σ μ₀i μi s xi)
      (ouFactorTimeLogDeriv θ σ₀ σ μ₀i μi t xi * ouFactor θ σ₀ σ μ₀i μi t xi) t := by
  let v := ouTimeVar θ σ₀ σ; let m := ouTimeMean θ μ₀i μi
  have hv_pos : 0 < v t := ouTimeVar_pos hθ hσ₀ ht
  have hv_ne : v t ≠ 0 := hv_pos.ne'
  have h2pv_pos : 0 < 2 * Real.pi * v t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v t) := Real.sqrt_pos.mpr h2pv_pos
  have hdv : HasDerivAt v (-2 * θ * v t + σ ^ 2) t := hasDerivAt_ouTimeVar hθ.ne' σ₀ σ t
  have hdm : HasDerivAt m (-θ * (m t - μi)) t := hasDerivAt_ouTimeMean θ μ₀i μi t
  have hd_inv : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * v s))⁻¹)
      ((-(1 / (2 * v t)) * (-2 * θ * v t + σ ^ 2)) * (Real.sqrt (2 * Real.pi * v t))⁻¹) t := by
    refine (((Real.hasDerivAt_sqrt h2pv_pos.ne').comp t (hdv.const_mul (2 * Real.pi))).inv
      hsqrt_pos.ne').congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [Real.sq_sqrt h2pv_pos.le]
    field_simp [hsqrt_pos.ne', Real.pi_ne_zero, hv_ne]
  have hd_num : HasDerivAt (fun s ↦ -((xi - m s) ^ 2)) (2 * (xi - m t) * (-θ * (m t - μi))) t :=
    (((hdm.const_sub xi).pow 2).neg).congr_deriv (by ring)
  have hd_quot : HasDerivAt (fun s ↦ -((xi - m s) ^ 2) / (2 * v s))
      (((xi - m t) / v t) * (-θ * (m t - μi)) +
        ((xi - m t) ^ 2 / (2 * (v t) ^ 2)) * (-2 * θ * v t + σ ^ 2)) t :=
    (hd_num.div (hdv.const_mul 2) (by positivity : 2 * v t ≠ 0)).congr_deriv
      (by field_simp [hv_ne]; ring)
  exact (hd_inv.mul hd_quot.exp).congr_deriv
    (by dsimp only [ouFactor, ouFactorTimeLogDeriv, v, m]; ring)
private lemma hasDerivAt_ouTimeDensityND_time {n : ℕ} {θ σ₀ σ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x)
      ((∑ i : Fin n, ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)) *
        ouTimeDensityND θ σ₀ σ μ₀ μ t x) t := by
  have hind : ∀ u : Finset (Fin n),
      HasDerivAt (fun s ↦ ∏ i ∈ u, ouFactor θ σ₀ σ (μ₀ i) (μ i) s (x i))
        ((∑ i ∈ u, ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)) *
          ∏ i ∈ u, ouFactor θ σ₀ σ (μ₀ i) (μ i) t (x i)) t := fun u ↦ by
    induction u using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty, Finset.sum_empty, zero_mul] using hasDerivAt_const t (1 : ℝ)
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      refine ((hasDerivAt_ouFactor_time hθ hσ₀ (μ₀ a) (μ a) ht (x a)).mul ih).congr_deriv ?_
      rw [Finset.sum_insert ha]; ring
  exact hind Finset.univ
private lemma deriv_ouTimeDensityND_time_eq_sum {n : ℕ} {θ σ₀ σ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t =
      (∑ i : Fin n, ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)) *
        ouTimeDensityND θ σ₀ σ μ₀ μ t x :=
  (hasDerivAt_ouTimeDensityND_time hθ hσ₀ μ₀ μ ht x).deriv
private lemma hasDerivAt_ouFactor_space {θ σ₀ σ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (μ₀i μi : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (fun w ↦ ouFactor θ σ₀ σ μ₀i μi t w)
      (-((u - ouTimeMean θ μ₀i μi t) / ouTimeVar θ σ₀ σ t) * ouFactor θ σ₀ σ μ₀i μi t u) u := by
  let v := ouTimeVar θ σ₀ σ t; let m := ouTimeMean θ μ₀i μi t
  have hv_ne : v ≠ 0 := (ouTimeVar_pos hθ hσ₀ ht).ne'
  have hs : HasDerivAt (fun w : ℝ ↦ (w - m) ^ 2) (2 * (u - m)) u :=
    (((hasDerivAt_id' u).sub_const m).pow 2).congr_deriv (by ring)
  have hq : HasDerivAt (fun w : ℝ ↦ -((w - m) ^ 2) / (2 * v)) (-((u - m) / v)) u :=
    ((hs.neg).div_const (2 * v)).congr_deriv (by field_simp [hv_ne])
  exact ((hq.exp).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹).congr_deriv
    (by dsimp only [ouFactor, v, m]; ring)
private lemma contDiff_ouTimeDensityND_space {n : ℕ} (θ σ₀ σ : ℝ) (μ₀ μ : Fin n → ℝ) (t : ℝ) :
    ContDiff ℝ 2 (ouTimeDensityND θ σ₀ σ μ₀ μ t) := by
  rw [ouTimeDensityND_def]
  exact contDiff_prod fun i _ ↦ contDiff_const.mul (ContDiff.exp
    (((((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).sub contDiff_const).pow 2).neg).div_const
      (2 * ouTimeVar θ σ₀ σ t)))
private lemma coordPartial_ouTimeDensityND {n : ℕ} {θ σ₀ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (σ : ℝ) (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) (x : Fin n → ℝ) :
    coordPartial i (ouTimeDensityND θ σ₀ σ μ₀ μ t) x =
      (-((x i - ouTimeMean θ (μ₀ i) (μ i) t) / ouTimeVar θ σ₀ σ t)) *
        ouTimeDensityND θ σ₀ σ μ₀ μ t x := by
  let P_rem : (Fin n → ℝ) → ℝ := fun y ↦
    ∏ k ∈ Finset.univ.erase i, ouFactor θ σ₀ σ (μ₀ k) (μ k) t (y k)
  rw [coordPartial_eq_deriv_update]
  have hsplit : (fun u : ℝ ↦ ouTimeDensityND θ σ₀ σ μ₀ μ t (Function.update x i u)) =
      fun u ↦ P_rem x * ouFactor θ σ₀ σ (μ₀ i) (μ i) t u := funext fun u ↦ by
    change (∏ k : Fin n, ouFactor θ σ₀ σ (μ₀ k) (μ k) t (Function.update x i u k)) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsplit, deriv_const_mul_field, (hasDerivAt_ouFactor_space hθ hσ₀ (μ₀ i) (μ i) ht (x i)).deriv,
    ← mul_assoc, mul_comm (P_rem x), mul_assoc, mul_comm (P_rem x)]
  congr 1
  exact Finset.mul_prod_erase Finset.univ
    (fun k ↦ ouFactor θ σ₀ σ (μ₀ k) (μ k) t (x k)) (Finset.mem_univ i)
private lemma coordPartial2_diag_ouTimeDensityND {n : ℕ} {θ σ₀ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (σ : ℝ) (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordPartial i (coordPartial i (fun y ↦ c * ouTimeDensityND θ σ₀ σ μ₀ μ t y)) x =
      c * (-(1 / ouTimeVar θ σ₀ σ t) +
        (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 / (ouTimeVar θ σ₀ σ t) ^ 2) *
        ouTimeDensityND θ σ₀ σ μ₀ μ t x := by
  have hrho_diff : Differentiable ℝ (ouTimeDensityND θ σ₀ σ μ₀ μ t) :=
    (contDiff_ouTimeDensityND_space θ σ₀ σ μ₀ μ t).differentiable two_ne_zero
  let a := -(c / ouTimeVar θ σ₀ σ t); let m := ouTimeMean θ (μ₀ i) (μ i) t
  have h1 : coordPartial i (fun y ↦ c * ouTimeDensityND θ σ₀ σ μ₀ μ t y) =
      fun y ↦ (a * (y i - m)) * ouTimeDensityND θ σ₀ σ μ₀ μ t y := funext fun y ↦ by
    rw [coordPartial_const_mul_nd, coordPartial_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht i y]
    dsimp only [a, m]; ring
  have hlin_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ a * (y i - m)) x := by fun_prop
  rw [h1, coordPartial_mul i hlin_diff (hrho_diff x),
    coordPartial_affine_coord i a m x, coordPartial_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht i x]
  dsimp only [a, m]
  have hv_ne : ouTimeVar θ σ₀ σ t ≠ 0 := (ouTimeVar_pos hθ hσ₀ ht).ne'
  field_simp [hv_ne]
private lemma coordPartial_drift_ouTimeDensityND {n : ℕ} {θ σ₀ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (σ : ℝ) (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) (x : Fin n → ℝ) :
    coordPartial i (fun y ↦ (-θ * (y i - μ i)) * ouTimeDensityND θ σ₀ σ μ₀ μ t y) x =
      (-θ + θ * (x i - μ i) * ((x i - ouTimeMean θ (μ₀ i) (μ i) t) / ouTimeVar θ σ₀ σ t)) *
        ouTimeDensityND θ σ₀ σ μ₀ μ t x := by
  have hrho_diff : Differentiable ℝ (ouTimeDensityND θ σ₀ σ μ₀ μ t) :=
    (contDiff_ouTimeDensityND_space θ σ₀ σ μ₀ μ t).differentiable two_ne_zero
  have hb_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ -θ * (y i - μ i)) x := by fun_prop
  rw [coordPartial_mul i hb_diff (hrho_diff x), coordPartial_affine_coord i (-θ) (μ i) x,
    coordPartial_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht i x]; ring

/-- Exact time-dependent Fokker–Planck PDE identity `timeFpeStrongOp = 0` for `ouTimeDensityND`. -/
theorem timeFpeStrongOp_ouTimeDensityND_eq_zero {n : ℕ} {θ σ₀ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (σ : ℝ) (μ₀ μ : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    timeFpeStrongOp (fun _ y i ↦ -θ * (y i - μ i))
      (fun _ _ ↦ σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (ouTimeDensityND θ σ₀ σ μ₀ μ) t x = 0 := by
  rw [timeFpeStrongOp_apply, fpeStrongOp_apply,
    deriv_ouTimeDensityND_time_eq_sum hθ hσ₀ μ₀ μ ht x]
  have hdiag_sum : ∑ i : Fin n, ∑ j : Fin n,
        coordPartial i (coordPartial j
          (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j *
            ouTimeDensityND θ σ₀ σ μ₀ μ t y)) x =
      ∑ i : Fin n, coordPartial i (coordPartial i
        (fun y ↦ σ ^ 2 * ouTimeDensityND θ σ₀ σ μ₀ μ t y)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · exact fun j _ hji ↦ coordPartial2_offdiag_smul_one (σ ^ 2) _ hji.symm x
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  change (∑ i : Fin n, ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)) *
        ouTimeDensityND θ σ₀ σ μ₀ μ t x +
      (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        coordPartial i (coordPartial j
          (fun y ↦ (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j *
            ouTimeDensityND θ σ₀ σ μ₀ μ t y)) x +
      ∑ i : Fin n, coordPartial i
        (fun y ↦ (-θ * (y i - μ i)) * ouTimeDensityND θ σ₀ σ μ₀ μ t y) x) = 0
  rw [hdiag_sum]
  simp_rw [coordPartial2_diag_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht (σ ^ 2),
    coordPartial_drift_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  dsimp only [ouFactorTimeLogDeriv]
  have hv_ne : ouTimeVar θ σ₀ σ t ≠ 0 := (ouTimeVar_pos hθ hσ₀ ht).ne'
  field_simp [hv_ne]; ring

/-- Classical strong solution `IsTimeFPEStrongSolution` for `ouTimeDensityND` on `[0, T]`. -/
theorem isTimeFPEStrongSolution_ouTimeDensityND {n : ℕ} {θ σ₀ T : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (hT : 0 < T) (σ : ℝ) (μ₀ μ : Fin n → ℝ) :
    IsTimeFPEStrongSolution (fun _ y i ↦ -θ * (y i - μ i))
      (fun _ _ ↦ σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) T
      (ouTimeDensityND θ σ₀ σ μ₀ μ 0) (ouTimeDensityND θ σ₀ σ μ₀ μ) := by
  have hv_pos_cc : ∀ s ∈ Set.Icc 0 T, 0 < ouTimeVar θ σ₀ σ s :=
    fun s hs ↦ ouTimeVar_pos hθ hσ₀ hs.1
  have hv_cont : Continuous (ouTimeVar θ σ₀ σ) := by rw [ouTimeVar_def]; fun_prop
  have hm_cont : ∀ i : Fin n, Continuous (ouTimeMean θ (μ₀ i) (μ i)) := fun i ↦ by
    rw [ouTimeMean_def]; fun_prop
  have hcont_t : ∀ x : Fin n → ℝ,
      ContinuousOn (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) (Set.Icc 0 T) := fun x ↦ by
    refine continuousOn_finsetProd Finset.univ fun i _ ↦ ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.inv₀ ((continuous_const.mul hv_cont).sqrt).continuousOn fun s hs ↦
        (Real.sqrt_pos.mpr (by have := hv_pos_cc s hs; positivity)).ne'
    · exact ContinuousOn.rexp (ContinuousOn.div
        ((continuous_const.sub (hm_cont i)).pow 2).neg.continuousOn
        (continuous_const.mul hv_cont).continuousOn
        fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos_cc s hs).ne')
  refine ⟨hT, fun _ ht ↦ isProbabilityDensity_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht.1, fun _ ↦ rfl,
    hcont_t, fun _ ht x ↦ (hasDerivAt_ouTimeDensityND_time hθ hσ₀ μ₀ μ ht.1.le x).differentiableAt,
    fun t _ i ↦ (((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).sub
      contDiff_const)).mul (contDiff_ouTimeDensityND_space θ σ₀ σ μ₀ μ t)).differentiable
      two_ne_zero),
    fun t _ _ _ ↦ (contDiff_const.mul
      (contDiff_ouTimeDensityND_space θ σ₀ σ μ₀ μ t)).differentiable two_ne_zero,
    fun t _ _ j ↦ differentiable_coordPartial_of_contDiff_nd
      (contDiff_const.mul (contDiff_ouTimeDensityND_space θ σ₀ σ μ₀ μ t)) j,
    fun _ ht x ↦ timeFpeStrongOp_ouTimeDensityND_eq_zero hθ hσ₀ σ μ₀ μ ht.1.le x⟩

private lemma ouTime_uniform_dom {n : ℕ} {θ σ₀ : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    {σ : ℝ} (hσ : σ ≠ 0) (μ₀ μ : Fin n → ℝ) :
    ∃ (c_low A_top v_min v_max M_top : ℝ),
      0 < c_low ∧ 0 < A_top ∧ 0 < v_min ∧ 0 < v_max ∧ 0 ≤ M_top ∧
      (∀ i : Fin n, |μ i| ≤ M_top) ∧
      (∀ {t : ℝ}, 0 ≤ t → v_min ≤ ouTimeVar θ σ₀ σ t ∧ ouTimeVar θ σ₀ σ t ≤ v_max) ∧
      (∀ {t : ℝ} (i : Fin n), 0 ≤ t → |ouTimeMean θ (μ₀ i) (μ i) t| ≤ M_top) ∧
      (∀ {t : ℝ} (i : Fin n) (u : ℝ), 0 ≤ t →
        0 ≤ ouFactor θ σ₀ σ (μ₀ i) (μ i) t u ∧
        ouFactor θ σ₀ σ (μ₀ i) (μ i) t u ≤ A_top * Real.exp (-c_low * u ^ 2)) := by
  let v_min : ℝ := min (σ₀ ^ 2) (σ ^ 2 / (2 * θ))
  let v_max : ℝ := max (σ₀ ^ 2) (σ ^ 2 / (2 * θ))
  let M_top : ℝ := ∑ i : Fin n, (|μ₀ i| + |μ i|)
  have hv_min : 0 < v_min :=
    lt_min (sq_pos_of_pos hσ₀) (div_pos (sq_pos_of_ne_zero hσ) (by positivity))
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min min_le_max
  let c_low : ℝ := 1 / (4 * v_max)
  let A_top : ℝ := (Real.sqrt (2 * Real.pi * v_min))⁻¹ * Real.exp (M_top ^ 2 / (2 * v_min))
  have hsum_le : ∀ i : Fin n, |μ₀ i| + |μ i| ≤ M_top := fun i ↦
    Finset.single_le_sum (f := fun j : Fin n ↦ |μ₀ j| + |μ j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have hμ_bd : ∀ i : Fin n, |μ i| ≤ M_top := fun i ↦ by linarith [hsum_le i, abs_nonneg (μ₀ i)]
  have hm_bd : ∀ {t : ℝ} (i : Fin n), 0 ≤ t → |ouTimeMean θ (μ₀ i) (μ i) t| ≤ M_top :=
    fun {t} i ht ↦ by
      rw [ouTimeMean_apply]
      have he_nn : 0 ≤ Real.exp (-θ * t) := (Real.exp_pos _).le
      have he_le : Real.exp (-θ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : |μ₀ i * Real.exp (-θ * t) + μ i * (1 - Real.exp (-θ * t))| ≤
          |μ₀ i| * Real.exp (-θ * t) + |μ i| * (1 - Real.exp (-θ * t)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg he_nn, abs_of_nonneg (sub_nonneg.mpr he_le)]
      exact h1.trans (by nlinarith [hsum_le i, abs_nonneg (μ₀ i), abs_nonneg (μ i)])
  refine ⟨c_low, A_top, v_min, v_max, M_top, by positivity, by positivity, hv_min, hv_max,
    Finset.sum_nonneg (fun _ _ ↦ by positivity), hμ_bd, fun ht ↦ ouTimeVar_bounds hθ ht, hm_bd, ?_⟩
  intro t i u ht; refine ⟨by dsimp only [ouFactor]; positivity, ?_⟩
  obtain ⟨hv_lo, hv_hi⟩ := ouTimeVar_bounds hθ (σ₀ := σ₀) (σ := σ) ht
  have hv_pos : 0 < ouTimeVar θ σ₀ σ t := lt_of_lt_of_le hv_min hv_lo
  have hpref : (Real.sqrt (2 * Real.pi * ouTimeVar θ σ₀ σ t))⁻¹ ≤
      (Real.sqrt (2 * Real.pi * v_min))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
  have hm2 : (ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 ≤ M_top ^ 2 :=
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hm_bd i ht) 2)
  have hsq_half : (1 / 2 : ℝ) * u ^ 2 - M_top ^ 2 ≤ (u - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 := by
    linarith [sq_nonneg (u - 2 * ouTimeMean θ (μ₀ i) (μ i) t)]
  have hexp_arg : -((u - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t) ≤
      M_top ^ 2 / (2 * v_min) + (-c_low * u ^ 2) := by
    have h1 : -((u - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t) ≤
        M_top ^ 2 / (2 * ouTimeVar θ σ₀ σ t) -
          ((1 / 2 : ℝ) * u ^ 2) / (2 * ouTimeVar θ σ₀ σ t) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 := div_le_div_of_nonneg_left (sq_nonneg M_top) (by positivity : 0 < 2 * v_min)
      (by linarith : 2 * v_min ≤ 2 * ouTimeVar θ σ₀ σ t)
    have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 / 2 : ℝ) * u ^ 2)
      (by positivity : 0 < 2 * ouTimeVar θ σ₀ σ t)
      (by linarith : 2 * ouTimeVar θ σ₀ σ t ≤ 2 * v_max)
    have h4 : c_low * u ^ 2 = ((1 / 2 : ℝ) * u ^ 2) / (2 * v_max) := by dsimp only [c_low]; ring
    linarith
  have hexp : Real.exp (-((u - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2) / (2 * ouTimeVar θ σ₀ σ t)) ≤
      Real.exp (M_top ^ 2 / (2 * v_min)) * Real.exp (-c_low * u ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_arg
  simpa only [ouFactor, A_top, mul_assoc] using
    mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
private lemma ouTime_poly_integrable {n : ℕ} {c_low : ℝ} (hc : 0 < c_low) (C₀ C₂ : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦
      (C₀ + C₂ * ∑ i : Fin n, (x i) ^ 2) * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) volume := by
  have h0 : Integrable (fun x : Fin n → ℝ ↦ ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) volume :=
    integrable_nd_prod_of_1d fun _ ↦ integrable_exp_neg_mul_sq hc
  have hi : ∀ i : Fin n, Integrable
      (fun x : Fin n → ℝ ↦ (x i) ^ 2 * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) volume := by
    intro i
    let f : Fin n → ℝ → ℝ := fun k u ↦
      if k = i then u ^ 2 * Real.exp (-c_low * u ^ 2) else Real.exp (-c_low * u ^ 2)
    have hf : ∀ k : Fin n, Integrable (f k) volume := fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · simp only [f, ↓reduceIte]; exact integrable_sq_mul_exp_neg_mul_sq_nd hc
      · simp only [f, hk, ↓reduceIte]; exact integrable_exp_neg_mul_sq hc
    refine (integrable_nd_prod_of_1d hf).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (x k)) (Finset.mem_univ i)]
    have hrest : (∏ k ∈ Finset.univ.erase i, f k (x k)) =
        ∏ k ∈ Finset.univ.erase i, Real.exp (-c_low * (x k) ^ 2) :=
      Finset.prod_congr rfl fun k hk ↦ by simp only [f, Finset.ne_of_mem_erase hk, ↓reduceIte]
    rw [hrest]; simp only [f, ↓reduceIte, mul_assoc]
    rw [Finset.mul_prod_erase Finset.univ (fun k ↦ Real.exp (-c_low * (x k) ^ 2))
      (Finset.mem_univ i)]
  have hsum : Integrable (fun x : Fin n → ℝ ↦
      (∑ i : Fin n, (x i) ^ 2) * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) volume := by
    simp_rw [Finset.sum_mul]; exact integrable_finsetSum _ fun i _ ↦ hi i
  exact ((h0.const_mul C₀).add (hsum.const_mul C₂)).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)
private lemma ouTime_dom_of_bound {n : ℕ} {c_low : ℝ} (hc : 0 < c_low)
    (C₀ C₂ : ℝ) {g : (Fin n → ℝ) → ℝ} (hg_cont : Continuous g)
    (hle : ∀ x : Fin n → ℝ, ‖g x‖ ≤
      (C₀ + C₂ * ∑ i : Fin n, (x i) ^ 2) * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) :
    Integrable g volume :=
  (ouTime_poly_integrable hc C₀ C₂).mono' hg_cont.aestronglyMeasurable (ae_of_all _ hle)
private lemma ouTime_abs_prod_le {n : ℕ} {θ σ₀ σ : ℝ} {μ₀ μ : Fin n → ℝ} {t A_top c_low : ℝ}
    (hfac : ∀ (i : Fin n) (u : ℝ),
      0 ≤ ouFactor θ σ₀ σ (μ₀ i) (μ i) t u ∧
      ouFactor θ σ₀ σ (μ₀ i) (μ i) t u ≤ A_top * Real.exp (-c_low * u ^ 2))
    (x : Fin n → ℝ) :
    0 ≤ ouTimeDensityND θ σ₀ σ μ₀ μ t x ∧
      ouTimeDensityND θ σ₀ σ μ₀ μ t x ≤
        A_top ^ n * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2) := by
  refine ⟨Finset.prod_nonneg fun i _ ↦ (hfac i (x i)).1, ?_⟩
  change (∏ i : Fin n, ouFactor θ σ₀ σ (μ₀ i) (μ i) t (x i)) ≤ _
  refine (Finset.prod_le_prod₀ (fun i _ ↦ (hfac i (x i)).1)
    (fun i _ ↦ (hfac i (x i)).2)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private lemma ouTime_integrable_quad_mul {n : ℕ} {θ σ₀ σ : ℝ} {μ₀ μ : Fin n → ℝ}
    {t c_low A_top : ℝ} (hc : 0 < c_low) (hA : 0 ≤ A_top)
    (hρ_cont : Continuous (ouTimeDensityND θ σ₀ σ μ₀ μ t))
    (hfac : ∀ (i : Fin n) (u : ℝ),
      0 ≤ ouFactor θ σ₀ σ (μ₀ i) (μ i) t u ∧
      ouFactor θ σ₀ σ (μ₀ i) (μ i) t u ≤ A_top * Real.exp (-c_low * u ^ 2))
    {P Q : (Fin n → ℝ) → ℝ} (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    {C₀ C₂ M_Q : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hP_bd : ∀ x, |P x| ≤ C₀ + C₂ * ∑ k : Fin n, (x k) ^ 2) (hQ_bd : ∀ x, |Q x| ≤ M_Q) :
    Integrable (fun x ↦ (P x * ouTimeDensityND θ σ₀ σ μ₀ μ t x) * Q x) volume := by
  refine ouTime_dom_of_bound hc (A_top ^ n * C₀ * M_Q) (A_top ^ n * C₂ * M_Q)
    ((hP_cont.mul hρ_cont).mul hQ_cont) fun x ↦ ?_
  obtain ⟨hrho_nn, hrho_le⟩ := ouTime_abs_prod_le hfac x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrho_nn]
  have hC_nn : 0 ≤ C₀ + C₂ * ∑ k : Fin n, (x k) ^ 2 :=
    add_nonneg hC₀ (mul_nonneg hC₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hE_nn : 0 ≤ A_top ^ n * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2) :=
    mul_nonneg (pow_nonneg hA n) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have h1 := mul_le_mul (hP_bd x) hrho_le hrho_nn hC_nn
  exact (mul_le_mul h1 (hQ_bd x) (abs_nonneg _) (mul_nonneg hC_nn hE_nn)).trans_eq (by ring)
private lemma ouTime_logDeriv_bound {n : ℕ} {θ σ₀ σ : ℝ} (hθ : 0 < θ)
    {μ₀ μ : Fin n → ℝ} {v_min v_max M_top : ℝ}
    (hv_min : 0 < v_min) (hv_max : 0 < v_max) (hM : 0 ≤ M_top) (hμ_bd : ∀ i : Fin n, |μ i| ≤ M_top)
    (hv_bd : ∀ {t : ℝ}, 0 ≤ t → v_min ≤ ouTimeVar θ σ₀ σ t ∧ ouTimeVar θ σ₀ σ t ≤ v_max)
    (hm_bd : ∀ {t : ℝ} (i : Fin n), 0 ≤ t → |ouTimeMean θ (μ₀ i) (μ i) t| ≤ M_top) :
    ∃ L₀ L₂ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₂ ∧ ∀ {t : ℝ} (x : Fin n → ℝ), 0 ≤ t →
      |∑ i : Fin n, ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)| ≤
        L₀ + L₂ * ∑ i : Fin n, (x i) ^ 2 := by
  let V_dot : ℝ := 2 * θ * v_max + σ ^ 2; have hV_dot : 0 < V_dot := by positivity
  let K₀ : ℝ := V_dot * (1 / (2 * v_min) + 2 * M_top ^ 2 / (2 * v_min ^ 2)) +
    ((1 + M_top) / v_min) * (2 * θ * M_top)
  let K₂ : ℝ := V_dot * (2 / (2 * v_min ^ 2)) + (2 * θ * M_top) / v_min
  refine ⟨(n : ℝ) * K₀, K₂, by positivity, by positivity, fun {t} x ht ↦ ?_⟩
  obtain ⟨hv_lo, hv_hi⟩ := hv_bd ht; have hv_pos := lt_of_lt_of_le hv_min hv_lo
  have hlog_bd : ∀ i : Fin n,
      |ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)| ≤ K₀ + K₂ * (x i) ^ 2 := fun i ↦ by
    have hm_i := hm_bd i ht
    have hm2 : (ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 ≤ M_top ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hm_i 2)
    have hxi_sq : (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 ≤ 2 * (x i) ^ 2 + 2 * M_top ^ 2 := by
      nlinarith [sq_nonneg (x i + ouTimeMean θ (μ₀ i) (μ i) t)]
    have hxi_abs : |x i - ouTimeMean θ (μ₀ i) (μ i) t| ≤ 1 + (x i) ^ 2 + M_top := by
      have h2 : |x i| ≤ 1 + (x i) ^ 2 := by nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
      linarith [abs_sub (x i) (ouTimeMean θ (μ₀ i) (μ i) t)]
    have hv_dot_bd : |-2 * θ * ouTimeVar θ σ₀ σ t + σ ^ 2| ≤ V_dot := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hθ,
        abs_of_pos hv_pos, abs_of_nonneg (sq_nonneg σ)]; dsimp only [V_dot]; nlinarith
    have hm_dot_bd : |-θ * (ouTimeMean θ (μ₀ i) (μ i) t - μ i)| ≤ 2 * θ * M_top := by
      rw [abs_mul, abs_neg, abs_of_pos hθ]
      have hd : |ouTimeMean θ (μ₀ i) (μ i) t - μ i| ≤ 2 * M_top :=
        (abs_sub _ _).trans (by linarith [hμ_bd i])
      exact (mul_le_mul_of_nonneg_left hd hθ.le).trans_eq (by ring)
    dsimp only [ouFactorTimeLogDeriv]
    have h1 : |-(1 / (2 * ouTimeVar θ σ₀ σ t)) +
          (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 / (2 * (ouTimeVar θ σ₀ σ t) ^ 2)| ≤
        1 / (2 * v_min) + (2 * (x i) ^ 2 + 2 * M_top ^ 2) / (2 * v_min ^ 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * ouTimeVar θ σ₀ σ t)),
        abs_of_nonneg (by positivity)]
      exact add_le_add (one_div_le_one_div_of_le (by positivity) (by linarith))
        (div_le_div₀ (by positivity) hxi_sq (by positivity) (by nlinarith))
    have h2 : |((x i - ouTimeMean θ (μ₀ i) (μ i) t) / ouTimeVar θ σ₀ σ t) *
          (-θ * (ouTimeMean θ (μ₀ i) (μ i) t - μ i))| ≤
        ((1 + (x i) ^ 2 + M_top) / v_min) * (2 * θ * M_top) := by
      rw [abs_mul, abs_div, abs_of_pos hv_pos]; gcongr
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    exact (add_le_add (mul_le_mul hv_dot_bd h1 (abs_nonneg _) hV_dot.le) h2).trans_eq
      (by dsimp only [K₀, K₂]; ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hlog_bd i).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

private lemma continuousOn_ouFactorTimeLogDeriv {θ σ₀ T : ℝ} (hθ : 0 < θ) (hσ₀ : 0 < σ₀)
    (σ μ₀i μi xi : ℝ) :
    ContinuousOn (fun t ↦ ouFactorTimeLogDeriv θ σ₀ σ μ₀i μi t xi) (Set.Icc 0 T) := by
  have hv : Continuous (ouTimeVar θ σ₀ σ) := by rw [ouTimeVar_def]; fun_prop
  have hm : Continuous (ouTimeMean θ μ₀i μi) := by rw [ouTimeMean_def]; fun_prop
  dsimp only [ouFactorTimeLogDeriv]
  refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
  · exact ((continuous_const.mul hv).add continuous_const).continuousOn
  · refine ContinuousOn.add (ContinuousOn.neg ?_) ?_
    · exact ContinuousOn.div continuousOn_const (continuous_const.mul hv).continuousOn fun s hs ↦
        mul_ne_zero two_ne_zero (ouTimeVar_pos hθ hσ₀ hs.1).ne'
    · exact ContinuousOn.div ((continuous_const.sub hm).pow 2).continuousOn
        (continuous_const.mul (hv.pow 2)).continuousOn fun s hs ↦
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (ouTimeVar_pos hθ hσ₀ hs.1).ne')
  · exact ContinuousOn.div (continuous_const.sub hm).continuousOn hv.continuousOn
      fun s hs ↦ (ouTimeVar_pos hθ hσ₀ hs.1).ne'
  · exact (continuous_const.mul (hm.sub continuous_const)).continuousOn

private lemma ouTime_spatial_flux_integrable {n : ℕ} {θ σ₀ T : ℝ}
    (hθ : 0 < θ) (hσ₀ : 0 < σ₀) {σ : ℝ} (hσ : σ ≠ 0) (μ₀ μ : Fin n → ℝ)
    (η : TemporalPlaneWaveParam n) :
    let b : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun _ y i ↦ -θ * (y i - μ i)
    let a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun _ _ ↦ σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
    let ρ := ouTimeDensityND θ σ₀ σ μ₀ μ; let f := temporalSinPlaneWave η
    (∀ t ∈ Set.Ioo 0 T, ∀ i, Integrable (fun x ↦ (b t x i * ρ t x) * f t x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i,
      Integrable (fun x ↦ coordPartial i (fun y ↦ b t y i * ρ t y) x * f t x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i,
      Integrable (fun x ↦ (b t x i * ρ t x) * coordPartial i (f t) x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j,
      Integrable (fun x ↦ (a t x i j * ρ t x) * coordPartial i (f t) x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j,
      Integrable (fun x ↦ coordPartial j (fun y ↦ a t y i j * ρ t y) x * f t x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
      (fun x ↦ coordPartial i (coordPartial j (fun y ↦ a t y i j * ρ t y)) x * f t x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
      (fun x ↦ coordPartial j (fun y ↦ a t y i j * ρ t y) x * coordPartial i (f t) x) volume) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
      (fun x ↦ (a t x i j * ρ t x) * coordPartial j (coordPartial i (f t)) x) volume) := by
  intro b a ρ f
  obtain ⟨c_low, A_top, v_min, _, M_top, hc, hA, hv_min, _, hM, hμ_bd, hv_bd, hm_bd, hfac⟩ :=
    ouTime_uniform_dom hθ hσ₀ hσ μ₀ μ
  have hρ_cx (t) : Continuous (ρ t) := by dsimp only [ρ]; rw [ouTimeDensityND_def]; fun_prop
  have hf_cx (t) : Continuous (f t) := by dsimp only [f]; rw [temporalSinPlaneWave_def]; fun_prop
  have hf_bd (t) (x : Fin n → ℝ) : |f t x| ≤ 1 := by
    dsimp only [f]; rw [temporalSinPlaneWave_apply]; exact Real.abs_sin_le_one _
  have hdxf_cx (t) (i : Fin n) : Continuous (coordPartial i (f t)) := by
    dsimp only [f]; rw [funext (coordPartial_temporalSinPlaneWave η i t)]; fun_prop
  have hdxf_bd (t) (i : Fin n) (x : Fin n → ℝ) : |coordPartial i (f t) x| ≤ |η.weight i| := by
    dsimp only [f]; rw [coordPartial_temporalSinPlaneWave, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hdxxf_cx (t) (i j : Fin n) : Continuous (coordPartial j (coordPartial i (f t))) := by
    dsimp only [f]; rw [funext (coordPartial_coordPartial_temporalSinPlaneWave η j i t)]; fun_prop
  have hdxxf_bd (t) (i j : Fin n) (x : Fin n → ℝ) :
      |coordPartial j (coordPartial i (f t)) x| ≤ |η.weight j| * |η.weight i| := by
    dsimp only [f]; rw [coordPartial_coordPartial_temporalSinPlaneWave, abs_mul, abs_neg, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  have hsq_sum (i : Fin n) (x : Fin n → ℝ) : (x i) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin n ↦ (x k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have habs_sq (i : Fin n) (x : Fin n → ℝ) : |x i| ≤ 1 + ∑ k : Fin n, (x k) ^ 2 := by
    have h1 : |x i| ≤ 1 + (x i) ^ 2 := by nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
    linarith [hsq_sum i x]
  have hmat_le (i j : Fin n) : |a 0 0 i j| ≤ σ ^ 2 := by
    by_cases hij : i = j
    · subst hij; simp [a, abs_of_nonneg (sq_nonneg σ)]
    · simp [a, hij, sq_nonneg σ]
  have hb_cx (i : Fin n) : Continuous (fun x : Fin n → ℝ ↦ -θ * (x i - μ i)) := by fun_prop
  have hb_quad (i : Fin n) (x : Fin n → ℝ) :
      |-θ * (x i - μ i)| ≤ (θ + θ * M_top) + θ * ∑ k : Fin n, (x k) ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos hθ]
    have hs : |x i - μ i| ≤ 1 + M_top + ∑ k : Fin n, (x k) ^ 2 :=
      (abs_sub _ _).trans (by linarith [hμ_bd i, habs_sq i x])
    exact (mul_le_mul_of_nonneg_left hs hθ.le).trans_eq (by ring)
  have hda_cx (t : ℝ) (i j : Fin n) : Continuous (fun x : Fin n → ℝ ↦
      a 0 0 i j * (-((x j - ouTimeMean θ (μ₀ j) (μ j) t) / ouTimeVar θ σ₀ σ t))) := by fun_prop
  have hda_quad {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) (x : Fin n → ℝ) :
      |a 0 0 i j * (-((x j - ouTimeMean θ (μ₀ j) (μ j) t) / ouTimeVar θ σ₀ σ t))| ≤
        (σ ^ 2 * ((1 + M_top) / v_min)) + (σ ^ 2 * (1 / v_min)) * ∑ k : Fin n, (x k) ^ 2 := by
    have hv_lo := (hv_bd ht).1; have hv_pos := lt_of_lt_of_le hv_min hv_lo
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hv_pos]
    have hnum : |x j - ouTimeMean θ (μ₀ j) (μ j) t| ≤ (1 + M_top) + ∑ k : Fin n, (x k) ^ 2 :=
      (abs_sub _ _).trans (by linarith [hm_bd j ht, habs_sq j x])
    have hdiv := div_le_div₀ (by positivity) hnum hv_min hv_lo
    exact (mul_le_mul (hmat_le i j) hdiv (by positivity) (sq_nonneg σ)).trans_eq (by ring)
  have hda_eq {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) (x : Fin n → ℝ) :
      coordPartial j (fun y ↦ a t y i j * ρ t y) x =
        (a 0 0 i j * (-((x j - ouTimeMean θ (μ₀ j) (μ j) t) / ouTimeVar θ σ₀ σ t))) * ρ t x := by
    dsimp only [a, ρ]
    rw [coordPartial_const_mul_nd, coordPartial_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht j x]; ring
  refine ⟨fun t ht i ↦ ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun j u ↦ hfac j u ht.1.le)
      (hb_cx i) (hf_cx t) (by positivity) hθ.le (hb_quad i) (hf_bd t), ?_,
    fun t ht i ↦ ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun j u ↦ hfac j u ht.1.le)
      (hb_cx i) (hdxf_cx t i) (by positivity) hθ.le (hb_quad i) (hdxf_bd t i),
    fun t ht i j ↦ ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun l u ↦ hfac l u ht.1.le)
      continuous_const (hdxf_cx t i) (sq_nonneg σ) le_rfl
      (fun _ ↦ by simpa using hmat_le i j) (hdxf_bd t i),
    fun t ht i j ↦ by
      simp_rw [hda_eq ht.1.le i j]
      exact ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun l u ↦ hfac l u ht.1.le)
        (hda_cx t i j) (hf_cx t) (by positivity) (by positivity) (hda_quad ht.1.le i j) (hf_bd t),
    ?_, fun t ht i j ↦ by
      simp_rw [hda_eq ht.1.le i j]
      exact ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun l u ↦ hfac l u ht.1.le)
        (hda_cx t i j) (hdxf_cx t i) (by positivity) (by positivity) (hda_quad ht.1.le i j)
        (hdxf_bd t i),
    fun t ht i j ↦ ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun l u ↦ hfac l u ht.1.le)
      continuous_const (hdxxf_cx t i j) (sq_nonneg σ) le_rfl
      (fun _ ↦ by simpa using hmat_le i j) (hdxxf_bd t i j)⟩
  · intro t ht i
    dsimp only [b, ρ]; simp_rw [coordPartial_drift_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht.1.le i]
    have hP : Continuous (fun x : Fin n → ℝ ↦ -θ + θ * (x i - μ i) *
        ((x i - ouTimeMean θ (μ₀ i) (μ i) t) / ouTimeVar θ σ₀ σ t)) := by fun_prop
    refine ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun j u ↦ hfac j u ht.1.le)
      hP (hf_cx t) (C₀ := θ + (2 * θ * M_top ^ 2) / v_min) (C₂ := (2 * θ) / v_min)
      (by positivity) (by positivity) (fun x ↦ ?_) (hf_bd t)
    have hv_lo := (hv_bd ht.1.le).1; have hv_pos := lt_of_lt_of_le hv_min hv_lo
    have hprod_le : |x i - μ i| * |x i - ouTimeMean θ (μ₀ i) (μ i) t| ≤
        2 * (x i) ^ 2 + 2 * M_top ^ 2 := by
      have h1 : |x i - μ i| ≤ |x i| + M_top := (abs_sub _ _).trans (by linarith [hμ_bd i])
      have h2 : |x i - ouTimeMean θ (μ₀ i) (μ i) t| ≤ |x i| + M_top :=
        (abs_sub _ _).trans (by linarith [hm_bd i ht.1.le])
      have hmul : |x i - μ i| * |x i - ouTimeMean θ (μ₀ i) (μ i) t| ≤ (|x i| + M_top) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      nlinarith [sq_abs (x i), sq_nonneg (|x i| - M_top)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos hθ, abs_mul, abs_mul, abs_of_pos hθ, abs_div, abs_of_pos hv_pos,
      ← mul_div_assoc, mul_assoc]
    have hdiv := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hprod_le hθ.le) hv_min hv_lo
    have hxi_le := mul_le_mul_of_nonneg_left (hsq_sum i x) (by positivity : 0 ≤ (2 * θ) / v_min)
    have hsplit : (θ * (2 * (x i) ^ 2 + 2 * M_top ^ 2)) / v_min =
        (2 * θ * M_top ^ 2) / v_min + ((2 * θ) / v_min) * (x i) ^ 2 := by ring
    linarith
  · intro t ht i j
    by_cases hij : i = j
    · subst hij
      have hrew : (fun x ↦ coordPartial i (coordPartial i (fun y ↦ a t y i i * ρ t y)) x * f t x) =
          fun x ↦ ((σ ^ 2 * (-(1 / ouTimeVar θ σ₀ σ t) +
              (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 / (ouTimeVar θ σ₀ σ t) ^ 2)) *
            ρ t x) * f t x := funext fun x ↦ by
        dsimp only [a, ρ]; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          coordPartial2_diag_ouTimeDensityND hθ hσ₀ σ μ₀ μ ht.1.le (σ ^ 2) i x]
      rw [hrew]
      have hP : Continuous (fun x : Fin n → ℝ ↦ σ ^ 2 * (-(1 / ouTimeVar θ σ₀ σ t) +
          (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 / (ouTimeVar θ σ₀ σ t) ^ 2)) := by fun_prop
      refine ouTime_integrable_quad_mul hc hA.le (hρ_cx t) (fun l u ↦ hfac l u ht.1.le)
        hP (hf_cx t) (C₀ := σ ^ 2 * (1 / v_min + 2 * M_top ^ 2 / v_min ^ 2))
        (C₂ := σ ^ 2 * (2 / v_min ^ 2)) (by positivity) (by positivity) (fun x ↦ ?_) (hf_bd t)
      have hv_lo := (hv_bd ht.1.le).1; have hv_pos := lt_of_lt_of_le hv_min hv_lo
      have hm2 : (ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 ≤ M_top ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hm_bd i ht.1.le) 2)
      have hxi_sq : (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 ≤
          2 * M_top ^ 2 + 2 * ∑ k : Fin n, (x k) ^ 2 := by
        have h1 : (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 ≤ 2 * (x i) ^ 2 + 2 * M_top ^ 2 := by
          nlinarith [sq_nonneg (x i + ouTimeMean θ (μ₀ i) (μ i) t)]
        linarith [hsq_sum i x]
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      have hsum_in : |-(1 / ouTimeVar θ σ₀ σ t) +
            (x i - ouTimeMean θ (μ₀ i) (μ i) t) ^ 2 / (ouTimeVar θ σ₀ σ t) ^ 2| ≤
          1 / v_min + (2 * M_top ^ 2 + 2 * ∑ k : Fin n, (x k) ^ 2) / v_min ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_pos (one_div_pos.mpr hv_pos), abs_of_nonneg (by positivity)]
        exact add_le_add (one_div_le_one_div_of_le hv_min hv_lo)
          (div_le_div₀ (by positivity) hxi_sq (sq_pos_of_pos hv_min) (by nlinarith))
      exact (mul_le_mul_of_nonneg_left hsum_in (sq_nonneg σ)).trans_eq (by ring)
    · have hzero : (fun x ↦ coordPartial i (coordPartial j (fun y ↦ a t y i j * ρ t y)) x * f t x) =
          fun _ ↦ 0 := funext fun x ↦ by
        dsimp only [a, ρ]; rw [coordPartial2_offdiag_smul_one (σ ^ 2) _ hij x, zero_mul]
      rw [hzero]; exact integrable_zero _ _ _

/-- Space-time weak-duality instantiation: `ouTimeDensityND` induces `IsTimeFPEWeakMeasureSolution`
against `temporalSinPlaneWaveFamily n` on `[0, T]`. -/
theorem isTimeFPEWeakMeasureSolution_ouTimeDensityND {n : ℕ} {θ σ₀ T : ℝ}
    (hθ : 0 < θ) (hσ₀ : 0 < σ₀) (hT : 0 < T) {σ : ℝ} (hσ : σ ≠ 0) (μ₀ μ : Fin n → ℝ) :
    IsTimeFPEWeakMeasureSolution (fun _ y i ↦ -θ * (y i - μ i))
      (fun _ _ ↦ σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) T
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ouTimeDensityND θ σ₀ σ μ₀ μ 0 x)))
      (temporalSinPlaneWaveFamily n)
      (fun t ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ouTimeDensityND θ σ₀ σ μ₀ μ t x))) := by
  have hsol := isTimeFPEStrongSolution_ouTimeDensityND hθ hσ₀ hT σ μ₀ μ
  obtain ⟨c_low, A_top, v_min, v_max, M_top, hc, hA, hv_min, hv_max, hM,
    hμ_bd, hv_bd, hm_bd, hfac⟩ := ouTime_uniform_dom hθ hσ₀ hσ μ₀ μ
  obtain ⟨L₀, L₂, hL₀, hL₂, hL_bd⟩ := ouTime_logDeriv_bound hθ hv_min hv_max hM hμ_bd hv_bd hm_bd
  have hρ_cont_x (t : ℝ) : Continuous (ouTimeDensityND θ σ₀ σ μ₀ μ t) := by
    rw [ouTimeDensityND_def]; fun_prop
  refine timeSpaceWeakDuality_of_strong _ _ (fun t _ ↦ (hρ_cont_x t).measurable) hsol ?_
  intro f hf; obtain ⟨η, rfl⟩ := hf
  have hf_cont_x (t : ℝ) : Continuous (temporalSinPlaneWave η t) := by
    rw [temporalSinPlaneWave_def]; fun_prop
  have hf_bd (t : ℝ) (x : Fin n → ℝ) : |temporalSinPlaneWave η t x| ≤ 1 := by
    rw [temporalSinPlaneWave_apply]; exact Real.abs_sin_le_one _
  have hdtf_cont_x (t : ℝ) : Continuous (fun x ↦ deriv (fun s ↦ temporalSinPlaneWave η s x) t) := by
    simp_rw [deriv_temporalSinPlaneWave_time]; fun_prop
  have hdtf_bd (t : ℝ) (x : Fin n → ℝ) :
      |deriv (fun s ↦ temporalSinPlaneWave η s x) t| ≤ |η.freq| := by
    rw [deriv_temporalSinPlaneWave_time, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hcont2_f : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (temporalSinPlaneWave η t) := fun t _ ↦ by
    rw [temporalSinPlaneWave_eq_sinPlaneWave]
    exact contDiff_planeWave (Real.contDiff_sin (n := 2)) η.weight (η.freq * t + η.bias)
  have hcont_t_f (x : Fin n → ℝ) :
      ContinuousOn (fun s ↦ temporalSinPlaneWave η s x) (Set.Icc 0 T) := by
    change ContinuousOn (fun s ↦ Real.sin (dotProduct η.weight x + η.freq * s + η.bias)) _; fun_prop
  have htdiff_f : ∀ t ∈ Set.Ioo 0 T, ∀ x : Fin n → ℝ,
      DifferentiableAt ℝ (fun s ↦ temporalSinPlaneWave η s x) t := fun t _ x ↦ by
    change DifferentiableAt ℝ (fun s ↦ Real.sin (dotProduct η.weight x + η.freq * s + η.bias)) t
    fun_prop
  let B₀ : (Fin n → ℝ) → ℝ := fun x ↦ A_top ^ n * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)
  have hB₀_int : Integrable B₀ volume :=
    (integrable_nd_prod_of_1d fun _ ↦ integrable_exp_neg_mul_sq hc).const_mul _
  have hB₀_bd : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin n → ℝ,
      ‖ouTimeDensityND θ σ₀ σ μ₀ μ t x * temporalSinPlaneWave η t x‖ ≤ B₀ x := fun t ht x ↦ by
    obtain ⟨hrho_nn, hrho_le⟩ := ouTime_abs_prod_le (fun i u ↦ hfac i u ht.1) x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrho_nn]
    exact (mul_le_mul hrho_le (hf_bd t x) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  let B₁ : (Fin n → ℝ) → ℝ := fun x ↦
    ((A_top ^ n * L₀ + A_top ^ n * |η.freq|) + (A_top ^ n * L₂) * ∑ i : Fin n, (x i) ^ 2) *
      ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)
  have hB₁_int : Integrable B₁ volume :=
    ouTime_poly_integrable hc (A_top ^ n * L₀ + A_top ^ n * |η.freq|) (A_top ^ n * L₂)
  have hB₁_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x : Fin n → ℝ,
      ‖deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t * temporalSinPlaneWave η t x +
        ouTimeDensityND θ σ₀ σ μ₀ μ t x *
          deriv (fun s ↦ temporalSinPlaneWave η s x) t‖ ≤ B₁ x := fun {t} ht x ↦ by
    obtain ⟨hrho_nn, hrho_le⟩ := ouTime_abs_prod_le (fun i u ↦ hfac i u ht) x
    have hE_nn : 0 ≤ A_top ^ n * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2) :=
      mul_nonneg (pow_nonneg hA.le n) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hL_nn : 0 ≤ L₀ + L₂ * ∑ i : Fin n, (x i) ^ 2 :=
      add_nonneg hL₀ (mul_nonneg hL₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h1 : ‖deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t * temporalSinPlaneWave η t x‖ ≤
        (L₀ + L₂ * ∑ i : Fin n, (x i) ^ 2) *
          (A_top ^ n * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) := by
      rw [deriv_ouTimeDensityND_time_eq_sum hθ hσ₀ μ₀ μ ht x, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hrho_nn]
      exact (mul_le_mul (mul_le_mul (hL_bd x ht) hrho_le hrho_nn hL_nn) (hf_bd t x)
        (abs_nonneg _) (mul_nonneg hL_nn hE_nn)).trans_eq (mul_one _)
    have h2 : ‖ouTimeDensityND θ σ₀ σ μ₀ μ t x * deriv (fun s ↦ temporalSinPlaneWave η s x) t‖ ≤
        (A_top ^ n * ∏ k : Fin n, Real.exp (-c_low * (x k) ^ 2)) * |η.freq| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrho_nn]
      exact mul_le_mul hrho_le (hdtf_bd t x) (abs_nonneg _) hE_nn
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [B₁]; ring))
  have hcont_log_x (t : ℝ) : Continuous (fun x : Fin n → ℝ ↦
      ∑ i : Fin n, ouFactorTimeLogDeriv θ σ₀ σ (μ₀ i) (μ i) t (x i)) :=
    continuous_finsetSum Finset.univ fun _ _ ↦ by dsimp only [ouFactorTimeLogDeriv]; fun_prop
  have hint_ivl : IntervalIntegrable (fun t ↦ ∫ x : Fin n → ℝ,
      deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t * temporalSinPlaneWave η t x +
        ouTimeDensityND θ σ₀ σ μ₀ μ t x *
          deriv (fun s ↦ temporalSinPlaneWave η s x) t) volume 0 T := by
    have hdom_ivl : ∀ t ∈ Set.Icc 0 T, Integrable (fun x : Fin n → ℝ ↦
        deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t * temporalSinPlaneWave η t x +
          ouTimeDensityND θ σ₀ σ μ₀ μ t x *
            deriv (fun s ↦ temporalSinPlaneWave η s x) t) volume := fun t ht ↦ by
      have hcont_x : Continuous (fun x : Fin n → ℝ ↦
          deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t * temporalSinPlaneWave η t x +
            ouTimeDensityND θ σ₀ σ μ₀ μ t x *
              deriv (fun s ↦ temporalSinPlaneWave η s x) t) := by
        simp_rw [deriv_ouTimeDensityND_time_eq_sum hθ hσ₀ μ₀ μ ht.1]
        exact (((hcont_log_x t).mul (hρ_cont_x t)).mul (hf_cont_x t)).add
          ((hρ_cont_x t).mul (hdtf_cont_x t))
      exact hB₁_int.mono' hcont_x.aestronglyMeasurable (ae_of_all _ (hB₁_bd ht.1))
    have hcont_ivl : ContinuousOn (fun t ↦ ∫ x : Fin n → ℝ,
        deriv (fun s ↦ ouTimeDensityND θ σ₀ σ μ₀ μ s x) t * temporalSinPlaneWave η t x +
          ouTimeDensityND θ σ₀ σ μ₀ μ t x *
            deriv (fun s ↦ temporalSinPlaneWave η s x) t) (Set.Icc 0 T) := by
      refine continuousOn_of_dominated (fun t ht ↦ (hdom_ivl t ht).aestronglyMeasurable)
        (fun t ht ↦ ae_of_all _ (hB₁_bd ht.1)) hB₁_int (ae_of_all _ fun x ↦ ?_)
      have hdt_cont := ContinuousOn.congr
        ((continuousOn_finsetSum Finset.univ fun i _ ↦
          continuousOn_ouFactorTimeLogDeriv hθ hσ₀ σ (μ₀ i) (μ i) (x i)).mul (hsol.2.2.2.1 x))
        fun t ht ↦ deriv_ouTimeDensityND_time_eq_sum hθ hσ₀ μ₀ μ ht.1 x
      have hdtf_ct : ContinuousOn (fun t ↦ deriv (fun s ↦ temporalSinPlaneWave η s x) t)
          (Set.Icc 0 T) := by simp_rw [deriv_temporalSinPlaneWave_time]; fun_prop
      exact (hdt_cont.mul (hcont_t_f x)).add ((hsol.2.2.2.1 x).mul hdtf_ct)
    exact (hcont_ivl.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  refine ⟨fun t _ ↦ (hf_cont_x t).measurable, hcont2_f, hcont_t_f, htdiff_f, ⟨B₀, hB₀_int, hB₀_bd⟩,
    fun t₀ ht₀ ↦ ⟨min t₀ (T - t₀), lt_min ht₀.1 (sub_pos.mpr ht₀.2), B₁, hB₁_int,
      fun t htb ↦ ?_, fun t htb x ↦ ?_⟩,
    ?_, ?_, hint_ivl, ouTime_spatial_flux_integrable hθ hσ₀ hσ μ₀ μ η⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at htb
    exact ⟨by linarith [min_le_left t₀ (T - t₀)], by linarith [min_le_right t₀ (T - t₀)]⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at htb
    exact hB₁_bd (by linarith [min_le_left t₀ (T - t₀)]) x
  · intro t ht
    exact (ouTime_integrable_quad_mul hc hA.le (hρ_cont_x t) (fun i u ↦ hfac i u ht.1.le)
      (continuous_const (y := (1 : ℝ))) (hdtf_cont_x t) zero_le_one le_rfl
      (fun _ ↦ by simp) (hdtf_bd t)).congr (ae_of_all _ fun _ ↦ by simp)
  · intro t ht; simp_rw [deriv_ouTimeDensityND_time_eq_sum hθ hσ₀ μ₀ μ ht.1.le]
    exact ouTime_integrable_quad_mul hc hA.le (hρ_cont_x t) (fun i u ↦ hfac i u ht.1.le)
      (hcont_log_x t) (hf_cont_x t) hL₀ hL₂ (fun x ↦ hL_bd x ht.1.le) (hf_bd t)

/-- Global `ℝ≥0∞` minimax optimality for `ouTimeDensityND` against `temporalSinPlaneWaveFamily`. -/
theorem worstCaseTimePopulationWeakLoss_ouTimeDensityND_eq_zero {n : ℕ} {θ σ₀ T : ℝ}
    (hθ : 0 < θ) (hσ₀ : 0 < σ₀) (hT : 0 < T) {σ : ℝ} (hσ : σ ≠ 0) (μ₀ μ : Fin n → ℝ) (K : ℕ) :
    worstCaseTimePopulationWeakLoss (fun _ y i ↦ -θ * (y i - μ i))
      (fun _ _ ↦ σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) K T
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ouTimeDensityND θ σ₀ σ μ₀ μ 0 x)))
      (fun t ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ouTimeDensityND θ σ₀ σ μ₀ μ t x))) =
      0 := by
  rw [worstCaseTimePopulationWeakLoss_apply, ENNReal.iSup_eq_zero]; intro η
  rw [timePopulationWeakLoss_eq_zero_of_weakSolution
    (isTimeFPEWeakMeasureSolution_ouTimeDensityND hθ hσ₀ hT hσ μ₀ μ) η, ENNReal.ofReal_zero]

/-- Linear-initial 1D pushforward parametrization `F_θ(t, r) = (μ₀ + σ₀ · z(r)) + t · G(t, r)`. -/
noncomputable def linearInitTimePushforward {d : ℕ} (μ₀ σ₀ : ℝ)
    (z : (Fin d → ℝ) → ℝ) (G : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (r : Fin d → ℝ) : ℝ :=
  (μ₀ + σ₀ * z r) + t * G t r

lemma linearInitTimePushforward_def {d : ℕ} (μ₀ σ₀ : ℝ)
    (z : (Fin d → ℝ) → ℝ) (G : ℝ → (Fin d → ℝ) → ℝ) :
    linearInitTimePushforward μ₀ σ₀ z G = fun t r ↦ (μ₀ + σ₀ * z r) + t * G t r := rfl

@[simp, grind =] lemma linearInitTimePushforward_apply {d : ℕ} (μ₀ σ₀ : ℝ)
    (z : (Fin d → ℝ) → ℝ) (G : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (r : Fin d → ℝ) :
    linearInitTimePushforward μ₀ σ₀ z G t r = (μ₀ + σ₀ * z r) + t * G t r := rfl

/-- At `t = 0`, `linearInitTimePushforward μ₀ σ₀ z G 0 r = μ₀ + σ₀ * z r`. -/
theorem linearInitTimePushforward_zero {d : ℕ} (μ₀ σ₀ : ℝ)
    (z : (Fin d → ℝ) → ℝ) (G : ℝ → (Fin d → ℝ) → ℝ) (r : Fin d → ℝ) :
    linearInitTimePushforward μ₀ σ₀ z G 0 r = μ₀ + σ₀ * z r := by
  simp [linearInitTimePushforward_apply]

/-- Evaluating `linearInitTimePushforward μ₀ σ₀ z G` at `t = 0` maps `𝒩(0, 1)` to `𝒩(μ₀, σ₀²)`. -/
theorem map_linearInitTimePushforward_zero {d : ℕ} (μ₀ σ₀ : ℝ)
    (μ_base : Measure (Fin d → ℝ)) {z : (Fin d → ℝ) → ℝ} (hz_meas : Measurable z)
    (hz_law : μ_base.map z = gaussianReal 0 1) (G : ℝ → (Fin d → ℝ) → ℝ) :
    μ_base.map (linearInitTimePushforward μ₀ σ₀ z G 0) =
      gaussianReal μ₀ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ := by
  have hfun : linearInitTimePushforward μ₀ σ₀ z G 0 = (fun u : ℝ ↦ μ₀ + σ₀ * u) ∘ z :=
    funext fun r ↦ linearInitTimePushforward_zero μ₀ σ₀ z G r
  rw [hfun, ← Measure.map_map (by fun_prop) hz_meas, hz_law,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]; congr 1

private lemma integral_cos_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ u : ℝ, gaussianPDFReal 0 v u * Real.cos u = Real.exp (-(v : ℝ) / 2) := by
  have hcf := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := v) 1)
  rw [charFun_apply_real] at hcf; push_cast at hcf
  have hint : Integrable (fun u : ℝ ↦ Complex.exp (1 * (u : ℂ) * Complex.I)) (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
      rw [one_mul, Complex.norm_exp_ofReal_mul_I])
  have hre_lhs : (∫ u : ℝ, Complex.exp (1 * (u : ℂ) * Complex.I) ∂(gaussianReal 0 v)).re =
      ∫ u : ℝ, Real.cos u ∂(gaussianReal 0 v) := by
    have hcomm := Complex.reCLM.integral_comp_comm hint
    dsimp only [Complex.reCLM_apply] at hcomm; rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [Function.comp_apply]; rw [one_mul, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hre_rhs : (Complex.exp (1 * (0 : ℂ) * Complex.I - (v : ℂ) * 1 ^ 2 / 2)).re =
      Real.exp (-(v : ℝ) / 2) := by
    have harg : (1 : ℂ) * (0 : ℂ) * Complex.I - (v : ℂ) * 1 ^ 2 / 2 = ↑(-(v : ℝ) / 2) := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_re]
  rw [hre_lhs, hre_rhs, integral_gaussianReal_eq_integral_smul hv] at hcf
  simpa only [smul_eq_mul] using hcf

/-- Strictly elliptic smooth classical 1D OU counterexample refuting `+ ℒ f` in the weak form. -/
theorem timeWeakForm_sign_elliptic_counterexample :
    let b : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ y _ ↦ -(y 0)
    let a : ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ _ ↦ (1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let μ₀ : Measure (Fin 1 → ℝ) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouTimeDensityND 1 (1 / 2) 1 0 0 0 x))
    let μ : ℝ → Measure (Fin 1 → ℝ) :=
      fun t ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ouTimeDensityND 1 (1 / 2) 1 0 0 t x))
    let η : TemporalPlaneWaveParam 1 := ⟨fun _ ↦ 1, 0, Real.pi / 2⟩
    let f : ℝ → (Fin 1 → ℝ) → ℝ := temporalSinPlaneWave η
    IsTimeFPEStrongSolution b a 1 (ouTimeDensityND 1 (1 / 2) 1 0 0 0)
      (ouTimeDensityND 1 (1 / 2) 1 0 0) ∧
    (∫ x, f 1 x ∂(μ 1)) - (∫ x, f 0 x ∂μ₀) -
      ∫ t in (0 : ℝ)..1,
        (∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t)) = 0 ∧
    (∫ x, f 1 x ∂(μ 1)) - (∫ x, f 0 x ∂μ₀) -
      ∫ t in (0 : ℝ)..1,
        (∫ x, (deriv (fun s ↦ f s x) t + timeFpeWeakOp b a f t x) ∂(μ t)) ≠ 0 := by
  intro b a μ₀ μ η f
  have hb_eq : b = fun _ y i ↦ -(1 : ℝ) * (y i - (0 : Fin 1 → ℝ) i) :=
    funext fun _ ↦ funext fun y ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simp [b]
  have hstrong : IsTimeFPEStrongSolution b a 1
      (ouTimeDensityND 1 (1 / 2) 1 0 0 0) (ouTimeDensityND 1 (1 / 2) 1 0 0) := by
    rw [hb_eq]; exact isTimeFPEStrongSolution_ouTimeDensityND zero_lt_one (by norm_num)
      zero_lt_one 1 0 0
  have hweak : IsTimeFPEWeakMeasureSolution b a 1 μ₀ (temporalSinPlaneWaveFamily 1) μ := by
    rw [hb_eq]; exact isTimeFPEWeakMeasureSolution_ouTimeDensityND zero_lt_one (by norm_num)
      zero_lt_one one_ne_zero 0 0
  refine ⟨hstrong, (hweak.2.2.2 f (temporalSinPlaneWave_mem_family η)).2.2.2.2, ?_⟩
  have hres := (hweak.2.2.2 f (temporalSinPlaneWave_mem_family η)).2.2.2.2
  have hdt0 (t : ℝ) (x : Fin 1 → ℝ) : deriv (fun s ↦ f s x) t = 0 := by
    dsimp only [f]; rw [deriv_temporalSinPlaneWave_time]; simp [η]
  have hplus_eq_neg (t : ℝ) :
      (∫ x, (deriv (fun s ↦ f s x) t + timeFpeWeakOp b a f t x) ∂(μ t)) =
        -(∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t)) := by
    have hcongr : (fun x ↦ deriv (fun s ↦ f s x) t + timeFpeWeakOp b a f t x) =
        fun x ↦ -(deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) := funext fun x ↦ by
      rw [hdt0 t x]; ring
    rw [hcongr, MeasureTheory.integral_neg]
  have hivl_eq : (∫ t in (0 : ℝ)..1,
        (∫ x, (deriv (fun s ↦ f s x) t + timeFpeWeakOp b a f t x) ∂(μ t))) =
      -(∫ t in (0 : ℝ)..1,
        (∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t))) := by
    simp_rw [hplus_eq_neg]; exact intervalIntegral.integral_neg
  rw [hivl_eq]
  have hexpect {t : ℝ} (ht : 0 ≤ t) :
      ∫ x, f t x ∂(μ t) = Real.exp (-ouTimeVar 1 (1 / 2) 1 t / 2) := by
    have hv_pos : 0 < ouTimeVar 1 (1 / 2) 1 t := ouTimeVar_pos zero_lt_one (by norm_num) ht
    let vnn : ℝ≥0 := ⟨ouTimeVar 1 (1 / 2) 1 t, hv_pos.le⟩
    have hv_ne : vnn ≠ 0 := fun h ↦ hv_pos.ne' (congrArg Subtype.val h)
    have hpdf := isProbabilityDensity_ouTimeDensityND zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      1 (0 : Fin 1 → ℝ) 0 ht
    have hmeas : Measurable (ouTimeDensityND 1 (1 / 2) 1 (0 : Fin 1 → ℝ) 0 t) := by
      rw [ouTimeDensityND_def]; fun_prop
    dsimp only [μ]; rw [integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal hmeas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let em : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving em volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have hrew : (fun x : Fin 1 → ℝ ↦
          (ENNReal.ofReal (ouTimeDensityND 1 (1 / 2) 1 0 0 t x)).toReal • f t x) =
        fun x ↦ gaussianPDFReal 0 vnn (em x) * Real.cos (em x) := funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (hpdf.1 x), smul_eq_mul]
      dsimp only [ouTimeDensityND_apply, f, temporalSinPlaneWave_apply, η, em, gaussianPDFReal, vnn]
      simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, Finset.univ_unique,
        Finset.prod_singleton, Pi.zero_apply, ouTimeMean_apply, zero_mul, add_zero, dotProduct,
        Finset.sum_singleton, one_mul, Real.sin_add_pi_div_two, sub_zero]; rfl
    rw [hrew, hmp.integral_comp' (fun u : ℝ ↦ gaussianPDFReal 0 vnn u * Real.cos u),
      integral_cos_gaussianPDFReal hv_ne]; rfl
  have hv_ne : ouTimeVar 1 (1 / 2) 1 1 ≠ ouTimeVar 1 (1 / 2) 1 0 := by
    rw [ouTimeVar_apply, ouTimeVar_zero]; intro heq; norm_num at heq
    have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hE_ne : ∫ x, f 1 x ∂(μ 1) ≠ ∫ x, f 0 x ∂μ₀ := by
    rw [hexpect zero_le_one, hexpect le_rfl]
    exact fun heq ↦ hv_ne (by linarith [Real.exp_injective heq])
  exact fun hbad ↦ hE_ne (by linarith)

/-- Counterexample for Sections 3.6–3.7 (`README.md#formalization-notes` Entry 3): `(σ² / 2) • I`
fails at `(0, 3)`. -/
theorem ouTime1D_halfDiff_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 3
    timeFpeStrongOp (fun _ y _ ↦ -(y 0))
      (fun _ _ ↦ ((1 : ℝ) ^ 2 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (ouTimeDensityND 1 (1 / 2) 1 (fun _ ↦ 3) 0) 0 x ≠ 0 := by
  intro x
  have hsol := timeFpeStrongOp_ouTimeDensityND_eq_zero (n := 1) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) 1 (fun _ ↦ 3) 0 le_rfl x
  have hb_eq : (fun (_ : ℝ) (y : Fin 1 → ℝ) (i : Fin 1) ↦ -1 * (y i - (0 : Fin 1 → ℝ) i)) =
      fun _ y _ ↦ -(y 0) :=
    funext fun _ ↦ funext fun y ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
  rw [hb_eq, timeFpeStrongOp_apply, fpeStrongOp_apply] at hsol
  rw [timeFpeStrongOp_apply, fpeStrongOp_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hsol ⊢
  have hcp_full := coordPartial2_diag_ouTimeDensityND (n := 1) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) 1 (fun _ ↦ 3) 0 le_rfl ((1 : ℝ) ^ 2) 0 x
  have hcp_half := coordPartial2_diag_ouTimeDensityND (n := 1) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) 1 (fun _ ↦ 3) 0 le_rfl ((1 : ℝ) ^ 2 / 2) 0 x
  intro hbad
  have hdiff : -(1 / 2 : ℝ) * coordPartial 0 (coordPartial 0
        (fun y ↦ 1 ^ 2 * ouTimeDensityND 1 (1 / 2) 1 (fun _ ↦ 3) 0 0 y)) x -
      (-(1 / 2 : ℝ) * coordPartial 0 (coordPartial 0
        (fun y ↦ (1 ^ 2 / 2) * ouTimeDensityND 1 (1 / 2) 1 (fun _ ↦ 3) 0 0 y)) x) = 0 := by
    linarith
  rw [hcp_full, hcp_half, show x 0 = 3 from rfl, ouTimeMean_zero, ouTimeVar_zero] at hdiff
  ring_nf at hdiff
  have hrho_pos : 0 < ouTimeDensityND 1 (1 / 2) 1 (fun _ : Fin 1 ↦ 3) 0 0 x := by
    rw [ouTimeDensityND_zero_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]; positivity
  exact hrho_pos.ne' hdiff

end TimeDependentOU

end Papers.arxiv_2509_14575
