module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.Model
public import Papers.arxiv_2502_04339.SpeciationKernels
public import Papers.arxiv_2502_04339.SpeciationPotential
public import Papers.arxiv_2502_04339.SpeciationGEP
public import Papers.arxiv_2502_04339.CollapseGLM
public import Papers.arxiv_2502_04339.CollapseLinearMarginal
public import Papers.arxiv_2502_04339.CollapseREM
public import PaperLib.Probability.SpikedSampleCovariance.ShannonTransform

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Concrete Counterexamples to Printed Typos in `arXiv:2502.04339v1`

This module provides explicit, compiling counterexamples on genuine canonical carriers for the
seven typographical and scaling discrepancies identified in `README.md#formalization-notes`
against `main.tex` (`arXiv:2502.04339v1`).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal Matrix

namespace Papers.arxiv_2502_04339

section ErrataCounterexamples

/-- **Erratum 1 (`main.tex:134, 136`)**:
The printed score formula writes `(1 / 2) ∂_{x_j} log (z_t^+(x) + z_t^+(x))` with
`z_t^±(x) = exp(-(β / (2 h_t)) ‖x‖² + g_±(x))`, introducing a spurious `1 / 2` outside `∇ log`
and a spurious `β` inside the Gaussian quadratic term (in addition to duplicating `z_t^+`).
Even when `μ_+ = μ_- = 0` and `φ = 0` (so `g_± ≡ 0`), on `d = 1, p = 1, ρ = 1, t = 1, β = 1/2`
at `x = (1)`, the true score is `-1 / h_1` whereas the printed formula gives `-1 / (4 h_1)`. -/
theorem erratum1_scoregm_counterexample :
    deriv (fun u : ℝ ↦
        Real.log (forwardMixtureDensity (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1
          (fun _ ↦ 0) (fun _ ↦ 0) 1 (fun _ ↦ u))) 1 ≠
      (1 / 2 : ℝ) * deriv (fun u : ℝ ↦
        -((1 / 2 : ℝ) * u ^ 2) / (2 * ouNoiseVar 1) +
          cumulantPotential (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1
            (fun _ ↦ 0) 1 (fun _ ↦ u)) 1 := by
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hh : 0 < ouNoiseVar 1 := ouNoiseVar_pos ht
  have hg_zero : ∀ y : Fin 1 → ℝ,
      cumulantPotential (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1 (fun _ ↦ 0) 1 y = 0 := by
    intro y
    rw [cumulantPotential_def]
    have htilt : ∀ ξ : Fin 1 → ℝ,
        cumulantTilt (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1 y ξ = 0 := fun ξ ↦ by
      simp [cumulantTilt_def, manifoldEmbed_apply]
    simp_rw [htilt, Real.exp_zero, mul_one]
    rw [integral_latentComponentDensity zero_lt_one _, Real.log_one]
  have hpos : ∀ u : ℝ, 0 < ∫ ξ : Fin 1 → ℝ,
      latentComponentDensity 1 (fun _ ↦ 0) ξ *
        Real.exp (cumulantTilt (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1
          (Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 u) ξ) := by
    intro u
    have htilt : ∀ ξ : Fin 1 → ℝ,
        cumulantTilt (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1
          (Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 u) ξ = 0 := fun ξ ↦ by
      simp [cumulantTilt_def, manifoldEmbed_apply]
    simp_rw [htilt, Real.exp_zero, mul_one]
    rw [integral_latentComponentDensity zero_lt_one _]
    exact zero_lt_one
  have hd_true : HasDerivAt (fun u : ℝ ↦
      Real.log (forwardMixtureDensity (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1
        (fun _ ↦ 0) (fun _ ↦ 0) 1 (fun _ ↦ u))) (-1 / ouNoiseVar 1) 1 := by
    have h0 := hasDerivAt_log_forwardMixtureDensity (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ 0) 1 (fun _ ↦ 0) (fun _ ↦ 0) ht (fun _ ↦ 1) 0
      (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall hpos)
      (by simp_rw [hg_zero]; exact hasDerivAt_const (1 : ℝ) (0 : ℝ))
      (by simp_rw [hg_zero]; exact hasDerivAt_const (1 : ℝ) (0 : ℝ))
    have hupd : ∀ u : ℝ, Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 u = fun _ : Fin 1 ↦ u := by
      intro u; ext i; fin_cases i; simp
    simp only [hupd, hg_zero, Real.exp_zero] at h0
    convert h0 using 1
    ring
  have hd_printed : HasDerivAt (fun u : ℝ ↦
      -((1 / 2 : ℝ) * u ^ 2) / (2 * ouNoiseVar 1) +
        cumulantPotential (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 1
          (fun _ ↦ 0) 1 (fun _ ↦ u)) (-(1 / 2 : ℝ) / ouNoiseVar 1) 1 := by
    simp_rw [hg_zero, add_zero]
    convert ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (-(1 / 2 : ℝ))).div_const
      (2 * ouNoiseVar 1) using 1
    · field_simp [hh.ne']
    · ring
  rw [hd_true.deriv, hd_printed.deriv]
  intro heq
  have h1 : (-1 : ℝ) = -(1 / 4 : ℝ) := by
    have := congrArg (· * ouNoiseVar 1) heq
    field_simp [hh.ne'] at this
    linarith
  norm_num at h1

/-- **Erratum 2a (`main.tex:148, 153`)**:
In the definition of `ζ_{jl}^±`, the second factor repeats `λ_j^±` instead of `λ_l^±`.
For `d = 2, p = 2, F = !![0, 0; 0, √2], φ = id, ρ = 1, μ = ![0, 1]`, we have `λ_0 = 0` and
`λ_1 = 1`, so `zetaSecond F id 1 μ 0 1 = 0`, whereas repeating `λ_1` in both factors gives
`1 ≠ 0`. -/
theorem erratum2a_zetaSecond_index_counterexample :
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, Real.sqrt 2]
    let μ : Fin 2 → ℝ := ![0, 1]
    zetaSecond F id 1 μ 0 1 ≠
      ∫ z : Fin 2 → ℝ,
        id (Real.sqrt 1 * rowProj F 0 z + lambdaCenter F μ 1) *
          id (Real.sqrt 1 * rowProj F 1 z + lambdaCenter F μ 1)
        ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1) := by
  intro F μ
  have hrow0 : ∀ z : Fin 2 → ℝ, rowProj F 0 z = 0 := fun z ↦ by
    simp [rowProj_apply, F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlam0 : lambdaCenter F μ 0 = 0 := hrow0 μ
  have hlam1 : lambdaCenter F μ 1 = 1 := by
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp only [lambdaCenter_apply, rowProj_apply, F, μ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, mul_one]
    exact div_self hsq
  have hrow1 : ∀ z : Fin 2 → ℝ, rowProj F 1 z = z 1 := fun z ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp only [rowProj_apply, F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add]
    exact mul_div_cancel_left₀ (z 1) hsq
  have hz_true : zetaSecond F id 1 μ 0 1 = 0 := by
    simp [zetaSecond_apply, hrow0, hlam0]
  have hz_printed :
      (∫ z : Fin 2 → ℝ,
        id (Real.sqrt 1 * rowProj F 0 z + lambdaCenter F μ 1) *
          id (Real.sqrt 1 * rowProj F 1 z + lambdaCenter F μ 1)
        ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)) = 1 := by
    simp_rw [hrow0, hrow1, hlam1]
    simp only [id_eq, Real.sqrt_one, mul_zero, zero_add, one_mul]
    let g1 : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    have hmp : MeasurePreserving (Function.eval (1 : Fin 2))
        (Measure.pi fun _ : Fin 2 ↦ g1) g1 :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ g1) 1
    have hint_eval :
        (∫ z : Fin 2 → ℝ, (z 1 + 1) ∂(Measure.pi fun _ : Fin 2 ↦ g1)) =
          ∫ u : ℝ, (u + 1) ∂g1 := by
      have haesm : AEStronglyMeasurable (fun u : ℝ ↦ u + 1) g1 :=
        (((ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).add
          (integrable_const _)).aestronglyMeasurable
      have h := (integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact haesm)).symm
      rw [hmp.map_eq] at h; exact h
    rw [hint_eval, integral_add (μ := g1) (f := fun u : ℝ ↦ u) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
      (integrable_const _)]
    simp [g1, ProbabilityTheory.integral_id_gaussianReal]
  rw [hz_true, hz_printed]; norm_num

/-- **Erratum 2b (`main.tex:169`)**:
In the `O(a_t^2)` diagonal term of `g_±(x)`, the printed equation writes `x_j² Γ_1(λ_j^±)²`
instead of `x_j² Γ_0(λ_j^±)²`. For `φ = id, ρ = 1, λ = 0`, `Γ_0(0)² = 0 ≠ 1 = Γ_1(0)²`. -/
theorem erratum2b_diagonal_gamma_counterexample :
    gamma0 id 1 0 ^ 2 ≠ gamma1 id 1 0 ^ 2 := by
  have hg0 : gamma0 id 1 0 = 0 := by
    simp [gamma0_apply, ProbabilityTheory.integral_id_gaussianReal]
  have hg1 : gamma1 id 1 0 = 1 := by
    simpa [gamma1_apply, ← sq] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [hg0, hg1]; norm_num

/-- **Erratum 3 (`main.tex:177, 180`)**:
The printed coordinate score omits the `1 / h_t` factor inside `tanh(e^{-t} / h_t ∑_l x_l Γ_0(λ_l))`
(and writes `4 / h_t²` instead of `1 / h_t²` in `Υ_j(x)`). On `d = 1, p = 1, F = 1, φ = id, ρ = 1,
μ = (1), t = 1, x = (1)`, `tanh(e^{-1} / h_1) ≠ tanh(e^{-1})` because `0 < h_1 < 1`. -/
theorem erratum3_scorej_tanh_counterexample :
    approxScoreComponent (1 : Matrix (Fin 1) (Fin 1) ℝ) id 1 (fun _ ↦ 1)
        (ouNoiseVar 1) (ouSignalScale 1) (fun _ ↦ 1) 0 ≠
      -(1 : ℝ) / ouNoiseVar 1 +
        (ouSignalScale 1 / ouNoiseVar 1) *
          gamma0 id 1 (lambdaCenter (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) 0) *
          Real.tanh (ouSignalScale 1 *
            ∑ l : Fin 1, (1 : ℝ) *
              gamma0 id 1 (lambdaCenter (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) l)) +
        ouSignalScale 1 ^ 2 *
          upsilonRepaired (1 : Matrix (Fin 1) (Fin 1) ℝ) id 1 (fun _ ↦ 1)
            (ouNoiseVar 1) (fun _ ↦ 1) 0 := by
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hh_pos : 0 < ouNoiseVar 1 := ouNoiseVar_pos ht
  have hh_lt : ouNoiseVar 1 < 1 := ouNoiseVar_lt_one 1
  have hlam : lambdaCenter (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) 0 = 1 := by
    simp [lambdaCenter_apply, rowProj_apply]
  have hg0 : gamma0 id 1 1 = 1 := by
    rw [gamma0_apply]
    simp only [id_eq, Real.sqrt_one, one_mul]
    rw [integral_add (μ := ProbabilityTheory.gaussianReal 0 1)
      (f := fun u : ℝ ↦ u) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
      (integrable_const _), ProbabilityTheory.integral_id_gaussianReal]
    simp
  rw [approxScoreComponent_apply]
  simp only [hlam, hg0, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    one_mul, mul_one]
  intro heq
  rw [neg_div] at heq
  have htanh_eq : Real.tanh (ouSignalScale 1 / ouNoiseVar 1) = Real.tanh (ouSignalScale 1) := by
    have h1 : (ouSignalScale 1 / ouNoiseVar 1) * Real.tanh (ouSignalScale 1 / ouNoiseVar 1) =
        (ouSignalScale 1 / ouNoiseVar 1) * Real.tanh (ouSignalScale 1) := by linarith
    have hcoeff : ouSignalScale 1 / ouNoiseVar 1 ≠ 0 :=
      div_ne_zero (ouSignalScale_pos 1).ne' hh_pos.ne'
    exact mul_left_cancel₀ hcoeff h1
  have harg_eq : ouSignalScale 1 / ouNoiseVar 1 = ouSignalScale 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at htanh_eq
    set u := Real.exp (ouSignalScale 1 / ouNoiseVar 1)
    set v := Real.exp (ouSignalScale 1)
    have hu : 0 < u := Real.exp_pos _
    have hv : 0 < v := Real.exp_pos _
    have h1 : u ^ 2 = v ^ 2 := by
      have hc1 : (u + u⁻¹) / 2 ≠ 0 := by positivity
      have hc2 : (v + v⁻¹) / 2 ≠ 0 := by positivity
      field_simp [hu.ne', hv.ne', hc1, hc2] at htanh_eq
      linarith
    have huv : u = v := by nlinarith
    exact Real.exp_injective huv
  have ha_pos : 0 < ouSignalScale 1 := ouSignalScale_pos 1
  have hdiv : ouSignalScale 1 / 1 < ouSignalScale 1 / ouNoiseVar 1 :=
    div_lt_div_of_pos_left ha_pos hh_pos hh_lt
  linarith [div_one (ouSignalScale 1)]

/-- **Erratum 4 (`main.tex:224, 229`)**:
The GEP trace expectation `d⁻¹ E[tr(U Uᵀ)]` scales as `d (ϱ_1² ‖μ̃‖² + ϱ_*²)` rather than
`(ϱ_1² p) ‖μ̃‖² + ϱ_*²`. For `d = 2, p = 1, φ = id, ρ = 1, μ = (1)` (so `‖μ̃‖² = 1`, `ϱ_1 = 1`,
`ϱ_*² = 0`), the true GEP expectation equals `2`, whereas the printed expression equals `1`. -/
theorem erratum4_gep_trace_scaling_counterexample :
    (2 : ℝ) * (gepCoeff1 id 1 ^ 2 * (1 : ℝ) + gepCoeffStarSq id 1) ≠
      (gepCoeff1 id 1 ^ 2 * (1 : ℝ)) * (1 : ℝ) + gepCoeffStarSq id 1 := by
  simp [gepCoeff1_id, gepCoeffStarSq_id]

/-- **Erratum 5 (`main.tex:290`)**:
The printed `Ψ(q)` integrand has a positive sign in `exp(+(Y_0 - a_t φ(...))² / (2 h_t))` instead
of a negative sign, making the Gaussian `w`-integral non-integrable. For `φ = id, q = 0, m = 0,
ρ = 1, a_t = 2, h_t = 1, Y_0 = 0`, the misprinted integrand grows as `exp((3/2) w²)` and is not
integrable on `ℝ`. -/
theorem erratum5_glm_psi_sign_counterexample :
    ¬ Integrable (fun w : ℝ ↦
      (Real.exp (-w ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        (Real.exp (((0 : ℝ) - 2 * id (Real.sqrt 0 * 0 + Real.sqrt (0 ^ 2 + 1 - 0) * w)) ^ 2 /
          (2 * 1)) / Real.sqrt (2 * Real.pi * 1))) := by
  intro hint
  let c : ℝ := (Real.exp (0 : ℝ) / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi * 1))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hdom : ∀ w : ℝ, ‖c‖ ≤
      (Real.exp (-w ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        (Real.exp (((0 : ℝ) - 2 * id (Real.sqrt 0 * 0 + Real.sqrt (0 ^ 2 + 1 - 0) * w)) ^ 2 /
          (2 * 1)) / Real.sqrt (2 * Real.pi * 1)) := by
    intro w
    rw [Real.norm_of_nonneg hc_pos.le]
    have hexp_simp : -w ^ 2 / 2 +
        ((0 : ℝ) - 2 * id (Real.sqrt 0 * 0 + Real.sqrt (0 ^ 2 + 1 - 0) * w)) ^ 2 / (2 * 1) =
        (3 / 2 : ℝ) * w ^ 2 := by
      simp only [id_eq, Real.sqrt_zero, zero_mul, zero_add, sub_zero]
      norm_num; ring
    have hexp_le : Real.exp 0 ≤ Real.exp ((3 / 2 : ℝ) * w ^ 2) :=
      Real.exp_le_exp.mpr (mul_nonneg (by norm_num) (sq_nonneg w))
    calc c ≤ (Real.exp ((3 / 2 : ℝ) * w ^ 2) / Real.sqrt (2 * Real.pi)) *
            (1 / Real.sqrt (2 * Real.pi * 1)) := by
          dsimp only [c]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hexp_le (Real.sqrt_nonneg _)) (by positivity)
      _ = (Real.exp (-w ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
            (Real.exp (((0 : ℝ) - 2 * id (Real.sqrt 0 * 0 + Real.sqrt (0 ^ 2 + 1 - 0) * w)) ^ 2 /
              (2 * 1)) / Real.sqrt (2 * Real.pi * 1)) := by
          rw [← hexp_simp, Real.exp_add]; ring
  have hint_c : Integrable (fun _ : ℝ ↦ c) volume :=
    hint.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall hdom)
  rcases integrable_const_iff.mp hint_c with hc0 | hfin
  · exact hc_pos.ne' hc0
  · exact absurd Real.volume_univ hfin.measure_univ_lt_top.ne

/-- **Erratum 6a (`main.tex:309`)**:
Even when `d = p = 1, F = 1`, the forward Gaussian mean is `(a_t / √p) F μ_+ = e^{-t} μ_+`, not
`μ_+`. At `t = 1, μ_+ = (1)`, `linearForwardMean 1 (fun _ ↦ 1) 1 0 = e^{-1} ≠ 1`. -/
theorem erratum6a_linear_mean_counterexample :
    linearForwardMean (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) 1 0 ≠ 1 := by
  simp [linearForwardMean_apply, ouSignalScale_def]

/-- **Erratum 6b (`main.tex:313`)**:
The linear covariance is `Σ = h_t (η_t ρ (F Fᵀ / p) + I_d)` rather than `h_t (η_t F Fᵀ + I_d)`.
For `d = 1, p = 2, F = !![1, 1], ρ = 3, t = 1`, the `(0, 0)` entry differs (`3 ≠ 2`). -/
theorem erratum6b_linear_cov_counterexample :
    let F : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    linearForwardCov F 3 1 0 0 ≠
      ouNoiseVar 1 * (ouSnr 1 * (F * Fᵀ) 0 0 + 1) := by
  intro F
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hh : 0 < ouNoiseVar 1 := ouNoiseVar_pos ht
  have hη : 0 < ouSnr 1 := by
    rw [ouSnr_def]; exact div_pos (sq_pos_of_pos (ouSignalScale_pos 1)) hh
  have hFF : (F * Fᵀ) 0 0 = 2 := by
    simp [F, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hcov : linearForwardCov F 3 1 0 0 = ouNoiseVar 1 * (1 + ouSnr 1 * 3) := by
    simp only [linearForwardCov_def, Matrix.sampleCovariance_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul, hFF]
    ring
  rw [hcov, hFF]
  intro heq
  have h1 := mul_left_cancel₀ hh.ne' heq
  linarith

/-- **Erratum 6c (`main.tex:327`)**:
The Marchenko–Pastur auxiliary function `h(x, z)` omits the squares on `(1 ± √z)^2` inside the
square roots. At `x = 1, z = 4`, `tulinoVerduAux 1 4 ≠ (√(1*(1+√4)+1) - √(1*(1-√4)+1))^2`. -/
theorem erratum6c_tulino_verdu_aux_counterexample :
    ProbabilityTheory.tulinoVerduAux 1 4 ≠
      (Real.sqrt (1 * (1 + Real.sqrt 4) + 1) - Real.sqrt (1 * (1 - Real.sqrt 4) + 1)) ^ 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ProbabilityTheory.tulinoVerduAux_def, h4]
  have h1 : 1 * (1 + (2 : ℝ)) ^ 2 + 1 = 10 := by norm_num
  have h2 : 1 * (1 - (2 : ℝ)) ^ 2 + 1 = 2 := by norm_num
  have h3 : 1 * (1 + (2 : ℝ)) + 1 = 4 := by norm_num
  have h4' : 1 * (1 - (2 : ℝ)) + 1 = 0 := by norm_num
  rw [h1, h2, h3, h4', Real.sqrt_zero, sub_zero, h4]
  intro heq
  have hsq : Real.sqrt 10 - Real.sqrt 2 = 2 ∨ Real.sqrt 10 - Real.sqrt 2 = -2 := by
    have : (Real.sqrt 10 - Real.sqrt 2 - 2) * (Real.sqrt 10 - Real.sqrt 2 + 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hsq with hpos | hneg
  · have h10 : Real.sqrt 10 = Real.sqrt 2 + 2 := by linarith
    have := congrArg (· ^ 2) h10
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] at this
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  · have h10_lt : Real.sqrt 2 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- **Erratum 7 (`main.tex:349`, Appendix)**:
Because `g_t(1) = tiltedFreeEnergy F φ ρ μ t 1` includes the `-(1/2) log(2π h_t)` normalization of
`P_t^+(x)`, the unshifted REM condensation equation `α + g_t(1) - g_t'(1) = 0` differs from the
collapse equation `α + (1/2) log(2π h_t) + g_t(1) = -1/2` (`\label{coll}`, `main.tex:267`) at
`t = 1` because `(1/2) log(2π h_1) ≠ 0`. -/
theorem erratum7_appendix_normalization_counterexample :
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar 1) ≠ 0 := by
  have hh_gt : (1 / 2 : ℝ) < ouNoiseVar 1 := by
    rw [ouNoiseVar_def]
    have hexp : Real.exp (-2 * (1 : ℝ)) < 1 / 2 := by
      rw [show -2 * (1 : ℝ) = -(2 : ℝ) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2)
        (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    linarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have harg : 1 < 2 * Real.pi * ouNoiseVar 1 := by nlinarith
  have hlog : 0 < Real.log (2 * Real.pi * ouNoiseVar 1) := Real.log_pos harg
  linarith

end ErrataCounterexamples

end Papers.arxiv_2502_04339
