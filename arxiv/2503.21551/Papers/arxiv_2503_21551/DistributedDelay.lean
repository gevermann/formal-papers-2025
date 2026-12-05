module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Ferraro, Christian Grilletta,
   Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan, "Synchronization and chaos in
   complex ecological communities with delayed interactions", arXiv:2503.21551 (v1),
   https://arxiv.org/abs/2503.21551v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21551.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gamma and Exponential Distributed-Delay Critical Behavior

Laplace transform, coefficient-of-variation threshold, Hopf bifurcation conditions, and
overdamped/underdamped relaxation regimes for homogeneous generalized Lotka–Volterra communities
with Gamma and exponential distributed memory kernels.

## Main declarations

- `gammaDelayKernel`, `gammaDelayKernel_eq`, `gammaDelayKernel_mean_variance_cv`:
  Gamma memory kernel, moments (`α β`, `α β²`), and `CV = 1 / √α < 1 ↔ 1 < α`.
- `gammaDelayKernel_laplaceTransform`: Laplace transform `(1 + β λ)^(-α)` for `Re(λ) > -1 / β`.
- `gammaCriticalMu`, `gammaCriticalFreqRHS`, `gamma_hopf_real_imag_iff`,
  `gamma_hopf_frequency_and_mu_eq`, `gamma_hopf_no_solution_of_le_one`,
  `gamma_hopf_exists_of_beta_gt`: Hopf bifurcation equations, necessity of `1 < α` and `μ < -1`,
  and existence above the critical scale `sin(π / (2 α)) · cos(π / (2 α))^(-(α + 1))`.
- `exp_kernel_eigenvalue_quad_iff`, `exp_kernel_eigenvalue_re_neg`, `expDiscriminantPoly`,
  `exp_kernel_discriminant_boundary`: quadratic characteristic equation for `α = 1`, linear
  stability (`Re(λ) < 0`), and the overdamped/underdamped critical curve.

## Source correspondence

- `2_results.tex`: `\label{eq:distributed-eigenvalue}`, and Fig. 3 caption.
- `4_MM.tex`: `\label{eq:MM-distributed-real}` and Eqs. 78–103.
- `arXiv:2503.21551v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_21551

open MeasureTheory ProbabilityTheory Filter Complex Real
open scoped Topology

/-! ### Gamma delay kernel, moments, and coefficient of variation -/

/-- Gamma-distributed memory kernel `K(τ) = β^(-α) / Γ(α) · τ^(α - 1) e^(-τ / β)` parameterized by
shape `α > 0` and scale `β > 0` (rate `r = 1 / β`). -/
@[expose] noncomputable def gammaDelayKernel (α β τ : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal α (1 / β) τ

@[simp]
lemma gammaDelayKernel_apply (α β τ : ℝ) :
    gammaDelayKernel α β τ = ProbabilityTheory.gammaPDFReal α (1 / β) τ :=
  rfl

/-- Closed-form expression `K(τ) = β^(-α) / Γ(α) · τ^(α - 1) e^(-τ / β)` for `τ > 0`. -/
theorem gammaDelayKernel_eq {α β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    gammaDelayKernel α β τ =
      β ^ (-α) / Real.Gamma α * τ ^ (α - 1) * Real.exp (-τ / β) := by
  rw [gammaDelayKernel_apply, TauCeti.Probability.gammaPDFReal_of_nonneg hτ.le]
  have hpow : (1 / β) ^ α = β ^ (-α) := by
    rw [one_div, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le]
  rw [hpow, show -(1 / β * τ) = -τ / β by ring]

/-- Mean `α β`, variance `α β²`, and coefficient of variation `CV = 1 / √α` of the Gamma delay
kernel, together with the localization criterion `CV < 1 ↔ 1 < α`. -/
theorem gammaDelayKernel_mean_variance_cv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ τ : ℝ, τ ∂(gammaMeasure α (1 / β))) = α * β ∧
      variance id (gammaMeasure α (1 / β)) = α * β ^ 2 ∧
      Real.sqrt (variance id (gammaMeasure α (1 / β))) /
        (∫ τ : ℝ, τ ∂(gammaMeasure α (1 / β))) = 1 / Real.sqrt α ∧
      (Real.sqrt (variance id (gammaMeasure α (1 / β))) /
        (∫ τ : ℝ, τ ∂(gammaMeasure α (1 / β))) < 1 ↔ 1 < α) := by
  have hr : 0 < 1 / β := one_div_pos.mpr hβ
  have hmean : (∫ τ : ℝ, τ ∂(gammaMeasure α (1 / β))) = α * β := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hα hr, one_div, div_inv_eq_mul]
  have hvar : variance id (gammaMeasure α (1 / β)) = α * β ^ 2 := by
    rw [TauCeti.Probability.variance_id_gammaMeasure hα hr, one_div, inv_pow, div_inv_eq_mul]
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hcv :
      Real.sqrt (variance id (gammaMeasure α (1 / β))) /
        (∫ τ : ℝ, τ ∂(gammaMeasure α (1 / β))) = 1 / Real.sqrt α := by
    calc
      Real.sqrt (variance id (gammaMeasure α (1 / β))) /
          (∫ τ : ℝ, τ ∂(gammaMeasure α (1 / β)))
        = (Real.sqrt α * β) / (α * β) := by
          rw [hvar, hmean, Real.sqrt_mul hα.le, Real.sqrt_sq hβ.le]
      _ = Real.sqrt α / (Real.sqrt α * Real.sqrt α) := by
          rw [mul_div_mul_right _ _ hβ.ne', Real.mul_self_sqrt hα.le]
      _ = 1 / Real.sqrt α := by field_simp [hsqrt_pos.ne']
  refine ⟨hmean, hvar, hcv, ?_⟩
  rw [hcv, div_lt_one hsqrt_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using Real.sqrt_lt_sqrt zero_le_one h⟩
  have h1 : (1 : ℝ) ^ 2 < Real.sqrt α ^ 2 := by nlinarith
  rwa [one_pow, Real.sq_sqrt hα.le] at h1

/-! ### Laplace transform of the Gamma delay kernel via analytic continuation -/

private noncomputable def gammaLaplaceCore (α : ℝ) (z : ℂ) : ℂ :=
  ∫ τ : ℝ in Set.Ioi 0, ((τ ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * τ)

private noncomputable def gammaLaplaceAnalytic (α : ℝ) (z : ℂ) : ℂ :=
  z ^ (-(α : ℂ)) * Complex.Gamma (α : ℂ)

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (a - 1) * Real.exp (-r * τ)) (Set.Ioi 0) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have h0 : IntegrableOn
      (fun τ : ℝ ↦ (r ^ a / Real.Gamma a * τ ^ (a - 1) * Real.exp (-(r * τ))) • (1 : ℝ))
      (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr
      (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hc : r ^ a / Real.Gamma a ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hr a).ne' (Real.Gamma_pos_of_pos ha).ne'
  refine (h0.const_mul (r ^ a / Real.Gamma a)⁻¹).congr (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [smul_eq_mul, mul_one, neg_mul]
  field_simp [hc]

private lemma differentiableOn_gammaLaplaceCore {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℂ (gammaLaplaceCore α) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  set r₀ : ℝ := z₀.re / 2
  have hr₀ : 0 < r₀ := half_pos hz₀
  set s : Set ℂ := {z : ℂ | r₀ < z.re}
  have hs_nhds : s ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa [s] using half_lt_self hz₀)
  let F : ℂ → ℝ → ℂ := fun z τ ↦ ((τ ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * τ)
  let F' : ℂ → ℝ → ℂ := fun z τ ↦ ((τ ^ (α - 1) : ℝ) : ℂ) * ((-τ) * Complex.exp (-z * τ))
  let bound : ℝ → ℝ := fun τ ↦ τ ^ ((α + 1) - 1) * Real.exp (-r₀ * τ)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := fun z ↦
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const (fun _ (hτ : 0 < _) ↦ Or.inl hτ.ne'))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const (fun _ (hτ : 0 < _) ↦ Or.inl hτ.ne'))).mul
      ((continuous_neg.comp Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioi 0)) := by
    refine Integrable.mono'
      (integrableOn_rpow_mul_exp_neg_mul_Ioi hα (show 0 < z₀.re from hz₀)) (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hτ _), Complex.norm_exp, neg_mul, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, le_rfl]
  have h_bound : ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ s, ‖F' z τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) z (hz : r₀ < z.re)
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hτ _), abs_of_pos hτ, Complex.norm_exp, neg_mul, neg_re,
      mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have hpow : τ ^ (α - 1) * τ = τ ^ ((α + 1) - 1) := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one hτ.ne', sub_add_cancel]
    have hexp_le : Real.exp (-(z.re * τ)) ≤ Real.exp (-(r₀ * τ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      τ ^ (α - 1) * (τ * Real.exp (-(z.re * τ)))
        = (τ ^ (α - 1) * τ) * Real.exp (-(z.re * τ)) := by ring
      _ ≤ τ ^ ((α + 1) - 1) * Real.exp (-(r₀ * τ)) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_pos_of_pos hτ _).le
  have h_diff : ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ s, HasDerivAt (F · τ) (F' z τ) z := by
    filter_upwards with τ z _
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (τ : ℂ))
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using
      (h1.cexp.const_mul ((τ ^ (α - 1) : ℝ) : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr₀) h_diff).2
    |>.differentiableAt.differentiableWithinAt

private lemma differentiableOn_gammaLaplaceAnalytic (α : ℝ) :
    DifferentiableOn ℂ (gammaLaplaceAnalytic α) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have h1 : DifferentiableWithinAt ℂ
      (fun w : ℂ ↦ Complex.exp (Complex.log w * (-(α : ℂ))) * Complex.Gamma (α : ℂ))
      {w : ℂ | 0 < w.re} z :=
    (((differentiableAt_id.clog hslit).mul_const
      (-(α : ℂ))).cexp.mul_const _).differentiableWithinAt
  refine h1.congr (fun w hw ↦ ?_) ?_
  · simp [gammaLaplaceAnalytic, Complex.cpow_def_of_ne_zero
      (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hw)))]
  · simp [gammaLaplaceAnalytic, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit)]

private lemma gammaLaplaceCore_eq_of_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    gammaLaplaceCore α (r : ℂ) = gammaLaplaceAnalytic α (r : ℂ) := by
  have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (α : ℂ)) (by simpa using hα) hr
  have hcongr : gammaLaplaceCore α (r : ℂ) =
      ∫ τ : ℝ in Set.Ioi 0, (τ : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-((r : ℂ) * τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [Complex.ofReal_cpow hτ.le]
    push_cast
    ring_nf
  rw [hcongr, hint, gammaLaplaceAnalytic, one_div, Complex.inv_cpow_ofReal_nonneg hr.le,
    Complex.cpow_neg]

private lemma gammaLaplaceCore_eq_gammaLaplaceAnalytic {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : 0 < z.re) :
    gammaLaplaceCore α z = gammaLaplaceAnalytic α z := by
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    dsimp only [U]
    simp only [Set.mem_ofPred_eq, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy'
    · nlinarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), gammaLaplaceCore α w = gammaLaplaceAnalytic α w := by
    rw [Filter.Frequently, Filter.Eventually, mem_nhdsWithin]
    rintro ⟨s, hs_open, h1s, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open (1 : ℂ) h1s
    set t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    set r : ℝ := 1 + t
    have hw_mem : (r : ℂ) ∈ s := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (r : ℂ) - 1 = (t : ℂ) by simp [r],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    have hw_ne : (r : ℂ) ≠ 1 := fun h ↦ by
      have hre := congr_arg Complex.re h
      simp [r] at hre
      linarith
    exact hsub ⟨hw_mem, hw_ne⟩ (gammaLaplaceCore_eq_of_pos hα (by linarith))
  have h1_mem : (1 : ℂ) ∈ U := by simp only [U, Set.mem_ofPred_eq, one_re, zero_lt_one]
  exact ((differentiableOn_gammaLaplaceCore hα).analyticOnNhd hU_open)
    |>.eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_gammaLaplaceAnalytic α).analyticOnNhd hU_open)
      hU_conv.isPreconnected h1_mem hfreq hz

/-- Exact Laplace transform `K̂(λ) = ∫_0^∞ K(τ) e^(-λ τ) dτ = (1 + β λ)^(-α)` of the Gamma delay
kernel for `Re(λ) > -1 / β`. -/
theorem gammaDelayKernel_laplaceTransform {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {lam : ℂ} (hlam : -(1 / β) < lam.re) :
    ∫ τ : ℝ in Set.Ioi 0, (gammaDelayKernel α β τ : ℂ) * Complex.exp (-lam * τ) =
      (1 + (β : ℂ) * lam) ^ (-(α : ℂ)) := by
  set z : ℂ := (1 / β : ℂ) + lam
  have hz : 0 < z.re := by
    simp only [z, add_re, one_div, inv_re, ofReal_re, normSq_ofReal]
    have h1 : β / (β * β) = 1 / β := by field_simp [hβ.ne']
    linarith
  set c : ℝ := β ^ (-α) / Real.Gamma α
  have hint_eq :
      (∫ τ : ℝ in Set.Ioi 0, (gammaDelayKernel α β τ : ℂ) * Complex.exp (-lam * τ)) =
        (c : ℂ) * gammaLaplaceCore α z := by
    rw [gammaLaplaceCore, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [gammaDelayKernel_eq hβ hτ]
    have hexp : Complex.exp ((-τ / β : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ)) =
        Complex.exp (-z * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; simp only [z]; push_cast; field_simp [hβ.ne']; ring
    calc
      ((β ^ (-α) / Real.Gamma α * τ ^ (α - 1) * Real.exp (-τ / β) : ℝ) : ℂ) *
          Complex.exp (-lam * (τ : ℂ))
        = (c : ℂ) * (((τ ^ (α - 1) : ℝ) : ℂ) *
            (Complex.exp ((-τ / β : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ)))) := by
          simp only [c]; push_cast; ring
      _ = (c : ℂ) * (((τ ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * (τ : ℂ))) := by rw [hexp]
  rw [hint_eq, gammaLaplaceCore_eq_gammaLaplaceAnalytic hα hz, gammaLaplaceAnalytic]
  have hΓ : Complex.Gamma (α : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  have hlog : Complex.log ((β : ℂ) * z) = Complex.log (β : ℂ) + Complex.log z := by
    refine Complex.log_mul hβ_ne hz_ne ?_
    rw [Complex.arg_ofReal_of_nonneg hβ.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  have hpow_mul : (β : ℂ) ^ (-(α : ℂ)) * z ^ (-(α : ℂ)) = ((β : ℂ) * z) ^ (-(α : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hβ_ne, Complex.cpow_def_of_ne_zero hz_ne,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hβ_ne hz_ne), ← Complex.exp_add, hlog, add_mul]
  have hβz : (β : ℂ) * z = 1 + (β : ℂ) * lam := by simp only [z]; field_simp [hβ_ne]
  calc
    (c : ℂ) * (z ^ (-(α : ℂ)) * Complex.Gamma (α : ℂ))
      = ((β ^ (-α) : ℝ) : ℂ) * z ^ (-(α : ℂ)) *
          (Complex.Gamma (α : ℂ) / Complex.Gamma (α : ℂ)) := by
        simp only [c, Complex.ofReal_div, Complex.Gamma_ofReal]; ring
    _ = ((β ^ (-α) : ℝ) : ℂ) * z ^ (-(α : ℂ)) := by rw [div_self hΓ, mul_one]
    _ = (β : ℂ) ^ (-(α : ℂ)) * z ^ (-(α : ℂ)) := by
        rw [Complex.ofReal_cpow hβ.le]; push_cast; rfl
    _ = (1 + (β : ℂ) * lam) ^ (-(α : ℂ)) := by rw [hpow_mul, hβz]

/-! ### Gamma-kernel Hopf bifurcation -/

/-- Critical average interaction strength `μ(α, β)` at Hopf oscillation frequency `ω`. -/
@[expose] noncomputable def gammaCriticalMu (α β ω : ℝ) : ℝ :=
  (1 + β ^ 2 * ω ^ 2) ^ (α / 2) / Real.cos (α * Real.arctan (β * ω))

@[simp]
lemma gammaCriticalMu_apply (α β ω : ℝ) :
    gammaCriticalMu α β ω =
      (1 + β ^ 2 * ω ^ 2) ^ (α / 2) / Real.cos (α * Real.arctan (β * ω)) :=
  rfl

/-- Right-hand side of the critical Hopf frequency equation for the Gamma delay kernel. -/
@[expose] noncomputable def gammaCriticalFreqRHS (α β ω : ℝ) : ℝ :=
  Real.sin (α * Real.arctan (β * ω)) /
    ((1 + β ^ 2 * ω ^ 2) ^ (α / 2) - Real.cos (α * Real.arctan (β * ω)))

@[simp]
lemma gammaCriticalFreqRHS_apply (α β ω : ℝ) :
    gammaCriticalFreqRHS α β ω =
      Real.sin (α * Real.arctan (β * ω)) /
        ((1 + β ^ 2 * ω ^ 2) ^ (α / 2) - Real.cos (α * Real.arctan (β * ω))) :=
  rfl

private lemma cpow_one_add_mul_I (α β ω : ℝ) :
    (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ)) =
      (((1 + β ^ 2 * ω ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
        Complex.exp ((-(α * Real.arctan (β * ω)) : ℝ) * Complex.I) := by
  set z : ℂ := 1 + (β : ℂ) * (Complex.I * ω)
  have hz_re : z.re = 1 := by simp [z]
  have hz_im : z.im = β * ω := by simp [z]
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have harg : z.arg = Real.arctan (β * ω) := by
    have habs : |z.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    have htan : Real.tan z.arg = β * ω := by rw [Complex.tan_arg, hz_im, hz_re, div_one]
    exact (Real.arctan_eq_of_tan_eq htan ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2⟩).symm
  have hnorm_sq : ‖z‖ ^ 2 = 1 + β ^ 2 * ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]; ring
  have hnorm : ‖z‖ = (1 + β ^ 2 * ω ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← hnorm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hrpow : ‖z‖ ^ (-α) = (1 + β ^ 2 * ω ^ 2) ^ (-(α / 2)) := by
    rw [hnorm, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.norm_mul_exp_arg_mul_I z]
  have hlog : Complex.log ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) =
      (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
    rw [Complex.log_mul (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz_ne).ne')
      (Complex.exp_ne_zero _)]
    · rw [Complex.ofReal_log (norm_nonneg z),
        Complex.log_exp (by simp [Complex.neg_pi_lt_arg z]) (by simp [Complex.arg_le_pi z])]
    · rw [Complex.arg_ofReal_of_nonneg (norm_nonneg z), zero_add, Complex.arg_exp_mul_I,
        Complex.toIocMod_arg]
      exact Complex.arg_mem_Ioc z
  rw [hlog, add_mul, Complex.exp_add]
  have hre_part : Complex.exp ((Real.log ‖z‖ : ℂ) * -(α : ℂ)) =
      (((1 + β ^ 2 * ω ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) := by
    rw [← hrpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hz_ne), Complex.ofReal_exp]
    push_cast; rfl
  rw [hre_part, harg]; congr 2; push_cast; ring

/-- Equivalence between the purely imaginary eigenvalue equation `λ = i ω` and the coupled real
and imaginary Hopf bifurcation conditions. -/
theorem gamma_hopf_real_imag_iff {α β μ ω : ℝ} (hμ : μ < 1) :
    Complex.I * ω =
        (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) * (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ))) ↔
      μ * (1 + β ^ 2 * ω ^ 2) ^ (-(α / 2)) * Real.cos (α * Real.arctan (β * ω)) = 1 ∧
        (1 / (1 - μ)) * μ * (1 + β ^ 2 * ω ^ 2) ^ (-(α / 2)) *
          Real.sin (α * Real.arctan (β * ω)) = -ω := by
  set a : ℝ := (1 - μ)⁻¹
  set R_inv : ℝ := (1 + β ^ 2 * ω ^ 2) ^ (-(α / 2))
  set c : ℝ := Real.cos (α * Real.arctan (β * ω))
  set s : ℝ := Real.sin (α * Real.arctan (β * ω))
  have hrhs :
      (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) * (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ))) =
        ((a * (-1 + μ * R_inv * c) : ℝ) : ℂ) +
          ((a * μ * R_inv * (-s) : ℝ) : ℂ) * Complex.I := by
    rw [cpow_one_add_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, show (1 / (1 - μ) : ℂ) = (a : ℂ) by simp [a]]
    change (a : ℂ) * (-1 + (μ : ℂ) * ((R_inv : ℂ) * ((c : ℂ) + ((-s : ℝ) : ℂ) * Complex.I))) = _
    push_cast; ring
  rw [hrhs, Complex.ext_iff]
  simp only [mul_re, I_re, zero_mul, I_im, ofReal_re, one_mul, ofReal_im, mul_zero, sub_self,
    add_re, add_im, mul_im, zero_add]
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · simp only [add_zero] at hre
    have hre' : -1 + μ * R_inv * c = 0 :=
      (mul_eq_zero.mp hre.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hμ.ne'))
    rw [show (1 / (1 - μ)) = a by simp [a]]
    exact ⟨by linarith, by linarith [show a * μ * R_inv * s = -(a * μ * R_inv * -s) by ring]⟩
  · refine ⟨by simp [show -1 + μ * R_inv * c = 0 by linarith], ?_⟩
    rw [show (1 / (1 - μ)) = a by simp [a]] at him
    linarith [show a * μ * R_inv * s = -(a * μ * R_inv * -s) by ring]

/-- Any positive-frequency Hopf solution with `μ < 1` determines `ω` and `μ` explicitly, forces
shape parameter `1 < α`, competitive coupling `μ < -1`, and super-critical scale
`β > sin(π / (2 α)) · cos(π / (2 α))^(-(α + 1))` (`4_MM.tex` line 96). -/
theorem gamma_hopf_frequency_and_mu_eq {α β μ ω : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : μ < 1) (hω : 0 < ω)
    (hsol : Complex.I * ω =
      (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) * (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ)))) :
    ω = gammaCriticalFreqRHS α β ω ∧
      μ = gammaCriticalMu α β ω ∧
      1 < α ∧
      μ < -1 ∧
      Real.sin (Real.pi / (2 * α)) * (Real.cos (Real.pi / (2 * α))) ^ (-(α + 1)) < β := by
  obtain ⟨hre, him⟩ := (gamma_hopf_real_imag_iff hμ).mp hsol
  set R : ℝ := (1 + β ^ 2 * ω ^ 2) ^ (α / 2)
  set θ : ℝ := Real.arctan (β * ω)
  set ϕ : ℝ := α * θ
  have hbase : 1 < 1 + β ^ 2 * ω ^ 2 := by nlinarith [sq_pos_of_pos hβ, sq_pos_of_pos hω]
  have hR_gt : 1 < R := Real.one_lt_rpow hbase (half_pos hα)
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt
  rw [Real.rpow_neg (by positivity) (α / 2)] at hre him
  have hcos_ne : Real.cos ϕ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hre; norm_num at hre
  have hμR : μ * R⁻¹ = 1 / Real.cos ϕ := eq_div_of_mul_eq hcos_ne hre
  have hμ_eq : μ = R / Real.cos ϕ := by
    field_simp [hR_pos.ne', hcos_ne] at hμR ⊢; linarith
  have hcos_neg : Real.cos ϕ < 0 := by
    by_contra hge; push Not at hge
    have hcos_pos : 0 < Real.cos ϕ := lt_of_le_of_ne hge hcos_ne.symm
    have hμ_gt : 1 < μ := by rw [hμ_eq, one_lt_div hcos_pos]; linarith [Real.cos_le_one ϕ]
    linarith
  have hμ_lt : μ < -1 := by
    rw [hμ_eq, div_lt_iff_of_neg hcos_neg]; linarith [Real.neg_one_le_cos ϕ]
  have hden_pos : 0 < R - Real.cos ϕ := by linarith
  have hω_eq : ω = Real.sin ϕ / (R - Real.cos ϕ) := by
    have him2 : (1 / (1 - μ)) * (1 / Real.cos ϕ) * Real.sin ϕ = -ω := by
      calc
        (1 / (1 - μ)) * (1 / Real.cos ϕ) * Real.sin ϕ
          = (1 / (1 - μ)) * μ * R⁻¹ * Real.sin ϕ := by rw [← hμR]; ring
        _ = -ω := him
    rw [hμ_eq] at him2
    field_simp [sub_ne_zero.mpr hμ.ne', hcos_ne] at him2
    have hmul := (div_eq_iff (show Real.cos ϕ - R ≠ 0 by linarith)).mp him2
    exact (eq_div_iff hden_pos.ne').mpr (by linarith)
  have hat_pos : 0 < θ := Real.arctan_pos.mpr (mul_pos hβ hω)
  have hat_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two (β * ω)
  have hα_gt : 1 < α := by
    by_contra hle; push Not at hle
    have hϕ_lt : ϕ < Real.pi / 2 := calc
      α * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hle hat_pos.le
      _ < Real.pi / 2 := by simpa using hat_lt
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hα hat_pos], hϕ_lt⟩]
  have hβ_gt : Real.sin (Real.pi / (2 * α)) * (Real.cos (Real.pi / (2 * α))) ^ (-(α + 1)) < β := by
    set θ₁ : ℝ := Real.pi / (2 * α)
    have hθ₁_pos : 0 < θ₁ := div_pos Real.pi_pos (by linarith)
    have hθ₁_lt : θ₁ < Real.pi / 2 := by
      dsimp only [θ₁]; rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
    have hϕ_gt : Real.pi / 2 < ϕ := by
      by_contra hle; push Not at hle
      have hϕ_pos : 0 < ϕ := mul_pos hα hat_pos
      rcases eq_or_lt_of_le hle with hpi2 | hlt
      · exact hcos_ne (by rw [hpi2, Real.cos_pi_div_two])
      · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩]
    have hθ₁_lt_θ : θ₁ < θ := by
      have h1 : α * θ₁ < α * θ := by
        calc
          α * θ₁ = Real.pi / 2 := by dsimp only [θ₁]; field_simp [hα.ne']
          _ < ϕ := hϕ_gt
      exact lt_of_mul_lt_mul_left h1 hα.le
    have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hat_lt⟩
    have hcos₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁_lt⟩
    have hcos_lt : Real.cos θ < Real.cos θ₁ :=
      Real.strictAntiOn_cos ⟨hθ₁_pos.le, by linarith⟩ ⟨hat_pos.le, by linarith⟩ hθ₁_lt_θ
    have htan_θ : Real.tan θ = β * ω := Real.tan_arctan (β * ω)
    have hsq_θ : 1 + β ^ 2 * ω ^ 2 = (Real.cos θ) ^ (-2 : ℝ) := by
      rw [show 1 + β ^ 2 * ω ^ 2 = 1 + (β * ω) ^ 2 by ring, ← htan_θ,
        Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_θ.ne'),
        Real.cos_sq_add_sin_sq, Real.rpow_neg hcos_θ.le, Real.rpow_two, one_div]
    have hR_val : R = (Real.cos θ) ^ (-α) := by
      dsimp only [R]; rw [hsq_θ, ← Real.rpow_mul hcos_θ.le]; congr 1; ring
    have hR_gt_cos₁ : (Real.cos θ₁) ^ (-α) < R := by
      rw [hR_val, Real.rpow_neg hcos₁.le, Real.rpow_neg hcos_θ.le, inv_lt_inv₀
        (Real.rpow_pos_of_pos hcos₁ α) (Real.rpow_pos_of_pos hcos_θ α)]
      exact Real.rpow_lt_rpow hcos_θ.le hcos_lt hα
    have hden_gt : (Real.cos θ₁) ^ (-α) < R - Real.cos ϕ := by linarith
    have hω_lt : ω < (Real.cos θ₁) ^ α := by
      rw [hω_eq]
      have h1 : Real.sin ϕ / (R - Real.cos ϕ) ≤ 1 / (R - Real.cos ϕ) :=
        div_le_div_of_nonneg_right (Real.sin_le_one ϕ) hden_pos.le
      have h2 : 1 / (R - Real.cos ϕ) < 1 / (Real.cos θ₁) ^ (-α) :=
        one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hcos₁ (-α)) hden_gt
      have h3 : 1 / (Real.cos θ₁) ^ (-α) = (Real.cos θ₁) ^ α := by
        rw [one_div, Real.rpow_neg hcos₁.le, inv_inv]
      linarith
    have htan_lt : Real.sin θ₁ / Real.cos θ₁ < β * ω := by
      rw [← Real.tan_eq_sin_div_cos, ← htan_θ]
      exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ₁_pos.le hat_lt hθ₁_lt_θ
    have hprod_lt : Real.sin θ₁ / Real.cos θ₁ < β * (Real.cos θ₁) ^ α :=
      lt_trans htan_lt (mul_lt_mul_of_pos_left hω_lt hβ)
    have hpow_add :
        (Real.cos θ₁) ^ (-(α + 1)) = (Real.cos θ₁)⁻¹ * (Real.cos θ₁) ^ (-α) := by
      rw [show -(α + 1) = (-1 : ℝ) + (-α) by ring, Real.rpow_add hcos₁, Real.rpow_neg_one]
    rw [hpow_add, ← mul_assoc, ← div_eq_mul_inv]
    have hmul := mul_lt_mul_of_pos_right hprod_lt (Real.rpow_pos_of_pos hcos₁ (-α))
    rwa [mul_assoc, ← Real.rpow_add hcos₁, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  exact ⟨hω_eq, hμ_eq, hα_gt, hμ_lt, hβ_gt⟩

/-- For `0 < α ≤ 1` (`CV ≥ 1`), no Hopf bifurcation exists for any `β > 0` and `μ < 1`. -/
theorem gamma_hopf_no_solution_of_le_one {α β μ ω : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hβ : 0 < β) (hμ : μ < 1) (hω : 0 < ω) :
    Complex.I * ω ≠
      (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) * (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ))) := by
  intro hsol
  obtain ⟨_, _, hα_gt, _, _⟩ := gamma_hopf_frequency_and_mu_eq hα hβ hμ hω hsol
  linarith

/-- For `1 < α` and `0 < β ≤ sin(π / (2 α)) · cos(π / (2 α))^(-(α + 1))`, no positive-frequency
Hopf bifurcation exists for any `μ < 1`. -/
theorem gamma_hopf_no_solution_of_beta_le {α β μ ω : ℝ}
    (hα : 1 < α) (hβ_pos : 0 < β)
    (hβ_le : β ≤ Real.sin (Real.pi / (2 * α)) * (Real.cos (Real.pi / (2 * α))) ^ (-(α + 1)))
    (hμ : μ < 1) (hω : 0 < ω) :
    Complex.I * ω ≠
      (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) * (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ))) := by
  intro hsol
  obtain ⟨_, _, _, _, hβ_gt⟩ :=
    gamma_hopf_frequency_and_mu_eq (zero_lt_one.trans hα) hβ_pos hμ hω hsol
  linarith

/-- Whenever `1 < α` (`CV < 1`) and `β > sin(π / (2 α)) · cos(π / (2 α))^(-(α + 1))`, there exists
a positive critical Hopf frequency `ω > 0` with competitive critical coupling `μ := μ(α, β) < -1`
solving the Gamma Hopf eigenvalue equation `i ω = (1 / (1 - μ)) (-1 + μ (1 + i β ω)^(-α))`. -/
theorem gamma_hopf_exists_of_beta_gt {α β : ℝ} (hα : 1 < α)
    (hβ : Real.sin (Real.pi / (2 * α)) * (Real.cos (Real.pi / (2 * α))) ^ (-(α + 1)) < β) :
    ∃ ω : ℝ, 0 < ω ∧ ω = gammaCriticalFreqRHS α β ω ∧ gammaCriticalMu α β ω < -1 ∧
      Complex.I * ω = (1 / (1 - gammaCriticalMu α β ω) : ℂ) *
        (-1 + (gammaCriticalMu α β ω : ℂ) *
          (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ))) := by
  set θ₁ : ℝ := Real.pi / (2 * α)
  have hθ₁_pos : 0 < θ₁ := div_pos Real.pi_pos (by linarith)
  have hθ₁_lt : θ₁ < Real.pi / 2 := by
    dsimp only [θ₁]; rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_pos (by linarith)
  have hcos₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁_lt⟩
  have hβ_pos : 0 < β := lt_trans (mul_pos hsin₁ (Real.rpow_pos_of_pos hcos₁ _)) hβ
  set ω₁ : ℝ := Real.tan θ₁ / β
  have hω₁_pos : 0 < ω₁ := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hθ₁_pos hθ₁_lt) hβ_pos
  have hαθ₁ : α * θ₁ = Real.pi / 2 := by
    dsimp only [θ₁]; field_simp [show α ≠ 0 by linarith]
  have hat₁ : Real.arctan (β * ω₁) = θ₁ := by
    rw [show β * ω₁ = Real.tan θ₁ by dsimp only [ω₁]; field_simp [hβ_pos.ne']]
    exact Real.arctan_tan (by linarith) hθ₁_lt
  have h_at_ω₁ : ω₁ < gammaCriticalFreqRHS α β ω₁ := by
    have htan_eq : β * ω₁ = Real.sin θ₁ / Real.cos θ₁ := by
      simp only [ω₁, Real.tan_eq_sin_div_cos]; field_simp [hβ_pos.ne']
    have hsq₁ : 1 + β ^ 2 * ω₁ ^ 2 = (Real.cos θ₁) ^ (-2 : ℝ) := by
      rw [show 1 + β ^ 2 * ω₁ ^ 2 = 1 + (β * ω₁) ^ 2 by ring, htan_eq, div_pow,
        one_add_div (pow_ne_zero 2 hcos₁.ne'), Real.cos_sq_add_sin_sq,
        Real.rpow_neg hcos₁.le, Real.rpow_two, one_div]
    have hpow₁ : (1 + β ^ 2 * ω₁ ^ 2) ^ (α / 2) = (Real.cos θ₁) ^ (-α) := by
      rw [hsq₁, ← Real.rpow_mul hcos₁.le]; congr 1; ring
    rw [gammaCriticalFreqRHS_apply, hat₁, hαθ₁, Real.sin_pi_div_two, Real.cos_pi_div_two,
      hpow₁, sub_zero, one_div, ← Real.rpow_neg hcos₁.le, neg_neg]
    have hβ_mul : Real.sin θ₁ < (Real.cos θ₁) ^ (α + 1) * β := by
      have h1 := mul_lt_mul_of_pos_left hβ (Real.rpow_pos_of_pos hcos₁ (α + 1))
      have h2 : (Real.cos θ₁) ^ (α + 1) *
          (Real.sin θ₁ * (Real.cos θ₁) ^ (-(α + 1))) = Real.sin θ₁ := by
        rw [mul_left_comm, ← Real.rpow_add hcos₁, add_neg_cancel, Real.rpow_zero, mul_one]
      linarith
    simp only [ω₁, Real.tan_eq_sin_div_cos, div_div]
    rw [div_lt_iff₀ (mul_pos hcos₁ hβ_pos)]
    linarith [show (Real.cos θ₁) ^ α * (Real.cos θ₁ * β) = (Real.cos θ₁) ^ (α + 1) * β by
      rw [Real.rpow_add hcos₁, Real.rpow_one]; ring]
  let f : ℝ → ℝ := fun ω ↦ gammaCriticalFreqRHS α β ω - ω
  have hf_cont : ContinuousOn f (Set.Ici ω₁) := by
    refine ContinuousOn.sub (ContinuousOn.div ?_ (ContinuousOn.sub ?_ ?_) ?_) continuousOn_id
    · exact (Real.continuous_sin.comp
        (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))))
        |>.continuousOn
    · exact ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).rpow_const
        (fun ω ↦ Or.inl (by change 1 + β ^ 2 * ω ^ 2 ≠ 0; positivity))).continuousOn
    · exact (Real.continuous_cos.comp
        (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))))
        |>.continuousOn
    · intro ω (hω : ω₁ ≤ ω)
      have hbase : 1 < 1 + β ^ 2 * ω ^ 2 := by
        nlinarith [sq_pos_of_pos hβ_pos, sq_pos_of_pos (lt_of_lt_of_le hω₁_pos hω)]
      linarith [Real.one_lt_rpow hbase (by linarith : 0 < α / 2),
        Real.cos_le_one (α * Real.arctan (β * ω))]
  have h_upper : ∃ ω₂ : ℝ, ω₁ < ω₂ ∧ f ω₂ ≤ 0 ∧
      (∀ ω : ℝ, ω₁ < ω → ω ≤ ω₂ → α * Real.arctan (β * ω) ≤ Real.pi) := by
    by_cases hα2 : 2 < α
    · set θ₂ : ℝ := Real.pi / α
      have hθ₂_lt : θ₂ < Real.pi / 2 := by
        dsimp only [θ₂]; rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
      set ω₂ : ℝ := Real.tan θ₂ / β
      have hω₁_lt_ω₂ : ω₁ < ω₂ := by
        refine div_lt_div_of_pos_right
          (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ₁_pos.le hθ₂_lt ?_) hβ_pos
        dsimp only [θ₁, θ₂]
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith [Real.pi_pos]
      have hat₂ : Real.arctan (β * ω₂) = θ₂ := by
        rw [show β * ω₂ = Real.tan θ₂ by dsimp only [ω₂]; field_simp [hβ_pos.ne']]
        exact Real.arctan_tan (by linarith [div_pos Real.pi_pos (by linarith : 0 < α)]) hθ₂_lt
      have hαθ₂ : α * θ₂ = Real.pi := by dsimp only [θ₂]; field_simp [show α ≠ 0 by linarith]
      refine ⟨ω₂, hω₁_lt_ω₂, ?_, fun ω _ hω₂ ↦ ?_⟩
      · simp only [f, gammaCriticalFreqRHS_apply, hat₂, hαθ₂, Real.sin_pi, zero_div, zero_sub]
        linarith [lt_trans hω₁_pos hω₁_lt_ω₂]
      · rw [← hαθ₂, ← hat₂]
        exact mul_le_mul_of_nonneg_left
          (Real.arctan_le_arctan_iff.mpr (mul_le_mul_of_nonneg_left hω₂ hβ_pos.le)) (by linarith)
    · push Not at hα2
      set ω₂ : ℝ := max (ω₁ + 1) (max 1 ((2 : ℝ) ^ (1 / α) / β))
      have hω₁_lt_ω₂ : ω₁ < ω₂ := lt_of_lt_of_le (lt_add_one ω₁) (le_max_left _ _)
      have hβω₂ : (2 : ℝ) ^ (1 / α) ≤ β * ω₂ := by
        have hle : (2 : ℝ) ^ (1 / α) / β ≤ ω₂ := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith [(div_le_iff₀ hβ_pos).mp hle, mul_comm ω₂ β]
      have hpow₂ : (2 : ℝ) ≤ (1 + β ^ 2 * ω₂ ^ 2) ^ (α / 2) := by
        have h1 : ((2 : ℝ) ^ (1 / α)) ^ 2 ≤ (β * ω₂) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos (Real.rpow_pos_of_pos two_pos _),
            abs_of_pos (mul_pos hβ_pos (lt_trans hω₁_pos hω₁_lt_ω₂))]
          exact hβω₂)
        have h2 : ((2 : ℝ) ^ (1 / α)) ^ 2 = (2 : ℝ) ^ (2 / α) := by
          rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; congr 1; ring
        have hsq : (2 : ℝ) ^ (2 / α) ≤ 1 + β ^ 2 * ω₂ ^ 2 := by
          linarith [show (β * ω₂) ^ 2 = β ^ 2 * ω₂ ^ 2 by ring]
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul zero_le_two,
              show 2 / α * (α / 2) = 1 by field_simp [show α ≠ 0 by linarith], Real.rpow_one]
          _ ≤ (1 + β ^ 2 * ω₂ ^ 2) ^ (α / 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hsq (by linarith)
      refine ⟨ω₂, hω₁_lt_ω₂, ?_, fun ω hω₁ _ ↦ ?_⟩
      · simp only [f, gammaCriticalFreqRHS_apply]
        have hden : (1 : ℝ) ≤
            (1 + β ^ 2 * ω₂ ^ 2) ^ (α / 2) - Real.cos (α * Real.arctan (β * ω₂)) := by
          linarith [Real.cos_le_one (α * Real.arctan (β * ω₂))]
        have hquot : Real.sin (α * Real.arctan (β * ω₂)) /
            ((1 + β ^ 2 * ω₂ ^ 2) ^ (α / 2) - Real.cos (α * Real.arctan (β * ω₂))) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith [Real.sin_le_one (α * Real.arctan (β * ω₂))])
        have hω₂_ge : 1 ≤ ω₂ := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      · calc
          α * Real.arctan (β * ω) ≤ 2 * Real.arctan (β * ω) :=
            mul_le_mul_of_nonneg_right hα2 (Real.arctan_nonneg.mpr
              (mul_nonneg hβ_pos.le (lt_trans hω₁_pos hω₁).le))
          _ ≤ 2 * (Real.pi / 2) := by linarith [Real.arctan_lt_pi_div_two (β * ω)]
          _ = Real.pi := by ring
  obtain ⟨ω₂, hω₁_lt_ω₂, hf₂, hϕ_upper⟩ := h_upper
  obtain ⟨ω, hω_mem, hω_root⟩ := intermediate_value_Icc' hω₁_lt_ω₂.le
    (hf_cont.mono Set.Icc_subset_Ici_self) ⟨hf₂, sub_nonneg.mpr h_at_ω₁.le⟩
  have hω_gt : ω₁ < ω := lt_of_le_of_ne hω_mem.1 (by rintro rfl; linarith [sub_pos.mpr h_at_ω₁])
  have hϕ_gt : Real.pi / 2 < α * Real.arctan (β * ω) := by
    rw [← hαθ₁, ← hat₁]
    exact mul_lt_mul_of_pos_left
      (Real.arctan_lt_arctan_iff.mpr (mul_lt_mul_of_pos_left hω_gt hβ_pos)) (by linarith)
  have hcos_neg : Real.cos (α * Real.arctan (β * ω)) < 0 := by
    rcases eq_or_lt_of_le (hϕ_upper ω hω_gt hω_mem.2) with hpi | hlt
    · simp [hpi]
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt hϕ_gt (by linarith)
  have hω_pos : 0 < ω := lt_trans hω₁_pos hω_gt
  have hbase : 1 < 1 + β ^ 2 * ω ^ 2 := by nlinarith [sq_pos_of_pos hβ_pos, sq_pos_of_pos hω_pos]
  have hω_eq : ω = gammaCriticalFreqRHS α β ω := (sub_eq_zero.mp hω_root).symm
  have hμ_lt : gammaCriticalMu α β ω < -1 := by
    rw [gammaCriticalMu_apply, div_lt_iff_of_neg hcos_neg]
    linarith [Real.one_lt_rpow hbase (by linarith : 0 < α / 2),
      Real.neg_one_le_cos (α * Real.arctan (β * ω))]
  have hsol :
      Complex.I * ω = (1 / (1 - gammaCriticalMu α β ω) : ℂ) *
        (-1 + (gammaCriticalMu α β ω : ℂ) *
          (1 + (β : ℂ) * (Complex.I * ω)) ^ (-(α : ℂ))) := by
    rw [gamma_hopf_real_imag_iff (by linarith : gammaCriticalMu α β ω < 1)]
    set R : ℝ := (1 + β ^ 2 * ω ^ 2) ^ (α / 2)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
    have hR_inv : (1 + β ^ 2 * ω ^ 2) ^ (-(α / 2)) = R⁻¹ :=
      Real.rpow_neg (by positivity) (α / 2)
    rw [hR_inv, gammaCriticalMu_apply]
    change R / Real.cos (α * Real.arctan (β * ω)) * R⁻¹ * Real.cos (α * Real.arctan (β * ω)) = 1 ∧
      1 / (1 - R / Real.cos (α * Real.arctan (β * ω))) *
        (R / Real.cos (α * Real.arctan (β * ω))) * R⁻¹ * Real.sin (α * Real.arctan (β * ω)) = -ω
    set ϕ : ℝ := α * Real.arctan (β * ω)
    have hden_pos : 0 < R - Real.cos ϕ := by
      linarith [Real.one_lt_rpow hbase (by linarith : 0 < α / 2), Real.cos_le_one ϕ]
    refine ⟨by field_simp [hR_pos.ne', hcos_neg.ne], ?_⟩
    have hlhs : 1 / (1 - R / Real.cos ϕ) * (R / Real.cos ϕ) * R⁻¹ * Real.sin ϕ =
        -(Real.sin ϕ / (R - Real.cos ϕ)) := by
      field_simp [hR_pos.ne', hcos_neg.ne, hden_pos.ne',
        (show Real.cos ϕ - R ≠ 0 by linarith)]
      ring
    rw [hlhs]
    exact neg_inj.mpr hω_eq.symm
  exact ⟨ω, hω_pos, hω_eq, hμ_lt, hsol⟩

/-! ### Exponential kernel (`α = 1`): stability and overdamped/underdamped boundary -/

/-- For an exponential memory kernel (`α = 1`, scale `τ̄ > 0`), the eigenvalue equation
`λ = (1 - μ)⁻¹ (-1 + μ / (1 + λ τ̄))` is equivalent to the quadratic equation
`τ̄ λ² + (1 + τ̄ / (1 - μ)) λ + 1 = 0`. -/
theorem exp_kernel_eigenvalue_quad_iff {τBar μ : ℝ} (hμ : μ < 1) {lam : ℂ}
    (hdenom : 1 + lam * (τBar : ℂ) ≠ 0) :
    lam = (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) / (1 + lam * (τBar : ℂ))) ↔
      (τBar : ℂ) * lam ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam + 1 = 0 := by
  have h1μ : (1 - (μ : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ.ne')
  constructor
  · intro h
    have h' := congr_arg (fun z : ℂ ↦ (1 - (μ : ℂ)) * (1 + lam * (τBar : ℂ)) * z) h
    field_simp [h1μ, hdenom] at h'
    have h'' : (1 - (μ : ℂ)) *
        ((τBar : ℂ) * lam ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam + 1) = 0 := by
      field_simp [h1μ]; linear_combination h'
    exact (mul_eq_zero.mp h'').resolve_left h1μ
  · intro h
    have h1 : (1 - (μ : ℂ)) * ((τBar : ℂ) * lam ^ 2 +
        (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam + 1) =
        (1 - (μ : ℂ)) * (τBar : ℂ) * lam ^ 2 + ((1 - (μ : ℂ)) + (τBar : ℂ)) * lam +
          (1 - (μ : ℂ)) := by field_simp [h1μ]
    have h2 : (1 - (μ : ℂ)) * (1 + lam * (τBar : ℂ)) *
        (lam - (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) / (1 + lam * (τBar : ℂ)))) =
        (1 - (μ : ℂ)) * (τBar : ℂ) * lam ^ 2 + ((1 - (μ : ℂ)) + (τBar : ℂ)) * lam +
          (1 - (μ : ℂ)) := by field_simp [h1μ, hdenom]; ring
    have hprod : (1 - (μ : ℂ)) * (1 + lam * (τBar : ℂ)) *
        (lam - (1 / (1 - μ) : ℂ) * (-1 + (μ : ℂ) / (1 + lam * (τBar : ℂ)))) = 0 := by
      rw [h2, ← h1, h, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h1μ hdenom))

/-- Every root `λ` of the exponential-kernel quadratic characteristic equation with `τ̄ > 0` and
`μ < 1` has strictly negative real part (`Re(λ) < 0`), ruling out any Hopf bifurcation. -/
theorem exp_kernel_eigenvalue_re_neg {τBar μ : ℝ} (hτ : 0 < τBar) (hμ : μ < 1) {lam : ℂ}
    (hquad : (τBar : ℂ) * lam ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam + 1 = 0) :
    lam.re < 0 := by
  set b : ℝ := 1 + (1 / (1 - μ)) * τBar
  have hb : 0 < b := by have : 0 < 1 - μ := sub_pos.mpr hμ; positivity
  have hquad' : (τBar : ℂ) * lam ^ 2 + (b : ℂ) * lam + 1 = 0 := by simpa [b] using hquad
  have hre := congr_arg Complex.re hquad'
  have him := congr_arg Complex.im hquad'
  simp only [sq, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re, zero_re,
    add_im, mul_im, one_im, zero_im] at hre him
  by_cases h_im : lam.im = 0
  · rw [h_im] at hre; nlinarith [sq_nonneg lam.re]
  · have hlin : τBar * (lam.re * 2) + b = 0 :=
      (mul_eq_zero.mp (by linarith : lam.im * (τBar * (lam.re * 2) + b) = 0)).resolve_left h_im
    nlinarith

/-- Critical boundary polynomial `1 - 2 μ + μ² - 2 τ̄ + 6 μ τ̄ - 4 μ² τ̄ + τ̄²` separating
overdamped and underdamped relaxation for an exponential memory kernel. -/
@[expose] def expDiscriminantPoly (μ τBar : ℝ) : ℝ :=
  1 - 2 * μ + μ ^ 2 - 2 * τBar + 6 * μ * τBar - 4 * μ ^ 2 * τBar + τBar ^ 2

@[simp]
lemma expDiscriminantPoly_apply (μ τBar : ℝ) :
    expDiscriminantPoly μ τBar =
      1 - 2 * μ + μ ^ 2 - 2 * τBar + 6 * μ * τBar - 4 * μ ^ 2 * τBar + τBar ^ 2 :=
  rfl

/-- Discriminant characterization of the overdamped (`Δ > 0`, two distinct negative real roots) and
underdamped (`Δ < 0`, two non-real complex conjugate roots with negative real part) relaxation
regimes for the exponential kernel, separated by `expDiscriminantPoly μ τ̄ = 0`. -/
theorem exp_kernel_discriminant_boundary {τBar μ : ℝ} (hτ : 0 < τBar) (hμ : μ < 1) :
    let Δ := (1 + τBar / (1 - μ)) ^ 2 - 4 * τBar
    (1 - μ) ^ 2 * Δ = expDiscriminantPoly μ τBar ∧
      (Δ = 0 ↔ expDiscriminantPoly μ τBar = 0) ∧
      (0 < Δ → ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧
        (τBar : ℂ) * (r₁ : ℂ) ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * (r₁ : ℂ) + 1 = 0 ∧
        (τBar : ℂ) * (r₂ : ℂ) ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * (r₂ : ℂ) + 1 = 0) ∧
      (Δ < 0 → ∃ lam₁ lam₂ : ℂ, lam₁.im ≠ 0 ∧ lam₂ = star lam₁ ∧
        lam₁.re < 0 ∧ lam₂.re < 0 ∧
        (τBar : ℂ) * lam₁ ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam₁ + 1 = 0 ∧
        (τBar : ℂ) * lam₂ ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam₂ + 1 = 0) := by
  intro Δ
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.ne'
  set b : ℝ := 1 + τBar / (1 - μ)
  have hb_pos : 0 < b := by have : 0 < 1 - μ := sub_pos.mpr hμ; positivity
  have hpoly : (1 - μ) ^ 2 * Δ = expDiscriminantPoly μ τBar := by
    simp only [Δ, expDiscriminantPoly_apply]; field_simp [h1μ]; ring
  refine ⟨hpoly, ⟨fun h ↦ by rw [← hpoly, h, mul_zero],
    fun h ↦ (mul_eq_zero.mp (by rwa [hpoly])).resolve_left (pow_ne_zero 2 h1μ)⟩, ?_, ?_⟩
  · intro hΔ
    set s : ℝ := Real.sqrt Δ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
    have hs_lt_b : s < b := by
      have hsq_lt : s ^ 2 < b ^ 2 := by rw [hs_sq]; simp only [Δ, b]; linarith
      nlinarith
    have hroot : ∀ s' : ℝ, s' ^ 2 = Δ →
        (τBar : ℂ) * (((-b + s') / (2 * τBar) : ℝ) : ℂ) ^ 2 +
          (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * (((-b + s') / (2 * τBar) : ℝ) : ℂ) + 1 = 0 := by
      intro s' hs'
      norm_cast
      have hreal : τBar * ((-b + s') / (2 * τBar)) ^ 2 + b * ((-b + s') / (2 * τBar)) + 1 = 0 := by
        have hΔ' : b ^ 2 - 4 * τBar = s' ^ 2 := hs'.symm
        field_simp [hτ.ne']; linear_combination -hΔ'
      simpa [b, one_div, div_eq_inv_mul] using hreal
    exact ⟨(-b - s) / (2 * τBar), (-b + s) / (2 * τBar),
      div_lt_div_of_pos_right (by linarith) (by linarith),
      div_neg_of_neg_of_pos (by linarith) (by linarith),
      by simpa [sub_eq_add_neg] using hroot (-s) (by simpa using hs_sq),
      hroot s hs_sq⟩
  · intro hΔ
    set s : ℝ := Real.sqrt (-Δ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
    have hs_sq : s ^ 2 = -Δ := Real.sq_sqrt (neg_pos.mpr hΔ).le
    set σ₀ : ℝ := -b / (2 * τBar)
    set ω₀ : ℝ := s / (2 * τBar)
    have hσ₀ : σ₀ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hb_pos) (by linarith)
    have hω₀ : 0 < ω₀ := div_pos hs_pos (by linarith)
    set lam₁ : ℂ := (σ₀ : ℂ) + (ω₀ : ℂ) * Complex.I
    set lam₂ : ℂ := star lam₁
    have hroot1 : (τBar : ℂ) * lam₁ ^ 2 + (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) * lam₁ + 1 = 0 := by
      rw [show (1 + (1 / (1 - μ) : ℂ) * (τBar : ℂ)) = (b : ℂ) by simp [b, div_eq_inv_mul],
        Complex.ext_iff]
      simp only [lam₁, sq, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero,
        zero_add, add_zero, one_re, zero_re, add_im, mul_im, one_im, zero_im]
      have hΔ' : b ^ 2 - 4 * τBar = -s ^ 2 := by linarith
      refine ⟨?_, ?_⟩
      · simp only [σ₀, ω₀]; field_simp [hτ.ne']; linear_combination -hΔ'
      · simp only [σ₀, ω₀]; field_simp [hτ.ne']; ring
    exact ⟨lam₁, lam₂, by simp [lam₁, hω₀.ne'], rfl, by simp [lam₁, hσ₀],
      by simp [lam₂, lam₁, hσ₀], hroot1, by simpa [lam₂] using congr_arg star hroot1⟩

end Papers.arxiv_2503_21551
