module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.ParabolicSPDE.BesselCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Dimensional Bessel Kernel and Profile Function

Formalization of the two-dimensional Bessel resolvent kernel `B_α = (-Δ + α)⁻¹` on `ℝ²` via
`ProbabilityTheory.shiftedBesselKernel α 2`, the radial profile function `g_α`, the concave
profile `Ψ_α(ρ) = -g_α(√ρ)`, the inverse profile `g_α⁻¹`, the Macdonald Bessel identity
`g₁(r) = r K₁(r)`, and the gradient identity `∇ B_α(z) = -(g_α(‖z‖) / (2π ‖z‖²)) • z` together
with `L¹(ℝ²)` integrability of `B_α` and `∇ B_α`, using standard Lean axioms.

## Main declarations

* `besselKernel2D`, `besselKernel2D_eq_heatKernel_integral`, `besselKernel2D_eq_explicit`,
  `besselKernel2D_nonneg`, `besselKernel2D_neg`, `integrable_besselKernel2D`,
  `integral_besselKernel2D`: two-dimensional Bessel kernel `B_α`, heat-kernel Laplace
  representation, explicit formula, nonnegativity, parity, `L¹(ℝ²)` integrability, and mass `α⁻¹`.
* `gProfile`, `gProfile_scaling`, `gProfile_pos`, `gProfile_le_one`, `strictAntiOn_gProfile`,
  `continuous_gProfile`, `tendsto_gProfile_atTop`, `bijOn_gProfile`,
  `gProfile_one_eq_mul_besselK`: profile function `g_α`, bijection `[0, ∞) → (0, 1]`, and exact
  Macdonald identity `g₁(r) = r K₁(r)`.
* `psiProfile`, `psiProfile_eq_neg_integral`, `convexOn_gProfile_sqrt`, `concaveOn_psiProfile`,
  `strictMonoOn_psiProfile`, `continuousOn_psiProfile`: concave profile `Ψ_α(ρ) = -g_α(√ρ)`.
* `gProfileInv`, `gProfileInv_nonneg`, `gProfileInv_pos`, `gProfile_gProfileInv`,
  `gProfileInv_gProfile`, `gProfileInv_one`, `gProfileInv_scaling`, `strictAntiOn_gProfileInv`,
  `continuousOn_gProfileInv`, `tendsto_gProfileInv_atTop`: inverse profile `g_α⁻¹` on `(0, 1]`.
* `hasGradientAt_besselKernel2D`, `gradient_besselKernel2D`, `gradient_besselKernel2D_neg`,
  `integral_exp_neg_mul_gradient_heatKernel`, `integrable_gradient_besselKernel2D`: gradient
  identity `∇ B_α(z) = -(g_α(‖z‖) / (2π ‖z‖²)) • z` and `L¹(ℝ²)` integrability of `∇ B_α`.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - `\label{besselkern}` (Section 1.1): `besselKernel2D` and its `L¹(ℝ²)` integral `α⁻¹`.
  - `\label{galphafn}`, `\label{defgalpha}` (Sections 1.1, 2.2): `gProfile` API and
    `gProfile_one_eq_mul_besselK`.
  - Section 2.2 (`\Psi_\alpha`, `g_\alpha^{-1}`): `psiProfile` and `gProfileInv` APIs.
  - `\label{linkbesselgalpha}` (Section 1.1): `hasGradientAt_besselKernel2D`,
    `gradient_besselKernel2D`, `integrable_gradient_besselKernel2D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open scoped Topology

/-! ### Two-dimensional Bessel kernel `besselKernel2D` -/

/-- The two-dimensional Bessel kernel `B_α(z) = G_2^{(α)}(z)`, instantiated from
`ProbabilityTheory.shiftedBesselKernel`. -/
def besselKernel2D (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ProbabilityTheory.shiftedBesselKernel α 2 z

/-- Unfolds `besselKernel2D` to `ProbabilityTheory.shiftedBesselKernel α 2`. -/
theorem besselKernel2D_def (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    besselKernel2D α z = ProbabilityTheory.shiftedBesselKernel α 2 z := by rfl

/-- Laplace transform representation `B_α(z) = ∫_{0}^{∞} e^{-α t} K_t(z) dt`. -/
theorem besselKernel2D_eq_heatKernel_integral (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    besselKernel2D α z = ∫ t in Ioi (0 : ℝ), exp (-α * t) * TauCeti.heatKernel t z := by
  rw [besselKernel2D_def, ProbabilityTheory.shiftedBesselKernel_def,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, inv_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [sub_self, rpow_zero, one_mul, show -(α * t) = -α * t by ring]

private lemma heatKernel_finTwo_eq (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatKernel t z = (4 * π * t)⁻¹ * exp (-(‖z‖ ^ 2) / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]

/-- Explicit integral formula for the two-dimensional Bessel kernel:
`B_α(z) = (1 / (4π)) ∫_{0}^{∞} t⁻¹ exp(-‖z‖² / (4t)) exp(-α t) dt`. -/
theorem besselKernel2D_eq_explicit (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    besselKernel2D α z =
      (1 / (4 * π)) *
        ∫ t in Ioi (0 : ℝ), t⁻¹ * exp (-(‖z‖ ^ 2) / (4 * t)) * exp (-α * t) := by
  rw [besselKernel2D_eq_heatKernel_integral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [heatKernel_finTwo_eq t z]; field_simp [pi_pos.ne', ht.ne']

/-- The two-dimensional Bessel kernel is everywhere nonnegative. -/
theorem besselKernel2D_nonneg (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ besselKernel2D α z :=
  ProbabilityTheory.shiftedBesselKernel_nonneg α two_pos z

/-- The two-dimensional Bessel kernel is even: `B_α(-z) = B_α(z)`. -/
@[simp]
theorem besselKernel2D_neg (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    besselKernel2D α (-z) = besselKernel2D α z :=
  ProbabilityTheory.shiftedBesselKernel_neg α 2 z

/-- For `α > 0`, the two-dimensional Bessel kernel `B_α` is integrable on `ℝ²`. -/
theorem integrable_besselKernel2D {α : ℝ} (hα : 0 < α) :
    Integrable (besselKernel2D α) :=
  ProbabilityTheory.integrable_shiftedBesselKernel hα two_pos

/-- For `α > 0`, the two-dimensional Bessel kernel `B_α` has total integral `α⁻¹` over `ℝ²`. -/
theorem integral_besselKernel2D {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin 2), besselKernel2D α z = α⁻¹ := by
  have h := ProbabilityTheory.integral_shiftedBesselKernel (E := EuclideanSpace ℝ (Fin 2))
    hα two_pos
  rwa [show -(2 / 2 : ℝ) = -1 by norm_num, rpow_neg_one] at h

/-! ### The radial profile function `gProfile` and Macdonald's identity -/

/-- The radial profile function `g_α(r) = ∫_{0}^{∞} exp(-(α r²) / (4s)) exp(-s) ds`. -/
def gProfile (α r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), exp (-(α * r ^ 2) / (4 * s)) * exp (-s)

/-- Unfolds `gProfile` to its defining improper integral on `(0, ∞)`. -/
theorem gProfile_def (α r : ℝ) :
    gProfile α r = ∫ s in Ioi (0 : ℝ), exp (-(α * r ^ 2) / (4 * s)) * exp (-s) := by rfl

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun s : ℝ ↦ exp (-s)) (Ioi 0) := by
  simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0

private lemma gProfile_integrand_le {α r s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    exp (-(α * r ^ 2) / (4 * s)) * exp (-s) ≤ exp (-s) :=
  mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hα (sq_nonneg r))) (by positivity)))

private lemma norm_gProfile_integrand_le {α r s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    ‖exp (-(α * r ^ 2) / (4 * s)) * exp (-s)‖ ≤ exp (-s) := by
  rw [norm_of_nonneg (by positivity)]; exact gProfile_integrand_le hα hs

private lemma integrableOn_gProfile_integrand {α : ℝ} (hα : 0 ≤ α) (r : ℝ) :
    IntegrableOn (fun s : ℝ ↦ exp (-(α * r ^ 2) / (4 * s)) * exp (-s)) (Ioi 0) :=
  integrableOn_exp_neg_Ioi_zero.mono' (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs ↦ norm_gProfile_integrand_le hα hs)

/-- At `α = 0`, the profile function is identically `1`. -/
@[simp]
theorem gProfile_zero_alpha (r : ℝ) : gProfile 0 r = 1 := by
  simp only [gProfile_def, zero_mul, neg_zero, zero_div, exp_zero, one_mul,
    integral_exp_neg_Ioi_zero]

/-- At `r = 0`, the profile function takes the value `1` for every `α`. -/
@[simp]
theorem gProfile_zero_arg (α : ℝ) : gProfile α 0 = 1 := by
  simp only [gProfile_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    neg_zero, zero_div, exp_zero, one_mul, integral_exp_neg_Ioi_zero]

/-- The profile function is even in its radial argument: `g_α(-r) = g_α(r)`. -/
@[simp]
theorem gProfile_neg_arg (α r : ℝ) : gProfile α (-r) = gProfile α r := by
  simp only [gProfile_def, neg_sq]

/-- Scaling invariance of the profile function: `g_α(r) = g₁(√α · r)` for `α ≥ 0`. -/
theorem gProfile_scaling {α : ℝ} (hα : 0 ≤ α) (r : ℝ) :
    gProfile α r = gProfile 1 (√α * r) := by
  simp only [gProfile_def, one_mul, mul_pow, sq_sqrt hα]

/-- For `α ≥ 0`, the profile function is strictly positive everywhere. -/
theorem gProfile_pos {α : ℝ} (hα : 0 ≤ α) (r : ℝ) : 0 < gProfile α r := by
  rw [gProfile_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [inter_eq_right.mpr fun _ _ ↦ (mul_pos (exp_pos _) (exp_pos _)).ne']; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _ using by positivity
  · exact integrableOn_gProfile_integrand hα r

/-- For `α ≥ 0`, the profile function is bounded above by `1`. -/
theorem gProfile_le_one {α : ℝ} (hα : 0 ≤ α) (r : ℝ) : gProfile α r ≤ 1 := by
  rw [gProfile_def, ← integral_exp_neg_Ioi_zero]
  exact setIntegral_mono_on (integrableOn_gProfile_integrand hα r)
    integrableOn_exp_neg_Ioi_zero measurableSet_Ioi fun _ hs ↦ gProfile_integrand_le hα hs

/-- For `α > 0`, the profile function `g_α` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_gProfile {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (gProfile α) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < exp (-(α * r₁ ^ 2) / (4 * s)) * exp (-s) -
      exp (-(α * r₂ ^ 2) / (4 * s)) * exp (-s) := fun s (hs : 0 < s) ↦
    sub_pos.mpr (mul_lt_mul_of_pos_right
      (exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) (by positivity))) (exp_pos _))
  have hint : 0 < gProfile α r₁ - gProfile α r₂ := by
    rw [gProfile_def, gProfile_def, ← integral_sub (integrableOn_gProfile_integrand hα.le r₁)
      (integrableOn_gProfile_integrand hα.le r₂), setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [inter_eq_right.mpr fun s hs ↦ (hpos s hs).ne']; simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hpos s hs).le
    · exact (integrableOn_gProfile_integrand hα.le r₁).sub
        (integrableOn_gProfile_integrand hα.le r₂)
  linarith

/-- For `α ≥ 0`, the profile function `g_α` is continuous on `ℝ`. -/
theorem continuous_gProfile {α : ℝ} (hα : 0 ≤ α) : Continuous (gProfile α) :=
  continuous_of_dominated (bound := fun s : ℝ ↦ exp (-s))
    (fun r ↦ (integrableOn_gProfile_integrand hα r).aestronglyMeasurable)
    (fun _ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun _ hs ↦ norm_gProfile_integrand_le hα hs)
    integrableOn_exp_neg_Ioi_zero
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by fun_prop)

/-- For `α > 0`, `g_α(r) → 0` as `r → +∞`. -/
theorem tendsto_gProfile_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (gProfile α) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _s in Ioi (0 : ℝ), (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ exp (-s))
    (Eventually.of_forall fun r ↦ (integrableOn_gProfile_integrand hα.le r).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (ae_restrict_mem measurableSet_Ioi).mono
      fun _ hs ↦ norm_gProfile_integrand_le hα.le hs)
    integrableOn_exp_neg_Ioi_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hexp : Tendsto (fun r : ℝ ↦ exp (-(α * r ^ 2) / (4 * s))) atTop (𝓝 0) := by
    rw [show (fun r : ℝ ↦ exp (-(α * r ^ 2) / (4 * s))) =
        fun r ↦ exp (-((α / (4 * s)) * r ^ 2)) from funext fun r ↦ by congr 1; ring]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (by positivity)))
  simpa using hexp.mul_const (exp (-s))

/-- For `α > 0`, `g_α` maps `[0, ∞)` bijectively onto `(0, 1]`. -/
theorem bijOn_gProfile {α : ℝ} (hα : 0 < α) :
    BijOn (gProfile α) (Ici 0) (Ioc 0 1) := by
  refine ⟨fun r _ ↦ ⟨gProfile_pos hα.le r, gProfile_le_one hα.le r⟩,
    (strictAntiOn_gProfile hα).injOn, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.2 with rfl | hylt
  · exact ⟨0, self_mem_Ici, gProfile_zero_arg α⟩
  · obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_gProfile_atTop hα).eventually (Iio_mem_nhds hy.1))
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' (le_max_right R 0)
      (continuous_gProfile hα.le).continuousOn
      ⟨(hR (max R 0) (le_max_left R 0)).le, by rw [gProfile_zero_arg]; exact hylt.le⟩
    exact ⟨r, hr.1, hgr⟩

/-- Exact Macdonald modified Bessel identity: `g₁(r) = r K₁(r)` for every `r > 0`. -/
theorem gProfile_one_eq_mul_besselK {r : ℝ} (hr : 0 < r) :
    gProfile 1 r = r * besselK 1 r := by
  rw [besselK_eq_basset_integral 1 hr, gProfile_def]
  have hscale := integral_comp_mul_left_Ioi'
    (fun s : ℝ ↦ exp (-(1 * r ^ 2) / (4 * s)) * exp (-s)) 0 (half_pos hr)
  rw [mul_zero, smul_eq_mul] at hscale
  rw [← hscale, ← mul_assoc, mul_one_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [sub_self, rpow_zero, one_mul, one_mul, ← exp_add]
  apply congrArg exp; field_simp [hr.ne', hu.ne']; ring

/-! ### The concave profile function `psiProfile` -/

/-- The concave profile function `Ψ_α(ρ) = -g_α(√ρ)` used in the Keller–Segel virial
inequality. -/
def psiProfile (α ρ : ℝ) : ℝ :=
  -gProfile α (√ρ)

/-- Unfolds `psiProfile` to `-gProfile α (√ρ)`. -/
theorem psiProfile_def (α ρ : ℝ) : psiProfile α ρ = -gProfile α (√ρ) := by rfl

/-- At `α = 0`, `Ψ₀(ρ) = -1` for every `ρ`. -/
@[simp]
theorem psiProfile_zero_alpha (ρ : ℝ) : psiProfile 0 ρ = -1 := by
  simp [psiProfile_def]

/-- At `ρ = 0`, `Ψ_α(0) = -1` for every `α`. -/
@[simp]
theorem psiProfile_zero_arg (α : ℝ) : psiProfile α 0 = -1 := by
  simp [psiProfile_def]

/-- For `ρ ≥ 0`, `Ψ_α(ρ) = -∫_{0}^{∞} e^{-s} e^{-(α ρ)/(4s)} ds`. -/
theorem psiProfile_eq_neg_integral {α ρ : ℝ} (hρ : 0 ≤ ρ) :
    psiProfile α ρ = -∫ s in Ioi (0 : ℝ), exp (-s) * exp (-(α * ρ) / (4 * s)) := by
  rw [psiProfile_def, gProfile_def, sq_sqrt hρ]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- For `α ≥ 0`, the composed map `ρ ↦ g_α(√ρ)` is convex on `[0, ∞)`. -/
theorem convexOn_gProfile_sqrt {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (Ici 0) (fun ρ ↦ gProfile α (√ρ)) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ))
      (fun ρ ↦ ∫ s in Ioi (0 : ℝ), exp (-(α * ρ) / (4 * s)) * exp (-s)) := by
    refine integral_convexOn_of_integrand_ae (convex_Ici (0 : ℝ)) ?_ fun ρ (hρ : 0 ≤ ρ) ↦ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [show (fun ρ : ℝ ↦ exp (-(α * ρ) / (4 * s)) * exp (-s)) =
          fun ρ : ℝ ↦ exp (-s) • exp (-(α / (4 * s)) * ρ) from
            funext fun ρ ↦ by rw [smul_eq_mul, mul_comm]; congr 2; ring]
      exact ((convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-(α / (4 * s))))).subset
        (subset_univ _) (convex_Ici 0)).smul (exp_pos _).le
    · have hint := integrableOn_gProfile_integrand hα (√ρ)
      rwa [sq_sqrt hρ] at hint
  exact hconv.congr fun ρ (hρ : 0 ≤ ρ) ↦ by simp only [gProfile_def, sq_sqrt hρ]

/-- For `α ≥ 0`, `Ψ_α` is concave on `[0, ∞)`. -/
theorem concaveOn_psiProfile {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Ici 0) (psiProfile α) :=
  (convexOn_gProfile_sqrt hα).neg

/-- For `α > 0`, `Ψ_α` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_psiProfile {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (psiProfile α) (Ici 0) := fun ρ₁ hρ₁ ρ₂ _ hlt ↦ by
  simp only [psiProfile_def, neg_lt_neg_iff]
  exact strictAntiOn_gProfile hα (sqrt_nonneg ρ₁) (sqrt_nonneg ρ₂) (sqrt_lt_sqrt hρ₁ hlt)

/-- For `α ≥ 0`, `Ψ_α` is continuous on `[0, ∞)`. -/
theorem continuousOn_psiProfile {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (psiProfile α) (Ici 0) :=
  ((continuous_gProfile hα).comp continuous_sqrt).neg.continuousOn

/-! ### The inverse profile function `gProfileInv` -/

/-- The inverse profile function `g_α⁻¹ : (0, 1] → [0, ∞)` of `g_α` on `[0, ∞)`. -/
def gProfileInv (α y : ℝ) : ℝ :=
  Function.invFunOn (gProfile α) (Ici 0) y

/-- Unfolds `gProfileInv` to `Function.invFunOn (gProfile α) (Ici 0)`. -/
theorem gProfileInv_def (α y : ℝ) :
    gProfileInv α y = Function.invFunOn (gProfile α) (Ici 0) y := by rfl

/-- For `α > 0` and `y ∈ (0, 1]`, `g_α⁻¹(y) ≥ 0`. -/
theorem gProfileInv_nonneg {α y : ℝ} (hα : 0 < α) (hy : y ∈ Ioc 0 1) :
    0 ≤ gProfileInv α y :=
  Function.invFunOn_mem ((bijOn_gProfile hα).surjOn hy)

/-- Right inverse identity: `g_α(g_α⁻¹(y)) = y` for `α > 0` and `y ∈ (0, 1]`. -/
theorem gProfile_gProfileInv {α y : ℝ} (hα : 0 < α) (hy : y ∈ Ioc 0 1) :
    gProfile α (gProfileInv α y) = y :=
  Function.invFunOn_eq ((bijOn_gProfile hα).surjOn hy)

/-- Left inverse identity: `g_α⁻¹(g_α(r)) = r` for `α > 0` and `r ≥ 0`. -/
theorem gProfileInv_gProfile {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    gProfileInv α (gProfile α r) = r := by
  have hy : gProfile α r ∈ Ioc 0 1 := (bijOn_gProfile hα).mapsTo hr
  exact (bijOn_gProfile hα).injOn (gProfileInv_nonneg hα hy) hr (gProfile_gProfileInv hα hy)

/-- For `α > 0`, `g_α⁻¹(1) = 0`. -/
@[simp]
theorem gProfileInv_one {α : ℝ} (hα : 0 < α) : gProfileInv α 1 = 0 := by
  rw [← gProfile_zero_arg α, gProfileInv_gProfile hα le_rfl]

/-- For `α > 0` and `y ∈ (0, 1)`, `g_α⁻¹(y) > 0`. -/
theorem gProfileInv_pos {α y : ℝ} (hα : 0 < α) (hy : y ∈ Ioo 0 1) :
    0 < gProfileInv α y :=
  lt_of_le_of_ne (gProfileInv_nonneg hα ⟨hy.1, hy.2.le⟩) fun hzero ↦
    hy.2.ne (by rw [← gProfile_gProfileInv hα ⟨hy.1, hy.2.le⟩, ← hzero, gProfile_zero_arg])

/-- Scaling identity for the inverse profile: `g_α⁻¹(y) = (√α)⁻¹ g₁⁻¹(y)` for `α > 0` and
`y ∈ (0, 1]`. -/
theorem gProfileInv_scaling {α y : ℝ} (hα : 0 < α) (hy : y ∈ Ioc 0 1) :
    gProfileInv α y = (√α)⁻¹ * gProfileInv 1 y := by
  set r : ℝ := (√α)⁻¹ * gProfileInv 1 y
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr (sqrt_nonneg α)) (gProfileInv_nonneg one_pos hy)
  have hval : gProfile α r = y := by
    rw [gProfile_scaling hα.le r,
      show √α * r = gProfileInv 1 y from mul_inv_cancel_left₀ (sqrt_pos.mpr hα).ne' _,
      gProfile_gProfileInv one_pos hy]
  rw [← hval, gProfileInv_gProfile hα hr]

/-- For `α > 0`, `g_α⁻¹` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_gProfileInv {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (gProfileInv α) (Ioc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt'
  · exact hlt.ne (by rw [← gProfile_gProfileInv hα hy₁, ← gProfile_gProfileInv hα hy₂, heq])
  · have hanti := strictAntiOn_gProfile hα
      (gProfileInv_nonneg hα hy₁) (gProfileInv_nonneg hα hy₂) hlt'
    rw [gProfile_gProfileInv hα hy₁, gProfile_gProfileInv hα hy₂] at hanti
    exact hlt.not_gt hanti

/-- For `α > 0`, `g_α⁻¹` is continuous on `(0, 1]`. -/
theorem continuousOn_gProfileInv {α : ℝ} (hα : 0 < α) :
    ContinuousOn (gProfileInv α) (Ioc 0 1) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set r : ℝ := gProfileInv α y
  have hr : 0 ≤ r := gProfileInv_nonneg hα hy
  have hgr : gProfile α r = y := gProfile_gProfileInv hα hy
  have hy_lo_lt : gProfile α (r + ε) < y :=
    hgr ▸ strictAntiOn_gProfile hα hr (mem_Ici.mpr (by linarith)) (by linarith)
  have hupper : ∀ z ∈ Ioc 0 1, gProfile α (r + ε) < z → gProfileInv α z < r + ε := fun z hz h ↦ by
    rw [← gProfileInv_gProfile hα (by linarith : 0 ≤ r + ε)]
    exact strictAntiOn_gProfileInv hα ⟨gProfile_pos hα.le _, gProfile_le_one hα.le _⟩ hz h
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · refine ⟨y - gProfile α (r + ε), sub_pos.mpr hy_lo_lt, fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    have hlt := hupper z hz (by linarith)
    have hnn := gProfileInv_nonneg hα hz
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · set r_lo : ℝ := max 0 (r - ε)
    have hr_lo_nn : 0 ≤ r_lo := le_max_left 0 _
    have hy_lt_hi : y < gProfile α r_lo :=
      hgr ▸ strictAntiOn_gProfile hα hr_lo_nn hr (max_lt hrpos (by linarith))
    refine ⟨min (y - gProfile α (r + ε)) (gProfile α r_lo - y),
      lt_min (sub_pos.mpr hy_lo_lt) (sub_pos.mpr hy_lt_hi), fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    have hlt := hupper z hz
      (by linarith [min_le_left (y - gProfile α (r + ε)) (gProfile α r_lo - y)])
    have hgt : r_lo < gProfileInv α z := by
      rw [← gProfileInv_gProfile hα hr_lo_nn]
      exact strictAntiOn_gProfileInv hα hz ⟨gProfile_pos hα.le _, gProfile_le_one hα.le _⟩
        (by linarith [min_le_right (y - gProfile α (r + ε)) (gProfile α r_lo - y)])
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (r - ε)]

/-- For `α > 0`, `g_α⁻¹(y) → +∞` as `y → 0⁺`. -/
theorem tendsto_gProfileInv_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (gProfileInv α) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set r : ℝ := max M 0
  filter_upwards [Ioo_mem_nhdsGT (gProfile_pos hα.le r)] with y hy
  have hlt := strictAntiOn_gProfileInv hα ⟨hy.1, hy.2.le.trans (gProfile_le_one hα.le r)⟩
    ⟨gProfile_pos hα.le r, gProfile_le_one hα.le r⟩ hy.2
  rw [gProfileInv_gProfile hα (le_max_right M 0)] at hlt
  exact (le_max_left M 0).trans hlt.le

/-! ### Gradient of `besselKernel2D` and `L¹(ℝ²)` integrability -/

private lemma toDual_eq_innerSL (w : EuclideanSpace ℝ (Fin 2)) :
    (toDual ℝ (EuclideanSpace ℝ (Fin 2)) w : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      innerSL ℝ w := by
  ext v; simp [toDual_apply_apply]

private lemma besselRadGrad_two_eq_gProfile {α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ≠ 0) :
    ProbabilityTheory.besselRadGrad α 2 z = gProfile α ‖z‖ / (2 * π * ‖z‖ ^ 2) := by
  rw [ProbabilityTheory.besselRadGrad_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
    inv_one, one_mul]
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ (1 - 1 : ℝ) * exp (-(α * t)) *
      ((2 * t)⁻¹ * TauCeti.heatKernel t z)) =
      ∫ t in Ioi (0 : ℝ),
        exp (-α * t) * ((1 / (8 * π * t ^ 2)) * exp (-(‖z‖ ^ 2) / (4 * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [sub_self, rpow_zero, one_mul, heatKernel_finTwo_eq t z, show -(α * t) = -α * t by ring]
    field_simp [pi_pos.ne', ht.ne']; ring
  rw [hcongr]
  set c : ℝ := ‖z‖ ^ 2 / 4
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : 0 < c := by positivity
  let φ : ℝ → ℝ := fun s ↦ c / s
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := Set.ext fun t ↦
    ⟨fun ⟨s, hs, h⟩ ↦ h ▸ div_pos hc hs,
      fun ht ↦ ⟨c / t, div_pos hc ht, by dsimp [φ]; field_simp [ht.ne']⟩⟩
  have hinj : InjOn φ (Ioi (0 : ℝ)) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    dsimp [φ] at heq; field_simp [hs₁.ne', hs₂.ne'] at heq; nlinarith
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-c / s ^ 2) (Ioi 0) s := fun s hs ↦ by
    rw [show φ = fun u : ℝ ↦ c * u⁻¹ from funext fun u ↦ by dsimp [φ]; ring]
    exact (((hasDerivAt_inv hs.ne').const_mul c).congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hsub : (∫ s in Ioi (0 : ℝ), |-c / s ^ 2| • (exp (-α * φ s) *
        ((1 / (8 * π * (φ s) ^ 2)) * exp (-(‖z‖ ^ 2) / (4 * φ s))))) =
      ∫ s in Ioi (0 : ℝ), (1 / (2 * π * ‖z‖ ^ 2)) *
        (exp (-(α * ‖z‖ ^ 2) / (4 * s)) * exp (-s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos hs))]
    dsimp only [φ, c]
    rw [show -(‖z‖ ^ 2) / (4 * (‖z‖ ^ 2 / 4 / s)) = -s by field_simp [hr.ne', hs.ne'],
      show -α * (‖z‖ ^ 2 / 4 / s) = -(α * ‖z‖ ^ 2) / (4 * s) by ring]
    field_simp [hr.ne', hs.ne', pi_pos.ne']; ring
  rw [hsub, integral_const_mul, ← gProfile_def]; ring

/-- For `α > 0` and `z ≠ 0`, `B_α` has gradient `-(g_α(‖z‖) / (2π ‖z‖²)) • z` at `z`. -/
theorem hasGradientAt_besselKernel2D {α : ℝ} (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasGradientAt (besselKernel2D α)
      ((-(gProfile α ‖z‖) / (2 * π * ‖z‖ ^ 2)) • z) z := by
  have hgrad : HasGradientAt (besselKernel2D α)
      (-(ProbabilityTheory.besselRadGrad α 2 z) • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, neg_smul, map_neg, map_smul, toDual_eq_innerSL, ← neg_smul]
    exact ProbabilityTheory.hasFDerivAt_shiftedBesselKernel hα (Or.inl hz)
  rwa [besselRadGrad_two_eq_gProfile hz, ← neg_div] at hgrad

/-- Gradient identity for the two-dimensional Bessel kernel: for `α > 0` and `z ≠ 0`,
`∇ B_α(z) = -(g_α(‖z‖) / (2π ‖z‖²)) • z`. -/
theorem gradient_besselKernel2D {α : ℝ} (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    gradient (besselKernel2D α) z = (-(gProfile α ‖z‖) / (2 * π * ‖z‖ ^ 2)) • z :=
  (hasGradientAt_besselKernel2D hα hz).gradient

/-- Oddness of the Bessel kernel gradient: `∇ B_α(-z) = -∇ B_α(z)` for `α > 0` and `z ≠ 0`. -/
theorem gradient_besselKernel2D_neg {α : ℝ} (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    gradient (besselKernel2D α) (-z) = -gradient (besselKernel2D α) z := by
  rw [gradient_besselKernel2D hα (neg_ne_zero.mpr hz), gradient_besselKernel2D hα hz,
    norm_neg, smul_neg]

/-- For `α > 0` and `z ≠ 0`, differentiating `B_α` under the integral sign commutes with the
Laplace integral of the heat kernel gradient. -/
theorem integral_exp_neg_mul_gradient_heatKernel {α : ℝ} (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    (∫ t in Ioi (0 : ℝ), exp (-α * t) • gradient (TauCeti.heatKernel t) z) =
      gradient (besselKernel2D α) z := by
  have hgrad_hk : ∀ {t : ℝ}, 0 < t → gradient (TauCeti.heatKernel t) z =
      (-(2 * t)⁻¹ * TauCeti.heatKernel t z) • z := by
    intro t ht
    have hgrad : HasGradientAt (TauCeti.heatKernel t)
        ((-(2 * t)⁻¹ * TauCeti.heatKernel t z) • z) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_eq_innerSL]
      exact ProbabilityTheory.hasFDerivAt_heatKernel ht z
    exact hgrad.gradient
  have hcongr : (∫ t in Ioi (0 : ℝ), exp (-α * t) • gradient (TauCeti.heatKernel t) z) =
      (-(ProbabilityTheory.besselRadGrad α 2 z)) • z := by
    have h1 : (∫ t in Ioi (0 : ℝ), exp (-α * t) • gradient (TauCeti.heatKernel t) z) =
        ∫ t in Ioi (0 : ℝ),
          (-(t ^ ((2 : ℝ) / 2 - 1) * exp (-(α * t)) *
            ((2 * t)⁻¹ * TauCeti.heatKernel t z))) • z := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [hgrad_hk ht, smul_smul, show (2 : ℝ) / 2 = 1 by norm_num, sub_self, rpow_zero,
        one_mul, show -(α * t) = -α * t by ring]
      congr 1; ring
    rw [h1, integral_smul_const, integral_neg, ProbabilityTheory.besselRadGrad_def,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, inv_one, one_mul]
  rw [hcongr, gradient_besselKernel2D hα hz, besselRadGrad_two_eq_gProfile hz, neg_div]

/-- For `α > 0`, the gradient `∇ B_α` of the two-dimensional Bessel kernel is integrable on
`ℝ²`. -/
theorem integrable_gradient_besselKernel2D {α : ℝ} (hα : 0 < α) :
    Integrable (gradient (besselKernel2D α)) := by
  have hnorm := ProbabilityTheory.integrable_norm_fderiv_shiftedBesselKernel
    (E := EuclideanSpace ℝ (Fin 2)) hα one_lt_two
  refine hnorm.mono' (TauCeti.measurable_gradient (besselKernel2D α)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [gradient, LinearIsometryEquiv.norm_map]; rfl

end Papers.arxiv_2506_19582

end
