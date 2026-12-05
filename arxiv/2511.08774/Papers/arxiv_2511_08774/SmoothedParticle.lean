module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LatticeSobolev
public import Papers.arxiv_2511_08774.Characteristics

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Smoothed Particle Formalism, Semi-Discrete Quadrature, and Particle ODE System

Formalization in Lean with standard axioms of Section 3.1 and Proposition `prop_syst_u_k` /
Corollary `corr_syst_rho_k` of Section 3.2 of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*.

## Main declarations

* **Radial smoothing kernel & convolution (`Section 3.1`)**:
  `Papers.arxiv_2511_08774.IsRadialKernel`, `Papers.arxiv_2511_08774.scaledKernel`,
  `Papers.arxiv_2511_08774.kernelConv`,
  `Papers.arxiv_2511_08774.kernelConv_eq_omegaTube_integral`,
  `Papers.arxiv_2511_08774.kernelConv_eq_omegaTube_integral_le`,
  `Papers.arxiv_2511_08774.abs_sub_kernelConv_le_of_contDiffOn`,
  `Papers.arxiv_2511_08774.lemma_diff_u_uh`,
  `Papers.arxiv_2511_08774.uniform_diff_u_uh_on_compact`,
  `Papers.arxiv_2511_08774.uniform_diff_u_uh_on_compact_le`.
* **Raviart quadrature & particle ODE system (`Section 3.2`)**:
  `Papers.arxiv_2511_08774.th_quadrature_Raviard`,
  `Papers.arxiv_2511_08774.transverseNode`,
  `Papers.arxiv_2511_08774.partPos`, `Papers.arxiv_2511_08774.partWeight`,
  `Papers.arxiv_2511_08774.partVal`, `Papers.arxiv_2511_08774.partRho`,
  `Papers.arxiv_2511_08774.prop_syst_u_k`, `Papers.arxiv_2511_08774.corr_syst_rho_k`.

## Source correspondence

Formalizes equations `(def_zetah)`, `(def_zeta)`, `(eq_approx_f(x))`, `(eq_approx_u_int)`,
Lemma `diff-u-uh` and its compact-set remark, Theorem `th_quadrature_Raviard`,
Proposition `prop_syst_u_k(s)`, and Corollary `corr_syst_rho_k(s)` from Sections 3.1 and 3.2 of
`arXiv:2511.08774v1`.

## Formalization Notes

None for the formal statements in Section 3.1 and `prop_syst_u_k` / `corr_syst_rho_k`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 1. Radial Smoothing Kernel and Second-Order Convolution Estimate (Section 3.1) -/

section SmoothedParticleKernel

variable {d : ℕ}

/-- Radial smoothing kernel predicate `(def_zeta)`: `ζ : ℝ → ℝ` is nonnegative on `[0, +∞)`,
vanishes on `(1, +∞)`, and satisfies `∫ x : ℝᵈ, ζ ‖x‖ dx = 1`. -/
structure IsRadialKernel (d : ℕ) (ζ : ℝ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ r → 0 ≤ ζ r
  support_unit : ∀ r, 1 < r → ζ r = 0
  integral_eq_one : ∫ x : CoordinateSpace d, ζ ‖x‖ = 1

/-- Rescaled radial kernel `(def_zetah)`:
$\zeta^h(x) = h^{-d} \zeta(\|x\| / h)$. -/
def scaledKernel (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) (x : CoordinateSpace d) : ℝ :=
  h⁻¹ ^ d * ζ (‖x‖ / h)

@[simp]
lemma scaledKernel_apply (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) (x : CoordinateSpace d) :
    scaledKernel d ζ h x = h⁻¹ ^ d * ζ (‖x‖ / h) := by
  unfold scaledKernel; rfl

lemma scaledKernel_def (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) :
    scaledKernel d ζ h = fun x ↦ h⁻¹ ^ d * ζ (‖x‖ / h) := by
  ext x; exact scaledKernel_apply d ζ h x

lemma scaledKernel_nonneg {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {h : ℝ} (hh : 0 ≤ h)
    (x : CoordinateSpace d) : 0 ≤ scaledKernel d ζ h x := by
  rw [scaledKernel_apply]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hh) d)
    (hζ.nonneg _ (div_nonneg (norm_nonneg x) hh))

lemma scaledKernel_eq_zero_of_lt_norm {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {h : ℝ} (hh : 0 < h)
    {x : CoordinateSpace d} (hx : h < ‖x‖) : scaledKernel d ζ h x = 0 := by
  rw [scaledKernel_apply, hζ.support_unit _ ((one_lt_div hh).mpr hx), mul_zero]

lemma tsupport_scaledKernel_sub_subset {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {h : ℝ} (hh : 0 < h)
    (x : CoordinateSpace d) :
    tsupport (fun y : CoordinateSpace d ↦ scaledKernel d ζ h (x - y)) ⊆ closedBall x h := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hy
  rw [mem_closedBall_iff_norm, norm_sub_rev]
  by_contra hlt
  exact hy (scaledKernel_eq_zero_of_lt_norm hζ hh (not_le.mp hlt))

lemma scaledKernel_neg (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) (x : CoordinateSpace d) :
    scaledKernel d ζ h (-x) = scaledKernel d ζ h x := by
  simp only [scaledKernel_apply, norm_neg]

lemma continuous_scaledKernel {ζ : ℝ → ℝ} (hζc : ContinuousOn ζ (Ici 0)) {h : ℝ} (hh : 0 < h) :
    Continuous (scaledKernel d ζ h) := by
  rw [scaledKernel_def]
  refine continuous_const.mul (hζc.comp_continuous (continuous_norm.div_const h) fun x ↦ ?_)
  exact div_nonneg (norm_nonneg x) hh.le

lemma hasCompactSupport_scaledKernel {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (scaledKernel d ζ h) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : CoordinateSpace d) h) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  exact hx (scaledKernel_eq_zero_of_lt_norm hζ hh (not_le.mp hgt))

lemma integral_scaledKernel_eq_one {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) {h : ℝ} (hh : 0 < h) :
    ∫ x : CoordinateSpace d, scaledKernel d ζ h x = 1 := by
  have hfn : scaledKernel d ζ h = fun x : CoordinateSpace d ↦ h⁻¹ ^ d * ζ ‖h⁻¹ • x‖ := by
    funext x
    rw [scaledKernel_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
      inv_mul_eq_div]
  have hint := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (CoordinateSpace d)))
    (fun x : CoordinateSpace d ↦ ζ ‖x‖) h⁻¹ (hR := inv_nonneg.mpr hh.le)
  have hdim : Module.finrank ℝ (CoordinateSpace d) = d := finrank_euclideanSpace_fin
  rw [hdim, smul_eq_mul, inv_pow, inv_inv, hζ.integral_eq_one, mul_one] at hint
  rw [hfn, MeasureTheory.integral_const_mul, hint, inv_pow,
    inv_mul_cancel₀ (pow_pos hh d).ne']

lemma integrable_scaledKernel_of_continuousOn {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζc : ContinuousOn ζ (Ici 0)) {h : ℝ} (hh : 0 < h) :
    Integrable (scaledKernel d ζ h) :=
  (continuous_scaledKernel hζc hh).integrable_of_hasCompactSupport
    (hasCompactSupport_scaledKernel hζ hh)

lemma integrable_id_smul_scaledKernel {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζc : ContinuousOn ζ (Ici 0)) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : CoordinateSpace d ↦ scaledKernel d ζ h z • z) := by
  refine ((continuous_scaledKernel hζc hh).smul continuous_id).integrable_of_hasCompactSupport ?_
  refine (hasCompactSupport_scaledKernel hζ hh).mono (Function.support_subset_iff.mpr fun z hz ↦ ?_)
  intro h0
  change scaledKernel d ζ h z • z ≠ 0 at hz
  rw [h0, zero_smul] at hz
  exact hz rfl

lemma integral_sub_smul_scaledKernel_eq_zero (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) (x : CoordinateSpace d) :
    ∫ y : CoordinateSpace d, scaledKernel d ζ h (x - y) • (x - y) = 0 := by
  rw [MeasureTheory.integral_sub_left_eq_self
    (fun z : CoordinateSpace d ↦ scaledKernel d ζ h z • z) volume x]
  have hneg : (fun z : CoordinateSpace d ↦ scaledKernel d ζ h (-z) • (-z)) =
      fun z : CoordinateSpace d ↦ -(scaledKernel d ζ h z • z) := by
    funext z
    rw [scaledKernel_neg, smul_neg]
  have hsym : ∫ z : CoordinateSpace d, scaledKernel d ζ h (-z) • (-z) =
      ∫ z : CoordinateSpace d, scaledKernel d ζ h z • z :=
    MeasureTheory.integral_neg_eq_self
      (fun z : CoordinateSpace d ↦ scaledKernel d ζ h z • z) volume
  rw [hneg, MeasureTheory.integral_neg] at hsym
  have h2 : (2 : ℝ) • ∫ z : CoordinateSpace d, scaledKernel d ζ h z • z = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hsym.symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Convolution approximation `(eq_approx_f(x))`:
$(f \ast \zeta^h)(x) = \int_{\mathbb{R}^d} f(y) \zeta^h(x - y)\, dy$. -/
def kernelConv (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) (f : CoordinateSpace d → ℝ)
    (x : CoordinateSpace d) : ℝ :=
  ∫ y : CoordinateSpace d, f y * scaledKernel d ζ h (x - y)

@[simp]
lemma kernelConv_apply (d : ℕ) (ζ : ℝ → ℝ) (h : ℝ) (f : CoordinateSpace d → ℝ)
    (x : CoordinateSpace d) :
    kernelConv d ζ h f x = ∫ y : CoordinateSpace d, f y * scaledKernel d ζ h (x - y) := by
  unfold kernelConv; rfl

private lemma neg_le_firstCoord_sub_of_norm_sub_le (hd : 2 ≤ d) {x y : CoordinateSpace d}
    {r : ℝ} (hy : ‖y - x‖ ≤ r) : -r ≤ firstCoord y - firstCoord x := by
  have h1 : |firstCoord (x - y)| ≤ ‖x - y‖ := by
    rw [firstCoord_apply hd]
    exact PiLp.norm_apply_le (x - y) ⟨0, by omega⟩
  have hsub : firstCoord (x - y) = firstCoord x - firstCoord y := by
    rw [firstCoord_apply hd, firstCoord_apply hd, firstCoord_apply hd, PiLp.sub_apply]
  rw [norm_sub_rev] at hy
  rw [hsub] at h1
  exact (abs_le.mp ((abs_sub_comm (firstCoord x) (firstCoord y)).symm ▸ h1.trans hy)).1

lemma closedBall_subset_halfSpaceStrip (hd : 2 ≤ d) {x : CoordinateSpace d}
    (hx : x ∈ upperHalfSpace d) {h δ : ℝ} (hh : h < δ) :
    closedBall x h ⊆ halfSpaceStrip d δ := by
  intro y hy
  rw [mem_closedBall_iff_norm] at hy
  have h2 := neg_le_firstCoord_sub_of_norm_sub_le hd hy
  rw [mem_halfSpaceStrip_iff]
  rw [mem_upperHalfSpace_iff] at hx
  linarith

lemma closedBall_subset_halfSpaceStrip_of_le (hd : 2 ≤ d) {x : CoordinateSpace d}
    (hx : x ∈ upperHalfSpace d) {h δ : ℝ} (hh : h ≤ δ) :
    closedBall x h ⊆ halfSpaceStrip d δ := by
  intro y hy
  rw [mem_closedBall_iff_norm] at hy
  have h2 := neg_le_firstCoord_sub_of_norm_sub_le hd (hy.trans hh)
  rw [mem_halfSpaceStrip_iff]
  rw [mem_upperHalfSpace_iff] at hx
  linarith

lemma kernelConv_eq_setIntegral_of_subset {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    {h : ℝ} (hh : 0 < h) (f : CoordinateSpace d → ℝ) {x : CoordinateSpace d}
    {V : Set (CoordinateSpace d)} (hV : closedBall x h ⊆ V) :
    kernelConv d ζ h f x = ∫ y in V, f y * scaledKernel d ζ h (x - y) := by
  rw [kernelConv_apply]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  have hnot : y ∉ closedBall x h := fun hyB ↦ hy (hV hyB)
  rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hnot
  rw [scaledKernel_eq_zero_of_lt_norm hζ hh hnot, mul_zero]

lemma integrable_mul_scaledKernel_of_continuousOn {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζc : ContinuousOn ζ (Ici 0)) {h : ℝ} (hh0 : 0 < h) {V : Set (CoordinateSpace d)}
    {x : CoordinateSpace d} (hsub : closedBall x h ⊆ V)
    {f : CoordinateSpace d → ℝ} (hf : ContinuousOn f V) :
    Integrable (fun y : CoordinateSpace d ↦ f y * scaledKernel d ζ h (x - y)) := by
  have hcont : ContinuousOn (fun y : CoordinateSpace d ↦ f y * scaledKernel d ζ h (x - y))
      (closedBall x h) :=
    (hf.mono hsub).mul
      ((continuous_scaledKernel hζc hh0).comp (continuous_const.sub continuous_id)).continuousOn
  have hB : IntegrableOn (fun y : CoordinateSpace d ↦ f y * scaledKernel d ζ h (x - y))
      (closedBall x h) := hcont.integrableOn_compact (isCompact_closedBall x h)
  have hsupp : Function.support (fun y : CoordinateSpace d ↦ f y * scaledKernel d ζ h (x - y)) ⊆
      closedBall x h := by
    intro y hy
    rw [Function.mem_support] at hy
    rw [mem_closedBall_iff_norm, norm_sub_rev]
    by_contra hlt
    exact hy (by rw [scaledKernel_eq_zero_of_lt_norm hζ hh0 (not_le.mp hlt), mul_zero])
  exact (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp).mp hB

theorem kernelConv_eq_omegaTube_integral_le {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ}
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) (hζc : ContinuousOn ζ (Ici 0))
    {u : CoordinateSpace d → ℝ} (hu : ContinuousOn u (charFlow hd U a '' omegaTube d ℓ))
    {h : ℝ} (hh0 : 0 < h) (hhδ : h ≤ δ) {x : CoordinateSpace d} (hx : x ∈ upperHalfSpace d) :
    kernelConv d ζ h u x =
      ∫ s in Ioi (-ℓ), ∫ ξ : CoordinateSpace (d - 1),
        charFlowJac hd U a (s, ξ) * u (charFlow hd U a (s, ξ)) *
          scaledKernel d ζ h (x - charFlow hd U a (s, ξ)) := by
  have hsub : closedBall x h ⊆ charFlow hd U a '' omegaTube d ℓ :=
    (closedBall_subset_halfSpaceStrip_of_le hd hx hhδ).trans hstrip
  rw [kernelConv_eq_setIntegral_of_subset hζ hh0 u hsub]
  have hint_fn : IntegrableOn (fun y : CoordinateSpace d ↦ u y * scaledKernel d ζ h (x - y))
      (charFlow hd U a '' omegaTube d ℓ) :=
    (integrable_mul_scaledKernel_of_continuousOn hζ hζc hh0 hsub hu).integrableOn
  rw [integral_image_omegaTube_eq hU ha hinc hΩ hint_fn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- Integral representation along characteristics `(eq_approx_u_int)` for `x ∈ ℝᵈ_+` and
`0 < h < δ`:
$(u \ast \zeta^h)(x) = \int_{-\ell}^{+\infty} \int_{\mathbb{R}^{d-1}}
  u(\Phi(s, \xi)) \zeta^h(x - \Phi(s, \xi)) (\det J_\Phi)(s, \xi)\, d\xi\, ds$. -/
theorem kernelConv_eq_omegaTube_integral {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ}
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) (hζc : ContinuousOn ζ (Ici 0))
    {u : CoordinateSpace d → ℝ} (hu : ContinuousOn u (charFlow hd U a '' omegaTube d ℓ))
    {h : ℝ} (hh0 : 0 < h) (hhδ : h < δ) {x : CoordinateSpace d} (hx : x ∈ upperHalfSpace d) :
    kernelConv d ζ h u x =
      ∫ s in Ioi (-ℓ), ∫ ξ : CoordinateSpace (d - 1),
        charFlowJac hd U a (s, ξ) * u (charFlow hd U a (s, ξ)) *
          scaledKernel d ζ h (x - charFlow hd U a (s, ξ)) :=
  kernelConv_eq_omegaTube_integral_le hU ha hinc hΩ hstrip hζ hζc hu hh0 hhδ.le hx

private lemma sub_taylor1_abs_le_secondDeriv {f : CoordinateSpace d → ℝ}
    {V : Set (CoordinateSpace d)} (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f V)
    {x y : CoordinateSpace d} (hseg : closedBall x ‖y - x‖ ⊆ V) {M : ℝ}
    (hM : ∀ z ∈ closedBall x ‖y - x‖, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have hconv : Convex ℝ (closedBall x ‖y - x‖) := convex_closedBall x ‖y - x‖
  have hx_mem : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hy_mem : y ∈ closedBall x ‖y - x‖ := by
    rw [mem_closedBall_iff_norm]
  have hf_at : ∀ z ∈ closedBall x ‖y - x‖, DifferentiableAt ℝ f z := fun z hz ↦
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero).differentiableAt
      (hV.mem_nhds (hseg hz))
  have hf'_at : ∀ z ∈ closedBall x ‖y - x‖, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    ((hf.fderiv_of_isOpen hV (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hV.mem_nhds (hseg hz))
  have hf'_bound : ∀ z ∈ closedBall x ‖y - x‖,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (M * ‖y - x‖) := fun z hz ↦ by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx_mem)
    have hdiff_sub := Convex.norm_image_sub_le_of_norm_fderiv_le (C := M) hf'_at
      (fun w hw ↦ by
        rw [← norm_iteratedFDeriv_one (f := fderiv ℝ f), norm_iteratedFDeriv_fderiv]
        exact hM w hw)
      hconv hx_mem hz
    have hz_dist : ‖z - x‖ ≤ ‖y - x‖ := by rwa [mem_closedBall_iff_norm] at hz
    exact hdiff_sub.trans (mul_le_mul_of_nonneg_left hz_dist hM0)
  simpa only [Real.norm_eq_abs, mul_assoc, sq] using
    Convex.norm_image_sub_le_of_norm_fderiv_le' hf_at hf'_bound hconv hx_mem hy_mem

/-- Second-order pointwise bound on any open set containing `closedBall x δ`. -/
theorem abs_sub_kernelConv_le_of_contDiffOn {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {u : CoordinateSpace d → ℝ} (hu : ContDiffOn ℝ 2 u V)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) (hζc : ContinuousOn ζ (Ici 0))
    {δ : ℝ} {x : CoordinateSpace d} (hball : closedBall x δ ⊆ V)
    {M : ℝ} (hM : ∀ z ∈ closedBall x δ, ‖iteratedFDeriv ℝ 2 u z‖ ≤ M)
    {h : ℝ} (hh0 : 0 < h) (hhδ : h ≤ δ) :
    |u x - kernelConv d ζ h u x| ≤ M * h ^ 2 := by
  have hsub : closedBall x h ⊆ V := (closedBall_subset_closedBall hhδ).trans hball
  have h1 : u x = ∫ y : CoordinateSpace d, u x * scaledKernel d ζ h (x - y) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_left_eq_self (scaledKernel d ζ h) volume x,
      integral_scaledKernel_eq_one hζ hh0, mul_one]
  have hint_ksub : Integrable (fun y : CoordinateSpace d ↦ scaledKernel d ζ h (x - y)) :=
    (integrable_scaledKernel_of_continuousOn hζ hζc hh0).comp_sub_left x
  have hint_ux : Integrable (fun y : CoordinateSpace d ↦ u x * scaledKernel d ζ h (x - y)) :=
    hint_ksub.const_mul (u x)
  have hint_uy : Integrable (fun y : CoordinateSpace d ↦ u y * scaledKernel d ζ h (x - y)) :=
    integrable_mul_scaledKernel_of_continuousOn hζ hζc hh0 hsub hu.continuousOn
  have heq_lin : (fun y : CoordinateSpace d ↦ fderiv ℝ u x (y - x) * scaledKernel d ζ h (x - y)) =
      fun y ↦ -(fderiv ℝ u x (scaledKernel d ζ h (x - y) • (x - y))) := by
    funext y
    have hny : y - x = -(x - y) := by rw [neg_sub]
    rw [hny, map_neg, ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have hint_lin :
      Integrable (fun y : CoordinateSpace d ↦
        fderiv ℝ u x (y - x) * scaledKernel d ζ h (x - y)) := by
    rw [heq_lin]
    exact ((fderiv ℝ u x).integrable_comp
      ((integrable_id_smul_scaledKernel hζ hζc hh0).comp_sub_left x)).neg
  have hlin_zero :
      ∫ y : CoordinateSpace d, fderiv ℝ u x (y - x) * scaledKernel d ζ h (x - y) = 0 := by
    rw [heq_lin, MeasureTheory.integral_neg,
      (fderiv ℝ u x).integral_comp_comm
        ((integrable_id_smul_scaledKernel hζ hζc hh0).comp_sub_left x),
      integral_sub_smul_scaledKernel_eq_zero d ζ h x, map_zero, neg_zero]
  have hdiff_eq : u x - kernelConv d ζ h u x =
      ∫ y : CoordinateSpace d,
        (u x - u y + fderiv ℝ u x (y - x)) * scaledKernel d ζ h (x - y) := by
    rw [kernelConv_apply]
    have hstep1 :
        (∫ y : CoordinateSpace d, u x * scaledKernel d ζ h (x - y)) -
            (∫ y : CoordinateSpace d, u y * scaledKernel d ζ h (x - y)) =
          ∫ y : CoordinateSpace d, (u x - u y) * scaledKernel d ζ h (x - y) := by
      rw [← MeasureTheory.integral_sub hint_ux hint_uy]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only
      ring
    have hint_diff0 : Integrable (fun y : CoordinateSpace d ↦
        (u x - u y) * scaledKernel d ζ h (x - y)) := by
      have heq0 : (fun y : CoordinateSpace d ↦ (u x - u y) * scaledKernel d ζ h (x - y)) =
          (fun y ↦ u x * scaledKernel d ζ h (x - y)) -
            (fun y ↦ u y * scaledKernel d ζ h (x - y)) := by
        funext y; simp only [Pi.sub_apply]; ring
      rw [heq0]
      exact hint_ux.sub hint_uy
    nth_rewrite 1 [h1]
    rw [hstep1, ← add_zero (∫ y, (u x - u y) * scaledKernel d ζ h (x - y))]
    nth_rewrite 1 [← hlin_zero]
    rw [← MeasureTheory.integral_add hint_diff0 hint_lin]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  have hpt : ∀ y : CoordinateSpace d,
      ‖(u x - u y + fderiv ℝ u x (y - x)) * scaledKernel d ζ h (x - y)‖ ≤
        (M * h ^ 2) * scaledKernel d ζ h (x - y) := by
    intro y
    by_cases hy : y ∈ closedBall x h
    · have hyδ : closedBall x ‖y - x‖ ⊆ closedBall x δ :=
        closedBall_subset_closedBall ((mem_closedBall_iff_norm.mp hy).trans hhδ)
      have hrem : |u y - u x - fderiv ℝ u x (y - x)| ≤ M * ‖y - x‖ ^ 2 :=
        sub_taylor1_abs_le_secondDeriv hV hu (hyδ.trans hball) fun z hz ↦ hM z (hyδ hz)
      have hk0 : 0 ≤ scaledKernel d ζ h (x - y) := scaledKernel_nonneg hζ hh0.le (x - y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0,
        show u x - u y + fderiv ℝ u x (y - x) = -(u y - u x - fderiv ℝ u x (y - x)) by ring,
        abs_neg]
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (hh0.le.trans hhδ)))
      have hsq : ‖y - x‖ ^ 2 ≤ h ^ 2 := by
        have := mem_closedBall_iff_norm.mp hy
        nlinarith [norm_nonneg (y - x)]
      exact mul_le_mul_of_nonneg_right (hrem.trans (mul_le_mul_of_nonneg_left hsq hM0)) hk0
    · rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hy
      rw [scaledKernel_eq_zero_of_lt_norm hζ hh0 hy, mul_zero, mul_zero, norm_zero]
  have hint_diff : Integrable (fun y : CoordinateSpace d ↦
      (u x - u y + fderiv ℝ u x (y - x)) * scaledKernel d ζ h (x - y)) := by
    have heq_fn : (fun y : CoordinateSpace d ↦
          (u x - u y + fderiv ℝ u x (y - x)) * scaledKernel d ζ h (x - y)) =
        ((fun y ↦ u x * scaledKernel d ζ h (x - y)) -
          (fun y ↦ u y * scaledKernel d ζ h (x - y))) +
          (fun y ↦ fderiv ℝ u x (y - x) * scaledKernel d ζ h (x - y)) := by
      funext y; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq_fn]
    exact (hint_ux.sub hint_uy).add hint_lin
  have hint_rhs :
      Integrable (fun y : CoordinateSpace d ↦ (M * h ^ 2) * scaledKernel d ζ h (x - y)) :=
    hint_ksub.const_mul (M * h ^ 2)
  rw [hdiff_eq, ← Real.norm_eq_abs]
  calc ‖∫ y : CoordinateSpace d,
        (u x - u y + fderiv ℝ u x (y - x)) * scaledKernel d ζ h (x - y)‖
      ≤ ∫ y : CoordinateSpace d,
        ‖(u x - u y + fderiv ℝ u x (y - x)) * scaledKernel d ζ h (x - y)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ y : CoordinateSpace d, (M * h ^ 2) * scaledKernel d ζ h (x - y) :=
        MeasureTheory.integral_mono hint_diff.norm hint_rhs hpt
    _ = M * h ^ 2 := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self (scaledKernel d ζ h) volume x,
          integral_scaledKernel_eq_one hζ hh0, mul_one]

/-- **Lemma `diff-u-uh`** (Section 3.1): if `u ∈ C²(Ũ_ℓ)` and `closure (U_δ) ⊆ Ũ_ℓ`, then for
every `x ∈ ℝᵈ_+`, there exists `C(x, δ) > 0` such that `|u(x) - (u * ζ^h)(x)| ≤ C(x, δ) h^2` for
all `0 < h < δ`. -/
theorem lemma_diff_u_uh {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hclosure : closure (halfSpaceStrip d δ) ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) (hζc : ContinuousOn ζ (Ici 0))
    {u : CoordinateSpace d → ℝ} (hu : ContDiffOn ℝ 2 u (charFlow hd U a '' omegaTube d ℓ))
    {x : CoordinateSpace d} (hx : x ∈ upperHalfSpace d) :
    ∃ C > 0, ∀ ⦃h : ℝ⦄, 0 < h → h < δ → |u x - kernelConv d ζ h u x| ≤ C * h ^ 2 := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have hV_open : IsOpen (charFlow hd U a '' omegaTube d ℓ) :=
    isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hball_strip : closedBall x δ ⊆ closure (halfSpaceStrip d δ) := by
    intro y hy
    rw [mem_closedBall_iff_norm] at hy
    have hge := neg_le_firstCoord_sub_of_norm_sub_le hd hy
    rw [mem_upperHalfSpace_iff] at hx
    have hy_strip : y ∈ {z : CoordinateSpace d | -δ ≤ firstCoord z} := by
      change -δ ≤ firstCoord y; linarith
    have hcl : {z : CoordinateSpace d | -δ ≤ firstCoord z} = closure (halfSpaceStrip d δ) := by
      apply subset_antisymm
      · intro z hz
        rw [Metric.mem_closure_iff]
        intro r hr
        refine ⟨z + (min (r / 2) 1) • toCoord hd 1 (0 : CoordinateSpace (d - 1)), ?_, ?_⟩
        · have hfa : firstCoord (z + (min (r / 2) 1) •
              toCoord hd 1 (0 : CoordinateSpace (d - 1))) =
              firstCoord z + min (r / 2) 1 := by
            rw [firstCoord_apply hd, firstCoord_apply hd, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, ← firstCoord_apply hd (toCoord hd 1 0), firstCoord_toCoord hd, mul_one]
          rw [mem_halfSpaceStrip_iff, hfa]
          have hm : 0 < min (r / 2) 1 := lt_min (half_pos hr) one_pos
          have hz' : -δ ≤ firstCoord z := hz
          linarith
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
            (le_min (half_pos hr).le zero_le_one)]
          have hnorm_e : ‖toCoord hd 1 (0 : CoordinateSpace (d - 1))‖ = 1 := by
            have := norm_sub_toCoord_zero_tailCoord hd (toCoord hd 1 (0 : CoordinateSpace (d - 1)))
            rw [tailCoord_toCoord hd, firstCoord_toCoord hd] at this
            have h0 : toCoord hd 0 (0 : CoordinateSpace (d - 1)) = 0 := map_zero (coordEquiv hd)
            simpa [h0, abs_one] using this
          rw [hnorm_e, mul_one]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      · exact closure_minimal (fun z hz ↦ le_of_lt (mem_halfSpaceStrip_iff.mp hz))
          (isClosed_le continuous_const (continuous_firstCoord hd))
    rw [← hcl]
    exact hy_strip
  have hball_V : closedBall x δ ⊆ charFlow hd U a '' omegaTube d ℓ := hball_strip.trans hclosure
  have hcont_d2 : ContinuousOn (iteratedFDeriv ℝ 2 u) (closedBall x δ) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu hV_open le_rfl).mono hball_V
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall x δ).exists_isMaxOn
    ⟨x, mem_closedBall_self hδ.le⟩ hcont_d2.norm
  refine ⟨max ‖iteratedFDeriv ℝ 2 u z₀‖ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun h hh0 hhδ ↦ ?_⟩
  refine abs_sub_kernelConv_le_of_contDiffOn hV_open hu hζ hζc hball_V (fun z hz ↦ ?_) hh0 hhδ.le
  exact (hmax hz).trans (le_max_left _ _)

/-- Uniform second-order convolution estimate on compact subsets `X ⊂ ℝᵈ_+` for `0 < h ≤ δ`
(Remark following Lemma `diff-u-uh`, used directly in Theorem `th_cv_scheme`). -/
theorem uniform_diff_u_uh_on_compact_le {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) (hζc : ContinuousOn ζ (Ici 0))
    {u : CoordinateSpace d → ℝ} (hu : ContDiffOn ℝ 2 u (charFlow hd U a '' omegaTube d ℓ))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d) :
    ∃ C > 0, ∀ x ∈ X, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ δ → |u x - kernelConv d ζ h u x| ≤ C * h ^ 2 := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have hV_open : IsOpen (charFlow hd U a '' omegaTube d ℓ) :=
    isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  let K : Set (CoordinateSpace d) := Metric.cthickening δ X
  have hK_comp : IsCompact K := hX.cthickening
  rcases eq_empty_or_nonempty X with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
  have hsub_K : K ⊆ halfSpaceStrip d δ := by
    intro y hy
    rw [TauCeti.mem_cthickening_iff_infDist_le ⟨x₀, hx₀⟩ hδ.le] at hy
    obtain ⟨x, hxX, hxy⟩ := hX.exists_infDist_eq_dist ⟨x₀, hx₀⟩ y
    have hxy_le : dist y x ≤ δ := hxy ▸ hy
    rw [dist_eq_norm] at hxy_le
    have hge := neg_le_firstCoord_sub_of_norm_sub_le hd hxy_le
    have hx_pos := hX_pos hxX
    rw [mem_upperHalfSpace_iff] at hx_pos
    rw [mem_halfSpaceStrip_iff]
    linarith
  have hK_V : K ⊆ charFlow hd U a '' omegaTube d ℓ := hsub_K.trans hstrip
  have hcont_d2 : ContinuousOn (iteratedFDeriv ℝ 2 u) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu hV_open le_rfl).mono hK_V
  obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image hcont_d2.norm
  refine ⟨max M₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hxX h hh0 hhδ ↦ ?_⟩
  have hball_K : closedBall x δ ⊆ K := Metric.closedBall_subset_cthickening hxX δ
  refine abs_sub_kernelConv_le_of_contDiffOn hV_open hu hζ hζc (hball_K.trans hK_V)
    (fun z hz ↦ (hM₀ ⟨z, hball_K hz, rfl⟩).trans (le_max_left _ _)) hh0 hhδ

/-- Uniform second-order convolution estimate on compact subsets `X ⊂ ℝᵈ_+` for `0 < h < δ`
(Remark following Lemma `diff-u-uh`). -/
theorem uniform_diff_u_uh_on_compact {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ) (hζc : ContinuousOn ζ (Ici 0))
    {u : CoordinateSpace d → ℝ} (hu : ContDiffOn ℝ 2 u (charFlow hd U a '' omegaTube d ℓ))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d) :
    ∃ C > 0, ∀ x ∈ X, ∀ ⦃h : ℝ⦄, 0 < h → h < δ → |u x - kernelConv d ζ h u x| ≤ C * h ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    uniform_diff_u_uh_on_compact_le hU ha hinc hδ hΩ hstrip hζ hζc hu hX hX_pos
  exact ⟨C, hC, fun x hxX h hh0 hhδ ↦ hbd x hxX hh0 hhδ.le⟩

end SmoothedParticleKernel

/-! ### 2. Raviart Quadrature Theorem, Particle ODE System, and A Priori Bounds (Section 3.2) -/

section ParticleODE

variable {d : ℕ}

/-- **Theorem `th_quadrature_Raviard`** (Section 3.2, Raviart quadrature error on `W^{m,1}(ℝᵈ)`
for `m > d`): there exists `C > 0` depending only on `d` such that for all `u ∈ W^{m,1}(ℝᵈ)` and
all `ε > 0`, $|\int_{\mathbb{R}^d} u(x)\, dx - \varepsilon^d \sum_{k \in \mathbb{Z}^d}
u(k\varepsilon)| \le C \varepsilon^m \|u\|_{W^{m,1}(\mathbb{R}^d)}$. -/
theorem th_quadrature_Raviard {d m : ℕ} (hd : 1 ≤ d) (hm : d < m) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp (volume : Measure (CoordinateSpace d)) ⊤ 1 m)
      {ε : ℝ}, 0 < ε →
      |(∫ y, (TauCeti.Wkp.value m u : CoordinateSpace d → ℝ) y) -
          ε ^ d * ∑' k : Fin d → ℤ,
            Quadrature.sobolevRepWkp hm.le u (Quadrature.latticePoint d ε k)| ≤
        C * ε ^ m * ‖u‖ :=
  Quadrature.raviart_latticeQuadrature_wkp_exists hd hm

/-- Transverse boundary lattice node $\xi_k = k \varepsilon \in \mathbb{R}^{d-1}$. -/
def transverseNode (d : ℕ) (ε : ℝ) (k : Fin (d - 1) → ℤ) : CoordinateSpace (d - 1) :=
  Quadrature.latticePoint (d - 1) ε k

@[simp]
lemma transverseNode_apply (d : ℕ) (ε : ℝ) (k : Fin (d - 1) → ℤ) (i : Fin (d - 1)) :
    transverseNode d ε k i = (k i : ℝ) * ε := by
  unfold transverseNode
  exact Quadrature.latticePoint_apply ε k i

/-- Exact particle trajectory $x_k(s) = \Phi(s, \xi_k)$. -/
def partPos (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) : CoordinateSpace d :=
  charFlow hd U a (s, transverseNode d ε k)

/-- Exact semi-discrete particle weight
$\omega_k(s) = \varepsilon^{d-1} (\det J_\Phi)(s, \xi_k)$. -/
def partWeight (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) : ℝ :=
  ε ^ (d - 1) * charFlowJac hd U a (s, transverseNode d ε k)

/-- Exact solution value along the $k$-th particle trajectory $u_k(s) = u(x_k(s))$. -/
def partVal (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) : ℝ :=
  u (partPos hd U a ε k s)

/-- Exact semi-discrete particle mass $\rho_k(s) = \omega_k(s) u_k(s)$. -/
def partRho (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) : ℝ :=
  partWeight hd U a ε k s * partVal hd U a u ε k s

lemma partPos_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    partPos hd U a ε k s = charFlow hd U a (s, transverseNode d ε k) := by
  unfold partPos; rfl

lemma partWeight_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    partWeight hd U a ε k s = ε ^ (d - 1) * charFlowJac hd U a (s, transverseNode d ε k) := by
  unfold partWeight; rfl

lemma partVal_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    partVal hd U a u ε k s = u (partPos hd U a ε k s) := by
  unfold partVal; rfl

lemma partRho_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    partRho hd U a u ε k s = partWeight hd U a ε k s * partVal hd U a u ε k s := by
  unfold partRho; rfl

@[simp]
lemma partPos_zero (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ε : ℝ) (k : Fin (d - 1) → ℤ) :
    partPos hd U a ε k 0 = toCoord hd 0 (transverseNode d ε k) := by
  rw [partPos_def]
  exact charFlow_zero U a (transverseNode d ε k)

private lemma continuousOn_fderivDivergence_local {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U) :
    ContinuousOn (MeasureTheory.fderivDivergence a) U := by
  rw [MeasureTheory.fderivDivergence_def]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hcomp : ContDiffOn ℝ 1 (fun y : CoordinateSpace d ↦ a y j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn ha
  exact (hcomp.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

lemma hasDerivAt_charFlowJac {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    HasDerivAt (fun τ ↦ charFlowJac hd U a (τ, ξ))
      (MeasureTheory.fderivDivergence a (charFlow hd U a (s, ξ)) *
        charFlowJac hd U a (s, ξ)) s := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have hord := ordConnected_charInterval hd hU ha1 ξ
  have hopen := isOpen_charInterval hd hU ha1 ξ
  have h0I : (0 : ℝ) ∈ charInterval hd U a ξ :=
    zero_mem_charInterval hd hU ha1 (toCoord_zero_mem_of_mem_charDomain hs)
  have hev : (fun τ ↦ charFlowJac hd U a (τ, ξ)) =ᶠ[𝓝 s] fun τ ↦
      firstCoord (a (toCoord hd 0 ξ)) *
        Real.exp (∫ r in (0 : ℝ)..τ,
          MeasureTheory.fderivDivergence a (charFlow hd U a (r, ξ))) := by
    filter_upwards [hopen.mem_nhds hs] with τ hτ
    exact det_fderiv_charFlow_eq_exp hU ha hτ
  have hcont_div : ContinuousOn
      (fun r ↦ MeasureTheory.fderivDivergence a (charFlow hd U a (r, ξ)))
      (charInterval hd U a ξ) := fun r hr ↦
    (((continuousOn_fderivDivergence_local hU ha1).continuousAt
      (hU.mem_nhds (charFlow_mem hU ha1 hr))).comp_of_eq
      (hasDerivAt_charFlow hU ha1 hr).continuousAt rfl).continuousWithinAt
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen s hs
  have hint : HasDerivAt
      (fun τ ↦ ∫ r in (0 : ℝ)..τ, MeasureTheory.fderivDivergence a (charFlow hd U a (r, ξ)))
      (MeasureTheory.fderivDivergence a (charFlow hd U a (s, ξ))) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hcont_div.mono (hord.uIcc_subset h0I hs)).intervalIntegrable)
      ⟨Metric.ball s r₀, Metric.ball_mem_nhds s hr₀,
        (hcont_div.mono hball).aestronglyMeasurable measurableSet_ball⟩
      (hcont_div.continuousAt (hopen.mem_nhds hs))
  have hexp := (hint.exp.const_mul (firstCoord (a (toCoord hd 0 ξ)))).congr_of_eventuallyEq hev
  refine hexp.congr_deriv ?_
  rw [det_fderiv_charFlow_eq_exp hU ha hs]
  ring

/-- **Proposition `prop_syst_u_k(s)`** (Section 3.2): for each `k ∈ ℤ^{d-1}`, the exact particle
quantities `(x_k, ω_k, u_k)` satisfy the differential system `(syst_part)` for `s > -ℓ`
with initial conditions at `s = 0`. -/
theorem prop_syst_u_k {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {g : CoordinateSpace (d - 1) → ℝ} {S a₀ u : CoordinateSpace d → ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ, DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ,
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ)
    (ε : ℝ) (k : Fin (d - 1) → ℤ) :
    (∀ {s : ℝ}, -ℓ < s →
      HasDerivAt (partPos hd U a ε k) (a (partPos hd U a ε k s)) s ∧
      HasDerivAt (partWeight hd U a ε k)
        (MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s) s ∧
      HasDerivAt (partVal hd U a u ε k)
        (-partVal hd U a u ε k s *
            (MeasureTheory.fderivDivergence a (partPos hd U a ε k s) +
              a₀ (partPos hd U a ε k s)) +
          S (partPos hd U a ε k s)) s) ∧
    (partPos hd U a ε k 0 = toCoord hd 0 (transverseNode d ε k) ∧
      partWeight hd U a ε k 0 =
        ε ^ (d - 1) * firstCoord (a (toCoord hd 0 (transverseNode d ε k))) ∧
      partVal hd U a u ε k 0 = g (transverseNode d ε k)) := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  refine ⟨fun {s} hs ↦ ?_, ?_⟩
  · have hmem_tube : (s, transverseNode d ε k) ∈ omegaTube d ℓ := by
      rw [mem_omegaTube_iff]; exact hs
    have hs_dom : (s, transverseNode d ε k) ∈ charDomain hd U a := hΩ hmem_tube
    have hx_mem : partPos hd U a ε k s ∈ charFlow hd U a '' omegaTube d ℓ :=
      ⟨(s, transverseNode d ε k), hmem_tube, (partPos_def hd U a ε k s).symm⟩
    have hx_d : HasDerivAt (partPos hd U a ε k) (a (partPos hd U a ε k s)) s := by
      refine ((hasDerivAt_charFlow hU ha1 hs_dom).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (partPos_def hd U a ε k τ).symm)).congr_deriv ?_
      rw [partPos_def]
    have hw_d : HasDerivAt (partWeight hd U a ε k)
        (MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s) s := by
      have hjac := (hasDerivAt_charFlowJac hU ha hs_dom).const_mul (ε ^ (d - 1))
      refine (hjac.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (partWeight_def hd U a ε k τ).symm)).congr_deriv ?_
      rw [partWeight_def, partPos_def]
      ring
    have hu_at := hu_diff _ hx_mem
    have ha_at : DifferentiableAt ℝ a (partPos hd U a ε k s) :=
      (ha1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (charFlow_mem hU ha1 hs_dom))
    have hu_d : HasDerivAt (partVal hd U a u ε k)
        (-partVal hd U a u ε k s *
            (MeasureTheory.fderivDivergence a (partPos hd U a ε k s) +
              a₀ (partPos hd U a ε k s)) +
          S (partPos hd U a ε k s)) s := by
      refine ((hu_at.hasFDerivAt.comp_hasDerivAt s hx_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (partVal_def hd U a u ε k τ).symm)).congr_deriv ?_
      have hpde_s := hpde _ hx_mem
      rw [fderivDivergence_smul_at hu_at ha_at] at hpde_s
      change fderiv ℝ u (partPos hd U a ε k s) (a (partPos hd U a ε k s)) = _
      rw [partVal_def]
      linarith
    exact ⟨hx_d, hw_d, hu_d⟩
  · refine ⟨partPos_zero hd U a ε k, ?_, ?_⟩
    · rw [partWeight_def, charFlowJac_zero hU ha1 (hΩ (by simp [hℓ]))]
    · rw [partVal_def, partPos_zero, hbc]

/-- **Corollary `corr_syst_rho_k(s)`** (Section 3.2): for each `k ∈ ℤ^{d-1}`,
$\rho_k(s) = \omega_k(s) u_k(s)$ solves $\rho_k'(s) + a_0(x_k(s))\rho_k(s) = \omega_k(s) S(x_k(s))$
for all `s > -ℓ` with initial condition $\rho_k(0) = \varepsilon^{d-1} a_1(0, \xi_k) g(\xi_k)$. -/
theorem corr_syst_rho_k {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {g : CoordinateSpace (d - 1) → ℝ} {S a₀ u : CoordinateSpace d → ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ, DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ,
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ)
    (ε : ℝ) (k : Fin (d - 1) → ℤ) :
    (∀ {s : ℝ}, -ℓ < s →
      HasDerivAt (partRho hd U a u ε k)
        (-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
          partWeight hd U a ε k s * S (partPos hd U a ε k s)) s) ∧
    partRho hd U a u ε k 0 =
      ε ^ (d - 1) * firstCoord (a (toCoord hd 0 (transverseNode d ε k))) *
        g (transverseNode d ε k) := by
  obtain ⟨hode, hw0⟩ := prop_syst_u_k hU ha hℓ hΩ hu_diff hpde hbc ε k
  refine ⟨fun {s} hs ↦ ?_, ?_⟩
  · obtain ⟨_, hw_d, hu_d⟩ := hode hs
    have hr := hw_d.mul hu_d
    refine (hr.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (partRho_def hd U a u ε k τ).symm)).congr_deriv ?_
    rw [partRho_def]
    ring
  · rw [partRho_def, hw0.2.1, hw0.2.2, mul_assoc]

end ParticleODE

end Papers.arxiv_2511_08774
