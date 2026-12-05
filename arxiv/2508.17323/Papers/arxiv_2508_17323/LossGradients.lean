module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.ModalOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact Parameter Derivatives of Network Output and $L^2(\mathbb{S}^2)$ Loss

Formalizes outer-weight and inner-direction derivatives of the shallow ReLU network and its
$L^2(\mathbb{S}^2)$ loss, exact unit-sphere ReLU moments, the loss-gradient sign analysis, and
the active-hemisphere moment vector from Sections 2, 3.2, and 4.3 of `arXiv:2508.17323v1`
(*Is the Frequency Principle always valid?* by Qijia Zhai). Gradient-flow error evolution is
formalized in `GradientDynamics`, and upper-hemisphere mean-value formulas with counterexamples are
formalized in `HemisphereMVT`. All proofs rely only on standard Lean axioms.

## Main declarations

* **Outer-weight derivatives and spherical ReLU moments**: `hasDerivAt_shallowReluSphere_weight`,
  `hasDerivAt_shallowReluPolar_weight`, `hasDerivAt_sphereL2Loss_weight`,
  `hasDerivAt_polarL2Loss_weight`, `integral_relu_inner_sphere`, `integral_relu_inner_sq_sphere`,
  `deriv_sphereL2Loss_weight_northPole_zero_target_ne_neg`.
* **Inner-direction Fréchet derivatives**: `hasFDerivAt_relu_inner_of_ne_zero`,
  `activeHemisphereMoment`, `activeHemisphereMoment_def`,
  `trainedRotationCoeffExact_eq_activeHemisphereMoment`, `hasFDerivAt_sphereL2Loss_direction`.

## Source correspondence

* Section 2 (`sphereharmoic0331.tex`, lines 184–232): `\eqref{trainingode-sphere}`,
  `\eqref{changeofD-sphere}`.
* Section 3.2 (`sphereharmoic0331.tex`, lines 497–557): outer-weight partial derivatives of
  network output and $L^2(\mathbb{S}^2)$ loss.
* Section 4.3 (`sphereharmoic0331.tex`, lines 1304–1372): directional ReLU gradient and
  inner-direction loss gradient.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous {F : Type*} [NormedAddCommGroup F] {f : S2 → F}
    (hf : Continuous f) : Integrable f (volume : Measure E3).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_sphereError {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {h : S2 → ℝ} (hh : Continuous h) : Continuous (sphereError a w h) := by
  rw [sphereError_def]; exact (continuous_shallowReluSphere a w).sub hh

private lemma continuous_polarError {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) :
    Continuous (Function.uncurry (polarError a w h)) := by
  have heq : Function.uncurry (polarError a w h) =
      fun p : ℝ × ℝ ↦ shallowReluPolar a w p.1 p.2 - h p.1 p.2 :=
    funext fun p ↦ polarError_apply a w h p.1 p.2
  rw [heq]; exact (continuous_shallowReluPolar a w).sub hh

private lemma integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, f x + g x + h x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
  have hfg : Integrable (fun x ↦ f x + g x) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h k : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ) :
    (∫ x, f x + g x + h x + k x ∂μ) =
      (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) + (∫ x, k x ∂μ) := by
  have hfgh : Integrable (fun x ↦ f x + g x + h x) μ := (hf.add hg).add hh
  rw [integral_add hfgh hk, integral_add3 hf hg hh]

private lemma intervalIntegral_add3 {f g h : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b) :
    (∫ x in a..b, f x + g x + h x) =
      (∫ x in a..b, f x) + (∫ x in a..b, g x) + (∫ x in a..b, h x) := by
  have hfg : IntervalIntegrable (fun x ↦ f x + g x) volume a b := hf.add hg
  rw [intervalIntegral.integral_add hfg hh, intervalIntegral.integral_add hf hg]

private lemma hasDerivAt_quadratic_shift (c₀ c₁ c₂ x₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + (s - x₀) * c₁ + (1 / 2 : ℝ) * (s - x₀) ^ 2 * c₂) c₁ x₀ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 x₀ := by simpa using (hasDerivAt_id x₀).sub_const x₀
  exact (((hsub.mul_const c₁).const_add c₀).add
    (((hsub.fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const c₂)).congr_deriv (by ring)

/-! ### 1. Exact Outer-Weight Derivatives and Spherical ReLU Moments -/

private lemma shallowReluSphere_update_weight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (i : Fin m) (s : ℝ) (ω : S2) :
    shallowReluSphere (Function.update a i s) w ω =
      shallowReluSphere a w ω + (s - a i) * Real.relu (inner ℝ (w i) (ω : E3)) := by
  classical
  simp only [shallowReluSphere_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ a j * _) (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- Partial derivative $\partial u(\omega) / \partial a_i = \mathrm{ReLU}(\langle w_i, \omega
\rangle)$ of `shallowReluSphere` with respect to the $i$-th outer weight. -/
theorem hasDerivAt_shallowReluSphere_weight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (i : Fin m) (ω : S2) :
    HasDerivAt (fun s : ℝ ↦ shallowReluSphere (Function.update a i s) w ω)
      (Real.relu (inner ℝ (w i) (ω : E3))) (a i) :=
  (hasDerivAt_quadratic_shift (shallowReluSphere a w ω) (Real.relu (inner ℝ (w i) (ω : E3))) 0
    (a i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [shallowReluSphere_update_weight]; ring)

/-- Polar-coordinate outer-weight partial derivative $\partial u(\tau, \phi) / \partial a_i =
\mathrm{ReLU}(\langle w_i, x(\tau, \phi) \rangle)$. -/
theorem hasDerivAt_shallowReluPolar_weight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (i : Fin m) (τ φ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ shallowReluPolar (Function.update a i s) w τ φ)
      (Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ φ : E3))) (a i) :=
  (hasDerivAt_shallowReluSphere_weight a w i
    (SphericalHarmonic.colatSpherePoint τ φ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; exact shallowReluPolar_apply (Function.update a i s) w τ φ)

/-- Exact outer-weight partial derivative $\partial L / \partial a_i = \int_{\mathbb{S}^2} D(\omega)
\, \mathrm{ReLU}(\langle w_i, \omega \rangle) \, d\sigma(\omega)$ of `sphereL2Loss`. -/
theorem hasDerivAt_sphereL2Loss_weight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {h : S2 → ℝ} (hh : Continuous h) (i : Fin m) :
    HasDerivAt (fun s : ℝ ↦ sphereL2Loss (Function.update a i s) w h)
      (∫ ω, sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3))
        ∂(volume : Measure E3).toSphere)
      (a i) := by
  have hD := continuous_sphereError a w hh
  have hr : Continuous (fun ω : S2 ↦ Real.relu (inner ℝ (w i) (ω : E3))) :=
    Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val)
  have hintD2 : Integrable (fun ω ↦ (sphereError a w h ω) ^ 2) (volume : Measure E3).toSphere :=
    integrable_toSphere_of_continuous (hD.pow 2)
  have hintDr : Integrable (fun ω ↦ sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3)))
      (volume : Measure E3).toSphere := integrable_toSphere_of_continuous (hD.mul hr)
  have hintr2 : Integrable (fun ω : S2 ↦ (Real.relu (inner ℝ (w i) (ω : E3))) ^ 2)
      (volume : Measure E3).toSphere := integrable_toSphere_of_continuous (hr.pow 2)
  refine (hasDerivAt_quadratic_shift (sphereL2Loss a w h)
    (∫ ω, sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere)
    (∫ ω : S2, (Real.relu (inner ℝ (w i) (ω : E3))) ^ 2 ∂(volume : Measure E3).toSphere)
    (a i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [sphereL2Loss_apply, sphereL2Loss_apply]
  have hpt : (fun ω ↦ (sphereError (Function.update a i s) w h ω) ^ 2) = fun ω ↦
      (sphereError a w h ω) ^ 2 +
        2 * (s - a i) * (sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3))) +
        (s - a i) ^ 2 * (Real.relu (inner ℝ (w i) (ω : E3))) ^ 2 := by
    ext ω; simp only [sphereError_apply, shallowReluSphere_update_weight]; ring
  rw [hpt, integral_add3 hintD2 (hintDr.const_mul _) (hintr2.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

private lemma intervalIntegrable_polar_sin (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) (a b : ℝ) :
    IntervalIntegrable (fun τ ↦ (∫ φ in (0 : ℝ)..(2 * π), F τ φ) * Real.sin τ) volume a b :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * π)).mul
    Real.continuous_sin).intervalIntegrable a b

private lemma polar_quad_shift_integral (D r : ℝ → ℝ → ℝ)
    (hD : Continuous (Function.uncurry D)) (hr : Continuous (Function.uncurry r)) (δ : ℝ) :
    (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..π,
      (∫ φ in (0 : ℝ)..(2 * π), (D τ φ + δ * r τ φ) ^ 2) * Real.sin τ) =
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), (D τ φ) ^ 2) * Real.sin τ) +
        δ * (∫ τ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), D τ φ * r τ φ) * Real.sin τ) +
        (1 / 2 : ℝ) * δ ^ 2 *
          (∫ τ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), (r τ φ) ^ 2) * Real.sin τ) := by
  have hint1 := intervalIntegrable_polar_sin (fun τ φ ↦ (D τ φ) ^ 2) (hD.pow 2) 0 π
  have hint2 := intervalIntegrable_polar_sin (fun τ φ ↦ D τ φ * r τ φ) (hD.mul hr) 0 π
  have hint3 := intervalIntegrable_polar_sin (fun τ φ ↦ (r τ φ) ^ 2) (hr.pow 2) 0 π
  have hinner : ∀ τ, (∫ φ in (0 : ℝ)..(2 * π), (D τ φ + δ * r τ φ) ^ 2) * Real.sin τ =
      (∫ φ in (0 : ℝ)..(2 * π), (D τ φ) ^ 2) * Real.sin τ +
        2 * δ * ((∫ φ in (0 : ℝ)..(2 * π), D τ φ * r τ φ) * Real.sin τ) +
        δ ^ 2 * ((∫ φ in (0 : ℝ)..(2 * π), (r τ φ) ^ 2) * Real.sin τ) := fun τ ↦ by
    have hDφ : Continuous (fun φ ↦ D τ φ) := hD.comp (continuous_const.prodMk continuous_id)
    have hrφ : Continuous (fun φ ↦ r τ φ) := hr.comp (continuous_const.prodMk continuous_id)
    have hi1 : IntervalIntegrable (fun φ ↦ (D τ φ) ^ 2) volume 0 (2 * π) :=
      (hDφ.pow 2).intervalIntegrable 0 (2 * π)
    have hi2 : IntervalIntegrable (fun φ ↦ D τ φ * r τ φ) volume 0 (2 * π) :=
      (hDφ.mul hrφ).intervalIntegrable 0 (2 * π)
    have hi3 : IntervalIntegrable (fun φ ↦ (r τ φ) ^ 2) volume 0 (2 * π) :=
      (hrφ.pow 2).intervalIntegrable 0 (2 * π)
    have hpt : (fun φ ↦ (D τ φ + δ * r τ φ) ^ 2) =
        fun φ ↦ (D τ φ) ^ 2 + 2 * δ * (D τ φ * r τ φ) + δ ^ 2 * (r τ φ) ^ 2 := by ext φ; ring
    rw [hpt, intervalIntegral_add3 hi1 (hi2.const_mul _) (hi3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral_add3 hint1 (hint2.const_mul _) (hint3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Exact outer-weight partial derivative of `polarL2Loss` for jointly continuous polar targets. -/
theorem hasDerivAt_polarL2Loss_weight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (i : Fin m) :
    HasDerivAt (fun s : ℝ ↦ polarL2Loss (Function.update a i s) w h)
      (∫ τ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π), polarError a w h τ φ *
          Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ φ : E3))) *
          Real.sin τ) (a i) := by
  have hr : Continuous (Function.uncurry fun τ φ ↦
      Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ φ : E3))) :=
    Real.continuous_relu.comp
      (continuous_const.inner (continuous_subtype_val.comp continuous_colatSpherePoint))
  refine (hasDerivAt_quadratic_shift (polarL2Loss a w h) _
    (∫ τ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
      (Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ φ : E3))) ^ 2) * Real.sin τ)
    (a i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [polarL2Loss_apply, polarL2Loss_apply]
  have hcongr : ∀ τ φ, polarError (Function.update a i s) w h τ φ = polarError a w h τ φ +
      (s - a i) * Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ φ : E3)) :=
    fun τ φ ↦ by simp only [polarError_apply, shallowReluPolar_apply,
      shallowReluSphere_update_weight]; ring
  simp_rw [hcongr]
  exact polar_quad_shift_integral (polarError a w h) _ (continuous_polarError a w hh) hr (s - a i)

private lemma integral_relu_pow_inner_sphere {k : ℕ} (hk : k ≠ 0) {u : E3} (hu : ‖u‖ = 1) :
    (∫ ω : S2, (Real.relu (inner ℝ u (ω : E3))) ^ k ∂(volume : Measure E3).toSphere) =
      2 * π / ((k : ℝ) + 1) := by
  let uS : S2 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hcont : Continuous (fun t : ℝ ↦ (Real.relu t) ^ k) := Real.continuous_relu.pow k
  rw [MvPolynomial.integral_toSphere_comp_inner_fin_three uS (hcont.intervalIntegrable (-1) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hneg : (∫ t in (-1 : ℝ)..0, (Real.relu t) ^ k) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [Real.relu_of_nonpos ht.2, zero_pow hk]).trans intervalIntegral.integral_zero
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hsub : (∫ t in (0 : ℝ)..1, (Real.relu t) ^ k) = ∫ t in (0 : ℝ)..1, t ^ k :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [Real.relu_of_nonneg ht.1]
  have hpos : (∫ t in (0 : ℝ)..1, (Real.relu t) ^ k) = 1 / ((k : ℝ) + 1) := by
    rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ (k + 1) / ((k : ℝ) + 1))
        (fun t _ ↦ ((hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)).congr_deriv
          (by push_cast; field_simp [hk1]))
        ((continuous_pow k).intervalIntegrable 0 1)]
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hneg, hpos]; ring

/-- Surface integral $\int_{\mathbb{S}^2} \mathrm{ReLU}(\langle u, \omega \rangle) \,
d\sigma(\omega) = \pi$ for any unit direction $u \in \mathbb{R}^3$ ($\|u\| = 1$). -/
theorem integral_relu_inner_sphere {u : E3} (hu : ‖u‖ = 1) :
    (∫ ω : S2, Real.relu (inner ℝ u (ω : E3)) ∂(volume : Measure E3).toSphere) = π := by
  simpa [pow_one] using (integral_relu_pow_inner_sphere one_ne_zero hu).trans (by norm_num)

/-- Surface integral $\int_{\mathbb{S}^2} \mathrm{ReLU}(\langle u, \omega \rangle)^2 \,
d\sigma(\omega) = \frac{2\pi}{3}$ for any unit direction $u \in \mathbb{R}^3$ ($\|u\| = 1$). -/
theorem integral_relu_inner_sq_sphere {u : E3} (hu : ‖u‖ = 1) :
    (∫ ω : S2, (Real.relu (inner ℝ u (ω : E3))) ^ 2 ∂(volume : Measure E3).toSphere) =
      2 * π / 3 :=
  (integral_relu_pow_inner_sphere two_ne_zero hu).trans (by norm_num)

/-- Counterexample to the negative sign in $\partial L / \partial a_i = -\int_{\mathbb{S}^2} D \,
\mathrm{ReLU}$: at $m = 1$, $a = (1)$, $w = (e_3)$, $h = 0$, the derivative equals $+2\pi / 3 > 0$,
strictly unequal to $-\int_{\mathbb{S}^2} D \, \mathrm{ReLU} = -2\pi / 3$. -/
theorem deriv_sphereL2Loss_weight_northPole_zero_target_ne_neg :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let h : S2 → ℝ := fun _ ↦ 0
    deriv (fun s : ℝ ↦ sphereL2Loss (Function.update a 0 s) w h) (a 0) = 2 * π / 3 ∧
      0 < deriv (fun s : ℝ ↦ sphereL2Loss (Function.update a 0 s) w h) (a 0) ∧
      deriv (fun s : ℝ ↦ sphereL2Loss (Function.update a 0 s) w h) (a 0) ≠
        -∫ ω, sphereError a w h ω * Real.relu (inner ℝ (w 0) (ω : E3))
          ∂(volume : Measure E3).toSphere := by
  intro a w h
  have hderiv := (hasDerivAt_sphereL2Loss_weight a w (continuous_const : Continuous h) 0).deriv
  have hint : (∫ ω, sphereError a w h ω * Real.relu (inner ℝ (w 0) (ω : E3))
      ∂(volume : Measure E3).toSphere) = 2 * π / 3 := by
    have hcongr : (fun ω : S2 ↦ sphereError a w h ω * Real.relu (inner ℝ (w 0) (ω : E3))) =
        fun ω : S2 ↦ (Real.relu (inner ℝ northPole (ω : E3))) ^ 2 := by
      ext ω; simp [a, w, h, sq]
    rw [hcongr, integral_relu_inner_sq_sphere norm_northPole]
  rw [hderiv, hint]
  exact ⟨rfl, by positivity, by linarith [Real.pi_pos]⟩

/-! ### 2. Inner-Direction Fréchet Derivatives and Active-Hemisphere Moment -/

/-- Pointwise Fréchet derivative of $w \mapsto \mathrm{ReLU}(\langle w, x \rangle)$ at $u$ away
from the equatorial hyperplane $\langle u, x \rangle = 0$. -/
theorem hasFDerivAt_relu_inner_of_ne_zero {u x : E3} (hux : inner ℝ u x ≠ 0) :
    HasFDerivAt (fun w : E3 ↦ Real.relu (inner ℝ w x))
      (if 0 < inner ℝ u x then innerSL ℝ x else 0) u := by
  have hcont : Continuous (fun w : E3 ↦ inner ℝ w x) := continuous_id.inner continuous_const
  by_cases hpos : 0 < inner ℝ u x
  · simp only [hpos, ↓reduceIte]
    refine (innerSL ℝ x).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hpos] with w hw
    rw [Real.relu_of_nonneg hw.le, innerSL_apply_apply, real_inner_comm]
  · simp only [hpos, ↓reduceIte]
    have hneg : inner ℝ u x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hux
    refine (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hneg] with w hw
    exact Real.relu_of_nonpos hw.le

/-- Active-hemisphere error moment vector $\int_{\langle u, \omega \rangle > 0} D(\omega) \,
\omega \, d\sigma(\omega) \in \mathbb{R}^3$ driving the inner-direction loss gradient. -/
def activeHemisphereMoment (u : E3) (D : S2 → ℝ) : E3 :=
  ∫ ω, (if 0 < inner ℝ u (ω : E3) then D ω else 0) • (ω : E3) ∂(volume : Measure E3).toSphere

/-- Explicit integral definition of `activeHemisphereMoment`. -/
theorem activeHemisphereMoment_def (u : E3) (D : S2 → ℝ) :
    activeHemisphereMoment u D =
      ∫ ω, (if 0 < inner ℝ u (ω : E3) then D ω else 0) • (ω : E3)
        ∂(volume : Measure E3).toSphere := by rfl

/-- Rewriting `trainedRotationCoeffExact` in terms of `activeHemisphereMoment`. -/
theorem trainedRotationCoeffExact_eq_activeHemisphereMoment {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → E3) (D : S2 → ℝ) (ℓ : ℕ) (j : ℤ) :
    trainedRotationCoeffExact a w D ℓ j =
      -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          (activeHemisphereMoment (w i) D) := by
  rw [trainedRotationCoeffExact_apply]
  rfl

private lemma integrable_activeHemisphere_smul (u : E3) {D : S2 → ℝ} (hD : Continuous D) :
    Integrable (fun ω : S2 ↦ (if 0 < inner ℝ u (ω : E3) then D ω else 0) • (ω : E3))
      (volume : Measure E3).toSphere := by
  have hcont : Continuous (fun ω : S2 ↦ inner ℝ u (ω : E3)) :=
    continuous_const.inner continuous_subtype_val
  let S : Set S2 := {ω : S2 | 0 < inner ℝ u (ω : E3)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  refine ((integrable_toSphere_of_continuous (hD.smul continuous_subtype_val)).indicator hS).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : 0 < inner ℝ u (ω : E3)
  · simp [S, h]
  · simp [S, h]

private lemma integrable_activeHemisphere_scalar (u : E3) {f : S2 → ℝ} (hf : Continuous f) :
    Integrable (fun ω : S2 ↦ if 0 < inner ℝ u (ω : E3) then f ω else 0)
      (volume : Measure E3).toSphere := by
  have hcont : Continuous (fun ω : S2 ↦ inner ℝ u (ω : E3)) :=
    continuous_const.inner continuous_subtype_val
  let S : Set S2 := {ω : S2 | 0 < inner ℝ u (ω : E3)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  refine ((integrable_toSphere_of_continuous hf).indicator hS).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : 0 < inner ℝ u (ω : E3)
  · simp [S, h]
  · simp [S, h]

private lemma shallowReluSphere_update_direction {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (i : Fin m) (u : E3) (ω : S2) :
    shallowReluSphere a (Function.update w i u) ω =
      shallowReluSphere a w ω +
        a i * (Real.relu (inner ℝ u (ω : E3)) - Real.relu (inner ℝ (w i) (ω : E3))) := by
  classical
  simp only [shallowReluSphere_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ a j * _) (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

private lemma intervalIntegrable_indicator_band (c : ℝ) :
    IntervalIntegrable ((Set.Icc (-c) c).indicator (fun _ ↦ (1 : ℝ))) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc

private lemma integral_indicator_band_toSphere_le (uS : S2) {c : ℝ} (hc : 0 ≤ c) :
    (∫ ω : S2, (Set.Icc (-c) c).indicator (fun _ ↦ (1 : ℝ))
      (inner ℝ (uS : E3) (ω : E3)) ∂(volume : Measure E3).toSphere) ≤ 4 * π * c := by
  rw [MvPolynomial.integral_toSphere_comp_inner_fin_three uS (intervalIntegrable_indicator_band c),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hvol : volume (Set.Icc (-c) c) = ENNReal.ofReal (2 * c) := by
    rw [Real.volume_Icc, show c - -c = 2 * c by ring]
  have hle : (volume (Set.Ioc (-1 : ℝ) 1 ∩ Set.Icc (-c) c)).toReal ≤ 2 * c :=
    (ENNReal.toReal_mono (hvol ▸ ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)).trans_eq
      (by rw [hvol, ENNReal.toReal_ofReal (by positivity)])
  nlinarith [Real.pi_pos]

/-- Exact Fréchet derivative of `sphereL2Loss` with respect to the $i$-th direction vector $w_i$ at
any nonzero $w_i \neq 0$. -/
theorem hasFDerivAt_sphereL2Loss_direction {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {i : Fin m} (hw : w i ≠ 0) {h : S2 → ℝ} (hh : Continuous h) :
    HasFDerivAt (fun u : E3 ↦ sphereL2Loss a (Function.update w i u) h)
      (innerSL ℝ (a i • activeHemisphereMoment (w i) (sphereError a w h))) (w i) := by
  let D := sphereError a w h
  have hD := continuous_sphereError a w hh
  have hwnorm : 0 < ‖w i‖ := norm_pos_iff.mpr hw
  let uS : S2 := ⟨‖w i‖⁻¹ • w i, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm.ne'])⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (D northPoleSphere)).trans (hM northPoleSphere trivial)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := |a i| * (8 * π * M / ‖w i‖) + (1 / 2 : ℝ) * (a i) ^ 2 * (4 * π)
  have hbound : ∀ v : E3,
      ‖sphereL2Loss a (Function.update w i (w i + v)) h - sphereL2Loss a w h -
          (innerSL ℝ (a i • activeHemisphereMoment (w i) D)) v‖ ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    let r : S2 → ℝ := fun ω ↦
      Real.relu (inner ℝ (w i + v) (ω : E3)) - Real.relu (inner ℝ (w i) (ω : E3))
    let lin : S2 → ℝ := fun ω ↦ if 0 < inner ℝ (w i) (ω : E3) then inner ℝ v (ω : E3) else 0
    let δ : S2 → ℝ := fun ω ↦ r ω - lin ω
    have hr_cont : Continuous r :=
      (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val)).sub
        (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))
    have hr2_int : Integrable (fun ω ↦ (r ω) ^ 2) (volume : Measure E3).toSphere :=
      integrable_toSphere_of_continuous (hr_cont.pow 2)
    have hD2_int : Integrable (fun ω ↦ (D ω) ^ 2) (volume : Measure E3).toSphere :=
      integrable_toSphere_of_continuous (hD.pow 2)
    have hv_cont : Continuous (fun ω : S2 ↦ inner ℝ v (ω : E3)) :=
      (continuous_const : Continuous fun _ : S2 ↦ v).inner continuous_subtype_val
    have hDlin_int : Integrable (fun ω ↦ D ω * lin ω) (volume : Measure E3).toSphere :=
      (integrable_activeHemisphere_scalar (w i)
        (hD.mul hv_cont : Continuous fun ω ↦ D ω * inner ℝ v (ω : E3))).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h0 : 0 < inner ℝ (w i) (ω : E3) <;>
            simp only [lin, h0, ↓reduceIte, mul_zero, Pi.mul_apply, D])
    have hDδ_int : Integrable (fun ω ↦ D ω * δ ω) (volume : Measure E3).toSphere :=
      ((integrable_toSphere_of_continuous
        (hD.mul hr_cont : Continuous fun ω ↦ D ω * r ω)).sub hDlin_int).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [δ, Pi.sub_apply, Pi.mul_apply, D]; ring)
    have hL_eq : (innerSL ℝ (a i • activeHemisphereMoment (w i) D)) v =
        a i * ∫ ω, D ω * lin ω ∂(volume : Measure E3).toSphere := by
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm, ← innerSL_apply_apply ℝ v,
        activeHemisphereMoment_def,
        ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v)
          (integrable_activeHemisphere_smul (w i) hD)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_smul_right]
      by_cases h0 : 0 < inner ℝ (w i) (ω : E3) <;>
        simp only [lin, h0, ↓reduceIte, zero_mul, mul_zero, D]
    have hrem_eq : sphereL2Loss a (Function.update w i (w i + v)) h - sphereL2Loss a w h -
        (innerSL ℝ (a i • activeHemisphereMoment (w i) D)) v =
        a i * (∫ ω, D ω * δ ω ∂(volume : Measure E3).toSphere) +
          (1 / 2 : ℝ) * (a i) ^ 2 * (∫ ω, (r ω) ^ 2 ∂(volume : Measure E3).toSphere) := by
      rw [hL_eq, sphereL2Loss_apply, sphereL2Loss_apply]
      have hpt : (fun ω ↦ (sphereError a (Function.update w i (w i + v)) h ω) ^ 2) =
          fun ω ↦ (D ω) ^ 2 + 2 * a i * (D ω * lin ω) + 2 * a i * (D ω * δ ω) +
            (a i) ^ 2 * (r ω) ^ 2 := by
        ext ω; simp only [sphereError_apply, shallowReluSphere_update_direction, D, r, δ]; ring
      rw [hpt, integral_add4 hD2_int (hDlin_int.const_mul _) (hDδ_int.const_mul _)
          (hr2_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    have hr_le : ∀ ω : S2, |r ω| ≤ ‖v‖ := fun ω ↦ by
      have h1 : |r ω| ≤ |inner ℝ (w i + v) (ω : E3) - inner ℝ (w i) (ω : E3)| :=
        Real.abs_relu_sub_relu_le (inner ℝ (w i + v) (ω : E3)) (inner ℝ (w i) (ω : E3))
      rw [inner_add_left, add_sub_cancel_left] at h1
      exact h1.trans ((abs_real_inner_le_norm v (ω : E3)).trans
        (by rw [mem_sphere_zero_iff_norm.mp ω.2, mul_one]))
    have hr2_int_le : |∫ ω, (r ω) ^ 2 ∂(volume : Measure E3).toSphere| ≤ 4 * π * ‖v‖ ^ 2 := by
      rw [abs_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg (r ω))]
      refine (integral_mono hr2_int (integrable_const (‖v‖ ^ 2)) fun ω ↦ ?_).trans_eq ?_
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr_le ω) 2
      · rw [integral_const, MvPolynomial.toSphere_volume_fin_three_real_univ, smul_eq_mul]
    let c : ℝ := ‖v‖ / ‖w i‖
    have hDδ_pt : ∀ ω : S2, |D ω * δ ω| ≤ (2 * M * ‖v‖) *
        (Set.Icc (-c) c).indicator (fun _ ↦ (1 : ℝ)) (inner ℝ (uS : E3) (ω : E3)) := fun ω ↦ by
      have hD_le : |D ω| ≤ M := by simpa only [Real.norm_eq_abs] using hM ω trivial
      have hv_le : |inner ℝ v (ω : E3)| ≤ ‖v‖ :=
        (abs_real_inner_le_norm v (ω : E3)).trans (by rw [mem_sphere_zero_iff_norm.mp ω.2, mul_one])
      have hu_rel : inner ℝ (w i) (ω : E3) = ‖w i‖ * inner ℝ (uS : E3) (ω : E3) := by
        change inner ℝ (w i) _ = ‖w i‖ * inner ℝ (‖w i‖⁻¹ • w i) _
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hwnorm.ne', one_mul]
      by_cases hband : inner ℝ (uS : E3) (ω : E3) ∈ Set.Icc (-c) c
      · rw [Set.indicator_of_mem hband, mul_one, abs_mul]
        have hlin_le : |lin ω| ≤ ‖v‖ := by
          by_cases h0 : 0 < inner ℝ (w i) (ω : E3) <;> simp [lin, h0, hv_le]
        have hsub_le : |r ω - lin ω| ≤ |r ω| + |lin ω| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (r ω) (lin ω)
        have hδ_le : |δ ω| ≤ 2 * ‖v‖ := hsub_le.trans (by linarith [hr_le ω, hlin_le])
        exact (mul_le_mul hD_le hδ_le (abs_nonneg _) hM0).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hband, mul_zero]
        have habs_gt : c < |inner ℝ (uS : E3) (ω : E3)| :=
          lt_of_not_ge (by rwa [Set.mem_Icc, ← abs_le] at hband)
        have hw_gt : ‖v‖ < |inner ℝ (w i) (ω : E3)| := by
          rw [hu_rel, abs_mul, abs_of_pos hwnorm]; exact (div_lt_iff₀' hwnorm).mp habs_gt
        have hδ0 : δ ω = 0 := by
          dsimp only [δ, r, lin]
          by_cases h0 : 0 < inner ℝ (w i) (ω : E3)
          · have hpos' : 0 ≤ inner ℝ (w i + v) (ω : E3) := by
              rw [inner_add_left]; linarith [abs_of_pos h0, neg_le_of_abs_le hv_le]
            simp only [h0, ↓reduceIte]
            rw [Real.relu_of_nonneg hpos', Real.relu_of_nonneg h0.le, inner_add_left]
            ring
          · have hle0 : inner ℝ (w i) (ω : E3) ≤ 0 := not_lt.mp h0
            have hneg' : inner ℝ (w i + v) (ω : E3) ≤ 0 := by
              rw [inner_add_left]; linarith [abs_of_nonpos hle0, le_of_abs_le hv_le]
            simp only [h0, ↓reduceIte, Real.relu_of_nonpos hneg', Real.relu_of_nonpos hle0,
              sub_zero]
        simp [hδ0]
    have hint_band := (MvPolynomial.integrable_toSphere_comp_inner_fin_three uS
      (intervalIntegrable_indicator_band c)).const_mul (2 * M * ‖v‖)
    have hDδ_int_le : |∫ ω, D ω * δ ω ∂(volume : Measure E3).toSphere| ≤
        (8 * π * M / ‖w i‖) * ‖v‖ ^ 2 := by
      have h1 : |∫ ω, D ω * δ ω ∂(volume : Measure E3).toSphere| ≤
          ∫ ω, |D ω * δ ω| ∂(volume : Measure E3).toSphere := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ D ω * δ ω)
      have h2 := integral_mono hDδ_int.abs hint_band hDδ_pt
      rw [integral_const_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left
        (integral_indicator_band_toSphere_le uS (div_nonneg (norm_nonneg v) hwnorm.le))
        (by positivity : 0 ≤ 2 * M * ‖v‖)
      have h4 : (2 * M * ‖v‖) * (4 * π * c) = (8 * π * M / ‖w i‖) * ‖v‖ ^ 2 := by
        dsimp only [c]; field_simp [hwnorm.ne']; ring
      linarith
    rw [hrem_eq, Real.norm_eq_abs]
    have htri := (abs_add_le (a i * ∫ ω, D ω * δ ω ∂(volume : Measure E3).toSphere)
      ((1 / 2 : ℝ) * (a i) ^ 2 * ∫ ω, (r ω) ^ 2 ∂(volume : Measure E3).toSphere)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (a i) ^ 2)])
    have hmul1 := mul_le_mul_of_nonneg_left hDδ_int_le (abs_nonneg (a i))
    have hmul2 := mul_le_mul_of_nonneg_left hr2_int_le
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (a i) ^ 2)
    dsimp only [C]; linarith
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hCpos : 0 < |C| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E3) (div_pos hε hCpos)] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  rw [Function.update_eq_self]
  have h1 : C * ‖v‖ ^ 2 ≤ (|C| + 1) * ‖v‖ * ‖v‖ := by
    have := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C| + 1) (sq_nonneg ‖v‖)
    linarith [show (|C| + 1) * ‖v‖ ^ 2 = (|C| + 1) * ‖v‖ * ‖v‖ by ring]
  exact (hbound v).trans (h1.trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' hCpos).mp hv.le) (norm_nonneg v)))

end Papers.arxiv_2508_17323
