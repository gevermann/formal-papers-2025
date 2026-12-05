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

public import Papers.arxiv_2508_17323.LossGradients

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient-Flow Error Evolution and Polar-Aligned Exponential Convergence

Formalizes fixed-direction and jointly-trained gradient-flow evolution laws for the residual
$D(\omega)$ and $D(\tau, \phi)$, the polar-aligned correlation integral $\frac{2\pi}{3} \sum_k a_k
- C(h)$, exponential convergence of the polar-aligned outer weight sum, and the tangential
Riemannian projection on $\mathbb{S}^2$ from Sections 3.2–3.3 and 4.3 of `arXiv:2508.17323v1`
(*Is the Frequency Principle always valid?* by Qijia Zhai). All proofs rely only on standard Lean
axioms.

## Main declarations

* **Fixed-direction gradient flow**: `hasDerivAt_sphereError_fixedDirection_gradientFlow`,
  `hasDerivAt_polarError_fixedDirection_gradientFlow`, `integral_cos_sq_sin_upperHemisphere`,
  `integral_polarError_relu_northPole`, `integral_sphereError_relu_northPole`,
  `hasDerivAt_polarError_northPole_gradientFlow`, `polarAligned_weight_sum_exp_decay`.
* **Jointly-trained Euclidean and Riemannian gradient flow**: `sphereTangentProj`,
  `sphereTangentProj_def`, `sphereTangentProj_apply`, `inner_self_sphereTangentProj`,
  `hasDerivAt_sphereError_joint_euclideanGradientFlow`,
  `hasDerivAt_sphereError_joint_riemannianGradientFlow`.

## Source correspondence

* Section 3.2–3.3 (`sphereharmoic0331.tex`, lines 524–666, 721): `\eqref{DupdateFixedDirPolar}`,
  `\eqref{eq:DupdateNew}`, and polar-aligned weight-sum convergence.
* Section 4.3 (`sphereharmoic0331.tex`, lines 1277–1372): jointly-trained error evolution under
  Euclidean and spherical gradient flows.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous_gd {F : Type*} [NormedAddCommGroup F] {f : S2 → F}
    (hf : Continuous f) : Integrable f (volume : Measure E3).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_sphereError_gd {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {h : S2 → ℝ} (hh : Continuous h) : Continuous (sphereError a w h) := by
  rw [sphereError_def]; exact (continuous_shallowReluSphere a w).sub hh

private lemma continuous_polarError_gd {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) :
    Continuous (Function.uncurry (polarError a w h)) := by
  have heq : Function.uncurry (polarError a w h) =
      fun p : ℝ × ℝ ↦ shallowReluPolar a w p.1 p.2 - h p.1 p.2 :=
    funext fun p ↦ polarError_apply a w h p.1 p.2
  rw [heq]; exact (continuous_shallowReluPolar a w).sub hh

private lemma intervalIntegrable_polar_sin_gd (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) (a b : ℝ) :
    IntervalIntegrable (fun τ ↦ (∫ φ in (0 : ℝ)..(2 * π), F τ φ) * Real.sin τ) volume a b :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * π)).mul
    Real.continuous_sin).intervalIntegrable a b

/-! ### 1. Fixed-Direction Gradient Flow and Polar-Aligned Exponential Convergence -/

/-- Intrinsic gradient-flow evolution of `sphereError` under $da_i / dt = -\partial L / \partial
a_i$ with fixed neuron directions $w_i$. -/
theorem hasDerivAt_sphereError_fixedDirection_gradientFlow {m : ℕ} {a : ℝ → Fin m → ℝ}
    (w : Fin m → E3) (h : S2 → ℝ) {t : ℝ}
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ ω', sphereError (a t) w h ω' * Real.relu (inner ℝ (w i) (ω' : E3))
        ∂(volume : Measure E3).toSphere) t)
    (ω : S2) :
    HasDerivAt (fun s ↦ sphereError (a s) w h ω)
      (-∑ i : Fin m, Real.relu (inner ℝ (w i) (ω : E3)) *
        ∫ ω', sphereError (a t) w h ω' * Real.relu (inner ℝ (w i) (ω' : E3))
          ∂(volume : Measure E3).toSphere) t := by
  refine (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (ha i).mul_const (Real.relu (inner ℝ (w i) (ω : E3)))).sub_const (h ω)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [sphereError_apply, shallowReluSphere_apply])).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Polar-coordinate gradient-flow evolution of `polarError` under fixed neuron directions $w_i$. -/
theorem hasDerivAt_polarError_fixedDirection_gradientFlow {m : ℕ} {a : ℝ → Fin m → ℝ}
    (w : Fin m → E3) (h : ℝ → ℝ → ℝ) {t : ℝ}
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ τ' in (0 : ℝ)..π,
        (∫ φ' in (0 : ℝ)..(2 * π), polarError (a t) w h τ' φ' *
          Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ' φ' : E3))) *
          Real.sin τ') t)
    (τ φ : ℝ) :
    HasDerivAt (fun s ↦ polarError (a s) w h τ φ)
      (-∑ i : Fin m,
        Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ φ : E3)) *
          ∫ τ' in (0 : ℝ)..π,
            (∫ φ' in (0 : ℝ)..(2 * π), polarError (a t) w h τ' φ' *
              Real.relu (inner ℝ (w i) (SphericalHarmonic.colatSpherePoint τ' φ' : E3))) *
              Real.sin τ') t := by
  refine (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (ha i).mul_const (Real.relu (inner ℝ (w i)
      (SphericalHarmonic.colatSpherePoint τ φ : E3)))).sub_const (h τ φ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [polarError_apply, shallowReluPolar_apply,
          shallowReluSphere_apply])).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact upper-hemisphere polar integral $\int_0^{\pi/2} (\int_0^{2\pi} \cos^2\tau \, d\phi)
\sin\tau \, d\tau = \frac{2\pi}{3}$. -/
theorem integral_cos_sq_sin_upperHemisphere :
    (∫ τ in (0 : ℝ)..(π / 2),
      (∫ _ in (0 : ℝ)..(2 * π), (Real.cos τ) ^ 2) * Real.sin τ) = 2 * π / 3 := by
  have hinner : ∀ τ : ℝ, (∫ _ in (0 : ℝ)..(2 * π), (Real.cos τ) ^ 2) * Real.sin τ =
      (2 * π) * ((Real.cos τ) ^ 2 * Real.sin τ) := fun τ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ : ℝ ↦ -(Real.cos τ) ^ 3 / 3)
    (fun τ _ ↦ ((((Real.hasDerivAt_cos τ).fun_pow 3).neg).div_const (3 : ℝ)).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))]
  simp; ring

/-- Polar-aligned error correlation integral: when all neuron directions equal `northPole`,
$\int_0^\pi (\int_0^{2\pi} D(\tau, \phi) \, \mathrm{ReLU}(\cos\tau) \, d\phi) \sin\tau \, d\tau =
\frac{2\pi}{3} \sum_{i=1}^m a_i - C(h)$. -/
theorem integral_polarError_relu_northPole {m : ℕ} (a : Fin m → ℝ) {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    (∫ τ in (0 : ℝ)..π,
      (∫ φ in (0 : ℝ)..(2 * π),
        polarError a (fun _ ↦ northPole) h τ φ * Real.relu (Real.cos τ)) *
        Real.sin τ) =
      (2 * π / 3) * (∑ i : Fin m, a i) - hemisphereTargetMoment h := by
  let F : ℝ → ℝ → ℝ := fun τ φ ↦ polarError a (fun _ ↦ northPole) h τ φ * Real.relu (Real.cos τ)
  have hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    (continuous_polarError_gd a (fun _ ↦ northPole) hh).mul
      (Real.continuous_relu.comp (Real.continuous_cos.comp continuous_fst))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_polar_sin_gd F hF 0 (π / 2))
    (intervalIntegrable_polar_sin_gd F hF (π / 2) π)]
  have hlower : (∫ τ in (π / 2)..π, (∫ φ in (0 : ℝ)..(2 * π), F τ φ) * Real.sin τ) = 0 := by
    refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hτ
    simp [F, Real.relu_of_nonpos
      (Real.cos_nonpos_of_pi_div_two_le_of_le hτ.1 (by linarith [hτ.2, Real.pi_pos]))]
  have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) (π / 2),
      (∫ φ in (0 : ℝ)..(2 * π), F τ φ) * Real.sin τ =
        (∑ i : Fin m, a i) * ((∫ _ in (0 : ℝ)..(2 * π), (Real.cos τ) ^ 2) * Real.sin τ) -
          (∫ φ in (0 : ℝ)..(2 * π), h τ φ) * (Real.cos τ * Real.sin τ) := fun τ hτ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hτ
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩
    have hφ : (fun φ ↦ F τ φ) =
        fun φ ↦ (∑ i : Fin m, a i) * (Real.cos τ) ^ 2 - h τ φ * Real.cos τ := by
      ext φ; simp only [F, polarError_apply, shallowReluPolar_const_northPole,
        Real.relu_of_nonneg hcos]; ring
    have hi_h : IntervalIntegrable (fun φ ↦ h τ φ) volume 0 (2 * π) :=
      (hh.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π)
    rw [hφ, intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (2 * π))
        (hi_h.mul_const (Real.cos τ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    ring
  have hi_cos : IntervalIntegrable
      (fun τ ↦ (∑ i : Fin m, a i) * ((∫ _ in (0 : ℝ)..(2 * π), (Real.cos τ) ^ 2) * Real.sin τ))
      volume 0 (π / 2) :=
    ((Continuous.congr (by fun_prop : Continuous fun τ : ℝ ↦
      (∑ i : Fin m, a i) * ((2 * π) * (Real.cos τ) ^ 2 * Real.sin τ)) fun τ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring)).intervalIntegrable 0 (π / 2)
  have hi_h2 : IntervalIntegrable
      (fun τ ↦ (∫ φ in (0 : ℝ)..(2 * π), h τ φ) * (Real.cos τ * Real.sin τ)) volume 0 (π / 2) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh 0 (2 * π)).mul
      (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable 0 (π / 2)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi_cos hi_h2,
    intervalIntegral.integral_const_mul, integral_cos_sq_sin_upperHemisphere,
    hemisphereTargetMoment_def, hlower, add_zero]
  ring

/-- Intrinsic $\mathbb{S}^2$ surface-integral counterpart of
`integral_polarError_relu_northPole`. -/
theorem integral_sphereError_relu_northPole {m : ℕ} (a : Fin m → ℝ)
    {h : S2 → ℝ} (hh : Continuous h) :
    (∫ ω, sphereError a (fun _ ↦ northPole) h ω * Real.relu (inner ℝ northPole (ω : E3))
      ∂(volume : Measure E3).toSphere) =
      (2 * π / 3) * (∑ i : Fin m, a i) -
        hemisphereTargetMoment (fun τ φ ↦ h (SphericalHarmonic.colatSpherePoint τ φ)) := by
  have hint : Integrable
      (fun ω : S2 ↦ sphereError a (fun _ ↦ northPole) h ω *
        Real.relu (inner ℝ northPole (ω : E3)))
      (volume : Measure E3).toSphere :=
    integrable_toSphere_of_continuous_gd ((continuous_sphereError_gd a (fun _ ↦ northPole) hh).mul
      (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val)))
  rw [SphericalHarmonic.integral_unitSphere3D_real hint]
  simp_rw [sphereError_colatSpherePoint, inner_northPole_colatSpherePoint]
  exact integral_polarError_relu_northPole a (hh.comp continuous_colatSpherePoint)

/-- Closed-form polar-aligned fixed-direction error evolution
$\partial D(\tau, \phi) / \partial t = -\sum_{i=1}^m (\frac{2\pi}{3} \sum_{k=1}^m a_k - C(h)) \,
\mathrm{ReLU}(\cos\tau)$. -/
theorem hasDerivAt_polarError_northPole_gradientFlow {m : ℕ} {a : ℝ → Fin m → ℝ}
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) {t : ℝ}
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ τ' in (0 : ℝ)..π,
        (∫ φ' in (0 : ℝ)..(2 * π), polarError (a t) (fun _ ↦ northPole) h τ' φ' *
          Real.relu (inner ℝ northPole (SphericalHarmonic.colatSpherePoint τ' φ' : E3))) *
          Real.sin τ') t)
    (τ φ : ℝ) :
    HasDerivAt (fun s ↦ polarError (a s) (fun _ ↦ northPole) h τ φ)
      (-∑ _i : Fin m,
        ((2 * π / 3) * (∑ k : Fin m, a t k) - hemisphereTargetMoment h) *
          Real.relu (Real.cos τ)) t := by
  refine (hasDerivAt_polarError_fixedDirection_gradientFlow (fun _ ↦ northPole) h ha τ
    φ).congr_deriv ?_
  simp_rw [inner_northPole_colatSpherePoint, integral_polarError_relu_northPole (a t) hh]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact exponential solution and global $t \to +\infty$ convergence of the polar-aligned outer
weight sum $\sum_{k=1}^m a_k(t) \to \frac{3}{2\pi} C(h)$ under gradient flow. -/
theorem polarAligned_weight_sum_exp_decay {m : ℕ} {a : ℝ → Fin m → ℝ} {h : ℝ → ℝ → ℝ}
    (ha : ∀ i : Fin m, ∀ t : ℝ, HasDerivAt (fun s ↦ a s i)
      (-((2 * π / 3) * (∑ k : Fin m, a t k) - hemisphereTargetMoment h)) t) :
    (∀ t : ℝ, (∑ k : Fin m, a t k) - (3 / (2 * π)) * hemisphereTargetMoment h =
      ((∑ k : Fin m, a 0 k) - (3 / (2 * π)) * hemisphereTargetMoment h) *
        Real.exp (-(2 * π * (m : ℝ) / 3) * t)) ∧
      (1 ≤ m → Filter.Tendsto (fun t : ℝ ↦ ∑ k : Fin m, a t k) Filter.atTop
        (nhds ((3 / (2 * π)) * hemisphereTargetMoment h))) := by
  let C : ℝ := hemisphereTargetMoment h
  let S : ℝ → ℝ := fun t ↦ (∑ k : Fin m, a t k) - (3 / (2 * π)) * C
  let r : ℝ := 2 * π * (m : ℝ) / 3
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (-r * S t) t := fun t ↦ by
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ha i t).sub_const
      ((3 / (2 * π)) * C)).congr_deriv ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, S, r]
    field_simp [hpi]; ring
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t :=
    fun t ↦ (((Real.hasDerivAt_exp (r * t)).comp t
      ((hasDerivAt_id t).const_mul r)).congr_deriv (by ring))
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ S s * Real.exp (r * s)) 0 t := fun t ↦
    ((hS_deriv t).mul (hexp_deriv t)).congr_deriv (by ring)
  have hg_const : ∀ t : ℝ, S t * Real.exp (r * t) = S 0 := fun t ↦ by
    simpa using is_const_of_deriv_eq_zero
      (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  have hsol : ∀ t : ℝ, S t = S 0 * Real.exp (-r * t) := fun t ↦ by
    have hmul := congrArg (· * Real.exp (-r * t)) (hg_const t)
    rwa [mul_assoc, ← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  refine ⟨hsol, fun hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm).bot_lt
  have hr_neg : -r < 0 := by dsimp only [r]; linarith [mul_pos Real.two_pi_pos hm_pos]
  have hS0 : Filter.Tendsto S Filter.atTop (nhds 0) :=
    ((by simpa using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg hr_neg)).const_mul (S 0) :
      Filter.Tendsto (fun t ↦ S 0 * Real.exp (-r * t)) Filter.atTop (nhds 0))).congr
      fun t ↦ (hsol t).symm
  simpa using (hS0.add_const ((3 / (2 * π)) * C)).congr fun t ↦ by simp [S]

/-! ### 2. Jointly-Trained Euclidean and Riemannian Gradient-Flow Error Evolution -/

/-- Orthogonal projection $P_{T_u \mathbb{S}^2}(g) = g - \langle u, g \rangle u$ onto $u^\perp$. -/
def sphereTangentProj (u g : E3) : E3 := g - inner ℝ u g • u

/-- Unapplied definition of `sphereTangentProj`. -/
theorem sphereTangentProj_def : sphereTangentProj = fun u g ↦ g - inner ℝ u g • u := by rfl

/-- Evaluation formula for `sphereTangentProj`. -/
@[simp, grind =] theorem sphereTangentProj_apply (u g : E3) :
    sphereTangentProj u g = g - inner ℝ u g • u := by rfl

/-- Orthogonality $\langle u, P_{T_u \mathbb{S}^2}(g) \rangle = 0$ when $\|u\| = 1$. -/
theorem inner_self_sphereTangentProj {u : E3} (hu : ‖u‖ = 1) (g : E3) :
    inner ℝ u (sphereTangentProj u g) = 0 := by
  rw [sphereTangentProj_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, sub_self]

private lemma hasDerivAt_sphereError_joint_general {m : ℕ} {a : ℝ → Fin m → ℝ}
    {w : ℝ → Fin m → E3} {a' : Fin m → ℝ} {w' : Fin m → E3} (h : S2 → ℝ) {t : ℝ} {ω : S2}
    (hω : ∀ i : Fin m, inner ℝ (w t i) (ω : E3) ≠ 0)
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i) (a' i) t)
    (hw : ∀ i : Fin m, HasDerivAt (fun s ↦ w s i) (w' i) t) :
    HasDerivAt (fun s ↦ sphereError (a s) (w s) h ω)
      (∑ i : Fin m, (a' i * Real.relu (inner ℝ (w t i) (ω : E3)) +
        a t i * (if 0 < inner ℝ (w t i) (ω : E3) then inner ℝ (w' i) (ω : E3) else 0))) t := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun s ↦ a s i * Real.relu (inner ℝ (w s i) (ω : E3)))
        (a' i * Real.relu (inner ℝ (w t i) (ω : E3)) +
          a t i * (if 0 < inner ℝ (w t i) (ω : E3) then inner ℝ (w' i) (ω : E3) else 0)) t := by
    intro i
    have hrelu : HasDerivAt (fun s ↦ Real.relu (inner ℝ (w s i) (ω : E3)))
        (if 0 < inner ℝ (w t i) (ω : E3) then inner ℝ (w' i) (ω : E3) else 0) t := by
      refine ((hasFDerivAt_relu_inner_of_ne_zero (hω i)).comp_hasDerivAt t (hw i)).congr_deriv ?_
      by_cases h0 : 0 < inner ℝ (w t i) (ω : E3)
      · simp only [h0, ↓reduceIte, innerSL_apply_apply]; exact real_inner_comm _ _
      · simp only [h0, ↓reduceIte, zero_apply]
    exact (ha i).mul hrelu
  simp_rw [sphereError_apply, shallowReluSphere_apply]
  simpa using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).sub_const (h ω)

/-- Exact time derivative of `sphereError` away from the neuron equators under ambient Euclidean
gradient flow $da_i / dt = -\partial L / \partial a_i$ and $dw_i / dt = -\nabla_{w_i} L$. -/
theorem hasDerivAt_sphereError_joint_euclideanGradientFlow {m : ℕ} {a : ℝ → Fin m → ℝ}
    {w : ℝ → Fin m → E3} (h : S2 → ℝ) {t : ℝ} {ω : S2}
    (hω : ∀ i : Fin m, inner ℝ (w t i) (ω : E3) ≠ 0)
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
        ∂(volume : Measure E3).toSphere) t)
    (hw : ∀ i : Fin m, HasDerivAt (fun s ↦ w s i)
      (-(a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) t) :
    HasDerivAt (fun s ↦ sphereError (a s) (w s) h ω)
      (-∑ i : Fin m,
        (Real.relu (inner ℝ (w t i) (ω : E3)) *
          (∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
            ∂(volume : Measure E3).toSphere) +
          (a t i) ^ 2 * (if 0 < inner ℝ (w t i) (ω : E3) then
            inner ℝ (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) (ω : E3)
            else 0))) t := by
  refine (hasDerivAt_sphereError_joint_general h hω ha hw).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : 0 < inner ℝ (w t i) (ω : E3) <;>
    simp only [h0, ↓reduceIte, inner_neg_left, real_inner_smul_left] <;> ring

/-- Exact time derivative of `sphereError` and instantaneous unit-norm invariance away from the
neuron equators under Riemannian sphere gradient flow $da_i / dt = -\partial L / \partial a_i$ and
$dw_i / dt = -P_{T_{w_i} \mathbb{S}^2}(\nabla_{w_i} L)$. -/
theorem hasDerivAt_sphereError_joint_riemannianGradientFlow {m : ℕ} {a : ℝ → Fin m → ℝ}
    {w : ℝ → Fin m → E3} (h : S2 → ℝ) {t : ℝ} (hunit : ∀ i : Fin m, ‖w t i‖ = 1) {ω : S2}
    (hω : ∀ i : Fin m, inner ℝ (w t i) (ω : E3) ≠ 0)
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
        ∂(volume : Measure E3).toSphere) t)
    (hw : ∀ i : Fin m, HasDerivAt (fun s ↦ w s i)
      (-sphereTangentProj (w t i)
        (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) t) :
    (∀ i : Fin m, HasDerivAt (fun s ↦ ‖w s i‖ ^ 2) 0 t) ∧
      HasDerivAt (fun s ↦ sphereError (a s) (w s) h ω)
        (-∑ i : Fin m,
          (Real.relu (inner ℝ (w t i) (ω : E3)) *
            (∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
              ∂(volume : Measure E3).toSphere) +
            (a t i) ^ 2 * (if 0 < inner ℝ (w t i) (ω : E3) then
              inner ℝ (sphereTangentProj (w t i)
                (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) (ω : E3)
              else 0))) t := by
  refine ⟨fun i ↦ ((hw i).norm_sq).congr_deriv
    (by rw [inner_neg_right, inner_self_sphereTangentProj (hunit i), neg_zero, mul_zero]), ?_⟩
  refine (hasDerivAt_sphereError_joint_general h hω ha hw).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : sphereTangentProj (w t i)
      (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) =
      a t i • sphereTangentProj (w t i)
        (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) := by
    rw [sphereTangentProj_apply, sphereTangentProj_apply, real_inner_smul_right, smul_sub,
      smul_smul]
  by_cases h0 : 0 < inner ℝ (w t i) (ω : E3) <;>
    simp only [h0, ↓reduceIte, inner_neg_left, hsmul, real_inner_smul_left] <;> ring

end Papers.arxiv_2508_17323
