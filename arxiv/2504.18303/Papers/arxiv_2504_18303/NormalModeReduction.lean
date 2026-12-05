module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2504_18303.TangentialReduction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Tangential Fourier Transform and Damped Operator Identities

This module develops the tangential space-time Fourier transform `(t, x₁) ↦ (δ, η)` and operator
differentiation identities for Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of
current vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`, under standard Lean
axioms.

Specifically, we:
1. Define `tangentialFourier2D` matching the Fourier convention of `WeightedSobolev.lean`, prove its
   equivalence to the 2D `EuclideanSpace` integral, and establish integration-by-parts identities
   mapping `∂_t ↦ iδ`, `∂₁ ↦ iη`, `∂_{tt}^2 ↦ -δ²`, and `∂_{11}^2 ↦ -η²` on regular tangential
   profiles (`TangentialFourierReg`).
2. Prove Fourier differentiation identities for the damped operators `dampedTimeOp` and
   `dampedConvectiveOp` (first and second order) and commute normal derivatives `∂₃`, `∂₃₃²` and
   `spatialLaplacian_xz` under the tangential Fourier integral via `NormalParametricFourierReg`.

Space-time reduction to `(4.1*)`–`(4.2*)`, Theorem 2.1, and the Schwartz–Sobolev bridge to
`SolvesRepairedFrontEq` and `front_wellPosedness` continue in
`Papers/arxiv_2504_18303/SpacetimeNormalMode.lean`.

## Main declarations

- **Tangential space-time Fourier transform and integration by parts**:
  `tangentialFourier2D`, `tangentialFourier2D_eq_euclidean_integral`, `TangentialFourierReg`,
  `tangentialFourier2D_deriv_t`, `tangentialFourier2D_deriv_x`, `tangentialFourier2D_deriv_tt`,
  `tangentialFourier2D_deriv_xx`.
- **Damped operator Fourier identities and normal parametric differentiation**:
  `tangentialFourier2D_linear_comb`, `tangentialFourier2D_add`, `tangentialFourier2D_const_mul`,
  `tangentialFourier2D_dampedTimeOp`, `tangentialFourier2D_dampedTimeOp_deriv_x`,
  `tangentialFourier2D_dampedTimeOp_iter2`, `tangentialFourier2D_tangentialPartial0_iter2`,
  `TangentialConvectiveReg`, `tangentialFourier2D_dampedConvectiveOp`,
  `tangentialFourier2D_dampedConvectiveOp_iter2`, `hasDerivAt_tangentialFourier2D`,
  `tangentialFourier2D_deriv_z`, `tangentialFourier2D_partialDeriv3_liftScalar2D`,
  `NormalParametricFourierReg`, `NormalParametricFourierReg.hasDerivAt_hat`,
  `NormalParametricFourierReg.deriv_hat_eq`, `NormalParametricFourierReg.deriv_deriv_hat_eq`,
  `tangentialFourier2D_spatialLaplacian_xz`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 2.1 (`(3.5*)`–`(3.6*)`, lines 655–670) and Section 3 (`(4.1*)`–`(4.2*)`,
  lines 833–849): tangential `(t, x₁) ↦ (δ, η)` Fourier transform, operator symbol identities,
  and normal-derivative commutation.
- Section 2 (Notation 2.3, lines 717–726): Fourier convention bridge
  `tangentialFourier2D_eq_euclidean_integral`.

## Formalization Notes

None in the Fourier transform and operator-commutation identities here; see
`TangentialReduction.lean`, `NormalModeODE.lean`, and `Section3Counterexamples.lean` for Section 2–3
typographical and omitted-factor notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Tangential Space-Time Fourier Transform and Differentiation Identities -/

/-- Tangential 2D space-time Fourier transform in $(t, x_1)$ evaluated at dual angular frequency
$(\delta, \eta) \in \mathbb{R}^2$:
$$\hat{\varphi}(\delta, \eta) = \iint_{\mathbb{R}^2} e^{-i(t\delta + x_1\eta)}
\varphi(t, x_1)\,\mathrm{d}t\,\mathrm{d}x_1,$$
matching the real-inner-product convention of `sobolevFourierHat_schwartz_ae_eq_integral`. -/
def tangentialFourier2D (φ : ℝ → ℝ → ℂ) (δ η : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * φ p.1 p.2

theorem tangentialFourier2D_def (φ : ℝ → ℝ → ℂ) :
    tangentialFourier2D φ = fun δ η ↦
      ∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * φ p.1 p.2 := by
  unfold tangentialFourier2D; rfl

@[simp, grind =]
theorem tangentialFourier2D_apply (φ : ℝ → ℝ → ℂ) (δ η : ℝ) :
    tangentialFourier2D φ δ η =
      ∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * φ p.1 p.2 := by
  rw [tangentialFourier2D_def]

/-- Equivalence between `tangentialFourier2D` and the 2D `EuclideanSpace` integral matching
`sobolevFourierHat_schwartz_ae_eq_integral`. -/
theorem tangentialFourier2D_eq_euclidean_integral (φ : ℝ → ℝ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    tangentialFourier2D φ (ξ 0) (ξ 1) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) * φ (x 0) (x 1) := by
  rw [tangentialFourier2D_apply]
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    exact h2.comp h1
  rw [← he_mp.integral_comp']
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have hp0 : e p 0 = p.1 := rfl
  have hp1 : e p 1 = p.2 := rfl
  have hinner : ⟪e p, ξ⟫_ℝ = p.1 * ξ 0 + p.2 * ξ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hp0, hp1]; simp [mul_comm]
  rw [hp0, hp1, hinner]

private lemma norm_exp_neg_phase_eq_one (r : ℝ) :
    ‖Complex.exp (-(r : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-(r : ℂ) * I).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma integrable_real_to_complex {g : ℝ × ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun p : ℝ × ℝ ↦ (g p : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp hg

private lemma integrable_phase_mul {g : ℝ × ℝ → ℝ} (hg : Integrable g volume) (δ η : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (g p : ℂ))
      volume := by
  have hc := integrable_real_to_complex hg
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (g p : ℂ)) volume :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I))
      |>.aestronglyMeasurable.mul hc.aestronglyMeasurable
  refine Integrable.mono' (hc.norm) hm (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_exp_neg_phase_eq_one, one_mul]

/-- Regular tangential profile assumptions ensuring that $u, \partial_t u, \partial_{tt}^2 u,
\partial_1 u, \partial_{11}^2 u$ are integrable on $\mathbb{R}^2$ and decay at infinity along
coordinate lines so integration by parts holds without boundary terms. -/
structure TangentialFourierReg (u : ℝ → ℝ → ℝ) : Prop where
  contDiff2 : ContDiff ℝ 2 (Function.uncurry u)
  int_u : Integrable (Function.uncurry u) volume
  int_dt : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) volume
  int_dx : Integrable (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) volume
  int_dtt : Integrable (fun p : ℝ × ℝ ↦ deriv (deriv fun s ↦ u s p.2) p.1) volume
  int_dxx : Integrable (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) volume
  tendsto_t : ∀ x₁,
    Tendsto (fun t ↦ u t x₁) atTop (𝓝 0) ∧ Tendsto (fun t ↦ u t x₁) atBot (𝓝 0)
  tendsto_x : ∀ t,
    Tendsto (fun x₁ ↦ u t x₁) atTop (𝓝 0) ∧ Tendsto (fun x₁ ↦ u t x₁) atBot (𝓝 0)
  tendsto_dt : ∀ x₁,
    Tendsto (fun t ↦ deriv (fun s ↦ u s x₁) t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ deriv (fun s ↦ u s x₁) t) atBot (𝓝 0)
  tendsto_dx : ∀ t,
    Tendsto (fun x₁ ↦ deriv (u t) x₁) atTop (𝓝 0) ∧
    Tendsto (fun x₁ ↦ deriv (u t) x₁) atBot (𝓝 0)

private lemma hasDerivAt_cexp_phase (a r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s * a : ℝ) * I))
      ((-I * (a : ℂ)) * Complex.exp (-(r * a : ℝ) * I)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * (a : ℂ)) * I) (-I * (a : ℂ)) r := by
    convert ((h1.mul_const (a : ℂ)).neg).mul_const I using 1; simp; ring
  have h3 := (Complex.hasDerivAt_exp _).comp r h2
  refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · congr 1; push_cast; ring
  · push_cast; ring

private lemma ibp_1d_phase (a : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hint₀ : Integrable (fun s : ℝ ↦ Complex.exp (-(s * a : ℝ) * I) * (g s : ℂ)) volume)
    (hint₁ : Integrable (fun s : ℝ ↦ Complex.exp (-(s * a : ℝ) * I) * ((deriv g s : ℝ) : ℂ))
      volume)
    (hlimTop : Tendsto g atTop (𝓝 0)) (hlimBot : Tendsto g atBot (𝓝 0)) :
    (∫ s : ℝ, Complex.exp (-(s * a : ℝ) * I) * ((deriv g s : ℝ) : ℂ)) =
      (I * (a : ℂ)) * (∫ s : ℝ, Complex.exp (-(s * a : ℝ) * I) * (g s : ℂ)) := by
  let F : ℝ → ℂ := fun s ↦ Complex.exp (-(s * a : ℝ) * I) * (g s : ℂ)
  let F' : ℝ → ℂ := fun s ↦
    (-I * (a : ℂ)) * F s + Complex.exp (-(s * a : ℝ) * I) * ((deriv g s : ℝ) : ℂ)
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s ↦ by
    have hg' : HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) ((deriv g s : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hg s).hasDerivAt
    convert (hasDerivAt_cexp_phase a s).mul hg' using 1
    dsimp only [F, F']; ring
  have hintF' : Integrable F' volume := (hint₀.const_mul (-I * (a : ℂ))).add hint₁
  have hlim_tend : ∀ {l : Filter ℝ}, Tendsto g l (𝓝 0) → Tendsto F l (𝓝 0) := fun ht ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
    refine ht.congr fun s ↦ ?_
    dsimp only [F]
    rw [norm_mul, norm_exp_neg_phase_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hftc :=
    integral_of_hasDerivAt_of_tendsto hderiv hintF' (hlim_tend hlimBot) (hlim_tend hlimTop)
  rw [sub_self, integral_add (hint₀.const_mul (-I * (a : ℂ))) hint₁, integral_const_mul] at hftc
  linear_combination hftc

private lemma diff_t_slice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (x₁ : ℝ) :
    Differentiable ℝ (fun s ↦ u s x₁) :=
  ((hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero

private lemma diff_x_slice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    Differentiable ℝ (u t) :=
  ((hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero

private lemma diff_dt_slice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (x₁ : ℝ) :
    Differentiable ℝ (fun s ↦ deriv (fun r ↦ u r x₁) s) := by
  have h2 : ContDiff ℝ 2 (fun s ↦ u s x₁) := hu.comp (contDiff_id.prodMk contDiff_const)
  exact ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2.differentiable one_ne_zero

private lemma diff_dx_slice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    Differentiable ℝ (deriv (u t)) := by
  have h2 : ContDiff ℝ 2 (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  exact ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2.differentiable one_ne_zero

/-- Tangential Fourier identity $\widehat{\partial_t u}(\delta, \eta) =
i\delta\,\hat{u}(\delta, \eta)$. -/
theorem tangentialFourier2D_deriv_t {u : ℝ → ℝ → ℝ} (hu : TangentialFourierReg u)
    (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) δ η =
      (I * (δ : ℂ)) * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by
  have hint_u : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (u p.1 p.2 : ℂ)) (volume.prod volume) :=
    integrable_phase_mul hu.int_u δ η
  have hint_dt : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (fun s ↦ u s p.2) p.1 : ℝ) : ℂ))
      (volume.prod volume) := integrable_phase_mul hu.int_dt δ η
  rw [tangentialFourier2D_apply, tangentialFourier2D_apply]
  change (∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) *
      ((deriv (fun s ↦ u s p.2) p.1 : ℝ) : ℂ) ∂(volume.prod volume)) =
    (I * (δ : ℂ)) * ∫ p : ℝ × ℝ,
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (u p.1 p.2 : ℂ) ∂(volume.prod volume)
  rw [integral_prod_symm _ hint_dt, integral_prod_symm _ hint_u, ← integral_const_mul]
  have hae_u := ((integrable_prod_iff' hint_u.aestronglyMeasurable).mp hint_u).1
  have hae_dt := ((integrable_prod_iff' hint_dt.aestronglyMeasurable).mp hint_dt).1
  refine integral_congr_ae ?_
  filter_upwards [hae_u, hae_dt] with x₁ hx_u hx_dt
  have hfac_u : (fun t ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) * (u t x₁ : ℂ)) =
      fun t ↦ Complex.exp (-(x₁ * η : ℝ) * I) *
        (Complex.exp (-(t * δ : ℝ) * I) * (u t x₁ : ℂ)) := by
    ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hfac_dt : (fun t ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
        ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) =
      fun t ↦ Complex.exp (-(x₁ * η : ℝ) * I) *
        (Complex.exp (-(t * δ : ℝ) * I) * ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) := by
    ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint₀ : Integrable (fun t ↦ Complex.exp (-(t * δ : ℝ) * I) * (u t x₁ : ℂ)) volume := by
    have hinv := hx_u.const_mul (Complex.exp ((x₁ * η : ℝ) * I))
    refine hinv.congr (.of_forall fun t ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint₁ : Integrable
      (fun t ↦ Complex.exp (-(t * δ : ℝ) * I) * ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) volume := by
    have hinv := hx_dt.const_mul (Complex.exp ((x₁ * η : ℝ) * I))
    refine hinv.congr (.of_forall fun t ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac_dt, hfac_u, integral_const_mul, integral_const_mul,
    ibp_1d_phase δ (diff_t_slice hu.contDiff2 x₁) hint₀ hint₁
      (hu.tendsto_t x₁).1 (hu.tendsto_t x₁).2]
  ring

/-- Tangential Fourier identity $\widehat{\partial_1 u}(\delta, \eta) =
i\eta\,\hat{u}(\delta, \eta)$. -/
theorem tangentialFourier2D_deriv_x {u : ℝ → ℝ → ℝ} (hu : TangentialFourierReg u)
    (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((deriv (u t) x₁ : ℝ) : ℂ)) δ η =
      (I * (η : ℂ)) * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by
  have hint_u : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (u p.1 p.2 : ℂ)) (volume.prod volume) :=
    integrable_phase_mul hu.int_u δ η
  have hint_dx : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (u p.1) p.2 : ℝ) : ℂ))
      (volume.prod volume) := integrable_phase_mul hu.int_dx δ η
  rw [tangentialFourier2D_apply, tangentialFourier2D_apply]
  change (∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) *
      ((deriv (u p.1) p.2 : ℝ) : ℂ) ∂(volume.prod volume)) =
    (I * (η : ℂ)) * ∫ p : ℝ × ℝ,
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (u p.1 p.2 : ℂ) ∂(volume.prod volume)
  rw [integral_prod _ hint_dx, integral_prod _ hint_u, ← integral_const_mul]
  have hae_u := ((integrable_prod_iff hint_u.aestronglyMeasurable).mp hint_u).1
  have hae_dx := ((integrable_prod_iff hint_dx.aestronglyMeasurable).mp hint_dx).1
  refine integral_congr_ae ?_
  filter_upwards [hae_u, hae_dx] with t ht_u ht_dx
  have hfac_u : (fun x₁ ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) * (u t x₁ : ℂ)) =
      fun x₁ ↦ Complex.exp (-(t * δ : ℝ) * I) *
        (Complex.exp (-(x₁ * η : ℝ) * I) * (u t x₁ : ℂ)) := by
    ext x₁; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hfac_dx : (fun x₁ ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
        ((deriv (u t) x₁ : ℝ) : ℂ)) =
      fun x₁ ↦ Complex.exp (-(t * δ : ℝ) * I) *
        (Complex.exp (-(x₁ * η : ℝ) * I) * ((deriv (u t) x₁ : ℝ) : ℂ)) := by
    ext x₁; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint₀ : Integrable (fun x₁ ↦ Complex.exp (-(x₁ * η : ℝ) * I) * (u t x₁ : ℂ)) volume := by
    have hinv := ht_u.const_mul (Complex.exp ((t * δ : ℝ) * I))
    refine hinv.congr (.of_forall fun x₁ ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint₁ : Integrable
      (fun x₁ ↦ Complex.exp (-(x₁ * η : ℝ) * I) * ((deriv (u t) x₁ : ℝ) : ℂ)) volume := by
    have hinv := ht_dx.const_mul (Complex.exp ((t * δ : ℝ) * I))
    refine hinv.congr (.of_forall fun x₁ ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac_dx, hfac_u, integral_const_mul, integral_const_mul,
    ibp_1d_phase η (diff_x_slice hu.contDiff2 t) hint₀ hint₁
      (hu.tendsto_x t).1 (hu.tendsto_x t).2]
  ring

/-- Tangential Fourier identity $\widehat{\partial_{tt}^2 u}(\delta, \eta) =
-\delta^2 \hat{u}(\delta, \eta)$. -/
theorem tangentialFourier2D_deriv_tt {u : ℝ → ℝ → ℝ} (hu : TangentialFourierReg u)
    (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((deriv (deriv fun s ↦ u s x₁) t : ℝ) : ℂ)) δ η =
      -(δ : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by
  have hint_dt : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (fun s ↦ u s p.2) p.1 : ℝ) : ℂ))
      (volume.prod volume) := integrable_phase_mul hu.int_dt δ η
  have hint_dtt : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) *
        ((deriv (deriv fun s ↦ u s p.2) p.1 : ℝ) : ℂ))
      (volume.prod volume) := integrable_phase_mul hu.int_dtt δ η
  rw [tangentialFourier2D_apply]
  change (∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) *
      ((deriv (deriv fun s ↦ u s p.2) p.1 : ℝ) : ℂ) ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hint_dtt]
  have hae_dt := ((integrable_prod_iff' hint_dt.aestronglyMeasurable).mp hint_dt).1
  have hae_dtt := ((integrable_prod_iff' hint_dtt.aestronglyMeasurable).mp hint_dtt).1
  have h1 : (∫ x₁ : ℝ, ∫ t : ℝ, Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
        ((deriv (deriv fun s ↦ u s x₁) t : ℝ) : ℂ)) =
      (I * (δ : ℂ)) *
        tangentialFourier2D (fun t x₁ ↦ ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) δ η := by
    rw [tangentialFourier2D_apply]
    change _ = (I * (δ : ℂ)) * ∫ p : ℝ × ℝ,
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (fun s ↦ u s p.2) p.1 : ℝ) : ℂ)
      ∂(volume.prod volume)
    rw [integral_prod_symm _ hint_dt, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_dt, hae_dtt] with x₁ hx_dt hx_dtt
    have hfac_dt : (fun t ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
          ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) =
        fun t ↦ Complex.exp (-(x₁ * η : ℝ) * I) *
          (Complex.exp (-(t * δ : ℝ) * I) * ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) := by
      ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hfac_dtt : (fun t ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
          ((deriv (deriv fun s ↦ u s x₁) t : ℝ) : ℂ)) =
        fun t ↦ Complex.exp (-(x₁ * η : ℝ) * I) *
          (Complex.exp (-(t * δ : ℝ) * I) * ((deriv (deriv fun s ↦ u s x₁) t : ℝ) : ℂ)) := by
      ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hint₀ : Integrable (fun t ↦ Complex.exp (-(t * δ : ℝ) * I) *
        ((deriv (fun s ↦ u s x₁) t : ℝ) : ℂ)) volume := by
      have hinv := hx_dt.const_mul (Complex.exp ((x₁ * η : ℝ) * I))
      refine hinv.congr (.of_forall fun t ↦ ?_)
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hint₁ : Integrable (fun t ↦ Complex.exp (-(t * δ : ℝ) * I) *
        ((deriv (deriv fun s ↦ u s x₁) t : ℝ) : ℂ)) volume := by
      have hinv := hx_dtt.const_mul (Complex.exp ((x₁ * η : ℝ) * I))
      refine hinv.congr (.of_forall fun t ↦ ?_)
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfac_dtt, hfac_dt, integral_const_mul, integral_const_mul,
      ibp_1d_phase δ (diff_dt_slice hu.contDiff2 x₁) hint₀ hint₁
        (hu.tendsto_dt x₁).1 (hu.tendsto_dt x₁).2]
    ring
  rw [h1, tangentialFourier2D_deriv_t hu δ η]
  calc (I * (δ : ℂ)) * ((I * (δ : ℂ)) * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η)
      = (I ^ 2 * (δ : ℂ) ^ 2) * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by ring
    _ = -(δ : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by
        rw [Complex.I_sq]; ring

/-- Tangential Fourier identity $\widehat{\partial_{11}^2 u}(\delta, \eta) =
-\eta^2 \hat{u}(\delta, \eta)$. -/
theorem tangentialFourier2D_deriv_xx {u : ℝ → ℝ → ℝ} (hu : TangentialFourierReg u)
    (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((deriv (deriv (u t)) x₁ : ℝ) : ℂ)) δ η =
      -(η : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by
  have hint_dx : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (u p.1) p.2 : ℝ) : ℂ))
      (volume.prod volume) := integrable_phase_mul hu.int_dx δ η
  have hint_dxx : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (deriv (u p.1)) p.2 : ℝ) : ℂ))
      (volume.prod volume) := integrable_phase_mul hu.int_dxx δ η
  rw [tangentialFourier2D_apply]
  change (∫ p : ℝ × ℝ, Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) *
      ((deriv (deriv (u p.1)) p.2 : ℝ) : ℂ) ∂(volume.prod volume)) = _
  rw [integral_prod _ hint_dxx]
  have hae_dx := ((integrable_prod_iff hint_dx.aestronglyMeasurable).mp hint_dx).1
  have hae_dxx := ((integrable_prod_iff hint_dxx.aestronglyMeasurable).mp hint_dxx).1
  have h1 : (∫ t : ℝ, ∫ x₁ : ℝ, Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
        ((deriv (deriv (u t)) x₁ : ℝ) : ℂ)) =
      (I * (η : ℂ)) * tangentialFourier2D (fun t x₁ ↦ ((deriv (u t) x₁ : ℝ) : ℂ)) δ η := by
    rw [tangentialFourier2D_apply]
    change _ = (I * (η : ℂ)) * ∫ p : ℝ × ℝ,
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (u p.1) p.2 : ℝ) : ℂ)
      ∂(volume.prod volume)
    rw [integral_prod _ hint_dx, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_dx, hae_dxx] with t ht_dx ht_dxx
    have hfac_dx : (fun x₁ ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
          ((deriv (u t) x₁ : ℝ) : ℂ)) =
        fun x₁ ↦ Complex.exp (-(t * δ : ℝ) * I) *
          (Complex.exp (-(x₁ * η : ℝ) * I) * ((deriv (u t) x₁ : ℝ) : ℂ)) := by
      ext x₁; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hfac_dxx : (fun x₁ ↦ Complex.exp (-(t * δ + x₁ * η : ℝ) * I) *
          ((deriv (deriv (u t)) x₁ : ℝ) : ℂ)) =
        fun x₁ ↦ Complex.exp (-(t * δ : ℝ) * I) *
          (Complex.exp (-(x₁ * η : ℝ) * I) * ((deriv (deriv (u t)) x₁ : ℝ) : ℂ)) := by
      ext x₁; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hint₀ : Integrable (fun x₁ ↦ Complex.exp (-(x₁ * η : ℝ) * I) *
        ((deriv (u t) x₁ : ℝ) : ℂ)) volume := by
      have hinv := ht_dx.const_mul (Complex.exp ((t * δ : ℝ) * I))
      refine hinv.congr (.of_forall fun x₁ ↦ ?_)
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hint₁ : Integrable (fun x₁ ↦ Complex.exp (-(x₁ * η : ℝ) * I) *
        ((deriv (deriv (u t)) x₁ : ℝ) : ℂ)) volume := by
      have hinv := ht_dxx.const_mul (Complex.exp ((t * δ : ℝ) * I))
      refine hinv.congr (.of_forall fun x₁ ↦ ?_)
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfac_dxx, hfac_dx, integral_const_mul, integral_const_mul,
      ibp_1d_phase η (diff_dx_slice hu.contDiff2 t) hint₀ hint₁
        (hu.tendsto_dx t).1 (hu.tendsto_dx t).2]
    ring
  rw [h1, tangentialFourier2D_deriv_x hu δ η]
  calc (I * (η : ℂ)) * ((I * (η : ℂ)) * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η)
      = (I ^ 2 * (η : ℂ) ^ 2) * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by ring
    _ = -(η : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (u t x₁ : ℂ)) δ η := by
        rw [Complex.I_sq]; ring

/-! ### 2. Tangential Damped Operators and Normal-Derivative Commutation -/

private lemma integrable_phase_fun {f : ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume) (δ η : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (f p.1 p.2 : ℂ))
      volume :=
  integrable_phase_mul hf δ η

/-- Linearity of `tangentialFourier2D` under scalar multiplication and addition for real-valued
integrable profiles. -/
theorem tangentialFourier2D_linear_comb {f g : ℝ → ℝ → ℝ} (a b : ℝ)
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume)
    (hg : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2) volume) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((a * f t x₁ + b * g t x₁ : ℝ) : ℂ)) δ η =
      (a : ℂ) * tangentialFourier2D (fun t x₁ ↦ (f t x₁ : ℂ)) δ η +
        (b : ℂ) * tangentialFourier2D (fun t x₁ ↦ (g t x₁ : ℂ)) δ η := by
  have hif := integrable_phase_fun hf δ η
  have hig := integrable_phase_fun hg δ η
  rw [tangentialFourier2D_apply, tangentialFourier2D_apply, tangentialFourier2D_apply,
    ← integral_const_mul (a : ℂ), ← integral_const_mul (b : ℂ),
    ← integral_add (hif.const_mul (a : ℂ)) (hig.const_mul (b : ℂ))]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  push_cast; ring

/-- Additivity of `tangentialFourier2D` for real-valued integrable profiles. -/
theorem tangentialFourier2D_add {f g : ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume)
    (hg : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2) volume) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((f t x₁ + g t x₁ : ℝ) : ℂ)) δ η =
      tangentialFourier2D (fun t x₁ ↦ (f t x₁ : ℂ)) δ η +
        tangentialFourier2D (fun t x₁ ↦ (g t x₁ : ℂ)) δ η := by
  have h := tangentialFourier2D_linear_comb (f := f) (g := g) 1 1 hf hg δ η
  simpa using h

/-- Scalar homogeneity of `tangentialFourier2D` for real-valued integrable profiles. -/
theorem tangentialFourier2D_const_mul (a : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((a * f t x₁ : ℝ) : ℂ)) δ η =
      (a : ℂ) * tangentialFourier2D (fun t x₁ ↦ (f t x₁ : ℂ)) δ η := by
  have h := tangentialFourier2D_linear_comb (f := f) (g := f) a 0 hf hf δ η
  simpa using h

/-- Tangential Fourier transform of $(\gamma + \partial_t) f_0$ equals
$(\gamma + i\delta)\,\hat{f}_0$. -/
theorem tangentialFourier2D_dampedTimeOp (γ : ℝ) {f₀ : ℝ → ℝ → ℝ}
    (hreg : TangentialFourierReg f₀) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((dampedTimeOp γ (liftFront1D f₀) t (vec2 x₁ 0) : ℝ) : ℂ)) δ η =
      ((γ : ℂ) + I * (δ : ℂ)) * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η := by
  have heq : (fun t x₁ ↦ ((dampedTimeOp γ (liftFront1D f₀) t (vec2 x₁ 0) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((γ * f₀ t x₁ + 1 * deriv (fun s ↦ f₀ s x₁) t : ℝ) : ℂ) := by
    ext t x₁; simp [dampedTimeOp_apply, liftFront1D_apply]
  rw [heq, tangentialFourier2D_linear_comb (f := f₀)
      (g := fun t x₁ ↦ deriv (fun s ↦ f₀ s x₁) t) γ 1 hreg.int_u hreg.int_dt δ η,
    tangentialFourier2D_deriv_t hreg δ η]
  push_cast; ring

/-- Tangential Fourier transform of $(\gamma + \partial_t)(\partial_1 f_0)$ equals
$i(\gamma + i\delta)\eta\,\hat{f}_0$ when $\partial_1 f_0$ also has `TangentialFourierReg`. -/
theorem tangentialFourier2D_dampedTimeOp_deriv_x (γ : ℝ) {f₀ : ℝ → ℝ → ℝ}
    (hreg : TangentialFourierReg f₀)
    (hreg_x : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁)) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y') t
          (vec2 x₁ 0) : ℝ) : ℂ)) δ η =
      I * ((γ : ℂ) + I * (δ : ℂ)) * (η : ℂ) *
        tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η := by
  have heq : (fun t x₁ ↦ ((dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y')
        t (vec2 x₁ 0) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((γ * deriv (f₀ t) x₁ +
        1 * deriv (fun s ↦ deriv (f₀ s) x₁) t : ℝ) : ℂ) := by
    ext t x₁; simp [dampedTimeOp_apply, tangentialPartial_zero_liftFront1D]
  rw [heq, tangentialFourier2D_linear_comb (f := fun t x₁ ↦ deriv (f₀ t) x₁)
      (g := fun t x₁ ↦ deriv (fun s ↦ deriv (f₀ s) x₁) t) γ 1 hreg_x.int_u hreg_x.int_dt δ η,
    tangentialFourier2D_deriv_t hreg_x δ η, tangentialFourier2D_deriv_x hreg δ η]
  push_cast; ring

/-- Tangential Fourier transform of $(\gamma + \partial_t)^2 f_0$ equals
$(\gamma + i\delta)^2\,\hat{f}_0$. -/
theorem tangentialFourier2D_dampedTimeOp_iter2 (γ : ℝ) {f₀ : ℝ → ℝ → ℝ}
    (hreg : TangentialFourierReg f₀) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t (vec2 x₁ 0) : ℝ) : ℂ)) δ η =
      ((γ : ℂ) + I * (δ : ℂ)) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η := by
  have heq : (fun t x₁ ↦ ((dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t
        (vec2 x₁ 0) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((γ ^ 2 * f₀ t x₁ +
        (2 * γ * deriv (fun s ↦ f₀ s x₁) t + deriv (deriv fun s ↦ f₀ s x₁) t) : ℝ) : ℂ) := by
    ext t x₁
    have hline : (fun s ↦ dampedTimeOp γ (liftFront1D f₀) s (vec2 x₁ 0)) =
        fun s ↦ γ * f₀ s x₁ + deriv (fun r ↦ f₀ r x₁) s := by
      ext s; simp [dampedTimeOp_apply, liftFront1D_apply]
    have hdiff : HasDerivAt (fun s ↦ γ * f₀ s x₁ + deriv (fun r ↦ f₀ r x₁) s)
        (γ * deriv (fun r ↦ f₀ r x₁) t + deriv (deriv fun r ↦ f₀ r x₁) t) t := by
      have hd1 := (diff_t_slice hreg.contDiff2 x₁ t).hasDerivAt.const_mul γ
      have hd2 := (diff_dt_slice hreg.contDiff2 x₁ t).hasDerivAt
      exact hd1.add hd2
    rw [dampedTimeOp_apply, dampedTimeOp_apply, hline, hdiff.deriv]
    simp [liftFront1D_apply]; ring
  have hlin1 : Integrable (fun p : ℝ × ℝ ↦
      2 * γ * deriv (fun s ↦ f₀ s p.2) p.1 + deriv (deriv fun s ↦ f₀ s p.2) p.1) volume :=
    (hreg.int_dt.const_mul (2 * γ)).add hreg.int_dtt
  rw [heq, tangentialFourier2D_add (f := fun t x₁ ↦ γ ^ 2 * f₀ t x₁)
      (g := fun t x₁ ↦ 2 * γ * deriv (fun s ↦ f₀ s x₁) t + deriv (deriv fun s ↦ f₀ s x₁) t)
      (hreg.int_u.const_mul (γ ^ 2)) hlin1 δ η,
    tangentialFourier2D_const_mul (γ ^ 2) hreg.int_u δ η,
    tangentialFourier2D_add (f := fun t x₁ ↦ 2 * γ * deriv (fun s ↦ f₀ s x₁) t)
      (g := fun t x₁ ↦ deriv (deriv fun s ↦ f₀ s x₁) t)
      (hreg.int_dt.const_mul (2 * γ)) hreg.int_dtt δ η,
    tangentialFourier2D_const_mul (2 * γ) hreg.int_dt δ η,
    tangentialFourier2D_deriv_t hreg δ η, tangentialFourier2D_deriv_tt hreg δ η]
  push_cast
  calc (γ : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η +
        (2 * (γ : ℂ) * (I * (δ : ℂ) * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η) +
          -(δ : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
      = ((γ : ℂ) ^ 2 + 2 * (γ : ℂ) * (I * (δ : ℂ)) + I ^ 2 * (δ : ℂ) ^ 2) *
          tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η := by
        rw [Complex.I_sq]; ring
    _ = ((γ : ℂ) + I * (δ : ℂ)) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η := by
        ring

/-- Tangential Fourier transform of $\partial_{11}^2 f_0$ equals $-\eta^2\,\hat{f}_0$. -/
theorem tangentialFourier2D_tangentialPartial0_iter2 {f₀ : ℝ → ℝ → ℝ}
    (hreg : TangentialFourierReg f₀) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t))
          (vec2 x₁ 0) : ℝ) : ℂ)) δ η =
      -(η : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η := by
  have heq : (fun t x₁ ↦ ((tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t))
        (vec2 x₁ 0) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((deriv (deriv (f₀ t)) x₁ : ℝ) : ℂ) := by
    ext t x₁
    have htp : tangentialPartial 0 (liftFront1D f₀ t) =
        fun y' ↦ deriv (f₀ t) (y' 0) := by
      ext y'; exact tangentialPartial_zero_liftFront1D f₀ t y'
    have hfn : (fun s ↦ tangentialPartial 0 (liftFront1D f₀ t)
        (vec2 x₁ 0 + s • EuclideanSpace.single 0 1)) =
        fun s ↦ deriv (f₀ t) (x₁ + s) := by
      ext s; rw [htp]; simp
    rw [tangentialPartial_def, hfn, deriv_comp_const_add, add_zero]
  rw [heq, tangentialFourier2D_deriv_xx hreg δ η]

private lemma partialDeriv_zero_dampedConvective (γ v₁ : ℝ) (φ₀ : ℝ → ℝ → ℝ → ℝ)
    (t x₁ x₃ : ℝ) :
    partialDeriv 0 (dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t) (vec3 x₁ 0 x₃) =
      deriv (fun s ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 s 0 x₃)) x₁ := by
  rw [partialDeriv_def]
  have hfn : (fun s : ℝ ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t
        (vec3 x₁ 0 x₃ + s • EuclideanSpace.single 0 1)) =
      fun s ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 (x₁ + s) 0 x₃) := by
    ext s; congr 1; ext i; fin_cases i <;> simp
  rw [hfn, deriv_comp_const_add (a := x₁)
    (f := fun s ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 s 0 x₃)), add_zero]

/-- Tangential operator regularity bundle ensuring $(\gamma + \partial_t + \dot{v}_1 \partial_1)
\Phi$ also enjoys integrable derivatives and vanishes along lines at infinity, so applying the
operator twice produces $(\tau + i \dot{v}_1 \eta)^2 \hat{\Phi}$. -/
structure TangentialConvectiveReg (φ₀ : ℝ → ℝ → ℝ) : Prop where
  base : TangentialFourierReg φ₀
  deriv_t : TangentialFourierReg (fun t x₁ ↦ deriv (fun s ↦ φ₀ s x₁) t)
  deriv_x : TangentialFourierReg (fun t x₁ ↦ deriv (φ₀ t) x₁)

/-- Tangential Fourier transform of $(\gamma + \partial_t + v_1 \partial_1) \varphi_0$ equals
$(\tau + i v_1 \eta)\,\hat{\varphi}_0$ for $\tau = \gamma + i\delta$. -/
theorem tangentialFourier2D_dampedConvectiveOp (γ v₁ : ℝ) {φ₀ : ℝ → ℝ → ℝ → ℝ}
    {x₃ : ℝ} (hreg : TangentialFourierReg (fun t x₁ ↦ φ₀ t x₁ x₃)) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 x₁ 0 x₃) : ℝ) : ℂ)) δ η =
      (((γ : ℂ) + I * (δ : ℂ)) + I * (v₁ : ℂ) * (η : ℂ)) *
        tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ x₃ : ℂ)) δ η := by
  have heq : (fun t x₁ ↦ ((dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t
        (vec3 x₁ 0 x₃) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((γ * φ₀ t x₁ x₃ + (deriv (fun s ↦ φ₀ s x₁ x₃) t +
        v₁ * deriv (fun s ↦ φ₀ t s x₃) x₁) : ℝ) : ℂ) := by
    ext t x₁
    simp [dampedConvectiveOp_apply, linearConvectiveOp_apply, liftScalar2D_apply,
      partialDeriv_zero_liftScalar2D, smul_eq_mul]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ φ₀ s p.2 x₃) p.1 + v₁ * deriv (fun s ↦ φ₀ p.1 s x₃) p.2) volume :=
    hreg.int_dt.add (hreg.int_dx.const_mul v₁)
  rw [heq, tangentialFourier2D_add (f := fun t x₁ ↦ γ * φ₀ t x₁ x₃)
      (g := fun t x₁ ↦ deriv (fun s ↦ φ₀ s x₁ x₃) t + v₁ * deriv (fun s ↦ φ₀ t s x₃) x₁)
      (hreg.int_u.const_mul γ) hint1 δ η,
    tangentialFourier2D_const_mul γ hreg.int_u δ η,
    tangentialFourier2D_add (f := fun t x₁ ↦ deriv (fun s ↦ φ₀ s x₁ x₃) t)
      (g := fun t x₁ ↦ v₁ * deriv (fun s ↦ φ₀ t s x₃) x₁)
      hreg.int_dt (hreg.int_dx.const_mul v₁) δ η,
    tangentialFourier2D_const_mul v₁ hreg.int_dx δ η,
    tangentialFourier2D_deriv_t hreg δ η, tangentialFourier2D_deriv_x hreg δ η]
  ring

/-- Tangential Fourier transform of $(\gamma + \partial_t + v_1 \partial_1)^2 \varphi_0$ equals
$(\tau + i v_1 \eta)^2\,\hat{\varphi}_0$ for $\tau = \gamma + i\delta$. -/
theorem tangentialFourier2D_dampedConvectiveOp_iter2 (γ v₁ : ℝ) {φ₀ : ℝ → ℝ → ℝ → ℝ}
    {x₃ : ℝ} (hcreg : TangentialConvectiveReg (fun t x₁ ↦ φ₀ t x₁ x₃))
    (h3 : ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ φ₀ t x₁ x₃)) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D φ₀)) t
          (vec3 x₁ 0 x₃) : ℝ) : ℂ)) δ η =
      (((γ : ℂ) + I * (δ : ℂ)) + I * (v₁ : ℂ) * (η : ℂ)) ^ 2 *
        tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ x₃ : ℂ)) δ η := by
  let ψ : ℝ → ℝ → ℝ := fun t x₁ ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 x₁ 0 x₃)
  have hψ_eq : ψ = fun t x₁ ↦
      γ * φ₀ t x₁ x₃ + (deriv (fun s ↦ φ₀ s x₁ x₃) t + v₁ * deriv (fun s ↦ φ₀ t s x₃) x₁) := by
    ext t x₁; simp [ψ, dampedConvectiveOp_apply, linearConvectiveOp_apply, liftScalar2D_apply,
      partialDeriv_zero_liftScalar2D, smul_eq_mul]
  have hψ_reg : TangentialFourierReg ψ := by
    have hcd2_ψ : ContDiff ℝ 2 (Function.uncurry ψ) := by
      have hfd := h3.differentiable (by norm_num)
      have heq_u : Function.uncurry ψ = fun p : ℝ × ℝ ↦
          γ * Function.uncurry (fun t x₁ ↦ φ₀ t x₁ x₃) p +
            fderiv ℝ (Function.uncurry fun t x₁ ↦ φ₀ t x₁ x₃) p (1, v₁) := by
        ext ⟨t, x₁⟩
        have ht : deriv (fun r ↦ φ₀ r x₁ x₃) t =
            fderiv ℝ (Function.uncurry fun a b ↦ φ₀ a b x₃) (t, x₁) (1, 0) := by
          have hp : HasDerivAt (fun r : ℝ ↦ (r, x₁)) (1, 0) t :=
            (hasDerivAt_id t).prodMk (hasDerivAt_const t x₁)
          exact ((hfd (t, x₁)).hasFDerivAt.comp_hasDerivAt t hp).deriv
        have hx : deriv (fun r ↦ φ₀ t r x₃) x₁ =
            fderiv ℝ (Function.uncurry fun a b ↦ φ₀ a b x₃) (t, x₁) (0, 1) := by
          have hp : HasDerivAt (fun r : ℝ ↦ (t, r)) (0, 1) x₁ :=
            (hasDerivAt_const x₁ t).prodMk (hasDerivAt_id x₁)
          exact ((hfd (t, x₁)).hasFDerivAt.comp_hasDerivAt x₁ hp).deriv
        have h1v : ((1 : ℝ), v₁) = (1, 0) + v₁ • (0, 1) := by simp
        rw [Function.uncurry_apply_pair, hψ_eq]
        dsimp only
        rw [ht, hx, h1v, map_add, map_smul, smul_eq_mul]
        rfl
      rw [heq_u]
      have h2 : ContDiff ℝ 2 (Function.uncurry fun t x₁ ↦ φ₀ t x₁ x₃) :=
        h3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      exact (contDiff_const.mul h2).add
        ((h3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const)
    have hψ_dt_eq : (fun t x₁ ↦ deriv (fun s ↦ ψ s x₁) t) = fun t x₁ ↦
        γ * deriv (fun s ↦ φ₀ s x₁ x₃) t +
          (deriv (deriv fun s ↦ φ₀ s x₁ x₃) t +
            v₁ * deriv (fun s ↦ deriv (fun r ↦ φ₀ s r x₃) x₁) t) := by
      ext t x₁
      rw [hψ_eq]
      have hd1 := (diff_t_slice hcreg.base.contDiff2 x₁ t).hasDerivAt.const_mul γ
      have hd2 := (diff_dt_slice hcreg.base.contDiff2 x₁ t).hasDerivAt
      have hd3 : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ φ₀ s r x₃) x₁) t :=
        diff_t_slice hcreg.deriv_x.contDiff2 x₁ t
      exact (hd1.add (hd2.add (hd3.hasDerivAt.const_mul v₁))).deriv
    have hψ_dx_eq : (fun t x₁ ↦ deriv (ψ t) x₁) = fun t x₁ ↦
        γ * deriv (fun r ↦ φ₀ t r x₃) x₁ +
          (deriv (fun r ↦ deriv (fun s ↦ φ₀ s r x₃) t) x₁ +
            v₁ * deriv (deriv fun r ↦ φ₀ t r x₃) x₁) := by
      ext t x₁
      rw [hψ_eq]
      have hd1 := (diff_x_slice hcreg.base.contDiff2 t x₁).hasDerivAt.const_mul γ
      have hd2 : DifferentiableAt ℝ (fun r ↦ deriv (fun s ↦ φ₀ s r x₃) t) x₁ :=
        diff_x_slice hcreg.deriv_t.contDiff2 t x₁
      have hd3 := (diff_dx_slice hcreg.base.contDiff2 t x₁).hasDerivAt
      exact (hd1.add (hd2.hasDerivAt.add (hd3.const_mul v₁))).deriv
    refine ⟨hcd2_ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show Function.uncurry ψ = fun p : ℝ × ℝ ↦
          γ * φ₀ p.1 p.2 x₃ + (deriv (fun s ↦ φ₀ s p.2 x₃) p.1 +
            v₁ * deriv (fun s ↦ φ₀ p.1 s x₃) p.2) from by ext ⟨t, x₁⟩; simp [hψ_eq]]
      exact (hcreg.base.int_u.const_mul γ).add
        (hcreg.base.int_dt.add (hcreg.base.int_dx.const_mul v₁))
    · rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1) = fun p : ℝ × ℝ ↦
          γ * deriv (fun s ↦ φ₀ s p.2 x₃) p.1 +
            (deriv (deriv fun s ↦ φ₀ s p.2 x₃) p.1 +
              v₁ * deriv (fun s ↦ deriv (fun r ↦ φ₀ s r x₃) p.2) p.1) from
        by ext ⟨t, x₁⟩; exact congrFun (congrFun hψ_dt_eq t) x₁]
      exact (hcreg.base.int_dt.const_mul γ).add
        (hcreg.base.int_dtt.add (hcreg.deriv_x.int_dt.const_mul v₁))
    · rw [show (fun p : ℝ × ℝ ↦ deriv (ψ p.1) p.2) = fun p : ℝ × ℝ ↦
          γ * deriv (fun r ↦ φ₀ p.1 r x₃) p.2 +
            (deriv (fun r ↦ deriv (fun s ↦ φ₀ s r x₃) p.1) p.2 +
              v₁ * deriv (deriv fun r ↦ φ₀ p.1 r x₃) p.2) from
        by ext ⟨t, x₁⟩; exact congrFun (congrFun hψ_dx_eq t) x₁]
      exact (hcreg.base.int_dx.const_mul γ).add
        (hcreg.deriv_t.int_dx.add (hcreg.base.int_dxx.const_mul v₁))
    · have hψ_dtt_eq : (fun p : ℝ × ℝ ↦ deriv (deriv fun s ↦ ψ s p.2) p.1) = fun p : ℝ × ℝ ↦
          γ * deriv (deriv fun s ↦ φ₀ s p.2 x₃) p.1 +
            (deriv (deriv fun s ↦ deriv (fun r ↦ φ₀ r p.2 x₃) s) p.1 +
              v₁ * deriv (deriv fun s ↦ deriv (fun r ↦ φ₀ s r x₃) p.2) p.1) := by
        ext ⟨t, x₁⟩
        have hl : (fun s ↦ deriv (fun r ↦ ψ r x₁) s) = fun s ↦
            γ * deriv (fun r ↦ φ₀ r x₁ x₃) s +
              (deriv (deriv fun r ↦ φ₀ r x₁ x₃) s +
                v₁ * deriv (fun r ↦ deriv (fun a ↦ φ₀ r a x₃) x₁) s) :=
          funext fun s ↦ congrFun (congrFun hψ_dt_eq s) x₁
        change deriv (fun s ↦ deriv (fun r ↦ ψ r x₁) s) t = _
        rw [hl]
        have hd1 := (diff_dt_slice hcreg.base.contDiff2 x₁ t).hasDerivAt.const_mul γ
        have hd2 := (diff_dt_slice hcreg.deriv_t.contDiff2 x₁ t).hasDerivAt
        have hd3 := (diff_dt_slice hcreg.deriv_x.contDiff2 x₁ t).hasDerivAt.const_mul v₁
        exact (hd1.add (hd2.add hd3)).deriv
      rw [hψ_dtt_eq]
      exact (hcreg.base.int_dtt.const_mul γ).add
        (hcreg.deriv_t.int_dtt.add (hcreg.deriv_x.int_dtt.const_mul v₁))
    · have hψ_dxx_eq : (fun p : ℝ × ℝ ↦ deriv (deriv (ψ p.1)) p.2) = fun p : ℝ × ℝ ↦
          γ * deriv (deriv fun r ↦ φ₀ p.1 r x₃) p.2 +
            (deriv (deriv fun r ↦ deriv (fun s ↦ φ₀ s r x₃) p.1) p.2 +
              v₁ * deriv (deriv fun r ↦ deriv (fun a ↦ φ₀ p.1 a x₃) r) p.2) := by
        ext ⟨t, x₁⟩
        have hl : deriv (ψ t) = fun r ↦
            γ * deriv (fun a ↦ φ₀ t a x₃) r +
              (deriv (fun a ↦ deriv (fun s ↦ φ₀ s a x₃) t) r +
                v₁ * deriv (deriv fun a ↦ φ₀ t a x₃) r) :=
          funext fun r ↦ congrFun (congrFun hψ_dx_eq t) r
        change deriv (deriv (ψ t)) x₁ = _
        rw [hl]
        have hd1 := (diff_dx_slice hcreg.base.contDiff2 t x₁).hasDerivAt.const_mul γ
        have hd2 := (diff_dx_slice hcreg.deriv_t.contDiff2 t x₁).hasDerivAt
        have hd3 := (diff_dx_slice hcreg.deriv_x.contDiff2 t x₁).hasDerivAt.const_mul v₁
        exact (hd1.add (hd2.add hd3)).deriv
      rw [hψ_dxx_eq]
      exact (hcreg.base.int_dxx.const_mul γ).add
        (hcreg.deriv_t.int_dxx.add (hcreg.deriv_x.int_dxx.const_mul v₁))
    · intro x₁
      have hl : (fun t ↦ ψ t x₁) = fun t ↦
          γ * φ₀ t x₁ x₃ + (deriv (fun s ↦ φ₀ s x₁ x₃) t + v₁ * deriv (fun s ↦ φ₀ t s x₃) x₁) :=
        funext fun t ↦ congrFun (congrFun hψ_eq t) x₁
      rw [hl]
      exact ⟨by simpa using (((hcreg.base.tendsto_t x₁).1.const_mul γ).add
        ((hcreg.base.tendsto_dt x₁).1.add ((hcreg.deriv_x.tendsto_t x₁).1.const_mul v₁))),
        by simpa using (((hcreg.base.tendsto_t x₁).2.const_mul γ).add
        ((hcreg.base.tendsto_dt x₁).2.add ((hcreg.deriv_x.tendsto_t x₁).2.const_mul v₁)))⟩
    · intro t
      have hl : (fun x₁ ↦ ψ t x₁) = fun x₁ ↦
          γ * φ₀ t x₁ x₃ + (deriv (fun s ↦ φ₀ s x₁ x₃) t + v₁ * deriv (fun s ↦ φ₀ t s x₃) x₁) :=
        funext fun x₁ ↦ congrFun (congrFun hψ_eq t) x₁
      rw [hl]
      exact ⟨by simpa using (((hcreg.base.tendsto_x t).1.const_mul γ).add
        ((hcreg.deriv_t.tendsto_x t).1.add ((hcreg.base.tendsto_dx t).1.const_mul v₁))),
        by simpa using (((hcreg.base.tendsto_x t).2.const_mul γ).add
        ((hcreg.deriv_t.tendsto_x t).2.add ((hcreg.base.tendsto_dx t).2.const_mul v₁)))⟩
    · intro x₁
      have hl : (fun t ↦ deriv (fun s ↦ ψ s x₁) t) = fun t ↦
          γ * deriv (fun s ↦ φ₀ s x₁ x₃) t +
            (deriv (deriv fun s ↦ φ₀ s x₁ x₃) t +
              v₁ * deriv (fun s ↦ deriv (fun r ↦ φ₀ s r x₃) x₁) t) :=
        funext fun t ↦ congrFun (congrFun hψ_dt_eq t) x₁
      rw [hl]
      exact ⟨by simpa using (((hcreg.base.tendsto_dt x₁).1.const_mul γ).add
        ((hcreg.deriv_t.tendsto_dt x₁).1.add ((hcreg.deriv_x.tendsto_dt x₁).1.const_mul v₁))),
        by simpa using (((hcreg.base.tendsto_dt x₁).2.const_mul γ).add
        ((hcreg.deriv_t.tendsto_dt x₁).2.add ((hcreg.deriv_x.tendsto_dt x₁).2.const_mul v₁)))⟩
    · intro t
      have hl : (fun x₁ ↦ deriv (ψ t) x₁) = fun x₁ ↦
          γ * deriv (fun r ↦ φ₀ t r x₃) x₁ +
            (deriv (fun r ↦ deriv (fun s ↦ φ₀ s r x₃) t) x₁ +
              v₁ * deriv (deriv fun r ↦ φ₀ t r x₃) x₁) :=
        funext fun x₁ ↦ congrFun (congrFun hψ_dx_eq t) x₁
      rw [hl]
      exact ⟨by simpa using (((hcreg.base.tendsto_dx t).1.const_mul γ).add
        ((hcreg.deriv_t.tendsto_dx t).1.add ((hcreg.deriv_x.tendsto_dx t).1.const_mul v₁))),
        by simpa using (((hcreg.base.tendsto_dx t).2.const_mul γ).add
        ((hcreg.deriv_t.tendsto_dx t).2.add ((hcreg.deriv_x.tendsto_dx t).2.const_mul v₁)))⟩
  have heq_iter : (fun t x₁ ↦ ((dampedConvectiveOp γ v₁
        (dampedConvectiveOp γ v₁ (liftScalar2D φ₀)) t (vec3 x₁ 0 x₃) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((γ * ψ t x₁ + (deriv (fun s ↦ ψ s x₁) t +
        v₁ * deriv (ψ t) x₁) : ℝ) : ℂ) := by
    ext t x₁
    rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul,
      partialDeriv_zero_dampedConvective]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ ψ s p.2) p.1 + v₁ * deriv (ψ p.1) p.2) volume :=
    hψ_reg.int_dt.add (hψ_reg.int_dx.const_mul v₁)
  rw [heq_iter, tangentialFourier2D_add (f := fun t x₁ ↦ γ * ψ t x₁)
      (g := fun t x₁ ↦ deriv (fun s ↦ ψ s x₁) t + v₁ * deriv (ψ t) x₁)
      (hψ_reg.int_u.const_mul γ) hint1 δ η,
    tangentialFourier2D_const_mul γ hψ_reg.int_u δ η,
    tangentialFourier2D_add (f := fun t x₁ ↦ deriv (fun s ↦ ψ s x₁) t)
      (g := fun t x₁ ↦ v₁ * deriv (ψ t) x₁) hψ_reg.int_dt (hψ_reg.int_dx.const_mul v₁) δ η,
    tangentialFourier2D_const_mul v₁ hψ_reg.int_dx δ η,
    tangentialFourier2D_deriv_t hψ_reg δ η, tangentialFourier2D_deriv_x hψ_reg δ η,
    show (fun t x₁ ↦ (ψ t x₁ : ℂ)) =
      fun t x₁ ↦ ((dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 x₁ 0 x₃) : ℝ) : ℂ) from rfl,
    tangentialFourier2D_dampedConvectiveOp γ v₁ hcreg.base δ η]
  ring

/-- Parametric differentiation under the $(t, x_1)$ Fourier integral: if $\varphi_0(t, x_1, y)$ is
smooth in $y$ on an open neighborhood $s$ of $x_3$ with locally uniform integrable dominating bound
for $\partial_y \varphi_0(t, x_1, y)$, then
$\partial_y \widehat{\varphi_0}(\delta, \eta, x_3) =
\widehat{\partial_3 \varphi_0}(\delta, \eta, x_3)$. -/
theorem hasDerivAt_tangentialFourier2D {φ₀ : ℝ → ℝ → ℝ → ℝ} {x₃ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x₃)
    (hint₀ : Integrable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 x₃) volume)
    (hmeas : ∀ᶠ y in 𝓝 x₃, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 y) volume)
    (hderiv : ∀ p : ℝ × ℝ, ∀ y ∈ s,
      HasDerivAt (fun r ↦ φ₀ p.1 p.2 r) (deriv (φ₀ p.1 p.2) y) y)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound_le : ∀ p : ℝ × ℝ, ∀ y ∈ s, ‖deriv (φ₀ p.1 p.2) y‖ ≤ bound p)
    (hmeas' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (φ₀ p.1 p.2) x₃) volume)
    (δ η : ℝ) :
    HasDerivAt (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ y : ℂ)) δ η)
      (tangentialFourier2D (fun t x₁ ↦ ((deriv (φ₀ t x₁) x₃ : ℝ) : ℂ)) δ η) x₃ := by
  let F : ℝ → ℝ × ℝ → ℂ := fun y p ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (φ₀ p.1 p.2 y : ℂ)
  let F' : ℝ → ℝ × ℝ → ℂ := fun y p ↦
    Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * ((deriv (φ₀ p.1 p.2) y : ℝ) : ℂ)
  have hphase_cont : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) := by
    fun_prop
  have hF_meas : ∀ᶠ y in 𝓝 x₃, AEStronglyMeasurable (F y) volume := by
    filter_upwards [hmeas] with y hy
    exact hphase_cont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hy)
  have hF_int : Integrable (F x₃) volume :=
    integrable_phase_fun (f := fun t x₁ ↦ φ₀ t x₁ x₃) hint₀ δ η
  have hF'_meas : AEStronglyMeasurable (F' x₃) volume :=
    hphase_cont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas')
  have hF_bound : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ y ∈ s, ‖F' y p‖ ≤ bound p := by
    refine .of_forall fun p y hy ↦ ?_
    dsimp only [F']
    rw [norm_mul, norm_exp_neg_phase_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using hbound_le p y hy
  have hF_deriv : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ y ∈ s, HasDerivAt (fun r ↦ F r p) (F' y p) y := by
    refine .of_forall fun p y hy ↦ ?_
    dsimp only [F, F']
    have hc : HasDerivAt (fun r : ℝ ↦ (φ₀ p.1 p.2 r : ℂ)) ((deriv (φ₀ p.1 p.2) y : ℝ) : ℂ) y :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hderiv p y hy)
    exact hc.const_mul _
  simp only [tangentialFourier2D_apply]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := x₃)
    hs hF_meas hF_int hF'_meas hF_bound hbound_int hF_deriv).2

/-- Tangential Fourier identity for the normal derivative $\partial_3 \varphi_0$ under the
dominated parametric differentiation hypotheses of `hasDerivAt_tangentialFourier2D`. -/
theorem tangentialFourier2D_deriv_z {φ₀ : ℝ → ℝ → ℝ → ℝ} {x₃ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x₃)
    (hint₀ : Integrable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 x₃) volume)
    (hmeas : ∀ᶠ y in 𝓝 x₃, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 y) volume)
    (hderiv : ∀ p : ℝ × ℝ, ∀ y ∈ s,
      HasDerivAt (fun r ↦ φ₀ p.1 p.2 r) (deriv (φ₀ p.1 p.2) y) y)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound_le : ∀ p : ℝ × ℝ, ∀ y ∈ s, ‖deriv (φ₀ p.1 p.2) y‖ ≤ bound p)
    (hmeas' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (φ₀ p.1 p.2) x₃) volume)
    (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦ ((deriv (φ₀ t x₁) x₃ : ℝ) : ℂ)) δ η =
      deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ y : ℂ)) δ η) x₃ :=
  (hasDerivAt_tangentialFourier2D hs hint₀ hmeas hderiv hbound_int hbound_le hmeas' δ η).deriv.symm

/-- Normal-derivative commutation for `liftScalar2D φ₀`: tangential Fourier transform of
`partialDeriv3 (liftScalar2D φ₀ t) (vec3 x₁ 0 x₃)` agrees with `deriv (·) x₃` of the tangential
Fourier transform. -/
theorem tangentialFourier2D_partialDeriv3_liftScalar2D {φ₀ : ℝ → ℝ → ℝ → ℝ} {x₃ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x₃)
    (hint₀ : Integrable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 x₃) volume)
    (hmeas : ∀ᶠ y in 𝓝 x₃, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 y) volume)
    (hderiv : ∀ p : ℝ × ℝ, ∀ y ∈ s,
      HasDerivAt (fun r ↦ φ₀ p.1 p.2 r) (deriv (φ₀ p.1 p.2) y) y)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound_le : ∀ p : ℝ × ℝ, ∀ y ∈ s, ‖deriv (φ₀ p.1 p.2) y‖ ≤ bound p)
    (hmeas' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (φ₀ p.1 p.2) x₃) volume)
    (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((partialDeriv3 (liftScalar2D φ₀ t) (vec3 x₁ 0 x₃) : ℝ) : ℂ)) δ η =
      deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ y : ℂ)) δ η) x₃ := by
  have heq : (fun t x₁ ↦ ((partialDeriv3 (liftScalar2D φ₀ t) (vec3 x₁ 0 x₃) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((deriv (φ₀ t x₁) x₃ : ℝ) : ℂ) := by
    ext t x₁; rw [partialDeriv3_liftScalar2D]; rfl
  rw [heq]
  exact tangentialFourier2D_deriv_z hs hint₀ hmeas hderiv hbound_int hbound_le hmeas' δ η

/-- Normal parametric differentiation hypotheses on an open region $U_z \subseteq \mathbb{R}$
ensuring both $\partial_3 \hat{\varphi}_0 = \widehat{\partial_3 \varphi_0}$ and
$\partial_{33}^2 \hat{\varphi}_0 = \widehat{\partial_{33}^2 \varphi_0}$ hold on $U_z$. -/
structure NormalParametricFourierReg (φ₀ : ℝ → ℝ → ℝ → ℝ) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  smooth_z : ∀ t x₁, ContDiff ℝ 2 (φ₀ t x₁)
  tanReg : ∀ y ∈ U, TangentialFourierReg (fun t x₁ ↦ φ₀ t x₁ y)
  meas_z : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ₀ p.1 p.2 y) volume
  meas_dz : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (φ₀ p.1 p.2) y) volume
  meas_ddz : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (deriv (φ₀ p.1 p.2)) y) volume
  int_dz : ∀ y ∈ U, Integrable (fun p : ℝ × ℝ ↦ deriv (φ₀ p.1 p.2) y) volume
  int_ddz : ∀ y ∈ U, Integrable (fun p : ℝ × ℝ ↦ deriv (deriv (φ₀ p.1 p.2)) y) volume
  localBound_z : ∀ y ∈ U, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
    Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖deriv (φ₀ p.1 p.2) z‖ ≤ bound p
  localBound_dz : ∀ y ∈ U, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
    Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖deriv (deriv (φ₀ p.1 p.2)) z‖ ≤ bound p

theorem NormalParametricFourierReg.hasDerivAt_hat {φ₀ : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hreg : NormalParametricFourierReg φ₀ U) {y : ℝ} (hy : y ∈ U) (δ η : ℝ) :
    HasDerivAt (fun z ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ z : ℂ)) δ η)
      (tangentialFourier2D (fun t x₁ ↦ ((deriv (φ₀ t x₁) y : ℝ) : ℂ)) δ η) y := by
  obtain ⟨s, hs, bound, hbi, hble⟩ := hreg.localBound_z y hy
  exact hasDerivAt_tangentialFourier2D hs (hreg.tanReg y hy).int_u
    (.of_forall hreg.meas_z)
    (fun p z _ ↦
      ((hreg.smooth_z p.1 p.2).of_le one_le_two).differentiable one_ne_zero z |>.hasDerivAt)
    hbi hble (hreg.meas_dz y) δ η

theorem NormalParametricFourierReg.deriv_hat_eq {φ₀ : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hreg : NormalParametricFourierReg φ₀ U) {y : ℝ} (hy : y ∈ U) (δ η : ℝ) :
    deriv (fun z ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ z : ℂ)) δ η) y =
      tangentialFourier2D (fun t x₁ ↦ ((deriv (φ₀ t x₁) y : ℝ) : ℂ)) δ η :=
  (hreg.hasDerivAt_hat hy δ η).deriv

theorem NormalParametricFourierReg.deriv_deriv_hat_eq {φ₀ : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hreg : NormalParametricFourierReg φ₀ U) {y : ℝ} (hy : y ∈ U) (δ η : ℝ) :
    deriv (deriv fun z ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ z : ℂ)) δ η) y =
      tangentialFourier2D (fun t x₁ ↦ ((deriv (deriv (φ₀ t x₁)) y : ℝ) : ℂ)) δ η := by
  obtain ⟨s, hs, bound, hbi, hble⟩ := hreg.localBound_dz y hy
  have h2 := hasDerivAt_tangentialFourier2D (φ₀ := fun t x₁ z ↦ deriv (φ₀ t x₁) z)
    hs (hreg.int_dz y hy) (.of_forall hreg.meas_dz)
    (fun p z _ ↦ (((contDiff_succ_iff_deriv (n := 1)).mp (hreg.smooth_z p.1 p.2)).2.2.differentiable
      one_ne_zero z).hasDerivAt)
    hbi hble (hreg.meas_ddz y) δ η
  have hev : (fun z ↦ tangentialFourier2D (fun t x₁ ↦ ((deriv (φ₀ t x₁) z : ℝ) : ℂ)) δ η) =ᶠ[𝓝 y]
      deriv fun z ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ z : ℂ)) δ η := by
    filter_upwards [hreg.isOpen.mem_nhds hy] with z hz
    exact (hreg.deriv_hat_eq hz δ η).symm
  exact ((h2.congr_of_eventuallyEq hev.symm).deriv)

/-- Tangential Fourier transform of `spatialLaplacian_xz (liftScalar2D φ₀ t) (vec3 x₁ 0 y)` equals
$(-\eta^2 + \partial_{33}^2) \hat{\varphi}_0(\delta, \eta, y)$. -/
theorem tangentialFourier2D_spatialLaplacian_xz {φ₀ : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hreg : NormalParametricFourierReg φ₀ U) {y : ℝ} (hy : y ∈ U) (δ η : ℝ) :
    tangentialFourier2D (fun t x₁ ↦
        ((spatialLaplacian_xz (liftScalar2D φ₀ t) (vec3 x₁ 0 y) : ℝ) : ℂ)) δ η =
      -(η : ℂ) ^ 2 * tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ y : ℂ)) δ η +
        deriv (deriv fun z ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ z : ℂ)) δ η) y := by
  have heq : (fun t x₁ ↦ ((spatialLaplacian_xz (liftScalar2D φ₀ t) (vec3 x₁ 0 y) : ℝ) : ℂ)) =
      fun t x₁ ↦ ((deriv (deriv fun s ↦ φ₀ t s y) x₁ + deriv (deriv (φ₀ t x₁)) y : ℝ) : ℂ) := by
    ext t x₁
    have hpx : partialDeriv 0 (partialDeriv 0 (liftScalar2D φ₀ t)) (vec3 x₁ 0 y) =
        deriv (deriv fun s ↦ φ₀ t s y) x₁ := by
      have hp0 : partialDeriv 0 (liftScalar2D φ₀ t) =
          fun z ↦ deriv (fun s ↦ φ₀ t s (z 2)) (z 0) := funext fun z ↦ by
        simp [partialDeriv_zero_liftScalar2D]
      have hfn : (fun s : ℝ ↦ partialDeriv 0 (liftScalar2D φ₀ t)
            (vec3 x₁ 0 y + s • EuclideanSpace.single 0 1)) =
          fun s ↦ deriv (fun r ↦ φ₀ t r y) (x₁ + s) := by
        ext s; rw [hp0]; simp
      rw [partialDeriv_def, hfn, deriv_comp_const_add (a := x₁), add_zero]
    have hpz : partialDeriv 2 (partialDeriv 2 (liftScalar2D φ₀ t)) (vec3 x₁ 0 y) =
        deriv (deriv (φ₀ t x₁)) y := by
      have hp2 : partialDeriv 2 (liftScalar2D φ₀ t) = fun z ↦ deriv (φ₀ t (z 0)) (z 2) :=
        funext fun z ↦ by simp [partialDeriv_two_liftScalar2D]
      have hfn : (fun s : ℝ ↦ partialDeriv 2 (liftScalar2D φ₀ t)
            (vec3 x₁ 0 y + s • EuclideanSpace.single 2 1)) =
          fun s ↦ deriv (φ₀ t x₁) (y + s) := by
        ext s; rw [hp2]; simp
      rw [partialDeriv_def, hfn, deriv_comp_const_add (a := y), add_zero]
    rw [spatialLaplacian_xz_apply, hpx, hpz]
  rw [heq, show (fun t x₁ ↦ ((deriv (deriv fun s ↦ φ₀ t s y) x₁ +
        deriv (deriv (φ₀ t x₁)) y : ℝ) : ℂ)) =
      fun t x₁ ↦ ((1 * deriv (deriv fun s ↦ φ₀ t s y) x₁ +
        1 * deriv (deriv (φ₀ t x₁)) y : ℝ) : ℂ) from by ext t x₁; simp,
    tangentialFourier2D_linear_comb (f := fun t x₁ ↦ deriv (deriv fun s ↦ φ₀ t s y) x₁)
      (g := fun t x₁ ↦ deriv (deriv (φ₀ t x₁)) y)
      1 1 (hreg.tanReg y hy).int_dxx (hreg.int_ddz y hy) δ η,
    tangentialFourier2D_deriv_xx (hreg.tanReg y hy) δ η, ← hreg.deriv_deriv_hat_eq hy δ η]
  push_cast; ring

end Papers.arxiv_2504_18303
