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

public import Papers.arxiv_2504_18303.NormalModeODE
public import Papers.arxiv_2504_18303.NormalModeReduction
public import Papers.arxiv_2504_18303.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Tangential Reduction, Theorem 2.1, and Sobolev Bridge

This module completes the space-time normal-mode reduction for Binqiang Xie, Yueyang Feng, and
Ying Zhang, *"The stability of current vortex sheets with transverse magnetic field"*,
`arXiv:2504.18303v1`, under standard Lean axioms.

Specifically, we:
1. Deduce the tangential Fourier system `(4.1*)`–`(4.2*)` (`SatisfiesFourierFrontEq` and
   `IsFourierWaveJump`) from the damped 2D space-time system `(3.5*)`–`(3.6*)`
   (`SatisfiesDampedFrontEq2D` and `IsDampedWaveJump2D`), and prove the full space-time
   Theorem 2.1 (both in the damped `(3.5*)`–`(3.6*)` formulation and in the undamped `(2.11)`–
   `(2.12)` formulation via `dampedFrontEq2D_iff_undamped` and `dampedWaveJump2D_iff_undamped`).
2. Bridge tangential Schwartz space-time data to `WeightedSobolevSpace`, `UpperHalfSpaceSobolev`,
   `LowerHalfSpaceSobolev`, `SolvesRepairedFrontEq`, and `front_wellPosedness`.

## Main declarations

- `fourierFrontEq_of_damped`, `fourierWaveJump_of_damped`, `spacetime_theorem2_1`,
  `spacetime_theorem2_1_unit_speed`, `spacetime_undamped_theorem2_1`,
  `dampedFourier_schwartz_ae_eq_tangentialFourier2D`, `frontForcingW_ae_eq_normalModeForcingW`,
  `schwartz_normalMode_solvesRepairedFrontEq`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 2.1, Theorem 2.1 (`(3.5*)`–`(3.10*)`, lines 655–690) and `(2.11)`–`(2.12)` (lines
  635–650): `spacetime_theorem2_1`, `spacetime_theorem2_1_unit_speed`,
  `spacetime_undamped_theorem2_1`.
- Section 3 (`(4.1*)`–`(4.2*)`, lines 834–856, and `(4.14)`–`(3.155)`, lines 939–952):
  `fourierFrontEq_of_damped`, `fourierWaveJump_of_damped`,
  `schwartz_normalMode_solvesRepairedFrontEq`.

## Formalization Notes

See `TangentialReduction.lean`, `NormalModeODE.lean`, and `Section3Counterexamples.lean` for
explicit counterexamples covering the `(3.6*)`/`(4.2*)` $\partial_2$ typo, omitted
$\bar{C}_B^2$ in `(3.9*)`/`(4.14)`/`(3.155)`, Section 3 line 850 ($\hat{h} = \hat{B}_2$), and
`(3.10*)` unreflected $\hat{\mathcal{K}}^-$ argument.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace SchwartzMap Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma norm_exp_neg_phase_eq_one (r : ℝ) :
    ‖Complex.exp (-(r : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-(r : ℂ) * I).re = 0 := by simp
  rw [hre, Real.exp_zero]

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

/-! ### 1. Space-Time Tangential Reduction to `(4.1*)`–`(4.2*)` and Theorem 2.1 -/

private lemma contDiff2_hat_of_normalParametric {φ₀ : ℝ → ℝ → ℝ → ℝ}
    (hreg : NormalParametricFourierReg φ₀ Set.univ) (δ η : ℝ) :
    ContDiff ℝ 2 (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ y : ℂ)) δ η) := by
  let hat : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ (φ₀ t x₁ y : ℂ)) δ η
  have hdiff₀ : Differentiable ℝ hat := fun y ↦
    (hreg.hasDerivAt_hat (Set.mem_univ y) δ η).differentiableAt
  let hat1 : ℝ → ℂ := fun y ↦ tangentialFourier2D (fun t x₁ ↦ ((deriv (φ₀ t x₁) y : ℝ) : ℂ)) δ η
  have hderiv_eq : deriv hat = hat1 := funext fun y ↦ hreg.deriv_hat_eq (Set.mem_univ y) δ η
  have hdiff₁ : Differentiable ℝ (deriv hat) := by
    rw [hderiv_eq]
    intro y
    obtain ⟨s, hs, bound, hbi, hble⟩ := hreg.localBound_dz y (Set.mem_univ y)
    have hd := hasDerivAt_tangentialFourier2D (φ₀ := fun t x₁ z ↦ deriv (φ₀ t x₁) z)
      hs (hreg.int_dz y (Set.mem_univ y)) (.of_forall hreg.meas_dz)
      (fun p z _ ↦
        (((contDiff_succ_iff_deriv (n := 1)).mp (hreg.smooth_z p.1 p.2)).2.2.differentiable
          one_ne_zero z).hasDerivAt)
      hbi hble (hreg.meas_ddz y) δ η
    simpa [hat1, tangentialFourier2D_apply] using hd.differentiableAt
  have hcont₂ : Continuous (deriv (deriv hat)) := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨s, hs, bound, hbi, hble⟩ := hreg.localBound_dz y (Set.mem_univ y)
    obtain ⟨u, hus, hu_open, hyu⟩ := mem_nhds_iff.mp hs
    let F : ℝ → ℝ × ℝ → ℂ := fun z p ↦
      Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) *
        ((deriv (deriv (φ₀ p.1 p.2)) z : ℝ) : ℂ)
    have hphase_cont : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) := by
      fun_prop
    have hF_meas : ∀ z ∈ u, AEStronglyMeasurable (F z) volume := fun z _ ↦
      hphase_cont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hreg.meas_ddz z))
    have hF_bound : ∀ z ∈ u, ∀ᵐ p : ℝ × ℝ ∂volume, ‖F z p‖ ≤ bound p := fun z hz ↦
      .of_forall fun p ↦ by
        dsimp only [F]
        rw [norm_mul, norm_exp_neg_phase_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa [Real.norm_eq_abs] using hble p z (hus hz)
    have hF_cont : ∀ᵐ p : ℝ × ℝ ∂volume, ContinuousOn (fun z ↦ F z p) u := .of_forall fun p ↦ by
      have hcd1 : ContDiff ℝ 1 (deriv (φ₀ p.1 p.2)) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp (hreg.smooth_z p.1 p.2)).2.2
      have hcont_dd : Continuous fun z ↦ deriv (deriv (φ₀ p.1 p.2)) z :=
        (contDiff_one_iff_deriv.mp hcd1).2
      exact (continuous_const.mul (Complex.continuous_ofReal.comp hcont_dd)).continuousOn
    have hcon_on : ContinuousOn (fun z ↦
        tangentialFourier2D (fun t x₁ ↦ ((deriv (deriv (φ₀ t x₁)) z : ℝ) : ℂ)) δ η) u := by
      simpa [tangentialFourier2D_apply, F] using
        MeasureTheory.continuousOn_of_dominated (F := F) hF_meas hF_bound hbi hF_cont
    have hcon_at : ContinuousAt (fun z ↦
        tangentialFourier2D (fun t x₁ ↦ ((deriv (deriv (φ₀ t x₁)) z : ℝ) : ℂ)) δ η) y :=
      hcon_on.continuousAt (hu_open.mem_nhds hyu)
    refine hcon_at.congr (.of_forall fun z ↦ ?_)
    exact (hreg.deriv_deriv_hat_eq (Set.mem_univ z) δ η).symm
  have h1 : ContDiff ℝ 1 (deriv hat) := contDiff_one_iff_deriv.mpr ⟨hdiff₁, hcont₂⟩
  have h2 : ContDiff ℝ (1 + 1) hat :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hdiff₀, fun h ↦ by simp at h, h1⟩
  have h3 : ContDiff ℝ (2 : ℕ) hat := by simpa [one_add_one_eq_two] using h2
  exact h3

/-- Continuity of $y \mapsto \hat{\varphi}_0(\delta, \eta, y)$ for any slicewise integrable and
$y$-continuous profile with local integrable bound. -/
private lemma continuous_hat_of_local_bound {K₀ : ℝ → ℝ → ℝ → ℝ}
    (hK_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀ p.1 p.2 y) volume)
    (hK_cont : ∀ p : ℝ × ℝ, Continuous (K₀ p.1 p.2))
    (hK_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀ p.1 p.2 z‖ ≤ bound p)
    (δ η : ℝ) :
    Continuous (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀ t x₁ y : ℂ)) δ η) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨s, hs, bound, hbi, hble⟩ := hK_bound y
  obtain ⟨u, hus, hu_open, hyu⟩ := mem_nhds_iff.mp hs
  let F : ℝ → ℝ × ℝ → ℂ := fun z p ↦
    Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) * (K₀ p.1 p.2 z : ℂ)
  have hphase_cont : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * δ + p.2 * η : ℝ) * I) := by
    fun_prop
  have hF_meas : ∀ z ∈ u, AEStronglyMeasurable (F z) volume := fun z _ ↦
    hphase_cont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hK_meas z))
  have hF_bound : ∀ z ∈ u, ∀ᵐ p : ℝ × ℝ ∂volume, ‖F z p‖ ≤ bound p := fun z hz ↦
    .of_forall fun p ↦ by
      dsimp only [F]
      rw [norm_mul, norm_exp_neg_phase_eq_one, one_mul, Complex.norm_real]
      exact hble p z (hus hz)
  have hF_cont : ∀ᵐ p : ℝ × ℝ ∂volume, ContinuousOn (fun z ↦ F z p) u := .of_forall fun p ↦
    (continuous_const.mul (Complex.continuous_ofReal.comp (hK_cont p))).continuousOn
  have hcon_on : ContinuousOn (fun z ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀ t x₁ z : ℂ)) δ η) u := by
    simpa [tangentialFourier2D_apply, F] using
      MeasureTheory.continuousOn_of_dominated (F := F) hF_meas hF_bound hbi hF_cont
  exact hcon_on.continuousAt (hu_open.mem_nhds hyu)

private lemma integrable_dampedConvectiveOp_iter2 (γ v₁ : ℝ) {φ₀ : ℝ → ℝ → ℝ → ℝ} {y : ℝ}
    (hcreg : TangentialConvectiveReg (fun t x₁ ↦ φ₀ t x₁ y)) :
    Integrable (fun p : ℝ × ℝ ↦
      dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D φ₀)) p.1
        (vec3 p.2 0 y)) volume := by
  have hψ_eq : ∀ s r, dampedConvectiveOp γ v₁ (liftScalar2D φ₀) s (vec3 r 0 y) =
      γ * φ₀ s r y + deriv (fun a ↦ φ₀ a r y) s + v₁ * deriv (fun a ↦ φ₀ s a y) r :=
    fun s r ↦ by
      simp [dampedConvectiveOp_apply, linearConvectiveOp_apply, liftScalar2D_apply,
        partialDeriv_zero_liftScalar2D, smul_eq_mul]; ring
  have heq : (fun p : ℝ × ℝ ↦
        dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D φ₀)) p.1
          (vec3 p.2 0 y)) =
      fun p : ℝ × ℝ ↦
        γ ^ 2 * φ₀ p.1 p.2 y + 2 * γ * deriv (fun s ↦ φ₀ s p.2 y) p.1 +
          deriv (deriv fun s ↦ φ₀ s p.2 y) p.1 + 2 * γ * v₁ * deriv (fun s ↦ φ₀ p.1 s y) p.2 +
          v₁ * deriv (fun s ↦ deriv (fun r ↦ φ₀ s r y) p.2) p.1 +
          v₁ * deriv (fun s ↦ deriv (fun r ↦ φ₀ r s y) p.1) p.2 +
          v₁ ^ 2 * deriv (deriv fun s ↦ φ₀ p.1 s y) p.2 := by
    ext ⟨t, x₁⟩
    have hd1 : HasDerivAt (fun s ↦ γ * φ₀ s x₁ y + deriv (fun a ↦ φ₀ a x₁ y) s +
          v₁ * deriv (fun a ↦ φ₀ s a y) x₁)
        (γ * deriv (fun a ↦ φ₀ a x₁ y) t + deriv (deriv fun a ↦ φ₀ a x₁ y) t +
          v₁ * deriv (fun a ↦ deriv (fun b ↦ φ₀ a b y) x₁) t) t := by
      have h1 := (diff_t_slice hcreg.base.contDiff2 x₁ t).hasDerivAt.const_mul γ
      have h2 := (diff_dt_slice hcreg.base.contDiff2 x₁ t).hasDerivAt
      have h3 := (diff_t_slice hcreg.deriv_x.contDiff2 x₁ t).hasDerivAt.const_mul v₁
      exact (h1.add h2).add h3
    have hd2 : HasDerivAt (fun r ↦ γ * φ₀ t r y + deriv (fun a ↦ φ₀ a r y) t +
          v₁ * deriv (fun a ↦ φ₀ t a y) r)
        (γ * deriv (fun a ↦ φ₀ t a y) x₁ + deriv (fun a ↦ deriv (fun b ↦ φ₀ b a y) t) x₁ +
          v₁ * deriv (deriv fun a ↦ φ₀ t a y) x₁) x₁ := by
      have h1 := (diff_x_slice hcreg.base.contDiff2 t x₁).hasDerivAt.const_mul γ
      have h2 := (diff_x_slice hcreg.deriv_t.contDiff2 t x₁).hasDerivAt
      have h3 := (diff_dx_slice hcreg.base.contDiff2 t x₁).hasDerivAt.const_mul v₁
      exact (h1.add h2).add h3
    rw [dampedConvectiveOp_apply, linearConvectiveOp_apply, smul_eq_mul,
      partialDeriv_zero_dampedConvective,
      show (fun s ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) s (vec3 x₁ 0 y)) =
        fun s ↦ γ * φ₀ s x₁ y + deriv (fun a ↦ φ₀ a x₁ y) s +
          v₁ * deriv (fun a ↦ φ₀ s a y) x₁ from funext fun s ↦ hψ_eq s x₁,
      show (fun r ↦ dampedConvectiveOp γ v₁ (liftScalar2D φ₀) t (vec3 r 0 y)) =
        fun r ↦ γ * φ₀ t r y + deriv (fun a ↦ φ₀ a r y) t +
          v₁ * deriv (fun a ↦ φ₀ t a y) r from funext fun r ↦ hψ_eq t r,
      hψ_eq t x₁, hd1.deriv, hd2.deriv]
    ring
  rw [heq]
  exact (((((((hcreg.base.int_u.const_mul _).add (hcreg.base.int_dt.const_mul _)).add
    hcreg.base.int_dtt).add (hcreg.base.int_dx.const_mul _)).add
    (hcreg.deriv_x.int_dt.const_mul _)).add (hcreg.deriv_t.int_dx.const_mul _)).add
    (hcreg.base.int_dxx.const_mul _))

private lemma integrable_spatialLaplacian_xz_slice {φ₀ : ℝ → ℝ → ℝ → ℝ} {y : ℝ}
    (hreg : NormalParametricFourierReg φ₀ Set.univ) :
    Integrable (fun p : ℝ × ℝ ↦ spatialLaplacian_xz (liftScalar2D φ₀ p.1) (vec3 p.2 0 y))
      volume := by
  have heq : (fun p : ℝ × ℝ ↦ spatialLaplacian_xz (liftScalar2D φ₀ p.1) (vec3 p.2 0 y)) =
      fun p : ℝ × ℝ ↦ deriv (deriv fun s ↦ φ₀ p.1 s y) p.2 + deriv (deriv (φ₀ p.1 p.2)) y := by
    ext ⟨t, x₁⟩
    have hpx : partialDeriv 0 (partialDeriv 0 (liftScalar2D φ₀ t)) (vec3 x₁ 0 y) =
        deriv (deriv fun s ↦ φ₀ t s y) x₁ := by
      have hp0 : partialDeriv 0 (liftScalar2D φ₀ t) = fun z ↦ deriv (fun s ↦ φ₀ t s (z 2)) (z 0) :=
        funext fun z ↦ by simp [partialDeriv_zero_liftScalar2D]
      have hfn : (fun s : ℝ ↦ partialDeriv 0 (liftScalar2D φ₀ t)
            (vec3 x₁ 0 y + s • EuclideanSpace.single 0 1)) =
          fun s ↦ deriv (fun r ↦ φ₀ t r y) (x₁ + s) := by ext s; rw [hp0]; simp
      rw [partialDeriv_def, hfn, deriv_comp_const_add (a := x₁), add_zero]
    have hpz : partialDeriv 2 (partialDeriv 2 (liftScalar2D φ₀ t)) (vec3 x₁ 0 y) =
        deriv (deriv (φ₀ t x₁)) y := by
      have hp2 : partialDeriv 2 (liftScalar2D φ₀ t) = fun z ↦ deriv (φ₀ t (z 0)) (z 2) :=
        funext fun z ↦ by simp [partialDeriv_two_liftScalar2D]
      have hfn : (fun s : ℝ ↦ partialDeriv 2 (liftScalar2D φ₀ t)
            (vec3 x₁ 0 y + s • EuclideanSpace.single 2 1)) =
          fun s ↦ deriv (φ₀ t x₁) (y + s) := by ext s; rw [hp2]; simp
      rw [partialDeriv_def, hfn, deriv_comp_const_add (a := y), add_zero]
    rw [spatialLaplacian_xz_apply, hpx, hpz]
  rw [heq]
  exact (hreg.tanReg y (Set.mem_univ y)).int_dxx.add (hreg.int_ddz y (Set.mem_univ y))

/-- Derivation of the tangential-Fourier front equation `(4.1*)` (`SatisfiesFourierFrontEq`) from
the exponentially damped 2D front equation `(3.5*)` (`SatisfiesDampedFrontEq2D`) at
$\tau = \gamma + i\delta$. -/
theorem fourierFrontEq_of_damped (cfg : RectilinearConfig) (γ : ℝ)
    {f₀ : ℝ → ℝ → ℝ} {h₀Pos h₀Neg B₂₀Pos B₂₀Neg : ℝ → ℝ → ℝ → ℝ}
    (hf₀ : TangentialFourierReg f₀)
    (hHP : NormalParametricFourierReg h₀Pos Set.univ)
    (hHN : NormalParametricFourierReg h₀Neg Set.univ)
    (hBP : NormalParametricFourierReg B₂₀Pos Set.univ)
    (hBN : NormalParametricFourierReg B₂₀Neg Set.univ)
    (hFront : ∀ t, SatisfiesDampedFrontEq2D cfg γ (liftFront1D f₀) t
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
      (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)) (δ η : ℝ) :
    SatisfiesFourierFrontEq cfg ((γ : ℂ) + I * (δ : ℂ)) η
      (tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η) := by
  let termT : ℝ → ℝ → ℝ := fun t x₁ ↦ dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t (vec2 x₁ 0)
  let termX : ℝ → ℝ → ℝ := fun t x₁ ↦
    tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t)) (vec2 x₁ 0)
  let termHP : ℝ → ℝ → ℝ := fun t x₁ ↦ partialDeriv3 (liftScalar2D h₀Pos t) (vec3 x₁ 0 0)
  let termHN : ℝ → ℝ → ℝ := fun t x₁ ↦ partialDeriv3 (liftScalar2D h₀Neg t) (vec3 x₁ 0 0)
  let termBP : ℝ → ℝ → ℝ := fun t x₁ ↦ partialDeriv3 (liftScalar2D B₂₀Pos t) (vec3 x₁ 0 0)
  let termBN : ℝ → ℝ → ℝ := fun t x₁ ↦ partialDeriv3 (liftScalar2D B₂₀Neg t) (vec3 x₁ 0 0)
  have hT_int : Integrable (fun p : ℝ × ℝ ↦ termT p.1 p.2) volume := by
    have hT_eq : ∀ t x₁, termT t x₁ =
        γ ^ 2 * f₀ t x₁ + (2 * γ * deriv (fun s ↦ f₀ s x₁) t + deriv (deriv fun s ↦ f₀ s x₁) t) :=
      fun t x₁ ↦ by
        have hline : (fun s ↦ dampedTimeOp γ (liftFront1D f₀) s (vec2 x₁ 0)) =
            fun s ↦ γ * f₀ s x₁ + deriv (fun r ↦ f₀ r x₁) s := by
          ext s; simp [dampedTimeOp_apply, liftFront1D_apply]
        have hdiff : HasDerivAt (fun s ↦ γ * f₀ s x₁ + deriv (fun r ↦ f₀ r x₁) s)
            (γ * deriv (fun r ↦ f₀ r x₁) t + deriv (deriv fun r ↦ f₀ r x₁) t) t :=
          ((diff_t_slice hf₀.contDiff2 x₁ t).hasDerivAt.const_mul γ).add
            (diff_dt_slice hf₀.contDiff2 x₁ t).hasDerivAt
        dsimp only [termT]
        rw [dampedTimeOp_apply, dampedTimeOp_apply, hline, hdiff.deriv]
        simp [liftFront1D_apply]; ring
    rw [show (fun p : ℝ × ℝ ↦ termT p.1 p.2) = fun p : ℝ × ℝ ↦
        γ ^ 2 * f₀ p.1 p.2 + (2 * γ * deriv (fun s ↦ f₀ s p.2) p.1 +
          deriv (deriv fun s ↦ f₀ s p.2) p.1) from funext fun p ↦ hT_eq p.1 p.2]
    exact (hf₀.int_u.const_mul (γ ^ 2)).add ((hf₀.int_dt.const_mul (2 * γ)).add hf₀.int_dtt)
  have hX_int : Integrable (fun p : ℝ × ℝ ↦ termX p.1 p.2) volume := by
    have hX_eq : ∀ t x₁, termX t x₁ = deriv (deriv (f₀ t)) x₁ := fun t x₁ ↦ by
      have htp : tangentialPartial 0 (liftFront1D f₀ t) = fun y' ↦ deriv (f₀ t) (y' 0) :=
        funext fun y' ↦ tangentialPartial_zero_liftFront1D f₀ t y'
      have hfn : (fun s ↦ tangentialPartial 0 (liftFront1D f₀ t)
          (vec2 x₁ 0 + s • EuclideanSpace.single 0 1)) =
          fun s ↦ deriv (f₀ t) (x₁ + s) := by ext s; rw [htp]; simp
      dsimp only [termX]; rw [tangentialPartial_def, hfn, deriv_comp_const_add, add_zero]
    rw [show (fun p : ℝ × ℝ ↦ termX p.1 p.2) = fun p : ℝ × ℝ ↦ deriv (deriv (f₀ p.1)) p.2 from
      funext fun p ↦ hX_eq p.1 p.2]
    exact hf₀.int_dxx
  have hHP_eq : termHP = fun t x₁ ↦ deriv (h₀Pos t x₁) 0 := by
    ext t x₁; dsimp only [termHP]; rw [partialDeriv3_liftScalar2D]; rfl
  have hHN_eq : termHN = fun t x₁ ↦ deriv (h₀Neg t x₁) 0 := by
    ext t x₁; dsimp only [termHN]; rw [partialDeriv3_liftScalar2D]; rfl
  have hBP_eq : termBP = fun t x₁ ↦ deriv (B₂₀Pos t x₁) 0 := by
    ext t x₁; dsimp only [termBP]; rw [partialDeriv3_liftScalar2D]; rfl
  have hBN_eq : termBN = fun t x₁ ↦ deriv (B₂₀Neg t x₁) 0 := by
    ext t x₁; dsimp only [termBN]; rw [partialDeriv3_liftScalar2D]; rfl
  have hHP_int : Integrable (fun p : ℝ × ℝ ↦ termHP p.1 p.2) volume := by
    simpa [hHP_eq] using hHP.int_dz 0 (Set.mem_univ 0)
  have hHN_int : Integrable (fun p : ℝ × ℝ ↦ termHN p.1 p.2) volume := by
    simpa [hHN_eq] using hHN.int_dz 0 (Set.mem_univ 0)
  have hBP_int : Integrable (fun p : ℝ × ℝ ↦ termBP p.1 p.2) volume := by
    simpa [hBP_eq] using hBP.int_dz 0 (Set.mem_univ 0)
  have hBN_int : Integrable (fun p : ℝ × ℝ ↦ termBN p.1 p.2) volume := by
    simpa [hBN_eq] using hBN.int_dz 0 (Set.mem_univ 0)
  have hzero_pt : ∀ t x₁,
      termT t x₁ + cfg.v₁Pos ^ 2 * termX t x₁ +
        (1 / 2 : ℝ) * cfg.c ^ 2 * (termHP t x₁ + termHN t x₁) +
        (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * termBP t x₁ +
          (cfg.B₂Neg / cfg.ρ₀) * termBN t x₁) = 0 := fun t x₁ ↦ by
    have hpt := (satisfiesDampedFrontEq2D_iff _ _ _ _ _ _ _ _).mp (hFront t)
      (vec3 x₁ 0 0) (by simp [mem_flatInterface])
    simpa [termT, termX, termHP, termHN, termBP, termBN, tangentialProj_vec3] using hpt
  have hzero_four : tangentialFourier2D (fun t x₁ ↦
      ((termT t x₁ + cfg.v₁Pos ^ 2 * termX t x₁ +
        (1 / 2 : ℝ) * cfg.c ^ 2 * (termHP t x₁ + termHN t x₁) +
        (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * termBP t x₁ +
          (cfg.B₂Neg / cfg.ρ₀) * termBN t x₁) : ℝ) : ℂ)) δ η = 0 := by
    rw [show (fun t x₁ ↦ ((termT t x₁ + cfg.v₁Pos ^ 2 * termX t x₁ +
        (1 / 2 : ℝ) * cfg.c ^ 2 * (termHP t x₁ + termHN t x₁) +
        (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * termBP t x₁ +
          (cfg.B₂Neg / cfg.ρ₀) * termBN t x₁) : ℝ) : ℂ)) = fun _ _ ↦ (0 : ℂ) from by
      ext t x₁; exact_mod_cast hzero_pt t x₁]
    simp [tangentialFourier2D_apply]
  have hlin₁ := tangentialFourier2D_add
    (f := fun t x₁ ↦ termT t x₁ + cfg.v₁Pos ^ 2 * termX t x₁ +
      (1 / 2 : ℝ) * cfg.c ^ 2 * (termHP t x₁ + termHN t x₁))
    (g := fun t x₁ ↦ (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * termBP t x₁ +
      (cfg.B₂Neg / cfg.ρ₀) * termBN t x₁))
    ((hT_int.add (hX_int.const_mul _)).add ((hHP_int.add hHN_int).const_mul _))
    (((hBP_int.const_mul _).add (hBN_int.const_mul _)).const_mul _) δ η
  have hlin₂ := tangentialFourier2D_add
    (f := fun t x₁ ↦ termT t x₁ + cfg.v₁Pos ^ 2 * termX t x₁)
    (g := fun t x₁ ↦ (1 / 2 : ℝ) * cfg.c ^ 2 * (termHP t x₁ + termHN t x₁))
    (hT_int.add (hX_int.const_mul _)) ((hHP_int.add hHN_int).const_mul _) δ η
  have hlin₃ := tangentialFourier2D_add
    (f := termT) (g := fun t x₁ ↦ cfg.v₁Pos ^ 2 * termX t x₁)
    hT_int (hX_int.const_mul _) δ η
  have hlin₄ := tangentialFourier2D_const_mul (cfg.v₁Pos ^ 2) hX_int δ η
  have hHPN_int : Integrable (fun p : ℝ × ℝ ↦ termHP p.1 p.2 + termHN p.1 p.2) volume :=
    (hHP_int.add hHN_int : Integrable ((fun p : ℝ × ℝ ↦ termHP p.1 p.2) +
      (fun p : ℝ × ℝ ↦ termHN p.1 p.2)) volume).congr (.of_forall fun _ ↦ rfl)
  have hlin₅ := tangentialFourier2D_const_mul (f := fun t x₁ ↦ termHP t x₁ + termHN t x₁)
    ((1 / 2 : ℝ) * cfg.c ^ 2) hHPN_int δ η
  have hlin₆ := tangentialFourier2D_add hHP_int hHN_int δ η
  have hBPN_int : Integrable (fun p : ℝ × ℝ ↦
      (cfg.B₂Pos / cfg.ρ₀) * termBP p.1 p.2 + (cfg.B₂Neg / cfg.ρ₀) * termBN p.1 p.2) volume :=
    ((hBP_int.const_mul (cfg.B₂Pos / cfg.ρ₀)).add
      (hBN_int.const_mul (cfg.B₂Neg / cfg.ρ₀))).congr (.of_forall fun _ ↦ rfl)
  have hlin₇ := tangentialFourier2D_const_mul
    (f := fun t x₁ ↦ (cfg.B₂Pos / cfg.ρ₀) * termBP t x₁ + (cfg.B₂Neg / cfg.ρ₀) * termBN t x₁)
    (1 / 2 : ℝ) hBPN_int δ η
  have hlin₈ := tangentialFourier2D_linear_comb (f := termBP) (g := termBN)
    (cfg.B₂Pos / cfg.ρ₀) (cfg.B₂Neg / cfg.ρ₀) hBP_int hBN_int δ η
  have hhP0 : tangentialFourier2D (fun t x₁ ↦ (termHP t x₁ : ℂ)) δ η =
      deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) 0 := by
    rw [show (fun t x₁ ↦ (termHP t x₁ : ℂ)) = fun t x₁ ↦ ((deriv (h₀Pos t x₁) 0 : ℝ) : ℂ) from by
      ext t x₁; simp [hHP_eq]]
    exact (hHP.deriv_hat_eq (Set.mem_univ 0) δ η).symm
  have hhN0 : tangentialFourier2D (fun t x₁ ↦ (termHN t x₁ : ℂ)) δ η =
      deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η) 0 := by
    rw [show (fun t x₁ ↦ (termHN t x₁ : ℂ)) = fun t x₁ ↦ ((deriv (h₀Neg t x₁) 0 : ℝ) : ℂ) from by
      ext t x₁; simp [hHN_eq]]
    exact (hHN.deriv_hat_eq (Set.mem_univ 0) δ η).symm
  have hbP0 : tangentialFourier2D (fun t x₁ ↦ (termBP t x₁ : ℂ)) δ η =
      deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η) 0 := by
    rw [show (fun t x₁ ↦ (termBP t x₁ : ℂ)) = fun t x₁ ↦ ((deriv (B₂₀Pos t x₁) 0 : ℝ) : ℂ) from by
      ext t x₁; simp [hBP_eq]]
    exact (hBP.deriv_hat_eq (Set.mem_univ 0) δ η).symm
  have hbN0 : tangentialFourier2D (fun t x₁ ↦ (termBN t x₁ : ℂ)) δ η =
      deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η) 0 := by
    rw [show (fun t x₁ ↦ (termBN t x₁ : ℂ)) = fun t x₁ ↦ ((deriv (B₂₀Neg t x₁) 0 : ℝ) : ℂ) from by
      ext t x₁; simp [hBN_eq]]
    exact (hBN.deriv_hat_eq (Set.mem_univ 0) δ η).symm
  rw [satisfiesFourierFrontEq_iff]
  rw [hlin₁, hlin₂, hlin₃, hlin₄, hlin₅, hlin₆, hlin₇, hlin₈] at hzero_four
  change _ + _ = 0 at hzero_four
  rw [show (fun t x₁ ↦ (termT t x₁ : ℂ)) = fun t x₁ ↦
      ((dampedTimeOp γ (dampedTimeOp γ (liftFront1D f₀)) t (vec2 x₁ 0) : ℝ) : ℂ) from rfl,
    tangentialFourier2D_dampedTimeOp_iter2 γ hf₀ δ η,
    show (fun t x₁ ↦ (termX t x₁ : ℂ)) = fun t x₁ ↦
      ((tangentialPartial 0 (tangentialPartial 0 (liftFront1D f₀ t))
        (vec2 x₁ 0) : ℝ) : ℂ) from rfl,
    tangentialFourier2D_tangentialPartial0_iter2 hf₀ δ η, hhP0, hhN0, hbP0, hbN0] at hzero_four
  push_cast at hzero_four ⊢
  linear_combination hzero_four

private lemma dampedBulk_fourier_eq (γ v₁ c B₂ ρ₀ : ℝ)
    {h₀ B₀ K₀ : ℝ → ℝ → ℝ → ℝ} {y : ℝ}
    (hHreg : NormalParametricFourierReg h₀ Set.univ)
    (hBreg : NormalParametricFourierReg B₀ Set.univ)
    (hHconv : TangentialConvectiveReg (fun t x₁ ↦ h₀ t x₁ y))
    (hBconv : TangentialConvectiveReg (fun t x₁ ↦ B₀ t x₁ y))
    (hH3 : ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀ t x₁ y))
    (hB3 : ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₀ t x₁ y))
    (hEq : ∀ t x₁,
      dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D h₀)) t (vec3 x₁ 0 y) -
        c ^ 2 * spatialLaplacian_xz (liftScalar2D h₀ t) (vec3 x₁ 0 y) -
        (B₂ / ρ₀) * spatialLaplacian_xz (liftScalar2D B₀ t) (vec3 x₁ 0 y) = K₀ t x₁ y ∧
      dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D B₀)) t (vec3 x₁ 0 y) -
        B₂ * dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D h₀)) t
          (vec3 x₁ 0 y) = 0)
    (δ η : ℝ) :
    let τ := (γ : ℂ) + I * (δ : ℂ)
    let hHat := fun z ↦ tangentialFourier2D (fun t x₁ ↦ (h₀ t x₁ z : ℂ)) δ η
    let BHat := fun z ↦ tangentialFourier2D (fun t x₁ ↦ (B₀ t x₁ z : ℂ)) δ η
    let KHat := fun z ↦ tangentialFourier2D (fun t x₁ ↦ (K₀ t x₁ z : ℂ)) δ η
    (τ + I * (v₁ : ℂ) * (η : ℂ)) ^ 2 * hHat y + (c : ℂ) ^ 2 * (η : ℂ) ^ 2 * hHat y -
        (c : ℂ) ^ 2 * deriv (deriv hHat) y +
        ((B₂ / ρ₀ : ℝ) : ℂ) * (η : ℂ) ^ 2 * BHat y -
        ((B₂ / ρ₀ : ℝ) : ℂ) * deriv (deriv BHat) y = KHat y ∧
      (τ + I * (v₁ : ℂ) * (η : ℂ)) ^ 2 * BHat y -
        (B₂ : ℂ) * (τ + I * (v₁ : ℂ) * (η : ℂ)) ^ 2 * hHat y = 0 := by
  let convH : ℝ → ℝ → ℝ := fun t x₁ ↦
    dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D h₀)) t (vec3 x₁ 0 y)
  let convB : ℝ → ℝ → ℝ := fun t x₁ ↦
    dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D B₀)) t (vec3 x₁ 0 y)
  let lapH : ℝ → ℝ → ℝ := fun t x₁ ↦ spatialLaplacian_xz (liftScalar2D h₀ t) (vec3 x₁ 0 y)
  let lapB : ℝ → ℝ → ℝ := fun t x₁ ↦ spatialLaplacian_xz (liftScalar2D B₀ t) (vec3 x₁ 0 y)
  have hconvH_int : Integrable (fun p : ℝ × ℝ ↦ convH p.1 p.2) volume :=
    integrable_dampedConvectiveOp_iter2 γ v₁ hHconv
  have hconvB_int : Integrable (fun p : ℝ × ℝ ↦ convB p.1 p.2) volume :=
    integrable_dampedConvectiveOp_iter2 γ v₁ hBconv
  have hlapH_int : Integrable (fun p : ℝ × ℝ ↦ lapH p.1 p.2) volume :=
    integrable_spatialLaplacian_xz_slice hHreg
  have hlapB_int : Integrable (fun p : ℝ × ℝ ↦ lapB p.1 p.2) volume :=
    integrable_spatialLaplacian_xz_slice hBreg
  refine ⟨?_, ?_⟩
  · have hK_eq : (fun t x₁ ↦ (K₀ t x₁ y : ℂ)) = fun t x₁ ↦
        ((convH t x₁ + (-(c ^ 2) * lapH t x₁ + -(B₂ / ρ₀) * lapB t x₁) : ℝ) : ℂ) := by
      ext t x₁; congr 1
      have h := (hEq t x₁).1
      change convH t x₁ - c ^ 2 * lapH t x₁ - (B₂ / ρ₀) * lapB t x₁ = K₀ t x₁ y at h
      linarith
    have hK_four : tangentialFourier2D (fun t x₁ ↦ (K₀ t x₁ y : ℂ)) δ η =
        tangentialFourier2D (fun t x₁ ↦ (convH t x₁ : ℂ)) δ η +
          ((-(c ^ 2) : ℝ) : ℂ) * tangentialFourier2D (fun t x₁ ↦ (lapH t x₁ : ℂ)) δ η +
          ((-(B₂ / ρ₀) : ℝ) : ℂ) * tangentialFourier2D (fun t x₁ ↦ (lapB t x₁ : ℂ)) δ η := by
      rw [hK_eq, tangentialFourier2D_add hconvH_int
          ((hlapH_int.const_mul _).add (hlapB_int.const_mul _)) δ η,
        tangentialFourier2D_linear_comb (f := lapH) (g := lapB) (-(c ^ 2)) (-(B₂ / ρ₀))
          hlapH_int hlapB_int δ η]
      ring
    dsimp only
    rw [hK_four,
      show (fun t x₁ ↦ (convH t x₁ : ℂ)) = fun t x₁ ↦
        ((dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D h₀)) t
          (vec3 x₁ 0 y) : ℝ) : ℂ) from rfl,
      tangentialFourier2D_dampedConvectiveOp_iter2 γ v₁ hHconv hH3 δ η,
      show (fun t x₁ ↦ (lapH t x₁ : ℂ)) = fun t x₁ ↦
        ((spatialLaplacian_xz (liftScalar2D h₀ t) (vec3 x₁ 0 y) : ℝ) : ℂ) from rfl,
      tangentialFourier2D_spatialLaplacian_xz hHreg (Set.mem_univ y) δ η,
      show (fun t x₁ ↦ (lapB t x₁ : ℂ)) = fun t x₁ ↦
        ((spatialLaplacian_xz (liftScalar2D B₀ t) (vec3 x₁ 0 y) : ℝ) : ℂ) from rfl,
      tangentialFourier2D_spatialLaplacian_xz hBreg (Set.mem_univ y) δ η]
    push_cast; ring
  · have hz : (fun t x₁ ↦ ((convB t x₁ + -(B₂) * convH t x₁ : ℝ) : ℂ)) = fun _ _ ↦ (0 : ℂ) := by
      ext t x₁
      have h : convB t x₁ + -(B₂) * convH t x₁ = 0 := by linarith [(hEq t x₁).2]
      exact_mod_cast h
    have hfour : tangentialFourier2D (fun t x₁ ↦ ((convB t x₁ + -(B₂) * convH t x₁ : ℝ) : ℂ))
        δ η = 0 := by rw [hz]; simp [tangentialFourier2D_apply]
    rw [tangentialFourier2D_add hconvB_int (hconvH_int.const_mul _) δ η,
      tangentialFourier2D_const_mul (-B₂) hconvH_int δ η,
      show (fun t x₁ ↦ (convB t x₁ : ℂ)) = fun t x₁ ↦
        ((dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D B₀)) t
          (vec3 x₁ 0 y) : ℝ) : ℂ) from rfl,
      tangentialFourier2D_dampedConvectiveOp_iter2 γ v₁ hBconv hB3 δ η,
      show (fun t x₁ ↦ (convH t x₁ : ℂ)) = fun t x₁ ↦
        ((dampedConvectiveOp γ v₁ (dampedConvectiveOp γ v₁ (liftScalar2D h₀)) t
          (vec3 x₁ 0 y) : ℝ) : ℂ) from rfl,
      tangentialFourier2D_dampedConvectiveOp_iter2 γ v₁ hHconv hH3 δ η] at hfour
    push_cast at hfour
    linear_combination hfour

/-- Derivation of the tangential-Fourier wave-jump system `(4.2*)` (`IsFourierWaveJump`) from
the exponentially damped 2D wave-jump system `(3.6*)` (`IsDampedWaveJump2D`) at
$\tau = \gamma + i\delta$. -/
theorem fourierWaveJump_of_damped (cfg : RectilinearConfig) (γ : ℝ)
    {f₀ : ℝ → ℝ → ℝ} {h₀Pos h₀Neg B₂₀Pos B₂₀Neg K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ}
    (hf₀ : TangentialFourierReg f₀)
    (hf₀_x : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁))
    (hHP : NormalParametricFourierReg h₀Pos Set.univ)
    (hHN : NormalParametricFourierReg h₀Neg Set.univ)
    (hBP : NormalParametricFourierReg B₂₀Pos Set.univ)
    (hBN : NormalParametricFourierReg B₂₀Neg Set.univ)
    (hHP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hHP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hWJ : IsDampedWaveJump2D cfg γ Set.univ (liftFront1D f₀)
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
      (liftScalar2D K₀Pos) (liftScalar2D K₀Neg)) (δ η : ℝ) :
    IsFourierWaveJump cfg ((γ : ℂ) + I * (δ : ℂ)) η
      (tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η)
      (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η) := by
  rw [isDampedWaveJump2D_iff] at hWJ
  obtain ⟨hUP, hLOW, hIF⟩ := hWJ
  rw [isFourierWaveJump_iff]
  refine ⟨fun y hy ↦ ?_, fun x₃ hx₃ ↦ ?_, ?_, ?_⟩
  · exact dampedBulk_fourier_eq γ cfg.v₁Pos cfg.c cfg.B₂Pos cfg.ρ₀ hHP hBP
      (hHP_conv y hy) (hBP_conv y hy) (hHP3 y hy) (hBP3 y hy)
      (fun t x₁ ↦ by
        simpa [liftScalar2D_apply] using hUP t (Set.mem_univ t) (vec3 x₁ 0 y) hy) δ η
  · exact dampedBulk_fourier_eq γ cfg.v₁Neg cfg.c cfg.B₂Neg cfg.ρ₀ hHN hBN
      (hHN_conv x₃ hx₃) (hBN_conv x₃ hx₃) (hHN3 x₃ hx₃) (hBN3 x₃ hx₃)
      (fun t x₁ ↦ by
        simpa [liftScalar2D_apply] using hLOW t (Set.mem_univ t) (vec3 x₁ 0 x₃) hx₃) δ η
  · have hJ0 : ∀ t x₁,
        (cfg.c ^ 2 * h₀Pos t x₁ 0 + (cfg.ρ₀⁻¹ * cfg.B₂Pos) * B₂₀Pos t x₁ 0) +
          (-(cfg.c ^ 2) * h₀Neg t x₁ 0 + -(cfg.ρ₀⁻¹ * cfg.B₂Neg) * B₂₀Neg t x₁ 0) = 0 :=
      fun t x₁ ↦ by
        have h := (hIF t (Set.mem_univ t) (vec3 x₁ 0 0) (by simp [mem_flatInterface])).1
        rw [interfaceJump_apply] at h; simp only [liftScalar2D_apply, vec3_zero, vec3_two] at h
        linarith
    have hfour : tangentialFourier2D (fun t x₁ ↦
        (((cfg.c ^ 2 * h₀Pos t x₁ 0 + (cfg.ρ₀⁻¹ * cfg.B₂Pos) * B₂₀Pos t x₁ 0) +
          (-(cfg.c ^ 2) * h₀Neg t x₁ 0 + -(cfg.ρ₀⁻¹ * cfg.B₂Neg) * B₂₀Neg t x₁ 0) : ℝ) : ℂ))
        δ η = 0 := by
      rw [show (fun t x₁ ↦ (((cfg.c ^ 2 * h₀Pos t x₁ 0 + (cfg.ρ₀⁻¹ * cfg.B₂Pos) * B₂₀Pos t x₁ 0) +
          (-(cfg.c ^ 2) * h₀Neg t x₁ 0 + -(cfg.ρ₀⁻¹ * cfg.B₂Neg) * B₂₀Neg t x₁ 0) : ℝ) : ℂ)) =
          fun _ _ ↦ (0 : ℂ) from by ext t x₁; exact_mod_cast hJ0 t x₁]
      simp [tangentialFourier2D_apply]
    have h0P := (hHP.tanReg 0 (Set.mem_univ 0)).int_u
    have h0N := (hHN.tanReg 0 (Set.mem_univ 0)).int_u
    have b0P := (hBP.tanReg 0 (Set.mem_univ 0)).int_u
    have b0N := (hBN.tanReg 0 (Set.mem_univ 0)).int_u
    rw [tangentialFourier2D_add ((h0P.const_mul _).add (b0P.const_mul _))
        ((h0N.const_mul _).add (b0N.const_mul _)) δ η,
      tangentialFourier2D_linear_comb (f := fun t x₁ ↦ h₀Pos t x₁ 0)
        (g := fun t x₁ ↦ B₂₀Pos t x₁ 0) (cfg.c ^ 2) (cfg.ρ₀⁻¹ * cfg.B₂Pos) h0P b0P δ η,
      tangentialFourier2D_linear_comb (f := fun t x₁ ↦ h₀Neg t x₁ 0)
        (g := fun t x₁ ↦ B₂₀Neg t x₁ 0) (-(cfg.c ^ 2)) (-(cfg.ρ₀⁻¹ * cfg.B₂Neg)) h0N b0N δ η]
      at hfour
    push_cast at hfour
    rw [show ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) = (cfg.ρ₀ : ℂ)⁻¹ * (cfg.B₂Pos : ℂ) by push_cast; rfl,
      show ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) = (cfg.ρ₀ : ℂ)⁻¹ * (cfg.B₂Neg : ℂ) by push_cast; rfl]
    linear_combination hfour
  · let termHP : ℝ → ℝ → ℝ := fun t x₁ ↦ deriv (h₀Pos t x₁) 0
    let termHN : ℝ → ℝ → ℝ := fun t x₁ ↦ deriv (h₀Neg t x₁) 0
    let termBP : ℝ → ℝ → ℝ := fun t x₁ ↦ deriv (B₂₀Pos t x₁) 0
    let termBN : ℝ → ℝ → ℝ := fun t x₁ ↦ deriv (B₂₀Neg t x₁) 0
    let termRHS : ℝ → ℝ → ℝ := fun t x₁ ↦
      dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y') t (vec2 x₁ 0)
    have hHP_int : Integrable (fun p : ℝ × ℝ ↦ termHP p.1 p.2) volume :=
      hHP.int_dz 0 (Set.mem_univ 0)
    have hHN_int : Integrable (fun p : ℝ × ℝ ↦ termHN p.1 p.2) volume :=
      hHN.int_dz 0 (Set.mem_univ 0)
    have hBP_int : Integrable (fun p : ℝ × ℝ ↦ termBP p.1 p.2) volume :=
      hBP.int_dz 0 (Set.mem_univ 0)
    have hBN_int : Integrable (fun p : ℝ × ℝ ↦ termBN p.1 p.2) volume :=
      hBN.int_dz 0 (Set.mem_univ 0)
    have hRHS_eq : termRHS = fun t x₁ ↦
        γ * deriv (f₀ t) x₁ + deriv (fun s ↦ deriv (f₀ s) x₁) t := by
      ext t x₁; simp [termRHS, dampedTimeOp_apply, tangentialPartial_zero_liftFront1D]
    have hRHS_int : Integrable (fun p : ℝ × ℝ ↦ termRHS p.1 p.2) volume := by
      rw [show (fun p : ℝ × ℝ ↦ termRHS p.1 p.2) = fun p : ℝ × ℝ ↦
          γ * deriv (f₀ p.1) p.2 + deriv (fun s ↦ deriv (f₀ s) p.2) p.1 from
        funext fun p ↦ congrFun (congrFun hRHS_eq p.1) p.2]
      exact (hf₀_x.int_u.const_mul γ).add hf₀_x.int_dt
    have hJ1 : ∀ t x₁,
        (cfg.c ^ 2 * termHP t x₁ + (cfg.ρ₀⁻¹ * cfg.B₂Pos) * termBP t x₁) -
          (cfg.c ^ 2 * termHN t x₁ + (cfg.ρ₀⁻¹ * cfg.B₂Neg) * termBN t x₁) =
          -4 * cfg.v₁Pos * termRHS t x₁ := fun t x₁ ↦ by
      have h := (hIF t (Set.mem_univ t) (vec3 x₁ 0 0) (by simp [mem_flatInterface])).2
      rw [interfaceJump_apply, partialDeriv3_liftScalar2D, partialDeriv3_liftScalar2D,
        partialDeriv3_liftScalar2D, partialDeriv3_liftScalar2D] at h
      simpa [termHP, termHN, termBP, termBN, termRHS, tangentialProj_vec3] using h
    have heq_fn : (fun t x₁ ↦ ((cfg.c ^ 2 * termHP t x₁ + (cfg.ρ₀⁻¹ * cfg.B₂Pos) * termBP t x₁ +
          (-(cfg.c ^ 2) * termHN t x₁ + -(cfg.ρ₀⁻¹ * cfg.B₂Neg) * termBN t x₁) : ℝ) : ℂ)) =
        fun t x₁ ↦ ((-4 * cfg.v₁Pos * termRHS t x₁ : ℝ) : ℂ) := by
      ext t x₁; congr 1; linarith [hJ1 t x₁]
    have hfour := congrArg (fun φ ↦ tangentialFourier2D φ δ η) heq_fn
    rw [tangentialFourier2D_add ((hHP_int.const_mul _).add (hBP_int.const_mul _))
        ((hHN_int.const_mul _).add (hBN_int.const_mul _)) δ η,
      tangentialFourier2D_linear_comb (f := termHP) (g := termBP)
        (cfg.c ^ 2) (cfg.ρ₀⁻¹ * cfg.B₂Pos) hHP_int hBP_int δ η,
      tangentialFourier2D_linear_comb (f := termHN) (g := termBN)
        (-(cfg.c ^ 2)) (-(cfg.ρ₀⁻¹ * cfg.B₂Neg)) hHN_int hBN_int δ η,
      tangentialFourier2D_const_mul (-4 * cfg.v₁Pos) hRHS_int δ η,
      show (fun t x₁ ↦ (termRHS t x₁ : ℂ)) = fun t x₁ ↦
        ((dampedTimeOp γ (fun s y' ↦ tangentialPartial 0 (liftFront1D f₀ s) y') t
          (vec2 x₁ 0) : ℝ) : ℂ) from rfl,
      tangentialFourier2D_dampedTimeOp_deriv_x γ hf₀ hf₀_x δ η,
      show tangentialFourier2D (fun t x₁ ↦ (termHP t x₁ : ℂ)) δ η =
        deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) 0 from
        (hHP.deriv_hat_eq (Set.mem_univ 0) δ η).symm,
      show tangentialFourier2D (fun t x₁ ↦ (termHN t x₁ : ℂ)) δ η =
        deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ y : ℂ)) δ η) 0 from
        (hHN.deriv_hat_eq (Set.mem_univ 0) δ η).symm,
      show tangentialFourier2D (fun t x₁ ↦ (termBP t x₁ : ℂ)) δ η =
        deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Pos t x₁ y : ℂ)) δ η) 0 from
        (hBP.deriv_hat_eq (Set.mem_univ 0) δ η).symm,
      show tangentialFourier2D (fun t x₁ ↦ (termBN t x₁ : ℂ)) δ η =
        deriv (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (B₂₀Neg t x₁ y : ℂ)) δ η) 0 from
        (hBN.deriv_hat_eq (Set.mem_univ 0) δ η).symm] at hfour
    push_cast at hfour
    rw [show ((cfg.ρ₀⁻¹ * cfg.B₂Pos : ℝ) : ℂ) = (cfg.ρ₀ : ℂ)⁻¹ * (cfg.B₂Pos : ℂ) by push_cast; rfl,
      show ((cfg.ρ₀⁻¹ * cfg.B₂Neg : ℝ) : ℂ) = (cfg.ρ₀ : ℂ)⁻¹ * (cfg.B₂Neg : ℂ) by push_cast; rfl]
    linear_combination hfour

/-- **Full space-time Theorem 2.1 (damped `(3.5*)`–`(3.6*)` formulation)**: for $\gamma > 0$,
any smooth $(t, x_1)$-integrable and decaying solution `(f₀, h₀±, B₂₀±, K₀±)` of the damped
2D space-time front equation `(3.5*)` and wave-jump system `(3.6*)` satisfying the asymptotic
decay conditions `(3.7*)`–`(3.8*)` produces tangential Fourier transforms satisfying the exact
pseudo-differential front equation `(3.9*)` (repaired with $\bar{C}_B^2$) in both `rawFrontSymbol`
and `frontSymbol` forms. -/
theorem spacetime_theorem2_1 (cfg : RectilinearConfig) {γ : ℝ} (hγ : 0 < γ)
    {f₀ : ℝ → ℝ → ℝ} {h₀Pos h₀Neg B₂₀Pos B₂₀Neg K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ}
    (hf₀ : TangentialFourierReg f₀)
    (hf₀_x : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁))
    (hHP : NormalParametricFourierReg h₀Pos Set.univ)
    (hHN : NormalParametricFourierReg h₀Neg Set.univ)
    (hBP : NormalParametricFourierReg B₂₀Pos Set.univ)
    (hBN : NormalParametricFourierReg B₂₀Neg Set.univ)
    (hHP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hHP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hKP_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Pos p.1 p.2 y) volume)
    (hKN_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Neg p.1 p.2 y) volume)
    (hKP_cont : ∀ p : ℝ × ℝ, Continuous (K₀Pos p.1 p.2))
    (hKN_cont : ∀ p : ℝ × ℝ, Continuous (K₀Neg p.1 p.2))
    (hKP_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Pos p.1 p.2 z‖ ≤ bound p)
    (hKN_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Neg p.1 p.2 z‖ ≤ bound p)
    (hFront : ∀ t, SatisfiesDampedFrontEq2D cfg γ (liftFront1D f₀) t
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
      (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg))
    (hWJ : IsDampedWaveJump2D cfg γ Set.univ (liftFront1D f₀)
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
      (liftScalar2D K₀Pos) (liftScalar2D K₀Neg))
    (δ η : ℝ)
    (hhP_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0))
    (hhN_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0))
    (hKP_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0))
    (hKN_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0)) :
    let τ := (γ : ℂ) + I * (δ : ℂ)
    let fHat := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
    let KHatPos := fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
    let KHatNeg := fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
    rawFrontSymbol cfg τ η * fHat +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 ∧
      frontSymbol cfg τ η * fHat +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := by
  have hτ : 0 < ((γ : ℂ) + I * (δ : ℂ)).re := by simpa using hγ
  exact ode_normalMode_front_eq cfg hτ
    (contDiff2_hat_of_normalParametric hHP δ η)
    (contDiff2_hat_of_normalParametric hHN δ η)
    (contDiff2_hat_of_normalParametric hBP δ η)
    (contDiff2_hat_of_normalParametric hBN δ η)
    (continuous_hat_of_local_bound hKP_meas hKP_cont hKP_bound δ η)
    (continuous_hat_of_local_bound hKN_meas hKN_cont hKN_bound δ η)
    (fourierFrontEq_of_damped cfg γ hf₀ hHP hHN hBP hBN hFront δ η)
    (fourierWaveJump_of_damped cfg γ hf₀ hf₀_x hHP hHN hBP hBN
      hHP_conv hBP_conv hHN_conv hBN_conv hHP3 hBP3 hHN3 hBN3 hWJ δ η)
    hhP_lim hhN_lim hKP_lim hKN_lim

/-- Unit magneto-acoustic speed specialization ($\bar{C}_B = 1$) of `spacetime_theorem2_1`,
matching the literal printed pseudo-differential front equation `(3.9*)`. -/
theorem spacetime_theorem2_1_unit_speed (cfg : RectilinearConfig)
    (hUnit : cfg.magnetoAcousticSpeed = 1) {γ : ℝ} (hγ : 0 < γ)
    {f₀ : ℝ → ℝ → ℝ} {h₀Pos h₀Neg B₂₀Pos B₂₀Neg K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ}
    (hf₀ : TangentialFourierReg f₀)
    (hf₀_x : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁))
    (hHP : NormalParametricFourierReg h₀Pos Set.univ)
    (hHN : NormalParametricFourierReg h₀Neg Set.univ)
    (hBP : NormalParametricFourierReg B₂₀Pos Set.univ)
    (hBN : NormalParametricFourierReg B₂₀Neg Set.univ)
    (hHP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hHP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hKP_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Pos p.1 p.2 y) volume)
    (hKN_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Neg p.1 p.2 y) volume)
    (hKP_cont : ∀ p : ℝ × ℝ, Continuous (K₀Pos p.1 p.2))
    (hKN_cont : ∀ p : ℝ × ℝ, Continuous (K₀Neg p.1 p.2))
    (hKP_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Pos p.1 p.2 z‖ ≤ bound p)
    (hKN_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖K₀Neg p.1 p.2 z‖ ≤ bound p)
    (hFront : ∀ t, SatisfiesDampedFrontEq2D cfg γ (liftFront1D f₀) t
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
      (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg))
    (hWJ : IsDampedWaveJump2D cfg γ Set.univ (liftFront1D f₀)
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
      (liftScalar2D K₀Pos) (liftScalar2D K₀Neg))
    (δ η : ℝ)
    (hhP_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0))
    (hhN_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0))
    (hKP_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0))
    (hKN_lim : Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0)) :
    let τ := (γ : ℂ) + I * (δ : ℂ)
    let fHat := tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) δ η
    let KHatPos := fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η
    let KHatNeg := fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) δ η
    rawFrontSymbol cfg τ η * fHat +
        ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 ∧
      frontSymbol cfg τ η * fHat +
        ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := by
  have h := spacetime_theorem2_1 cfg hγ hf₀ hf₀_x hHP hHN hBP hBN
    hHP_conv hBP_conv hHN_conv hBN_conv hHP3 hBP3 hHN3 hBN3
    hKP_meas hKN_meas hKP_cont hKN_cont hKP_bound hKN_bound
    hFront hWJ δ η hhP_lim hhN_lim hKP_lim hKN_lim
  simpa [hUnit] using h

/-- **Full space-time Theorem 2.1 (undamped `(2.11)`–`(2.12)` formulation)**: starting directly
from the undamped $C^2$ two-dimensional linearized front equation `(2.11)` and wave-jump system
`(2.12)` whose $e^{-\gamma t}$-damped profiles satisfy the tangential Fourier regularity and decay
assumptions, conjugation by $e^{-\gamma t}$ (`dampedFrontEq2D_iff_undamped`,
`dampedWaveJump2D_iff_undamped`) yields the exact pseudo-differential equation `(3.9*)`. -/
theorem spacetime_undamped_theorem2_1 (cfg : RectilinearConfig) {γ : ℝ} (hγ : 0 < γ)
    {fU : ℝ → ℝ → ℝ} {hUPos hUNeg B₂UPos B₂UNeg KUPos KUNeg : ℝ → ℝ → ℝ → ℝ}
    (hfU_c2 : ContDiff ℝ 2 (Function.uncurry fU))
    (hhUP_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ hUPos p.1 p.2.1 p.2.2))
    (hhUN_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ hUNeg p.1 p.2.1 p.2.2))
    (hBUP_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ B₂UPos p.1 p.2.1 p.2.2))
    (hBUN_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ B₂UNeg p.1 p.2.1 p.2.2))
    (hf₀ : TangentialFourierReg (fun t x₁ ↦ Real.exp (-γ * t) * fU t x₁))
    (hf₀_x : TangentialFourierReg (fun t x₁ ↦ deriv (fun r ↦ Real.exp (-γ * t) * fU t r) x₁))
    (hHP : NormalParametricFourierReg (fun t x₁ y ↦ Real.exp (-γ * t) * hUPos t x₁ y) Set.univ)
    (hHN : NormalParametricFourierReg (fun t x₁ y ↦ Real.exp (-γ * t) * hUNeg t x₁ y) Set.univ)
    (hBP : NormalParametricFourierReg (fun t x₁ y ↦ Real.exp (-γ * t) * B₂UPos t x₁ y) Set.univ)
    (hBN : NormalParametricFourierReg (fun t x₁ y ↦ Real.exp (-γ * t) * B₂UNeg t x₁ y) Set.univ)
    (hHP_conv : ∀ y > (0 : ℝ),
      TangentialConvectiveReg (fun t x₁ ↦ Real.exp (-γ * t) * hUPos t x₁ y))
    (hBP_conv : ∀ y > (0 : ℝ),
      TangentialConvectiveReg (fun t x₁ ↦ Real.exp (-γ * t) * B₂UPos t x₁ y))
    (hHN_conv : ∀ x₃ < (0 : ℝ),
      TangentialConvectiveReg (fun t x₁ ↦ Real.exp (-γ * t) * hUNeg t x₁ x₃))
    (hBN_conv : ∀ x₃ < (0 : ℝ),
      TangentialConvectiveReg (fun t x₁ ↦ Real.exp (-γ * t) * B₂UNeg t x₁ x₃))
    (hHP3 : ∀ y > (0 : ℝ),
      ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ Real.exp (-γ * t) * hUPos t x₁ y))
    (hBP3 : ∀ y > (0 : ℝ),
      ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ Real.exp (-γ * t) * B₂UPos t x₁ y))
    (hHN3 : ∀ x₃ < (0 : ℝ),
      ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ Real.exp (-γ * t) * hUNeg t x₁ x₃))
    (hBN3 : ∀ x₃ < (0 : ℝ),
      ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ Real.exp (-γ * t) * B₂UNeg t x₁ x₃))
    (hKP_meas : ∀ y, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-γ * p.1) * KUPos p.1 p.2 y) volume)
    (hKN_meas : ∀ y, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-γ * p.1) * KUNeg p.1 p.2 y) volume)
    (hKP_cont : ∀ p : ℝ × ℝ, Continuous (fun y ↦ Real.exp (-γ * p.1) * KUPos p.1 p.2 y))
    (hKN_cont : ∀ p : ℝ × ℝ, Continuous (fun y ↦ Real.exp (-γ * p.1) * KUNeg p.1 p.2 y))
    (hKP_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧
        ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖Real.exp (-γ * p.1) * KUPos p.1 p.2 z‖ ≤ bound p)
    (hKN_bound : ∀ y : ℝ, ∃ s ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧
        ∀ p : ℝ × ℝ, ∀ z ∈ s, ‖Real.exp (-γ * p.1) * KUNeg p.1 p.2 z‖ ≤ bound p)
    (hFront : ∀ t, SatisfiesLinearizedFrontEq2D cfg (liftFront1D fU) t
      (liftScalar2D hUPos) (liftScalar2D hUNeg) (liftScalar2D B₂UPos) (liftScalar2D B₂UNeg))
    (hWJ : IsLinearizedWaveJump2D cfg Set.univ (liftFront1D fU)
      (liftScalar2D hUPos) (liftScalar2D hUNeg) (liftScalar2D B₂UPos) (liftScalar2D B₂UNeg)
      (liftScalar2D KUPos) (liftScalar2D KUNeg))
    (δ η : ℝ)
    (hhP_lim : Tendsto (fun y : ℝ ↦
      tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * hUPos t x₁ y : ℝ) : ℂ)) δ η)
      atTop (𝓝 0))
    (hhN_lim : Tendsto (fun y : ℝ ↦
      tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * hUNeg t x₁ (-y) : ℝ) : ℂ)) δ η)
      atTop (𝓝 0))
    (hKP_lim : Tendsto (fun y : ℝ ↦
      tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * KUPos t x₁ y : ℝ) : ℂ)) δ η)
      atTop (𝓝 0))
    (hKN_lim : Tendsto (fun y : ℝ ↦
      tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * KUNeg t x₁ (-y) : ℝ) : ℂ)) δ η)
      atTop (𝓝 0)) :
    let τ := (γ : ℂ) + I * (δ : ℂ)
    let fHat := tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * fU t x₁ : ℝ) : ℂ)) δ η
    let KHatPos := fun y : ℝ ↦
      tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * KUPos t x₁ y : ℝ) : ℂ)) δ η
    let KHatNeg := fun y : ℝ ↦
      tangentialFourier2D (fun t x₁ ↦ ((Real.exp (-γ * t) * KUNeg t x₁ y : ℝ) : ℂ)) δ η
    rawFrontSymbol cfg τ η * fHat +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 ∧
      frontSymbol cfg τ η * fHat +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
          ((muPlus cfg τ η * muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) *
          normalModeForcingW cfg τ η KHatPos KHatNeg = 0 := by
  have hFrontD : ∀ t, SatisfiesDampedFrontEq2D cfg γ
      (liftFront1D fun s r ↦ Real.exp (-γ * s) * fU s r) t
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * hUPos s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * hUNeg s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * B₂UPos s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * B₂UNeg s r z) := fun t ↦ by
    have heq := (dampedFrontEq2D_iff_undamped cfg γ (contDiff_uncurry_liftFront1D hfU_c2) t
      (liftScalar2D hUPos) (liftScalar2D hUNeg) (liftScalar2D B₂UPos) (liftScalar2D B₂UNeg)).mpr
      (hFront t)
    simpa [liftFront1D_def, liftScalar2D_def] using heq
  have hWJD : IsDampedWaveJump2D cfg γ Set.univ
      (liftFront1D fun s r ↦ Real.exp (-γ * s) * fU s r)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * hUPos s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * hUNeg s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * B₂UPos s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * B₂UNeg s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * KUPos s r z)
      (liftScalar2D fun s r z ↦ Real.exp (-γ * s) * KUNeg s r z) := by
    have heq := (dampedWaveJump2D_iff_undamped cfg γ Set.univ
      (liftScalar2D KUPos) (liftScalar2D KUNeg)
      (contDiff_uncurry_liftFront1D hfU_c2)
      (contDiff_uncurry_liftScalar2D hhUP_c2)
      (contDiff_uncurry_liftScalar2D hhUN_c2)
      (contDiff_uncurry_liftScalar2D hBUP_c2)
      (contDiff_uncurry_liftScalar2D hBUN_c2)).mpr hWJ
    simpa [liftFront1D_def, liftScalar2D_def] using heq
  exact spacetime_theorem2_1 cfg hγ hf₀ hf₀_x hHP hHN hBP hBN
    hHP_conv hBP_conv hHN_conv hBN_conv hHP3 hBP3 hHN3 hBN3
    hKP_meas hKN_meas hKP_cont hKN_cont hKP_bound hKN_bound
    hFrontD hWJD δ η hhP_lim hhN_lim hKP_lim hKN_lim

/-! ### 2. Schwartz–Sobolev Bridge to `SolvesRepairedFrontEq` and `front_wellPosedness` -/

/-- For any Schwartz tangential profile `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` representing a real
damped space-time field `f₀ t x₁ = (φ (vec2 t x₁)).re`, `dampedFourier` of its Sobolev lift agrees
almost everywhere with `tangentialFourier2D (fun t x₁ ↦ φ (vec2 t x₁)) (ξ 0) (ξ 1)`. -/
theorem dampedFourier_schwartz_ae_eq_tangentialFourier2D (s γ : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    dampedFourier (WeightedSobolevSpace.ofDampedSobolev γ
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        tangentialFourier2D (fun t x₁ ↦ φ (vec2 t x₁)) (ξ 0) (ξ 1) := by
  rw [dampedFourier_ofDampedSobolev]
  filter_upwards [sobolevFourierHat_schwartz_ae_eq_integral s φ] with ξ hξ
  rw [hξ, tangentialFourier2D_eq_euclidean_integral]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [vec2_coords]

/-- **Normal-mode / `frontForcingW` agreement**: if `Kpos : UpperHalfSpaceSobolev s γ` and
`Kneg : LowerHalfSpaceSobolev s γ` agree a.e. in $y > 0$ with Schwartz-in-$(t, x_1)$ damped
sections `φPos y, φNeg (-y) : 𝓢(ℝ², ℂ)` generated by real functions `K₀Pos, K₀Neg`, then
`frontForcingW cfg Kpos Kneg ξ` agrees almost everywhere with `normalModeForcingW cfg
(laplaceFreq γ ξ) (ξ 1)` applied to their tangential Fourier transforms. -/
theorem frontForcingW_ae_eq_normalModeForcingW (cfg : RectilinearConfig) {s γ : ℝ}
    [hγ : Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    {K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ}
    {φPos φNeg : ℝ → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hφPos_re : ∀ y t x₁, φPos y (vec2 t x₁) = (K₀Pos t x₁ y : ℂ))
    (hφNeg_re : ∀ z t x₁, φNeg z (vec2 t x₁) = (K₀Neg t x₁ z : ℂ))
    (hKpos_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (Kpos : ℝ → WeightedSobolevSpace s γ) y =
        WeightedSobolevSpace.ofDampedSobolev γ
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 (φPos y)))
    (hKneg_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (Kneg : ℝ → WeightedSobolevSpace s γ) (-y) =
        WeightedSobolevSpace.ofDampedSobolev γ
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 (φNeg (-y))))
    (hmPos : Measurable (Function.uncurry fun (y : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) (ξ 0) (ξ 1)))
    (hmNeg : Measurable (Function.uncurry fun (y : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) (ξ 0) (ξ 1))) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      frontForcingW cfg Kpos Kneg ξ =
        normalModeForcingW cfg (laplaceFreq γ ξ) (ξ 1)
          (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) (ξ 0) (ξ 1))
          (fun y ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ y : ℂ)) (ξ 0) (ξ 1)) := by
  let μpos : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let ν₂ : Measure E2 := volume
  have hup_y : ∀ᵐ y ∂μpos, ∀ᵐ ξ ∂ν₂,
      upperHalfFourierHat Kpos ξ y =
        tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) (ξ 0) (ξ 1) := by
    filter_upwards [upperHalfFourierHat_ae_eq_dampedFourier Kpos, hKpos_ae] with y hy₁ hy₂
    filter_upwards [hy₁, dampedFourier_schwartz_ae_eq_tangentialFourier2D s γ (φPos y)]
      with ξ hξ₁ hξ₂
    rw [hξ₁, hy₂, hξ₂]
    simp_rw [hφPos_re]
  have hlo_y : ∀ᵐ y ∂μpos, ∀ᵐ ξ ∂ν₂,
      lowerHalfFourierHat Kneg ξ y =
        tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) (ξ 0) (ξ 1) := by
    filter_upwards [lowerHalfFourierHat_ae_eq_dampedFourier Kneg, hKneg_ae] with y hy₁ hy₂
    filter_upwards [hy₁, dampedFourier_schwartz_ae_eq_tangentialFourier2D s γ (φNeg (-y))]
      with ξ hξ₁ hξ₂
    rw [hξ₁, hy₂, hξ₂]
    simp_rw [hφNeg_re]
  have hup_prod : ∀ᵐ p : ℝ × E2 ∂(μpos.prod ν₂),
      upperHalfFourierHat Kpos p.2 p.1 =
        tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ p.1 : ℂ)) (p.2 0) (p.2 1) :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((measurable_uncurry_upperHalfFourierHat Kpos).comp measurable_swap)
        hmPos)).mpr hup_y
  have hlo_prod : ∀ᵐ p : ℝ × E2 ∂(μpos.prod ν₂),
      lowerHalfFourierHat Kneg p.2 p.1 =
        tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-p.1) : ℂ)) (p.2 0) (p.2 1) :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((measurable_uncurry_lowerHalfFourierHat Kneg).comp measurable_swap)
        hmNeg)).mpr hlo_y
  have hup_ξ := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hup_prod)
  have hlo_ξ := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hlo_prod)
  filter_upwards [hup_ξ, hlo_ξ] with ξ hξP hξN
  rw [frontForcingW_apply, normalModeForcingW_apply]
  have hξP' : ∀ᵐ y : ℝ ∂μpos, upperHalfFourierHat Kpos ξ y =
      tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) (ξ 0) (ξ 1) := by
    refine hξP.mono fun y hy ↦ ?_
    simpa [Prod.swap] using hy
  have hξN' : ∀ᵐ y : ℝ ∂μpos, lowerHalfFourierHat Kneg ξ y =
      tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) (ξ 0) (ξ 1) := by
    refine hξN.mono fun y hy ↦ ?_
    simpa [Prod.swap] using hy
  have hI1 : (∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
        upperHalfFourierHat Kpos ξ y) =
      ∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
          tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) (ξ 0) (ξ 1) := by
    refine integral_congr_ae (hξP'.mono fun y hy ↦ ?_)
    dsimp only; rw [hy]
  have hI2 : (∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
        lowerHalfFourierHat Kneg ξ y) =
      ∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
          tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) (ξ 0) (ξ 1) := by
    refine integral_congr_ae (hξN'.mono fun y hy ↦ ?_)
    dsimp only; rw [hy]
  rw [hI1, hI2]

/-- **Bridge from space-time Theorem 2.1 to Sobolev well-posedness (`SolvesRepairedFrontEq` and
`front_wellPosedness`)**: whenever a classical damped space-time solution `(f₀, h₀±, B₂₀±, K₀±)`
of `(3.5*)`–`(3.6*)` has tangential Schwartz data `φ_f ∈ 𝓢(ℝ², ℂ)` representing `f₀` in
`WeightedSobolevSpace (s + 1) γ` and half-space Schwartz sections `φPos y, φNeg (-y)` representing
`(Kpos, Kneg) : UpperHalfSpaceSobolev s γ × LowerHalfSpaceSobolev s γ`, the constructed
`f : WeightedSobolevSpace (s + 1) γ` satisfies `SolvesRepairedFrontEq cfg Kpos Kneg f` and, in the
supersonic regime $\sqrt{2} < M_B$, agrees with the unique Theorem 2.2 solution and satisfies the
$\gamma^3$ energy estimate. -/
theorem schwartz_normalMode_solvesRepairedFrontEq (cfg : RectilinearConfig) {s γ : ℝ}
    [hγ : Fact (1 ≤ γ)]
    {f₀ : ℝ → ℝ → ℝ} {h₀Pos h₀Neg B₂₀Pos B₂₀Neg K₀Pos K₀Neg : ℝ → ℝ → ℝ → ℝ}
    (φ_f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (hφ_f : ∀ t x₁, φ_f (vec2 t x₁) = (f₀ t x₁ : ℂ))
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    {φPos φNeg : ℝ → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hφPos_re : ∀ y t x₁, φPos y (vec2 t x₁) = (K₀Pos t x₁ y : ℂ))
    (hφNeg_re : ∀ z t x₁, φNeg z (vec2 t x₁) = (K₀Neg t x₁ z : ℂ))
    (hKpos_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (Kpos : ℝ → WeightedSobolevSpace s γ) y =
        WeightedSobolevSpace.ofDampedSobolev γ
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 (φPos y)))
    (hKneg_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (Kneg : ℝ → WeightedSobolevSpace s γ) (-y) =
        WeightedSobolevSpace.ofDampedSobolev γ
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 (φNeg (-y))))
    (hmPos : Measurable (Function.uncurry fun (y : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) (ξ 0) (ξ 1)))
    (hmNeg : Measurable (Function.uncurry fun (y : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) (ξ 0) (ξ 1)))
    (hf₀ : TangentialFourierReg f₀)
    (hf₀_x : TangentialFourierReg (fun t x₁ ↦ deriv (f₀ t) x₁))
    (hHP : NormalParametricFourierReg h₀Pos Set.univ)
    (hHN : NormalParametricFourierReg h₀Neg Set.univ)
    (hBP : NormalParametricFourierReg B₂₀Pos Set.univ)
    (hBN : NormalParametricFourierReg B₂₀Neg Set.univ)
    (hHP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP_conv : ∀ y > (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN_conv : ∀ x₃ < (0 : ℝ), TangentialConvectiveReg (fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hHP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Pos t x₁ y))
    (hBP3 : ∀ y > (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Pos t x₁ y))
    (hHN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ h₀Neg t x₁ x₃))
    (hBN3 : ∀ x₃ < (0 : ℝ), ContDiff ℝ 3 (Function.uncurry fun t x₁ ↦ B₂₀Neg t x₁ x₃))
    (hKP_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Pos p.1 p.2 y) volume)
    (hKN_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀Neg p.1 p.2 y) volume)
    (hKP_cont : ∀ p : ℝ × ℝ, Continuous (K₀Pos p.1 p.2))
    (hKN_cont : ∀ p : ℝ × ℝ, Continuous (K₀Neg p.1 p.2))
    (hKP_bound : ∀ y : ℝ, ∃ u ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ u, ‖K₀Pos p.1 p.2 z‖ ≤ bound p)
    (hKN_bound : ∀ y : ℝ, ∃ u ∈ 𝓝 y, ∃ bound : ℝ × ℝ → ℝ,
      Integrable bound volume ∧ ∀ p : ℝ × ℝ, ∀ z ∈ u, ‖K₀Neg p.1 p.2 z‖ ≤ bound p)
    (hFront : ∀ t, SatisfiesDampedFrontEq2D cfg γ (liftFront1D f₀) t
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg)
      (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg))
    (hWJ : IsDampedWaveJump2D cfg γ Set.univ (liftFront1D f₀)
      (liftScalar2D h₀Pos) (liftScalar2D h₀Neg) (liftScalar2D B₂₀Pos) (liftScalar2D B₂₀Neg)
      (liftScalar2D K₀Pos) (liftScalar2D K₀Neg))
    (hhP_lim : ∀ δ η, Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0))
    (hhN_lim : ∀ δ η, Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (h₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0))
    (hKP_lim : ∀ δ η, Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Pos t x₁ y : ℂ)) δ η) atTop (𝓝 0))
    (hKN_lim : ∀ δ η, Tendsto
      (fun y : ℝ ↦ tangentialFourier2D (fun t x₁ ↦ (K₀Neg t x₁ (-y) : ℂ)) δ η) atTop (𝓝 0)) :
    let f : WeightedSobolevSpace (s + 1) γ :=
      WeightedSobolevSpace.ofDampedSobolev γ
        (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 φ_f)
    SolvesRepairedFrontEq cfg Kpos Kneg f ∧
      (Real.sqrt 2 < cfg.machNumberB →
        ∃ C > (0 : ℝ), γ ^ 3 * ‖f‖ ^ 2 ≤ C * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2)) := by
  let f : WeightedSobolevSpace (s + 1) γ :=
    WeightedSobolevSpace.ofDampedSobolev γ
      (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 φ_f)
  have hγ_pos : 0 < γ := Fact.out
  have hf_ae : dampedFourier f =ᵐ[volume]
      fun ξ : E2 ↦ tangentialFourier2D (fun t x₁ ↦ (f₀ t x₁ : ℂ)) (ξ 0) (ξ 1) := by
    filter_upwards [dampedFourier_schwartz_ae_eq_tangentialFourier2D (s + 1) γ φ_f] with ξ hξ
    rw [hξ]; simp_rw [hφ_f]
  have hW_ae := frontForcingW_ae_eq_normalModeForcingW cfg Kpos Kneg hφPos_re hφNeg_re
    hKpos_ae hKneg_ae hmPos hmNeg
  have hSol : SolvesRepairedFrontEq cfg Kpos Kneg f := by
    rw [solvesRepairedFrontEq_iff]
    filter_upwards [hf_ae, hW_ae] with ξ hξ_f hξ_W
    have h21 := (spacetime_theorem2_1 cfg hγ_pos hf₀ hf₀_x hHP hHN hBP hBN
      hHP_conv hBP_conv hHN_conv hBN_conv hHP3 hBP3 hHN3 hBN3
      hKP_meas hKN_meas hKP_cont hKN_cont hKP_bound hKN_bound
      hFront hWJ (ξ 0) (ξ 1)
      (hhP_lim (ξ 0) (ξ 1)) (hhN_lim (ξ 0) (ξ 1))
      (hKP_lim (ξ 0) (ξ 1)) (hKN_lim (ξ 0) (ξ 1))).1
    rw [← laplaceFreq_def γ ξ] at h21
    rw [hξ_f, hξ_W]
    exact h21
  refine ⟨hSol, fun hmach ↦ ?_⟩
  obtain ⟨C, hC, hwell⟩ := front_wellPosedness hmach
  obtain ⟨f_u, _, hest, huniq⟩ := hwell s γ Kpos Kneg
  have hf_eq : f = f_u := huniq f hSol
  rw [← hf_eq] at hest
  exact ⟨C, hC, hest⟩

end Papers.arxiv_2504_18303
