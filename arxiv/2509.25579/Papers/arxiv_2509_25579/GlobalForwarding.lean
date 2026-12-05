module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Velimir Todorovski, Kwang
   Hak Kim, Alessandro Astolfi, "Integrator Forwading Design for Unicycles with Constant and
   Actuated Velocity in Polar Coordinates", arXiv:2509.25579,
   https://arxiv.org/abs/2509.25579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ClassKLComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_25579.Kinematics
public import Papers.arxiv_2509_25579.Stability

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Section 3.1: Global Forwarding (GloFo) Controller

This module formalizes Section 3.1 ("Global Forwarding (GloFo) Controller") of Miroslav Krstić,
Velimir Todorovski, Kwang Hak Kim, and Alessandro Astolfi, *Integrator Forwading Design for
Unicycles with Constant and Actuated Velocity in Polar Coordinates*, `arXiv:2509.25579`, in Lean
with standard axioms.

## Main declarations

- **Sine integral (`\eqref{eq:Si_function}`)**:
  `Papers.arxiv_2509_25579.sineIntegral`.
- **Forwarding coordinate, steering law, and strict CLF**:
  `Papers.arxiv_2509_25579.gloFoForwarding`,
  `Papers.arxiv_2509_25579.gloFoLaw`,
  `Papers.arxiv_2509_25579.gloFoV`,
  `Papers.arxiv_2509_25579.hasFDerivAt_gloFoV`,
  `Papers.arxiv_2509_25579.gloFoV_deriv_along_field`.
- **Regularity and global ODE well-posedness on `stateSpaceS`**:
  `Papers.arxiv_2509_25579.locallyLipschitzOn_reducedModularField_gloFo`,
  `Papers.arxiv_2509_25579.existsUnique_globalForwardODESol_gloFo`,
  `Papers.arxiv_2509_25579.existsUnique_globalForwardODESol_closedLoop_gloFo`.
- **Global asymptotic stability and strict CLF on `stateSpaceS` and `sigmaSpace`**:
  `Papers.arxiv_2509_25579.gloFoV_quadratic_bounds`,
  `Papers.arxiv_2509_25579.gloFoV_isStrictCLF`,
  `Papers.arxiv_2509_25579.gloFo_isGASOn`,
  `Papers.arxiv_2509_25579.gloFo_isGASOn_closedLoop`,
  `Papers.arxiv_2509_25579.thm_clf_gloFo`.
- **Cartesian attractivity and benchmark evaluation**:
  `Papers.arxiv_2509_25579.cor_attractivity_gloFo`,
  `Papers.arxiv_2509_25579.gloFo_benchmark_witness`.

## Source correspondence

All references below refer to `root.tex` (`arXiv:2509.25579`),
Section 3.1 ("Global Forwarding (GloFo) Controller"):
- Equation `\eqref{eq:Si_function}`: `sineIntegral`.
- Equation `\eqref{eq:forwarding_trans1}`: `gloFoForwarding`.
- Equation `\eqref{eq:GloFo}`: `gloFoLaw`.
- Equation `\eqref{eq:V_CLF_GloFo_gamma_delta}`: `gloFoV`.
- Equation `\eqref{eq:V_dot_Glofo}`: `gloFoV_deriv_along_field`.
- Global forwarding CLF and GAS theorem:
  `gloFoV_isStrictCLF`, `gloFo_isGASOn`, `thm_clf_gloFo`.
- Cartesian attractivity corollary: `cor_attractivity_gloFo`.

## Formalization notes

None for the declarations in this module (the sine integral `\eqref{eq:Si_function}` is defined
directly on Mathlib's `Real.sinc` and `intervalIntegral` rather than importing
`PaperLib.Analysis.SpecialFunctions.SineIntegral`, whose transitive dependency
`PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic` does not currently compile upstream).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_25579

/-! ## 1. Global Forwarding Control Law, Strict CLF, and Lie Derivative Identity -/

section DefinitionsAndDerivatives

/-- Sine integral function `Si(a) = ∫ t in 0..a, sinc t` (`\eqref{eq:Si_function}`). -/
noncomputable def sineIntegral (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a, Real.sinc t

/-- Defining equality for `sineIntegral`. -/
theorem sineIntegral_def (a : ℝ) :
    sineIntegral a = ∫ t in (0 : ℝ)..a, Real.sinc t := rfl

/-- Unfolding lemma for `sineIntegral`. -/
@[grind =]
theorem sineIntegral_apply (a : ℝ) :
    sineIntegral a = ∫ t in (0 : ℝ)..a, Real.sinc t := rfl

/-- Evaluation of `sineIntegral` at `0`. -/
@[simp]
theorem sineIntegral_zero : sineIntegral 0 = 0 := by
  simp [sineIntegral_apply]

/-- Oddness of `sineIntegral`. -/
@[simp]
theorem sineIntegral_neg (a : ℝ) : sineIntegral (-a) = -sineIntegral a := by
  simp only [sineIntegral_apply]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) Real.sinc
  simp only [Real.sinc_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm, h]

/-- Derivative of `sineIntegral`: `HasDerivAt sineIntegral (Real.sinc a) a`. -/
theorem hasDerivAt_sineIntegral (a : ℝ) :
    HasDerivAt sineIntegral (Real.sinc a) a :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_sinc.intervalIntegrable 0 a)
    (Real.continuous_sinc.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 a))
    Real.continuous_sinc.continuousAt

/-- Global continuity of `sineIntegral`. -/
theorem continuous_sineIntegral : Continuous sineIntegral :=
  continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_sineIntegral a).continuousAt

/-- Global differentiability of `sineIntegral`. -/
theorem differentiable_sineIntegral : Differentiable ℝ sineIntegral :=
  fun a ↦ (hasDerivAt_sineIntegral a).differentiableAt

private lemma abs_sineIntegral_le_abs (u : ℝ) : |sineIntegral u| ≤ |u| := by
  suffices h : ∀ y : ℝ, 0 ≤ y → |sineIntegral y| ≤ y by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      exact h u hu
    · rw [abs_of_nonpos hu, ← abs_neg, ← sineIntegral_neg]
      exact h (-u) (neg_nonneg.mpr hu)
  intro y hy
  rw [sineIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..y, Real.sinc t‖
      ≤ ∫ t in (0 : ℝ)..y, ‖Real.sinc t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hy
    _ ≤ ∫ t in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hy
          (Real.continuous_sinc.norm.intervalIntegrable 0 y) intervalIntegrable_const
          fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one t
    _ = y := by simp

/-- Integrator forwarding coordinate `ζ(ρ, δ, γ) = δ + (k₁ / (2 k₂)) Si(2 γ)` for the GloFo
controller. -/
noncomputable def gloFoForwarding (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.1 + (k₁ / (2 * k₂)) * sineIntegral (2 * p.2.2)

/-- Defining equality for `gloFoForwarding`. -/
theorem gloFoForwarding_def (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    gloFoForwarding k₁ k₂ p = p.2.1 + (k₁ / (2 * k₂)) * sineIntegral (2 * p.2.2) := rfl

@[simp, grind =]
theorem gloFoForwarding_apply (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    gloFoForwarding k₁ k₂ p = p.2.1 + (k₁ / (2 * k₂)) * sineIntegral (2 * p.2.2) := rfl

/-- Evaluation of `gloFoForwarding` at the origin `(0, 0, 0)`. -/
theorem gloFoForwarding_zero (k₁ k₂ : ℝ) : gloFoForwarding k₁ k₂ (0, 0, 0) = 0 := by
  simp [gloFoForwarding_apply]

/-- Reduced steering feedback law
`ω̃(ρ, δ, γ) = k₂ γ + k₃ sinc(2 γ) (δ + (k₁ / (2 k₂)) Si(2 γ))` for the GloFo controller. -/
noncomputable def gloFoLaw (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  k₂ * p.2.2 + k₃ * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p

/-- Defining equality for `gloFoLaw`. -/
theorem gloFoLaw_def (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    gloFoLaw k₁ k₂ k₃ p = k₂ * p.2.2 + k₃ * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p :=
  rfl

@[simp, grind =]
theorem gloFoLaw_apply (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    gloFoLaw k₁ k₂ k₃ p = k₂ * p.2.2 + k₃ * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p :=
  rfl

/-- Evaluation of `gloFoLaw` at the origin `(0, 0, 0)`. -/
theorem gloFoLaw_zero (k₁ k₂ k₃ : ℝ) : gloFoLaw k₁ k₂ k₃ (0, 0, 0) = 0 := by
  simp [gloFoLaw_apply]

/-- Global forwarding control Lyapunov function
`V(ρ, δ, γ) = ρ² + (δ + (k₁ / (2 k₂)) Si(2 γ))² + (k₁ / k₃) γ²`. -/
noncomputable def gloFoV (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + gloFoForwarding k₁ k₂ p ^ 2 + (k₁ / k₃) * p.2.2 ^ 2

/-- Defining equality for `gloFoV`. -/
theorem gloFoV_def (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    gloFoV k₁ k₂ k₃ p = p.1 ^ 2 + gloFoForwarding k₁ k₂ p ^ 2 + (k₁ / k₃) * p.2.2 ^ 2 := rfl

@[simp, grind =]
theorem gloFoV_apply (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    gloFoV k₁ k₂ k₃ p = p.1 ^ 2 + gloFoForwarding k₁ k₂ p ^ 2 + (k₁ / k₃) * p.2.2 ^ 2 := rfl

/-- Evaluation of `gloFoV` at the origin `(0, 0, 0)`. -/
theorem gloFoV_zero (k₁ k₂ k₃ : ℝ) : gloFoV k₁ k₂ k₃ (0, 0, 0) = 0 := by
  simp [gloFoV_apply]

/-- Nonnegativity of `gloFoV` for positive gains `0 < k₁` and `0 < k₃`. -/
theorem gloFoV_nonneg {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₃ : 0 < k₃) (p : ℝ × ℝ × ℝ) :
    0 ≤ gloFoV k₁ k₂ k₃ p := by
  simp only [gloFoV_apply]
  positivity

/-- Global continuity of `gloFoForwarding k₁ k₂` on `ℝ × ℝ × ℝ`. -/
theorem continuous_gloFoForwarding (k₁ k₂ : ℝ) : Continuous (gloFoForwarding k₁ k₂) := by
  have hδ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hγ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  exact hδ.add (continuous_const.mul (continuous_sineIntegral.comp (continuous_const.mul hγ)))

/-- Global continuity of `gloFoLaw k₁ k₂ k₃` on `ℝ × ℝ × ℝ`. -/
theorem continuous_gloFoLaw (k₁ k₂ k₃ : ℝ) : Continuous (gloFoLaw k₁ k₂ k₃) := by
  have hγ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  exact (continuous_const.mul hγ).add
    ((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul hγ))).mul
      (continuous_gloFoForwarding k₁ k₂))

/-- Global continuity of `gloFoV k₁ k₂ k₃` on `ℝ × ℝ × ℝ`. -/
theorem continuous_gloFoV (k₁ k₂ k₃ : ℝ) : Continuous (gloFoV k₁ k₂ k₃) := by
  have hρ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hγ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  exact ((hρ.pow 2).add ((continuous_gloFoForwarding k₁ k₂).pow 2)).add
    (continuous_const.mul (hγ.pow 2))

private lemma sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- Total Fréchet derivative of `gloFoV k₁ k₂ k₃` at any point `p : ℝ × ℝ × ℝ`. -/
theorem hasFDerivAt_gloFoV (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (gloFoV k₁ k₂ k₃)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * gloFoForwarding k₁ k₂ p) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (2 * gloFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.sinc (2 * p.2.2) +
          2 * (k₁ / k₃) * p.2.2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
  let projRho : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let projDelta : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let projGamma : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 := (projRho.hasFDerivAt (x := p)).pow 2
  have htwoGamma := (projGamma.hasFDerivAt (x := p)).const_mul (2 : ℝ)
  have hsi := (hasDerivAt_sineIntegral (2 * p.2.2)).comp_hasFDerivAt p htwoGamma
  have hzeta := (projDelta.hasFDerivAt (x := p)).add (hsi.const_mul (k₁ / (2 * k₂)))
  have h2 := hzeta.pow 2
  have h3 := ((projGamma.hasFDerivAt (x := p)).pow 2).const_mul (k₁ / k₃)
  have hcomb := ((h1.add h2).add h3).congr_of_eventuallyEq (f₁ := gloFoV k₁ k₂ k₃)
    (Eventually.of_forall fun q ↦ by
      simp [gloFoV_apply, gloFoForwarding_apply, projRho, projDelta, projGamma])
  refine hcomb.congr_fderiv ?_
  refine DFunLike.ext _ _ fun v ↦ ?_
  simp only [add_apply, smul_apply, Pi.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_def, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, gloFoForwarding_apply, projRho, projDelta, projGamma]
  ring

/-- Exact directional derivative identity for `gloFoV k₁ k₂ k₃` along
`reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)` when `k₂ ≠ 0` and `k₃ ≠ 0`. -/
theorem gloFoV_deriv_along_field {k₁ k₂ k₃ : ℝ} (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (p : ℝ × ℝ × ℝ) :
    ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (2 * gloFoForwarding k₁ k₂ p) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (2 * gloFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.sinc (2 * p.2.2) +
        2 * (k₁ / k₃) * p.2.2) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃) p) =
      -(2 * k₁ * p.1 ^ 2 * Real.cos p.2.2 ^ 2 +
        (k₁ * k₂ / k₃) *
          (((k₃ / k₂) * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p) ^ 2 +
            p.2.2 ^ 2 +
            ((k₃ / k₂) * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p + p.2.2) ^ 2)) := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_snd', Function.comp_def, smul_eq_mul, reducedModularField_apply,
    gloFoLaw_apply, sin_eq_mul_sinc (2 * p.2.2)]
  field_simp
  ring

end DefinitionsAndDerivatives

/-! ## 2. Smoothness and Global ODE Existence and Uniqueness on `stateSpaceS` -/

section WellPosedness

private lemma contDiff_one_sinc : ContDiff ℝ 1 Real.sinc :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    (Real.sinc_eq_dslope ▸ Real.analyticAt_sin.dslope 0).contDiffAt

private lemma contDiff_one_sineIntegral : ContDiff ℝ 1 sineIntegral :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_sineIntegral, by
    simpa only [funext fun x ↦ (hasDerivAt_sineIntegral x).deriv] using Real.continuous_sinc⟩

private lemma locallyLipschitzOn_of_contDiff_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (s : Set E) : LocallyLipschitzOn s f := by
  have hloc : LocallyLipschitz f := fun x ↦ by
    have hstrict : HasStrictFDerivAt f (fderiv ℝ f x) x :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (Eventually.of_forall fun y ↦ (hf.differentiable_one y).hasFDerivAt)
        (hf.continuous_fderiv one_ne_zero).continuousAt
    exact hstrict.exists_lipschitzOnWith
  exact hloc.locallyLipschitzOn

/-- For any real parameters `k₁, k₂, k₃`, the reduced modular closed-loop vector field
`reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)` is locally Lipschitz on `stateSpaceS`. -/
theorem locallyLipschitzOn_reducedModularField_gloFo (k₁ k₂ k₃ : ℝ) :
    LocallyLipschitzOn stateSpaceS (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)) := by
  have hp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.1) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff
  have hp21 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff
  have hp22 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff
  have htwo : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2) := contDiff_const.mul hp22
  have hcomp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ -k₁ * p.1 * (Real.cos p.2.2) ^ 2) :=
    (contDiff_const.mul hp1).mul ((Real.contDiff_cos.comp hp22).pow 2)
  have hcomp2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (k₁ / 2) * Real.sin (2 * p.2.2)) :=
    contDiff_const.mul (Real.contDiff_sin.comp htwo)
  have hzeta : ContDiff ℝ 1 (gloFoForwarding k₁ k₂) :=
    hp21.add (contDiff_const.mul (contDiff_one_sineIntegral.comp htwo))
  have hcomp3 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ -gloFoLaw k₁ k₂ k₃ p) :=
    ((contDiff_const.mul hp22).add
      ((contDiff_const.mul (contDiff_one_sinc.comp htwo)).mul hzeta)).neg
  have hcd : ContDiff ℝ 1 (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)) :=
    hcomp1.prodMk (hcomp2.prodMk hcomp3)
  exact locallyLipschitzOn_of_contDiff_one hcd stateSpaceS

private lemma gloFoV_deriv_nonpos {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (p : ℝ × ℝ × ℝ) :
    ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (2 * gloFoForwarding k₁ k₂ p) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (2 * gloFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.sinc (2 * p.2.2) +
        2 * (k₁ / k₃) * p.2.2) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃) p) ≤ 0 := by
  rw [gloFoV_deriv_along_field hk₂.ne' hk₃.ne' p]
  have hpos : 0 ≤ 2 * k₁ * p.1 ^ 2 * Real.cos p.2.2 ^ 2 +
      (k₁ * k₂ / k₃) *
        (((k₃ / k₂) * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p) ^ 2 +
          p.2.2 ^ 2 +
          ((k₃ / k₂) * Real.sinc (2 * p.2.2) * gloFoForwarding k₁ k₂ p + p.2.2) ^ 2) := by
    positivity
  linarith

/-- **Global forward ODE existence and uniqueness for the reduced GloFo system**: for any positive
gains `k₁, k₂, k₃ > 0` and any initial state `p₀ ∈ stateSpaceS`, there exists a unique global
forward ODE solution `p` of `reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)` on `stateSpaceS`. -/
theorem existsUnique_globalForwardODESol_gloFo {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ stateSpaceS) :
    ∃ p : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)) stateSpaceS p₀ p ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)) stateSpaceS p₀ q →
          EqOn q p (Ici 0) := by
  let v := reducedModularField k₁ (gloFoLaw k₁ k₂ k₃)
  have hv : LocallyLipschitzOn stateSpaceS v :=
    locallyLipschitzOn_reducedModularField_gloFo k₁ k₂ k₃
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_stateSpaceS hv hp₀ with
    ⟨p, hp, huniq⟩ | ⟨T_max, hT_pos, p, _, hp_ico, _, hexit⟩
  · exact ⟨p, hp, huniq⟩
  · exfalso
    have hV_le : ∀ t ∈ Ico 0 T_max, gloFoV k₁ k₂ k₃ (p t) ≤ gloFoV k₁ k₂ k₃ p₀ := by
      intro t ht
      have hcont : ContinuousOn (gloFoV k₁ k₂ k₃ ∘ p) (Icc 0 t) :=
        (continuous_gloFoV k₁ k₂ k₃).continuousOn.comp
          (hp_ico.continuousOn.mono (Icc_subset_Ico_right ht.2)) (mapsTo_univ _ _)
      have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hcont
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo 0 t))
        intervalIntegrable_const
        (fun s hs ↦ (hasFDerivAt_gloFoV k₁ k₂ k₃ (p s)).comp_hasDerivAt s
          (hp_ico.hasDerivAt ⟨hs.1, hs.2.trans ht.2⟩))
        (fun s _ ↦ by simpa only [zero_mul] using gloFoV_deriv_nonpos hk₁ hk₂ hk₃ (p s))
      simpa only [Function.comp_def, hp_ico.apply_zero, intervalIntegral.integral_zero,
        Real.exp_zero, mul_one] using hle
    have hρ_lower : ∀ t ∈ Ico 0 T_max, p₀.1 * Real.exp (-k₁ * T_max) ≤ (p t).1 := by
      intro t ht
      have hcont : ContinuousOn (fun s ↦ (p s).1) (Icc 0 t) :=
        (continuous_fst : Continuous fun x : ℝ × ℝ × ℝ ↦ x.1).continuousOn.comp
          (hp_ico.continuousOn.mono (Icc_subset_Ico_right ht.2)) (mapsTo_univ _ _)
      have hle := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hcont
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ k₁) (Ioo 0 t))
        intervalIntegrable_const
        (fun s hs ↦ (hp_ico.hasDerivAt ⟨hs.1, hs.2.trans ht.2⟩).fst)
        (fun s hs ↦ by
          have hs_mem : p s ∈ stateSpaceS := hp_ico.mem_domain ⟨hs.1.le, hs.2.trans ht.2⟩
          have hρs : 0 < (p s).1 := hs_mem
          have hcos : 0 ≤ 1 - Real.cos (p s).2.2 ^ 2 := sub_nonneg.mpr (Real.cos_sq_le_one _)
          change 0 ≤ (-k₁ * (p s).1 * Real.cos (p s).2.2 ^ 2) + k₁ * (p s).1
          have heq : (-k₁ * (p s).1 * Real.cos (p s).2.2 ^ 2) + k₁ * (p s).1 =
              k₁ * (p s).1 * (1 - Real.cos (p s).2.2 ^ 2) := by ring
          rw [heq]
          positivity)
      have hint : ∫ _ in (0 : ℝ)..t, k₁ = k₁ * t := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hp_ico.apply_zero, hint] at hle
      have hexp : Real.exp (-k₁ * T_max) ≤ Real.exp (-(k₁ * t)) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      exact (mul_le_mul_of_nonneg_left hexp (hp₀ : 0 < p₀.1).le).trans hle
    let V₀ : ℝ := gloFoV k₁ k₂ k₃ p₀
    let ρmin : ℝ := p₀.1 * Real.exp (-k₁ * T_max)
    let Mγ : ℝ := Real.sqrt (V₀ / (k₁ / k₃))
    let Mδ : ℝ := Real.sqrt V₀ + (k₁ / (2 * k₂)) * (2 * Mγ)
    let Kset : Set (ℝ × ℝ × ℝ) :=
      Icc ρmin (Real.sqrt V₀) ×ˢ (Icc (-Mδ) Mδ ×ˢ Icc (-Mγ) Mγ)
    have hK_comp : IsCompact Kset :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hρmin_pos : 0 < ρmin := mul_pos hp₀ (Real.exp_pos _)
    have hK_sub : Kset ⊆ stateSpaceS := fun q hq ↦ hρmin_pos.trans_le hq.1.1
    have hp_mem_K : ∀ t ∈ Ico 0 T_max, p t ∈ Kset := by
      intro t ht
      have hVt : gloFoV k₁ k₂ k₃ (p t) ≤ V₀ := hV_le t ht
      have hq2_pos : 0 < k₁ / k₃ := div_pos hk₁ hk₃
      have hρ_sq : (p t).1 ^ 2 ≤ V₀ := by
        simp only [gloFoV_apply] at hVt
        linarith [sq_nonneg (gloFoForwarding k₁ k₂ (p t)),
          mul_nonneg hq2_pos.le (sq_nonneg (p t).2.2)]
      have hζ_sq : gloFoForwarding k₁ k₂ (p t) ^ 2 ≤ V₀ := by
        simp only [gloFoV_apply] at hVt
        linarith [sq_nonneg (p t).1, mul_nonneg hq2_pos.le (sq_nonneg (p t).2.2)]
      have hγ_sq : (p t).2.2 ^ 2 ≤ V₀ / (k₁ / k₃) := by
        simp only [gloFoV_apply] at hVt
        rw [le_div_iff₀ hq2_pos, mul_comm]
        linarith [sq_nonneg (p t).1, sq_nonneg (gloFoForwarding k₁ k₂ (p t))]
      have hρ_hi : (p t).1 ≤ Real.sqrt V₀ :=
        Real.le_sqrt_of_sq_le hρ_sq
      have hγ_abs : |(p t).2.2| ≤ Mγ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hγ_sq
      have hζ_abs : |gloFoForwarding k₁ k₂ (p t)| ≤ Real.sqrt V₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hζ_sq
      have hsi_bd : |(k₁ / (2 * k₂)) * sineIntegral (2 * (p t).2.2)| ≤
          (k₁ / (2 * k₂)) * (2 * Mγ) := by
        have hpos : 0 ≤ k₁ / (2 * k₂) := by positivity
        rw [abs_mul, abs_of_nonneg hpos]
        have hsi : |sineIntegral (2 * (p t).2.2)| ≤ 2 * Mγ := by
          refine (abs_sineIntegral_le_abs (2 * (p t).2.2)).trans ?_
          rw [abs_mul, abs_of_pos zero_lt_two]
          exact mul_le_mul_of_nonneg_left hγ_abs zero_le_two
        exact mul_le_mul_of_nonneg_left hsi hpos
      have hδ_abs : |(p t).2.1| ≤ Mδ := by
        have heq : (p t).2.1 =
            gloFoForwarding k₁ k₂ (p t) - (k₁ / (2 * k₂)) * sineIntegral (2 * (p t).2.2) := by
          simp [gloFoForwarding_apply]
        calc |(p t).2.1|
            = |gloFoForwarding k₁ k₂ (p t) -
                (k₁ / (2 * k₂)) * sineIntegral (2 * (p t).2.2)| := by rw [heq]
          _ ≤ |gloFoForwarding k₁ k₂ (p t)| +
                |(k₁ / (2 * k₂)) * sineIntegral (2 * (p t).2.2)| := abs_sub _ _
          _ ≤ Mδ := add_le_add hζ_abs hsi_bd
      exact ⟨⟨hρ_lower t ht, hρ_hi⟩, ⟨abs_le.mp hδ_abs, abs_le.mp hγ_abs⟩⟩
    obtain ⟨t₀, ht₀, hout⟩ := hexit Kset hK_comp hK_sub
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ (hp_mem_K t₀ ht₀)

/-- **Global forward ODE existence and uniqueness for the closed-loop polar GloFo system**:
for any `k₁, k₂, k₃ > 0` and any `p₀ ∈ stateSpaceS`, there exists a unique global forward ODE
solution `p` of `unicyclePolarClosedLoopField (forwardVelLaw k₁)` paired with
`steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)` on `stateSpaceS`. -/
theorem existsUnique_globalForwardODESol_closedLoop_gloFo {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ stateSpaceS) :
    ∃ p : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol
        (unicyclePolarClosedLoopField (forwardVelLaw k₁)
          (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)))
        stateSpaceS p₀ p ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol
          (unicyclePolarClosedLoopField (forwardVelLaw k₁)
            (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)))
          stateSpaceS p₀ q → EqOn q p (Ici 0) := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_globalForwardODESol_gloFo hk₁ hk₂ hk₃ hp₀
  refine ⟨p, (isGlobalForwardODESol_modular_iff Subset.rfl).mpr hp, fun q hq ↦ ?_⟩
  exact huniq q ((isGlobalForwardODESol_modular_iff Subset.rfl).mp hq)

end WellPosedness

/-! ## 3. Global Asymptotic Stability and Strict CLF (`thm:CLF_GloFo`) -/

section StrictCLFAndGAS

/-- Quadratic class-`𝒦∞` sandwich bounds for `gloFoV k₁ k₂ k₃` with respect to `metricS` on
`sigmaSpace`. -/
theorem gloFoV_quadratic_bounds {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p ∈ sigmaSpace, c₁ * metricS p ^ 2 ≤ gloFoV k₁ k₂ k₃ p ∧
        gloFoV k₁ k₂ k₃ p ≤ c₂ * metricS p ^ 2 := by
  let M : ℝ := k₁ / k₂
  let q2 : ℝ := k₁ / k₃
  let K : ℝ := max 2 ((2 * M ^ 2 + 1) / q2)
  let c₁ : ℝ := 1 / (3 * K)
  let c₂ : ℝ := max 2 (2 * M ^ 2 + q2)
  have hM_pos : 0 < M := div_pos hk₁ hk₂
  have hq2_pos : 0 < q2 := div_pos hk₁ hk₃
  have hK_ge_two : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_two hK_ge_two
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_ge_two : 2 ≤ c₂ := le_max_left _ _
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_two hc₂_ge_two
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun p hp ↦ ?_⟩
  rcases p with ⟨ρ, δ, γ⟩
  have hρ : 0 ≤ ρ := hp
  let ζ : ℝ := gloFoForwarding k₁ k₂ (ρ, δ, γ)
  have hsi_abs : |(k₁ / (2 * k₂)) * sineIntegral (2 * γ)| ≤ M * |γ| := by
    have hpos : 0 ≤ k₁ / (2 * k₂) := by positivity
    rw [abs_mul, abs_of_nonneg hpos]
    have h1 : |sineIntegral (2 * γ)| ≤ |2 * γ| := abs_sineIntegral_le_abs (2 * γ)
    have h2 : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos zero_lt_two]
    calc (k₁ / (2 * k₂)) * |sineIntegral (2 * γ)|
        ≤ (k₁ / (2 * k₂)) * (2 * |γ|) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hpos
      _ = M * |γ| := by dsimp [M]; field_simp
  have hζ_abs : |ζ| ≤ |δ| + M * |γ| := by
    dsimp [ζ, gloFoForwarding_apply]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hsi_abs)
  have hδ_abs : |δ| ≤ |ζ| + M * |γ| := by
    have heq : δ = ζ - (k₁ / (2 * k₂)) * sineIntegral (2 * γ) := by
      dsimp [ζ, gloFoForwarding_apply]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add le_rfl hsi_abs)
  have hζ_sq : ζ ^ 2 ≤ 2 * δ ^ 2 + 2 * M ^ 2 * γ ^ 2 := by
    have hsq : |ζ| ^ 2 ≤ (|δ| + M * |γ|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg ζ) hζ_abs 2
    nlinarith [sq_nonneg (|δ| - M * |γ|), sq_abs ζ, sq_abs δ, sq_abs γ]
  have hδ_sq : δ ^ 2 ≤ 2 * ζ ^ 2 + 2 * M ^ 2 * γ ^ 2 := by
    have hsq : |δ| ^ 2 ≤ (|ζ| + M * |γ|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
    nlinarith [sq_nonneg (|ζ| - M * |γ|), sq_abs δ, sq_abs ζ, sq_abs γ]
  have hKq2 : 2 * M ^ 2 + 1 ≤ K * q2 := (div_le_iff₀ hq2_pos).mp (le_max_right _ _)
  have hc₂_γ : 2 * M ^ 2 + q2 ≤ c₂ := le_max_right _ _
  have hV_eq : gloFoV k₁ k₂ k₃ (ρ, δ, γ) = ρ ^ 2 + ζ ^ 2 + q2 * γ ^ 2 := rfl
  have hm_eq : metricS (ρ, δ, γ) = ρ + |δ| + |γ| := rfl
  rw [hV_eq, hm_eq]
  refine ⟨?_, ?_⟩
  · have hsum_sq : (ρ + |δ| + |γ|) ^ 2 ≤ 3 * (ρ ^ 2 + δ ^ 2 + γ ^ 2) := by
      nlinarith [sq_nonneg (ρ - |δ|), sq_nonneg (|δ| - |γ|), sq_nonneg (|γ| - ρ),
        sq_abs δ, sq_abs γ]
    have hquad : ρ ^ 2 + δ ^ 2 + γ ^ 2 ≤ K * (ρ ^ 2 + ζ ^ 2 + q2 * γ ^ 2) := by
      have h1 : ρ ^ 2 ≤ K * ρ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg ρ) (by linarith)
      have h2 : 2 * ζ ^ 2 ≤ K * ζ ^ 2 :=
        mul_le_mul_of_nonneg_right hK_ge_two (sq_nonneg ζ)
      have h3 : (2 * M ^ 2 + 1) * γ ^ 2 ≤ (K * q2) * γ ^ 2 :=
        mul_le_mul_of_nonneg_right hKq2 (sq_nonneg γ)
      linarith
    have hmul : (ρ + |δ| + |γ|) ^ 2 ≤ (ρ ^ 2 + ζ ^ 2 + q2 * γ ^ 2) * (3 * K) := by
      linarith
    rw [show c₁ * (ρ + |δ| + |γ|) ^ 2 = (ρ + |δ| + |γ|) ^ 2 / (3 * K) by
      dsimp [c₁]; ring]
    exact (div_le_iff₀ (by positivity)).mpr hmul
  · have hsum_sq : ρ ^ 2 + δ ^ 2 + γ ^ 2 ≤ (ρ + |δ| + |γ|) ^ 2 := by
      nlinarith [abs_nonneg δ, abs_nonneg γ, sq_abs δ, sq_abs γ]
    have h1 : ρ ^ 2 ≤ c₂ * ρ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg ρ) (by linarith)
    have h2 : 2 * δ ^ 2 ≤ c₂ * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hc₂_ge_two (sq_nonneg δ)
    have h3 : (2 * M ^ 2 + q2) * γ ^ 2 ≤ c₂ * γ ^ 2 :=
      mul_le_mul_of_nonneg_right hc₂_γ (sq_nonneg γ)
    nlinarith

/-- **Strict CLF property for `gloFoV`**: for any `k₁, k₂, k₃ > 0`, `gloFoV k₁ k₂ k₃` is a strict
control Lyapunov function on `sigmaSpace` with respect to `metricS`. -/
theorem gloFoV_isStrictCLF {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsStrictCLF (gloFoV k₁ k₂ k₃) sigmaSpace metricS := by
  let Vρ : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ 2 * p.1
  let Vδ : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ 2 * gloFoForwarding k₁ k₂ p
  let Vγ : (ℝ × ℝ × ℝ) → ℝ := fun p ↦
    2 * gloFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.sinc (2 * p.2.2) + 2 * (k₁ / k₃) * p.2.2
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := gloFoV_quadratic_bounds hk₁ hk₂ hk₃
  refine IsStrictCLF.of_components (Vρ := Vρ) (Vδ := Vδ) (Vγ := Vγ) ?_ ?_ ?_
    (fun p _ ↦ hasFDerivAt_gloFoV k₁ k₂ k₃ p)
    ((ODE.isClassKInf_pow two_ne_zero).const_mul hc₁).isClassK
    ((ODE.isClassKInf_pow two_ne_zero).const_mul hc₂).isClassK
    hbounds (fun p _ hp_ne ↦ ?_)
  · exact ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)).mul
      (continuous_fst : Continuous fun q : ℝ × ℝ × ℝ ↦ q.1)).continuousOn
  · exact (continuous_const.mul (continuous_gloFoForwarding k₁ k₂)).continuousOn
  · have hγ : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
    exact ((((continuous_const.mul (continuous_gloFoForwarding k₁ k₂)).mul
      continuous_const).mul (Real.continuous_sinc.comp (continuous_const.mul hγ))).add
      (continuous_const.mul hγ)).continuousOn
  · rcases p with ⟨ρ, δ, γ⟩
    let u₁ : ℝ := k₁ * Real.cos γ
    let u₂ : ℝ := (k₁ / 2) * Real.sin (2 * γ) + gloFoLaw k₁ k₂ k₃ (ρ, δ, γ)
    refine ⟨u₁, u₂, ?_⟩
    let X : ℝ := (k₃ / k₂) * Real.sinc (2 * γ) * gloFoForwarding k₁ k₂ (ρ, δ, γ)
    let q : ℝ := k₁ * k₂ / k₃
    let S : ℝ := 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 + q * X ^ 2 + q * γ ^ 2 + q * (X + γ) ^ 2
    have hid : (-Vρ (ρ, δ, γ) * ρ * Real.cos γ +
        (Vδ (ρ, δ, γ) + Vγ (ρ, δ, γ)) * Real.sin γ) * u₁ - Vγ (ρ, δ, γ) * u₂ = -S := by
      have hderiv := gloFoV_deriv_along_field (k₁ := k₁) hk₂.ne' hk₃.ne' (ρ, δ, γ)
      have h1 : (-Vρ (ρ, δ, γ) * ρ * Real.cos γ +
          (Vδ (ρ, δ, γ) + Vγ (ρ, δ, γ)) * Real.sin γ) * u₁ - Vγ (ρ, δ, γ) * u₂ =
          ((2 * ρ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (2 * gloFoForwarding k₁ k₂ (ρ, δ, γ)) •
              (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            (2 * gloFoForwarding k₁ k₂ (ρ, δ, γ) * (k₁ / k₂) * Real.sinc (2 * γ) +
              2 * (k₁ / k₃) * γ) •
              (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃) (ρ, δ, γ)) := by
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_def,
          smul_eq_mul, reducedModularField_apply, Vρ, Vδ, Vγ, u₁, u₂, Real.sin_two_mul]
        ring
      refine h1.trans (hderiv.trans ?_)
      dsimp [S, q, X]
      ring
    rw [hid]
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have h1_nn : 0 ≤ 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 := by positivity
    have h2_nn : 0 ≤ q * X ^ 2 := by positivity
    have h3_nn : 0 ≤ q * γ ^ 2 := by positivity
    have h4_nn : 0 ≤ q * (X + γ) ^ 2 := by positivity
    have hS_nonneg : 0 ≤ S := by dsimp [S]; linarith
    refine lt_of_le_of_ne (neg_nonpos.mpr hS_nonneg) fun heq ↦ hp_ne ?_
    have hS0 : 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 + q * X ^ 2 + q * γ ^ 2 + q * (X + γ) ^ 2 = 0 := by
      change S = 0
      linarith
    have hγ0 : γ = 0 := by
      have hterm3 : q * γ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm3).resolve_left hq_pos.ne')
    have hρ0 : ρ = 0 := by
      have hterm1 : 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 = 0 := by linarith
      rw [hγ0, Real.cos_zero, one_pow, mul_one] at hterm1
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm1).resolve_left (by positivity))
    have hX0 : X = 0 := by
      have hterm2 : q * X ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm2).resolve_left hq_pos.ne')
    have hδ0 : δ = 0 := by
      dsimp [X] at hX0
      rw [hγ0, mul_zero, Real.sinc_zero, mul_one] at hX0
      have hζ0 : δ + (k₁ / (2 * k₂)) * sineIntegral 0 = 0 :=
        (mul_eq_zero.mp hX0).resolve_left (div_ne_zero hk₃.ne' hk₂.ne')
      simpa using hζ0
    exact Prod.ext hρ0 (Prod.ext hδ0 hγ0)

private lemma gloFoV_min_dissipation {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ p : ℝ × ℝ × ℝ,
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * gloFoForwarding k₁ k₂ p) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (2 * gloFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.sinc (2 * p.2.2) +
          2 * (k₁ / k₃) * p.2.2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (reducedModularField k₁ (gloFoLaw k₁ k₂ k₃) p) ≤
        -min (a * gloFoV k₁ k₂ k₃ p) b := by
  let a : ℝ := min k₁ (min (4 * k₁ * k₃ / (Real.pi ^ 2 * k₂)) k₂)
  let b : ℝ := (k₁ * k₂ / k₃) * (Real.pi / 4) ^ 2
  have ha : 0 < a := lt_min hk₁ (lt_min (by positivity) hk₂)
  have hb : 0 < b := by positivity
  refine ⟨a, b, ha, hb, fun p ↦ ?_⟩
  rcases p with ⟨ρ, δ, γ⟩
  rw [gloFoV_deriv_along_field hk₂.ne' hk₃.ne' (ρ, δ, γ)]
  let ζ : ℝ := gloFoForwarding k₁ k₂ (ρ, δ, γ)
  let X : ℝ := (k₃ / k₂) * Real.sinc (2 * γ) * ζ
  have hlower_quad :
      (k₁ * k₃ / k₂) * Real.sinc (2 * γ) ^ 2 * ζ ^ 2 + (k₁ * k₂ / k₃) * γ ^ 2 ≤
        (k₁ * k₂ / k₃) * (X ^ 2 + γ ^ 2 + (X + γ) ^ 2) := by
    have hX_eq : (k₁ * k₂ / k₃) * X ^ 2 = (k₁ * k₃ / k₂) * Real.sinc (2 * γ) ^ 2 * ζ ^ 2 := by
      dsimp [X]
      field_simp
    have hnonneg : 0 ≤ (k₁ * k₂ / k₃) * (X + γ) ^ 2 := by positivity
    nlinarith
  rcases le_total |γ| (Real.pi / 4) with hsmall | hlarge
  · have h2γ_abs : |2 * γ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith
    have hcos_sq : 1 / 2 ≤ Real.cos γ ^ 2 := by
      have hmem : 2 * γ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp h2γ_abs
      have hcos_nonneg : 0 ≤ Real.cos (2 * γ) := Real.cos_nonneg_of_mem_Icc hmem
      have hdouble : Real.cos (2 * γ) = 2 * Real.cos γ ^ 2 - 1 := Real.cos_two_mul γ
      linarith
    have hsinc_ge : 2 / Real.pi ≤ Real.sinc (2 * γ) := by
      have hpi2 : |Real.pi / 2| ≤ Real.pi := by
        rw [abs_of_pos (half_pos Real.pi_pos)]
        linarith [Real.pi_pos]
      have h1 : Real.sinc (Real.pi / 2) ≤ Real.sinc (2 * γ) :=
        Real.sinc_le_sinc_of_abs_le (by rwa [abs_of_pos (half_pos Real.pi_pos)]) hpi2
      rwa [Real.sinc_pi_div_two] at h1
    have hsinc_sq : 4 / Real.pi ^ 2 ≤ Real.sinc (2 * γ) ^ 2 := by
      have hsq : (2 / Real.pi) ^ 2 ≤ Real.sinc (2 * γ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsinc_ge 2
      linarith [show (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2 by ring]
    have hterm1 : a * ρ ^ 2 ≤ 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 := by
      have h1 : a * ρ ^ 2 ≤ k₁ * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ρ)
      have h2 : k₁ * ρ ^ 2 ≤ 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hcos_sq (mul_nonneg hk₁.le (sq_nonneg ρ))
        linarith
      exact h1.trans h2
    have hterm2 : a * ζ ^ 2 ≤ (k₁ * k₃ / k₂) * Real.sinc (2 * γ) ^ 2 * ζ ^ 2 := by
      have ha_le : a ≤ 4 * k₁ * k₃ / (Real.pi ^ 2 * k₂) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h1 : a * ζ ^ 2 ≤ (4 * k₁ * k₃ / (Real.pi ^ 2 * k₂)) * ζ ^ 2 :=
        mul_le_mul_of_nonneg_right ha_le (sq_nonneg ζ)
      have h2 : (4 * k₁ * k₃ / (Real.pi ^ 2 * k₂)) * ζ ^ 2 ≤
          (k₁ * k₃ / k₂) * Real.sinc (2 * γ) ^ 2 * ζ ^ 2 := by
        calc (4 * k₁ * k₃ / (Real.pi ^ 2 * k₂)) * ζ ^ 2
            = (k₁ * k₃ / k₂) * ((4 / Real.pi ^ 2) * ζ ^ 2) := by ring
          _ ≤ (k₁ * k₃ / k₂) * (Real.sinc (2 * γ) ^ 2 * ζ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsinc_sq (sq_nonneg ζ)) (by positivity)
          _ = (k₁ * k₃ / k₂) * Real.sinc (2 * γ) ^ 2 * ζ ^ 2 := by ring
      exact h1.trans h2
    have hterm3 : a * ((k₁ / k₃) * γ ^ 2) ≤ (k₁ * k₂ / k₃) * γ ^ 2 := by
      have ha_le : a ≤ k₂ := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : a * ((k₁ / k₃) * γ ^ 2) ≤ k₂ * ((k₁ / k₃) * γ ^ 2) :=
        mul_le_mul_of_nonneg_right ha_le (by positivity)
      exact h1.trans_eq (by ring)
    have haV : a * gloFoV k₁ k₂ k₃ (ρ, δ, γ) ≤
        2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 +
          (k₁ * k₂ / k₃) * (X ^ 2 + γ ^ 2 + (X + γ) ^ 2) := by
      simp only [gloFoV_apply]
      change a * (ρ ^ 2 + ζ ^ 2 + (k₁ / k₃) * γ ^ 2) ≤ _
      linarith
    have hmin : min (a * gloFoV k₁ k₂ k₃ (ρ, δ, γ)) b ≤ a * gloFoV k₁ k₂ k₃ (ρ, δ, γ) :=
      min_le_left _ _
    linarith
  · have hγ_sq : (Real.pi / 4) ^ 2 ≤ γ ^ 2 := by
      rw [← sq_abs γ]
      exact pow_le_pow_left₀ (by positivity) hlarge 2
    have hterm1 : 0 ≤ 2 * k₁ * ρ ^ 2 * Real.cos γ ^ 2 := by positivity
    have hterm2 : 0 ≤ (k₁ * k₃ / k₂) * Real.sinc (2 * γ) ^ 2 * ζ ^ 2 := by positivity
    have hb_le : b ≤ (k₁ * k₂ / k₃) * γ ^ 2 :=
      mul_le_mul_of_nonneg_left hγ_sq (by positivity)
    have hmin : min (a * gloFoV k₁ k₂ k₃ (ρ, δ, γ)) b ≤ b := min_le_right _ _
    linarith

/-- **Global asymptotic stability on `stateSpaceS` for the reduced GloFo system**: for any
`k₁, k₂, k₃ > 0`, the origin is globally asymptotically stable on `stateSpaceS` with respect to
`metricS` under `gloFoLaw k₁ k₂ k₃`. -/
theorem gloFo_isGASOn {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsGASOn k₁ (gloFoLaw k₁ k₂ k₃) stateSpaceS metricS := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := gloFoV_quadratic_bounds hk₁ hk₂ hk₃
  obtain ⟨a, b, ha, hb, hdiss⟩ := gloFoV_min_dissipation hk₁ hk₂ hk₃
  obtain ⟨β, hβ, hbound⟩ := ODE.classKL_bound_of_min_dissipation_hasFDerivAt
    (v := reducedModularField k₁ (gloFoLaw k₁ k₂ k₃))
    (Ω := stateSpaceS) (V := gloFoV k₁ k₂ k₃) (N := metricS)
    (α₁ := fun r ↦ c₁ * r ^ 2) (α₂ := fun r ↦ c₂ * r ^ 2)
    ha hb (fun _ hz ↦ metricS_nonneg (stateSpaceS_subset_sigmaSpace hz))
    ((ODE.isClassKInf_pow two_ne_zero).const_mul hc₁)
    ((ODE.isClassKInf_pow two_ne_zero).const_mul hc₂).isClassK
    (fun z hz ↦ hbounds z (stateSpaceS_subset_sigmaSpace hz))
    (fun z _ ↦ hasFDerivAt_gloFoV k₁ k₂ k₃ z)
    (fun z _ ↦ hdiss z)
  exact ⟨(continuous_gloFoLaw k₁ k₂ k₃).continuousOn, β, hβ, hbound⟩

/-- **Global asymptotic stability on `stateSpaceS` for the closed-loop polar GloFo system**:
equivalence of `gloFo_isGASOn` for `unicyclePolarClosedLoopField`. -/
theorem gloFo_isGASOn_closedLoop {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ContinuousOn (gloFoLaw k₁ k₂ k₃) stateSpaceS ∧
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ p₀ ∈ stateSpaceS, ∀ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol
            (unicyclePolarClosedLoopField (forwardVelLaw k₁)
              (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)))
            stateSpaceS p₀ p →
            ∀ t : ℝ, 0 ≤ t → metricS (p t) ≤ β (metricS p₀) t :=
  (isGASOn_iff_closedLoop Subset.rfl).mp (gloFo_isGASOn hk₁ hk₂ hk₃)

/-- **Global Forwarding CLF and GAS theorem**: for any `k₁, k₂, k₃ > 0`, the origin is globally
asymptotically stable on `stateSpaceS` with respect to `metricS` under the GloFo feedback law, and
`gloFoV k₁ k₂ k₃` is a strict control Lyapunov function on `sigmaSpace` with respect to
`metricS`. -/
theorem thm_clf_gloFo {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsGASOn k₁ (gloFoLaw k₁ k₂ k₃) stateSpaceS metricS ∧
      IsStrictCLF (gloFoV k₁ k₂ k₃) sigmaSpace metricS :=
  ⟨gloFo_isGASOn hk₁ hk₂ hk₃, gloFoV_isStrictCLF hk₁ hk₂ hk₃⟩

end StrictCLFAndGAS

/-! ## 4. Cartesian Attractivity and Benchmark Witness -/

section CartesianAttractivity

/-- **Cartesian attractivity for the GloFo controller**: for any `k₁, k₂, k₃ > 0`, there exists a
class-`𝒦ℒ` function `βCart` such that for every initial Cartesian state `(x₀, y₀, θ₀) ∈ ℝ³` with
`0 < x₀ ^ 2 + y₀ ^ 2`, there exists a unique global forward polar trajectory `p` in `stateSpaceS`
starting at `cartesianToPolar (x₀, y₀, θ₀)` whose Cartesian projection `polarToCartesian ∘ p` starts
at `(x₀, y₀, θ₀)`, solves the closed-loop Cartesian unicycle ODE (`HasDerivWithinAt` on `[0, ∞)` and
`HasDerivAt` on `(0, ∞)`), remains away from the planar origin, and satisfies
`|x(t)| + |y(t)| + |θ(t)| ≤ βCart (|x₀| + |y₀| + |θ₀| + |atan2 y₀ x₀ + π|) t` for all `t ≥ 0`. -/
theorem cor_attractivity_gloFo {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ∃ βCart : ℝ → ℝ → ℝ, ODE.IsClassKL βCart ∧
      ∀ x₀ y₀ θ₀ : ℝ, 0 < x₀ ^ 2 + y₀ ^ 2 →
        ∃ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol
            (unicyclePolarClosedLoopField (forwardVelLaw k₁)
              (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)))
            stateSpaceS (cartesianToPolar (x₀, y₀, θ₀)) p ∧
          (∀ q : ℝ → ℝ × ℝ × ℝ,
            ODE.IsGlobalForwardODESol
              (unicyclePolarClosedLoopField (forwardVelLaw k₁)
                (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)))
              stateSpaceS (cartesianToPolar (x₀, y₀, θ₀)) q → EqOn q p (Ici 0)) ∧
          (polarToCartesian ∘ p) 0 = (x₀, y₀, θ₀) ∧
          (∀ t : ℝ, 0 ≤ t →
            HasDerivWithinAt (polarToCartesian ∘ p)
              (unicycleCartesianField (forwardVelLaw k₁ (p t))
                (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃) (p t)) (polarToCartesian (p t)))
              (Ici 0) t) ∧
          (∀ t : ℝ, 0 < t →
            HasDerivAt (polarToCartesian ∘ p)
              (unicycleCartesianField (forwardVelLaw k₁ (p t))
                (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃) (p t)) (polarToCartesian (p t))) t) ∧
          (∀ t : ℝ, 0 ≤ t →
            0 < (polarToCartesian (p t)).1 ^ 2 + (polarToCartesian (p t)).2.1 ^ 2 ∧
            |(polarToCartesian (p t)).1| + |(polarToCartesian (p t)).2.1| +
              |(polarToCartesian (p t)).2.2| ≤
                βCart (|x₀| + |y₀| + |θ₀| + |atan2 y₀ x₀ + Real.pi|) t) := by
  obtain ⟨βCart, hβCart, hattr⟩ := cartesian_attractivity_of_isGASOn (gloFo_isGASOn hk₁ hk₂ hk₃)
  refine ⟨βCart, hβCart, fun x₀ y₀ θ₀ hxy ↦ ?_⟩
  have hp₀ : cartesianToPolar (x₀, y₀, θ₀) ∈ stateSpaceS := cartesianToPolar_fst_pos hxy
  obtain ⟨p, hp_mod, hp_uniq⟩ := existsUnique_globalForwardODESol_gloFo hk₁ hk₂ hk₃ hp₀
  have hp_cl : ODE.IsGlobalForwardODESol
      (unicyclePolarClosedLoopField (forwardVelLaw k₁)
        (steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃)))
      stateSpaceS (cartesianToPolar (x₀, y₀, θ₀)) p :=
    (isGlobalForwardODESol_modular_iff Subset.rfl).mpr hp_mod
  refine ⟨p, hp_cl, fun q hq ↦ hp_uniq q ((isGlobalForwardODESol_modular_iff Subset.rfl).mp hq),
    ?_, ?_, ?_, hattr x₀ y₀ θ₀ hxy p hp_mod⟩
  · simp only [Function.comp_def, hp_mod.apply_zero, polarToCartesian_cartesianToPolar]
  · intro t ht
    have hpt : p t ∈ stateSpaceS := hp_mod.mem_domain ht
    have hderiv := hp_mod.hasDerivWithinAt ht
    rw [← unicyclePolarClosedLoopField_modular_eq k₁ (gloFoLaw k₁ k₂ k₃) hpt.ne',
      unicyclePolarClosedLoopField_apply] at hderiv
    exact hasDerivWithinAt_polarToCartesian
      (v := fun s ↦ forwardVelLaw k₁ (p s))
      (ω := fun s ↦ steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃) (p s)) hderiv hpt.ne'
  · intro t ht
    have hpt : p t ∈ stateSpaceS := hp_mod.mem_domain ht.le
    have hderiv := hp_mod.hasDerivAt ht
    rw [← unicyclePolarClosedLoopField_modular_eq k₁ (gloFoLaw k₁ k₂ k₃) hpt.ne',
      unicyclePolarClosedLoopField_apply] at hderiv
    exact hasDerivAt_polarToCartesian
      (v := fun s ↦ forwardVelLaw k₁ (p s))
      (ω := fun s ↦ steeringCancelLaw k₁ (gloFoLaw k₁ k₂ k₃) (p s)) hderiv hpt.ne'

/-- Active benchmark witness for the GloFo controller at gains `(k₁, k₂, k₃) = (1, 1, 1)` and
Cartesian initial condition `(x₀, y₀, θ₀) = (2, 0, π)` (corresponding to polar state `(2, π, 0)`):
verifies the closed-form forwarding coordinate `ζ = π`, reduced steering law `ω̃ = π`, Lyapunov
value `V = 4 + π²`, strict Lie derivative decrease `DV = -(8 + 2 π²) < 0`, and global closed-loop
trajectory existence. -/
theorem gloFo_benchmark_witness :
    let p₀ := cartesianToPolar (2, 0, Real.pi)
    p₀ ∈ stateSpaceS ∧
      gloFoForwarding 1 1 p₀ = Real.pi ∧
      gloFoLaw 1 1 1 p₀ = Real.pi ∧
      gloFoV 1 1 1 p₀ = 4 + Real.pi ^ 2 ∧
      ((2 * p₀.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * gloFoForwarding 1 1 p₀) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (2 * gloFoForwarding 1 1 p₀ * (1 / 1) * Real.sinc (2 * p₀.2.2) +
          2 * (1 / 1) * p₀.2.2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (reducedModularField 1 (gloFoLaw 1 1 1) p₀) < 0 ∧
      ∃ p : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (reducedModularField 1 (gloFoLaw 1 1 1)) stateSpaceS p₀ p := by
  obtain ⟨hp₀_eq, hp₀_half⟩ := cartesianToPolar_two_zero_pi_mem_stateSpaceSHalf
  have hp₀_mem : cartesianToPolar (2, 0, Real.pi) ∈ stateSpaceS :=
    stateSpaceS1_subset_stateSpaceS (stateSpaceSHalf_subset_stateSpaceS1 hp₀_half)
  refine ⟨hp₀_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp₀_eq]
    simp [gloFoForwarding_apply]
  · rw [hp₀_eq]
    simp [gloFoLaw_apply, gloFoForwarding_apply]
  · simp only [hp₀_eq, gloFoV_apply, gloFoForwarding_apply, mul_zero, sineIntegral_zero,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  · rw [gloFoV_deriv_along_field one_ne_zero one_ne_zero, hp₀_eq]
    simp only [gloFoForwarding_apply, mul_zero, sineIntegral_zero, add_zero, Real.sinc_zero,
      Real.cos_zero, one_pow, mul_one, div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    linarith [sq_pos_of_pos Real.pi_pos]
  · obtain ⟨p, hp, _⟩ := existsUnique_globalForwardODESol_gloFo
      zero_lt_one zero_lt_one zero_lt_one hp₀_mem
    exact ⟨p, hp⟩

end CartesianAttractivity

end Papers.arxiv_2509_25579
