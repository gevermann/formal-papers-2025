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

public import Papers.arxiv_2509_25579.Kinematics
public import Papers.arxiv_2509_25579.Stability
public import PaperLib.Analysis.ODE.ClassKLComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Section 3.2: Bounded-in-LoS-Angle Forwarding (BoFo) Controller

This module formalizes Section 3.2 ("Bounded-in-LoS-Angle by Forwarding (BoFo) Controller") of
Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, and Alessandro Astolfi,
*Integrator Forwading Design for Unicycles with Constant and Actuated Velocity in Polar
Coordinates*, `arXiv:2509.25579`, in Lean with standard axioms.

## Main declarations

- **Weierstrass forwarding integral identity**:
  `Papers.arxiv_2509_25579.boFoIntegrand`,
  `Papers.arxiv_2509_25579.boFoForwarding`,
  `Papers.arxiv_2509_25579.integral_boFoIntegrand`,
  `Papers.arxiv_2509_25579.integral_raw_weierstrass`,
  `Papers.arxiv_2509_25579.boFoForwarding_eq_integral`.
- **BoFo steering law and strict control Lyapunov function**:
  `Papers.arxiv_2509_25579.boFoLaw`,
  `Papers.arxiv_2509_25579.boFoV`,
  `Papers.arxiv_2509_25579.continuousOn_boFoLaw`,
  `Papers.arxiv_2509_25579.hasFDerivAt_boFoV`,
  `Papers.arxiv_2509_25579.boFoV_bounds`.
- **Smoothness and global forward ODE well-posedness on `stateSpaceS1`**:
  `Papers.arxiv_2509_25579.locallyLipschitzOn_reducedModularField_boFo`,
  `Papers.arxiv_2509_25579.existsUnique_globalForwardODESol_boFo`,
  `Papers.arxiv_2509_25579.boFo_los_angle_bound`.
- **Global asymptotic stability on `stateSpaceS1` and strict CLF theorem**:
  `Papers.arxiv_2509_25579.boFoV_isStrictCLF`,
  `Papers.arxiv_2509_25579.boFo_isGASOn`,
  `Papers.arxiv_2509_25579.boFo_isGASOn_closedLoop`,
  `Papers.arxiv_2509_25579.thm_clf_boFo`,
  `Papers.arxiv_2509_25579.boFo_cartesian_attractivity`.
- **Benchmark evaluations and active trajectory witness**:
  `Papers.arxiv_2509_25579.integral_boFoIntegrand_pi_div_two`,
  `Papers.arxiv_2509_25579.exists_globalForwardODESol_boFo_witness`.

## Source correspondence

All references below refer to `root.tex` (`arXiv:2509.25579`):
- Equation `\eqref{eq:forwarding_trans2}`: `boFoIntegrand`, `boFoForwarding`,
  `integral_boFoIntegrand`, `integral_raw_weierstrass`, `boFoForwarding_eq_integral`.
- Equation `\eqref{eq:BoFo}`: `boFoLaw`, `continuousOn_boFoLaw`.
- Equation `\eqref{eq:CLF_BoFo_gamma_delta}`: `boFoV`, `hasFDerivAt_boFoV`, `boFoV_bounds`.
- Closed-loop forwarding system `\eqref{eq:BoFo_temp}` and Lyapunov dissipation
  `\eqref{eq:V_dot_forward2}`: `locallyLipschitzOn_reducedModularField_boFo`,
  `existsUnique_globalForwardODESol_boFo`, `boFo_los_angle_bound`.
- Theorem 2: `boFoV_isStrictCLF`, `boFo_isGASOn`,
  `boFo_isGASOn_closedLoop`, `thm_clf_boFo`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2509_25579

/-! ## 1. Weierstrass Forwarding Integral Identity -/

section WeierstrassIntegral

/-- Continuous integrand `sin (4 * arctan σ) / (2 * σ)` extended by `2` at `σ = 0` in the
Weierstrass forwarding coordinate transformation. -/
noncomputable def boFoIntegrand (σ : ℝ) : ℝ :=
  if σ = 0 then 2 else Real.sin (4 * Real.arctan σ) / (2 * σ)

/-- Defining equality for `boFoIntegrand`. -/
theorem boFoIntegrand_def (σ : ℝ) :
    boFoIntegrand σ = if σ = 0 then 2 else Real.sin (4 * Real.arctan σ) / (2 * σ) := rfl

@[simp, grind =]
theorem boFoIntegrand_apply (σ : ℝ) :
    boFoIntegrand σ = if σ = 0 then 2 else Real.sin (4 * Real.arctan σ) / (2 * σ) := rfl

/-- Value of `boFoIntegrand` at `0`. -/
theorem boFoIntegrand_zero : boFoIntegrand 0 = 2 := by
  simp [boFoIntegrand_apply]

/-- Value of `boFoIntegrand` away from `0`. -/
theorem boFoIntegrand_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) :
    boFoIntegrand σ = Real.sin (4 * Real.arctan σ) / (2 * σ) :=
  ite_eq_right hσ

/-- Bounded-in-LoS-angle forwarding coordinate `ζ(ρ, δ, γ) = δ + (k₁ / k₂) sin γ`. -/
noncomputable def boFoForwarding (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.1 + (k₁ / k₂) * Real.sin p.2.2

/-- Defining equality for `boFoForwarding`. -/
theorem boFoForwarding_def (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    boFoForwarding k₁ k₂ p = p.2.1 + (k₁ / k₂) * Real.sin p.2.2 := rfl

@[simp, grind =]
theorem boFoForwarding_apply (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    boFoForwarding k₁ k₂ p = p.2.1 + (k₁ / k₂) * Real.sin p.2.2 := rfl

private lemma boFoIntegrand_eq_rational (σ : ℝ) :
    boFoIntegrand σ = 2 * (1 - σ ^ 2) / (1 + σ ^ 2) ^ 2 := by
  by_cases hσ : σ = 0
  · subst hσ
    norm_num
  · rw [boFoIntegrand_of_ne_zero hσ]
    set α : ℝ := Real.arctan σ
    have hcos_pos : 0 < Real.cos α := Real.cos_arctan_pos σ
    have hcos_ne : Real.cos α ≠ 0 := hcos_pos.ne'
    have htan : Real.tan α = σ := Real.tan_arctan σ
    have hsin : Real.sin α = σ * Real.cos α := by
      rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
    have hcos_sq : Real.cos α ^ 2 = 1 / (1 + σ ^ 2) := by
      have h1 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      rw [hsin] at h1
      have hpos : (0 : ℝ) < 1 + σ ^ 2 := by positivity
      rw [eq_div_iff hpos.ne']
      linarith
    have hsin4 : Real.sin (4 * α) =
        4 * Real.sin α * Real.cos α * (Real.cos α ^ 2 - Real.sin α ^ 2) := by
      rw [show 4 * α = 2 * (2 * α) by ring, Real.sin_two_mul, Real.sin_two_mul,
        Real.cos_two_mul']
      ring
    rw [hsin4, hsin]
    calc 4 * (σ * Real.cos α) * Real.cos α * (Real.cos α ^ 2 - (σ * Real.cos α) ^ 2) /
          (2 * σ)
        = 2 * (1 - σ ^ 2) * (Real.cos α ^ 2) ^ 2 := by
            field_simp [hσ]
            ring
      _ = 2 * (1 - σ ^ 2) * (1 / (1 + σ ^ 2)) ^ 2 := by rw [hcos_sq]
      _ = 2 * (1 - σ ^ 2) / (1 + σ ^ 2) ^ 2 := by
            rw [div_pow, one_pow, mul_one_div]

private lemma hasDerivAt_weierstrassPrimitive (σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2)) (boFoIntegrand σ) σ := by
  have hden_ne : 1 + σ ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 σ := by
    simpa using (hasDerivAt_id' σ).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * σ) σ := by
    simpa using ((hasDerivAt_id' σ).pow 2).const_add (1 : ℝ)
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [boFoIntegrand_eq_rational]
  field_simp [hden_ne]
  ring

private lemma continuous_boFoIntegrand : Continuous boFoIntegrand := by
  have hcont : Continuous (fun σ : ℝ ↦ 2 * (1 - σ ^ 2) / (1 + σ ^ 2) ^ 2) := by
    refine Continuous.div ?_ ?_ fun σ ↦ by positivity
    · exact continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
    · exact (continuous_const.add (continuous_id.pow 2)).pow 2
  exact hcont.congr fun σ ↦ (boFoIntegrand_eq_rational σ).symm

private lemma weierstrass_tan_half_identity {γ : ℝ} (hγ : |γ| < Real.pi) :
    2 * Real.tan (γ / 2) / (1 + Real.tan (γ / 2) ^ 2) = Real.sin γ := by
  rcases abs_lt.mp hγ with ⟨hlo, hhi⟩
  have hcos_pos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_ne : Real.cos (γ / 2) ≠ 0 := hcos_pos.ne'
  rw [Real.tan_eq_sin_div_cos]
  have hsc : Real.sin (γ / 2) ^ 2 + Real.cos (γ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (γ / 2)
  have hsin : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    conv_lhs => rw [show γ = 2 * (γ / 2) by ring, Real.sin_two_mul]
  rw [hsin]
  field_simp [hcos_ne]
  rw [add_comm, hsc, mul_one]

/-- **Weierstrass forwarding integral identity** (continuous integrand): for `|γ| < π`,
`∫ σ in 0..tan(γ / 2), boFoIntegrand σ = sin γ`. -/
theorem integral_boFoIntegrand {γ : ℝ} (hγ : |γ| < Real.pi) :
    ∫ σ in (0 : ℝ)..Real.tan (γ / 2), boFoIntegrand σ = Real.sin γ := by
  have hint : IntervalIntegrable boFoIntegrand volume (0 : ℝ) (Real.tan (γ / 2)) :=
    continuous_boFoIntegrand.intervalIntegrable 0 (Real.tan (γ / 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ ↦ hasDerivAt_weierstrassPrimitive σ) hint
  rw [hftc, weierstrass_tan_half_identity hγ]
  norm_num

/-- **Raw Weierstrass forwarding integral identity**: for `|γ| < π`,
`∫ σ in 0..tan(γ / 2), sin (4 * arctan σ) / (2 * σ) = sin γ`. -/
theorem integral_raw_weierstrass {γ : ℝ} (hγ : |γ| < Real.pi) :
    ∫ σ in (0 : ℝ)..Real.tan (γ / 2), Real.sin (4 * Real.arctan σ) / (2 * σ) = Real.sin γ := by
  have hae : ∀ᵐ σ : ℝ ∂volume, σ ≠ 0 := ae_iff.mpr (by simp)
  have hcongr :
      ∫ σ in (0 : ℝ)..Real.tan (γ / 2), Real.sin (4 * Real.arctan σ) / (2 * σ) =
        ∫ σ in (0 : ℝ)..Real.tan (γ / 2), boFoIntegrand σ :=
    intervalIntegral.integral_congr_ae (hae.mono fun σ hσ _ ↦ (boFoIntegrand_of_ne_zero hσ).symm)
  exact hcongr.trans (integral_boFoIntegrand hγ)

/-- Explicit integral representation of `boFoForwarding` on `|p.2.2| < π`. -/
theorem boFoForwarding_eq_integral (k₁ k₂ : ℝ) {p : ℝ × ℝ × ℝ} (hp : |p.2.2| < Real.pi) :
    boFoForwarding k₁ k₂ p =
      p.2.1 + (k₁ / k₂) *
        ∫ σ in (0 : ℝ)..Real.tan (p.2.2 / 2), Real.sin (4 * Real.arctan σ) / (2 * σ) := by
  rw [boFoForwarding_apply, integral_raw_weierstrass hp]

end WeierstrassIntegral

/-! ## 2. BoFo Steering Law and Strict Control Lyapunov Function -/

section ControllerAndCLFDefs

/-- Bounded-in-LoS-angle forwarding (BoFo) auxiliary steering feedback law
`ω̃(ρ, δ, γ) = k₂ sin γ + k₃ (cos γ / (1 + tan²(γ / 2))²) (δ + (k₁ / k₂) sin γ)`. -/
noncomputable def boFoLaw (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  k₂ * Real.sin p.2.2 +
    k₃ * (Real.cos p.2.2 / (1 + Real.tan (p.2.2 / 2) ^ 2) ^ 2) * boFoForwarding k₁ k₂ p

/-- Defining equality for `boFoLaw`. -/
theorem boFoLaw_def (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    boFoLaw k₁ k₂ k₃ p =
      k₂ * Real.sin p.2.2 +
        k₃ * (Real.cos p.2.2 / (1 + Real.tan (p.2.2 / 2) ^ 2) ^ 2) *
          boFoForwarding k₁ k₂ p := rfl

@[simp, grind =]
theorem boFoLaw_apply (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    boFoLaw k₁ k₂ k₃ p =
      k₂ * Real.sin p.2.2 +
        k₃ * (Real.cos p.2.2 / (1 + Real.tan (p.2.2 / 2) ^ 2) ^ 2) *
          boFoForwarding k₁ k₂ p := rfl

/-- Strict control Lyapunov function for the BoFo closed-loop system:
`V(ρ, δ, γ) = ρ² + (δ + (k₁ / k₂) sin γ)² + 4 (k₁ / k₃) tan²(γ / 2)`. -/
noncomputable def boFoV (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + boFoForwarding k₁ k₂ p ^ 2 + 4 * (k₁ / k₃) * Real.tan (p.2.2 / 2) ^ 2

/-- Defining equality for `boFoV`. -/
theorem boFoV_def (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    boFoV k₁ k₂ k₃ p =
      p.1 ^ 2 + boFoForwarding k₁ k₂ p ^ 2 + 4 * (k₁ / k₃) * Real.tan (p.2.2 / 2) ^ 2 := rfl

@[simp, grind =]
theorem boFoV_apply (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    boFoV k₁ k₂ k₃ p =
      p.1 ^ 2 + boFoForwarding k₁ k₂ p ^ 2 + 4 * (k₁ / k₃) * Real.tan (p.2.2 / 2) ^ 2 := rfl

/-- Equivalent form of `boFoV` in terms of `q = √(k₁ / k₃)` for positive gains `0 < k₁, k₃`. -/
theorem boFoV_eq_sqrt_param {k₁ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₃ : 0 < k₃) (k₂ : ℝ)
    (p : ℝ × ℝ × ℝ) :
    boFoV k₁ k₂ k₃ p =
      p.1 ^ 2 + boFoForwarding k₁ k₂ p ^ 2 +
        4 * Real.sqrt (k₁ / k₃) ^ 2 * Real.tan (p.2.2 / 2) ^ 2 := by
  rw [boFoV_apply, Real.sq_sqrt (div_pos hk₁ hk₃).le]

private lemma cos_half_ne_zero_of_abs_lt_pi {γ : ℝ} (hγ : |γ| < Real.pi) :
    Real.cos (γ / 2) ≠ 0 := by
  rcases abs_lt.mp hγ with ⟨hlo, hhi⟩
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

private noncomputable def boFoLawSmooth (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  k₂ * Real.sin p.2.2 +
    k₃ * (Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 4) * boFoForwarding k₁ k₂ p

private lemma boFoLaw_eq_smooth {k₁ k₂ k₃ : ℝ} {p : ℝ × ℝ × ℝ} (hγ : |p.2.2| < Real.pi) :
    boFoLaw k₁ k₂ k₃ p = boFoLawSmooth k₁ k₂ k₃ p := by
  have hcos_ne : Real.cos (p.2.2 / 2) ≠ 0 := cos_half_ne_zero_of_abs_lt_pi hγ
  have hsc : Real.sin (p.2.2 / 2) ^ 2 + Real.cos (p.2.2 / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (p.2.2 / 2)
  have hdiv : 1 / (1 + Real.tan (p.2.2 / 2) ^ 2) ^ 2 = Real.cos (p.2.2 / 2) ^ 4 := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + (Real.sin (p.2.2 / 2) / Real.cos (p.2.2 / 2)) ^ 2 =
        1 / Real.cos (p.2.2 / 2) ^ 2 := by
      field_simp [hcos_ne]
      linarith
    rw [h1, one_div, one_div, inv_pow, inv_inv, ← pow_mul]
  simp only [boFoLaw_apply, boFoLawSmooth]
  rw [div_eq_mul_inv, ← one_div, hdiv]

private lemma continuous_boFoLawSmooth (k₁ k₂ k₃ : ℝ) : Continuous (boFoLawSmooth k₁ k₂ k₃) := by
  have hδ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hγ : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hζ : Continuous (boFoForwarding k₁ k₂) :=
    hδ.add (continuous_const.mul (Real.continuous_sin.comp hγ))
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ k₂ * Real.sin p.2.2) :=
    continuous_const.mul (Real.continuous_sin.comp hγ)
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦
      k₃ * (Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 4) * boFoForwarding k₁ k₂ p) :=
    (continuous_const.mul
      ((Real.continuous_cos.comp hγ).mul
        ((Real.continuous_cos.comp (hγ.div_const 2)).pow 4))).mul hζ
  exact h1.add h2

/-- `boFoLaw k₁ k₂ k₃` is continuous on `sigmaSpace1`. -/
theorem continuousOn_boFoLaw (k₁ k₂ k₃ : ℝ) : ContinuousOn (boFoLaw k₁ k₂ k₃) sigmaSpace1 :=
  (continuous_boFoLawSmooth k₁ k₂ k₃).continuousOn.congr fun _ hp ↦ boFoLaw_eq_smooth hp.2

end ControllerAndCLFDefs

/-! ## 3. Smoothness and Global Forward ODE Existence/Uniqueness on `stateSpaceS1` -/

section SmoothnessAndGlobalWellPosedness

private noncomputable def boFoSmoothField (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-k₁ * p.1 * Real.cos p.2.2 ^ 2,
    (k₁ / 2) * Real.sin (2 * p.2.2),
    -boFoLawSmooth k₁ k₂ k₃ p)

private lemma contDiff_boFoSmoothField (k₁ k₂ k₃ : ℝ) :
    ContDiff ℝ 1 (boFoSmoothField k₁ k₂ k₃) := by
  have hρ : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have hδ : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hγ : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hcomp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ -k₁ * p.1 * Real.cos p.2.2 ^ 2) :=
    (contDiff_const.mul hρ).mul ((Real.contDiff_cos.comp hγ).pow 2)
  have hcomp2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (k₁ / 2) * Real.sin (2 * p.2.2)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hγ))
  have hζ : ContDiff ℝ 1 (boFoForwarding k₁ k₂) :=
    hδ.add (contDiff_const.mul (Real.contDiff_sin.comp hγ))
  have hlaw : ContDiff ℝ 1 (boFoLawSmooth k₁ k₂ k₃) :=
    (contDiff_const.mul (Real.contDiff_sin.comp hγ)).add
      ((contDiff_const.mul
        ((Real.contDiff_cos.comp hγ).mul
          ((Real.contDiff_cos.comp (hγ.mul contDiff_const)).pow 4))).mul hζ)
  exact hcomp1.prodMk (hcomp2.prodMk hlaw.neg)

private lemma locallyLipschitzOn_congr_eqOn {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {s : Set E} {f g : E → F}
    (hf : LocallyLipschitzOn s f) (heq : EqOn f g s) : LocallyLipschitzOn s g := by
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := hf hx
  refine ⟨K, t ∩ s, inter_mem ht self_mem_nhdsWithin, ?_⟩
  intro a ha b hb
  rw [← heq ha.2, ← heq hb.2]
  exact hlip ha.1 hb.1

/-- The closed-loop BoFo vector field `reducedModularField k₁ (boFoLaw k₁ k₂ k₃)` is locally
Lipschitz on `stateSpaceS1`. -/
theorem locallyLipschitzOn_reducedModularField_boFo (k₁ k₂ k₃ : ℝ) :
    LocallyLipschitzOn stateSpaceS1 (reducedModularField k₁ (boFoLaw k₁ k₂ k₃)) := by
  have hsmooth : LocallyLipschitzOn stateSpaceS1 (boFoSmoothField k₁ k₂ k₃) :=
    (contDiff_boFoSmoothField k₁ k₂ k₃).locallyLipschitz.locallyLipschitzOn
  refine locallyLipschitzOn_congr_eqOn hsmooth fun p hp ↦ ?_
  simp only [boFoSmoothField, reducedModularField_apply, boFoLaw_eq_smooth hp.2]

private noncomputable def boFoVRho (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * p.1

private noncomputable def boFoVDelta (k₁ k₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * boFoForwarding k₁ k₂ p

private noncomputable def boFoVGamma (k₁ k₂ k₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * boFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.cos p.2.2 +
    4 * (k₁ / k₃) * Real.tan (p.2.2 / 2) / Real.cos (p.2.2 / 2) ^ 2

/-- Fréchet differentiability of `boFoV k₁ k₂ k₃` on `sigmaSpace1` with explicit partial
derivatives `(2 ρ, 2 ζ, 2 ζ (k₁ / k₂) cos γ + 4 (k₁ / k₃) tan(γ / 2) / cos²(γ / 2))`. -/
theorem hasFDerivAt_boFoV (k₁ k₂ k₃ : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    HasFDerivAt (boFoV k₁ k₂ k₃)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * boFoForwarding k₁ k₂ p) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (2 * boFoForwarding k₁ k₂ p * (k₁ / k₂) * Real.cos p.2.2 +
          4 * (k₁ / k₃) * Real.tan (p.2.2 / 2) / Real.cos (p.2.2 / 2) ^ 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
  let projRho : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let projDelta : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let projGamma : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcos_ne : Real.cos (p.2.2 / 2) ≠ 0 := cos_half_ne_zero_of_abs_lt_pi hp.2
  have h1 := (projRho.hasFDerivAt (x := p)).pow 2
  have hsin := (projDelta.hasFDerivAt (x := p)).add
    ((projGamma.hasFDerivAt (x := p)).sin.const_mul (k₁ / k₂))
  have h2 := hsin.pow 2
  have hhalf := (projGamma.hasFDerivAt (x := p)).const_mul (2⁻¹ : ℝ)
  have htan := (Real.hasDerivAt_tan
    (by simpa [projGamma, div_eq_inv_mul] using hcos_ne)).comp_hasFDerivAt p hhalf
  have h3 := (htan.pow 2).const_mul (4 * (k₁ / k₃))
  have hcomb := ((h1.add h2).add h3).congr_of_eventuallyEq (f₁ := boFoV k₁ k₂ k₃)
    (Eventually.of_forall fun q ↦ by
      simp [boFoV_apply, boFoForwarding_apply, projRho, projDelta, projGamma, div_eq_inv_mul])
  refine hcomb.congr_fderiv ?_
  refine DFunLike.ext _ _ fun v ↦ ?_
  simp only [add_apply, smul_apply, Pi.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_def, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, one_div, boFoForwarding_apply, projRho, projDelta, projGamma]
  rw [show (2⁻¹ : ℝ) * p.2.2 = p.2.2 / 2 by ring]
  field_simp [hcos_ne]
  ring

private lemma hasFDerivAt_boFoV_aux (k₁ k₂ k₃ : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    HasFDerivAt (boFoV k₁ k₂ k₃)
      (boFoVRho p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        boFoVDelta k₁ k₂ p •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        boFoVGamma k₁ k₂ k₃ p •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  hasFDerivAt_boFoV k₁ k₂ k₃ hp

private lemma boFo_dissipation_identity {k₁ k₂ k₃ : ℝ} (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    (-boFoVRho p * p.1 * Real.cos p.2.2 +
        (boFoVDelta k₁ k₂ p + boFoVGamma k₁ k₂ k₃ p) * Real.sin p.2.2) *
        (k₁ * Real.cos p.2.2) -
      boFoVGamma k₁ k₂ k₃ p * ((k₁ / 2) * Real.sin (2 * p.2.2) + boFoLaw k₁ k₂ k₃ p) =
    -(2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 +
      (k₁ * k₂ / k₃) *
        (((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p) ^ 2 +
          (2 * Real.tan (p.2.2 / 2)) ^ 2 +
          ((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p + 2 * Real.tan (p.2.2 / 2)) ^ 2)) := by
  rcases p with ⟨ρ, δ, γ⟩
  set s : ℝ := Real.sin (γ / 2)
  set c : ℝ := Real.cos (γ / 2)
  have hc_ne : c ≠ 0 := cos_half_ne_zero_of_abs_lt_pi hp.2
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (γ / 2)
  have hsinγ : Real.sin γ = 2 * s * c := by
    rw [show γ = 2 * (γ / 2) by ring, Real.sin_two_mul]
  have hcosγ : Real.cos γ = c ^ 2 - s ^ 2 := by
    rw [show γ = 2 * (γ / 2) by ring, Real.cos_two_mul']
  have hsin2γ : Real.sin (2 * γ) = 4 * s * c * (c ^ 2 - s ^ 2) := by
    rw [Real.sin_two_mul, hsinγ, hcosγ]
    ring
  have htanγ : Real.tan (γ / 2) = s / c := Real.tan_eq_sin_div_cos (γ / 2)
  have hdenom : 1 + (s / c) ^ 2 = 1 / c ^ 2 := by
    field_simp [hc_ne]
    linarith
  simp only [boFoVRho, boFoVDelta, boFoVGamma, boFoLaw_apply, boFoForwarding_apply,
    hsinγ, hcosγ, hsin2γ, htanγ]
  rw [← show c = Real.cos (γ / 2) from rfl, hdenom]
  field_simp [hc_ne, hk₂, hk₃]
  ring

private lemma boFo_directional_deriv_eq {k₁ k₂ k₃ : ℝ} (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    (boFoVRho p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      boFoVDelta k₁ k₂ p •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      boFoVGamma k₁ k₂ k₃ p •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (reducedModularField k₁ (boFoLaw k₁ k₂ k₃) p) =
    -(2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 +
      (k₁ * k₂ / k₃) *
        (((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p) ^ 2 +
          (2 * Real.tan (p.2.2 / 2)) ^ 2 +
          ((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p + 2 * Real.tan (p.2.2 / 2)) ^ 2)) := by
  have hid := boFo_dissipation_identity (k₁ := k₁) hk₂ hk₃ hp
  rw [← hid]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_snd', Function.comp_def, smul_eq_mul, reducedModularField_apply,
    Real.sin_two_mul]
  ring

private lemma boFo_directional_deriv_nonpos {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    (boFoVRho p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      boFoVDelta k₁ k₂ p •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      boFoVGamma k₁ k₂ k₃ p •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (reducedModularField k₁ (boFoLaw k₁ k₂ k₃) p) ≤ 0 := by
  rw [boFo_directional_deriv_eq hk₂.ne' hk₃.ne' hp]
  have hnonneg : 0 ≤ 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 +
      (k₁ * k₂ / k₃) *
        (((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p) ^ 2 +
          (2 * Real.tan (p.2.2 / 2)) ^ 2 +
          ((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p + 2 * Real.tan (p.2.2 / 2)) ^ 2) := by
    positivity
  linarith

private lemma boFoV_nonneg {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₃ : 0 < k₃) (p : ℝ × ℝ × ℝ) :
    0 ≤ boFoV k₁ k₂ k₃ p := by
  simp only [boFoV_apply]
  positivity

private lemma lowerRightDini_nonpos_of_hasDerivWithinAt {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivWithinAt f d (Ici t) t) (hdle : d ≤ 0) :
    Real.lowerRightDini f t ≤ 0 := by
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
  exact EReal.coe_nonpos.mpr hdle

private lemma boFoV_antitone_Ico {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsForwardODESolIco (reducedModularField k₁ (boFoLaw k₁ k₂ k₃))
      stateSpaceS1 p₀ T p) :
    AntitoneOn (boFoV k₁ k₂ k₃ ∘ p) (Ico 0 T) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ico 0 T := fun s hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩
  have hcont : ContinuousOn (boFoV k₁ k₂ k₃ ∘ p) (Icc a b) :=
    ContinuousOn.comp
      (fun z hz ↦ (hasFDerivAt_boFoV_aux k₁ k₂ k₃
        (stateSpaceS1_subset_sigmaSpace1 hz)).continuousAt.continuousWithinAt)
      (hp.continuousOn.mono hsub) (fun s hs ↦ hp.mem_domain (hsub hs))
  have hanti : AntitoneOn (boFoV k₁ k₂ k₃ ∘ p) (Icc a b) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a b) hcont
      (countable_singleton b) fun s hs ↦ ?_
    have hs_ico : s ∈ Ico 0 T := hsub hs.1
    have hmem : p s ∈ stateSpaceS1 := hp.mem_domain hs_ico
    have hd : HasDerivWithinAt (boFoV k₁ k₂ k₃ ∘ p) _ (Ici s) s :=
      (hasFDerivAt_boFoV_aux k₁ k₂ k₃
        (stateSpaceS1_subset_sigmaSpace1 hmem)).comp_hasDerivWithinAt s
        (hp.hasDerivWithinAt_Ici hs_ico)
    exact lowerRightDini_nonpos_of_hasDerivWithinAt hd
      (boFo_directional_deriv_nonpos hk₁ hk₂ hk₃ (stateSpaceS1_subset_sigmaSpace1 hmem))
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma abs_arctan_tan_half_le {γ M : ℝ} (hγ : |γ| < Real.pi)
    (htan : |Real.tan (γ / 2)| ≤ M) : |γ| ≤ 2 * Real.arctan M := by
  have hmem : γ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases abs_lt.mp hγ with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have harctan : Real.arctan (Real.tan (γ / 2)) = γ / 2 :=
    Real.arctan_tan hmem.1 hmem.2
  rcases abs_le.mp htan with ⟨hlo, hhi⟩
  have hmono : Monotone Real.arctan := (Real.arctan_strictMono).monotone
  have h1 : Real.arctan (Real.tan (γ / 2)) ≤ Real.arctan M := hmono hhi
  have h2 : Real.arctan (-M) ≤ Real.arctan (Real.tan (γ / 2)) := hmono hlo
  rw [harctan] at h1 h2
  rw [Real.arctan_neg] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma fst_lower_bound_of_solIco {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁)
    {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsForwardODESolIco (reducedModularField k₁ (boFoLaw k₁ k₂ k₃))
      stateSpaceS1 p₀ T p)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    p₀.1 * Real.exp (-k₁ * T) ≤ (p t).1 := by
  have hp₀ : p₀ ∈ stateSpaceS1 := hp.apply_zero ▸ hp.mem_domain ⟨le_rfl, hp.pos⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hp.apply_zero]
    have hexp : Real.exp (-k₁ * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hk₁.le, hp.pos.le])
    exact mul_le_of_le_one_right hp₀.1.le hexp
  · have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hf : ContinuousOn (fun s ↦ (p s).1) (Icc 0 t) :=
      (continuous_fst : Continuous fun x : ℝ × ℝ × ℝ ↦ x.1).continuousOn.comp
        (hp.continuousOn.mono hsub) (mapsTo_univ _ _)
    have hf' : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ (p u).1)
        (-k₁ * (p s).1 * Real.cos (p s).2.2 ^ 2) s := fun s hs ↦
      (hp.hasDerivAt ⟨hs.1, hs.2.trans ht.2⟩).fst
    have hineq : ∀ s ∈ Ioo 0 t,
        0 ≤ -k₁ * (p s).1 * Real.cos (p s).2.2 ^ 2 + k₁ * (p s).1 := fun s hs ↦ by
      have hmem : p s ∈ stateSpaceS1 := hp.mem_domain (hsub (Ioo_subset_Icc_self hs))
      have hnonneg : 0 ≤ k₁ * (p s).1 * (1 - Real.cos (p s).2.2 ^ 2) :=
        mul_nonneg (mul_nonneg hk₁.le hmem.1.le) (sub_nonneg.mpr (Real.cos_sq_le_one _))
      linarith
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht_pos.le
      hf continuousOn_const intervalIntegrable_const hf' hineq
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hp.apply_zero] at hcomp
    have hexp_le : Real.exp (-k₁ * T) ≤ Real.exp (-(t * k₁)) :=
      Real.exp_le_exp.mpr (by nlinarith [hk₁, ht.2])
    exact (mul_le_mul_of_nonneg_left hexp_le hp₀.1.le).trans hcomp

/-- **Global forward existence and uniqueness on `stateSpaceS1`**: for any `0 < k₁, k₂, k₃` and
any initial state `p₀ ∈ stateSpaceS1`, the BoFo closed-loop system admits a unique global forward
ODE solution on `[0, ∞)` remaining inside `stateSpaceS1`. -/
theorem existsUnique_globalForwardODESol_boFo {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ stateSpaceS1) :
    ∃ p : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedModularField k₁ (boFoLaw k₁ k₂ k₃))
        stateSpaceS1 p₀ p ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (reducedModularField k₁ (boFoLaw k₁ k₂ k₃))
          stateSpaceS1 p₀ q →
        EqOn q p (Ici 0) := by
  have hlip := locallyLipschitzOn_reducedModularField_boFo k₁ k₂ k₃
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_stateSpaceS1 hlip hp₀ with
    hglob | ⟨T_max, hT_pos, p, _, hp_sol, _, hexit⟩
  · exact hglob
  · exfalso
    let V₀ : ℝ := boFoV k₁ k₂ k₃ p₀
    have hV₀_nonneg : 0 ≤ V₀ := boFoV_nonneg hk₁ hk₃ p₀
    let M : ℝ := Real.sqrt (V₀ * k₃ / (4 * k₁))
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    let ρMin : ℝ := p₀.1 * Real.exp (-k₁ * T_max)
    have hρMin_pos : 0 < ρMin := mul_pos hp₀.1 (Real.exp_pos _)
    let δMax : ℝ := Real.sqrt V₀ + k₁ / k₂
    let γMax : ℝ := 2 * Real.arctan M
    let K : Set (ℝ × ℝ × ℝ) :=
      Icc ρMin (Real.sqrt V₀) ×ˢ (Icc (-δMax) δMax ×ˢ Icc (-γMax) γMax)
    have hK_comp : IsCompact K :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hγMax_lt : γMax < Real.pi := by
      have harctan : Real.arctan M < Real.pi / 2 := Real.arctan_lt_pi_div_two M
      dsimp [γMax]
      linarith
    have hK_sub : K ⊆ stateSpaceS1 := fun q hq ↦ by
      refine ⟨lt_of_lt_of_le hρMin_pos hq.1.1, abs_lt.mpr ⟨?_, ?_⟩⟩
      · linarith [hq.2.2.1]
      · linarith [hq.2.2.2]
    have hanti : AntitoneOn (boFoV k₁ k₂ k₃ ∘ p) (Ico 0 T_max) :=
      boFoV_antitone_Ico hk₁ hk₂ hk₃ hp_sol
    have htrap : ∀ t ∈ Ico 0 T_max, p t ∈ K := fun t ht ↦ by
      have hmem : p t ∈ stateSpaceS1 := hp_sol.mem_domain ht
      have hVt : boFoV k₁ k₂ k₃ (p t) ≤ V₀ := by
        simpa only [Function.comp_def, hp_sol.apply_zero] using
          hanti ⟨le_rfl, hT_pos⟩ ht ht.1
      have hζ_sq_nonneg : 0 ≤ boFoForwarding k₁ k₂ (p t) ^ 2 := sq_nonneg _
      have htan_term_nonneg : 0 ≤ 4 * (k₁ / k₃) * Real.tan ((p t).2.2 / 2) ^ 2 := by positivity
      have hρ_le : (p t).1 ≤ Real.sqrt V₀ := by
        refine Real.le_sqrt_of_sq_le ?_
        linarith [boFoV_apply k₁ k₂ k₃ (p t)]
      have hζ_abs : |boFoForwarding k₁ k₂ (p t)| ≤ Real.sqrt V₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        linarith [boFoV_apply k₁ k₂ k₃ (p t), sq_nonneg (p t).1]
      have hδ_le : |(p t).2.1| ≤ δMax := by
        have hsin_le : |(k₁ / k₂) * Real.sin (p t).2.2| ≤ k₁ / k₂ := by
          rw [abs_mul, abs_of_pos (div_pos hk₁ hk₂)]
          exact mul_le_of_le_one_right (div_pos hk₁ hk₂).le (Real.abs_sin_le_one _)
        have htri : (p t).2.1 =
            boFoForwarding k₁ k₂ (p t) - (k₁ / k₂) * Real.sin (p t).2.2 := by
          simp [boFoForwarding_apply]
        rw [htri]
        exact (abs_sub _ _).trans (add_le_add hζ_abs hsin_le)
      have htan_abs : |Real.tan ((p t).2.2 / 2)| ≤ M := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have h4 : Real.tan ((p t).2.2 / 2) ^ 2 * (4 * (k₁ / k₃)) ≤ V₀ := by
          linarith [boFoV_apply k₁ k₂ k₃ (p t), sq_nonneg (p t).1]
        have hpos4 : 0 < 4 * (k₁ / k₃) := by positivity
        have hdiv := (le_div_iff₀ hpos4).mpr h4
        have heq : V₀ / (4 * (k₁ / k₃)) = V₀ * k₃ / (4 * k₁) := by
          field_simp [hk₁.ne', hk₃.ne']
        linarith
      have hγ_le : |(p t).2.2| ≤ γMax :=
        abs_arctan_tan_half_le hmem.2 htan_abs
      refine ⟨⟨fst_lower_bound_of_solIco hk₁ hp_sol ht, hρ_le⟩,
        ⟨abs_le.mp hδ_le, abs_le.mp hγ_le⟩⟩
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp hK_sub
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ (htrap t₀ ht₀)

/-- Along any global forward BoFo trajectory starting at `p₀ ∈ stateSpaceS1`, the LoS angle
`γ(t) = (p t).2.2` stays strictly bounded away from `±π` for all `t ≥ 0`:
`|γ(t)| ≤ 2 * arctan √(boFoV k₁ k₂ k₃ p₀ * k₃ / (4 * k₁)) < π`. -/
theorem boFo_los_angle_bound {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (reducedModularField k₁ (boFoLaw k₁ k₂ k₃))
      stateSpaceS1 p₀ p)
    {t : ℝ} (ht : 0 ≤ t) :
    |(p t).2.2| ≤ 2 * Real.arctan (Real.sqrt (boFoV k₁ k₂ k₃ p₀ * k₃ / (4 * k₁))) := by
  have hp_ico := hp.restrict_Ico (by linarith : 0 < t + 1)
  have hanti := boFoV_antitone_Ico hk₁ hk₂ hk₃ hp_ico
  have ht_mem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
  have hVt : boFoV k₁ k₂ k₃ (p t) ≤ boFoV k₁ k₂ k₃ p₀ := by
    simpa only [Function.comp_def, hp_ico.apply_zero] using
      hanti ⟨le_rfl, by linarith⟩ ht_mem ht
  have htan : |Real.tan ((p t).2.2 / 2)| ≤ Real.sqrt (boFoV k₁ k₂ k₃ p₀ * k₃ / (4 * k₁)) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h4 : Real.tan ((p t).2.2 / 2) ^ 2 * (4 * (k₁ / k₃)) ≤ boFoV k₁ k₂ k₃ p₀ := by
      linarith [boFoV_apply k₁ k₂ k₃ (p t), sq_nonneg (p t).1,
        sq_nonneg (boFoForwarding k₁ k₂ (p t))]
    have hpos4 : 0 < 4 * (k₁ / k₃) := by positivity
    have hdiv := (le_div_iff₀ hpos4).mpr h4
    have heq : boFoV k₁ k₂ k₃ p₀ / (4 * (k₁ / k₃)) = boFoV k₁ k₂ k₃ p₀ * k₃ / (4 * k₁) := by
      field_simp [hk₁.ne', hk₃.ne']
    linarith
  exact abs_arctan_tan_half_le (hp.mem_domain ht).2 htan

end SmoothnessAndGlobalWellPosedness

/-! ## 4. Theorem 2: Strict CLF and Global Asymptotic Stability on `stateSpaceS1` -/

section MainTheorem

private lemma abs_sin_le_two_tan_half {γ : ℝ} (hγ : |γ| < Real.pi) :
    |Real.sin γ| ≤ 2 * Real.tan (|γ| / 2) := by
  have hlt : |γ| / 2 < Real.pi / 2 := div_lt_div_of_pos_right hγ zero_lt_two
  have hcos_pos : 0 < Real.cos (|γ| / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg γ], hlt⟩
  have hcos_ne : Real.cos (|γ| / 2) ≠ 0 := hcos_pos.ne'
  have hsin_half_nonneg : 0 ≤ Real.sin (|γ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (abs_nonneg _) zero_le_two)
      (by linarith [Real.pi_pos])
  have habs_sin : |Real.sin γ| = Real.sin (|γ|) := by
    rcases le_total 0 γ with hnonneg | hnonpos
    · have hγ' : |γ| < Real.pi := hγ
      rw [abs_of_nonneg hnonneg] at hγ'
      rw [abs_of_nonneg hnonneg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hγ'.le)]
    · have hneg_nonneg : 0 ≤ -γ := neg_nonneg.mpr hnonpos
      have hγ' : |γ| < Real.pi := hγ
      rw [abs_of_nonpos hnonpos] at hγ'
      have hsin_eq : Real.sin γ = -Real.sin (-γ) := by rw [← Real.sin_neg, neg_neg]
      rw [abs_of_nonpos hnonpos, hsin_eq, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg_nonneg hγ'.le)]
  have hsin_double : Real.sin (|γ|) = 2 * Real.sin (|γ| / 2) * Real.cos (|γ| / 2) := by
    conv_lhs => rw [show |γ| = 2 * (|γ| / 2) by ring, Real.sin_two_mul]
  rw [habs_sin, hsin_double, Real.tan_eq_sin_div_cos]
  calc 2 * Real.sin (|γ| / 2) * Real.cos (|γ| / 2)
      = 2 * (Real.sin (|γ| / 2) / Real.cos (|γ| / 2)) * Real.cos (|γ| / 2) ^ 2 := by
          field_simp [hcos_ne]
    _ ≤ 2 * (Real.sin (|γ| / 2) / Real.cos (|γ| / 2)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _)
          (mul_nonneg zero_le_two (div_nonneg hsin_half_nonneg hcos_pos.le))
    _ = 2 * (Real.sin (|γ| / 2) / Real.cos (|γ| / 2)) := mul_one _

private noncomputable def boFoLowerGain (k₁ k₂ k₃ : ℝ) : ℝ :=
  min 1 (min (1 / 2 : ℝ) ((k₁ / k₃) / (2 * (k₁ / k₂) ^ 2 + 1))) / 3

private noncomputable def boFoUpperGain (k₁ k₂ k₃ : ℝ) : ℝ :=
  2 * max 1 (max ((max 1 (k₁ / k₂)) ^ 2) (k₁ / k₃))

private lemma boFoLowerGain_pos {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₃ : 0 < k₃) :
    0 < boFoLowerGain k₁ k₂ k₃ := by
  have hq : 0 < k₁ / k₃ := div_pos hk₁ hk₃
  have hden : 0 < 2 * (k₁ / k₂) ^ 2 + 1 := by positivity
  have hdiv : 0 < (k₁ / k₃) / (2 * (k₁ / k₂) ^ 2 + 1) := div_pos hq hden
  have hmin : 0 < min 1 (min (1 / 2 : ℝ) ((k₁ / k₃) / (2 * (k₁ / k₂) ^ 2 + 1))) :=
    lt_min zero_lt_one (lt_min (by norm_num) hdiv)
  exact div_pos hmin (by norm_num)

private lemma boFoUpperGain_pos (k₁ k₂ k₃ : ℝ) :
    0 < boFoUpperGain k₁ k₂ k₃ := by
  have h1 : (1 : ℝ) ≤ max 1 (max ((max 1 (k₁ / k₂)) ^ 2) (k₁ / k₃)) := le_max_left _ _
  dsimp [boFoUpperGain]
  linarith

/-- Quadratic class-`𝒦∞` sandwich bounds for `boFoV k₁ k₂ k₃` in terms of `metricS1` on
`sigmaSpace1`. -/
theorem boFoV_bounds {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    (min 1 (min (1 / 2 : ℝ) ((k₁ / k₃) / (2 * (k₁ / k₂) ^ 2 + 1))) / 3) *
        metricS1 p ^ 2 ≤ boFoV k₁ k₂ k₃ p ∧
      boFoV k₁ k₂ k₃ p ≤
        (2 * max 1 (max ((max 1 (k₁ / k₂)) ^ 2) (k₁ / k₃))) * metricS1 p ^ 2 := by
  rcases p with ⟨ρ, δ, γ⟩
  have hρ : 0 ≤ ρ := hp.1
  have hlt : |γ| / 2 < Real.pi / 2 := div_lt_div_of_pos_right hp.2 zero_lt_two
  have htan_nonneg : 0 ≤ Real.tan (|γ| / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (abs_nonneg _) zero_le_two)
        (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg γ], hlt⟩).le
  have htan_sq : Real.tan (γ / 2) ^ 2 = Real.tan (|γ| / 2) ^ 2 := by
    rcases le_total 0 γ with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
    · rw [abs_of_nonpos hnonpos, show -γ / 2 = -(γ / 2) by ring, Real.tan_neg, neg_sq]
  let r : ℝ := k₁ / k₂
  let q₂ : ℝ := k₁ / k₃
  let a : ℝ := ρ
  let b : ℝ := |δ|
  let c : ℝ := 2 * Real.tan (|γ| / 2)
  let z : ℝ := δ + r * Real.sin γ
  have hr_pos : 0 < r := div_pos hk₁ hk₂
  have hq₂_pos : 0 < q₂ := div_pos hk₁ hk₃
  have hb_nonneg : 0 ≤ b := abs_nonneg δ
  have hc_nonneg : 0 ≤ c := mul_nonneg zero_le_two htan_nonneg
  have hsin_le : |Real.sin γ| ≤ c := abs_sin_le_two_tan_half hp.2
  have hV_eq : boFoV k₁ k₂ k₃ (ρ, δ, γ) = a ^ 2 + z ^ 2 + q₂ * c ^ 2 := by
    simp only [boFoV_apply, boFoForwarding_apply, htan_sq, a, z, c, r, q₂]
    ring
  have hm_eq : metricS1 (ρ, δ, γ) = a + b + c := by
    simp [metricS1_apply, a, b, c]
  rw [hV_eq, hm_eq]
  refine ⟨?_, ?_⟩
  · let m : ℝ := min 1 (min (1 / 2 : ℝ) (q₂ / (2 * r ^ 2 + 1)))
    have hm_pos : 0 < m := by
      have hden : 0 < 2 * r ^ 2 + 1 := by positivity
      exact lt_min zero_lt_one (lt_min (by norm_num) (div_pos hq₂_pos hden))
    have hm_le_one : m ≤ 1 := min_le_left _ _
    have hm_le_half : m ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hm_le_div : m ≤ q₂ / (2 * r ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hb_le : b ≤ |z| + r * c := by
      have htri : δ = (δ + r * Real.sin γ) - r * Real.sin γ := by ring
      have hmul : |r * Real.sin γ| ≤ r * c := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_left hsin_le hr_pos.le
      dsimp [b]
      rw [congrArg abs htri]
      exact (abs_sub z (r * Real.sin γ)).trans (add_le_add le_rfl hmul)
    have hb_sq : b ^ 2 ≤ 2 * z ^ 2 + 2 * r ^ 2 * c ^ 2 := by
      have h1 : b ^ 2 ≤ (|z| + r * c) ^ 2 := pow_le_pow_left₀ hb_nonneg hb_le 2
      nlinarith [sq_nonneg (|z| - r * c), sq_abs z]
    have h1 : m * a ^ 2 ≤ a ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg a) hm_le_one
    have h2 : 2 * m * z ^ 2 ≤ z ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg z) (by linarith)
    have h3 : m * (2 * r ^ 2 + 1) * c ^ 2 ≤ q₂ * c ^ 2 := by
      have hden : 0 < 2 * r ^ 2 + 1 := by positivity
      have hmul : m * (2 * r ^ 2 + 1) ≤ q₂ := (le_div_iff₀ hden).mp hm_le_div
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg c)
    have hsum_sq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    change (m / 3) * (a + b + c) ^ 2 ≤ a ^ 2 + z ^ 2 + q₂ * c ^ 2
    calc (m / 3) * (a + b + c) ^ 2
        ≤ (m / 3) * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hm_pos.le (by norm_num))
      _ = m * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
      _ ≤ m * (a ^ 2 + (2 * z ^ 2 + 2 * r ^ 2 * c ^ 2) + c ^ 2) := by
            gcongr
      _ = m * a ^ 2 + 2 * m * z ^ 2 + m * (2 * r ^ 2 + 1) * c ^ 2 := by ring
      _ ≤ a ^ 2 + z ^ 2 + q₂ * c ^ 2 := by linarith
  · let M : ℝ := max 1 (max ((max 1 r) ^ 2) q₂)
    have h1_le : 1 ≤ M := le_max_left _ _
    have hr_sq_le : (max 1 r) ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hq₂_le : q₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hz_le : |z| ≤ max 1 r * (b + c) := by
      have htri : |δ + r * Real.sin γ| ≤ b + r * c := by
        refine (abs_add_le δ (r * Real.sin γ)).trans ?_
        rw [abs_mul, abs_of_pos hr_pos]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsin_le hr_pos.le) b
      have hmul : r * c ≤ max 1 r * c := mul_le_mul_of_nonneg_right (le_max_right 1 r) hc_nonneg
      have hb1 : b ≤ max 1 r * b := le_mul_of_one_le_left hb_nonneg (le_max_left 1 r)
      dsimp [z]
      linarith
    have hz_sq : z ^ 2 ≤ (max 1 r) ^ 2 * (b + c) ^ 2 := by
      rw [← sq_abs z, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg z) hz_le 2
    have hsum : a ^ 2 + (b + c) ^ 2 + c ^ 2 ≤ 2 * (a + b + c) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    change a ^ 2 + z ^ 2 + q₂ * c ^ 2 ≤ (2 * M) * (a + b + c) ^ 2
    calc a ^ 2 + z ^ 2 + q₂ * c ^ 2
        ≤ 1 * a ^ 2 + (max 1 r) ^ 2 * (b + c) ^ 2 + q₂ * c ^ 2 := by linarith
      _ ≤ M * a ^ 2 + M * (b + c) ^ 2 + M * c ^ 2 := by
            gcongr
      _ = M * (a ^ 2 + (b + c) ^ 2 + c ^ 2) := by ring
      _ ≤ M * (2 * (a + b + c) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * M * (a + b + c) ^ 2 := by ring

private lemma sum_three_sq_eq_zero {A B C : ℝ} (h : A ^ 2 + B ^ 2 + C ^ 2 = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg B, sq_nonneg C])
  have hB : B = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A, sq_nonneg C])
  have hC : C = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A, sq_nonneg B])
  exact ⟨hA, hB, hC⟩

private lemma eq_zero_of_boFo_dissipation_eq_zero {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1)
    (heq : -(2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 +
      (k₁ * k₂ / k₃) *
        (((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p) ^ 2 +
          (2 * Real.tan (p.2.2 / 2)) ^ 2 +
          ((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
            boFoForwarding k₁ k₂ p + 2 * Real.tan (p.2.2 / 2)) ^ 2)) = 0) :
    p = (0, 0, 0) := by
  rcases p with ⟨ρ, δ, γ⟩
  dsimp only at heq
  set X : ℝ :=
    (k₃ / k₂) * Real.cos γ * Real.cos (γ / 2) ^ 2 * boFoForwarding k₁ k₂ (ρ, δ, γ)
  set Y : ℝ := 2 * Real.tan (γ / 2)
  have hsum_sq : X ^ 2 + Y ^ 2 + (X + Y) ^ 2 ≥ 0 := by positivity
  have hk_ratio : 0 < k₁ * k₂ / k₃ := by positivity
  have hA0 : ρ * Real.cos γ = 0 := by
    have hsq : (ρ * Real.cos γ) ^ 2 = 0 := by
      have h1 : 2 * k₁ * (ρ * Real.cos γ) ^ 2 ≤ 0 := by
        linarith [mul_nonneg hk_ratio.le hsum_sq]
      have h2 : 0 ≤ 2 * k₁ * (ρ * Real.cos γ) ^ 2 := by positivity
      have h3 : 2 * k₁ * (ρ * Real.cos γ) ^ 2 = 0 := le_antisymm h1 h2
      exact (mul_eq_zero.mp h3).resolve_left (by linarith)
    exact sq_eq_zero_iff.mp hsq
  have hXYZ : X ^ 2 + Y ^ 2 + (X + Y) ^ 2 = 0 := by
    have hmul : (k₁ * k₂ / k₃) * (X ^ 2 + Y ^ 2 + (X + Y) ^ 2) = 0 := by
      rw [hA0, zero_pow two_ne_zero, mul_zero, zero_add, neg_eq_zero] at heq
      exact heq
    exact (mul_eq_zero.mp hmul).resolve_left hk_ratio.ne'
  obtain ⟨hX0, hY0, _⟩ := sum_three_sq_eq_zero hXYZ
  have htan0 : Real.tan (γ / 2) = 0 := (mul_eq_zero.mp hY0).resolve_left two_ne_zero
  have hlt_lo : -(Real.pi / 2) < γ / 2 := by linarith [(abs_lt.mp hp.2).1]
  have hlt_hi : γ / 2 < Real.pi / 2 := by linarith [(abs_lt.mp hp.2).2]
  have hcos_pos : 0 < Real.cos (γ / 2) := Real.cos_pos_of_mem_Ioo ⟨hlt_lo, hlt_hi⟩
  rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at htan0
  have hsin0 : Real.sin (γ / 2) = 0 := htan0.resolve_right hcos_pos.ne'
  have hγ0 : γ = 0 := by
    have h1 : γ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hlt_lo.le, hlt_hi.le⟩
    have h2 : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hdiv0 := Real.strictMonoOn_sin.injOn h1 h2 (hsin0.trans Real.sin_zero.symm)
    linarith
  have hδ0 : δ = 0 := by
    dsimp [X] at hX0
    rw [hγ0] at hX0
    simp only [zero_div, Real.cos_zero, one_pow, mul_one, Real.sin_zero, mul_zero,
      add_zero] at hX0
    exact (mul_eq_zero.mp hX0).resolve_left (div_pos hk₃ hk₂).ne'
  have hρ0 : ρ = 0 := by
    rw [hγ0, Real.cos_zero, mul_one] at hA0
    exact hA0
  exact Prod.ext hρ0 (Prod.ext hδ0 hγ0)

/-- Global strict control Lyapunov function property for `boFoV k₁ k₂ k₃` on `sigmaSpace1`
with respect to `metricS1`, for any positive gains `0 < k₁, k₂, k₃`. -/
theorem boFoV_isStrictCLF {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsStrictCLF (boFoV k₁ k₂ k₃) sigmaSpace1 metricS1 := by
  refine IsStrictCLF.of_components
    (Vρ := boFoVRho) (Vδ := boFoVDelta k₁ k₂) (Vγ := boFoVGamma k₁ k₂ k₃) ?_ ?_ ?_
    (fun _ hp ↦ hasFDerivAt_boFoV_aux k₁ k₂ k₃ hp)
    ((ODE.isClassK_pow two_ne_zero).const_mul (boFoLowerGain_pos hk₁ hk₃))
    ((ODE.isClassK_pow two_ne_zero).const_mul (boFoUpperGain_pos k₁ k₂ k₃))
    (fun _ hp ↦ boFoV_bounds hk₁ hk₂ hk₃ hp)
    (fun p hp hne ↦ ?_)
  · exact ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)).mul
      (continuous_fst : Continuous fun q : ℝ × ℝ × ℝ ↦ q.1)).continuousOn
  · have hδ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hγ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
    exact ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)).mul
      (hδ_cont.add (continuous_const.mul (Real.continuous_sin.comp hγ_cont)))).continuousOn
  · have hcos_ne : ∀ q ∈ sigmaSpace1, Real.cos (q.2.2 / 2) ≠ 0 :=
      fun _ hq ↦ cos_half_ne_zero_of_abs_lt_pi hq.2
    have hδ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hγ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
    have hhalf_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.2 / 2) := hγ_cont.div_const 2
    have htan_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.tan (q.2.2 / 2)) sigmaSpace1 := by
      have hdiv : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ Real.sin (q.2.2 / 2) / Real.cos (q.2.2 / 2)) sigmaSpace1 :=
        (Real.continuous_sin.comp hhalf_cont).continuousOn.div
          (Real.continuous_cos.comp hhalf_cont).continuousOn hcos_ne
      exact hdiv.congr fun q _ ↦ Real.tan_eq_sin_div_cos (q.2.2 / 2)
    have hcos_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.cos (q.2.2 / 2) ^ 2) sigmaSpace1 :=
      ((Real.continuous_cos.comp hhalf_cont).pow 2).continuousOn
    refine ContinuousOn.add ?_ ((continuousOn_const.mul htan_cont).div hcos_cont
      fun q hq ↦ pow_ne_zero 2 (hcos_ne q hq))
    exact (((continuousOn_const.mul (hδ_cont.continuousOn.add
      (continuousOn_const.mul (Real.continuous_sin.comp hγ_cont).continuousOn))).mul
      continuousOn_const).mul (Real.continuous_cos.comp hγ_cont).continuousOn)
  · refine ⟨k₁ * Real.cos p.2.2, (k₁ / 2) * Real.sin (2 * p.2.2) + boFoLaw k₁ k₂ k₃ p, ?_⟩
    rw [boFo_dissipation_identity hk₂.ne' hk₃.ne' hp]
    have hnonneg : 0 ≤ 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 +
        (k₁ * k₂ / k₃) *
          (((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
              boFoForwarding k₁ k₂ p) ^ 2 +
            (2 * Real.tan (p.2.2 / 2)) ^ 2 +
            ((k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 *
              boFoForwarding k₁ k₂ p + 2 * Real.tan (p.2.2 / 2)) ^ 2) := by
      positivity
    refine lt_of_le_of_ne (neg_nonpos.mpr hnonneg) fun heq ↦
      hne (eq_zero_of_boFo_dissipation_eq_zero hk₁ hk₂ hk₃ hp heq)

private lemma boFo_dissipation_min_bound {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ stateSpaceS1) :
    (boFoVRho p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      boFoVDelta k₁ k₂ p •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      boFoVGamma k₁ k₂ k₃ p •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (reducedModularField k₁ (boFoLaw k₁ k₂ k₃) p) ≤
    -min
      ((min (18 * k₁ / 25) (min (144 * k₁ * k₃ / (625 * k₂)) k₂)) * boFoV k₁ k₂ k₃ p)
      (k₁ * k₂ / k₃) := by
  let a : ℝ := min (18 * k₁ / 25) (min (144 * k₁ * k₃ / (625 * k₂)) k₂)
  let b : ℝ := k₁ * k₂ / k₃
  change _ ≤ -min (a * boFoV k₁ k₂ k₃ p) b
  rw [boFo_directional_deriv_eq hk₂.ne' hk₃.ne' (stateSpaceS1_subset_sigmaSpace1 hp)]
  set ζ : ℝ := boFoForwarding k₁ k₂ p
  set t : ℝ := Real.tan (p.2.2 / 2)
  set X : ℝ := (k₃ / k₂) * Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 * ζ
  set Y : ℝ := 2 * t
  have hdrop : -(2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 +
      b * (X ^ 2 + Y ^ 2 + (X + Y) ^ 2)) ≤
      -(2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 + b * (X ^ 2 + Y ^ 2)) := by
    have hb_pos : 0 < b := by positivity
    linarith [mul_nonneg hb_pos.le (sq_nonneg (X + Y))]
  rcases lt_or_ge |t| (1 / 2 : ℝ) with ht_small | ht_large
  · have hcos_ne : Real.cos (p.2.2 / 2) ≠ 0 := cos_half_ne_zero_of_abs_lt_pi hp.2
    have ht_sq : t ^ 2 < 1 / 4 := by
      have h1 : |t| ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ ht_small (abs_nonneg t) two_ne_zero
      rw [sq_abs] at h1
      linarith
    have h1t_pos : 0 < 1 + t ^ 2 := by positivity
    have hcos_half_eq : Real.cos (p.2.2 / 2) ^ 2 = 1 / (1 + t ^ 2) := by
      have hsc : Real.sin (p.2.2 / 2) ^ 2 + Real.cos (p.2.2 / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (p.2.2 / 2)
      dsimp [t]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
      linarith
    have hcos_eq : Real.cos p.2.2 = (1 - t ^ 2) / (1 + t ^ 2) := by
      have hsc : Real.sin (p.2.2 / 2) ^ 2 + Real.cos (p.2.2 / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (p.2.2 / 2)
      have h2 : Real.cos p.2.2 = Real.cos (p.2.2 / 2) ^ 2 - Real.sin (p.2.2 / 2) ^ 2 := by
        conv_lhs => rw [show p.2.2 = 2 * (p.2.2 / 2) by ring, Real.cos_two_mul']
      dsimp [t]
      rw [h2, Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
      rw [add_comm, hsc, mul_one]
    have hcos_half_gt : (4 / 5 : ℝ) < Real.cos (p.2.2 / 2) ^ 2 := by
      rw [hcos_half_eq, lt_div_iff₀ h1t_pos]
      linarith
    have hcos_gt : (3 / 5 : ℝ) < Real.cos p.2.2 := by
      rw [hcos_eq, lt_div_iff₀ h1t_pos]
      linarith
    have hcos_sq_gt : (9 / 25 : ℝ) < Real.cos p.2.2 ^ 2 := by
      have h1 : (3 / 5 : ℝ) ^ 2 < Real.cos p.2.2 ^ 2 :=
        pow_lt_pow_left₀ hcos_gt (by norm_num) two_ne_zero
      linarith
    have hprod_sq_gt : (144 / 625 : ℝ) < (Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2) ^ 2 := by
      have hmul : (3 / 5 : ℝ) * (4 / 5) < Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2 :=
        mul_lt_mul' hcos_gt.le hcos_half_gt (by norm_num) (by linarith)
      have hsq : ((3 / 5 : ℝ) * (4 / 5)) ^ 2 <
          (Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hmul (by norm_num) two_ne_zero
      linarith
    have hterm1 : 18 * k₁ / 25 * p.1 ^ 2 ≤ 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 := by
      have h1 : 2 * k₁ * (9 / 25 : ℝ) * p.1 ^ 2 ≤ 2 * k₁ * Real.cos p.2.2 ^ 2 * p.1 ^ 2 := by
        gcongr
      have h2 : 2 * k₁ * (9 / 25 : ℝ) * p.1 ^ 2 = 18 * k₁ / 25 * p.1 ^ 2 := by ring
      have h3 : 2 * k₁ * Real.cos p.2.2 ^ 2 * p.1 ^ 2 = 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 := by
        ring
      linarith
    have hterm2 : 144 * k₁ * k₃ / (625 * k₂) * ζ ^ 2 ≤ b * X ^ 2 := by
      have hbX : b * X ^ 2 = (k₁ * k₃ / k₂) *
          (Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2) ^ 2 * ζ ^ 2 := by
        dsimp [b, X]
        field_simp [hk₂.ne', hk₃.ne']
      have hkr_pos : 0 < k₁ * k₃ / k₂ := by positivity
      have h1 : (k₁ * k₃ / k₂) * (144 / 625 : ℝ) * ζ ^ 2 ≤
          (k₁ * k₃ / k₂) * (Real.cos p.2.2 * Real.cos (p.2.2 / 2) ^ 2) ^ 2 * ζ ^ 2 := by
        gcongr
      have h2 : (k₁ * k₃ / k₂) * (144 / 625 : ℝ) * ζ ^ 2 =
          144 * k₁ * k₃ / (625 * k₂) * ζ ^ 2 := by ring
      linarith
    have hterm3 : k₂ * (4 * (k₁ / k₃) * t ^ 2) = b * Y ^ 2 := by
      dsimp [b, Y]
      ring
    have ha1 : a ≤ 18 * k₁ / 25 := min_le_left _ _
    have ha2 : a ≤ 144 * k₁ * k₃ / (625 * k₂) := (min_le_right _ _).trans (min_le_left _ _)
    have ha3 : a ≤ k₂ := (min_le_right _ _).trans (min_le_right _ _)
    have haV :
        a * boFoV k₁ k₂ k₃ p ≤ 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 + b * (X ^ 2 + Y ^ 2) := by
      have htan_nonneg : 0 ≤ 4 * (k₁ / k₃) * t ^ 2 := by positivity
      calc a * boFoV k₁ k₂ k₃ p
          = a * p.1 ^ 2 + a * ζ ^ 2 + a * (4 * (k₁ / k₃) * t ^ 2) := by
              simp only [boFoV_apply, ζ, t]
              ring
        _ ≤ (18 * k₁ / 25) * p.1 ^ 2 + (144 * k₁ * k₃ / (625 * k₂)) * ζ ^ 2 +
              k₂ * (4 * (k₁ / k₃) * t ^ 2) := by
              gcongr
        _ ≤ 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 + b * X ^ 2 + b * Y ^ 2 := by
              linarith
        _ = 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 + b * (X ^ 2 + Y ^ 2) := by ring
    have hmin_le : -(a * boFoV k₁ k₂ k₃ p) ≤ -min (a * boFoV k₁ k₂ k₃ p) b :=
      neg_le_neg (min_le_left _ _)
    exact hdrop.trans ((neg_le_neg haV).trans hmin_le)
  · have hY_sq : 1 ≤ Y ^ 2 := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) ht_large 2
      rw [sq_abs] at hsq
      dsimp [Y]
      linarith
    have hle_neg_b : -(2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 + b * (X ^ 2 + Y ^ 2)) ≤ -b := by
      have hb_pos : 0 < b := by positivity
      have h1 : 0 ≤ 2 * k₁ * (p.1 * Real.cos p.2.2) ^ 2 := by positivity
      have h2 : 0 ≤ b * X ^ 2 := by positivity
      have h3 : b ≤ b * Y ^ 2 := le_mul_of_one_le_right hb_pos.le hY_sq
      linarith
    have hmin_le : -b ≤ -min (a * boFoV k₁ k₂ k₃ p) b := neg_le_neg (min_le_right _ _)
    exact hdrop.trans (hle_neg_b.trans hmin_le)

/-- Global asymptotic stability of the origin on `stateSpaceS1` with metric `metricS1` for the
BoFo closed-loop system with positive gains `0 < k₁, k₂, k₃`. -/
theorem boFo_isGASOn {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsGASOn k₁ (boFoLaw k₁ k₂ k₃) stateSpaceS1 metricS1 := by
  refine ⟨(continuousOn_boFoLaw k₁ k₂ k₃).mono stateSpaceS1_subset_sigmaSpace1, ?_⟩
  let a : ℝ := min (18 * k₁ / 25) (min (144 * k₁ * k₃ / (625 * k₂)) k₂)
  let b : ℝ := k₁ * k₂ / k₃
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) hk₂)
  have hb : 0 < b := by positivity
  refine ODE.classKL_bound_of_min_dissipation_hasFDerivAt
    (v := reducedModularField k₁ (boFoLaw k₁ k₂ k₃)) (Ω := stateSpaceS1)
    (V := boFoV k₁ k₂ k₃) (N := metricS1)
    (V' := fun p ↦ boFoVRho p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      boFoVDelta k₁ k₂ p •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      boFoVGamma k₁ k₂ k₃ p •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    ha hb
    (fun _ hp ↦ metricS1_nonneg (stateSpaceS1_subset_sigmaSpace1 hp))
    ((ODE.isClassKInf_pow two_ne_zero).const_mul (boFoLowerGain_pos hk₁ hk₃))
    ((ODE.isClassK_pow two_ne_zero).const_mul (boFoUpperGain_pos k₁ k₂ k₃))
    (fun _ hp ↦ boFoV_bounds hk₁ hk₂ hk₃ (stateSpaceS1_subset_sigmaSpace1 hp))
    (fun _ hp ↦ hasFDerivAt_boFoV_aux k₁ k₂ k₃ (stateSpaceS1_subset_sigmaSpace1 hp))
    (fun _ hp ↦ boFo_dissipation_min_bound hk₁ hk₂ hk₃ hp)

/-- Full closed-loop polar global asymptotic stability on `stateSpaceS1` for the BoFo feedback
controller. -/
theorem boFo_isGASOn_closedLoop {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ContinuousOn (boFoLaw k₁ k₂ k₃) stateSpaceS1 ∧
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ p₀ ∈ stateSpaceS1, ∀ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol
            (unicyclePolarClosedLoopField (forwardVelLaw k₁)
              (steeringCancelLaw k₁ (boFoLaw k₁ k₂ k₃)))
            stateSpaceS1 p₀ p →
          ∀ t : ℝ, 0 ≤ t → metricS1 (p t) ≤ β (metricS1 p₀) t :=
  (isGASOn_iff_closedLoop stateSpaceS1_subset_stateSpaceS).mp (boFo_isGASOn hk₁ hk₂ hk₃)

/-- Combined global asymptotic stability on `stateSpaceS1` and strict control Lyapunov function
property on `sigmaSpace1` for the BoFo feedback design with arbitrary gains `0 < k₁, k₂, k₃`. -/
theorem thm_clf_boFo {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsGASOn k₁ (boFoLaw k₁ k₂ k₃) stateSpaceS1 metricS1 ∧
      IsStrictCLF (boFoV k₁ k₂ k₃) sigmaSpace1 metricS1 :=
  ⟨boFo_isGASOn hk₁ hk₂ hk₃, boFoV_isStrictCLF hk₁ hk₂ hk₃⟩

private lemma metricS_le_metricS1 {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    metricS p ≤ metricS1 p := by
  simp only [metricS_apply, metricS1_apply]
  have hle : |p.2.2| / 2 ≤ Real.tan (|p.2.2| / 2) := by
    let x : ℝ := |p.2.2| / 2
    have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) zero_le_two
    have hxpi : x < Real.pi / 2 := div_lt_div_of_pos_right hp.2 zero_lt_two
    let f : ℝ → ℝ := fun u ↦ Real.tan u - u
    have hsub : Icc 0 x ⊆ Ico 0 (Real.pi / 2) := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hxpi⟩
    have hcos_ne : ∀ u ∈ Icc 0 x, Real.cos u ≠ 0 := fun u hu ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], (hsub hu).2⟩).ne'
    have hcont : ContinuousOn f (Icc 0 x) :=
      ((Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn hcos_ne).congr
        fun u _ ↦ Real.tan_eq_sin_div_cos u).sub continuousOn_id
    have hmono : MonotoneOn f (Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hcont
        (f' := fun u ↦ 1 / Real.cos u ^ 2 - 1) ?_ ?_
      · intro u hu
        have hu_mem : u ∈ Icc 0 x := interior_subset hu
        exact ((Real.hasDerivAt_tan (hcos_ne u hu_mem)).sub
          (hasDerivAt_id' u)).hasDerivWithinAt
      · intro u hu
        have hu_mem : u ∈ Icc 0 x := interior_subset hu
        have hcos_pos : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu_mem.1], (hsub hu_mem).2⟩
        have hcos_sq_pos : 0 < Real.cos u ^ 2 := sq_pos_of_pos hcos_pos
        have hle1 : Real.cos u ^ 2 ≤ 1 := Real.cos_sq_le_one u
        rw [sub_nonneg, le_div_iff₀ hcos_sq_pos, one_mul]
        exact hle1
    have h0x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [f, Real.tan_zero, sub_zero] at h0x
    dsimp [x] at h0x
    linarith
  linarith

/-- **Cartesian attractivity on the BoFo basin**: for any `0 < k₁, k₂, k₃`, there exists a
class-`𝒦ℒ` function `βCart` such that for any initial Cartesian state `(x₀, y₀, θ₀)` with
`0 < x₀ ^ 2 + y₀ ^ 2` and initial LoS angle `|atan2 y₀ x₀ + π - θ₀| < π`, the unique global
forward BoFo trajectory `p` starting at `cartesianToPolar (x₀, y₀, θ₀)` in `stateSpaceS1` maps
under `polarToCartesian` to a global Cartesian curve staying away from `(x, y) = (0, 0)` with
`ℓ¹` norm bounded by `βCart (metricS1 (cartesianToPolar (x₀, y₀, θ₀))) t`. -/
theorem boFo_cartesian_attractivity {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ∃ βCart : ℝ → ℝ → ℝ, ODE.IsClassKL βCart ∧
      ∀ x₀ y₀ θ₀ : ℝ, 0 < x₀ ^ 2 + y₀ ^ 2 →
        |atan2 y₀ x₀ + Real.pi - θ₀| < Real.pi →
        ∃ p : ℝ → ℝ × ℝ × ℝ,
          ODE.IsGlobalForwardODESol (reducedModularField k₁ (boFoLaw k₁ k₂ k₃))
            stateSpaceS1 (cartesianToPolar (x₀, y₀, θ₀)) p ∧
          ∀ t : ℝ, 0 ≤ t →
            0 < (polarToCartesian (p t)).1 ^ 2 + (polarToCartesian (p t)).2.1 ^ 2 ∧
            |(polarToCartesian (p t)).1| + |(polarToCartesian (p t)).2.1| +
              |(polarToCartesian (p t)).2.2| ≤
                βCart (metricS1 (cartesianToPolar (x₀, y₀, θ₀))) t := by
  obtain ⟨_, β, hβ, hbound⟩ := boFo_isGASOn hk₁ hk₂ hk₃
  let βCart : ℝ → ℝ → ℝ := fun r t ↦ Real.sqrt 2 * β r t
  refine ⟨βCart, hβ.const_mul (Real.sqrt_pos.mpr zero_lt_two), fun x₀ y₀ θ₀ hxy hγ ↦ ?_⟩
  have hp₀ : cartesianToPolar (x₀, y₀, θ₀) ∈ stateSpaceS1 :=
    ⟨cartesianToPolar_fst_pos hxy, by simpa [cartesianToPolar_apply] using hγ⟩
  obtain ⟨p, hp, _⟩ := existsUnique_globalForwardODESol_boFo hk₁ hk₂ hk₃ hp₀
  refine ⟨p, hp, fun t ht ↦ ?_⟩
  have hpt : p t ∈ stateSpaceS1 := hp.mem_domain ht
  refine ⟨polarToCartesian_fst_pos hpt.1, ?_⟩
  have h1 := abs_add_abs_add_abs_polarToCartesian_le (stateSpaceS1_subset_sigmaSpace1 hpt).1
  have h2 := metricS_le_metricS1 (stateSpaceS1_subset_sigmaSpace1 hpt)
  have h3 := hbound (cartesianToPolar (x₀, y₀, θ₀)) hp₀ p hp t ht
  have hmul : Real.sqrt 2 * metricS (p t) ≤
      Real.sqrt 2 * β (metricS1 (cartesianToPolar (x₀, y₀, θ₀))) t :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (Real.sqrt_nonneg 2)
  exact h1.trans hmul

end MainTheorem

/-! ## 5. Benchmark Evaluations and Active Trajectory Witness -/

section BenchmarksAndWitnesses

/-- Benchmark evaluation of the Weierstrass forwarding integral at `γ = π / 2`:
`∫ σ in 0..1, boFoIntegrand σ = 1`. -/
theorem integral_boFoIntegrand_pi_div_two :
    ∫ σ in (0 : ℝ)..1, boFoIntegrand σ = 1 := by
  have hlt : |Real.pi / 2| < Real.pi := by
    rw [abs_of_pos (half_pos Real.pi_pos)]
    exact half_lt_self Real.pi_pos
  have h := integral_boFoIntegrand hlt
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [hdiv, Real.tan_pi_div_four, Real.sin_pi_div_two] at h
  exact h

/-- Benchmark evaluation of `boFoForwarding`, `boFoLaw`, and `boFoV` at the radial point
`p = (1, 0, 0)`. -/
theorem boFo_eval_radial_unit (k₁ k₂ k₃ : ℝ) :
    boFoForwarding k₁ k₂ (1, 0, 0) = 0 ∧
      boFoLaw k₁ k₂ k₃ (1, 0, 0) = 0 ∧
      boFoV k₁ k₂ k₃ (1, 0, 0) = 1 := by
  simp [boFoForwarding_apply, boFoLaw_apply, boFoV_apply]

/-- Benchmark evaluation of `boFoForwarding`, `boFoLaw`, and `boFoV` at `(1, 0, π / 2)`. -/
theorem boFo_eval_perp_los (k₁ k₂ k₃ : ℝ) :
    boFoForwarding k₁ k₂ (1, 0, Real.pi / 2) = k₁ / k₂ ∧
      boFoLaw k₁ k₂ k₃ (1, 0, Real.pi / 2) = k₂ ∧
      boFoV k₁ k₂ k₃ (1, 0, Real.pi / 2) = 1 + (k₁ / k₂) ^ 2 + 4 * (k₁ / k₃) := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  simp [boFoForwarding_apply, boFoLaw_apply, boFoV_apply, hdiv]

/-- Active global forward BoFo trajectory witness: for `k₁ = k₂ = k₃ = 1` starting at
`p₀ = (1, 0, 0) ∈ stateSpaceS1`, the explicit curve `p(t) = (exp (-t), 0, 0)` is the unique
global forward solution in `stateSpaceS1` and satisfies `metricS1 (p t) = exp (-t)`. -/
theorem exists_globalForwardODESol_boFo_witness :
    ∃ p : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedModularField 1 (boFoLaw 1 1 1))
        stateSpaceS1 (1, 0, 0) p ∧
      (∀ t : ℝ, 0 ≤ t → metricS1 (p t) = Real.exp (-t)) := by
  let p : ℝ → ℝ × ℝ × ℝ := fun t ↦ (Real.exp (-t), 0, 0)
  refine ⟨p, ⟨by simp [p], fun t _ ↦ ⟨Real.exp_pos (-t), by
      dsimp [p]; rw [abs_zero]; exact Real.pi_pos⟩,
    fun t _ ↦ ?_⟩, fun t _ ↦ by simp [p, metricS1_apply]⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
  exact (h1.prodMk (h2.prodMk h2)).hasDerivWithinAt.congr_deriv (by
    simp [reducedModularField_apply, boFoLaw_apply, boFoForwarding_apply, p])

end BenchmarksAndWitnesses

end Papers.arxiv_2509_25579
