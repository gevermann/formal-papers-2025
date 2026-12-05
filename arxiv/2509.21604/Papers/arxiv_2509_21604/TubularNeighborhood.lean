module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_21604.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tubular Neighborhood Parametrization and Taylor Factorization (`Lemma 2.1`)

Local coordinate analysis of the regular zero locus
$\Sigma_0 = \{x \in D \mid \Omega(x) = 0, \nabla\Omega(x) \neq 0\}$ in a bounded open coordinate
chart $D \subset \mathbb{R}^d$, following Alexey Elokhin, *Asymptotics for a class of singular
integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`), Section 2
(`Lemma 2.1`).

## Main declarations

* `Papers.arxiv_2509_21604.regularZeroEuclidean`: the regular zero hypersurface $\Sigma_0$ in
  local Euclidean coordinates $D \subset \mathbb{R}^d$.
* `Papers.arxiv_2509_21604.normalParamMap`: the normal map
  $\pi(x_\xi, \theta) = x_\xi + \theta \nabla\Omega(x_\xi)$.
* `Papers.arxiv_2509_21604.tubularNeighborhood`: the tubular neighborhood
  $U_\Theta(\Sigma_0) = \{x \in D \mid x = \pi(x_\xi, \theta), |\theta| < \Theta\}$.
* `Papers.arxiv_2509_21604.normalParamFactor`: the Taylor remainder factor $h_\xi(\theta)$
  such that $\Omega(\pi(x_\xi, \theta)) = \theta \|\nabla\Omega(x_\xi)\|^2 h_\xi(\theta)$.
* `Papers.arxiv_2509_21604.normalParamMap_injOn`: injectivity of $\pi$ on
  $\Sigma_0 \times (-\Theta, \Theta)$ for sufficiently small $\Theta > 0$ (`Lemma 2.1`).
* `Papers.arxiv_2509_21604.omega_eq_mul_normalParamFactor`: the exact factorization
  `\eqref{omega_repr}`.
* `Papers.arxiv_2509_21604.normalParamFactor_contDiff`: $C^3$-regularity of $h_\xi$
  (`Lemma 2.1`).
* `Papers.arxiv_2509_21604.normalParamFactor_bounds`: uniform derivative and deviation bounds.
* `Papers.arxiv_2509_21604.normalParamRescale_strictMonoOn`: strict monotonicity of
  $u = S_\xi(\theta) = \theta h_\xi(\theta)$ on $[-\Theta, \Theta]$.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology ContDiff Interval

noncomputable section

namespace Papers.arxiv_2509_21604

section TubularDefinitions

variable {d : ℕ}

/-- The regular zero set `\Sigma_0 = \{x \in D \mid \Omega(x) = 0 \land \nabla \Omega(x) \neq 0\}`
in local Euclidean coordinates `D \subset \mathbb{R}^d`. -/
def regularZeroEuclidean (D : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ D | Ω x = 0 ∧ gradient Ω x ≠ 0}

/-- Membership characterization for `regularZeroEuclidean`. -/
@[simp]
theorem mem_regularZeroEuclidean {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ regularZeroEuclidean D Ω ↔ x ∈ D ∧ Ω x = 0 ∧ gradient Ω x ≠ 0 :=
  Iff.rfl

/-- The normal vector field `N_\xi = \nabla \Omega(x_\xi)`. -/
def normalVec (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient Ω x

/-- Definitional unfolding lemma for `normalVec`. -/
theorem normalVec_def (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normalVec Ω x = gradient Ω x := rfl

/-- The unit normal vector `n_\xi = N_\xi / \|N_\xi\|`. -/
def unitNormalVec (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖normalVec Ω x‖⁻¹ • normalVec Ω x

/-- The normal parametrization map `\pi(x_\xi, \theta) = x_\xi + \theta N_\xi`. -/
def normalParamMap (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  p.1 + p.2 • normalVec Ω p.1

/-- Definitional unfolding lemma for `normalParamMap`. -/
theorem normalParamMap_def (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    normalParamMap Ω p = p.1 + p.2 • normalVec Ω p.1 := rfl

/-- The tubular neighborhood `U_\Theta(\Sigma_0)` of thickness `\Theta` around `\Sigma_0`
inside `D` (`integrals_en_7_.tex`, Section 2). -/
def tubularNeighborhood (D : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : EuclideanSpace ℝ (Fin d) → ℝ) (Θ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ D | ∃ x₀ ∈ regularZeroEuclidean D Ω, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (x₀, θ) = x}

/-- Membership characterization for `tubularNeighborhood`. -/
@[simp]
theorem mem_tubularNeighborhood {D : Set (EuclideanSpace ℝ (Fin d))}
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} {Θ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ tubularNeighborhood D Ω Θ ↔
      x ∈ D ∧ ∃ x₀ ∈ regularZeroEuclidean D Ω, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (x₀, θ) = x :=
  Iff.rfl

/-- The second-order directional Hessian quadratic form
`\langle \mathrm{Hess}(\Omega)(z)(v), v \rangle` on `\mathbb{R}^d`. -/
def hessianQuadForm (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ Ω) z v v

/-- The Taylor factorization multiplier `h_\xi(\theta)`:
`h_\xi(\theta) = 1 + \theta \int_0^1 \langle \mathrm{Hess}(\Omega)(x_\xi + s \theta N_\xi)(n_\xi),
n_\xi \rangle (1 - s)\,ds`. -/
def normalParamFactor (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℝ :=
  1 + θ * ∫ s in (0 : ℝ)..1,
    hessianQuadForm Ω (x₀ + (s * θ) • normalVec Ω x₀) (unitNormalVec Ω x₀) * (1 - s)

/-- Rescaled normal coordinate `u = S_\xi(\theta) = \theta h_\xi(\theta)` (`Section 3.2`). -/
def normalParamRescale (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℝ :=
  θ * normalParamFactor Ω x₀ θ

@[simp]
theorem normalParamFactor_zero (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    normalParamFactor Ω x₀ 0 = 1 := by
  simp [normalParamFactor]

@[simp]
theorem normalParamRescale_zero (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    normalParamRescale Ω x₀ 0 = 0 := by
  simp [normalParamRescale]

end TubularDefinitions

section LineCalculus

variable {d : ℕ}

private lemma continuous_second_fderiv (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 2 Ω) :
    Continuous (fderiv ℝ (fderiv ℝ Ω)) :=
  ((hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
    (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous

/-- First derivative along a ray `t ↦ x₀ + t • v` of a `C^2` scalar function `Ω`. -/
private lemma hasDerivAt_ray (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 2 Ω) (x₀ v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Ω (x₀ + s • v)) (inner ℝ (gradient Ω (x₀ + t • v)) v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  have h2 : HasGradientAt Ω (gradient Ω (x₀ + t • v)) (x₀ + t • v) :=
    ((hΩ.differentiable (by decide)).differentiableAt (x := x₀ + t • v)).hasGradientAt
  have h3 := h2.hasFDerivAt.comp_hasDerivAt t h1
  change HasDerivAt (fun s : ℝ ↦ Ω (x₀ + s • v))
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient Ω (x₀ + t • v)) v) t at h3
  simpa [InnerProductSpace.toDual_apply_apply] using h3

/-- Second derivative along a ray `t ↦ x₀ + t • v` of a `C^2` scalar function `Ω`. -/
private lemma hasDerivAt_deriv_ray (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 2 Ω) (x₀ v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Ω (x₀ + u • v)) s)
      (hessianQuadForm Ω (x₀ + t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hf' : ContDiff ℝ 1 (fderiv ℝ Ω) := hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h2 : HasFDerivAt (fun z ↦ fderiv ℝ Ω z v)
      ((fderiv ℝ (fderiv ℝ Ω) (x₀ + t • v)).flip v) (x₀ + t • v) := by
    have hclm := ((hf'.differentiable (by decide)).differentiableAt (x := x₀ + t • v)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x₀ + t • v) hclm
  have h3 := h2.comp_hasDerivAt t h1
  have heq : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Ω (x₀ + u • v)) s) =
      (fun s : ℝ ↦ fderiv ℝ Ω (x₀ + s • v) v) := by
    ext s
    rw [(hasDerivAt_ray Ω hΩ x₀ v s).deriv, gradient,
      InnerProductSpace.toDual_symm_apply]
  rw [heq]
  exact h3

/-- Second-order Taylor expansion along a line segment `x₀ + t • v` via FTC and IBP. -/
private lemma ray_taylor_second_order (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 2 Ω) (x₀ v : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    Ω (x₀ + θ • v) - (Ω x₀ + θ * inner ℝ (gradient Ω x₀) v) =
      ∫ t in (0 : ℝ)..θ, (θ - t) * hessianQuadForm Ω (x₀ + t • v) v := by
  let φ : ℝ → ℝ := fun t ↦ Ω (x₀ + t • v)
  have hray_cont : Continuous fun t : ℝ ↦ x₀ + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hd1 : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt φ (deriv φ t) t := fun t _ ↦ by
    rw [(hasDerivAt_ray Ω hΩ x₀ v t).deriv]
    exact hasDerivAt_ray Ω hΩ x₀ v t
  have hcont1 : Continuous (deriv φ) := by
    have heq : deriv φ = fun t ↦ inner ℝ (gradient Ω (x₀ + t • v)) v :=
      funext fun t ↦ (hasDerivAt_ray Ω hΩ x₀ v t).deriv
    rw [heq]
    have hgrad_cont : Continuous (gradient Ω) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
    exact Continuous.inner (hgrad_cont.comp hray_cont) continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcont1.intervalIntegrable 0 θ)
  have hd_u : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt (fun s : ℝ ↦ s - θ) 1 t := fun t _ ↦
    (hasDerivAt_id t).sub_const θ
  have hd_v : ∀ t ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (deriv φ) (hessianQuadForm Ω (x₀ + t • v) v) t := fun t _ ↦
    hasDerivAt_deriv_ray Ω hΩ x₀ v t
  have hcont2 : Continuous (fun t : ℝ ↦ hessianQuadForm Ω (x₀ + t • v) v) :=
    (((continuous_second_fderiv Ω hΩ).comp hray_cont).clm_apply continuous_const).clm_apply
      continuous_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_u hd_v
    (continuous_one.intervalIntegrable 0 θ) (hcont2.intervalIntegrable 0 θ)
  simp only [one_mul, sub_self, zero_mul, zero_sub] at hibp
  have hneg_eq : (∫ t in (0 : ℝ)..θ, (t - θ) * hessianQuadForm Ω (x₀ + t • v) v) =
      -(∫ t in (0 : ℝ)..θ, (θ - t) * hessianQuadForm Ω (x₀ + t • v) v) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hd0 : deriv φ 0 = inner ℝ (gradient Ω x₀) v := by
    simpa [φ] using (hasDerivAt_ray Ω hΩ x₀ v 0).deriv
  have hφ0 : φ 0 = Ω x₀ := by simp [φ]
  have hφθ : φ θ = Ω (x₀ + θ • v) := rfl
  rw [← hφθ, ← hφ0, sub_add_eq_sub_sub, ← hftc]
  rw [hneg_eq, hd0] at hibp
  simp only [neg_mul, neg_neg] at hibp
  change (∫ (x : ℝ) in (0 : ℝ)..θ, deriv φ x) - θ * inner ℝ (gradient Ω x₀) v = _
  linarith

/-- Quadratic bound `\eqref{phi_change}` on `|\langle \nabla \Omega(x_1), x_1 - x_2 \rangle|`
when `\Omega(x_1) = \Omega(x_2) = 0`. -/
theorem abs_inner_gradient_sub_le (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 2 Ω) {M₂ : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : Ω x₁ = 0) (hx₂ : Ω x₂ = 0)
    (hhess : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • (x₂ - x₁))‖ ≤ M₂) :
    |inner ℝ (gradient Ω x₁) (x₁ - x₂)| ≤ (M₂ / 2) * ‖x₁ - x₂‖ ^ 2 := by
  let v := x₂ - x₁
  have hray := ray_taylor_second_order Ω hΩ x₁ v 1
  have hx1v : x₁ + (1 : ℝ) • v = x₂ := by simp [v]
  rw [hx1v, hx₁, hx₂, one_mul, zero_sub, zero_add] at hray
  have hinner : inner ℝ (gradient Ω x₁) (x₁ - x₂) = -inner ℝ (gradient Ω x₁) v := by
    have : x₁ - x₂ = -v := by simp [v]
    rw [this, inner_neg_right]
  rw [hinner, abs_neg]
  have hray' : inner ℝ (gradient Ω x₁) v =
      -∫ t in (0 : ℝ)..1, (1 - t) * hessianQuadForm Ω (x₁ + t • v) v :=
    neg_eq_iff_eq_neg.mp hray
  rw [hray', abs_neg]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * hessianQuadForm Ω (x₁ + t • v) v ≤ M₂ * ‖v‖ ^ 2 * (1 - t) := by
    intro t ht
    have hq : hessianQuadForm Ω (x₁ + t • v) v ≤ M₂ * ‖v‖ ^ 2 := by
      refine le_trans (le_abs_self _) ?_
      simp only [hessianQuadForm, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v) v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v)‖ * ‖v‖) * ‖v‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v)‖ * ‖v‖ ^ 2 := by ring
        _ ≤ M₂ * ‖v‖ ^ 2 := by gcongr; exact hhess t ht
    calc (1 - t) * hessianQuadForm Ω (x₁ + t • v) v
        ≤ (1 - t) * (M₂ * ‖v‖ ^ 2) := by gcongr; linarith [ht.2]
      _ = M₂ * ‖v‖ ^ 2 * (1 - t) := by ring
  have hbound_neg : ∀ t ∈ Icc (0 : ℝ) 1,
      -(M₂ * ‖v‖ ^ 2 * (1 - t)) ≤ (1 - t) * hessianQuadForm Ω (x₁ + t • v) v := by
    intro t ht
    have hq : -(M₂ * ‖v‖ ^ 2) ≤ hessianQuadForm Ω (x₁ + t • v) v := by
      refine neg_le.mp (le_trans (neg_le_abs _) ?_)
      simp only [hessianQuadForm, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v) v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v)‖ * ‖v‖) * ‖v‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ Ω) (x₁ + t • v)‖ * ‖v‖ ^ 2 := by ring
        _ ≤ M₂ * ‖v‖ ^ 2 := by gcongr; exact hhess t ht
    calc -(M₂ * ‖v‖ ^ 2 * (1 - t))
        = (1 - t) * (-(M₂ * ‖v‖ ^ 2)) := by ring
      _ ≤ (1 - t) * hessianQuadForm Ω (x₁ + t • v) v := by gcongr; linarith [ht.2]
  have hray_cont : Continuous fun t : ℝ ↦ x₁ + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint_cont : Continuous fun t : ℝ ↦ (1 - t) * hessianQuadForm Ω (x₁ + t • v) v :=
    (continuous_const.sub continuous_id).mul
      ((((continuous_second_fderiv Ω hΩ).comp hray_cont).clm_apply continuous_const).clm_apply
        continuous_const)
  have hconst_cont : Continuous fun t : ℝ ↦ M₂ * ‖v‖ ^ 2 * (1 - t) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have h12 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    have hlin : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s - s * s / 2) (1 - t) t := fun t _ ↦ by
      convert (hasDerivAt_id t).sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2) using 1
      · ext s
        simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlin
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable 0 1)]
    norm_num
  have hupper : ∫ t in (0 : ℝ)..1, (1 - t) * hessianQuadForm Ω (x₁ + t • v) v ≤
      (M₂ / 2) * ‖x₁ - x₂‖ ^ 2 := by
    calc ∫ t in (0 : ℝ)..1, (1 - t) * hessianQuadForm Ω (x₁ + t • v) v
        ≤ ∫ t in (0 : ℝ)..1, M₂ * ‖v‖ ^ 2 * (1 - t) :=
          intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hint_cont.intervalIntegrable 0 1) (hconst_cont.intervalIntegrable 0 1) hbound
      _ = M₂ * ‖v‖ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) := intervalIntegral.integral_const_mul _ _
      _ = (M₂ / 2) * ‖x₁ - x₂‖ ^ 2 := by rw [h12, norm_sub_rev x₂ x₁]; ring
  have hlower : -((M₂ / 2) * ‖x₁ - x₂‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * hessianQuadForm Ω (x₁ + t • v) v := by
    calc -((M₂ / 2) * ‖x₁ - x₂‖ ^ 2)
        = ∫ t in (0 : ℝ)..1, -(M₂ * ‖v‖ ^ 2 * (1 - t)) := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h12,
            norm_sub_rev x₂ x₁]
          ring
      _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * hessianQuadForm Ω (x₁ + t • v) v :=
          intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hconst_cont.neg.intervalIntegrable 0 1) (hint_cont.intervalIntegrable 0 1) hbound_neg
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Lemma 2.1 (`\label{unique_param}`, first claim)**: For any bounded set
`D \subset \mathbb{R}^d` and `C^2` function `\Omega`, there exists `\Theta_0 > 0` such that for all
`0 < \Theta < \Theta_0`, `\pi(x_\xi, \theta) = x_\xi + \theta \nabla \Omega(x_\xi)` is injective on
`\Sigma_0 \times (-\Theta, \Theta)`. -/
theorem normalParamMap_injOn {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 2 Ω) :
    ∃ Θ₀ > 0, ∀ Θ ∈ Ioo 0 Θ₀,
      Set.InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ) := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R₁ := max R 1
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁) :=
    isCompact_closedBall 0 R₁
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ Ω))
    (continuous_second_fderiv Ω hΩ).continuousOn
  have hM₂_nonneg : 0 ≤ M₂ :=
    le_trans (norm_nonneg _) (hM₂ 0 (Metric.mem_closedBall_self (by positivity)))
  refine ⟨(M₂ + 1)⁻¹, inv_pos.mpr (by positivity), fun Θ hΘ p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
  rcases hp₁ with ⟨hx₁, hθ₁⟩
  rcases hp₂ with ⟨hx₂, hθ₂⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      p₁.1 + t • (p₂.1 - p₁.1) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ := by
    intro t ht
    have hx₁B : p₁.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ :=
      Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx₁.1)
    have hx₂B : p₂.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ :=
      Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx₂.1)
    have hconv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).starConvex hx₁B hx₂B
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq_pt : p₁.1 + t • (p₂.1 - p₁.1) = (1 - t) • p₁.1 + t • p₂.1 := by module
    rw [heq_pt]
    exact hconv
  have hb1 := abs_inner_gradient_sub_le Ω hΩ hx₁.2.1 hx₂.2.1
    fun t ht ↦ hM₂ _ (hseg t ht)
  have hb2 := abs_inner_gradient_sub_le Ω hΩ hx₂.2.1 hx₁.2.1
    fun t ht ↦ by
      have hseg' : p₂.1 + t • (p₁.1 - p₂.1) = p₁.1 + (1 - t) • (p₂.1 - p₁.1) := by module
      rw [hseg']
      exact hM₂ _ (hseg (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩)
  have hdiff : p₁.1 - p₂.1 = p₂.2 • normalVec Ω p₂.1 - p₁.2 • normalVec Ω p₁.1 := by
    have h0 : p₁.1 + p₁.2 • normalVec Ω p₁.1 = p₂.1 + p₂.2 • normalVec Ω p₂.1 := heq
    calc p₁.1 - p₂.1 = (p₁.1 + p₁.2 • normalVec Ω p₁.1) - p₂.1 - p₁.2 • normalVec Ω p₁.1 := by abel
      _ = (p₂.1 + p₂.2 • normalVec Ω p₂.1) - p₂.1 - p₁.2 • normalVec Ω p₁.1 := by rw [h0]
      _ = p₂.2 • normalVec Ω p₂.1 - p₁.2 • normalVec Ω p₁.1 := by abel
  have hsq : ‖p₁.1 - p₂.1‖ ^ 2 ≤ M₂ * Θ * ‖p₁.1 - p₂.1‖ ^ 2 := by
    calc ‖p₁.1 - p₂.1‖ ^ 2
        = inner ℝ (p₁.1 - p₂.1) (p₁.1 - p₂.1) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (p₂.2 • normalVec Ω p₂.1 - p₁.2 • normalVec Ω p₁.1) (p₁.1 - p₂.1) := by rw [hdiff]
      _ = p₂.2 * inner ℝ (gradient Ω p₂.1) (p₁.1 - p₂.1) -
            p₁.2 * inner ℝ (gradient Ω p₁.1) (p₁.1 - p₂.1) := by
          rw [inner_sub_left, inner_smul_left, inner_smul_left]
          simp [normalVec]
      _ ≤ |p₂.2 * inner ℝ (gradient Ω p₂.1) (p₁.1 - p₂.1) -
            p₁.2 * inner ℝ (gradient Ω p₁.1) (p₁.1 - p₂.1)| := le_abs_self _
      _ ≤ |p₂.2| * |inner ℝ (gradient Ω p₂.1) (p₁.1 - p₂.1)| +
            |p₁.2| * |inner ℝ (gradient Ω p₁.1) (p₁.1 - p₂.1)| := by
          calc _ ≤ |p₂.2 * inner ℝ (gradient Ω p₂.1) (p₁.1 - p₂.1)| +
                    |p₁.2 * inner ℝ (gradient Ω p₁.1) (p₁.1 - p₂.1)| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ Θ * ((M₂ / 2) * ‖p₁.1 - p₂.1‖ ^ 2) + Θ * ((M₂ / 2) * ‖p₁.1 - p₂.1‖ ^ 2) := by
          have hθ1_abs : |p₁.2| ≤ Θ := abs_le.mpr ⟨hθ₁.1.le, hθ₁.2.le⟩
          have hθ2_abs : |p₂.2| ≤ Θ := abs_le.mpr ⟨hθ₂.1.le, hθ₂.2.le⟩
          have hneg : inner ℝ (gradient Ω p₂.1) (p₁.1 - p₂.1) =
              -inner ℝ (gradient Ω p₂.1) (p₂.1 - p₁.1) := by
            rw [← inner_neg_right, neg_sub]
          have hb2' : |inner ℝ (gradient Ω p₂.1) (p₁.1 - p₂.1)| ≤ (M₂ / 2) * ‖p₁.1 - p₂.1‖ ^ 2 := by
            rw [hneg, abs_neg, ← norm_sub_rev p₂.1 p₁.1]
            exact hb2
          have hΘ0 : 0 ≤ Θ := hΘ.1.le
          gcongr
      _ = M₂ * Θ * ‖p₁.1 - p₂.1‖ ^ 2 := by ring
  have hMΘ : M₂ * Θ < 1 := by
    calc M₂ * Θ ≤ M₂ * (M₂ + 1)⁻¹ := mul_le_mul_of_nonneg_left hΘ.2.le hM₂_nonneg
      _ < 1 := by
          rw [mul_inv_lt_iff₀ (by linarith : (0 : ℝ) < M₂ + 1)]
          linarith
  have hx_eq : p₁.1 = p₂.1 := by
    by_contra hne_x
    have hpos : 0 < ‖p₁.1 - p₂.1‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne_x)
    linarith [mul_lt_mul_of_pos_right hMΘ hpos]
  have hθ_eq : p₁.2 = p₂.2 := by
    have hsmul : (p₁.2 - p₂.2) • normalVec Ω p₁.1 = 0 := by
      have h0 : p₁.1 + p₁.2 • normalVec Ω p₁.1 = p₁.1 + p₂.2 • normalVec Ω p₁.1 := by
        simpa [normalParamMap, hx_eq] using heq
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_left_cancel h0)
    rcases smul_eq_zero.mp hsmul with hsub | hN0
    · exact sub_eq_zero.mp hsub
    · exact absurd hN0 hx₁.2.2
  exact Prod.ext hx_eq hθ_eq

/-- **Lemma 2.1**: Exact Taylor factorization
`\Omega(\pi(x_0, \theta)) = \theta \|N_0\|^2 h_\xi(\theta)` for `x_0` with `\Omega(x_0) = 0`. -/
theorem omega_eq_mul_normalParamFactor (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 2 Ω) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : Ω x₀ = 0) (θ : ℝ) :
    Ω (normalParamMap Ω (x₀, θ)) =
      θ * ‖normalVec Ω x₀‖ ^ 2 * normalParamFactor Ω x₀ θ := by
  by_cases hN : normalVec Ω x₀ = 0
  · simp [normalParamMap, hN, hx₀]
  have hN_pos : 0 < ‖normalVec Ω x₀‖ := norm_pos_iff.mpr hN
  have hray := ray_taylor_second_order Ω hΩ x₀ (normalVec Ω x₀) θ
  rw [hx₀, zero_add] at hray
  have hinner : inner ℝ (gradient Ω x₀) (normalVec Ω x₀) = ‖normalVec Ω x₀‖ ^ 2 := by
    simp [normalVec]
  rw [hinner] at hray
  have hchange : ∫ t in (0 : ℝ)..θ, (θ - t) * hessianQuadForm Ω (x₀ + t • normalVec Ω x₀)
      (normalVec Ω x₀) =
      θ ^ 2 * ‖normalVec Ω x₀‖ ^ 2 * ∫ s in (0 : ℝ)..1,
        hessianQuadForm Ω (x₀ + (s * θ) • normalVec Ω x₀) (unitNormalVec Ω x₀) * (1 - s) := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_right
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ↦ (θ - t) * hessianQuadForm Ω (x₀ + t • normalVec Ω x₀) (normalVec Ω x₀)) θ
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [← hcomp]
    have hint_eq : ∫ x in (0 : ℝ)..1,
        (θ - x * θ) * hessianQuadForm Ω (x₀ + (x * θ) • normalVec Ω x₀) (normalVec Ω x₀) =
        θ * ‖normalVec Ω x₀‖ ^ 2 * ∫ s in (0 : ℝ)..1,
          hessianQuadForm Ω (x₀ + (s * θ) • normalVec Ω x₀) (unitNormalVec Ω x₀) * (1 - s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hquad : hessianQuadForm Ω (x₀ + (s * θ) • normalVec Ω x₀) (normalVec Ω x₀) =
          ‖normalVec Ω x₀‖ ^ 2 *
            hessianQuadForm Ω (x₀ + (s * θ) • normalVec Ω x₀) (unitNormalVec Ω x₀) := by
        simp only [hessianQuadForm, unitNormalVec, map_smul, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        have hinv : ‖normalVec Ω x₀‖ ^ 2 * (‖normalVec Ω x₀‖⁻¹ * ‖normalVec Ω x₀‖⁻¹) = 1 := by
          field_simp [hN_pos.ne']
        calc fderiv ℝ (fderiv ℝ Ω) (x₀ + (s * θ) • normalVec Ω x₀) (normalVec Ω x₀)
                (normalVec Ω x₀)
            = 1 * fderiv ℝ (fderiv ℝ Ω) (x₀ + (s * θ) • normalVec Ω x₀) (normalVec Ω x₀)
                (normalVec Ω x₀) := by ring
          _ = _ := by rw [← hinv]; ring
      rw [hquad]
      ring
    rw [hint_eq]
    ring
  rw [normalParamMap, normalParamFactor, sub_eq_iff_eq_add.mp hray, hchange]
  ring

/-- Auxiliary parametric family for `normalParamFactor` with decoupled unit direction `u`. -/
private def paramFactorFamily (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  1 + p.2.2 * ∫ s in (0 : ℝ)..1,
    hessianQuadForm Ω (p.1 + (s * p.2.2) • gradient Ω p.1) p.2.1 * (1 - s)

private lemma contDiff_paramFactorFamily (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 5 Ω) :
    ContDiff ℝ 3 (paramFactorFamily Ω) := by
  have hgrad : ContDiff ℝ 3 (gradient Ω) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      ((hΩ.fderiv_right (by norm_cast : (4 : WithTop ℕ∞) + 1 ≤ 5)).of_le (by decide))
  have hhess : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ Ω)) := by
    have h1 : ContDiff ℝ 4 (fderiv ℝ Ω) :=
      hΩ.fderiv_right (by norm_cast : (4 : WithTop ℕ∞) + 1 ≤ 5)
    exact h1.fderiv_right (by norm_cast : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hint : ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ s in (0 : ℝ)..1,
        hessianQuadForm Ω (p.1 + (s * p.2.2) • gradient Ω p.1) p.2.1 * (1 - s)) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContDiff.parametric_integral (k := Icc (0 : ℝ) 1) isCompact_Icc
      (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := (1 : ℝ))) (by simp) ?_
    have hmap : ContDiff ℝ 3
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          q.1.1 + (q.2 * q.1.2.2) • gradient Ω q.1.1) :=
      (contDiff_fst.comp contDiff_fst).add
        ((contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).smul
          (hgrad.comp (contDiff_fst.comp contDiff_fst)))
    have hclm1 : ContDiff ℝ 3
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          fderiv ℝ (fderiv ℝ Ω) (q.1.1 + (q.2 * q.1.2.2) • gradient Ω q.1.1) q.1.2.1) :=
      (hhess.comp hmap).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    have hclm2 : ContDiff ℝ 3
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          hessianQuadForm Ω (q.1.1 + (q.2 * q.1.2.2) • gradient Ω q.1.1) q.1.2.1) :=
      hclm1.clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    exact hclm2.mul (contDiff_const.sub contDiff_snd)
  exact contDiff_const.add ((contDiff_snd.comp contDiff_snd).mul hint)

private def paramFactorFamilyIterDeriv (Ω : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) : ℝ :=
  iteratedDeriv k (fun θ' ↦ paramFactorFamily Ω (q.1.1, q.1.2, θ')) q.2

private lemma continuous_partial_iteratedDeriv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) {F : X × ℝ → ℝ}, ContDiff ℝ k F →
      Continuous (fun q : X × ℝ ↦ iteratedDeriv k (fun θ' ↦ F (q.1, θ')) q.2)
  | 0, F, hF => by
      simpa using hF.continuous
  | k + 1, F, hF => by
      let D₁F : X × ℝ → ℝ := fun q ↦ fderiv ℝ F q (0, 1)
      have hD₁F : ContDiff ℝ k D₁F :=
        ((hF.fderiv_right (by norm_cast : (k : WithTop ℕ∞) + 1 ≤ k + 1)).clm_apply contDiff_const)
      have hstep : ∀ q : X × ℝ,
          iteratedDeriv (k + 1) (fun θ' ↦ F (q.1, θ')) q.2 =
            iteratedDeriv k (fun θ' ↦ D₁F (q.1, θ')) q.2 := by
        intro q
        rw [iteratedDeriv_succ']
        congr 1
        ext θ'
        have hd1 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) ((0 : X), (1 : ℝ)) θ' :=
          (hasDerivAt_const θ' q.1).prodMk (hasDerivAt_id θ')
        have hd2 := ((hF.differentiable (by norm_cast)).differentiableAt
          (x := (q.1, θ'))).hasFDerivAt.comp_hasDerivAt θ' hd1
        exact hd2.deriv
      simp_rw [hstep]
      exact continuous_partial_iteratedDeriv k hD₁F

private lemma continuous_paramFactorFamilyIterDeriv (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 5 Ω) (k : ℕ) (hk : k ≤ 3) :
    Continuous (paramFactorFamilyIterDeriv Ω k) := by
  have hjoint : ContDiff ℝ k (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
      paramFactorFamily Ω (q.1.1, q.1.2, q.2)) :=
    ((contDiff_paramFactorFamily Ω hΩ).of_le (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ 3)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  exact continuous_partial_iteratedDeriv k hjoint

private lemma exists_paramFactorFamilyIterDeriv_bound (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 5 Ω) (R₁ : ℝ) (k : ℕ) (hk : k ≤ 3) :
    ∃ M : ℝ, ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ θ ∈ Icc (-1 : ℝ) 1,
      |paramFactorFamilyIterDeriv Ω k ((x₀, u), θ)| ≤ M := by
  have hK : IsCompact
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ×ˢ Icc (-1 : ℝ) 1) :=
    ((isCompact_closedBall 0 R₁).prod (isCompact_closedBall 0 1)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_paramFactorFamilyIterDeriv Ω hΩ k hk).continuousOn
  exact ⟨M, fun x₀ hx₀ u hu θ hθ ↦ hM ((x₀, u), θ) ⟨⟨hx₀, hu⟩, hθ⟩⟩

private lemma abs_paramFactorFamily_sub_one_le (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 5 Ω) (x₀ u : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : ∀ t ∈ Icc (-1 : ℝ) 1, |paramFactorFamilyIterDeriv Ω 1 ((x₀, u), t)| ≤ C)
    {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    |paramFactorFamily Ω (x₀, u, θ) - 1| ≤ C * |θ| := by
  have hg_cd : ContDiff ℝ 3 (fun t : ℝ ↦ paramFactorFamily Ω (x₀, u, t)) :=
    (contDiff_paramFactorFamily Ω hΩ).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h0 : paramFactorFamily Ω (x₀, u, 0) = 1 := by simp [paramFactorFamily]
  have hftc : paramFactorFamily Ω (x₀, u, θ) - 1 =
      ∫ t in (0 : ℝ)..θ, deriv (fun s : ℝ ↦ paramFactorFamily Ω (x₀, u, s)) t := by
    rw [← h0]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ paramFactorFamily Ω (x₀, u, t)) (fun t _ ↦ ?_)
      ((hg_cd.continuous_deriv (by decide)).intervalIntegrable 0 θ)).symm
    exact ((hg_cd.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := deriv (fun s : ℝ ↦ paramFactorFamily Ω (x₀, u, s)))
    (a := (0 : ℝ)) (b := θ) (C := C) fun t ht ↦ by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one]
      have ht1 : t ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_uIoc] at ht
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact ⟨by linarith, by linarith [hθ.2]⟩
        · exact ⟨by linarith [hθ.1], by linarith⟩
      exact hC t ht1
  rw [Real.norm_eq_abs, sub_zero, ← hftc] at hint_norm
  exact hint_norm

/-- **Lemma 2.1 (`C^3`-regularity)**: When `\Omega \in C^5`, the factor `h_\xi(\theta)` is `C^3`. -/
theorem normalParamFactor_contDiff {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 3 (normalParamFactor Ω x₀) := by
  have heq : normalParamFactor Ω x₀ =
      fun θ ↦ paramFactorFamily Ω (x₀, unitNormalVec Ω x₀, θ) := rfl
  rw [heq]
  exact (contDiff_paramFactorFamily Ω hΩ).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- **Lemma 2.1**: Uniform deviation and `C^3` derivative bounds
`|h_\xi(\theta) - 1| \leq C |\theta|` and `|h_\xi^{(k)}(\theta)| \leq C` for `k = 1, 2, 3`
uniformly in `x_0 \in D` and `\theta \in (-1, 1)`. -/
theorem normalParamFactor_bounds {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ C ≥ (1 : ℝ), ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-1 : ℝ) 1,
      |normalParamFactor Ω x₀ θ - 1| ≤ C * |θ| ∧
      ∀ k ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv k (normalParamFactor Ω x₀) θ| ≤ C := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R₁ := max R 1
  obtain ⟨M₁, hM₁⟩ := exists_paramFactorFamilyIterDeriv_bound Ω hΩ R₁ 1 (by decide)
  obtain ⟨M₂, hM₂⟩ := exists_paramFactorFamilyIterDeriv_bound Ω hΩ R₁ 2 (by decide)
  obtain ⟨M₃, hM₃⟩ := exists_paramFactorFamilyIterDeriv_bound Ω hΩ R₁ 3 (by decide)
  let C := max (max M₁ M₂) (max M₃ 1)
  have hC1 : (1 : ℝ) ≤ C := le_trans (le_max_right M₃ 1) (le_max_right _ _)
  refine ⟨C, hC1, fun x₀ hx₀ θ hθ ↦ ?_⟩
  have hx₀K : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ :=
    Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx₀)
  have huK : unitNormalVec Ω x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, unitNormalVec, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm]
    by_cases hN : normalVec Ω x₀ = 0
    · simp [hN]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN)]
  refine ⟨?_, ?_⟩
  · refine abs_paramFactorFamily_sub_one_le Ω hΩ x₀ (unitNormalVec Ω x₀) (fun t ht ↦ ?_) hθ
    exact le_trans (hM₁ x₀ hx₀K _ huK t ht) (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact le_trans (hM₁ x₀ hx₀K _ huK θ ⟨hθ.1.le, hθ.2.le⟩)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (hM₂ x₀ hx₀K _ huK θ ⟨hθ.1.le, hθ.2.le⟩)
        (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (hM₃ x₀ hx₀K _ huK θ ⟨hθ.1.le, hθ.2.le⟩)
        (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Strict monotonicity and boundary separation of the rescaled normal coordinate
`u = S_\xi(\theta) = \theta h_\xi(\theta)` (`Section 3.2`). -/
theorem normalParamRescale_strictMonoOn {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ Θ₁ ∈ Ioo (0 : ℝ) 1, ∀ Θ ∈ Ioo 0 Θ₁, ∀ x₀ ∈ D,
      StrictMonoOn (normalParamRescale Ω x₀) (Icc (-Θ) Θ) ∧
      normalParamRescale Ω x₀ (-Θ) ≤ -Θ / 2 ∧
      Θ / 2 ≤ normalParamRescale Ω x₀ Θ := by
  obtain ⟨C, hC1, hbounds⟩ := normalParamFactor_bounds hD hΩ
  have hC : 0 < C := by linarith
  have h4C1 : 1 < 4 * C := by linarith
  refine ⟨(4 * C)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h4C1⟩,
    fun Θ hΘ x₀ hx₀ ↦ ?_⟩
  have hΘ1 : Θ < 1 := lt_trans hΘ.2 (inv_lt_one_of_one_lt₀ h4C1)
  have hderiv_pos : ∀ θ ∈ Ioo (-Θ) Θ, 0 < deriv (normalParamRescale Ω x₀) θ := by
    intro θ hθ
    have hθ1 : θ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    obtain ⟨hdev, hder⟩ := hbounds x₀ hx₀ θ hθ1
    have hcd_h := normalParamFactor_contDiff hΩ x₀
    have hd_S : deriv (normalParamRescale Ω x₀) θ =
        normalParamFactor Ω x₀ θ + θ * deriv (normalParamFactor Ω x₀) θ := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * normalParamFactor Ω x₀ t)
          (1 * normalParamFactor Ω x₀ θ + θ * deriv (normalParamFactor Ω x₀) θ) θ :=
        (hasDerivAt_id θ).mul
          (((hcd_h.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
      change deriv (fun t : ℝ ↦ t * normalParamFactor Ω x₀ t) θ = _
      simpa using hd1.deriv
    rw [hd_S]
    have h1 : 1 - C * |θ| ≤ normalParamFactor Ω x₀ θ := by linarith [(abs_le.mp hdev).1]
    have h2 : |θ * deriv (normalParamFactor Ω x₀) θ| ≤ |θ| * C := by
      rw [abs_mul]
      gcongr
      simpa [iteratedDeriv_one] using hder 1 (by simp)
    have h3 : -(C * |θ|) ≤ θ * deriv (normalParamFactor Ω x₀) θ := by
      linarith [(abs_le.mp h2).1]
    have hθ_abs : |θ| < (4 * C)⁻¹ := by
      rw [abs_lt]
      exact ⟨by linarith [hθ.1, hΘ.2], by linarith [hθ.2, hΘ.2]⟩
    have hCθ : C * |θ| < 1 / 4 := by
      calc C * |θ| < C * (4 * C)⁻¹ := mul_lt_mul_of_pos_left hθ_abs hC
        _ = 1 / 4 := by field_simp [hC.ne']
    linarith
  have hmono : StrictMonoOn (normalParamRescale Ω x₀) (Icc (-Θ) Θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-Θ) Θ) ?_ ?_
    · exact (contDiff_id.mul (normalParamFactor_contDiff hΩ x₀)).continuous.continuousOn
    · intro θ hθ
      rw [interior_Icc] at hθ
      exact hderiv_pos θ hθ
  have hΘ_half : Θ / 2 ≤ normalParamRescale Ω x₀ Θ := by
    obtain ⟨hdev, _⟩ := hbounds x₀ hx₀ Θ ⟨by linarith [hΘ.1], hΘ1⟩
    have h1 : 1 / 2 ≤ normalParamFactor Ω x₀ Θ := by
      have hCΘ : C * |Θ| ≤ 1 / 4 := by
        rw [abs_of_pos hΘ.1]
        calc C * Θ ≤ C * (4 * C)⁻¹ := by gcongr; exact hΘ.2.le
          _ = 1 / 4 := by field_simp [hC.ne']
      linarith [(abs_le.mp hdev).1]
    simp only [normalParamRescale]
    nlinarith [hΘ.1]
  have hnegΘ_half : normalParamRescale Ω x₀ (-Θ) ≤ -Θ / 2 := by
    obtain ⟨hdev, _⟩ := hbounds x₀ hx₀ (-Θ) ⟨by linarith [hΘ1], by linarith [hΘ.1]⟩
    have h1 : 1 / 2 ≤ normalParamFactor Ω x₀ (-Θ) := by
      have hCΘ : C * |-Θ| ≤ 1 / 4 := by
        rw [abs_neg, abs_of_pos hΘ.1]
        calc C * Θ ≤ C * (4 * C)⁻¹ := by gcongr; exact hΘ.2.le
          _ = 1 / 4 := by field_simp [hC.ne']
      linarith [(abs_le.mp hdev).1]
    simp only [normalParamRescale]
    nlinarith [hΘ.1]
  exact ⟨hmono, hnegΘ_half, hΘ_half⟩

end LineCalculus

end Papers.arxiv_2509_21604
