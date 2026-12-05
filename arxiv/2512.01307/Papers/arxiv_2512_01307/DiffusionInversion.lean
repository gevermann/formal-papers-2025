module

public import PaperLib.Analysis.EllipticPDE.HarmonicLiouville
public import Papers.arxiv_2512_01307.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diffusion Inversion for Stochastic Differential Equations

This module formalizes Section 3.2 (`\label{sec3}`, lines 494–704) of Hongyu Liu and Zhihui Liu,
*Inversions of stochastic processes from ergodic measures of Nonlinear SDEs* (`arXiv:2512.01307`),
*J. Inverse Ill-Posed Probl.* 34 (2026), no. 2, 321–332:

* **Theorem 3.4 (`\label{tm-s}`)**: One-dimensional diffusion gauge equivalence
  `diffusion_inversion_gauge_1d` (`\eqref{inv-s}`) and bijectivity in the additive-noise regime
  `additive_diffusion_inversion_1d`.
* **Theorem 3.5 (`\label{tm-s-i}`)**: Explicit multiplicative-noise non-uniqueness example
  `multiplicative_diffusion_nonuniqueness_1d` sharing the Cauchy stationary density
  `π⁻¹ (1 + x^2)⁻¹`, together with `erratum_ex1_coercivity_counterexample` refuting the paper's
  claim (`SIP-20251201.tex`, line 605) that `(b, σ₁)` satisfies the coercivity condition
  `\eqref{coe-}` of Example 3.1.
* **Theorem 3.6 (`\label{tm-lan-s}`)**: Multi-dimensional Langevin diffusion inversion formula
  `langevin_diffusion_formula` (`\eqref{beta-p}`), stability ratio `langevin_diffusion_ratio`
  (`\eqref{sta-beta}`), and injectivity `langevin_diffusion_injective`.
* **Theorem 3.7 (`\label{tm-s+}`)**: Multi-dimensional non-gradient additive diffusion
  injectivity `additive_diffusion_inversion_multiD` (via Liouville's theorem
  `Analysis.EllipticPDE.not_exists_pos_integrable_harmonic`), explicit formula
  `additive_diffusion_inversion_formula_multiD` (`\eqref{beta-p+}`), and stability ratio
  `additive_diffusion_inversion_ratio_multiD` (`\eqref{sta-beta+}`).

## Source correspondence

`SIP-20251201.tex` (`arXiv:2512.01307v1`), Section 3.2
(lines 494–704).

## Formalization notes

See `README.md#formalization-notes`:
* Item 2 (`SIP-20251201.tex`, line 605): for `b(x) = -2x/(1+x^2)` and `σ₁(x) = √(2(2+x^2))`,
  `2 b(x) x + σ₁(x)^2 ≥ 2 x^2`, so the coercivity condition Eq. (3.22) fails for every
  `L₁ ∈ ℝ` and `L₂ > 0`.
* Item 4 (Theorem 3.7, Eq. (3.19)): solving `(β / 2) Δp - ∇·(bp) = 0` (Eq. (3.18)) yields
  `β = 2 ∇·(bp) / Δp`, restoring the factor of `2` omitted in Eq. (3.19).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2512_01307

/-! ### Private bridges and calculus helpers -/

private lemma euclideanMeasure_eq_euclideanVolume (d : ℕ) :
    euclideanMeasure d = Analysis.EllipticPDE.euclideanVolume d := by
  rw [euclideanMeasure_def, Analysis.EllipticPDE.euclideanVolume_def]

private lemma euclidPartial_eq_coordPartial {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial u i x = Analysis.EllipticPDE.coordPartial u i x := by
  rw [euclidPartial_def, Analysis.EllipticPDE.coordPartial_def]

private lemma euclidLaplacian_eq_laplacianEuclidean {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian u x = Analysis.EllipticPDE.laplacianEuclidean u x := by
  have hinner : ∀ i : Fin d, euclidPartial u i = Analysis.EllipticPDE.coordPartial u i :=
    fun i ↦ funext (euclidPartial_eq_coordPartial u i)
  simp only [euclidLaplacian_def, Analysis.EllipticPDE.laplacianEuclidean_def, hinner,
    euclidPartial_eq_coordPartial]

private lemma const_of_deriv_eq_zero {g : ℝ → ℝ}
    (hd : Differentiable ℝ g) (hz : ∀ x : ℝ, deriv g x = 0) (x y : ℝ) :
    g x = g y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      hd.continuous.continuousOn (fun z _ ↦ (hd z).hasDerivAt)
    rw [hz c] at hc
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub0 : g y - g x = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
      hd.continuous.continuousOn (fun z _ ↦ (hd z).hasDerivAt)
    rw [hz c] at hc
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hsub0 : g x - g y = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

private lemma gibbsDensity1D_eq_iff {b D₁ U₁ D₂ U₂ : ℝ → ℝ}
    (h₁ : IsIntegrableSpeedMeasure1D b D₁ U₁)
    (h₂ : IsIntegrableSpeedMeasure1D b D₂ U₂) :
    gibbsDensity1D D₁ U₁ = gibbsDensity1D D₂ U₂ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp (U₁ x) / D₁ x = C * (Real.exp (U₂ x) / D₂ x) := by
  have hZ₁ : 0 < ∫ y : ℝ, Real.exp (U₁ y) / D₁ y := speedMeasure_integral_pos h₁
  have hZ₂ : 0 < ∫ y : ℝ, Real.exp (U₂ y) / D₂ y := speedMeasure_integral_pos h₂
  constructor
  · intro heq
    refine ⟨(∫ y : ℝ, Real.exp (U₁ y) / D₁ y) / (∫ y : ℝ, Real.exp (U₂ y) / D₂ y),
      div_pos hZ₁ hZ₂, fun x ↦ ?_⟩
    have hx := congrFun heq x
    simp only [gibbsDensity1D_def] at hx
    have h1 : Real.exp (U₁ x) / D₁ x =
        ((Real.exp (U₂ x) / D₂ x) / (∫ y : ℝ, Real.exp (U₂ y) / D₂ y)) *
          (∫ y : ℝ, Real.exp (U₁ y) / D₁ y) :=
      (div_eq_iff hZ₁.ne').mp hx
    rw [h1]
    ring
  · rintro ⟨C, hC, hratio⟩
    ext x
    simp only [gibbsDensity1D_def]
    have hfn : (fun y : ℝ ↦ Real.exp (U₁ y) / D₁ y) =
        fun y ↦ C * (Real.exp (U₂ y) / D₂ y) := funext hratio
    rw [hfn, integral_const_mul, hratio x, mul_div_mul_left _ _ hC.ne']

/-! ### Theorem 3.4: 1D diffusion inversion and gauge equivalence -/

/-- **Theorem 3.4 (`\label{tm-s}`, `\eqref{inv-s}`)**: For a fixed continuous drift `b` and
strictly positive `C^1` diffusion coefficients `D₁, D₂` with integrable speed measures
`IsIntegrableSpeedMeasure1D b D_k U_k`, the stationary Gibbs densities coincide if and only if
`D₁` and `D₂` satisfy the gauge relation
`D₁(x)/D₂(x) = 1 + (D₁(x₀) - D₂(x₀)) / (D₂(x₀) exp(∫_{x₀}^x b/D₂))`. -/
theorem diffusion_inversion_gauge_1d {b D₁ D₂ U₁ U₂ : ℝ → ℝ}
    (hb : Continuous b) (hD₂ : ContDiff ℝ 1 D₂)
    (h₁ : IsIntegrableSpeedMeasure1D b D₁ U₁)
    (h₂ : IsIntegrableSpeedMeasure1D b D₂ U₂) :
    gibbsDensity1D D₁ U₁ = gibbsDensity1D D₂ U₂ ↔
      ∀ x x₀ : ℝ,
        D₁ x / D₂ x =
          1 + (D₁ x₀ - D₂ x₀) / (D₂ x₀ * Real.exp (∫ y in x₀..x, b y / D₂ y)) := by
  obtain ⟨hD₁_pos, hprim₁, _⟩ := (isIntegrableSpeedMeasure1D_iff _ _ _).mp h₁
  obtain ⟨hD₂_pos, hprim₂, _⟩ := (isIntegrableSpeedMeasure1D_iff _ _ _).mp h₂
  obtain ⟨hU₁_cd, hU₁_deriv⟩ := (hasPrimitive1D_iff _ _).mp hprim₁
  obtain ⟨hU₂_cd, hU₂_deriv⟩ := (hasPrimitive1D_iff _ _).mp hprim₂
  have hdU₁ : Differentiable ℝ U₁ := hU₁_cd.differentiable one_ne_zero
  have hdU₂ : Differentiable ℝ U₂ := hU₂_cd.differentiable one_ne_zero
  have hftc : ∀ x₀ x : ℝ, ∫ y in x₀..x, b y / D₂ y = U₂ x - U₂ x₀ := by
    intro x₀ x
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ by
        have hdy := (hdU₂ y).hasDerivAt
        rwa [hU₂_deriv y] at hdy)
      ((hb.div hD₂.continuous (fun y ↦ (hD₂_pos y).ne')).intervalIntegrable _ _)
  rw [gibbsDensity1D_eq_iff h₁ h₂]
  constructor
  · rintro ⟨C, hC, hratio⟩ x x₀
    rw [hftc x₀ x]
    let h : ℝ → ℝ := fun y ↦ C⁻¹ * Real.exp (U₁ y) - Real.exp (U₂ y)
    have hhd : Differentiable ℝ h :=
      ((hdU₁.exp).const_mul C⁻¹).sub hdU₂.exp
    have hhz : ∀ y : ℝ, deriv h y = 0 := by
      intro y
      have h1 : HasDerivAt (fun z ↦ C⁻¹ * Real.exp (U₁ z))
          (C⁻¹ * (Real.exp (U₁ y) * (b y / D₁ y))) y := by
        have hcomp := (Real.hasDerivAt_exp (U₁ y)).comp y (hdU₁ y).hasDerivAt
        rw [hU₁_deriv y] at hcomp
        exact hcomp.const_mul C⁻¹
      have h2 : HasDerivAt (fun z ↦ Real.exp (U₂ z))
          (Real.exp (U₂ y) * (b y / D₂ y)) y := by
        have hcomp := (Real.hasDerivAt_exp (U₂ y)).comp y (hdU₂ y).hasDerivAt
        rwa [hU₂_deriv y] at hcomp
      have hderiv_h : deriv h y =
          C⁻¹ * (Real.exp (U₁ y) * (b y / D₁ y)) - Real.exp (U₂ y) * (b y / D₂ y) :=
        (h1.sub h2).deriv
      rw [hderiv_h]
      have hy := hratio y
      have hD₁y : D₁ y ≠ 0 := (hD₁_pos y).ne'
      have hD₂y : D₂ y ≠ 0 := (hD₂_pos y).ne'
      have hCne : C ≠ 0 := hC.ne'
      calc
        C⁻¹ * (Real.exp (U₁ y) * (b y / D₁ y)) - Real.exp (U₂ y) * (b y / D₂ y)
          = b y * (C⁻¹ * (Real.exp (U₁ y) / D₁ y) - Real.exp (U₂ y) / D₂ y) := by ring
        _ = b y * (C⁻¹ * (C * (Real.exp (U₂ y) / D₂ y)) - Real.exp (U₂ y) / D₂ y) := by rw [hy]
        _ = 0 := by field_simp; ring
    have hxx₀ : h x = h x₀ := const_of_deriv_eq_zero hhd hhz x x₀
    dsimp only [h] at hxx₀
    have hD_ratio : ∀ y : ℝ, D₁ y / D₂ y = C⁻¹ * Real.exp (U₁ y) / Real.exp (U₂ y) := by
      intro y
      have hy := hratio y
      have hD₁y : 0 < D₁ y := hD₁_pos y
      have hD₂y : 0 < D₂ y := hD₂_pos y
      have he₂ : 0 < Real.exp (U₂ y) := Real.exp_pos _
      rw [div_eq_div_iff hD₂y.ne' he₂.ne']
      calc
        D₁ y * Real.exp (U₂ y) = D₂ y * (C⁻¹ * (C * (Real.exp (U₂ y) / D₂ y))) * D₁ y := by
          field_simp
        _ = D₂ y * (C⁻¹ * (Real.exp (U₁ y) / D₁ y)) * D₁ y := by rw [← hy]
        _ = C⁻¹ * Real.exp (U₁ y) * D₂ y := by field_simp
    have hexp_sub : Real.exp (U₂ x - U₂ x₀) = Real.exp (U₂ x) / Real.exp (U₂ x₀) :=
      Real.exp_sub (U₂ x) (U₂ x₀)
    have hD₂x₀ : D₂ x₀ ≠ 0 := (hD₂_pos x₀).ne'
    have he₂x : Real.exp (U₂ x) ≠ 0 := Real.exp_ne_zero _
    have he₂x₀ : Real.exp (U₂ x₀) ≠ 0 := Real.exp_ne_zero _
    rw [hD_ratio x, hexp_sub]
    have hx₀_id : C⁻¹ * Real.exp (U₁ x₀) - Real.exp (U₂ x₀) =
        (D₁ x₀ / D₂ x₀ - 1) * Real.exp (U₂ x₀) := by
      rw [hD_ratio x₀]
      field_simp
    calc
      C⁻¹ * Real.exp (U₁ x) / Real.exp (U₂ x)
        = 1 + (C⁻¹ * Real.exp (U₁ x) - Real.exp (U₂ x)) / Real.exp (U₂ x) := by
            field_simp; ring
      _ = 1 + (C⁻¹ * Real.exp (U₁ x₀) - Real.exp (U₂ x₀)) / Real.exp (U₂ x) := by rw [hxx₀]
      _ = 1 + ((D₁ x₀ / D₂ x₀ - 1) * Real.exp (U₂ x₀)) / Real.exp (U₂ x) := by rw [hx₀_id]
      _ = 1 + (D₁ x₀ - D₂ x₀) / (D₂ x₀ * (Real.exp (U₂ x) / Real.exp (U₂ x₀))) := by
          field_simp
  · intro hgauge
    let K : ℝ := D₂ 0
    let A : ℝ := (D₁ 0 - D₂ 0) * Real.exp (U₂ 0)
    have hK : 0 < K := hD₂_pos 0
    have hrel : ∀ y : ℝ, D₁ y * (K * Real.exp (U₂ y)) = D₂ y * (K * Real.exp (U₂ y) + A) := by
      intro y
      have hy := hgauge y 0
      rw [hftc 0 y, Real.exp_sub] at hy
      have hD₂y : D₂ y ≠ 0 := (hD₂_pos y).ne'
      have hD₂0 : D₂ 0 ≠ 0 := (hD₂_pos 0).ne'
      have he₂y : Real.exp (U₂ y) ≠ 0 := Real.exp_ne_zero _
      have he₂0 : Real.exp (U₂ 0) ≠ 0 := Real.exp_ne_zero _
      dsimp only [K, A]
      calc
        D₁ y * (D₂ 0 * Real.exp (U₂ y))
          = (D₁ y / D₂ y) * (D₂ y * D₂ 0 * Real.exp (U₂ y)) := by field_simp
        _ = (1 + (D₁ 0 - D₂ 0) / (D₂ 0 * (Real.exp (U₂ y) / Real.exp (U₂ 0)))) *
              (D₂ y * D₂ 0 * Real.exp (U₂ y)) := by rw [hy]
        _ = D₂ y * (D₂ 0 * Real.exp (U₂ y) + (D₁ 0 - D₂ 0) * Real.exp (U₂ 0)) := by
            field_simp
    let g : ℝ → ℝ := fun y ↦ Real.exp (-U₁ y) * (K * Real.exp (U₂ y) + A)
    have hgd : Differentiable ℝ g :=
      (hdU₁.neg.exp).mul (((hdU₂.exp).const_mul K).add_const A)
    have hgz : ∀ y : ℝ, deriv g y = 0 := by
      intro y
      have h1 : HasDerivAt (fun z ↦ Real.exp (-U₁ z))
          (Real.exp (-U₁ y) * (-(b y / D₁ y))) y := by
        have hcomp := (Real.hasDerivAt_exp (-U₁ y)).comp y (hdU₁ y).hasDerivAt.neg
        rw [hU₁_deriv y] at hcomp
        exact hcomp
      have h2 : HasDerivAt (fun z ↦ K * Real.exp (U₂ z) + A)
          (K * (Real.exp (U₂ y) * (b y / D₂ y))) y := by
        have hcomp := (Real.hasDerivAt_exp (U₂ y)).comp y (hdU₂ y).hasDerivAt
        rw [hU₂_deriv y] at hcomp
        exact (hcomp.const_mul K).add_const A
      have hprod : HasDerivAt g
          ((Real.exp (-U₁ y) * -(b y / D₁ y)) * (K * Real.exp (U₂ y) + A) +
            Real.exp (-U₁ y) * (K * (Real.exp (U₂ y) * (b y / D₂ y)))) y := h1.mul h2
      rw [hprod.deriv]
      have hrely := hrel y
      have hD₁y : D₁ y ≠ 0 := (hD₁_pos y).ne'
      have hD₂y : D₂ y ≠ 0 := (hD₂_pos y).ne'
      have hmul : (K * Real.exp (U₂ y) + A) * D₂ y = D₁ y * (K * Real.exp (U₂ y)) := by
        linarith
      calc
        Real.exp (-U₁ y) * -(b y / D₁ y) * (K * Real.exp (U₂ y) + A) +
            Real.exp (-U₁ y) * (K * (Real.exp (U₂ y) * (b y / D₂ y)))
          = Real.exp (-U₁ y) * b y *
              (K * Real.exp (U₂ y) / D₂ y - (K * Real.exp (U₂ y) + A) / D₁ y) := by ring
        _ = 0 := by
            have hzero_term :
                K * Real.exp (U₂ y) / D₂ y - (K * Real.exp (U₂ y) + A) / D₁ y = 0 := by
              rw [sub_eq_zero, div_eq_div_iff hD₂y hD₁y]
              linarith
            rw [hzero_term, mul_zero]
    have hg0 : 0 < g 0 := by
      dsimp only [g, K, A]
      have hKA0 : D₂ 0 * Real.exp (U₂ 0) + (D₁ 0 - D₂ 0) * Real.exp (U₂ 0) =
          D₁ 0 * Real.exp (U₂ 0) := by ring
      rw [hKA0]
      exact mul_pos (Real.exp_pos _) (mul_pos (hD₁_pos 0) (Real.exp_pos _))
    refine ⟨K / g 0, div_pos hK hg0, fun x ↦ ?_⟩
    have hgx : g x = g 0 := const_of_deriv_eq_zero hgd hgz x 0
    have hKA_x : K * Real.exp (U₂ x) + A = g 0 * Real.exp (U₁ x) := by
      have hgx' : Real.exp (-U₁ x) * (K * Real.exp (U₂ x) + A) = g 0 := hgx
      calc
        K * Real.exp (U₂ x) + A
          = Real.exp (U₁ x) * (Real.exp (-U₁ x) * (K * Real.exp (U₂ x) + A)) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = g 0 * Real.exp (U₁ x) := by rw [hgx', mul_comm]
    have hrelx := hrel x
    rw [hKA_x] at hrelx
    have hD₁x : D₁ x ≠ 0 := (hD₁_pos x).ne'
    have hD₂x : D₂ x ≠ 0 := (hD₂_pos x).ne'
    have hg0_ne : g 0 ≠ 0 := hg0.ne'
    rw [div_eq_iff hD₁x]
    calc
      Real.exp (U₁ x)
        = (D₂ x * (g 0 * Real.exp (U₁ x))) / (g 0 * D₂ x) := by field_simp
      _ = (D₁ x * (K * Real.exp (U₂ x))) / (g 0 * D₂ x) := by rw [← hrelx]
      _ = K / g 0 * (Real.exp (U₂ x) / D₂ x) * D₁ x := by field_simp

/-- **Theorem 3.4, additive noise (`\label{tm-s}`)**: For constant positive diffusion
coefficients `D₁(x) = d₁` and `D₂(x) = d₂` with integrable speed measures, the stationary
Gibbs densities coincide if and only if `d₁ = d₂`. -/
theorem additive_diffusion_inversion_1d {b U₁ U₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (h₁ : IsIntegrableSpeedMeasure1D b (fun _ ↦ d₁) U₁)
    (h₂ : IsIntegrableSpeedMeasure1D b (fun _ ↦ d₂) U₂) :
    gibbsDensity1D (fun _ ↦ d₁) U₁ = gibbsDensity1D (fun _ ↦ d₂) U₂ ↔ d₁ = d₂ := by
  obtain ⟨hd₁_pos, hprim₁, _⟩ := (isIntegrableSpeedMeasure1D_iff _ _ _).mp h₁
  obtain ⟨hd₂_pos, hprim₂, hint₂⟩ := (isIntegrableSpeedMeasure1D_iff _ _ _).mp h₂
  obtain ⟨hU₁_cd, hU₁_deriv⟩ := (hasPrimitive1D_iff _ _).mp hprim₁
  obtain ⟨hU₂_cd, hU₂_deriv⟩ := (hasPrimitive1D_iff _ _).mp hprim₂
  constructor
  · intro heq
    by_contra hd
    obtain ⟨C, hC, hratio⟩ := (gibbsDensity1D_eq_iff h₁ h₂).mp heq
    have hd₁ : d₁ ≠ 0 := (hd₁_pos 0).ne'
    have hd₂ : d₂ ≠ 0 := (hd₂_pos 0).ne'
    have hdU₁ : Differentiable ℝ U₁ := hU₁_cd.differentiable one_ne_zero
    have hdU₂ : Differentiable ℝ U₂ := hU₂_cd.differentiable one_ne_zero
    have hexp_const : ∀ x : ℝ, Real.exp (U₁ x - U₂ x) = C * d₁ / d₂ := by
      intro x
      have hx := hratio x
      rw [Real.exp_sub]
      calc
        Real.exp (U₁ x) / Real.exp (U₂ x)
          = (Real.exp (U₁ x) / d₁) * d₁ / Real.exp (U₂ x) := by field_simp
        _ = (C * (Real.exp (U₂ x) / d₂)) * d₁ / Real.exp (U₂ x) := by rw [hx]
        _ = C * d₁ / d₂ := by
            have he2 : Real.exp (U₂ x) ≠ 0 := Real.exp_ne_zero _
            field_simp
    have hb_zero : ∀ x : ℝ, b x = 0 := by
      intro x
      have hderiv_eq : deriv (fun y ↦ Real.exp (U₁ y - U₂ y)) x = 0 := by
        have hfn : (fun y ↦ Real.exp (U₁ y - U₂ y)) = fun _ ↦ C * d₁ / d₂ := funext hexp_const
        rw [hfn, deriv_const]
      have hcomp : HasDerivAt (fun y ↦ Real.exp (U₁ y - U₂ y))
          (Real.exp (U₁ x - U₂ x) * (b x / d₁ - b x / d₂)) x := by
        have hsub : HasDerivAt (fun y ↦ U₁ y - U₂ y) (b x / d₁ - b x / d₂) x := by
          have h1 := (hdU₁ x).hasDerivAt
          have h2 := (hdU₂ x).hasDerivAt
          rw [hU₁_deriv x] at h1
          rw [hU₂_deriv x] at h2
          exact h1.sub h2
        exact (Real.hasDerivAt_exp (U₁ x - U₂ x)).comp x hsub
      rw [hcomp.deriv] at hderiv_eq
      have hdiff0 : b x / d₁ - b x / d₂ = 0 :=
        (mul_eq_zero.mp hderiv_eq).resolve_left (Real.exp_ne_zero _)
      have hinv_ne : d₁⁻¹ - d₂⁻¹ ≠ 0 := by
        intro h0
        exact hd (inv_injective (sub_eq_zero.mp h0))
      have hmul0 : b x * (d₁⁻¹ - d₂⁻¹) = 0 := by
        calc
          b x * (d₁⁻¹ - d₂⁻¹) = b x / d₁ - b x / d₂ := by ring
          _ = 0 := hdiff0
      exact (mul_eq_zero.mp hmul0).resolve_right hinv_ne
    have hU₂_const : ∀ x : ℝ, U₂ x = U₂ 0 := fun x ↦
      const_of_deriv_eq_zero hdU₂ (fun z ↦ by rw [hU₂_deriv z, hb_zero z, zero_div]) x 0
    have hfn_const : (fun x : ℝ ↦ Real.exp (U₂ x) / d₂) = fun _ ↦ Real.exp (U₂ 0) / d₂ := by
      ext x; rw [hU₂_const x]
    rw [hfn_const, integrable_const_iff] at hint₂
    rcases hint₂ with h0 | hfin
    · exact absurd h0 (div_ne_zero (Real.exp_ne_zero _) hd₂)
    · have hlt := hfin.measure_univ_lt_top
      rw [Real.volume_univ] at hlt
      exact lt_irrefl _ hlt
  · rintro rfl
    exact gibbsDensity1D_congr_primitive hprim₁ hprim₂

/-! ### Theorem 3.5 and Example 3.1 coercivity counterexample -/

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma two_add_sq_pos (x : ℝ) : 0 < 2 + x ^ 2 := by positivity

private lemma not_integrableOn_const_Ici {c : ℝ} (hc : c ≠ 0) :
    ¬IntegrableOn (fun _ : ℝ ↦ c) (Ici 0) volume := by
  intro hint
  rw [IntegrableOn, integrable_const_iff] at hint
  rcases hint with h0 | hfin
  · exact hc h0
  · have hlt : volume (Ici (0 : ℝ)) < ⊤ := by simpa using hfin.measure_univ_lt_top
    rw [Real.volume_Ici] at hlt
    exact lt_irrefl _ hlt

private lemma not_integrableOn_const_Iic {c : ℝ} (hc : c ≠ 0) :
    ¬IntegrableOn (fun _ : ℝ ↦ c) (Iic 0) volume := by
  intro hint
  rw [IntegrableOn, integrable_const_iff] at hint
  rcases hint with h0 | hfin
  · exact hc h0
  · have hlt : volume (Iic (0 : ℝ)) < ⊤ := by simpa using hfin.measure_univ_lt_top
    rw [Real.volume_Iic] at hlt
    exact lt_irrefl _ hlt

/-- **Theorem 3.5 (`\label{tm-s-i}`)**: Non-injectivity of the diffusion-to-density map in the
multiplicative-noise regime. With `b(x) = -2x/(1+x^2)`, `D₁(x) = 2+x^2`, and `D₂(x) = 1`, both
pairs are admissible with integrable speed measures and non-exit scales, `D₁ ≠ D₂` is
non-constant, and both share the Cauchy stationary density `π⁻¹ (1 + x^2)⁻¹`. -/
theorem multiplicative_diffusion_nonuniqueness_1d :
    let b : ℝ → ℝ := fun x ↦ -2 * x / (1 + x ^ 2)
    let D₁ : ℝ → ℝ := fun x ↦ 2 + x ^ 2
    let D₂ : ℝ → ℝ := fun _ ↦ 1
    let U₁ : ℝ → ℝ := fun x ↦ Real.log ((2 + x ^ 2) / (1 + x ^ 2))
    let U₂ : ℝ → ℝ := fun x ↦ -Real.log (1 + x ^ 2)
    D₁ ≠ D₂ ∧ (¬∃ c : ℝ, ∀ x : ℝ, D₁ x = c) ∧
      IsIntegrableSpeedMeasure1D b D₁ U₁ ∧
      IsIntegrableSpeedMeasure1D b D₂ U₂ ∧
      HasNonExitScale1D U₁ 0 ∧
      HasNonExitScale1D U₂ 0 ∧
      IsAdmissible1D b D₁ ∧
      IsAdmissible1D b D₂ ∧
      gibbsDensity1D D₁ U₁ = gibbsDensity1D D₂ U₂ ∧
      gibbsDensity1D D₁ U₁ = (fun x ↦ (Real.pi * (1 + x ^ 2))⁻¹) ∧
      gibbsDensity1D D₂ U₂ = (fun x ↦ (Real.pi * (1 + x ^ 2))⁻¹) := by
  dsimp only
  set b : ℝ → ℝ := fun x ↦ -2 * x / (1 + x ^ 2)
  set D₁ : ℝ → ℝ := fun x ↦ 2 + x ^ 2
  set D₂ : ℝ → ℝ := fun _ ↦ 1
  set U₁ : ℝ → ℝ := fun x ↦ Real.log ((2 + x ^ 2) / (1 + x ^ 2))
  set U₂ : ℝ → ℝ := fun x ↦ -Real.log (1 + x ^ 2)
  have hD₁_ne_D₂ : D₁ ≠ D₂ := by
    intro h
    have h0 := congrFun h 0
    dsimp only [D₁, D₂] at h0
    norm_num at h0
  have hD₁_not_const : ¬∃ c : ℝ, ∀ x : ℝ, D₁ x = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    dsimp only [D₁] at h0 h1
    linarith
  have hcd_one_add : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + x ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hcd_two_add : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 + x ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hcd_b : ContDiff ℝ 1 b :=
    (contDiff_const.mul contDiff_id).div (hcd_one_add.of_le le_top)
      (fun x ↦ (one_add_sq_pos x).ne')
  have hcd_D₁ : ContDiff ℝ 2 D₁ := hcd_two_add.of_le le_top
  have hcd_D₂ : ContDiff ℝ 2 D₂ := contDiff_const
  have hprim₂ : HasPrimitive1D (fun x ↦ b x / D₂ x) U₂ := by
    rw [hasPrimitive1D_iff]
    refine ⟨(hcd_one_add.log (fun x ↦ (one_add_sq_pos x).ne')).neg.of_le le_top, fun x ↦ ?_⟩
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have h2 : HasDerivAt U₂ (-(2 * x / (1 + x ^ 2))) x := by
      dsimp only [U₂]
      convert ((Real.hasDerivAt_log (one_add_sq_pos x).ne').comp x h1).neg using 1
      · rfl
      · ring
    rw [h2.deriv]
    dsimp only [b, D₂]
    ring
  have hprim₁ : HasPrimitive1D (fun x ↦ b x / D₁ x) U₁ := by
    rw [hasPrimitive1D_iff]
    have hquot_pos : ∀ x : ℝ, 0 < (2 + x ^ 2) / (1 + x ^ 2) :=
      fun x ↦ div_pos (two_add_sq_pos x) (one_add_sq_pos x)
    refine ⟨((hcd_two_add.div hcd_one_add
        (fun x ↦ (one_add_sq_pos x).ne')).log (fun x ↦ (hquot_pos x).ne')).of_le le_top,
      fun x ↦ ?_⟩
    have hnum : HasDerivAt (fun y : ℝ ↦ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (2 : ℝ)
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have hq : HasDerivAt (fun y : ℝ ↦ (2 + y ^ 2) / (1 + y ^ 2))
        ((2 * x * (1 + x ^ 2) - (2 + x ^ 2) * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
      hnum.div hden (one_add_sq_pos x).ne'
    have hlog : HasDerivAt U₁
        (((2 + x ^ 2) / (1 + x ^ 2))⁻¹ *
          ((2 * x * (1 + x ^ 2) - (2 + x ^ 2) * (2 * x)) / (1 + x ^ 2) ^ 2)) x := by
      dsimp only [U₁]
      exact (Real.hasDerivAt_log (hquot_pos x).ne').comp x hq
    rw [hlog.deriv]
    dsimp only [b, D₁]
    have h1 : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'
    have h2 : 2 + x ^ 2 ≠ 0 := (two_add_sq_pos x).ne'
    field_simp
    ring
  have hdens₂ : (fun x ↦ Real.exp (U₂ x) / D₂ x) = fun x ↦ (1 + x ^ 2)⁻¹ := by
    ext x
    dsimp only [U₂, D₂]
    rw [Real.exp_neg, Real.exp_log (one_add_sq_pos x), div_one]
  have hdens₁ : (fun x ↦ Real.exp (U₁ x) / D₁ x) = fun x ↦ (1 + x ^ 2)⁻¹ := by
    ext x
    dsimp only [U₁, D₁]
    have hquot_pos : 0 < (2 + x ^ 2) / (1 + x ^ 2) :=
      div_pos (two_add_sq_pos x) (one_add_sq_pos x)
    rw [Real.exp_log hquot_pos]
    have h2 : 2 + x ^ 2 ≠ 0 := (two_add_sq_pos x).ne'
    field_simp
  have hint_cauchy : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq
  have hint₁ : IsIntegrableSpeedMeasure1D b D₁ U₁ :=
    (isIntegrableSpeedMeasure1D_iff _ _ _).mpr ⟨two_add_sq_pos, hprim₁, hdens₁ ▸ hint_cauchy⟩
  have hint₂ : IsIntegrableSpeedMeasure1D b D₂ U₂ :=
    (isIntegrableSpeedMeasure1D_iff _ _ _).mpr ⟨fun _ ↦ zero_lt_one, hprim₂, hdens₂ ▸ hint_cauchy⟩
  have hnonexit₂ : HasNonExitScale1D U₂ 0 := by
    have hsc₂ : (fun y ↦ Real.exp (-U₂ y)) = fun y ↦ 1 + y ^ 2 := by
      ext y; dsimp only [U₂]; rw [neg_neg, Real.exp_log (one_add_sq_pos y)]
    rw [hasNonExitScale1D_iff, hsc₂]
    refine ⟨fun h ↦ not_integrableOn_const_Ici one_ne_zero ?_,
      fun h ↦ not_integrableOn_const_Iic one_ne_zero ?_⟩
    · exact h.mono'
        (continuous_const.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg zero_le_one]
          linarith [sq_nonneg y])
    · exact h.mono'
        (continuous_const.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg zero_le_one]
          linarith [sq_nonneg y])
  have hnonexit₁ : HasNonExitScale1D U₁ 0 := by
    have hsc₁ : (fun y ↦ Real.exp (-U₁ y)) = fun y ↦ (1 + y ^ 2) / (2 + y ^ 2) := by
      ext y
      dsimp only [U₁]
      have hquot_pos : 0 < (2 + y ^ 2) / (1 + y ^ 2) :=
        div_pos (two_add_sq_pos y) (one_add_sq_pos y)
      rw [Real.exp_neg, Real.exp_log hquot_pos, inv_div]
    rw [hasNonExitScale1D_iff, hsc₁]
    have hlow : ∀ y : ℝ, (1 / 2 : ℝ) ≤ (1 + y ^ 2) / (2 + y ^ 2) := by
      intro y
      rw [div_le_div_iff₀ (by norm_num) (two_add_sq_pos y)]
      linarith [sq_nonneg y]
    refine ⟨fun h ↦ not_integrableOn_const_Ici (c := (1 / 2 : ℝ)) (by norm_num) ?_,
      fun h ↦ not_integrableOn_const_Iic (c := (1 / 2 : ℝ)) (by norm_num) ?_⟩
    · exact h.mono'
        (continuous_const.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (by norm_num)]
          exact hlow y)
    · exact h.mono'
        (continuous_const.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (by norm_num)]
          exact hlow y)
  have hp₁ : gibbsDensity1D D₁ U₁ = fun x ↦ (Real.pi * (1 + x ^ 2))⁻¹ := by
    ext x
    simp only [gibbsDensity1D_def, hdens₁, integral_univ_inv_one_add_sq]
    rw [congrFun hdens₁ x, div_eq_mul_inv, mul_comm, mul_inv]
  have hp₂ : gibbsDensity1D D₂ U₂ = fun x ↦ (Real.pi * (1 + x ^ 2))⁻¹ := by
    ext x
    simp only [gibbsDensity1D_def, hdens₂, integral_univ_inv_one_add_sq]
    rw [congrFun hdens₂ x, div_eq_mul_inv, mul_comm, mul_inv]
  exact ⟨hD₁_ne_D₂, hD₁_not_const, hint₁, hint₂, hnonexit₁, hnonexit₂,
    (isAdmissible1D_iff _ _).mpr ⟨hcd_b, hcd_D₁, two_add_sq_pos, ⟨U₁, hint₁, hnonexit₁⟩⟩,
    (isAdmissible1D_iff _ _).mpr ⟨hcd_b, hcd_D₂, fun _ ↦ zero_lt_one, ⟨U₂, hint₂, hnonexit₂⟩⟩,
    hp₁.trans hp₂.symm, hp₁, hp₂⟩

/-- **Source discrepancy counterexample (`SIP-20251201.tex`, line 605)**: For
`b(x) = -2x/(1+x^2)` and `σ₁(x) = √(2(2+x^2))` from Theorem 3.5, the coercivity inequality
`\eqref{coe-}` fails for every `L₁ ∈ ℝ` and `L₂ > 0`; consequently `(b, σ₁)` does not satisfy
the hypotheses of Example 3.1. -/
theorem erratum_ex1_coercivity_counterexample :
    let b : ℝ → ℝ := fun x ↦ -2 * x / (1 + x ^ 2)
    let σ₁ : ℝ → ℝ := fun x ↦ Real.sqrt (2 * (2 + x ^ 2))
    (∀ L₁ L₂ : ℝ, 0 < L₂ → ∃ x : ℝ, L₁ - L₂ * x ^ 2 < 2 * (b x * x) + (σ₁ x) ^ 2) ∧
      ¬SatisfiesExample1Conditions1D b σ₁ := by
  dsimp only
  set b : ℝ → ℝ := fun x ↦ -2 * x / (1 + x ^ 2)
  set σ₁ : ℝ → ℝ := fun x ↦ Real.sqrt (2 * (2 + x ^ 2))
  have hlower : ∀ x : ℝ, 2 * x ^ 2 ≤ 2 * (b x * x) + (σ₁ x) ^ 2 := by
    intro x
    dsimp only [b, σ₁]
    rw [Real.sq_sqrt (by positivity)]
    have h1 : 0 < 1 + x ^ 2 := one_add_sq_pos x
    have hrew : 2 * (-2 * x / (1 + x ^ 2) * x) = (-4 * x ^ 2) / (1 + x ^ 2) := by ring
    have hfrac : -4 ≤ 2 * (-2 * x / (1 + x ^ 2) * x) := by
      rw [hrew, le_div_iff₀ h1]
      nlinarith [sq_nonneg x]
    linarith
  have hfail : ∀ L₁ L₂ : ℝ, 0 < L₂ →
      ∃ x : ℝ, L₁ - L₂ * x ^ 2 < 2 * (b x * x) + (σ₁ x) ^ 2 := by
    intro L₁ L₂ hL₂
    let x : ℝ := Real.sqrt (max 0 L₁ + 1)
    refine ⟨x, ?_⟩
    have hxsq : x ^ 2 = max 0 L₁ + 1 := Real.sq_sqrt (by positivity)
    have hL₁_lt : L₁ < x ^ 2 := by
      rw [hxsq]
      linarith [le_max_right (0 : ℝ) L₁]
    have hL₂_nonneg : 0 ≤ L₂ * x ^ 2 := mul_nonneg hL₂.le (sq_nonneg x)
    have hxsq_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    linarith [hlower x]
  refine ⟨hfail, fun hsat ↦ ?_⟩
  rw [satisfiesExample1Conditions1D_iff] at hsat
  rcases hsat with ⟨_, L₁, L₂, _, _, _, _, _, hL₂, _, _, _, _, hcoe, _, _⟩
  obtain ⟨x, hx⟩ := hfail L₁ L₂ hL₂
  linarith [hcoe x]

/-! ### Theorem 3.6: Multi-dimensional Langevin diffusion inversion -/

private lemma coordPartial_gibbsDensityMultiD_log {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hU : HasGradientPotential b U) (hint : IsIntegrableGibbsMultiD β U)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.EllipticPDE.coordPartial (fun y ↦ Real.log (gibbsDensityMultiD β U y)) i x =
      (2 / β) * b x i := by
  obtain ⟨hU_cd, hU_grad⟩ := (hasGradientPotential_iff _ _).mp hU
  have hZ : 0 < ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d) :=
    gibbsPartitionMultiD_pos hint
  have hlog : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (gibbsDensityMultiD β U y)) =
      fun y ↦ (2 / β) * U y - Real.log
        (∫ z : EuclideanSpace ℝ (Fin d), Real.exp (2 * U z / β) ∂(euclideanMeasure d)) := by
    ext y
    simp only [gibbsDensityMultiD_def]
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  have hdU : Differentiable ℝ U := hU_cd.differentiable one_ne_zero
  have hfderiv : fderiv ℝ (fun y ↦ (2 / β) * U y - Real.log
        (∫ z : EuclideanSpace ℝ (Fin d), Real.exp (2 * U z / β) ∂(euclideanMeasure d))) x =
      (2 / β) • fderiv ℝ U x := by
    exact (((hdU x).hasFDerivAt.const_mul (2 / β)).sub_const _).fderiv
  rw [hlog, Analysis.EllipticPDE.coordPartial_def, hfderiv]
  simp only [smul_apply, smul_eq_mul]
  have hgrad : fderiv ℝ U x (EuclideanSpace.single i 1) = b x i := by
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient, hU_grad x,
      EuclideanSpace.inner_single_right]
    simp
  rw [hgrad]

/-- **Theorem 3.6, explicit inversion formula (`\label{tm-lan-s}`, `\eqref{beta-p}`)**: For a
`d`-dimensional Langevin diffusion with `β > 0`, `b = ∇U`, and integrable Gibbs measure, at any
point `x` and coordinate `i` where `b_i(x) ≠ 0`, `∂_{x_i} log p_{b,β}(x) ≠ 0` and
`β = 2 b_i(x) / ∂_{x_i} log p_{b,β}(x)`. -/
theorem langevin_diffusion_formula {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hβ : 0 < β) (hU : HasGradientPotential b U)
    (hint : IsIntegrableGibbsMultiD β U)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hbi : b x i ≠ 0) :
    Analysis.EllipticPDE.coordPartial
        (fun y ↦ Real.log (gibbsDensityMultiD β U y)) i x ≠ 0 ∧
      β = 2 * b x i /
        Analysis.EllipticPDE.coordPartial (fun y ↦ Real.log (gibbsDensityMultiD β U y)) i x := by
  rw [coordPartial_gibbsDensityMultiD_log hU hint i x]
  have hβ_ne : β ≠ 0 := hβ.ne'
  refine ⟨mul_ne_zero (div_ne_zero two_ne_zero hβ_ne) hbi, ?_⟩
  field_simp

/-- **Theorem 3.6, stability ratio (`\label{tm-lan-s}`, `\eqref{sta-beta}`)**: Ratio identity
`β₁ / β₂ = ∂_{x_i} log p_{b,β₂}(x) / ∂_{x_i} log p_{b,β₁}(x)` whenever `b_i(x) ≠ 0`. -/
theorem langevin_diffusion_ratio {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hU : HasGradientPotential b U)
    (hint₁ : IsIntegrableGibbsMultiD β₁ U) (hint₂ : IsIntegrableGibbsMultiD β₂ U)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hbi : b x i ≠ 0) :
    β₁ / β₂ =
      Analysis.EllipticPDE.coordPartial (fun y ↦ Real.log (gibbsDensityMultiD β₂ U y)) i x /
        Analysis.EllipticPDE.coordPartial (fun y ↦ Real.log (gibbsDensityMultiD β₁ U y)) i x := by
  rw [coordPartial_gibbsDensityMultiD_log hU hint₂ i x,
    coordPartial_gibbsDensityMultiD_log hU hint₁ i x]
  have hβ₁_ne : β₁ ≠ 0 := hβ₁.ne'
  have hβ₂_ne : β₂ ≠ 0 := hβ₂.ne'
  field_simp

/-- **Theorem 3.6, injectivity (`\label{tm-lan-s}`)**: On `ℝ^(n + 1)` (`d = n + 1 ≥ 1`), two
integrable Langevin Gibbs densities with the same gradient drift `b = ∇U` coincide if and only if
`β₁ = β₂`. -/
theorem langevin_diffusion_injective {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hint₁ : IsIntegrableGibbsMultiD β₁ U) (hint₂ : IsIntegrableGibbsMultiD β₂ U) :
    gibbsDensityMultiD β₁ U = gibbsDensityMultiD β₂ U ↔ β₁ = β₂ := by
  constructor
  · intro heq
    by_contra hβ
    have hZ₁ : 0 < ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (2 * U y / β₁) ∂(euclideanMeasure (n + 1)) :=
      gibbsPartitionMultiD_pos hint₁
    have hZ₂ : 0 < ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (2 * U y / β₂) ∂(euclideanMeasure (n + 1)) :=
      gibbsPartitionMultiD_pos hint₂
    have hU_const : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        U x = (Real.log (∫ y : EuclideanSpace ℝ (Fin (n + 1)),
            Real.exp (2 * U y / β₁) ∂(euclideanMeasure (n + 1))) -
          Real.log (∫ y : EuclideanSpace ℝ (Fin (n + 1)),
            Real.exp (2 * U y / β₂) ∂(euclideanMeasure (n + 1)))) /
          (2 / β₁ - 2 / β₂) := by
      intro x
      have hx := congrArg Real.log (congrFun heq x)
      simp only [gibbsDensityMultiD_def] at hx
      rw [Real.log_div (Real.exp_ne_zero _) hZ₁.ne', Real.log_exp,
        Real.log_div (Real.exp_ne_zero _) hZ₂.ne', Real.log_exp] at hx
      have hdiff_ne : 2 / β₁ - 2 / β₂ ≠ 0 := by
        intro h0
        have hβ₁_ne : β₁ ≠ 0 := hβ₁.ne'
        have hβ₂_ne : β₂ ≠ 0 := hβ₂.ne'
        field_simp at h0
        exact hβ (by linarith)
      rw [eq_div_iff hdiff_ne]
      linarith [show 2 * U x / β₁ = (2 / β₁) * U x by ring,
        show 2 * U x / β₂ = (2 / β₂) * U x by ring]
    let c₀ : ℝ := Real.exp (2 * U 0 / β₁)
    have hfn : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * U x / β₁)) =
        fun _ ↦ c₀ := by
      ext x
      dsimp only [c₀]
      rw [hU_const x, hU_const 0]
    obtain ⟨_, hint₁_int⟩ := (isIntegrableGibbsMultiD_iff _ _).mp hint₁
    rw [hfn, integrable_const_iff] at hint₁_int
    rcases hint₁_int with h0 | hfin
    · exact absurd h0 (Real.exp_ne_zero _)
    · have hmeas : Measurable
          (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
        (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearMap.continuous.measurable
      rw [euclideanMeasure_eq_euclideanVolume, Analysis.EllipticPDE.euclideanVolume_def] at hfin
      have hlt := hfin.measure_univ_lt_top
      rw [Measure.map_apply hmeas MeasurableSet.univ] at hlt
      simp at hlt
  · rintro rfl
    rfl

/-! ### Theorem 3.7: Multi-dimensional non-gradient additive diffusion inversion -/

/-- **Theorem 3.7, injectivity (`\label{tm-s+}`)**: On `ℝ^(n + 1)` (`d = n + 1 ≥ 1`), for a
general (possibly non-gradient) drift `b`, if `p₁, p₂` are positive probability densities
solving the additive-noise stationary Fokker–Planck equations with noise levels `β₁, β₂`, then
`p₁ = p₂` implies `β₁ = β₂`. -/
theorem additive_diffusion_inversion_multiD {n : ℕ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {β₁ β₂ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hp₁_dens : IsPositiveProbabilityDensity p₁ (euclideanMeasure (n + 1)))
    (hp₁_fp : SolvesLangevinFP b β₁ p₁)
    (hp₂_fp : SolvesLangevinFP b β₂ p₂)
    (hp_eq : p₁ = p₂) :
    β₁ = β₂ := by
  obtain ⟨hp₁_pos, hp₁_int, _⟩ := (isPositiveProbabilityDensity_iff _ _).mp hp₁_dens
  obtain ⟨_, hp₁_cd, hp₁_eq⟩ := (solvesLangevinFP_iff _ _ _).mp hp₁_fp
  obtain ⟨_, _, hp₂_eq⟩ := (solvesLangevinFP_iff _ _ _).mp hp₂_fp
  by_contra hβ
  have hharm : Analysis.EllipticPDE.IsHarmonicOnUniv p₁ := by
    refine (Analysis.EllipticPDE.isHarmonicOnUniv_iff _).mpr ⟨hp₁_cd, fun x ↦ ?_⟩
    have h1 := hp₁_eq x
    have h2 := hp₂_eq x
    rw [← hp_eq] at h2
    have hdiff : ((β₁ - β₂) / 2) * euclidLaplacian p₁ x = 0 := by linarith
    have hne : (β₁ - β₂) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβ) two_ne_zero
    rw [← euclidLaplacian_eq_laplacianEuclidean]
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hint_vol : Integrable p₁ (Analysis.EllipticPDE.euclideanVolume (n + 1)) := by
    rw [← euclideanMeasure_eq_euclideanVolume]
    exact hp₁_int
  exact Analysis.EllipticPDE.not_exists_pos_integrable_harmonic hharm hp₁_pos hint_vol

/-- **Theorem 3.7, explicit formula (`\label{tm-s+}`, `\eqref{beta-p+}`)**: Any solution `p` of
`(β / 2) Δp - ∇·(bp) = 0` satisfies `β = (2 ∇·(bp)(x)) / Δp(x)` wherever `Δp(x) ≠ 0`. -/
theorem additive_diffusion_inversion_formula_multiD {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : SolvesLangevinFP b β p)
    {x : EuclideanSpace ℝ (Fin d)}
    (hlap : Analysis.EllipticPDE.laplacianEuclidean p x ≠ 0) :
    β = (2 * ∑ i : Fin d, Analysis.EllipticPDE.coordPartial (fun y ↦ b y i * p y) i x) /
      Analysis.EllipticPDE.laplacianEuclidean p x := by
  obtain ⟨_, _, hp_eq⟩ := (solvesLangevinFP_iff _ _ _).mp hp
  have hx := hp_eq x
  simp only [euclidLaplacian_eq_laplacianEuclidean, euclidPartial_eq_coordPartial] at hx
  rw [eq_div_iff hlap]
  linarith

/-- **Theorem 3.7, stability ratio (`\label{tm-s+}`, `\eqref{sta-beta+}`)**: Ratio identity
`β₁ / β₂ = (∇·(bp₁)(x) / Δp₁(x)) / (∇·(bp₂)(x) / Δp₂(x))` wherever `Δp₁(x) ≠ 0`, `Δp₂(x) ≠ 0`,
and `∇·(bp₂)(x) ≠ 0`. -/
theorem additive_diffusion_inversion_ratio_multiD {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β₁ β₂ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₁ : SolvesLangevinFP b β₁ p₁) (hp₂ : SolvesLangevinFP b β₂ p₂)
    {x : EuclideanSpace ℝ (Fin d)}
    (hlap₁ : Analysis.EllipticPDE.laplacianEuclidean p₁ x ≠ 0)
    (hlap₂ : Analysis.EllipticPDE.laplacianEuclidean p₂ x ≠ 0)
    (hdiv₂ : ∑ i : Fin d, Analysis.EllipticPDE.coordPartial (fun y ↦ b y i * p₂ y) i x ≠ 0) :
    β₁ / β₂ =
      ((∑ i : Fin d, Analysis.EllipticPDE.coordPartial (fun y ↦ b y i * p₁ y) i x) /
        Analysis.EllipticPDE.laplacianEuclidean p₁ x) /
      ((∑ i : Fin d, Analysis.EllipticPDE.coordPartial (fun y ↦ b y i * p₂ y) i x) /
        Analysis.EllipticPDE.laplacianEuclidean p₂ x) := by
  rw [additive_diffusion_inversion_formula_multiD hp₁ hlap₁,
    additive_diffusion_inversion_formula_multiD hp₂ hlap₂]
  field_simp

end Papers.arxiv_2512_01307
