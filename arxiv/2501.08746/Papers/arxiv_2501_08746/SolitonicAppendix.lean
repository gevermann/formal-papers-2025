module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.StarDefs
public import Papers.arxiv_2501_08746.CalculusHelpers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix: Canonical Solitonic Reciprocal Reduction (`arXiv:2501.08746`)

This module formalizes the Appendix of `arXiv:2501.08746` (`main.tex:804-830`), proving the
reciprocal reduction from the third-order exponential-source equation (A1) to the `m^2`KdV and
canonical mKdV equations:

1. **Differential 1-form equivalence and compatibility**:
   * `appendix_reciprocal_A2_iff_A3`: algebraic equivalence of (A2) and (A3) (`main.tex:811-817`).
   * `deriv_solitonic_exp_potential`: spatial derivative of the exponential source potential
     `(α / m) * exp(m * x) - (β / m) * exp(-m * x)`.
   * `appendix_compatibility_A2_iff_A1`: mixed-partial compatibility of (A2) is equivalent to
     (A1) (`IsSolitonicSourceEqA1`, `main.tex:807-813`).
2. **Reciprocal reduction `(A1) → (A2) → (A3) → (A4)`**:
   * `appendix_rho_yy_of_reciprocal`: derives `ρ_{yy} = ρ * (1 / 2) * (Ψ^{-2})_{xx}` directly
     by differentiating `ρ(y, t) = (Ψ(x(y, t), t))⁻¹` twice along `x_y = ρ`.
   * `appendix_solitonic_A1_to_A4`: derives the reciprocal system (A4)
     (`IsSolitonicReciprocalSystemA4`) from `x_y = ρ = Ψ⁻¹` and (A3) without assuming `ρ_{yy}`.
   * `appendix_A2_inv_to_A3`: derives `x_y = Ψ⁻¹` and (A3) from an exact (A2) coordinate map
     and its local inverse via the 2D triangular inverse function theorem.
   * `appendix_A1_A2_to_A4`: end-to-end local reduction from (A1) on an open neighborhood to
     an exact (A2) potential, its local inverse satisfying (A3), and the reciprocal system (A4).
3. **Time reversal to (A5), specializations, canonical mKdV, and non-vacuity**:
   * `appendix_solitonic_A4_time_reversal_to_A5` and `appendix_solitonic_A4_neg_time_to_A5`:
     time reversal `t ↦ -t` maps (A4) to (A5) (`IsSolitonicM2KdVEqA5`, `main.tex:819-825`).
   * `appendix_canonical_m2KdV_specialization` (`m = 2`, `α = 3`, `β = -3`) and
     `appendix_mKdV_specialization` (`α = 0`, `β = 0`).
   * `appendix_mKdV_derivative_eq`: differentiates (A5) at `α = β = 0` with respect to `y` to
     obtain the canonical defocusing mKdV equation `IsCanonicalMKdVEq (partialSpace x) y t`
     (`main.tex:829`).
   * `appendix_solitonic_reduction_nonvacuous`: witnesses joint satisfiability of `Ψ ≠ 0`, (A1),
     (A4), (A5), and `IsCanonicalMKdVEq (partialSpace (fun η τ ↦ x η (-τ)))`.
   * `appendix_A1_A2_to_A4_nonvacuous`: non-constant exponential-source witness (`α = -3`, `β = 0`,
     `m = 2`) exercising `appendix_A1_A2_to_A4`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2501_08746

/-! ### 1. Differential 1-Form Equivalence and Compatibility `(A1)`–`(A3)` -/

/-- Algebraic equivalence of the reciprocal differential 1-form relations (A2) and (A3)
(`main.tex:811-817`) when `m ≠ 0`, `Ψ ≠ 0`, and `ρ = Ψ⁻¹`. -/
theorem appendix_reciprocal_A2_iff_A3
    {α β m x Ψ ρ ΨInv2_xx dx dy dt : ℝ} (hm : m ≠ 0) (hΨ : Ψ ≠ 0) (hρ : ρ = Ψ⁻¹) :
    (dy = Ψ * dx + ((1 / 2) * (ΨInv2_xx - Ψ ^ (-2 : ℤ)) +
      (α / m) * Real.exp (m * x) - (β / m) * Real.exp (-m * x)) * dt) ↔
    (dx = ρ * dy - ρ * ((1 / 2) * (ΨInv2_xx - Ψ ^ (-2 : ℤ)) +
      (α / m) * Real.exp (m * x) - (β / m) * Real.exp (-m * x)) * dt) := by
  subst hρ
  constructor
  · intro hA2; rw [hA2]; field_simp [hm, hΨ]; ring
  · intro hA3; rw [hA3]; field_simp [hm, hΨ]; ring

private theorem hasDerivAt_solitonic_exp_potential (α β m x : ℝ) :
    HasDerivAt (fun ξ ↦ (α / m) * Real.exp (m * ξ) - (β / m) * Real.exp (-m * ξ))
      ((α / m) * (Real.exp (m * x) * m) - (β / m) * (Real.exp (-m * x) * (-m))) x := by
  have h1 : HasDerivAt (fun ξ ↦ m * ξ) m x := by simpa using (hasDerivAt_id x).const_mul m
  have h2 : HasDerivAt (fun ξ ↦ -m * ξ) (-m) x := by simpa using (hasDerivAt_id x).const_mul (-m)
  exact ((h1.exp).const_mul (α / m)).sub ((h2.exp).const_mul (β / m))

/-- Spatial derivative of the exponential source potential
`ξ ↦ (α / m) * exp(m * ξ) - (β / m) * exp(-m * ξ)` in (A2) (`main.tex:808, 812`). -/
theorem deriv_solitonic_exp_potential {α β m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    deriv (fun ξ ↦ (α / m) * Real.exp (m * ξ) - (β / m) * Real.exp (-m * ξ)) x =
      α * Real.exp (m * x) + β * Real.exp (-m * x) := by
  rw [(hasDerivAt_solitonic_exp_potential α β m x).deriv]
  field_simp [hm]; ring

/-- Mixed-partial compatibility condition of the reciprocal 1-form (A2) yields the third-order
exponential-source evolution equation (A1) (`\label{a1}`, `\label{a2}`, `main.tex:807-813`). -/
theorem appendix_compatibility_A2_iff_A1
    {α β m : ℝ} {Ψ : ℝ → ℝ → ℝ} {x t : ℝ} (hm : m ≠ 0)
    (hd3 : DifferentiableAt ℝ
      (fun ξ ↦ partialSpace2 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ t) x)
    (hd1 : DifferentiableAt ℝ (fun ξ ↦ (Ψ ξ t) ^ (-2 : ℤ)) x) :
    partialTime Ψ x t =
      partialSpace
        (fun ξ τ ↦ (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ τ -
          (Ψ ξ τ) ^ (-2 : ℤ)) +
          (α / m) * Real.exp (m * ξ) - (β / m) * Real.exp (-m * ξ)) x t ↔
      IsSolitonicSourceEqA1 α β m Ψ x t := by
  rw [isSolitonicSourceEqA1_iff, partialSpace_apply]
  have h3 : HasDerivAt
      (fun ξ ↦ partialSpace2 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ t)
      (partialSpace3 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t) x := by
    rw [← partialSpace_partialSpace2, partialSpace_apply]; exact hd3.hasDerivAt
  have h1 : HasDerivAt (fun ξ ↦ (Ψ ξ t) ^ (-2 : ℤ))
      (partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t) x := by
    rw [partialSpace_apply]; exact hd1.hasDerivAt
  have hfirst : HasDerivAt
      (fun ξ ↦ (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ t -
        (Ψ ξ t) ^ (-2 : ℤ)))
      ((1 / 2) * (partialSpace3 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t -
        partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t)) x :=
    (h3.sub h1).const_mul (1 / 2)
  have hexp := hasDerivAt_solitonic_exp_potential α β m x
  have htot : HasDerivAt
      (fun ξ ↦ (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ t -
        (Ψ ξ t) ^ (-2 : ℤ)) +
        ((α / m) * Real.exp (m * ξ) - (β / m) * Real.exp (-m * ξ)))
      ((1 / 2) * (partialSpace3 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t -
        partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t) +
        ((α / m) * (Real.exp (m * x) * m) - (β / m) * (Real.exp (-m * x) * (-m)))) x :=
    hfirst.add hexp
  have htot' : HasDerivAt
      (fun ξ ↦ (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ t -
        (Ψ ξ t) ^ (-2 : ℤ)) +
        (α / m) * Real.exp (m * ξ) - (β / m) * Real.exp (-m * ξ))
      ((1 / 2) * (partialSpace3 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t -
        partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t) +
        ((α / m) * (Real.exp (m * x) * m) - (β / m) * (Real.exp (-m * x) * (-m)))) x := by
    convert htot using 1; ext ξ; ring
  rw [htot'.deriv]
  have hsimp :
      (1 / 2) * (partialSpace3 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t -
        partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t) +
        ((α / m) * (Real.exp (m * x) * m) - (β / m) * (Real.exp (-m * x) * (-m))) =
      (1 / 2) * (partialSpace3 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t -
        partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) x t) +
        α * Real.exp (m * x) + β * Real.exp (-m * x) := by
    field_simp [hm]; ring
  rw [hsimp]

/-! ### 2. Deriving `ρ_{yy}` and Reciprocal System `(A4)` from `(A1)`–`(A3)` -/

private theorem partialSpace_inv_sq_eq {Ψ : ℝ → ℝ → ℝ} {ξ t : ℝ}
    (hΨd : DifferentiableAt ℝ (fun ζ ↦ Ψ ζ t) ξ) (hΨne : Ψ ξ t ≠ 0) :
    partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ t =
      2 * (Ψ ξ t)⁻¹ * deriv (fun ζ ↦ (Ψ ζ t)⁻¹) ξ := by
  have hinv : HasDerivAt (fun ζ ↦ (Ψ ζ t)⁻¹) (-deriv (fun ζ ↦ Ψ ζ t) ξ / (Ψ ξ t) ^ 2) ξ :=
    hΨd.hasDerivAt.inv hΨne
  have hsq : HasDerivAt (fun ζ ↦ ((Ψ ζ t)⁻¹) ^ 2)
      (((2 : ℕ) : ℝ) * (Ψ ξ t)⁻¹ ^ (2 - 1) * (-deriv (fun ζ ↦ Ψ ζ t) ξ / (Ψ ξ t) ^ 2)) ξ :=
    hinv.pow 2
  have hfn : (fun ζ ↦ (Ψ ζ t) ^ (-2 : ℤ)) = fun ζ ↦ ((Ψ ζ t)⁻¹) ^ 2 := by
    ext ζ; rw [zpow_neg, inv_pow]; rfl
  rw [partialSpace_apply, hfn, hsq.deriv, hinv.deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

/-- Second spatial derivative identity `ρ_{yy} = ρ * (1 / 2) * (Ψ^{-2})_{xx}` proved directly by
differentiating `ρ(η, t) = (Ψ(x(η, t), t))⁻¹` twice along `x_y = ρ` (`main.tex:814-820`). -/
theorem appendix_rho_yy_of_reciprocal
    {Ψ x ρ : ℝ → ℝ → ℝ} {y t : ℝ}
    (hxy : ∀ᶠ η in 𝓝 y, partialSpace x η t = ρ η t)
    (hρ : ∀ᶠ η in 𝓝 y, ρ η t = (Ψ (x η t) t)⁻¹)
    (hx_diff : DifferentiableAt ℝ (fun η ↦ x η t) y)
    (hΨ_diff : ∀ᶠ η in 𝓝 y,
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (x η t) ∧ Ψ (x η t) t ≠ 0)
    (hd2 : DifferentiableAt ℝ
      (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ t) (x y t)) :
    partialSpace2 ρ y t =
      ρ y t * (1 / 2) * partialSpace2 (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) (x y t) t := by
  have hρ_nhds : ∀ᶠ η in 𝓝 y, (fun ζ ↦ ρ ζ t) =ᶠ[𝓝 η] fun ζ ↦ (Ψ (x ζ t) t)⁻¹ :=
    hρ.eventually_nhds
  have hρ_y : ∀ᶠ η in 𝓝 y,
      deriv (fun ζ ↦ ρ ζ t) η =
        (1 / 2) * partialSpace (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) (x η t) t := by
    filter_upwards [hxy, hρ, hρ_nhds, hΨ_diff] with η hxy_η hρ_η hρ_ev ⟨hΨd_η, hΨne_η⟩
    have hx_ne : deriv (fun ζ ↦ x ζ t) η ≠ 0 := by
      rw [← partialSpace_apply, hxy_η, hρ_η]
      exact inv_ne_zero hΨne_η
    have hx_diff_η : DifferentiableAt ℝ (fun ζ ↦ x ζ t) η :=
      differentiableAt_of_deriv_ne_zero hx_ne
    have hinv : HasDerivAt (fun ξ ↦ (Ψ ξ t)⁻¹)
        (deriv (fun ξ ↦ (Ψ ξ t)⁻¹) (x η t)) (x η t) :=
      (hΨd_η.inv hΨne_η).hasDerivAt
    have hcomp : HasDerivAt (fun ζ ↦ (Ψ (x ζ t) t)⁻¹)
        (deriv (fun ξ ↦ (Ψ ξ t)⁻¹) (x η t) * deriv (fun ζ ↦ x ζ t) η) η :=
      HasDerivAt.comp (h₂ := fun ξ ↦ (Ψ ξ t)⁻¹) η hinv hx_diff_η.hasDerivAt
    have hcomp_ρ : HasDerivAt (fun ζ ↦ ρ ζ t)
        (deriv (fun ξ ↦ (Ψ ξ t)⁻¹) (x η t) * deriv (fun ζ ↦ x ζ t) η) η :=
      hcomp.congr_of_eventuallyEq hρ_ev
    have hdx_η : deriv (fun ζ ↦ x ζ t) η = (Ψ (x η t) t)⁻¹ := by
      rw [← partialSpace_apply, hxy_η, hρ_η]
    rw [hcomp_ρ.deriv, hdx_η, partialSpace_inv_sq_eq hΨd_η hΨne_η]
    ring
  have houter : HasDerivAt
      (fun η ↦ (1 / 2) * partialSpace (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) (x η t) t)
      ((1 / 2) * (partialSpace2 (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) (x y t) t *
        partialSpace x y t)) y := by
    have h2 := (hasDerivAt_partialSpace2 hd2).comp y (hasDerivAt_partialSpace hx_diff)
    exact h2.const_mul (1 / 2)
  have hρ_yy_deriv : HasDerivAt (deriv (fun ζ ↦ ρ ζ t))
      ((1 / 2) * (partialSpace2 (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) (x y t) t *
        partialSpace x y t)) y :=
    houter.congr_of_eventuallyEq hρ_y
  rw [partialSpace2_apply, hρ_yy_deriv.deriv, hxy.self_of_nhds]
  ring

/-- Derivation of the reciprocal system (A4) (`IsSolitonicReciprocalSystemA4`) from the reciprocal
coordinate relation `x_y = ρ = Ψ⁻¹` and (A3) (`main.tex:815-821`), proving `ρ_{yy}` via
`appendix_rho_yy_of_reciprocal`. -/
theorem appendix_solitonic_A1_to_A4
    {α β m : ℝ} {Ψ x ρ : ℝ → ℝ → ℝ} {y t : ℝ}
    (hxy : ∀ᶠ η in 𝓝 y, partialSpace x η t = ρ η t)
    (hρ : ∀ᶠ η in 𝓝 y, ρ η t = (Ψ (x η t) t)⁻¹)
    (hx_diff : DifferentiableAt ℝ (fun η ↦ x η t) y)
    (hΨ_diff : ∀ᶠ η in 𝓝 y,
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (x η t) ∧ Ψ (x η t) t ≠ 0)
    (hd2 : DifferentiableAt ℝ
      (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ t) (x y t))
    (hxt : partialTime x y t =
      -ρ y t * ((1 / 2) * (partialSpace2 (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) (x y t) t -
        (Ψ (x y t) t) ^ (-2 : ℤ)) +
        (α / m) * Real.exp (m * x y t) - (β / m) * Real.exp (-m * x y t))) :
    IsSolitonicReciprocalSystemA4 α β m x ρ y t := by
  rw [isSolitonicReciprocalSystemA4_iff]
  refine ⟨hxy.self_of_nhds, ?_⟩
  have hρ_yy := appendix_rho_yy_of_reciprocal hxy hρ hx_diff hΨ_diff hd2
  have hΨ_zpow : (Ψ (x y t) t) ^ (-2 : ℤ) = (ρ y t) ^ 2 := by
    rw [hρ.self_of_nhds, zpow_neg, inv_pow]; norm_num
  rw [hxt, hρ_yy, hΨ_zpow]; ring

/-- Derives the reciprocal coordinate derivatives `x_y = Ψ⁻¹` and (A3) from an exact (A2)
coordinate map `yMap` and its local inverse `x` via the 2D triangular inverse function theorem.
-/
theorem appendix_A2_inv_to_A3
    {α β m x₀ y₀ t₀ : ℝ} {yMap x Ψ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hy : HasStrictFDerivAt (Function.uncurry yMap) L (x₀, t₀))
    (hLx : L (1, 0) = Ψ x₀ t₀)
    (hLt : L (0, 1) =
      (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) x₀ t₀ -
        (Ψ x₀ t₀) ^ (-2 : ℤ)) +
        (α / m) * Real.exp (m * x₀) - (β / m) * Real.exp (-m * x₀))
    (hΨ_ne : Ψ x₀ t₀ ≠ 0)
    (hy₀ : yMap x₀ t₀ = y₀)
    (hx₀ : x y₀ t₀ = x₀)
    (hx_cont : ContinuousAt (Function.uncurry x) (y₀, t₀))
    (hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 (y₀, t₀), yMap (x q.1 q.2) q.2 = q.1) :
    partialSpace x y₀ t₀ = (Ψ (x y₀ t₀) t₀)⁻¹ ∧
      partialTime x y₀ t₀ =
        -(Ψ (x y₀ t₀) t₀)⁻¹ *
          ((1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) (x y₀ t₀) t₀ -
            (Ψ (x y₀ t₀) t₀) ^ (-2 : ℤ)) +
            (α / m) * Real.exp (m * x y₀ t₀) - (β / m) * Real.exp (-m * x y₀ t₀)) := by
  have hinv₀ : x (yMap x₀ t₀) t₀ = x₀ := by rw [hy₀, hx₀]
  have hx_cont' : ContinuousAt (Function.uncurry x) (yMap x₀ t₀, t₀) := by rwa [hy₀]
  have hinv' : ∀ᶠ q : ℝ × ℝ in 𝓝 (yMap x₀ t₀, t₀), yMap (x q.1 q.2) q.2 = q.1 := by rwa [hy₀]
  have hds := hasDerivAt_triangular_inv_space hy hLx hLt hΨ_ne hinv₀ hx_cont' hinv'
  have hdt := hasDerivAt_triangular_inv_time hy hLx hLt hΨ_ne hinv₀ hx_cont' hinv'
  rw [hy₀] at hds hdt
  refine ⟨?_, ?_⟩
  · rw [partialSpace_apply, hds.deriv, hx₀, one_div]
  · rw [partialTime_apply, hdt.deriv, hx₀]; ring

private theorem uIcc_subset_Ioo_of_mem {a b c x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hc : c ∈ uIcc x y) :
    c ∈ Ioo a b := by
  rcases mem_uIcc.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
  · exact ⟨by linarith [hy.1], by linarith [hx.2]⟩

private theorem hasFDerivAt_of_partial_derivs
    {F fx : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {x₀ t₀ ft₀ : ℝ}
    (hU : IsOpen U) (hp₀ : (x₀, t₀) ∈ U)
    (hfx : ∀ p ∈ U, HasDerivAt (fun ξ ↦ F ξ p.2) (fx p.1 p.2) p.1)
    (hfx_cont : ContinuousAt (Function.uncurry fx) (x₀, t₀))
    (hft : HasDerivAt (fun τ ↦ F x₀ τ) ft₀ t₀) :
    HasFDerivAt (Function.uncurry F)
      (fx x₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, t₀) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hU (x₀, t₀) hp₀
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hfx_cont (ε / 2) (half_pos hε)
  have hft_o : (fun τ ↦ F x₀ τ - F x₀ t₀ - ft₀ * (τ - t₀)) =o[𝓝 t₀] fun τ ↦ τ - t₀ :=
    (hasDerivAt_iff_isLittleO.mp hft).congr_left fun τ ↦ by simp only [smul_eq_mul]; ring
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hft_o (half_pos hε))
  set δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  filter_upwards [Metric.ball_mem_nhds (x₀, t₀) hδ_pos] with ⟨ξ, τ⟩ hp
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  have hξ_δ : |ξ - x₀| < δ := lt_of_le_of_lt (le_max_left _ _) hp
  have hτ_δ : |τ - t₀| < δ := lt_of_le_of_lt (le_max_right _ _) hp
  have hξ_mem : ξ ∈ Ioo (x₀ - δ) (x₀ + δ) := by
    rw [abs_sub_lt_iff] at hξ_δ; exact ⟨by linarith, by linarith⟩
  have hx₀_mem : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun u ↦ F u τ - fx x₀ t₀ * u
  have hg_deriv : ∀ u ∈ Ioo (x₀ - δ) (x₀ + δ), HasDerivAt g (fx u τ - fx x₀ t₀) u :=
    fun u hu ↦ by
      have huτ_δ : dist (u, τ) (x₀, t₀) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (abs_sub_lt_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) hτ_δ
      have huτ_U : (u, τ) ∈ U := hball₀ (lt_of_lt_of_le huτ_δ (min_le_left _ _))
      have hfx' : HasDerivAt (fun ξ ↦ F ξ τ) (fx u τ) u := hfx (u, τ) huτ_U
      have hsub := hfx'.sub ((hasDerivAt_id' u).const_mul (fx x₀ t₀))
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [g])).congr_deriv (by ring)
  have hg_diff : ∀ u ∈ Ioo (x₀ - δ) (x₀ + δ), DifferentiableAt ℝ g u :=
    fun u hu ↦ (hg_deriv u hu).differentiableAt
  have hg_bound : ∀ u ∈ Ioo (x₀ - δ) (x₀ + δ), ‖deriv g u‖ ≤ ε / 2 := fun u hu ↦ by
    have huτ_δ : dist (u, τ) (x₀, t₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_sub_lt_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) hτ_δ
    rw [(hg_deriv u hu).deriv, Real.norm_eq_abs]
    have hfx_close := hball₁ (lt_of_lt_of_le huτ_δ
      (le_trans (min_le_right _ _) (min_le_left _ _)))
    simpa [Real.dist_eq] using le_of_lt hfx_close
  have hmvt : ‖g ξ - g x₀‖ ≤ (ε / 2) * ‖ξ - x₀‖ :=
    (convex_Ioo (x₀ - δ) (x₀ + δ)).norm_image_sub_le_of_norm_deriv_le hg_diff hg_bound
      hx₀_mem hξ_mem
  have hmvt' : |F ξ τ - F x₀ τ - fx x₀ t₀ * (ξ - x₀)| ≤ (ε / 2) * |ξ - x₀| := by
    have hge : g ξ - g x₀ = F ξ τ - F x₀ τ - fx x₀ t₀ * (ξ - x₀) := by dsimp [g]; ring
    simpa [hge, Real.norm_eq_abs] using hmvt
  have hτ_ball : τ ∈ Metric.ball t₀ δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hτ_δ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hft_le : |F x₀ τ - F x₀ t₀ - ft₀ * (τ - t₀)| ≤ (ε / 2) * |τ - t₀| := by
    simpa [Real.norm_eq_abs] using hball₂ hτ_ball
  have hnorm_fst : |ξ - x₀| ≤ ‖(ξ, τ) - (x₀, t₀)‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hnorm_snd : |τ - t₀| ≤ ‖(ξ, τ) - (x₀, t₀)‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hsplit : Function.uncurry F (ξ, τ) - Function.uncurry F (x₀, t₀) -
      (fx x₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) ((ξ, τ) - (x₀, t₀)) =
      (F ξ τ - F x₀ τ - fx x₀ t₀ * (ξ - x₀)) +
        (F x₀ τ - F x₀ t₀ - ft₀ * (τ - t₀)) := by
    simp [Function.uncurry, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, hsplit]
  calc |F ξ τ - F x₀ τ - fx x₀ t₀ * (ξ - x₀) + (F x₀ τ - F x₀ t₀ - ft₀ * (τ - t₀))|
      ≤ |F ξ τ - F x₀ τ - fx x₀ t₀ * (ξ - x₀)| + |F x₀ τ - F x₀ t₀ - ft₀ * (τ - t₀)| :=
        abs_add_le _ _
    _ ≤ (ε / 2) * |ξ - x₀| + (ε / 2) * |τ - t₀| := add_le_add hmvt' hft_le
    _ ≤ (ε / 2) * ‖(ξ, τ) - (x₀, t₀)‖ + (ε / 2) * ‖(ξ, τ) - (x₀, t₀)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm_fst (by positivity))
          (mul_le_mul_of_nonneg_left hnorm_snd (by positivity))
    _ = ε * ‖(ξ, τ) - (x₀, t₀)‖ := by ring

private noncomputable def solitonicTriangularEquiv (a b : ℝ) (ha : a ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  let fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let bwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((1 / a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-b / a) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun ⟨dz, dt⟩ ↦ by ext <;> simp [fwd, bwd, L]; field_simp [ha]; ring)
    (fun ⟨dx, dt⟩ ↦ by ext <;> simp [fwd, bwd, L]; field_simp [ha]; ring)

/-- End-to-end local reciprocal reduction `(A1) → (A2) → (A3) → (A4)`: from (A1) on an open
neighborhood `U` of `(x₀, t₀)` with classical regularity and `Ψ ≠ 0`, constructs an exact
potential `yMap` satisfying (A2), its local reciprocal inverse `x`, and `ρ(y, t) = (Ψ(x, t))⁻¹`
satisfying both (A3) and the reciprocal system (A4) (`main.tex:807-821`). -/
theorem appendix_A1_A2_to_A4
    {α β m x₀ t₀ : ℝ} {Ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hm : m ≠ 0) (hU : IsOpen U) (hp₀ : (x₀, t₀) ∈ U)
    (hA1 : ∀ p ∈ U, IsSolitonicSourceEqA1 α β m Ψ p.1 p.2)
    (hΨ_ne : ∀ p ∈ U, Ψ p.1 p.2 ≠ 0)
    (hΨ_cont : ContinuousOn (Function.uncurry Ψ) U)
    (hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ)) U)
    (hΨ2_xx_cont : ContinuousOn
      (Function.uncurry (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)))) U)
    (hΨ_diff_x : ∀ p ∈ U, DifferentiableAt ℝ (fun ξ ↦ Ψ ξ p.2) p.1)
    (hΨ_diff_t : ∀ p ∈ U, DifferentiableAt ℝ (fun τ ↦ Ψ p.1 τ) p.2)
    (hΨ2_diff_xx : ∀ p ∈ U, DifferentiableAt ℝ
      (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ p.2) p.1)
    (hΨ2_diff_xxx : ∀ p ∈ U, DifferentiableAt ℝ
      (fun ξ ↦ partialSpace2 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ p.2) p.1) :
    ∃ (yMap x ρ : ℝ → ℝ → ℝ),
      yMap x₀ t₀ = 0 ∧
      x 0 t₀ = x₀ ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀),
        partialSpace yMap p.1 p.2 = Ψ p.1 p.2 ∧
        partialTime yMap p.1 p.2 =
          (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) p.1 p.2 -
            (Ψ p.1 p.2) ^ (-2 : ℤ)) +
            (α / m) * Real.exp (m * p.1) - (β / m) * Real.exp (-m * p.1)) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (0, t₀), yMap (x q.1 q.2) q.2 = q.1) ∧
      partialTime x 0 t₀ =
        -ρ 0 t₀ * ((1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) (x 0 t₀) t₀ -
          (Ψ (x 0 t₀) t₀) ^ (-2 : ℤ)) +
          (α / m) * Real.exp (m * x 0 t₀) - (β / m) * Real.exp (-m * x 0 t₀)) ∧
      IsSolitonicReciprocalSystemA4 α β m x ρ 0 t₀ := by
  let Q : ℝ → ℝ → ℝ := fun ξ τ ↦
    (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ τ - (Ψ ξ τ) ^ (-2 : ℤ)) +
      (α / m) * Real.exp (m * ξ) - (β / m) * Real.exp (-m * ξ)
  let yMap : ℝ → ℝ → ℝ := fun ξ τ ↦ (∫ u in x₀..ξ, Ψ u τ) + (∫ s in t₀..τ, Q x₀ s)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU (x₀, t₀) hp₀
  let B : Set (ℝ × ℝ) := Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (t₀ - δ) (t₀ + δ)
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB_sub : B ⊆ U := fun ⟨ξ, τ⟩ ⟨hξ, hτ⟩ ↦ by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only
    rw [max_lt_iff, abs_sub_lt_iff, abs_sub_lt_iff]
    exact ⟨⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩
  have hp₀_B : (x₀, t₀) ∈ B := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_cont : ContinuousOn (Function.uncurry Q) U := by
    have hΨ_zpow_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (Ψ p.1 p.2) ^ (-2 : ℤ)) U := by
      have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ (Ψ p.1 p.2) ^ (2 : ℕ)) U :=
        hΨ_cont.pow 2
      have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ ((Ψ p.1 p.2) ^ (2 : ℕ))⁻¹) U :=
        hsq.inv₀ fun p hp ↦ pow_ne_zero 2 (hΨ_ne p hp)
      refine hinv.congr fun p _ ↦ ?_
      rw [zpow_neg]; norm_num
    have hexp1 : ContinuousOn (fun p : ℝ × ℝ ↦ (α / m) * Real.exp (m * p.1)) U :=
      continuous_const.continuousOn.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    have hexp2 : ContinuousOn (fun p : ℝ × ℝ ↦ (β / m) * Real.exp (-m * p.1)) U :=
      continuous_const.continuousOn.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    exact ((continuous_const.continuousOn.mul (hΨ2_xx_cont.sub hΨ_zpow_cont)).add hexp1).sub
      hexp2
  have hΨ_zpow_diff_x : ∀ p ∈ U, DifferentiableAt ℝ (fun ξ ↦ (Ψ ξ p.2) ^ (-2 : ℤ)) p.1 := by
    intro p hp
    have hfn : (fun ξ ↦ (Ψ ξ p.2) ^ (-2 : ℤ)) = fun ξ ↦ ((Ψ ξ p.2) ^ (2 : ℕ))⁻¹ := by
      ext ξ; rw [zpow_neg]; norm_num
    rw [hfn]
    exact ((hΨ_diff_x p hp).pow 2).inv (pow_ne_zero 2 (hΨ_ne p hp))
  have hQ_deriv_x : ∀ p ∈ U, HasDerivAt (fun ξ ↦ Q ξ p.2) (partialTime Ψ p.1 p.2) p.1 := by
    intro ⟨ξ, τ⟩ hp
    have hcompat := (appendix_compatibility_A2_iff_A1 hm (hΨ2_diff_xxx (ξ, τ) hp)
      (hΨ_zpow_diff_x (ξ, τ) hp)).mpr (hA1 (ξ, τ) hp)
    have h1 : HasDerivAt
        (fun u ↦ (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) u τ -
          (Ψ u τ) ^ (-2 : ℤ)))
        (deriv (fun u ↦ (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) u τ -
          (Ψ u τ) ^ (-2 : ℤ))) ξ) ξ :=
      (((hΨ2_diff_xxx (ξ, τ) hp).sub (hΨ_zpow_diff_x (ξ, τ) hp)).const_mul (1 / 2)).hasDerivAt
    have hsum := h1.add (hasDerivAt_solitonic_exp_potential α β m ξ)
    have hQ_diff : DifferentiableAt ℝ (fun u ↦ Q u τ) ξ :=
      (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        dsimp [Q]; ring)).differentiableAt
    rw [hcompat, partialSpace_apply]
    exact hQ_diff.hasDerivAt
  have hy_deriv_x : ∀ p ∈ B, HasDerivAt (fun ξ ↦ yMap ξ p.2) (Ψ p.1 p.2) p.1 := by
    intro ⟨ξ, τ⟩ ⟨hξ, hτ⟩
    have hslice_cont : ContinuousOn (fun u ↦ Ψ u τ) (Ioo (x₀ - δ) (x₀ + δ)) :=
      (hΨ_cont.mono hB_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ ⟨hu, hτ⟩
    have h_int : IntervalIntegrable (fun u ↦ Ψ u τ) volume x₀ ξ :=
      (hslice_cont.mono fun _ hu ↦
        uIcc_subset_Ioo_of_mem ⟨by linarith, by linarith⟩ hξ hu).intervalIntegrable
    have h_ca : ContinuousAt (fun u ↦ Ψ u τ) ξ :=
      hslice_cont.continuousAt (isOpen_Ioo.mem_nhds hξ)
    have h_sm : StronglyMeasurableAtFilter (fun u ↦ Ψ u τ) (𝓝 ξ) volume :=
      hslice_cont.stronglyMeasurableAtFilter isOpen_Ioo ξ hξ
    have h_ftc := intervalIntegral.integral_hasDerivAt_right h_int h_sm h_ca
    simpa [yMap] using h_ftc.add_const (∫ s in t₀..τ, Q x₀ s)
  have hy_deriv_t : ∀ p ∈ B, HasDerivAt (fun τ ↦ yMap p.1 τ) (Q p.1 p.2) p.2 := by
    intro ⟨ξ, τ⟩ ⟨hξ, hτ⟩
    have hsub_uIcc : uIcc x₀ ξ ×ˢ {τ} ⊆ B := fun ⟨u, s⟩ ⟨hu, hs⟩ ↦
      ⟨uIcc_subset_Ioo_of_mem ⟨by linarith, by linarith⟩ hξ hu, (mem_singleton_iff.mp hs) ▸ hτ⟩
    have hleib := hasDerivAt_intervalIntegral_moving hB_open hsub_uIcc
      (hasDerivAt_const τ x₀) (hasDerivAt_const τ ξ)
      (hΨ_cont.mono hB_sub) (hΨt_cont.mono hB_sub)
      fun q hq ↦ hasDerivAt_partialTime (hΨ_diff_t q (hB_sub hq))
    have hftc_x : (∫ u in x₀..ξ, partialTime Ψ u τ) = Q ξ τ - Q x₀ τ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Q u τ) ?_ ?_
      · intro u hu
        exact hQ_deriv_x (u, τ)
          (hB_sub ⟨uIcc_subset_Ioo_of_mem ⟨by linarith, by linarith⟩ hξ hu, hτ⟩)
      · exact ((hΨt_cont.mono hB_sub).comp (continuous_id.prodMk continuous_const).continuousOn
          fun u hu ↦
            ⟨uIcc_subset_Ioo_of_mem ⟨by linarith, by linarith⟩ hξ hu, hτ⟩).intervalIntegrable
    have hQ_t_cont : ContinuousOn (fun s ↦ Q x₀ s) (Ioo (t₀ - δ) (t₀ + δ)) :=
      (hQ_cont.mono hB_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨⟨by linarith, by linarith⟩, hs⟩
    have h_int_t : IntervalIntegrable (fun s ↦ Q x₀ s) volume t₀ τ :=
      (hQ_t_cont.mono fun _ hs ↦
        uIcc_subset_Ioo_of_mem ⟨by linarith, by linarith⟩ hτ hs).intervalIntegrable
    have h_ca_t : ContinuousAt (fun s ↦ Q x₀ s) τ :=
      hQ_t_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)
    have h_sm_t : StronglyMeasurableAtFilter (fun s ↦ Q x₀ s) (𝓝 τ) volume :=
      hQ_t_cont.stronglyMeasurableAtFilter isOpen_Ioo τ hτ
    have h_ftc_t := intervalIntegral.integral_hasDerivAt_right h_int_t h_sm_t h_ca_t
    have hleib' : HasDerivAt (fun s ↦ ∫ u in x₀..ξ, Ψ u s) (Q ξ τ - Q x₀ τ) τ := by
      simpa [hftc_x] using hleib
    exact (hleib'.add h_ftc_t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring)
  let L_of : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    Ψ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hy_fderiv : ∀ p ∈ B, HasFDerivAt (Function.uncurry yMap) (L_of p) p := fun p hp ↦
    hasFDerivAt_of_partial_derivs hB_open hp hy_deriv_x
      ((hΨ_cont.mono hB_sub).continuousAt (hB_open.mem_nhds hp)) (hy_deriv_t p hp)
  have hL_cont : ContinuousOn L_of B :=
    ((hΨ_cont.mono hB_sub).smul continuousOn_const).add
      ((hQ_cont.mono hB_sub).smul continuousOn_const)
  have hy_strict : HasStrictFDerivAt (Function.uncurry yMap) (L_of (x₀, t₀)) (x₀, t₀) :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.mono (hB_open.mem_nhds hp₀_B) hy_fderiv)
      (hL_cont.continuousAt (hB_open.mem_nhds hp₀_B))
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (yMap p.1 p.2, p.2)
  let e := solitonicTriangularEquiv (Ψ x₀ t₀) (Q x₀ t₀) (hΨ_ne (x₀, t₀) hp₀)
  have he_coe : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      (L_of (x₀, t₀)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; intro ⟨dz, dt⟩; ext <;> simp [e, solitonicTriangularEquiv, L_of]
  have hF_strict : HasStrictFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x₀, t₀) := by
    rw [he_coe]
    exact hy_strict.prodMk (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, t₀)))
  let G : ℝ × ℝ → ℝ × ℝ := hF_strict.localInverse F e (x₀, t₀)
  let x : ℝ → ℝ → ℝ := fun η τ ↦ (G (η, τ)).1
  let ρ : ℝ → ℝ → ℝ := fun η τ ↦ (Ψ (x η τ) τ)⁻¹
  have hy₀ : yMap x₀ t₀ = 0 := by simp [yMap]
  have hF₀ : F (x₀, t₀) = (0, t₀) := by simp [F, hy₀]
  have hx₀ : x 0 t₀ = x₀ := by
    have h := hF_strict.localInverse_apply_image
    rw [hF₀] at h
    exact congrArg Prod.fst h
  have hG_target : (0, t₀) ∈ (hF_strict.toOpenPartialHomeomorph F).target := by
    rw [← hF₀]; exact hF_strict.image_mem_toOpenPartialHomeomorph_target
  have hG_right : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t₀), F (G q) = q := by
    have h := (hF_strict.toOpenPartialHomeomorph F).eventually_right_inverse hG_target
    simpa [G, hF_strict.localInverse_def, hF_strict.toOpenPartialHomeomorph_coe] using h
  have hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t₀), yMap (x q.1 q.2) q.2 = q.1 := by
    filter_upwards [hG_right] with q hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    dsimp [F, x] at h1 h2 ⊢
    rwa [h2] at h1
  have hx_cont : ContinuousAt (Function.uncurry x) (0, t₀) := by
    have hG_cont := hF_strict.localInverse_continuousAt
    rw [hF₀] at hG_cont
    exact continuousAt_fst.comp hG_cont
  have hLx : L_of (x₀, t₀) (1, 0) = Ψ x₀ t₀ := by simp [L_of]
  have hLt : L_of (x₀, t₀) (0, 1) = Q x₀ t₀ := by simp [L_of]
  have hA3 := appendix_A2_inv_to_A3 hy_strict hLx hLt (hΨ_ne (x₀, t₀) hp₀) hy₀ hx₀ hx_cont hinv
  have hG_cont_nhds : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t₀), ContinuousAt G q := by
    filter_upwards [(hF_strict.toOpenPartialHomeomorph F).open_target.mem_nhds hG_target] with
      q hq
    exact (hF_strict.toOpenPartialHomeomorph F).continuousOn_symm.continuousAt
      ((hF_strict.toOpenPartialHomeomorph F).open_target.mem_nhds hq)
  have hx_B_nhds : ∀ᶠ η in 𝓝 (0 : ℝ), (x η t₀, t₀) ∈ B := by
    have htend : Tendsto (fun η ↦ (x η t₀, t₀)) (𝓝 0) (𝓝 (x₀, t₀)) := by
      have h_slice0 : Tendsto (fun η : ℝ ↦ (η, t₀)) (𝓝 0) (𝓝 (0, t₀)) := by
        rw [nhds_prod_eq]; exact tendsto_id.prodMk tendsto_const_nhds
      have h1 : Tendsto (fun η ↦ x η t₀) (𝓝 0) (𝓝 (x 0 t₀)) := hx_cont.tendsto.comp h_slice0
      rw [hx₀] at h1
      rw [nhds_prod_eq]
      exact h1.prodMk tendsto_const_nhds
    exact htend.eventually (hB_open.mem_nhds hp₀_B)
  have hinv_slice : ∀ᶠ η in 𝓝 (0 : ℝ),
      (fun ζ ↦ yMap (x ζ t₀) t₀) =ᶠ[𝓝 η] id := by
    have h_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t₀), ∀ᶠ q' in 𝓝 q, yMap (x q'.1 q'.2) q'.2 = q'.1 :=
      hinv.eventually_nhds
    have h_slice : ∀ᶠ η in 𝓝 (0 : ℝ),
        ∀ᶠ q' in 𝓝 (η, t₀), yMap (x q'.1 q'.2) q'.2 = q'.1 :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually h_ev
    filter_upwards [h_slice] with η hη
    exact (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hη
  have hx_cont_slice : ∀ᶠ η in 𝓝 (0 : ℝ), ContinuousAt (fun ζ ↦ x ζ t₀) η := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hG_cont_nhds]
      with η hη
    have h_sliceη : Tendsto (fun ζ : ℝ ↦ (ζ, t₀)) (𝓝 η) (𝓝 (η, t₀)) := by
      rw [nhds_prod_eq]; exact tendsto_id.prodMk tendsto_const_nhds
    exact continuousAt_fst.tendsto.comp (hη.tendsto.comp h_sliceη)
  have hxy_nhds : ∀ᶠ η in 𝓝 (0 : ℝ), partialSpace x η t₀ = ρ η t₀ := by
    filter_upwards [hx_B_nhds, hx_cont_slice, hinv_slice] with η hηB hη_cont hη_inv
    have h_yderiv := hy_deriv_x (x η t₀, t₀) hηB
    have h_xderiv := h_yderiv.of_local_left_inverse hη_cont (hΨ_ne _ (hB_sub hηB)) hη_inv
    rw [partialSpace_apply, h_xderiv.deriv]
  have hx_diff0 : DifferentiableAt ℝ (fun η ↦ x η t₀) 0 := by
    have hne : deriv (fun η ↦ x η t₀) 0 ≠ 0 := by
      rw [← partialSpace_apply, hxy_nhds.self_of_nhds]
      exact inv_ne_zero (by simpa [x, hx₀] using hΨ_ne (x₀, t₀) hp₀)
    exact differentiableAt_of_deriv_ne_zero hne
  have hΨ_nhds : ∀ᶠ η in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t₀) (x η t₀) ∧ Ψ (x η t₀) t₀ ≠ 0 := by
    filter_upwards [hx_B_nhds] with η hηB
    exact ⟨hΨ_diff_x _ (hB_sub hηB), hΨ_ne _ (hB_sub hηB)⟩
  have hA3' : partialTime x 0 t₀ = -ρ 0 t₀ * Q (x 0 t₀) t₀ := by
    simpa only [ρ] using hA3.2
  have hA4 : IsSolitonicReciprocalSystemA4 α β m x ρ 0 t₀ :=
    appendix_solitonic_A1_to_A4 hxy_nhds (Filter.Eventually.of_forall fun _ ↦ rfl) hx_diff0
      hΨ_nhds (by simpa [hx₀] using hΨ2_diff_xx (x₀, t₀) hp₀) hA3'
  refine ⟨yMap, x, ρ, hy₀, hx₀, ?_, hinv, hA3', hA4⟩
  filter_upwards [hB_open.mem_nhds hp₀_B] with p hpB
  rw [partialSpace_apply, partialTime_apply]
  exact ⟨(hy_deriv_x p hpB).deriv, (hy_deriv_t p hpB).deriv⟩

/-! ### 3. Time Reversal `(A4) → (A5)`, Specializations, and Canonical mKdV -/

/-- Time-reversal (`t ↦ -t`) reduction of the reciprocal system (A4) to the third-order evolution
equation (A5) (`main.tex:819-825`). -/
theorem appendix_solitonic_A4_time_reversal_to_A5
    {α β m : ℝ} {x ρ xRev : ℝ → ℝ → ℝ} {y t : ℝ}
    (hA4 : IsSolitonicReciprocalSystemA4 α β m x ρ y (-t))
    (hρ_yy : partialSpace2 ρ y (-t) = partialSpace3 x y (-t))
    (hx_val : xRev y t = x y (-t))
    (hxt_rev : partialTime xRev y t = -partialTime x y (-t))
    (hxy_rev : partialSpace xRev y t = partialSpace x y (-t))
    (hxyyy_rev : partialSpace3 xRev y t = partialSpace3 x y (-t)) :
    IsSolitonicM2KdVEqA5 α β m xRev y t := by
  rw [isSolitonicReciprocalSystemA4_iff] at hA4
  rcases hA4 with ⟨hxy, hxt⟩
  rw [isSolitonicM2KdVEqA5_iff, hxt_rev, hxt, hρ_yy, ← hxy, hx_val, hxy_rev, hxyyy_rev]
  ring

/-- Direct calculus version of `appendix_solitonic_A4_time_reversal_to_A5` for the time-reversed
field `fun η τ ↦ x η (-τ)`, proving the spatial and temporal derivative relations directly from
`partialSpace`, `partialSpace3`, and `partialTime` (`main.tex:819-825`). -/
theorem appendix_solitonic_A4_neg_time_to_A5
    {α β m : ℝ} {x ρ : ℝ → ℝ → ℝ} {y t : ℝ}
    (hA4 : IsSolitonicReciprocalSystemA4 α β m x ρ y (-t))
    (hxy_nhds : ∀ᶠ η in 𝓝 y, partialSpace x η (-t) = ρ η (-t))
    (hdiff_t : DifferentiableAt ℝ (fun τ ↦ x y τ) (-t)) :
    IsSolitonicM2KdVEqA5 α β m (fun η τ ↦ x η (-τ)) y t := by
  have hρ_yy : partialSpace2 ρ y (-t) = partialSpace3 x y (-t) := by
    rw [partialSpace2_apply, partialSpace3_apply]
    have hfun : (fun ξ ↦ ρ ξ (-t)) =ᶠ[𝓝 y] fun ξ ↦ deriv (fun ζ ↦ x ζ (-t)) ξ :=
      hxy_nhds.mono fun ξ hξ ↦ by dsimp only; rw [← hξ, partialSpace_apply]
    have hderiv_fun :
        deriv (fun ξ ↦ ρ ξ (-t)) =ᶠ[𝓝 y] deriv (fun ξ ↦ deriv (fun ζ ↦ x ζ (-t)) ξ) :=
      hfun.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq
    exact hderiv_fun.deriv_eq
  have hxt_rev : partialTime (fun η τ ↦ x η (-τ)) y t = -partialTime x y (-t) := by
    rw [partialTime_apply, partialTime_apply]
    have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
    have hcomp : HasDerivAt (fun τ ↦ x y (-τ)) (deriv (fun τ ↦ x y τ) (-t) * (-1)) t :=
      hdiff_t.hasDerivAt.comp t hneg
    rw [hcomp.deriv]; ring
  have hxy_rev : partialSpace (fun η τ ↦ x η (-τ)) y t = partialSpace x y (-t) := by
    rw [partialSpace_apply, partialSpace_apply]
  have hxyyy_rev : partialSpace3 (fun η τ ↦ x η (-τ)) y t = partialSpace3 x y (-t) := by
    rw [partialSpace3_apply, partialSpace3_apply]
  exact appendix_solitonic_A4_time_reversal_to_A5 hA4 hρ_yy rfl hxt_rev hxy_rev hxyyy_rev

/-- Specialization of (A5) to `m = 2`, `α = 3`, `β = -3`, yielding the canonical `m^2`KdV
(modified-modified Korteweg-de Vries) equation (`main.tex:826-827`). -/
theorem appendix_canonical_m2KdV_specialization (x : ℝ → ℝ → ℝ) (y t : ℝ) :
    IsSolitonicM2KdVEqA5 3 (-3) 2 x y t ↔
      partialTime x y t =
        partialSpace3 x y t - (1 / 2) * (partialSpace x y t) ^ 3 +
          (3 / 2) * partialSpace x y t *
            (Real.exp (2 * x y t) + Real.exp (-2 * x y t)) := by
  rw [isSolitonicM2KdVEqA5_iff]
  constructor <;> intro h <;> linarith

/-- Specialization of (A5) to `α = 0`, `β = 0`, yielding the potential mKdV equation
`x_t = x_{yyy} - (1 / 2) * x_y^3` (`main.tex:829-830`). -/
theorem appendix_mKdV_specialization (m : ℝ) (x : ℝ → ℝ → ℝ) (y t : ℝ) :
    IsSolitonicM2KdVEqA5 0 0 m x y t ↔
      partialTime x y t =
        partialSpace3 x y t - (1 / 2) * (partialSpace x y t) ^ 3 := by
  rw [isSolitonicM2KdVEqA5_iff]
  simp

private theorem differentiableAt_partialSpace_of_contDiffAt {u : ℝ → ℝ → ℝ} {y t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (y, t)) :
    DifferentiableAt ℝ (fun η ↦ partialSpace u η t) y := by
  have hu1 : ContDiffAt ℝ 1 (Function.uncurry u) (y, t) := hu.of_le (by simp)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (y, t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev_diff : ∀ᶠ p : ℝ × ℝ in 𝓝 (y, t), DifferentiableAt ℝ (Function.uncurry u) p :=
    (hu1.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have h_ps_eq : (fun η ↦ partialSpace u η t) =ᶠ[𝓝 y]
      fun η ↦ fderiv ℝ (Function.uncurry u) (η, t) (1, 0) :=
    ((continuous_id.continuousAt.prodMk continuousAt_const).tendsto.eventually hev_diff).mono
      fun ξ hξ ↦ by
        have hcomp : HasDerivAt (Function.uncurry u ∘ fun ζ ↦ (ζ, t))
            (fderiv ℝ (Function.uncurry u) (ξ, t) (1, 0)) ξ :=
          hξ.hasFDerivAt.comp_hasDerivAt ξ
            (HasDerivAt.prodMk (hasDerivAt_id' ξ) (hasDerivAt_const ξ t))
        dsimp only
        rw [partialSpace_apply]
        exact hcomp.deriv
  have h_eval : HasFDerivAt (fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, t))) (y, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (y, t)
      hfderiv_diff.hasFDerivAt
  have h_slice := h_eval.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y t))
  exact (h_slice.differentiableAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_of_eventuallyEq h_ps_eq

/-- Differentiating the potential mKdV equation (A5) at `α = β = 0` with respect to `y` yields
the canonical defocusing mKdV equation `v_t = v_{yyy} - (3 / 2) * v^2 * v_y` for `v = x_y`
(`main.tex:829`). -/
theorem appendix_mKdV_derivative_eq {m : ℝ} {x : ℝ → ℝ → ℝ} {y t : ℝ}
    (hA5 : ∀ᶠ η in 𝓝 y, IsSolitonicM2KdVEqA5 0 0 m x η t)
    (hc2 : ContDiffAt ℝ 2 (Function.uncurry x) (y, t))
    (hd3 : DifferentiableAt ℝ (fun η ↦ partialSpace3 x η t) y) :
    IsCanonicalMKdVEq (partialSpace x) y t := by
  rw [isCanonicalMKdVEq_iff]
  have hd1 : DifferentiableAt ℝ (fun η ↦ partialSpace x η t) y :=
    differentiableAt_partialSpace_of_contDiffAt hc2
  have hpt_eq : (fun η ↦ partialTime x η t) =ᶠ[𝓝 y]
      fun η ↦ partialSpace3 x η t - (1 / 2) * (partialSpace x η t) ^ 3 :=
    hA5.mono fun η hη ↦ (appendix_mKdV_specialization m x η t).mp hη
  have h3 : HasDerivAt (fun η ↦ partialSpace3 x η t)
      (partialSpace3 (partialSpace x) y t) y := by
    have hfn : partialSpace3 (partialSpace x) y t = deriv (fun η ↦ partialSpace3 x η t) y := by
      rw [partialSpace3_apply, partialSpace_def, partialSpace3_def]
    rw [hfn]
    exact hd3.hasDerivAt
  have h1 : HasDerivAt (fun η ↦ (1 / 2) * (partialSpace x η t) ^ 3)
      ((1 / 2) * (((3 : ℕ) : ℝ) * (partialSpace x y t) ^ (3 - 1) *
        partialSpace (partialSpace x) y t)) y :=
    ((hasDerivAt_partialSpace hd1).pow 3).const_mul (1 / 2)
  have hdiff : HasDerivAt
      (fun η ↦ partialSpace3 x η t - (1 / 2) * (partialSpace x η t) ^ 3)
      (partialSpace3 (partialSpace x) y t -
        (3 / 2) * (partialSpace x y t) ^ 2 * partialSpace (partialSpace x) y t) y := by
    convert h3.sub h1 using 1; norm_num; ring
  rw [← partialSpace_partialTime_eq hc2, partialSpace_apply, hpt_eq.deriv_eq, hdiff.deriv]

/-- Non-vacuity witness for the Appendix solitonic equations (A1), (A4), (A5), and the canonical
mKdV reduction: `x(y, t) = y + (1 / 2) * t` with `ρ(y, t) = 1` and `Ψ(x, t) = 1` satisfies
`Ψ ≠ 0`, (A1), (A4), (A5) for `α = β = 0`, and `IsCanonicalMKdVEq (partialSpace xRev)`. -/
theorem appendix_solitonic_reduction_nonvacuous (m : ℝ) :
    ∃ (Ψ x ρ : ℝ → ℝ → ℝ),
      (∀ ξ τ, Ψ ξ τ ≠ 0) ∧
      (∀ y t, IsSolitonicSourceEqA1 0 0 m Ψ (x y t) t) ∧
      (∀ y t, IsSolitonicReciprocalSystemA4 0 0 m x ρ y t) ∧
      (∀ y t, IsSolitonicM2KdVEqA5 0 0 m (fun η τ ↦ x η (-τ)) y t) ∧
      (∀ y t, IsCanonicalMKdVEq (partialSpace (fun η τ ↦ x η (-τ))) y t) := by
  let Ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let x : ℝ → ℝ → ℝ := fun y t ↦ y + (1 / 2) * t
  let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hxy : ∀ y t, partialSpace x y t = 1 := fun y t ↦ by
    rw [partialSpace_apply]
    have hd : HasDerivAt (fun η ↦ η + (1 / 2) * t) (1 + 0) y :=
      (hasDerivAt_id' y).add (hasDerivAt_const y ((1 / 2) * t))
    rw [hd.deriv]; ring
  have hxt : ∀ y t, partialTime x y t = 1 / 2 := fun y t ↦ by
    rw [partialTime_apply]
    have hd : HasDerivAt (fun τ ↦ y + (1 / 2) * τ) (0 + (1 / 2) * 1) t :=
      (hasDerivAt_const t y).add ((hasDerivAt_id' t).const_mul (1 / 2))
    rw [hd.deriv]; ring
  have hρ_yy : ∀ y t, partialSpace2 ρ y t = 0 := fun y t ↦ by
    rw [partialSpace2_apply]
    have hfn : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hfn]; exact deriv_const y (0 : ℝ)
  have hA4 : ∀ y t, IsSolitonicReciprocalSystemA4 0 0 m x ρ y t := fun y t ↦ by
    rw [isSolitonicReciprocalSystemA4_iff, hxy, hxt, hρ_yy]
    refine ⟨rfl, ?_⟩
    dsimp only [ρ]; ring
  have hA5 : ∀ y t, IsSolitonicM2KdVEqA5 0 0 m (fun η τ ↦ x η (-τ)) y t := fun y t ↦
    appendix_solitonic_A4_neg_time_to_A5 (hA4 y (-t))
      (Filter.Eventually.of_forall fun η ↦ hxy η (-t))
      ((hasDerivAt_const (-t) y).add ((hasDerivAt_id' (-t)).const_mul (1 / 2))).differentiableAt
  refine ⟨Ψ, x, ρ, fun _ _ ↦ one_ne_zero, fun y t ↦ ?_, hA4, hA5, fun y t ↦ ?_⟩
  · rw [isSolitonicSourceEqA1_iff, partialTime_apply, deriv_const t (1 : ℝ)]
    have hpow : (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) = fun _ _ ↦ (1 : ℝ) := by
      ext ξ τ; dsimp only [Ψ]; norm_num
    rw [hpow, partialSpace3_apply, partialSpace_apply]
    have hfn1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    have hfn2 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hfn1, hfn2, deriv_const]; ring
  · have hc2 : ContDiffAt ℝ 2 (Function.uncurry (fun η τ ↦ x η (-τ))) (y, t) := by
      have hfn : Function.uncurry (fun η τ ↦ x η (-τ)) = fun p : ℝ × ℝ ↦ p.1 + (1 / 2) * (-p.2) :=
        rfl
      rw [hfn]
      exact (contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd.neg))
    have hd3 : DifferentiableAt ℝ
        (fun η ↦ partialSpace3 (fun ζ τ ↦ x ζ (-τ)) η t) y := by
      have hfn3 : (fun η ↦ partialSpace3 (fun ζ τ ↦ x ζ (-τ)) η t) = fun _ ↦ 0 := by
        ext η
        have h1 : deriv (fun ζ ↦ x ζ (-t)) = fun _ ↦ 1 := by
          ext ζ; simpa [partialSpace_apply] using hxy ζ (-t)
        have h2 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
        rw [partialSpace3_apply, h1, h2, deriv_const]
      rw [hfn3]
      exact differentiableAt_const 0
    exact appendix_mKdV_derivative_eq (Filter.Eventually.of_forall fun η ↦ hA5 η t) hc2 hd3

/-- Non-constant exponential-source non-vacuity witness for `appendix_A1_A2_to_A4` with
`α = -3`, `β = 0`, `m = 2`, and `Ψ(x, t) = 1 / √(exp (2 * x) + 1)` on `Set.univ` at `(0, 0)`. -/
theorem appendix_A1_A2_to_A4_nonvacuous :
    ∃ (Ψ yMap x ρ : ℝ → ℝ → ℝ),
      (∀ p : ℝ × ℝ, Ψ p.1 p.2 ≠ 0) ∧
      (∀ p : ℝ × ℝ, Ψ p.1 p.2 ≠ Ψ (p.1 + 1) p.2) ∧
      (∀ p : ℝ × ℝ, IsSolitonicSourceEqA1 (-3) 0 2 Ψ p.1 p.2) ∧
      yMap 0 0 = 0 ∧
      x 0 0 = 0 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
        partialSpace yMap p.1 p.2 = Ψ p.1 p.2 ∧
        partialTime yMap p.1 p.2 =
          (1 / 2) * (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) p.1 p.2 -
            (Ψ p.1 p.2) ^ (-2 : ℤ)) +
            ((-3 : ℝ) / 2) * Real.exp (2 * p.1) - ((0 : ℝ) / 2) * Real.exp (-2 * p.1)) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), yMap (x q.1 q.2) q.2 = q.1) ∧
      IsSolitonicReciprocalSystemA4 (-3) 0 2 x ρ 0 0 := by
  let Ψ : ℝ → ℝ → ℝ := fun ξ _ ↦ 1 / Real.sqrt (Real.exp (2 * ξ) + 1)
  have hbase_pos : ∀ ξ : ℝ, 0 < Real.exp (2 * ξ) + 1 := fun ξ ↦ by
    linarith [Real.exp_pos (2 * ξ)]
  have hsqrt_pos : ∀ ξ : ℝ, 0 < Real.sqrt (Real.exp (2 * ξ) + 1) := fun ξ ↦
    Real.sqrt_pos.mpr (hbase_pos ξ)
  have hΨ_ne : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), Ψ p.1 p.2 ≠ 0 := fun p _ ↦
    one_div_ne_zero (hsqrt_pos p.1).ne'
  have hΨ_inv2 : (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) = fun η _ ↦ Real.exp (2 * η) + 1 := by
    ext η _
    dsimp [Ψ]
    rw [one_div, inv_zpow', show (-(-2 : ℤ) : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast]
    exact Real.sq_sqrt (hbase_pos η).le
  have hΨ_inv2_x : ∀ τ : ℝ,
      (fun ξ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) = fun ξ ↦ Real.exp (2 * ξ) + 1 := fun τ ↦
    funext fun ξ ↦ congrFun (congrFun hΨ_inv2 ξ) τ
  have hd_exp2 : ∀ ξ : ℝ,
      HasDerivAt (fun η ↦ Real.exp (2 * η) + 1) (2 * Real.exp (2 * ξ)) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun η ↦ 2 * η) 2 ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul 2
    have h2 := h1.exp.add (hasDerivAt_const ξ (1 : ℝ))
    convert h2 using 1; ring
  have hps1 : ∀ ξ τ : ℝ,
      partialSpace (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ τ = 2 * Real.exp (2 * ξ) := fun ξ τ ↦ by
    rw [partialSpace_apply, hΨ_inv2_x τ]
    exact (hd_exp2 ξ).deriv
  have hd_ps1 : ∀ ξ : ℝ,
      HasDerivAt (fun η ↦ 2 * Real.exp (2 * η)) (4 * Real.exp (2 * ξ)) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun η ↦ 2 * η) 2 ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul 2
    have h2 := h1.exp.const_mul (2 : ℝ)
    convert h2 using 1; ring
  have hps2 : ∀ ξ τ : ℝ,
      partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ τ = 4 * Real.exp (2 * ξ) := fun ξ τ ↦ by
    rw [partialSpace2_apply, hΨ_inv2_x τ]
    have hfn : deriv (fun η ↦ Real.exp (2 * η) + 1) = fun η ↦ 2 * Real.exp (2 * η) :=
      funext fun η ↦ (hd_exp2 η).deriv
    rw [hfn]
    exact (hd_ps1 ξ).deriv
  have hd_ps2 : ∀ ξ : ℝ,
      HasDerivAt (fun η ↦ 4 * Real.exp (2 * η)) (8 * Real.exp (2 * ξ)) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun η ↦ 2 * η) 2 ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul 2
    have h2 := h1.exp.const_mul (4 : ℝ)
    convert h2 using 1; ring
  have hps3 : ∀ ξ τ : ℝ,
      partialSpace3 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)) ξ τ = 8 * Real.exp (2 * ξ) := fun ξ τ ↦ by
    rw [partialSpace3_apply, hΨ_inv2_x τ]
    have hfn1 : deriv (fun η ↦ Real.exp (2 * η) + 1) = fun η ↦ 2 * Real.exp (2 * η) :=
      funext fun η ↦ (hd_exp2 η).deriv
    have hfn2 : deriv (fun η ↦ 2 * Real.exp (2 * η)) = fun η ↦ 4 * Real.exp (2 * η) :=
      funext fun η ↦ (hd_ps1 η).deriv
    rw [hfn1, hfn2]
    exact (hd_ps2 ξ).deriv
  have hpt : ∀ ξ τ : ℝ, partialTime Ψ ξ τ = 0 := fun ξ τ ↦ by
    rw [partialTime_apply]
    exact deriv_const τ (Ψ ξ 0)
  have hA1 : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), IsSolitonicSourceEqA1 (-3) 0 2 Ψ p.1 p.2 := by
    intro p _
    rw [isSolitonicSourceEqA1_iff, hpt, hps3, hps1]
    ring
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) Set.univ := by
    have hcont : Continuous (Function.uncurry Ψ) :=
      continuous_const.div
        (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).add
          continuous_const).sqrt)
        fun p ↦ (hsqrt_pos p.1).ne'
    exact hcont.continuousOn
  have hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ)) Set.univ := by
    have hfn : Function.uncurry (partialTime Ψ) = fun _ ↦ (0 : ℝ) := by
      ext p; exact hpt p.1 p.2
    rw [hfn]
    exact continuousOn_const
  have hΨ2_xx_cont : ContinuousOn
      (Function.uncurry (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ)))) Set.univ := by
    have hfn : Function.uncurry (partialSpace2 (fun η s ↦ (Ψ η s) ^ (-2 : ℤ))) =
        fun p : ℝ × ℝ ↦ 4 * Real.exp (2 * p.1) := by
      ext p; exact hps2 p.1 p.2
    rw [hfn]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn
  have hΨ_diff_x : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ p.2) p.1 := fun p _ ↦ by
    have hsqrt_diff : DifferentiableAt ℝ (fun ξ ↦ Real.sqrt (Real.exp (2 * ξ) + 1)) p.1 :=
      (hd_exp2 p.1).differentiableAt.sqrt (hbase_pos p.1).ne'
    have hinv_diff : DifferentiableAt ℝ (fun ξ ↦ (Real.sqrt (Real.exp (2 * ξ) + 1))⁻¹) p.1 :=
      hsqrt_diff.inv (hsqrt_pos p.1).ne'
    have hfn : (fun ξ ↦ Ψ ξ p.2) = fun ξ ↦ (Real.sqrt (Real.exp (2 * ξ) + 1))⁻¹ := by
      ext ξ; simp [Ψ]
    rw [hfn]
    exact hinv_diff
  have hΨ_diff_t : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      DifferentiableAt ℝ (fun τ ↦ Ψ p.1 τ) p.2 := fun p _ ↦ differentiableAt_const _
  have hΨ2_diff_xx : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), DifferentiableAt ℝ
      (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ p.2) p.1 := fun p _ ↦ by
    have hfn : (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ p.2) =
        fun ξ ↦ 2 * Real.exp (2 * ξ) := funext fun ξ ↦ hps1 ξ p.2
    rw [hfn]
    exact (hd_ps1 p.1).differentiableAt
  have hΨ2_diff_xxx : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), DifferentiableAt ℝ
      (fun ξ ↦ partialSpace2 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ p.2) p.1 := fun p _ ↦ by
    have hfn : (fun ξ ↦ partialSpace2 (fun η τ ↦ (Ψ η τ) ^ (-2 : ℤ)) ξ p.2) =
        fun ξ ↦ 4 * Real.exp (2 * ξ) := funext fun ξ ↦ hps2 ξ p.2
    rw [hfn]
    exact (hd_ps2 p.1).differentiableAt
  obtain ⟨yMap, x, ρ, hy₀, hx₀, hy_eq, hinv, _, hA4⟩ :=
    appendix_A1_A2_to_A4 (by norm_num : (2 : ℝ) ≠ 0) isOpen_univ (mem_univ (0, 0))
      hA1 hΨ_ne hΨ_cont hΨt_cont hΨ2_xx_cont hΨ_diff_x hΨ_diff_t hΨ2_diff_xx hΨ2_diff_xxx
  refine ⟨Ψ, yMap, x, ρ, fun p ↦ hΨ_ne p (mem_univ p), ?_,
    fun p ↦ hA1 p (mem_univ p), hy₀, hx₀, ?_, hinv, hA4⟩
  · intro p h_eq
    have hpow := congrArg (fun r : ℝ ↦ r ^ (-2 : ℤ)) h_eq
    have h1 : (Ψ p.1 p.2) ^ (-2 : ℤ) = Real.exp (2 * p.1) + 1 :=
      congrFun (congrFun hΨ_inv2 p.1) p.2
    have h2 : (Ψ (p.1 + 1) p.2) ^ (-2 : ℤ) = Real.exp (2 * (p.1 + 1)) + 1 :=
      congrFun (congrFun hΨ_inv2 (p.1 + 1)) p.2
    rw [h1, h2] at hpow
    have hlt : Real.exp (2 * p.1) < Real.exp (2 * (p.1 + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  · exact hy_eq

end Papers.arxiv_2501_08746
