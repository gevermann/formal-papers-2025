module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci,
   "Stability and Self-Organized Patterns in Coupled Ecohydrological--Fire Dynamics: A Model of
   Vegetation--Rainfall--Bushfire Interactions", arXiv:2509.04766 (v1),
   https://arxiv.org/abs/2509.04766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04766.Model
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Diffusive Stabilization of High-Frequency Perturbations (Theorem `TUT`)

This module formalizes Section 3 of Dipierro and Valdinoci (`arXiv:2509.04766v1`), establishing
high-frequency diffusive stabilization of the coexistence equilibrium `E₁ = (f_⋆, v_⋆, w_⋆)` under
standard Lean axioms:

1. **Single-mode perturbation ansatz (`\eqref{0dojc320yjyouj-3erfg2}`)**:
   `singleModePerturbation` expands `(f, v, w)` around `E₁` along a spatial wavevector
   `k : EuclideanSpace ℝ (Fin n)` with amplitude `ρ : ℝ` and sine/cosine mode amplitudes
   `X₁ X₂ : ℝ → Fin 3 → ℝ`.
2. **Mode matrix (`\eqref{AMATRIX}`) and PDE-to-ODE reduction (`\eqref{iu0dwojcrm98b-0n.m890o}`)**:
   `ModelParams.modeMatrix` defines the `3 × 3` wavenumber-dependent linearized operator `A(μ)`,
   and `isLinearizedPDESolution_singleModePerturbation` /
   `isLinearizedPDESolution_singleModePerturbation_iff` establish the exact equivalence between
   solving `IsLinearizedPDESolution` on `EuclideanSpace ℝ (Fin n)` and solving `Ẋ = A(‖k‖²) X`.
3. **Characteristic polynomial (`\eqref{coeffA0987:CPSD}`, `\eqref{coeffA0987}`) and Hurwitz cubic
   (`\eqref{bcoff6479832iPRE}`, `\eqref{bcoff6479832i}`)**: explicit formulas and strict positivity
   of `modeCoeffA₂`, `modeCoeffA₁`, `modeCoeffA₀` for `0 ≤ μ`, together with the Routh–Hurwitz
   determinant identity `a₁(μ) a₂(μ) - a₀(μ) = b₃ μ³ + b₂ μ² + b₁ μ + b₀`, strict positivity of
   `b₃, b₂, b₁`, and `b₀ = δ ζ v_⋆ w_⋆ Υ`.
4. **Stability preservation when `0 ≤ Υ` and Theorem `TUT`**: when `0 ≤ Υ`,
   `A(μ)` is Hurwitz stable for every `μ > 0`; unconditionally (even when `Υ < 0`),
   `hurwitzPoly p μ → +∞` as `μ → +∞`, yielding a uniform threshold `k₀ > 0` such that
   `A(‖k‖²)` is Hurwitz stable (`theorem_TUT_matrix`) and every single-mode linearized perturbation
   decays exponentially to `E₁` (`theorem_TUT`, `theorem_TUT_linearizedPDE`) whenever `k₀ ≤ ‖k‖`.

## Main declarations

* `singleModePerturbation`, `contDiffAt_singleMode_component`, `laplacian_singleMode_component`,
  `isLinearizedPDESolution_singleModePerturbation`,
  `isLinearizedPDESolution_singleModePerturbation_iff`.
* `ModelParams.modeMatrix`, `ModelParams.modeCoeffA₂`, `ModelParams.modeCoeffA₁`,
  `ModelParams.modeCoeffA₀`, `ModelParams.charpoly_modeMatrix`.
* `ModelParams.hurwitzB₃`, `ModelParams.hurwitzB₂`, `ModelParams.hurwitzB₁`,
  `ModelParams.hurwitzB₀`, `ModelParams.hurwitzPoly`, `ModelParams.hurwitzPoly_eq`.
* `ModelParams.isHurwitzStable_modeMatrix_of_upsilon_nonneg`,
  `ModelParams.tendsto_hurwitzPoly_atTop`.
* `theorem_TUT_matrix`, `theorem_TUT`, `theorem_TUT_linearizedPDE`,
  `tendsto_singleModePerturbation_atTop_E₁`.

## Source correspondence

- Source file: `FTuring-250804.tex` (`arXiv:2509.04766v1`),
  Section 3.
- Equations `\eqref{0dojc320yjyouj-3erfg2}`, `\eqref{iu0dwojcrm98b-0n.m890o}`, `\eqref{AMATRIX}`,
  `\eqref{coeffA0987:CPSD}`, `\eqref{coeffA0987}`, `\eqref{coeffA0987:pos}`,
  `\eqref{bcoff6479832iPRE}`, `\eqref{bcoff6479832i}`, `\eqref{coeffA0987:pos12}`, and
  Theorem `\label{TUT}`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Laplacian InnerProductSpace

namespace Papers.arxiv_2509_04766

/-! ### 1. Single-Mode Perturbation Ansatz and Spatial Laplacian Identities -/

/-- Single-mode perturbation ansatz (`\eqref{0dojc320yjyouj-3erfg2}`) around the coexistence
equilibrium `E₁ = (f_⋆, v_⋆, w_⋆)` along wavevector `k : EuclideanSpace ℝ (Fin n)` with amplitude
`ρ : ℝ` and sine/cosine mode trajectories `X₁ X₂ : ℝ → Fin 3 → ℝ`. -/
noncomputable def singleModePerturbation {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ) :
    (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :=
  (fun x t ↦ p.fStar + ρ * (X₁ t 0 * Real.sin ⟪k, x⟫_ℝ + X₂ t 0 * Real.cos ⟪k, x⟫_ℝ),
   fun x t ↦ p.vStar + ρ * (X₁ t 1 * Real.sin ⟪k, x⟫_ℝ + X₂ t 1 * Real.cos ⟪k, x⟫_ℝ),
   fun x t ↦ p.wStar + ρ * (X₁ t 2 * Real.sin ⟪k, x⟫_ℝ + X₂ t 2 * Real.cos ⟪k, x⟫_ℝ))

/-- Definitional unfolding of `singleModePerturbation`. -/
theorem singleModePerturbation_def {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ) :
    singleModePerturbation p k ρ X₁ X₂ =
      (fun x t ↦ p.fStar + ρ * (X₁ t 0 * Real.sin ⟪k, x⟫_ℝ + X₂ t 0 * Real.cos ⟪k, x⟫_ℝ),
       fun x t ↦ p.vStar + ρ * (X₁ t 1 * Real.sin ⟪k, x⟫_ℝ + X₂ t 1 * Real.cos ⟪k, x⟫_ℝ),
       fun x t ↦ p.wStar + ρ * (X₁ t 2 * Real.sin ⟪k, x⟫_ℝ + X₂ t 2 * Real.cos ⟪k, x⟫_ℝ)) :=
  rfl

/-- Fire component `f` of `singleModePerturbation`. -/
@[simp, grind =]
theorem singleModePerturbation_fst {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (singleModePerturbation p k ρ X₁ X₂).1 x t =
      p.fStar + ρ * (X₁ t 0 * Real.sin ⟪k, x⟫_ℝ + X₂ t 0 * Real.cos ⟪k, x⟫_ℝ) :=
  rfl

/-- Vegetation component `v` of `singleModePerturbation`. -/
@[simp, grind =]
theorem singleModePerturbation_snd_fst {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (singleModePerturbation p k ρ X₁ X₂).2.1 x t =
      p.vStar + ρ * (X₁ t 1 * Real.sin ⟪k, x⟫_ℝ + X₂ t 1 * Real.cos ⟪k, x⟫_ℝ) :=
  rfl

/-- Water component `w` of `singleModePerturbation`. -/
@[simp, grind =]
theorem singleModePerturbation_snd_snd {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (singleModePerturbation p k ρ X₁ X₂).2.2 x t =
      p.wStar + ρ * (X₁ t 2 * Real.sin ⟪k, x⟫_ℝ + X₂ t 2 * Real.cos ⟪k, x⟫_ℝ) :=
  rfl

/-- Spatial Laplacian of the linear inner-product functional `y ↦ ⟪k, y⟫_ℝ` vanishes identically. -/
theorem laplacian_inner_eq_zero {n : ℕ} (k x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ ⟪k, y⟫_ℝ) x = 0 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) = (innerSL ℝ k) := rfl
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) = fun _ ↦ innerSL ℝ k := by
    ext y v
    rw [hfun, ContinuousLinearMap.fderiv]
  rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]

/-- Squared Euclidean norm of the spatial gradient of `y ↦ ⟪k, y⟫_ℝ` equals `‖k‖²`. -/
theorem norm_gradient_inner_sq {n : ℕ} (k x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun y ↦ ⟪k, y⟫_ℝ) x‖ ^ 2 = ‖k‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [← b.sum_sq_inner_left (gradient (fun y ↦ ⟪k, y⟫_ℝ) x), ← b.sum_sq_inner_left k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_gradient_left]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) = (innerSL ℝ k) := rfl
  rw [hfun, ContinuousLinearMap.fderiv, innerSL_apply_apply]

/-- Spatial Laplacian of the plane wave `x ↦ sin ⟪k, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem laplacian_sin_inner {n : ℕ} (k x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ Real.sin ⟪k, y⟫_ℝ) x = -‖k‖ ^ 2 * Real.sin ⟪k, x⟫_ℝ := by
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) x :=
    (innerSL ℝ k).contDiff.contDiffAt
  have hcomp := (Real.contDiff_sin.contDiffAt (x := ⟪k, x⟫_ℝ)).laplacian_comp hq
  have hd2 : deriv (deriv Real.sin) ⟪k, x⟫_ℝ = -Real.sin ⟪k, x⟫_ℝ := by
    rw [Real.deriv_sin, Real.deriv_cos]
  change Δ (Real.sin ∘ fun y ↦ ⟪k, y⟫_ℝ) x = _
  rw [hcomp, hd2, norm_gradient_inner_sq, laplacian_inner_eq_zero]
  ring

/-- Spatial Laplacian of the plane wave `x ↦ cos ⟪k, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem laplacian_cos_inner {n : ℕ} (k x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ Real.cos ⟪k, y⟫_ℝ) x = -‖k‖ ^ 2 * Real.cos ⟪k, x⟫_ℝ := by
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) x :=
    (innerSL ℝ k).contDiff.contDiffAt
  have hcomp := (Real.contDiff_cos.contDiffAt (x := ⟪k, x⟫_ℝ)).laplacian_comp hq
  have hcos1 : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ Real.deriv_cos (x := t)
  have hd2 : deriv (deriv Real.cos) ⟪k, x⟫_ℝ = -Real.cos ⟪k, x⟫_ℝ := by
    simp [hcos1, Real.deriv_sin]
  change Δ (Real.cos ∘ fun y ↦ ⟪k, y⟫_ℝ) x = _
  rw [hcomp, hd2, norm_gradient_inner_sq, laplacian_inner_eq_zero]
  ring

/-- Spatial `C²` regularity of a single-mode Fourier component
`y ↦ u₀ + ρ * (a * sin ⟪k, y⟫_ℝ + b * cos ⟪k, y⟫_ℝ)`. -/
theorem contDiffAt_singleMode_component {n : ℕ} (k x : EuclideanSpace ℝ (Fin n))
    (u₀ ρ a b : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ u₀ + ρ * (a * Real.sin ⟪k, y⟫_ℝ + b * Real.cos ⟪k, y⟫_ℝ)) x := by
  have hq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) :=
    (innerSL ℝ k).contDiff
  have hsin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ a * Real.sin ⟪k, y⟫_ℝ) :=
    contDiff_const.mul (Real.contDiff_sin.comp hq)
  have hcos : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ b * Real.cos ⟪k, y⟫_ℝ) :=
    contDiff_const.mul (Real.contDiff_cos.comp hq)
  exact (contDiff_const.add (contDiff_const.mul (hsin.add hcos))).contDiffAt

/-- Spatial Laplacian of a single-mode Fourier component
`y ↦ u₀ + ρ * (a * sin ⟪k, y⟫_ℝ + b * cos ⟪k, y⟫_ℝ)`. -/
theorem laplacian_singleMode_component {n : ℕ} (k x : EuclideanSpace ℝ (Fin n))
    (u₀ ρ a b : ℝ) :
    Δ (fun y ↦ u₀ + ρ * (a * Real.sin ⟪k, y⟫_ℝ + b * Real.cos ⟪k, y⟫_ℝ)) x =
      -‖k‖ ^ 2 * (ρ * (a * Real.sin ⟪k, x⟫_ℝ + b * Real.cos ⟪k, x⟫_ℝ)) := by
  have hq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) :=
    (innerSL ℝ k).contDiff
  have hsin : ContDiff ℝ 2 (a • fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin ⟪k, y⟫_ℝ) :=
    (Real.contDiff_sin.comp hq).const_smul a
  have hcos : ContDiff ℝ 2 (b • fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪k, y⟫_ℝ) :=
    (Real.contDiff_cos.comp hq).const_smul b
  have hsum :
      ContDiffAt ℝ 2
        (ρ • ((a • fun y ↦ Real.sin ⟪k, y⟫_ℝ) + (b • fun y ↦ Real.cos ⟪k, y⟫_ℝ))) x :=
    ((hsin.add hcos).const_smul ρ).contDiffAt
  have h1 :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        u₀ + ρ * (a * Real.sin ⟪k, y⟫_ℝ + b * Real.cos ⟪k, y⟫_ℝ)) =
      (fun _ ↦ u₀) +
        (ρ • ((a • fun y ↦ Real.sin ⟪k, y⟫_ℝ) + (b • fun y ↦ Real.cos ⟪k, y⟫_ℝ))) := by
    ext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, (contDiffAt_const (c := u₀)).laplacian_add hsum, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_add,
    InnerProductSpace.laplacian_smul
      (f := (a • fun y ↦ Real.sin ⟪k, y⟫_ℝ) + (b • fun y ↦ Real.cos ⟪k, y⟫_ℝ))
      ρ (hsin.add hcos).contDiffAt,
    hsin.contDiffAt.laplacian_add hcos.contDiffAt,
    InnerProductSpace.laplacian_smul
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin ⟪k, y⟫_ℝ)
      a (Real.contDiff_sin.comp hq).contDiffAt,
    InnerProductSpace.laplacian_smul
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪k, y⟫_ℝ)
      b (Real.contDiff_cos.comp hq).contDiffAt,
    laplacian_sin_inner, laplacian_cos_inner]
  simp only [smul_eq_mul]
  ring

/-! ### 2. Mode Matrix `A(μ)` and PDE-to-ODE Linearization Reduction -/

namespace ModelParams

/-- Wavenumber-dependent linearized mode matrix `A(μ)` (`\eqref{AMATRIX}`) for `μ = ‖k‖²`:
`[[-c μ, α f_⋆, -β f_⋆], [-η v_⋆, 0, ζ v_⋆], [0, -δ w_⋆, -δ v_⋆ - ε - d μ]]`. -/
noncomputable def modeMatrix (p : ModelParams) (μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.c * μ
    | 0, 1 => p.α * p.fStar
    | 0, 2 => -p.β * p.fStar
    | 1, 0 => -p.η * p.vStar
    | 1, 1 => 0
    | 1, 2 => p.ζ * p.vStar
    | 2, 0 => 0
    | 2, 1 => -p.δ * p.wStar
    | 2, 2 => -p.δ * p.vStar - p.ε - p.d * μ

/-- Definitional unfolding of `ModelParams.modeMatrix`. -/
theorem modeMatrix_def (p : ModelParams) (μ : ℝ) :
    p.modeMatrix μ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -p.c * μ
        | 0, 1 => p.α * p.fStar
        | 0, 2 => -p.β * p.fStar
        | 1, 0 => -p.η * p.vStar
        | 1, 1 => 0
        | 1, 2 => p.ζ * p.vStar
        | 2, 0 => 0
        | 2, 1 => -p.δ * p.wStar
        | 2, 2 => -p.δ * p.vStar - p.ε - p.d * μ :=
  rfl

/-- At `μ = 0`, `ModelParams.modeMatrix 0` reduces to the homogeneous Jacobian `J(E₁)`. -/
theorem modeMatrix_zero (p : ModelParams) : p.modeMatrix 0 = p.jacobian_E₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modeMatrix_def, jacobian_E₁_eq]

end ModelParams

private lemma hasDerivAt_singleMode_coord {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ u₀ : ℝ) {X₁ X₂ : ℝ → Fin 3 → ℝ}
    (hX₁ : ∀ t, HasDerivAt X₁ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) t)
    (hX₂ : ∀ t, HasDerivAt X₂ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) t)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ u₀ + ρ * (X₁ s i * Real.sin ⟪k, x⟫_ℝ + X₂ s i * Real.cos ⟪k, x⟫_ℝ))
      (ρ * ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) i * Real.sin ⟪k, x⟫_ℝ +
        (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) i * Real.cos ⟪k, x⟫_ℝ)) t := by
  let pr : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd1 : HasDerivAt (fun s ↦ X₁ s i) ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) i) t :=
    pr.hasFDerivAt.comp_hasDerivAt t (hX₁ t)
  have hd2 : HasDerivAt (fun s ↦ X₂ s i) ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) i) t :=
    pr.hasFDerivAt.comp_hasDerivAt t (hX₂ t)
  exact ((hd1.mul_const (Real.sin ⟪k, x⟫_ℝ)).add (hd2.mul_const (Real.cos ⟪k, x⟫_ℝ))).const_mul ρ
    |>.const_add u₀

/-- **Linearized PDE-to-ODE reduction (`\eqref{iu0dwojcrm98b-0n.m890o}`)**: if `X₁` and `X₂`
satisfy the decoupled mode ODE systems `Ẋ₁ = A(‖k‖²) X₁` and `Ẋ₂ = A(‖k‖²) X₂`, then for every
amplitude `ρ : ℝ`, the single-mode perturbation `(f, v, w) := singleModePerturbation p k ρ X₁ X₂`
is an exact solution of the linearized reaction-diffusion system `IsLinearizedPDESolution p f v w`
on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLinearizedPDESolution_singleModePerturbation {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) {X₁ X₂ : ℝ → Fin 3 → ℝ}
    (hX₁ : ∀ t, HasDerivAt X₁ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) t)
    (hX₂ : ∀ t, HasDerivAt X₂ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) t) :
    let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
    IsLinearizedPDESolution p f v w := by
  intro x t
  dsimp only
  refine ⟨?_, contDiffAt_singleMode_component k x p.fStar ρ (X₁ t 0) (X₂ t 0), ?_, ?_,
    contDiffAt_singleMode_component k x p.wStar ρ (X₁ t 2) (X₂ t 2)⟩
  · convert hasDerivAt_singleMode_coord p k ρ p.fStar hX₁ hX₂ 0 x t using 1
    rw [laplacian_singleMode_component]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.modeMatrix_def,
      Matrix.of_apply]
    ring
  · convert hasDerivAt_singleMode_coord p k ρ p.vStar hX₁ hX₂ 1 x t using 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.modeMatrix_def,
      Matrix.of_apply]
    ring
  · convert hasDerivAt_singleMode_coord p k ρ p.wStar hX₁ hX₂ 2 x t using 1
    rw [laplacian_singleMode_component]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.modeMatrix_def,
      Matrix.of_apply]
    ring

private lemma hasDerivAt_coord_of_singleMode_point {n : ℕ} (p : ModelParams)
    (k x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (hρ : ρ ≠ 0) {X₁ X₂ : ℝ → Fin 3 → ℝ}
    (hpde :
      let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
      IsLinearizedPDESolution p f v w) (t : ℝ) :
    ∀ i : Fin 3,
      HasDerivAt (fun s ↦ X₁ s i * Real.sin ⟪k, x⟫_ℝ + X₂ s i * Real.cos ⟪k, x⟫_ℝ)
        ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) i * Real.sin ⟪k, x⟫_ℝ +
          (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) i * Real.cos ⟪k, x⟫_ℝ) t := by
  have hp := hpde x t
  dsimp only at hp
  rcases hp with ⟨hf_d, _, hv_d, hw_d, _⟩
  have hf_d' :
      HasDerivAt
        (fun s ↦ p.fStar + ρ * (X₁ s 0 * Real.sin ⟪k, x⟫_ℝ + X₂ s 0 * Real.cos ⟪k, x⟫_ℝ))
        (ρ * ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) 0 * Real.sin ⟪k, x⟫_ℝ +
          (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) 0 * Real.cos ⟪k, x⟫_ℝ)) t := by
    convert hf_d using 1
    rw [laplacian_singleMode_component]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.modeMatrix_def,
      Matrix.of_apply]
    ring
  have hv_d' :
      HasDerivAt
        (fun s ↦ p.vStar + ρ * (X₁ s 1 * Real.sin ⟪k, x⟫_ℝ + X₂ s 1 * Real.cos ⟪k, x⟫_ℝ))
        (ρ * ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) 1 * Real.sin ⟪k, x⟫_ℝ +
          (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) 1 * Real.cos ⟪k, x⟫_ℝ)) t := by
    convert hv_d using 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.modeMatrix_def,
      Matrix.of_apply]
    ring
  have hw_d' :
      HasDerivAt
        (fun s ↦ p.wStar + ρ * (X₁ s 2 * Real.sin ⟪k, x⟫_ℝ + X₂ s 2 * Real.cos ⟪k, x⟫_ℝ))
        (ρ * ((p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) 2 * Real.sin ⟪k, x⟫_ℝ +
          (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) 2 * Real.cos ⟪k, x⟫_ℝ)) t := by
    convert hw_d using 1
    rw [laplacian_singleMode_component]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.modeMatrix_def,
      Matrix.of_apply]
    ring
  have extract :
      ∀ (u₀ : ℝ) (g : ℝ → ℝ) (g' : ℝ),
        HasDerivAt (fun s ↦ u₀ + ρ * g s) (ρ * g') t → HasDerivAt g g' t := by
    intro u₀ g g' hg
    have h1 : HasDerivAt (fun s ↦ (u₀ + ρ * g s) - u₀) (ρ * g' - 0) t :=
      hg.sub (hasDerivAt_const t u₀)
    have h2 : HasDerivAt (fun s ↦ ρ⁻¹ * ((u₀ + ρ * g s) - u₀)) (ρ⁻¹ * (ρ * g' - 0)) t :=
      h1.const_mul ρ⁻¹
    convert h2 using 1
    · ext s
      field_simp [hρ]
      ring
    · field_simp [hρ]
      ring
  intro i
  fin_cases i
  · exact extract p.fStar _ _ hf_d'
  · exact extract p.vStar _ _ hv_d'
  · exact extract p.wStar _ _ hw_d'

/-- **Converse and equivalence of the single-mode PDE-to-ODE reduction
(`\eqref{iu0dwojcrm98b-0n.m890o}`)**: for any nonzero wavevector `k ≠ 0`, nonzero amplitude
`ρ ≠ 0`, and differentiable mode trajectories `X₁, X₂ : ℝ → Fin 3 → ℝ`, the single-mode
perturbation `singleModePerturbation p k ρ X₁ X₂` is a classical solution of the linearized PDE
`IsLinearizedPDESolution p` if and only if `X₁` and `X₂` both solve the mode ODE
`Ẋ = A(‖k‖²) X`. -/
theorem isLinearizedPDESolution_singleModePerturbation_iff {n : ℕ} (p : ModelParams)
    {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0)
    {X₁ X₂ : ℝ → Fin 3 → ℝ} (_hX₁d : Differentiable ℝ X₁) (_hX₂d : Differentiable ℝ X₂) :
    (let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
     IsLinearizedPDESolution p f v w) ↔
      (∀ t, HasDerivAt X₁ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ t) t) ∧
      (∀ t, HasDerivAt X₂ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ t) t) := by
  refine ⟨fun hpde ↦ ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ isLinearizedPDESolution_singleModePerturbation p k ρ h1 h2⟩
  · have hk_sq : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    set x₁ : EuclideanSpace ℝ (Fin n) := (Real.pi / (2 * ‖k‖ ^ 2)) • k
    have hinner : ⟪k, x₁⟫_ℝ = Real.pi / 2 := by
      dsimp only [x₁]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hk_sq]
    have hsin : Real.sin ⟪k, x₁⟫_ℝ = 1 := by rw [hinner, Real.sin_pi_div_two]
    have hcos : Real.cos ⟪k, x₁⟫_ℝ = 0 := by rw [hinner, Real.cos_pi_div_two]
    simpa [hsin, hcos] using hasDerivAt_coord_of_singleMode_point p k x₁ ρ hρ hpde t i
  · have hinner : ⟪k, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := inner_zero_right k
    have hsin : Real.sin ⟪k, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
      rw [hinner, Real.sin_zero]
    have hcos : Real.cos ⟪k, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ = 1 := by
      rw [hinner, Real.cos_zero]
    simpa [hsin, hcos] using hasDerivAt_coord_of_singleMode_point p k 0 ρ hρ hpde t i

/-! ### 3. Characteristic Polynomial and Routh–Hurwitz Cubic of `A(μ)` -/

namespace ModelParams

/-- Quadratic coefficient `a₂(μ) = (c + d) μ + δ v_⋆ + ε` of the characteristic polynomial of
`A(μ)` (`\eqref{coeffA0987}`). -/
noncomputable def modeCoeffA₂ (p : ModelParams) (μ : ℝ) : ℝ :=
  (p.c + p.d) * μ + p.δ * p.vStar + p.ε

/-- Definitional unfolding of `ModelParams.modeCoeffA₂`. -/
theorem modeCoeffA₂_def (p : ModelParams) (μ : ℝ) :
    p.modeCoeffA₂ μ = (p.c + p.d) * μ + p.δ * p.vStar + p.ε :=
  rfl

/-- Linear coefficient `a₁(μ) = c μ (d μ + δ v_⋆ + ε) + α η f_⋆ v_⋆ + δ ζ v_⋆ w_⋆` of the
characteristic polynomial of `A(μ)` (`\eqref{coeffA0987}`). -/
noncomputable def modeCoeffA₁ (p : ModelParams) (μ : ℝ) : ℝ :=
  p.c * μ * (p.d * μ + p.δ * p.vStar + p.ε) + p.α * p.η * p.fStar * p.vStar +
    p.δ * p.ζ * p.vStar * p.wStar

/-- Definitional unfolding of `ModelParams.modeCoeffA₁`. -/
theorem modeCoeffA₁_def (p : ModelParams) (μ : ℝ) :
    p.modeCoeffA₁ μ =
      p.c * μ * (p.d * μ + p.δ * p.vStar + p.ε) + p.α * p.η * p.fStar * p.vStar +
        p.δ * p.ζ * p.vStar * p.wStar :=
  rfl

/-- Constant coefficient
`a₀(μ) = c μ δ ζ v_⋆ w_⋆ + α η f_⋆ v_⋆ (δ v_⋆ + ε + d μ) + β δ η f_⋆ v_⋆ w_⋆` of the
characteristic polynomial of `A(μ)` (`\eqref{coeffA0987}`). -/
noncomputable def modeCoeffA₀ (p : ModelParams) (μ : ℝ) : ℝ :=
  p.c * μ * p.δ * p.ζ * p.vStar * p.wStar +
    p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) +
    p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar

/-- Definitional unfolding of `ModelParams.modeCoeffA₀`. -/
theorem modeCoeffA₀_def (p : ModelParams) (μ : ℝ) :
    p.modeCoeffA₀ μ =
      p.c * μ * p.δ * p.ζ * p.vStar * p.wStar +
        p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) +
        p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar :=
  rfl

/-- Positivity `a₂(μ) > 0` for all `0 ≤ μ` (`\eqref{coeffA0987:pos}`). -/
theorem modeCoeffA₂_pos (p : ModelParams) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < p.modeCoeffA₂ μ := by
  rw [modeCoeffA₂_def]
  have := p.hc; have := p.hd; have := p.hδ; have := p.hε; have := p.vStar_pos
  positivity

/-- Positivity `a₁(μ) > 0` for all `0 ≤ μ` (`\eqref{coeffA0987:pos}`). -/
theorem modeCoeffA₁_pos (p : ModelParams) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < p.modeCoeffA₁ μ := by
  rw [modeCoeffA₁_def]
  have := p.hc; have := p.hd; have := p.hδ; have := p.hε; have := p.hα; have := p.hη; have := p.hζ
  have := p.fStar_pos; have := p.vStar_pos; have := p.wStar_pos
  positivity

/-- Positivity `a₀(μ) > 0` for all `0 ≤ μ` (`\eqref{coeffA0987:pos}`). -/
theorem modeCoeffA₀_pos (p : ModelParams) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < p.modeCoeffA₀ μ := by
  rw [modeCoeffA₀_def]
  have := p.hc; have := p.hd; have := p.hδ; have := p.hε; have := p.hα; have := p.hβ
  have := p.hη; have := p.hζ; have := p.fStar_pos; have := p.vStar_pos; have := p.wStar_pos
  positivity

/-- Explicit monic cubic characteristic polynomial of `A(μ)` (`\eqref{coeffA0987:CPSD}`):
`det(λ I - A(μ)) = λ³ + a₂(μ) λ² + a₁(μ) λ + a₀(μ)`. -/
theorem charpoly_modeMatrix (p : ModelParams) (μ : ℝ) :
    (p.modeMatrix μ).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (p.modeCoeffA₂ μ) * Polynomial.X ^ 2 +
        Polynomial.C (p.modeCoeffA₁ μ) * Polynomial.X + Polynomial.C (p.modeCoeffA₀ μ) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [modeMatrix_def, modeCoeffA₂_def, modeCoeffA₁_def, modeCoeffA₀_def,
    Matrix.of_apply, map_add, map_sub, map_mul, map_neg, map_zero]
  ring

/-- Cubic coefficient `b₃ = c d (c + d)` of the Routh–Hurwitz polynomial
(`\eqref{bcoff6479832i}`). -/
noncomputable def hurwitzB₃ (p : ModelParams) : ℝ :=
  p.c * p.d * (p.c + p.d)

/-- Definitional unfolding of `ModelParams.hurwitzB₃`. -/
theorem hurwitzB₃_def (p : ModelParams) : p.hurwitzB₃ = p.c * p.d * (p.c + p.d) := rfl

/-- Quadratic coefficient `b₂ = c (c + 2 d) (δ v_⋆ + ε)` of the Routh–Hurwitz polynomial
(`\eqref{bcoff6479832i}`). -/
noncomputable def hurwitzB₂ (p : ModelParams) : ℝ :=
  p.c * (p.c + 2 * p.d) * (p.δ * p.vStar + p.ε)

/-- Definitional unfolding of `ModelParams.hurwitzB₂`. -/
theorem hurwitzB₂_def (p : ModelParams) :
    p.hurwitzB₂ = p.c * (p.c + 2 * p.d) * (p.δ * p.vStar + p.ε) :=
  rfl

/-- Linear coefficient `b₁ = c (δ v_⋆ + ε)² + d δ ζ v_⋆ w_⋆ + c α η f_⋆ v_⋆` of the
Routh–Hurwitz polynomial (`\eqref{bcoff6479832i}`). -/
noncomputable def hurwitzB₁ (p : ModelParams) : ℝ :=
  p.c * (p.δ * p.vStar + p.ε) ^ 2 + p.d * p.δ * p.ζ * p.vStar * p.wStar +
    p.c * p.α * p.η * p.fStar * p.vStar

/-- Definitional unfolding of `ModelParams.hurwitzB₁`. -/
theorem hurwitzB₁_def (p : ModelParams) :
    p.hurwitzB₁ =
      p.c * (p.δ * p.vStar + p.ε) ^ 2 + p.d * p.δ * p.ζ * p.vStar * p.wStar +
        p.c * p.α * p.η * p.fStar * p.vStar :=
  rfl

/-- Constant coefficient `b₀ = δ v_⋆ w_⋆ (δ ζ v_⋆ + ζ ε - β η f_⋆)` of the Routh–Hurwitz
polynomial (`\eqref{bcoff6479832i}`). -/
noncomputable def hurwitzB₀ (p : ModelParams) : ℝ :=
  p.δ * p.vStar * p.wStar * (p.δ * p.ζ * p.vStar + p.ζ * p.ε - p.β * p.η * p.fStar)

/-- Definitional unfolding of `ModelParams.hurwitzB₀`. -/
theorem hurwitzB₀_def (p : ModelParams) :
    p.hurwitzB₀ =
      p.δ * p.vStar * p.wStar * (p.δ * p.ζ * p.vStar + p.ζ * p.ε - p.β * p.η * p.fStar) :=
  rfl

/-- Routh–Hurwitz cubic polynomial `b₃ μ³ + b₂ μ² + b₁ μ + b₀` (`\eqref{bcoff6479832iPRE}`). -/
noncomputable def hurwitzPoly (p : ModelParams) (μ : ℝ) : ℝ :=
  p.hurwitzB₃ * μ ^ 3 + p.hurwitzB₂ * μ ^ 2 + p.hurwitzB₁ * μ + p.hurwitzB₀

/-- Definitional unfolding of `ModelParams.hurwitzPoly`. -/
theorem hurwitzPoly_def (p : ModelParams) (μ : ℝ) :
    p.hurwitzPoly μ = p.hurwitzB₃ * μ ^ 3 + p.hurwitzB₂ * μ ^ 2 + p.hurwitzB₁ * μ + p.hurwitzB₀ :=
  rfl

/-- Polynomial identity `a₁(μ) a₂(μ) - a₀(μ) = b₃ μ³ + b₂ μ² + b₁ μ + b₀`
(`\eqref{bcoff6479832iPRE}`). -/
theorem hurwitzPoly_eq (p : ModelParams) (μ : ℝ) :
    p.modeCoeffA₁ μ * p.modeCoeffA₂ μ - p.modeCoeffA₀ μ = p.hurwitzPoly μ := by
  rw [modeCoeffA₁_def, modeCoeffA₂_def, modeCoeffA₀_def, hurwitzPoly_def,
    hurwitzB₃_def, hurwitzB₂_def, hurwitzB₁_def, hurwitzB₀_def]
  ring

/-- Positivity `b₃ > 0` (`\eqref{coeffA0987:pos12}`). -/
theorem hurwitzB₃_pos (p : ModelParams) : 0 < p.hurwitzB₃ := by
  rw [hurwitzB₃_def]
  have := p.hc; have := p.hd
  positivity

/-- Positivity `b₂ > 0` (`\eqref{coeffA0987:pos12}`). -/
theorem hurwitzB₂_pos (p : ModelParams) : 0 < p.hurwitzB₂ := by
  rw [hurwitzB₂_def]
  have := p.hc; have := p.hd; have := p.hδ; have := p.hε; have := p.vStar_pos
  positivity

/-- Positivity `b₁ > 0` (`\eqref{coeffA0987:pos12}`). -/
theorem hurwitzB₁_pos (p : ModelParams) : 0 < p.hurwitzB₁ := by
  rw [hurwitzB₁_def]
  have := p.hc; have := p.hd; have := p.hδ; have := p.hε; have := p.hα; have := p.hη; have := p.hζ
  have := p.fStar_pos; have := p.vStar_pos; have := p.wStar_pos
  positivity

/-- Identity `b₀ = δ ζ v_⋆ w_⋆ Υ` connecting the zero-wavenumber Routh–Hurwitz determinant to `Υ`
(`\eqref{bcoff6479832i}`). -/
theorem hurwitzB₀_eq_upsilon (p : ModelParams) :
    p.hurwitzB₀ = p.δ * p.ζ * p.vStar * p.wStar * p.upsilon := by
  rw [hurwitzB₀_def, p.upsilon_eq_wStar_formula]
  have hα0 : p.α ≠ 0 := p.hα.ne'
  have hv : p.α * p.vStar = p.β * p.wStar := p.alpha_mul_vStar
  have hf : p.η * p.fStar = p.ζ * p.wStar := p.eta_mul_fStar
  field_simp [hα0]
  linear_combination
    p.δ ^ 2 * p.ζ * p.vStar * p.wStar * hv - p.α * p.β * p.δ * p.vStar * p.wStar * hf

/-- At `μ = 0`, `a₁(0) a₂(0) - a₀(0) = δ ζ v_⋆ w_⋆ Υ`. -/
theorem hurwitzPoly_zero (p : ModelParams) :
    p.hurwitzPoly 0 = p.δ * p.ζ * p.vStar * p.wStar * p.upsilon := by
  rw [hurwitzPoly_def]
  simp [p.hurwitzB₀_eq_upsilon]

/-! ### 4. Stability Preservation When `0 ≤ Υ` and High-Frequency Stabilization (`TUT`) -/

/-- When `0 ≤ Υ`, diffusion never destabilizes `E₁`: for every strictly positive wavenumber
parameter `μ > 0`, the mode matrix `A(μ)` is Hurwitz stable (Section 3, lines 625–626). -/
theorem isHurwitzStable_modeMatrix_of_upsilon_nonneg (p : ModelParams)
    (hυ : 0 ≤ p.upsilon) {μ : ℝ} (hμ : 0 < μ) :
    (p.modeMatrix μ).IsHurwitzStable := by
  have hb₀ : 0 ≤ p.hurwitzB₀ := by
    rw [p.hurwitzB₀_eq_upsilon]
    have := p.hδ; have := p.hζ; have := p.vStar_pos; have := p.wStar_pos
    positivity
  have hpoly : 0 < p.hurwitzPoly μ := by
    rw [hurwitzPoly_def]
    have h3 : 0 ≤ p.hurwitzB₃ * μ ^ 3 :=
      mul_nonneg p.hurwitzB₃_pos.le (pow_nonneg hμ.le 3)
    have h2 : 0 ≤ p.hurwitzB₂ * μ ^ 2 :=
      mul_nonneg p.hurwitzB₂_pos.le (sq_nonneg μ)
    have h1 : 0 < p.hurwitzB₁ * μ := mul_pos p.hurwitzB₁_pos hμ
    linarith
  have hprod : p.modeCoeffA₀ μ < p.modeCoeffA₂ μ * p.modeCoeffA₁ μ := by
    linarith [p.hurwitzPoly_eq μ, mul_comm (p.modeCoeffA₁ μ) (p.modeCoeffA₂ μ)]
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz (p.charpoly_modeMatrix μ)
    (p.modeCoeffA₂_pos hμ.le) (p.modeCoeffA₁_pos hμ.le) (p.modeCoeffA₀_pos hμ.le) hprod

/-- High-frequency divergence of the Routh–Hurwitz polynomial: `hurwitzPoly p μ → +∞` as
`μ → +∞` (Section 3, line 629). -/
theorem tendsto_hurwitzPoly_atTop (p : ModelParams) :
    Tendsto p.hurwitzPoly atTop atTop := by
  have hlin : Tendsto (fun μ : ℝ ↦ p.hurwitzB₃ * μ + p.hurwitzB₀) atTop atTop :=
    (tendsto_id.const_mul_atTop p.hurwitzB₃_pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with μ hμ1
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ1
  have hμ3 : μ ≤ μ ^ 3 := by
    have h1 : μ * 1 ≤ μ * μ := mul_le_mul_of_nonneg_left hμ1 hμ0
    have h2 : μ * 1 ≤ μ * (μ * μ) := mul_le_mul_of_nonneg_left (by linarith) hμ0
    linarith [show μ ^ 3 = μ * (μ * μ) by ring]
  have h3 : p.hurwitzB₃ * μ ≤ p.hurwitzB₃ * μ ^ 3 :=
    mul_le_mul_of_nonneg_left hμ3 p.hurwitzB₃_pos.le
  have h2 : 0 ≤ p.hurwitzB₂ * μ ^ 2 := mul_nonneg p.hurwitzB₂_pos.le (sq_nonneg μ)
  have h1 : 0 ≤ p.hurwitzB₁ * μ := mul_nonneg p.hurwitzB₁_pos.le hμ0
  rw [hurwitzPoly_def]
  linarith

end ModelParams

/-- **Theorem `TUT` (spectral stabilization of high-frequency modes)**: for any
parameter vector `p : ModelParams` (regardless of the sign of `Υ`), there exists a threshold
`k₀ > 0` such that for every spatial dimension `n : ℕ` and every wavevector
`k : EuclideanSpace ℝ (Fin n)` with `k₀ ≤ ‖k‖`, the linearized mode matrix `A(‖k‖²)` is Hurwitz
stable. -/
theorem theorem_TUT_matrix (p : ModelParams) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), k₀ ≤ ‖k‖ →
        (p.modeMatrix (‖k‖ ^ 2)).IsHurwitzStable := by
  obtain ⟨μ₀, hμ₀⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp p.tendsto_hurwitzPoly_atTop 1)
  set M : ℝ := max 1 μ₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 μ₀)
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, fun {n} k hk ↦ ?_⟩
  have hsq : M ≤ ‖k‖ ^ 2 := by
    have h1 : Real.sqrt M ^ 2 ≤ ‖k‖ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg M) hk 2
    rwa [Real.sq_sqrt hM_pos.le] at h1
  have hμ_ge : μ₀ ≤ ‖k‖ ^ 2 := (le_max_right 1 μ₀).trans hsq
  have hpoly : 0 < p.hurwitzPoly (‖k‖ ^ 2) := lt_of_lt_of_le zero_lt_one (hμ₀ (‖k‖ ^ 2) hμ_ge)
  have hprod :
      p.modeCoeffA₀ (‖k‖ ^ 2) < p.modeCoeffA₂ (‖k‖ ^ 2) * p.modeCoeffA₁ (‖k‖ ^ 2) := by
    linarith [p.hurwitzPoly_eq (‖k‖ ^ 2),
      mul_comm (p.modeCoeffA₁ (‖k‖ ^ 2)) (p.modeCoeffA₂ (‖k‖ ^ 2))]
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz (p.charpoly_modeMatrix (‖k‖ ^ 2))
    (p.modeCoeffA₂_pos (sq_nonneg ‖k‖)) (p.modeCoeffA₁_pos (sq_nonneg ‖k‖))
    (p.modeCoeffA₀_pos (sq_nonneg ‖k‖)) hprod

private lemma abs_singleMode_diff_le {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (X₁ X₂ : ℝ → Fin 3 → ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    |ρ * (X₁ t i * Real.sin ⟪k, x⟫_ℝ + X₂ t i * Real.cos ⟪k, x⟫_ℝ)| ≤
      |ρ| * (‖X₁ t‖ + ‖X₂ t‖) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
  have h1 : |X₁ t i * Real.sin ⟪k, x⟫_ℝ| ≤ ‖X₁ t‖ := by
    rw [abs_mul]
    calc
      |X₁ t i| * |Real.sin ⟪k, x⟫_ℝ| ≤ ‖X₁ t‖ * 1 :=
        mul_le_mul (norm_le_pi_norm (X₁ t) i) (Real.abs_sin_le_one _) (abs_nonneg _)
          (norm_nonneg _)
      _ = ‖X₁ t‖ := mul_one _
  have h2 : |X₂ t i * Real.cos ⟪k, x⟫_ℝ| ≤ ‖X₂ t‖ := by
    rw [abs_mul]
    calc
      |X₂ t i| * |Real.cos ⟪k, x⟫_ℝ| ≤ ‖X₂ t‖ * 1 :=
        mul_le_mul (norm_le_pi_norm (X₂ t) i) (Real.abs_cos_le_one _) (abs_nonneg _)
          (norm_nonneg _)
      _ = ‖X₂ t‖ := mul_one _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Theorem `TUT` (exponential diffusive stabilization of `E₁`)**: there exists
a threshold `k₀ > 0` such that for every spatial dimension `n : ℕ` and every high-frequency
wavevector `k : EuclideanSpace ℝ (Fin n)` with `k₀ ≤ ‖k‖`, there exist decay constants `K > 0` and
`α > 0` such that every single-mode perturbation `singleModePerturbation p k ρ X₁ X₂` solving the
linearized mode ODEs converges exponentially in time to `E₁ = (f_⋆, v_⋆, w_⋆)` uniformly in
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem theorem_TUT (p : ModelParams) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), k₀ ≤ ‖k‖ →
        ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
          ∀ (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ),
            (∀ s, HasDerivAt X₁ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ s) s) →
            (∀ s, HasDerivAt X₂ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ s) s) →
            ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
              let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
              |f x t - p.fStar| + |v x t - p.vStar| + |w x t - p.wStar| ≤
                |ρ| * K * Real.exp (-α * t) * (‖X₁ 0‖ + ‖X₂ 0‖) := by
  obtain ⟨k₀, hk₀, hstab⟩ := theorem_TUT_matrix p
  refine ⟨k₀, hk₀, fun {n} k hk ↦ ?_⟩
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := (hstab k hk).exists_exp_decay
  refine ⟨3 * K₀, α, by linarith, hα, fun ρ X₁ X₂ hX₁ hX₂ x t ht ↦ ?_⟩
  dsimp only
  simp only [singleModePerturbation_fst, singleModePerturbation_snd_fst,
    singleModePerturbation_snd_snd, add_sub_cancel_left]
  have hd1 : ‖X₁ t‖ ≤ K₀ * Real.exp (-α * t) * ‖X₁ 0‖ := hdecay t ht X₁ hX₁
  have hd2 : ‖X₂ t‖ ≤ K₀ * Real.exp (-α * t) * ‖X₂ 0‖ := hdecay t ht X₂ hX₂
  have hsum : ‖X₁ t‖ + ‖X₂ t‖ ≤ K₀ * Real.exp (-α * t) * (‖X₁ 0‖ + ‖X₂ 0‖) := by
    linarith [show K₀ * Real.exp (-α * t) * ‖X₁ 0‖ + K₀ * Real.exp (-α * t) * ‖X₂ 0‖ =
      K₀ * Real.exp (-α * t) * (‖X₁ 0‖ + ‖X₂ 0‖) by ring]
  have hb0 := (abs_singleMode_diff_le k ρ X₁ X₂ 0 x t).trans
    (mul_le_mul_of_nonneg_left hsum (abs_nonneg ρ))
  have hb1 := (abs_singleMode_diff_le k ρ X₁ X₂ 1 x t).trans
    (mul_le_mul_of_nonneg_left hsum (abs_nonneg ρ))
  have hb2 := (abs_singleMode_diff_le k ρ X₁ X₂ 2 x t).trans
    (mul_le_mul_of_nonneg_left hsum (abs_nonneg ρ))
  linarith [show 3 * (|ρ| * (K₀ * Real.exp (-α * t) * (‖X₁ 0‖ + ‖X₂ 0‖))) =
    |ρ| * (3 * K₀) * Real.exp (-α * t) * (‖X₁ 0‖ + ‖X₂ 0‖) by ring]

/-- **Theorem `TUT` for classical linearized PDE solutions**: for `k₀ > 0`
from `theorem_TUT`, any wavevector `k` with `k₀ ≤ ‖k‖`, any nonzero amplitude `ρ ≠ 0`, and any
differentiable mode trajectories `X₁, X₂ : ℝ → Fin 3 → ℝ` whose single-mode perturbation
`singleModePerturbation p k ρ X₁ X₂` is a classical solution of `IsLinearizedPDESolution p`, the
perturbation decays exponentially in time to `E₁ = (f_⋆, v_⋆, w_⋆)` uniformly in `x`. -/
theorem theorem_TUT_linearizedPDE (p : ModelParams) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), k₀ ≤ ‖k‖ →
        ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
          ∀ {ρ : ℝ} {X₁ X₂ : ℝ → Fin 3 → ℝ},
            ρ ≠ 0 → Differentiable ℝ X₁ → Differentiable ℝ X₂ →
            (let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
             IsLinearizedPDESolution p f v w) →
            ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
              let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
              |f x t - p.fStar| + |v x t - p.vStar| + |w x t - p.wStar| ≤
                |ρ| * K * Real.exp (-α * t) * (‖X₁ 0‖ + ‖X₂ 0‖) := by
  obtain ⟨k₀, hk₀, hTUT⟩ := theorem_TUT p
  refine ⟨k₀, hk₀, fun {n} k hk ↦ ?_⟩
  obtain ⟨K, α, hK, hα, hbound⟩ := hTUT k hk
  refine ⟨K, α, hK, hα, fun {ρ} {X₁} {X₂} hρ hX₁d hX₂d hpde x t ht ↦ ?_⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hnorm0 : ‖k‖ = 0 := norm_eq_zero.mpr hk0
    linarith
  obtain ⟨hX₁, hX₂⟩ :=
    (isLinearizedPDESolution_singleModePerturbation_iff p hk_ne hρ hX₁d hX₂d).mp hpde
  exact hbound ρ X₁ X₂ hX₁ hX₂ x t ht

/-- Asymptotic convergence corollary of Theorem `TUT`: for `k₀ ≤ ‖k‖`, every single-mode
perturbation solving the linearized mode ODEs converges to `E₁ = (f_⋆, v_⋆, w_⋆)` as `t → +∞`
at every spatial point `x`. -/
theorem tendsto_singleModePerturbation_atTop_E₁ (p : ModelParams) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), k₀ ≤ ‖k‖ →
        ∀ (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ),
          (∀ s, HasDerivAt X₁ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₁ s) s) →
          (∀ s, HasDerivAt X₂ (p.modeMatrix (‖k‖ ^ 2) *ᵥ X₂ s) s) →
          ∀ x : EuclideanSpace ℝ (Fin n),
            let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
            Tendsto (fun t ↦ (f x t, v x t, w x t)) atTop (𝓝 (p.fStar, p.vStar, p.wStar)) := by
  obtain ⟨k₀, hk₀, hstab⟩ := theorem_TUT_matrix p
  refine ⟨k₀, hk₀, fun {n} k hk ρ X₁ X₂ hX₁ hX₂ x ↦ ?_⟩
  have hH := hstab k hk
  have ht1 : Tendsto X₁ atTop (𝓝 0) := hH.tendsto_atTop_zero hX₁
  have ht2 : Tendsto X₂ atTop (𝓝 0) := hH.tendsto_atTop_zero hX₂
  have hc (i : Fin 3) (u₀ : ℝ) :
      Tendsto (fun t ↦ u₀ + ρ * (X₁ t i * Real.sin ⟪k, x⟫_ℝ + X₂ t i * Real.cos ⟪k, x⟫_ℝ))
        atTop (𝓝 u₀) := by
    have h1 : Tendsto (fun t ↦ X₁ t i * Real.sin ⟪k, x⟫_ℝ) atTop (𝓝 0) := by
      simpa using ((tendsto_pi_nhds.mp ht1 i).mul_const (Real.sin ⟪k, x⟫_ℝ))
    have h2 : Tendsto (fun t ↦ X₂ t i * Real.cos ⟪k, x⟫_ℝ) atTop (𝓝 0) := by
      simpa using ((tendsto_pi_nhds.mp ht2 i).mul_const (Real.cos ⟪k, x⟫_ℝ))
    have h3 : Tendsto (fun t ↦ ρ * (X₁ t i * Real.sin ⟪k, x⟫_ℝ + X₂ t i * Real.cos ⟪k, x⟫_ℝ))
        atTop (𝓝 0) := by
      simpa using (h1.add h2).const_mul ρ
    simpa using tendsto_const_nhds.add h3
  dsimp only
  exact (hc 0 p.fStar).prodMk_nhds ((hc 1 p.vStar).prodMk_nhds (hc 2 p.wStar))

/-- Non-vacuity witness on `unstableSampleParams` (`Υ < 0`): even though the spatially homogeneous
ODE equilibrium `E₁` is linearly unstable (`Υ < 0`), diffusion stabilizes all high-frequency
Fourier modes `k₀ ≤ ‖k‖`. -/
theorem exists_highFreq_stabilization_unstableSampleParams :
    unstableSampleParams.upsilon < 0 ∧
      ∃ k₀ : ℝ, 0 < k₀ ∧
        ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), k₀ ≤ ‖k‖ →
          (unstableSampleParams.modeMatrix (‖k‖ ^ 2)).IsHurwitzStable :=
  ⟨ModelParams.upsilon_unstableSampleParams_neg, theorem_TUT_matrix unstableSampleParams⟩

end Papers.arxiv_2509_04766
