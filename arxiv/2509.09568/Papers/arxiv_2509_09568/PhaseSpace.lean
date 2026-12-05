module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_09568.Metrics
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Canonical Darboux Phase Space and Fréchet Poisson Bracket

This module defines the canonical Darboux phase space `PhaseSpace ι` on
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, coordinate projections `(ȳ^μ, ξ̄_μ)` and metric-shifted
counterparts `(ȳ_μ, ξ̄^μ)`, Fréchet partial derivatives `partialY` and `partialXi`, and the
canonical Darboux Poisson bracket via `TauCeti.stdSymplecticForm` together with its Jacobi
identity from `TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_jacobi`.

## Main declarations

- `Papers.arxiv_2509_09568.PhaseSpace`: canonical Darboux phase space
  `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`.
- `Papers.arxiv_2509_09568.coordY`, `Papers.arxiv_2509_09568.coordXi`,
  `Papers.arxiv_2509_09568.coordYCov`, `Papers.arxiv_2509_09568.coordXiCon`: position and
  momentum coordinate projections and their smoothness/differentiability.
- `Papers.arxiv_2509_09568.dirY`, `Papers.arxiv_2509_09568.dirXi`,
  `Papers.arxiv_2509_09568.partialY`, `Papers.arxiv_2509_09568.partialXi`: directional basis
  vectors and Fréchet partial derivatives `∂/∂ȳ^μ`, `∂/∂ξ̄_μ`.
- `Papers.arxiv_2509_09568.canonicalBracket`,
  `Papers.arxiv_2509_09568.canonicalBracket_eq_sum`,
  `Papers.arxiv_2509_09568.canonicalBracket_jacobi`: canonical Darboux Poisson bracket via
  `TauCeti.stdSymplecticForm.poissonBracket`, coordinate expansion, Leibniz rules, and Jacobi
  identity.

## Source correspondence

- Section 2, Eq. (line 592): `canonicalBracket_coordY_coordY`,
  `canonicalBracket_coordY_coordXi`, `canonicalBracket_coordXi_coordXi`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace

/-- Canonical Darboux phase space `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` of contravariant
positions `ȳ^μ` and covariant momenta `ξ̄_μ`, equipped with `TauCeti.stdSymplecticForm`. -/
abbrev PhaseSpace (ι : Type*) := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

/-! ### 1. Phase-Space Coordinates and Smoothness -/

section Coordinates

variable {ι : Type*}

/-- Contravariant position coordinate function `ȳ^μ(w) = w.1 μ`. -/
def coordY (μ : ι) (w : PhaseSpace ι) : ℝ := w.1 μ

theorem coordY_def (μ : ι) : coordY μ = fun w : PhaseSpace ι ↦ w.1 μ :=
  funext fun w ↦ by rw [coordY]

@[grind =] theorem coordY_apply (μ : ι) (w : PhaseSpace ι) : coordY μ w = w.1 μ := by
  rw [coordY_def]

/-- Covariant momentum coordinate function `ξ̄_μ(w) = w.2 μ`. -/
def coordXi (μ : ι) (w : PhaseSpace ι) : ℝ := w.2 μ

theorem coordXi_def (μ : ι) : coordXi μ = fun w : PhaseSpace ι ↦ w.2 μ :=
  funext fun w ↦ by rw [coordXi]

@[grind =] theorem coordXi_apply (μ : ι) (w : PhaseSpace ι) : coordXi μ w = w.2 μ := by
  rw [coordXi_def]

private noncomputable def coordYCLM (μ : ι) : PhaseSpace ι →L[ℝ] ℝ :=
  (EuclideanSpace.proj μ).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))

private noncomputable def coordXiCLM (μ : ι) : PhaseSpace ι →L[ℝ] ℝ :=
  (EuclideanSpace.proj μ).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))

/-- The position coordinate function `coordY μ` is smooth on `PhaseSpace ι`. -/
@[fun_prop] theorem contDiff_coordY [Fintype ι] (μ : ι) : ContDiff ℝ ⊤ (coordY (ι := ι) μ) := by
  change ContDiff ℝ ⊤ (coordYCLM μ)
  exact (coordYCLM μ).contDiff

/-- The position coordinate function `coordY μ` is differentiable on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_coordY [Finite ι] (μ : ι) :
    Differentiable ℝ (coordY (ι := ι) μ) := by
  have := Fintype.ofFinite ι
  exact (contDiff_coordY μ).differentiable (by simp)

@[simp, fun_prop] theorem differentiableAt_coordY [Finite ι] (μ : ι) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (coordY μ) w := (differentiable_coordY μ) w

/-- The momentum coordinate function `coordXi μ` is smooth on `PhaseSpace ι`. -/
@[fun_prop] theorem contDiff_coordXi [Fintype ι] (μ : ι) : ContDiff ℝ ⊤ (coordXi (ι := ι) μ) := by
  change ContDiff ℝ ⊤ (coordXiCLM μ)
  exact (coordXiCLM μ).contDiff

/-- The momentum coordinate function `coordXi μ` is differentiable on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_coordXi [Finite ι] (μ : ι) :
    Differentiable ℝ (coordXi (ι := ι) μ) := by
  have := Fintype.ofFinite ι
  exact (contDiff_coordXi μ).differentiable (by simp)

@[simp, fun_prop] theorem differentiableAt_coordXi [Finite ι] (μ : ι) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (coordXi μ) w := (differentiable_coordXi μ) w

variable [Fintype ι]

/-- Covariant position coordinate function `ȳ_μ(w) = ∑ ν, η_{μν} ȳ^ν(w)`. -/
def coordYCov (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ := lowerVec η w.1 μ

theorem coordYCov_def (η : Matrix ι ι ℝ) (μ : ι) :
    coordYCov η μ = fun w : PhaseSpace ι ↦ lowerVec η w.1 μ :=
  funext fun w ↦ by rw [coordYCov]

@[grind =] theorem coordYCov_apply (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordYCov η μ w = lowerVec η w.1 μ := by rw [coordYCov_def]

theorem coordYCov_eq_sum (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordYCov η μ w = ∑ ν, η μ ν * coordY ν w := by
  rw [coordYCov_apply, lowerVec_apply]; rfl

/-- Contravariant momentum coordinate function `ξ̄^μ(w) = ∑ ν, η^{μν} ξ̄_ν(w)`. -/
def coordXiCon (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ := raiseVec η w.2 μ

theorem coordXiCon_def (η : Matrix ι ι ℝ) (μ : ι) :
    coordXiCon η μ = fun w : PhaseSpace ι ↦ raiseVec η w.2 μ :=
  funext fun w ↦ by rw [coordXiCon]

@[grind =] theorem coordXiCon_apply (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordXiCon η μ w = raiseVec η w.2 μ := by rw [coordXiCon_def]

theorem coordXiCon_eq_sum (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    coordXiCon η μ w = ∑ ν, η μ ν * coordXi ν w := by
  rw [coordXiCon_apply, raiseVec_apply]; rfl

/-- The lowered position coordinate `coordYCov η μ` is differentiable on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_coordYCov (η : Matrix ι ι ℝ) (μ : ι) :
    Differentiable ℝ (coordYCov η μ) := by
  have h : coordYCov η μ = fun w : PhaseSpace ι ↦ ∑ ν, η μ ν * coordY ν w :=
    funext (coordYCov_eq_sum η μ)
  rw [h]
  exact Differentiable.fun_sum fun ν _ ↦ (differentiable_coordY ν).const_mul (η μ ν)

@[simp, fun_prop] theorem differentiableAt_coordYCov (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (coordYCov η μ) w := (differentiable_coordYCov η μ) w

/-- The raised momentum coordinate `coordXiCon η μ` is differentiable on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_coordXiCon (η : Matrix ι ι ℝ) (μ : ι) :
    Differentiable ℝ (coordXiCon η μ) := by
  have h : coordXiCon η μ = fun w : PhaseSpace ι ↦ ∑ ν, η μ ν * coordXi ν w :=
    funext (coordXiCon_eq_sum η μ)
  rw [h]
  exact Differentiable.fun_sum fun ν _ ↦ (differentiable_coordXi ν).const_mul (η μ ν)

@[simp, fun_prop]
theorem differentiableAt_coordXiCon (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (coordXiCon η μ) w := (differentiable_coordXiCon η μ) w

end Coordinates

/-! ### 2. Fréchet Partial Derivatives -/

section DirBasis

variable {ι : Type*} [DecidableEq ι]

/-- Unit basis direction `(e_μ, 0)` along the `μ`-th position coordinate `ȳ^μ`. -/
noncomputable def dirY (μ : ι) : PhaseSpace ι := (EuclideanSpace.single μ 1, 0)

theorem dirY_def (μ : ι) :
    dirY μ = (EuclideanSpace.single μ (1 : ℝ), (0 : EuclideanSpace ℝ ι)) := by
  rw [dirY]

@[simp, grind =] theorem dirY_fst (μ : ι) : (dirY μ).1 = EuclideanSpace.single μ 1 := by
  rw [dirY_def]

@[simp, grind =] theorem dirY_snd (μ : ι) : (dirY μ).2 = 0 := by rw [dirY_def]

/-- Unit basis direction `(0, e_μ)` along the `μ`-th momentum coordinate `ξ̄_μ`. -/
noncomputable def dirXi (μ : ι) : PhaseSpace ι := (0, EuclideanSpace.single μ 1)

theorem dirXi_def (μ : ι) :
    dirXi μ = ((0 : EuclideanSpace ℝ ι), EuclideanSpace.single μ (1 : ℝ)) := by
  rw [dirXi]

@[simp, grind =] theorem dirXi_fst (μ : ι) : (dirXi μ).1 = 0 := by rw [dirXi_def]

@[simp, grind =] theorem dirXi_snd (μ : ι) : (dirXi μ).2 = EuclideanSpace.single μ 1 := by
  rw [dirXi_def]

end DirBasis

section Partials

variable {ι : Type*} [DecidableEq ι]

/-- Partial derivative `∂F/∂ȳ^μ` at `w : PhaseSpace ι` via `fderiv ℝ F w (dirY μ)`. -/
noncomputable def partialY (μ : ι) (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) : ℝ :=
  fderiv ℝ F w (dirY μ)

theorem partialY_def (μ : ι) (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    partialY μ F w = fderiv ℝ F w (dirY μ) := by rw [partialY]

/-- Partial derivative `∂F/∂ξ̄_μ` at `w : PhaseSpace ι` via `fderiv ℝ F w (dirXi μ)`. -/
noncomputable def partialXi (μ : ι) (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) : ℝ :=
  fderiv ℝ F w (dirXi μ)

theorem partialXi_def (μ : ι) (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    partialXi μ F w = fderiv ℝ F w (dirXi μ) := by rw [partialXi]

@[simp] theorem partialY_const (μ : ι) (c : ℝ) (w : PhaseSpace ι) :
    partialY μ (fun _ ↦ c) w = 0 := by simp [partialY_def]

@[simp] theorem partialXi_const (μ : ι) (c : ℝ) (w : PhaseSpace ι) :
    partialXi μ (fun _ ↦ c) w = 0 := by simp [partialXi_def]

variable [Finite ι]

@[simp] theorem partialY_coordY (μ ν : ι) (w : PhaseSpace ι) :
    partialY μ (coordY ν) w = if ν = μ then 1 else 0 := by
  have := Fintype.ofFinite ι
  rw [partialY_def]
  have h : coordY (ι := ι) ν = coordYCLM ν := rfl
  rw [h, (coordYCLM ν).fderiv]; simp [coordYCLM, PiLp.single_apply]

@[simp] theorem partialXi_coordY (μ ν : ι) (w : PhaseSpace ι) :
    partialXi μ (coordY ν) w = 0 := by
  have := Fintype.ofFinite ι
  rw [partialXi_def]
  have h : coordY (ι := ι) ν = coordYCLM ν := rfl
  rw [h, (coordYCLM ν).fderiv]; simp [coordYCLM]

@[simp] theorem partialY_coordXi (μ ν : ι) (w : PhaseSpace ι) :
    partialY μ (coordXi ν) w = 0 := by
  have := Fintype.ofFinite ι
  rw [partialY_def]
  have h : coordXi (ι := ι) ν = coordXiCLM ν := rfl
  rw [h, (coordXiCLM ν).fderiv]; simp [coordXiCLM]

@[simp] theorem partialXi_coordXi (μ ν : ι) (w : PhaseSpace ι) :
    partialXi μ (coordXi ν) w = if ν = μ then 1 else 0 := by
  have := Fintype.ofFinite ι
  rw [partialXi_def]
  have h : coordXi (ι := ι) ν = coordXiCLM ν := rfl
  rw [h, (coordXiCLM ν).fderiv]; simp [coordXiCLM, PiLp.single_apply]

theorem partialY_neg (μ : ι) (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    partialY μ (fun w' ↦ -F w') w = -partialY μ F w := by
  have := Fintype.ofFinite ι; simp [partialY_def]

theorem partialXi_neg (μ : ι) (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    partialXi μ (fun w' ↦ -F w') w = -partialXi μ F w := by
  have := Fintype.ofFinite ι; simp [partialXi_def]

theorem partialY_add (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    partialY μ (fun w' ↦ F w' + G w') w = partialY μ F w + partialY μ G w := by
  have := Fintype.ofFinite ι; simp [partialY_def, fderiv_fun_add hF hG]

theorem partialXi_add (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    partialXi μ (fun w' ↦ F w' + G w') w = partialXi μ F w + partialXi μ G w := by
  have := Fintype.ofFinite ι; simp [partialXi_def, fderiv_fun_add hF hG]

theorem partialY_sub (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    partialY μ (fun w' ↦ F w' - G w') w = partialY μ F w - partialY μ G w := by
  have := Fintype.ofFinite ι; simp [partialY_def, fderiv_fun_sub hF hG]

theorem partialXi_sub (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    partialXi μ (fun w' ↦ F w' - G w') w = partialXi μ F w - partialXi μ G w := by
  have := Fintype.ofFinite ι; simp [partialXi_def, fderiv_fun_sub hF hG]

theorem partialY_const_mul (μ : ι) (c : ℝ) {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) :
    partialY μ (fun w' ↦ c * F w') w = c * partialY μ F w := by
  have := Fintype.ofFinite ι; simp [partialY_def, fderiv_const_mul hF]

theorem partialXi_const_mul (μ : ι) (c : ℝ) {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) :
    partialXi μ (fun w' ↦ c * F w') w = c * partialXi μ F w := by
  have := Fintype.ofFinite ι; simp [partialXi_def, fderiv_const_mul hF]

theorem partialY_mul (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    partialY μ (fun w' ↦ F w' * G w') w = F w * partialY μ G w + G w * partialY μ F w := by
  have := Fintype.ofFinite ι; simp [partialY_def, fderiv_fun_mul hF hG]

theorem partialXi_mul (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    partialXi μ (fun w' ↦ F w' * G w') w = F w * partialXi μ G w + G w * partialXi μ F w := by
  have := Fintype.ofFinite ι; simp [partialXi_def, fderiv_fun_mul hF hG]

theorem partialY_finset_sum {α : Type*} (μ : ι) (s : Finset α)
    {F : α → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) w) :
    partialY μ (fun w' ↦ ∑ a ∈ s, F a w') w = ∑ a ∈ s, partialY μ (F a) w := by
  have := Fintype.ofFinite ι; simp [partialY_def, fderiv_fun_sum hF]

theorem partialXi_finset_sum {α : Type*} (μ : ι) (s : Finset α)
    {F : α → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) w) :
    partialXi μ (fun w' ↦ ∑ a ∈ s, F a w') w = ∑ a ∈ s, partialXi μ (F a) w := by
  have := Fintype.ofFinite ι; simp [partialXi_def, fderiv_fun_sum hF]

theorem partialY_inv (μ : ι) {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hw : F w ≠ 0) :
    partialY μ (fun w' ↦ (F w')⁻¹) w = -partialY μ F w / (F w) ^ 2 := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun w' ↦ (F w')⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(F w ^ 2)⁻¹)).comp (fderiv ℝ F w)) w :=
    (hasFDerivAt_inv hw).comp w hF.hasFDerivAt
  rw [partialY_def, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, partialY_def]; ring

theorem partialXi_inv (μ : ι) {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hw : F w ≠ 0) :
    partialXi μ (fun w' ↦ (F w')⁻¹) w = -partialXi μ F w / (F w) ^ 2 := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun w' ↦ (F w')⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(F w ^ 2)⁻¹)).comp (fderiv ℝ F w)) w :=
    (hasFDerivAt_inv hw).comp w hF.hasFDerivAt
  rw [partialXi_def, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, partialXi_def]; ring

theorem partialY_div (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) (hw : G w ≠ 0) :
    partialY μ (fun w' ↦ F w' / G w') w =
      (partialY μ F w * G w - F w * partialY μ G w) / (G w) ^ 2 := by
  have := Fintype.ofFinite ι
  have hdiv : (fun w' ↦ F w' / G w') = fun w' ↦ F w' * (G w')⁻¹ :=
    funext fun w' ↦ div_eq_mul_inv (F w') (G w')
  rw [hdiv, partialY_mul μ hF (hG.fun_inv hw), partialY_inv μ hG hw]
  have hne : G w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  field_simp; ring

theorem partialXi_div (μ : ι) {F G : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) (hw : G w ≠ 0) :
    partialXi μ (fun w' ↦ F w' / G w') w =
      (partialXi μ F w * G w - F w * partialXi μ G w) / (G w) ^ 2 := by
  have := Fintype.ofFinite ι
  have hdiv : (fun w' ↦ F w' / G w') = fun w' ↦ F w' * (G w')⁻¹ :=
    funext fun w' ↦ div_eq_mul_inv (F w') (G w')
  rw [hdiv, partialXi_mul μ hF (hG.fun_inv hw), partialXi_inv μ hG hw]
  have hne : G w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  field_simp; ring

theorem partialY_sqrt (μ : ι) {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hw : F w ≠ 0) :
    partialY μ (fun w' ↦ Real.sqrt (F w')) w = partialY μ F w / (2 * Real.sqrt (F w)) := by
  have := Fintype.ofFinite ι
  rw [partialY_def, fderiv_sqrt hF hw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    one_div_mul_eq_div, partialY_def]

theorem partialXi_sqrt (μ : ι) {F : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F w) (hw : F w ≠ 0) :
    partialXi μ (fun w' ↦ Real.sqrt (F w')) w = partialXi μ F w / (2 * Real.sqrt (F w)) := by
  have := Fintype.ofFinite ι
  rw [partialXi_def, fderiv_sqrt hF hw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    one_div_mul_eq_div, partialXi_def]

end Partials

section CoordPartials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem partialY_coordYCov (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    partialY μ (coordYCov η ν) w = η ν μ := by
  have hfn : coordYCov η ν = fun w' ↦ ∑ ρ, η ν ρ * coordY ρ w' := funext (coordYCov_eq_sum η ν)
  rw [hfn, partialY_finset_sum μ Finset.univ (fun ρ _ ↦ (differentiableAt_coordY ρ w).const_mul _)]
  have h : ∀ ρ, partialY μ (fun w' ↦ η ν ρ * coordY ρ w') w =
      η ν ρ * (if ρ = μ then 1 else 0) := fun ρ ↦ by
    rw [partialY_const_mul μ (η ν ρ) (differentiableAt_coordY ρ w), partialY_coordY]
  simp_rw [h]; simp

@[simp] theorem partialXi_coordYCov (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    partialXi μ (coordYCov η ν) w = 0 := by
  have hfn : coordYCov η ν = fun w' ↦ ∑ ρ, η ν ρ * coordY ρ w' := funext (coordYCov_eq_sum η ν)
  rw [hfn,
    partialXi_finset_sum μ Finset.univ (fun ρ _ ↦ (differentiableAt_coordY ρ w).const_mul _)]
  have h : ∀ ρ, partialXi μ (fun w' ↦ η ν ρ * coordY ρ w') w = 0 := fun ρ ↦ by
    rw [partialXi_const_mul μ (η ν ρ) (differentiableAt_coordY ρ w), partialXi_coordY, mul_zero]
  simp_rw [h]; simp

@[simp] theorem partialY_coordXiCon (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    partialY μ (coordXiCon η ν) w = 0 := by
  have hfn : coordXiCon η ν = fun w' ↦ ∑ ρ, η ν ρ * coordXi ρ w' :=
    funext (coordXiCon_eq_sum η ν)
  rw [hfn,
    partialY_finset_sum μ Finset.univ (fun ρ _ ↦ (differentiableAt_coordXi ρ w).const_mul _)]
  have h : ∀ ρ, partialY μ (fun w' ↦ η ν ρ * coordXi ρ w') w = 0 := fun ρ ↦ by
    rw [partialY_const_mul μ (η ν ρ) (differentiableAt_coordXi ρ w), partialY_coordXi, mul_zero]
  simp_rw [h]; simp

@[simp] theorem partialXi_coordXiCon (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    partialXi μ (coordXiCon η ν) w = η ν μ := by
  have hfn : coordXiCon η ν = fun w' ↦ ∑ ρ, η ν ρ * coordXi ρ w' :=
    funext (coordXiCon_eq_sum η ν)
  rw [hfn,
    partialXi_finset_sum μ Finset.univ (fun ρ _ ↦ (differentiableAt_coordXi ρ w).const_mul _)]
  have h : ∀ ρ, partialXi μ (fun w' ↦ η ν ρ * coordXi ρ w') w =
      η ν ρ * (if ρ = μ then 1 else 0) := fun ρ ↦ by
    rw [partialXi_const_mul μ (η ν ρ) (differentiableAt_coordXi ρ w), partialXi_coordXi]
  simp_rw [h]; simp

end CoordPartials

/-! ### 3. Canonical Darboux Poisson Bracket and Jacobi Identity -/

section CanonicalBracket

variable {ι : Type*} [Fintype ι]

/-- Canonical Darboux Poisson bracket on `PhaseSpace ι`, defined directly as the Poisson bracket
associated with `TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)`. -/
noncomputable def canonicalBracket (F G : PhaseSpace ι → ℝ) (w : PhaseSpace ι) : ℝ :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket F G w

theorem canonicalBracket_def (F G : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    canonicalBracket F G w =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket F G w := by
  rw [canonicalBracket]

private theorem canonicalBracket_fun (F G : PhaseSpace ι → ℝ) :
    canonicalBracket F G =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket F G :=
  funext (canonicalBracket_def F G)

private theorem phaseSpace_eq_sum_dirs [DecidableEq ι] (u : PhaseSpace ι) :
    u = ∑ μ, u.1 μ • dirY μ + ∑ μ, u.2 μ • dirXi μ := by
  ext ν <;> simp [Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum, WithLp.ofLp_smul,
    dirY_fst, dirY_snd, dirXi_fst, dirXi_snd, Pi.single_apply]

private theorem hamiltonianVectorField_stdSymplectic [DecidableEq ι]
    (H : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H w =
      (WithLp.toLp 2 fun μ ↦ partialXi μ H w, WithLp.toLp 2 fun μ ↦ -partialY μ H w) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [TauCeti.stdSymplecticForm_apply]
  conv_rhs => rw [phaseSpace_eq_sum_dirs v]
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, ← partialY_def, ← partialXi_def, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  change ∑ μ, v.2 μ * partialXi μ H w - ∑ μ, v.1 μ * (-partialY μ H w) =
    ∑ μ, v.1 μ * partialY μ H w + ∑ μ, v.2 μ * partialXi μ H w
  simp [sub_eq_add_neg, add_comm]

/-- Coordinate sum expansion of the canonical Darboux Poisson bracket:
`{F, G}(w) = ∑ μ, (∂F/∂ȳ^μ · ∂G/∂ξ̄_μ - ∂F/∂ξ̄_μ · ∂G/∂ȳ^μ)`. -/
theorem canonicalBracket_eq_sum [DecidableEq ι]
    (F G : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    canonicalBracket F G w =
      ∑ μ, (partialY μ F w * partialXi μ G w - partialXi μ F w * partialY μ G w) := by
  rw [canonicalBracket_def, TauCeti.SymplecticForm.poissonBracket_def,
    hamiltonianVectorField_stdSymplectic, hamiltonianVectorField_stdSymplectic,
    TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change -partialY μ G w * partialXi μ F w - partialXi μ G w * -partialY μ F w = _
  ring

/-- Antisymmetry of the canonical Darboux Poisson bracket `{F, G} = -{G, F}`. -/
theorem canonicalBracket_symm (F G : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    canonicalBracket F G w = -canonicalBracket G F w := by
  rw [canonicalBracket_def, canonicalBracket_def,
    ← TauCeti.SymplecticForm.neg_poissonBracket _ F G w]

/-- Vanishing of the canonical Darboux Poisson bracket of any function with itself `{F, F} = 0`. -/
@[simp] theorem canonicalBracket_self (F : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    canonicalBracket F F w = 0 := by
  rw [canonicalBracket_def]
  exact TauCeti.SymplecticForm.poissonBracket_self _ F w

/-- Jacobi identity `{f, {g, k}} + {g, {k, f}} + {k, {f, g}} = 0` for `C^2` functions on
`PhaseSpace ι`, inherited from `TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_jacobi`. -/
theorem canonicalBracket_jacobi {f g k : PhaseSpace ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k) (w : PhaseSpace ι) :
    canonicalBracket f (canonicalBracket g k) w +
      canonicalBracket g (canonicalBracket k f) w +
      canonicalBracket k (canonicalBracket f g) w = 0 := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)
  have hjac := (TauCeti.SymplecticForm.isNondegenerate_constSmooth ω).poissonBracket_jacobi
    (TauCeti.SymplecticForm.isClosed_constSmooth ω)
    (contMDiff_iff_contDiff.2 hf) (contMDiff_iff_contDiff.2 hg)
    (contMDiff_iff_contDiff.2 hk) w
  rw [canonicalBracket_fun g k, canonicalBracket_fun k f, canonicalBracket_fun f g,
    canonicalBracket_def, canonicalBracket_def, canonicalBracket_def]
  simpa only [ω, TauCeti.SymplecticForm.poissonBracket_constSmooth] using hjac

/-- Fundamental Darboux relation `{ȳ^μ, ȳ^ν} = 0`. -/
@[simp] theorem canonicalBracket_coordY_coordY (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (coordY μ) (coordY ν) w = 0 := by
  classical
  simp [canonicalBracket_eq_sum]

/-- Fundamental Darboux relation `{ȳ^μ, ξ̄_ν} = δ^μ_ν`. -/
@[simp] theorem canonicalBracket_coordY_coordXi [DecidableEq ι] (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (coordY μ) (coordXi ν) w = if μ = ν then 1 else 0 := by
  simp [canonicalBracket_eq_sum]

/-- Fundamental Darboux relation `{ξ̄_μ, ξ̄_ν} = 0`. -/
@[simp] theorem canonicalBracket_coordXi_coordXi (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (coordXi μ) (coordXi ν) w = 0 := by
  classical
  simp [canonicalBracket_eq_sum]

/-- Lowered position coordinates commute under the canonical bracket: `{ȳ_μ, ȳ_ν} = 0`. -/
@[simp]
theorem canonicalBracket_coordYCov_coordYCov (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (coordYCov η μ) (coordYCov η ν) w = 0 := by
  classical
  simp [canonicalBracket_eq_sum]

/-- Canonical bracket of lowered position and covariant momentum: `{ȳ_μ, ξ̄_ν} = η_{μν}`. -/
@[simp] theorem canonicalBracket_coordYCov_coordXi (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (coordYCov η μ) (coordXi ν) w = η μ ν := by
  classical
  simp [canonicalBracket_eq_sum]

/-- Canonical bracket `{ξ̄_ν, ȳ_μ} = -η_{μν}`. -/
@[simp] theorem canonicalBracket_coordXi_coordYCov (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (coordXi ν) (coordYCov η μ) w = -η μ ν := by
  rw [canonicalBracket_symm, canonicalBracket_coordYCov_coordXi]

/-- Right additivity `{F, G + H} = {F, G} + {F, H}`. -/
theorem canonicalBracket_add_right (F : PhaseSpace ι → ℝ) {G H : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    canonicalBracket F (fun w' ↦ G w' + H w') w =
      canonicalBracket F G w + canonicalBracket F H w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_add _ hG hH, partialXi_add _ hG hH,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Left additivity `{F + G, H} = {F, H} + {G, H}`. -/
theorem canonicalBracket_add_left {F G : PhaseSpace ι → ℝ} (H : PhaseSpace ι → ℝ)
    {w : PhaseSpace ι} (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    canonicalBracket (fun w' ↦ F w' + G w') H w =
      canonicalBracket F H w + canonicalBracket G H w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_add _ hF hG, partialXi_add _ hF hG,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Right subtraction `{F, G - H} = {F, G} - {F, H}`. -/
theorem canonicalBracket_sub_right (F : PhaseSpace ι → ℝ) {G H : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    canonicalBracket F (fun w' ↦ G w' - H w') w =
      canonicalBracket F G w - canonicalBracket F H w := by
  rw [canonicalBracket_def, canonicalBracket_def, canonicalBracket_def]
  exact TauCeti.SymplecticForm.poissonBracket_sub_right _ F hG hH

/-- Left subtraction `{F - G, H} = {F, H} - {G, H}`. -/
theorem canonicalBracket_sub_left {F G : PhaseSpace ι → ℝ} (H : PhaseSpace ι → ℝ)
    {w : PhaseSpace ι} (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    canonicalBracket (fun w' ↦ F w' - G w') H w =
      canonicalBracket F H w - canonicalBracket G H w := by
  rw [canonicalBracket_def, canonicalBracket_def, canonicalBracket_def]
  exact TauCeti.SymplecticForm.poissonBracket_sub_left _ H hF hG

/-- Right constant homogeneity `{F, c G} = c {F, G}`. -/
@[simp] theorem canonicalBracket_const_mul_right (F : PhaseSpace ι → ℝ) (c : ℝ)
    (G : PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    canonicalBracket F (fun w' ↦ c * G w') w = c * canonicalBracket F G w := by
  rw [canonicalBracket_def, canonicalBracket_def]
  exact TauCeti.SymplecticForm.poissonBracket_const_mul_right _ F c G w

/-- Left constant homogeneity `{c F, G} = c {F, G}`. -/
@[simp] theorem canonicalBracket_const_mul_left (c : ℝ) (F G : PhaseSpace ι → ℝ)
    (w : PhaseSpace ι) :
    canonicalBracket (fun w' ↦ c * F w') G w = c * canonicalBracket F G w := by
  rw [canonicalBracket_def, canonicalBracket_def]
  exact TauCeti.SymplecticForm.poissonBracket_const_mul_left _ c F G w

/-- Right Leibniz rule `{F, G · H}(w) = G(w) {F, H}(w) + H(w) {F, G}(w)`. -/
theorem canonicalBracket_leibniz (F : PhaseSpace ι → ℝ) {G H : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    canonicalBracket F (fun w' ↦ G w' * H w') w =
      G w * canonicalBracket F H w + H w * canonicalBracket F G w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_mul _ hG hH, partialXi_mul _ hG hH,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Left Leibniz rule `{F · G, H}(w) = F(w) {G, H}(w) + G(w) {F, H}(w)`. -/
theorem canonicalBracket_leibniz_left {F G : PhaseSpace ι → ℝ} (H : PhaseSpace ι → ℝ)
    {w : PhaseSpace ι} (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    canonicalBracket (fun w' ↦ F w' * G w') H w =
      F w * canonicalBracket G H w + G w * canonicalBracket F H w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_mul _ hF hG, partialXi_mul _ hF hG,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

end CanonicalBracket

end Papers.arxiv_2509_09568
end
