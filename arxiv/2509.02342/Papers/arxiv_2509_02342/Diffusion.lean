module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Anisotropic Diffusion PDEs, Diffusivity Families, and Variational Regularizers

This module formalizes the continuous anisotropic diffusion models, diffusivity families, and
variational regularizer densities used for MRI noise reduction under standard Lean axioms.

Working on the Euclidean spatial carrier `EuclideanSpace ℝ (Fin d)` (including two-dimensional
image domains `EuclideanSpace ℝ (Fin 2)`), we define the classical spatial divergence operator via
the trace of the Fréchet derivative, the nonlinear anisotropic diffusion flux `c(‖∇u‖) ∇u`, the
Perona–Malik initial-boundary value problem with homogeneous Neumann boundary conditions, and
Nordström's biased diffusion PDE together with its stationary elliptic equation. All differential
predicates include explicit differentiability guards so that totalized derivatives never mask
non-differentiable functions.

We then formalize the Perona–Malik diffusivity admissibility conditions and analyze the four
diffusivity families `c₁`, `c₂`, `c₃`, and `c₄` (exponential, rational, total variation, and
unregularized as well as `ε`-regularized generalized elastic net), together with the associated
variational regularizer densities `R(s)` and strict concavity majorization inequalities.

## Main declarations

* `Papers.arxiv_2509_02342.spatialDiv`: trace of the spatial Fréchet derivative on
  `EuclideanSpace ℝ (Fin d)`, together with coordinate-sum expansion `spatialDiv_eq_sum_coord`.
* `Papers.arxiv_2509_02342.anisotropicFlux`: nonlinear flux vector field `c ‖∇u(x)‖ • ∇u(x)`.
* `Papers.arxiv_2509_02342.SatisfiesPeronaMalikPDE`,
  `Papers.arxiv_2509_02342.SatisfiesInitialImage`,
  `Papers.arxiv_2509_02342.SatisfiesNeumannBC`,
  `Papers.arxiv_2509_02342.SatisfiesPeronaMalikIBVP`: classical Perona–Malik PDE, initial data,
  homogeneous Neumann boundary condition, and full initial-boundary value problem.
* `Papers.arxiv_2509_02342.SatisfiesNordstromPDE`,
  `Papers.arxiv_2509_02342.SatisfiesStationaryNordstrom`: biased anisotropic diffusion PDE with
  fidelity weight `η` and its stationary elliptic counterpart, with time-independent equivalence
  `satisfiesNordstromPDE_const_time_iff` and exclusion of non-matching constant solutions
  `satisfiesNordstromPDE_const_iff`.
* `Papers.arxiv_2509_02342.IsPeronaMalikDiffusivity`: admissibility predicate requiring
  nonnegativity on `[0, ∞)`, monotone decrease on `[0, ∞)`, a positive finite right-hand limit at
  `0`, and vanishing limit at `+∞`.
* `Papers.arxiv_2509_02342.peronaMalikExp`, `Papers.arxiv_2509_02342.peronaMalikRat`,
  `Papers.arxiv_2509_02342.tvDiffusivity`, `Papers.arxiv_2509_02342.elasticNetFirstTerm`,
  `Papers.arxiv_2509_02342.elasticNetDiffusivity`,
  `Papers.arxiv_2509_02342.elasticNetRegDiffusivity`: the four diffusivity families and their
  regularity, monotonicity, and asymptotic properties.
* `Papers.arxiv_2509_02342.tvRegularizer`, `Papers.arxiv_2509_02342.elasticNetRegularizer`,
  `Papers.arxiv_2509_02342.elasticNetRegRegularizer`: variational regularizer densities in terms
  of squared gradient magnitude `s = ‖∇u‖²`, derivative identities `R'(‖∇u‖²) = c(‖∇u‖)`, and
  strict concavity tangent majorization `elasticNetRegRegularizer_le_tangent`.

## Source correspondence

* `slepova_jcam.tex`, Section 2, Section 2.1:
  -  — `SatisfiesPeronaMalikPDE`
  -  — `SatisfiesInitialImage`
  -  — `SatisfiesNeumannBC`, `SatisfiesPeronaMalikIBVP`,
    `satisfiesPeronaMalikPDE_const`, `satisfiesNeumannBC_const`
  - Lines 291–295 — `IsPeronaMalikDiffusivity`
  -  — `SatisfiesNordstromPDE`, `satisfiesNordstromPDE_const_iff`,
    `not_satisfiesNordstromPDE_const_of_nonconst`
* Section 2.1.1:
  -  — `peronaMalikExp`, `isPeronaMalikDiffusivity_peronaMalikExp`
  -  — `peronaMalikRat`, `isPeronaMalikDiffusivity_peronaMalikRat`
  -  — `tvDiffusivity`, `tendsto_tvDiffusivity_nhdsGT_zero`,
    `not_isPeronaMalikDiffusivity_tvDiffusivity`
  -  — `elasticNetFirstTerm`, `elasticNetDiffusivity`
  -  — `elasticNetDiffusivity_eq_rpow_mul`, `elasticNetDiffusivity_eq_rpow`,
    `strictAntiOn_elasticNetFirstTerm_iff`, `antitoneOn_elasticNetFirstTerm_iff`,
    `tendsto_elasticNetDiffusivity_nhdsGT_zero_atTop_iff`
  -  — `elasticNetRegDiffusivity`, `elasticNetRegDiffusivity_eq_rpow`,
    `strictAntiOn_elasticNetRegDiffusivity_iff`,
    `isPeronaMalikDiffusivity_elasticNetRegDiffusivity_iff`
  -  — `tendsto_elasticNetRegDiffusivity_atTop`
* Section 2.2:
  -  — `SatisfiesStationaryNordstrom`, `satisfiesNordstromPDE_const_time_iff`
* Section 3.2, Table 1:
  - `tvRegularizer`, `hasDerivAt_tvRegularizer`, `deriv_tvRegularizer_norm_sq`
  - `elasticNetRegularizer`, `hasDerivAt_elasticNetRegularizer`, `deriv_elasticNetRegularizer_sq`,
    `deriv_elasticNetRegularizer_ne_elasticNetDiffusivity`
  - `elasticNetRegRegularizer`, `hasDerivAt_elasticNetRegRegularizer`,
    `deriv_elasticNetRegRegularizer_sq_eq_abs`, `deriv_elasticNetRegRegularizer_sq`,
    `strictConcaveOn_rpow_add_const`, `elasticNetRegRegularizer_le_tangent`,
    `elasticNetRegRegularizer_eq_tangent_iff`

## Formalization Notes

* In `slepova_jcam.tex` (`arXiv:2509.02342v1`), Section 2.1.1
  (lines 325–334), the discussion of `c₄` writes only the upper bound `d_p < 2` when stating that
  the first term `(d_p / 2) ‖∇u‖^(d_p - 2)` is nonnegative, monotonically decreasing in `‖∇u‖`,
  and blows up as `‖∇u‖ → 0⁺`. Because of the prefactor `d_p / 2`, strict positivity, strict
  decrease on `(0, ∞)`, and blow-up to `+∞` as `g → 0⁺` hold if and only if `0 < d_p ∧ d_p < 2`
  (and non-strict antitone decrease holds if and only if `0 ≤ d_p ∧ d_p ≤ 2`): for `d_p = 0` the
  first term vanishes identically, while for `d_p < 0` (such as `d_p = -1`) it is negative and
  strictly increasing on `(0, ∞)`. This exact characterization and concrete counterexamples are
  formalized in `strictAntiOn_elasticNetFirstTerm_iff`, `antitoneOn_elasticNetFirstTerm_iff`,
  `tendsto_elasticNetDiffusivity_nhdsGT_zero_atTop_iff`,
  `strictMonoOn_elasticNetFirstTerm_neg_one`, and `elasticNetRegDiffusivity_neg_one_zero_neg`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2509_02342

/-! ### Spatial divergence, anisotropic flux, and classical PDE predicates -/

section PDE

/-- Classical spatial divergence `∇ · F(x)` of a vector field on `EuclideanSpace ℝ (Fin d)`,
defined as the trace of its Fréchet derivative `(fderiv ℝ F x).toLinearMap`. -/
noncomputable def spatialDiv {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x).toLinearMap

/-- Function-level unfolding of `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    spatialDiv F =
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x).toLinearMap := rfl

@[simp, grind =]
theorem spatialDiv_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x).toLinearMap := rfl

/-- Coordinate-sum representation of `spatialDiv` along the standard orthonormal basis of
`EuclideanSpace ℝ (Fin d)`: `∇ · F(x) = ∑ᵢ ∂ᵢ Fᵢ(x)`. -/
theorem spatialDiv_eq_sum_coord {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x = ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)).ofLp i := by
  rw [spatialDiv_apply, LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ (Fin d))]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- Two-dimensional specialization of `spatialDiv` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem spatialDiv_fin2 (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv F x =
      (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 0 +
        (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 1 := by
  rw [spatialDiv_eq_sum_coord, Fin.sum_univ_two]

/-- The spatial divergence of a constant vector field vanishes everywhere. -/
theorem spatialDiv_const {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ ↦ v) x = 0 := by
  rw [spatialDiv_apply, (hasFDerivAt_const v x).fderiv]
  simp

/-- The spatial divergence of the zero vector field vanishes everywhere. -/
theorem spatialDiv_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
  spatialDiv_const 0 x

/-- Linearity of `spatialDiv` under pointwise addition for differentiable vector fields. -/
theorem spatialDiv_add {d : ℕ} {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (F + G) x = spatialDiv F x + spatialDiv G x := by
  have hFG : fderiv ℝ (F + G) x = fderiv ℝ F x + fderiv ℝ G x :=
    (hF.hasFDerivAt.add hG.hasFDerivAt).fderiv
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, hFG,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Scalar homogeneity of `spatialDiv` for a differentiable vector field. -/
theorem spatialDiv_const_smul {d : ℕ} (a : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    spatialDiv (a • F) x = a * spatialDiv F x := by
  have haF : fderiv ℝ (a • F) x = a • fderiv ℝ F x := (hF.hasFDerivAt.const_smul a).fderiv
  rw [spatialDiv_apply, spatialDiv_apply, haF, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]

/-- Nonlinear anisotropic diffusion flux `c(‖∇u(x)‖) ∇u(x)` at `x ∈ ℝᵈ`. -/
noncomputable def anisotropicFlux {d : ℕ} (c : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  c ‖gradient u x‖ • gradient u x

/-- Function-level unfolding of `anisotropicFlux`. -/
theorem anisotropicFlux_def {d : ℕ} (c : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    anisotropicFlux c u = fun x ↦ c ‖gradient u x‖ • gradient u x := rfl

@[simp, grind =]
theorem anisotropicFlux_apply {d : ℕ} (c : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicFlux c u x = c ‖gradient u x‖ • gradient u x := rfl

/-- The anisotropic diffusion flux of a spatially constant image vanishes identically. -/
theorem anisotropicFlux_const {d : ℕ} (c : ℝ → ℝ) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicFlux c (fun _ ↦ m) x = 0 := by
  rw [anisotropicFlux_apply, gradient_fun_const, smul_zero]

/-- Classical Perona–Malik anisotropic diffusion PDE
`∂ₜ u(x, t) = ∇ · (c(‖∇u(x, t)‖) ∇u(x, t))` on `Ω × (0, T)`, with explicit spatial
differentiability of both `u(·, t)` and the flux field `anisotropicFlux c (u · t)`. -/
def SatisfiesPeronaMalikPDE {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (c : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (anisotropicFlux c (fun y ↦ u y t)) x ∧
      HasDerivAt (fun s ↦ u x s) (spatialDiv (anisotropicFlux c (fun y ↦ u y t)) x) t

/-- Unfolding of `SatisfiesPeronaMalikPDE`. -/
theorem satisfiesPeronaMalikPDE_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (c : ℝ → ℝ) :
    SatisfiesPeronaMalikPDE Ω T c =
      fun u ↦ ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (anisotropicFlux c (fun y ↦ u y t)) x ∧
          HasDerivAt (fun s ↦ u x s) (spatialDiv (anisotropicFlux c (fun y ↦ u y t)) x) t := rfl

@[simp, grind =]
theorem satisfiesPeronaMalikPDE_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {c : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    SatisfiesPeronaMalikPDE Ω T c u ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (anisotropicFlux c (fun y ↦ u y t)) x ∧
          HasDerivAt (fun s ↦ u x s) (spatialDiv (anisotropicFlux c (fun y ↦ u y t)) x) t :=
  Iff.rfl

/-- Initial image condition `u(x, 0) = f(x)` for all `x ∈ Ω`. -/
def SatisfiesInitialImage {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, u x 0 = f x

/-- Unfolding of `SatisfiesInitialImage`. -/
theorem satisfiesInitialImage_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesInitialImage Ω f = fun u ↦ ∀ x ∈ Ω, u x 0 = f x := rfl

@[simp, grind =]
theorem satisfiesInitialImage_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    SatisfiesInitialImage Ω f u ↔ ∀ x ∈ Ω, u x 0 = f x := Iff.rfl

/-- Homogeneous Neumann boundary condition `⟨∇u(x, t), n(x)⟩ = 0` on `∂Ω × (0, T)`, guarded by
spatial differentiability of `u(·, t)` at each boundary point `x ∈ frontier Ω`. -/
def SatisfiesNeumannBC {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧ inner ℝ (gradient (fun y ↦ u y t) x) (nVec x) = 0

/-- Unfolding of `SatisfiesNeumannBC`. -/
theorem satisfiesNeumannBC_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesNeumannBC Ω T nVec =
      fun u ↦ ∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          inner ℝ (gradient (fun y ↦ u y t) x) (nVec x) = 0 := rfl

@[simp, grind =]
theorem satisfiesNeumannBC_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    SatisfiesNeumannBC Ω T nVec u ↔
      ∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          inner ℝ (gradient (fun y ↦ u y t) x) (nVec x) = 0 := Iff.rfl

/-- Full classical Perona–Malik initial-boundary value problem on `Ω × (0, T)`, combining the
diffusion PDE, initial image condition, and homogeneous Neumann boundary condition. -/
def SatisfiesPeronaMalikIBVP {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (c : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  SatisfiesPeronaMalikPDE Ω T c u ∧ SatisfiesInitialImage Ω f u ∧ SatisfiesNeumannBC Ω T nVec u

/-- Unfolding of `SatisfiesPeronaMalikIBVP`. -/
theorem satisfiesPeronaMalikIBVP_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (c : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesPeronaMalikIBVP Ω T c f nVec =
      fun u ↦ SatisfiesPeronaMalikPDE Ω T c u ∧
        SatisfiesInitialImage Ω f u ∧ SatisfiesNeumannBC Ω T nVec u := rfl

@[simp, grind =]
theorem satisfiesPeronaMalikIBVP_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {c : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    SatisfiesPeronaMalikIBVP Ω T c f nVec u ↔
      SatisfiesPeronaMalikPDE Ω T c u ∧
        SatisfiesInitialImage Ω f u ∧ SatisfiesNeumannBC Ω T nVec u := Iff.rfl

/-- Any spatially and temporally constant image `(x, t) ↦ m` is a classical solution of the
unbiased Perona–Malik PDE on `Ω × (0, T)`. -/
theorem satisfiesPeronaMalikPDE_const {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (c : ℝ → ℝ) (m : ℝ) :
    SatisfiesPeronaMalikPDE Ω T c (fun _ _ ↦ m) := by
  intro x _ t _
  have hflux : anisotropicFlux c (fun _ : EuclideanSpace ℝ (Fin d) ↦ m) = fun _ ↦ 0 :=
    funext (anisotropicFlux_const c m)
  refine ⟨differentiableAt_const m, hflux ▸ differentiableAt_const 0, ?_⟩
  rw [hflux, spatialDiv_const]
  exact hasDerivAt_const t m

/-- Any spatially and temporally constant image `(x, t) ↦ m` satisfies the homogeneous Neumann
boundary condition on `∂Ω × (0, T)`. -/
theorem satisfiesNeumannBC_const {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : ℝ) :
    SatisfiesNeumannBC Ω T nVec (fun _ _ ↦ m) := by
  intro x _ _ _
  exact ⟨differentiableAt_const m, by rw [gradient_fun_const, inner_zero_left]⟩

/-- A constant image `(x, t) ↦ m` solves the full Perona–Malik IBVP whenever the initial data takes
the constant value `m` on `Ω`. -/
theorem satisfiesPeronaMalikIBVP_const {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (c : ℝ → ℝ) (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : ℝ) :
    SatisfiesPeronaMalikIBVP Ω T c (fun _ ↦ m) nVec (fun _ _ ↦ m) :=
  ⟨satisfiesPeronaMalikPDE_const Ω T c m, fun _ _ ↦ rfl, satisfiesNeumannBC_const Ω T nVec m⟩

/-- Nordström's biased anisotropic diffusion PDE
`∂ₜ u(x, t) = ∇ · (c(‖∇u(x, t)‖) ∇u(x, t)) + η (f(x) - u(x, t))` on `Ω × (0, T)`, penalizing
deviation of the evolving image `u` from the initial image `f` with fidelity weight `η`. -/
def SatisfiesNordstromPDE {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (c : ℝ → ℝ)
    (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (anisotropicFlux c (fun y ↦ u y t)) x ∧
      HasDerivAt (fun s ↦ u x s)
        (spatialDiv (anisotropicFlux c (fun y ↦ u y t)) x + η * (f x - u x t)) t

/-- Unfolding of `SatisfiesNordstromPDE`. -/
theorem satisfiesNordstromPDE_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (c : ℝ → ℝ) (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesNordstromPDE Ω T c η f =
      fun u ↦ ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (anisotropicFlux c (fun y ↦ u y t)) x ∧
          HasDerivAt (fun s ↦ u x s)
            (spatialDiv (anisotropicFlux c (fun y ↦ u y t)) x + η * (f x - u x t)) t := rfl

@[simp, grind =]
theorem satisfiesNordstromPDE_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {c : ℝ → ℝ} {η : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    SatisfiesNordstromPDE Ω T c η f u ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (anisotropicFlux c (fun y ↦ u y t)) x ∧
          HasDerivAt (fun s ↦ u x s)
            (spatialDiv (anisotropicFlux c (fun y ↦ u y t)) x + η * (f x - u x t)) t := Iff.rfl

/-- Stationary Nordström elliptic PDE `0 = ∇ · (c(‖∇w(x)‖) ∇w(x)) + η (f(x) - w(x))` on `Ω`,
guarded by spatial differentiability of `w` and its anisotropic flux field. -/
def SatisfiesStationaryNordstrom {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ → ℝ)
    (η : ℝ) (f w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ Ω,
    DifferentiableAt ℝ w x ∧
      DifferentiableAt ℝ (anisotropicFlux c w) x ∧
      spatialDiv (anisotropicFlux c w) x + η * (f x - w x) = 0

/-- Unfolding of `SatisfiesStationaryNordstrom`. -/
theorem satisfiesStationaryNordstrom_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℝ → ℝ) (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesStationaryNordstrom Ω c η f =
      fun w ↦ ∀ x ∈ Ω,
        DifferentiableAt ℝ w x ∧
          DifferentiableAt ℝ (anisotropicFlux c w) x ∧
          spatialDiv (anisotropicFlux c w) x + η * (f x - w x) = 0 := rfl

@[simp, grind =]
theorem satisfiesStationaryNordstrom_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℝ → ℝ} {η : ℝ} {f w : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesStationaryNordstrom Ω c η f w ↔
      ∀ x ∈ Ω,
        DifferentiableAt ℝ w x ∧
          DifferentiableAt ℝ (anisotropicFlux c w) x ∧
          spatialDiv (anisotropicFlux c w) x + η * (f x - w x) = 0 := Iff.rfl

/-- For positive horizon `0 < T`, a time-independent profile `(x, t) ↦ w(x)` satisfies the
time-dependent Nordström PDE on `Ω × (0, T)` if and only if `w` satisfies the stationary Nordström
equation on `Ω`. -/
theorem satisfiesNordstromPDE_const_time_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : 0 < T) (c : ℝ → ℝ) (η : ℝ) (f w : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesNordstromPDE Ω T c η f (fun x _ ↦ w x) ↔ SatisfiesStationaryNordstrom Ω c η f w := by
  constructor
  · intro h x hx
    obtain ⟨hw, hflux, hderiv⟩ := h x hx (T / 2) ⟨by linarith, by linarith⟩
    exact ⟨hw, hflux, hderiv.unique (hasDerivAt_const (T / 2) (w x))⟩
  · intro h x hx t _
    obtain ⟨hw, hflux, hzero⟩ := h x hx
    exact ⟨hw, hflux, hzero ▸ hasDerivAt_const t (w x)⟩

/-- For nonzero fidelity weight `η ≠ 0`, a constant profile `w(x) = m` solves the stationary
Nordström equation on `Ω` if and only if `f` is identically equal to `m` on `Ω`. -/
theorem satisfiesStationaryNordstrom_const_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (c : ℝ → ℝ) {η : ℝ} (hη : η ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℝ) :
    SatisfiesStationaryNordstrom Ω c η f (fun _ ↦ m) ↔ ∀ x ∈ Ω, f x = m := by
  have hflux : anisotropicFlux c (fun _ : EuclideanSpace ℝ (Fin d) ↦ m) = fun _ ↦ 0 :=
    funext (anisotropicFlux_const c m)
  constructor
  · intro h x hx
    obtain ⟨_, _, heq⟩ := h x hx
    rw [hflux, spatialDiv_const, zero_add, mul_eq_zero] at heq
    exact sub_eq_zero.mp (heq.resolve_left hη)
  · intro hf x hx
    refine ⟨differentiableAt_const m, hflux ▸ differentiableAt_const 0, ?_⟩
    rw [hflux, spatialDiv_const, hf x hx, sub_self, mul_zero, add_zero]

/-- For `0 < T` and `η ≠ 0`, a constant image `(x, t) ↦ m` solves the Nordström PDE on `Ω × (0, T)`
if and only if the initial image `f` is identically equal to `m` on `Ω`. -/
theorem satisfiesNordstromPDE_const_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : 0 < T) (c : ℝ → ℝ) {η : ℝ} (hη : η ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℝ) :
    SatisfiesNordstromPDE Ω T c η f (fun _ _ ↦ m) ↔ ∀ x ∈ Ω, f x = m :=
  (satisfiesNordstromPDE_const_time_iff hT c η f (fun _ ↦ m)).trans
    (satisfiesStationaryNordstrom_const_iff c hη f m)

/-- When `0 < η` and `f` takes at least two distinct values on `Ω`, no constant profile `m`
satisfies the stationary Nordström equation on `Ω`. -/
theorem not_satisfiesStationaryNordstrom_const_of_nonconst {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (c : ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hne : f x₁ ≠ f x₂) (m : ℝ) :
    ¬ SatisfiesStationaryNordstrom Ω c η f (fun _ ↦ m) := by
  rw [satisfiesStationaryNordstrom_const_iff c hη.ne' f m]
  exact fun hall ↦ hne ((hall x₁ hx₁).trans (hall x₂ hx₂).symm)

/-- When `0 < T`, `0 < η`, and the initial image `f` is non-constant on `Ω`, no constant image
`(x, t) ↦ m` solves Nordström's biased diffusion PDE on `Ω × (0, T)`, contrasting with
`satisfiesPeronaMalikPDE_const`. -/
theorem not_satisfiesNordstromPDE_const_of_nonconst {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT : 0 < T) (c : ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hne : f x₁ ≠ f x₂) (m : ℝ) :
    ¬ SatisfiesNordstromPDE Ω T c η f (fun _ _ ↦ m) := by
  rw [satisfiesNordstromPDE_const_time_iff hT]
  exact not_satisfiesStationaryNordstrom_const_of_nonconst c hη hx₁ hx₂ hne m

end PDE

/-! ### Perona–Malik diffusivity admissibility and diffusivity families -/

section Diffusivity

/-- Admissibility conditions for a Perona–Malik diffusivity function `c : ℝ → ℝ` of the gradient
magnitude `g = ‖∇u‖`: nonnegativity for `g ≥ 0`, monotone decrease on `[0, ∞)`, existence of a
positive finite right-hand limit `M ∈ (0, ∞)` as `g → 0⁺`, and vanishing limit as `g → +∞`. -/
def IsPeronaMalikDiffusivity (c : ℝ → ℝ) : Prop :=
  (∀ g ≥ 0, 0 ≤ c g) ∧
    AntitoneOn c (Set.Ici 0) ∧
    (∃ M > 0, Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds M)) ∧
    Filter.Tendsto c Filter.atTop (nhds 0)

/-- Unfolding of `IsPeronaMalikDiffusivity`. -/
theorem isPeronaMalikDiffusivity_def :
    IsPeronaMalikDiffusivity =
      fun c ↦ (∀ g ≥ 0, 0 ≤ c g) ∧ AntitoneOn c (Set.Ici 0) ∧
        (∃ M > 0, Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds M)) ∧
        Filter.Tendsto c Filter.atTop (nhds 0) := rfl

@[simp, grind =]
theorem isPeronaMalikDiffusivity_iff {c : ℝ → ℝ} :
    IsPeronaMalikDiffusivity c ↔
      (∀ g ≥ 0, 0 ≤ c g) ∧ AntitoneOn c (Set.Ici 0) ∧
        (∃ M > 0, Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds M)) ∧
        Filter.Tendsto c Filter.atTop (nhds 0) := Iff.rfl

/-- Exponential Perona–Malik diffusivity coefficient `c₁(g) = exp(-(g / K)²)`. -/
noncomputable def peronaMalikExp (K g : ℝ) : ℝ := Real.exp (-(g / K) ^ 2)

/-- Function-level unfolding of `peronaMalikExp`. -/
theorem peronaMalikExp_def (K : ℝ) : peronaMalikExp K = fun g ↦ Real.exp (-(g / K) ^ 2) := rfl

@[simp, grind =]
theorem peronaMalikExp_apply (K g : ℝ) : peronaMalikExp K g = Real.exp (-(g / K) ^ 2) := rfl

/-- `peronaMalikExp K` is strictly positive everywhere. -/
theorem peronaMalikExp_pos (K g : ℝ) : 0 < peronaMalikExp K g := Real.exp_pos _

/-- `peronaMalikExp K` is nonnegative everywhere. -/
theorem peronaMalikExp_nonneg (K g : ℝ) : 0 ≤ peronaMalikExp K g := (peronaMalikExp_pos K g).le

/-- Value of `peronaMalikExp K` at zero gradient magnitude. -/
theorem peronaMalikExp_zero (K : ℝ) : peronaMalikExp K 0 = 1 := by simp [peronaMalikExp_apply]

/-- Continuity of `peronaMalikExp K` on `ℝ`. -/
theorem continuous_peronaMalikExp (K : ℝ) : Continuous (peronaMalikExp K) := by
  rw [peronaMalikExp_def]; fun_prop

/-- For `0 < K`, `peronaMalikExp K` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_peronaMalikExp {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (peronaMalikExp K) (Set.Ici 0) := by
  intro g₁ hg₁ g₂ _ hlt
  rw [peronaMalikExp_apply, peronaMalikExp_apply]
  have hdiv : g₁ / K < g₂ / K := div_lt_div_of_pos_right hlt hK
  have hg₁K : 0 ≤ g₁ / K := div_nonneg hg₁ hK.le
  exact Real.exp_lt_exp.mpr (neg_lt_neg
    (sq_lt_sq.mpr ((abs_of_nonneg hg₁K).symm ▸ hdiv.trans_le (le_abs_self _))))

/-- Right-hand limit `lim_{g → 0⁺} peronaMalikExp K g = 1`. -/
theorem tendsto_peronaMalikExp_nhdsGT_zero (K : ℝ) :
    Filter.Tendsto (peronaMalikExp K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  peronaMalikExp_zero K ▸ (continuous_peronaMalikExp K).continuousWithinAt

/-- For `0 < K`, `peronaMalikExp K g → 0` as `g → +∞`. -/
theorem tendsto_peronaMalikExp_atTop {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (peronaMalikExp K) Filter.atTop (nhds 0) := by
  rw [peronaMalikExp_def]
  have hsq : Filter.Tendsto (fun g : ℝ ↦ (g / K) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_div_const hK)
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)

/-- For `0 < K`, `peronaMalikExp K` satisfies all Perona–Malik diffusivity conditions (`M = 1`). -/
theorem isPeronaMalikDiffusivity_peronaMalikExp {K : ℝ} (hK : 0 < K) :
    IsPeronaMalikDiffusivity (peronaMalikExp K) :=
  ⟨fun g _ ↦ peronaMalikExp_nonneg K g, (strictAntiOn_peronaMalikExp hK).antitoneOn,
    ⟨1, zero_lt_one, tendsto_peronaMalikExp_nhdsGT_zero K⟩, tendsto_peronaMalikExp_atTop hK⟩

/-- Rational Perona–Malik diffusivity coefficient `c₂(g) = 1 / (1 + (g / K)²)`. -/
noncomputable def peronaMalikRat (K g : ℝ) : ℝ := 1 / (1 + (g / K) ^ 2)

/-- Function-level unfolding of `peronaMalikRat`. -/
theorem peronaMalikRat_def (K : ℝ) : peronaMalikRat K = fun g ↦ 1 / (1 + (g / K) ^ 2) := rfl

@[simp, grind =]
theorem peronaMalikRat_apply (K g : ℝ) : peronaMalikRat K g = 1 / (1 + (g / K) ^ 2) := rfl

/-- `peronaMalikRat K` is strictly positive everywhere. -/
theorem peronaMalikRat_pos (K g : ℝ) : 0 < peronaMalikRat K g := by
  rw [peronaMalikRat_apply]; positivity

/-- `peronaMalikRat K` is nonnegative everywhere. -/
theorem peronaMalikRat_nonneg (K g : ℝ) : 0 ≤ peronaMalikRat K g := (peronaMalikRat_pos K g).le

/-- Value of `peronaMalikRat K` at zero gradient magnitude. -/
theorem peronaMalikRat_zero (K : ℝ) : peronaMalikRat K 0 = 1 := by simp [peronaMalikRat_apply]

/-- Continuity of `peronaMalikRat K` on `ℝ`. -/
theorem continuous_peronaMalikRat (K : ℝ) : Continuous (peronaMalikRat K) := by
  rw [peronaMalikRat_def]
  exact continuous_const.div (by fun_prop) fun g ↦ by positivity

/-- For `0 < K`, `peronaMalikRat K` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_peronaMalikRat {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (peronaMalikRat K) (Set.Ici 0) := by
  intro g₁ hg₁ g₂ _ hlt
  rw [peronaMalikRat_apply, peronaMalikRat_apply]
  have hdiv : g₁ / K < g₂ / K := div_lt_div_of_pos_right hlt hK
  have hg₁K : 0 ≤ g₁ / K := div_nonneg hg₁ hK.le
  have hsq : (g₁ / K) ^ 2 < (g₂ / K) ^ 2 :=
    sq_lt_sq.mpr ((abs_of_nonneg hg₁K).symm ▸ hdiv.trans_le (le_abs_self _))
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Right-hand limit `lim_{g → 0⁺} peronaMalikRat K g = 1`. -/
theorem tendsto_peronaMalikRat_nhdsGT_zero (K : ℝ) :
    Filter.Tendsto (peronaMalikRat K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  peronaMalikRat_zero K ▸ (continuous_peronaMalikRat K).continuousWithinAt

/-- For `0 < K`, `peronaMalikRat K g → 0` as `g → +∞`. -/
theorem tendsto_peronaMalikRat_atTop {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (peronaMalikRat K) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun g : ℝ ↦ (g / K) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_div_const hK)
  have hden : Filter.Tendsto (fun g : ℝ ↦ 1 + (g / K) ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 hsq
  simpa [peronaMalikRat_def, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

/-- For `0 < K`, `peronaMalikRat K` satisfies all Perona–Malik diffusivity conditions (`M = 1`). -/
theorem isPeronaMalikDiffusivity_peronaMalikRat {K : ℝ} (hK : 0 < K) :
    IsPeronaMalikDiffusivity (peronaMalikRat K) :=
  ⟨fun g _ ↦ peronaMalikRat_nonneg K g, (strictAntiOn_peronaMalikRat hK).antitoneOn,
    ⟨1, zero_lt_one, tendsto_peronaMalikRat_nhdsGT_zero K⟩, tendsto_peronaMalikRat_atTop hK⟩

/-- Parameter-free total variation diffusivity coefficient `c₃(g) = 1 / g`. -/
noncomputable def tvDiffusivity (g : ℝ) : ℝ := 1 / g

/-- Function-level unfolding of `tvDiffusivity`. -/
theorem tvDiffusivity_def : tvDiffusivity = fun g ↦ 1 / g := rfl

@[simp, grind =]
theorem tvDiffusivity_apply (g : ℝ) : tvDiffusivity g = 1 / g := rfl

/-- `tvDiffusivity g` is strictly positive for `0 < g`. -/
theorem tvDiffusivity_pos {g : ℝ} (hg : 0 < g) : 0 < tvDiffusivity g := one_div_pos.mpr hg

/-- `tvDiffusivity` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_tvDiffusivity : StrictAntiOn tvDiffusivity (Set.Ioi 0) :=
  fun _ hg₁ _ _ hlt ↦ one_div_lt_one_div_of_lt hg₁ hlt

/-- Singular blow-up `lim_{g → 0⁺} tvDiffusivity g = +∞` at zero gradient. -/
theorem tendsto_tvDiffusivity_nhdsGT_zero :
    Filter.Tendsto tvDiffusivity (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  simpa [tvDiffusivity_def, one_div] using tendsto_inv_nhdsGT_zero

/-- Decay `lim_{g → +∞} tvDiffusivity g = 0` at large gradients. -/
theorem tendsto_tvDiffusivity_atTop :
    Filter.Tendsto tvDiffusivity Filter.atTop (nhds 0) := by
  simpa [tvDiffusivity_def, one_div] using tendsto_inv_atTop_zero

private lemma not_tendsto_nhds_of_tendsto_nhdsGT_zero_atTop {f : ℝ → ℝ}
    (htop : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) (M : ℝ) :
    ¬ Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
  intro hM
  have h1 := htop.eventually (eventually_ge_atTop (M + 1))
  have h2 := hM.eventually (eventually_lt_nhds (by linarith : M < M + 1))
  obtain ⟨_, hg1, hg2⟩ := (h1.and h2).exists
  linarith

/-- Because `tvDiffusivity` blows up as `g → 0⁺`, it does not satisfy `IsPeronaMalikDiffusivity`. -/
theorem not_isPeronaMalikDiffusivity_tvDiffusivity :
    ¬ IsPeronaMalikDiffusivity tvDiffusivity := by
  rintro ⟨_, _, ⟨M, _, hM⟩, _⟩
  exact not_tendsto_nhds_of_tendsto_nhdsGT_zero_atTop tendsto_tvDiffusivity_nhdsGT_zero M hM

private lemma one_div_rpow_one_sub_half (dp : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (1 / x) ^ (1 - dp / 2) = x ^ (dp / 2 - 1) := by
  rw [one_div, Real.inv_rpow hx, ← Real.rpow_neg hx]
  congr 1; ring

private lemma dp_mem_Ioo_of_mul_rpow_sub_neg {dp a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs_neg : dp < 2 → s < 0) (hs_nonneg : 2 ≤ dp → 0 ≤ s)
    (h : (dp / 2) * (b ^ s - a ^ s) < 0) : 0 < dp ∧ dp < 2 := by
  have hdp₀ : 0 < dp := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hneg
    · norm_num at h
    · have hpow : b ^ s < a ^ s := Real.rpow_lt_rpow_of_neg ha hab (hs_neg (by linarith))
      linarith [mul_pos_of_neg_of_neg (by linarith : dp / 2 < 0) (sub_neg.mpr hpow)]
  refine ⟨hdp₀, ?_⟩
  by_contra hge
  push Not at hge
  have hpow : a ^ s ≤ b ^ s := Real.rpow_le_rpow ha.le hab.le (hs_nonneg hge)
  linarith [mul_nonneg (by linarith : 0 ≤ dp / 2) (sub_nonneg.mpr hpow)]

private lemma dp_mem_Icc_of_mul_rpow_sub_nonpos {dp a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs_neg : dp < 2 → s < 0) (hs_pos : 2 < dp → 0 < s)
    (h : (dp / 2) * (b ^ s - a ^ s) ≤ 0) : 0 ≤ dp ∧ dp ≤ 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    have hpow : b ^ s < a ^ s := Real.rpow_lt_rpow_of_neg ha hab (hs_neg (by linarith))
    linarith [mul_pos_of_neg_of_neg (by linarith : dp / 2 < 0) (sub_neg.mpr hpow)]
  · by_contra hgt
    push Not at hgt
    have hpow : a ^ s < b ^ s := Real.rpow_lt_rpow ha.le hab (hs_pos hgt)
    linarith [mul_pos (by linarith : 0 < dp / 2) (sub_pos.mpr hpow)]

/-- Gradient-dependent first term `(dp / 2) * (1 / g²) ^ (1 - dp / 2)` of the unregularized
generalized elastic net diffusivity. -/
noncomputable def elasticNetFirstTerm (dp g : ℝ) : ℝ :=
  (dp / 2) * (1 / g ^ 2) ^ (1 - dp / 2)

/-- Function-level unfolding of `elasticNetFirstTerm`. -/
theorem elasticNetFirstTerm_def (dp : ℝ) :
    elasticNetFirstTerm dp = fun g ↦ (dp / 2) * (1 / g ^ 2) ^ (1 - dp / 2) := rfl

@[simp, grind =]
theorem elasticNetFirstTerm_apply (dp g : ℝ) :
    elasticNetFirstTerm dp g = (dp / 2) * (1 / g ^ 2) ^ (1 - dp / 2) := rfl

/-- Unregularized generalized elastic net diffusivity coefficient
`c₄(g) = (dp / 2) * (1 / g²) ^ (1 - dp / 2) + K`. -/
noncomputable def elasticNetDiffusivity (dp K g : ℝ) : ℝ :=
  elasticNetFirstTerm dp g + K

/-- Function-level unfolding of `elasticNetDiffusivity`. -/
theorem elasticNetDiffusivity_def (dp K : ℝ) :
    elasticNetDiffusivity dp K = fun g ↦ elasticNetFirstTerm dp g + K := rfl

@[simp, grind =]
theorem elasticNetDiffusivity_apply (dp K g : ℝ) :
    elasticNetDiffusivity dp K g = elasticNetFirstTerm dp g + K := rfl

/-- For `0 < g`, `elasticNetFirstTerm dp g = (dp / 2) * g ^ (2 * (dp / 2 - 1))`. -/
theorem elasticNetFirstTerm_eq_rpow_mul {dp g : ℝ} (hg : 0 < g) :
    elasticNetFirstTerm dp g = (dp / 2) * g ^ (2 * (dp / 2 - 1)) := by
  rw [elasticNetFirstTerm_apply, one_div_rpow_one_sub_half dp (sq_nonneg g),
    ← Real.rpow_natCast g 2, ← Real.rpow_mul hg.le]
  norm_num

/-- For `0 < g`, `elasticNetFirstTerm dp g = (dp / 2) * g ^ (dp - 2)`. -/
theorem elasticNetFirstTerm_eq_rpow {dp g : ℝ} (hg : 0 < g) :
    elasticNetFirstTerm dp g = (dp / 2) * g ^ (dp - 2) := by
  rw [elasticNetFirstTerm_eq_rpow_mul hg]; congr 2; ring

/-- Intermediate power-law rewrite
`elasticNetDiffusivity dp K g = (dp / 2) * g ^ (2 * (dp / 2 - 1)) + K` for `0 < g`. -/
theorem elasticNetDiffusivity_eq_rpow_mul (dp K : ℝ) {g : ℝ} (hg : 0 < g) :
    elasticNetDiffusivity dp K g = (dp / 2) * g ^ (2 * (dp / 2 - 1)) + K := by
  rw [elasticNetDiffusivity_apply, elasticNetFirstTerm_eq_rpow_mul hg]

/-- Simplified power-law rewrite `elasticNetDiffusivity dp K g = (dp / 2) * g ^ (dp - 2) + K`
for `0 < g`. -/
theorem elasticNetDiffusivity_eq_rpow (dp K : ℝ) {g : ℝ} (hg : 0 < g) :
    elasticNetDiffusivity dp K g = (dp / 2) * g ^ (dp - 2) + K := by
  rw [elasticNetDiffusivity_apply, elasticNetFirstTerm_eq_rpow hg]

/-- Necessary and sufficient condition for `elasticNetFirstTerm dp` to be strictly decreasing on
`(0, ∞)`: both `0 < dp` and `dp < 2` are required. -/
theorem strictAntiOn_elasticNetFirstTerm_iff {dp : ℝ} :
    StrictAntiOn (elasticNetFirstTerm dp) (Set.Ioi 0) ↔ 0 < dp ∧ dp < 2 := by
  constructor
  · intro h
    have h12 : elasticNetFirstTerm dp 2 < elasticNetFirstTerm dp 1 :=
      h (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) one_lt_two
    rw [elasticNetFirstTerm_eq_rpow zero_lt_two, elasticNetFirstTerm_eq_rpow zero_lt_one] at h12
    exact dp_mem_Ioo_of_mul_rpow_sub_neg (s := dp - 2) zero_lt_one one_lt_two
      (fun hlt ↦ by linarith) (fun hge ↦ by linarith) (by linarith)
  · rintro ⟨hdp₀, hdp₂⟩ g₁ hg₁ g₂ hg₂ hlt
    rw [elasticNetFirstTerm_eq_rpow hg₁, elasticNetFirstTerm_eq_rpow hg₂]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hg₁ hlt (by linarith)) (by linarith)

/-- Necessary and sufficient condition for `elasticNetFirstTerm dp` to be antitone (nonincreasing)
on `(0, ∞)`: `0 ≤ dp ∧ dp ≤ 2`. -/
theorem antitoneOn_elasticNetFirstTerm_iff {dp : ℝ} :
    AntitoneOn (elasticNetFirstTerm dp) (Set.Ioi 0) ↔ 0 ≤ dp ∧ dp ≤ 2 := by
  constructor
  · intro h
    have h12 : elasticNetFirstTerm dp 2 ≤ elasticNetFirstTerm dp 1 :=
      h (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) one_lt_two.le
    rw [elasticNetFirstTerm_eq_rpow zero_lt_two, elasticNetFirstTerm_eq_rpow zero_lt_one] at h12
    exact dp_mem_Icc_of_mul_rpow_sub_nonpos (s := dp - 2) zero_lt_one one_lt_two
      (fun hlt ↦ by linarith) (fun hgt ↦ by linarith) (by linarith)
  · rintro ⟨hdp₀, hdp₂⟩
    rcases eq_or_lt_of_le hdp₀ with rfl | hdp₀'
    · intro _ _ _ _ _; simp [elasticNetFirstTerm_apply]
    · rcases eq_or_lt_of_le hdp₂ with rfl | hdp₂'
      · intro g₁ hg₁ g₂ hg₂ _
        rw [elasticNetFirstTerm_eq_rpow hg₁, elasticNetFirstTerm_eq_rpow hg₂]; simp
      · exact (strictAntiOn_elasticNetFirstTerm_iff.mpr ⟨hdp₀', hdp₂'⟩).antitoneOn

/-- Counterexample for negative diffusion power `dp = -1 < 2`: `elasticNetFirstTerm (-1)` is
strictly increasing rather than decreasing on `(0, ∞)`. -/
theorem strictMonoOn_elasticNetFirstTerm_neg_one :
    StrictMonoOn (elasticNetFirstTerm (-1)) (Set.Ioi 0) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [elasticNetFirstTerm_eq_rpow hg₁, elasticNetFirstTerm_eq_rpow hg₂]
  exact mul_lt_mul_of_neg_left
    (Real.rpow_lt_rpow_of_neg hg₁ hlt (by norm_num)) (by norm_num)

/-- For `dp = -1 < 2`, `elasticNetFirstTerm (-1)` fails to be antitone on `(0, ∞)`. -/
theorem not_antitoneOn_elasticNetFirstTerm_neg_one :
    ¬ AntitoneOn (elasticNetFirstTerm (-1)) (Set.Ioi 0) := by
  rw [antitoneOn_elasticNetFirstTerm_iff]; norm_num

/-- For `dp = -1 < 2` and every `g > 0`, `elasticNetFirstTerm (-1) g` is strictly negative. -/
theorem elasticNetFirstTerm_neg_one_neg {g : ℝ} (hg : 0 < g) :
    elasticNetFirstTerm (-1) g < 0 := by
  rw [elasticNetFirstTerm_eq_rpow hg]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hg _)

/-- At `dp = 0 < 2`, `elasticNetFirstTerm 0` vanishes identically. -/
theorem elasticNetFirstTerm_zero (g : ℝ) : elasticNetFirstTerm 0 g = 0 := by
  simp [elasticNetFirstTerm_apply]

/-- At `dp = 0 < 2`, `elasticNetDiffusivity 0 K` has finite right-hand limit `K` at `0⁺` rather
than blowing up. -/
theorem tendsto_elasticNetDiffusivity_zero_nhdsGT_zero (K : ℝ) :
    Filter.Tendsto (elasticNetDiffusivity 0 K) (nhdsWithin 0 (Set.Ioi 0)) (nhds K) := by
  have hconst : elasticNetDiffusivity 0 K = fun _ ↦ K := by
    ext g; simp [elasticNetDiffusivity_apply]
  exact hconst ▸ tendsto_const_nhds

/-- Exact characterization of blow-up at zero gradient: `elasticNetDiffusivity dp K g → +∞` as
`g → 0⁺` if and only if `0 < dp ∧ dp < 2`. -/
theorem tendsto_elasticNetDiffusivity_nhdsGT_zero_atTop_iff {dp K : ℝ} :
    Filter.Tendsto (elasticNetDiffusivity dp K) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ↔
      0 < dp ∧ dp < 2 := by
  constructor
  · intro htop
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hub : ∀ᶠ g in nhdsWithin 0 (Set.Ioi 0), elasticNetDiffusivity dp K g ≤ K := by
        filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
        rw [elasticNetDiffusivity_eq_rpow dp K hg]
        linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : dp / 2 ≤ 0)
          (Real.rpow_nonneg hg.le (dp - 2))]
      obtain ⟨_, hg1, hg2⟩ := (hub.and (htop.eventually (eventually_ge_atTop (K + 1)))).exists
      linarith
    · by_contra hge
      push Not at hge
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
        mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun _ ⟨h1, h0⟩ ↦ ⟨h0, h1⟩⟩
      have hub : ∀ᶠ g in nhdsWithin 0 (Set.Ioi 0),
          elasticNetDiffusivity dp K g ≤ dp / 2 + K := by
        filter_upwards [hIoo] with g ⟨hg0, hg1⟩
        rw [elasticNetDiffusivity_eq_rpow dp K hg0]
        have hpow : g ^ (dp - 2) ≤ 1 := Real.rpow_le_one hg0.le hg1.le (by linarith)
        linarith [mul_le_of_le_one_right (by linarith : 0 ≤ dp / 2) hpow]
      obtain ⟨_, hg1, hg2⟩ :=
        (hub.and (htop.eventually (eventually_ge_atTop (dp / 2 + K + 1)))).exists
      linarith
  · rintro ⟨hdp₀, hdp₂⟩
    have hrpow := tendsto_rpow_neg_nhdsGT_zero (y := dp - 2) (by linarith)
    have hmul : Filter.Tendsto (fun g : ℝ ↦ (dp / 2) * g ^ (dp - 2) + K)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ K (hrpow.const_mul_atTop (by linarith))
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    exact (elasticNetDiffusivity_eq_rpow dp K hg).symm

/-- Regularized generalized elastic net diffusivity coefficient
`c₄(g) = (dp / 2) * (1 / (g² + ε)) ^ (1 - dp / 2) + K`. -/
noncomputable def elasticNetRegDiffusivity (dp K ε g : ℝ) : ℝ :=
  (dp / 2) * (1 / (g ^ 2 + ε)) ^ (1 - dp / 2) + K

/-- Function-level unfolding of `elasticNetRegDiffusivity`. -/
theorem elasticNetRegDiffusivity_def (dp K ε : ℝ) :
    elasticNetRegDiffusivity dp K ε =
      fun g ↦ (dp / 2) * (1 / (g ^ 2 + ε)) ^ (1 - dp / 2) + K := rfl

@[simp, grind =]
theorem elasticNetRegDiffusivity_apply (dp K ε g : ℝ) :
    elasticNetRegDiffusivity dp K ε g =
      (dp / 2) * (1 / (g ^ 2 + ε)) ^ (1 - dp / 2) + K := rfl

/-- Evenness of `elasticNetRegDiffusivity` in the gradient argument `g`. -/
theorem elasticNetRegDiffusivity_abs (dp K ε g : ℝ) :
    elasticNetRegDiffusivity dp K ε |g| = elasticNetRegDiffusivity dp K ε g := by
  rw [elasticNetRegDiffusivity_apply, elasticNetRegDiffusivity_apply, sq_abs]

/-- For `0 < ε`, `elasticNetRegDiffusivity dp K ε g = (dp / 2) * (g² + ε) ^ (dp / 2 - 1) + K`
for every `g : ℝ`. -/
theorem elasticNetRegDiffusivity_eq_rpow (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    elasticNetRegDiffusivity dp K ε g = (dp / 2) * (g ^ 2 + ε) ^ (dp / 2 - 1) + K := by
  have hpos : 0 ≤ g ^ 2 + ε := (add_pos_of_nonneg_of_pos (sq_nonneg g) hε).le
  rw [elasticNetRegDiffusivity_apply, one_div_rpow_one_sub_half dp hpos]

/-- For `0 < ε`, `elasticNetRegDiffusivity dp K ε` is `C^∞`-smooth on all of `ℝ`. -/
theorem contDiff_elasticNetRegDiffusivity (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (elasticNetRegDiffusivity dp K ε) := by
  rw [funext (elasticNetRegDiffusivity_eq_rpow dp K hε)]
  have hbase : ContDiff ℝ ⊤ (fun g : ℝ ↦ g ^ 2 + ε) := by fun_prop
  have hne : ∀ g : ℝ, g ^ 2 + ε ≠ 0 := fun g ↦ (add_pos_of_nonneg_of_pos (sq_nonneg g) hε).ne'
  exact (contDiff_const.mul (hbase.rpow_const_of_ne hne)).add contDiff_const

/-- For `0 < ε`, `elasticNetRegDiffusivity dp K ε` is continuous on `ℝ`. -/
theorem continuous_elasticNetRegDiffusivity (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (elasticNetRegDiffusivity dp K ε) :=
  (contDiff_elasticNetRegDiffusivity dp K hε).continuous

/-- For `0 < ε`, `0 ≤ dp`, and `0 ≤ K`, `elasticNetRegDiffusivity dp K ε` is nonnegative on `ℝ`. -/
theorem elasticNetRegDiffusivity_nonneg {dp K ε : ℝ} (hε : 0 < ε) (hdp : 0 ≤ dp) (hK : 0 ≤ K)
    (g : ℝ) : 0 ≤ elasticNetRegDiffusivity dp K ε g := by
  rw [elasticNetRegDiffusivity_eq_rpow dp K hε g]
  have hbase : 0 < g ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg g) hε
  exact add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hbase.le _)) hK

/-- For `0 < ε`, `0 < dp`, and `0 ≤ K`, `elasticNetRegDiffusivity dp K ε` is strictly positive on
`ℝ`. -/
theorem elasticNetRegDiffusivity_pos {dp K ε : ℝ} (hε : 0 < ε) (hdp : 0 < dp) (hK : 0 ≤ K)
    (g : ℝ) : 0 < elasticNetRegDiffusivity dp K ε g := by
  rw [elasticNetRegDiffusivity_eq_rpow dp K hε g]
  have hbase : 0 < g ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg g) hε
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.rpow_pos_of_pos hbase _)) hK

/-- For `0 < ε`, `elasticNetRegDiffusivity dp K ε` is strictly decreasing on `[0, ∞)` if and only
if `0 < dp ∧ dp < 2`. -/
theorem strictAntiOn_elasticNetRegDiffusivity_iff {dp K ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (elasticNetRegDiffusivity dp K ε) (Set.Ici 0) ↔ 0 < dp ∧ dp < 2 := by
  constructor
  · intro h
    have h01 : elasticNetRegDiffusivity dp K ε 1 < elasticNetRegDiffusivity dp K ε 0 :=
      h (le_refl 0) zero_le_one zero_lt_one
    rw [elasticNetRegDiffusivity_eq_rpow dp K hε 1,
      elasticNetRegDiffusivity_eq_rpow dp K hε 0] at h01
    have hsub : (dp / 2) * (((1 : ℝ) + ε) ^ (dp / 2 - 1) - ε ^ (dp / 2 - 1)) < 0 := by
      norm_num at h01; linarith
    exact dp_mem_Ioo_of_mul_rpow_sub_neg hε (by linarith)
      (fun hlt ↦ by linarith) (fun hge ↦ by linarith) hsub
  · rintro ⟨hdp₀, hdp₂⟩ g₁ hg₁ g₂ _ hlt
    rw [elasticNetRegDiffusivity_eq_rpow dp K hε g₁, elasticNetRegDiffusivity_eq_rpow dp K hε g₂]
    have hsq : g₁ ^ 2 < g₂ ^ 2 :=
      sq_lt_sq.mpr ((abs_of_nonneg hg₁).symm ▸ hlt.trans_le (le_abs_self _))
    have hbase : 0 < g₁ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg g₁) hε
    have hpow : (g₂ ^ 2 + ε) ^ (dp / 2 - 1) < (g₁ ^ 2 + ε) ^ (dp / 2 - 1) :=
      Real.rpow_lt_rpow_of_neg hbase (by linarith) (by linarith)
    linarith [mul_lt_mul_of_pos_left hpow (by linarith : 0 < dp / 2)]

/-- For `0 < ε`, `elasticNetRegDiffusivity dp K ε` is antitone on `[0, ∞)` if and only if
`0 ≤ dp ∧ dp ≤ 2`. -/
theorem antitoneOn_elasticNetRegDiffusivity_iff {dp K ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (elasticNetRegDiffusivity dp K ε) (Set.Ici 0) ↔ 0 ≤ dp ∧ dp ≤ 2 := by
  constructor
  · intro h
    have h01 : elasticNetRegDiffusivity dp K ε 1 ≤ elasticNetRegDiffusivity dp K ε 0 :=
      h (le_refl 0) zero_le_one zero_le_one
    rw [elasticNetRegDiffusivity_eq_rpow dp K hε 1,
      elasticNetRegDiffusivity_eq_rpow dp K hε 0] at h01
    have hsub : (dp / 2) * (((1 : ℝ) + ε) ^ (dp / 2 - 1) - ε ^ (dp / 2 - 1)) ≤ 0 := by
      norm_num at h01; linarith
    exact dp_mem_Icc_of_mul_rpow_sub_nonpos hε (by linarith)
      (fun hlt ↦ by linarith) (fun hgt ↦ by linarith) hsub
  · rintro ⟨hdp₀, hdp₂⟩
    rcases eq_or_lt_of_le hdp₀ with rfl | hdp₀'
    · intro _ _ _ _ _; simp [elasticNetRegDiffusivity_apply]
    · rcases eq_or_lt_of_le hdp₂ with rfl | hdp₂'
      · intro g₁ _ g₂ _ _
        rw [elasticNetRegDiffusivity_eq_rpow 2 K hε g₁,
          elasticNetRegDiffusivity_eq_rpow 2 K hε g₂]; simp
      · exact ((strictAntiOn_elasticNetRegDiffusivity_iff hε).mpr ⟨hdp₀', hdp₂'⟩).antitoneOn

/-- Finite right-hand limit `(dp / 2) * ε ^ (dp / 2 - 1) + K` of `elasticNetRegDiffusivity` at
`0⁺` when `0 < ε`. -/
theorem tendsto_elasticNetRegDiffusivity_nhdsGT_zero (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (elasticNetRegDiffusivity dp K ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((dp / 2) * ε ^ (dp / 2 - 1) + K)) := by
  have h0 : elasticNetRegDiffusivity dp K ε 0 = (dp / 2) * ε ^ (dp / 2 - 1) + K := by
    simpa using elasticNetRegDiffusivity_eq_rpow dp K hε 0
  exact h0 ▸ (continuous_elasticNetRegDiffusivity dp K hε).continuousWithinAt

/-- Asymptotic limit `lim_{g → +∞} elasticNetRegDiffusivity dp K ε g = K` for `dp < 2` and
`0 ≤ ε`. -/
theorem tendsto_elasticNetRegDiffusivity_atTop {dp : ℝ} (K : ℝ) {ε : ℝ}
    (hdp : dp < 2) (hε : 0 ≤ ε) :
    Filter.Tendsto (elasticNetRegDiffusivity dp K ε) Filter.atTop (nhds K) := by
  have hsq : Filter.Tendsto (fun g : ℝ ↦ g ^ 2 + ε) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ ε (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (dp / 2 - 1)) Filter.atTop (nhds 0) := by
    rw [show dp / 2 - 1 = -(1 - dp / 2) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  have hlim : Filter.Tendsto (fun g : ℝ ↦ (dp / 2) * (g ^ 2 + ε) ^ (dp / 2 - 1) + K)
      Filter.atTop (nhds K) := by
    simpa using ((hrpow.comp hsq).const_mul (dp / 2)).add_const K
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with g _
  rw [elasticNetRegDiffusivity_apply, one_div_rpow_one_sub_half dp (add_nonneg (sq_nonneg g) hε)]

/-- Exact characterization of when the `ε`-regularized elastic net diffusivity (`0 < ε`) satisfies
all four Perona–Malik diffusivity conditions: `0 < dp ∧ dp < 2 ∧ K = 0`. -/
theorem isPeronaMalikDiffusivity_elasticNetRegDiffusivity_iff {dp K ε : ℝ} (hε : 0 < ε) :
    IsPeronaMalikDiffusivity (elasticNetRegDiffusivity dp K ε) ↔
      0 < dp ∧ dp < 2 ∧ K = 0 := by
  constructor
  · rintro ⟨_, hanti, ⟨M, hMpos, hMlim⟩, hatTop⟩
    obtain ⟨hdp₀, hdp₂⟩ := (antitoneOn_elasticNetRegDiffusivity_iff hε).mp hanti
    have hdp_lt : dp < 2 := by
      rcases eq_or_lt_of_le hdp₂ with rfl | hlt
      · have hconst : elasticNetRegDiffusivity 2 K ε = fun _ ↦ 1 + K := by
          ext g; simp
        rw [hconst] at hMlim hatTop
        have h1K0 : 1 + K = 0 := tendsto_nhds_unique tendsto_const_nhds hatTop
        have hM1K : M = 1 + K := tendsto_nhds_unique hMlim tendsto_const_nhds
        linarith
      · exact hlt
    have hK0 : K = 0 :=
      tendsto_nhds_unique (tendsto_elasticNetRegDiffusivity_atTop K hdp_lt hε.le) hatTop
    have hdp_pos : 0 < dp := by
      rcases eq_or_lt_of_le hdp₀ with rfl | hpos
      · subst hK0
        have hconst : elasticNetRegDiffusivity 0 0 ε = fun _ ↦ 0 := by
          ext g; simp [elasticNetRegDiffusivity_apply]
        rw [hconst] at hMlim
        have hM0 : M = 0 := tendsto_nhds_unique hMlim tendsto_const_nhds
        linarith
      · exact hpos
    exact ⟨hdp_pos, hdp_lt, hK0⟩
  · rintro ⟨hdp₀, hdp₂, rfl⟩
    refine ⟨fun g _ ↦ elasticNetRegDiffusivity_nonneg hε hdp₀.le le_rfl g,
      ((strictAntiOn_elasticNetRegDiffusivity_iff hε).mpr ⟨hdp₀, hdp₂⟩).antitoneOn,
      ⟨(dp / 2) * ε ^ (dp / 2 - 1), mul_pos (by linarith) (Real.rpow_pos_of_pos hε _), ?_⟩,
      tendsto_elasticNetRegDiffusivity_atTop 0 hdp₂ hε.le⟩
    simpa using tendsto_elasticNetRegDiffusivity_nhdsGT_zero dp 0 hε

/-- Concrete counterexample for the regularized elastic net coefficient at `dp = -1 < 2`,
`K = 1 / 10`, and `ε = 10⁻⁴`: `elasticNetRegDiffusivity (-1) (1 / 10) (1 / 10000) 0 < 0`. -/
theorem elasticNetRegDiffusivity_neg_one_zero_neg :
    elasticNetRegDiffusivity (-1) (1 / 10) (1 / 10000) 0 < 0 := by
  rw [elasticNetRegDiffusivity_apply]
  have h10000 : (1 / ((0 : ℝ) ^ 2 + 1 / 10000)) = (100 : ℝ) ^ (2 : ℝ) := by norm_num
  have hexp : (1 : ℝ) - (-1 : ℝ) / 2 = 3 / 2 := by norm_num
  rw [h10000, hexp, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
  norm_num

/-- At `dp = -1 < 2`, `K = 1 / 10`, and `ε = 10⁻⁴`, `elasticNetRegDiffusivity` fails to be
antitone on `[0, ∞)`. -/
theorem not_antitoneOn_elasticNetRegDiffusivity_neg_one :
    ¬ AntitoneOn (elasticNetRegDiffusivity (-1) (1 / 10) (1 / 10000)) (Set.Ici 0) := by
  rw [antitoneOn_elasticNetRegDiffusivity_iff (by norm_num)]; norm_num

end Diffusivity

/-! ### Variational regularizer densities and concavity majorization -/

section Regularizers

/-- Total variation regularizer density `R(s) = 2 √s` as a function of `s = ‖∇u‖²`. -/
noncomputable def tvRegularizer (s : ℝ) : ℝ := 2 * Real.sqrt s

/-- Function-level unfolding of `tvRegularizer`. -/
theorem tvRegularizer_def : tvRegularizer = fun s ↦ 2 * Real.sqrt s := rfl

@[simp, grind =]
theorem tvRegularizer_apply (s : ℝ) : tvRegularizer s = 2 * Real.sqrt s := rfl

/-- Derivative `R'(s) = 1 / √s` of `tvRegularizer` for `0 < s`. -/
theorem hasDerivAt_tvRegularizer {s : ℝ} (hs : 0 < s) :
    HasDerivAt tvRegularizer (1 / Real.sqrt s) s := by
  rw [tvRegularizer_def]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  convert (Real.hasDerivAt_sqrt hs.ne').const_mul 2 using 1
  field_simp

/-- Evaluation of `deriv tvRegularizer s` for `0 < s`. -/
theorem deriv_tvRegularizer {s : ℝ} (hs : 0 < s) : deriv tvRegularizer s = 1 / Real.sqrt s :=
  (hasDerivAt_tvRegularizer hs).deriv

/-- Evaluating `R'(s)` at `s = g²` for `0 < g` recovers `tvDiffusivity g = 1 / g`. -/
theorem deriv_tvRegularizer_sq {g : ℝ} (hg : 0 < g) :
    deriv tvRegularizer (g ^ 2) = tvDiffusivity g := by
  rw [deriv_tvRegularizer (sq_pos_of_pos hg), Real.sqrt_sq hg.le, tvDiffusivity_apply]

/-- Evaluating `deriv tvRegularizer` at `s = ‖g‖²` for any nonzero gradient vector
`g : EuclideanSpace ℝ (Fin d)` recovers `tvDiffusivity ‖g‖`. -/
theorem deriv_tvRegularizer_norm_sq {d : ℕ} {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    deriv tvRegularizer (‖g‖ ^ 2) = tvDiffusivity ‖g‖ :=
  deriv_tvRegularizer_sq (norm_pos_iff.mpr hg)

/-- Generalized elastic net regularizer density `R(s) = s ^ (dp / 2) + K * s` in terms of
`s = ‖∇u‖²`. -/
noncomputable def elasticNetRegularizer (dp K s : ℝ) : ℝ := s ^ (dp / 2) + K * s

/-- Function-level unfolding of `elasticNetRegularizer`. -/
theorem elasticNetRegularizer_def (dp K : ℝ) :
    elasticNetRegularizer dp K = fun s ↦ s ^ (dp / 2) + K * s := rfl

@[simp, grind =]
theorem elasticNetRegularizer_apply (dp K s : ℝ) :
    elasticNetRegularizer dp K s = s ^ (dp / 2) + K * s := rfl

/-- Derivative `R'(s) = (dp / 2) * (1 / s) ^ (1 - dp / 2) + K` of `elasticNetRegularizer dp K` for
`0 < s`. -/
theorem hasDerivAt_elasticNetRegularizer (dp K : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (elasticNetRegularizer dp K) ((dp / 2) * (1 / s) ^ (1 - dp / 2) + K) s := by
  rw [elasticNetRegularizer_def, one_div_rpow_one_sub_half dp hs.le]
  have h1 := Real.hasDerivAt_rpow_const (x := s) (p := dp / 2) (Or.inl hs.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ K * x) K s := by simpa using (hasDerivAt_id s).const_mul K
  exact h1.add h2

/-- Evaluation of `deriv (elasticNetRegularizer dp K) s` for `0 < s`. -/
theorem deriv_elasticNetRegularizer (dp K : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (elasticNetRegularizer dp K) s = (dp / 2) * (1 / s) ^ (1 - dp / 2) + K :=
  (hasDerivAt_elasticNetRegularizer dp K hs).deriv

/-- Evaluating `R'(s)` at `s = g²` (`0 < g`) yields `elasticNetDiffusivity dp K g`. -/
theorem deriv_elasticNetRegularizer_sq (dp K : ℝ) {g : ℝ} (hg : 0 < g) :
    deriv (elasticNetRegularizer dp K) (g ^ 2) = elasticNetDiffusivity dp K g := by
  rw [deriv_elasticNetRegularizer dp K (sq_pos_of_pos hg), elasticNetDiffusivity_apply,
    elasticNetFirstTerm_apply]

/-- Euclidean gradient specialization: for `g ≠ 0`,
`deriv (elasticNetRegularizer dp K) (‖g‖²) = elasticNetDiffusivity dp K ‖g‖`. -/
theorem deriv_elasticNetRegularizer_norm_sq {d : ℕ} (dp K : ℝ)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    deriv (elasticNetRegularizer dp K) (‖g‖ ^ 2) = elasticNetDiffusivity dp K ‖g‖ :=
  deriv_elasticNetRegularizer_sq dp K (norm_pos_iff.mpr hg)

/-- Evaluating `R'` at the unsquared argument `g = 2` rather than `g² = 4` does not match
`elasticNetDiffusivity`: at `dp = 3 / 2` and `g = 2`,
`deriv (elasticNetRegularizer (3 / 2) K) 2 ≠ elasticNetDiffusivity (3 / 2) K 2`. -/
theorem deriv_elasticNetRegularizer_ne_elasticNetDiffusivity (K : ℝ) :
    deriv (elasticNetRegularizer (3 / 2) K) 2 ≠ elasticNetDiffusivity (3 / 2) K 2 := by
  rw [deriv_elasticNetRegularizer (3 / 2) K zero_lt_two, elasticNetDiffusivity_apply,
    elasticNetFirstTerm_apply]
  intro heq
  have hpow : ((1 : ℝ) / 4) ^ ((1 : ℝ) - (3 / 2) / 2) <
      ((1 : ℝ) / 2) ^ ((1 : ℝ) - (3 / 2) / 2) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 by norm_num] at heq
  linarith

/-- Regularized generalized elastic net regularizer density `R_ε(s) = (s + ε) ^ (dp / 2) + K * s`
for `s = ‖∇u‖²`. -/
noncomputable def elasticNetRegRegularizer (dp K ε s : ℝ) : ℝ := (s + ε) ^ (dp / 2) + K * s

/-- Function-level unfolding of `elasticNetRegRegularizer`. -/
theorem elasticNetRegRegularizer_def (dp K ε : ℝ) :
    elasticNetRegRegularizer dp K ε = fun s ↦ (s + ε) ^ (dp / 2) + K * s := rfl

@[simp, grind =]
theorem elasticNetRegRegularizer_apply (dp K ε s : ℝ) :
    elasticNetRegRegularizer dp K ε s = (s + ε) ^ (dp / 2) + K * s := rfl

/-- Derivative `R_ε'(s) = (dp / 2) * (1 / (s + ε)) ^ (1 - dp / 2) + K` on the domain `-ε < s`. -/
theorem hasDerivAt_elasticNetRegRegularizer_of_neg_lt (dp K : ℝ) {ε s : ℝ} (hs : -ε < s) :
    HasDerivAt (elasticNetRegRegularizer dp K ε)
      ((dp / 2) * (1 / (s + ε)) ^ (1 - dp / 2) + K) s := by
  have hsε : 0 < s + ε := by linarith
  rw [elasticNetRegRegularizer_def, one_div_rpow_one_sub_half dp hsε.le]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + ε) ^ (dp / 2))
      ((dp / 2) * (s + ε) ^ (dp / 2 - 1)) s := by
    simpa [one_mul] using ((hasDerivAt_id s).add_const ε).rpow_const (Or.inl hsε.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ K * x) K s := by simpa using (hasDerivAt_id s).const_mul K
  exact h1.add h2

/-- Derivative of `elasticNetRegRegularizer dp K ε` at any nonnegative `s ≥ 0` when `0 < ε`. -/
theorem hasDerivAt_elasticNetRegRegularizer (dp K : ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    HasDerivAt (elasticNetRegRegularizer dp K ε)
      ((dp / 2) * (1 / (s + ε)) ^ (1 - dp / 2) + K) s :=
  hasDerivAt_elasticNetRegRegularizer_of_neg_lt dp K (by linarith)

/-- Evaluation of `deriv (elasticNetRegRegularizer dp K ε) s` for `0 < ε` and `0 ≤ s`. -/
theorem deriv_elasticNetRegRegularizer (dp K : ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    deriv (elasticNetRegRegularizer dp K ε) s =
      (dp / 2) * (1 / (s + ε)) ^ (1 - dp / 2) + K :=
  (hasDerivAt_elasticNetRegRegularizer dp K hε hs).deriv

/-- For `0 < ε` and **every** `g : ℝ` (including `g = 0`), evaluating `R_ε'` at `g²` gives
`elasticNetRegDiffusivity dp K ε |g|`. -/
theorem deriv_elasticNetRegRegularizer_sq_eq_abs (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    deriv (elasticNetRegRegularizer dp K ε) (g ^ 2) = elasticNetRegDiffusivity dp K ε |g| := by
  rw [deriv_elasticNetRegRegularizer dp K hε (sq_nonneg g), elasticNetRegDiffusivity_abs,
    elasticNetRegDiffusivity_apply]

/-- For `0 < ε` and every `g : ℝ`, `deriv (elasticNetRegRegularizer dp K ε) (g²) =
elasticNetRegDiffusivity dp K ε g`. -/
theorem deriv_elasticNetRegRegularizer_sq (dp K : ℝ) {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    deriv (elasticNetRegRegularizer dp K ε) (g ^ 2) = elasticNetRegDiffusivity dp K ε g := by
  rw [deriv_elasticNetRegRegularizer_sq_eq_abs dp K hε g, elasticNetRegDiffusivity_abs]

/-- Euclidean gradient specialization: for `0 < ε` and every vector `g : EuclideanSpace ℝ (Fin d)`
(without any nonzero guard), `deriv (elasticNetRegRegularizer dp K ε) (‖g‖²) =
elasticNetRegDiffusivity dp K ε ‖g‖`. -/
theorem deriv_elasticNetRegRegularizer_norm_sq {d : ℕ} (dp K : ℝ) {ε : ℝ} (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin d)) :
    deriv (elasticNetRegRegularizer dp K ε) (‖g‖ ^ 2) = elasticNetRegDiffusivity dp K ε ‖g‖ :=
  deriv_elasticNetRegRegularizer_sq dp K hε ‖g‖

/-- Strict concavity of `s ↦ (s + ε) ^ (dp / 2)` on `[0, ∞)` for `0 ≤ ε` and `0 < dp < 2`. -/
theorem strictConcaveOn_rpow_add_const {dp ε : ℝ} (hε : 0 ≤ ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun s : ℝ ↦ (s + ε) ^ (dp / 2)) := by
  have hbase : StrictConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (dp / 2)) :=
    Real.strictConcaveOn_rpow (by linarith) (by linarith)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y + ε = a • (x + ε) + b • (y + ε) := by
    simp only [smul_eq_mul]
    calc
      a * x + b * y + ε = a * x + b * y + (a + b) * ε := by rw [hab, one_mul]
      _ = a * (x + ε) + b * (y + ε) := by ring
  dsimp only
  rw [hcomb]
  exact hbase.2 (add_nonneg hx hε) (add_nonneg hy hε)
    (fun h ↦ hxy (add_right_cancel h)) ha hb hab

/-- Strict concavity of `elasticNetRegRegularizer dp K ε` on `[0, ∞)` for `0 ≤ ε` and
`0 < dp < 2`. -/
theorem strictConcaveOn_elasticNetRegRegularizer (K : ℝ) {dp ε : ℝ} (hε : 0 ≤ ε)
    (hdp₀ : 0 < dp) (hdp₂ : dp < 2) :
    StrictConcaveOn ℝ (Set.Ici 0) (elasticNetRegRegularizer dp K ε) := by
  have hpow := strictConcaveOn_rpow_add_const hε hdp₀ hdp₂
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hstrict := hpow.2 hx hy hxy ha hb hab
  simp only [elasticNetRegRegularizer_apply, smul_eq_mul] at hstrict ⊢
  linarith

/-- Strict tangent-line majorization of `elasticNetRegRegularizer dp K ε` at distinct nonnegative
points `s ≠ s₀` when `0 < ε` and `0 < dp < 2`. -/
theorem elasticNetRegRegularizer_lt_tangent (K : ℝ) {dp ε s s₀ : ℝ}
    (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2)
    (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) (hne : s ≠ s₀) :
    elasticNetRegRegularizer dp K ε s <
      elasticNetRegRegularizer dp K ε s₀ +
        deriv (elasticNetRegRegularizer dp K ε) s₀ * (s - s₀) := by
  have hconc := strictConcaveOn_elasticNetRegRegularizer K hε.le hdp₀ hdp₂
  have hdiff : DifferentiableAt ℝ (elasticNetRegRegularizer dp K ε) s₀ :=
    (hasDerivAt_elasticNetRegRegularizer dp K hε hs₀).differentiableAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope := hconc.deriv_lt_slope hs hs₀ hlt hdiff
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hslope
    linarith
  · have hslope := hconc.slope_lt_deriv hs₀ hs hgt hdiff
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hslope
    linarith

/-- Concave tangent-line majorization inequality for `elasticNetRegRegularizer`: for `0 < ε`,
`0 < dp < 2`, and `0 ≤ s, s₀`, `R_ε(s) ≤ R_ε(s₀) + R_ε'(s₀) (s - s₀)`. -/
theorem elasticNetRegRegularizer_le_tangent (K : ℝ) {dp ε s s₀ : ℝ}
    (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) :
    elasticNetRegRegularizer dp K ε s ≤
      elasticNetRegRegularizer dp K ε s₀ +
        deriv (elasticNetRegRegularizer dp K ε) s₀ * (s - s₀) := by
  rcases eq_or_ne s s₀ with rfl | hne
  · simp
  · exact (elasticNetRegRegularizer_lt_tangent K hε hdp₀ hdp₂ hs hs₀ hne).le

/-- Equality holds in the concave tangent-line majorization `elasticNetRegRegularizer_le_tangent`
if and only if `s = s₀`. -/
theorem elasticNetRegRegularizer_eq_tangent_iff (K : ℝ) {dp ε s s₀ : ℝ}
    (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) :
    elasticNetRegRegularizer dp K ε s =
      elasticNetRegRegularizer dp K ε s₀ +
        deriv (elasticNetRegRegularizer dp K ε) s₀ * (s - s₀) ↔ s = s₀ := by
  constructor
  · intro heq
    by_contra hne
    exact (elasticNetRegRegularizer_lt_tangent K hε hdp₀ hdp₂ hs hs₀ hne).ne heq
  · rintro rfl; ring

/-- Quadratic majorization of the regularized elastic net regularizer on Euclidean gradient vectors
`v, v₀ : EuclideanSpace ℝ (Fin d)` via lagged diffusivity `elasticNetRegDiffusivity dp K ε ‖v₀‖`. -/
theorem elasticNetRegRegularizer_norm_sq_le_quad {d : ℕ} (K : ℝ) {dp ε : ℝ}
    (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (v v₀ : EuclideanSpace ℝ (Fin d)) :
    elasticNetRegRegularizer dp K ε (‖v‖ ^ 2) ≤
      elasticNetRegRegularizer dp K ε (‖v₀‖ ^ 2) +
        elasticNetRegDiffusivity dp K ε ‖v₀‖ * (‖v‖ ^ 2 - ‖v₀‖ ^ 2) := by
  rw [← deriv_elasticNetRegRegularizer_norm_sq dp K hε v₀]
  exact elasticNetRegRegularizer_le_tangent K hε hdp₀ hdp₂ (sq_nonneg _) (sq_nonneg _)

end Regularizers

end Papers.arxiv_2509_02342
