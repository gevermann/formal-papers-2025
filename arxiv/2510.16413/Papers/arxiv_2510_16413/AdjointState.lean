/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Ken K. T. Hung, Shingyu Leung,
   "A multilayer level-set method for eikonal-based traveltime tomography", arXiv:2510.16413 (v1),
   https://arxiv.org/abs/2510.16413, DOI: https://doi.org/10.1016/j.jcp.2026.114941. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16413.PiecewiseStructure
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Geometry.Euclidean.SignedDistance.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Eikonal Forward Problem, Adjoint State Fréchet Derivatives, and Illumination Error Measure

This module formalizes Sections 3.1, 3.2, and 3.4 of Li, Hung, and Leung (`arXiv:2510.16413`)
under standard Lean axioms:

* **Section 3.1 (`\eqref{eqn3.1}`–`\eqref{eqn3.2}`)**:
  single-source and multi-source eikonal systems `|∇T_j(x)| = S(x)` in `Ω` with point-source
  boundary condition `T_j(x_{s,j}) = 0`, linked to `EuclideanGeometry.IsEikonalOn`.
* **Section 3.2 (`\eqref{eqn3.6}`, Proposition 1 `\eqref{eqn3.8}`–`\eqref{eqn3.9}`,
  `\eqref{eqn3.10}`–`\eqref{eqn3.12}`)**:
  the `L²` boundary traveltime misfit `E = (1/2) ∑_{j=1}^J ∫_Γ |T_j - T_j^*|² ds`, its exact
  first variation `hasDerivAt_traveltimeMisfit`, the linearized eikonal relation
  `⟪∇T_j, ∇δT_j⟫ = S δS` derived from differentiating `‖∇(T + ε δT)‖² = (S + ε δS)²` at `ε = 0`,
  the adjoint state system `-∇·(λ_j ∇T_j) = 0` in `Ω`, `λ_j ∂T_j/∂n = T_j - T_j^*` on `Γ`,
  `λ_j = 0` on `∂Ω \ Γ`, **Proposition 1** (`proposition1_adjoint_gradient`) proved rigorously on
  smooth bounded domains (`TauCeti.PDE.gaussGreen_smoothDomain`), smoothed Fréchet variations
  `\eqref{eqn3.10}`–`\eqref{eqn3.12}` via parametric integration, a non-degenerate 2D unit-disk
  instantiation, and an explicit point-source singularity counterexample plus smooth
  punctured-annulus verification documenting the unstated source excision required in Proposition 1.
* **Section 3.4 (`\eqref{eqn3.17}`–`\eqref{eqn3.24}`)**:
  ray characteristic ODE `dx/dξ = ∇T(x)/S(x)`, backward ray-advection PDE `-∇F · ∇T = 0` with
  boundary data `F|_Γ = 1`, `F|_{∂Ω \ Γ} = 0`, constancy `dF(x(ξ))/dξ = 0` along rays, total
  normalized illumination `F(x) = (1/J) ∑_{j=1}^J F_j(x) ∈ [0, 1]`, illumination-weighted
  reconstruction error `e_F(x) = F(x) |S(x) - S_true(x)|`, and concrete 2D ray-advection and
  shadow-zone witnesses.

## Source correspondence

* `lihunleu25.tex`:
  * `\eqref{eqn3.1}`–`\eqref{eqn3.2}` (lines 349–370): `SingleSourceEikonal`,
    `MultiSourceEikonal`, `singleSourceEikonal_unit_iff`.
  * `\eqref{eqn3.6}`–`\eqref{eqn3.12}` (lines 383–415): `traveltimeMisfit`,
    `hasDerivAt_traveltimeMisfit`, `AdjointStatePDE`, `adjointMisfitGradient`,
    `linearized_eikonal_of_variation`, `linearized_eikonal_of_eventually_eq`,
    `proposition1_adjoint_gradient`, `hasDerivAt_traveltimeMisfit_eq_adjoint`,
    `smoothedMisfitGradPhi`, `smoothedMisfitGradParamInner`, `smoothedMisfitGradParamOuter`,
    `hasDerivAt_smoothedMisfit_phi`, `hasDerivAt_smoothedMisfit_param_inner`,
    `hasDerivAt_smoothedMisfit_param_outer`, `example_unitDisk_adjointStatePDE_and_proposition1`,
    `pointSource_eikonal_not_differentiableAt_source`,
    `not_exists_unpunctured_adjointStatePDE_unitDisk`,
    `isSmoothBoundedDomain_puncturedBall_annulus`,
    `example_puncturedAnnulus_pointSource_proposition1`.
  * `\eqref{eqn3.17}`–`\eqref{eqn3.24}` (lines 570–625): `RayCharacteristics`,
    `IlluminationAdvectionPDE`, `ray_constancy_of_illumination`, `totalIllumination`,
    `totalIllumination_mem_Icc`, `illuminationError`, `illuminationError_nonneg`,
    `illuminationError_le_abs`, `illuminationError_eq_zero_of_shadow`,
    `example_ray_constancy_unitDisk`, `example_ray_shadow_slitDisk`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_16413

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace ContDiff Topology

/-! ### Section 3.1: Eikonal forward problem with point sources
(`\eqref{eqn3.1}`–`\eqref{eqn3.2}`) -/

/-- Single-source eikonal equation `‖∇T(x)‖ = S(x)` on `Ω \ {xs}` with point-source condition
`T(xs) = 0`. -/
def SingleSourceEikonal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xs : EuclideanSpace ℝ (Fin d)) (S T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  xs ∈ closure Ω ∧ T xs = 0 ∧ DifferentiableOn ℝ T (Ω \ {xs}) ∧
    ∀ x ∈ Ω \ {xs}, ‖gradient T x‖ = S x

/-- Unfolding identity for `SingleSourceEikonal`. -/
theorem singleSourceEikonal_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xs : EuclideanSpace ℝ (Fin d)) (S T : EuclideanSpace ℝ (Fin d) → ℝ) :
    SingleSourceEikonal Ω xs S T =
      (xs ∈ closure Ω ∧ T xs = 0 ∧ DifferentiableOn ℝ T (Ω \ {xs}) ∧
        ∀ x ∈ Ω \ {xs}, ‖gradient T x‖ = S x) := by rfl

/-- Equivalence characterization of `SingleSourceEikonal`. -/
@[simp]
theorem singleSourceEikonal_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {xs : EuclideanSpace ℝ (Fin d)} {S T : EuclideanSpace ℝ (Fin d) → ℝ} :
    SingleSourceEikonal Ω xs S T ↔
      xs ∈ closure Ω ∧ T xs = 0 ∧ DifferentiableOn ℝ T (Ω \ {xs}) ∧
        ∀ x ∈ Ω \ {xs}, ‖gradient T x‖ = S x := Iff.rfl

/-- Restriction monotonicity for `SingleSourceEikonal` onto a subdomain `W ⊆ Ω` with
`xs ∈ closure W`. -/
theorem SingleSourceEikonal.mono {d : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {xs : EuclideanSpace ℝ (Fin d)} {S T : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : SingleSourceEikonal Ω xs S T) (hWΩ : W ⊆ Ω) (hxs : xs ∈ closure W) :
    SingleSourceEikonal W xs S T :=
  ⟨hxs, h.2.1, h.2.2.1.mono (Set.sdiff_subset_sdiff_left hWΩ),
    fun x hx ↦ h.2.2.2 x (Set.sdiff_subset_sdiff_left hWΩ hx)⟩

/-- Multi-source eikonal system requiring `SingleSourceEikonal` for every source index `j`. -/
def MultiSourceEikonal {d J : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xs : Fin J → EuclideanSpace ℝ (Fin d)) (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ j : Fin J, SingleSourceEikonal Ω (xs j) S (T j)

/-- Unfolding identity for `MultiSourceEikonal`. -/
theorem multiSourceEikonal_def {d J : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xs : Fin J → EuclideanSpace ℝ (Fin d)) (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) :
    MultiSourceEikonal Ω xs S T =
      (∀ j : Fin J, SingleSourceEikonal Ω (xs j) S (T j)) := by rfl

/-- Equivalence characterization of `MultiSourceEikonal`. -/
@[simp]
theorem multiSourceEikonal_iff {d J : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {xs : Fin J → EuclideanSpace ℝ (Fin d)} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Fin J → EuclideanSpace ℝ (Fin d) → ℝ} :
    MultiSourceEikonal Ω xs S T ↔ ∀ j : Fin J, SingleSourceEikonal Ω (xs j) S (T j) := Iff.rfl

/-- Restriction monotonicity for `MultiSourceEikonal` onto a subdomain `W ⊆ Ω` containing every
source in its closure. -/
theorem MultiSourceEikonal.mono {d J : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {xs : Fin J → EuclideanSpace ℝ (Fin d)} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Fin J → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : MultiSourceEikonal Ω xs S T) (hWΩ : W ⊆ Ω) (hxs : ∀ j : Fin J, xs j ∈ closure W) :
    MultiSourceEikonal W xs S T :=
  fun j ↦ (h j).mono hWΩ (hxs j)

/-- For unit slowness, `SingleSourceEikonal` on `Ω \ {xs}` is equivalent to
`EuclideanGeometry.IsEikonalOn T (Ω \ {xs})`. -/
theorem singleSourceEikonal_unit_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (xs : EuclideanSpace ℝ (Fin d)) (T : EuclideanSpace ℝ (Fin d) → ℝ) :
    SingleSourceEikonal Ω xs (fun _ ↦ 1) T ↔
      xs ∈ closure Ω ∧ T xs = 0 ∧ EuclideanGeometry.IsEikonalOn T (Ω \ {xs}) := by
  rw [singleSourceEikonal_def, EuclideanGeometry.isEikonalOn_iff]

/-- On any subset `W ⊆ Ω \ {xs}`, a unit-slowness solution of `SingleSourceEikonal` satisfies
`EuclideanGeometry.IsEikonalOn T W`. -/
theorem SingleSourceEikonal.isEikonalOn_unit_of_subset {d : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} {xs : EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : SingleSourceEikonal Ω xs (fun _ ↦ 1) T) (hW : W ⊆ Ω \ {xs}) :
    EuclideanGeometry.IsEikonalOn T W :=
  ((singleSourceEikonal_unit_iff Ω xs T).mp h).2.2.mono hW

/-! ### Section 3.2: Traveltime misfit and Adjoint State Method (Proposition 1) -/

/-- Boundary `L²` traveltime misfit functional `(1/2) ∑_{j=1}^J ∫_Γ |T_j - T_obs,j|² ∂σ`. -/
def traveltimeMisfit {d J : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (T T_obs : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin J, ∫ x in Γ, (T j x - T_obs j x) ^ 2 ∂σ

/-- Unfolding identity for `traveltimeMisfit`. -/
theorem traveltimeMisfit_def {d J : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (T T_obs : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) :
    traveltimeMisfit Γ σ T T_obs =
      (1 / 2 : ℝ) * ∑ j : Fin J, ∫ x in Γ, (T j x - T_obs j x) ^ 2 ∂σ := by rfl

/-- First variation of the boundary `L²` traveltime misfit at `T` along perturbation `δT`:
`(d/dε)|_{ε=0} E(T + ε δT) = ∑_{j=1}^J ∫_Γ (T_j - T_obs,j) δT_j ∂σ`. -/
theorem hasDerivAt_traveltimeMisfit {d J : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (T T_obs δT : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (hInt0 : ∀ j : Fin J, IntegrableOn (fun x ↦ (T j x - T_obs j x) ^ 2) Γ σ)
    (hInt1 : ∀ j : Fin J, IntegrableOn (fun x ↦ (T j x - T_obs j x) * δT j x) Γ σ)
    (hInt2 : ∀ j : Fin J, IntegrableOn (fun x ↦ δT j x ^ 2) Γ σ) :
    HasDerivAt (fun ε : ℝ ↦ traveltimeMisfit Γ σ (fun j x ↦ T j x + ε * δT j x) T_obs)
      (∑ j : Fin J, ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂σ) 0 := by
  let c0 : ℝ := traveltimeMisfit Γ σ T T_obs
  let c1 : ℝ := ∑ j : Fin J, ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂σ
  let c2 : ℝ := (1 / 2 : ℝ) * ∑ j : Fin J, ∫ x in Γ, δT j x ^ 2 ∂σ
  have hexpand : ∀ ε : ℝ,
      traveltimeMisfit Γ σ (fun j x ↦ T j x + ε * δT j x) T_obs =
        c0 + ε * c1 + ε ^ 2 * c2 := by
    intro ε
    have hj : ∀ j : Fin J,
        ∫ x in Γ, (T j x + ε * δT j x - T_obs j x) ^ 2 ∂σ =
          ∫ x in Γ, (T j x - T_obs j x) ^ 2 ∂σ +
            (2 * ε) * ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂σ +
            ε ^ 2 * ∫ x in Γ, δT j x ^ 2 ∂σ := by
      intro j
      have hfun : (fun x ↦ (T j x + ε * δT j x - T_obs j x) ^ 2) =
          fun x ↦ ((T j x - T_obs j x) ^ 2 +
            (2 * ε) * ((T j x - T_obs j x) * δT j x)) +
            ε ^ 2 * δT j x ^ 2 := by
        ext x
        ring
      rw [hfun]
      have hA : IntegrableOn (fun x ↦ (2 * ε) * ((T j x - T_obs j x) * δT j x)) Γ σ :=
        (hInt1 j).const_mul (2 * ε)
      have h01 : IntegrableOn
          (fun x ↦ (T j x - T_obs j x) ^ 2 + (2 * ε) * ((T j x - T_obs j x) * δT j x)) Γ σ :=
        (hInt0 j).add hA
      have hB : IntegrableOn (fun x ↦ ε ^ 2 * δT j x ^ 2) Γ σ :=
        (hInt2 j).const_mul (ε ^ 2)
      rw [integral_add h01 hB, integral_add (hInt0 j) hA,
        integral_const_mul, integral_const_mul]
    simp_rw [traveltimeMisfit_def, hj, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [c0, c1, c2]
    rw [traveltimeMisfit_def]
    ring
  have hfun_eq : (fun ε : ℝ ↦ traveltimeMisfit Γ σ (fun j x ↦ T j x + ε * δT j x) T_obs) =
      fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 := funext hexpand
  rw [hfun_eq]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1) c1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c2)
  exact (hd1.fun_add hd2).congr_deriv (add_zero c1)

/-- Adjoint-state slowness sensitivity `(∑_{j=1}^J λ_j(x)) * S(x)`. -/
def adjointMisfitGradient {d J : ℕ} (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin J, lam j x) * S x

/-- Unfolding identity for `adjointMisfitGradient`. -/
theorem adjointMisfitGradient_def {d J : ℕ} (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointMisfitGradient lam S x = (∑ j : Fin J, lam j x) * S x := by rfl

/-- Adjoint state PDE system on a smooth bounded domain `Ω` with global defining function `ρ`
(`ρ > 0` in `Ω`, `ρ = 0` and `‖∇ρ‖ = 1` on `frontier Ω`, so the outward unit normal is `n = -∇ρ`
and `∂T/∂n = -⟪∇T, ∇ρ⟫`). -/
structure AdjointStatePDE {d : ℕ} (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ρ T T_obs lam : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Receiver locus `Γ` lies in `frontier Ω`. -/
  gamma_subset : Γ ⊆ frontier Ω
  /-- Traveltime `T` is twice continuously differentiable. -/
  T_smooth : ContDiff ℝ 2 T
  /-- Adjoint state `lam` is continuously differentiable. -/
  lam_smooth : ContDiff ℝ 1 lam
  /-- Interior adjoint conservation equation `-div(λ ∇T) = 0` holds on `Ω`. -/
  pde_interior : ∀ x ∈ Ω, -TauCeti.PDE.divVec (fun y ↦ lam y • gradient T y) x = 0
  /-- Receiver Robin/Neumann condition `λ (-⟪∇T, ∇ρ⟫) = T - T_obs` holds on `Γ`. -/
  bc_receiver : ∀ x ∈ Γ, lam x * (-⟪gradient T x, gradient ρ x⟫_ℝ) = T x - T_obs x
  /-- Homogeneous Dirichlet condition `λ = 0` holds on the complementary boundary
  `frontier Ω \ Γ`. -/
  bc_complement : ∀ x ∈ frontier Ω \ Γ, lam x = 0

/-- Linearized gradient identity for additive scalar variations `T + ε • δT` at a point `x`. -/
private lemma gradient_add_mul {d : ℕ} {T δT : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hT : DifferentiableAt ℝ T x)
    (hδT : DifferentiableAt ℝ δT x) (ε : ℝ) :
    gradient (fun y ↦ T y + ε * δT y) x = gradient T x + ε • gradient δT x := by
  have h1 : HasFDerivAt T
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient T x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hT.hasGradientAt
  have h2 : HasFDerivAt (fun y ↦ ε * δT y)
      (ε • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient δT x)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp hδT.hasGradientAt).const_mul ε
  have hsum : HasFDerivAt (fun y ↦ T y + ε * δT y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient T x + ε • gradient δT x))
      x := by
    simpa only [map_add, map_smul] using h1.fun_add h2
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

/-- Derivative at `ε = 0` of the squared gradient norm along a variation `T + ε δT`:
`(d/dε)|_{ε=0} ‖∇(T + ε δT)(x)‖² = 2 ⟪∇T(x), ∇δT(x)⟫`. -/
theorem hasDerivAt_norm_sq_gradient_variation {d : ℕ}
    {T δT : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hT : DifferentiableAt ℝ T x) (hδT : DifferentiableAt ℝ δT x) :
    HasDerivAt (fun ε : ℝ ↦ ‖gradient (fun y ↦ T y + ε * δT y) x‖ ^ 2)
      (2 * ⟪gradient T x, gradient δT x⟫_ℝ) 0 := by
  have heq : (fun ε : ℝ ↦ ‖gradient (fun y ↦ T y + ε * δT y) x‖ ^ 2) =
      fun ε : ℝ ↦ ‖gradient T x‖ ^ 2 +
        ε * (2 * ⟪gradient T x, gradient δT x⟫_ℝ) + ε ^ 2 * ‖gradient δT x‖ ^ 2 := by
    ext ε
    rw [gradient_add_mul hT hδT ε, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [heq]
  have hd1 : HasDerivAt
      (fun ε : ℝ ↦ ‖gradient T x‖ ^ 2 + ε * (2 * ⟪gradient T x, gradient δT x⟫_ℝ))
      (2 * ⟪gradient T x, gradient δT x⟫_ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (2 * ⟪gradient T x, gradient δT x⟫_ℝ)).const_add (‖gradient T x‖ ^ 2)
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ‖gradient δT x‖ ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖gradient δT x‖ ^ 2))
  exact (hd1.fun_add hd2).congr_deriv (add_zero _)

/-- Linearized eikonal relation `⟪∇T(x), ∇δT(x)⟫ = S(x) δS(x)` obtained by matching the
first variation of `‖∇(T + ε δT)(x)‖²` at `ε = 0` with `2 S(x) δS(x)`. -/
theorem linearized_eikonal_of_variation {d : ℕ}
    {T δT S δS : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hT : DifferentiableAt ℝ T x) (hδT : DifferentiableAt ℝ δT x)
    (hvar : HasDerivAt (fun ε : ℝ ↦ ‖gradient (fun y ↦ T y + ε * δT y) x‖ ^ 2)
      (2 * S x * δS x) 0) :
    ⟪gradient T x, gradient δT x⟫_ℝ = S x * δS x := by
  have heq := (hasDerivAt_norm_sq_gradient_variation hT hδT).unique hvar
  linarith

/-- Linearized eikonal relation `⟪∇T(x), ∇δT(x)⟫ = S(x) δS(x)` derived directly from the
first-order perturbed eikonal equation `‖∇(T + ε δT)(x)‖ = S(x) + ε δS(x)` for `ε` near `0`. -/
theorem linearized_eikonal_of_eventually_eq {d : ℕ}
    {T δT S δS : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hT : DifferentiableAt ℝ T x) (hδT : DifferentiableAt ℝ δT x)
    (heik : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖gradient (fun y ↦ T y + ε * δT y) x‖ = S x + ε * δS x) :
    ⟪gradient T x, gradient δT x⟫_ℝ = S x * δS x := by
  have hsq_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖gradient (fun y ↦ T y + ε * δT y) x‖ ^ 2 = (S x + ε * δS x) ^ 2 :=
    heik.mono fun _ h ↦ congrArg (· ^ 2) h
  have hrhs : HasDerivAt (fun ε : ℝ ↦ (S x + ε * δS x) ^ 2) (2 * S x * δS x) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ S x + ε * δS x) (δS x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δS x)).const_add (S x)
    refine (hlin.pow 2).congr_deriv ?_
    ring
  exact linearized_eikonal_of_variation hT hδT (hrhs.congr_of_eventuallyEq hsq_ev)

/-- Adjoint-state boundary-to-volume gradient identity on a smooth bounded domain `Ω ⊆ ℝᵈ`
(`d ≥ 2`): under the adjoint state system and linearized eikonal relation `⟪∇T_j, ∇δT_j⟫ = S δS`,
the boundary pairing `∑_{j=1}^J ∫_Γ (T_j - T_obs,j) δT_j ∂σ` equals the domain integral
`∫_Ω (∑_{j=1}^J λ_j S) δS`. -/
theorem proposition1_adjoint_gradient {d J : ℕ} (hd : 2 ≤ d)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ_meas : MeasurableSet Γ)
    {S δS : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_cont : Continuous S) (hδS_cont : Continuous δS)
    {T T_obs δT : Fin J → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadj : ∀ j : Fin J, AdjointStatePDE Ω Γ ρ (T j) (T_obs j) (lam j))
    (hδT_cd : ∀ j : Fin J, ContDiff ℝ 1 (δT j))
    (hlin_eik : ∀ j : Fin J, ∀ x ∈ Ω,
      ⟪gradient (T j) x, gradient (δT j) x⟫_ℝ = S x * δS x) :
    ∑ j : Fin J, ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂(TauCeti.PDE.surfaceMeasure Ω) =
      ∫ x in Ω, adjointMisfitGradient lam S x * δS x := by
  have hsingle : ∀ j : Fin J,
      ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂(TauCeti.PDE.surfaceMeasure Ω) =
        ∫ x in Ω, (lam j x * S x) * δS x := by
    intro j
    have hadj_j := hadj j
    have hgradT_cd : ContDiff ℝ 1 (gradient (T j)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hadj_j.T_smooth.fderiv_right (m := 1) (by norm_num))
    have hV_cd : ContDiff ℝ 1 (fun x ↦ lam j x • gradient (T j) x) :=
      hadj_j.lam_smooth.smul hgradT_cd
    have hF_cd : ContDiff ℝ 1 (fun x ↦ δT j x • (lam j x • gradient (T j) x)) :=
      (hδT_cd j).smul hV_cd
    have hgg := TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
    have hdiv_ae : (fun x ↦ TauCeti.PDE.divVec
        (fun y ↦ δT j y • (lam j y • gradient (T j) y)) x) =ᵐ[volume.restrict Ω]
        fun x ↦ (lam j x * S x) * δS x := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      rw [TauCeti.PDE.divVec_smul_fun ((hδT_cd j).differentiable one_ne_zero x)
        (hV_cd.differentiable one_ne_zero x)]
      have hpde0 : TauCeti.PDE.divVec (fun y ↦ lam j y • gradient (T j) y) x = 0 := by
        linarith [hadj_j.pde_interior x hx]
      rw [hpde0, mul_zero, add_zero, real_inner_comm, real_inner_smul_left, hlin_eik j x hx]
      ring
    rw [integral_congr_ae hdiv_ae] at hgg
    have hsurf_eq :
        -(∫ x, ⟪δT j x • (lam j x • gradient (T j) x), gradient ρ x⟫_ℝ
            ∂(TauCeti.PDE.surfaceMeasure Ω)) =
          ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      have hpt : ∀ x ∈ frontier Ω,
          -⟪δT j x • (lam j x • gradient (T j) x), gradient ρ x⟫_ℝ =
            Γ.indicator (fun y ↦ (T j y - T_obs j y) * δT j y) x := by
        intro x hx
        rw [real_inner_smul_left, real_inner_smul_left]
        by_cases hxΓ : x ∈ Γ
        · rw [indicator_of_mem hxΓ, ← hadj_j.bc_receiver x hxΓ]
          ring
        · rw [indicator_of_notMem hxΓ, hadj_j.bc_complement x ⟨hx, hxΓ⟩]
          ring
      have hae : (fun x ↦ -⟪δT j x • (lam j x • gradient (T j) x), gradient ρ x⟫_ℝ)
          =ᵐ[TauCeti.PDE.surfaceMeasure Ω]
          Γ.indicator (fun y ↦ (T j y - T_obs j y) * δT j y) := by
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
        exact hpt x hx
      rw [← integral_neg, integral_congr_ae hae, integral_indicator hΓ_meas]
    rw [← hsurf_eq, ← hgg]
  simp_rw [hsingle]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      IntegrableOn (fun x ↦ (lam j x * S x) * δS x) Ω volume := by
    intro j _
    have hcont : Continuous fun x ↦ (lam j x * S x) * δS x :=
      ((hadj j).lam_smooth.continuous.mul hS_cont).mul hδS_cont
    exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  rw [← integral_finsetSum Finset.univ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [adjointMisfitGradient_def, Finset.sum_mul, Finset.sum_mul]

/-- Auxiliary lemma: on a smooth bounded domain `Ω ⊆ ℝᵈ` (`d ≥ 2`), any continuous function on
`ℝᵈ` is integrable on any subset `Γ ⊆ frontier Ω` with respect to `surfaceMeasure Ω`. -/
private lemma integrableOn_surfaceMeasure_of_continuous {d : ℕ} (hd : 2 ≤ d)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f Γ (TauCeti.PDE.surfaceMeasure Ω) := by
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.integrableOn (Integrable.of_bound hf.aestronglyMeasurable C ?_)
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
  exact hC x hx

/-- Complete end-to-end first variation of `traveltimeMisfit` under the adjoint state system:
`(d/dε)|_{ε=0} E(T + ε δT) = ∫_Ω adjointMisfitGradient lam S x * δS x`. -/
theorem hasDerivAt_traveltimeMisfit_eq_adjoint {d J : ℕ} (hd : 2 ≤ d)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ_meas : MeasurableSet Γ)
    {S δS : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_cont : Continuous S) (hδS_cont : Continuous δS)
    {T T_obs δT : Fin J → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadj : ∀ j : Fin J, AdjointStatePDE Ω Γ ρ (T j) (T_obs j) (lam j))
    (hδT_cd : ∀ j : Fin J, ContDiff ℝ 1 (δT j))
    (hlin_eik : ∀ j : Fin J, ∀ x ∈ Ω,
      ⟪gradient (T j) x, gradient (δT j) x⟫_ℝ = S x * δS x) :
    HasDerivAt
      (fun ε : ℝ ↦ traveltimeMisfit Γ (TauCeti.PDE.surfaceMeasure Ω)
        (fun j x ↦ T j x + ε * δT j x) T_obs)
      (∫ x in Ω, adjointMisfitGradient lam S x * δS x) 0 := by
  let σ := TauCeti.PDE.surfaceMeasure Ω
  have hgradρ_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hρ_cd.continuous_fderiv (by simp))
  let g : Fin J → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    lam j x * (-⟪gradient (T j) x, gradient ρ x⟫_ℝ)
  have hg_cont : ∀ j : Fin J, Continuous (g j) := fun j ↦ by
    have hgradT_cont : Continuous (gradient (T j)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((hadj j).T_smooth.continuous_fderiv (by simp))
    exact (hadj j).lam_smooth.continuous.mul (hgradT_cont.inner hgradρ_cont).neg
  have hae_diff : ∀ j : Fin J,
      g j =ᵐ[σ.restrict Γ] fun x ↦ T j x - T_obs j x := fun j ↦ by
    filter_upwards [ae_restrict_mem hΓ_meas] with x hx
    exact (hadj j).bc_receiver x hx
  have hInt0 : ∀ j : Fin J, IntegrableOn (fun x ↦ (T j x - T_obs j x) ^ 2) Γ σ := fun j ↦
    (integrableOn_surfaceMeasure_of_continuous hd hΩ (Γ := Γ)
      (f := fun x ↦ g j x ^ 2) ((hg_cont j).pow 2)).congr_fun_ae
      ((hae_diff j).mono fun x hx ↦ by dsimp only; rw [hx])
  have hInt1 : ∀ j : Fin J, IntegrableOn (fun x ↦ (T j x - T_obs j x) * δT j x) Γ σ :=
    fun j ↦
      (integrableOn_surfaceMeasure_of_continuous hd hΩ (Γ := Γ)
        (f := fun x ↦ g j x * δT j x)
        ((hg_cont j).mul (hδT_cd j).continuous)).congr_fun_ae
        ((hae_diff j).mono fun x hx ↦ by dsimp only; rw [hx])
  have hInt2 : ∀ j : Fin J, IntegrableOn (fun x ↦ δT j x ^ 2) Γ σ := fun j ↦
    integrableOn_surfaceMeasure_of_continuous hd hΩ (Γ := Γ) (((hδT_cd j).continuous).pow 2)
  have hderiv := hasDerivAt_traveltimeMisfit Γ σ T T_obs δT hInt0 hInt1 hInt2
  rw [proposition1_adjoint_gradient hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hΓ_meas
    hS_cont hδS_cont hadj hδT_cd hlin_eik] at hderiv
  exact hderiv

private lemma contDiff_norm_sq {d : ℕ} :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x := by
    ext x
    exact (real_inner_self_eq_norm_sq x).symm
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

/-- Non-degenerate 2D instantiation on the unit disk `Ω = B(0, 1)`, `Γ = ∂Ω`, defining function
`ρ(x) = (1 - ‖x‖²) / 2`, linear traveltime `T(x) = x₀`, unit slowness `S ≡ 1`, `λ ≡ 1`, `T_obs ≡ 0`,
`δT(x) = x₀`, and `δS ≡ 1`, jointly satisfying `AdjointStatePDE`, the linearized eikonal relation,
the Gauss–Green adjoint identity, and strict positivity of both sides (`π > 0`). -/
theorem example_unitDisk_adjointStatePDE_and_proposition1 :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := frontier Ω
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    let T : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0
    let T_obs : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let δT : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0
    let δS : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧
      (∀ j : Fin 1, AdjointStatePDE Ω Γ ρ (T j) (T_obs j) (lam j)) ∧
      (∑ j : Fin 1, ∫ x in Γ, (T j x - T_obs j x) * δT j x ∂(TauCeti.PDE.surfaceMeasure Ω) =
        ∫ x in Ω, adjointMisfitGradient lam S x * δS x) ∧
      0 < ∫ x in Ω, adjointMisfitGradient lam S x * δS x := by
  intro Ω Γ ρ T T_obs lam S δT δS
  have hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (contDiff_const.sub contDiff_norm_sq).div_const 2
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := by
    intro x hx
    have hx_lt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    dsimp only [ρ]
    linarith
  have hfr_eq : frontier Ω = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_ball 0 one_ne_zero
  have hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0 := by
    intro x hx
    rw [hfr_eq, Metric.mem_sphere, dist_zero_right] at hx
    dsimp only [ρ]
    rw [hx]
    norm_num
  have hgrad_ρ : ∀ x : EuclideanSpace ℝ (Fin 2), gradient ρ x = -x := by
    intro x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := ((hasFDerivAt_const (1 : ℝ) x).fun_sub h1).const_smul (2 : ℝ)⁻¹
    have h3 : HasFDerivAt ρ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-x)) x := by
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [ρ, div_eq_inv_mul])).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr h3).gradient
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := by
    intro x hx
    rw [hfr_eq, Metric.mem_sphere, dist_zero_right] at hx
    rw [hgrad_ρ x, norm_neg, hx]
  have hT_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = EuclideanGeometry.coordSignedDist 1 :=
    rfl
  have hgradT : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun y ↦ y 0) x = EuclideanGeometry.stdBasisVec 0 := fun x ↦ by
    rw [hT_eq, EuclideanGeometry.gradient_coordSignedDist 1 x]
  have hT_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hadj : ∀ j : Fin 1, AdjointStatePDE Ω Γ ρ (T j) (T_obs j) (lam j) := fun j ↦
    { gamma_subset := Subset.rfl
      T_smooth := hT_cd
      lam_smooth := contDiff_const
      pde_interior := fun x _ ↦ by
        have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ lam j y • gradient (T j) y) =
            fun _ ↦ EuclideanGeometry.stdBasisVec 0 := by
          ext y
          dsimp only [lam, T]
          rw [one_smul, hgradT y]
        rw [hconst, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const _)]
        simp
      bc_receiver := fun x _ ↦ by
        dsimp only [lam, T, T_obs]
        rw [one_mul, hgradT x, hgrad_ρ x, inner_neg_right, neg_neg,
          EuclideanGeometry.inner_stdBasisVec_left, sub_zero]
      bc_complement := fun x hx ↦ False.elim (hx.2 hx.1) }
  have hlin_eik : ∀ j : Fin 1, ∀ x ∈ Ω,
      ⟪gradient (T j) x, gradient (δT j) x⟫_ℝ = S x * δS x := fun j x _ ↦ by
    dsimp only [T, δT, S, δS]
    rw [hgradT x, EuclideanGeometry.inner_stdBasisVec_left, EuclideanGeometry.stdBasisVec_apply]
    simp
  have hprop := proposition1_adjoint_gradient le_rfl hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    isClosed_frontier.measurableSet continuous_const continuous_const hadj
    (fun _ ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
    hlin_eik
  have hpos_int : 0 < ∫ x in Ω, adjointMisfitGradient lam S x * δS x := by
    have heq_one : (fun x : EuclideanSpace ℝ (Fin 2) ↦ adjointMisfitGradient lam S x * δS x) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      simp [adjointMisfitGradient_def, lam, S, δS]
    rw [heq_one, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).ne'
      (Metric.isBounded_ball.measure_lt_top).ne
  exact ⟨hΩ, hadj, hprop, hpos_int⟩

/-! ### Smoothed multilayer Fréchet variations (`\eqref{eqn3.10}`–`\eqref{eqn3.12}`) -/

/-- Smoothed Fréchet gradient `∂E/∂φ` combining `adjointMisfitGradient` with `∂S_τ/∂φ`. -/
def smoothedMisfitGradPhi {d J N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (-(∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x * smoothDelta τ (φ x - lvl n)) +
    p ⟨N, Nat.lt_succ_self N⟩ x *
      smoothDelta τ (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) *
    adjointMisfitGradient lam S x

/-- Unfolding identity for `smoothedMisfitGradPhi`. -/
theorem smoothedMisfitGradPhi_def {d J N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedMisfitGradPhi hN τ lvl φ p lam S x =
      (-(∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x * smoothDelta τ (φ x - lvl n)) +
        p ⟨N, Nat.lt_succ_self N⟩ x *
          smoothDelta τ (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) *
        adjointMisfitGradient lam S x := by rfl

/-- Smoothed Fréchet gradient `∂E/∂p_n` for `0 ≤ n ≤ N - 1`, combining `adjointMisfitGradient`
with `∂S_τ/∂p_n`. -/
def smoothedMisfitGradParamInner {d J N : ℕ} (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - smoothHeaviside τ (φ x - lvl n)) * adjointMisfitGradient lam S x

/-- Unfolding identity for `smoothedMisfitGradParamInner`. -/
theorem smoothedMisfitGradParamInner_def {d J N : ℕ} (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedMisfitGradParamInner τ lvl φ lam S n x =
      (1 - smoothHeaviside τ (φ x - lvl n)) * adjointMisfitGradient lam S x := by rfl

/-- Smoothed Fréchet gradient `∂E/∂p_N` for the outermost phase `n = N`, combining
`adjointMisfitGradient` with `∂S_τ/∂p_N`. -/
def smoothedMisfitGradParamOuter {d J N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothHeaviside τ (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
    adjointMisfitGradient lam S x

/-- Unfolding identity for `smoothedMisfitGradParamOuter`. -/
theorem smoothedMisfitGradParamOuter_def {d J N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedMisfitGradParamOuter hN τ lvl φ lam S x =
      smoothHeaviside τ (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
        adjointMisfitGradient lam S x := by rfl

private lemma continuous_smoothHeaviside (τ : ℝ) : Continuous (smoothHeaviside τ) := by
  rw [smoothHeaviside_def τ]
  exact ((Real.continuous_tanh.comp (continuous_id.div_const τ)).add continuous_const).div_const 2

private lemma continuous_smoothDelta (τ : ℝ) : Continuous (smoothDelta τ) := by
  rw [smoothDelta_def τ]
  by_cases hτ : τ = 0
  · subst hτ
    simp only [mul_zero, zero_mul, div_zero]
    exact continuous_const
  · refine continuous_const.div
      (continuous_const.mul ((Real.continuous_cosh.comp (continuous_id.div_const τ)).pow 2))
      fun z ↦ mul_ne_zero (mul_ne_zero two_ne_zero hτ) (pow_ne_zero 2 (Real.cosh_pos _).ne')

private lemma abs_smoothDelta_le {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    |smoothDelta τ z| ≤ (2 * |τ|)⁻¹ := by
  rw [smoothDelta_apply, one_div, abs_inv, abs_mul, abs_mul, abs_of_pos zero_lt_two,
    abs_of_pos (sq_pos_of_pos (Real.cosh_pos (z / τ)))]
  have hτ_pos : 0 < 2 * |τ| := mul_pos zero_lt_two (abs_pos.mpr hτ)
  have hcosh : (1 : ℝ) ≤ Real.cosh (z / τ) ^ 2 := by
    have h1 := Real.one_le_cosh (z / τ)
    nlinarith
  exact inv_anti₀ hτ_pos (le_mul_of_one_le_right hτ_pos.le hcosh)

private lemma continuous_adjointMisfitGradient {d J : ℕ}
    {lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : ∀ j, Continuous (lam j)) (hS : Continuous S) :
    Continuous (adjointMisfitGradient lam S) := by
  have heq : adjointMisfitGradient lam S = fun x ↦ (∑ j : Fin J, lam j x) * S x := by
    ext x
    exact adjointMisfitGradient_def lam S x
  rw [heq]
  exact (continuous_finsetSum _ fun j _ ↦ hlam j).mul hS

private lemma continuous_smoothMultilayerSlowness {d N : ℕ} (hN : 0 < N) (τ : ℝ)
    (lvl : Fin N → ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → Fin (N + 1) → ℝ}
    (hφ : Continuous φ) (hq : ∀ k, Continuous (fun x ↦ q x k)) :
    Continuous (fun x ↦ smoothMultilayerSlowness hN τ lvl (φ x) (q x)) := by
  simp_rw [smoothMultilayerSlowness_apply]
  refine (continuous_finsetSum _ fun n _ ↦ ?_).add ?_
  · exact (hq _).mul (continuous_const.sub
      ((continuous_smoothHeaviside τ).comp (hφ.sub continuous_const)))
  · exact (hq _).mul ((continuous_smoothHeaviside τ).comp (hφ.sub continuous_const))

private lemma hasDerivAt_integral_const_deriv {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {F' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ε : ℝ, Continuous (F ε)) (hF' : Continuous F')
    (hdiff : ∀ (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ), HasDerivAt (F · x) (F' x) ε) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω, F ε x) (∫ x in Ω, F' x) 0 := by
  have hF_int : Integrable (F 0) (volume.restrict Ω) :=
    ((hF 0).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hbound_int : Integrable (fun x ↦ |F' x|) (volume.restrict Ω) :=
    (hF'.abs.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := fun _ ↦ F')
    Filter.univ_mem (Filter.Eventually.of_forall fun ε ↦ (hF ε).aestronglyMeasurable)
    hF_int hF'.aestronglyMeasurable (Filter.Eventually.of_forall fun _ _ _ ↦ le_rfl)
    hbound_int (Filter.Eventually.of_forall fun x ε _ ↦ hdiff x ε)).2

/-- Directional Fréchet variation with respect to the level-set function `φ` along `φ + ε δφ` on a
bounded domain `Ω`. -/
theorem hasDerivAt_smoothedMisfit_phi {d J N : ℕ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) (lvl : Fin N → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {φ δφ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (hδφ : Continuous δφ)
    {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ k, Continuous (p k))
    {lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ j, Continuous (lam j))
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : Continuous S) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x in Ω, adjointMisfitGradient lam S x *
        smoothMultilayerSlowness hN τ lvl (φ x + ε * δφ x) (fun k ↦ p k x))
      (∫ x in Ω, smoothedMisfitGradPhi hN τ lvl φ p lam S x * δφ x) 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦
    adjointMisfitGradient lam S x *
      smoothMultilayerSlowness hN τ lvl (φ x + ε * δφ x) (fun k ↦ p k x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦
    smoothedMisfitGradPhi hN τ lvl (fun y ↦ φ y + ε * δφ y) p lam S x * δφ x
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ((∑ n : Fin N, |p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x|) + |p ⟨N, Nat.lt_succ_self N⟩ x|) *
      (2 * |τ|)⁻¹ * |adjointMisfitGradient lam S x| * |δφ x|
  have hadj_cont : Continuous (adjointMisfitGradient lam S) :=
    continuous_adjointMisfitGradient hlam hS
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦
    hadj_cont.mul (continuous_smoothMultilayerSlowness hN τ lvl
      (hφ.add (continuous_const.mul hδφ)) hp)
  have hF'_cont : Continuous (F' 0) := by
    have hg : Continuous (fun x ↦ smoothedMisfitGradPhi hN τ lvl φ p lam S x) := by
      simp_rw [smoothedMisfitGradPhi_def]
      refine ((continuous_finsetSum _ fun n _ ↦ (hp _).mul
        ((continuous_smoothDelta τ).comp (hφ.sub continuous_const))).neg.add
        ((hp _).mul ((continuous_smoothDelta τ).comp (hφ.sub continuous_const)))).mul
        hadj_cont
    have heq0 : F' 0 = fun x ↦ smoothedMisfitGradPhi hN τ lvl φ p lam S x * δφ x := by
      ext x
      simp [F']
    rw [heq0]
    exact hg.mul hδφ
  have hbound_cont : Continuous bound :=
    ((((continuous_finsetSum _ fun n _ ↦ (hp _).abs).add
      (hp _).abs).mul continuous_const).mul hadj_cont.abs).mul hδφ.abs
  have hF_int : Integrable (F 0) (volume.restrict Ω) :=
    ((hF_cont 0).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hbound_int : Integrable bound (volume.restrict Ω) :=
    (hbound_cont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ ε ∈ Set.univ, ‖F' ε x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x ε _ ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [F', bound]
    rw [smoothedMisfitGradPhi_def, abs_mul, abs_mul]
    have hsum_le : |-(∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x *
          smoothDelta τ (φ x + ε * δφ x - lvl n)) +
        p ⟨N, Nat.lt_succ_self N⟩ x *
          smoothDelta τ (φ x + ε * δφ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)| ≤
        ((∑ n : Fin N, |p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x|) + |p ⟨N, Nat.lt_succ_self N⟩ x|) *
          (2 * |τ|)⁻¹ := by
      have h1 : |-(∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x *
            smoothDelta τ (φ x + ε * δφ x - lvl n))| ≤
          ∑ n : Fin N, |p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x| * (2 * |τ|)⁻¹ := by
        rw [abs_neg]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_smoothDelta_le hτ _) (abs_nonneg _))
      have h2 : |p ⟨N, Nat.lt_succ_self N⟩ x *
            smoothDelta τ (φ x + ε * δφ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)| ≤
          |p ⟨N, Nat.lt_succ_self N⟩ x| * (2 * |τ|)⁻¹ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_smoothDelta_le hτ _) (abs_nonneg _)
      have hadd := (abs_add_le _ _).trans (add_le_add h1 h2)
      rwa [← Finset.sum_mul, ← add_mul] at hadd
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)) (abs_nonneg _)
  have h_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ ε ∈ Set.univ, HasDerivAt (F · x) (F' ε x) ε := by
    refine Filter.Eventually.of_forall fun x ε _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ φ x + u * δφ x) (δφ x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (δφ x)).const_add (φ x)
    have hinner := (hasDerivAt_smoothMultilayerSlowness_phi hN hτ lvl (fun k ↦ p k x)
      (φ x + ε * δφ x)).comp ε hlin
    refine (hinner.const_mul (adjointMisfitGradient lam S x)).congr_deriv ?_
    dsimp only [F']
    rw [smoothedMisfitGradPhi_def]
    ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    Filter.univ_mem (Filter.Eventually.of_forall fun ε ↦ (hF_cont ε).aestronglyMeasurable)
    hF_int hF'_cont.aestronglyMeasurable h_bound hbound_int h_diff).2
  simpa only [F, F', zero_mul, add_zero] using key

private lemma continuous_update_param {d N : ℕ}
    {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ k, Continuous (p k))
    {δp : EuclideanSpace ℝ (Fin d) → ℝ} (hδp : Continuous δp)
    (idx : Fin (N + 1)) (ε : ℝ) (m : Fin (N + 1)) :
    Continuous (fun x ↦ Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x) m) := by
  classical
  by_cases hm : m = idx
  · rw [hm]
    have heq : (fun x ↦ Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x) idx) =
        fun x ↦ p idx x + ε * δp x := funext fun _ ↦ Function.update_self idx _ _
    exact heq ▸ (hp idx).add (continuous_const.mul hδp)
  · have heq : (fun x ↦ Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x) m) = p m :=
      funext fun _ ↦ Function.update_of_ne hm _ _
    exact heq ▸ hp m

/-- Directional Fréchet variation with respect to an inner parameter `p_n` (`0 ≤ n ≤ N - 1`) along
`update p n (p_n + ε δp)` on a bounded domain `Ω`. -/
theorem hasDerivAt_smoothedMisfit_param_inner {d J N : ℕ} (hN : 0 < N)
    (τ : ℝ) (lvl : Fin N → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ k, Continuous (p k))
    {δp : EuclideanSpace ℝ (Fin d) → ℝ} (hδp : Continuous δp)
    {lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ j, Continuous (lam j))
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : Continuous S) (n : Fin N) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x in Ω, adjointMisfitGradient lam S x *
        smoothMultilayerSlowness hN τ lvl (φ x)
          (Function.update (fun k ↦ p k x) ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩
            (p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x + ε * δp x)))
      (∫ x in Ω, smoothedMisfitGradParamInner τ lvl φ lam S n x * δp x) 0 := by
  classical
  let idx : Fin (N + 1) := ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦
    adjointMisfitGradient lam S x *
      smoothMultilayerSlowness hN τ lvl (φ x)
        (Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x))
  let F' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    smoothedMisfitGradParamInner τ lvl φ lam S n x * δp x
  have hadj_cont : Continuous (adjointMisfitGradient lam S) :=
    continuous_adjointMisfitGradient hlam hS
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦
    hadj_cont.mul (continuous_smoothMultilayerSlowness hN τ lvl hφ
      (continuous_update_param hp hδp idx ε))
  have hF'_cont : Continuous F' := by
    have hg : Continuous (fun x ↦ smoothedMisfitGradParamInner τ lvl φ lam S n x) := by
      simp_rw [smoothedMisfitGradParamInner_def]
      exact (continuous_const.sub
        ((continuous_smoothHeaviside τ).comp (hφ.sub continuous_const))).mul hadj_cont
    exact hg.mul hδp
  refine hasDerivAt_integral_const_deriv hΩ hF_cont hF'_cont fun x ε ↦ ?_
  let q : Fin (N + 1) → ℝ := Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x)
  have hlin : HasDerivAt (fun u : ℝ ↦ p idx x + u * δp x) (δp x) ε := by
    simpa using ((hasDerivAt_id ε).mul_const (δp x)).const_add (p idx x)
  have hpar := hasDerivAt_smoothMultilayerSlowness_param_inner hN τ lvl (φ x) q n
  have hq_idx : q idx = p idx x + ε * δp x := Function.update_self idx _ _
  change HasDerivAt (fun t : ℝ ↦ smoothMultilayerSlowness hN τ lvl (φ x)
    (Function.update q idx t)) (1 - smoothHeaviside τ (φ x - lvl n)) (q idx) at hpar
  rw [hq_idx] at hpar
  have hcomp := (hpar.comp ε hlin).const_mul (adjointMisfitGradient lam S x)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def, F, q]; rw [Function.update_idem]
  · rw [smoothedMisfitGradParamInner_def]; ring

/-- Directional Fréchet variation with respect to the outer parameter `p_N` along
`update p N (p_N + ε δp)` on a bounded domain `Ω`. -/
theorem hasDerivAt_smoothedMisfit_param_outer {d J N : ℕ} (hN : 0 < N)
    (τ : ℝ) (lvl : Fin N → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ k, Continuous (p k))
    {δp : EuclideanSpace ℝ (Fin d) → ℝ} (hδp : Continuous δp)
    {lam : Fin J → EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ j, Continuous (lam j))
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : Continuous S) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x in Ω, adjointMisfitGradient lam S x *
        smoothMultilayerSlowness hN τ lvl (φ x)
          (Function.update (fun k ↦ p k x) ⟨N, Nat.lt_succ_self N⟩
            (p ⟨N, Nat.lt_succ_self N⟩ x + ε * δp x)))
      (∫ x in Ω, smoothedMisfitGradParamOuter hN τ lvl φ lam S x * δp x) 0 := by
  classical
  let idx : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦
    adjointMisfitGradient lam S x *
      smoothMultilayerSlowness hN τ lvl (φ x)
        (Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x))
  let F' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    smoothedMisfitGradParamOuter hN τ lvl φ lam S x * δp x
  have hadj_cont : Continuous (adjointMisfitGradient lam S) :=
    continuous_adjointMisfitGradient hlam hS
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦
    hadj_cont.mul (continuous_smoothMultilayerSlowness hN τ lvl hφ
      (continuous_update_param hp hδp idx ε))
  have hF'_cont : Continuous F' := by
    have hg : Continuous (fun x ↦ smoothedMisfitGradParamOuter hN τ lvl φ lam S x) := by
      simp_rw [smoothedMisfitGradParamOuter_def]
      exact ((continuous_smoothHeaviside τ).comp (hφ.sub continuous_const)).mul hadj_cont
    exact hg.mul hδp
  refine hasDerivAt_integral_const_deriv hΩ hF_cont hF'_cont fun x ε ↦ ?_
  let q : Fin (N + 1) → ℝ := Function.update (fun k ↦ p k x) idx (p idx x + ε * δp x)
  have hlin : HasDerivAt (fun u : ℝ ↦ p idx x + u * δp x) (δp x) ε := by
    simpa using ((hasDerivAt_id ε).mul_const (δp x)).const_add (p idx x)
  have hpar := hasDerivAt_smoothMultilayerSlowness_param_outer hN τ lvl (φ x) q
  have hq_idx : q idx = p idx x + ε * δp x := Function.update_self idx _ _
  change HasDerivAt (fun t : ℝ ↦ smoothMultilayerSlowness hN τ lvl (φ x)
    (Function.update q idx t))
    (smoothHeaviside τ (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) (q idx) at hpar
  rw [hq_idx] at hpar
  have hcomp := (hpar.comp ε hlin).const_mul (adjointMisfitGradient lam S x)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def, F, q]; rw [Function.update_idem]
  · rw [smoothedMisfitGradParamOuter_def]; ring

/-! ### Point-source singularity witness and excised annulus domain
(`README.md#formalization-notes` #1) -/

/-- The Euclidean norm `x ↦ ‖x‖` in `ℝ²` is not differentiable at the origin `0`. -/
theorem pointSource_eikonal_not_differentiableAt_source :
    ¬DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 := by
  intro hdiff
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.stdBasisVec 0
  have he0 : ‖e0‖ = 1 := EuclideanGeometry.norm_stdBasisVec 0
  have hline : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
  have h0 : (0 : ℝ) • e0 = 0 := zero_smul ℝ e0
  have hcomp := (h0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ ↦ ‖t • e0‖) _ 0 at hcomp
  have habs : (fun t : ℝ ↦ ‖t • e0‖) = fun t : ℝ ↦ |t| := by
    ext t
    rw [norm_smul, Real.norm_eq_abs, he0, mul_one]
  rw [habs] at hcomp
  exact not_differentiableAt_abs_zero hcomp.differentiableAt

/-- The point-source traveltime `T(x) = ‖x‖` satisfies `SingleSourceEikonal` on the unit disk
`B(0, 1)` with source `0` and unit slowness `S ≡ 1`. -/
theorem singleSourceEikonal_norm_unitDisk :
    SingleSourceEikonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0
      (fun _ ↦ 1) (fun x ↦ ‖x‖) := by
  rw [singleSourceEikonal_unit_iff]
  refine ⟨subset_closure (Metric.mem_ball_self zero_lt_one), norm_zero, ?_⟩
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) =
      EuclideanGeometry.sphereSignedDist (d := 2) 0 := by
    ext x
    simp [EuclideanGeometry.sphereSignedDist_apply]
  rw [heq]
  exact (EuclideanGeometry.isEikonalOn_sphereSignedDist (d := 2) 0).mono fun x hx ↦ hx.2

/-- On the unpunctured unit disk `B(0, 1)`, the point-source eikonal solution `T(x) = ‖x‖` is not
differentiable on `B(0, 1)`. -/
theorem not_differentiableOn_norm_unitDisk :
    ¬DifferentiableOn ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hdiff
  exact pointSource_eikonal_not_differentiableAt_source
    (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))

/-- No adjoint state `lam` can satisfy `AdjointStatePDE` on the unpunctured unit disk `B(0, 1)` for
the exact point-source eikonal solution `T(x) = ‖x‖`, demonstrating that source excision (or
source regularization) is mathematically necessary. -/
theorem not_exists_unpunctured_adjointStatePDE_unitDisk
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ T_obs : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬∃ lam : EuclideanSpace ℝ (Fin 2) → ℝ,
      AdjointStatePDE (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Γ ρ
        (fun x ↦ ‖x‖) T_obs lam := by
  rintro ⟨_, hadj⟩
  exact pointSource_eikonal_not_differentiableAt_source
    (hadj.T_smooth.differentiable (by norm_num) 0)

/-- For `0 < ε < R`, the source-excised annulus `B(0, R) \ closedBall 0 ε` is a smooth bounded
domain (`TauCeti.PDE.IsSmoothBoundedDomain`). -/
theorem isSmoothBoundedDomain_puncturedBall_annulus {d : ℕ} {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    TauCeti.PDE.IsSmoothBoundedDomain
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.closedBall 0 ε) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (‖x‖ ^ 2 - R ^ 2) * (‖x‖ ^ 2 - ε ^ 2)
  have hR : 0 < R := hε.trans hεR
  have hεR_sq : ε ^ 2 < R ^ 2 := by nlinarith
  have hset : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.closedBall 0 ε =
      {x | φ x < 0} := by
    ext x
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      mem_ofPred_eq]
    dsimp only [φ]
    have hlt_R : ‖x‖ < R ↔ ‖x‖ ^ 2 < R ^ 2 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
    have hlt_ε : ε < ‖x‖ ↔ ε ^ 2 < ‖x‖ ^ 2 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
    rw [hlt_R, hlt_ε]
    constructor
    · rintro ⟨h1, h2⟩
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h2)
    · intro hneg
      rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (by linarith [sub_pos.mp h1, sub_neg.mp h2] : R ^ 2 < ε ^ 2)
          (not_lt.mpr hεR_sq.le)
      · exact ⟨sub_neg.mp h1, sub_pos.mp h2⟩
  have hbdd : Bornology.IsBounded {x | φ x < 0} :=
    hset ▸ Metric.isBounded_ball.subset Set.sdiff_subset
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_norm_sq.sub contDiff_const).mul (contDiff_norm_sq.sub contDiff_const)
  have hreg : ∀ x, φ x = 0 → gradient φ x ≠ 0 := by
    intro x hx0
    have hfd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 - R ^ 2)
        (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (R ^ 2)
    have hfd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 - ε ^ 2)
        (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (ε ^ 2)
    let c : ℝ := 2 * ((‖x‖ ^ 2 - R ^ 2) + (‖x‖ ^ 2 - ε ^ 2))
    have hgrad_fd : HasFDerivAt φ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (c • x)) x := by
      refine (hfd1.mul hfd2).congr_fderiv ?_
      ext v
      simp [c, InnerProductSpace.toDual_apply_apply]
      ring
    rw [(hasGradientAt_iff_hasFDerivAt.mpr hgrad_fd).gradient]
    rcases mul_eq_zero.mp hx0 with h1 | h2
    · have hnorm_sq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp h1
      have hc : c ≠ 0 := by dsimp only [c]; rw [hnorm_sq]; nlinarith
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; nlinarith
      exact smul_ne_zero hc hx_ne
    · have hnorm_sq : ‖x‖ ^ 2 = ε ^ 2 := sub_eq_zero.mp h2
      have hc : c ≠ 0 := by dsimp only [c]; rw [hnorm_sq]; nlinarith
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; nlinarith
      exact smul_ne_zero hc hx_ne
  rw [hset]
  exact TauCeti.PDE.isSmoothBoundedDomain_of_sublevel hbdd hφ_cd hreg

/-- Verification on the excised 2D annulus `Ω_ε = B(0, R) \ closedBall 0 ε` (`0 < ε < R`):
smooth extensions of the genuine point-source eikonal field `T(x) = ‖x‖` and the 2D radial adjoint
`λ(x) = ‖x‖⁻¹` satisfy `AdjointStatePDE`, the linearized eikonal relation, and the adjoint-state
gradient identity with strictly positive sensitivity pairing. -/
theorem example_puncturedAnnulus_pointSource_proposition1 {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R \ Metric.closedBall 0 ε
    ∃ (ρ T T_obs lam : EuclideanSpace ℝ (Fin 2) → ℝ),
      TauCeti.PDE.IsSmoothBoundedDomain Ω ∧
      (∀ x ∈ Ω, T x = ‖x‖ ∧ lam x = ‖x‖⁻¹) ∧
      AdjointStatePDE Ω (frontier Ω) ρ T T_obs lam ∧
      (∫ x in frontier Ω, (T x - T_obs x) * T x ∂(TauCeti.PDE.surfaceMeasure Ω) =
        ∫ x in Ω, adjointMisfitGradient (fun _ : Fin 1 ↦ lam) (fun _ ↦ 1) x * 1) ∧
      0 < ∫ x in Ω, adjointMisfitGradient (fun _ : Fin 1 ↦ lam) (fun _ ↦ 1) x * 1 := by
  intro Ω
  have hR : 0 < R := hε.trans hεR
  have hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    isSmoothBoundedDomain_puncturedBall_annulus hε hεR
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - b x
  let ρ0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ - ε) * (R - ‖x‖) / (R - ε)
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * ρ0 x - b x
  let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * ‖x‖
  let lam : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * ‖x‖⁻¹
  let T_obs : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    T x - lam x * (-⟪gradient T x, gradient ρ x⟫_ℝ)
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.sub b.contDiff
  have hcover : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Metric.ball 0 (ε / 4) ∨ x ≠ 0 := fun x ↦
    (eq_or_ne x 0).imp (fun hx ↦ by rw [hx]; exact Metric.mem_ball_self (by positivity)) id
  have hχ_ev0 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε / 4),
      χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    intro x hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    simp [χ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_iff_contDiffAt.mpr fun x ↦
    (hcover x).elim
      (fun hx ↦ (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
        (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
            simp [ρ, χ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]))
      (fun hx ↦ (hχ_cd.contDiffAt.mul
        ((((contDiffAt_norm ℝ hx).sub contDiffAt_const).mul
          (contDiffAt_const.sub (contDiffAt_norm ℝ hx))).div_const _)).sub
        b.contDiff.contDiffAt)
  have hT_cd : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.mpr fun x ↦
    (hcover x).elim
      (fun hx ↦ (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hχ_ev0 x hx).mono fun y hy ↦ by dsimp only [T]; rw [hy, zero_mul]))
      (fun hx ↦ hχ_cd.contDiffAt.mul (contDiffAt_norm ℝ hx))
  have hlam_cd : ContDiff ℝ ∞ lam := contDiff_iff_contDiffAt.mpr fun x ↦
    (hcover x).elim
      (fun hx ↦ (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hχ_ev0 x hx).mono fun y hy ↦ by dsimp only [lam]; rw [hy, zero_mul]))
      (fun hx ↦ hχ_cd.contDiffAt.mul ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)))
  have hcl_sub : closure Ω ⊆ {x : EuclideanSpace ℝ (Fin 2) | ε / 2 < ‖x‖} := by
    have hcl_ge : closure Ω ⊆ {x : EuclideanSpace ℝ (Fin 2) | ε ≤ ‖x‖} :=
      closure_minimal (fun x hx ↦ by
        have h := hx.2
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
        exact h.le) (isClosed_le continuous_const continuous_norm)
    intro x hx
    have hle : ε ≤ ‖x‖ := hcl_ge hx
    change ε / 2 < ‖x‖
    linarith
  have hev_nhds : ∀ x ∈ closure Ω,
      (ρ =ᶠ[𝓝 x] ρ0) ∧ (T =ᶠ[𝓝 x] fun y ↦ ‖y‖) ∧ (lam =ᶠ[𝓝 x] fun y ↦ ‖y‖⁻¹) := by
    intro x hx
    have hnhds : {y : EuclideanSpace ℝ (Fin 2) | ε / 2 < ‖y‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (hcl_sub hx)
    have hb0 : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 2) | ε / 2 < ‖y‖}, b y = 0 := fun y hy ↦
      b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hnhds] with y hy; simp [ρ, χ, hb0 y hy]
    · filter_upwards [hnhds] with y hy; simp [T, χ, hb0 y hy]
    · filter_upwards [hnhds] with y hy; simp [lam, χ, hb0 y hy]
  have hx_ne_of_cl : ∀ x ∈ closure Ω, x ≠ 0 := fun x hx h0 ↦ by
    have h : ε / 2 < ‖x‖ := hcl_sub hx
    rw [h0, norm_zero] at h
    linarith
  have hgrad_norm : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      HasFDerivAt (fun y ↦ ‖y‖) (InnerProductSpace.toDual ℝ _ (‖x‖⁻¹ • x)) x := fun x hx ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
        EuclideanGeometry.sphereSignedDist (d := 2) 0 := by
      ext y
      simp [EuclideanGeometry.sphereSignedDist_apply]
    have hg := EuclideanGeometry.hasGradientAt_sphereSignedDist (d := 2) 0 hx
    rw [← heq] at hg
    exact hasGradientAt_iff_hasFDerivAt.mp hg
  have hgrad_T_cl : ∀ x ∈ closure Ω, gradient T x = ‖x‖⁻¹ • x := fun x hx ↦ by
    have hfd := (hgrad_norm x (hx_ne_of_cl x hx)).congr_of_eventuallyEq (hev_nhds x hx).2.1
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hgrad_ρ0 : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      gradient ρ0 x = (((R + ε - 2 * ‖x‖) / (R - ε)) * ‖x‖⁻¹) • x := fun x hx ↦ by
    have hfn := hgrad_norm x hx
    have h1 := hfn.sub_const ε
    have h2 := (hasFDerivAt_const R x).fun_sub hfn
    have hmul := (h1.fun_mul h2).const_mul (R - ε)⁻¹
    have hdual : HasFDerivAt ρ0
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((((R + ε - 2 * ‖x‖) / (R - ε)) * ‖x‖⁻¹) • x)) x := by
      refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [ρ0, div_eq_inv_mul])
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ by
    rw [(hev_nhds x (subset_closure hx)).1.eq_of_nhds]
    have hx_lt : ‖x‖ < R := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx.1
    have hx_gt : ε < ‖x‖ := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hx.2
    exact div_pos (mul_pos (sub_pos.mpr hx_gt) (sub_pos.mpr hx_lt)) (sub_pos.mpr hεR)
  have hfr_cases : ∀ x ∈ frontier Ω, ‖x‖ = ε ∨ ‖x‖ = R := by
    intro x hx
    have hcl_box : closure Ω ⊆ {y : EuclideanSpace ℝ (Fin 2) | ε ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
      closure_minimal (fun y hy ↦ by
        have hy1 : ‖y‖ < R := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hy.1
        have hy2 : ε < ‖y‖ := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hy.2
        exact ⟨hy2.le, hy1.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    have hle := hcl_box hx.1
    have hnot : x ∉ Ω := by simpa [hΩ.isOpen.interior_eq] using hx.2
    simp only [Ω, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      not_and, not_lt] at hnot
    rcases eq_or_lt_of_le hle.2 with h1 | h1
    · right; exact h1
    · left; exact le_antisymm (hnot h1) hle.1
  have hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0 := fun x hx ↦ by
    rw [(hev_nhds x (frontier_subset_closure hx)).1.eq_of_nhds]
    rcases hfr_cases x hx with h | h <;> simp [ρ0, h]
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := by
    intro x hx
    have hx_ne := hx_ne_of_cl x (frontier_subset_closure hx)
    have hgrad_eq : gradient ρ x = gradient ρ0 x := by
      simp [gradient, (hev_nhds x (frontier_subset_closure hx)).1.fderiv_eq]
    rw [hgrad_eq, hgrad_ρ0 x hx_ne, norm_smul, Real.norm_eq_abs, abs_mul]
    have hinv_norm : |‖x‖⁻¹| * ‖x‖ = 1 := by
      rw [abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    rcases hfr_cases x hx with h | h
    · have hc : (R + ε - 2 * ‖x‖) / (R - ε) = 1 := by
        rw [h]; field_simp [sub_ne_zero.mpr hεR.ne']; ring
      rw [hc, abs_one, one_mul, hinv_norm]
    · have hc : (R + ε - 2 * ‖x‖) / (R - ε) = -1 := by
        rw [h]; field_simp [sub_ne_zero.mpr hεR.ne']; ring
      rw [hc, abs_neg, abs_one, one_mul, hinv_norm]
  have hpde : ∀ x ∈ Ω, -TauCeti.PDE.divVec (fun y ↦ lam y • gradient T y) x = 0 := by
    intro x hx
    have hx_ne := hx_ne_of_cl x (subset_closure hx)
    have hev_V : (fun y ↦ lam y • gradient T y) =ᶠ[𝓝 x] fun y ↦ (‖y‖ ^ 2)⁻¹ • y := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [(hev_nhds y (subset_closure hy)).2.2.eq_of_nhds,
        hgrad_T_cl y (subset_closure hy), smul_smul, ← sq, inv_pow]
    have hnorm_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
    have hφ_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹) x :=
      ((hasStrictFDerivAt_norm_sq x).differentiableAt).fun_inv hnorm_sq_ne
    have hV_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹ • y) x :=
      hφ_diff.smul differentiableAt_id
    have hV0_diff : DifferentiableAt ℝ (fun y ↦ lam y • gradient T y) x :=
      hV_diff.congr_of_eventuallyEq hev_V
    have hdiv_eq : TauCeti.PDE.divVec (fun y ↦ lam y • gradient T y) x =
        TauCeti.PDE.divVec (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹ • y) x := by
      rw [TauCeti.PDE.divVec_eq_sum_single hV0_diff, TauCeti.PDE.divVec_eq_sum_single hV_diff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun y ↦ (lam y • gradient T y) i) =ᶠ[𝓝 x]
          fun y ↦ ((‖y‖ ^ 2)⁻¹ • y) i := hev_V.mono fun y hy ↦ congrFun (congrArg WithLp.ofLp hy) i
      rw [hev_i.fderiv_eq]
    rw [hdiv_eq, TauCeti.PDE.divVec_smul_fun (f := fun y ↦ (‖y‖ ^ 2)⁻¹)
      (F := fun y ↦ y) hφ_diff differentiableAt_id]
    have hdiv_id : TauCeti.PDE.divVec (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x = (2 : ℝ) := by
      rw [TauCeti.PDE.divVec_eq_sum_single differentiableAt_fun_id]
      have hproj : ∀ i : Fin 2,
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x (EuclideanSpace.single i 1) = 1 :=
        fun i ↦ by
          change fderiv ℝ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x
            (EuclideanSpace.single i 1) = 1
          rw [(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv]
          simp
      simp [Fin.sum_univ_two, hproj 0, hproj 1]
      norm_num
    have hgrad_inv : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹) x =
        (-2 * (‖x‖ ^ 2)⁻¹ ^ 2) • x := by
      have hfd_inv := (hasDerivAt_inv hnorm_sq_ne).comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hdual : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            ((-2 * (‖x‖ ^ 2)⁻¹ ^ 2) • x)) x := by
        refine hfd_inv.congr_fderiv ?_
        ext v
        simp [InnerProductSpace.toDual_apply_apply]
        ring
      exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient
    rw [hdiv_id, hgrad_inv, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnorm_sq_ne]
    ring
  have hadj : AdjointStatePDE Ω (frontier Ω) ρ T T_obs lam :=
    { gamma_subset := Subset.rfl
      T_smooth := hT_cd.of_le (by simp)
      lam_smooth := hlam_cd.of_le (by simp)
      pde_interior := hpde
      bc_receiver := fun x _ ↦ by dsimp only [T_obs]; ring
      bc_complement := fun x hx ↦ False.elim (hx.2 hx.1) }
  have hlin : ∀ _j : Fin 1, ∀ x ∈ Ω, ⟪gradient T x, gradient T x⟫_ℝ = (1 : ℝ) * (1 : ℝ) := by
    intro _ x hx
    have hx_ne := hx_ne_of_cl x (subset_closure hx)
    rw [hgrad_T_cl x (subset_closure hx), real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_pow, one_mul]
  have hprop := proposition1_adjoint_gradient le_rfl hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    isClosed_frontier.measurableSet continuous_const continuous_const
    (fun _ : Fin 1 ↦ hadj) (fun _ ↦ hT_cd.of_le (by simp)) hlin
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hprop
  have hpos_int : 0 < ∫ x in Ω, adjointMisfitGradient (fun _ : Fin 1 ↦ lam) (fun _ ↦ 1) x * 1 := by
    have hlower : ∀ x ∈ Ω,
        R⁻¹ ≤ adjointMisfitGradient (fun _ : Fin 1 ↦ lam) (fun _ ↦ 1) x * 1 := by
      intro x hx
      rw [adjointMisfitGradient_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
      rw [(hev_nhds x (subset_closure hx)).2.2.eq_of_nhds]
      have hx_lt : ‖x‖ < R := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx.1
      have hx_gt : ε < ‖x‖ := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hx.2
      exact inv_anti₀ (hε.trans hx_gt) hx_lt.le
    have hΩ_ne : Ω.Nonempty := by
      let x₀ : EuclideanSpace ℝ (Fin 2) := ((ε + R) / 2) • EuclideanGeometry.stdBasisVec 0
      refine ⟨x₀, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), EuclideanGeometry.norm_stdBasisVec, mul_one]; linarith
      · rw [Metric.mem_closedBall, dist_zero_right, not_le, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), EuclideanGeometry.norm_stdBasisVec, mul_one]; linarith
    have hvol_pos : 0 < volume Ω := hΩ.isOpen.measure_pos volume hΩ_ne
    have hvol_lt : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
    have hint_f : IntegrableOn
        (fun x ↦ adjointMisfitGradient (fun _ : Fin 1 ↦ lam) (fun _ ↦ 1) x * 1) Ω :=
      (((continuous_adjointMisfitGradient (fun _ ↦ hlam_cd.continuous) continuous_const).mul
        continuous_const).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
        subset_closure
    have hle_int := setIntegral_mono_on (integrableOn_const hvol_lt.ne) hint_f
      hΩ.isOpen.measurableSet hlower
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle_int
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne) (inv_pos.mpr hR))
      hle_int
  exact ⟨ρ, T, T_obs, lam, hΩ, fun x hx ↦ ⟨(hev_nhds x (subset_closure hx)).2.1.eq_of_nhds,
    (hev_nhds x (subset_closure hx)).2.2.eq_of_nhds⟩, hadj, hprop, hpos_int⟩

/-! ### Section 3.4: Ray-tracing advection and illumination-weighted error
(`\eqref{eqn3.17}`–`\eqref{eqn3.24}`) -/

/-- Characteristic ray trajectory `γ(ξ)` of the eikonal equation satisfying
`dγ/dξ = ∇T(γ(ξ)) / S(γ(ξ))` on `I_ray`. -/
def RayCharacteristics {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (S T : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (I_ray : Set ℝ) : Prop :=
  ∀ ξ ∈ I_ray, γ ξ ∈ Ω ∧
    HasDerivAt γ ((S (γ ξ))⁻¹ • gradient T (γ ξ)) ξ

/-- Unfolding identity for `RayCharacteristics`. -/
theorem rayCharacteristics_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (S T : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (I_ray : Set ℝ) :
    RayCharacteristics Ω S T γ I_ray =
      (∀ ξ ∈ I_ray, γ ξ ∈ Ω ∧
        HasDerivAt γ ((S (γ ξ))⁻¹ • gradient T (γ ξ)) ξ) := by rfl

/-- Backward ray-advection PDE system for the single-source illumination indicator `F`:
`-⟪∇F, ∇T⟫ = 0` in `Ω`, `F = 1` on `Γ`, and `F = 0` on `frontier Ω \ Γ`. -/
structure IlluminationAdvectionPDE {d : ℕ} (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (T F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Domain `Ω` is open. -/
  Ω_open : IsOpen Ω
  /-- Illumination function `F` is differentiable on `Ω`. -/
  F_diff : DifferentiableOn ℝ F Ω
  /-- Backward ray-advection identity `-⟪∇F, ∇T⟫ = 0` holds in `Ω`. -/
  advection_interior : ∀ x ∈ Ω, -⟪gradient F x, gradient T x⟫_ℝ = 0
  /-- Illuminated receiver boundary value `F = 1` holds on `Γ`. -/
  bc_receiver : ∀ x ∈ Γ, F x = 1
  /-- Shadow boundary value `F = 0` holds on `frontier Ω \ Γ`. -/
  bc_complement : ∀ x ∈ frontier Ω \ Γ, F x = 0

/-- Constancy `d/dξ F(γ(ξ)) = 0` of the illumination indicator along characteristic rays of `T`. -/
theorem ray_constancy_of_illumination {d : ℕ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    {S T F : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {I_ray : Set ℝ}
    (hray : RayCharacteristics Ω S T γ I_ray)
    (hadv : IlluminationAdvectionPDE Ω Γ T F)
    {ξ : ℝ} (hξ : ξ ∈ I_ray) :
    HasDerivAt (fun s ↦ F (γ s)) 0 ξ := by
  obtain ⟨hγΩ, hγ_deriv⟩ := hray ξ hξ
  have hF_fd : HasFDerivAt F (InnerProductSpace.toDual ℝ _ (gradient F (γ ξ))) (γ ξ) :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hadv.F_diff.differentiableAt (hadv.Ω_open.mem_nhds hγΩ)).hasGradientAt
  have hcomp := hF_fd.comp_hasDerivAt ξ hγ_deriv
  refine hcomp.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
  have hadv0 : ⟪gradient F (γ ξ), gradient T (γ ξ)⟫_ℝ = 0 := by
    linarith [hadv.advection_interior (γ ξ) hγΩ]
  rw [hadv0, mul_zero]

/-- Total normalized illumination function `F(x) = (1 / J) ∑_{j=1}^J F_src j x` over `J > 0`
sources. -/
def totalIllumination {α : Type*} {J : ℕ} (_hJ : 0 < J) (F_src : Fin J → α → ℝ) (x : α) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, F_src j x

/-- Unfolding identity for `totalIllumination`. -/
theorem totalIllumination_def {α : Type*} {J : ℕ} (hJ : 0 < J)
    (F_src : Fin J → α → ℝ) (x : α) :
    totalIllumination hJ F_src x = (1 / (J : ℝ)) * ∑ j : Fin J, F_src j x := by rfl

/-- Normalization bound `totalIllumination hJ F_src x ∈ [0, 1]` whenever each source illumination
satisfies `F_src j x ∈ [0, 1]`. -/
theorem totalIllumination_mem_Icc {α : Type*} {J : ℕ} (hJ : 0 < J)
    {F_src : Fin J → α → ℝ} {x : α} (hmem : ∀ j : Fin J, F_src j x ∈ Icc (0 : ℝ) 1) :
    totalIllumination hJ F_src x ∈ Icc (0 : ℝ) 1 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.2 hJ
  rw [totalIllumination_def]
  refine ⟨?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ j : Fin J, F_src j x :=
      Finset.sum_nonneg fun j _ ↦ (hmem j).1
    positivity
  · have hsum_le : ∑ j : Fin J, F_src j x ≤ (J : ℝ) := by
      calc ∑ j : Fin J, F_src j x
          ≤ ∑ _j : Fin J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hmem j).2
        _ = (J : ℝ) := by simp
    rw [one_div, inv_mul_le_iff₀ hJpos]
    linarith

/-- Illumination-weighted slowness reconstruction error `e_F(x) := F(x) |S(x) - S_true(x)|`. -/
def illuminationError {α : Type*} (F S S_true : α → ℝ) (x : α) : ℝ :=
  F x * |S x - S_true x|

/-- Unfolding identity for `illuminationError`. -/
theorem illuminationError_def {α : Type*} (F S S_true : α → ℝ) (x : α) :
    illuminationError F S S_true x = F x * |S x - S_true x| := by rfl

/-- Nonnegativity of `illuminationError` whenever `0 ≤ F x`. -/
theorem illuminationError_nonneg {α : Type*} {F S S_true : α → ℝ} {x : α}
    (hF : 0 ≤ F x) : 0 ≤ illuminationError F S S_true x :=
  mul_nonneg hF (abs_nonneg _)

/-- Pointwise domination `illuminationError F S S_true x ≤ |S x - S_true x|` whenever `F x ≤ 1`. -/
theorem illuminationError_le_abs {α : Type*} {F S S_true : α → ℝ} {x : α}
    (hF : F x ≤ 1) : illuminationError F S S_true x ≤ |S x - S_true x| := by
  rw [illuminationError_def]
  calc F x * |S x - S_true x|
      ≤ 1 * |S x - S_true x| := mul_le_mul_of_nonneg_right hF (abs_nonneg _)
    _ = |S x - S_true x| := one_mul _

/-- Vanishing of `illuminationError` in a shadow zone where `F x = 0`. -/
theorem illuminationError_eq_zero_of_shadow {α : Type*} {F S S_true : α → ℝ} {x : α}
    (hF : F x = 0) : illuminationError F S S_true x = 0 := by
  rw [illuminationError_def, hF, zero_mul]

private lemma horizRay_ball_and_deriv {y₀ ξ : ℝ} (hξ : ξ ^ 2 + y₀ ^ 2 < 1) :
    WithLp.toLp 2 ![ξ, y₀] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![s, y₀])
        ((1 : ℝ)⁻¹ • gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          (WithLp.toLp 2 ![ξ, y₀])) ξ := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using hξ
  · have hγ_eq : (fun s : ℝ ↦ (WithLp.toLp 2 ![s, y₀] : EuclideanSpace ℝ (Fin 2))) =
        fun s : ℝ ↦ WithLp.toLp 2 ![0, y₀] + s • EuclideanGeometry.stdBasisVec 0 := by
      ext s i
      fin_cases i <;> simp [EuclideanGeometry.stdBasisVec_apply]
    have hderiv : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![s, y₀] : EuclideanSpace ℝ (Fin 2)))
        (EuclideanGeometry.stdBasisVec 0) ξ := by
      rw [hγ_eq]
      simpa using ((hasDerivAt_id ξ).smul_const
        (EuclideanGeometry.stdBasisVec (d := 2) 0)).const_add (WithLp.toLp 2 ![0, y₀])
    have hT_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = EuclideanGeometry.coordSignedDist 1 :=
      rfl
    convert hderiv using 1
    rw [inv_one, one_smul, hT_eq, EuclideanGeometry.gradient_coordSignedDist 1]

/-- Concrete 2D ray illumination witness on the unit disk `Ω = B(0, 1)` with full boundary
receiver `Γ = ∂Ω`: linear propagation `T(x) = x₀`, unit slowness `S ≡ 1`, constant horizontal rays
`γ(ξ) = (ξ, y₀)` (`|y₀| < 1`), and uniform illumination `F ≡ 1` jointly satisfy
`RayCharacteristics`, `IlluminationAdvectionPDE`, and `d/dξ F(γ(ξ)) = 0`. -/
theorem example_ray_constancy_unitDisk {y₀ : ℝ} (hy₀ : |y₀| < 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := frontier Ω
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ξ ↦ WithLp.toLp 2 ![ξ, y₀]
    let I_ray : Set ℝ := {ξ | ξ ^ 2 + y₀ ^ 2 < 1}
    I_ray.Nonempty ∧
      RayCharacteristics Ω S T γ I_ray ∧
      IlluminationAdvectionPDE Ω Γ T F ∧
      (∀ ξ ∈ I_ray, HasDerivAt (fun s ↦ F (γ s)) 0 ξ) := by
  intro Ω Γ S T F γ I_ray
  have hne : I_ray.Nonempty := ⟨0, by
    change (0 : ℝ) ^ 2 + y₀ ^ 2 < 1
    nlinarith [abs_lt.mp hy₀]⟩
  have hray : RayCharacteristics Ω S T γ I_ray := fun ξ hξ ↦
    horizRay_ball_and_deriv hξ
  have hadv : IlluminationAdvectionPDE Ω Γ T F :=
    { Ω_open := Metric.isOpen_ball
      F_diff := differentiableOn_const _
      advection_interior := fun x _ ↦ by
        have hF0 : gradient F x = 0 := by simp [F, gradient]
        rw [hF0, inner_zero_left, neg_zero]
      bc_receiver := fun _ _ ↦ rfl
      bc_complement := fun x hx ↦ False.elim (hx.2 hx.1) }
  exact ⟨hne, hray, hadv, fun ξ hξ ↦ ray_constancy_of_illumination hray hadv hξ⟩

/-- Concrete 2D ray shadow witness on the slit unit disk `Ω = B(0, 1) \ {x | x₁ = 0}` with upper
semicircular receiver `Γ = {x ∈ ∂Ω | 0 < x₁}`: linear propagation `T(x) = x₀`, `S ≡ 1`, and
step illumination `F(x) = if 0 < x₁ then 1 else 0` satisfy `RayCharacteristics`,
`IlluminationAdvectionPDE`, `d/dξ F(γ(ξ)) = 0` along `γ(ξ) = (ξ, y₀)` (`y₀ ≠ 0`, `|y₀| < 1`),
and vanishing `illuminationError` in the shadow region `y₀ < 0`. -/
theorem example_ray_shadow_slitDisk {y₀ : ℝ} (hy₀ : |y₀| < 1) (hy₀_ne : y₀ ≠ 0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 \ {x | x 1 = 0}
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier Ω | 0 < x 1}
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 < x 1 then 1 else 0
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ξ ↦ WithLp.toLp 2 ![ξ, y₀]
    let I_ray : Set ℝ := {ξ | ξ ^ 2 + y₀ ^ 2 < 1}
    I_ray.Nonempty ∧
      RayCharacteristics Ω S T γ I_ray ∧
      IlluminationAdvectionPDE Ω Γ T F ∧
      (∀ ξ ∈ I_ray, HasDerivAt (fun s ↦ F (γ s)) 0 ξ) ∧
      (∀ (S_rec S_true : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : ℝ),
        y₀ < 0 → illuminationError F S_rec S_true (γ ξ) = 0) := by
  intro Ω Γ S T F γ I_ray
  have hne : I_ray.Nonempty := ⟨0, by
    change (0 : ℝ) ^ 2 + y₀ ^ 2 < 1
    nlinarith [abs_lt.mp hy₀]⟩
  have hray : RayCharacteristics Ω S T γ I_ray := fun ξ hξ ↦ by
    have h := horizRay_ball_and_deriv hξ
    exact ⟨⟨h.1, by simpa [γ] using hy₀_ne⟩, h.2⟩
  have hp1_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hF_loc : ∀ x ∈ Ω, DifferentiableAt ℝ F x ∧ gradient F x = 0 := by
    intro x hx
    rcases lt_or_gt_of_ne hx.2 with hneg | hpos
    · have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt hp1_cont continuous_const).mem_nhds hneg] with y hy
        simp [F, not_lt.mpr hy.le]
      exact ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev,
        by simp [gradient, hev.fderiv_eq]⟩
    · have hev : F =ᶠ[𝓝 x] 1 := by
        filter_upwards [(isOpen_lt continuous_const hp1_cont).mem_nhds hpos] with y hy
        simp [F, hy]
      exact ⟨(differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq hev,
        by simp [gradient, hev.fderiv_eq]⟩
  have hadv : IlluminationAdvectionPDE Ω Γ T F :=
    { Ω_open := Metric.isOpen_ball.sdiff (isClosed_eq hp1_cont continuous_const)
      F_diff := fun x hx ↦ (hF_loc x hx).1.differentiableWithinAt
      advection_interior := fun x hx ↦ by rw [(hF_loc x hx).2, inner_zero_left, neg_zero]
      bc_receiver := fun x hx ↦ by simp [F, hx.2]
      bc_complement := fun x hx ↦ by
        have hnot : ¬0 < x 1 := fun hpos ↦ hx.2 ⟨hx.1, hpos⟩
        simp [F, hnot] }
  refine ⟨hne, hray, hadv, fun ξ hξ ↦ ray_constancy_of_illumination hray hadv hξ, ?_⟩
  intro S_rec S_true ξ hy_neg
  apply illuminationError_eq_zero_of_shadow
  have hnot : ¬0 < (γ ξ) 1 := not_lt.mpr (by simpa [γ] using hy_neg.le)
  simp [F, hnot]

end Papers.arxiv_2510_16413
