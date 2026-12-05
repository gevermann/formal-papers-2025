module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, "On the invariant trajectories
   of lightlike paths near central potential singularities in semi-Riemannian manifolds of index
   2", arXiv:2511.16267, https://arxiv.org/abs/2511.16267. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Tangent

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Semi-Riemannian Submanifold Geometry (Section 2, Eq. 2.5)

Canonical formalization of Section 2 (first part of submanifold geometry: semi-Riemannian
isometric immersions, tangential and normal projections, smoothness of projections, local constant
frames, canonical second fundamental form, and the Gauss formula, Eq. 2.5) of Fatma Almaz's
manuscript *On the invariant trajectories of lightlike paths near central potential singularities
in semi-Riemannian manifolds of index 2* (`arXiv:2511.16267`).

All constructions are canonical from the Levi-Civita connections of `(M, g)` and `(M', g')`
using `CovariantDerivative.alongMap` and standard Lean axioms.

## Source correspondence

* `Special_Curves_in_Lightlike_Cone_5-Space.tex`
  (`arXiv:2511.16267`), Section 2, Eq. (2.5) (lines 274–291).

## Formalization notes

None on the source mathematics; canonical `TauCeti.Manifold` carriers
(`ContMDiffNondegenerateMetric`, `CovariantDerivative.alongMap`, `alongCurve`) are used directly
because `PaperLib.Geometry.PseudoRiemannian.{Submanifold,SubmanifoldExt,SubmanifoldCurvature}`
fail to compile on the base commit due to upstream
`SecondFundamentalForm`/`MeanCurvature`/`CurveBitension` breakages while `PaperLib/` is
add-only.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_16267

section SubmanifoldGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-! ### 1. Isometric Immersions, Projections, and Smoothness -/

/-- A smooth map `f : M → M'` is a *semi-Riemannian isometric immersion* from `(M, g)` into
`(M', g')` if `f` is `C^∞` and `g'_{f(x)}(df_x u, df_x v) = g_x(u, v)` for all `x, u, v`. -/
def IsSemiRiemannianIsometricImmersion
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (f : M → M') : Prop :=
  ContMDiff I I' ∞ f ∧
    ∀ (x : M) (u v : TangentSpace I x),
      g' (f x) (mfderiv I I' f x u) (mfderiv I I' f x v) = g x u v

/-- Definitional unfolding of `IsSemiRiemannianIsometricImmersion`. -/
theorem isSemiRiemannianIsometricImmersion_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (f : M → M') :
    IsSemiRiemannianIsometricImmersion g g' f =
      (ContMDiff I I' ∞ f ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g' (f x) (mfderiv I I' f x u) (mfderiv I I' f x v) = g x u v) := by rfl

/-- The differential `df_x` of a semi-Riemannian isometric immersion is injective. -/
theorem mfderiv_injective_of_isSemiRiemannianIsometricImmersion
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')} {f : M → M'}
    (hf : IsSemiRiemannianIsometricImmersion g g' f) (x : M) :
    Function.Injective (mfderiv I I' f x) := by
  intro u₁ u₂ heq; apply sub_eq_zero.mp; refine (g.nondegenerate x).1 (u₁ - u₂) fun v ↦ ?_
  change g x (u₁ - u₂) v = 0
  rw [← hf.2 x (u₁ - u₂) v, map_sub, heq, sub_self, map_zero, zero_apply]

/-- Normal space `T_x^⊥ M = {w ∈ T_{f(x)} M' | ∀ u ∈ T_x M, g'_{f(x)}(w, df_x u) = 0}`. -/
def normalSpaceAt (I : ModelWithCorners ℝ E H) (f : M → M')
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (x : M) :
    Submodule ℝ (TangentSpace I' (f x)) where
  carrier := {w | ∀ u : TangentSpace I x, g' (f x) w (mfderiv I I' f x u) = 0}
  zero_mem' u := by simp
  add_mem' h₁ h₂ u := by
    change g' (f x) (_ + _) _ = 0; rw [map_add, add_apply, h₁ u, h₂ u, add_zero]
  smul_mem' c _ hw u := by
    change g' (f x) (c • _) _ = 0; rw [map_smul, smul_apply, smul_eq_mul, hw u, mul_zero]

/-- Membership characterization in `normalSpaceAt I f g' x`. -/
@[simp, grind =]
theorem mem_normalSpaceAt_iff (I : ModelWithCorners ℝ E H) (f : M → M')
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (x : M)
    (w : TangentSpace I' (f x)) :
    w ∈ normalSpaceAt I f g' x ↔ ∀ u : TangentSpace I x, g' (f x) w (mfderiv I I' f x u) = 0 :=
  Iff.rfl

variable [FiniteDimensional ℝ E]
  {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}

section ProjExplicit
variable (f) (g) (g')

/-- Canonical orthogonal projection `T_{f(x)} M' →ₗ[ℝ] T_x M` via `g.sharp x`. -/
def tangentialProj (x : M) : TangentSpace I' (f x) →ₗ[ℝ] TangentSpace I x where
  toFun w := g.sharp x ((g' (f x) w).comp (mfderiv I I' f x))
  map_add' _ _ := by rw [← map_add]; congr 1; ext u; simp
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext u; simp

/-- Pointwise evaluation of `tangentialProj`. -/
theorem tangentialProj_apply (x : M) (w : TangentSpace I' (f x)) :
    tangentialProj f g g' x w = g.sharp x ((g' (f x) w).comp (mfderiv I I' f x)) := by rfl

/-- `g_x(tangentialProj(w), u) = g'_{f(x)}(w, df_x u)`. -/
theorem inner_tangentialProj_eq (x : M) (w : TangentSpace I' (f x)) (u : TangentSpace I x) :
    g x (tangentialProj f g g' x w) u = g' (f x) w (mfderiv I I' f x u) := by
  rw [tangentialProj_apply, g.apply_sharp_apply]; rfl

/-- Canonical normal projection `T_{f(x)} M' →ₗ[ℝ] T_{f(x)} M'` onto `normalSpaceAt I f g' x`. -/
def normalProj (x : M) : TangentSpace I' (f x) →ₗ[ℝ] TangentSpace I' (f x) where
  toFun w := w - mfderiv I I' f x (tangentialProj f g g' x w)
  map_add' _ _ := by simp [map_add]; abel
  map_smul' _ _ := by simp [map_smul, smul_sub]

/-- Pointwise evaluation of `normalProj`. -/
theorem normalProj_apply (x : M) (w : TangentSpace I' (f x)) :
    normalProj f g g' x w = w - mfderiv I I' f x (tangentialProj f g g' x w) := by rfl

/-- Orthogonal decomposition `df_x(tangentialProj w) + normalProj w = w`. -/
theorem mfderiv_tangentialProj_add_normalProj (x : M) (w : TangentSpace I' (f x)) :
    mfderiv I I' f x (tangentialProj f g g' x w) + normalProj f g g' x w = w := by
  rw [normalProj_apply, add_sub_cancel]

/-- `tangentialProj` vanishes on normal vectors. -/
theorem tangentialProj_of_mem_normalSpaceAt (x : M) {ξ : TangentSpace I' (f x)}
    (hξ : ξ ∈ normalSpaceAt I f g' x) : tangentialProj f g g' x ξ = 0 := by
  refine (g.nondegenerate x).1 _ fun u ↦ ?_
  change g x (tangentialProj f g g' x ξ) u = 0; rw [inner_tangentialProj_eq, hξ u]

/-- `normalProj` acts as the identity on normal vectors. -/
theorem normalProj_of_mem_normalSpaceAt (x : M) {ξ : TangentSpace I' (f x)}
    (hξ : ξ ∈ normalSpaceAt I f g' x) : normalProj f g g' x ξ = ξ := by
  rw [normalProj_apply, tangentialProj_of_mem_normalSpaceAt f g g' x hξ, map_zero, sub_zero]

/-- Pairing `normalProj w` with any normal vector `η` equals pairing `w` with `η`. -/
theorem inner_normalProj_eq_of_mem_normalSpaceAt (x : M) (w : TangentSpace I' (f x))
    {η : TangentSpace I' (f x)} (hη : η ∈ normalSpaceAt I f g' x) :
    g' (f x) (normalProj f g g' x w) η = g' (f x) w η := by
  rw [normalProj_apply, map_sub, sub_apply,
    g'.apply_comm (f x) (mfderiv I I' f x (tangentialProj f g g' x w)) η, hη _, sub_zero]

end ProjExplicit

/-- `tangentialProj` is a left inverse to `mfderiv I I' f x` for an isometric immersion. -/
theorem tangentialProj_mfderiv (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) (v : TangentSpace I x) : tangentialProj f g g' x (mfderiv I I' f x v) = v := by
  apply sub_eq_zero.mp; refine (g.nondegenerate x).1 _ fun u ↦ ?_
  change g x (tangentialProj f g g' x (mfderiv I I' f x v) - v) u = 0
  rw [map_sub, sub_apply, inner_tangentialProj_eq, hf.2 x v u, sub_self]

/-- `normalProj` lands in `normalSpaceAt I f g' x`. -/
theorem normalProj_mem_normalSpaceAt (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) (w : TangentSpace I' (f x)) : normalProj f g g' x w ∈ normalSpaceAt I f g' x := by
  intro u; rw [normalProj_apply, map_sub, sub_apply, hf.2 x _ u, inner_tangentialProj_eq, sub_self]

/-- `normalProj` vanishes on tangential vectors `df_x v`. -/
theorem normalProj_mfderiv (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) (v : TangentSpace I x) : normalProj f g g' x (mfderiv I I' f x v) = 0 := by
  rw [normalProj_apply, tangentialProj_mfderiv hf x v, sub_self]

/-- Direct-sum splitting `T_{f(x)} M' = im(df_x) ⊕ T_x^⊥ M`. -/
theorem isCompl_range_mfderiv_normalSpaceAt (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) :
    IsCompl (LinearMap.range (mfderiv I I' f x).toLinearMap) (normalSpaceAt I f g' x) := by
  rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; intro w ⟨⟨v, hv⟩, hw⟩; rw [Submodule.mem_bot, ← hv]
    have h0 := tangentialProj_of_mem_normalSpaceAt f g g' x (hv ▸ hw)
    dsimp only [ContinuousLinearMap.coe_coe] at h0; rw [tangentialProj_mfderiv hf x v] at h0
    simp [h0]
  · rw [codisjoint_iff, eq_top_iff]; intro w _
    rw [← mfderiv_tangentialProj_add_normalProj f g g' x w]
    exact Submodule.add_mem_sup ⟨tangentialProj f g g' x w, rfl⟩
      (normalProj_mem_normalSpaceAt hf x w)

section SmoothProj

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {JN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

omit [FiniteDimensional ℝ E] in
/-- Difference of two `C^∞` ambient sections along `ψ` is `C^∞`. -/
theorem contMDiffAt_sub_section {ψ : N → M'} {Z₁ Z₂ : ∀ y : N, TangentSpace I' (ψ y)}
    {y₀ : N}
    (hZ₁ : ContMDiffAt JN (I'.prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' (ψ y) (Z₁ y)) y₀)
    (hZ₂ : ContMDiffAt JN (I'.prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' (ψ y) (Z₂ y)) y₀) :
    ContMDiffAt JN (I'.prod 𝓘(ℝ, E')) ∞
      (fun y ↦ TotalSpace.mk' E' (ψ y) (Z₁ y - Z₂ y)) y₀ := by
  let e' := trivializationAt E' (TangentSpace I') (ψ y₀)
  have hy₀ : ψ y₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h1 := (e'.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E' (ψ y) (Z₁ y))
    ((e'.coe_mem_source).2 hy₀)).mp hZ₁
  have h2 := (e'.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E' (ψ y) (Z₂ y))
    ((e'.coe_mem_source).2 hy₀)).mp hZ₂
  rw [e'.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E' (ψ y) (Z₁ y - Z₂ y))
    ((e'.coe_mem_source).2 hy₀)]
  refine ⟨h1.1, (h1.2.sub h2.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [h1.1.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hy₀)] with y hy
  simp only [← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, map_sub]

omit [FiniteDimensional ℝ E] in
/-- Metric pairing `g'_{ψ(y)}(Z₁(y), Z₂(y))` of two `C^∞` ambient sections along `ψ` is `C^∞`. -/
theorem contMDiffAt_metric_apply_along {ψ : N → M'}
    {Z₁ Z₂ : ∀ y : N, TangentSpace I' (ψ y)} {y₀ : N}
    (hZ₁ : ContMDiffAt JN (I'.prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' (ψ y) (Z₁ y)) y₀)
    (hZ₂ : ContMDiffAt JN (I'.prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' (ψ y) (Z₂ y)) y₀) :
    ContMDiffAt JN 𝓘(ℝ) ∞ (fun y ↦ g' (ψ y) (Z₁ y) (Z₂ y)) y₀ := by
  let e' := trivializationAt E' (TangentSpace I') (ψ y₀)
  have hy₀ : ψ y₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h1 := (e'.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E' (ψ y) (Z₁ y))
    ((e'.coe_mem_source).2 hy₀)).mp hZ₁
  have h2 := (e'.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E' (ψ y) (Z₂ y))
    ((e'.coe_mem_source).2 hy₀)).mp hZ₂
  refine (((g'.contMDiffAt_inCoordinates (ψ y₀) hy₀).comp y₀ h1.1).clm_apply h1.2 |>.clm_apply
    h2.2).congr_of_eventuallyEq ?_
  filter_upwards [h1.1.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hy₀)] with y hy
  dsimp only [Function.comp_apply]; rw [g'.inCoordinates_apply (ψ y₀) hy]
  change g' (ψ y) (Z₁ y) (Z₂ y) = g' (ψ y)
    (e'.symm (ψ y) (e' (TotalSpace.mk' E' (ψ y) (Z₁ y))).2)
    (e'.symm (ψ y) (e' (TotalSpace.mk' E' (ψ y) (Z₂ y))).2)
  simp only [← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
    ← e'.symmL_apply (R := ℝ) hy, e'.symmL_continuousLinearMapAt (R := ℝ) hy]

/-- Sharp map `g.sharp (φ y) (Φ y)` is `C^∞` when pairings with a local frame are `C^∞`. -/
theorem contMDiffAt_sharp_of_basis_pairing
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : N → M} {y₀ : N}
    (hφ : ContMDiffAt JN I ∞ φ y₀) {Φ : ∀ y : N, TangentSpace I (φ y) →ₗ[ℝ] ℝ}
    (hΦ : ∀ i : Fin (Module.finrank ℝ E), ContMDiffAt JN 𝓘(ℝ) ∞
      (fun y ↦ Φ y ((trivializationAt E (TangentSpace I) (φ y₀)).localFrame
        (Module.finBasis ℝ E) i (φ y))) y₀) :
    ContMDiffAt JN (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (φ y) (g.sharp (φ y) (Φ y))) y₀ := by
  let x₀ := φ y₀; let e := trivializationAt E (TangentSpace I) x₀; let b := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [e.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E (φ y) (g.sharp (φ y) (Φ y)))
    ((e.coe_mem_source).2 hx₀)]
  refine ⟨hφ, ?_⟩
  let A : N → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ g.inCoordinates x₀ (φ y)
  let L : N → E →L[ℝ] ℝ := fun y ↦
    ∑ i, Φ y (e.localFrame (V := TangentSpace I) b i (φ y)) • (b.coord i).toContinuousLinearMap
  have hAinv := ((contDiffAt_id (𝕜 := ℝ) (n := ∞)).clm_inverse
    (ContinuousLinearMap.isInvertible_of_separatingLeft
      (g.nondegenerate_inCoordinates x₀ hx₀).1)).contMDiffAt.comp y₀
    ((g.contMDiffAt_inCoordinates x₀ hx₀).comp y₀ hφ)
  have hL : ContMDiffAt JN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ L y₀ :=
    ContMDiffAt.sum fun i _ ↦ (hΦ i).smul contMDiffAt_const
  refine (hAinv.clm_apply hL).congr_of_eventuallyEq ?_
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
  have hinv_y : (A y).IsInvertible :=
    ContinuousLinearMap.isInvertible_of_separatingLeft (g.nondegenerate_inCoordinates x₀ hy).1
  apply hinv_y.injective; dsimp only [Function.comp_apply, id_eq]; rw [hinv_y.self_apply_inverse]
  ext u; rw [show A y = g.inCoordinates x₀ (φ y) from rfl, g.inCoordinates_apply x₀ hy]
  change g (φ y) (e.symm (φ y) (e.continuousLinearMapAt ℝ (φ y) (g.sharp (φ y) (Φ y))))
      (e.symm (φ y) u) = L y u
  rw [← e.symmL_apply (R := ℝ) hy, e.symmL_continuousLinearMapAt (R := ℝ) hy, g.apply_sharp_apply]
  calc Φ y (e.symm (φ y) u)
      = Φ y (e.symmL ℝ (φ y) (∑ i, b.coord i u • b i)) := by
          rw [← e.symmL_apply (R := ℝ) hy]; simp only [Module.Basis.coord_apply, b.sum_repr]
    _ = ∑ i, Φ y (e.localFrame (V := TangentSpace I) b i (φ y)) * b.coord i u := by
          simp only [map_sum, map_smul, smul_eq_mul, mul_comm, symmL_basis_eq_localFrame b hy]
    _ = L y u := by simp [L]

/-- Smoothness of `tangentialProj` applied to a `C^∞` ambient section along any `C^∞` map `φ`. -/
theorem contMDiffOn_tangentialProj_along (hf : ContMDiff I I' ∞ f)
    {U : Set N} (hU : IsOpen U) {φ : N → M} (hφ : ContMDiffOn JN I ∞ φ U)
    {W : ∀ y : N, TangentSpace I' (f (φ y))}
    (hW : ContMDiffOn JN (I'.prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' (f (φ y)) (W y)) U) :
    ContMDiffOn JN (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (φ y) (tangentialProj f g g' (φ y) (W y))) U := by
  intro y₀ hy₀; refine ContMDiffAt.contMDiffWithinAt ?_
  have hφ_at := (hφ y₀ hy₀).contMDiffAt (hU.mem_nhds hy₀)
  simp_rw [tangentialProj_apply]
  refine contMDiffAt_sharp_of_basis_pairing g hφ_at fun i ↦ ?_
  let e := trivializationAt E (TangentSpace I) (φ y₀)
  have hfr : ContMDiffAt JN I.tangent ∞ (fun y ↦ TotalSpace.mk' E (φ y)
      (e.localFrame (V := TangentSpace I) (Module.finBasis ℝ E) i (φ y))) y₀ :=
    ((e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) i).contMDiffAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))).comp y₀ hφ_at
  exact contMDiffAt_metric_apply_along (g' := g') ((hW y₀ hy₀).contMDiffAt (hU.mem_nhds hy₀))
    ((hf.contMDiffAt.contMDiffAt_tangentMap (X := TotalSpace.mk' E (φ y₀) _) le_rfl).comp y₀ hfr)

/-- Smoothness of `normalProj` applied to a `C^∞` ambient section along any `C^∞` map `φ`. -/
theorem contMDiffOn_normalProj_along (hf : ContMDiff I I' ∞ f)
    {U : Set N} (hU : IsOpen U) {φ : N → M} (hφ : ContMDiffOn JN I ∞ φ U)
    {W : ∀ y : N, TangentSpace I' (f (φ y))}
    (hW : ContMDiffOn JN (I'.prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' (f (φ y)) (W y)) U) :
    ContMDiffOn JN (I'.prod 𝓘(ℝ, E')) ∞
      (fun y ↦ TotalSpace.mk' E' (f (φ y)) (normalProj f g g' (φ y) (W y))) U := by
  have htan := contMDiffOn_tangentialProj_along (g := g) (g' := g') hf hU hφ hW
  intro y₀ hy₀; refine ContMDiffAt.contMDiffWithinAt ?_
  simp_rw [normalProj_apply]
  exact contMDiffAt_sub_section ((hW y₀ hy₀).contMDiffAt (hU.mem_nhds hy₀))
    ((hf.contMDiffAt.contMDiffAt_tangentMap (X := TotalSpace.mk' E (φ y₀) _) le_rfl).comp y₀
      ((htan y₀ hy₀).contMDiffAt (hU.mem_nhds hy₀)))

end SmoothProj

/-- Smoothness of `tangentialProj` on an open set `U ⊆ M`. -/
theorem contMDiffOn_tangentialProj (hf : ContMDiff I I' ∞ f) {U : Set M} (hU : IsOpen U)
    {W : ∀ x : M, TangentSpace I' (f x)}
    (hW : ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞ (fun x ↦ TotalSpace.mk' E' (f x) (W x)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (tangentialProj f g g' x (W x))) U :=
  contMDiffOn_tangentialProj_along hf hU contMDiffOn_id hW

/-- Smoothness of `normalProj` on an open set `U ⊆ M`. -/
theorem contMDiffOn_normalProj (hf : ContMDiff I I' ∞ f) {U : Set M} (hU : IsOpen U)
    {W : ∀ x : M, TangentSpace I' (f x)}
    (hW : ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞ (fun x ↦ TotalSpace.mk' E' (f x) (W x)) U) :
    ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E' (f x) (normalProj f g g' x (W x))) U :=
  contMDiffOn_normalProj_along hf hU contMDiffOn_id hW

/-! ### 2. Local Constant Frames, Canonical Second Fundamental Form, and Gauss Formula -/

variable [FiniteDimensional ℝ E']

/-- Local constant-in-chart extension of a tangent vector `v : T_x M` around `x`. -/
def localConstField (x : M) (v : TangentSpace I x) (y : M) : TangentSpace I y :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ y
    ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v)

omit [FiniteDimensional ℝ E] in
/-- `localConstField x v` evaluates to `v` at `x`. -/
@[simp]
theorem localConstField_self (x : M) (v : TangentSpace I x) :
    localConstField (I := I) x v x = v :=
  (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x) v

omit [FiniteDimensional ℝ E] in
/-- Additivity of `localConstField x` in `v`. -/
theorem localConstField_add (x : M) (v₁ v₂ : TangentSpace I x) (y : M) :
    localConstField (I := I) x (v₁ + v₂) y =
      localConstField (I := I) x v₁ y + localConstField (I := I) x v₂ y := by
  simp only [localConstField, map_add]

omit [FiniteDimensional ℝ E] in
/-- Scalar homogeneity of `localConstField x` in `v`. -/
theorem localConstField_smul (x : M) (c : ℝ) (v : TangentSpace I x) (y : M) :
    localConstField (I := I) x (c • v) y = c • localConstField (I := I) x v y := by
  simp only [localConstField, map_smul]

omit [FiniteDimensional ℝ E] in
/-- `localConstField x v` is `C^∞` on `(trivializationAt E (TangentSpace I) x).baseSet`. -/
theorem contMDiffOn_localConstField (x : M) (v : TangentSpace I x) :
    ContMDiffOn I I.tangent ∞ (T% (localConstField (I := I) x v))
      (trivializationAt E (TangentSpace I) x).baseSet := by
  let e := trivializationAt E (TangentSpace I) x
  intro y hy; refine ContMDiffAt.contMDiffWithinAt ?_
  rw [e.contMDiffAt_iff (f := T% (localConstField (I := I) x v)) ((e.coe_mem_source).2 hy)]
  refine ⟨contMDiffAt_id,
    (contMDiffAt_const (c := e.continuousLinearMapAt ℝ x v)).congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, localConstField,
    e.continuousLinearMapAt_symmL hz]

omit [FiniteDimensional ℝ E] in
/-- `localConstField x v` is manifold differentiable at `x`. -/
theorem mdiffAt_localConstField (x : M) (v : TangentSpace I x) :
    MDiffAt (T% (localConstField (I := I) x v)) x :=
  ((contMDiffOn_localConstField x v).contMDiffAt
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _))).mdifferentiableAt (by simp)

private def basisVec (x : M) (i : Fin (Module.finrank ℝ E)) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ x (Module.finBasis ℝ E i)

private def basisField (x : M) (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  localConstField (I := I) x (basisVec (I := I) x i) y

private def fieldCoord (x : M) (Y : ∀ y : M, TangentSpace I y)
    (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ :=
  (Module.finBasis ℝ E).coord i
    ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y (Y y))

private def curveCoord (γ : ℝ → M) (V : ∀ r : ℝ, TangentSpace I (γ r)) (t : ℝ)
    (i : Fin (Module.finrank ℝ E)) (r : ℝ) : ℝ :=
  (Module.finBasis ℝ E).coord i (sectionCoord ℝ (F := E) γ V (γ t) r)

private lemma basisField_self (x : M) (i : Fin (Module.finrank ℝ E)) :
    basisField (I := I) x i x = basisVec (I := I) x i := localConstField_self x _

private lemma contMDiffOn_basisField (x : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I I.tangent ∞ (T% (basisField (I := I) x i))
      (trivializationAt E (TangentSpace I) x).baseSet := contMDiffOn_localConstField x _

private lemma mdiffAt_basisField (x : M) (i : Fin (Module.finrank ℝ E)) :
    MDiffAt (T% (basisField (I := I) x i)) x := mdiffAt_localConstField x _

private lemma mdiffAt_fieldCoord {Y : ∀ y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ) (fieldCoord (I := I) x Y i) x := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hY_t := ((e.mdifferentiableAt_totalSpace_iff I (f := T% Y)
    ((e.coe_mem_source).2 hx)).mp hY).2
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet := e.open_baseSet.mem_nhds hx
  exact ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.mdifferentiableAt.comp x
    (hY_t.congr_of_eventuallyEq (hmem.mono fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ hy _))

private lemma diffAt_curveCoord {γ : ℝ → M} {V : ∀ r : ℝ, TangentSpace I (γ r)} {t : ℝ}
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ (curveCoord (I := I) γ V t i) t :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.differentiableAt.comp t hV

private lemma bilinear_sum_expand {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι] (T : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (e₁ e₂ : ι → V) (c d : ι → ℝ) :
    T (∑ i, c i • e₁ i) (∑ j, d j • e₂ j) = ∑ i, ∑ j, (c i * d j) • T (e₁ i) (e₂ j) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_comm]

private lemma bilinear_leibniz_cancel {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι] (T : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (e wX wY : ι → V) (P : ι → ι → W) (c c' d d' : ι → ℝ) :
    (∑ i, ∑ j, ((c' i * d j + c i * d' j) • T (e i) (e j) + (c i * d j) • P i j)) -
      T (∑ i, (c' i • e i + c i • wX i)) (∑ j, d j • e j) -
      T (∑ i, c i • e i) (∑ j, (d' j • e j + d j • wY j)) =
      ∑ i, ∑ j, (c i * d j) • (P i j - T (wX i) (e j) - T (e i) (wY j)) := by
  have h1 : T (∑ i, (c' i • e i + c i • wX i)) (∑ j, d j • e j) =
      ∑ i, ∑ j, ((c' i * d j) • T (e i) (e j) + (c i * d j) • T (wX i) (e j)) := by
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_add, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (d j) (c' i), mul_comm (d j) (c i)]
  have h2 : T (∑ i, c i • e i) (∑ j, (d' j • e j + d j • wY j)) =
      ∑ i, ∑ j, ((c i * d' j) • T (e i) (e j) + (c i * d j) • T (e i) (wY j)) := by
    simp only [map_sum, LinearMap.sum_apply, map_add, map_smul,
      LinearMap.smul_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    module
  rw [h1, h2]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_smul, smul_sub]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Pushforward `y ↦ df_y(Y y)` of a differentiable vector field is differentiable. -/
theorem mdiffAt_mfderiv_apply (hf : ContMDiff I I' ∞ f)
    {Y : ∀ y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (mfderiv I I' f y (Y y))) x :=
  ((hf.contMDiffAt.contMDiffAt_tangentMap (X := TotalSpace.mk' E x _)
    (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞)).mdifferentiableAt (by simp)).comp x hY

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Scalar multiple `y ↦ c(y) • Z(y)` of a differentiable pullback section is differentiable. -/
theorem mdiffAt_smul_pullback {c : M → ℝ} {Z : ∀ y : M, TangentSpace I' (f y)} {x : M}
    (hc : MDifferentiableAt I 𝓘(ℝ) c x)
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (Z y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (c y • Z y)) x := by
  let e' := trivializationAt E' (TangentSpace I') (f x)
  have hx' : f x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hZ_t := (e'.mdifferentiableAt_totalSpace_iff I'
    (f := fun y ↦ TotalSpace.mk' E' (f y) (Z y)) ((e'.coe_mem_source).2 hx')).mp hZ
  rw [e'.mdifferentiableAt_totalSpace_iff I'
    (f := fun y ↦ TotalSpace.mk' E' (f y) (c y • Z y)) ((e'.coe_mem_source).2 hx')]
  refine ⟨hZ_t.1, (hc.smul hZ_t.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [hZ_t.1.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx')] with y hy
  change (e' (TotalSpace.mk' E' (f y) (c y • Z y))).2 =
    c y • (e' (TotalSpace.mk' E' (f y) (Z y))).2
  rw [← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
    ← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, map_smul]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Finite sum `y ↦ ∑ i ∈ A, Z i y` of differentiable pullback sections is differentiable. -/
theorem mdiffAt_sum_pullback {ι : Type*} (A : Finset ι)
    (Z : ι → ∀ y : M, TangentSpace I' (f y)) {x : M} (hf : MDifferentiableAt I I' f x)
    (hZ : ∀ i ∈ A, MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (Z i y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (∑ i ∈ A, Z i y)) x := by
  classical
  let e' := trivializationAt E' (TangentSpace I') (f x)
  have hx : f x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [e'.mdifferentiableAt_totalSpace_iff I'
    (f := fun y ↦ TotalSpace.mk' E' (f y) (∑ i ∈ A, Z i y)) ((e'.coe_mem_source).2 hx)]
  have hsum : MDifferentiableAt I 𝓘(ℝ, E')
      (fun y ↦ ∑ i ∈ A, (e' (TotalSpace.mk' E' (f y) (Z i y))).2) x := by
    induction A using Finset.induction_on with
    | empty => simpa using mdifferentiableAt_const
    | @insert k s' hks' ih =>
      simp only [Finset.sum_insert hks']
      exact ((e'.mdifferentiableAt_totalSpace_iff I'
        (f := fun y ↦ TotalSpace.mk' E' (f y) (Z k y)) ((e'.coe_mem_source).2 hx)).mp
        (hZ k (Finset.mem_insert_self k s'))).2.add
        (ih fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj))
  refine ⟨hf, hsum.congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx)] with y hy
  simp only [← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, map_sum]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Coordinate differentiability of a pullback section differentiable into the total space. -/
theorem mdiffAt_sectionCoord_of_mdiffAt {Z : ∀ y : M, TangentSpace I' (f y)} {x : M}
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (Z y)) x) :
    MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') f Z (f x)) x :=
  mdifferentiableAt_sectionCoord f Z hZ
    (FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (f x))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- Agreement between covariant differentiation along `f ∘ γ` of a pulled-back section `Z ∘ γ`
and `CovariantDerivative.alongMap` in the direction `curveVelocity I γ t`. -/
theorem alongCurve_comp_eq_alongMap
    (cov' : CovariantDerivative I' E' (fun z : M' ↦ TangentSpace I' z))
    {Z : ∀ x : M, TangentSpace I' (f x)} {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (Z y)) (γ t)) :
    alongCurve cov' (f ∘ γ) (fun r ↦ Z (γ r)) t =
      cov'.alongMap I f Z (γ t) (curveVelocity I γ t) :=
  (alongMap_curveVelocity f cov' Z hγ hZ).symm

/-- Torsion-free symmetry identity for `CovariantDerivative.alongMap` on pushforwards
`df(X), df(Y)`: `(f^* ∇̃)_{X_x}(df(Y)) - (f^* ∇̃)_{Y_x}(df(X)) = df_x([X, Y]_x)`. -/
theorem alongMap_mfderiv_sub_swap_eq_mlieBracket
    {cov' : CovariantDerivative I' E' (fun z : M' ↦ TangentSpace I' z)}
    (htf : cov'.IsTorsionFree) {X Y : ∀ y : M, TangentSpace I y} {x : M}
    (hf : ContMDiffAt I I' 2 f x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov'.alongMap I f (fun y ↦ mfderiv I I' f y (Y y)) x (X x) -
      cov'.alongMap I f (fun y ↦ mfderiv I I' f y (X y)) x (Y x) =
      mfderiv I I' f x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I' (minSmoothness ℝ 2) M' := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let e' := trivializationAt E' (TangentSpace I') (f x)
  let b' := Module.finBasis ℝ E'
  let φ : M → E' := extChartAt I' (f x) ∘ f
  have hφ : ContMDiffAt I 𝓘(ℝ, E') 2 φ x :=
    (contMDiffAt_extChartAt (I := I') (x := f x)).comp x hf
  have hfev : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I' f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf).mono fun y hy ↦
      hy.mdifferentiableAt (by simp)
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt H' (f x)).source :=
    hf.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H' (f x))
  have hcoord (W : ∀ y : M, TangentSpace I y) :
      sectionCoord ℝ (F := E') f (fun y ↦ mfderiv I I' f y (W y)) (f x) =ᶠ[𝓝 x]
        fun y ↦ mvfderiv I φ y (W y) := by
    filter_upwards [hfev, hsrc] with y hfy hsy
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_trivializationAt hsy,
      mvfderiv_apply_eq_mfderiv_apply]
    have hcomp := mfderiv_comp (I := I) (I' := I') (I'' := 𝓘(ℝ, E')) y
      (mdifferentiableAt_extChartAt (I := I') (x := f x) (y := f y) hsy) hfy
    exact (DFunLike.congr_fun hcomp (W y)).symm
  have hchris_eq :
      christoffelForm b' (cov'.isCovariantDerivativeOn (s := e'.baseSet)) (f x)
          (mfderiv I I' f x (Y x)) (mfderiv I I' f x (X x)) =
        christoffelForm b' (cov'.isCovariantDerivativeOn (s := e'.baseSet)) (f x)
          (mfderiv I I' f x (X x)) (mfderiv I I' f x (Y x)) := by
    have hx' : f x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    have hcm (u v : E') :
        christoffelForm b' (cov'.isCovariantDerivativeOn (s := e'.baseSet)) (f x)
            (e'.symmL ℝ (f x) u) (e'.symmL ℝ (f x) v) =
          christoffelMap b' (cov'.isCovariantDerivativeOn (s := e'.baseSet)) (f x) u v := by
      rw [christoffelMap_apply, continuousLinearMapAt_trivializationAt_self]
    have h1 := hcm (e'.continuousLinearMapAt ℝ (f x) (mfderiv I I' f x (Y x)))
      (e'.continuousLinearMapAt ℝ (f x) (mfderiv I I' f x (X x)))
    have h2 := hcm (e'.continuousLinearMapAt ℝ (f x) (mfderiv I I' f x (X x)))
      (e'.continuousLinearMapAt ℝ (f x) (mfderiv I I' f x (Y x)))
    rw [e'.symmL_continuousLinearMapAt hx', e'.symmL_continuousLinearMapAt hx'] at h1 h2
    exact (h1.trans (christoffelMap_comm htf b' (f x) (mem_extChartAt_source (f x)) _ _)).trans
      h2.symm
  have hbase : mvfderiv I φ x (mlieBracket I X Y x) = mfderiv I I' f x (mlieBracket I X Y x) := by
    rw [mvfderiv_comp_apply x (mdifferentiableAt_extChartAt (mem_chart_source H' (f x)))
      (hf.mdifferentiableAt (by simp))]
    exact TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl _
  rw [alongMap_apply, alongMap_apply, (hcoord Y).mvfderiv_eq, (hcoord X).mvfderiv_eq]
  change e'.symmL ℝ (f x) (mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x (X x)) +
      christoffelForm b' (cov'.isCovariantDerivativeOn (s := e'.baseSet)) (f x)
        (mfderiv I I' f x (Y x)) (mfderiv I I' f x (X x)) -
      (e'.symmL ℝ (f x) (mvfderiv I (fun y ↦ mvfderiv I φ y (X y)) x (Y x)) +
        christoffelForm b' (cov'.isCovariantDerivativeOn (s := e'.baseSet)) (f x)
          (mfderiv I I' f x (X x)) (mfderiv I I' f x (Y x))) = _
  rw [hchris_eq, add_sub_add_right_eq_sub, ← map_sub,
    ← mvfderiv_mlieBracket hφ (by rw [minSmoothness_of_isRCLikeNormedField]) hX hY,
    symmL_trivializationAt_self, hbase]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- Metric compatibility Leibniz rule along a map for the Levi-Civita connection:
`v(g'(f(·))(Z₁, Z₂)) = g'(f x)((f^* ∇̃)_v Z₁, Z₂ x) + g'(f x)(Z₁ x, (f^* ∇̃)_v Z₂)`. -/
theorem mvfderiv_apply_alongMap_eq
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    {Z₁ Z₂ : ∀ y : M, TangentSpace I' (f y)} {x : M}
    (hZ₁ : MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (Z₁ y)) x)
    (hZ₂ : MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (Z₂ y)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g' (f y) (Z₁ y) (Z₂ y)) x v =
      g' (f x) (g'.leviCivitaConnection.alongMap I f Z₁ x v) (Z₂ x) +
        g' (f x) (Z₁ x) (g'.leviCivitaConnection.alongMap I f Z₂ x v) := by
  let e' := trivializationAt E' (TangentSpace I') (f x)
  let b' := Module.finBasis ℝ E'
  have hx' : f x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hf : MDifferentiableAt I I' f x := ((mdifferentiableAt_totalSpace I' _).mp hZ₁).1
  let F : Fin (Module.finrank ℝ E') → ∀ z : M', TangentSpace I' z :=
    fun i ↦ e'.localFrame (V := TangentSpace I') b' i
  have hF_md : ∀ i, MDiffAt (T% (F i)) (f x) := fun i ↦
    ((e'.contMDiffOn_localFrame_baseSet ∞ b' i).contMDiffAt
      (e'.open_baseSet.mem_nhds hx')).mdifferentiableAt (by simp)
  have hF_coord : ∀ i, MDifferentiableAt I 𝓘(ℝ, E')
      (sectionCoord ℝ (F := E') f (fun y ↦ F i (f y)) (f x)) x := fun i ↦
    mdiffAt_sectionCoord_of_mdiffAt ((hF_md i).comp x hf)
  let c₁ : Fin (Module.finrank ℝ E') → M → ℝ :=
    fun i y ↦ b'.coord i (sectionCoord ℝ (F := E') f Z₁ (f x) y)
  let c₂ : Fin (Module.finrank ℝ E') → M → ℝ :=
    fun j y ↦ b'.coord j (sectionCoord ℝ (F := E') f Z₂ (f x) y)
  have hc₁ : ∀ i, MDifferentiableAt I 𝓘(ℝ) (c₁ i) x := fun i ↦
    (b'.coord i).toContinuousLinearMap.mdifferentiableAt.comp x
      (mdiffAt_sectionCoord_of_mdiffAt hZ₁)
  have hc₂ : ∀ j, MDifferentiableAt I 𝓘(ℝ) (c₂ j) x := fun j ↦
    (b'.coord j).toContinuousLinearMap.mdifferentiableAt.comp x
      (mdiffAt_sectionCoord_of_mdiffAt hZ₂)
  have hbase_ev : ∀ᶠ y in 𝓝 x, f y ∈ e'.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx')
  have hZ₁_ev : ∀ᶠ y in 𝓝 x, Z₁ y = ∑ i, c₁ i y • F i (f y) := by
    filter_upwards [hbase_ev] with y hy
    calc Z₁ y = e'.symmL ℝ (f y) (sectionCoord ℝ (F := E') f Z₁ (f x) y) :=
          (symmL_sectionCoord f Z₁ (f x) y hy).symm
      _ = e'.symmL ℝ (f y) (∑ i, c₁ i y • b' i) := by
          simp only [c₁, Module.Basis.coord_apply, b'.sum_repr]
      _ = ∑ i, c₁ i y • F i (f y) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, symmL_basis_eq_localFrame b' hy]
  have hZ₂_ev : ∀ᶠ y in 𝓝 x, Z₂ y = ∑ j, c₂ j y • F j (f y) := by
    filter_upwards [hbase_ev] with y hy
    calc Z₂ y = e'.symmL ℝ (f y) (sectionCoord ℝ (F := E') f Z₂ (f x) y) :=
          (symmL_sectionCoord f Z₂ (f x) y hy).symm
      _ = e'.symmL ℝ (f y) (∑ j, c₂ j y • b' j) := by
          simp only [c₂, Module.Basis.coord_apply, b'.sum_repr]
      _ = ∑ j, c₂ j y • F j (f y) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, symmL_basis_eq_localFrame b' hy]
  have hpair_ev : (fun y ↦ g' (f y) (Z₁ y) (Z₂ y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, (c₁ i y * c₂ j y) * g' (f y) (F i (f y)) (F j (f y)) := by
    filter_upwards [hZ₁_ev, hZ₂_ev] with y h1 h2
    rw [h1, h2]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hgF_md : ∀ i j, MDifferentiableAt I' 𝓘(ℝ) (fun z ↦ g' z (F i z) (F j z)) (f x) :=
    fun i j ↦ (contMDiffAt_metric_apply_along (g' := g')
      ((e'.contMDiffOn_localFrame_baseSet ∞ b' i).contMDiffAt (e'.open_baseSet.mem_nhds hx'))
      ((e'.contMDiffOn_localFrame_baseSet ∞ b' j).contMDiffAt
        (e'.open_baseSet.mem_nhds hx'))).mdifferentiableAt (by simp)
  have hterm_md : ∀ i j, MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ (c₁ i y * c₂ j y) * g' (f y) (F i (f y)) (F j (f y))) x := fun i j ↦
    ((hc₁ i).mul (hc₂ j)).mul ((hgF_md i j).comp x hf)
  have hmc := g'.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hLHS : mvfderiv I (fun y ↦ g' (f y) (Z₁ y) (Z₂ y)) x v =
      ∑ i, ∑ j, ((mvfderiv I (c₁ i) x v * c₂ j x + c₁ i x * mvfderiv I (c₂ j) x v) *
          g' (f x) (F i (f x)) (F j (f x)) +
        (c₁ i x * c₂ j x) *
          (g' (f x) (g'.leviCivitaConnection (F i) (f x) (mfderiv I I' f x v)) (F j (f x)) +
           g' (f x) (F i (f x)) (g'.leviCivitaConnection (F j) (f x) (mfderiv I I' f x v)))) := by
    rw [hpair_ev.mvfderiv_eq,
      TauCeti.mvfderiv_fun_sum
        (f := fun i y ↦ ∑ j, (c₁ i y * c₂ j y) * g' (f y) (F i (f y)) (F j (f y)))
        fun i _ ↦ by
          rw [← Finset.sum_fn]; exact MDifferentiableAt.sum fun j _ ↦ hterm_md i j,
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.mvfderiv_fun_sum
        (f := fun j y ↦ (c₁ i y * c₂ j y) * g' (f y) (F i (f y)) (F j (f y)))
        fun j _ ↦ hterm_md i j, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul := DFunLike.congr_fun
      (((hc₁ i).hasMFDerivAt.mul (hc₂ j).hasMFDerivAt).mul
        ((hgF_md i j).comp x hf).hasMFDerivAt).mfderiv v
    have hcomp : mvfderiv I ((fun z ↦ g' z (F i z) (F j z)) ∘ f) x v =
        g' (f x) (g'.leviCivitaConnection (F i) (f x) (mfderiv I I' f x v)) (F j (f x)) +
        g' (f x) (F i (f x)) (g'.leviCivitaConnection (F j) (f x) (mfderiv I I' f x v)) := by
      rw [mvfderiv_comp_apply x (hgF_md i j) hf]
      exact hmc.mvfderiv_eq (hF_md i) (hF_md j) (mfderiv I I' f x v)
    have hprod : mvfderiv I (fun y ↦ (c₁ i y * c₂ j y) * g' (f y) (F i (f y)) (F j (f y))) x v =
        (c₁ i x * c₂ j x) * mvfderiv I ((fun z ↦ g' z (F i z) (F j z)) ∘ f) x v +
        g' (f x) (F i (f x)) (F j (f x)) *
          (c₁ i x * mvfderiv I (c₂ j) x v + c₂ j x * mvfderiv I (c₁ i) x v) := by
      change mfderiv I 𝓘(ℝ) (c₁ i * c₂ j * ((fun z ↦ g' z (F i z) (F j z)) ∘ f)) x v = _
      rw [hmul]
      simp only [Pi.mul_apply, Function.comp_apply, mvfderiv_apply_eq_mfderiv_apply]
      rfl
    rw [hprod, hcomp]; ring
  have hDZ₁ : g'.leviCivitaConnection.alongMap I f Z₁ x v =
      ∑ i, (c₁ i x • g'.leviCivitaConnection (F i) (f x) (mfderiv I I' f x v) +
        mvfderiv I (c₁ i) x v • F i (f x)) := by
    rw [alongMap_congr _ _ _ hZ₁_ev, alongMap_fun_sum _ _ _ _ fun i _ ↦ by
      rw [sectionCoord_fun_smul]; exact (hc₁ i).smul (hF_coord i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alongMap_fun_smul _ _ _ _ (hc₁ i) (hF_coord i), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, alongMap_pullback _ _ hf (hF_md i),
      ContinuousLinearMap.comp_apply]
  have hDZ₂ : g'.leviCivitaConnection.alongMap I f Z₂ x v =
      ∑ j, (c₂ j x • g'.leviCivitaConnection (F j) (f x) (mfderiv I I' f x v) +
        mvfderiv I (c₂ j) x v • F j (f x)) := by
    rw [alongMap_congr _ _ _ hZ₂_ev, alongMap_fun_sum _ _ _ _ fun j _ ↦ by
      rw [sectionCoord_fun_smul]; exact (hc₂ j).smul (hF_coord j), sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alongMap_fun_smul _ _ _ _ (hc₂ j) (hF_coord j), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, alongMap_pullback _ _ hf (hF_md j),
      ContinuousLinearMap.comp_apply]
  rw [hLHS, hDZ₁, hDZ₂, hZ₁_ev.self_of_nhds, hZ₂_ev.self_of_nhds]
  simp only [map_sum, sum_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `x ↦ cov'.alongMap I f Z x (X x)` on an open set `U ⊆ M`. -/
theorem contMDiffOn_alongMap [T2Space M']
    (cov' : CovariantDerivative I' E' (fun z : M' ↦ TangentSpace I' z))
    [cov'.ContMDiffCovariantDerivative ∞]
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I I' ∞ f U)
    {Z : ∀ x : M, TangentSpace I' (f x)}
    (hZ : ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞ (fun x ↦ TotalSpace.mk' E' (f x) (Z x)) U)
    {X : ∀ x : M, TangentSpace I x} (hX : CMDiff[U] ∞ (T% X)) :
    ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E' (f x) (cov'.alongMap I f Z x (X x))) U := by
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e' := trivializationAt E' (TangentSpace I') (f x₀)
  let b' := Module.finBasis ℝ E'
  have hx₀' : f x₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hf_at : ContMDiffAt I I' ∞ f x₀ := (hf x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hZ_at : ContMDiffAt I (I'.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E' (f x) (Z x)) x₀ := (hZ x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hX_at : ContMDiffAt I I.tangent ∞ (T% X) x₀ := (hX x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  let U₀ : Set M := U ∩ f ⁻¹' e'.baseSet
  have hU₀ : IsOpen U₀ := hf.continuousOn.isOpen_inter_preimage hU e'.open_baseSet
  have hx₀U₀ : x₀ ∈ U₀ := ⟨hx₀, hx₀'⟩
  let F : Fin (Module.finrank ℝ E') → ∀ z : M', TangentSpace I' z :=
    fun i ↦ e'.localFrame (V := TangentSpace I') b' i
  let c : Fin (Module.finrank ℝ E') → M → ℝ :=
    fun i y ↦ b'.coord i (sectionCoord ℝ (F := E') f Z (f x₀) y)
  have hsc : ContMDiffAt I 𝓘(ℝ, E') ∞ (sectionCoord ℝ (F := E') f Z (f x₀)) x₀ := by
    have htriv := (e'.contMDiffAt_iff (f := fun x ↦ TotalSpace.mk' E' (f x) (Z x))
      ((e'.coe_mem_source).2 hx₀')).mp hZ_at
    refine htriv.2.congr_of_eventuallyEq ?_
    filter_upwards [hf_at.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx₀')] with y hy
    rw [sectionCoord_apply, e'.continuousLinearMapAt_apply_of_mem ℝ hy]
  have hc_sm : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (c i) x₀ := fun i ↦
    (b'.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp x₀ hsc
  have hc_on : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (c i) U₀ := by
    intro i y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hyZ := (hZ y hy.1).contMDiffAt (hU.mem_nhds hy.1)
    have hyf := (hf y hy.1).contMDiffAt (hU.mem_nhds hy.1)
    have htriv := (e'.contMDiffAt_iff (f := fun x ↦ TotalSpace.mk' E' (f x) (Z x))
      ((e'.coe_mem_source).2 hy.2)).mp hyZ
    refine (b'.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp y
      (htriv.2.congr_of_eventuallyEq ?_)
    filter_upwards [hyf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hy.2)] with z hz
    rw [sectionCoord_apply, e'.continuousLinearMapAt_apply_of_mem ℝ hz]
  have hcovOn : ContMDiffCovariantDerivativeOn E' ∞ cov'.toFun e'.baseSet :=
    cov'.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e'.open_baseSet
  have hcovF : ∀ i, ContMDiffOn I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun z ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun w ↦ TangentSpace I' w →L[ℝ] TangentSpace I' w) z (cov' (F i) z)) e'.baseSet :=
    fun i ↦ hcovOn.contMDiff (e'.contMDiffOn_localFrame_baseSet ∞ b' i)
  have hdfX : ContMDiffAt I (I'.prod 𝓘(ℝ, E')) ∞
      (fun y ↦ TotalSpace.mk' E' (f y) (mfderiv I I' f y (X y))) x₀ :=
    (hf_at.contMDiffAt_tangentMap (X := TotalSpace.mk' E x₀ (X x₀)) le_rfl).comp x₀ hX_at
  have hterm : ∀ i, ContMDiffAt I (I'.prod 𝓘(ℝ, E')) ∞
      (fun y ↦ TotalSpace.mk' E' (f y)
        (c i y • cov' (F i) (f y) (mfderiv I I' f y (X y)) +
          mvfderiv I (c i) y (X y) • F i (f y))) x₀ := by
    intro i
    have hcovF_at : ContMDiffAt I (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
        (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E')
          (E := fun w ↦ TangentSpace I' w →L[ℝ] TangentSpace I' w) (f y) (cov' (F i) (f y))) x₀ :=
      ((hcovF i).contMDiffAt (e'.open_baseSet.mem_nhds hx₀')).comp x₀ hf_at
    have hcovFX : ContMDiffAt I (I'.prod 𝓘(ℝ, E')) ∞
        (fun y ↦ TotalSpace.mk' E' (f y) (cov' (F i) (f y) (mfderiv I I' f y (X y)))) x₀ :=
      hcovF_at.clm_bundle_apply hdfX
    have hFi_at : ContMDiffAt I (I'.prod 𝓘(ℝ, E')) ∞
        (fun y ↦ TotalSpace.mk' E' (f y) (F i (f y))) x₀ :=
      ((e'.contMDiffOn_localFrame_baseSet ∞ b' i).contMDiffAt
        (e'.open_baseSet.mem_nhds hx₀')).comp x₀ hf_at
    have hdci : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I (c i) y (X y)) x₀ :=
      ((hc_sm i).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' E x₀ (X x₀)) le_rfl).comp x₀ hX_at
    have h1 := ((e'.contMDiffAt_iff
      (f := fun y ↦ TotalSpace.mk' E' (f y) (cov' (F i) (f y) (mfderiv I I' f y (X y))))
      ((e'.coe_mem_source).2 hx₀')).mp hcovFX).2
    have h2 := ((e'.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' E' (f y) (F i (f y)))
      ((e'.coe_mem_source).2 hx₀')).mp hFi_at).2
    rw [e'.contMDiffAt_iff
      (f := fun y ↦ TotalSpace.mk' E' (f y)
        (c i y • cov' (F i) (f y) (mfderiv I I' f y (X y)) +
          mvfderiv I (c i) y (X y) • F i (f y))) ((e'.coe_mem_source).2 hx₀')]
    refine ⟨hf_at, (((hc_sm i).smul h1).add (hdci.smul h2)).congr_of_eventuallyEq ?_⟩
    filter_upwards [hf_at.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx₀')] with y hy
    simp only [Pi.add_apply, Pi.smul_apply', ← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
      map_add, map_smul]
  have hsum_at : ContMDiffAt I (I'.prod 𝓘(ℝ, E')) ∞
      (fun y ↦ TotalSpace.mk' E' (f y)
        (∑ i, (c i y • cov' (F i) (f y) (mfderiv I I' f y (X y)) +
          mvfderiv I (c i) y (X y) • F i (f y)))) x₀ := by
    rw [e'.contMDiffAt_iff
      (f := fun y ↦ TotalSpace.mk' E' (f y)
        (∑ i, (c i y • cov' (F i) (f y) (mfderiv I I' f y (X y)) +
          mvfderiv I (c i) y (X y) • F i (f y)))) ((e'.coe_mem_source).2 hx₀')]
    refine ⟨hf_at, (ContMDiffAt.sum (t := Finset.univ) fun i _ ↦ ((e'.contMDiffAt_iff
      (f := fun y ↦ TotalSpace.mk' E' (f y)
        (c i y • cov' (F i) (f y) (mfderiv I I' f y (X y)) +
          mvfderiv I (c i) y (X y) • F i (f y)))
      ((e'.coe_mem_source).2 hx₀')).mp (hterm i)).2).congr_of_eventuallyEq ?_⟩
    filter_upwards [hf_at.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx₀')] with y hy
    simp only [← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, map_sum]
  refine hsum_at.congr_of_eventuallyEq ?_
  filter_upwards [hU₀.mem_nhds hx₀U₀] with y hy
  congr 1
  have hyf : MDifferentiableAt I I' f y :=
    ((hf y hy.1).contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hFy_md : ∀ i, MDiffAt (T% (F i)) (f y) := fun i ↦
    ((e'.contMDiffOn_localFrame_baseSet ∞ b' i).contMDiffAt
      (e'.open_baseSet.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have hFy_coord : ∀ i, MDifferentiableAt I 𝓘(ℝ, E')
      (sectionCoord ℝ (F := E') f (fun z ↦ F i (f z)) (f y)) y := fun i ↦
    mdiffAt_sectionCoord_of_mdiffAt ((hFy_md i).comp y hyf)
  have hcy_md : ∀ i, MDifferentiableAt I 𝓘(ℝ) (c i) y := fun i ↦
    ((hc_on i y hy).contMDiffAt (hU₀.mem_nhds hy)).mdifferentiableAt (by simp)
  have hZy_ev : ∀ᶠ z in 𝓝 y, Z z = ∑ i, c i z • F i (f z) := by
    filter_upwards [hU₀.mem_nhds hy] with z hz
    calc Z z = e'.symmL ℝ (f z) (sectionCoord ℝ (F := E') f Z (f x₀) z) :=
          (symmL_sectionCoord f Z (f x₀) z hz.2).symm
      _ = e'.symmL ℝ (f z) (∑ i, c i z • b' i) := by
          simp only [c, Module.Basis.coord_apply, b'.sum_repr]
      _ = ∑ i, c i z • F i (f z) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, symmL_basis_eq_localFrame b' hz.2]
  rw [alongMap_congr _ _ _ hZy_ev, alongMap_fun_sum _ _ _ _ fun i _ ↦ by
    rw [sectionCoord_fun_smul]; exact (hcy_md i).smul (hFy_coord i), sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongMap_fun_smul _ _ _ _ (hcy_md i) (hFy_coord i), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, alongMap_pullback _ _ hyf (hFy_md i),
    ContinuousLinearMap.comp_apply]

private lemma basisField_coord_diff {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ basisField (I := I) (γ t) i (γ r)) (γ t)) t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hx₀ : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  refine (differentiableAt_const (Module.finBasis ℝ E i)).congr_of_eventuallyEq ?_
  filter_upwards [hγ.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with r hr
  rw [sectionCoord_apply]
  change e.continuousLinearMapAt ℝ (γ r) (e.symmL ℝ (γ r) (e.continuousLinearMapAt ℝ (γ t)
    (e.symmL ℝ (γ t) (Module.finBasis ℝ E i)))) = _
  rw [e.continuousLinearMapAt_symmL hx₀, e.continuousLinearMapAt_symmL hr]

private lemma eventually_eq_sum_basisField_curve {γ : ℝ → M} (V : ∀ r : ℝ, TangentSpace I (γ r))
    {t : ℝ} (hγ : ContinuousAt γ t) :
    ∀ᶠ r in 𝓝 t, V r = ∑ i : Fin (Module.finrank ℝ E),
      curveCoord (I := I) γ V t i r • basisField (I := I) (γ t) i (γ r) := by
  let e := trivializationAt E (TangentSpace I) (γ t); let b := Module.finBasis ℝ E
  have hx₀ : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [hγ.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with r hr
  calc V r = e.symmL ℝ (γ r) (sectionCoord ℝ (F := E) γ V (γ t) r) := by
        rw [sectionCoord_apply, e.symmL_continuousLinearMapAt hr]
    _ = e.symmL ℝ (γ r) (∑ i, b.coord i (sectionCoord ℝ (F := E) γ V (γ t) r) • b i) := by
        simp only [Module.Basis.coord_apply, b.sum_repr]
    _ = ∑ i, curveCoord (I := I) γ V t i r • basisField (I := I) (γ t) i (γ r) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
        dsimp only [curveCoord, basisField, localConstField, basisVec]
        rw [e.continuousLinearMapAt_symmL hx₀]

private lemma eventually_eq_sum_basisField_field (Y : ∀ y : M, TangentSpace I y) (x : M) :
    ∀ᶠ y in 𝓝 x, Y y = ∑ i : Fin (Module.finrank ℝ E),
      fieldCoord (I := I) x Y i y • basisField (I := I) x i y := by
  let e := trivializationAt E (TangentSpace I) x; let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  calc Y y = e.symmL ℝ y (e.continuousLinearMapAt ℝ y (Y y)) :=
        (e.symmL_continuousLinearMapAt hy (Y y)).symm
    _ = e.symmL ℝ y (∑ i, b.coord i (e.continuousLinearMapAt ℝ y (Y y)) • b i) := by
        simp only [Module.Basis.coord_apply, b.sum_repr]
    _ = ∑ i, fieldCoord (I := I) x Y i y • basisField (I := I) x i y := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
        dsimp only [fieldCoord, basisField, localConstField, basisVec]
        rw [e.continuousLinearMapAt_symmL hx]

private lemma alongCurve_eq_sum_basisField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {Z : ∀ r : ℝ, TangentSpace I (γ r)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hZ : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Z (γ t)) t) :
    alongCurve g.leviCivitaConnection γ Z t = ∑ i : Fin (Module.finrank ℝ E),
      (deriv (curveCoord (I := I) γ Z t i) t • basisVec (I := I) (γ t) i +
        curveCoord (I := I) γ Z t i t •
          g.leviCivitaConnection (basisField (I := I) (γ t) i) (γ t) (curveVelocity I γ t)) := by
  rw [alongCurve_congr _ _ _ (eventually_eq_sum_basisField_curve Z hγ.continuousAt),
    alongCurve_sum _ _ Finset.univ _ fun i _ ↦ by
      rw [sectionCoord_fun_smul]
      exact (diffAt_curveCoord hZ i).smul (basisField_coord_diff hγ.continuousAt i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongCurve_smul _ _ _ _ (diffAt_curveCoord hZ i) (basisField_coord_diff hγ.continuousAt i),
    alongCurve_pullback _ _ _ (hasMFDerivAt_curveVelocity hγ) (mdiffAt_basisField (γ t) i),
    basisField_self]

/-- Canonical **second fundamental form** `B_x : T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] T_{f(x)} M'`. -/
def secondFundamentalForm (f : M → M')
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x) where
  toFun u :=
    { toFun := fun v ↦ ∑ i : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).coord i
          ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v) •
        normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
          (fun y ↦ mfderiv I I' f y (basisField (I := I) x i y)) x u)
      map_add' := fun _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  map_add' _ _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      map_smul, smul_comm c, Finset.smul_sum]

/-- `secondFundamentalForm` takes values in the normal space `T_x^⊥ M`. -/
theorem secondFundamentalForm_mem_normalSpaceAt (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) (u v : TangentSpace I x) :
    secondFundamentalForm f g g' x u v ∈ normalSpaceAt I f g' x := by
  change (∑ i : Fin (Module.finrank ℝ E), _) ∈ normalSpaceAt I f g' x
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (normalProj_mem_normalSpaceAt hf x _)

/-- Normal part of `(f^* ∇̃)_u (df(Y))` equals `secondFundamentalForm f g g' x u (Y x)`. -/
theorem normalProj_alongMap_mfderiv (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {Y : ∀ y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
      (fun y ↦ mfderiv I I' f y (Y y)) x u) = secondFundamentalForm f g g' x u (Y x) := by
  have hdf_bi : ∀ i, MDifferentiableAt I 𝓘(ℝ, E')
      (sectionCoord ℝ (F := E') f (fun y ↦ mfderiv I I' f y (basisField (I := I) x i y)) (f x))
      x := fun i ↦
    mdiffAt_sectionCoord_of_mdiffAt (mdiffAt_mfderiv_apply hf.1 (mdiffAt_basisField x i))
  have hY_eq : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (Y y) = ∑ i, fieldCoord (I := I) x Y i y •
      mfderiv I I' f y (basisField (I := I) x i y) :=
    (eventually_eq_sum_basisField_field Y x).mono fun y hy ↦ by
      rw [hy, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [alongMap_congr _ _ _ hY_eq,
    alongMap_fun_sum _ _ Finset.univ _ fun i _ ↦ by
      rw [sectionCoord_fun_smul]; exact (mdiffAt_fieldCoord hY i).smul (hdf_bi i),
    sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongMap_fun_smul _ _ _ _ (mdiffAt_fieldCoord hY i) (hdf_bi i),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul,
    normalProj_mfderiv hf x, smul_zero, add_zero]; rfl

/-- Evaluation of `secondFundamentalForm` on `u, v ∈ T_x M` via `localConstField x v`. -/
theorem secondFundamentalForm_apply (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) (u v : TangentSpace I x) :
    secondFundamentalForm f g g' x u v = normalProj f g g' x
      (g'.leviCivitaConnection.alongMap I f
        (fun y ↦ mfderiv I I' f y (localConstField (I := I) x v y)) x u) := by
  rw [normalProj_alongMap_mfderiv hf (mdiffAt_localConstField x v) u, localConstField_self]

/-- Symmetry of the canonical second fundamental form: `B_x(u, v) = B_x(v, u)`. -/
theorem secondFundamentalForm_symm (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (x : M) (u v : TangentSpace I x) :
    secondFundamentalForm f g g' x u v = secondFundamentalForm f g g' x v u := by
  have : IsManifold I' (minSmoothness ℝ 2) M' := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have htf : g'.leviCivitaConnection.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).mpr g'.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hsub := alongMap_mfderiv_sub_swap_eq_mlieBracket htf
    (hf.1.contMDiffAt.of_le (by simp)) (mdiffAt_localConstField x u) (mdiffAt_localConstField x v)
  rw [localConstField_self, localConstField_self] at hsub
  apply sub_eq_zero.mp
  rw [secondFundamentalForm_apply hf x u v, secondFundamentalForm_apply hf x v u,
    ← map_sub, hsub, normalProj_mfderiv hf x]

/-- Tangential Gauss identity for vector fields:
`tangentialProj ((f^* ∇̃)_{X_x} (df(Y))) = ∇_{X_x} Y`. -/
theorem tangentialProj_alongMap_mfderiv (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {X Y : ∀ y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    tangentialProj f g g' x (g'.leviCivitaConnection.alongMap I f
      (fun y ↦ mfderiv I I' f y (Y y)) x (X x)) = g.leviCivitaConnection Y x (X x) := by
  have : IsManifold I' (minSmoothness ℝ 2) M' := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have htf : g'.leviCivitaConnection.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).mpr g'.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hf2 : ContMDiffAt I I' 2 f x := hf.1.contMDiffAt.of_le (by simp)
  apply sub_eq_zero.mp; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (tangentialProj f g g' x _ - g.leviCivitaConnection Y x (X x)) w = 0
  rw [map_sub, sub_apply, sub_eq_zero]
  let Z := localConstField (I := I) x w
  have hZ : MDiffAt (T% Z) x := mdiffAt_localConstField x w
  rw [← localConstField_self x w]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [g.two_apply_leviCivitaConnection_eq_koszul hX hY hZ, g.koszul_apply, inner_tangentialProj_eq]
  have hmvf : ∀ {A B : ∀ y : M, TangentSpace I y}, MDiffAt (T% A) x → MDiffAt (T% B) x →
      ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ g y (A y) (B y)) x v =
        g' (f x) (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ mfderiv I I' f y (A y)) x v) (mfderiv I I' f x (B x)) +
          g' (f x) (mfderiv I I' f x (A x)) (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ mfderiv I I' f y (B y)) x v) := fun {A B} hA hB v ↦ by
    rw [show (fun y ↦ g y (A y) (B y)) =
        fun y ↦ g' (f y) (mfderiv I I' f y (A y)) (mfderiv I I' f y (B y)) from
      funext fun y ↦ (hf.2 y (A y) (B y)).symm]
    exact mvfderiv_apply_alongMap_eq g'
      (mdiffAt_mfderiv_apply hf.1 hA) (mdiffAt_mfderiv_apply hf.1 hB) v
  have hbr : ∀ {A B C : ∀ y : M, TangentSpace I y}, MDiffAt (T% A) x → MDiffAt (T% B) x →
      g x (mlieBracket I A B x) (C x) =
        g' (f x) (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ mfderiv I I' f y (B y)) x (A x)) (mfderiv I I' f x (C x)) -
          g' (f x) (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ mfderiv I I' f y (A y)) x (B x)) (mfderiv I I' f x (C x)) :=
              fun {A B C} hA hB ↦ by
    rw [← hf.2 x, ← alongMap_mfderiv_sub_swap_eq_mlieBracket htf hf2 hA hB, map_sub, sub_apply]
  rw [hmvf hY hZ (X x), hmvf hZ hX (Y x), hmvf hX hY (Z x), hbr hX hY, hbr hX hZ, hbr hY hZ,
    g'.apply_comm (f x) (mfderiv I I' f x (Y x)), g'.apply_comm (f x) (mfderiv I I' f x (Z x)),
    g'.apply_comm (f x) (mfderiv I I' f x (X x))]; ring

/-- Full Gauss identity for vector fields:
`(f^* ∇̃)_{X_x} (df(Y)) = df_x(∇_{X_x} Y) + B_x(X_x, Y_x)`. -/
theorem alongMap_mfderiv_eq_gauss (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {X Y : ∀ y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    g'.leviCivitaConnection.alongMap I f (fun y ↦ mfderiv I I' f y (Y y)) x (X x) =
      mfderiv I I' f x (g.leviCivitaConnection Y x (X x)) +
        secondFundamentalForm f g g' x (X x) (Y x) := by
  rw [← mfderiv_tangentialProj_add_normalProj f g g' x
      (g'.leviCivitaConnection.alongMap I f (fun y ↦ mfderiv I I' f y (Y y)) x (X x)),
    tangentialProj_alongMap_mfderiv hf hX hY,
    normalProj_alongMap_mfderiv hf hY (X x)]

/-- **Equation (2.5) (Gauss formula along a curve, pointwise)**:
`∇̃_{(f∘γ)'} (df(V)) = df(∇_{γ'} V) + B(γ', V)`. -/
theorem gauss_alongCurve_at (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {γ : ℝ → M} {V : ∀ r : ℝ, TangentSpace I (γ r)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t) :
    alongCurve g'.leviCivitaConnection (f ∘ γ) (fun r ↦ mfderiv I I' f (γ r) (V r)) t =
      mfderiv I I' f (γ t) (alongCurve g.leviCivitaConnection γ V t) +
        secondFundamentalForm f g g' (γ t) (curveVelocity I γ t) (V t) := by
  have hdfB_c : ∀ i, DifferentiableAt ℝ (sectionCoord ℝ (F := E') (f ∘ γ)
      (fun r ↦ mfderiv I I' f (γ r) (basisField (I := I) (γ t) i (γ r))) (f (γ t))) t :=
    fun i ↦ hf.1.contMDiffAt.differentiableAt_sectionCoord_mfderiv (by simp) hγ
      (basisField_coord_diff hγ.continuousAt i)
  have hV_ev := eventually_eq_sum_basisField_curve V hγ.continuousAt
  have hdfV_ev : ∀ᶠ r in 𝓝 t, mfderiv I I' f (γ r) (V r) =
      ∑ i, curveCoord (I := I) γ V t i r • mfderiv I I' f (γ r) (basisField (I :=
        I) (γ t) i (γ r)) :=
    hV_ev.mono fun r hr ↦ by rw [hr, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hVt : V t = ∑ i, curveCoord (I := I) γ V t i t • basisVec (I := I) (γ t) i := by
    simpa only [basisField_self] using hV_ev.self_of_nhds
  rw [alongCurve_congr (γ := f ∘ γ) _ _ hdfV_ev, alongCurve_sum _ _ Finset.univ _ fun i _ ↦ by
      rw [sectionCoord_fun_smul]; exact (diffAt_curveCoord hV i).smul (hdfB_c i),
    alongCurve_eq_sum_basisField g hγ hV, hVt, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongCurve_smul _ _ _ _ (diffAt_curveCoord hV i) (hdfB_c i),
    alongCurve_comp_eq_alongMap _ hγ (mdiffAt_mfderiv_apply hf.1 (mdiffAt_basisField _ i))]
  have hg := alongMap_mfderiv_eq_gauss hf
    (mdiffAt_localConstField (γ t) (curveVelocity I γ t)) (mdiffAt_basisField (γ t) i)
  rw [localConstField_self, basisField_self] at hg
  rw [basisField_self, hg]; simp only [map_add, map_smul, smul_add]; abel

/-- **Equation (2.5) (Gauss formula along a `C^∞` curve on an open set `s ⊆ ℝ`)**. -/
theorem gauss_alongCurve_of_isSemiRiemannianIsometricImmersion
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {t : ℝ} (ht : t ∈ s) {V : ∀ r : ℝ, TangentSpace I (γ r)}
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t) :
    alongCurve g'.leviCivitaConnection (f ∘ γ) (fun r ↦ mfderiv I I' f (γ r) (V r)) t =
      mfderiv I I' f (γ t) (alongCurve g.leviCivitaConnection γ V t) +
        secondFundamentalForm f g g' (γ t) (curveVelocity I γ t) (V t) :=
  gauss_alongCurve_at hf (((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)) hV

/-- **Equation (2.5) (Gauss formula along a globally smooth curve `γ : ℝ → M`)**. -/
theorem gauss_alongCurve (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {V : ∀ r : ℝ, TangentSpace I (γ r)}
    {t : ℝ} (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t) :
    alongCurve g'.leviCivitaConnection (f ∘ γ) (fun r ↦ mfderiv I I' f (γ r) (V r)) t =
      mfderiv I I' f (γ t) (alongCurve g.leviCivitaConnection γ V t) +
        secondFundamentalForm f g g' (γ t) (curveVelocity I γ t) (V t) :=
  gauss_alongCurve_at hf ((hγ.mdifferentiable (by simp)) t) hV

/-- **Equation (2.5) (Second fundamental form characterization)**. -/
def IsSecondFundamentalForm (f : M → M')
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)) : Prop :=
  (∀ (x : M) (u v : TangentSpace I x), B x u v ∈ normalSpaceAt I f g' x) ∧
  (∀ (x : M) (u v : TangentSpace I x), B x u v = B x v u) ∧
  (∀ (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)),
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
    (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t) →
    (∀ t, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E') (f ∘ γ) (fun r ↦ mfderiv I I' f (γ r) (V r)) (f (γ t))) t) →
    ∀ t : ℝ,
      alongCurve g'.leviCivitaConnection (f ∘ γ) (fun r ↦ mfderiv I I' f (γ r) (V r)) t =
        mfderiv I I' f (γ t) (alongCurve g.leviCivitaConnection γ V t) +
          B (γ t) (curveVelocity I γ t) (V t))

/-- The canonical `secondFundamentalForm` satisfies `IsSecondFundamentalForm`. -/
theorem isSecondFundamentalForm_secondFundamentalForm
    (hf : IsSemiRiemannianIsometricImmersion g g' f) :
    IsSecondFundamentalForm f g g' (secondFundamentalForm f g g') :=
  ⟨secondFundamentalForm_mem_normalSpaceAt hf, secondFundamentalForm_symm hf,
    fun _ _ hγ hV _ t ↦ gauss_alongCurve hf hγ (hV t)⟩

/-- Smoothness of `secondFundamentalForm` applied to `C^∞` vector fields on an open set `U ⊆ M`. -/
theorem contMDiffOn_secondFundamentalForm [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {U : Set M} (hU : IsOpen U)
    {X Y : ∀ x : M, TangentSpace I x} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E' (f x) (secondFundamentalForm f g g' x (X x) (Y x))) U := by
  have : g'.leviCivitaConnection.ContMDiffCovariantDerivative ∞ :=
    g'.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hdfY : ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E' (f x) (mfderiv I I' f x (Y x))) U := fun x hx ↦
    ((hf.1.contMDiffAt.contMDiffAt_tangentMap (X := TotalSpace.mk' E x _) le_rfl).comp x
      ((hY x hx).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  refine (contMDiffOn_normalProj (g := g) (g' := g') hf.1 hU
    (contMDiffOn_alongMap g'.leviCivitaConnection hU hf.1.contMDiffOn hdfY hX)).congr
    fun x hx ↦ ?_
  rw [normalProj_alongMap_mfderiv hf
    (((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (X x)]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Smoothness along `f ∘ γ` of a section locally equal to a finite linear combination of `C^∞`
sections with `C^∞` scalar coefficients. -/
theorem contMDiffAt_sum_smul_alongCurve {ι : Type*} [Fintype ι]
    {γ : ℝ → M} {t₀ : ℝ} (hfγ : ContMDiffAt 𝓘(ℝ, ℝ) I' ∞ (f ∘ γ) t₀)
    {a : ι → ℝ → ℝ} {W : ι → ∀ r : ℝ, TangentSpace I' (f (γ r))}
    {Z : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (ha : ∀ p, ContDiffAt ℝ ∞ (a p) t₀)
    (hW : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (W p r)) t₀)
    (hZ : ∀ᶠ r in 𝓝 t₀, Z r = ∑ p : ι, a p r • W p r) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞ (fun r ↦ TotalSpace.mk' E' (f (γ r)) (Z r)) t₀ := by
  let e' := trivializationAt E' (TangentSpace I') (f (γ t₀))
  have hx₀' : f (γ t₀) ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (f (γ r)) (Z r))
    ((e'.coe_mem_source).2 hx₀')]
  have hsum : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞
      (fun r ↦ ∑ p : ι, a p r • (e' (TotalSpace.mk' E' (f (γ r)) (W p r))).2) t₀ :=
    ContMDiffAt.sum fun p _ ↦ (ha p).contMDiffAt.smul
      ((e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (f (γ r)) (W p r))
        ((e'.coe_mem_source).2 hx₀')).mp (hW p)).2
  refine ⟨hfγ, hsum.congr_of_eventuallyEq ?_⟩
  filter_upwards [hZ,
    hfγ.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx₀')] with r hZr hr'
  have hr'' : f (γ r) ∈ e'.baseSet := hr'
  change (e' (TotalSpace.mk' E' (f (γ r)) (Z r))).2 =
    ∑ p : ι, a p r • (e' (TotalSpace.mk' E' (f (γ r)) (W p r))).2
  rw [hZr, ← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hr'', map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, e'.continuousLinearMapAt_apply_of_mem ℝ hr'']

private lemma contDiffAt_curveCoord {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {X : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (i : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (curveCoord (I := I) γ X t₀ i) t₀ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp t₀
    (((contDiffWithinAt_sectionCoord_iff γ X (hγ t₀ ht₀)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mpr (hX t₀ ht₀)).contDiffAt
      (hs.mem_nhds ht₀))

/-- Smoothness of `r ↦ B(X r, Y r)` along a `C^∞` curve `γ` on an open set `s ⊆ ℝ`. -/
theorem contMDiffOn_secondFundamentalForm_alongCurve [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {X Y : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (secondFundamentalForm f g g' (γ r) (X r) (Y r))) s := by
  intro t₀ ht₀; refine ContMDiffAt.contMDiffWithinAt ?_
  have hx₀ : γ t₀ ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hγ_at := (hγ t₀ ht₀).contMDiffAt (hs.mem_nhds ht₀)
  refine contMDiffAt_sum_smul_alongCurve (ι := Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))
    (hf.1.contMDiffAt.comp t₀ hγ_at)
    (a := fun p r ↦ curveCoord (I := I) γ X t₀ p.1 r * curveCoord (I := I) γ Y t₀ p.2 r)
    (W := fun p r ↦ secondFundamentalForm f g g' (γ r)
      (basisField (I := I) (γ t₀) p.1 (γ r)) (basisField (I := I) (γ t₀) p.2 (γ r)))
    (fun p ↦ (contDiffAt_curveCoord hs hγ hX ht₀ p.1).mul (contDiffAt_curveCoord hs hγ hY ht₀ p.2))
    (fun p ↦ ((contMDiffOn_secondFundamentalForm hf
      (trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet (contMDiffOn_basisField _ _)
      (contMDiffOn_basisField _ _)).contMDiffAt
      ((trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet.mem_nhds hx₀)).comp t₀ hγ_at) ?_
  filter_upwards [eventually_eq_sum_basisField_curve X hγ_at.continuousAt,
    eventually_eq_sum_basisField_curve Y hγ_at.continuousAt] with r hXr hYr
  rw [hXr, hYr, Fintype.sum_prod_type, bilinear_sum_expand]

/-- Coordinate differentiability of `r ↦ B(X r, Y r)` at `t ∈ s`. -/
theorem differentiableAt_sectionCoord_secondFundamentalForm [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {X Y : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
    {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E') (f ∘ γ)
      (fun r ↦ secondFundamentalForm f g g' (γ r) (X r) (Y r)) (f (γ t))) t :=
  differentiableAt_sectionCoord (f ∘ γ) _
    ((((contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ hX hY) t ht).contMDiffAt
      (hs.mem_nhds ht)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)

end SubmanifoldGeometry

end Papers.arxiv_2511_16267
