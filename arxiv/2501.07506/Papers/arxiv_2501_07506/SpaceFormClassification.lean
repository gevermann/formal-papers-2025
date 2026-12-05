module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Manzoni, "On the solution of the
   harmonic-divgrad PDEs system", arXiv:2501.07506 (v2), https://arxiv.org/abs/2501.07506, DOI:
   https://doi.org/10.1007/s10958-026-08676-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import PaperLib.Geometry.Riemannian.SpaceForm

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.Scaling

/-!
# Simply Connected Flat and Hyperbolic Space-Form Classification

This module establishes the global smooth Riemannian isometry classification for complete,
connected, simply connected, boundaryless flat (`K = 0`) and negative-curvature (`K < 0`) space
forms under standard Lean axioms, complementing the positive-curvature classification
`TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius` (`K > 0`) used in Section 2
of Federico Manzoni, *"On the solution of the harmonic-divgrad PDEs system"* (`arXiv:2501.07506`).

## Main declarations

- `Papers.«arxiv-2501.07506».exists_riemannianIsometry_euclideanSpace_of_flat`: every complete,
  connected, simply connected, boundaryless smooth `D`-dimensional Riemannian manifold of constant
  sectional curvature `0` is globally smoothly isometric to `EuclideanSpace ℝ (Fin D)`.
- `Papers.«arxiv-2501.07506».exists_riemannianIsometry_hyperbolicModelMetric_of_neg`: every
  complete, connected, simply connected, boundaryless smooth `(d + 1)`-dimensional Riemannian
  manifold of constant sectional curvature `K < 0` is globally smoothly isometric to
  `WithMetric (TauCeti.hyperbolicModelMetric d hK)`.

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Theorem 2.1 (`main.tex:87–119`, `\label{tkh}`, Killing–Hopf theorem, flat `K = 0` and
    hyperbolic `K < 0` universal-cover model identifications):
    `exists_riemannianIsometry_euclideanSpace_of_flat`,
    `exists_riemannianIsometry_hyperbolicModelMetric_of_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

section SimplyConnectedClassification

private def withMetricRiemannianIsometryAux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = g.toRiemannianMetric) :
    RiemannianIsometry I I (WithMetric g) M where
  toDiffeomorph := WithMetric.diffeomorph g ∞
  inner_mfderiv' x v w := by
    rw [show ⇑(WithMetric.diffeomorph g ∞) = WithMetric.ofWithMetric from
      WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
    change RiemannianBundle.g.inner x.ofWithMetric _ _ = _
    rw [hg]
    rfl

private theorem pythagoras_starProjection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w z : V) :
    ⟪(ℝ ∙ v).starProjection w, (ℝ ∙ v).starProjection z⟫_ℝ +
        ⟪w - (ℝ ∙ v).starProjection w, z - (ℝ ∙ v).starProjection z⟫_ℝ =
      ⟪w, z⟫_ℝ := by
  set K := ℝ ∙ v
  have h1 : ⟪K.starProjection w, z - K.starProjection z⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem K w) (Submodule.sub_starProjection_mem_orthogonal z)
  have h2 : ⟪w - K.starProjection w, K.starProjection z⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      (Submodule.starProjection_apply_mem K z) (Submodule.sub_starProjection_mem_orthogonal w)
  calc ⟪K.starProjection w, K.starProjection z⟫_ℝ +
        ⟪w - K.starProjection w, z - K.starProjection z⟫_ℝ
      = ⟪K.starProjection w + (w - K.starProjection w),
          K.starProjection z + (z - K.starProjection z)⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right, h1, h2]
        ring
    _ = ⟪w, z⟫_ℝ := by rw [add_sub_cancel, add_sub_cancel]

private theorem isInvertible_of_inner_preserving
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) (L : V →L[ℝ] W)
    (hinner : ∀ u v : V, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ) :
    L.IsInvertible := by
  have hinj : Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : ⟪L u, L u⟫_ℝ = 0 := by
      change ⟪L.toLinearMap u, L.toLinearMap u⟫_ℝ = 0
      rw [LinearMap.mem_ker.mp hu, inner_zero_left]
    rw [hinner u u, inner_self_eq_zero] at h0
    exact h0
  let e : V ≃ₗ[ℝ] W := L.toLinearMap.linearEquivOfInjective hinj hdim
  exact ⟨e.toContinuousLinearEquiv, by ext x; rfl⟩

private def riemannianIsometryOfLinearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) :
    RiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, W) V W where
  toDiffeomorph := L.toContinuousLinearEquiv.toDiffeomorph
  inner_mfderiv' x v w := by
    have hd (u : TangentSpace 𝓘(ℝ, V) x) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) L.toContinuousLinearEquiv.toDiffeomorph x u =
          L (u : V) := by
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) L.toContinuousLinearMap x u = L (u : V)
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [hd v, hd w]
    exact L.inner_map_map (v : V) (w : V)

/-- **Simply connected flat space-form classification**: every complete, connected, simply
connected, boundaryless smooth `D`-dimensional Riemannian manifold of constant sectional curvature
`0` is globally smoothly isometric to `EuclideanSpace ℝ (Fin D)`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_flat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {D : ℕ} (hdim : Module.finrank ℝ E = D)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0) :
    Nonempty (RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) I
      (EuclideanSpace ℝ (Fin D)) M) := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨p⟩ := (inferInstance : ConnectedSpace M).toNonempty
  let _ : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hdimT : Module.finrank ℝ (TangentSpace I p) = D := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let L : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] TangentSpace I p :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdimT)).repr.symm
  have hdom : Manifold.expDomain I M p = Set.univ :=
    Manifold.expDomain_eq_univ_of_completeSpace (I := I) p
  have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (Manifold.riemannianExp I M p) := by
    rw [← contMDiffOn_univ, ← hdom]
    exact Manifold.contMDiffOn_riemannianExp (I := I) p
  have hexp_inner (v : TangentSpace I p) (w z : TangentSpace 𝓘(ℝ, TangentSpace I p) v) :
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v z⟫_ℝ =
        ⟪w, z⟫_ℝ := by
    have hv : v ∈ Manifold.expDomain I M p := by rw [hdom]; trivial
    let w' : TangentSpace I p := w
    let z' : TangentSpace I p := z
    have h1 := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (I := I) (M := M) (p := p) (v := v) (κ := 0) hv
      (fun t _ ↦ hK.hasSectionalCurvatureAt _) w' z'
    have hcs : curvatureSine (0 * ‖v‖ ^ 2) 1 = 1 := by simp
    rw [hcs, one_pow, one_mul, pythagoras_starProjection v w' z'] at h1
    exact h1
  have hexp_loc : IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I p) I
      (Manifold.riemannianExp I M p) :=
    { contMDiff := hexp_sm
      isInvertible_mfderiv := fun v ↦ by
        let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) v) :=
          inferInstanceAs (FiniteDimensional ℝ (TangentSpace I p))
        let _ : FiniteDimensional ℝ (TangentSpace I (Manifold.riemannianExp I M p v)) :=
          inferInstanceAs (FiniteDimensional ℝ E)
        exact isInvertible_of_inner_preserving
          (by rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
                TauCeti.finrank_tangentSpace])
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v) (hexp_inner v)
      inner_mfderiv := hexp_inner }
  exact ⟨(riemannianIsometryOfLinearIsometryEquiv L).trans hexp_loc.toRiemannianIsometry⟩

private theorem map_starProjection_singleton
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (v w : V) :
    L ((ℝ ∙ v).starProjection w) = (ℝ ∙ L v).starProjection (L w) := by
  have hpV : (ℝ ∙ v).starProjection w = (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := v) w)
  have hpW : (ℝ ∙ L v).starProjection (L w) = (⟪L v, L w⟫_ℝ / ‖L v‖ ^ 2) • L v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := L v) (L w))
  rw [hpV, hpW, map_smul, L.inner_map_map, L.norm_map]

private theorem inner_starProjection_add_orthogonal_map
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (κ : ℝ) (v w₁ w₂ : V) :
    ⟪(ℝ ∙ L v).starProjection (L w₁), (ℝ ∙ L v).starProjection (L w₂)⟫_ℝ +
        curvatureSine (κ * ‖L v‖ ^ 2) 1 ^ 2 *
          ⟪L w₁ - (ℝ ∙ L v).starProjection (L w₁),
            L w₂ - (ℝ ∙ L v).starProjection (L w₂)⟫_ℝ =
      ⟪(ℝ ∙ v).starProjection w₁, (ℝ ∙ v).starProjection w₂⟫_ℝ +
        curvatureSine (κ * ‖v‖ ^ 2) 1 ^ 2 *
          ⟪w₁ - (ℝ ∙ v).starProjection w₁, w₂ - (ℝ ∙ v).starProjection w₂⟫_ℝ := by
  rw [L.norm_map, ← map_starProjection_singleton L v w₁,
    ← map_starProjection_singleton L v w₂, L.inner_map_map, ← map_sub, ← map_sub,
    L.inner_map_map]

private def riemannianIsometry_comp_diffeomorph_symm_aux
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {J : ModelWithCorners ℝ F F} [J.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace F N] [ConnectedSpace N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    [IsRiemannianManifold J N] [CompleteSpace N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdimE : Module.finrank ℝ F = Module.finrank ℝ E)
    (ψ : Diffeomorph 𝓘(ℝ, V) J V N ∞)
    (χ : V → M) (hχ_sm : ContMDiff 𝓘(ℝ, V) I ∞ χ)
    (hχ_inner : ∀ (v : V) (w₁ w₂ : TangentSpace 𝓘(ℝ, V) v),
      ⟪mfderiv 𝓘(ℝ, V) I χ v w₁, mfderiv 𝓘(ℝ, V) I χ v w₂⟫_ℝ =
        ⟪mfderiv 𝓘(ℝ, V) J ψ v w₁, mfderiv 𝓘(ℝ, V) J ψ v w₂⟫_ℝ) :
    RiemannianIsometry J I N M := by
  have _ : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let φ : N → M := χ ∘ ψ.symm
  have hφ_sm : ContMDiff J I ∞ φ := hχ_sm.comp ψ.symm.contMDiff
  have hφ_inner_at (v : V) (u₁ u₂ : TangentSpace J (ψ v)) :
      ⟪mfderiv J I φ (ψ v) u₁, mfderiv J I φ (ψ v) u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ := by
    let w₁ : TangentSpace 𝓘(ℝ, V) v := mfderiv J 𝓘(ℝ, V) ψ.symm (ψ v) u₁
    let w₂ : TangentSpace 𝓘(ℝ, V) v := mfderiv J 𝓘(ℝ, V) ψ.symm (ψ v) u₂
    have hLHS : ⟪mfderiv J I φ (ψ v) u₁, mfderiv J I φ (ψ v) u₂⟫_ℝ =
        ⟪mfderiv 𝓘(ℝ, V) I χ v w₁, mfderiv 𝓘(ℝ, V) I χ v w₂⟫_ℝ := by
      have hc₁ := mfderiv_comp_apply (ψ v)
        (hχ_sm.mdifferentiableAt (by simp))
        (ψ.symm.contMDiff.mdifferentiableAt (by simp)) u₁
      have hc₂ := mfderiv_comp_apply (ψ v)
        (hχ_sm.mdifferentiableAt (by simp))
        (ψ.symm.contMDiff.mdifferentiableAt (by simp)) u₂
      dsimp only [φ, w₁, w₂] at hc₁ hc₂ ⊢
      rw [hc₁, hc₂]
      exact congrArg (fun z : V ↦
        ⟪mfderiv 𝓘(ℝ, V) I χ z
            (mfderiv J 𝓘(ℝ, V) ψ.symm (ψ v) u₁ : TangentSpace 𝓘(ℝ, V) z),
          mfderiv 𝓘(ℝ, V) I χ z
            (mfderiv J 𝓘(ℝ, V) ψ.symm (ψ v) u₂ : TangentSpace 𝓘(ℝ, V) z)⟫_ℝ)
        (ψ.symm_apply_apply v)
    have hdψ₁ : mfderiv 𝓘(ℝ, V) J ψ v w₁ = u₁ :=
      ψ.mfderiv_apply_mfderiv_symm_apply (by simp) v u₁
    have hdψ₂ : mfderiv 𝓘(ℝ, V) J ψ v w₂ = u₂ :=
      ψ.mfderiv_apply_mfderiv_symm_apply (by simp) v u₂
    exact hLHS.trans ((hχ_inner v w₁ w₂).trans (congrArg₂ (inner ℝ) hdψ₁ hdψ₂))
  have hφ_inner (y : N) (u₁ u₂ : TangentSpace J y) :
      ⟪mfderiv J I φ y u₁, mfderiv J I φ y u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ := by
    obtain ⟨v, rfl⟩ := ψ.surjective y
    exact hφ_inner_at v u₁ u₂
  have hφ_loc : IsLocalRiemannianIsometry J I φ :=
    { contMDiff := hφ_sm
      isInvertible_mfderiv := fun y ↦ by
        let _ : FiniteDimensional ℝ (TangentSpace J y) :=
          inferInstanceAs (FiniteDimensional ℝ F)
        let _ : FiniteDimensional ℝ (TangentSpace I (φ y)) :=
          inferInstanceAs (FiniteDimensional ℝ E)
        exact isInvertible_of_inner_preserving
          (by rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hdimE])
          (mfderiv J I φ y) (hφ_inner y)
      inner_mfderiv := hφ_inner }
  exact hφ_loc.toRiemannianIsometry

/-- **Simply connected unit-negative-curvature classification (`K = -1`)**: every complete,
connected, simply connected, boundaryless smooth `(d + 1)`-dimensional Riemannian manifold of
constant sectional curvature `-1` is globally smoothly isometric to
`UpperHalfSpace (EuclideanSpace ℝ (Fin d))`. -/
private theorem exists_riemannianIsometry_upperHalfSpace_of_neg_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1)) :
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    Nonempty (RiemannianIsometry
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) I
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) M) := by
  intro _
  have _ : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    UpperHalfSpace.completeSpace_of_riemannianMetric
  obtain ⟨pM⟩ := (inferInstance : ConnectedSpace M).toNonempty
  let pH := TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))
  have hdimF : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) = d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let _ : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH) :=
    inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
  let _ : FiniteDimensional ℝ (TangentSpace I pM) := inferInstanceAs (FiniteDimensional ℝ E)
  have hdimTH : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH) = d + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdimF]
  have hdimTM : Module.finrank ℝ (TangentSpace I pM) = d + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let L : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH ≃ₗᵢ[ℝ]
      TangentSpace I pM :=
    ((stdOrthonormalBasis ℝ
      (TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)).reindex
        (finCongr hdimTH)).repr.trans
      ((stdOrthonormalBasis ℝ (TangentSpace I pM)).reindex (finCongr hdimTM)).repr.symm
  have hdomM : Manifold.expDomain I M pM = Set.univ :=
    Manifold.expDomain_eq_univ_of_completeSpace (I := I) pM
  have hexpM_sm : ContMDiff 𝓘(ℝ, TangentSpace I pM) I ∞ (Manifold.riemannianExp I M pM) := by
    rw [← contMDiffOn_univ, ← hdomM]
    exact Manifold.contMDiffOn_riemannianExp (I := I) pM
  let χ : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH → M :=
    Manifold.riemannianExp I M pM ∘ L.toContinuousLinearMap
  have hL_sm : ContMDiff
      𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
      𝓘(ℝ, TangentSpace I pM) ∞ L.toContinuousLinearMap :=
    L.toContinuousLinearMap.contDiff.contMDiff
  have hχ_sm : ContMDiff
      𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH) I ∞ χ :=
    hexpM_sm.comp hL_sm
  have hK_H := UpperHalfSpace.hasConstantSectionalCurvature (E := EuclideanSpace ℝ (Fin d))
  have hdomH : Manifold.expDomain 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) pH = Set.univ :=
    TauCeti.expDomain_upperHalfSpace_eq_univ pH
  refine ⟨riemannianIsometry_comp_diffeomorph_symm_aux
    (hdimF.trans hdim.symm) (TauCeti.upperHalfSpaceExpDiffeomorph pH) χ hχ_sm ?_⟩
  intro v w₁ w₂
  have hψ_coe : ((TauCeti.upperHalfSpaceExpDiffeomorph pH :
        Diffeomorph 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
          (TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
          (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) ∞) :
      TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH →
        UpperHalfSpace (EuclideanSpace ℝ (Fin d))) =
      Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) pH :=
    funext (TauCeti.coe_upperHalfSpaceExpDiffeomorph pH)
  have hdL (w : TangentSpace
      𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH) v) :
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
        𝓘(ℝ, TangentSpace I pM) L.toContinuousLinearMap v w =
        L (w : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH) := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hdχ (w : TangentSpace
      𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH) v) :
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
        I χ v w =
        mfderiv 𝓘(ℝ, TangentSpace I pM) I (Manifold.riemannianExp I M pM) (L v)
          (L (w : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)) := by
    have hc := mfderiv_comp_apply v
      (hexpM_sm.mdifferentiableAt (by simp))
      (hL_sm.mdifferentiableAt (by simp)) w
    rw [hdL w] at hc
    exact hc
  let w₁' : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH := w₁
  let w₂' : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH := w₂
  have hvM : L v ∈ Manifold.expDomain I M pM := by rw [hdomM]; trivial
  have hvH : v ∈ Manifold.expDomain 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) pH := by rw [hdomH]; trivial
  have hM := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    (I := I) (M := M) (p := pM) (v := L v) (κ := -1) hvM
    (fun t _ ↦ hK.hasSectionalCurvatureAt _) (L w₁') (L w₂')
  have hH := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
    (M := UpperHalfSpace (EuclideanSpace ℝ (Fin d))) (p := pH) (v := v)
    (κ := -1) hvH (fun t _ ↦ hK_H.hasSectionalCurvatureAt _) w₁' w₂'
  have hLHS : ⟪mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
        I χ v w₁,
        mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
        I χ v w₂⟫_ℝ =
      ⟪(ℝ ∙ L v).starProjection (L w₁'), (ℝ ∙ L v).starProjection (L w₂')⟫_ℝ +
        curvatureSine ((-1 : ℝ) * ‖L v‖ ^ 2) 1 ^ 2 *
          ⟪L w₁' - (ℝ ∙ L v).starProjection (L w₁'),
            L w₂' - (ℝ ∙ L v).starProjection (L w₂')⟫_ℝ := by
    rw [hdχ w₁, hdχ w₂]
    exact hM
  have hRHS : ⟪mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.upperHalfSpaceExpDiffeomorph pH) v w₁,
        mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.upperHalfSpaceExpDiffeomorph pH) v w₂⟫_ℝ =
      ⟪(ℝ ∙ v).starProjection w₁', (ℝ ∙ v).starProjection w₂'⟫_ℝ +
        curvatureSine ((-1 : ℝ) * ‖v‖ ^ 2) 1 ^ 2 *
          ⟪w₁' - (ℝ ∙ v).starProjection w₁',
            w₂' - (ℝ ∙ v).starProjection w₂'⟫_ℝ := by
    have heq := congrArg (fun f :
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH →
          UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
      ⟪mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) f v w₁,
        mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) pH)
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) f v w₂⟫_ℝ) hψ_coe
    exact heq.trans hH
  exact hLHS.trans ((inner_starProjection_add_orthogonal_map L (-1) v w₁' w₂').trans hRHS.symm)

private theorem christoffelMap_leviCivitaConnection_rescale_const_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  ext v u
  have hmd : MDiffAt (T% (fun y : M ↦ e.symm y v)) x := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact TangentBundle.mdifferentiableAt_trivializationAt_symm_apply x v
  have hlc := g.leviCivitaConnection_rescale_const_apply (by simp) hc hmd
  have h1 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact Manifold.covariantDerivative_symm_apply_symm b
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) hx v u
  have h2 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact Manifold.covariantDerivative_symm_apply_symm b
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) hx v u
  have heq : e.symm x
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := e.baseSet)) x v u) =
      e.symm x
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
            IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
          Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := e.baseSet)) x v u) := by
    rw [← h1, ← h2]
    exact DFunLike.congr_fun hlc (e.symm x u)
  have hlin := congrArg (e.continuousLinearMapAt ℝ x) heq
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hx, e.continuousLinearMapAt_apply_of_mem ℝ hx,
    e.apply_mk_symm hx, e.apply_mk_symm hx] at hlin
  exact hlin

private theorem isGeodesicallyCompleteAt_rescale_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M)
    (hcomp : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle g;
      IsGeodesicallyCompleteAt I M p) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)
    IsGeodesicallyCompleteAt I M p := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hgeo (γ : ℝ → M) (s : Set ℝ) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOn I γ s) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOn I γ s) := by
    by_cases hs : UniqueDiffOn ℝ s
    · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      have h1 :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.isGeodesicCurveOn_iff_chart (I := I) (M := M) (γ := γ) hs
      have h2 :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.isGeodesicCurveOn_iff_chart (I := I) (M := M) (γ := γ) hs
      rw [h1, h2]
      exact and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ by
        rw [christoffelMap_leviCivitaConnection_rescale_const_aux g hc]
    · exact ⟨fun h ↦ absurd (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g'.toRiemannianMetric⟩; h.uniqueDiffOn) hs,
        fun h ↦ absurd (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; h.uniqueDiffOn) hs⟩
  have hfrom (γ : ℝ → M) (s : Set ℝ) (v : TangentSpace I p) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOnFrom I γ s p v) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOnFrom I γ s p v) :=
    ⟨fun h ↦
      have ⟨h1, h2, h3⟩ :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
        (⟨(hgeo γ s).1 h.isGeodesicCurveOn, h.zero_mem, h.initial_eq⟩ : _ ∧ _ ∧ _)
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟨h1, h2, h3⟩,
     fun h ↦
      have ⟨h1, h2, h3⟩ :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        (⟨(hgeo γ s).2 h.isGeodesicCurveOn, h.zero_mem, h.initial_eq⟩ : _ ∧ _ ∧ _)
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟨h1, h2, h3⟩⟩
  have hint (v : TangentSpace I p) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Manifold.geodesicInterval I M p v) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.geodesicInterval I M p v) := by
    ext t
    simp only [Manifold.mem_geodesicInterval_iff]
    exact exists_congr fun γ ↦ exists_congr fun a ↦ exists_congr fun b ↦
      and_congr_left fun _ ↦ hfrom γ (Ioo a b) v
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g'
  rw [isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
  intro v
  rw [hint v]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact (isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval (I := I)).1 hcomp v

private theorem isGeodesicallyCompleteAt_of_riemannianBundle_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (inst : RiemannianBundle (fun y : M ↦ TangentSpace I y))
    (instM : let _ := inst; IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : inst.g = g.toRiemannianMetric) {p : M}
    (hcomp : let _ := inst; let _ := instM; IsGeodesicallyCompleteAt I M p) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    IsGeodesicallyCompleteAt I M p := by
  obtain ⟨_⟩ := inst; subst hg; exact hcomp

private theorem hasConstantSectionalCurvature_of_riemannianBundle_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (inst : RiemannianBundle (fun y : M ↦ TangentSpace I y))
    (instM : let _ := inst; IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : inst.g = g.toRiemannianMetric) {K : ℝ}
    (hcurv : let _ := inst; let _ := instM;
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) K) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K := by
  obtain ⟨_⟩ := inst; subst hg; exact hcurv

/-- **Simply connected negative-curvature space-form classification (`K < 0`)**: every complete,
connected, simply connected, boundaryless smooth `(d + 1)`-dimensional Riemannian manifold of
constant sectional curvature `K < 0` is globally smoothly isometric to
`WithMetric (TauCeti.hyperbolicModelMetric d hK)`. -/
theorem exists_riemannianIsometry_hyperbolicModelMetric_of_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) {K : ℝ} (hK : K < 0)
    (hcurv : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    Nonempty (RiemannianIsometry 𝓘(ℝ, F) I
      (WithMetric (TauCeti.hyperbolicModelMetric d hK)) M) := by
  intro F
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨pM⟩ := (inferInstance : ConnectedSpace M).toNonempty
  have hc : 0 < -K := neg_pos.mpr hK
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hgM_eq :
      RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = gM.toRiemannianMetric := by
    have hinner : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner =
        gM.toRiemannianMetric.inner := by
      ext x v w
      exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm
    cases h1 : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)
    cases h2 : gM.toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  let g₁ := gM.rescale (fun _ ↦ -K) contMDiff_const fun _ ↦ hc
  have hgeo_gM := isGeodesicallyCompleteAt_of_riemannianBundle_eq inferInstance inferInstance
    gM hgM_eq (isGeodesicallyCompleteAt_of_completeSpace (I := I) pM)
  have hcurv_gM := hasConstantSectionalCurvature_of_riemannianBundle_eq inferInstance inferInstance
    gM hgM_eq hcurv
  have hgeo₁ := isGeodesicallyCompleteAt_rescale_const gM hc pM hgeo_gM
  have hcurv₁ :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩;
        (leviCivitaConnection I M).HasConstantSectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) (-1)) := by
    rw [gM.hasConstantSectionalCurvature_leviCivitaConnection_rescale_const_iff hc (-1),
      mul_neg_one, neg_neg]
    exact hcurv_gM
  let W₁ := WithMetric g₁
  let _ : T3Space W₁ := (WithMetric.homeomorph g₁).isEmbedding.t3Space
  let _ : ConnectedSpace W₁ :=
    (WithMetric.homeomorph g₁).symm.surjective.connectedSpace
      (WithMetric.homeomorph g₁).symm.continuous
  let _ : SimplyConnectedSpace W₁ :=
    ContinuousMap.HomotopyEquiv.simplyConnectedSpace (WithMetric.homeomorph g₁).toHomotopyEquiv
  let _ : BoundarylessManifold I W₁ :=
    (WithMetric.diffeomorph g₁ ∞).symm.boundarylessManifold (by simp)
  let _ : MetricSpace W₁ := MetricSpace.ofRiemannianMetric I W₁
  have hcompW : CompleteSpace W₁ := by
    rw [completeSpace_iff_isGeodesicallyCompleteAt (I := I) (WithMetric.toWithMetric g₁ pM)]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g₁
    let ΦW : RiemannianIsometry I I W₁ M := withMetricRiemannianIsometryAux g₁ rfl
    have hΦp : ΦW (WithMetric.toWithMetric g₁ pM) = pM := by
      change (WithMetric.diffeomorph g₁ ∞) (WithMetric.toWithMetric g₁ pM) = pM
      rw [WithMetric.coe_diffeomorph ∞]
    apply (ΦW.isGeodesicallyCompleteAt_iff (WithMetric.toWithMetric g₁ pM)).2
    rw [hΦp]
    exact hgeo₁
  have hcurvW : (leviCivitaConnection I W₁).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g₁
    let ΦW : RiemannianIsometry I I W₁ M := withMetricRiemannianIsometryAux g₁ rfl
    exact (ΦW.hasConstantSectionalCurvature_iff (-1)).1 hcurv₁
  obtain ⟨Ψ⟩ := exists_riemannianIsometry_upperHalfSpace_of_neg_one (M := W₁) hdim hcurvW
  let gH := TauCeti.hyperbolicModelMetric d hK
  let ξ : WithMetric gH ≃ₘ^∞⟮𝓘(ℝ, F), I⟯ M :=
    ((WithMetric.diffeomorph gH ∞).trans Ψ.toDiffeomorph).trans (WithMetric.diffeomorph g₁ ∞)
  refine ⟨{ toDiffeomorph := ξ
            inner_mfderiv' := fun z v w ↦ ?_ }⟩
  have hξ_coe : ⇑ξ = (WithMetric.ofWithMetric (g := g₁) ∘ ⇑Ψ) ∘ WithMetric.ofWithMetric := by
    change (⇑(WithMetric.diffeomorph g₁ ∞) ∘ ⇑Ψ) ∘ ⇑(WithMetric.diffeomorph gH ∞) = _
    rw [WithMetric.coe_diffeomorph ∞, WithMetric.coe_diffeomorph ∞]
  let z₀ : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) := z.ofWithMetric
  let v' : TangentSpace 𝓘(ℝ, F) z₀ :=
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) WithMetric.ofWithMetric z v
  let w' : TangentSpace 𝓘(ℝ, F) z₀ :=
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) WithMetric.ofWithMetric z w
  have hdξ (u : TangentSpace 𝓘(ℝ, F) z) :
      mfderiv 𝓘(ℝ, F) I ξ z u =
        mfderiv I I (WithMetric.ofWithMetric (g := g₁)) (Ψ z₀)
          (mfderiv 𝓘(ℝ, F) I Ψ z₀
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) WithMetric.ofWithMetric z u)) := by
    rw [hξ_coe, WithMetric.mfderiv_comp_ofWithMetric (WithMetric.ofWithMetric (g := g₁) ∘ ⇑Ψ) z,
      ContinuousLinearMap.comp_apply]
    have hsm1 : ContMDiff I I ∞ (WithMetric.ofWithMetric (g := g₁)) := by
      rw [← WithMetric.coe_diffeomorph ∞]
      exact (WithMetric.diffeomorph g₁ ∞).contMDiff
    exact mfderiv_comp_apply z₀
      (hsm1.mdifferentiableAt (by simp))
      (Ψ.contMDiff.mdifferentiableAt (by simp))
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) WithMetric.ofWithMetric z u)
  have hΨ_inner := Ψ.inner_mfderiv z₀ v' w'
  rw [WithMetric.inner_def] at hΨ_inner
  dsimp only [g₁] at hΨ_inner
  rw [ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at hΨ_inner
  have hRHS_inner : ⟪v, w⟫_ℝ = (-K)⁻¹ * ⟪v', w'⟫_ℝ := by
    rw [WithMetric.inner_def]
    change (TauCeti.hyperbolicModelMetric d hK).inner z₀ v' w' = (-K)⁻¹ * ⟪v', w'⟫_ℝ
    rw [TauCeti.hyperbolicModelMetric_def, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  have hξ_pt : ξ z = (Ψ z₀).ofWithMetric := congrFun hξ_coe z
  have hLHS_inner :
      ⟪mfderiv 𝓘(ℝ, F) I ξ z v, mfderiv 𝓘(ℝ, F) I ξ z w⟫_ℝ =
        (-K)⁻¹ * (-K * ⟪mfderiv I I (WithMetric.ofWithMetric (g := g₁)) (Ψ z₀)
            (mfderiv 𝓘(ℝ, F) I Ψ z₀ v'),
          mfderiv I I (WithMetric.ofWithMetric (g := g₁)) (Ψ z₀)
            (mfderiv 𝓘(ℝ, F) I Ψ z₀ w')⟫_ℝ) := by
    have h1 := hdξ v
    have h2 := hdξ w
    rw [inv_mul_cancel_left₀ (neg_ne_zero.mpr hK.ne)]
    revert h1 h2
    generalize mfderiv 𝓘(ℝ, F) I ξ z v = a
    generalize mfderiv 𝓘(ℝ, F) I ξ z w = b
    rw [hξ_pt]
    rintro rfl rfl
    rfl
  have hΨ_inner' :
      -K * ⟪mfderiv I I (WithMetric.ofWithMetric (g := g₁)) (Ψ z₀) (mfderiv 𝓘(ℝ, F) I Ψ z₀ v'),
          mfderiv I I (WithMetric.ofWithMetric (g := g₁)) (Ψ z₀) (mfderiv 𝓘(ℝ, F) I Ψ z₀ w')⟫_ℝ =
        ⟪v', w'⟫_ℝ := hΨ_inner
  rw [hLHS_inner, hΨ_inner', ← hRHS_inner]

end SimplyConnectedClassification

end Papers.arxiv_2501_07506

end
