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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2511_16267.SubmanifoldNullHelix

import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Concrete Semi-Riemannian Witnesses of Index 2

Non-vacuity, sharpness, and Case-1 counterexample witnesses on explicit 3-, 4-, and 5-dimensional
semi-Riemannian spaces (`ℝ³₂`, `ℝ⁴₂`, and `ℝ⁵₃`) and Euclidean `ℝ⁴`:

1. **Flat pseudo-Euclidean covariant derivatives (`alongCurve_flatNondegenerateMetric_eq_deriv`)**
   and canonical flat spaces `ℝ³₂` (`minkowski3Metric`, signature `(1, 2)`), `ℝ⁴₂`
   (`minkowski4Metric`, index `2`), and `ℝ⁵₃` (`minkowski5Metric`, index `3`) as
   `TauCeti.Manifold.ContMDiffNondegenerateMetric`.
2. **Proposition 2.1, Theorem 2.1, Higher Null Frenet, and Theorem 3.1 witnesses**: the
   non-degenerate null helix `γ₃(t) = (sin t, -cos t, t)` in `ℝ³₂` with screen distribution
   `S(t) = Span{W(t)}` of index `1`, unique null transversal `N(t) = (sin t, -cos t, 1)`, constant
   curvatures `(H, K₁, K₂) = (1, -1, 1)`, `IsThirdOrderNullHelix` (`K = -1`), both directions of
   **Theorem 3.1**, and an `m = 2` higher-dimensional null Frenet lift `(γ₄, N₄, W₄, ε₄)` in `ℝ⁴₂`
   witnessing `IsHigherNullFrenetFrameAt` and `HasHigherNullFrenetEquations`.
3. **Theorem 3.2 and submanifold witnesses (`embed3to4 : ℝ³₂ ↪ ℝ⁴₂` and
   `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃`)**: `embed3to4` has vanishing `secondFundamentalForm` and
   `meanCurvature`, satisfies `IsTotallyGeodesic`, `IsTotallyUmbilical`, and
   `IsParallelMeanCurvature`, preserves `IsNullHelix3DOn`, and instantiates both forms of
   **Theorem 3.2**; `umbilicalEmbed3to5` gives a genuine curved sharpness witness
   (`totallyUmbilical_not_totallyGeodesic_witness`) satisfying `IsTotallyUmbilical` and
   `IsParallelMeanCurvature`, yet `¬ IsTotallyGeodesic` and violating Eq. (3.38).
4. **Case-1 counterexamples for Theorem 3.1 and Theorem 3.2**: the null geodesic helix
   `nullGeodesic3(t) = (exp t, 0, exp t)` (`(h, k₁, k₂) = (1, 0, 0)`, `IsThirdOrderNullHelix` with
   `K = 1`) and local `(1, 1, 0)` helices show necessity of `k₁ ≠ 0`, `k₂ ≠ 0`, and `hne0` in
   **Theorem 3.1**, while `euclidean4Metric` instantiates **Theorem 3.2**'s Riemannian ambient
   obstruction (`not_isSemiRiemannianIsometricImmersion_minkowski3_to_euclidean4`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module QuadraticForm Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_16267

/-! ### 1. Flat Pseudo-Euclidean Covariant Derivatives and Index-2 Spaces `ℝ³₂` and `ℝ⁴₂` -/

section FlatSpaces

private def flatNondegenerateMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) where
  toContMDiffSection :=
    ⟨fun _ ↦ B, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := F) (V := TangentSpace 𝓘(ℝ, F))
        (F₂ := F →L[ℝ] ℝ) (W := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ)
        (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ := B u
      change ((trivializationAt (F →L[ℝ] ℝ)
          (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := hsymm
  nondegenerate _ := hnd

private theorem flatNondegenerateMetric_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (x u v : F) :
    flatNondegenerateMetric B hsymm hnd x u v = B u v := rfl

private theorem leviCivitaConnection_flatNondegenerateMetric_apply {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    {Y : Π x : F, TangentSpace 𝓘(ℝ, F) x} {x : F} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    (flatNondegenerateMetric B hsymm hnd).leviCivitaConnection Y x v =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F Y x v := by
  let g := flatNondegenerateMetric B hsymm hnd
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F
  have hlc0 : g.IsLeviCivitaConnection cov0 := by
    refine ⟨?_, ?_⟩
    · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
      intro y Y₁ Z₁ hY₁ hZ₁ w
      have hfY : DifferentiableAt ℝ Y₁ y :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁
      have hfZ : DifferentiableAt ℝ Z₁ y :=
        TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ₁
      have hd := (B.isBoundedBilinearMap.hasFDerivAt (p := (Y₁ y, Z₁ y))).comp y
        (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
      have hY' := leviCivitaConnection_eq_fderiv_model_space (x := y) hfY w
      have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := y) hfZ w
      have hfun : (fun z ↦ g z (Y₁ z) (Z₁ z)) =
          (fun q : F × F ↦ B q.1 q.2) ∘ fun z ↦ (Y₁ z, Z₁ z) := rfl
      rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      change B (Y₁ y) (fderiv ℝ Z₁ y w) + B (fderiv ℝ Y₁ y w) (Z₁ y) =
        B (cov0 Y₁ y w) (Z₁ y) + B (Y₁ y) (cov0 Z₁ y w)
      change cov0 Y₁ y w = fderiv ℝ Y₁ y w at hY'
      change cov0 Z₁ y w = fderiv ℝ Z₁ y w at hZ'
      rw [hY', hZ', add_comm]
    · exact CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, F)
  exact g.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc0 hY v

private theorem sectionCoord_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (γ : ℝ → F) (V : ∀ t, TangentSpace 𝓘(ℝ, F) (γ t)) (x : F) :
    sectionCoord ℝ (F := F) γ V x = fun s ↦ tangentSpaceCastModel 𝓘(ℝ, F) (γ s) (V s) := by
  ext s
  rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
  rfl

private theorem alongCurve_flatNondegenerateMetric_eq_deriv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    (γ : ℝ → F) (V : ∀ t, TangentSpace 𝓘(ℝ, F) (γ t)) (t : ℝ) :
    alongCurve (I := 𝓘(ℝ, F)) (flatNondegenerateMetric B hsymm hnd).leviCivitaConnection
        γ V t =
      (tangentSpaceCastModel 𝓘(ℝ, F) (γ t)).symm
        (deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, F) (γ s) (V s)) t) := by
  let g := flatNondegenerateMetric B hsymm hnd
  rw [CovariantDerivative.alongCurve_apply, CovariantDerivative.alongCurveInChartWithin_apply]
  have hchrist :
      christoffelMap (Module.finBasis ℝ F)
        (g.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t)).baseSet))
        (γ t) (sectionCoord ℝ (F := F) γ V (γ t) t)
        (derivWithin (extChartAt 𝓘(ℝ, F) (γ t) ∘ γ) Set.univ t) = 0 := by
    rw [christoffelMap_model_space]
    let W : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ sectionCoord ℝ (F := F) γ V (γ t) t
    have hconst : MDiffAt (T% W) (γ t) :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    change (g.leviCivitaConnection W (γ t)) _ = 0
    have hlc := leviCivitaConnection_flatNondegenerateMetric_apply B hsymm hnd hconst
      (derivWithin (extChartAt 𝓘(ℝ, F) (γ t) ∘ γ) Set.univ t)
    dsimp only [g]
    refine hlc.trans ?_
    change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F
      (fun _ : F ↦ sectionCoord ℝ (F := F) γ V (γ t) t) (γ t)) _ = 0
    rw [leviCivitaConnection_const_model_space]
    rfl
  rw [hchrist, add_zero, derivWithin_univ,
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t)).symmL_apply (R := ℝ) (by simp),
    sectionCoord_model_space]
  rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t)).symmL_apply (R := ℝ) (by simp),
    TangentBundle.symmL_model_space]
  rfl

/-- Coordinate model `ℝ³` for the 3-dimensional semi-Riemannian space `ℝ³₂` of index 2. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `Vec3` from three real coordinates. -/
@[expose] def mk3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ match i with | 0 => x | 1 => y | 2 => z)

@[simp] theorem mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] theorem mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] theorem mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

/-- Continuous bilinear form `-u₀ v₀ - u₁ v₁ + u₂ v₂` of signature `(1, 2)` on `ℝ³`. -/
@[expose] def minkowski3Form : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.proj 0)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.proj 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.proj 2)

@[simp] theorem minkowski3Form_apply (u v : Vec3) :
    minkowski3Form u v = -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 := by
  simp only [minkowski3Form, add_apply, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]; ring

theorem minkowski3Form_isSymm : minkowski3Form.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowski3Form_apply]; ring⟩

theorem minkowski3Form_nondegenerate : minkowski3Form.toBilinForm.Nondegenerate := by
  have hsep : minkowski3Form.toBilinForm.SeparatingLeft := by
    intro u hu; ext i; fin_cases i
    · simpa [minkowski3Form_apply] using hu (mk3 (-1) 0 0)
    · simpa [minkowski3Form_apply] using hu (mk3 0 (-1) 0)
    · simpa [minkowski3Form_apply] using hu (mk3 0 0 1)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (minkowski3Form_isSymm.eq v u).trans (hv u)⟩

/-- Smooth nondegenerate metric of index 2 on `ℝ³` (`g₃(u, v) = -u₀ v₀ - u₁ v₁ + u₂ v₂`). -/
def minkowski3Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Vec3)) (M := Vec3) :=
  flatNondegenerateMetric minkowski3Form minkowski3Form_isSymm minkowski3Form_nondegenerate

@[simp] theorem minkowski3Metric_apply (x : Vec3) (u v : TangentSpace 𝓘(ℝ, Vec3) x) :
    minkowski3Metric x u v =
      -(tangentSpaceCastModel 𝓘(ℝ, Vec3) x u 0) * (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v 0) -
        (tangentSpaceCastModel 𝓘(ℝ, Vec3) x u 1) * (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v 1) +
        (tangentSpaceCastModel 𝓘(ℝ, Vec3) x u 2) * (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v 2) :=
  (flatNondegenerateMetric_apply minkowski3Form minkowski3Form_isSymm
    minkowski3Form_nondegenerate x u v).trans (minkowski3Form_apply u v)

private theorem equiv_minkowski3 (x : Vec3) {w : Fin 3 → ℝ} (hw : w = ![(-1), (-1), 1]) :
    QuadraticMap.Equivalent (minkowski3Metric x).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) := by
  subst hw
  refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Vec3) x).toLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv, fun u ↦ ?_⟩
  simp [minkowski3Metric_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]; ring

/-- `minkowski3Metric` has negative inertia index `2` (index 2 semi-Riemannian manifold). -/
theorem sigNeg_minkowski3Metric (x : Vec3) :
    sigNeg (minkowski3Metric x).toBilinForm.toQuadraticMap = 2 := by
  let w : Fin 3 → ℝ := ![(-1), (-1), 1]
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (equiv_minkowski3 x rfl),
    show {i : Fin 3 | w i < 0} = ({0, 1} : Set (Fin 3)) by ext i; fin_cases i <;> simp [w]]
  simp

/-- `minkowski3Metric` has positive inertia index `1`. -/
theorem sigPos_minkowski3Metric (x : Vec3) :
    sigPos (minkowski3Metric x).toBilinForm.toQuadraticMap = 1 := by
  let w : Fin 3 → ℝ := ![(-1), (-1), 1]
  rw [(equiv_minkowski3 x rfl).sigPos_eq, QuadraticForm.sigPos_weightedSumSquares,
    show {i : Fin 3 | 0 < w i} = ({2} : Set (Fin 3)) by ext i; fin_cases i <;> simp [w]]
  simp

theorem signature_snd_minkowski3Metric (x : Vec3) :
    (minkowski3Metric.signature x).2 = 2 := by
  rw [minkowski3Metric.signature_snd x, sigNeg_minkowski3Metric x]

/-- Coordinate model `ℝ⁴` for the 4-dimensional semi-Riemannian space `ℝ⁴₂` of index 2. -/
abbrev Vec4 := EuclideanSpace ℝ (Fin 4)

/-- Construct a vector in `Vec4` from four real coordinates. -/
@[expose] def mk4 (x y z w : ℝ) : Vec4 :=
  WithLp.toLp 2 (fun i : Fin 4 ↦ match i with | 0 => x | 1 => y | 2 => z | 3 => w)

@[simp] theorem mk4_zero (x y z w : ℝ) : mk4 x y z w 0 = x := rfl
@[simp] theorem mk4_one (x y z w : ℝ) : mk4 x y z w 1 = y := rfl
@[simp] theorem mk4_two (x y z w : ℝ) : mk4 x y z w 2 = z := rfl
@[simp] theorem mk4_three (x y z w : ℝ) : mk4 x y z w 3 = w := rfl

/-- Continuous bilinear form `-u₀ v₀ - u₁ v₁ + u₂ v₂ + u₃ v₃` of signature `(2, 2)` on `ℝ⁴`. -/
@[expose] def minkowski4Form : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.proj 0)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.proj 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.proj 2) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.proj 3)

@[simp] theorem minkowski4Form_apply (u v : Vec4) :
    minkowski4Form u v = -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkowski4Form, add_apply, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]; ring

theorem minkowski4Form_isSymm : minkowski4Form.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowski4Form_apply]; ring⟩

theorem minkowski4Form_nondegenerate : minkowski4Form.toBilinForm.Nondegenerate := by
  have hsep : minkowski4Form.toBilinForm.SeparatingLeft := by
    intro u hu; ext i; fin_cases i
    · simpa [minkowski4Form_apply] using hu (mk4 (-1) 0 0 0)
    · simpa [minkowski4Form_apply] using hu (mk4 0 (-1) 0 0)
    · simpa [minkowski4Form_apply] using hu (mk4 0 0 1 0)
    · simpa [minkowski4Form_apply] using hu (mk4 0 0 0 1)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (minkowski4Form_isSymm.eq v u).trans (hv u)⟩

/-- Smooth nondegenerate metric of index 2 on `ℝ⁴` (`g₄(u, v) = -u₀ v₀ - u₁ v₁ + u₂ v₂ + u₃ v₃`). -/
def minkowski4Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Vec4)) (M := Vec4) :=
  flatNondegenerateMetric minkowski4Form minkowski4Form_isSymm minkowski4Form_nondegenerate

@[simp] theorem minkowski4Metric_apply (x : Vec4) (u v : TangentSpace 𝓘(ℝ, Vec4) x) :
    minkowski4Metric x u v =
      -(tangentSpaceCastModel 𝓘(ℝ, Vec4) x u 0) * (tangentSpaceCastModel 𝓘(ℝ, Vec4) x v 0) -
        (tangentSpaceCastModel 𝓘(ℝ, Vec4) x u 1) * (tangentSpaceCastModel 𝓘(ℝ, Vec4) x v 1) +
        (tangentSpaceCastModel 𝓘(ℝ, Vec4) x u 2) * (tangentSpaceCastModel 𝓘(ℝ, Vec4) x v 2) +
        (tangentSpaceCastModel 𝓘(ℝ, Vec4) x u 3) * (tangentSpaceCastModel 𝓘(ℝ, Vec4) x v 3) :=
  (flatNondegenerateMetric_apply minkowski4Form minkowski4Form_isSymm
    minkowski4Form_nondegenerate x u v).trans (minkowski4Form_apply u v)

/-- `minkowski4Metric` has negative inertia index `2` (index 2 semi-Riemannian manifold). -/
theorem sigNeg_minkowski4Metric (x : Vec4) :
    sigNeg (minkowski4Metric x).toBilinForm.toQuadraticMap = 2 := by
  let w : Fin 4 → ℝ := ![(-1), (-1), 1, 1]
  have hequiv : QuadraticMap.Equivalent (minkowski4Metric x).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Vec4) x).toLinearEquiv.trans
      (EuclideanSpace.equiv (Fin 4) ℝ).toLinearEquiv, fun u ↦ ?_⟩
    simp [minkowski4Metric_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, w]
    ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv]
  have hset : {i : Fin 4 | w i < 0} = ({0, 1} : Set (Fin 4)) := by ext i; fin_cases i <;> simp [w]
  rw [hset]; simp

end FlatSpaces

/-! ### 2. Proposition 2.1, Theorem 2.1, and Theorem 3.1 Witnesses in `ℝ³₂` -/

section NullHelixWitness

private theorem hasDerivAt_mk3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ mk3 (f₀ s) (f₁ s) (f₂ s)) (mk3 d₀ d₁ d₂) t := by
  have hsum : HasDerivAt (fun s ↦ f₀ s • mk3 1 0 0 + f₁ s • mk3 0 1 0 + f₂ s • mk3 0 0 1)
      (d₀ • mk3 1 0 0 + d₁ • mk3 0 1 0 + d₂ • mk3 0 0 1) t :=
    ((h₀.smul_const (mk3 1 0 0)).add (h₁.smul_const (mk3 0 1 0))).add
      (h₂.smul_const (mk3 0 0 1))
  convert hsum using 1
  · funext s; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem contMDiff_mk3 {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun s ↦ mk3 (f₀ s) (f₁ s) (f₂ s)) := by
  rw [contMDiff_iff_contDiff]
  have hsum : ContDiff ℝ ∞ (fun s ↦ f₀ s • mk3 1 0 0 + f₁ s • mk3 0 1 0 + f₂ s • mk3 0 0 1) :=
    ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)
  convert hsum using 1
  funext s; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Explicit null helix `γ₃(t) = (sin t, -cos t, t)` in `ℝ³₂`. -/
@[expose] def nullHelixCurve3 (t : ℝ) : Vec3 := mk3 (Real.sin t) (-Real.cos t) t

/-- First transversal null vector field `N(t) = (sin t, -cos t, 1)` along `γ₃`. -/
@[expose] def nullHelixFrameN3 (t : ℝ) : TangentSpace 𝓘(ℝ, Vec3) (nullHelixCurve3 t) :=
  (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 t)).symm (mk3 (Real.sin t) (-Real.cos t) 1)

/-- Unit timelike screen vector field `W(t) = (sin t + cos t, -cos t + sin t, 1)` along `γ₃`. -/
@[expose] def nullHelixFrameW3 (t : ℝ) : TangentSpace 𝓘(ℝ, Vec3) (nullHelixCurve3 t) :=
  (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 t)).symm
    (mk3 (Real.sin t + Real.cos t) (-Real.cos t + Real.sin t) 1)

/-- Screen subspace `S(t) = Span{W(t)}` along `γ₃`. -/
@[expose] def screenSubspaceNullHelix3 (t : ℝ) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Vec3) (nullHelixCurve3 t)) :=
  Submodule.span ℝ {nullHelixFrameW3 t}

theorem contMDiff_nullHelixCurve3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ nullHelixCurve3 :=
  contMDiff_mk3 Real.contDiff_sin Real.contDiff_cos.neg contDiff_id

theorem deriv_nullHelixCurve3 (t : ℝ) :
    deriv nullHelixCurve3 t = mk3 (Real.cos t) (Real.sin t) 1 := by
  have hd : HasDerivAt (fun s ↦ mk3 (Real.sin s) (-Real.cos s) s)
      (mk3 (Real.cos t) (- -Real.sin t) 1) t :=
    hasDerivAt_mk3 (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t).neg (hasDerivAt_id t)
  rw [neg_neg] at hd; exact hd.deriv

theorem curveVelocity_nullHelixCurve3 (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 t)
      (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 t) = mk3 (Real.cos t) (Real.sin t) 1 := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]
  exact deriv_nullHelixCurve3 t

private theorem hasDerivAt_nullHelixFrameN3 (t : ℝ) :
    HasDerivAt
      (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 s) (nullHelixFrameN3 s))
      (mk3 (Real.cos t) (Real.sin t) 0) t := by
  have hd := hasDerivAt_mk3 (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t).neg
    (hasDerivAt_const t 1)
  rwa [neg_neg] at hd

private theorem hasDerivAt_nullHelixFrameW3 (t : ℝ) :
    HasDerivAt
      (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 s) (nullHelixFrameW3 s))
      (mk3 (Real.cos t - Real.sin t) (Real.sin t + Real.cos t) 0) t := by
  have hd := hasDerivAt_mk3 ((Real.hasDerivAt_sin t).add (Real.hasDerivAt_cos t))
    ((Real.hasDerivAt_cos t).neg.add (Real.hasDerivAt_sin t)) (hasDerivAt_const t 1)
  rwa [neg_neg, ← sub_eq_add_neg] at hd

private theorem deriv_curveVelocity_nullHelixCurve3 (t : ℝ) :
    deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 s)
      (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 s)) t = mk3 (-Real.sin t) (Real.cos t) 0 := by
  rw [show (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 s)
      (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 s)) = fun s ↦ mk3 (Real.cos s) (Real.sin s) 1
    from funext curveVelocity_nullHelixCurve3]
  exact (hasDerivAt_mk3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
    (hasDerivAt_const t 1)).deriv

/-- `γ₃` is a regular null curve in `ℝ³₂`. -/
theorem isNullCurve_nullHelixCurve3 : IsNullCurve minkowski3Metric nullHelixCurve3 := by
  refine ⟨contMDiff_nullHelixCurve3, fun t ↦ ⟨?_, ?_⟩⟩
  · intro h0
    have h2 := congr_arg
      (fun v ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 t) v 2) h0
    rw [curveVelocity_nullHelixCurve3] at h2; simp at h2
  · simp only [minkowski3Metric_apply, curveVelocity_nullHelixCurve3, mk3_zero, mk3_one, mk3_two]
    have hsc := Real.sin_sq_add_cos_sq t; linarith

/-- `{ζ, N, W}` is a 3D null Frenet frame along `γ₃` in `ℝ³₂`. -/
theorem isNullFrenetFrame3D_nullHelixCurve3 :
    IsNullFrenetFrame3D minkowski3Metric nullHelixCurve3 nullHelixFrameN3 nullHelixFrameW3 := by
  intro t
  have hsc := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [minkowski3Metric_apply, curveVelocity_nullHelixCurve3, nullHelixFrameN3,
      nullHelixFrameW3, ContinuousLinearEquiv.apply_symm_apply, mk3_zero, mk3_one, mk3_two]
    linarith

/-- `screenSubspaceNullHelix3 t` is a screen subspace along `γ₃` at every `t : ℝ`. -/
theorem isScreenSubspaceAt_nullHelixCurve3 (t : ℝ) :
    IsScreenSubspaceAt minkowski3Metric nullHelixCurve3 t (screenSubspaceNullHelix3 t) := by
  obtain ⟨hζ_ne, hζζ⟩ := isNullCurve_nullHelixCurve3.2 t
  obtain ⟨_, _, _, hWW, hζW, _⟩ := isNullFrenetFrame3D_nullHelixCurve3 t
  have hWζ : (minkowski3Metric (nullHelixCurve3 t)).toBilinForm
      (nullHelixFrameW3 t) (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 t) = 0 :=
    (minkowski3Metric.apply_comm _ _ _).trans hζW
  have hinf : Submodule.span ℝ {curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 t} ⊓
      screenSubspaceNullHelix3 t = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨b, hb⟩
    have hpair := congrArg (fun v ↦ minkowski3Metric (nullHelixCurve3 t) v (nullHelixFrameW3 t))
      hb.symm
    simp only [map_smul, smul_apply, smul_eq_mul, hζW, hWW, mul_zero, mul_neg, mul_one] at hpair
    rw [← hb, show b = 0 by linarith, zero_smul, Submodule.mem_bot]
  rw [isScreenSubspaceAt_def, isScreenSubspace_nullPerp_iff (minkowski3Metric.symm _)
    (minkowski3Metric.nondegenerate _) hζ_ne hζζ]
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hWζ), hinf, ?_⟩
  have hle : Submodule.span ℝ {curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 t} ⊔
      screenSubspaceNullHelix3 t ≤ nullPerp (minkowski3Metric (nullHelixCurve3 t)).toBilinForm
        (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 t) :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hζζ))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hWζ))
  have hW_ne : nullHelixFrameW3 t ≠ 0 := fun h ↦ by simp [h] at hWW
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3 t}) (screenSubspaceNullHelix3 t)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hζ_ne,
    show Module.finrank ℝ ↥(screenSubspaceNullHelix3 t) = 1 from
      finrank_span_singleton hW_ne] at hdim_sup
  have hnp := finrank_nullPerp_add_one (minkowski3Metric.nondegenerate (nullHelixCurve3 t)) hζ_ne
  rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) (nullHelixCurve3 t)) = 3 from
    finrank_euclideanSpace_fin] at hnp
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- **Proposition 2.1 witness**: the screen distribution `screenSubspaceNullHelix3 t` along `γ₃`
in `ℝ³₂` (index `2`) is nondegenerate of index `2 - 1 = 1`. -/
theorem sigNeg_screenSubspaceAt_nullHelixCurve3 (t : ℝ) :
    sigNeg (((minkowski3Metric (nullHelixCurve3 t)).toBilinForm).restrict
      (screenSubspaceNullHelix3 t)).toQuadraticMap = 1 := by
  rw [sigNeg_screenSubspaceAt_eq_sub_one t (isScreenSubspaceAt_nullHelixCurve3 t),
    signature_snd_minkowski3Metric]

/-- **Theorem 2.1 witness**: `nullHelixFrameN3 t` is the unique null transversal vector field
along `γ₃` associated with `screenSubspaceNullHelix3`. -/
theorem nullTransversalAlong_nullHelixCurve3 (t : ℝ) :
    nullTransversalAlong isScreenSubspaceAt_nullHelixCurve3 t = nullHelixFrameN3 t := by
  symm
  refine eq_nullTransversalAlong isNullCurve_nullHelixCurve3 isScreenSubspaceAt_nullHelixCurve3 t
    (isNullFrenetFrame3D_nullHelixCurve3 t).2.2.1
    (isNullFrenetFrame3D_nullHelixCurve3 t).2.1 fun X hX ↦ ?_
  rcases Submodule.mem_span_singleton.mp hX with ⟨c, rfl⟩
  simp only [map_smul, smul_eq_mul, (isNullFrenetFrame3D_nullHelixCurve3 t).2.2.2.2.2, mul_zero]

/-- `γ₃` satisfies the 3D null Frenet equations (Eq. 3.1) with nonzero constant curvatures
`H = 1`, `K₁ = -1`, `K₂ = 1`. -/
theorem hasNullFrenetEquations3D_nullHelixCurve3 :
    HasNullFrenetEquations3D minkowski3Metric.leviCivitaConnection nullHelixCurve3
      nullHelixFrameN3 nullHelixFrameW3 (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) := by
  rw [hasNullFrenetEquations3D_iff]; intro t; dsimp only
  simp only [minkowski3Metric, alongCurve_flatNondegenerateMetric_eq_deriv,
    deriv_curveVelocity_nullHelixCurve3, (hasDerivAt_nullHelixFrameN3 t).deriv,
    (hasDerivAt_nullHelixFrameW3 t).deriv, one_smul, neg_one_smul]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 t)).injective
    simp only [map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply,
      curveVelocity_nullHelixCurve3, nullHelixFrameN3, nullHelixFrameW3]
    ext i; fin_cases i <;> simp
  ring

/-- `γ₃` is a 3D null helix in `ℝ³₂` with constant curvatures `(H, K₁, K₂) = (1, -1, 1)`. -/
theorem isNullHelix3D_nullHelixCurve3 :
    IsNullHelix3D minkowski3Metric nullHelixCurve3 1 (-1) 1 :=
  ⟨isNullCurve_nullHelixCurve3, nullHelixFrameN3, nullHelixFrameW3,
    fun s ↦ by
      rw [sectionCoord_model_space]; exact (hasDerivAt_nullHelixFrameN3 s).differentiableAt,
    fun s ↦ by
      rw [sectionCoord_model_space]; exact (hasDerivAt_nullHelixFrameW3 s).differentiableAt,
    isNullFrenetFrame3D_nullHelixCurve3, hasNullFrenetEquations3D_nullHelixCurve3⟩

/-- **Theorem 3.1 forward witness**: instantiating `theorem_3_1_forward` on `γ₃` with
`(H, K₁, K₂) = (1, -1, 1)`. -/
theorem theorem_3_1_forward_witness :
    ∃ N W : ∀ t, TangentSpace 𝓘(ℝ, Vec3) (nullHelixCurve3 t),
      IsNullFrenetFrame3D minkowski3Metric nullHelixCurve3 N W ∧
      HasNullFrenetEquations3D minkowski3Metric.leviCivitaConnection nullHelixCurve3 N W
        (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) ∧
      ∀ t : ℝ,
        let cov := minkowski3Metric.leviCivitaConnection
        let ζ := curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3
        alongCurve cov nullHelixCurve3 (alongCurve cov nullHelixCurve3
          (alongCurve cov nullHelixCurve3 ζ)) t = (-1 : ℝ) • alongCurve cov nullHelixCurve3 ζ t ∧
        alongCurve cov nullHelixCurve3 (alongCurve cov nullHelixCurve3
          (alongCurve cov nullHelixCurve3 ζ)) t =
          (-minkowski3Metric (nullHelixCurve3 t)
              (alongCurve cov nullHelixCurve3 ζ t) (alongCurve cov nullHelixCurve3 N t) +
            (1 / 2 : ℝ) * minkowski3Metric (nullHelixCurve3 t)
              (alongCurve cov nullHelixCurve3 W t) (alongCurve cov nullHelixCurve3 W t)) •
            alongCurve cov nullHelixCurve3 ζ t ∧
        minkowski3Metric (nullHelixCurve3 t)
          (alongCurve cov nullHelixCurve3 ζ t) (alongCurve cov nullHelixCurve3 ζ t) = -1 ∧
        minkowski3Metric (nullHelixCurve3 t)
          (alongCurve cov nullHelixCurve3 ζ t) (alongCurve cov nullHelixCurve3 ζ t) < 0 ∧
        minkowski3Metric (nullHelixCurve3 t)
          (alongCurve cov nullHelixCurve3 N t) (alongCurve cov nullHelixCurve3 N t) = -1 ∧
        minkowski3Metric (nullHelixCurve3 t)
          (alongCurve cov nullHelixCurve3 N t) (alongCurve cov nullHelixCurve3 N t) < 0 ∧
        minkowski3Metric (nullHelixCurve3 t)
          (alongCurve cov nullHelixCurve3 W t) (alongCurve cov nullHelixCurve3 W t) = -2 ∧
        minkowski3Metric (nullHelixCurve3 t)
          (alongCurve cov nullHelixCurve3 ζ t) (alongCurve cov nullHelixCurve3 N t) = 0 ∧
        minkowski3Metric (nullHelixCurve3 t) (ζ t) (N t) = 1 := by
  obtain ⟨N, W, hframe, hfrenet, hall⟩ :=
    theorem_3_1_forward isNullHelix3D_nullHelixCurve3 (by norm_num) (by norm_num)
  refine ⟨N, W, hframe, hfrenet, fun t ↦ ?_⟩
  rcases hall t with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨by rw [h1]; norm_num, h2, by rw [h3]; norm_num, h4, by rw [h5]; norm_num, h6,
    by rw [h7]; norm_num, by rw [h8]; norm_num, h9⟩

/-- `γ₃` satisfies `∇_ζ³ ζ = -∇_ζ ζ` (Eq. 3.2 with `H² + 2 K₁ K₂ = -1`). -/
theorem alongCurve_three_zeta_nullHelixCurve3 (t : ℝ) :
    alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection nullHelixCurve3
        (alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection nullHelixCurve3
          (alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection nullHelixCurve3
            (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3))) t =
      (-1 : ℝ) • alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection
        nullHelixCurve3 (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3) t := by
  obtain ⟨hγ, N, W, hN_c, hW_c, _, heq⟩ := isNullHelix3D_nullHelixCurve3
  have h3 := alongCurve_three_zeta_of_nullFrenet3D
    (differentiableAt_sectionCoord_curveVelocity hγ.1) hN_c hW_c heq t
  rw [h3]; congr 1; norm_num

/-- `γ₃` is a global third-order null helix in `ℝ³₂` with constant `K = -1`. -/
theorem isThirdOrderNullHelix_nullHelixCurve3 :
    IsThirdOrderNullHelix minkowski3Metric nullHelixCurve3 (-1) :=
  alongCurve_three_zeta_nullHelixCurve3

/-- `g₃(∇_ζ ζ, ∇_ζ ζ) = -1 < 0` along `γ₃`. -/
theorem inner_alongCurve_zeta_nullHelixCurve3 (t : ℝ) :
    minkowski3Metric (nullHelixCurve3 t)
        (alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection nullHelixCurve3
          (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3) t)
        (alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection nullHelixCurve3
          (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3) t) = -1 := by
  have hderiv : alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection nullHelixCurve3
      (curveVelocity 𝓘(ℝ, Vec3) nullHelixCurve3) t =
      (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullHelixCurve3 t)).symm
        (mk3 (-Real.sin t) (Real.cos t) 0) := by
    rw [minkowski3Metric, alongCurve_flatNondegenerateMetric_eq_deriv,
      deriv_curveVelocity_nullHelixCurve3]
  rw [hderiv]
  simp only [minkowski3Metric_apply, ContinuousLinearEquiv.apply_symm_apply,
    mk3_zero, mk3_one, mk3_two]
  have hsc := Real.sin_sq_add_cos_sq t; linarith

/-- **Theorem 3.1 converse witness**: instantiating `exists_nullFrenetFrame3D_of_third_covDeriv_eq`
on `γ₃` with zero invented hypotheses. -/
theorem theorem_3_1_converse_witness :
    ∃ (K₁ K₂ : ℝ) (N W : ∀ t, TangentSpace 𝓘(ℝ, Vec3) (nullHelixCurve3 t)),
      0 < K₁ ∧ (1 : ℝ) ^ 2 + 2 * K₁ * K₂ = -1 ∧
      (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F :=
        Vec3) nullHelixCurve3 N (nullHelixCurve3 t)) t) ∧
      (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F :=
        Vec3) nullHelixCurve3 W (nullHelixCurve3 t)) t) ∧
      IsNullFrenetFrame3D minkowski3Metric nullHelixCurve3 N W ∧
      HasNullFrenetEquations3D minkowski3Metric.leviCivitaConnection nullHelixCurve3 N W
        (fun _ ↦ 1) (fun _ ↦ K₁) (fun _ ↦ K₂) ∧
      IsNullHelix3D minkowski3Metric nullHelixCurve3 1 K₁ K₂ :=
  exists_nullFrenetFrame3D_of_third_covDeriv_eq
    finrank_euclideanSpace_fin signature_snd_minkowski3Metric isNullCurve_nullHelixCurve3
    alongCurve_three_zeta_nullHelixCurve3
    (by rw [inner_alongCurve_zeta_nullHelixCurve3 0]; norm_num) 1

end NullHelixWitness

/-! ### 3. Isometric Embeddings `ℝ³₂ ↪ ℝ⁴₂` and `ℝ³₂ ↪ ℝ⁵₃`, and Theorem 3.2 Witnesses -/

section EmbeddingWitness

private theorem secondFundamentalForm_eval_line {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : Vec3 → F) (B : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate)
    (hf : IsSemiRiemannianIsometricImmersion minkowski3Metric
      (flatNondegenerateMetric B hsymm hnd) f)
    (x : Vec3) (u v : TangentSpace 𝓘(ℝ, Vec3) x) {w : F}
    (hw : deriv (fun s : ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, F)
      (f (x + s • tangentSpaceCastModel 𝓘(ℝ, Vec3) x u))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, F) f (x + s • tangentSpaceCastModel 𝓘(ℝ, Vec3) x u)
        ((tangentSpaceCastModel 𝓘(ℝ, Vec3)
          (x + s • tangentSpaceCastModel 𝓘(ℝ, Vec3) x u)).symm
          (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v)))) 0 = w) :
    secondFundamentalForm f minkowski3Metric (flatNondegenerateMetric B hsymm hnd) x u v =
      (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm w := by
  let u₀ := tangentSpaceCastModel 𝓘(ℝ, Vec3) x u
  let v₀ := tangentSpaceCastModel 𝓘(ℝ, Vec3) x v
  let γ : ℝ → Vec3 := fun t ↦ x + t • u₀
  let V : ∀ r, TangentSpace 𝓘(ℝ, Vec3) (γ r) := fun r ↦
    (tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ r)).symm v₀
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hc : (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ s) (V s)) = fun _ ↦ v₀ :=
    funext fun s ↦ (tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ s)).apply_symm_apply v₀
  have hV : DifferentiableAt ℝ (sectionCoord ℝ (F := Vec3) γ V (γ 0)) 0 := by
    rw [sectionCoord_model_space, hc]; exact differentiableAt_const _
  have hgauss := gauss_alongCurve hf hγ hV (t := 0)
  have hγ0 : γ 0 = x := by simp [γ]
  have hvel0 : tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ 0) (curveVelocity 𝓘(ℝ, Vec3) γ 0) = u₀ := by
    have hd : HasDerivAt γ u₀ 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const u₀).const_add x
    rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]
    exact hd.deriv
  have hcov3 : alongCurve (I := 𝓘(ℝ, Vec3)) minkowski3Metric.leviCivitaConnection γ V 0 = 0 := by
    rw [minkowski3Metric, alongCurve_flatNondegenerateMetric_eq_deriv, hc, deriv_const, map_zero]
  rw [hcov3, map_zero, zero_add, alongCurve_flatNondegenerateMetric_eq_deriv] at hgauss
  dsimp only [Function.comp_apply] at hgauss
  rw [show deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, F) (f (γ s))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, F) f (γ s) (V s))) 0 = w from hw] at hgauss
  have hB : secondFundamentalForm f minkowski3Metric (flatNondegenerateMetric B hsymm hnd) (γ 0)
      (curveVelocity 𝓘(ℝ, Vec3) γ 0) (V 0) =
      secondFundamentalForm f minkowski3Metric (flatNondegenerateMetric B hsymm hnd) x u v := by
    have hu_eq : curveVelocity 𝓘(ℝ, Vec3) γ 0 =
        (tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ 0)).symm u₀ := by
      apply (tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ 0)).injective
      rw [hvel0, ContinuousLinearEquiv.apply_symm_apply]
    rw [hu_eq]
    change secondFundamentalForm f minkowski3Metric (flatNondegenerateMetric B hsymm hnd) (γ 0)
        ((tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ 0)).symm u₀)
        ((tangentSpaceCastModel 𝓘(ℝ, Vec3) (γ 0)).symm v₀) = _
    rw [hγ0, (tangentSpaceCastModel 𝓘(ℝ, Vec3) x).symm_apply_apply u,
      (tangentSpaceCastModel 𝓘(ℝ, Vec3) x).symm_apply_apply v]
  rw [hB] at hgauss
  change (tangentSpaceCastModel 𝓘(ℝ, F) (f (γ 0))).symm w = _ at hgauss
  rw [hγ0] at hgauss; exact hgauss.symm

/-- Continuous linear isometric embedding `ι : ℝ³₂ →L[ℝ] ℝ⁴₂`, `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂, 0)`. -/
@[expose] def embed3to4CLM : Vec3 →L[ℝ] Vec4 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 1)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 2))

@[simp] theorem embed3to4CLM_apply (x : Vec3) :
    embed3to4CLM x = mk4 (x 0) (x 1) (x 2) 0 := by
  ext i; fin_cases i <;>
    simp [embed3to4CLM, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]

/-- Underlying map `ι : ℝ³₂ → ℝ⁴₂` of the canonical isometric embedding. -/
@[expose] def embed3to4 (x : Vec3) : Vec4 := embed3to4CLM x

@[simp] theorem embed3to4_apply (x : Vec3) :
    embed3to4 x = mk4 (x 0) (x 1) (x 2) 0 := embed3to4CLM_apply x

theorem mfderiv_embed3to4 (x : Vec3) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 x =
      (tangentSpaceCastModel 𝓘(ℝ, Vec4) (embed3to4 x)).symm.toContinuousLinearMap ∘L
        (embed3to4CLM ∘L (tangentSpaceCastModel 𝓘(ℝ, Vec3) x).toContinuousLinearMap) := by
  change mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4CLM x = _
  rw [mfderiv_eq_fderiv, embed3to4CLM.fderiv]; rfl

theorem mfderiv_embed3to4_apply (x : Vec3) (v : TangentSpace 𝓘(ℝ, Vec3) x) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 x v =
      (tangentSpaceCastModel 𝓘(ℝ, Vec4) (embed3to4 x)).symm
        (embed3to4CLM (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v)) := by
  rw [mfderiv_embed3to4]; rfl

/-- `ι : ℝ³₂ ↪ ℝ⁴₂` is a smooth semi-Riemannian isometric immersion. -/
theorem isSemiRiemannianIsometricImmersion_embed3to4 :
    IsSemiRiemannianIsometricImmersion minkowski3Metric minkowski4Metric embed3to4 := by
  rw [isSemiRiemannianIsometricImmersion_def]
  refine ⟨embed3to4CLM.contMDiff, fun x u v ↦ ?_⟩
  rw [mfderiv_embed3to4_apply, mfderiv_embed3to4_apply]
  simp only [minkowski4Metric_apply, ContinuousLinearEquiv.apply_symm_apply,
    embed3to4CLM_apply, minkowski3Metric_apply, mk4_zero, mk4_one, mk4_two, mk4_three]
  ring

/-- The canonical second fundamental form of `ι : ℝ³₂ ↪ ℝ⁴₂` vanishes identically. -/
theorem secondFundamentalForm_embed3to4_eq_zero (x : Vec3)
    (u v : TangentSpace 𝓘(ℝ, Vec3) x) :
    secondFundamentalForm embed3to4 minkowski3Metric minkowski4Metric x u v = 0 := by
  refine (secondFundamentalForm_eval_line embed3to4 minkowski4Form minkowski4Form_isSymm
    minkowski4Form_nondegenerate isSemiRiemannianIsometricImmersion_embed3to4 x u v ?_).trans
    (map_zero _)
  have hc : (fun s : ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4)
      (embed3to4 (x + s • tangentSpaceCastModel 𝓘(ℝ, Vec3) x u))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4
        (x + s • tangentSpaceCastModel 𝓘(ℝ, Vec3) x u)
        ((tangentSpaceCastModel 𝓘(ℝ, Vec3)
          (x + s • tangentSpaceCastModel 𝓘(ℝ, Vec3) x u)).symm
          (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v)))) =
      fun _ ↦ embed3to4CLM (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v) := funext fun s ↦ by
    rw [mfderiv_embed3to4_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hc, deriv_const]

/-- `ι : ℝ³₂ ↪ ℝ⁴₂` is totally geodesic with respect to its canonical second fundamental form. -/
theorem isTotallyGeodesic_embed3to4 :
    IsTotallyGeodesic embed3to4 minkowski3Metric minkowski4Metric :=
  secondFundamentalForm_embed3to4_eq_zero

/-- `ι : ℝ³₂ ↪ ℝ⁴₂` is totally umbilical. -/
theorem isTotallyUmbilical_embed3to4 :
    IsTotallyUmbilical embed3to4 minkowski3Metric minkowski4Metric :=
  isTotallyUmbilical_of_isTotallyGeodesic isTotallyGeodesic_embed3to4

/-- The canonical mean curvature vector of `ι : ℝ³₂ ↪ ℝ⁴₂` vanishes identically. -/
theorem meanCurvature_embed3to4_eq_zero (x : Vec3) :
    meanCurvature embed3to4 minkowski3Metric minkowski4Metric x = 0 :=
  meanCurvature_eq_of_umbilical (by rw [finrank_euclideanSpace_fin]; norm_num)
    fun u v ↦ by rw [secondFundamentalForm_embed3to4_eq_zero, smul_zero]

/-- `ι : ℝ³₂ ↪ ℝ⁴₂` has parallel mean curvature. -/
theorem isParallelMeanCurvature_embed3to4 :
    IsParallelMeanCurvature embed3to4 minkowski3Metric minkowski4Metric :=
  isParallelMeanCurvature_of_isTotallyGeodesic isTotallyGeodesic_embed3to4

private theorem contMDiffOn_embed3to4_alongCurve {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → Vec3}
    {V : ∀ t, TangentSpace 𝓘(ℝ, Vec3) (γ t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3).tangent ∞
      (fun t ↦ TotalSpace.mk' Vec3 (γ t) (V t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4).tangent ∞
      (fun t ↦ TotalSpace.mk' Vec4 (embed3to4 (γ t))
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (γ t) (V t))) s := fun t₀ ht₀ ↦
  ((embed3to4CLM.contMDiff.contMDiffAt.contMDiffAt_tangentMap
    (X := TotalSpace.mk' Vec3 (γ t₀) _) le_rfl).comp t₀
    ((hV t₀ ht₀).contMDiffAt (hs.mem_nhds ht₀))).contMDiffWithinAt

/-- `ι : ℝ³₂ ↪ ℝ⁴₂` preserves every local 3D null helix `IsNullHelix3DOn` on `Ioo (-ε) ε`. -/
theorem embed3to4_preserves_nullHelix3DOn (γ : ℝ → Vec3) (ε h k₁ k₂ : ℝ)
    (hγ : IsNullHelix3DOn minkowski3Metric γ (Ioo (-ε) ε) h k₁ k₂) :
    IsNullHelix3DOn minkowski4Metric (embed3to4 ∘ γ) (Ioo (-ε) ε) h k₁ k₂ := by
  let s : Set ℝ := Ioo (-ε) ε; have hs : IsOpen s := isOpen_Ioo
  obtain ⟨⟨hγ_cont, hγ_null⟩, N, W, hN_cont, hW_cont, hframe, hfrenet⟩ := hγ
  let N' : ∀ t, TangentSpace 𝓘(ℝ, Vec4) ((embed3to4 ∘ γ) t) :=
    fun t ↦ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (γ t) (N t)
  let W' : ∀ t, TangentSpace 𝓘(ℝ, Vec4) ((embed3to4 ∘ γ) t) :=
    fun t ↦ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (γ t) (W t)
  have hvel : ∀ t ∈ s, curveVelocity 𝓘(ℝ, Vec4) (embed3to4 ∘ γ) t =
      mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (γ t) (curveVelocity 𝓘(ℝ, Vec3) γ t) := fun t ht ↦ by
    simp only [curveVelocity_apply]
    exact mfderiv_comp_apply t ((embed3to4CLM.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      (((hγ_cont t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)) _
  have hmetric := ((isSemiRiemannianIsometricImmersion_def minkowski3Metric minkowski4Metric
    embed3to4).mp isSemiRiemannianIsometricImmersion_embed3to4).2
  have hg {t : ℝ} (ht : t ∈ s) {V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, Vec3) (γ r)}
      (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := Vec3) γ V (γ t)) t) :=
    gauss_alongCurve_of_isSemiRiemannianIsometricImmersion
      isSemiRiemannianIsometricImmersion_embed3to4 hs hγ_cont ht hV
  refine ⟨⟨embed3to4CLM.contMDiff.comp_contMDiffOn hγ_cont, fun t ht ↦ ?_⟩,
    N', W', contMDiffOn_embed3to4_alongCurve hs hN_cont,
    contMDiffOn_embed3to4_alongCurve hs hW_cont, ?_, ?_⟩
  · rw [hvel t ht]
    refine ⟨(mfderiv_injective_of_isSemiRiemannianIsometricImmersion
        isSemiRiemannianIsometricImmersion_embed3to4 (γ t)).ne_iff' (map_zero _) |>.mpr
        (hγ_null t ht).1, ?_⟩
    dsimp only [Function.comp_apply]; rw [hmetric (γ t)]; exact (hγ_null t ht).2
  · intro t ht; rw [isNullFrenetFrame3DAt_iff]; dsimp only [N', W', Function.comp_apply]
    rw [hvel t ht, hmetric (γ t), hmetric (γ t), hmetric (γ t), hmetric (γ t),
      hmetric (γ t), hmetric (γ t)]
    exact hframe t ht
  · rw [hasNullFrenetEquations3DOn_iff]; intro t ht; dsimp only
    have hev : ∀ᶠ r in 𝓝 t, curveVelocity 𝓘(ℝ, Vec4) (embed3to4 ∘ γ) r =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (γ r) (curveVelocity 𝓘(ℝ, Vec3) γ r) :=
      Filter.eventually_of_mem (hs.mem_nhds ht) hvel
    refine ⟨?_, ?_, ?_⟩
    · rw [alongCurve_congr (I := 𝓘(ℝ, Vec4)) minkowski4Metric.leviCivitaConnection
          (embed3to4 ∘ γ) (curveVelocity 𝓘(ℝ, Vec4) (embed3to4 ∘ γ)) hev,
        hg ht (differentiableAt_sectionCoord_curveVelocityOn hs ht hγ_cont),
        secondFundamentalForm_embed3to4_eq_zero, add_zero, (hfrenet t ht).1,
        map_add, map_smul, map_smul, hvel t ht]
    · rw [hg ht (differentiableAt_sectionCoord_of_contMDiffOn hs ht hN_cont),
        secondFundamentalForm_embed3to4_eq_zero, add_zero, (hfrenet t ht).2.1,
        map_add, map_smul, map_smul]
    · rw [hg ht (differentiableAt_sectionCoord_of_contMDiffOn hs ht hW_cont),
        secondFundamentalForm_embed3to4_eq_zero, add_zero, (hfrenet t ht).2.2,
        map_add, map_smul, map_smul, hvel t ht]

/-- **Theorem 3.2 witness (null-helix preservation form)**: instantiating
`isTotallyGeodesic_of_isNullHelix3DOn_preserved` on `ι : ℝ³₂ ↪ ℝ⁴₂` with zero invented
hypotheses. -/
theorem isTotallyGeodesic_embed3to4_via_theorem32 :
    IsTotallyGeodesic embed3to4 minkowski3Metric minkowski4Metric :=
  isTotallyGeodesic_of_isNullHelix3DOn_preserved
    finrank_euclideanSpace_fin signature_snd_minkowski3Metric
    isSemiRiemannianIsometricImmersion_embed3to4
    fun γ ε h k₁ k₂ _ _ hγ ↦ ⟨h, k₁, k₂, embed3to4_preserves_nullHelix3DOn γ ε h k₁ k₂ hγ⟩

/-- **Theorem 3.2 witness (third-order null-helix form)**: instantiating
`isTotallyGeodesic_of_nullHelix_preserved` on `ι : ℝ³₂ ↪ ℝ⁴₂` with zero invented hypotheses. -/
theorem isTotallyGeodesic_embed3to4_via_thirdOrder :
    IsTotallyGeodesic embed3to4 minkowski3Metric minkowski4Metric :=
  isTotallyGeodesic_of_nullHelix_preserved
    finrank_euclideanSpace_fin signature_snd_minkowski3Metric
    isSemiRiemannianIsometricImmersion_embed3to4
    fun γ ε h k₁ k₂ _ _ hγ ↦
      ⟨h ^ 2 + 2 * k₁ * k₂, isThirdOrderNullHelixOn_of_isNullHelix3DOn isOpen_Ioo
        (embed3to4_preserves_nullHelix3DOn γ ε h k₁ k₂ hγ)⟩

private theorem hasDerivAt_mk4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ mk4 (f₀ s) (f₁ s) (f₂ s) (f₃ s)) (mk4 d₀ d₁ d₂ d₃) t := by
  have hsum : HasDerivAt (fun s ↦ f₀ s • mk4 1 0 0 0 + f₁ s • mk4 0 1 0 0 +
      f₂ s • mk4 0 0 1 0 + f₃ s • mk4 0 0 0 1)
      (d₀ • mk4 1 0 0 0 + d₁ • mk4 0 1 0 0 + d₂ • mk4 0 0 1 0 + d₃ • mk4 0 0 0 1) t :=
    (((h₀.smul_const (mk4 1 0 0 0)).add (h₁.smul_const (mk4 0 1 0 0))).add
      (h₂.smul_const (mk4 0 0 1 0))).add (h₃.smul_const (mk4 0 0 0 1))
  convert hsum using 1
  · funext s; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Lift `γ₄ = ι ∘ γ₃` of the null helix `γ₃` into `ℝ⁴₂`. -/
@[expose] def γ₄ : ℝ → Vec4 := embed3to4 ∘ nullHelixCurve3

/-- Lifted null transversal vector field `N₄ = dι(N)` along `γ₄`. -/
@[expose] def N₄ (t : ℝ) : TangentSpace 𝓘(ℝ, Vec4) (γ₄ t) :=
  mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (nullHelixCurve3 t) (nullHelixFrameN3 t)

/-- Orthonormal screen frame `W₄ = (dι(W), e₃)` (`m = 2`) along `γ₄` in `ℝ⁴₂`. -/
@[expose] def W₄ : Fin 2 → ∀ t, TangentSpace 𝓘(ℝ, Vec4) (γ₄ t)
  | 0 => fun t ↦ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (nullHelixCurve3 t) (nullHelixFrameW3 t)
  | 1 => fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t)).symm (mk4 0 0 0 1)

/-- Causal signs `ε₄ = (-1, 1)` for `W₄` in `ℝ⁴₂`. -/
@[expose] def ε₄ : Fin 2 → ℝ := ![(-1 : ℝ), 1]

private theorem curveVelocity_γ₄ (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t) (curveVelocity 𝓘(ℝ, Vec4) γ₄ t) =
      mk4 (Real.cos t) (Real.sin t) 1 0 := by
  have hd : HasDerivAt γ₄ (mk4 (Real.cos t) (Real.sin t) 1 0) t := by
    have h4 : γ₄ = fun s ↦ mk4 (Real.sin s) (-Real.cos s) s 0 := funext fun s ↦ by
      simp [γ₄, nullHelixCurve3]
    rw [h4]
    have h : HasDerivAt (fun s ↦ mk4 (Real.sin s) (-Real.cos s) s 0)
        (mk4 (Real.cos t) (- -Real.sin t) 1 0) t :=
      hasDerivAt_mk4 (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t).neg
        (hasDerivAt_id t) (hasDerivAt_const t 0)
    rwa [neg_neg] at h
  rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]
  exact hd.deriv

private theorem N₄_coord (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t) (N₄ t) = mk4 (Real.sin t) (-Real.cos t) 1 0 := by
  change tangentSpaceCastModel 𝓘(ℝ, Vec4) (embed3to4 (nullHelixCurve3 t))
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (nullHelixCurve3 t) (nullHelixFrameN3 t)) = _
  rw [mfderiv_embed3to4_apply, ContinuousLinearEquiv.apply_symm_apply, embed3to4CLM_apply]
  simp only [nullHelixFrameN3, ContinuousLinearEquiv.apply_symm_apply, mk3_zero, mk3_one, mk3_two]

private theorem W₄_zero_coord (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t) (W₄ 0 t) =
      mk4 (Real.sin t + Real.cos t) (-Real.cos t + Real.sin t) 1 0 := by
  change tangentSpaceCastModel 𝓘(ℝ, Vec4) (embed3to4 (nullHelixCurve3 t))
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec4) embed3to4 (nullHelixCurve3 t) (nullHelixFrameW3 t)) = _
  rw [mfderiv_embed3to4_apply, ContinuousLinearEquiv.apply_symm_apply, embed3to4CLM_apply]
  simp only [nullHelixFrameW3, ContinuousLinearEquiv.apply_symm_apply, mk3_zero, mk3_one, mk3_two]

/-- **Equation (2.4) witness**: `(γ₄, N₄, W₄, ε₄)` is a higher-dimensional (`m = 2`) null Frenet
frame along `γ₄` in `ℝ⁴₂`. -/
theorem isHigherNullFrenetFrameAt_witness (t : ℝ) :
    IsHigherNullFrenetFrameAt minkowski4Metric γ₄ N₄ W₄ ε₄ t := by
  have hsc := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [minkowski4Metric_apply, curveVelocity_γ₄, mk4_zero, mk4_one, mk4_two, mk4_three]
    linarith
  · simp only [minkowski4Metric_apply, N₄_coord, mk4_zero, mk4_one, mk4_two, mk4_three]; linarith
  · simp only [minkowski4Metric_apply, curveVelocity_γ₄, N₄_coord, mk4_zero, mk4_one, mk4_two,
      mk4_three]
    linarith
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [minkowski4Metric_apply, curveVelocity_γ₄, W₄_zero_coord, mk4_zero, mk4_one,
        mk4_two, mk4_three]
      linarith
    · simp only [minkowski4Metric_apply, curveVelocity_γ₄, W₄,
        ContinuousLinearEquiv.apply_symm_apply, mk4_zero, mk4_one, mk4_two, mk4_three]
      ring
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [minkowski4Metric_apply, N₄_coord, W₄_zero_coord, mk4_zero, mk4_one, mk4_two,
        mk4_three]
      linarith
    · simp only [minkowski4Metric_apply, N₄_coord, W₄, ContinuousLinearEquiv.apply_symm_apply,
        mk4_zero, mk4_one, mk4_two, mk4_three]
      ring
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [ε₄]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [W₄_zero_coord, ε₄]; linarith
    · simp only [minkowski4Metric_apply, W₄_zero_coord]; simp [W₄]
    · simp only [minkowski4Metric_apply, W₄_zero_coord]; simp [W₄]
    · simp [W₄, ε₄]

/-- **Equation (2.3) witness**: `(γ₄, N₄, W₄, ε₄)` satisfies the higher-dimensional null Frenet
equations in `ℝ⁴₂` with `h = 1` and `k = (-1, 1, 0, 0)`. -/
theorem hasHigherNullFrenetEquations_witness :
    HasHigherNullFrenetEquations (by norm_num : 2 ≤ 2) minkowski4Metric.leviCivitaConnection
      γ₄ N₄ W₄ ε₄ (fun _ ↦ 1) ![fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0] := by
  rw [hasHigherNullFrenetEquations_iff]; intro t; dsimp only
  have h02 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl; have h12 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have h04 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl; have h14 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  rw [h02, h12, h04, h14]
  have hdζ : deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s)
      (curveVelocity 𝓘(ℝ, Vec4) γ₄ s)) t = mk4 (-Real.sin t) (Real.cos t) 0 0 := by
    rw [show (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s) (curveVelocity 𝓘(ℝ, Vec4) γ₄ s)) =
        fun s ↦ mk4 (Real.cos s) (Real.sin s) 1 0 from funext curveVelocity_γ₄]
    exact (hasDerivAt_mk4 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
      (hasDerivAt_const t 1) (hasDerivAt_const t 0)).deriv
  have hdN : deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s) (N₄ s)) t =
      mk4 (Real.cos t) (Real.sin t) 0 0 := by
    rw [show (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s) (N₄ s)) =
        fun s ↦ mk4 (Real.sin s) (-Real.cos s) 1 0 from funext N₄_coord]
    have hd := hasDerivAt_mk4 (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t).neg
      (hasDerivAt_const t 1) (hasDerivAt_const t 0)
    rw [neg_neg] at hd; exact hd.deriv
  have hdW0 : deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s) (W₄ 0 s)) t =
      mk4 (Real.cos t - Real.sin t) (Real.sin t + Real.cos t) 0 0 := by
    rw [show (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s) (W₄ 0 s)) =
        fun s ↦ mk4 (Real.sin s + Real.cos s) (-Real.cos s + Real.sin s) 1 0 from
      funext W₄_zero_coord]
    have hd := hasDerivAt_mk4 ((Real.hasDerivAt_sin t).add (Real.hasDerivAt_cos t))
      ((Real.hasDerivAt_cos t).neg.add (Real.hasDerivAt_sin t))
      (hasDerivAt_const t 1) (hasDerivAt_const t 0)
    rw [neg_neg, ← sub_eq_add_neg] at hd; exact hd.deriv
  have hdW1 : deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ s) (W₄ 1 s)) t = 0 := by
    simp only [W₄, ContinuousLinearEquiv.apply_symm_apply, deriv_const]
  refine ⟨?_, ?_, ?_, ?_, fun i hi2 him ↦ by omega, fun hm3 ↦ by omega⟩
  · rw [minkowski4Metric, alongCurve_flatNondegenerateMetric_eq_deriv, hdζ]
    apply (tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t)).injective
    simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, curveVelocity_γ₄,
      W₄_zero_coord]
    ext i; fin_cases i <;> simp
  · rw [minkowski4Metric, alongCurve_flatNondegenerateMetric_eq_deriv, hdN]
    apply (tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t)).injective
    simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, N₄_coord, W₄_zero_coord]
    ext i; fin_cases i <;> simp
  · rw [minkowski4Metric, alongCurve_flatNondegenerateMetric_eq_deriv, hdW0]
    apply (tangentSpaceCastModel 𝓘(ℝ, Vec4) (γ₄ t)).injective
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp only [add_zero, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      curveVelocity_γ₄, N₄_coord]
    ext i; fin_cases i <;> simp [ε₄] <;> ring
  · rw [minkowski4Metric, alongCurve_flatNondegenerateMetric_eq_deriv, hdW1, map_zero, smul_zero,
      dite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    change (0 : TangentSpace 𝓘(ℝ, Vec4) (γ₄ t)) =
      (-0 : ℝ) • curveVelocity 𝓘(ℝ, Vec4) γ₄ t + (-0 : ℝ) • W₄ 0 t + 0 + 0
    simp only [neg_zero, zero_smul, add_zero]

/-- Coordinate model `ℝ⁵` for the 5-dimensional semi-Riemannian space `ℝ⁵₃` of index 3. -/
abbrev Vec5 := EuclideanSpace ℝ (Fin 5)

/-- Construct a vector in `Vec5` from five real coordinates. -/
@[expose] def mk5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : Vec5 :=
  WithLp.toLp 2 (fun i : Fin 5 ↦ match i with
    | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄)

@[simp] theorem mk5_zero (x₀ x₁ x₂ x₃ x₄ : ℝ) : mk5 x₀ x₁ x₂ x₃ x₄ 0 = x₀ := rfl
@[simp] theorem mk5_one (x₀ x₁ x₂ x₃ x₄ : ℝ) : mk5 x₀ x₁ x₂ x₃ x₄ 1 = x₁ := rfl
@[simp] theorem mk5_two (x₀ x₁ x₂ x₃ x₄ : ℝ) : mk5 x₀ x₁ x₂ x₃ x₄ 2 = x₂ := rfl
@[simp] theorem mk5_three (x₀ x₁ x₂ x₃ x₄ : ℝ) : mk5 x₀ x₁ x₂ x₃ x₄ 3 = x₃ := rfl
@[simp] theorem mk5_four (x₀ x₁ x₂ x₃ x₄ : ℝ) : mk5 x₀ x₁ x₂ x₃ x₄ 4 = x₄ := rfl

/-- Continuous bilinear form `-u₀ v₀ - u₁ v₁ + u₂ v₂ + u₃ v₃ - u₄ v₄` of index 3 on `ℝ⁵`. -/
@[expose] def minkowski5Form : Vec5 →L[ℝ] Vec5 →L[ℝ] ℝ :=
  -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight (EuclideanSpace.proj 0)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).smulRight (EuclideanSpace.proj 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight (EuclideanSpace.proj 2) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).smulRight (EuclideanSpace.proj 3) -
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight (EuclideanSpace.proj 4)

@[simp] theorem minkowski5Form_apply (u v : Vec5) :
    minkowski5Form u v = -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 - u 4 * v 4 := by
  simp only [minkowski5Form, sub_apply, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]; ring

theorem minkowski5Form_isSymm : minkowski5Form.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowski5Form_apply]; ring⟩

theorem minkowski5Form_nondegenerate : minkowski5Form.toBilinForm.Nondegenerate := by
  have hsep : minkowski5Form.toBilinForm.SeparatingLeft := by
    intro u hu; ext i; fin_cases i
    · simpa [minkowski5Form_apply] using hu (mk5 (-1) 0 0 0 0)
    · simpa [minkowski5Form_apply] using hu (mk5 0 (-1) 0 0 0)
    · simpa [minkowski5Form_apply] using hu (mk5 0 0 1 0 0)
    · simpa [minkowski5Form_apply] using hu (mk5 0 0 0 1 0)
    · simpa [minkowski5Form_apply] using hu (mk5 0 0 0 0 (-1))
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (minkowski5Form_isSymm.eq v u).trans (hv u)⟩

/-- Smooth nondegenerate metric of index 3 on `ℝ⁵`
(`g₅(u, v) = -u₀ v₀ - u₁ v₁ + u₂ v₂ + u₃ v₃ - u₄ v₄`). -/
def minkowski5Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Vec5)) (M := Vec5) :=
  flatNondegenerateMetric minkowski5Form minkowski5Form_isSymm minkowski5Form_nondegenerate

@[simp] theorem minkowski5Metric_apply (x : Vec5) (u v : TangentSpace 𝓘(ℝ, Vec5) x) :
    minkowski5Metric x u v =
      -(tangentSpaceCastModel 𝓘(ℝ, Vec5) x u 0) * (tangentSpaceCastModel 𝓘(ℝ, Vec5) x v 0) -
        (tangentSpaceCastModel 𝓘(ℝ, Vec5) x u 1) * (tangentSpaceCastModel 𝓘(ℝ, Vec5) x v 1) +
        (tangentSpaceCastModel 𝓘(ℝ, Vec5) x u 2) * (tangentSpaceCastModel 𝓘(ℝ, Vec5) x v 2) +
        (tangentSpaceCastModel 𝓘(ℝ, Vec5) x u 3) * (tangentSpaceCastModel 𝓘(ℝ, Vec5) x v 3) -
        (tangentSpaceCastModel 𝓘(ℝ, Vec5) x u 4) * (tangentSpaceCastModel 𝓘(ℝ, Vec5) x v 4) :=
  (flatNondegenerateMetric_apply minkowski5Form minkowski5Form_isSymm
    minkowski5Form_nondegenerate x u v).trans (minkowski5Form_apply u v)

/-- `minkowski5Metric` has negative inertia index `3` (index 3 semi-Riemannian manifold). -/
theorem sigNeg_minkowski5Metric (x : Vec5) :
    sigNeg (minkowski5Metric x).toBilinForm.toQuadraticMap = 3 := by
  let w : Fin 5 → ℝ := ![(-1), (-1), 1, 1, (-1)]
  have hequiv : QuadraticMap.Equivalent (minkowski5Metric x).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Vec5) x).toLinearEquiv.trans
      (EuclideanSpace.equiv (Fin 5) ℝ).toLinearEquiv, fun u ↦ ?_⟩
    simp [minkowski5Metric_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ, w]
    ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv]
  have hset : {i : Fin 5 | w i < 0} = ({0, 1, 4} : Set (Fin 5)) := by
    ext i; fin_cases i <;> simp [w]
  rw [hset]; simp

theorem signature_snd_minkowski5Metric (x : Vec5) :
    (minkowski5Metric.signature x).2 = 3 := by
  rw [minkowski5Metric.signature_snd x, sigNeg_minkowski5Metric x]

/-- Curved totally umbilical, non-totally-geodesic isometric immersion `ℝ³₂ ↪ ℝ⁵₃`:
`φ(x₀, x₁, x₂) = (x₀, x₁, x₂, q(x), q(x))` where `q(x) = (1/2)(-x₀² - x₁² + x₂²)`. -/
@[expose] def umbilicalEmbed3to5 (x : Vec3) : Vec5 :=
  mk5 (x 0) (x 1) (x 2)
    ((1 / 2 : ℝ) * (-x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2))
    ((1 / 2 : ℝ) * (-x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2))

@[simp] theorem umbilicalEmbed3to5_apply (x : Vec3) :
    umbilicalEmbed3to5 x =
      mk5 (x 0) (x 1) (x 2)
        ((1 / 2 : ℝ) * (-x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2))
        ((1 / 2 : ℝ) * (-x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2)) := rfl

/-- Null normal mean curvature vector field `η(x) = (0, 0, 0, 1, 1)` along `umbilicalEmbed3to5`. -/
@[expose] def umbilicalNormal3to5 (x : Vec3) :
    TangentSpace 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 x) :=
  (tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 x)).symm (mk5 0 0 0 1 1)

/-- Fréchet derivative of `umbilicalEmbed3to5` at `x : Vec3`. -/
@[expose] def umbilicalEmbed3to5FDeriv (x : Vec3) : Vec3 →L[ℝ] Vec5 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.basisFun (Fin 5) ℝ 0)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.basisFun (Fin 5) ℝ 1)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.basisFun (Fin 5) ℝ 2)) +
    ((-x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) -
        x 1 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
        x 2 • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).smulRight
      (EuclideanSpace.basisFun (Fin 5) ℝ 3 + EuclideanSpace.basisFun (Fin 5) ℝ 4))

@[simp] theorem umbilicalEmbed3to5FDeriv_apply (x v : Vec3) :
    umbilicalEmbed3to5FDeriv x v =
      mk5 (v 0) (v 1) (v 2)
        (-x 0 * v 0 - x 1 * v 1 + x 2 * v 2) (-x 0 * v 0 - x 1 * v 1 + x 2 * v 2) := by
  ext i; fin_cases i <;>
    simp [umbilicalEmbed3to5FDeriv, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]

theorem hasFDerivAt_umbilicalEmbed3to5 (x : Vec3) :
    HasFDerivAt umbilicalEmbed3to5 (umbilicalEmbed3to5FDeriv x) x := by
  let b : Fin 5 → Vec5 := EuclideanSpace.basisFun (Fin 5) ℝ
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : Vec3 ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hsq : ∀ j : Fin 3,
      HasFDerivAt (fun y : Vec3 ↦ y j ^ 2) ((2 * x j) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ by convert (hp j).pow 2 using 1; ext v; simp [EuclideanSpace.proj, smul_eq_mul]
  have hq : HasFDerivAt (fun y : Vec3 ↦ (1 / 2 : ℝ) * (-y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2))
      (-x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) -
        x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    convert (((hsq 0).neg.sub (hsq 1)).add (hsq 2)).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [EuclideanSpace.proj, smul_eq_mul]; ring
  have hsum : HasFDerivAt (fun y : Vec3 ↦ y 0 • b 0 + y 1 • b 1 + y 2 • b 2 +
      ((1 / 2 : ℝ) * (-y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2)) • (b 3 + b 4))
      (umbilicalEmbed3to5FDeriv x) x :=
    ((((hp 0).smul_const _).add ((hp 1).smul_const _)).add ((hp 2).smul_const _)).add
      (hq.smul_const _)
  convert hsum using 1; funext y; ext i; fin_cases i <;> simp [b]

theorem mfderiv_umbilicalEmbed3to5_apply (x : Vec3) (v : TangentSpace 𝓘(ℝ, Vec3) x) :
    mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec5) umbilicalEmbed3to5 x v =
      (tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 x)).symm
        (umbilicalEmbed3to5FDeriv x (tangentSpaceCastModel 𝓘(ℝ, Vec3) x v)) := by
  have hm : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec5) umbilicalEmbed3to5 x =
      (tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 x)).symm.toContinuousLinearMap ∘L
        (umbilicalEmbed3to5FDeriv x ∘L
          (tangentSpaceCastModel 𝓘(ℝ, Vec3) x).toContinuousLinearMap) :=
    (hasFDerivAt_umbilicalEmbed3to5 x).hasMFDerivAt.mfderiv
  rw [hm]; rfl

private theorem contMDiff_umbilicalEmbed3to5 :
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec5) ∞ umbilicalEmbed3to5 := by
  rw [contMDiff_iff_contDiff]
  let b : Fin 5 → Vec5 := EuclideanSpace.basisFun (Fin 5) ℝ
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y : Vec3 ↦ y j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hq : ContDiff ℝ ∞ (fun y : Vec3 ↦ (1 / 2 : ℝ) * (-y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2)) :=
    contDiff_const.mul ((((hp 0).pow 2).neg.sub ((hp 1).pow 2)).add ((hp 2).pow 2))
  have hsum : ContDiff ℝ ∞ (fun y : Vec3 ↦ y 0 • b 0 + y 1 • b 1 + y 2 • b 2 +
      ((1 / 2 : ℝ) * (-y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2)) • (b 3 + b 4)) :=
    ((((hp 0).smul contDiff_const).add ((hp 1).smul contDiff_const)).add
      ((hp 2).smul contDiff_const)).add (hq.smul contDiff_const)
  convert hsum using 1; funext y; ext i; fin_cases i <;> simp [b]

/-- `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` is a smooth semi-Riemannian isometric immersion. -/
theorem isSemiRiemannianIsometricImmersion_umbilicalEmbed3to5 :
    IsSemiRiemannianIsometricImmersion minkowski3Metric minkowski5Metric umbilicalEmbed3to5 := by
  rw [isSemiRiemannianIsometricImmersion_def]
  refine ⟨contMDiff_umbilicalEmbed3to5, fun x u v ↦ ?_⟩
  rw [mfderiv_umbilicalEmbed3to5_apply, mfderiv_umbilicalEmbed3to5_apply]
  simp only [minkowski5Metric_apply, ContinuousLinearEquiv.apply_symm_apply,
    umbilicalEmbed3to5FDeriv_apply, minkowski3Metric_apply, mk5_zero, mk5_one, mk5_two, mk5_three,
    mk5_four]
  ring

/-- The canonical second fundamental form of `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` equals
`B_x(u, v) = g₃(u, v) • η(x)`. -/
theorem secondFundamentalForm_umbilicalEmbed3to5 (x : Vec3)
    (u v : TangentSpace 𝓘(ℝ, Vec3) x) :
    secondFundamentalForm umbilicalEmbed3to5 minkowski3Metric minkowski5Metric x u v =
      minkowski3Metric x u v • umbilicalNormal3to5 x := by
  let u₀ := tangentSpaceCastModel 𝓘(ℝ, Vec3) x u
  let v₀ := tangentSpaceCastModel 𝓘(ℝ, Vec3) x v
  let c : ℝ := -(x 0 * v₀ 0) - x 1 * v₀ 1 + x 2 * v₀ 2
  let d : ℝ := -(u₀ 0 * v₀ 0) - u₀ 1 * v₀ 1 + u₀ 2 * v₀ 2
  have hc : (fun s : ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 (x + s • u₀))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec5) umbilicalEmbed3to5 (x + s • u₀)
        ((tangentSpaceCastModel 𝓘(ℝ, Vec3) (x + s • u₀)).symm v₀))) =
      fun s ↦ mk5 (v₀ 0) (v₀ 1) (v₀ 2) (c + s * d) (c + s * d) := funext fun s ↦ by
    rw [mfderiv_umbilicalEmbed3to5_apply, ContinuousLinearEquiv.apply_symm_apply,
      umbilicalEmbed3to5FDeriv_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;> simp [c, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hd_cd : HasDerivAt (fun s : ℝ ↦ c + s * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hd_vec : HasDerivAt
      (fun s : ℝ ↦ mk5 (v₀ 0) (v₀ 1) (v₀ 2) (c + s * d) (c + s * d)) (mk5 0 0 0 d d) 0 := by
    convert (hd_cd.smul_const (mk5 0 0 0 1 1)).const_add (mk5 (v₀ 0) (v₀ 1) (v₀ 2) 0 0) using 1
    · funext s; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
  have hw : deriv (fun s : ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 (x + s • u₀))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec5) umbilicalEmbed3to5 (x + s • u₀)
        ((tangentSpaceCastModel 𝓘(ℝ, Vec3) (x + s • u₀)).symm v₀))) 0 = mk5 0 0 0 d d := by
    rw [hc]; exact hd_vec.deriv
  refine (secondFundamentalForm_eval_line umbilicalEmbed3to5 minkowski5Form minkowski5Form_isSymm
    minkowski5Form_nondegenerate isSemiRiemannianIsometricImmersion_umbilicalEmbed3to5 x u v
    hw).trans ?_
  change (tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 x)).symm (mk5 0 0 0 d d) =
    minkowski3Metric x u v •
      (tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 x)).symm (mk5 0 0 0 1 1)
  rw [← map_smul]; congr 1; ext i; fin_cases i <;>
    simp [minkowski3Metric_apply, u₀, v₀, d, PiLp.smul_apply, smul_eq_mul]

/-- `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` is totally umbilical. -/
theorem isTotallyUmbilical_umbilicalEmbed3to5 :
    IsTotallyUmbilical umbilicalEmbed3to5 minkowski3Metric minkowski5Metric :=
  isTotallyUmbilical_of_eq_smul secondFundamentalForm_umbilicalEmbed3to5

/-- `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` has canonical mean curvature `umbilicalNormal3to5`. -/
theorem meanCurvature_umbilicalEmbed3to5 (x : Vec3) :
    meanCurvature umbilicalEmbed3to5 minkowski3Metric minkowski5Metric x =
      umbilicalNormal3to5 x :=
  meanCurvature_eq_of_umbilical (by rw [finrank_euclideanSpace_fin]; norm_num)
    (secondFundamentalForm_umbilicalEmbed3to5 x)

/-- `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` has parallel mean curvature (`∇^⊥ H = 0`). -/
theorem isParallelMeanCurvature_umbilicalEmbed3to5 :
    IsParallelMeanCurvature umbilicalEmbed3to5 minkowski3Metric minkowski5Metric := by
  intro γ _ t
  have hH : (fun r ↦ meanCurvature umbilicalEmbed3to5 minkowski3Metric minkowski5Metric (γ r)) =
      fun r ↦ umbilicalNormal3to5 (γ r) := funext fun r ↦ meanCurvature_umbilicalEmbed3to5 (γ r)
  rw [normalAlongCurve_apply, hH, minkowski5Metric, alongCurve_flatNondegenerateMetric_eq_deriv]
  dsimp only [Function.comp_apply]
  have hc : (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 (γ s))
      (umbilicalNormal3to5 (γ s))) = fun _ ↦ mk5 0 0 0 1 1 := funext fun s ↦ by
    simp only [umbilicalNormal3to5, ContinuousLinearEquiv.apply_symm_apply]
  rw [hc, deriv_const, map_zero, map_zero]

/-- `umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` is curved (not totally geodesic):
`B_0(e₂, e₂) = η(0) ≠ 0`. -/
theorem not_isTotallyGeodesic_umbilicalEmbed3to5 :
    ¬ IsTotallyGeodesic umbilicalEmbed3to5 minkowski3Metric minkowski5Metric := by
  intro hgeod
  let u : TangentSpace 𝓘(ℝ, Vec3) (0 : Vec3) :=
    (tangentSpaceCastModel 𝓘(ℝ, Vec3) (0 : Vec3)).symm (mk3 0 0 1)
  have h0 := congrArg (fun z ↦ tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 0) z 3)
    (hgeod (0 : Vec3) u u)
  rw [secondFundamentalForm_umbilicalEmbed3to5] at h0
  simp only [u, umbilicalNormal3to5, minkowski3Metric_apply, ContinuousLinearEquiv.apply_symm_apply,
    mk3_zero, mk3_one, mk3_two, map_smul, PiLp.smul_apply, smul_eq_mul, mk5_three, map_zero,
    PiLp.zero_apply] at h0
  norm_num at h0

/-- **Theorem 3.2 sharpness witness**: the genuine curved isometric immersion
`umbilicalEmbed3to5 : ℝ³₂ ↪ ℝ⁵₃` is totally umbilical with parallel null mean curvature, yet is
not totally geodesic and violates Eq. (3.38). -/
theorem totallyUmbilical_not_totallyGeodesic_witness :
    IsTotallyUmbilical umbilicalEmbed3to5 minkowski3Metric minkowski5Metric ∧
      IsParallelMeanCurvature umbilicalEmbed3to5 minkowski3Metric minkowski5Metric ∧
      ¬ IsTotallyGeodesic umbilicalEmbed3to5 minkowski3Metric minkowski5Metric ∧
      ∃ (Q : Vec3) (ξᵢ ξⱼ ξₖ : TangentSpace 𝓘(ℝ, Vec3) Q),
        IsPointwiseNullFrenetFrame3D minkowski3Metric Q ξᵢ ξⱼ ξₖ ∧
          (4 : ℝ) • secondFundamentalForm umbilicalEmbed3to5 minkowski3Metric minkowski5Metric
            Q ξᵢ ξⱼ +
          (3 : ℝ) • secondFundamentalForm umbilicalEmbed3to5 minkowski3Metric minkowski5Metric
            Q ξₖ ξₖ ≠ 0 := by
  refine ⟨isTotallyUmbilical_umbilicalEmbed3to5, isParallelMeanCurvature_umbilicalEmbed3to5,
    not_isTotallyGeodesic_umbilicalEmbed3to5, ?_⟩
  let Q : Vec3 := 0
  let ξᵢ : TangentSpace 𝓘(ℝ, Vec3) Q := (tangentSpaceCastModel 𝓘(ℝ, Vec3) Q).symm (mk3 1 0 1)
  let ξⱼ : TangentSpace 𝓘(ℝ, Vec3) Q := (tangentSpaceCastModel 𝓘(ℝ, Vec3) Q).symm (mk3 0 (-1) 1)
  let ξₖ : TangentSpace 𝓘(ℝ, Vec3) Q := (tangentSpaceCastModel 𝓘(ℝ, Vec3) Q).symm (mk3 1 (-1) 1)
  refine ⟨Q, ξᵢ, ξⱼ, ξₖ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun h0 ↦ ?_⟩
  all_goals try
    (simp only [Q, ξᵢ, ξⱼ, ξₖ, minkowski3Metric_apply,
      ContinuousLinearEquiv.apply_symm_apply, mk3_zero, mk3_one, mk3_two]; norm_num)
  have h3 := congrArg
    (fun z ↦ tangentSpaceCastModel 𝓘(ℝ, Vec5) (umbilicalEmbed3to5 Q) z 3) h0
  rw [secondFundamentalForm_umbilicalEmbed3to5, secondFundamentalForm_umbilicalEmbed3to5] at h3
  simp only [Q, ξᵢ, ξⱼ, ξₖ, umbilicalNormal3to5, minkowski3Metric_apply,
    ContinuousLinearEquiv.apply_symm_apply, mk3_zero, mk3_one, mk3_two, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk5_three, map_zero, PiLp.zero_apply] at h3
  norm_num at h3

end EmbeddingWitness

/-! ### 4. Case-1 Counterexamples for Theorem 3.1 and Theorem 3.2 -/

section Counterexamples

/-- Null geodesic helix `γ_g(t) = (exp t, 0, exp t)` in `ℝ³₂` with curvatures `(1, 0, 0)`. -/
@[expose] def nullGeodesic3 (t : ℝ) : Vec3 := mk3 (Real.exp t) 0 (Real.exp t)

/-- Transversal null field `N_g(t) = (-(1/2) exp (-t), 0, (1/2) exp (-t))` along
`nullGeodesic3`. -/
@[expose] def nullGeodesicFrameN3 (t : ℝ) : TangentSpace 𝓘(ℝ, Vec3) (nullGeodesic3 t) :=
  (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 t)).symm
    (mk3 (-(1 / 2 : ℝ) * Real.exp (-t)) 0 ((1 / 2 : ℝ) * Real.exp (-t)))

/-- Unit timelike screen field `W_g(t) = (0, 1, 0)` along `nullGeodesic3`. -/
@[expose] def nullGeodesicFrameW3 (t : ℝ) : TangentSpace 𝓘(ℝ, Vec3) (nullGeodesic3 t) :=
  (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 t)).symm (mk3 0 1 0)

private theorem curveVelocity_nullGeodesic3 (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 t)
      (curveVelocity 𝓘(ℝ, Vec3) nullGeodesic3 t) = mk3 (Real.exp t) 0 (Real.exp t) := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]
  exact (hasDerivAt_mk3 (Real.hasDerivAt_exp t) (hasDerivAt_const t 0)
    (Real.hasDerivAt_exp t)).deriv

private theorem hasDerivAt_nullGeodesicFrameN3 (t : ℝ) :
    HasDerivAt (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 s)
        (nullGeodesicFrameN3 s))
      (mk3 ((1 / 2 : ℝ) * Real.exp (-t)) 0 (-(1 / 2 : ℝ) * Real.exp (-t))) t := by
  have hd_em : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1 <;> [rfl; ring]
  have h0 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-s))
      ((1 / 2 : ℝ) * Real.exp (-t)) t := by convert hd_em.const_mul (-(1 / 2 : ℝ)) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-s))
      (-(1 / 2 : ℝ) * Real.exp (-t)) t := by convert hd_em.const_mul (1 / 2 : ℝ) using 1; ring
  rw [show (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 s) (nullGeodesicFrameN3 s)) =
      fun s ↦ mk3 (-(1 / 2 : ℝ) * Real.exp (-s)) 0 ((1 / 2 : ℝ) * Real.exp (-s)) from
    funext fun s ↦ by simp only [nullGeodesicFrameN3, ContinuousLinearEquiv.apply_symm_apply]]
  exact hasDerivAt_mk3 h0 (hasDerivAt_const t 0) h2

/-- `nullGeodesic3` is a regular smooth null curve in `ℝ³₂`. -/
theorem isNullCurve_nullGeodesic3 : IsNullCurve minkowski3Metric nullGeodesic3 := by
  refine ⟨contMDiff_mk3 Real.contDiff_exp contDiff_const Real.contDiff_exp, fun t ↦ ⟨?_, ?_⟩⟩
  · intro h0
    have h2 := congrArg (fun v ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 t) v 2) h0
    rw [curveVelocity_nullGeodesic3] at h2; simp [Real.exp_ne_zero t] at h2
  · simp only [minkowski3Metric_apply, curveVelocity_nullGeodesic3, mk3_zero, mk3_one, mk3_two]
    ring

private theorem isNullFrenetFrame3D_nullGeodesic3 :
    IsNullFrenetFrame3D minkowski3Metric nullGeodesic3
      nullGeodesicFrameN3 nullGeodesicFrameW3 := fun t ↦ by
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [minkowski3Metric_apply, curveVelocity_nullGeodesic3, nullGeodesicFrameN3,
    nullGeodesicFrameW3, ContinuousLinearEquiv.apply_symm_apply, mk3_zero, mk3_one, mk3_two]
  all_goals linarith [hexp]

private theorem hasNullFrenetEquations3D_nullGeodesic3 :
    HasNullFrenetEquations3D minkowski3Metric.leviCivitaConnection nullGeodesic3
      nullGeodesicFrameN3 nullGeodesicFrameW3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [hasNullFrenetEquations3D_iff]; intro t; dsimp only
  have hdζ : deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 s)
      (curveVelocity 𝓘(ℝ, Vec3) nullGeodesic3 s)) t = mk3 (Real.exp t) 0 (Real.exp t) := by
    rw [show (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 s)
        (curveVelocity 𝓘(ℝ, Vec3) nullGeodesic3 s)) =
      fun s ↦ mk3 (Real.exp s) 0 (Real.exp s) from funext curveVelocity_nullGeodesic3]
    exact (hasDerivAt_mk3 (Real.hasDerivAt_exp t) (hasDerivAt_const t 0)
      (Real.hasDerivAt_exp t)).deriv
  have hdW : deriv (fun s ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 s)
      (nullGeodesicFrameW3 s)) t = 0 := by
    simp only [nullGeodesicFrameW3, ContinuousLinearEquiv.apply_symm_apply, deriv_const]
  simp only [minkowski3Metric, alongCurve_flatNondegenerateMetric_eq_deriv, hdζ,
    (hasDerivAt_nullGeodesicFrameN3 t).deriv, hdW, one_smul, neg_one_smul, zero_smul, add_zero]
  refine ⟨?_, ?_, by simp⟩
  · apply (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 t)).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, curveVelocity_nullGeodesic3]
  · apply (tangentSpaceCastModel 𝓘(ℝ, Vec3) (nullGeodesic3 t)).injective
    simp only [map_neg, ContinuousLinearEquiv.apply_symm_apply, nullGeodesicFrameN3]
    ext i; fin_cases i <;> simp

/-- `nullGeodesic3` is a 3D null helix in `ℝ³₂` with constant curvatures `(1, 0, 0)`. -/
theorem isNullHelix3D_nullGeodesic3 : IsNullHelix3D minkowski3Metric nullGeodesic3 1 0 0 :=
  ⟨isNullCurve_nullGeodesic3, nullGeodesicFrameN3, nullGeodesicFrameW3,
    fun s ↦ by
      rw [sectionCoord_model_space]; exact (hasDerivAt_nullGeodesicFrameN3 s).differentiableAt,
    fun s ↦ by
      rw [sectionCoord_model_space, show (fun r ↦ tangentSpaceCastModel 𝓘(ℝ, Vec3)
        (nullGeodesic3 r) (nullGeodesicFrameW3 r)) = fun _ ↦ mk3 0 1 0 from funext fun r ↦ by
          simp only [nullGeodesicFrameW3, ContinuousLinearEquiv.apply_symm_apply]]
      exact differentiableAt_const _,
    isNullFrenetFrame3D_nullGeodesic3, hasNullFrenetEquations3D_nullGeodesic3⟩

/-- `nullGeodesic3` satisfies `IsThirdOrderNullHelix minkowski3Metric nullGeodesic3 1`. -/
theorem isThirdOrderNullHelix_nullGeodesic3 :
    IsThirdOrderNullHelix minkowski3Metric nullGeodesic3 1 := fun t ↦ by
  obtain ⟨hγ, N, W, hN_c, hW_c, _, heq⟩ := isNullHelix3D_nullGeodesic3
  simpa using alongCurve_three_zeta_of_nullFrenet3D
    (differentiableAt_sectionCoord_curveVelocity hγ.1) hN_c hW_c heq t

/-- **Theorem 3.1 forward Case-1 counterexample**: `h ≠ 0` without `k₁ ≠ 0` and `k₂ ≠ 0`
yields `g(∇_ζ ζ, ∇_ζ ζ) = 0` and `g(∇_ζ N, ∇_ζ N) = 0`, violating `< 0`. -/
theorem theorem_3_1_forward_ineq_counterexample :
    ∃ (h k₁ k₂ : ℝ) (N W : ∀ t, TangentSpace 𝓘(ℝ, Vec3) (nullGeodesic3 t)),
      h ≠ 0 ∧ IsNullHelix3D minkowski3Metric nullGeodesic3 h k₁ k₂ ∧
      IsNullFrenetFrame3D minkowski3Metric nullGeodesic3 N W ∧
      HasNullFrenetEquations3D minkowski3Metric.leviCivitaConnection nullGeodesic3 N W
        (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) ∧
      ∀ t : ℝ,
        let cov := minkowski3Metric.leviCivitaConnection
        let ζ := curveVelocity 𝓘(ℝ, Vec3) nullGeodesic3
        minkowski3Metric (nullGeodesic3 t) (alongCurve cov nullGeodesic3 ζ t)
            (alongCurve cov nullGeodesic3 ζ t) = 0 ∧
          ¬ minkowski3Metric (nullGeodesic3 t) (alongCurve cov nullGeodesic3 ζ t)
              (alongCurve cov nullGeodesic3 ζ t) < 0 ∧
          minkowski3Metric (nullGeodesic3 t) (alongCurve cov nullGeodesic3 N t)
              (alongCurve cov nullGeodesic3 N t) = 0 ∧
          ¬ minkowski3Metric (nullGeodesic3 t) (alongCurve cov nullGeodesic3 N t)
              (alongCurve cov nullGeodesic3 N t) < 0 := by
  refine ⟨1, 0, 0, nullGeodesicFrameN3, nullGeodesicFrameW3, one_ne_zero,
    isNullHelix3D_nullGeodesic3, isNullFrenetFrame3D_nullGeodesic3,
    hasNullFrenetEquations3D_nullGeodesic3, fun t ↦ ?_⟩
  obtain ⟨h1, h2, _, _, _⟩ := inner_formulas_of_nullFrenet3D
    isNullFrenetFrame3D_nullGeodesic3 hasNullFrenetEquations3D_nullGeodesic3 t
  rw [show -(0 ^ 2 : ℝ) = 0 by norm_num] at h1 h2
  exact ⟨h1, by rw [h1]; exact lt_irrefl 0, h2, by rw [h2]; exact lt_irrefl 0⟩

/-- **Theorem 3.1 forward independent Case-1 counterexample (`k₂ = 0`)**: even when `h ≠ 0` and
`k₁ ≠ 0` (`(h, k₁, k₂) = (1, 1, 0)`), `k₂ = 0` yields `g(∇_ζ N, ∇_ζ N) = 0` on `(-ε, ε)`. -/
theorem theorem_3_1_forward_k2_zero_counterexample :
    ∃ (ε : ℝ) (γ : ℝ → Vec3) (N W : ∀ t, TangentSpace 𝓘(ℝ, Vec3) (γ t)),
      0 < ε ∧ IsNullHelix3DOn minkowski3Metric γ (Ioo (-ε) ε) 1 1 0 ∧
      IsNullFrenetFrame3DOn minkowski3Metric γ N W (Ioo (-ε) ε) ∧
      HasNullFrenetEquations3DOn minkowski3Metric.leviCivitaConnection γ N W
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε,
        minkowski3Metric (γ t) (alongCurve minkowski3Metric.leviCivitaConnection γ N t)
            (alongCurve minkowski3Metric.leviCivitaConnection γ N t) = 0 ∧
          ¬ minkowski3Metric (γ t) (alongCurve minkowski3Metric.leviCivitaConnection γ N t)
              (alongCurve minkowski3Metric.leviCivitaConnection γ N t) < 0 := by
  obtain ⟨ξᵢ, ξⱼ, ξₖ, hframe⟩ := exists_pointwiseNullFrenetFrame3D
    finrank_euclideanSpace_fin signature_snd_minkowski3Metric (0 : Vec3)
  obtain ⟨ε, γ, N, W, hε, _, _, _, _, hnull, hN, hW, hframeOn, hfrenet⟩ :=
    exists_local_nullHelix3D_of_pointwiseFrame (0 : Vec3) hframe 1 1 0
  refine ⟨ε, γ, N, W, hε, ⟨hnull, N, W, hN, hW, hframeOn, hfrenet⟩, hframeOn, hfrenet,
    fun t ht ↦ ?_⟩
  have h0 : minkowski3Metric (γ t) (alongCurve minkowski3Metric.leviCivitaConnection γ N t)
      (alongCurve minkowski3Metric.leviCivitaConnection γ N t) = 0 := by
    rw [(hfrenet t ht).2.1]
    simp only [zero_smul, add_zero, neg_one_smul, map_neg, neg_apply, neg_neg,
      (hframeOn t ht).2.1]
  exact ⟨h0, by rw [h0]; exact lt_irrefl 0⟩

/-- **Theorem 3.1 converse Case-1 counterexample**: without `hne0 : g(∇_ζ ζ, ∇_ζ ζ) ≠ 0`,
`nullGeodesic3` satisfies `∇_ζ³ ζ = 1 • ∇_ζ ζ`, yet admits no null Frenet frame with `0 < K₁`. -/
theorem theorem_3_1_converse_counterexample :
    IsNullCurve minkowski3Metric nullGeodesic3 ∧
      IsThirdOrderNullHelix minkowski3Metric nullGeodesic3 1 ∧
      minkowski3Metric (nullGeodesic3 0)
        (alongCurve minkowski3Metric.leviCivitaConnection nullGeodesic3
          (curveVelocity 𝓘(ℝ, Vec3) nullGeodesic3) 0)
        (alongCurve minkowski3Metric.leviCivitaConnection nullGeodesic3
          (curveVelocity 𝓘(ℝ, Vec3) nullGeodesic3) 0) = 0 ∧
      ¬ ∃ (K₁ K₂ H_const : ℝ) (N W : ∀ t, TangentSpace 𝓘(ℝ, Vec3) (nullGeodesic3 t)),
        0 < K₁ ∧ IsNullFrenetFrame3D minkowski3Metric nullGeodesic3 N W ∧
        HasNullFrenetEquations3D minkowski3Metric.leviCivitaConnection nullGeodesic3 N W
          (fun _ ↦ H_const) (fun _ ↦ K₁) (fun _ ↦ K₂) := by
  refine ⟨isNullCurve_nullGeodesic3, isThirdOrderNullHelix_nullGeodesic3, ?_, ?_⟩
  · obtain ⟨h1, _, _, _, _⟩ := inner_formulas_of_nullFrenet3D
      isNullFrenetFrame3D_nullGeodesic3 hasNullFrenetEquations3D_nullGeodesic3 0
    simpa using h1
  · rintro ⟨K₁, K₂, H_const, N, W, hK₁, hframe, hfrenet⟩
    obtain ⟨h1, _, _, _, _⟩ := inner_formulas_of_nullFrenet3D hframe hfrenet 0
    obtain ⟨h0, _, _, _, _⟩ := inner_formulas_of_nullFrenet3D
      isNullFrenetFrame3D_nullGeodesic3 hasNullFrenetEquations3D_nullGeodesic3 0
    norm_num at h0; have hsq : -(K₁ ^ 2) = 0 := h1.symm.trans h0; nlinarith

/-- Smooth Riemannian Euclidean metric on `ℝ⁴`. -/
def euclidean4Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Vec4)) (M := Vec4) :=
  flatNondegenerateMetric (innerSL ℝ) ⟨fun u v ↦ real_inner_comm v u⟩
    ⟨fun u hu ↦ inner_self_eq_zero.mp (hu u), fun v hv ↦ inner_self_eq_zero.mp (hv v)⟩

@[simp] theorem euclidean4Metric_apply (x : Vec4) (u v : TangentSpace 𝓘(ℝ, Vec4) x) :
    euclidean4Metric x u v =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, Vec4) x u)
        (tangentSpaceCastModel 𝓘(ℝ, Vec4) x v) :=
  flatNondegenerateMetric_apply (innerSL ℝ) _ _ x u v

/-- **Theorem 3.2 Riemannian obstruction witness**: `ℝ³₂` admits no semi-Riemannian isometric
immersion into Euclidean `ℝ⁴`. -/
theorem not_isSemiRiemannianIsometricImmersion_minkowski3_to_euclidean4 :
    ∀ f : Vec3 → Vec4, ¬ IsSemiRiemannianIsometricImmersion minkowski3Metric euclidean4Metric f :=
  fun f ↦ not_isSemiRiemannianIsometricImmersion_of_riemannian
    finrank_euclideanSpace_fin signature_snd_minkowski3Metric fun y v ↦ by
      rw [euclidean4Metric_apply]; exact real_inner_self_nonneg

end Counterexamples

end Papers.arxiv_2511_16267
