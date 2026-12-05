module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13852.SpacelikeImmersion
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# General Relativity Gauss and Weingarten Theory (`arXiv:2508.13852`)

Ambient covariant derivative along an immersion `ψ : S → N`, second fundamental form `II`,
shape operator `A_ζ`, normal connection `∇^⊥`, Gauss and Weingarten formulas, Weingarten
duality, null expansion `θ_ζ`, and mean curvature vector `H`
(Section 3 of `arXiv:2508.13852v1`).

## Main declarations

- `ambientCovDerivAlong`, `continuousLinearMapAt_ambientCovDerivAlong`,
  `alongCurve_comp_eq_ambientCovDerivAlong`, `ambientCovDerivAlong_comp_ambient`,
  `mvfderiv_apply_ambientCovDerivAlong`, `ambientCovDerivAlong_mfderiv_sub_comm`.
- `secondFundForm`, `secondFundForm_symm`, `gauss_formula`.
- `shapeOp`, `normalConn`, `weingarten_formula`, `inner_shapeOp_eq_apply_secondFundForm`,
  `shapeOp_isSymmetric`, `shapeOp_add`, `shapeOp_smul_fun`, `normalConn_add`,
  `normalConn_smul_fun`.
- `nullExpansion`, `meanCurvatureVec`, `apply_meanCurvatureVec_eq_nullExpansion`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section GaussWeingarten

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  [IsManifold I_S ∞ S] [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  (g_amb : ContMDiffNondegenerateMetric (I := I_N) (M := N))

/-- **Ambient Levi-Civita covariant derivative along `ψ`**, differentiating any vector field
`V : Π q : S, T_{ψ(q)} N` along the maximal geodesic of `S` starting at `(p, u)`. -/
def ambientCovDerivAlong (ψ : S → N)
    (V : Π q : S, TangentSpace I_N (ψ q)) (p : S) (u : TangentSpace I_S p) :
    TangentSpace I_N (ψ p) :=
  CovariantDerivative.alongCurve g_amb.leviCivitaConnection
    (ψ ∘ maximalGeodesic I_S S p u) (fun t ↦ V (maximalGeodesic I_S S p u t)) 0

/-- Unfolding lemma for `ambientCovDerivAlong`. -/
lemma ambientCovDerivAlong_def (ψ : S → N)
    (V : Π q : S, TangentSpace I_N (ψ q)) (p : S) (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ V p u =
      CovariantDerivative.alongCurve g_amb.leviCivitaConnection
        (ψ ∘ maximalGeodesic I_S S p u) (fun t ↦ V (maximalGeodesic I_S S p u t)) 0 := by rfl

variable {I_S g_amb}

section MaximalGeodesicProps
variable [I_S.Boundaryless] [T2Space S]

private lemma maximalGeodesic_zero_props (p : S) (u : TangentSpace I_S p) :
    let γ := maximalGeodesic I_S S p u
    geodesicInterval I_S S p u ∈ 𝓝 (0 : ℝ) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I_S γ 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (curveVelocity I_S γ 0)) ∧
      γ 0 = p ∧ HEq (curveVelocity I_S γ 0) u := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p u
  have hs : geodesicInterval I_S S p u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I_S (maximalGeodesic I_S S p u) 0 :=
    (hgeo.hasMFDerivAt_zero hs).mdifferentiableAt
  refine ⟨hs, hasMFDerivAt_curveVelocity hd, maximalGeodesic_zero p u, ?_⟩
  rw [← curveVelocityWithin_of_mem_nhds hs]; exact hgeo.velocity_heq

omit [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
private theorem continuousLinearMapAt_alongCurve_along_self
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {γ : ℝ → S} {t : ℝ}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ t) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (ψ (γ t))
    let vCoord : S → E_N := fun q ↦ e_N.continuousLinearMapAt ℝ (ψ q) (V q)
    let ψ_chart : S → E_N := extChartAt I_N (ψ (γ t)) ∘ ψ
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N)
      (g_amb.leviCivitaConnection.isCovariantDerivativeOn (s := e_N.baseSet))
    e_N.continuousLinearMapAt ℝ (ψ (γ t))
        (CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
          (fun r ↦ V (γ r)) t) =
      mvfderiv I_S vCoord (γ t) (curveVelocity I_S γ t) +
        Γ_N (ψ (γ t)) (e_N.continuousLinearMapAt ℝ (ψ (γ t)) (V (γ t)))
          (mvfderiv I_S ψ_chart (γ t) (curveVelocity I_S γ t)) := by
  intro e_N vCoord ψ_chart Γ_N
  have hVtot := hV; rw [mdifferentiableAt_totalSpace] at hVtot
  have hmem_base := mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ψ (γ t))
  have hmem_chart := mem_chart_source H_N (ψ (γ t))
  have hvCoord_diff : MDiffAt vCoord (γ t) := by
    refine hVtot.2.congr_of_eventuallyEq ?_
    filter_upwards [hVtot.1.continuousAt.preimage_mem_nhds (e_N.open_baseSet.mem_nhds hmem_base)]
      with q hq
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e_N hq (V q)
  have hderiv_sec :
      HasDerivAt (sectionCoord ℝ (F := E_N) (ψ ∘ γ) (fun r ↦ V (γ r)) (ψ (γ t)))
        (mvfderiv I_S vCoord (γ t) (curveVelocity I_S γ t)) t := by
    have h1 := hasDerivAt_comp_curve hvCoord_diff (hasMFDerivAt_curveVelocity hγ)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp [sectionCoord_apply, vCoord, e_N])
  have hderiv_chart : HasDerivAt (extChartAt I_N (ψ (γ t)) ∘ (ψ ∘ γ))
      (mvfderiv I_S ψ_chart (γ t) (curveVelocity I_S γ t)) t :=
    hasDerivAt_comp_curve ((mdifferentiableAt_extChartAt hmem_chart).comp (γ t) hVtot.1)
      (hasMFDerivAt_curveVelocity hγ)
  have hC := CovariantDerivative.continuousLinearMapAt_alongCurveWithin
    g_amb.leviCivitaConnection (γ := ψ ∘ γ) (s := Set.univ) (t := t)
    (C := e_N.continuousLinearMapAt ℝ (ψ (γ t))) rfl (fun r ↦ V (γ r))
  dsimp only [Function.comp_apply] at hC
  rw [alongCurveWithin_univ, derivWithin_univ, derivWithin_univ, hderiv_sec.deriv,
    hderiv_chart.deriv] at hC
  exact hC

omit [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
private theorem continuousLinearMapAt_alongCurve_along
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    {γ : ℝ → S} {t : ℝ} (hγt : γ t = p) (u : TangentSpace I_S p)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ t) (hu : HEq (curveVelocity I_S γ t) u) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (ψ p)
    let vCoord : S → E_N := fun q ↦ e_N.continuousLinearMapAt ℝ (ψ q) (V q)
    let ψ_chart : S → E_N := extChartAt I_N (ψ p) ∘ ψ
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N)
      (g_amb.leviCivitaConnection.isCovariantDerivativeOn (s := e_N.baseSet))
    e_N.continuousLinearMapAt ℝ (ψ p)
        (CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
          (fun r ↦ V (γ r)) t) =
      mvfderiv I_S vCoord p u +
        Γ_N (ψ p) (e_N.continuousLinearMapAt ℝ (ψ p) (V p)) (mvfderiv I_S ψ_chart p u) := by
  rcases hγt with rfl; rcases heq_iff_eq.mp hu with rfl
  exact continuousLinearMapAt_alongCurve_along_self hV hγ

/-- Trivialization coordinate reading of `ambientCovDerivAlong`. -/
theorem continuousLinearMapAt_ambientCovDerivAlong
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p) (u : TangentSpace I_S p) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (ψ p)
    let vCoord : S → E_N := fun q ↦ e_N.continuousLinearMapAt ℝ (ψ q) (V q)
    let ψ_chart : S → E_N := extChartAt I_N (ψ p) ∘ ψ
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N)
      (g_amb.leviCivitaConnection.isCovariantDerivativeOn (s := e_N.baseSet))
    e_N.continuousLinearMapAt ℝ (ψ p) (ambientCovDerivAlong I_S g_amb ψ V p u) =
      mvfderiv I_S vCoord p u +
        Γ_N (ψ p) (e_N.continuousLinearMapAt ℝ (ψ p) (V p)) (mvfderiv I_S ψ_chart p u) := by
  obtain ⟨_, hγ, hγ0, hu⟩ := maximalGeodesic_zero_props p u
  rw [ambientCovDerivAlong_def]
  exact continuousLinearMapAt_alongCurve_along hV hγ0 u hγ.mdifferentiableAt hu

/-- Along any differentiable curve `γ` in `S`, `alongCurve` along `ψ ∘ γ` equals
`ambientCovDerivAlong` evaluated on `curveVelocity I_S γ t`. -/
theorem alongCurve_comp_eq_ambientCovDerivAlong
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {γ : ℝ → S} {t : ℝ}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ t) :
    CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ) (fun r ↦ V (γ r)) t =
      ambientCovDerivAlong I_S g_amb ψ V (γ t) (curveVelocity I_S γ t) := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (ψ (γ t))
  have hmem := mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ψ (γ t))
  refine (e_N.continuousLinearEquivAt ℝ (ψ (γ t)) hmem).injective ?_
  dsimp only [e_N]
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem]
  exact (continuousLinearMapAt_alongCurve_along_self (g_amb := g_amb) hV hγ).trans
    (continuousLinearMapAt_ambientCovDerivAlong (g_amb := g_amb) hV
      (curveVelocity I_S γ t)).symm

omit [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
private lemma alongCurve_comp_ambient_aux
    {ψ : S → N} {p : S} (hψ : MDiffAt ψ p)
    {W : Π y : N, TangentSpace I_N y} (hW : MDiffAt (T% W) (ψ p))
    (u : TangentSpace I_S p) {γ : ℝ → S} {t : ℝ} (hγt : γ t = p)
    (hγ_has : HasMFDerivAt 𝓘(ℝ, ℝ) I_S γ t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (curveVelocity I_S γ t)))
    (hu : HEq (curveVelocity I_S γ t) u) :
    CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
        (fun r ↦ W (ψ (γ r))) t =
      g_amb.leviCivitaConnection W (ψ p) (mfderiv I_S I_N ψ p u) := by
  rcases hγt with rfl; rcases heq_iff_eq.mp hu with rfl
  have hcomp := hψ.hasMFDerivAt.comp t hγ_has
  have hvel : ((mfderiv I_S I_N ψ (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I_S γ t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I_S I_N ψ (γ t) (curveVelocity I_S γ t)) := by
    refine ContinuousLinearMap.ext fun r ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, map_smul]
  have hcomp' : HasMFDerivAt 𝓘(ℝ, ℝ) I_N (ψ ∘ γ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I_S I_N ψ (γ t) (curveVelocity I_S γ t))) := by
    rw [← hvel]; exact hcomp
  exact CovariantDerivative.alongCurve_pullback g_amb.leviCivitaConnection
    (ψ ∘ γ) W hcomp' hW

/-- Agreement of `ambientCovDerivAlong` on pulled-back ambient vector fields `W ∘ ψ` with
`g_amb.leviCivitaConnection W (ψ p) (dψ u)`. -/
theorem ambientCovDerivAlong_comp_ambient
    {ψ : S → N} {p : S} (hψ : MDiffAt ψ p)
    {W : Π y : N, TangentSpace I_N y} (hW : MDiffAt (T% W) (ψ p))
    (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ (fun q ↦ W (ψ q)) p u =
      g_amb.leviCivitaConnection W (ψ p) (mfderiv I_S I_N ψ p u) := by
  obtain ⟨_, hγ_has, hγ0, hu_heq⟩ := maximalGeodesic_zero_props p u
  rw [ambientCovDerivAlong_def]
  exact alongCurve_comp_ambient_aux hψ hW u hγ0 hγ_has hu_heq

/-- `ambientCovDerivAlong` is additive in the direction vector `u`. -/
theorem ambientCovDerivAlong_add_left
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    (u₁ u₂ : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ V p (u₁ + u₂) =
      ambientCovDerivAlong I_S g_amb ψ V p u₁ + ambientCovDerivAlong I_S g_amb ψ V p u₂ := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (ψ p)
  have hmem := mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ψ p)
  apply (e_N.continuousLinearEquivAt ℝ (ψ p) hmem).injective
  dsimp only [e_N]
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, map_add,
    continuousLinearMapAt_ambientCovDerivAlong hV,
    continuousLinearMapAt_ambientCovDerivAlong hV,
    continuousLinearMapAt_ambientCovDerivAlong hV, map_add, map_add, map_add]
  abel

/-- `ambientCovDerivAlong` is homogeneous in the direction vector `u`. -/
theorem ambientCovDerivAlong_smul_left
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    (a : ℝ) (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ V p (a • u) =
      a • ambientCovDerivAlong I_S g_amb ψ V p u := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (ψ p)
  have hmem := mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ψ p)
  apply (e_N.continuousLinearEquivAt ℝ (ψ p) hmem).injective
  dsimp only [e_N]
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, map_smul,
    continuousLinearMapAt_ambientCovDerivAlong hV,
    continuousLinearMapAt_ambientCovDerivAlong hV, map_smul, map_smul, map_smul, smul_add]

@[simp]
theorem ambientCovDerivAlong_zero_left
    {ψ : S → N} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p) :
    ambientCovDerivAlong I_S g_amb ψ V p 0 = 0 := by
  simpa using ambientCovDerivAlong_smul_left hV 0 0

omit [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
private lemma alongCurve_add_right_aux
    {ψ : S → N} {V₁ V₂ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV₁ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q)) p)
    (hV₂ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₂ q)) p)
    {γ : ℝ → S} {t : ℝ} (hγt : γ t = p) (hγ : MDiffAt γ t) :
    CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
        (fun r ↦ V₁ (γ r) + V₂ (γ r)) t =
      CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
          (fun r ↦ V₁ (γ r)) t +
        CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
          (fun r ↦ V₂ (γ r)) t := by
  rcases hγt with rfl
  have h1 := TauCeti.Manifold.differentiableAt_sectionCoord (ψ ∘ γ) (fun r ↦ V₁ (γ r))
    (hV₁.comp t hγ) (mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
  have h2 := TauCeti.Manifold.differentiableAt_sectionCoord (ψ ∘ γ) (fun r ↦ V₂ (γ r))
    (hV₂.comp t hγ) (mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
  exact CovariantDerivative.alongCurve_add g_amb.leviCivitaConnection (γ := ψ ∘ γ)
    (V := fun r ↦ V₁ (γ r)) (fun r ↦ V₂ (γ r)) h1 h2

/-- `ambientCovDerivAlong` is additive in the vector field `V`. -/
theorem ambientCovDerivAlong_add_right
    {ψ : S → N} {V₁ V₂ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV₁ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q)) p)
    (hV₂ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₂ q)) p)
    (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ (fun q ↦ V₁ q + V₂ q) p u =
      ambientCovDerivAlong I_S g_amb ψ V₁ p u +
        ambientCovDerivAlong I_S g_amb ψ V₂ p u := by
  obtain ⟨_, hγ_has, hγ0, _⟩ := maximalGeodesic_zero_props p u
  rw [ambientCovDerivAlong_def, ambientCovDerivAlong_def, ambientCovDerivAlong_def]
  exact alongCurve_add_right_aux hV₁ hV₂ hγ0 hγ_has.mdifferentiableAt

omit [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
private lemma alongCurve_smul_right_aux
    {ψ : S → N} {a : S → ℝ} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (ha : MDiffAt a p) (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    (u : TangentSpace I_S p) {γ : ℝ → S} {t : ℝ} (hγt : γ t = p)
    (hγ_has : HasMFDerivAt 𝓘(ℝ, ℝ) I_S γ t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (curveVelocity I_S γ t)))
    (hu : HEq (curveVelocity I_S γ t) u)
    (w : TangentSpace I_N (ψ p))
    (hw : HEq (CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
      (fun r ↦ V (γ r)) t) w) :
    HEq (CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
        (fun r ↦ a (γ r) • V (γ r)) t)
      (mvfderiv I_S a p u • V p + a p • w) := by
  rcases hγt with rfl; rcases heq_iff_eq.mp hu with rfl; rcases heq_iff_eq.mp hw with rfl
  have had : HasDerivAt (fun r ↦ a (γ r))
      (mvfderiv I_S a (γ t) (curveVelocity I_S γ t)) t :=
    hasDerivAt_comp_curve ha hγ_has
  have hVsc := TauCeti.Manifold.differentiableAt_sectionCoord (ψ ∘ γ) (fun r ↦ V (γ r))
    (hV.comp t hγ_has.mdifferentiableAt) (mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
  rw [CovariantDerivative.alongCurve_smul g_amb.leviCivitaConnection (γ := ψ ∘ γ)
    (V := fun r ↦ V (γ r)) (fun r ↦ a (γ r)) had.differentiableAt hVsc, had.deriv]

/-- Leibniz rule for `ambientCovDerivAlong` under scalar multiplication `a • V`. -/
theorem ambientCovDerivAlong_smul_right
    {ψ : S → N} {a : S → ℝ} {V : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (ha : MDiffAt a p) (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ (fun q ↦ a q • V q) p u =
      mvfderiv I_S a p u • V p + a p • ambientCovDerivAlong I_S g_amb ψ V p u := by
  obtain ⟨_, hγ_has, hγ0, hu_heq⟩ := maximalGeodesic_zero_props p u
  rw [ambientCovDerivAlong_def, ambientCovDerivAlong_def]
  exact eq_of_heq (alongCurve_smul_right_aux ha hV u hγ0 hγ_has hu_heq _ HEq.rfl)

omit [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
private lemma mvfderiv_apply_alongCurve_aux
    {ψ : S → N} {V W : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    (hW : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (W q)) p)
    (u : TangentSpace I_S p) {γ : ℝ → S} {t : ℝ} (hγt : γ t = p)
    (hγ_has : HasMFDerivAt 𝓘(ℝ, ℝ) I_S γ t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (curveVelocity I_S γ t)))
    (hu : HEq (curveVelocity I_S γ t) u) :
    mvfderiv I_S (fun q ↦ g_amb (ψ q) (V q) (W q)) p u =
      g_amb (ψ p)
          (CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
            (fun r ↦ V (γ r)) t) (W p) +
        g_amb (ψ p) (V p)
          (CovariantDerivative.alongCurve g_amb.leviCivitaConnection (ψ ∘ γ)
            (fun r ↦ W (γ r)) t) := by
  rcases hγt with rfl; rcases heq_iff_eq.mp hu with rfl
  have hVtot := hV; rw [mdifferentiableAt_totalSpace] at hVtot
  have hψ_diff : MDiffAt ψ (γ t) := hVtot.1
  have hcompat := g_amb.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hVsc := TauCeti.Manifold.differentiableAt_sectionCoord (ψ ∘ γ) (fun r ↦ V (γ r))
    (hV.comp t hγ_has.mdifferentiableAt) (mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
  have hWsc := TauCeti.Manifold.differentiableAt_sectionCoord (ψ ∘ γ) (fun r ↦ W (γ r))
    (hW.comp t hγ_has.mdifferentiableAt) (mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
  have hd_g := hcompat.hasDerivAt_apply_alongCurve (hψ_diff.comp t hγ_has.mdifferentiableAt)
    hVsc hWsc
  have hp_pair : MDiffAt (fun q ↦ g_amb (ψ q) (V q) (W q)) (γ t) := by
    have hg : MDiffAt (fun q ↦ TotalSpace.mk' (E_N →L[ℝ] E_N →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace I_N y →L[ℝ] TangentSpace I_N y →L[ℝ] ℝ)
        (ψ q) (g_amb (ψ q))) (γ t) :=
      ((g_amb.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (x := ψ (γ t))).comp (γ t) hψ_diff
    have hp := MDifferentiableAt.clm_bundle_apply₂
      (E₁ := TangentSpace I_N) (E₂ := TangentSpace I_N) (E₃ := fun _ : N ↦ ℝ)
      (b := ψ) hg hV hW
    rw [mdifferentiableAt_totalSpace] at hp
    exact hp.2
  exact (hasDerivAt_comp_curve hp_pair hγ_has).unique hd_g

/-- **Metric compatibility along `ψ`**:
`u(g_amb(V, W)) = g_amb(D_u V, W) + g_amb(V, D_u W)`. -/
theorem mvfderiv_apply_ambientCovDerivAlong
    {ψ : S → N} {V W : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p)
    (hW : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (W q)) p)
    (u : TangentSpace I_S p) :
    mvfderiv I_S (fun q ↦ g_amb (ψ q) (V q) (W q)) p u =
      g_amb (ψ p) (ambientCovDerivAlong I_S g_amb ψ V p u) (W p) +
        g_amb (ψ p) (V p) (ambientCovDerivAlong I_S g_amb ψ W p u) := by
  obtain ⟨_, hγ_has, hγ0, hu_heq⟩ := maximalGeodesic_zero_props p u
  rw [ambientCovDerivAlong_def, ambientCovDerivAlong_def]
  exact mvfderiv_apply_alongCurve_aux hV hW u hγ0 hγ_has hu_heq

/-- Torsion-freeness of `g_amb` along `ψ`:
`D_{U_p}(dψ(V)) - D_{V_p}(dψ(U)) = dψ([U, V]_p)`. -/
theorem ambientCovDerivAlong_mfderiv_sub_comm (g_amb)
    {ψ : S → N} {p : S} (hψ : ContMDiffAt I_S I_N 2 ψ p)
    {U V : Π q : S, TangentSpace I_S q} (hU : MDiffAt (T% U) p) (hV : MDiffAt (T% V) p) :
    ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (V q)) p (U p) -
      ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (U q)) p (V p) =
        mfderiv I_S I_N ψ p (mlieBracket I_S U V p) := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (ψ p)
  have hmem_chart := mem_chart_source H_N (ψ p)
  have hmem_base := mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ψ p)
  have hmem_ext : ψ p ∈ (extChartAt I_N (ψ p)).source := by rwa [extChartAt_source]
  let ψc : S → E_N := extChartAt I_N (ψ p) ∘ ψ
  have hψc : ContMDiffAt I_S 𝓘(ℝ, E_N) 2 ψc p :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem_chart).comp p hψ
  have : IsManifold I_S (minSmoothness ℝ 2) S := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hlie := mvfderiv_mlieBracket hψc (by simp) hU hV
  have htor : g_amb.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      g_amb.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hcomm := christoffelMap_comm htor (Module.finBasis ℝ E_N) (ψ p) hmem_ext
    (mvfderiv I_S ψc p (V p)) (mvfderiv I_S ψc p (U p))
  have hdψU := mdifferentiableAt_mfderiv_along I_S hψ hU
  have hdψV := mdifferentiableAt_mfderiv_along I_S hψ hV
  have h1 := (hψ.mdifferentiableAt (by norm_num)).continuousAt.preimage_mem_nhds
    ((chartAt H_N (ψ p)).open_source.mem_nhds hmem_chart)
  have h2 := hψ.eventually_mdifferentiableAt (by norm_num)
  have hvCoord_eq (W : Π q : S, TangentSpace I_S q) :
      (fun q ↦ e_N.continuousLinearMapAt ℝ (ψ q) (mfderiv I_S I_N ψ q (W q))) =ᶠ[𝓝 p]
        fun q ↦ mvfderiv I_S ψc q (W q) := by
    filter_upwards [h1, h2] with q hq1 hq2
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hq1]
    exact (mfderiv_comp_apply q (mdifferentiableAt_extChartAt hq1) hq2 (W q)).symm
  have hcomp_lie : e_N.continuousLinearMapAt ℝ (ψ p)
      (mfderiv I_S I_N ψ p (mlieBracket I_S U V p)) =
      mvfderiv I_S ψc p (mlieBracket I_S U V p) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hmem_chart]
    exact (mfderiv_comp_apply p (mdifferentiableAt_extChartAt hmem_chart)
      (hψ.mdifferentiableAt (by norm_num)) (mlieBracket I_S U V p)).symm
  have hU0 : e_N.continuousLinearMapAt ℝ (ψ p) (mfderiv I_S I_N ψ p (U p)) =
      mvfderiv I_S ψc p (U p) := (hvCoord_eq U).self_of_nhds
  have hV0 : e_N.continuousLinearMapAt ℝ (ψ p) (mfderiv I_S I_N ψ p (V p)) =
      mvfderiv I_S ψc p (V p) := (hvCoord_eq V).self_of_nhds
  apply (e_N.continuousLinearEquivAt ℝ (ψ p) hmem_base).injective
  dsimp only [e_N] at hvCoord_eq hcomp_lie hU0 hV0 ⊢
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base, map_sub,
    continuousLinearMapAt_ambientCovDerivAlong hdψV (U p),
    continuousLinearMapAt_ambientCovDerivAlong hdψU (V p),
    (hvCoord_eq U).mvfderiv_eq, (hvCoord_eq V).mvfderiv_eq,
    hU0, hV0, hcomm, hcomp_lie, hlie]
  abel

variable (I_S g_amb) in
/-- **Second fundamental form `II(u, v)` in the General Relativity sign convention**:
`∇̄_X Y = ∇_X Y - II(X, Y)`, so `II(u, v) = -(∇̄_u dψ(ext v))^⊥`. -/
def secondFundForm (ψ : S → N) (p : S) (u v : TangentSpace I_S p) :
    TangentSpace I_N (ψ p) :=
  -norPart I_S g_amb ψ p
    (ambientCovDerivAlong I_S g_amb ψ
      (fun q ↦ mfderiv I_S I_N ψ q (FiberBundle.extend E_S v q)) p u)

omit [I_S.Boundaryless] [T2Space S] in
/-- Unfolding lemma for `secondFundForm`. -/
lemma secondFundForm_def (ψ : S → N) (p : S) (u v : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p u v =
      -norPart I_S g_amb ψ p
        (ambientCovDerivAlong I_S g_amb ψ
          (fun q ↦ mfderiv I_S I_N ψ q (FiberBundle.extend E_S v q)) p u) := by rfl

/-- `secondFundForm I_S g_amb ψ p u (Y p)` is independent of the choice of differentiable
extension `Y` of `Y p`. -/
theorem secondFundForm_eq_of_section
    {ψ : S → N} {p : S} (hψ : ContMDiffAt I_S I_N 2 ψ p)
    {Y : Π q : S, TangentSpace I_S q} (hY : MDiffAt (T% Y) p)
    (hiso : ∀ v w : TangentSpace I_S p,
      g_amb (ψ p) (mfderiv I_S I_N ψ p v) (mfderiv I_S I_N ψ p w) = inner ℝ v w)
    (u : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p u (Y p) =
      -norPart I_S g_amb ψ p
        (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u) := by
  let U := FiberBundle.extend E_S u
  let W := FiberBundle.extend E_S (Y p)
  have h1 := ambientCovDerivAlong_mfderiv_sub_comm g_amb hψ
    (FiberBundle.mdifferentiableAt_extend I_S E_S u)
    (FiberBundle.mdifferentiableAt_extend I_S E_S (Y p))
  have h2 := ambientCovDerivAlong_mfderiv_sub_comm g_amb hψ
    (FiberBundle.mdifferentiableAt_extend I_S E_S u) hY
  simp only [FiberBundle.extend_apply_self] at h1 h2
  have hsub :
      ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (W q)) p u -
          ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u =
        mfderiv I_S I_N ψ p (mlieBracket I_S U W p - mlieBracket I_S U Y p) := by
    rw [map_sub, ← h1, ← h2]; abel
  have hnor_mf : ∀ z : TangentSpace I_S p,
      norPart I_S g_amb ψ p (mfderiv I_S I_N ψ p z) = 0 := fun z ↦ by
    rw [norPart_def, tanPart_def, show tanProj I_S g_amb ψ p (mfderiv I_S I_N ψ p z) = z from by
      symm; rw [eq_tanProj_iff]; intro w; exact (hiso z w).symm, sub_self]
  have hproj :
      norPart I_S g_amb ψ p
          (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (W q)) p u -
            ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u) = 0 :=
    hsub ▸ hnor_mf _
  rw [map_sub, sub_eq_zero] at hproj
  rw [secondFundForm_def]
  exact congrArg Neg.neg hproj

/-- Symmetry of the second fundamental form: `II(u, v) = II(v, u)`. -/
theorem secondFundForm_symm {ψ : S → N} {p : S}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (u v : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p u v = secondFundForm I_S g_amb ψ p v u := by
  have hsub := ambientCovDerivAlong_mfderiv_sub_comm g_amb (hψ.contMDiffAt (by simp) p)
    (FiberBundle.mdifferentiableAt_extend I_S E_S u)
    (FiberBundle.mdifferentiableAt_extend I_S E_S v)
  simp only [FiberBundle.extend_apply_self] at hsub
  have hproj := congrArg (norPart I_S g_amb ψ p) hsub
  rw [map_sub, norPart_mfderiv hψ, sub_eq_zero] at hproj
  rw [secondFundForm_def, secondFundForm_def]
  exact congrArg Neg.neg hproj

/-- Additivity of `secondFundForm` in `u`. -/
theorem secondFundForm_add_left {ψ : S → N} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p) (u₁ u₂ v : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p (u₁ + u₂) v =
      secondFundForm I_S g_amb ψ p u₁ v + secondFundForm I_S g_amb ψ p u₂ v := by
  have hv := mdifferentiableAt_mfderiv_along I_S hψ (FiberBundle.mdifferentiableAt_extend I_S E_S v)
  rw [secondFundForm_def, secondFundForm_def, secondFundForm_def,
    ambientCovDerivAlong_add_left hv u₁ u₂, map_add, neg_add]

/-- Homogeneity of `secondFundForm` in `u`. -/
theorem secondFundForm_smul_left {ψ : S → N} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p) (a : ℝ) (u v : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p (a • u) v = a • secondFundForm I_S g_amb ψ p u v := by
  have hv := mdifferentiableAt_mfderiv_along I_S hψ (FiberBundle.mdifferentiableAt_extend I_S E_S v)
  rw [secondFundForm_def, secondFundForm_def, ambientCovDerivAlong_smul_left hv a u, map_smul,
    smul_neg]

/-- Additivity of `secondFundForm` in `v`. -/
theorem secondFundForm_add_right {ψ : S → N} {p : S}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (u v₁ v₂ : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p u (v₁ + v₂) =
      secondFundForm I_S g_amb ψ p u v₁ + secondFundForm I_S g_amb ψ p u v₂ := by
  rw [secondFundForm_symm hψ u (v₁ + v₂),
    secondFundForm_add_left (hψ.contMDiffAt (by simp) p) v₁ v₂ u,
    secondFundForm_symm hψ v₁ u, secondFundForm_symm hψ v₂ u]

/-- Homogeneity of `secondFundForm` in `v`. -/
theorem secondFundForm_smul_right {ψ : S → N} {p : S}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (u : TangentSpace I_S p) (a : ℝ)
    (v : TangentSpace I_S p) :
    secondFundForm I_S g_amb ψ p u (a • v) = a • secondFundForm I_S g_amb ψ p u v := by
  rw [secondFundForm_symm hψ u (a • v),
    secondFundForm_smul_left (hψ.contMDiffAt (by simp) p) a v u, secondFundForm_symm hψ v u]

omit [I_S.Boundaryless] [T2Space S] in
@[simp]
lemma apply_secondFundForm_mfderiv_eq_zero {ψ : S → N}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S)
    (u v w : TangentSpace I_S p) :
    g_amb (ψ p) (secondFundForm I_S g_amb ψ p u v) (mfderiv I_S I_N ψ p w) = 0 := by
  rw [secondFundForm_def, map_neg, neg_apply,
    apply_norPart_mfderiv_eq_zero hψ, neg_zero]

omit [I_S.Boundaryless] [T2Space S] in
@[simp]
lemma tanProj_secondFundForm {ψ : S → N}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S) (u v : TangentSpace I_S p) :
    tanProj I_S g_amb ψ p (secondFundForm I_S g_amb ψ p u v) = 0 := by
  rw [secondFundForm_def, map_neg, tanProj_norPart hψ, neg_zero]

omit [I_S.Boundaryless] [T2Space S] in
@[simp]
lemma norPart_secondFundForm {ψ : S → N}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S) (u v : TangentSpace I_S p) :
    norPart I_S g_amb ψ p (secondFundForm I_S g_amb ψ p u v) = secondFundForm I_S g_amb ψ p u v :=
  (norPart_eq_self_iff hψ p _).mpr (tanProj_secondFundForm hψ p u v)

/-- **Gauss formula** in General Relativity convention:
`∇̄_u(dψ(Y)) = dψ(∇_u Y) - II(u, Y_p)`. -/
theorem gauss_formula {ψ : S → N} {p : S}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    {Y : Π q : S, TangentSpace I_S q} (hY : MDiffAt (T% Y) p) (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u =
      mfderiv I_S I_N ψ p (CovariantDerivative.leviCivitaConnection I_S S Y p u) -
        secondFundForm I_S g_amb ψ p u (Y p) := by
  have hψ2 : ContMDiffAt I_S I_N 2 ψ p := hψ.contMDiffAt (by simp) p
  let U := FiberBundle.extend E_S u
  have hU := FiberBundle.mdifferentiableAt_extend I_S E_S u
  have hmetric (A B C : Π q : S, TangentSpace I_S q)
      (hB : MDiffAt (T% B) p) (hC : MDiffAt (T% C) p) :
      mvfderiv I_S (fun q ↦ inner ℝ (B q) (C q)) p (A p) =
        g_amb (ψ p)
            (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (B q)) p (A p))
            (mfderiv I_S I_N ψ p (C p)) +
          g_amb (ψ p) (mfderiv I_S I_N ψ p (B p))
            (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (C q)) p (A p)) := by
    rw [show (fun q ↦ inner ℝ (B q) (C q)) = fun q ↦ g_amb (ψ q)
        (mfderiv I_S I_N ψ q (B q)) (mfderiv I_S I_N ψ q (C q)) from
      funext fun q ↦ (hψ.inner_mfderiv q (B q) (C q)).symm]
    exact mvfderiv_apply_ambientCovDerivAlong
      (mdifferentiableAt_mfderiv_along I_S hψ2 hB)
      (mdifferentiableAt_mfderiv_along I_S hψ2 hC) (A p)
  have hbr (A B C : Π q : S, TangentSpace I_S q) (hA : MDiffAt (T% A) p) (hB : MDiffAt (T% B) p) :
      inner ℝ (mlieBracket I_S A B p) (C p) =
        g_amb (ψ p)
            (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (B q)) p (A p))
            (mfderiv I_S I_N ψ p (C p)) -
          g_amb (ψ p)
            (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (A q)) p (B p))
            (mfderiv I_S I_N ψ p (C p)) := by
    rw [← hψ.inner_mfderiv p, ← ambientCovDerivAlong_mfderiv_sub_comm g_amb hψ2 hA hB, map_sub,
      sub_apply]
  have htan : tanProj I_S g_amb ψ p
      (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u) =
      CovariantDerivative.leviCivitaConnection I_S S Y p u := by
    symm; rw [eq_tanProj_iff]; intro w
    let W := FiberBundle.extend E_S w
    have hW := FiberBundle.mdifferentiableAt_extend I_S E_S w
    have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul hU hY hW
    rw [koszul_apply, hmetric U Y W hY hW, hmetric Y W U hW hU, hmetric W U Y hU hY,
      hbr U Y W hU hY, hbr U W Y hU hW, hbr Y W U hY hW] at hk
    simp only [U, W, FiberBundle.extend_apply_self] at hk
    rw [g_amb.apply_comm (ψ p) (mfderiv I_S I_N ψ p (Y p)),
      g_amb.apply_comm (ψ p) (mfderiv I_S I_N ψ p u),
      g_amb.apply_comm (ψ p) (mfderiv I_S I_N ψ p w)] at hk
    linarith
  have hnor := secondFundForm_eq_of_section hψ2 hY (hψ.inner_mfderiv p) u
  have hde := tanPart_add_norPart I_S g_amb ψ p
    (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u)
  rw [tanPart_def, htan,
    show norPart I_S g_amb ψ p
        (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (Y q)) p u) =
      -secondFundForm I_S g_amb ψ p u (Y p) from by rw [hnor, neg_neg]] at hde
  rw [← hde]; abel

variable (I_S g_amb) in
/-- **Weingarten shape operator `A_ζ`** associated to a normal field `ζ` along `ψ`, defined as a
linear endomorphism `T_p S →ₗ[ℝ] T_p S` (taking `0` when `ζ` is not differentiable along `ψ` at
`p` or `ψ` is not `C^2` at `p`). -/
def shapeOp (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S) :
    TangentSpace I_S p →ₗ[ℝ] TangentSpace I_S p where
  toFun u := by
    classical
    exact if _h : ContMDiffAt I_S I_N 2 ψ p ∧
        MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p then
      tanProj I_S g_amb ψ p (ambientCovDerivAlong I_S g_amb ψ ζ p u) else 0
  map_add' u₁ u₂ := by
    classical
    split_ifs with h
    · rw [ambientCovDerivAlong_add_left h.2, map_add]
    · simp
  map_smul' a u := by
    classical
    split_ifs with h
    · rw [ambientCovDerivAlong_smul_left h.2, map_smul, RingHom.id_apply]
    · simp

/-- Unfolding lemma for `shapeOp`. -/
lemma shapeOp_def (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S)
    (u : TangentSpace I_S p) :
    shapeOp I_S g_amb ψ ζ p u = by
      classical
      exact if _h : ContMDiffAt I_S I_N 2 ψ p ∧
          MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p then
        tanProj I_S g_amb ψ p (ambientCovDerivAlong I_S g_amb ψ ζ p u) else 0 := by rfl

@[simp, grind =]
lemma shapeOp_apply {ψ : S → N} {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p)
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p) (u : TangentSpace I_S p) :
    shapeOp I_S g_amb ψ ζ p u =
      tanProj I_S g_amb ψ p (ambientCovDerivAlong I_S g_amb ψ ζ p u) := by
  classical
  rw [shapeOp_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hψ, hζ⟩ h

variable (I_S g_amb) in
/-- **Normal connection `∇^⊥_u ζ`** of a section `ζ` along `ψ`. -/
def normalConn (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S)
    (u : TangentSpace I_S p) : TangentSpace I_N (ψ p) :=
  norPart I_S g_amb ψ p (ambientCovDerivAlong I_S g_amb ψ ζ p u)

omit [I_S.Boundaryless] [T2Space S] in
/-- Unfolding lemma for `normalConn`. -/
lemma normalConn_def (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S)
    (u : TangentSpace I_S p) :
    normalConn I_S g_amb ψ ζ p u =
      norPart I_S g_amb ψ p (ambientCovDerivAlong I_S g_amb ψ ζ p u) := by rfl

/-- **Weingarten formula** in General Relativity convention:
`∇̄_u ζ = dψ(A_ζ u) + ∇^⊥_u ζ`. -/
theorem weingarten_formula {ψ : S → N} {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p)
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p) (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S g_amb ψ ζ p u =
      mfderiv I_S I_N ψ p (shapeOp I_S g_amb ψ ζ p u) + normalConn I_S g_amb ψ ζ p u := by
  rw [shapeOp_apply hψ hζ, ← tanPart_def, normalConn_def, tanPart_add_norPart]

/-- **Weingarten duality**: `⟪A_ζ u, v⟫_S = g_amb(ζ, II(u, v))` in General Relativity
convention. -/
theorem inner_shapeOp_eq_apply_secondFundForm
    {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p)
    (hζ_nor : ∀ᶠ q in 𝓝 p, tanProj I_S g_amb ψ q (ζ q) = 0)
    (u v : TangentSpace I_S p) :
    inner ℝ (shapeOp I_S g_amb ψ ζ p u) v =
      g_amb (ψ p) (ζ p) (secondFundForm I_S g_amb ψ p u v) := by
  have hψ2 : ContMDiffAt I_S I_N 2 ψ p := hψ.contMDiffAt (by simp) p
  let V := FiberBundle.extend E_S v
  have hV := FiberBundle.mdifferentiableAt_extend I_S E_S v
  have hzero : (fun q ↦ g_amb (ψ q) (ζ q) (mfderiv I_S I_N ψ q (V q))) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hζ_nor] with q hq; rw [← inner_tanProj_apply, hq, inner_zero_left]
  have hmv :
      mvfderiv I_S (fun q ↦ g_amb (ψ q) (ζ q) (mfderiv I_S I_N ψ q (V q))) p u = 0 := by
    rw [hzero.mvfderiv_eq, mvfderiv_const, zero_apply]
  rw [mvfderiv_apply_ambientCovDerivAlong hζ
    (mdifferentiableAt_mfderiv_along I_S hψ2 hV) u] at hmv
  have htan :
      g_amb (ψ p) (ambientCovDerivAlong I_S g_amb ψ ζ p u) (mfderiv I_S I_N ψ p (V p)) =
        inner ℝ (shapeOp I_S g_amb ψ ζ p u) v := by
    rw [shapeOp_apply hψ2 hζ, inner_tanProj_apply]; simp [V]
  have hsec : g_amb (ψ p) (ζ p)
      (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (V q)) p u) =
      -g_amb (ψ p) (ζ p) (secondFundForm I_S g_amb ψ p u v) := by
    rw [← tanPart_add_norPart I_S g_amb ψ p
        (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (V q)) p u),
      map_add, tanPart_def,
      (tanProj_eq_zero_iff p (ζ p)).mp hζ_nor.self_of_nhds, zero_add]
    have hsf := secondFundForm_eq_of_section hψ2 hV (hψ.inner_mfderiv p) u
    simp only [FiberBundle.extend_apply_self] at hsf
    rw [show norPart I_S g_amb ψ p
        (ambientCovDerivAlong I_S g_amb ψ (fun q ↦ mfderiv I_S I_N ψ q (V q)) p u) =
      -secondFundForm I_S g_amb ψ p u v from by rw [hsf, neg_neg], map_neg]
  linarith

/-- Self-adjointness of `shapeOp I_S g_amb ψ ζ p` with respect to the Riemannian inner product
on `T_p S`. -/
theorem shapeOp_isSymmetric
    {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p)
    (hζ_nor : ∀ᶠ q in 𝓝 p, tanProj I_S g_amb ψ q (ζ q) = 0) :
    (shapeOp I_S g_amb ψ ζ p).IsSymmetric := fun u v ↦ by
  rw [inner_shapeOp_eq_apply_secondFundForm hψ hζ hζ_nor, secondFundForm_symm hψ,
    ← inner_shapeOp_eq_apply_secondFundForm hψ hζ hζ_nor, real_inner_comm]

/-- Additivity of `shapeOp` in the normal section `ζ`. -/
theorem shapeOp_add {ψ : S → N} {ζ₁ ζ₂ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p)
    (hζ₁ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ₁ q)) p)
    (hζ₂ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ₂ q)) p) :
    shapeOp I_S g_amb ψ (fun q ↦ ζ₁ q + ζ₂ q) p =
      shapeOp I_S g_amb ψ ζ₁ p + shapeOp I_S g_amb ψ ζ₂ p := by
  ext u
  simp only [LinearMap.add_apply, shapeOp_apply hψ (mdifferentiableAt_add_along I_S hζ₁ hζ₂),
    shapeOp_apply hψ hζ₁, shapeOp_apply hψ hζ₂, ambientCovDerivAlong_add_right hζ₁ hζ₂, map_add]

/-- Pointwise function-linearity of `shapeOp` on normal sections: `A_{a ζ} = a(p) A_ζ`. -/
theorem shapeOp_smul_fun {ψ : S → N} {a : S → ℝ} {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p) (ha : MDiffAt a p)
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p)
    (hζ_nor : tanProj I_S g_amb ψ p (ζ p) = 0) :
    shapeOp I_S g_amb ψ (fun q ↦ a q • ζ q) p = a p • shapeOp I_S g_amb ψ ζ p := by
  ext u
  rw [LinearMap.smul_apply, shapeOp_apply hψ (mdifferentiableAt_smul_along I_S ha hζ),
    shapeOp_apply hψ hζ, ambientCovDerivAlong_smul_right ha hζ u, map_add, map_smul, map_smul,
    hζ_nor, smul_zero, zero_add]

/-- Additivity of `normalConn` in `ζ`. -/
theorem normalConn_add {ψ : S → N} {ζ₁ ζ₂ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hζ₁ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ₁ q)) p)
    (hζ₂ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ₂ q)) p)
    (u : TangentSpace I_S p) :
    normalConn I_S g_amb ψ (fun q ↦ ζ₁ q + ζ₂ q) p u =
      normalConn I_S g_amb ψ ζ₁ p u + normalConn I_S g_amb ψ ζ₂ p u := by
  rw [normalConn_def, normalConn_def, normalConn_def, ambientCovDerivAlong_add_right hζ₁ hζ₂,
    map_add]

/-- Leibniz rule for `normalConn` under scalar multiplication `a • ζ`. -/
theorem normalConn_smul_fun {ψ : S → N} {a : S → ℝ} {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (ha : MDiffAt a p)
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p)
    (hζ_nor : tanProj I_S g_amb ψ p (ζ p) = 0) (u : TangentSpace I_S p) :
    normalConn I_S g_amb ψ (fun q ↦ a q • ζ q) p u =
      mvfderiv I_S a p u • ζ p + a p • normalConn I_S g_amb ψ ζ p u := by
  rw [normalConn_def, normalConn_def, ambientCovDerivAlong_smul_right ha hζ u, map_add, map_smul,
    map_smul, (norPart_eq_self_iff hψ p (ζ p)).mpr hζ_nor]

variable (I_S g_amb) in
/-- **Null expansion** `θ_ζ = (1 / n) tr(A_ζ)` associated to a normal field `ζ` along `ψ`. -/
def nullExpansion (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S) : ℝ :=
  (1 / (Module.finrank ℝ E_S : ℝ)) *
    LinearMap.trace ℝ (TangentSpace I_S p) (shapeOp I_S g_amb ψ ζ p)

/-- Unfolding lemma for `nullExpansion`. -/
lemma nullExpansion_def (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S) :
    nullExpansion I_S g_amb ψ ζ p =
      (1 / (Module.finrank ℝ E_S : ℝ)) *
        LinearMap.trace ℝ (TangentSpace I_S p) (shapeOp I_S g_amb ψ ζ p) := by rfl

variable (I_S g_amb) in
/-- Orthonormal-basis trace formula for `nullExpansion`. -/
theorem nullExpansion_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (ψ : S → N) (ζ : Π q : S, TangentSpace I_N (ψ q)) (p : S)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_S p)) :
    nullExpansion I_S g_amb ψ ζ p =
      (1 / (Module.finrank ℝ E_S : ℝ)) *
        ∑ i : ι, inner ℝ (b i) (shapeOp I_S g_amb ψ ζ p (b i)) := by
  rw [nullExpansion_def, LinearMap.trace_eq_sum_inner _ b]

variable (I_S g_amb) in
/-- **Mean curvature vector field** `H = (1 / n) ∑_i II(e_i, e_i)` along `ψ`. -/
def meanCurvatureVec (ψ : S → N) (p : S) : TangentSpace I_N (ψ p) :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I_S p)
  (1 / (Module.finrank ℝ E_S : ℝ)) • ∑ i, secondFundForm I_S g_amb ψ p (b i) (b i)

omit [I_S.Boundaryless] [T2Space S] in
/-- Unfolding lemma for `meanCurvatureVec`. -/
lemma meanCurvatureVec_def (ψ : S → N) (p : S) :
    meanCurvatureVec I_S g_amb ψ p =
      let b := stdOrthonormalBasis ℝ (TangentSpace I_S p)
      (1 / (Module.finrank ℝ E_S : ℝ)) • ∑ i, secondFundForm I_S g_amb ψ p (b i) (b i) := by rfl

/-- Basis independence of `meanCurvatureVec`: any orthonormal basis `b` of `T_p S` yields the same
vector `(1 / n) ∑_i II(b_i, b_i)`. -/
theorem meanCurvatureVec_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_S p)) :
    meanCurvatureVec I_S g_amb ψ p =
      (1 / (Module.finrank ℝ E_S : ℝ)) • ∑ i : ι, secondFundForm I_S g_amb ψ p (b i) (b i) := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I_S p)
  have hsum : ∑ i, secondFundForm I_S g_amb ψ p (b₀ i) (b₀ i) =
      ∑ i : ι, secondFundForm I_S g_amb ψ p (b i) (b i) := by
    rw [← sub_eq_zero]
    refine (g_amb.nondegenerate (ψ p)).1 _ fun w ↦ ?_
    change g_amb (ψ p) _ w = 0
    rw [g_amb.apply_comm]
    let φ (u : TangentSpace I_S p) : TangentSpace I_S p →ₗ[ℝ] ℝ :=
      { toFun v := g_amb (ψ p) w (secondFundForm I_S g_amb ψ p u v)
        map_add' v₁ v₂ := by rw [secondFundForm_add_right hψ, map_add]
        map_smul' c v := by rw [secondFundForm_smul_right hψ, map_smul, RingHom.id_apply] }
    let T : TangentSpace I_S p →ₗ[ℝ] TangentSpace I_S p :=
      { toFun u :=
          (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).symm (φ u).toContinuousLinearMap
        map_add' u₁ u₂ := by
          apply (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).injective; ext v
          simp [φ, secondFundForm_add_left (hψ.contMDiffAt (by simp) p)]
        map_smul' c u := by
          apply (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).injective; ext v
          simp [φ, secondFundForm_smul_left (hψ.contMDiffAt (by simp) p)] }
    have hT (u v : TangentSpace I_S p) :
        inner ℝ u (T v) = g_amb (ψ p) w (secondFundForm I_S g_amb ψ p v u) := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
      change (((InnerProductSpace.toDual ℝ (TangentSpace I_S p)) (T v)) u) = _
      simp [T, φ]
    have h1 : g_amb (ψ p) w (∑ i, secondFundForm I_S g_amb ψ p (b₀ i) (b₀ i)) =
        T.trace ℝ (TangentSpace I_S p) := by
      rw [map_sum, LinearMap.trace_eq_sum_inner T b₀]
      exact Finset.sum_congr rfl fun i _ ↦ (hT (b₀ i) (b₀ i)).symm
    have h2 : g_amb (ψ p) w (∑ i : ι, secondFundForm I_S g_amb ψ p (b i) (b i)) =
        T.trace ℝ (TangentSpace I_S p) := by
      rw [map_sum, LinearMap.trace_eq_sum_inner T b]
      exact Finset.sum_congr rfl fun i _ ↦ (hT (b i) (b i)).symm
    rw [map_sub, h1, h2, sub_self]
  rw [meanCurvatureVec_def]
  exact congrArg ((1 / (Module.finrank ℝ E_S : ℝ)) • ·) hsum

/-- Pairing `meanCurvatureVec` with a normal field `ζ` equals the null expansion `θ_ζ`. -/
theorem apply_meanCurvatureVec_eq_nullExpansion
    {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    {ζ : Π q : S, TangentSpace I_N (ψ q)} {p : S}
    (hζ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (ζ q)) p)
    (hζ_nor : ∀ᶠ q in 𝓝 p, tanProj I_S g_amb ψ q (ζ q) = 0) :
    g_amb (ψ p) (meanCurvatureVec I_S g_amb ψ p) (ζ p) =
      nullExpansion I_S g_amb ψ ζ p := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I_S p)
  rw [meanCurvatureVec_def, nullExpansion_eq_sum_orthonormalBasis I_S g_amb ψ ζ p b,
    map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [g_amb.apply_comm, ← inner_shapeOp_eq_apply_secondFundForm hψ hζ hζ_nor, real_inner_comm]

end MaximalGeodesicProps

end GaussWeingarten

end Papers.arxiv_2508_13852

end
