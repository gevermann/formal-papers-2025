module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02383.TorusExample

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Separation.Regular
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorField.Immersion

/-!
# Round Riemannian Circle and Constant-Speed Rotational Flows

Constructs the closed round Riemannian circle `RiemannianCircle1` and the smooth constant-speed
rotational vector fields `circleRotSection vel` / `circleRotVecField vel` (`vel ∈ ℝ`), proves exact
flow, metric, rescaling-expansivity, $k^*$-expansivity, dynamic-isolation, and primitive-orbit
counting formulas used by joint non-vacuity witnesses and source-errata counterexamples.

## Main declarations

- `Papers.arxiv_2506_02383.circleRoundMetric`: exposed analytic round metric on `Circle`.
- `Papers.arxiv_2506_02383.RiemannianCircle1`: round Riemannian circle
  `TauCeti.WithMetric circleRoundMetric`.
- `Papers.arxiv_2506_02383.circleRotSection`, `Papers.arxiv_2506_02383.circleRotVecField`:
  smooth rotational vector field `vel • (I * z)` on `RiemannianCircle1`.
- `Papers.arxiv_2506_02383.norm_circleRotVecField`,
  `Papers.arxiv_2506_02383.singSet_circleRotVecField`,
  `Papers.arxiv_2506_02383.flowOfVecField_circleRotVecField`: norm, singular set, and flow.
- `Papers.arxiv_2506_02383.isRescalingExpansive_circleRotVecField`,
  `Papers.arxiv_2506_02383.isKStarExpansive_circleRotVecField`,
  `Papers.arxiv_2506_02383.isDynamicallyIsolatedSing_circleRotVecField`,
  `Papers.arxiv_2506_02383.periodicOrbitCount_circleRotVecField`,
  `Papers.arxiv_2506_02383.periodicOrbitCountBetween_circleRotVecField`: expansivity and closed
  orbit counting on `RiemannianCircle1`.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

section CircleRotation

attribute [local instance] circleFinrankFact

private local instance instCircleSubmonoidChartedSpaceC1 :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

private local instance instCircleSubmonoidIsManifoldC1 :
    IsManifold (𝓡 1) ω (Submonoid.unitSphere ℂ) :=
  inferInstanceAs (IsManifold (𝓡 1) ω Circle)

/-- The analytic round Riemannian metric on `Circle` viewed as the unit sphere in `ℂ`. -/
@[expose] def circleRoundMetric :
    ContMDiffRiemannianMetric (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  TauCeti.sphereRoundMetric (E := ℂ) (n := 1)

/-- The closed round Riemannian circle `S¹` (`TauCeti.WithMetric circleRoundMetric`). -/
abbrev RiemannianCircle1 : Type :=
  TauCeti.WithMetric circleRoundMetric

private lemma connectedSpace_circle_aux : ConnectedSpace Circle := by
  have hsurj : Function.Surjective Circle.exp := fun z ↦
    ⟨Complex.arg (z : ℂ), Subtype.ext (by
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      simpa [Circle.coe_exp] using h)⟩
  rw [connectedSpace_iff_univ, ← hsurj.range_eq]
  exact isConnected_range Circle.exp.continuous

/-- Connectedness of `RiemannianCircle1`. -/
theorem instConnectedSpaceRiemannianCircle1 : ConnectedSpace RiemannianCircle1 := by
  let _ : ConnectedSpace Circle := connectedSpace_circle_aux
  exact (Homeomorph.connectedSpace_iff
    (TauCeti.WithMetric.homeomorph circleRoundMetric)).mpr inferInstance

scoped[Papers.arxiv_2506_02383] attribute [instance] instConnectedSpaceRiemannianCircle1

/-- Regular Hausdorff separation of `RiemannianCircle1` inherited from `Circle`. -/
theorem t3Space_riemannianCircle1 : T3Space RiemannianCircle1 :=
  (TauCeti.WithMetric.homeomorph circleRoundMetric).symm.t3Space

attribute [local instance] t3Space_riemannianCircle1 in
/-- Intrinsic Riemannian metric-space structure on `RiemannianCircle1`. -/
@[instance_reducible, expose]
def instMetricSpaceRiemannianCircle1 : MetricSpace RiemannianCircle1 :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) RiemannianCircle1

scoped[Papers.arxiv_2506_02383] attribute [instance] instMetricSpaceRiemannianCircle1

attribute [local instance] t3Space_riemannianCircle1 in
/-- `RiemannianCircle1` satisfies `IsRiemannianManifold` for its round Riemannian distance. -/
theorem instIsRiemannianManifoldRiemannianCircle1 :
    IsRiemannianManifold (𝓡 1) RiemannianCircle1 :=
  inferInstanceAs
    (let _ : MetricSpace RiemannianCircle1 :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) RiemannianCircle1
    IsRiemannianManifold (𝓡 1) RiemannianCircle1)

scoped[Papers.arxiv_2506_02383] attribute [instance] instIsRiemannianManifoldRiemannianCircle1

private def circleRotAmbientVel (vel : ℝ) (z : ℂ) : ℂ := vel • (Complex.I * z)

private lemma circleRotAmbientVel_mem_orthogonal (vel : ℝ) (z : ℂ) :
    circleRotAmbientVel vel z ∈ (ℝ ∙ z)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]
  simp only [circleRotAmbientVel, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    sub_zero, zero_add, Complex.conj_re, Complex.conj_im]
  ring

private lemma contDiff_circleRotAmbientVel (vel : ℝ) :
    ContDiff ℝ ∞ (circleRotAmbientVel vel) :=
  (ContinuousLinearMap.mul ℝ ℂ (Complex.I)).contDiff.const_smul vel

private abbrev ComplexUnitSphere : Type := Metric.sphere (0 : ℂ) 1

private def circleRotSphereVecField (vel : ℝ) (z : ComplexUnitSphere) : TangentSpace (𝓡 1) z :=
  (TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) z).symm
    ⟨circleRotAmbientVel vel (z : ℂ), circleRotAmbientVel_mem_orthogonal vel (z : ℂ)⟩

/-- Ambient raw rotational vector field `vel • (I * z)` on `Circle`. -/
def circleRotRawVecField (vel : ℝ) (z : Circle) : TangentSpace (𝓡 1) z :=
  circleRotSphereVecField vel z

private lemma mfderiv_coe_circleRotSphereVecField (vel : ℝ) (z : ComplexUnitSphere) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : ComplexUnitSphere → ℂ) z (circleRotSphereVecField vel z) =
      circleRotAmbientVel vel (z : ℂ) := by
  have h := TauCeti.coe_sphereTangentEquiv_apply (E := ℂ) (n := 1) z
    (circleRotSphereVecField vel z)
  dsimp only [circleRotSphereVecField] at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h; exact h.symm

private lemma hasLeftInverse_mfderiv_coe_circle (z : ComplexUnitSphere) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : ComplexUnitSphere → ℂ) z).HasLeftInverse := by
  let P : ℂ →L[ℝ] TangentSpace (𝓡 1) z :=
    (TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) z).symm.toLinearIsometry.toContinuousLinearMap ∘L
      ((ℝ ∙ (z : ℂ))ᗮ).orthogonalProjectionOnto
  refine ⟨P, fun v ↦ ?_⟩
  have h1 : ((ℝ ∙ (z : ℂ))ᗮ).orthogonalProjectionOnto
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : ComplexUnitSphere → ℂ) z v : ℂ) =
      TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) z v := by
    rw [← TauCeti.coe_sphereTangentEquiv_apply (E := ℂ) (n := 1) z v,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (congrArg (TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) z).symm h1).trans
    (LinearIsometryEquiv.symm_apply_apply _ v)

/-- $C^\infty$ regularity of `circleRotRawVecField vel` on `Circle`. -/
lemma contMDiff_circleRotRawVecField (vel : ℝ) :
    ContMDiff (𝓡 1) (𝓡 1).tangent (∞ : ℕ∞ω)
      (fun z : Circle ↦ (⟨z, circleRotRawVecField vel z⟩ : TangentBundle (𝓡 1) Circle)) := by
  have hlift := (contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_circleRotAmbientVel vel)).comp
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := (∞ : ℕ∞ω)))
  intro z₀
  let z₀' : ComplexUnitSphere := z₀
  refine (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ω) z₀').vectorField_of_mfderiv
    (by simp) (hasLeftInverse_mfderiv_coe_circle z₀')
    ((hlift z₀').congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_))
  dsimp only [Function.comp_def]; congr 1
  exact mfderiv_coe_circleRotSphereVecField vel z

/-- Smooth constant-speed rotational vector field `vel • (I * z)` on `RiemannianCircle1`. -/
def circleRotSection (vel : ℝ) :
    Cₛ^∞⟮𝓡 1; EuclideanSpace ℝ (Fin 1),
      fun p : RiemannianCircle1 ↦ TangentSpace (𝓡 1) p⟯ where
  toFun p := circleRotRawVecField vel p.ofWithMetric
  contMDiff_toFun p₀ := by
    refine (TauCeti.WithMetric.contMDiff_ofWithMetric (g := circleRoundMetric)
      (k := ω) p₀).vectorField_of_mfderiv (by simp) ?_ ?_
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearMap.id ℝ _, fun _ ↦ rfl⟩
    · have hcomp := (contMDiff_circleRotRawVecField vel p₀.ofWithMetric).comp p₀
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := circleRoundMetric)
          (k := (∞ : ℕ∞ω)) p₀)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_def]; congr 1
      exact TauCeti.WithMetric.mfderiv_ofWithMetric_apply p
        (circleRotRawVecField vel p.ofWithMetric)

/-- Underlying vector field of `circleRotSection vel` on `RiemannianCircle1`. -/
def circleRotVecField (vel : ℝ) (p : RiemannianCircle1) : TangentSpace (𝓡 1) p :=
  circleRotSection vel p

/-- Definitional unfolding of `circleRotVecField`. -/
lemma circleRotVecField_def (vel : ℝ) (p : RiemannianCircle1) :
    circleRotVecField vel p = circleRotSection vel p := by
  unfold circleRotVecField; rfl

/-- $C^\infty$ regularity of `circleRotVecField vel`. -/
lemma contMDiff_circleRotVecField (vel : ℝ) :
    ContMDiff (𝓡 1) (𝓡 1).tangent (∞ : ℕ∞ω)
      (fun p : RiemannianCircle1 ↦
        (⟨p, circleRotVecField vel p⟩ : TangentBundle (𝓡 1) RiemannianCircle1)) :=
  (circleRotSection vel).contMDiff

/-- $C^1$ regularity of `circleRotVecField vel`. -/
lemma contMDiff_one_circleRotVecField (vel : ℝ) :
    ContMDiff (𝓡 1) (𝓡 1).tangent 1
      (fun p : RiemannianCircle1 ↦
        (⟨p, circleRotVecField vel p⟩ : TangentBundle (𝓡 1) RiemannianCircle1)) :=
  (contMDiff_circleRotVecField vel).of_le (by simp)

/-- Pointwise Riemannian norm of `circleRotVecField vel`: `‖circleRotVecField vel p‖ = |vel|`. -/
theorem norm_circleRotVecField (vel : ℝ) (p : RiemannianCircle1) :
    ‖circleRotVecField vel p‖ = |vel| := by
  let z' : ComplexUnitSphere := p.ofWithMetric
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  change Real.sqrt ((TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner z'
    (circleRotSphereVecField vel z') (circleRotSphereVecField vel z')) = |vel|
  rw [TauCeti.sphereRoundMetric_inner, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_coe_circleRotSphereVecField, real_inner_self_eq_norm_sq, circleRotAmbientVel,
    norm_smul, norm_mul, Complex.norm_I, one_mul, norm_eq_of_mem_sphere z', mul_one,
    Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg vel)]

/-- For `vel ≠ 0`, `circleRotVecField vel` is nonsingular (`singSet = ∅`). -/
theorem singSet_circleRotVecField {vel : ℝ} (hvel : vel ≠ 0) :
    singSet (circleRotVecField vel) = ∅ := by
  ext p
  rw [mem_singSet_iff, mem_empty_iff_false, iff_false, ← norm_eq_zero,
    norm_circleRotVecField vel p, abs_eq_zero]
  exact hvel

private def circleRotCurve (vel : ℝ) (z₀ : Circle) (u : ℝ) : Circle :=
  Circle.exp (vel * u) * z₀

private lemma contMDiff_circleRotCurve (vel : ℝ) (z₀ : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) (∞ : ℕ∞ω) (circleRotCurve vel z₀) := by
  have hc_mem (u : ℝ) : Complex.exp ((vel * u : ℝ) * Complex.I) * (z₀ : ℂ) ∈
      Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, Circle.norm_coe, one_mul]
  have hcont_exp : ContDiff ℝ ∞
      (fun u : ℝ ↦ Complex.exp ((vel * u : ℝ) * Complex.I) * (z₀ : ℂ)) :=
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)).mul contDiff_const
  exact hcont_exp.contMDiff.codRestrict_sphere (E := ℂ) (n := 1) hc_mem

private lemma isMIntegralCurve_circleRotCurve (vel : ℝ) (z₀ : Circle) :
    IsMIntegralCurve (circleRotCurve vel z₀) (circleRotRawVecField vel) := fun u ↦ by
  let γs : ℝ → ComplexUnitSphere := circleRotCurve vel z₀
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γs u :=
    ((contMDiff_circleRotCurve vel z₀).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiable
      one_ne_zero u
  have hvel := TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd
  have hcoe := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) (γs u)).mdifferentiableAt
    one_ne_zero
  have hdu : HasDerivAt (fun r : ℝ ↦ (γs r : ℂ))
      (circleRotAmbientVel vel (γs u : ℂ)) u := by
    have harg : HasDerivAt (fun r : ℝ ↦ ((vel * r : ℝ) : ℂ) * Complex.I)
        ((vel : ℂ) * Complex.I) u := by
      have h1 : HasDerivAt (fun r : ℝ ↦ vel * r) vel u :=
        ((hasDerivAt_id u).const_mul vel).congr_deriv (mul_one vel)
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h1).mul_const Complex.I
    refine (harg.cexp.mul_const (z₀ : ℂ)).congr_deriv ?_
    simp only [circleRotAmbientVel, γs, circleRotCurve, Circle.coe_mul, Circle.coe_exp,
      Complex.real_smul]
    ring
  have heq := (TauCeti.Manifold.hasDerivAt_comp_curve hcoe hvel).unique hdu
  rw [mvfderiv_apply_eq_mfderiv_apply, ← mfderiv_coe_circleRotSphereVecField vel (γs u),
    ← mvfderiv_apply_eq_mfderiv_apply] at heq
  rwa [injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) (γs u) heq] at hvel

/-- Exact global flow of `circleRotVecField vel`: `φ t p = toWithMetric (exp (vel * t) * p)`. -/
theorem flowOfVecField_circleRotVecField (vel t : ℝ) (p : RiemannianCircle1) :
    flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel) t p =
      TauCeti.WithMetric.toWithMetric circleRoundMetric
        (Circle.exp (vel * t) * p.ofWithMetric) := by
  let γ : ℝ → RiemannianCircle1 := fun s ↦
    TauCeti.WithMetric.toWithMetric circleRoundMetric (circleRotCurve vel p.ofWithMetric s)
  have hγ0 : γ 0 = p := by
    simp [γ, circleRotCurve, mul_zero, Circle.exp_zero, one_mul,
      TauCeti.WithMetric.toWithMetric_ofWithMetric]
  suffices hcurve : IsMIntegralCurve γ (circleRotVecField vel) by
    rw [flowOfVecField_def]
    have h := TauCeti.globalFlow_eq_of_isMIntegralCurve (contMDiff_one_circleRotVecField vel)
      (TauCeti.isCompleteVectorField_of_compactSpace (contMDiff_one_circleRotVecField vel))
      hcurve t
    rwa [hγ0] at h
  intro s
  have hto := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := circleRoundMetric)
    (circleRotCurve vel p.ofWithMetric s)).comp s
      (isMIntegralCurve_circleRotCurve vel p.ofWithMetric s)
  refine hto.congr_mfderiv (ContinuousLinearMap.ext fun (a : TangentSpace 𝓘(ℝ, ℝ) s) ↦ ?_)
  rfl

/-- Intrinsic Riemannian distance on `RiemannianCircle1` dominates Euclidean chord distance. -/
theorem norm_sub_le_dist_riemannianCircle1 (p q : RiemannianCircle1) :
    ‖(p.ofWithMetric : ℂ) - (q.ofWithMetric : ℂ)‖ ≤ dist p q := by
  let f : RiemannianCircle1 → ℂ :=
    (fun z : Circle ↦ (z : ℂ)) ∘ TauCeti.WithMetric.ofWithMetric
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 f :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := circleRoundMetric))
  have hbound : ∀ (x : RiemannianCircle1) (v : TangentSpace (𝓡 1) x),
      ‖mvfderiv (𝓡 1) f x v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := fun x v ↦ by
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    let w : TangentSpace (𝓡 1) x.ofWithMetric :=
      mfderiv (𝓡 1) (𝓡 1) TauCeti.WithMetric.ofWithMetric x v
    have hcomp : mvfderiv (𝓡 1) f x v =
        mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) x.ofWithMetric w :=
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply _ x v
    let z' : Metric.sphere (0 : ℂ) 1 := x.ofWithMetric
    let w' : TangentSpace (𝓡 1) z' := w
    have hns : ‖mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z' w'‖ =
        Real.sqrt (circleRoundMetric.inner x.ofWithMetric w w) := by
      change ‖mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z' w'‖ =
        Real.sqrt ((TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner z' w' w')
      rw [TauCeti.sphereRoundMetric_inner, ← norm_eq_sqrt_real_inner]
    rw [hcomp, hns, norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
  have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist hf one_ne_zero hbound p q
  rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := 𝓡 1) p q,
    edist_dist, edist_dist, dist_eq_norm] at hed
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed

private lemma norm_exp_mul_I_sub_one_c1 (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hc := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [mul_pow, sq_abs]; linarith [Real.cos_sq_add_sin_sq θ]
  rw [hre, him, htrig, Real.sqrt_sq (by positivity)]

/-- Arc-length Lipschitz bound on `RiemannianCircle1` along `s ↦ exp s * z`. -/
theorem dist_riemannianCircle1_exp_mul_le (z : Circle) (θ₁ θ₂ : ℝ) :
    dist (TauCeti.WithMetric.toWithMetric circleRoundMetric (Circle.exp θ₁ * z))
        (TauCeti.WithMetric.toWithMetric circleRoundMetric (Circle.exp θ₂ * z)) ≤
      |θ₁ - θ₂| := by
  let γ (s : ℝ) : RiemannianCircle1 :=
    flowOfVecField (circleRotVecField 1) (contMDiff_one_circleRotVecField 1) s
      (TauCeti.WithMetric.toWithMetric circleRoundMetric z)
  have hγ_eq (s : ℝ) : γ s =
      TauCeti.WithMetric.toWithMetric circleRoundMetric (Circle.exp s * z) := by
    dsimp only [γ]
    rw [flowOfVecField_circleRotVecField, one_mul, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hγ_diff : ∀ s : ℝ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 1 γ s := fun s ↦ by
    have hc_mem (u : ℝ) : Complex.exp ((u : ℝ) * Complex.I) * (z : ℂ) ∈
        Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, Circle.norm_coe,
        one_mul]
    have hcont : ContDiff ℝ ∞ (fun u : ℝ ↦ Complex.exp ((u : ℝ) * Complex.I) * (z : ℂ)) :=
      (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).mul contDiff_const
    have hcmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 γ := by
      have heq : γ = TauCeti.WithMetric.toWithMetric circleRoundMetric ∘
          fun u : ℝ ↦ (Circle.exp u * z : Circle) := by
        ext1 u; exact hγ_eq u
      rw [heq]
      exact (TauCeti.WithMetric.contMDiff_toWithMetric (g := circleRoundMetric)).comp
        ((hcont.contMDiff.codRestrict_sphere (E := ℂ) (n := 1) hc_mem).of_le
          (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    exact hcmd s
  have hvel_le : ∀ s ∈ (Set.univ : Set ℝ),
      ‖TauCeti.Manifold.curveVelocity (𝓡 1) γ s‖ ≤ ((1 : ℝ≥0) : ℝ) := fun s _ ↦ by
    have hcurve := isMIntegralCurve_flowOfVecField (circleRotVecField 1)
      (contMDiff_one_circleRotVecField 1)
      (TauCeti.WithMetric.toWithMetric circleRoundMetric z) s
    have hcv : TauCeti.Manifold.curveVelocity (𝓡 1) γ s = circleRotVecField 1 (γ s) := by
      rw [TauCeti.Manifold.curveVelocity_apply]
      have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ s =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circleRotVecField 1 (γ s)) :=
        hcurve.mfderiv
      exact (congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 1) (γ s) ↦ L (1 : ℝ)) h).trans
        (by simp [ContinuousLinearMap.smulRight_apply])
    rw [hcv, norm_circleRotVecField]
    norm_num
  have hlip := TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
    ordConnected_univ (fun s _ ↦ hγ_diff s) hvel_le
  have hed := hlip (mem_univ θ₁) (mem_univ θ₂)
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at hed
  simpa only [← hγ_eq] using (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hed

/-- Intrinsic diameter bound `dist p q ≤ π` on `RiemannianCircle1`. -/
theorem dist_riemannianCircle1_le_pi (p q : RiemannianCircle1) :
    dist p q ≤ Real.pi := by
  set θ : ℝ := Complex.arg ((q.ofWithMetric : ℂ) / (p.ofWithMetric : ℂ))
  have hnorm1 : ‖(q.ofWithMetric : ℂ) / (p.ofWithMetric : ℂ)‖ = 1 := by simp
  have hexp_eq : Circle.exp θ * p.ofWithMetric = q.ofWithMetric := by
    apply Subtype.ext
    have hmul := Complex.norm_mul_exp_arg_mul_I ((q.ofWithMetric : ℂ) / (p.ofWithMetric : ℂ))
    rw [hnorm1, Complex.ofReal_one, one_mul] at hmul
    change (Circle.exp θ : ℂ) * (p.ofWithMetric : ℂ) = (q.ofWithMetric : ℂ)
    rw [Circle.coe_exp, hmul, div_mul_cancel₀ _ (Circle.coe_ne_zero p.ofWithMetric)]
  have hle := dist_riemannianCircle1_exp_mul_le p.ofWithMetric 0 θ
  rw [Circle.exp_zero, one_mul, hexp_eq, TauCeti.WithMetric.toWithMetric_ofWithMetric,
    TauCeti.WithMetric.toWithMetric_ofWithMetric, zero_sub, abs_neg] at hle
  exact hle.trans (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)

/-- Canonical angle `θ ∈ (-π, π]` connecting `p` to `q` on `RiemannianCircle1` with
`|θ| ≤ (π / 2) * dist p q`. -/
theorem exists_angle_riemannianCircle1 (p q : RiemannianCircle1) :
    ∃ θ : ℝ, |θ| ≤ Real.pi ∧
      q = TauCeti.WithMetric.toWithMetric circleRoundMetric
        (Circle.exp θ * p.ofWithMetric) ∧
      |θ| ≤ (Real.pi / 2) * dist p q := by
  set θ : ℝ := Complex.arg ((q.ofWithMetric : ℂ) / (p.ofWithMetric : ℂ))
  have habs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hθ_abs := abs_le.mp habs_le
  have hnorm1 : ‖(q.ofWithMetric : ℂ) / (p.ofWithMetric : ℂ)‖ = 1 := by simp
  have hexp_eq : Circle.exp θ * p.ofWithMetric = q.ofWithMetric := by
    apply Subtype.ext
    have hmul := Complex.norm_mul_exp_arg_mul_I ((q.ofWithMetric : ℂ) / (p.ofWithMetric : ℂ))
    rw [hnorm1, Complex.ofReal_one, one_mul] at hmul
    change (Circle.exp θ : ℂ) * (p.ofWithMetric : ℂ) = (q.ofWithMetric : ℂ)
    rw [Circle.coe_exp, hmul, div_mul_cancel₀ _ (Circle.coe_ne_zero p.ofWithMetric)]
  have hchord : ‖(p.ofWithMetric : ℂ) - (q.ofWithMetric : ℂ)‖ =
      2 * |Real.sin (θ / 2)| := by
    rw [norm_sub_rev, ← hexp_eq, Circle.coe_mul,
      show (Circle.exp θ : ℂ) * (p.ofWithMetric : ℂ) - (p.ofWithMetric : ℂ) =
        (p.ofWithMetric : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) by
          rw [Circle.coe_exp]; ring,
      norm_mul, Circle.norm_coe, one_mul, norm_exp_mul_I_sub_one_c1]
  have hsin_abs : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ_abs.2]))]
    · rw [abs_of_nonpos h0, neg_div,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (by linarith) (by linarith [hθ_abs.1])),
        ← Real.sin_neg]
  have hjordan := Real.mul_le_sin (show 0 ≤ |θ| / 2 by positivity)
    (show |θ| / 2 ≤ Real.pi / 2 by linarith [hθ_abs.1, hθ_abs.2])
  have hbound : (2 / Real.pi) * |θ| ≤ dist p q := by
    calc (2 / Real.pi) * |θ| = 2 * (2 / Real.pi * (|θ| / 2)) := by ring
      _ ≤ 2 * Real.sin (|θ| / 2) := by gcongr
      _ = ‖(p.ofWithMetric : ℂ) - (q.ofWithMetric : ℂ)‖ := by rw [← hsin_abs, ← hchord]
      _ ≤ dist p q := norm_sub_le_dist_riemannianCircle1 p q
  refine ⟨θ, habs_le, ?_, ?_⟩
  · rw [hexp_eq, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  · rw [show |θ| = (Real.pi / 2) * ((2 / Real.pi) * |θ|) by field_simp [Real.pi_ne_zero]]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-- For `vel > 0`, `circleRotVecField vel` is rescaling expansive on `RiemannianCircle1`. -/
theorem isRescalingExpansive_circleRotVecField {vel : ℝ} (hvel : 0 < vel) :
    IsRescalingExpansive (circleRotVecField vel) (contMDiff_one_circleRotVecField vel) := by
  rw [isRescalingExpansive_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun x y h hmono hdist ↦ ?_⟩
  let φ := flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
  have h0 : dist x (φ (h 0) y) ≤ (ε / 2) * vel := by
    have hd := hdist 0
    rwa [Flow.map_zero_apply, norm_circleRotVecField, abs_of_pos hvel] at hd
  obtain ⟨θ, _, hq, hθ_le⟩ := exists_angle_riemannianCircle1 x (φ (h 0) y)
  have h1 : |θ| ≤ (Real.pi / 2) * ((ε / 2) * vel) :=
    hθ_le.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  have h2 : |θ / vel| ≤ (Real.pi / 4) * ε := by
    rw [abs_div, abs_of_pos hvel, div_le_iff₀ hvel]; linarith
  have h3 : (Real.pi / 4) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith [Real.pi_lt_four])
  refine ⟨θ / vel, abs_le.mp (h2.trans h3), ?_⟩
  rw [hq, flowOfVecField_circleRotVecField, mul_div_cancel₀ θ hvel.ne']

/-- For `vel > 0`, `circleRotVecField vel` is $k^*$-expansive on `RiemannianCircle1`. -/
theorem isKStarExpansive_circleRotVecField {vel : ℝ} (hvel : 0 < vel) :
    IsKStarExpansive (circleRotVecField vel) (contMDiff_one_circleRotVecField vel) := by
  rw [isKStarExpansive_iff]
  intro ε hε
  refine ⟨ε * vel / 2, by positivity, fun x y h hmono h0 hdist ↦ ?_⟩
  let φ := flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
  have hd0 : dist x y ≤ ε * vel / 2 := by
    have hd := hdist 0
    rwa [Flow.map_zero_apply, h0, Flow.map_zero_apply] at hd
  obtain ⟨θ, _, hy, hθ_le⟩ := exists_angle_riemannianCircle1 x y
  have h1 : |θ| ≤ (Real.pi / 2) * (ε * vel / 2) :=
    hθ_le.trans (mul_le_mul_of_nonneg_left hd0 (by positivity))
  have h2 : |θ / vel| ≤ (Real.pi / 4) * ε := by
    rw [abs_div, abs_of_pos hvel, div_le_iff₀ hvel]; linarith
  have h3 : |θ / vel| ≤ ε :=
    h2.trans (mul_le_of_le_one_left hε.le (by linarith [Real.pi_lt_four]))
  refine ⟨0, θ / vel, ⟨by linarith [(abs_le.mp h3).1], by linarith [(abs_le.mp h3).2]⟩, ?_⟩
  rw [h0, Flow.map_zero_apply, hy, flowOfVecField_circleRotVecField, mul_div_cancel₀ θ hvel.ne']

/-- For `vel ≠ 0`, `Sing(circleRotVecField vel) = ∅` is dynamically isolated. -/
theorem isDynamicallyIsolatedSing_circleRotVecField {vel : ℝ} (hvel : vel ≠ 0) :
    IsDynamicallyIsolatedSing (circleRotVecField vel) (contMDiff_one_circleRotVecField vel) := by
  rw [isDynamicallyIsolatedSing_iff]
  refine ⟨∅, isOpen_empty, by rw [singSet_circleRotVecField hvel], fun x hx ↦ ?_⟩
  exact absurd (hx 0) (Set.notMem_empty _)

private lemma circleRotVecField_periods_eq {vel : ℝ} (hvel : 0 < vel) (p : RiemannianCircle1) :
    (flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)).periods p =
      AddSubgroup.zmultiples (2 * Real.pi / vel) := by
  ext t
  rw [Flow.mem_periods, flowOfVecField_circleRotVecField]
  constructor
  · intro ht
    have hmul : Circle.exp (vel * t) * p.ofWithMetric = p.ofWithMetric := by
      have := congrArg TauCeti.WithMetric.ofWithMetric ht
      rwa [TauCeti.WithMetric.ofWithMetric_toWithMetric] at this
    have hexp1 : Circle.exp (vel * t) = 1 :=
      (mul_left_inj p.ofWithMetric).mp (by simpa only [one_mul] using hmul)
    have hcexp1 : Complex.exp ((vel * t : ℝ) * Complex.I) = 1 := by
      simpa only [Circle.coe_exp, Circle.coe_one] using congrArg Subtype.val hexp1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcexp1
    have hre : (k : ℤ) * (2 * Real.pi) = vel * t := by
      have := congrArg Complex.im hk
      simpa [Complex.mul_im] using this.symm
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    field_simp [hvel.ne']
    linarith
  · intro ht
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    rw [zsmul_eq_mul] at hk
    have hcexp : Complex.exp ((vel * t : ℝ) * Complex.I) = 1 := by
      rw [← hk, show (vel * ((k : ℝ) * (2 * Real.pi / vel)) : ℝ) = (k : ℝ) * (2 * Real.pi) by
        field_simp [hvel.ne'], Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      push_cast; ring
    have hexp1 : Circle.exp (vel * t) = 1 := Subtype.ext hcexp
    rw [hexp1, one_mul, TauCeti.WithMetric.toWithMetric_ofWithMetric]

private lemma circleRotVecField_unique_primitive {vel : ℝ} (hvel : 0 < vel) :
    let φ := flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
    ∃ γ₀ : Flow.ClosedOrbit φ, γ₀.IsPrimitive ∧ γ₀.period = 2 * Real.pi / vel ∧
      ∀ γ : Flow.ClosedOrbit φ, γ.IsPrimitive → γ = γ₀ := by
  intro φ
  let p₀ : RiemannianCircle1 := TauCeti.WithMetric.toWithMetric circleRoundMetric 1
  have hex_ne : ∃ t : ℝ, φ t p₀ ≠ p₀ := by
    refine ⟨Real.pi / vel, fun h ↦ Circle.exp_pi_ne_one ?_⟩
    have hmul : Circle.exp (vel * (Real.pi / vel)) * (1 : Circle) = 1 := by
      have := congrArg TauCeti.WithMetric.ofWithMetric h
      simpa only [φ, flowOfVecField_circleRotVecField,
        TauCeti.WithMetric.ofWithMetric_toWithMetric] using this
    rwa [mul_div_cancel₀ Real.pi hvel.ne', mul_one] at hmul
  have hper0 : φ (2 * Real.pi / vel) p₀ = p₀ := by
    rw [← φ.mem_periods, circleRotVecField_periods_eq hvel p₀]
    exact AddSubgroup.mem_zmultiples _
  have hmin_pt : ∀ x : RiemannianCircle1, φ.minimalPeriod x = 2 * Real.pi / vel := fun x ↦ by
    refine le_antisymm (φ.minimalPeriod_le ?_ (by positivity)) ?_
    · rw [← φ.mem_periods, circleRotVecField_periods_eq hvel x]
      exact AddSubgroup.mem_zmultiples _
    · have hmp_mem : φ.minimalPeriod x ∈ φ.periods x := by
        rw [φ.mem_periods]; exact φ.apply_minimalPeriod x
      rw [circleRotVecField_periods_eq hvel x, AddSubgroup.mem_zmultiples_iff] at hmp_mem
      obtain ⟨k, hk⟩ := hmp_mem
      rw [zsmul_eq_mul] at hk
      have hex_ne_x : ∃ t : ℝ, φ t x ≠ x := by
        refine ⟨Real.pi / vel, fun h ↦ Circle.exp_pi_ne_one ?_⟩
        have hmul : Circle.exp (vel * (Real.pi / vel)) * x.ofWithMetric = x.ofWithMetric := by
          have := congrArg TauCeti.WithMetric.ofWithMetric h
          simpa only [φ, flowOfVecField_circleRotVecField,
            TauCeti.WithMetric.ofWithMetric_toWithMetric] using this
        rw [mul_div_cancel₀ Real.pi hvel.ne'] at hmul
        exact (mul_left_inj x.ofWithMetric).mp (by simpa only [one_mul] using hmul)
      have hmp_pos : 0 < φ.minimalPeriod x :=
        φ.minimalPeriod_pos_iff.mpr ⟨hex_ne_x, 2 * Real.pi / vel, (by positivity), by
          rw [← φ.mem_periods, circleRotVecField_periods_eq hvel x]
          exact AddSubgroup.mem_zmultiples _⟩
      have hk_pos : (0 : ℤ) < k := by
        by_contra hkle
        have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hkle)
        linarith [mul_nonpos_of_nonpos_of_nonneg hk0 (show 0 ≤ 2 * Real.pi / vel by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      calc 2 * Real.pi / vel = 1 * (2 * Real.pi / vel) := (one_mul _).symm
        _ ≤ (k : ℝ) * (2 * Real.pi / vel) := mul_le_mul_of_nonneg_right hk1 (by positivity)
        _ = φ.minimalPeriod x := hk
  have horb_univ : ∀ x : RiemannianCircle1, Flow.orbit φ x = Set.univ := fun x ↦ by
    ext y; simp only [mem_univ, iff_true]
    obtain ⟨θ, _, hy, _⟩ := exists_angle_riemannianCircle1 x y
    exact (Flow.mem_orbit_iff φ).mpr ⟨θ / vel, by
      rw [hy, flowOfVecField_circleRotVecField, mul_div_cancel₀ θ hvel.ne']⟩
  let γ₀ : Flow.ClosedOrbit φ := Flow.ClosedOrbit.mk
    ⟨p₀, 2 * Real.pi / vel, by positivity, hper0, hex_ne⟩
  have hγ₀_prim : γ₀.IsPrimitive := by
    rw [Flow.ClosedOrbit.isPrimitive_iff]
    simp [γ₀, hmin_pt p₀]
  refine ⟨γ₀, hγ₀_prim, by simp [γ₀], fun γ hγ ↦ ?_⟩
  induction γ using Flow.ClosedOrbit.ind with
  | h traj =>
    have hsup : (Flow.ClosedOrbit.mk traj).support = γ₀.support := by
      simp [γ₀, horb_univ traj.point, horb_univ p₀]
    have hper_eq : (Flow.ClosedOrbit.mk traj).period = γ₀.period := by
      rw [Flow.ClosedOrbit.isPrimitive_iff.mp hγ]
      simpa [γ₀] using hmin_pt traj.point
    exact Flow.ClosedOrbit.ext hsup hper_eq

/-- Exact periodic orbit count `v(t)` for `circleRotVecField vel` (`vel > 0`). -/
theorem periodicOrbitCount_circleRotVecField {vel : ℝ} (hvel : 0 < vel) (t : ℝ) :
    periodicOrbitCount
        (flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)) t =
      if 2 * Real.pi / vel ≤ t then 1 else 0 := by
  let φ := flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
  obtain ⟨γ₀, hγ₀_prim, hγ₀_per, huniq⟩ := circleRotVecField_unique_primitive hvel
  rw [periodicOrbitCount_def]
  split_ifs with hle
  · have hset : {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ≤ t} = {γ₀} := by
      ext γ; refine ⟨fun h ↦ huniq γ h.1, fun h ↦ ?_⟩
      rw [mem_singleton_iff.mp h]; exact ⟨hγ₀_prim, hγ₀_per ▸ hle⟩
    rw [hset, Set.encard_singleton]
  · have hset : {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ≤ t} = ∅ := by
      ext γ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ⟨hprim, hpt⟩
      rw [huniq γ hprim, hγ₀_per] at hpt; exact hle hpt
    rw [hset, Set.encard_empty]

/-- Exact windowed periodic orbit count `v_β(u)` for `circleRotVecField vel` (`vel > 0`). -/
theorem periodicOrbitCountBetween_circleRotVecField {vel : ℝ} (hvel : 0 < vel) (u β : ℝ) :
    periodicOrbitCountBetween
        (flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)) u β =
      if 2 * Real.pi / vel ∈ Set.Icc (u - β) (u + β) then 1 else 0 := by
  let φ := flowOfVecField (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
  obtain ⟨γ₀, hγ₀_prim, hγ₀_per, huniq⟩ := circleRotVecField_unique_primitive hvel
  rw [periodicOrbitCountBetween_def]
  split_ifs with hmem
  · have hset : {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ∈ Set.Icc (u - β) (u + β)} =
        {γ₀} := by
      ext γ; refine ⟨fun h ↦ huniq γ h.1, fun h ↦ ?_⟩
      rw [mem_singleton_iff.mp h]; exact ⟨hγ₀_prim, hγ₀_per ▸ hmem⟩
    rw [hset, Set.encard_singleton]
  · have hset : {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ∈ Set.Icc (u - β) (u + β)} =
        ∅ := by
      ext γ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ⟨hprim, hpmem⟩
      rw [huniq γ hprim, hγ₀_per] at hpmem; exact hmem hpmem
    rw [hset, Set.encard_empty]

end CircleRotation

end

end Papers.arxiv_2506_02383
