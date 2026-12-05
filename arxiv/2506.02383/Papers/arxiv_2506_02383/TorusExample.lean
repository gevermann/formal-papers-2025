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

public import Papers.arxiv_2506_02383.TopologicalEntropyProps
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Dynamics.TopologicalEntropy.Metric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Topology.Separation.Regular
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Smooth Vector Field on the Two-Torus with Positive Rescaled Topological Entropy

Constructs an explicit $C^\infty$ vector field `X` on the closed Riemannian two-torus
`RiemannianTorus2` (`Circle × Circle` equipped with its canonical product round Riemannian metric)
satisfying `0 < e^*(X)` and `e(X) = 0`, establishing Item (4) of the Main Theorem: rescaled
topological entropy can be strictly positive on a surface flow whose classical topological entropy
vanishes, so `e(X) = e^*(X)` fails in general when `Sing(X) ≠ ∅`.

We instantiate the horizontal modulation profile `ρ` on `Circle` via `-z.im` (horizontal velocity
`(z.im • (-i z), 0)`), which has two singular circles `{1, -1} × Circle` (one attracting and one
repelling) and admits the exact closed-form trajectory `t ↦ ((tanh t, (cosh t)⁻¹), w)` from the
regular circle `{(0, 1)} × Circle`, avoiding the transit-time slip at line 1055 of the source.

## Main declarations

- `Papers.arxiv_2506_02383.RiemannianTorus2`: the two-torus `Circle × Circle` carrying its
  analytic product round Riemannian metric and intrinsic Riemannian metric-space structure.
- `Papers.arxiv_2506_02383.torusPositiveEntropySection`,
  `Papers.arxiv_2506_02383.torusPositiveEntropyVecField`: the explicit $C^\infty$ vector field on
  `RiemannianTorus2` with two singular circles `{1, -1} × Circle`.
- `Papers.arxiv_2506_02383.singSet_torusPositiveEntropyVecField`: explicit characterization of
  the singular locus `{1, -1} × Circle`.
- `Papers.arxiv_2506_02383.rescaledTopEntropy_torusPositiveEntropyVecField_pos`:
  `0 < e^*(X)` for the constructed $C^\infty$ vector field on `RiemannianTorus2`.
- `Papers.arxiv_2506_02383.topologicalEntropy_torusPositiveEntropyVecField_eq_zero`:
  `e(X) = 0` for the constructed $C^\infty$ vector field on `RiemannianTorus2`.
- `Papers.arxiv_2506_02383.exists_smooth_vecField_torus_rescaledTopEntropy_pos`:
  Main Theorem Item (4) (`∃ X` smooth on `T²` with `0 < e^*(X)`, `e(X) = 0`, and `e(X) ≠ e^*(X)`).

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Main Theorem Item (4) (lines 229–231) and its proof in Section 4
(lines 1031–1067).

## Formalization Notes

- Line 1055: for the piecewise profile `ρ` equal to `1` on `[-2, -1] ∪ [1, 2]` and `-x` on
  `[-1/4, 1/4]`, orbits starting on `{-2} × [0, 4]` take positive transit time to enter
  `[-1/4, 1/4]` so `‖X(φ_n(p))‖ = c e^{-n}` only for `n ≥ N₀` rather than `e^{-n}` for all `n`.
  Using the smooth trigonometric profile on `Circle` starting at `i = (0, 1)` gives the exact
  global trajectory `(tanh t, (cosh t)⁻¹)` with `‖X(φ_n(p))‖ = (cosh n)⁻¹ ≤ 2 e^{-n}` for all
  `n ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter Function Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

/-! ### 1. Product Round Riemannian Structure on `Circle × Circle` -/

/-- Dimension fact `finrank ℝ ℂ = 1 + 1` viewing `Circle` as the unit sphere in `ℂ`. -/
theorem circleFinrankFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

attribute [local instance] circleFinrankFact

private local instance instCircleSubmonoidChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

private local instance instCircleSubmonoidIsManifold :
    IsManifold (𝓡 1) ω (Submonoid.unitSphere ℂ) :=
  inferInstanceAs (IsManifold (𝓡 1) ω Circle)

/-- The analytic round Riemannian metric on `Circle` viewed as the unit sphere in `ℂ`. -/
def circleRoundContMDiffMetric :
    ContMDiffRiemannianMetric (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  TauCeti.sphereRoundMetric (E := ℂ) (n := 1)

/-- Model with corners `(𝓡 1).prod (𝓡 1)` for the two-torus `Circle × Circle`. -/
abbrev torusModel :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
  (𝓡 1).prod (𝓡 1)

/-- The analytic product round Riemannian metric on `Circle × Circle`. -/
def torusProductMetric :
    ContMDiffRiemannianMetric torusModel ω
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (fun p : Circle × Circle ↦ TangentSpace torusModel p) :=
  circleRoundContMDiffMetric.prodTangentSpace circleRoundContMDiffMetric

/-- The closed Riemannian two-torus `T²`: `Circle × Circle` carrying its canonical product round
Riemannian metric (`TauCeti.WithMetric torusProductMetric`). -/
abbrev RiemannianTorus2 : Type :=
  TauCeti.WithMetric torusProductMetric

private lemma connectedSpace_circle : ConnectedSpace Circle := by
  have hsurj : Function.Surjective Circle.exp := fun z ↦
    ⟨Complex.arg (z : ℂ), Subtype.ext (by
      simpa [Circle.coe_exp, mul_comm] using Complex.norm_mul_exp_arg_mul_I (z : ℂ))⟩
  rw [connectedSpace_iff_univ, ← hsurj.range_eq]
  exact isConnected_range Circle.exp.continuous

/-- Connectedness of `RiemannianTorus2`. -/
theorem instConnectedSpaceRiemannianTorus2 : ConnectedSpace RiemannianTorus2 := by
  let _ : ConnectedSpace Circle := connectedSpace_circle
  exact (Homeomorph.connectedSpace_iff
    (TauCeti.WithMetric.homeomorph torusProductMetric)).mpr inferInstance

scoped[Papers.arxiv_2506_02383] attribute [instance] instConnectedSpaceRiemannianTorus2

/-- Regular Hausdorff separation of `RiemannianTorus2` inherited from `Circle × Circle`. -/
theorem t3Space_riemannianTorus2 : T3Space RiemannianTorus2 :=
  (TauCeti.WithMetric.homeomorph torusProductMetric).symm.t3Space

attribute [local instance] t3Space_riemannianTorus2 in
/-- Intrinsic Riemannian metric-space structure on `RiemannianTorus2`, inducing the manifold
topology definitionally. -/
@[instance_reducible, expose]
def instMetricSpaceRiemannianTorus2 : MetricSpace RiemannianTorus2 :=
  TauCeti.MetricSpace.ofRiemannianMetric torusModel RiemannianTorus2

scoped[Papers.arxiv_2506_02383] attribute [instance] instMetricSpaceRiemannianTorus2

attribute [local instance] t3Space_riemannianTorus2 in
/-- `RiemannianTorus2` satisfies `IsRiemannianManifold` for its intrinsic Riemannian distance. -/
theorem instIsRiemannianManifoldRiemannianTorus2 :
    IsRiemannianManifold torusModel RiemannianTorus2 :=
  inferInstanceAs
    (let _ : MetricSpace RiemannianTorus2 :=
      TauCeti.MetricSpace.ofRiemannianMetric torusModel RiemannianTorus2
    IsRiemannianManifold torusModel RiemannianTorus2)

scoped[Papers.arxiv_2506_02383] attribute [instance] instIsRiemannianManifoldRiemannianTorus2

/-! ### 2. Meridian Vector Field on `Circle` and Its Flow -/

private abbrev ComplexUnitSphere : Type := Metric.sphere (0 : ℂ) 1

private def circleCoe (z : Circle) : ℂ := (z : ℂ)

private lemma contMDiff_circleCoe {m : ℕ∞ω} : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) m circleCoe :=
  contMDiff_coe_sphere (E := ℂ) (n := 1) (m := m)

private def circleAmbientVel (w : ℂ) : ℂ := w.im • (-Complex.I * w)

private lemma circleAmbientVel_re (w : ℂ) : (circleAmbientVel w).re = w.im ^ 2 := by
  simp [circleAmbientVel, sq]

private lemma circleAmbientVel_im (w : ℂ) : (circleAmbientVel w).im = -w.re * w.im := by
  simp [circleAmbientVel]; ring

private lemma circleAmbientVel_mem_orthogonal (w : ℂ) : circleAmbientVel w ∈ (ℝ ∙ w)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]
  simp [circleAmbientVel_re, circleAmbientVel_im]; ring

private lemma contDiff_circleAmbientVel : ContDiff ℝ ∞ circleAmbientVel :=
  Complex.imCLM.contDiff.smul (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).contDiff

private def circleMeridianSphereVecField (z : ComplexUnitSphere) : TangentSpace (𝓡 1) z :=
  (TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) z).symm
    ⟨circleAmbientVel (z : ℂ), circleAmbientVel_mem_orthogonal (z : ℂ)⟩

private lemma mfderiv_coe_circleMeridianSphereVecField (z : ComplexUnitSphere) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : ComplexUnitSphere → ℂ) z (circleMeridianSphereVecField z) =
      circleAmbientVel (z : ℂ) := by
  have h := TauCeti.coe_sphereTangentEquiv_apply (E := ℂ) (n := 1) z
    (circleMeridianSphereVecField z)
  dsimp only [circleMeridianSphereVecField] at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h; exact h.symm

private lemma hasLeftInverse_mfderiv_coe_complexSphere (z : ComplexUnitSphere) :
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
  change (TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) z).symm
    (((ℝ ∙ (z : ℂ))ᗮ).orthogonalProjectionOnto
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : ComplexUnitSphere → ℂ) z v : ℂ)) = v
  rw [h1, LinearIsometryEquiv.symm_apply_apply]

private lemma contMDiff_circleMeridianSphereVecField :
    ContMDiff (𝓡 1) (𝓡 1).tangent (∞ : ℕ∞ω)
      (fun z : ComplexUnitSphere ↦
        (⟨z, circleMeridianSphereVecField z⟩ : TangentBundle (𝓡 1) ComplexUnitSphere)) := by
  have hlift := (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_circleAmbientVel).comp
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := (∞ : ℕ∞ω)))
  intro z₀
  refine (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ω) z₀).vectorField_of_mfderiv
    (by simp) (hasLeftInverse_mfderiv_coe_complexSphere z₀)
    ((hlift z₀).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_))
  dsimp only [Function.comp_def]; congr 1
  exact mfderiv_coe_circleMeridianSphereVecField z

private def circleMeridianVecField (z : Circle) : TangentSpace (𝓡 1) z :=
  circleMeridianSphereVecField z

private lemma contMDiff_circleMeridianVecField :
    ContMDiff (𝓡 1) (𝓡 1).tangent (∞ : ℕ∞ω)
      (fun z : Circle ↦ (⟨z, circleMeridianVecField z⟩ : TangentBundle (𝓡 1) Circle)) :=
  contMDiff_circleMeridianSphereVecField

private lemma mfderiv_circleCoe_circleMeridianVecField (z : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleCoe z (circleMeridianVecField z) = circleAmbientVel (z : ℂ) :=
  mfderiv_coe_circleMeridianSphereVecField z

private lemma circleMeridianSphereVecField_norm (z : ComplexUnitSphere) :
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner z
        (circleMeridianSphereVecField z) (circleMeridianSphereVecField z) = (z : ℂ).im ^ 2 := by
  rw [TauCeti.sphereRoundMetric_inner, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_coe_circleMeridianSphereVecField, real_inner_self_eq_norm_sq, circleAmbientVel,
    norm_smul, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_I, one_mul,
    norm_eq_of_mem_sphere z, mul_one, sq_abs]

private lemma circleMeridianVecField_norm (z : Circle) :
    circleRoundContMDiffMetric.inner z
        (circleMeridianVecField z) (circleMeridianVecField z) = (z : ℂ).im ^ 2 :=
  circleMeridianSphereVecField_norm z

private lemma circle_eq_one_or_neg_one_of_im_eq_zero {z : Circle} (him : (z : ℂ).im = 0) :
    z = 1 ∨ z = -1 := by
  have hsq : (z : ℂ).re ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
    rwa [Circle.norm_coe, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at h1
  rcases sq_eq_one_iff.mp hsq with hre | hre
  · left; apply Subtype.ext; apply Complex.ext <;> simp [hre, him]
  · right; apply Subtype.ext; apply Complex.ext <;> simp [hre, him]

private lemma circleMeridianVecField_eq_zero_iff (z : Circle) :
    circleMeridianVecField z = 0 ↔ z = 1 ∨ z = -1 := by
  let z' : ComplexUnitSphere := z
  change circleMeridianSphereVecField z' = 0 ↔ z = 1 ∨ z = -1
  dsimp only [circleMeridianSphereVecField, circleAmbientVel]
  rw [LinearIsometryEquiv.map_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero, smul_eq_zero]
  have hnz : -Complex.I * (z' : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Circle.coe_ne_zero z)
  simp only [hnz, or_false]
  exact ⟨circle_eq_one_or_neg_one_of_im_eq_zero, by rintro (rfl | rfl) <;> simp [z']⟩

private def circleFlow : Flow ℝ Circle :=
  flowOfVecField circleMeridianVecField (contMDiff_circleMeridianVecField.of_le (by simp))

private lemma hasDerivAt_coe_circleFlow (z : Circle) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (circleFlow s z : ℂ)) (circleAmbientVel (circleFlow t z : ℂ)) t := by
  have hcurve := isMIntegralCurve_flowOfVecField circleMeridianVecField
    (contMDiff_circleMeridianVecField.of_le (by simp)) z t
  have hcoe := (contMDiff_circleCoe (m := 1) (circleFlow t z)).mdifferentiableAt one_ne_zero
  have hvel : mvfderiv (𝓡 1) circleCoe (circleFlow t z)
      (circleMeridianVecField (circleFlow t z)) = circleAmbientVel (circleFlow t z : ℂ) :=
    mfderiv_circleCoe_circleMeridianVecField (circleFlow t z)
  exact hvel ▸ TauCeti.Manifold.hasDerivAt_comp_curve hcoe hcurve

private lemma hasDerivAt_re_circleFlow (z : Circle) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (circleFlow s z : ℂ).re) ((circleFlow t z : ℂ).im ^ 2) t := by
  simpa only [Function.comp_def, Complex.reCLM_apply, circleAmbientVel_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coe_circleFlow z t)

private lemma monotone_re_circleFlow (z : Circle) :
    Monotone (fun s : ℝ ↦ (circleFlow s z : ℂ).re) :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_re_circleFlow z t).differentiableAt)
    fun t ↦ by rw [(hasDerivAt_re_circleFlow z t).deriv]; positivity

private lemma nonwanderingSet_circleFlow_one_subset :
    Dynamics.nonwanderingSet (circleFlow 1) ⊆ ({1, -1} : Set Circle) := by
  intro z hz; by_contra hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  have him0 : (z : ℂ).im ≠ 0 := fun h0 ↦ by
    rcases circle_eq_one_or_neg_one_of_im_eq_zero h0 with h | h <;> exact absurd h (by tauto)
  have him_pos : 0 < (z : ℂ).im ^ 2 := by positivity
  have hlt_one : (z : ℂ).re < (circleFlow 1 z : ℂ).re := by
    have hle : (z : ℂ).re ≤ (circleFlow 1 z : ℂ).re := by
      simpa only [Flow.map_zero_apply] using monotone_re_circleFlow z zero_le_one
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · have hconst : EqOn (fun s : ℝ ↦ (circleFlow s z : ℂ).re) (fun _ : ℝ ↦ (z : ℂ).re)
          (Icc (0 : ℝ) 1) := fun s hs ↦ le_antisymm
        ((monotone_re_circleFlow z hs.2).trans_eq heq.symm)
        (by simpa only [Flow.map_zero_apply] using monotone_re_circleFlow z hs.1)
      have hd1 := (hasDerivAt_re_circleFlow z 0).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      have hd2 := ((hasDerivAt_const (0 : ℝ) (z : ℂ).re).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)).congr hconst (by simp [Flow.map_zero_apply])
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
      have heq0 : (circleFlow 0 z : ℂ).im ^ 2 = 0 := by
        rw [← hd1.derivWithin hu, hd2.derivWithin hu]
      rw [Flow.map_zero_apply] at heq0; linarith
  set c : ℝ := ((z : ℂ).re + (circleFlow 1 z : ℂ).re) / 2
  let U : Set Circle := {w : Circle | (w : ℂ).re < c ∧ c < (circleFlow 1 w : ℂ).re}
  have hcont1 : Continuous (circleFlow 1) := circleFlow.continuous continuous_const continuous_id
  have hUo : IsOpen U :=
    (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp hcont1)))
  have hzU : z ∈ U := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  rw [Dynamics.mem_nonwanderingSet_iff, Dynamics.isNonwanderingPt_iff_isOpen] at hz
  obtain ⟨n, hn, w, hwU, hfnwU⟩ := hz U hUo hzU
  have hiter : ∀ k : ℕ, (circleFlow 1)^[k] w = circleFlow (k : ℝ) w := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, ← Flow.map_add, Nat.cast_add, Nat.cast_one, add_comm]
  have hge : (circleFlow 1 w : ℂ).re ≤ ((circleFlow 1)^[n] w : ℂ).re := by
    rw [hiter n]; exact monotone_re_circleFlow w (by exact_mod_cast hn)
  exact not_lt_of_ge (hwU.2.le.trans hge) hfnwU.1

/-! ### 3. Closed-Form Hyperbolic Trajectory from `i ∈ Circle` -/

private def circleNorthPole : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma norm_tanh_sech (t : ℝ) :
    (⟨Real.tanh t, (Real.cosh t)⁻¹⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
  have hsq : Real.tanh t ^ 2 + (Real.cosh t)⁻¹ ^ 2 = 1 := by
    have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh]; linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [hsq, Real.sqrt_one]

private def circleHyperbolicCurve (t : ℝ) : Circle :=
  ⟨⟨Real.tanh t, (Real.cosh t)⁻¹⟩, norm_tanh_sech t⟩

private lemma circleHyperbolicCurve_zero : circleHyperbolicCurve 0 = circleNorthPole := by
  apply Subtype.ext; apply Complex.ext <;> simp [circleHyperbolicCurve, circleNorthPole]

private lemma contMDiff_circleHyperbolicCurve :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) (∞ : ℕ∞ω) circleHyperbolicCurve := by
  have hre : ContDiff ℝ ∞ Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'
  have him : ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.cosh t)⁻¹) :=
    Real.contDiff_cosh.inv fun t ↦ (Real.cosh_pos t).ne'
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk him)).contMDiff.codRestrict_sphere
    (E := ℂ) (n := 1) norm_tanh_sech

private lemma hasDerivAt_coe_circleHyperbolicCurve (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (circleHyperbolicCurve s : ℂ))
      (circleAmbientVel (circleHyperbolicCurve t : ℂ)) t := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have htanh : HasDerivAt Real.tanh (((Real.cosh t)⁻¹) ^ 2) t := by
    have hq := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh
    rw [show Real.sinh / Real.cosh = Real.tanh from
      funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm] at hq
    refine hq.congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq t; field_simp [hcosh]; linarith
  have hsech : HasDerivAt (fun s : ℝ ↦ (Real.cosh s)⁻¹) (-Real.tanh t * (Real.cosh t)⁻¹) t :=
    ((Real.hasDerivAt_cosh t).inv hcosh).congr_deriv
      (by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh])
  have hsum := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t htanh).add
    (hsech.smul_const Complex.I)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def, Complex.ofRealCLM_apply, Pi.add_apply, circleHyperbolicCurve]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
  · dsimp only [Complex.ofRealCLM_apply]
    apply Complex.ext
    · rw [circleAmbientVel_re]; dsimp only [circleHyperbolicCurve]
      simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    · rw [circleAmbientVel_im]; dsimp only [circleHyperbolicCurve]
      simp only [Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private lemma isMIntegralCurve_circleHyperbolicCurve :
    IsMIntegralCurve circleHyperbolicCurve circleMeridianVecField := by
  intro t
  let γs : ℝ → ComplexUnitSphere := circleHyperbolicCurve
  have hmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γs t :=
    (contMDiff_circleHyperbolicCurve.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiable
      one_ne_zero t
  have hvel := TauCeti.Manifold.hasMFDerivAt_curveVelocity hmdiff
  have hcoe := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) (γs t)).mdifferentiableAt
    one_ne_zero
  have heq := (TauCeti.Manifold.hasDerivAt_comp_curve hcoe hvel).unique
    (hasDerivAt_coe_circleHyperbolicCurve t)
  rw [mvfderiv_apply_eq_mfderiv_apply, ← mfderiv_coe_circleMeridianSphereVecField (γs t),
    ← mvfderiv_apply_eq_mfderiv_apply] at heq
  rwa [injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) (γs t) heq] at hvel

private lemma circleFlow_northPole (t : ℝ) :
    circleFlow t circleNorthPole = circleHyperbolicCurve t := by
  have hv := contMDiff_circleMeridianVecField.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  rw [circleFlow, flowOfVecField_def, ← circleHyperbolicCurve_zero]
  exact TauCeti.globalFlow_eq_of_isMIntegralCurve hv
    (TauCeti.isCompleteVectorField_of_compactSpace hv) isMIntegralCurve_circleHyperbolicCurve t

/-! ### 4. Smooth Vector Field on `RiemannianTorus2` and Product Flow -/

private def torusRawVecField : (p : Circle × Circle) → TangentSpace torusModel p :=
  TauCeti.Manifold.prodVectorField circleMeridianVecField 0

private lemma contMDiff_torusRawVecField :
    ContMDiff torusModel torusModel.tangent (∞ : ℕ∞ω)
      (fun p : Circle × Circle ↦
        (⟨p, torusRawVecField p⟩ : TangentBundle torusModel (Circle × Circle))) :=
  TauCeti.Manifold.contMDiff_prodVectorField contMDiff_circleMeridianVecField
    (contMDiff_zeroSection ℝ (TangentSpace (𝓡 1)))

/-- The smooth vector field `(circleMeridianVecField p.1, 0)` on `RiemannianTorus2` as a bundled
$C^\infty$ section of the tangent bundle. -/
def torusPositiveEntropySection :
    Cₛ^∞⟮torusModel; EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      fun p : RiemannianTorus2 ↦ TangentSpace torusModel p⟯ where
  toFun p := torusRawVecField p.ofWithMetric
  contMDiff_toFun := by
    intro p₀
    refine (TauCeti.WithMetric.contMDiff_ofWithMetric (g := torusProductMetric)
      (k := ω) p₀).vectorField_of_mfderiv (by simp) ?_ ?_
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearMap.id ℝ _, fun _ ↦ rfl⟩
    · have hcomp := (contMDiff_torusRawVecField p₀.ofWithMetric).comp p₀
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := torusProductMetric) (k := (∞ : ℕ∞ω)) p₀)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_def]
      congr 1
      exact TauCeti.WithMetric.mfderiv_ofWithMetric_apply p (torusRawVecField p.ofWithMetric)

/-- Underlying function of `torusPositiveEntropySection` on `RiemannianTorus2`. -/
def torusPositiveEntropyVecField (p : RiemannianTorus2) : TangentSpace torusModel p :=
  torusPositiveEntropySection p

/-- Definitional unfolding of `torusPositiveEntropyVecField`. -/
lemma torusPositiveEntropyVecField_def (p : RiemannianTorus2) :
    torusPositiveEntropyVecField p = torusPositiveEntropySection p := by
  unfold torusPositiveEntropyVecField; rfl

/-- $C^\infty$ regularity of `torusPositiveEntropyVecField`. -/
lemma contMDiff_torusPositiveEntropyVecField :
    ContMDiff torusModel torusModel.tangent (∞ : ℕ∞ω)
      (fun p : RiemannianTorus2 ↦
        (⟨p, torusPositiveEntropyVecField p⟩ : TangentBundle torusModel RiemannianTorus2)) :=
  torusPositiveEntropySection.contMDiff

/-- $C^1$ regularity of `torusPositiveEntropyVecField`. -/
lemma contMDiff_one_torusPositiveEntropyVecField :
    ContMDiff torusModel torusModel.tangent 1
      (fun p : RiemannianTorus2 ↦
        (⟨p, torusPositiveEntropyVecField p⟩ : TangentBundle torusModel RiemannianTorus2)) :=
  contMDiff_torusPositiveEntropyVecField.of_le (by simp)

private lemma norm_torusPositiveEntropyVecField (p : RiemannianTorus2) :
    ‖torusPositiveEntropyVecField p‖ = |(p.ofWithMetric.1 : ℂ).im| := by
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  change Real.sqrt ((circleRoundContMDiffMetric.prodTangentSpace circleRoundContMDiffMetric).inner
    p.ofWithMetric (torusRawVecField p.ofWithMetric) (torusRawVecField p.ofWithMetric)) = _
  rw [Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [torusRawVecField, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, map_zero, add_zero]
  rw [circleMeridianVecField_norm, Real.sqrt_sq_eq_abs]

/-- Singular locus of `torusPositiveEntropyVecField`: the two circles `{1, -1} × Circle`. -/
theorem singSet_torusPositiveEntropyVecField :
    singSet torusPositiveEntropyVecField =
      {p : RiemannianTorus2 | p.ofWithMetric.1 = 1 ∨ p.ofWithMetric.1 = -1} := by
  ext p
  rw [mem_singSet_iff, ← norm_eq_zero, norm_torusPositiveEntropyVecField, abs_eq_zero,
    ← sq_eq_zero_iff (a := (p.ofWithMetric.1 : ℂ).im), ← circleMeridianVecField_norm]
  let z' : ComplexUnitSphere := p.ofWithMetric.1
  change inner ℝ (circleMeridianSphereVecField z') (circleMeridianSphereVecField z') = 0 ↔ _
  rw [inner_self_eq_zero]
  exact circleMeridianVecField_eq_zero_iff p.ofWithMetric.1

private lemma flowOfVecField_torusPositiveEntropyVecField (t : ℝ) (p : RiemannianTorus2) :
    flowOfVecField torusPositiveEntropyVecField contMDiff_one_torusPositiveEntropyVecField t p =
      TauCeti.WithMetric.toWithMetric torusProductMetric
        (circleFlow t p.ofWithMetric.1, p.ofWithMetric.2) := by
  let γ : ℝ → RiemannianTorus2 := fun s ↦
    TauCeti.WithMetric.toWithMetric torusProductMetric
      (circleFlow s p.ofWithMetric.1, p.ofWithMetric.2)
  have hγ0 : γ 0 = p := by
    simp [γ, Flow.map_zero_apply, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  suffices hcurve : IsMIntegralCurve γ torusPositiveEntropyVecField by
    rw [flowOfVecField_def]
    have h := TauCeti.globalFlow_eq_of_isMIntegralCurve contMDiff_one_torusPositiveEntropyVecField
      (TauCeti.isCompleteVectorField_of_compactSpace contMDiff_one_torusPositiveEntropyVecField)
      hcurve t
    rwa [hγ0] at h
  intro s
  have h1 := isMIntegralCurve_flowOfVecField circleMeridianVecField
    (contMDiff_circleMeridianVecField.of_le (by simp)) p.ofWithMetric.1 s
  have h2 := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) p.ofWithMetric.2 s
  have hto := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := torusProductMetric)
    (circleFlow s p.ofWithMetric.1, p.ofWithMetric.2)).comp s (h1.prodMk h2)
  refine hto.congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun (a : TangentSpace 𝓘(ℝ, ℝ) s) ↦ ?_
  let r : ℝ := a
  let q : Circle × Circle := (circleFlow s p.ofWithMetric.1, p.ofWithMetric.2)
  let lhs : TangentSpace torusModel q :=
    (r • circleMeridianVecField q.1, (0 : TangentSpace (𝓡 1) q.2))
  apply (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) q).injective
  change TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) q lhs =
    TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) q (r • torusRawVecField q)
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, map_smul, torusRawVecField,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  simp only [lhs, Pi.zero_apply, Prod.smul_mk, smul_zero]
  rfl

/-! ### 5. Classical Topological Entropy Vanishes (`e(X) = 0`) -/

/-- The classical topological entropy `e(X)` of `torusPositiveEntropyVecField` vanishes. -/
theorem topologicalEntropy_torusPositiveEntropyVecField_eq_zero :
    topologicalEntropy torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField = 0 := by
  let φ := flowOfVecField torusPositiveEntropyVecField contMDiff_one_torusPositiveEntropyVecField
  let e := (TauCeti.WithMetric.homeomorph torusProductMetric).symm
  have hsemiconj : Function.Semiconj e (Prod.map (circleFlow 1) (id : Circle → Circle)) (φ 1) :=
    fun q ↦ by
      dsimp only [e, Prod.map, id_eq]
      rw [TauCeti.WithMetric.coe_homeomorph_symm, flowOfVecField_torusPositiveEntropyVecField,
        TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have huc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  have hle : Dynamics.coverEntropy (φ 1) Set.univ ≤
      Dynamics.coverEntropy (Prod.map (circleFlow 1) (id : Circle → Circle)) Set.univ := by
    rw [← Set.image_univ_of_surjective e.surjective]
    exact Dynamics.coverEntropy_image_le_of_uniformContinuous hsemiconj huc Set.univ
  have hnw_fin : (Dynamics.nonwanderingSet (circleFlow 1)).Finite :=
    ((Set.finite_singleton (-1 : Circle)).insert 1).subset nonwanderingSet_circleFlow_one_subset
  have hcircle_ent : Dynamics.coverEntropy (circleFlow 1) Set.univ = 0 :=
    Dynamics.coverEntropy_univ_eq_zero_of_finite_nonwanderingSet
      (circleFlow.continuous continuous_const continuous_id) hnw_fin
  have hid_ent : Dynamics.coverEntropy (id : Circle → Circle) Set.univ = 0 :=
    Dynamics.coverEntropy_eq_zero_of_isometry Set.univ_nonempty
      isCompact_univ.totallyBounded isometry_id
  have hprod_ent : Dynamics.coverEntropy (Prod.map (circleFlow 1) (id : Circle → Circle))
      Set.univ = 0 := by
    rw [Dynamics.coverEntropy_prod_univ, hcircle_ent, hid_ent, add_zero]
  have hcov0 : Dynamics.coverEntropy (φ 1) Set.univ = 0 :=
    le_antisymm (hle.trans_eq hprod_ent) (Dynamics.coverEntropy_nonneg (φ 1) Set.univ_nonempty)
  rw [topologicalEntropy_def, hcov0, EReal.toReal_zero]

/-! ### 6. Dyadic Circle Separation and Positive Rescaled Topological Entropy (`e^*(X) > 0`) -/

private def circleDyadicPt (n : ℕ) (j : Fin (2 ^ n)) : Circle :=
  Circle.exp (2 * Real.pi * (j : ℝ) / (2 : ℝ) ^ n)

private lemma norm_exp_mul_I_sub_one (θ : ℝ) :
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

private lemma four_div_two_pow_le_norm_circleDyadicPt_sub {n : ℕ} {i j : Fin (2 ^ n)}
    (hij : i ≠ j) :
    (4 : ℝ) / (2 : ℝ) ^ n ≤ ‖(circleDyadicPt n i : ℂ) - (circleDyadicPt n j : ℂ)‖ := by
  wlog hlt : i.1 < j.1 generalizing i j
  · rw [norm_sub_rev]
    exact this hij.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
  let k : ℕ := j.1 - i.1
  have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hlt
  have hk_lt : k < 2 ^ n := lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2
  let m : ℕ := min k (2 ^ n - k)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_min hk1 (Nat.le_sub_of_add_le (by omega))
  have hm_le : 2 * (m : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show 2 * m ≤ 2 ^ n by dsimp [m]; omega)
  set θ₁ : ℝ := 2 * Real.pi * (i.1 : ℝ) / (2 : ℝ) ^ n
  set θ₂ : ℝ := 2 * Real.pi * (j.1 : ℝ) / (2 : ℝ) ^ n
  have hdiff : θ₂ - θ₁ = 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ n := by
    dsimp [θ₁, θ₂, k]; rw [← sub_div, ← mul_sub, Nat.cast_sub hlt.le]
  have hunit : ‖(circleDyadicPt n j : ℂ) - (circleDyadicPt n i : ℂ)‖ =
      ‖Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) - 1‖ := by
    have hmul : (circleDyadicPt n j : ℂ) - (circleDyadicPt n i : ℂ) =
        Complex.exp ((θ₁ : ℂ) * Complex.I) *
          (Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) - 1) := by
      have he1 : (circleDyadicPt n j : ℂ) = Complex.exp ((θ₂ : ℂ) * Complex.I) := Circle.coe_exp θ₂
      have he2 : (circleDyadicPt n i : ℂ) = Complex.exp ((θ₁ : ℂ) * Complex.I) := Circle.coe_exp θ₁
      rw [he1, he2, mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [norm_sub_rev, hunit, norm_exp_mul_I_sub_one]
  set u : ℝ := Real.pi * (m : ℝ) / (2 : ℝ) ^ n
  have hu0 : 0 ≤ u := by positivity
  have hupi : u ≤ Real.pi / 2 := by
    dsimp [u]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin ((θ₂ - θ₁) / 2)| = Real.sin u := by
    rw [show (θ₂ - θ₁) / 2 = Real.pi * (k : ℝ) / (2 : ℝ) ^ n by rw [hdiff]; ring]
    rcases le_total k (2 ^ n - k) with hkle | hkle
    · rw [← show m = k from min_eq_left hkle]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos]))
    · have hsup : Real.pi * (k : ℝ) / (2 : ℝ) ^ n = Real.pi - u := by
        have hm_eq : m = 2 ^ n - k := min_eq_right hkle
        dsimp [u]; rw [hm_eq, Nat.cast_sub hk_lt.le, Nat.cast_pow, Nat.cast_ofNat]; field_simp; ring
      rw [hsup, Real.sin_pi_sub]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos]))
  rw [hsin_eq]
  have hjordan := Real.mul_le_sin hu0 hupi
  calc (4 : ℝ) / (2 : ℝ) ^ n ≤ 4 * (m : ℝ) / (2 : ℝ) ^ n := by gcongr; linarith
    _ = 2 * (2 / Real.pi * u) := by dsimp [u]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ 2 * Real.sin u := by gcongr

private lemma norm_snd_sub_le_dist_torus (p q : RiemannianTorus2) :
    ‖(p.ofWithMetric.2 : ℂ) - (q.ofWithMetric.2 : ℂ)‖ ≤ dist p q := by
  let g : Circle × Circle → ℂ := circleCoe ∘ Prod.snd
  let f : RiemannianTorus2 → ℂ := g ∘ TauCeti.WithMetric.ofWithMetric
  have hsnd : ContMDiff torusModel (𝓡 1) 1 (Prod.snd : Circle × Circle → Circle) := contMDiff_snd
  have hf : ContMDiff torusModel 𝓘(ℝ, ℂ) 1 f :=
    ((contMDiff_circleCoe (m := 1)).comp hsnd).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := torusProductMetric))
  have hbound : ∀ (x : RiemannianTorus2) (v : TangentSpace torusModel x),
      ‖mvfderiv torusModel f x v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    intro x v
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmsnd : MDifferentiableAt torusModel (𝓡 1)
        (Prod.snd : Circle × Circle → Circle) x.ofWithMetric := mdifferentiableAt_snd
    let w : TangentSpace torusModel x.ofWithMetric :=
      mfderiv torusModel torusModel TauCeti.WithMetric.ofWithMetric x v
    let w2 : TangentSpace (𝓡 1) x.ofWithMetric.2 :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) x.ofWithMetric w).2
    have hcomp : mvfderiv torusModel f x v = mvfderiv (𝓡 1) circleCoe x.ofWithMetric.2 w2 := by
      rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
      change mvfderiv torusModel g x.ofWithMetric w = _
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
        mfderiv_comp x.ofWithMetric ((contMDiff_circleCoe (m := 1)
          x.ofWithMetric.2).mdifferentiableAt one_ne_zero) hmsnd,
        ContinuousLinearMap.comp_apply]
      congr 1
      simp only [w2, mfderiv_snd, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      rfl
    let z2 : ComplexUnitSphere := x.ofWithMetric.2
    let w2' : TangentSpace (𝓡 1) z2 := w2
    have hns' : ‖mvfderiv (𝓡 1) ((↑) : ComplexUnitSphere → ℂ) z2 w2'‖ =
        Real.sqrt ((TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner z2 w2' w2') := by
      rw [TauCeti.sphereRoundMetric_inner, ← norm_eq_sqrt_real_inner]
    have hns : ‖mvfderiv (𝓡 1) circleCoe x.ofWithMetric.2 w2‖ =
        Real.sqrt (circleRoundContMDiffMetric.inner x.ofWithMetric.2 w2 w2) := hns'
    rw [hcomp, hns, norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
    refine Real.sqrt_le_sqrt ?_
    change _ ≤ (circleRoundContMDiffMetric.prodTangentSpace circleRoundContMDiffMetric).inner
      x.ofWithMetric w w
    rw [Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner]
    let z1 : ComplexUnitSphere := x.ofWithMetric.1
    let w1 := (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) x.ofWithMetric w).1
    let w1' : TangentSpace (𝓡 1) z1 := w1
    have hpos' : 0 ≤ (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner z1 w1' w1' := by
      rw [TauCeti.sphereRoundMetric_inner]; exact real_inner_self_nonneg
    have hnonneg : 0 ≤ circleRoundContMDiffMetric.inner x.ofWithMetric.1 w1 w1 := hpos'
    linarith
  have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist hf one_ne_zero hbound p q
  rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := torusModel) p q,
    edist_dist, edist_dist, dist_eq_norm] at hed
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed

/-- The constructed smooth vector field `torusPositiveEntropyVecField` on `RiemannianTorus2` has
strictly positive rescaled topological entropy `0 < e^*(X)`. -/
theorem rescaledTopEntropy_torusPositiveEntropyVecField_pos :
    0 < rescaledTopEntropy torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField := by
  let hv := contMDiff_one_torusPositiveEntropyVecField
  let φ := flowOfVecField torusPositiveEntropyVecField hv
  let K : Set RiemannianTorus2 :=
    (fun w : Circle ↦ TauCeti.WithMetric.toWithMetric torusProductMetric (circleNorthPole, w)) ''
      Set.univ
  have hK_comp : IsCompact K :=
    isCompact_univ.image ((TauCeti.WithMetric.continuous_toWithMetric
      (g := torusProductMetric)).comp (continuous_const.prodMk continuous_id))
  have hK_reg : K ⊆ regSet torusPositiveEntropyVecField := by
    rintro _ ⟨w, -, rfl⟩
    rw [mem_regSet_iff, ← norm_pos_iff, norm_torusPositiveEntropyVecField]; simp [circleNorthPole]
  let pt (n : ℕ) (j : Fin (2 ^ n)) : RiemannianTorus2 :=
    TauCeti.WithMetric.toWithMetric torusProductMetric (circleNorthPole, circleDyadicPt n j)
  have hpt_inj (n : ℕ) : Function.Injective (pt n) := by
    intro i j hij; by_contra hne
    have hw : circleDyadicPt n i = circleDyadicPt n j := by
      simpa [pt] using congrArg (fun p : RiemannianTorus2 ↦ p.ofWithMetric.2) hij
    have hpos := four_div_two_pow_le_norm_circleDyadicPt_sub hne
    rw [show ‖(circleDyadicPt n i : ℂ) - (circleDyadicPt n j : ℂ)‖ = 0 by simp [hw]] at hpos
    linarith [show (0 : ℝ) < (4 : ℝ) / (2 : ℝ) ^ n by positivity]
  let E_seq (n : ℕ) : Finset RiemannianTorus2 :=
    (Finset.univ : Finset (Fin (2 ^ n))).map ⟨pt n, hpt_inj n⟩
  have hE_sub (n : ℕ) : (E_seq n : Set RiemannianTorus2) ⊆ K := by
    intro p hp
    simp only [E_seq, Finset.coe_map, Finset.coe_univ, Set.image_univ, mem_range] at hp
    obtain ⟨j, rfl⟩ := hp; exact ⟨circleDyadicPt n j, mem_univ _, rfl⟩
  rw [rescaledTopEntropy_pos_iff]
  refine ⟨K, hK_comp, hK_reg, fun n : ℕ ↦ (n : ℝ), E_seq, tendsto_natCast_atTop_atTop, hE_sub,
    ?_, 2, two_pos, ?_⟩
  · have hev : (fun n : ℕ ↦ enatLogRate (E_seq n).card (n : ℝ)) =ᶠ[atTop]
        fun _ : ℕ ↦ ((Real.log 2 : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [show (E_seq n).card = 2 ^ n by simp [E_seq], enatLogRate_coe_of_pos (pow_pos two_pos n)]
      congr 1
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
    exact_mod_cast Real.log_pos one_lt_two
  · intro n p hp q hq hpq
    simp only [E_seq, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      at hp hq
    obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hq
    have hij : i ≠ j := fun h ↦ hpq (congrArg (pt n) h)
    have hp_reg : pt n i ∈ regSet torusPositiveEntropyVecField :=
      hK_reg ⟨circleDyadicPt n i, mem_univ _, rfl⟩
    refine le_trans ?_ (div_norm_le_rescaledBowenDist hv hp_reg
      ⟨Nat.cast_nonneg n, le_max_left _ _⟩ (pt n j))
    have hflow (k : Fin (2 ^ n)) : φ (n : ℝ) (pt n k) =
        TauCeti.WithMetric.toWithMetric torusProductMetric
          (circleHyperbolicCurve (n : ℝ), circleDyadicPt n k) := by
      dsimp only [φ, pt]
      rw [flowOfVecField_torusPositiveEntropyVecField, TauCeti.WithMetric.ofWithMetric_toWithMetric,
        circleFlow_northPole]
    have hdist : (4 : ℝ) / (2 : ℝ) ^ n ≤ dist (φ (n : ℝ) (pt n i)) (φ (n : ℝ) (pt n j)) := by
      rw [hflow i, hflow j]
      exact (four_div_two_pow_le_norm_circleDyadicPt_sub hij).trans
        (norm_snd_sub_le_dist_torus
          (TauCeti.WithMetric.toWithMetric torusProductMetric
            (circleHyperbolicCurve (n : ℝ), circleDyadicPt n i))
          (TauCeti.WithMetric.toWithMetric torusProductMetric
            (circleHyperbolicCurve (n : ℝ), circleDyadicPt n j)))
    have hnorm_pos : 0 < ‖torusPositiveEntropyVecField (φ (n : ℝ) (pt n i))‖ :=
      norm_flowOfVecField_pos torusPositiveEntropyVecField hv hp_reg (n : ℝ)
    have hnorm_le : ‖torusPositiveEntropyVecField (φ (n : ℝ) (pt n i))‖ ≤
        2 / (Real.exp 1) ^ n := by
      rw [hflow i, norm_torusPositiveEntropyVecField, TauCeti.WithMetric.ofWithMetric_toWithMetric]
      simp only [circleHyperbolicCurve]
      have hcp : 0 < Real.cosh (n : ℝ) := Real.cosh_pos (n : ℝ)
      rw [abs_of_pos (inv_pos.mpr hcp), ← Real.exp_nat_mul, mul_one]
      have hexp_le : Real.exp (n : ℝ) ≤ 2 * Real.cosh (n : ℝ) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(n : ℝ))]
      rw [inv_le_iff_one_le_mul₀ hcp, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos (n : ℝ))]
      linarith
    have hpow_le : (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
    calc (2 : ℝ) = (4 / (Real.exp 1) ^ n) / (2 / (Real.exp 1) ^ n) := by
            have hexp_ne : (Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (Real.exp_pos 1).ne'
            field_simp [hexp_ne]; ring
      _ ≤ (4 / (2 : ℝ) ^ n) / (2 / (Real.exp 1) ^ n) := by gcongr
      _ ≤ dist (φ (n : ℝ) (pt n i)) (φ (n : ℝ) (pt n j)) /
            ‖torusPositiveEntropyVecField (φ (n : ℝ) (pt n i))‖ :=
          div_le_div₀ (by positivity) hdist hnorm_pos hnorm_le

/-- For `torusPositiveEntropyVecField`, classical and rescaled topological entropy differ:
`0 = e(X) ≠ e^*(X)`. -/
theorem topologicalEntropy_ne_rescaledTopEntropy_torusPositiveEntropyVecField :
    topologicalEntropy torusPositiveEntropyVecField contMDiff_one_torusPositiveEntropyVecField ≠
      rescaledTopEntropy torusPositiveEntropyVecField
        contMDiff_one_torusPositiveEntropyVecField := by
  rw [topologicalEntropy_torusPositiveEntropyVecField_eq_zero]
  exact rescaledTopEntropy_torusPositiveEntropyVecField_pos.ne

/-- **Main Theorem, Item (4)**: there exists a $C^\infty$ vector field `X` on the closed Riemannian
two-torus `RiemannianTorus2` with `0 < e^*(X)` and `e(X) = 0`; in particular, `e(X) = e^*(X)` does
not hold in general. -/
theorem exists_smooth_vecField_torus_rescaledTopEntropy_pos :
    ∃ X : Cₛ^∞⟮torusModel; EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        fun p : RiemannianTorus2 ↦ TangentSpace torusModel p⟯,
      0 < rescaledTopEntropy X (X.contMDiff.of_le (by simp)) ∧
        topologicalEntropy X (X.contMDiff.of_le (by simp)) = 0 ∧
        topologicalEntropy X (X.contMDiff.of_le (by simp)) ≠
          rescaledTopEntropy X (X.contMDiff.of_le (by simp)) :=
  ⟨torusPositiveEntropySection, rescaledTopEntropy_torusPositiveEntropyVecField_pos,
    topologicalEntropy_torusPositiveEntropyVecField_eq_zero,
    topologicalEntropy_ne_rescaledTopEntropy_torusPositiveEntropyVecField⟩

end

end Papers.arxiv_2506_02383
