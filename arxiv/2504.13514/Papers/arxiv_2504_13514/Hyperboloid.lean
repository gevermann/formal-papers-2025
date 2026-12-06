module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces", arXiv:2504.13514,
   https://arxiv.org/abs/2504.13514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_13514.TorseForming
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hyperbolic space in the hyperboloid model and examples of torqued and anti-torqued fields

This file endows `TauCeti.hyperboloid E` with its analytic manifold structure and
Lorentz-induced Riemannian metric, establishes the Lorentzian Gauss formula for its Levi-Civita
connection, computes the covariant derivative of projected constant ambient vector fields
`hyperboloidProjectedField P₀`, and constructs the explicit torqued and anti-torqued examples on
open subsets of hyperbolic space under standard Lean axioms, following Aydin, Mihai, and Özgür
(`arXiv:2504.13514`).

## Main declarations

* `Papers.«arxiv-2504.13514».lorentzMetricOnModel`: the pullback of the Lorentzian inner product
  along `TauCeti.Hyperboloid.parametrization` on `E`.
* `Papers.«arxiv-2504.13514».hyperboloidMetric`: the induced analytic Riemannian metric on
  `TauCeti.hyperboloid E`, together with scoped `ChartedSpace`, `IsManifold`, `RiemannianBundle`,
  and `IsContMDiffRiemannianBundle` instances.
* `Papers.«arxiv-2504.13514».hyperboloidAmbientTangent` and
  `Papers.«arxiv-2504.13514».mvfderiv_hyperboloid_coe`: the ambient tangent-space identification
  `T_p ℍⁿ → ℝ × E`.
* `Papers.«arxiv-2504.13514».mvfderiv_hyperboloidAmbientTangent_eq`: the Lorentzian Gauss
  formula on `TauCeti.hyperboloid E`.
* `Papers.«arxiv-2504.13514».hyperboloidProjectedField` and
  `Papers.«arxiv-2504.13514».leviCivitaConnection_hyperboloidProjectedField`: tangential
  projections of constant ambient vector fields and their covariant derivatives.
* `Papers.«arxiv-2504.13514».isProperTorqued_exTorq`: the proper torqued vector field on the open
  subset `exTorqDomain e₀ e₁` of `TauCeti.hyperboloid E` for orthonormal `e₀, e₁`.
* `Papers.«arxiv-2504.13514».not_isTorqued_exTorq_real_one`: sanity check on `E = ℝ` with
  `e₀ = e₁ = 1`, showing why `n ≥ 2` (orthogonal `e₀, e₁`) is required.
* `Papers.«arxiv-2504.13514».isAntiTorqued_exAntitorq`: the anti-torqued vector field with
  conformal scalar `1` on `exAntitorqDomain e₁` for a unit vector `e₁`.

## Source correspondence

* Section 2 (`Manuscript-Aydin-Mihai-Ozgur.tex`, lines 124–138) and Section 3 (Equation `(3)`,
  label `t-con`): hyperboloid embedding, Gauss formula (`mvfderiv_hyperboloidAmbientTangent_eq`),
  and projected constant vector fields (`hyperboloidProjectedField`,
  `leviCivitaConnection_hyperboloidProjectedField`).
* Section 3 (`Manuscript-Aydin-Mihai-Ozgur.tex`, label `ex-torq`): `exTorqField`, `exTorqScalar`,
  `exTorqForm`, and `isProperTorqued_exTorq`, instantiated on `EuclideanSpace ℝ (Fin 2)` via
  `isProperTorqued_exTorq_fin2`, together with the one-dimensional non-orthogonality check
  `not_isTorqued_exTorq_real_one`.
* Section 3 (`Manuscript-Aydin-Mihai-Ozgur.tex`, label `ex-antitorq`): `exAntitorqField`,
  `isAntiTorqued_exAntitorq`, and `isAntiTorqued_exAntitorq_fin2`.
-/

public section

open Bundle FiberBundle Manifold Metric Set TopologicalSpace VectorField
open CovariantDerivative TauCeti
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2504_13514

section HyperboloidManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chart structure on `TauCeti.hyperboloid E` pulled back from `E` along the inverse of the
canonical global parametrization `Hyperboloid.parametrization`. -/
@[instance_reducible, nolint defsWithUnderscore]
scoped instance instChartedSpaceHyperboloid : ChartedSpace E (hyperboloid E) :=
  (Hyperboloid.parametrization.symm : hyperboloid E ≃ₜ E).pullbackChartedSpace

/-- `TauCeti.hyperboloid E` is a real analytic manifold modelled on `E`. -/
scoped instance instIsManifoldHyperboloid : IsManifold 𝓘(ℝ, E) ω (hyperboloid E) :=
  (Hyperboloid.parametrization.symm : hyperboloid E ≃ₜ E).pullback_isManifold 𝓘(ℝ, E) ω

open scoped Papers.arxiv_2504_13514

/-- The global analytic diffeomorphism from `TauCeti.hyperboloid E` onto `E` given by
`Hyperboloid.parametrization.symm`. -/
@[nolint defsWithUnderscore]
def hyperboloidToModelDiffeomorph : hyperboloid E ≃ₘ^ω⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
  (Hyperboloid.parametrization.symm : hyperboloid E ≃ₜ E).pullbackDiffeomorph 𝓘(ℝ, E) ω

@[simp]
theorem coe_hyperboloidToModelDiffeomorph :
    ⇑(hyperboloidToModelDiffeomorph (E := E)) = Hyperboloid.parametrization.symm :=
  Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, E) ω _

@[simp]
theorem coe_hyperboloidToModelDiffeomorph_symm :
    ⇑(hyperboloidToModelDiffeomorph (E := E)).symm = Hyperboloid.parametrization :=
  Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, E) ω _

private def lorentzModelBilin (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (lorentzForm : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ).bilinearComp
    (Hyperboloid.tangentLift (Hyperboloid.parametrization x))
    (Hyperboloid.tangentLift (Hyperboloid.parametrization x))

private theorem lorentzModelBilin_apply (x u v : E) :
    lorentzModelBilin x u v =
      lorentzForm (Hyperboloid.tangentLift (Hyperboloid.parametrization x) u)
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x) v) :=
  (rfl)

private theorem contDiff_lorentzModelBilin :
    ContDiff ℝ (ω : ℕ∞ω) (lorentzModelBilin (E := E)) := by
  have hsq : ContDiff ℝ (ω : ℕ∞ω) (fun x : E ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hsqrt : ContDiff ℝ (ω : ℕ∞ω) (fun x : E ↦ √(1 + ‖x‖ ^ 2)) :=
    hsq.sqrt fun x ↦ by positivity
  have hinv : ContDiff ℝ (ω : ℕ∞ω) (fun x : E ↦ (√(1 + ‖x‖ ^ 2))⁻¹) :=
    hsqrt.inv fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hinner : ContDiff ℝ (ω : ℕ∞ω) (fun x : E ↦ (innerSL ℝ (E := E) x : E →L[ℝ] ℝ)) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff
  have hfst : ContDiff ℝ (ω : ℕ∞ω)
      (fun x : E ↦ (√(1 + ‖x‖ ^ 2))⁻¹ • (innerSL ℝ (E := E) x : E →L[ℝ] ℝ)) :=
    hinv.smul hinner
  let cInl : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ × E) :=
    ContinuousLinearMap.compL ℝ E ℝ (ℝ × E) (ContinuousLinearMap.inl ℝ ℝ E)
  let cInr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hLiftEq :
      (fun x : E ↦ Hyperboloid.tangentLift (Hyperboloid.parametrization x)) =
        fun x ↦ cInl ((√(1 + ‖x‖ ^ 2))⁻¹ • innerSL ℝ x) + cInr := by
    funext x
    ext v
    · simp [Hyperboloid.tangentLift_apply, cInl, cInr, Hyperboloid.coe_parametrization,
        div_eq_inv_mul]
    · simp [Hyperboloid.tangentLift_apply, cInl, cInr]
  have hLift : ContDiff ℝ (ω : ℕ∞ω)
      (fun x : E ↦ Hyperboloid.tangentLift (Hyperboloid.parametrization x)) := by
    rw [hLiftEq]
    exact (cInl.contDiff.comp hfst).add contDiff_const
  rw [← contDiffOn_univ]
  exact (contDiffOn_const (c := (lorentzForm : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ))).clm_bilinearComp
    hLift.contDiffOn hLift.contDiffOn

private theorem isCoercive_lorentzModelBilin (x : E) : IsCoercive (lorentzModelBilin x) := by
  refine ⟨(1 + ‖x‖ ^ 2)⁻¹, by positivity, fun v ↦ ?_⟩
  have h := Hyperboloid.norm_snd_sq_div_le_lorentzForm_self (Hyperboloid.parametrization x)
    ⟨Hyperboloid.tangentLift (Hyperboloid.parametrization x) v,
      Hyperboloid.tangentLift_mem _ _⟩
  have h1 : (Hyperboloid.parametrization x : ℝ × E).1 ^ 2 = 1 + ‖x‖ ^ 2 := by
    simp [Hyperboloid.coe_parametrization, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  have h2 : (Hyperboloid.tangentLift (Hyperboloid.parametrization x) v).2 = v := by
    simp [Hyperboloid.tangentLift_apply]
  rw [h1, h2] at h
  simpa only [lorentzModelBilin_apply, pow_two, div_eq_inv_mul, mul_assoc] using h

/-- The analytic Riemannian metric on the model space `E` obtained by pulling back the ambient
Lorentzian bilinear form along `TauCeti.Hyperboloid.parametrization`. -/
@[nolint defsWithUnderscore]
def lorentzMetricOnModel :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ω E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  coerciveRiemannianMetric lorentzModelBilin contDiff_lorentzModelBilin
    (fun _ _ _ ↦ by
      simp only [lorentzModelBilin_apply]
      exact lorentzForm_comm _ _)
    isCoercive_lorentzModelBilin

@[simp]
theorem lorentzMetricOnModel_inner (x : E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (lorentzMetricOnModel (E := E)).inner x u v =
      lorentzForm
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x)
          (tangentSpaceCastModel 𝓘(ℝ, E) x u))
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x)
          (tangentSpaceCastModel 𝓘(ℝ, E) x v)) := by
  rw [lorentzMetricOnModel, TauCeti.coerciveRiemannianMetric_inner, lorentzModelBilin_apply]

section FiniteDimMetric

variable [FiniteDimensional ℝ E]

/-- The analytic hyperbolic Riemannian metric on `TauCeti.hyperboloid E`, obtained as the pullback
of `lorentzMetricOnModel` along `hyperboloidToModelDiffeomorph`. -/
@[nolint defsWithUnderscore]
def hyperboloidMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ω E
      (fun p : hyperboloid E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  Bundle.ContMDiffRiemannianMetric.pullback (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
    (lorentzMetricOnModel (E := E))
    ⇑(hyperboloidToModelDiffeomorph (E := E))
    (hyperboloidToModelDiffeomorph.contMDiff.of_le le_top)
    fun _ ↦ (hyperboloidToModelDiffeomorph.isInvertible_mfderiv (by simp)).injective

/-- The Lorentz-induced Riemannian bundle structure on `TauCeti.hyperboloid E`. -/
@[nolint defsWithUnderscore]
scoped instance instRiemannianBundleHyperboloid :
    RiemannianBundle (fun p : hyperboloid E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  ⟨(hyperboloidMetric (E := E)).toRiemannianMetric⟩

/-- The Lorentz-induced Riemannian metric on `TauCeti.hyperboloid E` is analytic. -/
scoped instance instIsContMDiffRiemannianBundleHyperboloid :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ω E (fun p : hyperboloid E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  Bundle.instIsContMDiffRiemannianBundle (hyperboloidMetric (E := E))

/-- The Lorentz-induced Riemannian metric on `TauCeti.hyperboloid E` is continuous. -/
scoped instance instIsContinuousRiemannianBundleHyperboloid :
    IsContinuousRiemannianBundle E (fun p : hyperboloid E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  Bundle.instIsContinuousRiemannianBundle
    (hyperboloidMetric (E := E)).toContinuousRiemannianMetric

end FiniteDimMetric

private theorem hasMFDerivAt_hyperboloidToModelDiffeomorph (p : hyperboloid E) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (hyperboloidToModelDiffeomorph (E := E)) p
      ((tangentSpaceCastModel 𝓘(ℝ, E)
          (hyperboloidToModelDiffeomorph p)).symm.toContinuousLinearMap
        ∘L (tangentSpaceCastModel 𝓘(ℝ, E) p).toContinuousLinearMap) := by
  refine ⟨hyperboloidToModelDiffeomorph.continuous.continuousAt, ?_⟩
  have heq :
      writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p (hyperboloidToModelDiffeomorph (E := E)) = id := by
    funext z
    simp [writtenInExtChartAt]
  rw [heq]
  convert hasFDerivWithinAt_id (extChartAt 𝓘(ℝ, E) p p) (Set.range 𝓘(ℝ, E)) using 1
  ext v
  rfl

private theorem mfderiv_hyperboloidToModelDiffeomorph_apply (p : hyperboloid E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    tangentSpaceCastModel 𝓘(ℝ, E) (hyperboloidToModelDiffeomorph p)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hyperboloidToModelDiffeomorph (E := E)) p v) =
      tangentSpaceCastModel 𝓘(ℝ, E) p v := by
  rw [(hasMFDerivAt_hyperboloidToModelDiffeomorph p).mfderiv]
  rfl

/-- The inner product of two tangent vectors to `TauCeti.hyperboloid E` equals the ambient
Lorentzian bilinear form evaluated on their lifts via `Hyperboloid.tangentLift`. -/
theorem hyperboloid_inner_def [FiniteDimensional ℝ E] (p : hyperboloid E)
    (v w : TangentSpace 𝓘(ℝ, E) p) :
    inner ℝ v w =
      lorentzForm
        (Hyperboloid.tangentLift p (tangentSpaceCastModel 𝓘(ℝ, E) p v))
        (Hyperboloid.tangentLift p (tangentSpaceCastModel 𝓘(ℝ, E) p w)) := by
  change (hyperboloidMetric (E := E)).inner p v w = _
  rw [hyperboloidMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    lorentzMetricOnModel_inner, mfderiv_hyperboloidToModelDiffeomorph_apply,
    mfderiv_hyperboloidToModelDiffeomorph_apply, coe_hyperboloidToModelDiffeomorph,
    Hyperboloid.parametrization.apply_symm_apply]

/-- The ambient tangent vector in `ℝ × E` corresponding to a tangent vector `v` at
`p : hyperboloid E`. -/
@[nolint defsWithUnderscore]
def hyperboloidAmbientTangent (p : hyperboloid E) (v : TangentSpace 𝓘(ℝ, E) p) : ℝ × E :=
  Hyperboloid.tangentLift p (tangentSpaceCastModel 𝓘(ℝ, E) p v)

/-- Every ambient tangent vector lifted via `hyperboloidAmbientTangent p` lies in the Lorentz
tangent subspace `Hyperboloid.tangent p`. -/
theorem hyperboloidAmbientTangent_mem (p : hyperboloid E) (v : TangentSpace 𝓘(ℝ, E) p) :
    hyperboloidAmbientTangent p v ∈ Hyperboloid.tangent p :=
  Hyperboloid.tangentLift_mem p _

/-- Each point `p` of the hyperboloid is Lorentz-orthogonal to `hyperboloidAmbientTangent p v`. -/
theorem lorentzForm_self_hyperboloidAmbientTangent (p : hyperboloid E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    lorentzForm (p : ℝ × E) (hyperboloidAmbientTangent p v) = 0 :=
  Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p (hyperboloidAmbientTangent_mem p v)

/-- Every ambient tangent vector `hyperboloidAmbientTangent p v` is Lorentz-orthogonal to `p`. -/
theorem lorentzForm_hyperboloidAmbientTangent_self (p : hyperboloid E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    lorentzForm (hyperboloidAmbientTangent p v) (p : ℝ × E) = 0 := by
  rw [lorentzForm_comm]
  exact lorentzForm_self_hyperboloidAmbientTangent p v

/-- The ambient tangent-space identification `hyperboloidAmbientTangent p` is injective. -/
theorem hyperboloidAmbientTangent_injective (p : hyperboloid E) :
    Function.Injective (hyperboloidAmbientTangent p) := by
  intro v w hvw
  apply (tangentSpaceCastModel 𝓘(ℝ, E) p).injective
  have h2 := congrArg Prod.snd hvw
  simpa [hyperboloidAmbientTangent, Hyperboloid.tangentLift_apply] using h2

/-- The Riemannian inner product on `TauCeti.hyperboloid E` agrees with the ambient Lorentzian
bilinear form on `hyperboloidAmbientTangent`. -/
theorem hyperboloid_inner_eq_lorentzForm_ambientTangent [FiniteDimensional ℝ E]
    (p : hyperboloid E) (v w : TangentSpace 𝓘(ℝ, E) p) :
    inner ℝ v w =
      lorentzForm (hyperboloidAmbientTangent p v) (hyperboloidAmbientTangent p w) :=
  hyperboloid_inner_def p v w

@[simp]
theorem hyperboloidAmbientTangent_add (p : hyperboloid E) (v w : TangentSpace 𝓘(ℝ, E) p) :
    hyperboloidAmbientTangent p (v + w) =
      hyperboloidAmbientTangent p v + hyperboloidAmbientTangent p w := by
  simp only [hyperboloidAmbientTangent, map_add]

@[simp]
theorem hyperboloidAmbientTangent_smul (p : hyperboloid E) (c : ℝ)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    hyperboloidAmbientTangent p (c • v) = c • hyperboloidAmbientTangent p v := by
  simp only [hyperboloidAmbientTangent, map_smul]

/-- The inclusion `TauCeti.hyperboloid E → ℝ × E` is analytic (`C^ω`). -/
theorem contMDiff_hyperboloid_coe :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ω (Subtype.val : hyperboloid E → ℝ × E) := by
  have hparam : ContDiff ℝ (ω : ℕ∞ω) (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) := by
    have hsq : ContDiff ℝ (ω : ℕ∞ω) (fun x : E ↦ 1 + ‖x‖ ^ 2) :=
      contDiff_const.add (contDiff_id.norm_sq ℝ)
    have hfun : (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) =
        fun x ↦ (√(1 + ‖x‖ ^ 2), x) :=
      funext Hyperboloid.coe_parametrization
    rw [hfun]
    exact (hsq.sqrt fun x ↦ by positivity).prodMk contDiff_id
  have hcomp : (Subtype.val : hyperboloid E → ℝ × E) =
      (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) ∘
        (hyperboloidToModelDiffeomorph (E := E)) := by
    funext p
    rw [Function.comp_apply, coe_hyperboloidToModelDiffeomorph,
      Hyperboloid.parametrization.apply_symm_apply]
  rw [hcomp]
  exact hparam.contMDiff.comp hyperboloidToModelDiffeomorph.contMDiff

/-- The vector-valued differential of the inclusion `TauCeti.hyperboloid E → ℝ × E` at `p` sends
`v` to `hyperboloidAmbientTangent p v`. -/
theorem mvfderiv_hyperboloid_coe (p : hyperboloid E) (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (Subtype.val : hyperboloid E → ℝ × E) p v =
      hyperboloidAmbientTangent p v := by
  let pE := hyperboloidToModelDiffeomorph p
  have hf := (Hyperboloid.hasFDerivAt_parametrization pE).hasMFDerivAt
  have h2 := hf.comp p (hasMFDerivAt_hyperboloidToModelDiffeomorph p)
  have hcomp' :
      ((fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) ∘
        hyperboloidToModelDiffeomorph.toEquiv.1) =
        (Subtype.val : hyperboloid E → ℝ × E) := by
    funext q
    rw [Function.comp_apply, Equiv.toFun_as_coe, Diffeomorph.coe_toEquiv,
      coe_hyperboloidToModelDiffeomorph, Hyperboloid.parametrization.apply_symm_apply]
  rw [hcomp'] at h2
  rw [mvfderiv_apply_eq_mfderiv_apply, h2.mfderiv]
  simp only [pE, coe_hyperboloidToModelDiffeomorph, Hyperboloid.parametrization.apply_symm_apply]
  rfl

/-! ### Regularity bridges and Gauss formula -/

private theorem contMDiff_hyperboloid_iff_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω} {f : hyperboloid E → F} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n f ↔ ContDiff ℝ n (f ∘ Hyperboloid.parametrization) := by
  constructor
  · intro hf
    rw [← contMDiff_iff_contDiff]
    have hcomp : f ∘ Hyperboloid.parametrization =
        f ∘ (hyperboloidToModelDiffeomorph (E := E)).symm := by
      rw [coe_hyperboloidToModelDiffeomorph_symm]
    rw [hcomp]
    exact hf.comp (hyperboloidToModelDiffeomorph.symm.contMDiff.of_le le_top)
  · intro hf
    have hcomp : f =
        (f ∘ Hyperboloid.parametrization) ∘ (hyperboloidToModelDiffeomorph (E := E)) := by
      funext p
      rw [Function.comp_apply, Function.comp_apply, coe_hyperboloidToModelDiffeomorph,
        Hyperboloid.parametrization.apply_symm_apply]
    rw [hcomp]
    exact hf.contMDiff.comp (hyperboloidToModelDiffeomorph.contMDiff.of_le le_top)

private theorem contMDiffOn_hyperboloid_iff_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω} {f : hyperboloid E → F} {s : Set (hyperboloid E)} :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) n f s ↔
      ContDiffOn ℝ n (f ∘ Hyperboloid.parametrization) (Hyperboloid.parametrization ⁻¹' s) := by
  constructor
  · intro hf
    rw [← contMDiffOn_iff_contDiffOn]
    have hcomp : f ∘ Hyperboloid.parametrization =
        f ∘ (hyperboloidToModelDiffeomorph (E := E)).symm := by
      rw [coe_hyperboloidToModelDiffeomorph_symm]
    rw [hcomp]
    exact hf.comp (hyperboloidToModelDiffeomorph.symm.contMDiff.of_le le_top).contMDiffOn
      fun x hx ↦ by simpa [coe_hyperboloidToModelDiffeomorph_symm] using hx
  · intro hf
    have hcomp : f =
        (f ∘ Hyperboloid.parametrization) ∘ (hyperboloidToModelDiffeomorph (E := E)) := by
      funext p
      rw [Function.comp_apply, Function.comp_apply, coe_hyperboloidToModelDiffeomorph,
        Hyperboloid.parametrization.apply_symm_apply]
    rw [hcomp]
    refine hf.contMDiffOn.comp
      (hyperboloidToModelDiffeomorph.contMDiff.of_le le_top).contMDiffOn fun p hp ↦ ?_
    rw [Set.mem_preimage, coe_hyperboloidToModelDiffeomorph, Set.mem_preimage,
      Hyperboloid.parametrization.apply_symm_apply]
    exact hp

private theorem tangentCoordChange_hyperboloid (p q z : hyperboloid E) :
    tangentCoordChange 𝓘(ℝ, E) p q z = ContinuousLinearMap.id ℝ E := by
  have heq : extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) p).symm = id := by
    funext w
    simp
  rw [tangentCoordChange_def, heq, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    fderiv_id]

private theorem trivializationAt_hyperboloid_snd (p₀ p : hyperboloid E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p₀ ⟨p, v⟩).2 =
      tangentSpaceCastModel 𝓘(ℝ, E) p v := by
  rw [TangentBundle.trivializationAt_apply_tangentCoordChange, tangentCoordChange_hyperboloid]
  rfl

private theorem contMDiffOn_vectorField_hyperboloid_iff {n : ℕ∞ω}
    {V : Π p : hyperboloid E, TangentSpace 𝓘(ℝ, E) p} {s : Set (hyperboloid E)} :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent n
        (fun p ↦ (V p : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) s ↔
      ContDiffOn ℝ n
        (fun x : E ↦
          tangentSpaceCastModel 𝓘(ℝ, E) (Hyperboloid.parametrization x)
            (V (Hyperboloid.parametrization x)))
        (Hyperboloid.parametrization ⁻¹' s) := by
  let g : hyperboloid E → E := fun p ↦ tangentSpaceCastModel 𝓘(ℝ, E) p (V p)
  have hiff : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n g s ↔
      ContDiffOn ℝ n (g ∘ Hyperboloid.parametrization) (Hyperboloid.parametrization ⁻¹' s) :=
    contMDiffOn_hyperboloid_iff_contDiffOn
  change ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent n
      (fun p ↦ (V p : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) s ↔
    ContDiffOn ℝ n (g ∘ Hyperboloid.parametrization) (Hyperboloid.parametrization ⁻¹' s)
  rw [← hiff]
  constructor
  · intro hV p hp
    have hp' := Bundle.contMDiffWithinAt_totalSpace_iff.mp (hV p hp)
    refine hp'.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_) ?_
    · exact (trivializationAt_hyperboloid_snd p q (V q)).symm
    · exact (trivializationAt_hyperboloid_snd p p (V p)).symm
  · intro hV p hp
    rw [Bundle.contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    refine (hV p hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_) ?_
    · exact trivializationAt_hyperboloid_snd p q (V q)
    · exact trivializationAt_hyperboloid_snd p p (V p)

private theorem contMDiff_vectorField_hyperboloid_iff {n : ℕ∞ω}
    {V : Π p : hyperboloid E, TangentSpace 𝓘(ℝ, E) p} :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent n
        (fun p ↦ (V p : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) ↔
      ContDiff ℝ n
        (fun x : E ↦
          tangentSpaceCastModel 𝓘(ℝ, E) (Hyperboloid.parametrization x)
            (V (Hyperboloid.parametrization x))) := by
  rw [← contMDiffOn_univ, ← contDiffOn_univ]
  simpa using (contMDiffOn_vectorField_hyperboloid_iff (V := V) (s := Set.univ))

private theorem mvfderiv_lorentzForm_apply {M : Type*} [TopologicalSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners ℝ E' H'} [ChartedSpace H' M] {g g' : M → ℝ × E} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ × E) g x)
    (hg' : MDifferentiableAt I 𝓘(ℝ, ℝ × E) g' x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ lorentzForm (g y) (g' y)) x v =
      lorentzForm (mvfderiv I g x v) (g' x) + lorentzForm (g x) (mvfderiv I g' x v) := by
  have hpair : HasMFDerivAt I 𝓘(ℝ, (ℝ × E) × (ℝ × E)) (fun y ↦ (g y, g' y)) x
      ((mvfderiv I g x).prod (mvfderiv I g' x)) :=
    hg.hasMFDerivAt.prodMk hg'.hasMFDerivAt
  let hL := (lorentzForm : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ).hasFDerivAt_of_bilinear
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (g x, g' x)))
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (g x, g' x)))
  have hpair' : mvfderiv I (fun y ↦ (g y, g' y)) x = (mvfderiv I g x).prod (mvfderiv I g' x) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [mvfderiv_apply_eq_mfderiv_apply, hpair.mfderiv]
    exact ContinuousLinearMap.prod_apply _ _ _
  rw [← Function.comp_def (fun p : (ℝ × E) × (ℝ × E) ↦ lorentzForm p.1 p.2) fun y ↦ (g y, g' y),
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun y ↦ (g y, g' y)) (φ := fun p : (ℝ × E) × (ℝ × E) ↦ lorentzForm p.1 p.2)
      hL.differentiableAt hpair.mdifferentiableAt,
    hL.fderiv, hpair']
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, add_comm]

/-- **The Lorentzian Gauss formula** on `TauCeti.hyperboloid E`: differentiating the ambient
tangent lift of a vector field `Y` along `v` gives the ambient tangent lift of the Levi-Civita
covariant derivative `∇_v Y` plus the normal component `⟪v, Y p⟫ p`. -/
theorem mvfderiv_hyperboloidAmbientTangent_eq [FiniteDimensional ℝ E]
    {Y : Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q} {p : hyperboloid E}
    (hY : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q ↦ (Y q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ hyperboloidAmbientTangent q (Y q)) p v =
      hyperboloidAmbientTangent p (leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) Y p v) +
        inner ℝ v (Y p) • (p : ℝ × E) := by
  let f : hyperboloid E → ℝ × E := Subtype.val
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ω f p := contMDiff_hyperboloid_coe p
  have hn : minSmoothness ℝ 2 ≤ (ω : ℕ∞ω) := le_top
  have hcoe_f : ∀ q (w : TangentSpace 𝓘(ℝ, E) q),
      mvfderiv 𝓘(ℝ, E) f q w = hyperboloidAmbientTangent q w := mvfderiv_hyperboloid_coe
  have hDF (U : Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q)
      (hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (U q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E)
        (fun q ↦ hyperboloidAmbientTangent q (U q)) p := by
    have heq : (fun q ↦ hyperboloidAmbientTangent q (U q)) = fun q ↦ mvfderiv 𝓘(ℝ, E) f q (U q) :=
      funext fun q ↦ (hcoe_f q (U q)).symm
    rw [heq]
    exact TauCeti.mdifferentiableAt_mvfderiv_apply hf le_top hU
  let D : (Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q) →
      (Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q) → ℝ × E :=
    fun U V ↦ mvfderiv 𝓘(ℝ, E) (fun q ↦ hyperboloidAmbientTangent q (V q)) p (U p)
  let A : (Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q) →
      (Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q) →
      (Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q) → ℝ :=
    fun U V W ↦ lorentzForm (D U V) (hyperboloidAmbientTangent p (W p))
  have hdiff {U V W : Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q}
      (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (V q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p)
      (hW : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (W q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p) :
      mvfderiv 𝓘(ℝ, E) (fun q ↦ inner ℝ (V q) (W q)) p (U p) = A U V W + A U W V := by
    have heq : (fun q ↦ inner ℝ (V q) (W q)) =
        fun q ↦ lorentzForm (hyperboloidAmbientTangent q (V q))
          (hyperboloidAmbientTangent q (W q)) :=
      funext fun q ↦ hyperboloid_inner_eq_lorentzForm_ambientTangent q (V q) (W q)
    rw [heq, mvfderiv_lorentzForm_apply (hDF V hV) (hDF W hW),
      lorentzForm_comm (hyperboloidAmbientTangent p (V p))]
  have hbracket {U V W : Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q}
      (hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (U q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p)
      (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (V q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p) :
      inner ℝ (mlieBracket 𝓘(ℝ, E) U V p) (W p) = A U V W - A V U W := by
    rw [hyperboloid_inner_eq_lorentzForm_ambientTangent, ← hcoe_f p,
      mvfderiv_mlieBracket hf hn hU hV]
    have hsub :
        mvfderiv 𝓘(ℝ, E) (fun q ↦ mvfderiv 𝓘(ℝ, E) f q (V q)) p (U p) -
          mvfderiv 𝓘(ℝ, E) (fun q ↦ mvfderiv 𝓘(ℝ, E) f q (U q)) p (V p) =
          D U V - D V U := by
      simp [D, hcoe_f]
    rw [hsub, map_sub, sub_apply]
  have hinner_nabla (w : TangentSpace 𝓘(ℝ, E) p) :
      inner ℝ (leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) Y p v) w =
        lorentzForm
          (mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ hyperboloidAmbientTangent q (Y q)) p v)
          (hyperboloidAmbientTangent p w) := by
    let X : Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q := FiberBundle.extend E v
    let Z : Π q : hyperboloid E, TangentSpace 𝓘(ℝ, E) q := FiberBundle.extend E w
    have hX : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (X q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p :=
      FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
    have hZ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (Z q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p :=
      FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E w
    have hk := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, E)) (M := hyperboloid E)
      (X := X) (Y := Y) (Z := Z) hX hY hZ
    rw [TauCeti.Manifold.koszul_apply, hdiff hY hZ, hdiff hZ hX, hdiff hX hY,
      hbracket hX hY, hbracket hX hZ, hbracket hY hZ] at hk
    have hv : X p = v := extend_apply_self E v
    have hw : Z p = w := extend_apply_self E w
    simp only [A, D, hv, hw] at hk
    linarith
  have horth :
      lorentzForm (p : ℝ × E)
          (mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ hyperboloidAmbientTangent q (Y q)) p v) =
        -inner ℝ v (Y p) := by
    have hzero : (fun q : hyperboloid E ↦
        lorentzForm (q : ℝ × E) (hyperboloidAmbientTangent q (Y q))) = fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ lorentzForm_self_hyperboloidAmbientTangent q (Y q)
    have hfd := mvfderiv_lorentzForm_apply (I := 𝓘(ℝ, E))
      (hf.mdifferentiableAt (by simp)) (hDF Y hY) v
    rw [hzero, mvfderiv_const, zero_apply, hcoe_f p,
      ← hyperboloid_inner_eq_lorentzForm_ambientTangent] at hfd
    linarith
  let Dv := mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ hyperboloidAmbientTangent q (Y q)) p v
  let u : TangentSpace 𝓘(ℝ, E) p :=
    (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
      (Hyperboloid.tangentEquiv p (Hyperboloid.tangentProjection p Dv))
  have hu_amb : hyperboloidAmbientTangent p u = (Hyperboloid.tangentProjection p Dv : ℝ × E) := by
    simp only [u, hyperboloidAmbientTangent, ContinuousLinearEquiv.apply_symm_apply,
      ← Hyperboloid.coe_tangentEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  have hu_eq : u = leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) Y p v := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [hinner_nabla w, hyperboloid_inner_eq_lorentzForm_ambientTangent, hu_amb]
    exact Hyperboloid.lorentzForm_tangentProjection p Dv
      ⟨hyperboloidAmbientTangent p w, hyperboloidAmbientTangent_mem p w⟩
  have hproj := Hyperboloid.coe_tangentProjection p Dv
  rw [← hu_amb, hu_eq, horth] at hproj
  change (hyperboloidAmbientTangent p (leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) Y p v) :
    ℝ × E) = Dv + (-inner ℝ v (Y p)) • (p : ℝ × E) at hproj
  rw [neg_smul, ← sub_eq_add_neg] at hproj
  exact eq_add_of_sub_eq hproj.symm

/-- The tangential projection `P₀ + lorentzForm P₀ p • p` of a constant ambient vector
`P₀ : ℝ × E`, viewed as a smooth vector field on `TauCeti.hyperboloid E`. -/
@[nolint defsWithUnderscore]
def hyperboloidProjectedField (P₀ : ℝ × E) (p : hyperboloid E) : TangentSpace 𝓘(ℝ, E) p :=
  (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
    (Hyperboloid.tangentEquiv p (Hyperboloid.tangentProjection p P₀))

/-- The ambient tangent lift of `hyperboloidProjectedField P₀ p` equals
`P₀ + lorentzForm P₀ p • p`. -/
theorem hyperboloidAmbientTangent_hyperboloidProjectedField (P₀ : ℝ × E) (p : hyperboloid E) :
    hyperboloidAmbientTangent p (hyperboloidProjectedField P₀ p) =
      P₀ + lorentzForm P₀ (p : ℝ × E) • (p : ℝ × E) := by
  simp only [hyperboloidProjectedField, hyperboloidAmbientTangent,
    ContinuousLinearEquiv.apply_symm_apply, ← Hyperboloid.coe_tangentEquiv_symm,
    ContinuousLinearEquiv.symm_apply_apply, Hyperboloid.coe_tangentProjection, lorentzForm_comm]

/-- In model coordinates on `E`, `hyperboloidProjectedField P₀ p` is the spatial component of
`P₀ + lorentzForm P₀ p • p`. -/
theorem hyperboloidProjectedField_cast (P₀ : ℝ × E) (p : hyperboloid E) :
    tangentSpaceCastModel 𝓘(ℝ, E) p (hyperboloidProjectedField P₀ p) =
      P₀.2 + lorentzForm P₀ (p : ℝ × E) • (p : ℝ × E).2 := by
  simp only [hyperboloidProjectedField, ContinuousLinearEquiv.apply_symm_apply,
    Hyperboloid.tangentEquiv_apply, Hyperboloid.coe_tangentProjection, lorentzForm_comm,
    Prod.snd_add, Prod.smul_snd]

/-- The tangential projection of a nonzero purely spatial ambient vector `(0, e)` never vanishes
on `TauCeti.hyperboloid E`. -/
theorem hyperboloidProjectedField_ne_zero {e : E} (he : e ≠ 0) (p : hyperboloid E) :
    hyperboloidProjectedField (0, e) p ≠ 0 := by
  intro h0
  have h := congrArg (hyperboloidAmbientTangent p) h0
  rw [hyperboloidAmbientTangent_hyperboloidProjectedField, hyperboloidAmbientTangent, map_zero,
    map_zero] at h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul, zero_add,
    lorentzForm_apply, zero_mul, sub_zero] at hfst
  rcases mul_eq_zero.mp hfst with hinner | hp1
  · simp only [Prod.snd_zero, lorentzForm_apply, zero_mul, sub_zero,
      hinner, zero_smul, add_zero] at hsnd
    exact he hsnd
  · exact (Hyperboloid.time_pos p).ne' hp1

/-- The projected constant ambient vector field `hyperboloidProjectedField P₀` is `C^∞`. -/
theorem contMDiff_hyperboloidProjectedField (P₀ : ℝ × E) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent (⊤ : ℕ∞)
      (fun p ↦ (hyperboloidProjectedField P₀ p : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) := by
  rw [contMDiff_vectorField_hyperboloid_iff]
  have heq :
      (fun x : E ↦
        tangentSpaceCastModel 𝓘(ℝ, E) (Hyperboloid.parametrization x)
          (hyperboloidProjectedField P₀ (Hyperboloid.parametrization x))) =
      fun x : E ↦
        P₀.2 + (inner ℝ P₀.2 x - P₀.1 * √(1 + ‖x‖ ^ 2)) • x := by
    funext x
    rw [hyperboloidProjectedField_cast, Hyperboloid.coe_parametrization]
    simp [lorentzForm_apply]
  rw [heq]
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ √(1 + ‖x‖ ^ 2)) :=
    hsq.sqrt fun x ↦ by positivity
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ inner ℝ P₀.2 x) :=
    (innerSL ℝ P₀.2).contDiff
  exact contDiff_const.add ((hlin.sub (contDiff_const.mul hsqrt)).smul contDiff_id)

/-- The Levi-Civita covariant derivative of the projected constant ambient vector field
`hyperboloidProjectedField P₀` along `v` equals `lorentzForm P₀ p • v`. -/
theorem leviCivitaConnection_hyperboloidProjectedField [FiniteDimensional ℝ E] (P₀ : ℝ × E)
    (p : hyperboloid E) (v : TangentSpace 𝓘(ℝ, E) p) :
    leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) (hyperboloidProjectedField P₀) p v =
      lorentzForm P₀ (p : ℝ × E) • v := by
  have hT := ((contMDiff_hyperboloidProjectedField P₀).mdifferentiable (by simp)) p
  have hgauss := mvfderiv_hyperboloidAmbientTangent_eq hT v
  have heq :
      (fun q : hyperboloid E ↦ hyperboloidAmbientTangent q (hyperboloidProjectedField P₀ q)) =
      (fun _ : hyperboloid E ↦ P₀) +
        (fun q : hyperboloid E ↦ lorentzForm P₀ (q : ℝ × E)) •
          (Subtype.val : hyperboloid E → ℝ × E) :=
    funext (hyperboloidAmbientTangent_hyperboloidProjectedField P₀)
  have hcoe : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (Subtype.val : hyperboloid E → ℝ × E) p :=
    (contMDiff_hyperboloid_coe p).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun q : hyperboloid E ↦ lorentzForm P₀ (q : ℝ × E)) p :=
    ((lorentzForm P₀ : (ℝ × E) →L[ℝ] ℝ).contMDiff (n := 1).mdifferentiable one_ne_zero _).comp p
      hcoe
  have hsmul :
      mvfderiv 𝓘(ℝ, E) ((fun q : hyperboloid E ↦ lorentzForm P₀ (q : ℝ × E)) •
        (Subtype.val : hyperboloid E → ℝ × E)) p v =
        lorentzForm P₀ (p : ℝ × E) • mvfderiv 𝓘(ℝ, E) (Subtype.val : hyperboloid E → ℝ × E) p v +
          mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ lorentzForm P₀ (q : ℝ × E)) p v •
            (p : ℝ × E) := by
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
      congrArg (fun L : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ × E ↦ L v) (mvfderiv_smul hL hcoe)
  have hdL :
      mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ lorentzForm P₀ (q : ℝ × E)) p v =
        lorentzForm P₀ (hyperboloidAmbientTangent p v) := by
    change mvfderiv 𝓘(ℝ, E) ((lorentzForm P₀ : (ℝ × E) →L[ℝ] ℝ) ∘ Subtype.val) p v = _
    rw [(lorentzForm P₀ : (ℝ × E) →L[ℝ] ℝ).mvfderiv_comp_apply hcoe v, mvfderiv_hyperboloid_coe]
  have hderiv :
      mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ hyperboloidAmbientTangent q
        (hyperboloidProjectedField P₀ q)) p v =
        lorentzForm P₀ (p : ℝ × E) • hyperboloidAmbientTangent p v +
          lorentzForm P₀ (hyperboloidAmbientTangent p v) • (p : ℝ × E) := by
    rw [heq, mvfderiv_add mdifferentiableAt_const (hL.smul hcoe), add_apply, mvfderiv_const,
      zero_apply, zero_add, hsmul, hdL, mvfderiv_hyperboloid_coe]
  have hinner :
      inner ℝ v (hyperboloidProjectedField P₀ p) =
        lorentzForm P₀ (hyperboloidAmbientTangent p v) := by
    rw [hyperboloid_inner_eq_lorentzForm_ambientTangent,
      hyperboloidAmbientTangent_hyperboloidProjectedField, map_add, map_smul,
      lorentzForm_hyperboloidAmbientTangent_self, smul_zero, add_zero, lorentzForm_comm]
  rw [hderiv, hinner] at hgauss
  apply hyperboloidAmbientTangent_injective p
  rw [hyperboloidAmbientTangent_smul]
  exact add_right_cancel hgauss.symm

private theorem mvfderiv_hyperboloid_fst (p : hyperboloid E) (w : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ (q : ℝ × E).1) p w =
      (hyperboloidAmbientTangent p w).1 := by
  have hcoe : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (Subtype.val : hyperboloid E → ℝ × E) p :=
    (contMDiff_hyperboloid_coe p).mdifferentiableAt (by simp)
  change mvfderiv 𝓘(ℝ, E) ((ContinuousLinearMap.fst ℝ ℝ E) ∘ Subtype.val) p w = _
  rw [(ContinuousLinearMap.fst ℝ ℝ E).mvfderiv_comp_apply hcoe w, mvfderiv_hyperboloid_coe]
  rfl

private theorem mvfderiv_hyperboloid_inner_snd (e : E) (p : hyperboloid E)
    (w : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ inner ℝ (q : ℝ × E).2 e) p w =
      inner ℝ (hyperboloidAmbientTangent p w).2 e := by
  have hcoe : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (Subtype.val : hyperboloid E → ℝ × E) p :=
    (contMDiff_hyperboloid_coe p).mdifferentiableAt (by simp)
  let L : (ℝ × E) →L[ℝ] ℝ :=
    ((innerSL ℝ (E := E)).flip e).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hfun : (fun q : hyperboloid E ↦ inner ℝ (q : ℝ × E).2 e) = L ∘ Subtype.val := by
    funext q
    simp only [L, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd']
    rfl
  rw [hfun, L.mvfderiv_comp_apply hcoe w, mvfderiv_hyperboloid_coe]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_snd']
  rfl

private theorem mvfderiv_hyperboloid_inner_snd_inv {e : E} {p : hyperboloid E}
    (hne : inner ℝ (p : ℝ × E).2 e ≠ 0) (w : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ (inner ℝ (q : ℝ × E).2 e)⁻¹) p w =
      -(inner ℝ (p : ℝ × E).2 e ^ 2)⁻¹ * inner ℝ (hyperboloidAmbientTangent p w).2 e := by
  let L : (ℝ × E) →L[ℝ] ℝ :=
    ((innerSL ℝ (E := E)).flip e).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hfun : (fun q : hyperboloid E ↦ inner ℝ (q : ℝ × E).2 e) = L ∘ Subtype.val := by
    funext q
    simp only [L, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd']
    rfl
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
      (fun q : hyperboloid E ↦ inner ℝ (q : ℝ × E).2 e) p := by
    rw [hfun]
    exact (L.contMDiff.contMDiffAt.comp p (contMDiff_hyperboloid_coe p)).mdifferentiableAt
      (by simp)
  have hinv := hasDerivAt_inv hne
  change mvfderiv 𝓘(ℝ, E)
      ((fun t : ℝ ↦ t⁻¹) ∘ fun q : hyperboloid E ↦ inner ℝ (q : ℝ × E).2 e) p w = _
  rw [TauCeti.mvfderiv_scalar_comp hmd hinv.differentiableAt, hinv.deriv, smul_apply,
    smul_eq_mul, mvfderiv_hyperboloid_inner_snd]

end HyperboloidManifold

/-! ### Proper torqued vector field on an open subset of `ℍⁿ` -/

section ExampleTorqued

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open TauCeti.Manifold
open scoped Papers.arxiv_2504_13514

/-- The open domain `{(t, x) ∈ ℍⁿ : t * ⟪x, e₀⟫ * ⟪x, e₁⟫ ≠ 0 ∧ t ≠ ⟪x, e₁⟫}` on which the
torqued example `exTorqField` is defined. -/
@[nolint defsWithUnderscore]
def exTorqDomain (e₀ e₁ : E) : Opens (hyperboloid E) where
  carrier := {p : hyperboloid E |
    (p : ℝ × E).1 * inner ℝ (p : ℝ × E).2 e₀ * inner ℝ (p : ℝ × E).2 e₁ ≠ 0 ∧
      (p : ℝ × E).1 ≠ inner ℝ (p : ℝ × E).2 e₁}
  is_open' := by
    have hc1 : Continuous fun p : hyperboloid E ↦ (p : ℝ × E).1 :=
      continuous_fst.comp continuous_subtype_val
    have hc2 : Continuous fun p : hyperboloid E ↦ inner ℝ (p : ℝ × E).2 e₀ :=
      ((innerSL ℝ (E := E)).flip e₀).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hc3 : Continuous fun p : hyperboloid E ↦ inner ℝ (p : ℝ × E).2 e₁ :=
      ((innerSL ℝ (E := E)).flip e₁).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hsub : {p : hyperboloid E | (p : ℝ × E).1 ≠ inner ℝ (p : ℝ × E).2 e₁} =
        (fun p : hyperboloid E ↦ (p : ℝ × E).1 - inner ℝ (p : ℝ × E).2 e₁) ⁻¹' {0}ᶜ := by
      ext p
      simp [sub_eq_zero]
    rw [Set.ofPred_and, hsub]
    exact (isOpen_ne.preimage ((hc1.mul hc2).mul hc3)).inter (isOpen_ne.preimage (hc1.sub hc3))

@[simp]
theorem mem_exTorqDomain {e₀ e₁ : E} {p : hyperboloid E} :
    p ∈ exTorqDomain e₀ e₁ ↔
      (p : ℝ × E).1 * inner ℝ (p : ℝ × E).2 e₀ * inner ℝ (p : ℝ × E).2 e₁ ≠ 0 ∧
        (p : ℝ × E).1 ≠ inner ℝ (p : ℝ × E).2 e₁ :=
  Iff.rfl

private theorem inner_e₀_ne_zero_of_mem_exTorqDomain {e₀ e₁ : E} {p : hyperboloid E}
    (hp : p ∈ exTorqDomain e₀ e₁) : inner ℝ (p : ℝ × E).2 e₀ ≠ 0 := by
  intro h0
  apply (mem_exTorqDomain.mp hp).1
  simp [h0]

private theorem inner_e₁_ne_zero_of_mem_exTorqDomain {e₀ e₁ : E} {p : hyperboloid E}
    (hp : p ∈ exTorqDomain e₀ e₁) : inner ℝ (p : ℝ × E).2 e₁ ≠ 0 := by
  intro h0
  apply (mem_exTorqDomain.mp hp).1
  simp [h0]

/-- For orthonormal vectors `e₀, e₁`, the open domain `exTorqDomain e₀ e₁` is nonempty,
witnessed by `Hyperboloid.parametrization (2 • e₀ + 3 • e₁)`. -/
theorem nonempty_exTorqDomain {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (horth : inner ℝ e₀ e₁ = 0) : Nonempty (exTorqDomain e₀ e₁) := by
  let x : E := (2 : ℝ) • e₀ + (3 : ℝ) • e₁
  let p : hyperboloid E := Hyperboloid.parametrization x
  have he₀sq : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁sq : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have horth' : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, horth]
  have hx0 : inner ℝ x e₀ = 2 := by
    simp only [x, inner_add_left, inner_smul_left, he₀sq, horth', mul_one, mul_zero, add_zero,
      starRingEnd_apply, star_trivial]
  have hx1 : inner ℝ x e₁ = 3 := by
    simp only [x, inner_add_left, inner_smul_left, horth, he₁sq, mul_zero, mul_one, zero_add,
      starRingEnd_apply, star_trivial]
  have hxnorm : ‖x‖ ^ 2 = 13 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      he₀sq, he₁sq, horth, horth', starRingEnd_apply, star_trivial]
    norm_num
  have hp1 : (p : ℝ × E).1 = √14 := by
    simp only [p, Hyperboloid.coe_parametrization, hxnorm]
    norm_num
  have hp2 : (p : ℝ × E).2 = x := by simp [p, Hyperboloid.coe_parametrization]
  refine ⟨⟨p, ?_⟩⟩
  rw [mem_exTorqDomain, hp1, hp2, hx0, hx1]
  refine ⟨by positivity, ?_⟩
  intro hsqrt
  have hsq := congrArg (· ^ 2) hsqrt
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)] at hsq

/-- The ratio `t / ⟪x, e₁⟫` on `TauCeti.hyperboloid E`. -/
@[nolint defsWithUnderscore]
def exTorqG (e₁ : E) (p : hyperboloid E) : ℝ :=
  (p : ℝ × E).1 / inner ℝ (p : ℝ × E).2 e₁

private theorem contMDiffOn_exTorqG (e₀ e₁ : E) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (exTorqG e₁)
      (exTorqDomain e₀ e₁ : Set (hyperboloid E)) := by
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun p : hyperboloid E ↦ (p : ℝ × E).1) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contMDiff.comp (contMDiff_hyperboloid_coe.of_le le_top)
  have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun p : hyperboloid E ↦ inner ℝ (p : ℝ × E).2 e₁) :=
    ((innerSL ℝ (E := E)).flip e₁).contMDiff.comp
      ((ContinuousLinearMap.snd ℝ ℝ E).contMDiff.comp (contMDiff_hyperboloid_coe.of_le le_top))
  exact h1.contMDiffOn.div₀ h2.contMDiffOn fun p hp ↦ inner_e₁_ne_zero_of_mem_exTorqDomain hp

/-- The smooth function `g(p) = t / ⟪x, e₁⟫` on the open submanifold `exTorqDomain e₀ e₁`. -/
@[nolint defsWithUnderscore]
def exTorqGFn (e₀ e₁ : E) : C^∞⟮𝓘(ℝ, E), exTorqDomain e₀ e₁; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p ↦ exTorqG e₁ p.1, fun p ↦
    ((contMDiffOn_exTorqG e₀ e₁).contMDiffAt ((exTorqDomain e₀ e₁).isOpen.mem_nhds p.2)).comp p
      contMDiff_subtype_val.contMDiffAt⟩

/-- The smooth 1-form `ω = dg` on `exTorqDomain e₀ e₁`. -/
@[nolint defsWithUnderscore]
def exTorqForm (e₀ e₁ : E) : SmoothForm 𝓘(ℝ, E) (exTorqDomain e₀ e₁) ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (exTorqGFn e₀ e₁))

/-- The nonvanishing conformal factor `f = exp(g) * ⟪x, e₀⟫` on `exTorqDomain e₀ e₁`. -/
@[nolint defsWithUnderscore]
def exTorqScalar (e₀ e₁ : E) (p : exTorqDomain e₀ e₁) : ℝ :=
  Real.exp (exTorqG e₁ p.1) * inner ℝ (p.1 : ℝ × E).2 e₀

/-- The ambient vector field `exp(g) • hyperboloidProjectedField (0, e₀)` on
`TauCeti.hyperboloid E`. -/
@[nolint defsWithUnderscore]
def exTorqFieldAmbient (e₀ e₁ : E) (p : hyperboloid E) : TangentSpace 𝓘(ℝ, E) p :=
  Real.exp (exTorqG e₁ p) • hyperboloidProjectedField (0, e₀) p

/-- The proper torqued vector field `V = exp(g) * (e₀ + ⟪e₀, p.2⟫ p)` restricted to
`exTorqDomain e₀ e₁`. -/
@[nolint defsWithUnderscore]
def exTorqField (e₀ e₁ : E) : Π p : exTorqDomain e₀ e₁, TangentSpace 𝓘(ℝ, E) p :=
  restrictVectorField (exTorqDomain e₀ e₁) (exTorqFieldAmbient e₀ e₁)

private theorem mvfderiv_exTorqG {e₀ e₁ : E} {p : hyperboloid E} (hp : p ∈ exTorqDomain e₀ e₁)
    (w : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (exTorqG e₁) p w =
      ((hyperboloidAmbientTangent p w).1 * inner ℝ (p : ℝ × E).2 e₁ -
        (p : ℝ × E).1 * inner ℝ (hyperboloidAmbientTangent p w).2 e₁) /
        inner ℝ (p : ℝ × E).2 e₁ ^ 2 := by
  have hne : inner ℝ (p : ℝ × E).2 e₁ ≠ 0 := inner_e₁_ne_zero_of_mem_exTorqDomain hp
  have h1_cont : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun q : hyperboloid E ↦ (q : ℝ × E).1) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contMDiff.comp (contMDiff_hyperboloid_coe.of_le le_top)
  have h1_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun q : hyperboloid E ↦ (q : ℝ × E).1) p :=
    (h1_cont p).mdifferentiableAt (by simp)
  have h2_cont : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : hyperboloid E ↦ inner ℝ (q : ℝ × E).2 e₁) :=
    ((innerSL ℝ (E := E)).flip e₁).contMDiff.comp
      ((ContinuousLinearMap.snd ℝ ℝ E).contMDiff.comp (contMDiff_hyperboloid_coe.of_le le_top))
  have hinv_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
      (fun q : hyperboloid E ↦ (inner ℝ (q : ℝ × E).2 e₁)⁻¹) p :=
    (((h2_cont.contMDiffOn.inv₀ fun q hq ↦ inner_e₁_ne_zero_of_mem_exTorqDomain hq).contMDiffAt
      ((exTorqDomain e₀ e₁).isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  have hg_eq : exTorqG e₁ =
      (fun q : hyperboloid E ↦ (inner ℝ (q : ℝ × E).2 e₁)⁻¹) •
        (fun q : hyperboloid E ↦ (q : ℝ × E).1) := by
    funext q
    simp [exTorqG, div_eq_inv_mul]
  have hsmul :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ ↦ L w) (mvfderiv_smul hinv_md h1_md)
  rw [hg_eq, hsmul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [mvfderiv_hyperboloid_fst, mvfderiv_hyperboloid_inner_snd_inv hne]
  field_simp [hne]
  ring

/-- Explicit quotient-rule formula for the 1-form `exTorqForm e₀ e₁` evaluated on a tangent
vector `v`. -/
theorem exTorqForm_apply (e₀ e₁ : E) (p : exTorqDomain e₀ e₁) (v : TangentSpace 𝓘(ℝ, E) p) :
    (exTorqForm e₀ e₁).1 p ![v] =
      ((hyperboloidAmbientTangent p.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p v)).1 *
          inner ℝ (p.1 : ℝ × E).2 e₁ -
        (p.1 : ℝ × E).1 *
          inner ℝ (hyperboloidAmbientTangent p.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p v)).2 e₁) /
        inner ℝ (p.1 : ℝ × E).2 e₁ ^ 2 := by
  rw [exTorqForm, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (exTorqG e₁) p.1 :=
    ((contMDiffOn_exTorqG e₀ e₁).contMDiffAt
      ((exTorqDomain e₀ e₁).isOpen.mem_nhds p.2)).mdifferentiableAt (by simp)
  change mvfderiv 𝓘(ℝ, E) (exTorqG e₁ ∘ Subtype.val) p v = _
  rw [mvfderiv_comp p hmd ((contMDiff_subtype_val (n := (⊤ : ℕ∞))).contMDiffAt.mdifferentiableAt
    (by simp)),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  exact mvfderiv_exTorqG p.2 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p v)

/-- On `exTorqDomain e₀ e₁`, for orthonormal `e₀, e₁`, `exTorqField e₀ e₁` is a proper torqued
vector field with conformal scalar `exTorqScalar e₀ e₁` and 1-form `exTorqForm e₀ e₁`. -/
theorem isProperTorqued_exTorq [FiniteDimensional ℝ E] {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1)
    (he₁ : ‖e₁‖ = 1) (horth : inner ℝ e₀ e₁ = 0) :
    IsProperTorqued (exTorqField e₀ e₁) (exTorqScalar e₀ e₁) (exTorqForm e₀ e₁) := by
  have he₀_ne : e₀ ≠ 0 := by
    rintro rfl
    simp at he₀
  have hcont_g :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (exTorqG e₁)
        (exTorqDomain e₀ e₁ : Set (hyperboloid E)) :=
    contMDiffOn_exTorqG e₀ e₁
  have hcont_exp :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun p ↦ Real.exp (exTorqG e₁ p))
        (exTorqDomain e₀ e₁ : Set (hyperboloid E)) :=
    fun p hp ↦ (Real.contDiff_exp.contMDiff.contMDiffAt.comp p
      ((hcont_g p hp).contMDiffAt ((exTorqDomain e₀ e₁).isOpen.mem_nhds hp))).contMDiffWithinAt
  have hcont_amb :
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent (⊤ : ℕ∞)
        (fun p ↦ (exTorqFieldAmbient e₀ e₁ p : TangentBundle 𝓘(ℝ, E) (hyperboloid E)))
        (exTorqDomain e₀ e₁ : Set (hyperboloid E)) :=
    hcont_exp.smul_section (contMDiff_hyperboloidProjectedField (0, e₀)).contMDiffOn
  have hcont_V :
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent (⊤ : ℕ∞)
        (fun p ↦ (exTorqField e₀ e₁ p : TangentBundle 𝓘(ℝ, E) (exTorqDomain e₀ e₁))) :=
    contMDiff_restrictVectorField_of_contMDiffOn (exTorqDomain e₀ e₁) hcont_amb
  have hcont_f : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (exTorqScalar e₀ e₁) := by
    have hexp_fn :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun p : exTorqDomain e₀ e₁ ↦
          Real.exp (exTorqG e₁ p.1)) :=
      Real.contDiff_exp.contMDiff.comp (exTorqGFn e₀ e₁).contMDiff
    have hinner_fn :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun p : exTorqDomain e₀ e₁ ↦
          inner ℝ (p.1 : ℝ × E).2 e₀) :=
      ((innerSL ℝ (E := E)).flip e₀).contMDiff.comp
        ((ContinuousLinearMap.snd ℝ ℝ E).contMDiff.comp
          ((contMDiff_hyperboloid_coe.of_le le_top).comp contMDiff_subtype_val))
    exact hexp_fn.mul hinner_fn
  have hV_ne : ∀ p : exTorqDomain e₀ e₁, exTorqField e₀ e₁ p ≠ 0 := by
    intro p
    rw [exTorqField, restrictVectorField_apply]
    exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p).symm.map_ne_zero_iff.mpr
      (smul_ne_zero (Real.exp_pos _).ne' (hyperboloidProjectedField_ne_zero he₀_ne p.1))
  have hcov : ∀ (p : exTorqDomain e₀ e₁) (v : TangentSpace 𝓘(ℝ, E) p),
      leviCivitaConnection 𝓘(ℝ, E) (exTorqDomain e₀ e₁) (exTorqField e₀ e₁) p v =
        exTorqScalar e₀ e₁ p • v + (exTorqForm e₀ e₁).1 p ![v] • exTorqField e₀ e₁ p := by
    intro p v
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p).injective
    have hV_md :
        MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
          (fun q ↦ (exTorqFieldAmbient e₀ e₁ q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p.1 :=
      (hcont_amb.contMDiffAt ((exTorqDomain e₀ e₁).isOpen.mem_nhds p.2)).mdifferentiableAt
        (by simp)
    conv_lhs => rw [exTorqField]
    rw [leviCivitaConnection_restrictOpen (exTorqDomain e₀ e₁) hV_md v, map_add, map_smul,
      map_smul]
    let w := tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p v
    have hT_md :
        MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
          (fun q ↦ (hyperboloidProjectedField (0, e₀) q :
            TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p.1 :=
      ((contMDiff_hyperboloidProjectedField (0, e₀)).mdifferentiable (by simp)) p.1
    have hg_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (exTorqG e₁) p.1 :=
      ((hcont_g.contMDiffAt ((exTorqDomain e₀ e₁).isOpen.mem_nhds p.2))).mdifferentiableAt
        (by simp)
    have hexp_md :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun q : hyperboloid E ↦ Real.exp (exTorqG e₁ q)) p.1 :=
      (hcont_exp.contMDiffAt ((exTorqDomain e₀ e₁).isOpen.mem_nhds p.2)).mdifferentiableAt
        (by simp)
    have hleib :=
      (leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E)).isCovariantDerivativeOnUniv.leibniz
        hT_md hexp_md
    have hleib_w := congrArg (fun L : TangentSpace 𝓘(ℝ, E) p.1 →L[ℝ]
        TangentSpace 𝓘(ℝ, E) p.1 ↦ L w) hleib
    change leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) (exTorqFieldAmbient e₀ e₁) p.1 w =
        Real.exp (exTorqG e₁ p.1) •
          leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) (hyperboloidProjectedField (0, e₀)) p.1 w +
        mvfderiv 𝓘(ℝ, E) (fun q ↦ Real.exp (exTorqG e₁ q)) p.1 w •
          hyperboloidProjectedField (0, e₀) p.1 at hleib_w
    rw [leviCivitaConnection_hyperboloidProjectedField (0, e₀) p.1 w, smul_smul] at hleib_w
    have hL0 : Real.exp (exTorqG e₁ p.1) * lorentzForm (0, e₀) (p.1 : ℝ × E) =
        exTorqScalar e₀ e₁ p := by
      simp [exTorqScalar, lorentzForm_apply, real_inner_comm]
    have hdexp :
        mvfderiv 𝓘(ℝ, E) (fun q ↦ Real.exp (exTorqG e₁ q)) p.1 w =
          Real.exp (exTorqG e₁ p.1) * (exTorqForm e₀ e₁).1 p ![v] := by
      change mvfderiv 𝓘(ℝ, E) (Real.exp ∘ exTorqG e₁) p.1 w = _
      rw [TauCeti.mvfderiv_scalar_comp hg_md Real.differentiableAt_exp, Real.deriv_exp,
        smul_apply, smul_eq_mul, mvfderiv_exTorqG p.2 w, exTorqForm_apply]
    rw [hL0, hdexp, mul_comm (Real.exp _), mul_smul, ← exTorqFieldAmbient] at hleib_w
    have hrt : tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p (exTorqField e₀ e₁ p) =
        exTorqFieldAmbient e₀ e₁ p.1 :=
      tangentSpaceOpenEquiv_restrictVectorField (exTorqDomain e₀ e₁) (exTorqFieldAmbient e₀ e₁) p
    rw [hrt]
    exact hleib_w
  have hf_ne : ∀ p : exTorqDomain e₀ e₁, exTorqScalar e₀ e₁ p ≠ 0 := fun p ↦
    mul_ne_zero (Real.exp_pos _).ne' (inner_e₀_ne_zero_of_mem_exTorqDomain p.2)
  have hω_ne : ∀ p : exTorqDomain e₀ e₁, (exTorqForm e₀ e₁).1 p ≠ 0 := by
    intro p h0
    let u : TangentSpace 𝓘(ℝ, E) p :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p).symm (hyperboloidProjectedField (0, e₁) p.1)
    have heval : (exTorqForm e₀ e₁).1 p ![u] = 0 := by simp [h0]
    rw [exTorqForm_apply] at heval
    have hu_amb :
        hyperboloidAmbientTangent p.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p u) =
          (0, e₁) + inner ℝ e₁ (p.1 : ℝ × E).2 • (p.1 : ℝ × E) := by
      dsimp only [u]
      rw [ContinuousLinearEquiv.apply_symm_apply,
        hyperboloidAmbientTangent_hyperboloidProjectedField]
      simp [lorentzForm_apply]
    have he₁sq : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have hnum :
        (hyperboloidAmbientTangent p.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p u)).1 *
            inner ℝ (p.1 : ℝ × E).2 e₁ -
          (p.1 : ℝ × E).1 *
            inner ℝ (hyperboloidAmbientTangent p.1
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p u)).2 e₁ =
          -(p.1 : ℝ × E).1 := by
      rw [hu_amb]
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add,
        inner_add_left, real_inner_smul_left, he₁sq]
      rw [real_inner_comm e₁]
      ring
    rw [hnum, div_eq_zero_iff] at heval
    rcases heval with hneg | hden
    · exact (Hyperboloid.time_pos p.1).ne' (neg_eq_zero.mp hneg)
    · exact pow_ne_zero 2 (inner_e₁_ne_zero_of_mem_exTorqDomain p.2) hden
  have horth_V : ∀ p : exTorqDomain e₀ e₁, (exTorqForm e₀ e₁).1 p ![exTorqField e₀ e₁ p] = 0 := by
    intro p
    rw [exTorqForm_apply, exTorqField, tangentSpaceOpenEquiv_restrictVectorField]
    have hV_amb :
        hyperboloidAmbientTangent p.1 (exTorqFieldAmbient e₀ e₁ p.1) =
          Real.exp (exTorqG e₁ p.1) •
            ((0, e₀) + inner ℝ e₀ (p.1 : ℝ × E).2 • (p.1 : ℝ × E)) := by
      simp [exTorqFieldAmbient, hyperboloidAmbientTangent_hyperboloidProjectedField,
        lorentzForm_apply]
    rw [hV_amb]
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul, zero_add,
      inner_smul_left, inner_add_left, horth, starRingEnd_apply, star_trivial]
    ring
  exact ⟨⟨⟨hcont_V, hcont_f, hV_ne, hcov⟩, hf_ne, hω_ne⟩, horth_V⟩

/-- First standard unit vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def exTorqE0Fin2 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ 0

/-- Second standard unit vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def exTorqE1Fin2 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ 1

private theorem norm_exTorqE0Fin2 : ‖exTorqE0Fin2‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0

private theorem norm_exTorqE1Fin2 : ‖exTorqE1Fin2‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1

private theorem inner_exTorqE0Fin2_exTorqE1Fin2 : inner ℝ exTorqE0Fin2 exTorqE1Fin2 = 0 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)

/-- Concrete non-vacuity of `exTorqDomain` in `ℍ²`
(`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`). -/
theorem nonempty_exTorqDomain_fin2 : Nonempty (exTorqDomain exTorqE0Fin2 exTorqE1Fin2) :=
  nonempty_exTorqDomain norm_exTorqE0Fin2 norm_exTorqE1Fin2 inner_exTorqE0Fin2_exTorqE1Fin2

/-- Concrete proper torqued vector field on the open subset
`exTorqDomain exTorqE0Fin2 exTorqE1Fin2` of `ℍ²`. -/
theorem isProperTorqued_exTorq_fin2 :
    IsProperTorqued (exTorqField exTorqE0Fin2 exTorqE1Fin2)
      (exTorqScalar exTorqE0Fin2 exTorqE1Fin2) (exTorqForm exTorqE0Fin2 exTorqE1Fin2) :=
  isProperTorqued_exTorq norm_exTorqE0Fin2 norm_exTorqE1Fin2 inner_exTorqE0Fin2_exTorqE1Fin2

private theorem real_inner_one_right (x : ℝ) : inner ℝ x (1 : ℝ) = x := by
  calc
    inner ℝ x (1 : ℝ) = inner ℝ (x • (1 : ℝ)) (1 : ℝ) := by rw [smul_eq_mul, mul_one]
    _ = x * inner ℝ (1 : ℝ) (1 : ℝ) := real_inner_smul_left _ _ _
    _ = x := by rw [real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]

/-- When `E = ℝ` and `e₀ = e₁ = 1`, `exTorqDomain 1 1` is nonempty, witnessed by
`Hyperboloid.parametrization 1`. -/
theorem nonempty_exTorqDomain_real_one : Nonempty (exTorqDomain (1 : ℝ) (1 : ℝ)) := by
  let p : hyperboloid ℝ := Hyperboloid.parametrization (1 : ℝ)
  have hp1 : (p : ℝ × ℝ).1 = √2 := by
    simp only [p, Hyperboloid.coe_parametrization]
    norm_num
  have hp2 : (p : ℝ × ℝ).2 = 1 := by simp [p, Hyperboloid.coe_parametrization]
  refine ⟨⟨p, ?_⟩⟩
  rw [mem_exTorqDomain, hp1, hp2, real_inner_one_right]
  refine ⟨by positivity, ?_⟩
  intro hsqrt
  have hsq := congrArg (· ^ 2) hsqrt
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

/-- Sanity check (`E = ℝ`, `e₀ = e₁ = 1`): `ω(V)` does not vanish when `e₀ = e₁`, showing why
distinct orthogonal unit vectors (`dim ≥ 2`) are required for `isProperTorqued_exTorq`. -/
theorem exTorqForm_apply_exTorqField_real_one (p : exTorqDomain (1 : ℝ) (1 : ℝ)) :
    (exTorqForm (1 : ℝ) (1 : ℝ)).1 p ![exTorqField (1 : ℝ) (1 : ℝ) p] =
      -Real.exp (exTorqG (1 : ℝ) p.1) * (p.1 : ℝ × ℝ).1 / (p.1 : ℝ × ℝ).2 ^ 2 := by
  rw [exTorqForm_apply, exTorqField, tangentSpaceOpenEquiv_restrictVectorField]
  have hV_amb :
      hyperboloidAmbientTangent p.1 (exTorqFieldAmbient (1 : ℝ) (1 : ℝ) p.1) =
        Real.exp (exTorqG (1 : ℝ) p.1) •
          ((0, (1 : ℝ)) + (p.1 : ℝ × ℝ).2 • (p.1 : ℝ × ℝ)) := by
    simp [exTorqFieldAmbient, hyperboloidAmbientTangent_hyperboloidProjectedField,
      lorentzForm_apply]
  rw [hV_amb]
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul, zero_add,
    real_inner_one_right]
  ring

/-- For `E = ℝ` and `e₀ = e₁ = 1`, `exTorqField 1 1` is not torqued with respect to
`exTorqForm 1 1`. -/
theorem not_isTorqued_exTorq_real_one :
    ¬ IsTorqued (exTorqField (1 : ℝ) (1 : ℝ)) (exTorqScalar (1 : ℝ) (1 : ℝ))
      (exTorqForm (1 : ℝ) (1 : ℝ)) := by
  intro h
  obtain ⟨p⟩ := nonempty_exTorqDomain_real_one
  have horth := h.orth p
  rw [exTorqForm_apply_exTorqField_real_one p, div_eq_zero_iff] at horth
  rcases horth with hnum | hden
  · have hpos : 0 < Real.exp (exTorqG (1 : ℝ) p.1) * (p.1 : ℝ × ℝ).1 :=
      mul_pos (Real.exp_pos _) (Hyperboloid.time_pos p.1)
    linarith
  · have hp2 : (p.1 : ℝ × ℝ).2 ≠ 0 := by
      simpa [real_inner_one_right] using inner_e₁_ne_zero_of_mem_exTorqDomain p.2
    exact pow_ne_zero 2 hp2 hden

end ExampleTorqued

/-! ### Anti-torqued vector field on an open subset of `ℍⁿ` -/

section ExampleAntiTorqued

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open TauCeti.Manifold
open scoped Papers.arxiv_2504_13514

/-- The open domain `{(t, x) ∈ ℍⁿ : ⟪x, e₁⟫ ≠ 0}` on which the anti-torqued example
`exAntitorqField e₁` is defined. -/
@[nolint defsWithUnderscore]
def exAntitorqDomain (e₁ : E) : Opens (hyperboloid E) where
  carrier := {p : hyperboloid E | inner ℝ (p : ℝ × E).2 e₁ ≠ 0}
  is_open' := by
    have hc : Continuous fun p : hyperboloid E ↦ inner ℝ (p : ℝ × E).2 e₁ :=
      ((innerSL ℝ (E := E)).flip e₁).continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact isOpen_ne.preimage hc

@[simp]
theorem mem_exAntitorqDomain {e₁ : E} {p : hyperboloid E} :
    p ∈ exAntitorqDomain e₁ ↔ inner ℝ (p : ℝ × E).2 e₁ ≠ 0 :=
  Iff.rfl

/-- For any unit vector `e₁`, `exAntitorqDomain e₁` is nonempty, witnessed by
`Hyperboloid.parametrization e₁`. -/
theorem nonempty_exAntitorqDomain {e₁ : E} (he₁ : ‖e₁‖ = 1) :
    Nonempty (exAntitorqDomain e₁) := by
  refine ⟨⟨Hyperboloid.parametrization e₁, ?_⟩⟩
  rw [mem_exAntitorqDomain, Hyperboloid.coe_parametrization, real_inner_self_eq_norm_sq, he₁,
    one_pow]
  exact one_ne_zero

/-- The ambient vector field `⟪p.2, e₁⟫⁻¹ • hyperboloidProjectedField (0, e₁)` on
`TauCeti.hyperboloid E`. -/
@[nolint defsWithUnderscore]
def exAntitorqFieldAmbient (e₁ : E) (p : hyperboloid E) : TangentSpace 𝓘(ℝ, E) p :=
  (inner ℝ (p : ℝ × E).2 e₁)⁻¹ • hyperboloidProjectedField (0, e₁) p

/-- The anti-torqued vector field `V = ⟪x, e₁⟫⁻¹ (e₁ + ⟪e₁, x⟫ p)` on `exAntitorqDomain e₁`. -/
@[nolint defsWithUnderscore]
def exAntitorqField (e₁ : E) : Π p : exAntitorqDomain e₁, TangentSpace 𝓘(ℝ, E) p :=
  restrictVectorField (exAntitorqDomain e₁) (exAntitorqFieldAmbient e₁)

/-- On `exAntitorqDomain e₁`, for any unit vector `e₁`, `exAntitorqField e₁` is an anti-torqued
vector field with constant conformal scalar `1`. -/
theorem isAntiTorqued_exAntitorq [FiniteDimensional ℝ E] {e₁ : E} (he₁ : ‖e₁‖ = 1) :
    IsAntiTorqued (exAntitorqField e₁) (fun _ : exAntitorqDomain e₁ ↦ (1 : ℝ)) := by
  have he₁_ne : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have hinner_cont :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun p : hyperboloid E ↦ inner ℝ (p : ℝ × E).2 e₁) :=
    ((innerSL ℝ (E := E)).flip e₁).contMDiff.comp
      ((ContinuousLinearMap.snd ℝ ℝ E).contMDiff.comp (contMDiff_hyperboloid_coe.of_le le_top))
  have hinv_cont :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun p : hyperboloid E ↦ (inner ℝ (p : ℝ × E).2 e₁)⁻¹)
        (exAntitorqDomain e₁ : Set (hyperboloid E)) :=
    hinner_cont.contMDiffOn.inv₀ fun p hp ↦ mem_exAntitorqDomain.mp hp
  have hamb_cont :
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent (⊤ : ℕ∞)
        (fun p ↦ (exAntitorqFieldAmbient e₁ p : TangentBundle 𝓘(ℝ, E) (hyperboloid E)))
        (exAntitorqDomain e₁ : Set (hyperboloid E)) :=
    hinv_cont.smul_section (contMDiff_hyperboloidProjectedField (0, e₁)).contMDiffOn
  have hV_cont :
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent (⊤ : ℕ∞)
        (fun p ↦ (exAntitorqField e₁ p : TangentBundle 𝓘(ℝ, E) (exAntitorqDomain e₁))) :=
    contMDiff_restrictVectorField_of_contMDiffOn (exAntitorqDomain e₁) hamb_cont
  have hV_ne : ∀ p : exAntitorqDomain e₁, exAntitorqField e₁ p ≠ 0 := by
    intro p
    rw [exAntitorqField, restrictVectorField_apply]
    exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p).symm.map_ne_zero_iff.mpr
      (smul_ne_zero (inv_ne_zero (mem_exAntitorqDomain.mp p.2))
        (hyperboloidProjectedField_ne_zero he₁_ne p.1))
  refine ⟨hV_cont, contMDiff_const, hV_ne, fun _ ↦ one_ne_zero, fun p v ↦ ?_⟩
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p).injective
  have hV_md :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (exAntitorqFieldAmbient e₁ q : TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p.1 :=
    (hamb_cont.contMDiffAt ((exAntitorqDomain e₁).isOpen.mem_nhds p.2)).mdifferentiableAt
      (by simp)
  rw [exAntitorqField, leviCivitaConnection_restrictOpen (exAntitorqDomain e₁) hV_md v, map_smul,
    map_sub, map_smul, one_smul, inner_tangentSpace_open,
    tangentSpaceOpenEquiv_restrictVectorField]
  let w := tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p v
  have hT_md :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
        (fun q ↦ (hyperboloidProjectedField (0, e₁) q :
          TangentBundle 𝓘(ℝ, E) (hyperboloid E))) p.1 :=
    ((contMDiff_hyperboloidProjectedField (0, e₁)).mdifferentiable (by simp)) p.1
  have hinv_md :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (fun q : hyperboloid E ↦ (inner ℝ (q : ℝ × E).2 e₁)⁻¹) p.1 :=
    (hinv_cont.contMDiffAt ((exAntitorqDomain e₁).isOpen.mem_nhds p.2)).mdifferentiableAt
      (by simp)
  have hleib :=
    (leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E)).isCovariantDerivativeOnUniv.leibniz
      hT_md hinv_md
  have hleib_w := congrArg (fun L : TangentSpace 𝓘(ℝ, E) p.1 →L[ℝ]
      TangentSpace 𝓘(ℝ, E) p.1 ↦ L w) hleib
  change leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) (exAntitorqFieldAmbient e₁) p.1 w =
      (inner ℝ (p.1 : ℝ × E).2 e₁)⁻¹ •
        leviCivitaConnection 𝓘(ℝ, E) (hyperboloid E) (hyperboloidProjectedField (0, e₁)) p.1 w +
      mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ (inner ℝ (q : ℝ × E).2 e₁)⁻¹) p.1 w •
        hyperboloidProjectedField (0, e₁) p.1 at hleib_w
  rw [leviCivitaConnection_hyperboloidProjectedField (0, e₁) p.1 w, smul_smul] at hleib_w
  have hinv_cancel : (inner ℝ (p.1 : ℝ × E).2 e₁)⁻¹ * lorentzForm (0, e₁) (p.1 : ℝ × E) = 1 := by
    rw [lorentzForm_apply, zero_mul, sub_zero, real_inner_comm _ e₁]
    exact inv_mul_cancel₀ (mem_exAntitorqDomain.mp p.2)
  have hinv_deriv :
      mvfderiv 𝓘(ℝ, E) (fun q : hyperboloid E ↦ (inner ℝ (q : ℝ × E).2 e₁)⁻¹) p.1 w =
        -(inner ℝ (p.1 : ℝ × E).2 e₁ ^ 2)⁻¹ *
          inner ℝ (hyperboloidAmbientTangent p.1 w).2 e₁ :=
    mvfderiv_hyperboloid_inner_snd_inv (mem_exAntitorqDomain.mp p.2) w
  have hinner_Tw :
      inner ℝ (hyperboloidProjectedField (0, e₁) p.1) w =
        inner ℝ (hyperboloidAmbientTangent p.1 w).2 e₁ := by
    rw [hyperboloid_inner_eq_lorentzForm_ambientTangent,
      hyperboloidAmbientTangent_hyperboloidProjectedField, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, lorentzForm_self_hyperboloidAmbientTangent, mul_zero, add_zero,
      lorentzForm_apply, zero_mul, sub_zero, real_inner_comm _ e₁]
  rw [hinv_cancel, one_smul, hinv_deriv, ← hinner_Tw] at hleib_w
  have hsecond :
      (-(inner ℝ (p.1 : ℝ × E).2 e₁ ^ 2)⁻¹ * inner ℝ (hyperboloidProjectedField (0, e₁) p.1) w) •
          hyperboloidProjectedField (0, e₁) p.1 =
        -(inner ℝ (exAntitorqFieldAmbient e₁ p.1) w • exAntitorqFieldAmbient e₁ p.1) := by
    rw [neg_mul, neg_smul, ← inv_pow]
    simp only [exAntitorqFieldAmbient, real_inner_smul_left, smul_smul]
    congr 2
    ring
  rw [hsecond, ← sub_eq_add_neg] at hleib_w
  exact hleib_w

/-- Concrete non-vacuity of `exAntitorqDomain` in `ℍ²`. -/
theorem nonempty_exAntitorqDomain_fin2 : Nonempty (exAntitorqDomain exTorqE1Fin2) :=
  nonempty_exAntitorqDomain norm_exTorqE1Fin2

/-- Concrete anti-torqued vector field with unit conformal scalar on
`exAntitorqDomain exTorqE1Fin2` in `ℍ²`. -/
theorem isAntiTorqued_exAntitorq_fin2 :
    IsAntiTorqued (exAntitorqField exTorqE1Fin2)
      (fun _ : exAntitorqDomain exTorqE1Fin2 ↦ (1 : ℝ)) :=
  isAntiTorqued_exAntitorq norm_exTorqE1Fin2

end ExampleAntiTorqued

end Papers.arxiv_2504_13514
