module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni da Silva Nunes, Jaime Ripoll, "A
   lower bound of the energy functional of a class of vector fields and a characterization of
   the sphere", arXiv:2504.18975 (v1), https://arxiv.org/abs/2504.18975. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.VectorFieldEnergy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Symmetric Criticality for the Vector-Field Dirichlet Energy Functional

Formalization of Palais's principle of symmetric criticality for the vector-field Dirichlet
energy functional $F(X) := \int_M \|\nabla X\|_{\mathrm{HS}}^2 \, dV_g / \int_M \|X\|^2 \, dV_g$
under compact isometric group actions (Theorem `\ref{inv}` of `arXiv:2504.18975v1`), together
with the strong-form rough-Laplacian Euler–Lagrange equation $\nabla^* \nabla X = F(X) X$:

1. **Haar measure & averaging** (`compactHaarMeasure`, `haarAverageVectorField`,
   `isInvariantVectorField_haarAverage`, `contMDiff_haarAverageVectorField`,
   `leviCivitaConnection_haarAverage_apply`, `vectorFieldDirichletInner_haarAverage`,
   `vectorFieldL2Inner_haarAverage`).
2. **Symmetric criticality** (`isVectorFieldEnergyCritical_of_isInvariant_compact`,
   `isVectorFieldEnergyCritical_of_isInvariant_finite`).
3. **Rough-Laplacian Euler–Lagrange**
   (`vectorFieldL2Inner_roughLaplacian_eq_vectorFieldDirichletInner`,
   `roughLaplacian_eq_vectorFieldEnergy_smul_of_isVectorFieldEnergyCritical`).

Source: `main.tex` (`arXiv:2504.18975v1`), Sections 1–3,
Theorem `\ref{inv}`.
-/

noncomputable section
open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold MeasureTheory Metric Module
  Riemannian Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology
namespace Papers.arxiv_2504_18975

/-! ### 1. Normalized Haar measure on a compact topological group -/

section HaarMeasure
variable (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
/-- The normalized Haar probability measure on a compact Hausdorff topological group `G`. -/
@[expose] public def compactHaarMeasure : Measure G :=
  MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
omit [T2Space G] in
/-- Definitional unfolding of `compactHaarMeasure`. -/
public theorem compactHaarMeasure_def :
    compactHaarMeasure G =
      MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G) := rfl
/-- `compactHaarMeasure G` is a probability measure. -/
public instance instIsProbabilityMeasureCompactHaarMeasure :
    IsProbabilityMeasure (compactHaarMeasure G) where
  measure_univ := by
    rw [compactHaarMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top,
      Measure.haarMeasure_self]

/-- Every compact Hausdorff topological group is unimodular, so `compactHaarMeasure G` is
right-invariant. -/
public instance instIsMulRightInvariantCompactHaarMeasure :
    (compactHaarMeasure G).IsMulRightInvariant where
  map_mul_right_eq_self h := by
    let μ := compactHaarMeasure G
    have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
    have hReg : μ.Regular := Measure.regular_haarMeasure
    let e : G ≃ₜ G := Homeomorph.mulRight h
    have hleft : (Measure.map e μ).IsMulLeftInvariant := by
      rw [← forall_measure_preimage_mul_iff]; intro g s hs
      rw [Measure.map_apply e.continuous.measurable hs,
        Measure.map_apply e.continuous.measurable (measurable_const_mul g hs)]
      have hpre : e ⁻¹' ((g * ·) ⁻¹' s) = (g * ·) ⁻¹' (e ⁻¹' s) := by ext x; simp [e, mul_assoc]
      rw [hpre, measure_preimage_mul]
    have : (Measure.map e μ).Regular := hReg.map e
    have hsmul := Measure.isMulLeftInvariant_eq_smul_of_regular (Measure.map e μ) μ
    have huniv : (Measure.map e μ) Set.univ = 1 := by
      rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have h1 : (1 : ℝ≥0∞) = (Measure.haarScalarFactor (Measure.map e μ) μ : ℝ≥0∞) * 1 := by
      calc (1 : ℝ≥0∞) = (Measure.map e μ) Set.univ := huniv.symm
        _ = Measure.haarScalarFactor (Measure.map e μ) μ • μ Set.univ :=
            congrFun (congrArg DFunLike.coe hsmul) Set.univ
        _ = (Measure.haarScalarFactor (Measure.map e μ) μ : ℝ≥0∞) * 1 := by
            rw [ENNReal.smul_def, measure_univ, smul_eq_mul]
    rw [mul_one, eq_comm, ENNReal.coe_eq_one] at h1; rw [h1, one_smul] at hsmul; exact hsmul
end HaarMeasure

/-! ### 2. Haar-averaged vector fields, invariance, and parametric smoothness -/

section PullbackLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
/-- Pulling back a vector field along `φ g` and then `φ h` equals pulling back along `φ (g * h)`. -/
public theorem mpullback_φ_mul {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    (Y : Π x : M, TangentSpace I x) (g h : G) (x : M) :
    mpullback I I (φ h) (mpullback I I (φ g) Y) x = mpullback I I (φ (g * h)) Y x := by
  apply (φ (g * h)).isLocalRiemannianIsometry.mfderiv_injective x
  rw [(φ (g * h)).isLocalRiemannianIsometry.mfderiv_apply_mpullback Y x, map_mul,
    RiemannianIsometry.coe_mul]
  have hcomp := mfderiv_comp_apply x
    ((φ g).isLocalRiemannianIsometry.mdifferentiableAt (φ h x))
    ((φ h).isLocalRiemannianIsometry.mdifferentiableAt x)
    (mpullback I I (φ h) (mpullback I I (φ g) Y) x)
  rw [hcomp, (φ h).isLocalRiemannianIsometry.mfderiv_apply_mpullback (mpullback I I (φ g) Y) x,
    (φ g).isLocalRiemannianIsometry.mfderiv_apply_mpullback Y (φ h x)]; rfl

omit [FiniteDimensional ℝ E] in
/-- The pullback of a vector field `Y` along `φ g` expressed via the differential of `φ g⁻¹`. -/
public theorem mpullback_φ_eq_mfderiv_inv {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    (Y : Π x : M, TangentSpace I x) (g : G) (x : M) :
    mpullback I I (φ g) Y x = mfderiv I I (φ g⁻¹) (φ g x) (Y (φ g x)) := by
  have hpt : φ g⁻¹ (φ g x) = x := by
    rw [← RiemannianIsometry.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      RiemannianIsometry.one_apply]
  apply (φ g).isLocalRiemannianIsometry.mfderiv_injective x
  rw [(φ g).isLocalRiemannianIsometry.mfderiv_apply_mpullback]
  have hcomp := mfderiv_comp_apply (φ g x)
    ((φ g).isLocalRiemannianIsometry.mdifferentiableAt (φ g⁻¹ (φ g x)))
    ((φ g⁻¹).isLocalRiemannianIsometry.mdifferentiableAt (φ g x)) (Y (φ g x))
  have hid : (⇑(φ g) ∘ ⇑(φ g⁻¹) : M → M) = id := by
    ext y; simp only [Function.comp_apply, id_eq]
    rw [← RiemannianIsometry.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      RiemannianIsometry.one_apply]
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at hcomp
  rw [← congrArg (fun y : M ↦ mfderiv I I (φ g) y (mfderiv I I (φ g⁻¹) (φ g x) (Y (φ g x)))) hpt,
    ← hcomp]

omit [FiniteDimensional ℝ E] in
/-- For a smooth action `φ : G →* TauCeti.Isom I M` of a Lie group `G` on `M` and a smooth
vector field `Y`, the pulled-back family `(g, x) ↦ (φ g)^* Y (x)` is smooth on `G × M`. -/
public theorem contMDiff_mpullback_family
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [LieGroup IG ∞ G] [IsManifold I ∞ M]
    (φ : G →* TauCeti.Isom I M) (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff (IG.prod I) I.tangent ∞
      (fun p : G × M ↦ TotalSpace.mk' E p.2 (mpullback I I (φ p.1) Y p.2)) := by
  let act : G × M → M := fun p ↦ φ p.1 p.2
  have hact_tm : ContMDiff (IG.prod I).tangent I.tangent ∞ (tangentMap (IG.prod I) I act) :=
    hφ.contMDiff_tangentMap le_rfl
  let lift : G × TangentBundle I M → TangentBundle (IG.prod I) (G × M) :=
    fun q ↦ (equivTangentBundleProd IG G I M).symm (zeroSection EG (TangentSpace IG) q.1, q.2)
  have hzero_cd : ContMDiff IG IG.tangent ∞
      (zeroSection EG (TangentSpace IG) : G → TangentBundle IG G) :=
    contMDiff_zeroSection (𝕜 := ℝ) (IB := IG) (n := ∞) (E := TangentSpace IG)
  have hlift : ContMDiff (IG.prod I.tangent) (IG.prod I).tangent ∞ lift :=
    (contMDiff_equivTangentBundleProd_symm (I := IG) (M := G) (I' := I) (M' := M)).comp
      (hzero_cd.prodMap contMDiff_id)
  let emb : G × M → G × TangentBundle I M := fun p ↦ (p.1⁻¹, TotalSpace.mk' E (act p) (Y (act p)))
  have hemb : ContMDiff (IG.prod I) (IG.prod I.tangent) ∞ emb :=
    ((contMDiff_inv IG ∞).comp contMDiff_fst).prodMk (hY.comp hφ)
  have hcomp : ContMDiff (IG.prod I) I.tangent ∞ (tangentMap (IG.prod I) I act ∘ lift ∘ emb) :=
    hact_tm.comp (hlift.comp hemb)
  refine hcomp.congr fun p ↦ ?_
  rcases p with ⟨g, x⟩
  have hact_md : MDiffAt act (g⁻¹, φ g x) := hφ.mdifferentiableAt (by simp)
  have hpt : act (g⁻¹, φ g x) = x := by
    dsimp only [act]
    rw [← RiemannianIsometry.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      RiemannianIsometry.one_apply]
  have hfib : mfderiv (IG.prod I) I act (g⁻¹, φ g x) (0, Y (φ g x)) = mpullback I I (φ g) Y x := by
    have hprod := mfderiv_prod_eq_add_comp (I := IG) (I' := I) (I'' := I) hact_md
    have happ := DFunLike.congr_fun hprod ((0 : TangentSpace IG g⁻¹), Y (φ g x))
    refine happ.trans ?_
    change (mfderiv IG I (fun z ↦ act (z, φ g x)) g⁻¹) (0 : TangentSpace IG g⁻¹) +
        (mfderiv I I (fun z ↦ act (g⁻¹, z)) (φ g x)) (Y (φ g x)) =
      mpullback I I (φ g) Y x
    rw [map_zero, zero_add]
    exact (mpullback_φ_eq_mfderiv_inv I φ Y g x).symm
  simp only [Function.comp_apply, emb, lift, equivTangentBundleProd, Equiv.coe_fn_symm_mk,
    zeroSection, tangentMap, act]
  exact TotalSpace.ext hpt.symm (heq_of_eq hfib.symm)

end PullbackLemmas

private lemma continuousOn_norm_isMaxOn_univ_closedBall
    {α β F : Type*} [TopologicalSpace α] [CompactSpace α]
    [PseudoMetricSpace β] [ProperSpace β] [NormedAddCommGroup F]
    {f : α × β → F} {z₀ : β} {r : ℝ} (hr_pos : 0 < r) (a₀ : α)
    (hf : ContinuousOn f (Set.univ ×ˢ Metric.closedBall z₀ r)) :
    ∃ C : ℝ, ∀ a : α, ∀ z ∈ Metric.closedBall z₀ r, ‖f (a, z)‖ ≤ C := by
  obtain ⟨pmax, _, hpmax⟩ :=
    (isCompact_univ.prod (isCompact_closedBall z₀ r)).exists_isMaxOn
      ⟨(a₀, z₀), True.intro, Metric.mem_closedBall_self hr_pos.le⟩ hf.norm
  exact ⟨‖f pmax‖, fun a z hz ↦ hpmax ⟨True.intro, hz⟩⟩

private lemma continuous_sum_smul_add_smul {α V : Type*} [TopologicalSpace α]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {m : ℕ} (a b : Fin m → α → ℝ) (ha : ∀ k, Continuous (a k)) (hb : ∀ k, Continuous (b k))
    (w₁ w₂ : Fin m → V) :
    Continuous (fun g : α ↦ ∑ k, (a k g • w₁ k + b k g • w₂ k)) := by
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (((ha k).smul continuous_const).add ((hb k).smul continuous_const)).add ih

section HaarAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- The Haar-averaged vector field $Y_{\mathrm{avg}}(x) := \int_G (\varphi_g^* Y)(x)\, d\mu_G(g)$
obtained by averaging the pullbacks of `Y` over a compact Hausdorff topological group `G`
acting by smooth Riemannian isometries `φ : G →* TauCeti.Isom I M`. -/
@[expose] public def haarAverageVectorField (φ : G →* TauCeti.Isom I M)
    (Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  ∫ g : G, mpullback I I (φ g) Y x ∂compactHaarMeasure G

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- Definitional unfolding of `haarAverageVectorField`. -/
public theorem haarAverageVectorField_def (φ : G →* TauCeti.Isom I M)
    (Y : Π x : M, TangentSpace I x) (x : M) :
    haarAverageVectorField I φ Y x = ∫ g : G, mpullback I I (φ g) Y x ∂compactHaarMeasure G :=
  rfl

omit [T2Space G] in
private lemma isInvariantVectorField_haarAverage_of_integrable [IsManifold I 1 M]
    (φ : G →* TauCeti.Isom I M) {Y : Π x : M, TangentSpace I x}
    (hint : ∀ x : M, Integrable (fun g : G ↦ mpullback I I (φ g) Y x) (compactHaarMeasure G)) :
    IsInvariantVectorField I φ (haarAverageVectorField I φ Y) := by
  rw [isInvariantVectorField_iff_mpullback]; intro h; ext x
  apply (φ h).isLocalRiemannianIsometry.mfderiv_injective x
  rw [(φ h).isLocalRiemannianIsometry.mfderiv_apply_mpullback]
  dsimp only [haarAverageVectorField]
  rw [← (mfderiv I I (φ h) x).integral_comp_comm (hint x),
    ← integral_mul_right_eq_self (μ := compactHaarMeasure G)
      (fun g : G ↦ mfderiv I I (φ h) x (mpullback I I (φ g) Y x)) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [← mpullback_φ_mul I φ Y g h x,
    (φ h).isLocalRiemannianIsometry.mfderiv_apply_mpullback (mpullback I I (φ g) Y) x]

section LieSmooth

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG G] [LieGroup IG ∞ G] [SecondCountableTopology G]
  [IG.Boundaryless] [I.Boundaryless] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [IG.Boundaryless]
  [I.Boundaryless] in
private lemma continuous_mpullback_apply (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    Continuous (fun g : G ↦ mpullback I I (φ g) Y x) := by
  have hfam := (contMDiff_mpullback_family I IG φ hφ hY).continuous
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsec : Continuous (fun g : G ↦ (⟨x, mpullback I I (φ g) Y x⟩ : TangentBundle I M)) :=
    hfam.comp (continuous_id.prodMk continuous_const)
  have htriv : Continuous (fun g : G ↦ (e ⟨x, mpullback I I (φ g) Y x⟩).2) := by
    rw [continuous_iff_continuousAt]; intro g
    have hec : ContinuousAt (fun p : TangentBundle I M ↦ (e p).2) ⟨x, mpullback I I (φ g) Y x⟩ :=
      continuousAt_snd.comp
        (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hx)))
    exact ContinuousAt.comp (g := fun p : TangentBundle I M ↦ (e p).2)
      (f := fun g : G ↦ (⟨x, mpullback I I (φ g) Y x⟩ : TangentBundle I M)) hec hsec.continuousAt
  have heq : (fun g : G ↦ mpullback I I (φ g) Y x) =
      fun g : G ↦ e.symmL ℝ x (e ⟨x, mpullback I I (φ g) Y x⟩).2 := by
    ext g; rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]
  rw [heq]; exact (e.symmL ℝ x).continuous.comp htriv

omit [FiniteDimensional ℝ E] [IG.Boundaryless] [I.Boundaryless] in
private lemma integrable_mpullback_apply (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    Integrable (fun g : G ↦ mpullback I I (φ g) Y x) (compactHaarMeasure G) :=
  (continuous_mpullback_apply I IG φ hφ hY x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IG.Boundaryless] [I.Boundaryless] in
/-- For a smooth action of a compact Lie group `G` on `M` by Riemannian isometries and a smooth
vector field `Y`, the Haar-averaged vector field `haarAverageVectorField I φ Y` is `G`-invariant. -/
public theorem isInvariantVectorField_haarAverage (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    IsInvariantVectorField I φ (haarAverageVectorField I φ Y) :=
  isInvariantVectorField_haarAverage_of_integrable I φ (integrable_mpullback_apply I IG φ hφ hY)

private def trivPullback (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    (ψ : PartialEquiv M E) (φ : G →* TauCeti.Isom I M)
    (Y : Π x : M, TangentSpace I x) (g : G) (z : E) : E :=
  (e ⟨ψ.symm z, mpullback I I (φ g) Y (ψ.symm z)⟩).2

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private lemma continuousOn_iteratedFDeriv_trivPullback (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ : M) (k : ℕ) :
    ContinuousOn
      (fun p : G × E ↦ iteratedFDeriv ℝ k
        (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y p.1) p.2)
      (Set.univ ×ˢ (extChartAt I x₀).target) := by
  obtain ⟨e, he_eq⟩ : ∃ e, e = trivializationAt E (TangentSpace I) x₀ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ_eq⟩ : ∃ ψ, ψ = extChartAt I x₀ := ⟨_, rfl⟩
  have : MemTrivializationAtlas e := he_eq ▸ inferInstance
  have : e.IsLinear ℝ := he_eq ▸ inferInstance
  rw [← he_eq, ← hψ_eq]
  let U := ψ.target
  have hU_open : IsOpen U := by dsimp only [U]; rw [hψ_eq]; exact isOpen_extChartAt_target x₀
  have hfam := contMDiff_mpullback_family I IG φ hφ hY
  rintro ⟨g₀, z₀⟩ ⟨_, hz₀⟩
  let ψG := extChartAt IG g₀
  let WG := ψG.target
  have hWGU_open : IsOpen (WG ×ˢ U) := (isOpen_extChartAt_target g₀).prod hU_open
  have hchart_cd : ContDiffOn ℝ ∞
      (fun q : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q.1) q.2) (WG ×ˢ U) := by
    have h1 : ContMDiffOn (IG.prod I) 𝓘(ℝ, E) ∞
        (fun p : G × M ↦ (e ⟨p.2, mpullback I I (φ p.1) Y p.2⟩).2)
        (Set.univ ×ˢ e.baseSet) :=
      ((contMDiff_snd (E := E) (F := E) (n := ∞)).contMDiffOn (s := Set.univ)).comp
        ((e.contMDiffOn (n := ∞)).comp hfam.contMDiffOn fun p hp ↦ e.mem_source.mpr hp.2)
        (fun _ _ ↦ True.intro)
    have hψ_symm_cd : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ.symm U := by
      dsimp only [U]; rw [hψ_eq]; exact contMDiffOn_extChartAt_symm (n := ∞) x₀
    have h2 : ContMDiffOn 𝓘(ℝ, EG × E) (IG.prod I) ∞
        (fun q : EG × E ↦ (ψG.symm q.1, ψ.symm q.2)) (WG ×ˢ U) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) g₀).comp
          ((ContinuousLinearMap.fst ℝ EG E).contMDiff.contMDiffOn (s := WG ×ˢ U))
          (fun (_ : EG × E) hq ↦ hq.1)).prodMk
        (hψ_symm_cd.comp
          ((ContinuousLinearMap.snd ℝ EG E).contMDiff.contMDiffOn (s := WG ×ˢ U))
          (fun (_ : EG × E) hq ↦ hq.2))
    have hmaps : MapsTo (fun q : EG × E ↦ (ψG.symm q.1, ψ.symm q.2))
        (WG ×ˢ U) (Set.univ ×ˢ e.baseSet) := by
      rintro ⟨w, z⟩ ⟨_, hz⟩
      refine ⟨True.intro, ?_⟩
      dsimp only [U] at hz; rw [hψ_eq] at hz; rw [he_eq, hψ_eq]
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
      exact (extChartAt I x₀).map_target hz
    exact contMDiffOn_iff_contDiffOn.mp (h1.comp h2 hmaps)
  have hpF : HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (fun q : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q.1) q.2)
      (ftaylorSeriesWithin ℝ
        (fun q : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q.1) q.2) (WG ×ˢ U))
      (WG ×ˢ U) :=
    (hchart_cd.of_le (WithTop.coe_le_coe.mpr le_top)).ftaylorSeriesWithin
      (hWGU_open.uniqueDiffOn (𝕜 := ℝ))
  let ins (w : EG) : E →ᴬ[ℝ] EG × E :=
    { toFun := fun z' ↦ (w, z')
      linear := ContinuousLinearMap.inr ℝ EG E
      map_vadd' := fun _ _ ↦ by simp
      cont := by fun_prop }
  have hslice_eq : ∀ w ∈ WG, ∀ z ∈ U,
      iteratedFDeriv ℝ k (trivPullback I e ψ φ Y (ψG.symm w)) z =
        (ftaylorSeriesWithin ℝ
          (fun q : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q.1) q.2) (WG ×ˢ U)
          (w, z) k).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ EG E) := by
    intro w hw z hz
    have hsub_pre : U ⊆ (ins w) ⁻¹' (WG ×ˢ U) := fun z' hz' ↦ ⟨hw, hz'⟩
    have hts := (hpF.comp_continuousAffineMap (ins w)).mono hsub_pre
    have heq_f : ((fun q : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q.1) q.2) ∘ ins w) =
        trivPullback I e ψ φ Y (ψG.symm w) := rfl
    rw [heq_f] at hts
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (hU_open.uniqueDiffOn (𝕜 := ℝ))
      (((hts.contDiffOn (n := (⊤ : ℕ∞))).contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)) hz]
    exact (hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (WithTop.coe_le_coe.mpr le_top)
      (hU_open.uniqueDiffOn (𝕜 := ℝ)) hz).symm
  have hcont_wg : ContinuousOn
      (fun q : EG × E ↦
        (ftaylorSeriesWithin ℝ
          (fun q' : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q'.1) q'.2) (WG ×ˢ U)
          q k).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ EG E))
      (WG ×ˢ U) :=
    ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ EG E)).continuous).comp_continuousOn
      (hpF.cont k (by simp))
  have hcont_pull : ContinuousOn
      (fun p : G × E ↦ (ftaylorSeriesWithin ℝ
        (fun q' : EG × E ↦ trivPullback I e ψ φ Y (ψG.symm q'.1) q'.2) (WG ×ˢ U)
        (ψG p.1, p.2) k).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ EG E))
      (ψG.source ×ˢ U) :=
    hcont_wg.comp ((continuousOn_extChartAt g₀).prodMap continuousOn_id)
      (fun p hp ↦ ⟨ψG.map_source hp.1, hp.2⟩)
  have hnhds : ψG.source ×ˢ U ∈ 𝓝[Set.univ ×ˢ U] (g₀, z₀) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod ((isOpen_extChartAt_source g₀).mem_nhds (mem_extChartAt_source g₀))
      self_mem_nhdsWithin
  refine ((hcont_pull.continuousWithinAt ⟨mem_extChartAt_source g₀, hz₀⟩).mono_of_mem_nhdsWithin
    hnhds).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hnhds] with ⟨g, z⟩ ⟨hg, hz⟩
    change iteratedFDeriv ℝ k (trivPullback I e ψ φ Y g) z = _
    have h0 := hslice_eq (ψG g) (ψG.map_source hg) z hz; rwa [ψG.left_inv hg] at h0
  · change iteratedFDeriv ℝ k (trivPullback I e ψ φ Y g₀) z₀ = _
    have h0 := hslice_eq (ψG g₀) (mem_extChartAt_target g₀) z₀ hz₀
    rwa [ψG.left_inv (mem_extChartAt_source g₀)] at h0

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private lemma continuousOn_fderiv_trivPullback (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ : M) :
    ContinuousOn (fun p : G × E ↦ fderiv ℝ
        (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y p.1) p.2)
      (Set.univ ×ˢ (extChartAt I x₀).target) :=
  ((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn
    (continuousOn_iteratedFDeriv_trivPullback I IG φ hφ hY x₀ 1)).congr fun p _ ↦ by
    ext w; simp [iteratedFDeriv_one_apply]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LieGroup IG ∞ G] [SecondCountableTopology G] [IG.Boundaryless] in
private lemma mvfderiv_localFrameCoeff_mpullback (φ : G →* TauCeti.Isom I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (i : Fin (Module.finrank ℝ E)) (g : G) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I
        b i z (mpullback I I (φ g) Y z)) y v =
      b.repr (fderiv ℝ (trivPullback I
        (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g) (extChartAt I x₀ y)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v)) i := by
  let e := trivializationAt E (TangentSpace I) x₀
  let ψ := extChartAt I x₀
  have hYg : CMDiff ∞ (T% (mpullback I I (φ g) Y)) :=
    (φ g).isLocalRiemannianIsometry.contMDiff_mpullback hY
  have hy_src : y ∈ ψ.source := by
    dsimp only [ψ]
    rwa [extChartAt_source (I := I), ← TangentBundle.trivializationAt_baseSet (I := I)]
  have hev_y : (fun z ↦ e.localFrameCoeff I b i z (mpullback I I (φ g) Y z)) =ᶠ[𝓝 y]
      ((b.coord i).toContinuousLinearMap ∘ trivPullback I e ψ φ Y g) ∘ ψ := by
    filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
    have hz_src : z ∈ ψ.source := by
      dsimp only [ψ]
      rwa [extChartAt_source (I := I), ← TangentBundle.trivializationAt_baseSet (I := I)]
    dsimp only [Function.comp_apply, trivPullback]
    rw [e.localFrameCoeff_eq_coeff hz, ψ.left_inv hz_src]; rfl
  have hdiff_y : DifferentiableAt ℝ (trivPullback I e ψ φ Y g) (ψ y) := by
    have hsec : ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun x ↦ (e ⟨x, mpullback I I (φ g) Y x⟩).2) (ψ.symm (ψ y)) := by
      rw [ψ.left_inv hy_src]; exact (e.contMDiffAt_section_iff (n := ∞) hy).mp (hYg y)
    have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ.symm (ψ y) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt I x₀).map_source hy_src))
    exact (contMDiffAt_iff_contDiffAt.mp (hsec.comp (ψ y) hsymm_at)).differentiableAt (by simp)
  have hψ_diff : MDiffAt ψ y :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (I := I)])).mdifferentiableAt
      (by simp)
  have hcomp_diff :
      MDiffAt ((b.coord i).toContinuousLinearMap ∘ trivPullback I e ψ φ Y g) (ψ y) :=
    (b.coord i).toContinuousLinearMap.mdifferentiableAt.comp (ψ y) hdiff_y.mdifferentiableAt
  rw [hev_y.mvfderiv_eq]
  have hmd_coord :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ((b.coord i).toContinuousLinearMap ∘ trivPullback I e ψ φ Y g) (ψ y) =
        (b.coord i).toContinuousLinearMap.comp (fderiv ℝ (trivPullback I e ψ φ Y g) (ψ y)) := by
    rw [mfderiv_eq_fderiv,
      fderiv_comp (ψ y) (b.coord i).toContinuousLinearMap.differentiableAt hdiff_y,
      ContinuousLinearMap.fderiv]; rfl
  have hcomp_mf :
      mfderiv I 𝓘(ℝ) (((b.coord i).toContinuousLinearMap ∘ trivPullback I e ψ φ Y g) ∘ ψ) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ((b.coord i).toContinuousLinearMap ∘ trivPullback I e ψ φ Y g)
          (ψ y)).comp (mfderiv I 𝓘(ℝ, E) ψ y) :=
    mfderiv_comp y hcomp_diff hψ_diff
  change (mfderiv I 𝓘(ℝ)
    (((b.coord i).toContinuousLinearMap ∘ trivPullback I e ψ φ Y g) ∘ ψ) y) v = _
  rw [hcomp_mf, hmd_coord]; rfl

omit [FiniteDimensional ℝ E] [IG.Boundaryless] [I.Boundaryless] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private lemma hasFTaylorSeriesUpToOn_trivPullback (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ : M)
    {r : ℝ} (hr_sub : Metric.closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (g : G) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g)
      (fun z i ↦ iteratedFDeriv ℝ i
        (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g) z)
      (Metric.ball (extChartAt I x₀ x₀) r) := by
  obtain ⟨e, he_eq⟩ : ∃ e, e = trivializationAt E (TangentSpace I) x₀ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ_eq⟩ : ∃ ψ, ψ = extChartAt I x₀ := ⟨_, rfl⟩
  have : MemTrivializationAtlas e := he_eq ▸ inferInstance
  have : e.IsLinear ℝ := he_eq ▸ inferInstance
  rw [← hψ_eq] at hr_sub
  rw [← he_eq, ← hψ_eq]
  let U := ψ.target
  have hfam := contMDiff_mpullback_family I IG φ hφ hY
  have hcd_g : ContDiffOn ℝ ∞ (trivPullback I e ψ φ Y g) U := by
    have hsec : ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun x ↦ (e ⟨x, mpullback I I (φ g) Y x⟩).2) e.baseSet := fun x hx ↦
      ((e.contMDiffAt_section_iff (n := ∞) hx).mp
        (hfam.comp (contMDiff_const.prodMk contMDiff_id) x)).contMDiffWithinAt
    have hsymm_cd : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ.symm U := by
      dsimp only [U]; rw [hψ_eq]; exact contMDiffOn_extChartAt_symm (n := ∞) x₀
    have hcomp := hsec.comp hsymm_cd fun z hz ↦ by
      dsimp only [U] at hz; rw [hψ_eq] at hz; rw [he_eq, hψ_eq]
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
      exact (extChartAt I x₀).map_target hz
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hball_sub : Metric.ball (ψ x₀) r ⊆ U := Metric.ball_subset_closedBall.trans hr_sub
  have hft :=
    (hcd_g.mono hball_sub).ftaylorSeriesWithin (Metric.isOpen_ball.uniqueDiffOn (𝕜 := ℝ))
  refine hft.congr_series fun k _ z hz ↦ ?_
  exact iteratedFDerivWithin_eq_iteratedFDeriv (Metric.isOpen_ball.uniqueDiffOn (𝕜 := ℝ))
    (((hcd_g.mono hball_sub).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by simp)) hz

omit [FiniteDimensional ℝ E] [T2Space G] in
private lemma aestronglyMeasurable_iteratedFDeriv_trivPullback (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (k : ℕ) :
    AEStronglyMeasurable (fun g : G ↦ iteratedFDeriv ℝ k
        (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g) z)
      (compactHaarMeasure G) :=
  ((continuousOn_iteratedFDeriv_trivPullback I IG φ hφ hY x₀ k).comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨True.intro, hz⟩)).aestronglyMeasurable

omit [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
private lemma norm_iteratedFDeriv_trivPullback_bdd (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ : M)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_sub : Metric.closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) (k : ℕ) :
    ∃ C : ℝ, ∀ (g : G), ∀ z ∈ Metric.closedBall (extChartAt I x₀ x₀) r,
      ‖iteratedFDeriv ℝ k
        (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g) z‖ ≤
        C :=
  continuousOn_norm_isMaxOn_univ_closedBall hr_pos (1 : G)
    ((continuousOn_iteratedFDeriv_trivPullback I IG φ hφ hY x₀ k).mono
      (Set.prod_mono_right hr_sub))

omit [T2Space G] in
private lemma hasFTaylorSeriesUpToOn_trivPullback_integral (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ : M) :
    ∃ r > 0, Metric.closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
        (fun z ↦ ∫ g : G,
          trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g z
            ∂compactHaarMeasure G)
        (fun z i ↦ ∫ g : G,
          iteratedFDeriv ℝ i
            (trivPullback I (trivializationAt E (TangentSpace I) x₀) (extChartAt I x₀) φ Y g) z
            ∂compactHaarMeasure G)
        (Metric.ball (extChartAt I x₀ x₀) r) := by
  obtain ⟨e, he_eq⟩ : ∃ e, e = trivializationAt E (TangentSpace I) x₀ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ_eq⟩ : ∃ ψ, ψ = extChartAt I x₀ := ⟨_, rfl⟩
  rw [← he_eq, ← hψ_eq]
  have hU_nhds : ψ.target ∈ 𝓝 (ψ x₀) := by
    rw [hψ_eq]; exact (isOpen_extChartAt_target (I := I) x₀).mem_nhds (mem_extChartAt_target x₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
  have hr_sub' : Metric.closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target := by
    rw [← hψ_eq]; exact hr_sub
  choose B hB using norm_iteratedFDeriv_trivPullback_bdd I IG φ hφ hY x₀ hr_pos hr_sub'
  obtain ⟨F, hF_eq⟩ : ∃ F : E → G → E, F = fun z g ↦ trivPullback I e ψ φ Y g z := ⟨_, rfl⟩
  obtain ⟨P, hP_eq⟩ : ∃ P : E → G → FormalMultilinearSeries ℝ E E,
      P = fun z g i ↦ iteratedFDeriv ℝ i (trivPullback I e ψ φ Y g) z := ⟨_, rfl⟩
  have hP_meas : ∀ z ∈ Metric.ball (ψ x₀) r, ∀ i : ℕ, (i : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) →
      AEStronglyMeasurable (fun g ↦ P z g i) (compactHaarMeasure G) := fun z hz i _ ↦ by
    rw [hP_eq, he_eq, hψ_eq]; exact aestronglyMeasurable_iteratedFDeriv_trivPullback I IG φ hφ hY x₀
      (hr_sub' (by rw [← hψ_eq]; exact Metric.ball_subset_closedBall hz)) i
  have hP_bound : ∀ᵐ g ∂compactHaarMeasure G, ∀ z ∈ Metric.ball (ψ x₀) r, ∀ i : ℕ,
      (i : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) → ‖P z g i‖ ≤ B i :=
    Filter.Eventually.of_forall fun g z hz i _ ↦ by
      rw [hP_eq, he_eq, hψ_eq]
      exact hB i g z (by rw [← hψ_eq]; exact Metric.ball_subset_closedBall hz)
  have hFP_diff : ∀ᵐ g ∂compactHaarMeasure G,
      HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω) (fun z ↦ F z g) (P · g) (Metric.ball (ψ x₀) r) :=
    Filter.Eventually.of_forall fun g ↦ by
      simp only [hF_eq, hP_eq, he_eq, hψ_eq]
      exact hasFTaylorSeriesUpToOn_trivPullback I IG φ hφ hY x₀ hr_sub' g
  have hgoal : HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun z ↦ ∫ g : G, F z g ∂compactHaarMeasure G)
      (fun z i ↦ ∫ g : G, P z g i ∂compactHaarMeasure G) (Metric.ball (ψ x₀) r) :=
    hasFTaylorSeriesUpToOn_integral_of_le_bound (α := G) (H := E) (E := E) (F := F) (p := P)
      (n := ((⊤ : ℕ∞) : ℕ∞ω)) Metric.isOpen_ball (bound := fun i _ ↦ B i)
      hP_meas hP_bound (fun i _ ↦ integrable_const (B i)) hFP_diff
  refine ⟨r, hr_pos, hr_sub, ?_⟩; simp only [hF_eq, hP_eq] at hgoal; exact hgoal

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LieGroup IG ∞ G]
  [SecondCountableTopology G] [IG.Boundaryless] in
private lemma leviCivitaConnection_mpullback_eq_sum_fderiv
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (v : TangentSpace I x) (g : G) :
    let e := trivializationAt E (TangentSpace I) x
    let ψ := extChartAt I x
    let c := Module.finBasis ℝ E
    (leviCivitaConnection I M) (mpullback I I (φ g) Y) x v =
      ∑ k,
        (c.repr (fderiv ℝ (trivPullback I e ψ φ Y g) (ψ x) (mfderiv I 𝓘(ℝ, E) ψ x v)) k •
            e.localFrame c k x +
          e.localFrameCoeff I c k x (mpullback I I (φ g) Y x) •
            (leviCivitaConnection I M) (e.localFrame c k) x v) := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let e := trivializationAt E (TangentSpace I) x
  let c := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hcov : IsCovariantDerivativeOn E (leviCivitaConnection I M).toFun e.baseSet :=
    (leviCivitaConnection I M).isCovariantDerivativeOn
  have hYg_cd : CMDiff ∞ (T% (mpullback I I (φ g) Y)) :=
    (φ g).isLocalRiemannianIsometry.contMDiff_mpullback hY
  have h := covariantDerivative_eq_frameCovariantDerivative_add_sum (I := I) c hcov hx
    (hYg_cd.mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun h v
  simp only [frameCovariantDerivative_apply, add_apply, sum_apply] at hv
  rw [hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [LinearMap.piApply_apply]
  rw [mvfderiv_localFrameCoeff_mpullback I φ hY x x hx c k g v]; rfl

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
private lemma continuous_leviCivitaConnection_mpullback_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (v : TangentSpace I x) :
    Continuous (fun g : G ↦ (leviCivitaConnection I M) (mpullback I I (φ g) Y) x v) := by
  obtain ⟨F, hF_eq⟩ : ∃ F : G × E → (E →L[ℝ] E),
      F = fun p ↦ fderiv ℝ
        (trivPullback I (trivializationAt E (TangentSpace I) x) (extChartAt I x) φ Y p.1) p.2 :=
    ⟨_, rfl⟩
  have hF_on : ContinuousOn F (Set.univ ×ˢ (extChartAt I x).target) := by
    rw [hF_eq]; exact continuousOn_fderiv_trivPullback I IG φ hφ hY x
  have hfd_cont : Continuous (fun g : G ↦
      fderiv ℝ (trivPullback I (trivializationAt E (TangentSpace I) x) (extChartAt I x) φ Y g)
        (extChartAt I x x)) := by
    have hcomp : Continuous (fun g : G ↦ F (g, extChartAt I x x)) :=
      hF_on.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ ↦ ⟨True.intro, mem_extChartAt_target x⟩)
    rwa [hF_eq] at hcomp
  let L (k : Fin (Module.finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((Module.finBasis ℝ E).coord k).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℝ E (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x v))
  exact (continuous_sum_smul_add_smul
    (fun k g ↦ L k (fderiv ℝ
      (trivPullback I (trivializationAt E (TangentSpace I) x) (extChartAt I x) φ Y g)
      (extChartAt I x x)))
    (fun k g ↦ (trivializationAt E (TangentSpace I) x).localFrameCoeff I
      (Module.finBasis ℝ E) k x (mpullback I I (φ g) Y x))
    (fun k ↦ (L k).continuous.comp hfd_cont)
    (fun k ↦ (LinearMap.continuous_of_finiteDimensional
      ((trivializationAt E (TangentSpace I) x).localFrameCoeff I
        (Module.finBasis ℝ E) k x)).comp
      (continuous_mpullback_apply I IG φ hφ hY x))
    (fun k ↦ (trivializationAt E (TangentSpace I) x).localFrame (Module.finBasis ℝ E) k x)
    (fun k ↦ (leviCivitaConnection I M)
      ((trivializationAt E (TangentSpace I) x).localFrame (Module.finBasis ℝ E) k) x v)).congr
    fun g ↦ (leviCivitaConnection_mpullback_eq_sum_fderiv I φ hY x v g).symm

omit [IG.Boundaryless] [I.Boundaryless] in
private lemma triv_haarAverage_eq (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x₀ y : M)
    (hyb : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ((trivializationAt E (TangentSpace I) x₀) ⟨y, haarAverageVectorField I φ Y y⟩).2 =
      ∫ g : G, ((trivializationAt E (TangentSpace I) x₀) ⟨y, mpullback I I (φ g) Y y⟩).2
        ∂compactHaarMeasure G := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hcomm := (e.continuousLinearEquivAt ℝ y hyb).toContinuousLinearMap.integral_comp_comm
    (integrable_mpullback_apply I IG φ hφ hY y)
  have hpt (g : G) : (e ⟨y, mpullback I I (φ g) Y y⟩).2 =
      (e.continuousLinearEquivAt ℝ y hyb).toContinuousLinearMap (mpullback I I (φ g) Y y) :=
    (congrFun (e.continuousLinearEquivAt_apply ℝ y hyb) _).symm
  change (e ⟨y, haarAverageVectorField I φ Y y⟩).2 =
    ∫ g : G, (e ⟨y, mpullback I I (φ g) Y y⟩).2 ∂compactHaarMeasure G
  simp_rw [hpt]; dsimp only [haarAverageVectorField]
  rw [hcomm, ContinuousLinearEquiv.coe_coe, congrFun (e.continuousLinearEquivAt_apply ℝ y hyb) _]

/-- For a smooth action of a compact Lie group `G` on `M` by Riemannian isometries and a smooth
vector field `Y`, the Haar-averaged vector field `haarAverageVectorField I φ Y` is smooth. -/
public theorem contMDiff_haarAverageVectorField (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (haarAverageVectorField I φ Y)) := by
  intro x₀
  obtain ⟨r, hr_pos, _, hft⟩ := hasFTaylorSeriesUpToOn_trivPullback_integral I IG φ hφ hY x₀
  let e := trivializationAt E (TangentSpace I) x₀; let ψ := extChartAt I x₀
  have hcd_at : ContDiffAt ℝ ∞
      (fun z ↦ ∫ g : G, trivPullback I e ψ φ Y g z ∂compactHaarMeasure G) (ψ x₀) :=
    hft.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  have hmd_comp : ContMDiffAt I 𝓘(ℝ, E) ∞
      ((fun z ↦ ∫ g : G, trivPullback I e ψ φ Y g z ∂compactHaarMeasure G) ∘ ψ) x₀ :=
    (contMDiffAt_iff_contDiffAt.mpr hcd_at).comp x₀ (contMDiffAt_extChartAt (n := ∞))
  have hev : ((fun z ↦ ∫ g : G, trivPullback I e ψ φ Y g z ∂compactHaarMeasure G) ∘ ψ) =ᶠ[𝓝 x₀]
      fun x ↦ (e ⟨x, haarAverageVectorField I φ Y x⟩).2 := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds
      (mem_extChartAt_source (I := I) x₀)] with x hx
    have hxb : x ∈ e.baseSet := by
      dsimp only [e]
      rwa [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I)]
    dsimp only [Function.comp_apply, trivPullback]; rw [ψ.left_inv hx]
    exact (triv_haarAverage_eq I IG φ hφ hY x₀ x hxb).symm
  exact (Bundle.contMDiffAt_section_iff x₀).mpr (hmd_comp.congr_of_eventuallyEq hev.symm)

/-- The Levi-Civita covariant derivative commutes with Haar averaging over a compact Lie group. -/
public theorem leviCivitaConnection_haarAverage_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x₀ : M) (v : TangentSpace I x₀) :
    (leviCivitaConnection I M) (haarAverageVectorField I φ Y) x₀ v =
      ∫ g : G, (leviCivitaConnection I M) (mpullback I I (φ g) Y) x₀ v ∂compactHaarMeasure G := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨r, hr_pos, _, hft⟩ := hasFTaylorSeriesUpToOn_trivPullback_integral I IG φ hφ hY x₀
  let e := trivializationAt E (TangentSpace I) x₀; let ψ := extChartAt I x₀
  have hiter_raw := continuousOn_iteratedFDeriv_trivPullback I IG φ hφ hY x₀ 1
  have hfd_raw := continuousOn_fderiv_trivPullback I IG φ hφ hY x₀
  let b := Module.finBasis ℝ E
  have hx₀_mem : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hYavg_cd := contMDiff_haarAverageVectorField I IG φ hφ hY
  have hYg_cd (g : G) : CMDiff ∞ (T% (mpullback I I (φ g) Y)) :=
    (φ g).isLocalRiemannianIsometry.contMDiff_mpullback hY
  have hcov : IsCovariantDerivativeOn E (leviCivitaConnection I M).toFun e.baseSet :=
    (leviCivitaConnection I M).isCovariantDerivativeOn
  have hexp (Z : Π x : M, TangentSpace I x) (hZ : CMDiff ∞ (T% Z)) :
      (leviCivitaConnection I M) Z x₀ v =
        ∑ i, (mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (Z y)) x₀ v • e.localFrame b i x₀ +
          e.localFrameCoeff I b i x₀ (Z x₀) •
            (leviCivitaConnection I M) (e.localFrame b i) x₀ v) := by
    have h := covariantDerivative_eq_frameCovariantDerivative_add_sum (I := I) b hcov hx₀_mem
      (hZ.mdifferentiableAt (by simp))
    have hv := DFunLike.congr_fun h v
    simp only [frameCovariantDerivative_apply, add_apply, sum_apply] at hv
    rw [hv, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hexp _ hYavg_cd]; simp_rw [hexp _ (hYg_cd _)]
  have htgt_nhds : ψ.target ∈ 𝓝 (ψ x₀) :=
    (isOpen_extChartAt_target (I := I) x₀).mem_nhds (mem_extChartAt_target (I := I) x₀)
  have hcoord : (fun z ↦ ∫ g : G, trivPullback I e ψ φ Y g z ∂compactHaarMeasure G) =ᶠ[𝓝 (ψ x₀)]
      fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2 := by
    filter_upwards [htgt_nhds] with z hz
    have hzb : ψ.symm z ∈ e.baseSet := by
      dsimp only [e, ψ]
      rw [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I)]
      exact (extChartAt I x₀).map_target hz
    exact (triv_haarAverage_eq I IG φ hφ hY x₀ (ψ.symm z) hzb).symm
  have hfderiv_int :
      fderiv ℝ (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2) (ψ x₀) =
        ∫ g : G, fderiv ℝ (trivPullback I e ψ φ Y g) (ψ x₀) ∂compactHaarMeasure G := by
    have hd := (hft.hasFDerivWithinAt (by simp) (Metric.mem_ball_self hr_pos)).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    rw [← hcoord.fderiv_eq, hd.fderiv]
    have hit1_int : Integrable (fun g : G ↦ iteratedFDeriv ℝ 1 (trivPullback I e ψ φ Y g) (ψ x₀))
        (compactHaarMeasure G) :=
      (hiter_raw.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ ↦ ⟨True.intro, mem_extChartAt_target x₀⟩))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcurry :=
      (continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv.toContinuousLinearMap
        |>.integral_comp_comm hit1_int
    simp only [ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcurry
    rw [← hcurry]; refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    ext w; simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  have hfd_int : Integrable (fun g : G ↦ fderiv ℝ (trivPullback I e ψ φ Y g) (ψ x₀))
      (compactHaarMeasure G) :=
    (hfd_raw.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ ↦ ⟨True.intro, mem_extChartAt_target x₀⟩))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L (i : Fin (Module.finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℝ E (mfderiv I 𝓘(ℝ, E) ψ x₀ v))
  have hL_g (i : Fin (Module.finrank ℝ E)) (g : G) :
      mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (mpullback I I (φ g) Y y)) x₀ v =
      L i (fderiv ℝ (trivPullback I e ψ φ Y g) (ψ x₀)) :=
    mvfderiv_localFrameCoeff_mpullback I φ hY x₀ x₀ hx₀_mem b i g v
  have hpart1_int (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun g : G ↦
        mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (mpullback I I (φ g) Y y)) x₀ v •
          e.localFrame b i x₀)
        (compactHaarMeasure G) := by
    simp_rw [hL_g i]; exact ((L i).integrable_comp hfd_int).smul_const (e.localFrame b i x₀)
  have hpart2_int (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun g : G ↦
        e.localFrameCoeff I b i x₀ (mpullback I I (φ g) Y x₀) •
          (leviCivitaConnection I M) (e.localFrame b i) x₀ v)
        (compactHaarMeasure G) := by
    have hc : Continuous (fun g : G ↦
        e.localFrameCoeff I b i x₀ (mpullback I I (φ g) Y x₀) •
          (leviCivitaConnection I M) (e.localFrame b i) x₀ v) :=
      ((LinearMap.continuous_of_finiteDimensional (e.localFrameCoeff I b i x₀)).comp
        (continuous_mpullback_apply I IG φ hφ hY x₀)).smul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum :
      (∫ g : G, ∑ i : Fin (Module.finrank ℝ E),
        (mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (mpullback I I (φ g) Y y)) x₀ v •
            e.localFrame b i x₀ +
          e.localFrameCoeff I b i x₀ (mpullback I I (φ g) Y x₀) •
            (leviCivitaConnection I M) (e.localFrame b i) x₀ v) ∂compactHaarMeasure G) =
      ∑ i : Fin (Module.finrank ℝ E), ∫ g : G,
        (mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (mpullback I I (φ g) Y y)) x₀ v •
            e.localFrame b i x₀ +
          e.localFrameCoeff I b i x₀ (mpullback I I (φ g) Y x₀) •
            (leviCivitaConnection I M) (e.localFrame b i) x₀ v) ∂compactHaarMeasure G :=
    integral_finsetSum Finset.univ (fun i _ ↦ (hpart1_int i).add (hpart2_int i))
  rw [hint_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpart1 :
      mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (haarAverageVectorField I φ Y y)) x₀ v •
        e.localFrame b i x₀ =
      ∫ g : G, mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (mpullback I I (φ g) Y y)) x₀ v •
        e.localFrame b i x₀ ∂compactHaarMeasure G := by
    have hsrc_nhds : ψ.source ∈ 𝓝 x₀ :=
      (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
    have hev_avg : (fun y ↦ e.localFrameCoeff I b i y (haarAverageVectorField I φ Y y)) =ᶠ[𝓝 x₀]
        (fun z ↦ b.repr ((e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2) i) ∘ ψ := by
      filter_upwards [hsrc_nhds] with y hy
      have hyb : y ∈ e.baseSet := by
        dsimp only [e, ψ] at hy ⊢
        rwa [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I)]
      dsimp only [Function.comp_apply]; rw [e.localFrameCoeff_eq_coeff hyb, ψ.left_inv hy]
    have hdiff_avg : DifferentiableAt ℝ
        (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2) (ψ x₀) := by
      have hsec : ContMDiffAt I 𝓘(ℝ, E) ∞
          (fun x ↦ (e ⟨x, haarAverageVectorField I φ Y x⟩).2) (ψ.symm (ψ x₀)) := by
        rw [ψ.left_inv (mem_extChartAt_source x₀)]
        exact (e.contMDiffAt_section_iff (n := ∞) hx₀_mem).mp (hYavg_cd x₀)
      have hsymm_avg : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ.symm (ψ x₀) :=
        (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      exact (contMDiffAt_iff_contDiffAt.mp (hsec.comp (ψ x₀) hsymm_avg)).differentiableAt (by simp)
    have hcomp_diff :
        MDiffAt (fun z ↦ b.repr ((e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2) i)
          (ψ x₀) :=
      ((b.coord i).toContinuousLinearMap.differentiableAt.comp (ψ x₀) hdiff_avg).mdifferentiableAt
    have hψ_diff : MDiffAt ψ x₀ := (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
    have hval_avg :
        mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (haarAverageVectorField I φ Y y)) x₀ v =
          b.repr (fderiv ℝ (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2)
            (ψ x₀) (mfderiv I 𝓘(ℝ, E) ψ x₀ v)) i := by
      rw [hev_avg.mvfderiv_eq]
      have hmd_avg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ((b.coord i).toContinuousLinearMap ∘
            (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2)) (ψ x₀) =
          (b.coord i).toContinuousLinearMap.comp
            (fderiv ℝ (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2)
              (ψ x₀)) := by
        rw [mfderiv_eq_fderiv,
          fderiv_comp (ψ x₀) (b.coord i).toContinuousLinearMap.differentiableAt hdiff_avg,
          ContinuousLinearMap.fderiv]; rfl
      have hcomp_avg :
          mfderiv I 𝓘(ℝ)
            ((fun z ↦ b.repr ((e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2) i) ∘ ψ)
            x₀ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ((b.coord i).toContinuousLinearMap ∘
              (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2))
            (ψ x₀)).comp (mfderiv I 𝓘(ℝ, E) ψ x₀) := mfderiv_comp x₀ hcomp_diff hψ_diff
      change (mfderiv I 𝓘(ℝ)
        ((fun z ↦ b.repr ((e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2) i) ∘ ψ)
        x₀) v = _
      rw [hcomp_avg, hmd_avg]; rfl
    have hL_avg :
        mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (haarAverageVectorField I φ Y y)) x₀ v =
        L i (fderiv ℝ (fun z ↦ (e ⟨ψ.symm z, haarAverageVectorField I φ Y (ψ.symm z)⟩).2)
          (ψ x₀)) := by rw [hval_avg]; rfl
    rw [hL_avg, hfderiv_int, ← (L i).integral_comp_comm hfd_int, ← integral_smul_const]
    simp_rw [hL_g i]
  have hpart2 :
      e.localFrameCoeff I b i x₀ (haarAverageVectorField I φ Y x₀) •
        (leviCivitaConnection I M) (e.localFrame b i) x₀ v =
      ∫ g : G, e.localFrameCoeff I b i x₀ (mpullback I I (φ g) Y x₀) •
        (leviCivitaConnection I M) (e.localFrame b i) x₀ v ∂compactHaarMeasure G := by
    let R : TangentSpace I x₀ →L[ℝ] ℝ := (e.localFrameCoeff I b i x₀).toContinuousLinearMap
    have hR : e.localFrameCoeff I b i x₀ (haarAverageVectorField I φ Y x₀) =
        ∫ g : G, e.localFrameCoeff I b i x₀ (mpullback I I (φ g) Y x₀) ∂compactHaarMeasure G := by
      dsimp only [haarAverageVectorField]
      exact (R.integral_comp_comm (integrable_mpullback_apply I IG φ hφ hY x₀)).symm
    rw [hR, ← integral_smul_const]
  rw [hpart1, hpart2, ← integral_add (hpart1_int i) (hpart2_int i)]

private lemma continuousAt_finset_sum' {α κ : Type*} [TopologicalSpace α]
    (s : Finset κ) (f : κ → α → ℝ) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a t hat ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    simp_rw [Finset.sum_insert hat]; exact hf.1.add (ih hf.2)

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private lemma continuousAt_inner_leviCivita_mpullback_basis
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (g₀ : G) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (hb : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y)
    (hb_cd : ∀ i, ContMDiffAt I I.tangent 0 (fun y ↦ TotalSpace.mk' E y (hb i y)) x₀)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousAt (fun p : G × M ↦
      inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ p.1) Y) p.2 (hb i p.2)) (hb j p.2))
      (g₀, x₀) := by
  classical
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let e := trivializationAt E (TangentSpace I) x₀; let ψ := extChartAt I x₀
  let ψG := extChartAt IG g₀; have hfd_raw := continuousOn_fderiv_trivPullback I IG φ hφ hY x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hg₀ : g₀ ∈ ψG.source := mem_extChartAt_source g₀
  have hcov : IsCovariantDerivativeOn E (leviCivitaConnection I M).toFun e.baseSet :=
    (leviCivitaConnection I M).isCovariantDerivativeOn
  have hframe_cd (k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I I.tangent 1 (T% (e.localFrame b k)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := I) (n := 1) (b := b) k
  have hcov_frame_cd (k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y ((leviCivitaConnection I M) (e.localFrame b k) y))
        e.baseSet :=
    contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := ∞) (k := ∞)
      e.open_baseSet (by simp) (by simp) (hframe_cd k)
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hpt_exp : ∀ p ∈ ψG.source ×ˢ e.baseSet,
      inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ p.1) Y) p.2 (hb i p.2))
        (hb j p.2) =
      ∑ k,
        (b.repr (fderiv ℝ (trivPullback I e ψ φ Y p.1) (ψ p.2)
          (mfderiv I 𝓘(ℝ, E) ψ p.2 (hb i p.2))) k *
            inner ℝ (e.localFrame b k p.2) (hb j p.2) +
          b.repr (trivPullback I e ψ φ Y p.1 (ψ p.2)) k *
            inner ℝ ((leviCivitaConnection I M) (e.localFrame b k) p.2 (hb i p.2))
              (hb j p.2)) := by
    rintro ⟨g, y⟩ ⟨_, hy⟩
    have hYg := (φ g).isLocalRiemannianIsometry.contMDiff_mpullback hY
    have h1 := covariantDerivative_eq_frameCovariantDerivative_add_sum (I := I) b hcov hy
      (hYg.mdifferentiableAt (by simp))
    have hv := DFunLike.congr_fun h1 (hb i y); dsimp only at hv
    simp only [frameCovariantDerivative_apply, add_apply, sum_apply] at hv
    rw [hv, inner_add_left, sum_inner, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, real_inner_smul_left, real_inner_smul_left]
    have hy_src : y ∈ ψ.source := by
      dsimp only [ψ]
      rwa [extChartAt_source (I := I), ← TangentBundle.trivializationAt_baseSet (I := I)]
    congr 1
    · refine congrArg (· * _) ?_
      dsimp only [e, ψ, LinearMap.piApply]
      exact mvfderiv_localFrameCoeff_mpullback I φ hY x₀ y hy b k g (hb i y)
    · dsimp only [trivPullback]; rw [e.localFrameCoeff_eq_coeff hy, ψ.left_inv hy_src]
  have hnhds : ψG.source ×ˢ e.baseSet ∈ 𝓝 (g₀, x₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_extChartAt_source g₀).mem_nhds hg₀)
      (e.open_baseSet.mem_nhds hx₀)
  have hsum_cont : ContinuousAt (fun p : G × M ↦ ∑ k,
      (b.repr (fderiv ℝ (trivPullback I e ψ φ Y p.1) (ψ p.2)
        (mfderiv I 𝓘(ℝ, E) ψ p.2 (hb i p.2))) k *
          inner ℝ (e.localFrame b k p.2) (hb j p.2) +
        b.repr (trivPullback I e ψ φ Y p.1 (ψ p.2)) k *
          inner ℝ ((leviCivitaConnection I M) (e.localFrame b k) p.2 (hb i p.2))
            (hb j p.2))) (g₀, x₀) := by
    refine continuousAt_finset_sum' Finset.univ _ (g₀, x₀) fun k _ ↦ ?_
    have hfd_p : ContinuousAt (fun p : G × M ↦
        fderiv ℝ (trivPullback I e ψ φ Y p.1) (ψ p.2)) (g₀, x₀) := by
      have hopen : IsOpen (Set.univ ×ˢ ψ.target : Set (G × E)) :=
        isOpen_univ.prod (isOpen_extChartAt_target x₀)
      have hmem : (g₀, ψ x₀) ∈ Set.univ ×ˢ ψ.target := ⟨True.intro, mem_extChartAt_target x₀⟩
      have hproj : ContinuousAt (fun p : G × M ↦ (p.1, ψ p.2)) (g₀, x₀) :=
        continuousAt_fst.prodMk
          (ContinuousAt.comp (g := fun y ↦ ψ y) (f := Prod.snd)
            (continuousAt_extChartAt x₀) continuousAt_snd)
      exact (hfd_raw.continuousAt (hopen.mem_nhds hmem)).comp (x := (g₀, x₀)) hproj
    have hvec_p : ContinuousAt (fun p : G × M ↦ mfderiv I 𝓘(ℝ, E) ψ p.2 (hb i p.2)) (g₀, x₀) := by
      have h1 : ContinuousAt (fun y ↦ (e ⟨y, hb i y⟩).2) x₀ :=
        ((e.contMDiffAt_section_iff (n := 0) hx₀).mp (hb_cd i)).continuousAt
      have h1_snd : ContinuousAt (fun p : G × M ↦ (e ⟨p.2, hb i p.2⟩).2) (g₀, x₀) :=
        ContinuousAt.comp (g := fun y ↦ (e ⟨y, hb i y⟩).2) (f := Prod.snd) h1 continuousAt_snd
      refine h1_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with p hp
      have hp_chart : p.2 ∈ (chartAt H x₀).source := by
        rwa [← TangentBundle.trivializationAt_baseSet (I := I)]
      have hmd : MDiffAt (extChartAt I x₀) p.2 :=
        (contMDiffAt_extChartAt' (n := 1) hp_chart).mdifferentiableAt (by simp)
      dsimp only [e, ψ]
      rw [TangentBundle.trivializationAt_apply, mfderiv]; split_ifs; rfl
    have hcoeff1 : ContinuousAt (fun p : G × M ↦
        b.repr (fderiv ℝ (trivPullback I e ψ φ Y p.1) (ψ p.2)
          (mfderiv I 𝓘(ℝ, E) ψ p.2 (hb i p.2))) k) (g₀, x₀) :=
      (b.coord k).toContinuousLinearMap.continuous.continuousAt.comp (hfd_p.clm_apply hvec_p)
    have hframe_inner : ContinuousAt (fun p : G × M ↦
        inner ℝ (e.localFrame b k p.2) (hb j p.2)) (g₀, x₀) :=
      ContinuousAt.comp (g := fun y ↦ inner ℝ (e.localFrame b k y) (hb j y)) (f := Prod.snd)
        (((hframe_cd k).contMDiffAt (e.open_baseSet.mem_nhds hx₀)).continuousAt.inner_bundle
          (hb_cd j).continuousAt) continuousAt_snd
    have htriv_p : ContinuousAt (fun p : G × M ↦
        b.repr (trivPullback I e ψ φ Y p.1 (ψ p.2)) k) (g₀, x₀) := by
      have hec : ContinuousAt (fun q : TangentBundle I M ↦ (e q).2)
          ⟨x₀, mpullback I I (φ g₀) Y x₀⟩ :=
        continuousAt_snd.comp
          (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hx₀)))
      have hsec_at : ContinuousAt (fun p : G × M ↦ (e ⟨p.2, mpullback I I (φ p.1) Y p.2⟩).2)
          (g₀, x₀) :=
        ContinuousAt.comp (g := fun q : TangentBundle I M ↦ (e q).2)
          (f := fun p : G × M ↦ (⟨p.2, mpullback I I (φ p.1) Y p.2⟩ : TangentBundle I M))
          hec (contMDiff_mpullback_family I IG φ hφ hY (g₀, x₀)).continuousAt
      refine ((b.coord k).toContinuousLinearMap.continuous.continuousAt.comp
        hsec_at).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with p hp
      have hp_src : p.2 ∈ ψ.source := by
        dsimp only [ψ]
        rwa [extChartAt_source (I := I), ← TangentBundle.trivializationAt_baseSet (I := I)]
      dsimp only [trivPullback]; rw [ψ.left_inv hp_src]; rfl
    have hcov_k_loc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) 0
        (fun y ↦ (eh ⟨y, leviCivitaConnection I M (e.localFrame b k) y⟩).2) e.baseSet := by
      rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]; exact hcov_frame_cd k
    have hcov_k_triv : ContMDiffAt I 𝓘(ℝ, E) 0
        (fun y ↦ (e ⟨y, (leviCivitaConnection I M) (e.localFrame b k) y (hb i y)⟩).2) x₀ := by
      have happ : ContMDiffAt I 𝓘(ℝ, E) 0
          (fun y ↦ (eh ⟨y, leviCivitaConnection I M (e.localFrame b k) y⟩).2
            (e ⟨y, hb i y⟩).2) x₀ :=
        (hcov_k_loc.contMDiffAt (e.open_baseSet.mem_nhds hx₀)).clm_apply
          ((e.contMDiffAt_section_iff (n := 0) hx₀).mp (hb_cd i))
      refine happ.congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
      simp only [eh, Bundle.Trivialization.continuousLinearMap_apply,
        ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_apply_of_mem ℝ hy,
        e.symmL_apply hy, e.symm_apply_apply_mk hy]
    have hcov_k_sec : ContMDiffAt I I.tangent 0
        (T% (fun y ↦ (leviCivitaConnection I M) (e.localFrame b k) y (hb i y))) x₀ :=
      (Bundle.contMDiffAt_section_iff x₀).mpr hcov_k_triv
    have hcov_k_inner : ContinuousAt (fun p : G × M ↦
        inner ℝ ((leviCivitaConnection I M) (e.localFrame b k) p.2 (hb i p.2)) (hb j p.2))
        (g₀, x₀) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun y ↦
          inner ℝ ((leviCivitaConnection I M) (e.localFrame b k) y (hb i y)) (hb j y))
        (hcov_k_sec.continuousAt.inner_bundle (hb_cd j).continuousAt) continuousAt_snd
    exact (hcoeff1.mul hframe_inner).add (htriv_p.mul hcov_k_inner)
  have hev_sum : (fun p : G × M ↦
      inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ p.1) Y) p.2 (hb i p.2))
        (hb j p.2)) =ᶠ[𝓝 (g₀, x₀)]
      fun p : G × M ↦ ∑ k,
        (b.repr (fderiv ℝ (trivPullback I e ψ φ Y p.1) (ψ p.2)
          (mfderiv I 𝓘(ℝ, E) ψ p.2 (hb i p.2))) k *
            inner ℝ (e.localFrame b k p.2) (hb j p.2) +
          b.repr (trivPullback I e ψ φ Y p.1 (ψ p.2)) k *
            inner ℝ ((leviCivitaConnection I M) (e.localFrame b k) p.2 (hb i p.2))
              (hb j p.2)) := by
    filter_upwards [hnhds] with p hp; exact hpt_exp p hp
  exact hsum_cont.congr_of_eventuallyEq hev_sum

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private lemma continuous_tensorInner_leviCivita_mpullback_family
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    Continuous (fun p : G × M ↦
      tensorInner ((leviCivitaConnection I M) X p.2).toLinearMap
        ((leviCivitaConnection I M) (mpullback I I (φ p.1) Y) p.2).toLinearMap) := by
  classical
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [continuous_iff_continuousAt]; rintro ⟨g₀, x₀⟩
  let e := trivializationAt E (TangentSpace I) x₀; let b := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  obtain ⟨hb, hhb_eq⟩ : ∃ hb : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y,
      ∀ i y, hb i y = if hy : y ∈ e.baseSet then e.orthonormalBasis b ⟨y, hy⟩ i else 0 :=
    ⟨fun i y ↦ if hy : y ∈ e.baseSet then e.orthonormalBasis b ⟨y, hy⟩ i else 0, fun _ _ ↦ rfl⟩
  have hb_cd (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I I.tangent 0 (fun y ↦ TotalSpace.mk' E y (hb i y)) x₀ :=
    ((e.contMDiffOn_orthonormalBasis (I := I) (n := 0) b i).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (hhb_eq i y)))
  have hAX := contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := ∞) (k := ∞)
    e.open_baseSet (by simp) (by simp) ((hX.of_le (by simp)).contMDiffOn (s := e.baseSet))
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hAX_loc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) 0
      (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]; exact hAX
  have hX_inner (i j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y ↦ inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y)) x₀ := by
    have hXi_triv : ContMDiffAt I 𝓘(ℝ, E) 0
        (fun y ↦ (e ⟨y, (leviCivitaConnection I M) X y (hb i y)⟩).2) x₀ := by
      have happ : ContMDiffAt I 𝓘(ℝ, E) 0
          (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2 (e ⟨y, hb i y⟩).2) x₀ :=
        (hAX_loc.contMDiffAt (e.open_baseSet.mem_nhds hx₀)).clm_apply
          ((e.contMDiffAt_section_iff (n := 0) hx₀).mp (hb_cd i))
      refine happ.congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
      simp only [eh, Bundle.Trivialization.continuousLinearMap_apply,
        ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_apply_of_mem ℝ hy,
        e.symmL_apply hy, e.symm_apply_apply_mk hy]
    exact ((Bundle.contMDiffAt_section_iff x₀).mpr hXi_triv).continuousAt.inner_bundle
      (hb_cd j).continuousAt
  have hsum_all : ContinuousAt
      (fun p : G × M ↦ ∑ i, ∑ j,
        inner ℝ ((leviCivitaConnection I M) X p.2 (hb i p.2)) (hb j p.2) *
          inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ p.1) Y) p.2 (hb i p.2))
            (hb j p.2)) (g₀, x₀) :=
    continuousAt_finset_sum' Finset.univ _ (g₀, x₀) fun i _ ↦
      continuousAt_finset_sum' Finset.univ _ (g₀, x₀) fun j _ ↦
        (ContinuousAt.comp (f := Prod.snd)
          (g := fun y ↦ inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y))
          (hX_inner i j) continuousAt_snd).mul
          (continuousAt_inner_leviCivita_mpullback_basis I IG φ hφ hY g₀ x₀ b hb hb_cd i j)
  refine hsum_all.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with p hp
  have hby : ∀ i, hb i p.2 = e.orthonormalBasis b ⟨p.2, hp⟩ i := fun i ↦ by
    rw [hhb_eq]; exact dite_eq_left hp
  simp_rw [hby]; exact tensorInner_eq_sum_of_orthonormalBasis _ _ (e.orthonormalBasis b ⟨p.2, hp⟩)

end LieSmooth

end HaarAverage

/-! ### 3. Pairing invariance and symmetric criticality (Theorem `\ref{inv}`) -/

section SymmetricCriticality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section CompactLie

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IG.Boundaryless] [I.Boundaryless]

/-- Averaging `Y` over a compact Lie group `G` preserves its Dirichlet pairing against any
`G`-invariant smooth vector field `X`. -/
public theorem vectorFieldDirichletInner_haarAverage
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {X Y : Π x : M, TangentSpace I x} (hX_cd : CMDiff ∞ (T% X))
    (hX_inv : IsInvariantVectorField I φ X) (hY_cd : CMDiff ∞ (T% Y)) :
    vectorFieldDirichletInner I X (haarAverageVectorField I φ Y) =
      vectorFieldDirichletInner I X Y := by
  have hX_pull (g : G) : mpullback I I (φ g) X = X :=
    (isInvariantVectorField_iff_mpullback I φ X).mp hX_inv g
  have hterm (g : G) :
      vectorFieldDirichletInner I X (mpullback I I (φ g) Y) = vectorFieldDirichletInner I X Y := by
    conv_lhs => rw [← hX_pull g]; exact vectorFieldDirichletInner_mpullback I (φ g) hX_cd hY_cd
  have hpt (x : M) : tensorInner ((leviCivitaConnection I M) X x).toLinearMap
        ((leviCivitaConnection I M) (haarAverageVectorField I φ Y) x).toLinearMap =
      ∫ g : G, tensorInner ((leviCivitaConnection I M) X x).toLinearMap
        ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x).toLinearMap
        ∂compactHaarMeasure G := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    simp only [tensorInner_def]
    change (∑ i, ∑ j, inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j) *
        inner ℝ ((leviCivitaConnection I M) (haarAverageVectorField I φ Y) x (b i)) (b j)) =
      ∫ g : G, ∑ i, ∑ j, inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j) *
        inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)) (b j)
        ∂compactHaarMeasure G
    have hlin (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j) *
          inner ℝ ((leviCivitaConnection I M) (haarAverageVectorField I φ Y) x (b i)) (b j) =
        ∫ g : G, inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j) *
          inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)) (b j)
          ∂compactHaarMeasure G := by
      rw [leviCivitaConnection_haarAverage_apply I IG φ hφ hY_cd x (b i)]
      have hint_g : Integrable (fun g : G ↦
          (leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)) (compactHaarMeasure G) :=
        (continuous_leviCivitaConnection_mpullback_apply I IG φ hφ hY_cd x
          (b i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      let c : TangentSpace I x := (inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j)) • b j
      have hlhs : inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j) *
            inner ℝ (∫ g : G, (leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)
              ∂compactHaarMeasure G) (b j) =
          inner ℝ c (∫ g : G, (leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)
            ∂compactHaarMeasure G) := by
        dsimp only [c]
        rw [real_inner_smul_left,
          real_inner_comm (b j) (∫ g : G, (leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)
            ∂compactHaarMeasure G)]
      rw [hlhs, ← integral_inner hint_g c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only [c]
      rw [real_inner_smul_left,
        real_inner_comm (b j) ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i))]
    have hint_ij (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
        Integrable (fun g : G ↦ inner ℝ ((leviCivitaConnection I M) X x (b i)) (b j) *
          inner ℝ ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x (b i)) (b j))
          (compactHaarMeasure G) :=
      (continuous_const.mul ((innerSL ℝ (E := TangentSpace I x)).flip (b j) |>.continuous.comp
        (continuous_leviCivitaConnection_mpullback_apply I IG φ hφ hY_cd x
          (b i)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hlin i j,
      integral_finsetSum Finset.univ
        (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hint_ij i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij i j)]
  have hjoint_int : Integrable (uncurry fun (x : M) (g : G) ↦
      tensorInner ((leviCivitaConnection I M) X x).toLinearMap
        ((leviCivitaConnection I M) (mpullback I I (φ g) Y) x).toLinearMap)
      ((TauCeti.riemannianVolume I M).prod (compactHaarMeasure G)) :=
    ((continuous_tensorInner_leviCivita_mpullback_family I IG φ hφ hX_cd hY_cd).comp
      continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [vectorFieldDirichletInner_def]; simp_rw [hpt]; rw [integral_integral_swap hjoint_int]
  simp_rw [← vectorFieldDirichletInner_def, hterm]
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

omit [IG.Boundaryless] [I.Boundaryless] in
/-- Averaging `Y` over a compact Lie group `G` preserves its $L^2$ inner product against any
`G`-invariant smooth vector field `X`. -/
public theorem vectorFieldL2Inner_haarAverage (φ : G →* TauCeti.Isom I M)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {X Y : Π x : M, TangentSpace I x} (hX_cd : CMDiff ∞ (T% X))
    (hX_inv : IsInvariantVectorField I φ X) (hY_cd : CMDiff ∞ (T% Y)) :
    vectorFieldL2Inner I X (haarAverageVectorField I φ Y) = vectorFieldL2Inner I X Y := by
  have hterm (g : G) :
      vectorFieldL2Inner I X (mpullback I I (φ g) Y) = vectorFieldL2Inner I X Y := by
    conv_lhs => rw [← (isInvariantVectorField_iff_mpullback I φ X).mp hX_inv g]
    exact vectorFieldL2Inner_mpullback I (φ g) X Y
  have hpt (x : M) : inner ℝ (X x) (haarAverageVectorField I φ Y x) =
      ∫ g : G, inner ℝ (X x) (mpullback I I (φ g) Y x) ∂compactHaarMeasure G := by
    dsimp only [haarAverageVectorField]
    simpa only [innerSL_apply_apply] using ((innerSL ℝ (X x)).integral_comp_comm
      (integrable_mpullback_apply I IG φ hφ hY_cd x)).symm
  have hjoint_int : Integrable (uncurry fun (x : M) (g : G) ↦
      inner ℝ (X x) (mpullback I I (φ g) Y x))
      ((TauCeti.riemannianVolume I M).prod (compactHaarMeasure G)) :=
    ((hX_cd.continuous.comp continuous_fst).inner_bundle
      ((contMDiff_mpullback_family I IG φ hφ hY_cd).continuous.comp continuous_swap)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [vectorFieldL2Inner_def]; simp_rw [hpt]; rw [integral_integral_swap hjoint_int]
  simp_rw [← vectorFieldL2Inner_def, hterm]; simp

/-- **Symmetric criticality for vector-field Dirichlet energy (compact Lie group action).**
On a compact boundaryless smooth Riemannian manifold, any $G$-invariant smooth vector field
critical for $F$ on $\Xi(M)^G$ is critical on all of $\Xi(M)$. -/
public theorem isVectorFieldEnergyCritical_of_isInvariant_compact
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : G →* TauCeti.Isom I M) (hφ : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ φ p.1 p.2))
    {X : Π x : M, TangentSpace I x} (hcrit : IsVectorFieldEnergyCriticalOnInvariant I φ X) :
    IsVectorFieldEnergyCritical I X := by
  obtain ⟨hX_cd, hX_inv, hX_ne, hX_var⟩ := hcrit; refine ⟨hX_cd, hX_ne, fun Y hY_cd ↦ ?_⟩
  rw [← vectorFieldDirichletInner_haarAverage I IG φ hφ hX_cd hX_inv hY_cd,
    ← vectorFieldL2Inner_haarAverage I IG φ hφ hX_cd hX_inv hY_cd]
  exact hX_var _ (contMDiff_haarAverageVectorField I IG φ hφ hY_cd)
    (isInvariantVectorField_haarAverage I IG φ hφ hY_cd)

end CompactLie

/-- **Symmetric criticality for vector-field Dirichlet energy (finite group action).**
Delegates directly to `Riemannian.isVectorFieldEnergyCritical_of_isInvariant`. -/
public theorem isVectorFieldEnergyCritical_of_isInvariant_finite
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [Group G] [Finite G] [Nonempty G] (φ : G →* TauCeti.Isom I M)
    {X : Π x : M, TangentSpace I x} (hcrit : IsVectorFieldEnergyCriticalOnInvariant I φ X) :
    IsVectorFieldEnergyCritical I X :=
  Riemannian.isVectorFieldEnergyCritical_of_isInvariant I φ hcrit

end SymmetricCriticality

/-! ### 4. Euler–Lagrange rough-Laplacian characterization -/

section RoughLaplacianEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma contMDiff_roughLaplacian_leviCivita
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun x ↦
      (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x)) := by
  classical
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  intro x₀; let e := trivializationAt E (TangentSpace I) x₀; let c := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let hb (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  obtain ⟨ρ, -, hρ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (e.open_baseSet.mem_nhds hx₀)
  have hdiag_cd (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent ∞
      (T% (fun y ↦ (leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) X y (hb i y) (hb i y))) x₀ := by
    let Ei : Π y : M, TangentSpace I y := (ρ : M → ℝ) • hb i
    have hEi_cd : CMDiff ∞ (T% Ei) := ρ.contMDiff.contMDiffOn.smul_section_of_tsupport
      e.open_baseSet hρ_supp (e.contMDiffOn_orthonormalBasis (I := I) (n := ∞) c i)
    have h1 := (leviCivitaConnection I M).contMDiff_apply hEi_cd hX
    have h3 := (leviCivitaConnection I M).contMDiff_apply hEi_cd hEi_cd
    refine (((leviCivitaConnection I M).contMDiff_apply hEi_cd h1).sub_section
      ((leviCivitaConnection I M).contMDiff_apply h3 hX) x₀).congr_of_eventuallyEq ?_
    filter_upwards [ρ.eventuallyEq_one.eventually_nhds] with y hy
    have hEiy : Ei y = hb i y := by simp [Ei, hy.self_of_nhds]
    refine TotalSpace.ext rfl (heq_of_eq ?_); dsimp only [Pi.sub_apply]
    rw [← hEiy, (leviCivitaConnection I M).secondCovariantDerivative_apply
      (leviCivitaConnection I M) hX y hEi_cd (Ei y)]
  have hsum_cd : ContMDiffAt I I.tangent ∞
      (T% (fun y ↦ -∑ i, (leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) X y (hb i y) (hb i y))) x₀ :=
    (ContMDiffAt.sum_section (fun i _ ↦ hdiag_cd i)).neg_section
  refine hsum_cd.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  rw [(leviCivitaConnection I M).roughLaplacian_eq_sum (leviCivitaConnection I M) X y
    (e.orthonormalBasis c ⟨y, hy⟩)]; simp only [hb, hy, dite_true]

/-- **Integration by parts for the rough Laplacian on a closed Riemannian manifold:**
$$\int_M \langle \nabla^* \nabla X, Y \rangle \, dV_g =
  \int_M \langle \nabla X, \nabla Y \rangle_{\mathrm{HS}} \, dV_g.$$ -/
public theorem vectorFieldL2Inner_roughLaplacian_eq_vectorFieldDirichletInner
    [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    vectorFieldL2Inner I
        ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X) Y =
      vectorFieldDirichletInner I X Y := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let Φ (x : M) : TangentSpace I x →L[ℝ] ℝ :=
    (innerSL ℝ (E := TangentSpace I x) (Y x)).comp ((leviCivitaConnection I M) X x)
  let W : Π x : M, TangentSpace I x := fun x ↦ Riemannian.Tensor.rieszDual (I := I) x (Φ x)
  have hW_inner (x : M) (v : TangentSpace I x) :
      inner ℝ (W x) v = inner ℝ ((leviCivitaConnection I M) X x v) (Y x) := by
    dsimp only [W, Φ]; rw [Riemannian.Tensor.inner_rieszDual]
    simp [innerSL_apply_apply, real_inner_comm]
  have hW_cd : CMDiff ∞ (T% W) := by
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
    intro x; let e := trivializationAt E (TangentSpace I) x
    let eh := e.continuousLinearMap (RingHom.id ℝ) e
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
    have hAX := contMDiffOn_leviCivitaConnection (I := I) (n := ∞) (m := ∞) (k := ∞)
      e.open_baseSet (by simp) (by simp) hX.contMDiffOn
    have hAX_loc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2) e.baseSet := by
      rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]; exact hAX
    have hΦ (j : Fin (Module.finrank ℝ E)) : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ Φ y (Riemannian.Tensor.chartLocalFrame (I := I) x j y)) x := by
      have hframe : ContMDiffAt I I.tangent ∞
          (T% (Riemannian.Tensor.chartLocalFrame (I := I) x j)) x :=
        (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
          (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))
      have hXframe : ContMDiffAt I I.tangent ∞
          (T% (fun y ↦ (leviCivitaConnection I M) X y
            (Riemannian.Tensor.chartLocalFrame (I := I) x j y))) x := by
        have htriv : ContMDiffAt I 𝓘(ℝ, E) ∞
            (fun y ↦ (e ⟨y, (leviCivitaConnection I M) X y
              (Riemannian.Tensor.chartLocalFrame (I := I) x j y)⟩).2) x := by
          have happ : ContMDiffAt I 𝓘(ℝ, E) ∞
              (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2
                (e ⟨y, Riemannian.Tensor.chartLocalFrame (I := I) x j y⟩).2) x :=
            (hAX_loc.contMDiffAt (e.open_baseSet.mem_nhds hx)).clm_apply
              ((Bundle.contMDiffAt_section_iff x).mp hframe)
          refine happ.congr_of_eventuallyEq ?_
          filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
          simp [eh, Bundle.Trivialization.continuousLinearMap_apply,
            e.continuousLinearMapAt_apply_of_mem ℝ hy, e.symmL_apply hy, e.symm_apply_apply_mk hy]
        exact (Bundle.contMDiffAt_section_iff x).mpr htriv
      have hinner := ContMDiffAt.inner_bundle (IB := I) (F := E)
        (E := fun y : M ↦ TangentSpace I y) (b := _root_.id) hXframe (hY x)
      refine hinner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [Φ, innerSL_apply_apply, real_inner_comm]
    exact Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x) hΦ
  have hdiv_pt (x : M) : divergence I W x =
      tensorInner ((leviCivitaConnection I M) X x).toLinearMap
        ((leviCivitaConnection I M) Y x).toLinearMap -
      inner ℝ ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x) (Y x) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have htr : divergence I W x = ∑ i, inner ℝ ((leviCivitaConnection I M) W x (b i)) (b i) := by
      rw [divergence_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b.repr_apply_apply, real_inner_comm]
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ ((leviCivitaConnection I M) W x (b i)) (b i) =
          inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative
            (leviCivitaConnection I M) X x (b i) (b i)) (Y x) +
          inner ℝ ((leviCivitaConnection I M) X x (b i))
            ((leviCivitaConnection I M) Y x (b i)) := by
      obtain ⟨Ei, hEi, hEix⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
      have hEi_md : MDiffAt (T% Ei) x := hEi.mdifferentiableAt (by simp)
      have hm1 := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (x := x) Ei (σ := W) (τ := Ei) (hW_cd.mdifferentiableAt (by simp)) hEi_md
      have hm2 := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (x := x) Ei (σ := fun y ↦ (leviCivitaConnection I M) X y (Ei y)) (τ := Y)
        (((leviCivitaConnection I M).contMDiff_apply hEi hX).mdifferentiableAt (by simp))
        (hY.mdifferentiableAt (by simp)); dsimp only at hm1 hm2
      have heq_fn : (fun y ↦ inner ℝ (W y) (Ei y)) =
          fun y ↦ inner ℝ ((leviCivitaConnection I M) X y (Ei y)) (Y y) :=
        funext fun y ↦ hW_inner y (Ei y); rw [heq_fn] at hm1
      have h2nd := (leviCivitaConnection I M).secondCovariantDerivative_apply
        (leviCivitaConnection I M) hX x hEi (Ei x)
      have hcancel : inner ℝ (W x) ((leviCivitaConnection I M) Ei x (Ei x)) =
          inner ℝ ((leviCivitaConnection I M) X x ((leviCivitaConnection I M) Ei x (Ei x))) (Y x) :=
        hW_inner x _
      rw [sub_eq_iff_eq_add.mp h2nd.symm, inner_add_left] at hm2
      rw [hEix] at hm1 hm2 hcancel; linarith
    have hRL : inner ℝ ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x)
        (Y x) = -∑ i, inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) X x (b i) (b i)) (Y x) := by
      rw [(leviCivitaConnection I M).roughLaplacian_eq_sum (leviCivitaConnection I M) X x b,
        inner_neg_left, sum_inner]
    have hTI : tensorInner ((leviCivitaConnection I M) X x).toLinearMap
        ((leviCivitaConnection I M) Y x).toLinearMap =
        ∑ i, inner ℝ ((leviCivitaConnection I M) X x (b i))
          ((leviCivitaConnection I M) Y x (b i)) := by
      rw [tensorInner_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← b.sum_inner_mul_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; exact real_inner_comm (b j) ((leviCivitaConnection I M) Y x (b i))
    rw [htr]; simp_rw [hterm]; rw [Finset.sum_add_distrib, hRL, hTI]; ring
  have hzero := TauCeti.Manifold.integral_divergence_eq_zero (hW_cd.of_le (by simp))
    (HasCompactSupport.of_compactSpace _)
  have hL_cont : Continuous (fun x ↦
      inner ℝ ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x) (Y x)) :=
    (contMDiff_roughLaplacian_leviCivita I hX).continuous.inner_bundle hY.continuous
  have hL_int := hL_cont.integrable_of_hasCompactSupport
    (μ := TauCeti.riemannianVolume I M) (HasCompactSupport.of_compactSpace _)
  have hD_int : Integrable (fun x ↦ tensorInner ((leviCivitaConnection I M) X x).toLinearMap
      ((leviCivitaConnection I M) Y x).toLinearMap) (TauCeti.riemannianVolume I M) :=
    (((contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (hW_cd.of_le (by simp))).continuous.add hL_cont).congr fun x ↦ by
        dsimp only [Pi.add_apply]; linarith [hdiv_pt x]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hdiv_pt] at hzero; rw [integral_sub hD_int hL_int] at hzero
  rw [vectorFieldL2Inner_def, vectorFieldDirichletInner_def]; linarith
/-- **Strong-form Euler–Lagrange equation for critical vector fields:**
Every critical vector field `X` of the Dirichlet energy functional `vectorFieldEnergy` on a
compact boundaryless smooth Riemannian manifold is an eigenfield of the rough Laplacian
$\nabla^* \nabla$ with eigenvalue $F(X)$: $\nabla^* \nabla X = F(X) X$. -/
public theorem roughLaplacian_eq_vectorFieldEnergy_smul_of_isVectorFieldEnergyCritical
    [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} (hcrit : IsVectorFieldEnergyCritical I X) :
    ∀ x : M, (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x =
      vectorFieldEnergy I X • X x := by
  obtain ⟨hX_cd, _, hX_var⟩ := hcrit; let lam := vectorFieldEnergy I X
  let R : Π x : M, TangentSpace I x :=
    fun x ↦ (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x - lam • X x
  have hRL_cd := contMDiff_roughLaplacian_leviCivita I hX_cd
  have hR_cd : CMDiff ∞ (T% R) :=
    hRL_cd.sub_section ((contMDiff_const (c := lam)).smul_section hX_cd)
  have hint_ir {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) :
      Integrable (fun x ↦ inner ℝ (Z x) (R x)) (TauCeti.riemannianVolume I M) :=
    (hZ.continuous.inner_bundle hR_cd.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR_norm_zero : ∫ x, ‖R x‖ ^ 2 ∂TauCeti.riemannianVolume I M = 0 := by
    have hvar := hX_var R hR_cd
    rw [← vectorFieldL2Inner_roughLaplacian_eq_vectorFieldDirichletInner I hX_cd hR_cd] at hvar
    have hpt (x : M) : ‖R x‖ ^ 2 = inner ℝ ((leviCivitaConnection I M).roughLaplacian
        (leviCivitaConnection I M) X x) (R x) - lam * inner ℝ (X x) (R x) := by
      dsimp only [R]; rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left]
    simp_rw [hpt]; rw [integral_sub (hint_ir hRL_cd) ((hint_ir hX_cd).const_mul lam),
      integral_const_mul]
    rw [vectorFieldL2Inner_def, vectorFieldL2Inner_def] at hvar; dsimp only [lam]; linarith
  have hR_sq_cont : Continuous (fun x : M ↦ ‖R x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hR_cd.continuous.inner_bundle hR_cd.continuous
  have := TauCeti.isOpenPosMeasure_riemannianVolume (I := I) (M := M); intro x; by_contra hRx
  have hpos : 0 < ∫ y, ‖R y‖ ^ 2 ∂TauCeti.riemannianVolume I M :=
    hR_sq_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hRx)))
  linarith
end RoughLaplacianEulerLagrange
end Papers.arxiv_2504_18975
end
