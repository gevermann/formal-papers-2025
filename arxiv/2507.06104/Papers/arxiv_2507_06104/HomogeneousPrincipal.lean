module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Topology.VectorBundle.Orientation.OrientedFrame
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Isometry

/-!
# Homogeneous Spaces, Principal Connections, and Wang's Theorem

Formalizes the principal-bundle, reductive-homogeneous-space, and Wang-theorem machinery from
Section 2 of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin connections on
three-dimensional homogeneous spaces"* (`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `PrincipalConnection`, `PrincipalConnection.pullbackOfEquivariant`,
  `PrincipalConnection.IsInvariant`: smooth Lie-algebra-valued principal connection `1`-forms,
  equivariant pullbacks, and `G`-invariance.
* `EquivariantPrincipalAction`, `EquivariantPrincipalAction.isotropyHom`,
  `orientedFrame_isotropy_conjugation`: smooth lifted `G`-actions on principal `K`-bundles,
  isotropy homomorphisms `H →* K`, and oriented frame conjugation
  `u₀⁻¹ ∘ d_o L_h ∘ u₀ ∈ specialOrthogonalGroup V`.
* `ReductiveHomogeneousSpace`, `exists_local_section_of_isSubmersion`,
  `exists_totalSpace_local_section`: reductive homogeneous spaces `g = h ⊕ m` and smooth local
  sections on the base and total space.
* `IsWangMap`, `wangSubmodule`, `wangToLinearMap`, `wangOfLinearMap`, `wangEquiv`,
  `wangCanonicalConnection`, `wangAddTorsor`: Wang's bijection between `G`-invariant principal
  connections and `Ad_H`-equivariant linear maps `m →ₗ[ℝ] k`, together with the resulting affine
  space structure modeled on `wangSubmodule`.

## Source correspondence

`arXiv:2507.06104v1`, Section 2 (`paper.tex`, lines 118–143 and
185–188): Riemannian homogeneous spaces, linear isotropy representation `λ`, lifted bundle action
`L̃`, oriented frame isotropy conjugation, Wang's theorem, and the affine space `𝒜^G` modeled on
the vector space of `Ad_H`-equivariant maps.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Bundle Function MulOpposite Set Topology TauCeti
open scoped ContDiff Manifold

section ConnectionForms

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) (K : Type*) [Group K] [TopologicalSpace K]
  [ChartedSpace HK K] [LieGroup IK ∞ K]

/-- Continuous linear equivalence identifying `EK` with `GroupLieAlgebra IK K` at `1 : K`. -/
def modelToLieAlgebra : EK ≃L[ℝ] GroupLieAlgebra IK K :=
  show EK ≃L[ℝ] GroupLieAlgebra IK K from ContinuousLinearEquiv.refl ℝ EK

private theorem mapSmoothOneForm_smooth {EN HN N F₁ F₂ : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN 1 N] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂) (φ : SmoothForm IN N F₁ 1) :
    ContMDiff IN (IN.prod 𝓘(ℝ, EN →L[ℝ] F₂)) ∞
      (fun z ↦ TotalSpace.mk' (EN →L[ℝ] F₂)
        (E := fun y : N ↦ TangentSpace IN y →L[ℝ] F₂) z
        (L.comp (SmoothForm.degreeOneEquiv φ z))) :=
  fun z₀ ↦ by
    have hs := (SmoothForm.degreeOneEquiv φ).contMDiff z₀
    rw [contMDiffAt_hom_bundle] at hs ⊢
    refine ⟨hs.1,
      (((ContinuousLinearMap.compL ℝ EN F₁ F₂ L).contDiff (n := ∞)).comp_contMDiffAt
        hs.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)⟩
    ext v; simp [ContinuousLinearMap.inCoordinates]

private def mapSmoothOneForm {EN HN N F₁ F₂ : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN 1 N] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂) (φ : SmoothForm IN N F₁ 1) : SmoothForm IN N F₂ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨_, mapSmoothOneForm_smooth L φ⟩

private theorem degreeOneEquiv_mapSmoothOneForm {EN HN N F₁ F₂ : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN 1 N] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂) (φ : SmoothForm IN N F₁ 1) (z : N) (v : TangentSpace IN z) :
    SmoothForm.degreeOneEquiv (mapSmoothOneForm L φ) z v = L (SmoothForm.degreeOneEquiv φ z v) := by
  rw [mapSmoothOneForm, LinearEquiv.apply_symm_apply]; rfl

end ConnectionForms

section PrincipalConnectionDef

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [ContMDiffFiberBundle ∞ K P IB IK]

variable (IB IK K P) in
/-- Smooth `GroupLieAlgebra IK K`-valued principal connection `1`-form on `P`. -/
structure PrincipalConnection where
  /-- Underlying smooth `1`-form on `ManifoldTotalSpace K P` with values in `EK`. -/
  form : SmoothForm (IB.prod IK) (ManifoldTotalSpace K P) EK 1
  /-- Reproduction of right fundamental vertical vector fields. -/
  apply_rightFundamentalVectorField' :
    ∀ (x : ManifoldTotalSpace K P) (ξ : GroupLieAlgebra IK K),
      modelToLieAlgebra IK K (SmoothForm.degreeOneEquiv form x
        (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x)) = ξ
  /-- Right `K`-equivariance `R_k^* θ = Ad(k⁻¹) ∘ θ`. -/
  equivariant' :
    ∀ (k : K) (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x),
      modelToLieAlgebra IK K (SmoothForm.degreeOneEquiv form (op k • x)
        (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v)) =
        TauCeti.Lie.adjointContinuousLinearMap (I := IK) k⁻¹
          (modelToLieAlgebra IK K (SmoothForm.degreeOneEquiv form x v))

instance instCoeFunPrincipalConnection : CoeFun (PrincipalConnection IB IK K P)
    (fun _ ↦ ∀ x : ManifoldTotalSpace K P,
      TangentSpace (IB.prod IK) x →L[ℝ] GroupLieAlgebra IK K) where
  coe θ x :=
    (modelToLieAlgebra IK K).toContinuousLinearMap.comp (SmoothForm.degreeOneEquiv θ.form x)

theorem PrincipalConnection.apply_def (θ : PrincipalConnection IB IK K P)
    (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x) :
    θ x v = modelToLieAlgebra IK K (SmoothForm.degreeOneEquiv θ.form x v) := by rfl

@[grind =]
theorem PrincipalConnection.apply_rightFundamentalVectorField (θ : PrincipalConnection IB IK K P)
    (x : ManifoldTotalSpace K P) (ξ : GroupLieAlgebra IK K) :
    θ x (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x) = ξ :=
  θ.apply_rightFundamentalVectorField' x ξ

@[grind =]
theorem PrincipalConnection.equivariant (θ : PrincipalConnection IB IK K P)
    (k : K) (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x) :
    θ (op k • x) (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v) =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) k⁻¹ (θ x v) := θ.equivariant' k x v

@[ext]
theorem PrincipalConnection.ext {θ₁ θ₂ : PrincipalConnection IB IK K P}
    (h : ∀ (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x), θ₁ x v = θ₂ x v) :
    θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr 1; apply SmoothForm.degreeOneEquiv.injective; ext x v
  exact (modelToLieAlgebra IK K).injective (h x v)

private theorem conn_congr (θ : PrincipalConnection IB IK K P)
    {z₁ z₂ : ManifoldTotalSpace K P} (hz : z₁ = z₂)
    {u₁ : TangentSpace (IB.prod IK) z₁} {u₂ : TangentSpace (IB.prod IK) z₂}
    (hu : (u₁ : EB × EK) = (u₂ : EB × EK)) : θ z₁ u₁ = θ z₂ u₂ := by
  subst hz; exact congrArg _ hu

private theorem conn_comp {EN HN N EJ HJ J : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [TopologicalSpace HJ] {IJ : ModelWithCorners ℝ EJ HJ}
    [TopologicalSpace J] [ChartedSpace HJ J] (θ : PrincipalConnection IB IK K P)
    {g : J → ManifoldTotalSpace K P} {f : N → J} {z : N}
    (hg : MDifferentiableAt IJ (IB.prod IK) g (f z)) (hf : MDifferentiableAt IN IJ f z)
    (u : TangentSpace IN z) :
    θ (g (f z)) (mfderiv IN (IB.prod IK) (g ∘ f) z u) =
      θ (g (f z)) (mfderiv IJ (IB.prod IK) g (f z) (mfderiv IN IJ f z u)) := by
  rw [mfderiv_comp z hg hf]; rfl

section PullbackConnection

variable [PrincipalBundle K P]
  {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [TopologicalSpace HK₁]
  {IK₁ : ModelWithCorners ℝ EK₁ HK₁} [Group K₁] [TopologicalSpace K₁] [ChartedSpace HK₁ K₁]
  [LieGroup IK₁ ∞ K₁] {P₁ : M → Type*} [TopologicalSpace (TotalSpace K₁ P₁)]
  [∀ b, TopologicalSpace (P₁ b)] [FiberBundle K₁ P₁] [∀ b, MulAction K₁ᵐᵒᵖ (P₁ b)]
  [PrincipalBundle K₁ P₁] [ContMDiffFiberBundle ∞ K₁ P₁ IB IK₁]

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK]
  [ContMDiffFiberBundle ∞ K₁ P₁ IB IK₁] in
/-- Pushforward of a right fundamental vector field along a `ρ`-equivariant smooth bundle map. -/
theorem mfderiv_equivariant_rightFundamentalVectorField {ρ : K₁ →* K} (hρ : ContMDiff IK₁ IK ∞ ρ)
    {F : ManifoldTotalSpace K₁ P₁ → ManifoldTotalSpace K P}
    (hF : ContMDiff (IB.prod IK₁) (IB.prod IK) ∞ F)
    (hsmul : ∀ (k₁ : K₁) (x : ManifoldTotalSpace K₁ P₁), F (op k₁ • x) = op (ρ k₁) • F x)
    (x : ManifoldTotalSpace K₁ P₁) (ξ : GroupLieAlgebra IK₁ K₁) :
    mfderiv (IB.prod IK₁) (IB.prod IK) F x
        (TauCeti.rightFundamentalVectorField (IB.prod IK₁) ξ x) =
      TauCeti.rightFundamentalVectorField (IB.prod IK) (ρ.groupLieAlgebraMap IK₁ IK ξ) (F x) := by
  have h1 := mfderiv_comp_apply_of_eq (1 : K₁) (hF.mdifferentiable (by simp) x)
    (PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IK₁) (n := ∞) (by simp) x 1)
    (one_smul _ x) ξ
  have h2 := mfderiv_comp_apply_of_eq (1 : K₁)
    (PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IK) (n := ∞) (by simp) (F x) 1)
    (hρ.mdifferentiable (by simp) 1) (map_one ρ) ξ
  have hfeq : F ∘ (fun k₁ : K₁ ↦ op k₁ • x) = (fun k : K ↦ op k • F x) ∘ ρ :=
    funext fun k₁ ↦ hsmul k₁ x
  rw [hfeq, h2, ← MonoidHom.groupLieAlgebraMap_apply,
    ← TauCeti.rightFundamentalVectorField_apply,
    ← TauCeti.rightFundamentalVectorField_apply] at h1
  exact h1.symm

/-- Pullback `dρ⁻¹ ∘ F^* θ` of a principal connection along an equivariant smooth bundle map `F`. -/
def PrincipalConnection.pullbackOfEquivariant (θ : PrincipalConnection IB IK K P)
    (ρ : K₁ →* K) (hρ : ContMDiff IK₁ IK ∞ ρ)
    (dρ : GroupLieAlgebra IK₁ K₁ ≃L[ℝ] GroupLieAlgebra IK K)
    (hdρ : ∀ ξ, dρ ξ = ρ.groupLieAlgebraMap IK₁ IK ξ)
    (F : ManifoldTotalSpace K₁ P₁ → ManifoldTotalSpace K P)
    (hF : ContMDiff (IB.prod IK₁) (IB.prod IK) ∞ F)
    (hsmul : ∀ (k₁ : K₁) (x : ManifoldTotalSpace K₁ P₁), F (op k₁ • x) = op (ρ k₁) • F x) :
    PrincipalConnection IB IK₁ K₁ P₁ where
  form := mapSmoothOneForm ((modelToLieAlgebra IK₁ K₁).symm.toContinuousLinearMap.comp
    (dρ.symm.toContinuousLinearMap.comp (modelToLieAlgebra IK K).toContinuousLinearMap))
    (SmoothForm.mpullback F hF θ.form)
  apply_rightFundamentalVectorField' x ξ := by
    rw [degreeOneEquiv_mapSmoothOneForm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_apply,
      ← SmoothForm.degreeOneEquiv_apply_apply, ← PrincipalConnection.apply_def,
      mfderiv_equivariant_rightFundamentalVectorField hρ hF hsmul, ← hdρ,
      θ.apply_rightFundamentalVectorField, ContinuousLinearEquiv.symm_apply_apply]
  equivariant' k₁ x v := by
    rw [degreeOneEquiv_mapSmoothOneForm, degreeOneEquiv_mapSmoothOneForm,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_apply,
      ← SmoothForm.degreeOneEquiv_apply_apply, ← PrincipalConnection.apply_def,
      SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_apply,
      ← SmoothForm.degreeOneEquiv_apply_apply, ← PrincipalConnection.apply_def]
    have hc : θ (F (op k₁ • x))
          (mfderiv (IB.prod IK₁) (IB.prod IK) (F ∘ fun y ↦ op k₁ • y) x v) =
        θ (op (ρ k₁) • F x)
          (mfderiv (IB.prod IK₁) (IB.prod IK) ((fun y ↦ op (ρ k₁) • y) ∘ F) x v) :=
      congrArg (fun g : ManifoldTotalSpace K₁ P₁ → ManifoldTotalSpace K P ↦
        θ (g x) (mfderiv (IB.prod IK₁) (IB.prod IK) g x v)) (funext (hsmul k₁))
    have hRk₁ := (contMDiff_const_smul (I := IB.prod IK₁) (n := ∞) (op k₁)).mdifferentiable
      (by simp) x
    have hRk₂ := (contMDiff_const_smul (I := IB.prod IK) (n := ∞) (op (ρ k₁))).mdifferentiable
      (by simp) (F x)
    rw [← conn_comp θ (hF.mdifferentiable (by simp) _) hRk₁, hc,
      conn_comp θ hRk₂ (hF.mdifferentiable (by simp) x), θ.equivariant]
    apply dρ.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hdρ,
      MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap, map_inv, ← hdρ,
      ContinuousLinearEquiv.apply_symm_apply]

@[grind =]
theorem PrincipalConnection.pullbackOfEquivariant_apply (θ : PrincipalConnection IB IK K P)
    (ρ : K₁ →* K) (hρ : ContMDiff IK₁ IK ∞ ρ)
    (dρ : GroupLieAlgebra IK₁ K₁ ≃L[ℝ] GroupLieAlgebra IK K)
    (hdρ : ∀ ξ, dρ ξ = ρ.groupLieAlgebraMap IK₁ IK ξ)
    (F : ManifoldTotalSpace K₁ P₁ → ManifoldTotalSpace K P)
    (hF : ContMDiff (IB.prod IK₁) (IB.prod IK) ∞ F)
    (hsmul : ∀ (k₁ : K₁) (x : ManifoldTotalSpace K₁ P₁), F (op k₁ • x) = op (ρ k₁) • F x)
    (x : ManifoldTotalSpace K₁ P₁) (v : TangentSpace (IB.prod IK₁) x) :
    θ.pullbackOfEquivariant ρ hρ dρ hdρ F hF hsmul x v =
      dρ.symm (θ (F x) (mfderiv (IB.prod IK₁) (IB.prod IK) F x v)) := by
  rw [PrincipalConnection.apply_def, PrincipalConnection.pullbackOfEquivariant,
    degreeOneEquiv_mapSmoothOneForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_apply,
    ← SmoothForm.degreeOneEquiv_apply_apply, ← PrincipalConnection.apply_def]

end PullbackConnection

end PrincipalConnectionDef

section EquivariantAction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [MulAction G M]

variable (IG IB IK G K P) in
/-- Smooth left `G`-action on `P → M` by right-`K`-equivariant bundle diffeomorphisms. -/
structure EquivariantPrincipalAction where
  /-- Group homomorphism into smooth diffeomorphisms of `ManifoldTotalSpace K P`. -/
  Ltilde : G →* (ManifoldTotalSpace K P ≃ₘ⟮IB.prod IK, IB.prod IK⟯ ManifoldTotalSpace K P)
  /-- Joint smoothness of `(g, x) ↦ Ltilde g x`. -/
  contMDiff_Ltilde : ContMDiff (IG.prod (IB.prod IK)) (IB.prod IK) ∞
    (fun q : G × ManifoldTotalSpace K P ↦ Ltilde q.1 q.2)
  /-- Base projection equivariance covering `g • ·`. -/
  proj_Ltilde : ∀ (g : G) (x : ManifoldTotalSpace K P),
    ((ManifoldTotalSpace.homeomorph K P).symm (Ltilde g x)).proj =
      g • ((ManifoldTotalSpace.homeomorph K P).symm x).proj
  /-- Right `K`-equivariance of `Ltilde g`. -/
  Ltilde_op_smul : ∀ (g : G) (k : K) (x : ManifoldTotalSpace K P),
    Ltilde g (op k • x) = op k • Ltilde g x

namespace EquivariantPrincipalAction

variable (A : EquivariantPrincipalAction IG IB IK G K P)

section LtildeBasic

theorem Ltilde_one_apply (x : ManifoldTotalSpace K P) : A.Ltilde 1 x = x := by
  rw [map_one, Diffeomorph.one_apply]

theorem Ltilde_mul_apply (g₁ g₂ : G) (x : ManifoldTotalSpace K P) :
    A.Ltilde (g₁ * g₂) x = A.Ltilde g₁ (A.Ltilde g₂ x) := by
  rw [map_mul, Diffeomorph.mul_apply]

theorem Ltilde_inv_apply_Ltilde (g : G) (x : ManifoldTotalSpace K P) :
    A.Ltilde g⁻¹ (A.Ltilde g x) = x := by
  rw [← A.Ltilde_mul_apply, inv_mul_cancel, A.Ltilde_one_apply]

theorem Ltilde_apply_Ltilde_inv (g : G) (x : ManifoldTotalSpace K P) :
    A.Ltilde g (A.Ltilde g⁻¹ x) = x := by
  rw [← A.Ltilde_mul_apply, mul_inv_cancel, A.Ltilde_one_apply]

end LtildeBasic

section Isotropy

variable [PrincipalBundle K P]

/-- Unique element of `K` describing the action of `h ∈ stabilizer G o` on `⟨o, p₀⟩`. -/
theorem existsUnique_isotropy_smul (o : M) (p₀ : P o) (h : MulAction.stabilizer G o) :
    ∃! k : K, A.Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      ManifoldTotalSpace.homeomorph K P ⟨o, op k • p₀⟩ := by
  obtain ⟨⟨b, q⟩, hbq⟩ := (ManifoldTotalSpace.homeomorph K P).surjective
    (A.Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩))
  have hb : b = o := by
    have hp := A.proj_Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)
    rw [← hbq, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hp
    exact hp.trans h.2
  subst hb
  refine ⟨PrincipalBundle.division K p₀ q, ?_, fun k hk ↦ ?_⟩
  · dsimp only; rw [PrincipalBundle.smul_division, hbq]
  · have hq : q = op k • p₀ := by
      simpa using (ManifoldTotalSpace.homeomorph K P).injective (hbq.trans hk)
    exact (PrincipalBundle.division_eq_iff.mpr hq.symm).symm

private def isotropyElem (o : M) (p₀ : P o) (h : MulAction.stabilizer G o) : K :=
  (A.existsUnique_isotropy_smul o p₀ h).choose

private theorem isotropyElem_spec (o : M) (p₀ : P o) (h : MulAction.stabilizer G o) :
    A.Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      ManifoldTotalSpace.homeomorph K P ⟨o, op (A.isotropyElem o p₀ h) • p₀⟩ :=
  (A.existsUnique_isotropy_smul o p₀ h).choose_spec.1

/-- The isotropy homomorphism `λ : stabilizer G o →* K` characterized by
`Ltilde h ⟨o, p₀⟩ = ⟨o, op (isotropyHom o p₀ h) • p₀⟩`. -/
def isotropyHom (o : M) (p₀ : P o) : MulAction.stabilizer G o →* K where
  toFun := A.isotropyElem o p₀
  map_one' :=
    (A.existsUnique_isotropy_smul o p₀ 1).unique (A.isotropyElem_spec o p₀ 1) (by simp)
  map_mul' h₁ h₂ := (A.existsUnique_isotropy_smul o p₀ (h₁ * h₂)).unique
    (A.isotropyElem_spec o p₀ (h₁ * h₂)) (by
      change A.Ltilde (h₁.1 * h₂.1) _ = _
      rw [A.Ltilde_mul_apply, A.isotropyElem_spec o p₀ h₂,
        ← ManifoldTotalSpace.smul_homeomorph (F := K) (E := P) _ (⟨o, p₀⟩ : TotalSpace K P),
        A.Ltilde_op_smul, A.isotropyElem_spec o p₀ h₁,
        ← ManifoldTotalSpace.smul_homeomorph (F := K) (E := P) _ (⟨o, p₀⟩ : TotalSpace K P),
        smul_smul, ← op_mul, ManifoldTotalSpace.smul_homeomorph])

@[simp, grind =]
theorem Ltilde_homeomorph_basepoint (o : M) (p₀ : P o) (h : MulAction.stabilizer G o) :
    A.Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      ManifoldTotalSpace.homeomorph K P ⟨o, op (A.isotropyHom o p₀ h) • p₀⟩ :=
  A.isotropyElem_spec o p₀ h

theorem Ltilde_basepoint_eq_op_smul (o : M) (p₀ : P o) (h : MulAction.stabilizer G o) :
    A.Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      op (A.isotropyHom o p₀ h) • ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩ := by
  rw [A.Ltilde_homeomorph_basepoint, ManifoldTotalSpace.smul_homeomorph]

theorem isotropyHom_eq_iff (o : M) (p₀ : P o) (h : MulAction.stabilizer G o) (k : K) :
    A.isotropyHom o p₀ h = k ↔
      A.Ltilde h.1 (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
        ManifoldTotalSpace.homeomorph K P ⟨o, op k • p₀⟩ :=
  ⟨fun hk ↦ hk ▸ A.Ltilde_homeomorph_basepoint o p₀ h, fun hk ↦
    (A.existsUnique_isotropy_smul o p₀ h).unique (A.isotropyElem_spec o p₀ h) hk⟩

end Isotropy

end EquivariantPrincipalAction

end EquivariantAction

/-- Fixing an oriented orthonormal frame `u₀` over `o`, an orientation-preserving linear isometry
representing `d_o L_h` conjugates to `u₀⁻¹ ∘ d_o L_h ∘ u₀ ∈ specialOrthogonalGroup V`. -/
theorem orientedFrame_isotropy_conjugation {EB HB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {G M : Type*} [Group G] [TopologicalSpace M] [ChartedSpace HB M] [MulAction G M]
    {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace EB E)] [FiberBundle EB E] [VectorBundle ℝ EB E]
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ V)
    (s : VectorBundleOrientation EB E ι) (o₀ : _root_.Orientation ℝ V ι)
    (u₀ : OrthonormalFrameBundle ℝ EB E V) (hu₀ : u₀ ∈ OrthonormalFrameBundle.orientedFrames s o₀)
    (eT : E u₀.proj ≃ₗ[ℝ] TangentSpace IB u₀.proj) (h : MulAction.stabilizer G u₀.proj)
    (hd : ∀ g ∈ MulAction.stabilizer G u₀.proj, MDifferentiableAt IB IB (fun y : M ↦ g • y) u₀.proj)
    (dL : E u₀.proj ≃ₗᵢ[ℝ] E u₀.proj)
    (hdL : ∀ w, eT (dL w) = TauCeti.tangentRepresentation hd h (eT w))
    (horient : _root_.Orientation.map ι dL.toLinearEquiv (s u₀.proj) = s u₀.proj) :
    ∃ k ∈ TauCeti.specialOrthogonalGroup V, op k • u₀ = ⟨u₀.proj, u₀.frame.trans dL⟩ ∧
      ∀ v : V, (k : V →L[ℝ] V) v =
        u₀.frame.symm (eT.symm (TauCeti.tangentRepresentation hd h (eT (u₀.frame v)))) := by
  let k : unitary (V →L[ℝ] V) :=
    Unitary.linearIsometryEquiv.symm ((u₀.frame.trans dL).trans u₀.frame.symm)
  have hsmul : op k • u₀ = ⟨u₀.proj, u₀.frame.trans dL⟩ := by
    cases u₀ with | mk b φ =>
      rw [show (op k • ⟨b, φ⟩ : OrthonormalFrameBundle ℝ EB E V) =
        ⟨b, (op k • ⟨b, φ⟩ : OrthonormalFrameBundle ℝ EB E V).frame⟩ from rfl,
        OrthonormalFrameBundle.mk_eq_mk_iff]
      ext v; simp [k, OrthonormalFrameBundle.frame_smul_apply]
  have hmem : (⟨u₀.proj, u₀.frame.trans dL⟩ : OrthonormalFrameBundle ℝ EB E V) ∈
      OrthonormalFrameBundle.orientedFrames s o₀ := by
    rw [OrthonormalFrameBundle.mem_orientedFrames_iff] at hu₀ ⊢
    change _root_.Orientation.map ι (u₀.frame.toLinearEquiv.trans dL.toLinearEquiv) o₀ = s u₀.proj
    rw [_root_.Orientation.map_trans, hu₀, horient]
  exact ⟨k, (OrthonormalFrameBundle.smul_mem_orientedFrames_iff hι hu₀).mp (hsmul.symm ▸ hmem),
    hsmul, fun v ↦ by rw [← hdL, LinearEquiv.symm_apply_apply]; simp [k]⟩

section InvarianceAndReductive

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [MulAction G M]

/-- A principal connection `θ` is `G`-invariant under `A` if `Ltilde_g^* θ = θ` for all `g : G`. -/
def PrincipalConnection.IsInvariant [IsManifold IB ∞ M] [LieGroup IK ∞ K]
    [ContMDiffFiberBundle ∞ K P IB IK] (A : EquivariantPrincipalAction IG IB IK G K P)
    (θ : PrincipalConnection IB IK K P) : Prop :=
  ∀ (g : G) (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x),
    θ (A.Ltilde g x) (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) = θ x v

@[simp, grind =]
theorem PrincipalConnection.isInvariant_iff [IsManifold IB ∞ M] [LieGroup IK ∞ K]
    [ContMDiffFiberBundle ∞ K P IB IK] (A : EquivariantPrincipalAction IG IB IK G K P)
    (θ : PrincipalConnection IB IK K P) :
    θ.IsInvariant A ↔ ∀ (g : G) (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x),
      θ (A.Ltilde g x) (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) = θ x v := Iff.rfl

variable (IG IB G M) in
/-- Reductive homogeneous space `(M, G)` centered at `o ∈ M` with `GroupLieAlgebra IG G = h ⊕ m`. -/
structure ReductiveHomogeneousSpace [LieGroup IG ∞ G] (o : M) where
  /-- Transitivity of the left `G`-action on `M`. -/
  trans : MulAction.IsPretransitive G M
  /-- Isotropy Lie subspace `h`. -/
  𝔥 : Submodule ℝ (GroupLieAlgebra IG G)
  /-- Reductive complement `m`. -/
  𝔪 : Submodule ℝ (GroupLieAlgebra IG G)
  /-- Direct-sum decomposition `GroupLieAlgebra IG G = h ⊕ m`. -/
  isCompl : IsCompl 𝔥 𝔪
  /-- Inclusion of `h` in the kernel of `d_1(g ↦ g • o)`. -/
  le_ker_orbit : 𝔥 ≤ LinearMap.ker (mfderiv IG IB (fun g : G ↦ g • o) 1).toLinearMap
  /-- Linear isomorphism `m ≃ₗ[ℝ] TangentSpace IB o` induced by `d_1(g ↦ g • o)`. -/
  orbitEquiv : 𝔪 ≃ₗ[ℝ] TangentSpace IB o
  /-- Compatibility of `orbitEquiv` with `mfderiv IG IB (fun g ↦ g • o) 1`. -/
  orbitEquiv_apply : ∀ v : 𝔪, orbitEquiv v = mfderiv IG IB (fun g : G ↦ g • o) 1 v.1
  /-- Adjoint invariance `Ad_H(m) ⊆ m`. -/
  ad_mem_m : ∀ (h : MulAction.stabilizer G o) (v : GroupLieAlgebra IG G),
    v ∈ 𝔪 → TauCeti.Lie.adjointContinuousLinearMap (I := IG) h.1 v ∈ 𝔪
  /-- Smooth local sections of `g ↦ g • o` around every point of `M`. -/
  exists_local_section : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ σ : M → G, ContMDiffOn IB IG ∞ σ U ∧ ∀ y ∈ U, σ y • o = y

end InvarianceAndReductive

section SubmersionSection

/-- Smooth local sections exist whenever `g ↦ g • o` is a `C^∞` submersion. -/
theorem exists_local_section_of_isSubmersion {EG HG : Type*} [NormedAddCommGroup EG]
    [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} {G M : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace HG G] [TopologicalSpace M] [ChartedSpace HB M] [MulAction G M]
    [MulAction.IsPretransitive G M]
    (o : M) (hsub : Manifold.IsSubmersion IG IB ∞ (fun g : G ↦ g • o)) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ σ : M → G, ContMDiffOn IB IG ∞ σ U ∧ ∀ y ∈ U, σ y • o = y := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G o x
  obtain ⟨U, hU, hgU, σ, -, hs, hsec⟩ := (hsub.isSubmersionAt g).exists_contMDiffOn_section
  exact ⟨U, hU, hgU, σ, hs, hsec⟩

end SubmersionSection

section Wang

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [ContMDiffFiberBundle ∞ K P IB IK]
  [PrincipalBundle K P] [MulAction G M]

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK] in
/-- Wang's `Ad_H`-equivariance condition `Λ (Ad_h v) = Ad_{λ(h)} (Λ v)`. -/
def IsWangMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) : Prop :=
  ∀ (h : MulAction.stabilizer G o) (v : R.𝔪),
    Λ ⟨TauCeti.Lie.adjointContinuousLinearMap (I := IG) h.1 v.1, R.ad_mem_m h v.1 v.2⟩ =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h) (Λ v)

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK] in
@[simp, grind =]
theorem isWangMap_iff {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) :
    IsWangMap R A p₀ Λ ↔ ∀ (h : MulAction.stabilizer G o) (v : R.𝔪),
      Λ ⟨TauCeti.Lie.adjointContinuousLinearMap (I := IG) h.1 v.1, R.ad_mem_m h v.1 v.2⟩ =
        TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h) (Λ v) := Iff.rfl

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK] in
/-- Submodule of `Ad_H`-equivariant Wang linear maps `R.m →ₗ[ℝ] GroupLieAlgebra IK K`. -/
def wangSubmodule {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    Submodule ℝ (R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) where
  carrier := {Λ | IsWangMap R A p₀ Λ}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' {Λ₁ Λ₂} h₁ h₂ h v := by
    change (Λ₁ + Λ₂) _ = _
    rw [LinearMap.add_apply, LinearMap.add_apply, h₁ h v, h₂ h v, map_add]
  smul_mem' c {Λ} hΛ h v := by
    change (c • Λ) _ = _
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hΛ h v, map_smul]

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK] in
@[simp, grind =]
theorem mem_wangSubmodule_iff {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) :
    Λ ∈ wangSubmodule R A p₀ ↔ IsWangMap R A p₀ Λ := Iff.rfl

omit [IsManifold IB ∞ M] in
/-- Smooth local section `(sg, sk)` of `(g, k) ↦ op k • Ltilde g ⟨o, p₀⟩` near any point `x`. -/
theorem exists_totalSpace_local_section {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (x : ManifoldTotalSpace K P) :
    ∃ V : Set (ManifoldTotalSpace K P), IsOpen V ∧ x ∈ V ∧
      ∃ (sg : ManifoldTotalSpace K P → G) (sk : ManifoldTotalSpace K P → K),
        ContMDiffOn (IB.prod IK) IG ∞ sg V ∧ ContMDiffOn (IB.prod IK) IK ∞ sk V ∧
        ∀ y ∈ V, op (sk y) • A.Ltilde (sg y) (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) = y := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let proj : ManifoldTotalSpace K P → M :=
    fun y ↦ ((ManifoldTotalSpace.homeomorph K P).symm y).proj
  have hproj : ContMDiff (IB.prod IK) IB ∞ proj := ManifoldTotalSpace.contMDiff_proj ∞ K P IB IK
  obtain ⟨U, hU, hxU, σ, hσ_smooth, hσ_sec⟩ := R.exists_local_section (proj x)
  let e := trivializationAt K P (proj x)
  let V : Set (ManifoldTotalSpace K P) := proj ⁻¹' (U ∩ e.baseSet)
  let sg : ManifoldTotalSpace K P → G := fun y ↦ σ (proj y)
  have hsg : ContMDiffOn (IB.prod IK) IG ∞ sg V :=
    hσ_smooth.comp hproj.contMDiffOn fun _ hy ↦ hy.1
  let Lmap : ManifoldTotalSpace K P → ManifoldTotalSpace K P := fun y ↦ A.Ltilde (sg y) x₀
  have hL : ContMDiffOn (IB.prod IK) (IB.prod IK) ∞ Lmap V :=
    A.contMDiff_Ltilde.comp_contMDiffOn (hsg.prodMk contMDiffOn_const)
  have hL_proj : ∀ y ∈ V, proj (Lmap y) = proj y := fun y hy ↦ by
    change ((ManifoldTotalSpace.homeomorph K P).symm (A.Ltilde (sg y) x₀)).proj = proj y
    rw [A.proj_Ltilde, Homeomorph.symm_apply_apply]; exact hσ_sec (proj y) hy.1
  let sk : ManifoldTotalSpace K P → K := fun y ↦
    (e ((ManifoldTotalSpace.homeomorph K P).symm (Lmap y))).2⁻¹ *
      (e ((ManifoldTotalSpace.homeomorph K P).symm y)).2
  have hsk : ContMDiffOn (IB.prod IK) IK ∞ sk V :=
    (ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp e hL fun y hy ↦ by
        dsimp only [proj] at hL_proj; rw [hL_proj y hy]; exact hy.2).inv.mul
      (ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp e contMDiffOn_id fun _ hy ↦ hy.2)
  refine ⟨V, (hU.inter e.open_baseSet).preimage hproj.continuous,
    ⟨hxU, mem_baseSet_trivializationAt K P (proj x)⟩, sg, sk, hsg, hsk, fun y hy ↦ ?_⟩
  apply (ManifoldTotalSpace.homeomorph K P).symm.injective
  rw [ManifoldTotalSpace.homeomorph_symm_smul]
  have hdiv : ∀ (u₁ u₂ : TotalSpace K P), u₁.proj = u₂.proj → u₂.proj ∈ e.baseSet →
      (⟨u₁.proj, op ((e u₁).2⁻¹ * (e u₂).2) • u₁.2⟩ : TotalSpace K P) = u₂ := by
    rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ rfl hb₂; dsimp only at hb₂ ⊢
    rw [← PrincipalBundle.division_eq_of_mem_baseSet hb₂ p₁ p₂, PrincipalBundle.smul_division]
  exact hdiv _ _ (hL_proj y hy) hy.2

omit [LieGroup IG ∞ G] [IsManifold IB ∞ M] [LieGroup IK ∞ K]
  [ContMDiffFiberBundle ∞ K P IB IK] in
private theorem orbit_smul_eq_iff {o : M} (A : EquivariantPrincipalAction IG IB IK G K P)
    (p₀ : P o) {g₁ g₂ : G} {k₁ k₂ : K} :
    op k₁ • A.Ltilde g₁ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      op k₂ • A.Ltilde g₂ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) ↔
      ∃ h : MulAction.stabilizer G o, g₂ = g₁ * h.1 ∧ k₂ = (A.isotropyHom o p₀ h)⁻¹ * k₁ := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  refine ⟨fun heq ↦ ?_, fun ⟨h, hg, hk⟩ ↦ ?_⟩
  · have hproj : g₁ • o = g₂ • o := by
      simpa only [ManifoldTotalSpace.homeomorph_symm_smul, A.proj_Ltilde, x₀,
        Homeomorph.symm_apply_apply] using
        congrArg (fun z ↦ ((ManifoldTotalSpace.homeomorph K P).symm z).proj) heq
    let h : MulAction.stabilizer G o :=
      ⟨g₁⁻¹ * g₂, MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, ← hproj, inv_smul_smul])⟩
    have hg₂ : g₂ = g₁ * h.1 := by simp [h]
    refine ⟨h, hg₂, ?_⟩
    rw [hg₂, A.Ltilde_mul_apply, A.Ltilde_basepoint_eq_op_smul, A.Ltilde_op_smul, smul_smul,
      ← op_mul] at heq
    obtain ⟨⟨b, q⟩, hbq⟩ := (ManifoldTotalSpace.homeomorph K P).surjective (A.Ltilde g₁ x₀)
    rw [← hbq, ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.smul_homeomorph] at heq
    have hq : op k₁ • q = op (A.isotropyHom o p₀ h * k₂) • q := by
      simpa using (ManifoldTotalSpace.homeomorph K P).injective heq
    rw [PrincipalBundle.smul_eq_smul_iff.mp hq, inv_mul_cancel_left]
  · rw [hg, hk, A.Ltilde_mul_apply, A.Ltilde_basepoint_eq_op_smul, A.Ltilde_op_smul, smul_smul,
      ← op_mul, mul_inv_cancel_left]

private def orbitLiftCLM {o : M} (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    GroupLieAlgebra IG G →L[ℝ] EB × EK :=
  show EG →L[ℝ] EB × EK from mfderiv IG (IB.prod IK)
    (fun g : G ↦ A.Ltilde g (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)) 1

/-- Forward map of Wang's theorem: evaluating a connection along lifted `R.m` orbit directions. -/
def wangToLinearMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (θ : PrincipalConnection IB IK K P) : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K :=
  (θ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)).toLinearMap.comp
    ((orbitLiftCLM A p₀).toLinearMap.comp R.𝔪.subtype)

omit [PrincipalBundle K P] in
@[simp, grind =]
theorem wangToLinearMap_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (θ : PrincipalConnection IB IK K P) (v : R.𝔪) :
    wangToLinearMap R A p₀ θ v = θ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)
      (mfderiv IG (IB.prod IK)
        (fun g : G ↦ A.Ltilde g (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)) 1 v.1 : EB × EK) := by
  rfl

/-- Every `G`-invariant principal connection induces an `Ad_H`-equivariant Wang map. -/
theorem isWangMap_wangToLinearMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {θ : PrincipalConnection IB IK K P} (hθ : θ.IsInvariant A) :
    IsWangMap R A p₀ (wangToLinearMap R A p₀ θ) := fun h v ↦ by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let ψ : G → ManifoldTotalSpace K P := fun g ↦ A.Ltilde g x₀
  have hψ : ∀ g, MDifferentiableAt IG (IB.prod IK) ψ g :=
    (A.contMDiff_Ltilde.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  let φ : G → G := TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) h.1
  have hφ := (TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) h.1).contMDiff.mdifferentiable
    one_ne_zero 1
  let Rk : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun y ↦ op (A.isotropyHom o p₀ h)⁻¹ • y
  have hf_eq : ψ ∘ φ = Rk ∘ (A.Ltilde h.1 ∘ ψ) := funext fun g ↦ by
    simp only [Function.comp_apply, ψ, φ, TauCeti.Lie.conjDiffeomorph_apply, Rk]
    have hinv : A.Ltilde h.1⁻¹ x₀ = op (A.isotropyHom o p₀ h)⁻¹ • x₀ := by
      rw [← map_inv (A.isotropyHom o p₀)]; exact A.Ltilde_basepoint_eq_op_smul o p₀ h⁻¹
    rw [A.Ltilde_mul_apply, A.Ltilde_mul_apply, hinv, A.Ltilde_op_smul, A.Ltilde_op_smul]
  have hc := congrArg (fun f : G → ManifoldTotalSpace K P ↦
    θ (f 1) (mfderiv IG (IB.prod IK) f 1 v.1)) hf_eq
  dsimp only [Function.comp_apply] at hc
  have hRk : MDifferentiableAt (IB.prod IK) (IB.prod IK) Rk (A.Ltilde h.1 (ψ 1)) :=
    (contMDiff_const_smul (I := IB.prod IK) (n := ∞)
      (op (A.isotropyHom o p₀ h)⁻¹)).mdifferentiable (by simp) (A.Ltilde h.1 (ψ 1))
  have hLh := (A.Ltilde h.1).contMDiff.mdifferentiable (by simp) (ψ 1)
  have hlhs : θ (ψ (φ 1)) (mfderiv IG (IB.prod IK) (ψ ∘ φ) 1 v.1) =
      wangToLinearMap R A p₀ θ
        ⟨TauCeti.Lie.adjointContinuousLinearMap (I := IG) h.1 v.1, R.ad_mem_m h v.1 v.2⟩ := by
    rw [mfderiv_comp 1 (hψ (φ 1)) hφ]
    have hφ1 : φ 1 = 1 := by simp [φ]
    change θ (ψ (φ 1)) (mfderiv IG (IB.prod IK) ψ (φ 1)
      (mfderiv IG IG (TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) h.1) 1 v.1)) = _
    rw [hφ1, ← TauCeti.Lie.adjointContinuousLinearMap_apply]
    exact conn_congr θ (A.Ltilde_one_apply x₀) rfl
  have hrhs : θ (Rk (A.Ltilde h.1 (ψ 1)))
      (mfderiv IG (IB.prod IK) (Rk ∘ (A.Ltilde h.1 ∘ ψ)) 1 v.1) =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h)
        (wangToLinearMap R A p₀ θ v) := by
    rw [mfderiv_comp 1 hRk (hLh.comp 1 (hψ 1)), ContinuousLinearMap.comp_apply]
    change θ (op (A.isotropyHom o p₀ h)⁻¹ • A.Ltilde h.1 (ψ 1))
      (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op (A.isotropyHom o p₀ h)⁻¹ • y)
        (A.Ltilde h.1 (ψ 1)) (mfderiv IG (IB.prod IK) (A.Ltilde h.1 ∘ ψ) 1 v.1)) = _
    rw [θ.equivariant, inv_inv, mfderiv_comp 1 hLh (hψ 1), ContinuousLinearMap.comp_apply]
    change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h)
      (θ (A.Ltilde h.1 (ψ 1)) (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde h.1) (ψ 1)
        (mfderiv IG (IB.prod IK) ψ 1 v.1))) = _
    rw [hθ h.1 (ψ 1)]
    exact congrArg _ (conn_congr θ (A.Ltilde_one_apply x₀) rfl)
  exact hlhs.symm.trans (hc.trans hrhs)

section WangInverse

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK]

private def projBaseCLM {o : M} (p₀ : P o) : (EB × EK) →L[ℝ] EB :=
  mfderiv (IB.prod IK) IB (fun y ↦ ((ManifoldTotalSpace.homeomorph K P).symm y).proj)
    (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)

omit [IsManifold IB ∞ M] [LieGroup IK ∞ K] [ContMDiffFiberBundle ∞ K P IB IK]
  [PrincipalBundle K P] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK] in
private theorem mfderiv_proj_orbitLift {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (v : R.𝔪) :
    projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀ (orbitLiftCLM A p₀ v.1) =
      R.orbitEquiv v := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let orb : G → ManifoldTotalSpace K P := fun g ↦ A.Ltilde g x₀
  have horb : MDifferentiableAt IG (IB.prod IK) orb 1 :=
    (A.contMDiff_Ltilde.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 1
  have hcomp := (mfderiv_comp_apply_of_eq (1 : G)
    ((ManifoldTotalSpace.contMDiff_proj ∞ K P IB IK).mdifferentiable (by simp) x₀)
    horb (A.Ltilde_one_apply x₀) v.1).symm
  have hfeq : ((fun y ↦ ((ManifoldTotalSpace.homeomorph K P).symm y).proj) ∘ orb) =
      fun g : G ↦ g • o := funext fun g ↦ by simp [orb, A.proj_Ltilde, x₀]
  rw [hfeq, ← R.orbitEquiv_apply] at hcomp; exact hcomp

private def wangVertPart {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    (EB × EK) →ₗ[ℝ]
      (mfderiv (IB.prod IK) IB
        (fun y ↦ ((ManifoldTotalSpace.homeomorph K P).symm y).proj)
        (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)).ker :=
  let dproj : (EB × EK) →ₗ[ℝ] R.𝔪 :=
    R.orbitEquiv.symm.toLinearMap.comp
      (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀).toLinearMap
  let jm : R.𝔪 →ₗ[ℝ] (EB × EK) := (orbitLiftCLM A p₀).toLinearMap.comp R.𝔪.subtype
  { toFun := fun w ↦ ⟨w - jm (dproj w), by
      change (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀)
        (w - orbitLiftCLM A p₀ (dproj w).1) = 0
      rw [map_sub, mfderiv_proj_orbitLift]
      exact sub_eq_zero.mpr (R.orbitEquiv.apply_symm_apply _).symm⟩
    map_add' := fun a b ↦ by
      ext1
      change (a + b) - jm (dproj (a + b)) = (a - jm (dproj a)) + (b - jm (dproj b))
      rw [map_add, map_add]; abel
    map_smul' := fun c a ↦ by
      ext1
      change (c • a) - jm (dproj (c • a)) = c • (a - jm (dproj a))
      rw [map_smul, map_smul, smul_sub] }

private def wangBaseForm {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) : (EB × EK) →L[ℝ] EK :=
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  ((modelToLieAlgebra IK K).symm.toLinearMap.comp
    (Λ.comp (R.orbitEquiv.symm.toLinearMap.comp
      (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀).toLinearMap) +
      (PrincipalBundle.verticalLinearEquiv IB IK x₀).symm.toLinearMap.comp
        (wangVertPart R A p₀))).toContinuousLinearMap

omit [IsManifold IB ∞ M] in
private theorem wangBaseForm_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (w : EB × EK) :
    modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ w) =
      Λ (R.orbitEquiv.symm (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀ w)) +
        (PrincipalBundle.verticalLinearEquiv IB IK
          (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)).symm (wangVertPart R A p₀ w) := by
  change modelToLieAlgebra IK K ((modelToLieAlgebra IK K).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]; rfl

omit [IsManifold IB ∞ M] in
private theorem wangBaseForm_vertical {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (ξ : GroupLieAlgebra IK K) :
    modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ
      (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ
        (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩))) = ξ := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let wT : TangentSpace (IB.prod IK) x₀ := TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x₀
  let wE : EB × EK := wT
  change modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ wE) = ξ
  rw [wangBaseForm_apply]
  have hker : (mfderiv (IB.prod IK) IB
      (fun y ↦ ((ManifoldTotalSpace.homeomorph K P).symm y).proj) x₀ wT) = 0 :=
    PrincipalBundle.mfderiv_proj_rightFundamentalVectorField (IB := IB) (IG := IK) x₀ ξ
  have hker0 : projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀ wE =
      (0 : TangentSpace IB o) := hker
  have hvp : wangVertPart R A p₀ wE = ⟨wT, hker⟩ := by
    apply Subtype.ext
    change wE - orbitLiftCLM A p₀ (R.orbitEquiv.symm
      (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀ wE)).1 = wE
    rw [hker0, LinearEquiv.map_zero, Submodule.coe_zero, map_zero, sub_zero]
  rw [hker0, LinearEquiv.map_zero, map_zero, zero_add, hvp]
  exact PrincipalBundle.verticalLinearEquiv_symm_mk x₀ ξ hker

omit [IsManifold IB ∞ M] in
private theorem wangBaseForm_jm {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (v : R.𝔪) :
    modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ (orbitLiftCLM A p₀ v.1)) = Λ v := by
  rw [wangBaseForm_apply, mfderiv_proj_orbitLift, LinearEquiv.symm_apply_apply]
  have hvp : wangVertPart R A p₀ (orbitLiftCLM A p₀ v.1) = 0 := by
    apply Subtype.ext
    change (orbitLiftCLM A p₀ v.1 : EB × EK) -
        orbitLiftCLM A p₀ (R.orbitEquiv.symm
          (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀
            (orbitLiftCLM A p₀ v.1))).1 = 0
    rw [mfderiv_proj_orbitLift, LinearEquiv.symm_apply_apply, sub_self]
  rw [hvp, map_zero, add_zero]

omit [IsManifold IB ∞ M] [Group K] [LieGroup IK ∞ K] [∀ b, MulAction Kᵐᵒᵖ (P b)]
  [ContMDiffFiberBundle ∞ K P IB IK] [PrincipalBundle K P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EK] in
private theorem modelMap_add {x : ManifoldTotalSpace K P} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : (EB × EK) →L[ℝ] F) (w u v : TangentSpace (IB.prod IK) x)
    (h : w = u + v) : f w = f u + f v := by
  have hw : (w : EB × EK) = (u : EB × EK) + (v : EB × EK) := h
  exact (congrArg f hw).trans (ContinuousLinearMap.map_add f (u : EB × EK) (v : EB × EK))

omit [IsManifold IB ∞ M] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK] in
private theorem wangBaseForm_decomp {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (w : TangentSpace (IB.prod IK) (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)) :
    ∃ (v : R.𝔪) (ξ : GroupLieAlgebra IK K),
      w = (show TangentSpace (IB.prod IK) (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) from
        orbitLiftCLM A p₀ v.1) +
        TauCeti.rightFundamentalVectorField (IB.prod IK) ξ
          (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) := by
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let v : R.𝔪 := R.orbitEquiv.symm (projBaseCLM (IB := IB) (IK := IK) (K := K) (P := P) p₀ w)
  let ξ : GroupLieAlgebra IK K :=
    (PrincipalBundle.verticalLinearEquiv IB IK x₀).symm (wangVertPart R A p₀ w)
  let wu : TangentSpace (IB.prod IK) x₀ := orbitLiftCLM A p₀ v.1
  let wv : TangentSpace (IB.prod IK) x₀ := TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x₀
  refine ⟨v, ξ, ?_⟩
  have hv : (wv : EB × EK) = (wangVertPart R A p₀ w).1 :=
    PrincipalBundle.rightFundamentalVectorField_verticalLinearEquiv_symm
      (IB := IB) (IG := IK) x₀ (wangVertPart R A p₀ w)
  have hsum : (w : EB × EK) = (wu : EB × EK) + (wv : EB × EK) := by
    rw [hv]; exact (add_sub_cancel _ (w : EB × EK)).symm
  exact hsum

omit [IsManifold IB ∞ M] in
private theorem wangBaseForm_isotropy {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K} (hΛ : IsWangMap R A p₀ Λ)
    (h : MulAction.stabilizer G o)
    (w : TangentSpace (IB.prod IK) (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)) :
    modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK)
      (fun y ↦ op (A.isotropyHom o p₀ h)⁻¹ • A.Ltilde h.1 y)
      (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) w : EB × EK)) =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h)
        (modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ w)) := by
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let ψh : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun y ↦ op (A.isotropyHom o p₀ h)⁻¹ • A.Ltilde h.1 y
  have hψh : MDifferentiableAt (IB.prod IK) (IB.prod IK) ψh x₀ :=
    ((contMDiff_const_smul (I := IB.prod IK) (n := ∞) _).comp
      (A.Ltilde h.1).contMDiff).mdifferentiable (by simp) x₀
  obtain ⟨v, ξ, hw⟩ := wangBaseForm_decomp R A p₀ w
  let wu : TangentSpace (IB.prod IK) x₀ := orbitLiftCLM A p₀ v.1
  let wv : TangentSpace (IB.prod IK) x₀ := TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x₀
  have hw' : w = wu + wv := hw
  have hlin : mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ w =
      mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wu +
        mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wv := by
    rw [hw', ContinuousLinearMap.map_add]
  have hlin_lhs : modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ
      (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ w : EB × EK)) =
      modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wu)) +
        modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ
          (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wv)) := by
    rw [modelMap_add (wangBaseForm R A p₀ Λ) _ _ _ hlin, ContinuousLinearEquiv.map_add]
  have hlin_rhs : modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ w) =
      modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ wu) +
        modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ wv) := by
    rw [modelMap_add (wangBaseForm R A p₀ Λ) w wu wv hw', ContinuousLinearEquiv.map_add]
  change modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ
      (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ w : EB × EK)) = _
  rw [hlin_lhs, hlin_rhs, ContinuousLinearMap.map_add, wangBaseForm_jm, wangBaseForm_vertical]
  congr 1
  · let orb : G → ManifoldTotalSpace K P := fun g ↦ A.Ltilde g x₀
    have horb : MDifferentiableAt IG (IB.prod IK) orb 1 :=
      (A.contMDiff_Ltilde.comp (contMDiff_id.prodMk (contMDiff_const (c := x₀)))).mdifferentiable
        (by simp) (1 : G)
    let φ : G → G := TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) h.1
    have hfeq : ψh ∘ orb = orb ∘ φ := funext fun g ↦ by
      simp only [Function.comp_apply, ψh, orb, φ, TauCeti.Lie.conjDiffeomorph_apply]
      have hinv : A.Ltilde h.1⁻¹ x₀ = op (A.isotropyHom o p₀ h)⁻¹ • x₀ := by
        rw [← map_inv (A.isotropyHom o p₀)]; exact A.Ltilde_basepoint_eq_op_smul o p₀ h⁻¹
      rw [A.Ltilde_mul_apply, A.Ltilde_mul_apply, hinv, A.Ltilde_op_smul, A.Ltilde_op_smul]
    have hd : (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wu : EB × EK) =
        orbitLiftCLM A p₀ (TauCeti.Lie.adjointContinuousLinearMap (I := IG) h.1 v.1) := by
      have h1 := mfderiv_comp_apply_of_eq (1 : G) hψh horb (A.Ltilde_one_apply x₀) v.1
      have h2 := mfderiv_comp_apply_of_eq (1 : G) horb
        ((TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) h.1).contMDiff.mdifferentiable
          one_ne_zero 1) (by simp) v.1
      rw [hfeq, h2, ← TauCeti.Lie.adjointContinuousLinearMap_apply] at h1; exact h1.symm
    change modelToLieAlgebra IK K
        (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wu : EB × EK)) = _
    rw [hd]
    exact (wangBaseForm_jm R A p₀ Λ ⟨_, R.ad_mem_m h v.1 v.2⟩).trans (hΛ h v)
  · have h1 := mfderiv_comp_apply_of_eq (1 : K) hψh
      (PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IK) (n := ∞) (by simp) x₀ 1)
      (one_smul _ x₀) ξ
    let φk : K → K := TauCeti.Lie.conjDiffeomorph (I := IK) (n := 1) (A.isotropyHom o p₀ h)
    have h2 := mfderiv_comp_apply_of_eq (1 : K)
      (PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IK) (n := ∞) (by simp) x₀ 1)
      ((TauCeti.Lie.conjDiffeomorph (I := IK) (n := 1)
        (A.isotropyHom o p₀ h)).contMDiff.mdifferentiable one_ne_zero 1) (by simp) ξ
    have hfeq : ψh ∘ (fun k : K ↦ op k • x₀) = (fun k : K ↦ op k • x₀) ∘ φk := funext fun k ↦ by
      simp only [Function.comp_apply, ψh, φk, TauCeti.Lie.conjDiffeomorph_apply]
      rw [A.Ltilde_op_smul, A.Ltilde_basepoint_eq_op_smul, smul_smul, smul_smul,
        ← op_mul, ← op_mul, mul_assoc]
    rw [hfeq, h2, ← TauCeti.Lie.adjointContinuousLinearMap_apply,
      ← TauCeti.rightFundamentalVectorField_apply,
      ← TauCeti.rightFundamentalVectorField_apply] at h1
    have hd : (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wv : EB × EK) =
        (TauCeti.rightFundamentalVectorField (IB.prod IK)
          (TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h) ξ) x₀ :
          EB × EK) := h1.symm
    change modelToLieAlgebra IK K
        (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ wv : EB × EK)) = _
    rw [hd]; exact wangBaseForm_vertical R A p₀ Λ _

private def wangConnAt {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (g : G) (k : K)
    (x : ManifoldTotalSpace K P) : TangentSpace (IB.prod IK) x →L[ℝ] EK :=
  ((modelToLieAlgebra IK K).symm.toContinuousLinearMap.comp
    ((TauCeti.Lie.adjointContinuousLinearMap (I := IK) k⁻¹).comp
      ((modelToLieAlgebra IK K).toContinuousLinearMap.comp (wangBaseForm R A p₀ Λ)))).comp
    (mfderiv (IB.prod IK) (IB.prod IK) (fun z ↦ A.Ltilde g⁻¹ (op k⁻¹ • z)) x :
      TangentSpace (IB.prod IK) x →L[ℝ] EB × EK)

omit [IsManifold IB ∞ M] in
private theorem wangConnAt_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (g : G) (k : K)
    (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x) :
    wangConnAt R A p₀ Λ g k x v = (modelToLieAlgebra IK K).symm
      (TauCeti.Lie.adjointContinuousLinearMap (I := IK) k⁻¹ (modelToLieAlgebra IK K
        (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK)
          (fun z ↦ A.Ltilde g⁻¹ (op k⁻¹ • z)) x v : EB × EK)))) := rfl

omit [IsManifold IB ∞ M] in
private theorem wangConnAt_wellDefined {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K} (hΛ : IsWangMap R A p₀ Λ) {g₁ g₂ : G} {k₁ k₂ : K}
    {x : ManifoldTotalSpace K P}
    (hx₁ : op k₁ • A.Ltilde g₁ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) = x)
    (hx₂ : op k₂ • A.Ltilde g₂ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) = x) :
    wangConnAt R A p₀ Λ g₁ k₁ x = wangConnAt R A p₀ Λ g₂ k₂ x := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  obtain ⟨h, rfl, rfl⟩ := (orbit_smul_eq_iff A p₀).mp (hx₁.trans hx₂.symm); ext v
  let inv₁ : ManifoldTotalSpace K P → ManifoldTotalSpace K P := fun z ↦ A.Ltilde g₁⁻¹ (op k₁⁻¹ • z)
  let inv₂ : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun z ↦ A.Ltilde (g₁ * h.1)⁻¹ (op ((A.isotropyHom o p₀ h)⁻¹ * k₁)⁻¹ • z)
  let ψh : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun y ↦ op (A.isotropyHom o p₀ h⁻¹)⁻¹ • A.Ltilde (h⁻¹).1 y
  have hinv_eq : inv₂ = ψh ∘ inv₁ := funext fun z ↦ by
    dsimp only [Function.comp_apply, inv₂, ψh, inv₁]
    rw [mul_inv_rev, mul_inv_rev, inv_inv, map_inv, inv_inv, A.Ltilde_mul_apply,
      op_mul k₁⁻¹ (A.isotropyHom o p₀ h), mul_smul, A.Ltilde_op_smul, A.Ltilde_op_smul]; rfl
  have hinv₁_x : inv₁ x = x₀ := by
    have hx := congrArg inv₁ hx₁.symm; dsimp only [inv₁] at hx
    rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul,
      A.Ltilde_inv_apply_Ltilde] at hx
    exact hx
  have hd : (mfderiv (IB.prod IK) (IB.prod IK) inv₂ x v : EB × EK) =
      mfderiv (IB.prod IK) (IB.prod IK) ψh x₀ (mfderiv (IB.prod IK) (IB.prod IK) inv₁ x v) := by
    rw [hinv_eq]; exact mfderiv_comp_apply_of_eq x
      (((contMDiff_const_smul (I := IB.prod IK) (n := ∞) _).comp
        (A.Ltilde (h⁻¹).1).contMDiff).mdifferentiable (by simp) x₀)
      (((A.Ltilde g₁⁻¹).contMDiff.comp
        (contMDiff_const_smul (I := IB.prod IK) (n := ∞) _)).mdifferentiable (by simp) x)
      hinv₁_x v
  rw [wangConnAt_apply, wangConnAt_apply]
  congr 1
  change TauCeti.Lie.adjointContinuousLinearMap (I := IK) k₁⁻¹ (modelToLieAlgebra IK K
      (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) inv₁ x v : EB × EK))) =
    TauCeti.Lie.adjointContinuousLinearMap (I := IK) (((A.isotropyHom o p₀ h)⁻¹ * k₁)⁻¹)
      (modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ
        (mfderiv (IB.prod IK) (IB.prod IK) inv₂ x v : EB × EK)))
  rw [congrArg (wangBaseForm R A p₀ Λ) hd]
  have hiso := wangBaseForm_isotropy R A p₀ hΛ h⁻¹
    (mfderiv (IB.prod IK) (IB.prod IK) inv₁ x v : EB × EK)
  rw [hiso, mul_inv_rev, inv_inv, TauCeti.Lie.adjointContinuousLinearMap_mul,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply
      (TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h)),
    ← TauCeti.Lie.adjointContinuousLinearMap_mul, map_inv, mul_inv_cancel,
    TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

private def wangRawMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (x : ManifoldTotalSpace K P) :
    TangentSpace (IB.prod IK) x →L[ℝ] EK :=
  let gk := exists_totalSpace_local_section R A p₀ x
  wangConnAt R A p₀ Λ (gk.choose_spec.2.2.choose x) (gk.choose_spec.2.2.choose_spec.choose x) x

omit [IsManifold IB ∞ M] in
private theorem wangRawMap_eq {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K} (hΛ : IsWangMap R A p₀ Λ)
    (g : G) (k : K) (x : ManifoldTotalSpace K P)
    (hx : op k • A.Ltilde g (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) = x) :
    wangRawMap R A p₀ Λ x = wangConnAt R A p₀ Λ g k x :=
  let gk := exists_totalSpace_local_section R A p₀ x
  wangConnAt_wellDefined R A p₀ hΛ
    (gk.choose_spec.2.2.choose_spec.choose_spec.2.2 x gk.choose_spec.2.1) hx

private theorem contMDiff_wangRawMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K} (hΛ : IsWangMap R A p₀ Λ) :
    ContMDiff (IB.prod IK) ((IB.prod IK).prod 𝓘(ℝ, (EB × EK) →L[ℝ] EK)) ∞
      (fun x ↦ TotalSpace.mk' ((EB × EK) →L[ℝ] EK)
        (E := fun y : ManifoldTotalSpace K P ↦ TangentSpace (IB.prod IK) y →L[ℝ] EK)
        x (wangRawMap R A p₀ Λ x)) := fun x ↦ by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  obtain ⟨V, hV, hxV, sg, sk, hsg, hsk, hsec⟩ := exists_totalSpace_local_section R A p₀ x
  rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
  let F : ManifoldTotalSpace K P → ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun y z ↦ A.Ltilde (sg y)⁻¹ (op (sk y)⁻¹ • z)
  have hsg_at : ContMDiffAt ((IB.prod IK).prod (IB.prod IK)) IG ∞ (fun q ↦ (sg q.1)⁻¹) (x, x) :=
    ((hsg.contMDiffAt (hV.mem_nhds hxV)).comp (x, x) contMDiffAt_fst).inv
  have hsk_at : ContMDiffAt ((IB.prod IK).prod (IB.prod IK)) IK ∞ (fun q ↦ (sk q.1)⁻¹) (x, x) :=
    ((hsk.contMDiffAt (hV.mem_nhds hxV)).comp (x, x) contMDiffAt_fst).inv
  have hF : ContMDiffAt ((IB.prod IK).prod (IB.prod IK)) (IB.prod IK) ∞ (uncurry F) (x, x) := by
    have hsmul := ((PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IK) (P := P)
      (n := ∞)).contMDiffAt).comp (x, x) (contMDiffAt_snd.prodMk hsk_at)
    exact A.contMDiff_Ltilde.contMDiffAt.comp (x, x) (hsg_at.prodMk hsmul)
  have hmfd := hF.mfderiv F id (contMDiffAt_id (n := ∞)) (by simp)
  have hadj : ContMDiffAt (IB.prod IK) 𝓘(ℝ, EK →L[ℝ] EK) ∞
      (fun y ↦ (modelToLieAlgebra IK K).symm.toContinuousLinearMap.comp
        ((TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk y)⁻¹).comp
          (modelToLieAlgebra IK K).toContinuousLinearMap)) x :=
    (TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := IK) (G := K) _).comp x
      (hsk.inv.contMDiffAt (hV.mem_nhds hxV))
  have hF_eq : ∀ y ∈ V, F y y = x₀ := fun y hy ↦ by
    have hy' := congrArg (F y) (hsec y hy).symm; dsimp only [F] at hy'
    rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul,
      A.Ltilde_inv_apply_Ltilde] at hy'
    exact hy'
  refine (hadj.clm_comp ((contMDiffAt_const (c := wangBaseForm R A p₀ Λ)).clm_comp
    hmfd)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hxV] with y hyV
  rw [wangRawMap_eq R A p₀ hΛ (sg y) (sk y) y (hsec y hyV)]
  have htriv : ∀ (z₁ z₂ : ManifoldTotalSpace K P), z₁ = x₀ → z₂ = x₀ →
      ∀ w : TangentSpace (IB.prod IK) z₂,
        ((trivializationAt (EB × EK) (TangentSpace (IB.prod IK)) z₁).continuousLinearMapAt
          ℝ z₂ w : EB × EK) = w := by
    rintro _ _ rfl rfl w
    exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ w
  ext u
  · simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      inTangentCoordinates, ContinuousLinearMap.comp_apply, wangConnAt_apply, id_eq]
    rw [htriv (F x x) (F y y) (hF_eq x hxV) (hF_eq y hyV)]; rfl
  · simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      inTangentCoordinates, ContinuousLinearMap.comp_apply, wangConnAt_apply, id_eq]
    rw [htriv (F x x) (F y y) (hF_eq x hxV) (hF_eq y hyV)]; rfl

omit [IsManifold IB ∞ M] in
private theorem wangRawMap_vertical {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K} (hΛ : IsWangMap R A p₀ Λ)
    (x : ManifoldTotalSpace K P) (ξ : GroupLieAlgebra IK K) :
    modelToLieAlgebra IK K (wangRawMap R A p₀ Λ x
      (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x)) = ξ := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  obtain ⟨V, -, hxV, sg, sk, -, -, hsec⟩ := exists_totalSpace_local_section R A p₀ x
  rw [wangRawMap_eq R A p₀ hΛ (sg x) (sk x) x (hsec x hxV), wangConnAt_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  let invF : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun z ↦ A.Ltilde (sg x)⁻¹ (op (sk x)⁻¹ • z)
  have hinv_x : invF x = x₀ := by
    have hx := congrArg invF (hsec x hxV).symm; dsimp only [invF] at hx
    rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul,
      A.Ltilde_inv_apply_Ltilde] at hx
    exact hx
  have hLg := (A.Ltilde (sg x)⁻¹).contMDiff.mdifferentiable (by simp) (op (sk x)⁻¹ • x)
  have hRk := (contMDiff_const_smul (I := IB.prod IK) (n := ∞) (op (sk x)⁻¹)).mdifferentiable
    (by simp) x
  have hd : (mfderiv (IB.prod IK) (IB.prod IK) invF x
      (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x) : EB × EK) =
      TauCeti.rightFundamentalVectorField (IB.prod IK)
        (TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x) ξ) x₀ := by
    have h1 : mfderiv (IB.prod IK) (IB.prod IK) invF x
        (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x) =
        TauCeti.rightFundamentalVectorField (IB.prod IK)
          (TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x) ξ) (invF x) := by
      change mfderiv _ _ (A.Ltilde (sg x)⁻¹ ∘ fun z ↦ op (sk x)⁻¹ • z) x _ = _
      rw [mfderiv_comp x hLg hRk, ContinuousLinearMap.comp_apply,
        PrincipalBundle.mfderiv_op_smul_rightFundamentalVectorField, inv_inv]
      exact TauCeti.mfderiv_rightFundamentalVectorField_of_map_op_smul hLg
        (PrincipalBundle.mdifferentiableAt_orbit (n := ∞) (by simp) _ 1)
        (fun k' ↦ A.Ltilde_op_smul (sg x)⁻¹ k' _) _
    rw [h1, hinv_x]
  change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x)⁻¹ (modelToLieAlgebra IK K
    (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) invF x
      (TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x) : EB × EK))) = ξ
  rw [hd, wangBaseForm_vertical, ← ContinuousLinearMap.comp_apply,
    ← TauCeti.Lie.adjointContinuousLinearMap_mul, inv_mul_cancel,
    TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

omit [IsManifold IB ∞ M] in
private theorem wangRawMap_equivariant {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K} (hΛ : IsWangMap R A p₀ Λ) (k : K)
    (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x) :
    modelToLieAlgebra IK K (wangRawMap R A p₀ Λ (op k • x)
      (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v)) =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) k⁻¹
        (modelToLieAlgebra IK K (wangRawMap R A p₀ Λ x v)) := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  obtain ⟨V, -, hxV, sg, sk, -, -, hsec⟩ := exists_totalSpace_local_section R A p₀ x
  have hsec' : op (sk x * k) • A.Ltilde (sg x) x₀ = op k • x := by
    rw [op_mul, mul_smul, hsec x hxV]
  rw [wangRawMap_eq R A p₀ hΛ (sg x) (sk x * k) (op k • x) hsec',
    wangRawMap_eq R A p₀ hΛ (sg x) (sk x) x (hsec x hxV),
    wangConnAt_apply, wangConnAt_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  let invF₁ : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun z ↦ A.Ltilde (sg x)⁻¹ (op (sk x)⁻¹ • z)
  let invF₂ : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun z ↦ A.Ltilde (sg x)⁻¹ (op (sk x * k)⁻¹ • z)
  have hfeq : invF₂ ∘ (fun y : ManifoldTotalSpace K P ↦ op k • y) = invF₁ := funext fun y ↦ by
    dsimp only [Function.comp_apply, invF₂, invF₁]
    rw [mul_inv_rev, smul_smul, ← op_mul, mul_inv_cancel_left]
  have hd : (mfderiv (IB.prod IK) (IB.prod IK) invF₂ (op k • x)
      (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v) : EB × EK) =
      mfderiv (IB.prod IK) (IB.prod IK) invF₁ x v := by
    have hcomp : mfderiv (IB.prod IK) (IB.prod IK) (invF₂ ∘ fun y ↦ op k • y) x v =
        mfderiv (IB.prod IK) (IB.prod IK) invF₂ (op k • x)
          (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v) :=
      mfderiv_comp_apply_of_eq x
        (((A.Ltilde (sg x)⁻¹).contMDiff.comp
          (contMDiff_const_smul (I := IB.prod IK) (M := ManifoldTotalSpace K P) (n := ∞)
            (op (sk x * k)⁻¹))).mdifferentiable (by simp) _)
        ((contMDiff_const_smul (I := IB.prod IK) (n := ∞) (op k)).mdifferentiable (by simp) x)
        (rfl : (fun y ↦ op k • y) x = op k • x) v
    change (mfderiv (IB.prod IK) (IB.prod IK) invF₂ (op k • x)
        (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v) : EB × EK) = _
    rw [← hcomp, hfeq]
  change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x * k)⁻¹ (modelToLieAlgebra IK K
      (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) invF₂ (op k • x)
        (mfderiv (IB.prod IK) (IB.prod IK) (fun y ↦ op k • y) x v) : EB × EK))) =
    TauCeti.Lie.adjointContinuousLinearMap (I := IK) k⁻¹
      (TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x)⁻¹ (modelToLieAlgebra IK K
        (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) invF₁ x v : EB × EK))))
  rw [hd, mul_inv_rev, TauCeti.Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]

/-- Inverse map of Wang's theorem: reconstructing a smooth `G`-invariant `PrincipalConnection`. -/
def wangOfLinearMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (hΛ : IsWangMap R A p₀ Λ) :
    PrincipalConnection IB IK K P where
  form := SmoothForm.degreeOneEquiv.symm ⟨wangRawMap R A p₀ Λ, contMDiff_wangRawMap R A p₀ hΛ⟩
  apply_rightFundamentalVectorField' x ξ := by
    rw [LinearEquiv.apply_symm_apply]; exact wangRawMap_vertical R A p₀ hΛ x ξ
  equivariant' k x v := by
    rw [LinearEquiv.apply_symm_apply]; exact wangRawMap_equivariant R A p₀ hΛ k x v

private theorem wangOfLinearMap_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (hΛ : IsWangMap R A p₀ Λ)
    (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x) :
    wangOfLinearMap R A p₀ Λ hΛ x v = modelToLieAlgebra IK K (wangRawMap R A p₀ Λ x v) := by
  rw [PrincipalConnection.apply_def, wangOfLinearMap, LinearEquiv.apply_symm_apply]; rfl

private theorem wangOfLinearMap_basepoint {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (hΛ : IsWangMap R A p₀ Λ)
    (w : TangentSpace (IB.prod IK) (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)) :
    wangOfLinearMap R A p₀ Λ hΛ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) w =
      modelToLieAlgebra IK K (wangBaseForm R A p₀ Λ w) := by
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  rw [wangOfLinearMap_apply, wangRawMap_eq R A p₀ hΛ 1 1 x₀ (by simp [x₀]), wangConnAt_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have hid : (fun z : ManifoldTotalSpace K P ↦ A.Ltilde (1 : G)⁻¹ (op (1 : K)⁻¹ • z)) = id := by
    funext z; simp
  have hmf : (mfderiv (IB.prod IK) (IB.prod IK)
      (fun z ↦ A.Ltilde (1 : G)⁻¹ (op (1 : K)⁻¹ • z)) x₀ w : EB × EK) = (w : EB × EK) := by
    have heq : (mfderiv (IB.prod IK) (IB.prod IK)
        (fun z ↦ A.Ltilde (1 : G)⁻¹ (op (1 : K)⁻¹ • z)) x₀ : (EB × EK) →L[ℝ] EB × EK) =
        mfderiv (IB.prod IK) (IB.prod IK) id x₀ := by
      rw [hid]
    rw [mfderiv_id] at heq; exact congrArg (fun f : (EB × EK) →L[ℝ] EB × EK ↦ f w) heq
  change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (1 : K)⁻¹ (modelToLieAlgebra IK K
    (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK)
      (fun z ↦ A.Ltilde (1 : G)⁻¹ (op (1 : K)⁻¹ • z)) x₀ w : EB × EK))) = _
  rw [hmf, inv_one, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

/-- The connection `wangOfLinearMap R A p₀ Λ hΛ` is `G`-invariant. -/
theorem isInvariant_wangOfLinearMap {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) (hΛ : IsWangMap R A p₀ Λ) :
    (wangOfLinearMap R A p₀ Λ hΛ).IsInvariant A := fun g x v ↦ by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  obtain ⟨V, -, hxV, sg, sk, -, -, hsec⟩ := exists_totalSpace_local_section R A p₀ x
  have hsec' : op (sk x) • A.Ltilde (g * sg x) x₀ = A.Ltilde g x := by
    rw [A.Ltilde_mul_apply, ← A.Ltilde_op_smul, hsec x hxV]
  rw [wangOfLinearMap_apply, wangOfLinearMap_apply,
    wangRawMap_eq R A p₀ hΛ (g * sg x) (sk x) (A.Ltilde g x) hsec',
    wangRawMap_eq R A p₀ hΛ (sg x) (sk x) x (hsec x hxV),
    wangConnAt_apply, wangConnAt_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  let invF₁ : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun z ↦ A.Ltilde (sg x)⁻¹ (op (sk x)⁻¹ • z)
  let invF₂ : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
    fun z ↦ A.Ltilde (g * sg x)⁻¹ (op (sk x)⁻¹ • z)
  have hfeq : invF₂ ∘ A.Ltilde g = invF₁ := funext fun y ↦ by
    dsimp only [Function.comp_apply, invF₂, invF₁]
    rw [mul_inv_rev, A.Ltilde_mul_apply, A.Ltilde_op_smul, A.Ltilde_inv_apply_Ltilde]
  have hd : (mfderiv (IB.prod IK) (IB.prod IK) invF₂ (A.Ltilde g x)
      (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) : EB × EK) =
      mfderiv (IB.prod IK) (IB.prod IK) invF₁ x v := by
    have hcomp : mfderiv (IB.prod IK) (IB.prod IK) (invF₂ ∘ A.Ltilde g) x v =
        mfderiv (IB.prod IK) (IB.prod IK) invF₂ (A.Ltilde g x)
          (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) :=
      mfderiv_comp_apply_of_eq x
        (((A.Ltilde (g * sg x)⁻¹).contMDiff.comp
          (contMDiff_const_smul (I := IB.prod IK) (n := ∞) (op (sk x)⁻¹))).mdifferentiable
          (by simp) _)
        ((A.Ltilde g).contMDiff.mdifferentiable (by simp) x) rfl v
    change (mfderiv (IB.prod IK) (IB.prod IK) invF₂ (A.Ltilde g x)
        (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) : EB × EK) = _
    rw [← hcomp, hfeq]
  change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x)⁻¹ (modelToLieAlgebra IK K
      (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) invF₂ (A.Ltilde g x)
        (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) : EB × EK))) =
    TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x)⁻¹ (modelToLieAlgebra IK K
      (wangBaseForm R A p₀ Λ (mfderiv (IB.prod IK) (IB.prod IK) invF₁ x v : EB × EK)))
  rw [hd]

/-- **Wang's theorem**: bijection between `G`-invariant principal connections on `P` and
`Ad_H`-equivariant `ℝ`-linear maps `Λ : R.m →ₗ[ℝ] GroupLieAlgebra IK K`. -/
def wangEquiv {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} ≃
      {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K // IsWangMap R A p₀ Λ} where
  toFun θ := ⟨wangToLinearMap R A p₀ θ.1, isWangMap_wangToLinearMap R A p₀ θ.2⟩
  invFun Λ := ⟨wangOfLinearMap R A p₀ Λ.1 Λ.2, isInvariant_wangOfLinearMap R A p₀ Λ.1 Λ.2⟩
  left_inv θ := by
    apply Subtype.ext; apply PrincipalConnection.ext; intro x v
    set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
    set θ' := wangOfLinearMap R A p₀ (wangToLinearMap R A p₀ θ.1)
      (isWangMap_wangToLinearMap R A p₀ θ.2)
    have hbase : ∀ w : TangentSpace (IB.prod IK) x₀, θ' x₀ w = θ.1 x₀ w := fun w ↦ by
      rw [wangOfLinearMap_basepoint]
      obtain ⟨u, ξ, hw⟩ := wangBaseForm_decomp R A p₀ w
      let wu : TangentSpace (IB.prod IK) x₀ := orbitLiftCLM A p₀ u.1
      let wv : TangentSpace (IB.prod IK) x₀ := TauCeti.rightFundamentalVectorField (IB.prod IK) ξ x₀
      have hw' : w = wu + wv := hw
      have hadd₁ : wangBaseForm R A p₀ (wangToLinearMap R A p₀ θ.1) w =
          wangBaseForm R A p₀ (wangToLinearMap R A p₀ θ.1) wu +
            wangBaseForm R A p₀ (wangToLinearMap R A p₀ θ.1) wv :=
        modelMap_add (wangBaseForm R A p₀ (wangToLinearMap R A p₀ θ.1)) w wu wv hw'
      have hadd₂ : θ.1 x₀ w = θ.1 x₀ wu + θ.1 x₀ wv := by
        rw [hw', ContinuousLinearMap.map_add]
      change modelToLieAlgebra IK K (wangBaseForm R A p₀ (wangToLinearMap R A p₀ θ.1) w) = θ.1 x₀ w
      rw [hadd₁, hadd₂, map_add (modelToLieAlgebra IK K), wangBaseForm_jm, wangBaseForm_vertical,
        θ.1.apply_rightFundamentalVectorField, wangToLinearMap_apply]; rfl
    obtain ⟨V, -, hxV, sg, sk, -, -, hsec⟩ := exists_totalSpace_local_section R A p₀ x
    let fwd : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
      fun z ↦ op (sk x) • A.Ltilde (sg x) z
    let bwd : ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
      fun z ↦ A.Ltilde (sg x)⁻¹ (op (sk x)⁻¹ • z)
    have hfb : fwd ∘ bwd = id := funext fun z ↦ by
      dsimp only [Function.comp_apply, fwd, bwd, id_eq]
      rw [A.Ltilde_apply_Ltilde_inv, smul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]
    have hbx : bwd x = x₀ := by
      have hx := congrArg bwd (hsec x hxV).symm; dsimp only [bwd] at hx
      rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul,
        A.Ltilde_inv_apply_Ltilde] at hx
      exact hx
    have hsm : MDifferentiableAt (IB.prod IK) (IB.prod IK)
        (fun z : ManifoldTotalSpace K P ↦ op (sk x)⁻¹ • z) x :=
      (contMDiff_const_smul (I := IB.prod IK) (M := ManifoldTotalSpace K P) (n := ∞)
        (op (sk x)⁻¹)).mdifferentiable (by simp) x
    have hbwd : MDifferentiableAt (IB.prod IK) (IB.prod IK) bwd x :=
      ((A.Ltilde (sg x)⁻¹).contMDiff.mdifferentiable (by simp) _).comp x hsm
    have hRk : ∀ y, MDifferentiableAt (IB.prod IK) (IB.prod IK)
        (fun z : ManifoldTotalSpace K P ↦ op (sk x) • z) y :=
      (contMDiff_const_smul (I := IB.prod IK) (M := ManifoldTotalSpace K P) (n := ∞)
        (op (sk x))).mdifferentiable (by simp)
    have hLg : ∀ y, MDifferentiableAt (IB.prod IK) (IB.prod IK) (A.Ltilde (sg x)) y :=
      (A.Ltilde (sg x)).contMDiff.mdifferentiable (by simp)
    have hpull : ∀ (c : PrincipalConnection IB IK K P), c.IsInvariant A →
        c x v = TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x)⁻¹
          (c (bwd x) (mfderiv (IB.prod IK) (IB.prod IK) bwd x v)) := fun c hc_inv ↦ by
      have hc := congrArg (fun g : ManifoldTotalSpace K P → ManifoldTotalSpace K P ↦
        c (g x) (mfderiv (IB.prod IK) (IB.prod IK) g x v)) hfb.symm
      dsimp only [id_eq] at hc; rw [mfderiv_id, ContinuousLinearMap.id_apply] at hc
      have hc1 : mfderiv (IB.prod IK) (IB.prod IK) (fwd ∘ bwd) x v =
          mfderiv (IB.prod IK) (IB.prod IK) (fun z : ManifoldTotalSpace K P ↦ op (sk x) • z)
            (A.Ltilde (sg x) (bwd x))
            (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde (sg x) ∘ bwd) x v) := by
        change mfderiv (IB.prod IK) (IB.prod IK)
          ((fun z : ManifoldTotalSpace K P ↦ op (sk x) • z) ∘ (A.Ltilde (sg x) ∘ bwd)) x v = _
        rw [mfderiv_comp x (hRk _) ((hLg _).comp x hbwd), ContinuousLinearMap.comp_apply]; rfl
      rw [hc, hc1]
      change c (op (sk x) • A.Ltilde (sg x) (bwd x))
        (mfderiv (IB.prod IK) (IB.prod IK) (fun z ↦ op (sk x) • z) (A.Ltilde (sg x) (bwd x))
          (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde (sg x) ∘ bwd) x v)) = _
      rw [c.equivariant, mfderiv_comp x (hLg _) hbwd]
      exact congrArg (TauCeti.Lie.adjointContinuousLinearMap (I := IK) (sk x)⁻¹)
        (hc_inv (sg x) (bwd x) (mfderiv (IB.prod IK) (IB.prod IK) bwd x v))
    have hgoal : θ' x v = θ.1 x v := by
      rw [hpull θ' (isInvariant_wangOfLinearMap R A p₀ _ _), hpull θ.1 θ.2]
      have hbx_eq : ∀ (y : ManifoldTotalSpace K P), y = x₀ →
          ∀ w : TangentSpace (IB.prod IK) y, θ' y w = θ.1 y w := by
        rintro _ rfl w; exact hbase w
      rw [hbx_eq (bwd x) hbx]
    change θ' x v = θ.1 x v; exact hgoal
  right_inv Λ := by
    apply Subtype.ext; ext v
    change wangToLinearMap R A p₀ (wangOfLinearMap R A p₀ Λ.1 Λ.2) v = Λ.1 v
    rw [wangToLinearMap_apply]
    have h1 := wangOfLinearMap_basepoint R A p₀ Λ.1 Λ.2 (orbitLiftCLM A p₀ v.1)
    exact h1.trans (wangBaseForm_jm R A p₀ Λ.1 v)

@[simp]
theorem wangEquiv_apply_val {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    (wangEquiv R A p₀ θ).1 = wangToLinearMap R A p₀ θ.1 := by rfl

/-- Canonical `G`-invariant connection (`Λ = 0`) associated to the reductive decomposition. -/
def wangCanonicalConnection {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} :=
  (wangEquiv R A p₀).symm ⟨0, (wangSubmodule R A p₀).zero_mem⟩

theorem wangEquiv_wangCanonicalConnection {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    (wangEquiv R A p₀ (wangCanonicalConnection R A p₀)).1 = 0 :=
  congrArg Subtype.val ((wangEquiv R A p₀).apply_symm_apply ⟨0, (wangSubmodule R A p₀).zero_mem⟩)

/-- Affine-space (`AddTorsor`) structure on `G`-invariant principal connections modeled on
`wangSubmodule R A p₀`, transported along `wangEquiv`. -/
@[instance_reducible]
def wangAddTorsor {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    AddTorsor (wangSubmodule R A p₀)
      {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} :=
  let e : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} ≃ wangSubmodule R A p₀ :=
    wangEquiv R A p₀
  { nonempty := ⟨wangCanonicalConnection R A p₀⟩
    vadd := fun Λ θ ↦ e.symm (Λ + e θ)
    zero_vadd := fun θ ↦ by
      change e.symm ((0 : wangSubmodule R A p₀) + e θ) = θ
      rw [zero_add, e.symm_apply_apply]
    add_vadd := fun Λ₁ Λ₂ θ ↦ by
      change e.symm ((Λ₁ + Λ₂) + e θ) = e.symm (Λ₁ + e (e.symm (Λ₂ + e θ)))
      rw [e.apply_symm_apply, add_assoc]
    vsub := fun θ₁ θ₂ ↦ e θ₁ - e θ₂
    vsub_vadd' := fun θ₁ θ₂ ↦ by
      change e.symm ((e θ₁ - e θ₂) + e θ₂) = θ₁
      rw [sub_add_cancel, e.symm_apply_apply]
    vadd_vsub' := fun Λ θ ↦ by
      change e (e.symm (Λ + e θ)) - e θ = Λ
      rw [e.apply_symm_apply, add_sub_cancel_right] }

theorem wangEquiv_vadd {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : wangSubmodule R A p₀) (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    (wangEquiv R A p₀ ((wangAddTorsor R A p₀).vadd Λ θ)).1 =
      Λ.1 + (wangEquiv R A p₀ θ).1 := by
  let e : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} ≃ wangSubmodule R A p₀ :=
    wangEquiv R A p₀
  change (e (e.symm (Λ + e θ))).1 = _
  rw [e.apply_symm_apply]; rfl

@[simp]
theorem wangEquiv_vsub {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (θ₁ θ₂ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    ((wangAddTorsor R A p₀).vsub θ₁ θ₂).1 =
      (wangEquiv R A p₀ θ₁).1 - (wangEquiv R A p₀ θ₂).1 := by
  let e : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} ≃ wangSubmodule R A p₀ :=
    wangEquiv R A p₀
  change (e θ₁ - e θ₂).1 = _
  rfl

end WangInverse

end Wang

end Papers.arxiv_2507_06104
