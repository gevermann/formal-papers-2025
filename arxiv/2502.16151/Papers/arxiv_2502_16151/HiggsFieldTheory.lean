module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic

/-!
# Associated Higgs Vector Bundle and Gauge Action

Formalization of the Higgs field bundle and pointwise gauge action in Section 5
(`SciPostversion2__1_.tex:546-564`) of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* Smooth associated Higgs bundle `P ×_G V` (`higgsBundleContMDiffVectorBundle`), smooth sections
  `HiggsSection`, and trivialization equivalence `trivialHiggsSectionEquiv` identifying sections of
  `(B × G) ×_G V` with `C^∞(B, V)`.
* Pointwise gauge action `higgsFieldSmul` on trivialized Higgs fields `CompactHiggsField V` and
  `Space3HiggsField V`, algebraic laws, and norm/inner-product preservation for isometric actions.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric MulOpposite Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Associated Higgs Vector Bundle and Gauge Action -/

section HiggsBundle

variable {EB HB B : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]
  (G : Type*) [TopologicalSpace G] [Group G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- The associated vector bundle `P ×_G V` of a linear smooth representation on `V` is a smooth
real vector bundle over `B`. -/
theorem higgsBundleContMDiffVectorBundle {EG HG : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G]
    [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V] :
    ContMDiffVectorBundle ∞ V (TauCeti.AssociatedBundle G P V) IB :=
  TauCeti.AssociatedBundle.contMDiffVectorBundle IG

/-- Smooth sections `Γ^∞(P ×_G V)` of the associated Higgs vector bundle. -/
abbrev HiggsSection :=
  ContMDiffSection IB V ∞ (TauCeti.AssociatedBundle G P V)

end HiggsBundle

section HiggsGaugeAction

/-- Trivialized smooth Higgs fields `C^∞(D³, V)` on the compactified 3-ball. -/
abbrev CompactHiggsField (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  C^∞⟮𝓡∂ 3, CompactSpace3; 𝓘(ℝ, V), V⟯

/-- Smooth Higgs fields `C^∞(ℝ³, V)` on Euclidean 3-space `Space3`. -/
abbrev Space3HiggsField (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  C^∞⟮𝓘(ℝ, Space3), Space3; 𝓘(ℝ, V), V⟯

section FieldSmul

variable {EB HB B EG HG V : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul G V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]

/-- Pointwise gauge action of `C^∞(B, G)` on trivialized smooth Higgs fields `C^∞(B, V)`. -/
def higgsFieldSmul (g : C^∞⟮IB, B; IG, G⟯) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    C^∞⟮IB, B; 𝓘(ℝ, V), V⟯ :=
  ⟨fun b ↦ g b • φ b, g.contMDiff.smul φ.contMDiff⟩

@[simp]
theorem higgsFieldSmul_apply (g : C^∞⟮IB, B; IG, G⟯) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) (b : B) :
    higgsFieldSmul g φ b = g b • φ b := (rfl)

theorem higgsFieldSmul_def (g : C^∞⟮IB, B; IG, G⟯) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsFieldSmul g φ = ⟨fun b ↦ g b • φ b, g.contMDiff.smul φ.contMDiff⟩ := (rfl)

end FieldSmul

section FieldSmulAlgebra

variable {EB HB B EG HG V : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

@[simp]
theorem higgsFieldSmul_one [MulAction G V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsFieldSmul (1 : C^∞⟮IB, B; IG, G⟯) φ = φ := by
  ext b; change (1 : G) • φ b = φ b; rw [one_smul]

theorem higgsFieldSmul_mul [ContMDiffMul IG ∞ G] [MulAction G V]
    [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (g h : C^∞⟮IB, B; IG, G⟯) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsFieldSmul (g * h) φ = higgsFieldSmul g (higgsFieldSmul h φ) := by
  ext b; change (g b * h b) • φ b = g b • (h b • φ b); rw [mul_smul]

@[simp]
theorem higgsFieldSmul_zero [DistribMulAction G V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (g : C^∞⟮IB, B; IG, G⟯) :
    higgsFieldSmul g (0 : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) = 0 := by
  ext b; exact smul_zero (g b)

@[simp]
theorem higgsFieldSmul_add [DistribMulAction G V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (g : C^∞⟮IB, B; IG, G⟯) (φ ψ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsFieldSmul g (φ + ψ) = higgsFieldSmul g φ + higgsFieldSmul g ψ := by
  ext b; exact smul_add (g b) (φ b) (ψ b)

@[simp]
theorem higgsFieldSmul_sub [DistribMulAction G V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (g : C^∞⟮IB, B; IG, G⟯) (φ ψ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsFieldSmul g (φ - ψ) = higgsFieldSmul g φ - higgsFieldSmul g ψ := by
  ext b; exact smul_sub (g b) (φ b) (ψ b)

omit [TopologicalSpace G] in
theorem norm_smul_eq_of_isIsometricSMul {W : Type*} [NormedAddCommGroup W] [DistribMulAction G W]
    [IsIsometricSMul G W] (g : G) (v : W) : ‖g • v‖ = ‖v‖ := by
  have h := (isometry_smul W g).dist_eq v 0
  rwa [dist_zero_right, smul_zero, dist_zero_right] at h

theorem norm_higgsFieldSmul [DistribMulAction G V] [IsIsometricSMul G V]
    [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (g : C^∞⟮IB, B; IG, G⟯) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) (b : B) :
    ‖higgsFieldSmul g φ b‖ = ‖φ b‖ :=
  norm_smul_eq_of_isIsometricSMul (g b) (φ b)

omit [TopologicalSpace G] in
theorem real_inner_smul_smul_of_isIsometricSMul {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [DistribMulAction G W] [IsIsometricSMul G W] (g : G) (u w : W) :
    ⟪g • u, g • w⟫_ℝ = ⟪u, w⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← smul_add, norm_smul_eq_of_isIsometricSMul, norm_smul_eq_of_isIsometricSMul,
    norm_smul_eq_of_isIsometricSMul]

end FieldSmulAlgebra

section TrivialEquiv

variable {EB HB B EG HG V : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]

omit [Group G] [LieGroup IG ∞ G] in
private theorem trivial_trivializationAt_snd (b₀ b : B) (g : Bundle.Trivial B G b) :
    (trivializationAt G (Bundle.Trivial B G) b₀ ⟨b, g⟩).2 = g := rfl

/-- Trivialization isomorphism identifying smooth sections of the associated bundle
`(B × G) ×_G V` with smooth maps `C^∞(B, V)` (`ContMDiffSection ↔ C^∞(B, V)`). -/
def trivialHiggsSectionEquiv :
    HiggsSection IB G (Bundle.Trivial B G) V ≃ C^∞⟮IB, B; 𝓘(ℝ, V), V⟯ :=
  have : ContMDiffVectorBundle ∞ V (TauCeti.AssociatedBundle G (Bundle.Trivial B G) V) IB :=
    TauCeti.AssociatedBundle.contMDiffVectorBundle IG
  { toFun := fun s ↦ ⟨fun b ↦
      (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
        (1 : Bundle.Trivial B G b)).symm (s b),
      by
        intro b₀
        have hs := s.contMDiff b₀
        rw [Bundle.contMDiffAt_section_iff] at hs
        refine hs.congr_of_eventuallyEq (.of_forall fun b ↦ ?_)
        dsimp only
        change (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
          (1 : Bundle.Trivial B G b)).symm (s b) =
          (trivializationAt V (TauCeti.AssociatedBundle G (Bundle.Trivial B G) V) b₀ ⟨b, s b⟩).2
        obtain ⟨g, v, hgv⟩ := TauCeti.AssociatedBundle.exists_mk (s b)
        have hmk : (trivializationAt V (TauCeti.AssociatedBundle G (Bundle.Trivial B G) V) b₀
            ⟨b, TauCeti.AssociatedBundle.mk G g v⟩).2 =
            (trivializationAt G (Bundle.Trivial B G) b₀ ⟨b, g⟩).2 • v :=
          TauCeti.AssociatedBundle.trivializationAt_mk_snd (mem_univ b) g v
        have hg1 : TauCeti.PrincipalBundle.division G (1 : Bundle.Trivial B G b) g = g := by
          rw [TauCeti.PrincipalBundle.division_trivial]
          change (1 : G)⁻¹ * g = g
          rw [inv_one, one_mul]
        rw [← hgv, TauCeti.AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk, hg1,
          hmk, trivial_trivializationAt_snd]⟩
    invFun := fun f ↦ ⟨fun b ↦ TauCeti.AssociatedBundle.mk G (1 : Bundle.Trivial B G b) (f b), by
      have hp : ContMDiff IB (IB.prod IG) ∞ fun b : B ↦
          ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)
            ⟨b, (1 : Bundle.Trivial B G b)⟩ := by
        refine ((TauCeti.ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).symm.contMDiff.comp
          (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))).congr fun b ↦ ?_
        exact (TauCeti.ManifoldTotalSpace.diffeomorphProd_symm_apply ∞ IB IG (b, (1 : G))).symm
      have htot := ContMDiff.totalSpaceMk_associatedBundleMk hp f.contMDiff
      refine ((TauCeti.ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ V
        (TauCeti.AssociatedBundle G (Bundle.Trivial B G) V) IB).comp htot).congr fun b ↦ ?_
      exact (Homeomorph.symm_apply_apply _ _).symm⟩
    left_inv := fun s ↦ ContMDiffSection.ext fun b ↦ by
      change TauCeti.AssociatedBundle.mk G (1 : Bundle.Trivial B G b)
        ((TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
          (1 : Bundle.Trivial B G b)).symm (s b)) = s b
      rw [← TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ)]
      exact (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
        (1 : Bundle.Trivial B G b)).apply_symm_apply (s b)
    right_inv := fun f ↦ DFunLike.ext _ _ fun b ↦ by
      change (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
        (1 : Bundle.Trivial B G b)).symm
        (TauCeti.AssociatedBundle.mk G (1 : Bundle.Trivial B G b) (f b)) = f b
      rw [TauCeti.AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
        TauCeti.PrincipalBundle.division_trivial]
      change ((1 : G)⁻¹ * (1 : G)) • f b = f b
      rw [inv_one, one_mul, one_smul] }

omit [LieGroup IG ∞ G] in
@[simp]
theorem trivialHiggsSectionEquiv_symm_apply (f : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) (b : B) :
    ((trivialHiggsSectionEquiv (IB := IB) (G := G) (V := V) IG).symm f) b =
      TauCeti.AssociatedBundle.mk G (1 : Bundle.Trivial B G b) (f b) := (rfl)

end TrivialEquiv

end HiggsGaugeAction

end Papers.arxiv_2502_16151
