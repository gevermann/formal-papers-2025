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

public import Papers.arxiv_2502_16151.AdjointBundleForms
public import Mathlib.Algebra.Quaternion
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Quaternion.Unitary
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Affine Connection Space, Central Equivariance, and `SU(2)` Witnesses

Formalization of the affine connection-space remark (`Remark \ref{affineremark}`), central
equivariance of right multiplication, and non-degenerate `SU(2)` connection witnesses from
Sections 1–2 of Borsboom and Posthuma (`arXiv:2502.16151v4`, `SciPostversion2__1_.tex`):

* `principalConnectionAffineEquivOfRef`, `add_connections_eval_fundamental`,
  `sub_connections_eval_fundamental`, `not_isPrincipalConnection_add`,
  `not_isPrincipalConnection_sub`: affine-space structure on `Conn(P)` wrt `A_ref`
  (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:223-225`).
* `rightMul_equivariant_iff_mem_center`: right multiplication `x ↦ x · h₁` is right-equivariant
  iff `h₁ ∈ Z(G)` (`SciPostversion2__1_.tex:178`).
* `trivialBundleFlatConnection`, `trivialBundleUnitSection`, `trivialBundleConnectionOfBaseForm`,
  and explicit non-flat `SU(2)` connection witnesses (`su2NonFlatConnection`) on
  `Space3 × SU(2)`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric MulOpposite Set TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2502_16151

/-! ### Affine Space Remark (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:223-225`) -/

section AffineSpaceRemark

variable {EB HB B EG HG : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EB]

/-- Relative to `A_ref`, `A_ref` corresponds to `0` (`Remark \ref{affineremark}`,
`SciPostversion2__1_.tex:224`). -/
@[simp]
theorem principalConnectionEquivAdjointLieFormOfRef_self (A_ref : PrincipalConnection IB IG G P) :
    principalConnectionEquivAdjointLieFormOfRef A_ref A_ref = 0 := by
  apply (adjointLieFormEquivHorizontalAdForm 1).injective
  rw [principalConnectionEquivAdjointLieFormOfRef_apply,
    (adjointLieFormEquivHorizontalAdForm 1).apply_symm_apply, map_zero]
  exact HorizontalAdForm.ext fun x v ↦ sub_self (A_ref.toForm.1 x v)

/-- `principalConnectionEquivAdjointLieFormOfRef A_ref` translates `η +ᵥ A` into addition in
`Ω¹(B, Ad(P))` (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem principalConnectionEquivAdjointLieFormOfRef_vadd (A_ref : PrincipalConnection IB IG G P)
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1)
    (A : PrincipalConnection IB IG G P) :
    principalConnectionEquivAdjointLieFormOfRef A_ref (η +ᵥ A) =
      (adjointLieFormEquivHorizontalAdForm 1).symm η +
        principalConnectionEquivAdjointLieFormOfRef A_ref A := by
  apply (adjointLieFormEquivHorizontalAdForm 1).injective
  simp only [map_add, principalConnectionEquivAdjointLieFormOfRef_apply,
    (adjointLieFormEquivHorizontalAdForm 1).apply_symm_apply]
  refine HorizontalAdForm.ext fun x v ↦ ?_
  change (A.toForm.1 x v + η.1.1 x v) - A_ref.toForm.1 x v =
    η.1.1 x v + (A.toForm.1 x v - A_ref.toForm.1 x v); abel

/-- `principalConnectionEquivAdjointLieFormOfRef A_ref` sends connection differences `A -ᵥ A'`
to differences in `Ω¹(B, Ad(P))` (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem principalConnectionEquivAdjointLieFormOfRef_vsub
    (A_ref A A' : PrincipalConnection IB IG G P) :
    let _ : Nonempty (PrincipalConnection IB IG G P) := ⟨A_ref⟩
    principalConnectionEquivAdjointLieFormOfRef A_ref A -
        principalConnectionEquivAdjointLieFormOfRef A_ref A' =
      (adjointLieFormEquivHorizontalAdForm 1).symm (A -ᵥ A') := by
  dsimp only; apply (adjointLieFormEquivHorizontalAdForm 1).injective
  simp only [map_sub, principalConnectionEquivAdjointLieFormOfRef_apply,
    (adjointLieFormEquivHorizontalAdForm 1).apply_symm_apply]
  refine HorizontalAdForm.ext fun x v ↦ ?_
  change (A.toForm.1 x v - A_ref.toForm.1 x v) - (A'.toForm.1 x v - A_ref.toForm.1 x v) =
    A.toForm.1 x v - A'.toForm.1 x v; abel

/-- Local `AddCommGroup` structure on total-space `1`-forms. -/
private local instance instAddCommGroupTotalSpaceLieForm1 :
    AddCommGroup (TotalSpaceLieForm IB IG G P 1) := Submodule.addCommGroup _

/-- Local `AddCommGroup` structure on horizontal `Ad`-equivariant `1`-forms. -/
private local instance instAddCommGroupHorizontalAdForm1 :
    AddCommGroup (HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1) :=
  Submodule.addCommGroup _

/-- Affine-space identification `Conn(P) ≃ᵃ[ℝ] Ω¹(B, Ad(P))` wrt `A_ref`
(`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224-225`). -/
def principalConnectionAffineEquivOfRef [Nonempty (PrincipalConnection IB IG G P)]
    (A_ref : PrincipalConnection IB IG G P) :
    PrincipalConnection IB IG G P ≃ᵃ[ℝ] AdjointLieForm IB IG G P 1 where
  toEquiv := principalConnectionEquivAdjointLieFormOfRef A_ref
  linear := (adjointLieFormEquivHorizontalAdForm 1).symm
  map_vadd' A η := principalConnectionEquivAdjointLieFormOfRef_vadd A_ref η A

@[simp]
theorem principalConnectionAffineEquivOfRef_apply [Nonempty (PrincipalConnection IB IG G P)]
    (A_ref A : PrincipalConnection IB IG G P) :
    principalConnectionAffineEquivOfRef A_ref A =
      principalConnectionEquivAdjointLieFormOfRef A_ref A := (rfl)

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
/-- Adding two principal connection 1-forms yields `(A + A')(X_ξ) = 2 ξ`
(`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem add_connections_eval_fundamental (A A' : PrincipalConnection IB IG G P)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    (A.toForm + A'.toForm).1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] =
      (2 : ℝ) • (⟨ξ⟩ : AdjointLieFiber IG G) := by
  change A.toForm.1 x _ + A'.toForm.1 x _ = _; rw [A.vertical_eval, A'.vertical_eval, two_smul]

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
/-- Subtracting two principal connection 1-forms yields `(A - A')(X_ξ) = 0`
(`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem sub_connections_eval_fundamental (A A' : PrincipalConnection IB IG G P)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    (A.toForm - A'.toForm).1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] = 0 := by
  change A.toForm.1 x _ - A'.toForm.1 x _ = 0; rw [A.vertical_eval, A'.vertical_eval, sub_self]

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
/-- Principal connections are not closed under addition (`Remark \ref{affineremark}`,
`SciPostversion2__1_.tex:224`). -/
theorem not_isPrincipalConnection_add
    (hG : Nontrivial (GroupLieAlgebra IG G)) (hP : Nonempty (ManifoldTotalSpace G P))
    (A A' : PrincipalConnection IB IG G P) : ¬ IsPrincipalConnection (A.toForm + A'.toForm) := by
  let _ := hG; intro h; obtain ⟨x⟩ := hP
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : GroupLieAlgebra IG G)
  have h1 := ((isPrincipalConnection_def _).mp h).2 x ξ
  rw [add_connections_eval_fundamental A A' x ξ] at h1
  exact hξ (add_eq_left.mp (by rw [← two_smul ℝ]; exact congrArg AdjointLieFiber.val h1))

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
/-- Principal connections are not closed under subtraction (`Remark \ref{affineremark}`,
`SciPostversion2__1_.tex:224`). -/
theorem not_isPrincipalConnection_sub
    (hG : Nontrivial (GroupLieAlgebra IG G)) (hP : Nonempty (ManifoldTotalSpace G P))
    (A A' : PrincipalConnection IB IG G P) : ¬ IsPrincipalConnection (A.toForm - A'.toForm) := by
  let _ := hG; intro h; obtain ⟨x⟩ := hP
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : GroupLieAlgebra IG G)
  have h1 := ((isPrincipalConnection_def _).mp h).2 x ξ
  rw [sub_connections_eval_fundamental A A' x ξ] at h1
  exact hξ (congrArg AdjointLieFiber.val h1).symm

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TauCeti.PrincipalBundle G P] in
/-- Equivalence between subtraction `f - g` and `f + (-1 : ℝ) • g` on total-space 1-forms. -/
theorem totalSpaceForm_add_neg_one_smul_eq_sub (f g : TotalSpaceLieForm IB IG G P 1) :
    f + (-1 : ℝ) • g = f - g := by
  rw [neg_one_smul, ← sub_eq_add_neg]

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
/-- Subtracting two principal connection 1-forms (expressed as `A + (-1) • A'`) does not yield a
principal connection (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem not_isPrincipalConnection_add_neg_one_smul
    (hG : Nontrivial (GroupLieAlgebra IG G)) (hP : Nonempty (ManifoldTotalSpace G P))
    (A A' : PrincipalConnection IB IG G P) :
    ¬ IsPrincipalConnection (A.toForm + (-1 : ℝ) • A'.toForm) := by
  let _ := hG; intro h; obtain ⟨x⟩ := hP
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : GroupLieAlgebra IG G)
  have h1 := ((isPrincipalConnection_def _).mp h).2 x ξ
  change A.toForm.1 x _ + (-1 : ℝ) • A'.toForm.1 x _ = _ at h1
  rw [A.vertical_eval, A'.vertical_eval, neg_one_smul, add_neg_cancel] at h1
  exact hξ (congrArg AdjointLieFiber.val h1).symm

end AffineSpaceRemark

section RightMulEquivariant

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]

/-- Right multiplication `x ↦ x · h₁` on `P` is right-`G`-equivariant if and only if `h₁` lies
in the center `Z(G)` (`SciPostversion2__1_.tex:178`). -/
theorem rightMul_equivariant_iff_mem_center [Nonempty (ManifoldTotalSpace G P)] (h₁ : G) :
    (∀ (x : ManifoldTotalSpace G P) (h₂ : G), op h₁ • (op h₂ • x) = op h₂ • (op h₁ • x)) ↔
      h₁ ∈ Subgroup.center G := by
  refine ⟨fun h ↦ Subgroup.mem_center_iff.mpr fun h₂ ↦ ?_, fun hz x h₂ ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty (ManifoldTotalSpace G P)›
    obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    have hxy := h (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) h₂
    rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
      ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.smul_homeomorph] at hxy
    have hp := TotalSpace.mk_injective b ((ManifoldTotalSpace.homeomorph G P).injective hxy)
    exact (TauCeti.PrincipalBundle.smul_eq_smul_iff (G := G) (p := p)).mp hp
  · rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, Subgroup.mem_center_iff.mp hz h₂]

end RightMulEquivariant

/-! ### Non-Degenerate `SU(2)` Bundle and Curvature Witness -/

section NonDegenerateWitness

/-- Model vector space for `TauCeti.SU2` inherited from `unitary ℍ[ℝ]`. -/
abbrev SU2ChartModel :=
  LieSubalgebra.toSubmodule
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Quaternion ℝ))
      (unitarySubgroup (Quaternion ℝ)ˣ))

/-- Smooth manifold model for `TauCeti.SU2` pulled back from `unitary ℍ[ℝ]`. -/
abbrev su2Model := Unitary.model (Quaternion ℝ)

/-- Smooth charted space structure on `TauCeti.SU2` pulled back from `unitary ℍ[ℝ]`. -/
scoped instance instChartedSpaceSU2 : ChartedSpace SU2ChartModel TauCeti.SU2 :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.pullbackChartedSpace

/-- Smooth manifold structure on `TauCeti.SU2` pulled back from `unitary ℍ[ℝ]`. -/
scoped instance instIsManifoldSU2 : IsManifold su2Model ∞ TauCeti.SU2 :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.pullback_isManifold
    su2Model ∞

/-- Smooth Lie group structure on `TauCeti.SU2` pulled back from `unitary ℍ[ℝ]`. -/
scoped instance instLieGroupSU2 : LieGroup su2Model ∞ TauCeti.SU2 :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.lieGroup_pullbackChartedSpace

section TrivialBundleConnections

variable {EB HB B EG HG : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]

/-- Smooth fiber projection `(b, g) ↦ g` from the trivial bundle `B × G` onto `G`. -/
def trivialBundleFiberProj :
    C^∞⟮IB.prod IG, ManifoldTotalSpace G (Bundle.Trivial B G); IG, G⟯ :=
  ⟨fun x ↦ (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG x).2,
    (contMDiff_snd (I := IB) (J := IG) (M := B) (N := G)).comp
      (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff⟩

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] in
private theorem trivialBundleFiberProj_op_smul (h : G)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    trivialBundleFiberProj IB IG G (op h • x) = trivialBundleFiberProj IB IG G x * h := by
  obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  change ((ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG)
      (op h • ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩)).2 =
    ((ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩)).2 * h
  rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    ManifoldTotalSpace.diffeomorphProd_homeomorph]
  rfl

/-- The canonical flat Maurer-Cartan principal connection `A₀ = g⁻¹ dg` on `B × G`. -/
def trivialBundleFlatConnection :
    PrincipalConnection IB IG G (Bundle.Trivial B G) where
  toForm := leftMaurerCartanForm (trivialBundleFiberProj IB IG G)
  isPrincipalConnection := by
    rw [isPrincipalConnection_def, isRightEquivariantForm_def]
    refine ⟨fun h x v ↦ ?_, fun x ξ ↦ ?_⟩
    · let gProj := trivialBundleFiberProj (B := B) IB IG G
      have hsmul : ContMDiff (IB.prod IG) (IB.prod IG) ∞
          (fun y : ManifoldTotalSpace G (Bundle.Trivial B G) ↦ op h • y) :=
        contMDiff_const_smul (I := IB.prod IG)
          (M := ManifoldTotalSpace G (Bundle.Trivial B G)) (n := ∞) (op h)
      have hcomp : (⇑gProj ∘ fun y : ManifoldTotalSpace G (Bundle.Trivial B G) ↦ op h • y) =
          (· * h) ∘ ⇑gProj := funext (trivialBundleFiberProj_op_smul (B := B) IB IG G h)
      have hpb : SmoothForm.mpullback (fun y ↦ op h • y) hsmul (leftMaurerCartanForm gProj) =
          SmoothForm.mapCoeff (AdjointLieFiber.adjointCLM IG h⁻¹)
            (leftMaurerCartanForm gProj) := by
        rw [leftMaurerCartanForm_def, SmoothForm.mpullback_mpullback]
        have hmulR : ContMDiff IG IG ∞ (· * h) := contMDiff_id.mul contMDiff_const
        have hcongr : SmoothForm.mpullback (⇑gProj ∘ fun y ↦ op h • y)
            (gProj.contMDiff.comp hsmul) (maurerCartanForm IG G) =
            SmoothForm.mpullback ((· * h) ∘ ⇑gProj) (hmulR.comp gProj.contMDiff)
              (maurerCartanForm IG G) := by
          apply SmoothBundleForm.ext; intro y w
          simp only [SmoothForm.mpullback_apply]
          have hsig : (⟨(⇑gProj ∘ fun z ↦ op h • z) y,
                mfderiv (IB.prod IG) IG (⇑gProj ∘ fun z ↦ op h • z) y⟩ :
              Σ g : G, TangentSpace (IB.prod IG) y →L[ℝ] TangentSpace IG g) =
              ⟨((· * h) ∘ ⇑gProj) y, mfderiv (IB.prod IG) IG ((· * h) ∘ ⇑gProj) y⟩ :=
            Sigma.ext (congrFun hcomp y) (by
              have haux : ∀ (f₁ f₂ : ManifoldTotalSpace G (Bundle.Trivial B G) → G) (heq : f₁ = f₂),
                  HEq (mfderiv (IB.prod IG) IG f₁ y) (mfderiv (IB.prod IG) IG f₂ y) := by
                rintro _ _ rfl; rfl
              exact haux _ _ hcomp)
          exact congrArg (fun q : Σ g : G, TangentSpace (IB.prod IG) y →L[ℝ] TangentSpace IG g ↦
            (maurerCartanForm IG G).1 q.1 (fun i ↦ q.2 (w i))) hsig
        rw [hcongr, ← SmoothForm.mpullback_mpullback _ _ gProj.contMDiff hmulR,
          mpullback_mul_right_maurerCartanForm h, SmoothForm.mpullback_mapCoeff]
      have hres := congrArg (fun φ : TotalSpaceLieForm IB IG G (Bundle.Trivial B G) 1 ↦ φ.1 x v)
        hpb
      rw [SmoothForm.mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        AdjointLieFiber.adjointCLM_apply, ← TauCeti.mpullback_apply] at hres
      exact hres
    · rw [leftMaurerCartanForm_apply]
      have hmf : mfderiv (IB.prod IG) IG (trivialBundleFiberProj (B := B) IB IG G) x
          (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] 0) =
          mulInvariantVectorField ξ (trivialBundleFiberProj (B := B) IB IG G x) := by
        have hc := (((ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff.mdifferentiable
          (by simp) x).mfderiv_snd_apply (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x))
        rw [TauCeti.PrincipalBundle.mfderiv_diffeomorphProd_rightFundamentalVectorField
          (n := ∞) (by simp)] at hc
        exact hc
      rw [hmf]
      exact congrArg AdjointLieFiber.mk (mfderiv_inv_mul_mulInvariantVectorField ξ _)

omit [FiniteDimensional ℝ EB] in
/-- The Maurer-Cartan connection on `B × G` has zero curvature. -/
theorem curvatureForm_trivialBundleFlatConnection :
    curvatureForm (B := B) (trivialBundleFlatConnection IB IG G) = 0 := by
  let gProj := trivialBundleFiberProj (B := B) IB IG G
  apply SmoothBundleForm.ext; intro x v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, curvatureForm_apply]
  dsimp only [trivialBundleFlatConnection]
  change TauCeti.mextDeriv (leftMaurerCartanForm gProj).1 x ![v 0, v 1] +
    ⁅(leftMaurerCartanForm gProj).1 x ![v 0], (leftMaurerCartanForm gProj).1 x ![v 1]⁆ = 0
  rw [leftMaurerCartanForm_def]
  have hd := congrArg (fun φ : TotalSpaceLieForm IB IG G (Bundle.Trivial B G) 2 ↦ φ.1 x ![v 0, v 1])
    (SmoothForm.mextDerivₗ_mpullback (I := IB.prod IG) (I' := IG) gProj gProj.contMDiff 1
      (maurerCartanForm IG G))
  rw [SmoothForm.mpullback_apply] at hd
  rw [← TauCeti.mextDerivₗ_apply, hd, TauCeti.mextDerivₗ_apply,
    SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  have hvec2 : (fun i : Fin 2 ↦ mfderiv (IB.prod IG) IG gProj x (![v 0, v 1] i)) =
      ![mfderiv (IB.prod IG) IG gProj x (v 0), mfderiv (IB.prod IG) IG gProj x (v 1)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h0 : (fun i : Fin 1 ↦ mfderiv (IB.prod IG) IG gProj x (![v 0] i)) =
      ![mfderiv (IB.prod IG) IG gProj x (v 0)] := funext fun i ↦ by fin_cases i; rfl
  have h1 : (fun i : Fin 1 ↦ mfderiv (IB.prod IG) IG gProj x (![v 1] i)) =
      ![mfderiv (IB.prod IG) IG gProj x (v 1)] := funext fun i ↦ by fin_cases i; rfl
  rw [hvec2, h0, h1]; exact mextDeriv_maurerCartanForm_add_bracket (gProj x) _ _

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] in
/-- Canonical unit trivializing section `b ↦ (b, 1)` of the trivial principal bundle `B × G`
(`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
def trivialBundleUnitSection : B → ManifoldTotalSpace G (Bundle.Trivial B G) :=
  fun b ↦ (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).symm (b, (1 : G))

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] in
@[simp] theorem trivialBundleUnitSection_apply (b : B) :
    trivialBundleUnitSection IB IG G b =
      ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, (1 : G)⟩ :=
  ManifoldTotalSpace.diffeomorphProd_symm_apply ∞ IB IG (b, (1 : G))

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] in
/-- The canonical unit trivializing section `b ↦ (b, 1)` of `B × G` is smooth. -/
theorem contMDiff_trivialBundleUnitSection :
    ContMDiff IB (IB.prod IG) ∞ (trivialBundleUnitSection (B := B) IB IG G) :=
  (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).symm.contMDiff.comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] in
theorem trivialBundleFiberProj_unitSection (b : B) :
    trivialBundleFiberProj (B := B) IB IG G (trivialBundleUnitSection (B := B) IB IG G b) = 1 := by
  change (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG ((ManifoldTotalSpace.diffeomorphProd ∞ B G
    IB IG).symm (b, (1 : G)))).2 = 1; rw [Diffeomorph.apply_symm_apply]

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] in
/-- Pulling the canonical flat connection on `B × G` back along the unit section `b ↦ (b, 1)`
yields the zero form (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem mpullback_trivialBundleUnitSection_flatConnection :
    SmoothForm.mpullback (trivialBundleUnitSection (B := B) IB IG G)
        (contMDiff_trivialBundleUnitSection (B := B) IB IG G)
        (trivialBundleFlatConnection (B := B) IB IG G).toForm = 0 := by
  let s := trivialBundleUnitSection (B := B) IB IG G
  let gProj := trivialBundleFiberProj (B := B) IB IG G
  refine SmoothBundleForm.ext fun b v ↦ ?_; rw [SmoothForm.mpullback_apply]
  change (leftMaurerCartanForm gProj).1 (s b) (fun i ↦ mfderiv IB (IB.prod IG) s b (v i)) = 0
  rw [leftMaurerCartanForm_apply]
  have hc := mfderiv_comp_apply_of_eq b (gProj.contMDiff.mdifferentiable (by simp) (s b))
    (((contMDiff_trivialBundleUnitSection (B := B) IB IG G).mdifferentiable (by simp)) b) rfl (v 0)
  have hconst : (⇑gProj ∘ s) = fun _ : B ↦ gProj (s b) := funext fun y ↦
    (trivialBundleFiberProj_unitSection (B := B) IB IG G y).trans
      (trivialBundleFiberProj_unitSection (B := B) IB IG G b).symm
  rw [show mfderiv (IB.prod IG) IG gProj (s b) (mfderiv IB (IB.prod IG) s b (v 0)) = 0 by
    rw [← hc, mfderiv_congr hconst, mfderiv_const, zero_apply], map_zero]; rfl

variable {IB IG G}

/-- Principal connection on `B × G` obtained by adding `Ad_{g⁻¹}(π^* a)` for `a ∈ Ω¹(B, 𝔤)` to
the flat Maurer-Cartan connection. -/
def trivialBundleConnectionOfBaseForm (a : SmoothForm IB B (AdjointLieFiber IG G) 1) :
    PrincipalConnection IB IG G (Bundle.Trivial B G) :=
  let gProj := trivialBundleFiberProj (B := B) IB IG G
  let formRaw : TotalSpaceLieForm IB IG G (Bundle.Trivial B G) 1 :=
    ⟨fun x ↦ (AdjointLieFiber.adjointCLM IG (gProj x)⁻¹).compContinuousAlternatingMap
        ((SmoothForm.mpullback totalProj contMDiff_totalProj a).1 x),
      TauCeti.IsSmoothForm.mem_smoothBundleForms
        (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x w ↦ by
          have hform := TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
            (SmoothForm.mpullback (I := IB.prod IG) (I' := IB)
              (totalProj (G := G) (P := Bundle.Trivial B G))
              (contMDiff_totalProj (IB := IB) (IG := IG) (G := G) (P := Bundle.Trivial B G))
              a).isSmoothForm x w
          have hg_inv : ContMDiffAt (IB.prod IG) IG ∞ (fun y ↦ (gProj y)⁻¹) x :=
            ((contMDiff_inv IG ∞).comp gProj.contMDiff).contMDiffAt
          exact (hg_inv.smul hform).congr_of_eventuallyEq (.of_forall fun y ↦ by
            simp [ContinuousLinearMap.compContinuousAlternatingMap_coe,
              AdjointLieFiber.adjointCLM_apply]))⟩
  let η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := Bundle.Trivial B G) 1 :=
    ⟨formRaw, (mem_horizontalAdForms_iff formRaw).mpr ((isHorizontalAdForm_def formRaw).mpr
      (by
        rw [isHorizontalForm_def, isRightEquivariantForm_def]
        refine ⟨fun x v ⟨i, hi⟩ ↦ ?_, fun h x v ↦ ?_⟩
        · fin_cases i
          have h0 : mfderiv (IB.prod IG) IB totalProj x (v 0) = 0 :=
            LinearMap.mem_ker.mp (isVerticalTangent_iff.mp hi)
          change (AdjointLieFiber.adjointCLM IG (gProj x)⁻¹)
            ((SmoothForm.mpullback totalProj contMDiff_totalProj a).1 x v) = 0
          rw [SmoothForm.mpullback_apply, (a.1 (totalProj x)).map_coord_zero (0 : Fin 1) h0,
            map_zero]
        · rw [TauCeti.mpullback_apply (I := IB.prod IG) (I' := IB.prod IG)]
          change (AdjointLieFiber.adjointCLM IG (gProj (op h • x))⁻¹)
            ((SmoothForm.mpullback totalProj contMDiff_totalProj a).1 (op h • x) _) =
            h⁻¹ • (AdjointLieFiber.adjointCLM IG (gProj x)⁻¹)
              ((SmoothForm.mpullback totalProj contMDiff_totalProj a).1 x v)
          rw [AdjointLieFiber.adjointCLM_apply, AdjointLieFiber.adjointCLM_apply,
            SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
          have hcomp : (totalProj (G := G) (P := Bundle.Trivial B G) ∘ fun y ↦ op h • y) =
              totalProj := funext (totalProj_op_smul h)
          have hsmul : ContMDiff (IB.prod IG) (IB.prod IG) ∞
              (fun y : ManifoldTotalSpace G (Bundle.Trivial B G) ↦ op h • y) :=
            contMDiff_const_smul (I := IB.prod IG)
              (M := ManifoldTotalSpace G (Bundle.Trivial B G)) (n := ∞) (op h)
          have hmf (i : Fin 1) : mfderiv (IB.prod IG) IB totalProj (op h • x)
              (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y) x (v i)) =
              mfderiv (IB.prod IG) IB totalProj x (v i) := by
            rw [← mfderiv_comp_apply_of_eq x ((contMDiff_totalProj _).mdifferentiableAt (by simp))
              ((hsmul.mdifferentiable (by simp)) x) rfl (v i), hcomp]
          have ha_eq : a.1 (totalProj (op h • x))
              (fun i ↦ mfderiv (IB.prod IG) IB totalProj (op h • x)
                (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y) x (v i))) =
              a.1 (totalProj x) (fun i ↦ mfderiv (IB.prod IG) IB totalProj x (v i)) := by
            have haux : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (w₁ : Fin 1 → TangentSpace IB b₁)
                (w₂ : Fin 1 → TangentSpace IB b₂) (hw : ∀ i, hb ▸ w₁ i = w₂ i),
                a.1 b₁ w₁ = a.1 b₂ w₂ := by
              rintro _ _ rfl w₁ w₂ hw; exact congrArg (a.1 _) (funext hw)
            have htriv : ∀ {b₁ b₂ : B} (u₁ : TangentSpace IB b₁) (u₂ : TangentSpace IB b₂)
                (heq : b₁ = b₂), (u₁ : EB) = (u₂ : EB) → heq ▸ u₁ = u₂ := by
              rintro _ _ u₁ u₂ rfl hu; exact hu
            exact haux _ _ (totalProj_op_smul h x) _ _ fun i ↦ htriv _ _ _ (hmf i)
          rw [ha_eq]
          change (trivialBundleFiberProj (B := B) IB IG G (op h • x))⁻¹ • _ = _
          rw [trivialBundleFiberProj_op_smul, mul_inv_rev, mul_smul]))⟩
  η +ᵥ trivialBundleFlatConnection IB IG G

theorem trivialBundleConnectionOfBaseForm_toForm_apply
    (a : SmoothForm IB B (AdjointLieFiber IG G) 1)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (v : Fin 1 → TangentSpace (IB.prod IG) x) :
    (trivialBundleConnectionOfBaseForm a).toForm.1 x v =
      (trivialBundleFlatConnection IB IG G).toForm.1 x v + (trivialBundleFiberProj IB IG G x)⁻¹ •
        (SmoothForm.mpullback totalProj contMDiff_totalProj a).1 x v := by
  dsimp only [trivialBundleConnectionOfBaseForm, vadd_connection_toForm]
  simp [AdjointLieFiber.adjointCLM_apply]

/-- Pulling `trivialBundleConnectionOfBaseForm a` back along the unit section `b ↦ (b, 1)`
recovers `a` (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem mpullback_trivialBundleUnitSection_connectionOfBaseForm
    (a : SmoothForm IB B (AdjointLieFiber IG G) 1) :
    SmoothForm.mpullback (trivialBundleUnitSection (B := B) IB IG G)
        (contMDiff_trivialBundleUnitSection (B := B) IB IG G)
        (trivialBundleConnectionOfBaseForm a).toForm = a := by
  let s := trivialBundleUnitSection (B := B) IB IG G
  have hproj_s : ∀ b : B, totalProj (s b) = b := fun b ↦ by
    dsimp only [s]; rw [trivialBundleUnitSection_apply, totalProj_homeomorph]
  refine SmoothBundleForm.ext fun b v ↦ ?_
  rw [SmoothForm.mpullback_apply, trivialBundleConnectionOfBaseForm_toForm_apply,
    trivialBundleFiberProj_unitSection, inv_one, one_smul]
  have hflat : (trivialBundleFlatConnection (B := B) IB IG G).toForm.1 (s b)
      (fun i ↦ mfderiv IB (IB.prod IG) s b (v i)) = 0 := by
    have h0 := congrArg (fun φ : SmoothForm IB B (AdjointLieFiber IG G) 1 ↦ φ.1 b v)
      (mpullback_trivialBundleUnitSection_flatConnection (B := B) IB IG G)
    rwa [SmoothForm.mpullback_apply] at h0
  rw [hflat, zero_add, SmoothForm.mpullback_apply, show (fun i : Fin 1 ↦ mfderiv (IB.prod IG) IB
      totalProj (s b) (mfderiv IB (IB.prod IG) s b (v i))) = v from funext fun i ↦ by
    fin_cases i; exact mfderiv_totalProj_section_apply
      (((contMDiff_trivialBundleUnitSection (B := B) IB IG G).mdifferentiable (by simp)) b)
      (.of_forall hproj_s) (v 0)]
  exact congrArg (fun y : B ↦ a.1 y v) (hproj_s b)

private noncomputable def witnessBaseForm (ξ₀ : GroupLieAlgebra IG G) :
    SmoothForm 𝓘(ℝ, Space3) Space3 (AdjointLieFiber IG G) 1 :=
  let p0 : Space3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap
  let p1 : Space3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap
  let f : Space3 → Space3 →L[ℝ] AdjointLieFiber IG G := fun b ↦ (p1 b • p0).smulRight ⟨ξ₀⟩
  have hf : ContMDiff 𝓘(ℝ, Space3) 𝓘(ℝ, Space3 →L[ℝ] AdjointLieFiber IG G) ∞ f :=
    (((ContinuousLinearMap.smulRightL ℝ Space3 (AdjointLieFiber IG G)).flip ⟨ξ₀⟩).contDiff.comp
      (p1.contDiff.smul contDiff_const)).contMDiff
  SmoothForm.degreeOneEquiv.symm ⟨f, fun b₀ ↦ by
    rw [contMDiffAt_hom_bundle]; exact ⟨contMDiffAt_id, (hf b₀).congr_of_eventuallyEq (.of_forall
      fun y ↦ ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.inCoordinates]; rfl)⟩⟩

private noncomputable def nonFlatConnectionOfGenerator (ξ₀ : GroupLieAlgebra IG G) :
    PrincipalConnection 𝓘(ℝ, Space3) IG G (Bundle.Trivial Space3 G) :=
  trivialBundleConnectionOfBaseForm (witnessBaseForm ξ₀)

private theorem curvatureForm_nonFlatConnectionOfGenerator_ne_zero
    {ξ₀ : GroupLieAlgebra IG G} (hξ₀ : ξ₀ ≠ 0) :
    curvatureForm (nonFlatConnectionOfGenerator ξ₀) ≠ 0 := by
  intro hcurv0
  let s := trivialBundleUnitSection (B := Space3) 𝓘(ℝ, Space3) IG G
  let hs := contMDiff_trivialBundleUnitSection (B := Space3) 𝓘(ℝ, Space3) IG G
  have hpb_F : SmoothForm.mpullback s hs (curvatureForm (nonFlatConnectionOfGenerator ξ₀)) = 0 := by
    rw [hcurv0]; exact map_zero _
  rw [curvatureForm_def, map_add, map_smul,
    ← SmoothForm.mextDerivₗ_mpullback s hs 1 (nonFlatConnectionOfGenerator ξ₀).toForm,
    SmoothForm.mpullback_wedgeWith (k := 1) (l := 1) (AdjointLieFiber.lieBracketCLM IG G) s hs,
    show SmoothForm.mpullback s hs (nonFlatConnectionOfGenerator ξ₀).toForm = witnessBaseForm ξ₀
      from mpullback_trivialBundleUnitSection_connectionOfBaseForm (witnessBaseForm ξ₀)] at hpb_F
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let e₁ : Space3 := EuclideanSpace.single 1 1
  let V₀ : (y : Space3) → TangentSpace 𝓘(ℝ, Space3) y := fun _ ↦ e₀
  let V₁ : (y : Space3) → TangentSpace 𝓘(ℝ, Space3) y := fun _ ↦ e₁
  have hV₀ : MDifferentiableAt 𝓘(ℝ, Space3) 𝓘(ℝ, Space3).tangent (T% V₀) 0 :=
    (contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const (𝕜 := ℝ) (n := ∞))).mdifferentiable
      (by simp) 0
  have hV₁ : MDifferentiableAt 𝓘(ℝ, Space3) 𝓘(ℝ, Space3).tangent (T% V₁) 0 :=
    (contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const (𝕜 := ℝ) (n := ∞))).mdifferentiable
      (by simp) 0
  have heval0 := congrArg (fun φ : SmoothForm 𝓘(ℝ, Space3) Space3 (AdjointLieFiber IG G) 2 ↦
    φ.1 (0 : Space3) ![V₀ 0, V₁ 0]) hpb_F
  change (mextDerivₗ 𝓘(ℝ, Space3) 1 (witnessBaseForm ξ₀)).1 0 ![V₀ 0, V₁ 0] + (2 : ℝ)⁻¹ •
    (((SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G)) (witnessBaseForm ξ₀))
      (witnessBaseForm ξ₀)).1 0 ![V₀ 0, V₁ 0] = 0 at heval0
  have hbase_eval (y : Space3) (w : TangentSpace 𝓘(ℝ, Space3) y) : (witnessBaseForm ξ₀).1 y ![w] =
      ((y.ofLp 1 : ℝ) * ((w : Space3).ofLp 0 : ℝ)) • (⟨ξ₀⟩ : AdjointLieFiber IG G) := by
    dsimp only [witnessBaseForm]; rw [SmoothForm.degreeOneEquiv_symm_apply_apply]
    let w' : Space3 := w
    change (((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap y) •
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap).smulRight
        (⟨ξ₀⟩ : AdjointLieFiber IG G)) : Space3 →L[ℝ] AdjointLieFiber IG G) w' = _
    simp [mul_smul]; rfl
  have hw0 : (witnessBaseForm ξ₀).1 (0 : Space3) = 0 := ContinuousAlternatingMap.ext fun w ↦ by
    rw [show w = ![w 0] from funext fun i ↦ by fin_cases i; rfl, hbase_eval]
    change (((0 : Space3).ofLp 1 : ℝ) * ((w 0 : Space3).ofLp 0 : ℝ)) •
      (⟨ξ₀⟩ : AdjointLieFiber IG G) = 0; simp
  have hwedge0 : (((SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G))
      (witnessBaseForm ξ₀)) (witnessBaseForm ξ₀)).1 0 ![V₀ 0, V₁ 0] = 0 := by
    rw [SmoothForm.wedgeWith_apply, hw0]; simp
  rw [hwedge0, smul_zero, add_zero, TauCeti.mextDerivₗ_apply, TauCeti.mextDeriv_apply_one
    ((witnessBaseForm ξ₀).mdifferentiableAt (0 : Space3)) hV₀ hV₁] at heval0
  have hconst_e0 : (fun y : Space3 ↦ (witnessBaseForm ξ₀).1 y ![V₁ y]) = fun _ ↦ 0 :=
    funext fun y ↦ by
      rw [hbase_eval]; change ((y.ofLp 1 : ℝ) * (e₁.ofLp 0 : ℝ)) • (⟨ξ₀⟩ : AdjointLieFiber IG G) = 0
      simp [e₁]
  have hlin_e1 : (fun y : Space3 ↦ (witnessBaseForm ξ₀).1 y ![V₀ y]) =
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap.smulRight
        (⟨ξ₀⟩ : AdjointLieFiber IG G) : Space3 →L[ℝ] AdjointLieFiber IG G) := funext fun y ↦ by
    rw [hbase_eval]; change ((y.ofLp 1 : ℝ) * (e₀.ofLp 0 : ℝ)) • (⟨ξ₀⟩ : AdjointLieFiber IG G) = _
    simp [e₀]
  have hd_lin : mvfderiv 𝓘(ℝ, Space3) ((EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 3)).toContinuousLinearMap.smulRight (⟨ξ₀⟩ : AdjointLieFiber IG G) :
      Space3 →L[ℝ] AdjointLieFiber IG G) (0 : Space3) (V₁ 0) = (⟨ξ₀⟩ : AdjointLieFiber IG G) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ContinuousLinearMap.mfderiv_eq]
    change (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap.smulRight
      (⟨ξ₀⟩ : AdjointLieFiber IG G)) : Space3 →L[ℝ] AdjointLieFiber IG G) e₁ = _
    simp [ContinuousLinearMap.smulRight_apply, e₁]
  have hd_const : mvfderiv 𝓘(ℝ, Space3) (fun _ : Space3 ↦ (0 : AdjointLieFiber IG G))
      (0 : Space3) = 0 := mvfderiv_const (I := 𝓘(ℝ, Space3)) (0 : AdjointLieFiber IG G)
  rw [hconst_e0, hlin_e1, VectorField.mlieBracket_const_model_space (𝕜 := ℝ) e₀ e₁ 0,
    hd_const, zero_apply, zero_sub, hd_lin,
    show (witnessBaseForm ξ₀).1 (0 : Space3) ![(0 : TangentSpace 𝓘(ℝ, Space3) (0 : Space3))] = 0
      from by rw [hw0]; rfl, sub_zero, neg_eq_zero] at heval0
  exact hξ₀ (congrArg AdjointLieFiber.val heval0)

end TrivialBundleConnections

/-- The Lie algebra `𝔰𝔲(2)` is nontrivial (`dim 𝔰𝔲(2) = 3 > 0`). -/
theorem nontrivial_groupLieAlgebra_su2 : Nontrivial (GroupLieAlgebra su2Model TauCeti.SU2) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have hdim : Module.finrank ℝ SU2ChartModel = 0 :=
    Module.finrank_zero_of_subsingleton (R := ℝ) (M := GroupLieAlgebra su2Model TauCeti.SU2)
  have _ : Subsingleton SU2ChartModel := Module.finrank_zero_iff.mp hdim
  let c := chartAt SU2ChartModel (1 : TauCeti.SU2)
  have hsrc_sub : c.source.Subsingleton := fun _ hx _ hy ↦ c.injOn hx hy (Subsingleton.elim _ _)
  have hsrc_eq : c.source = {(1 : TauCeti.SU2)} :=
    hsrc_sub.eq_singleton_of_mem (mem_chart_source SU2ChartModel (1 : TauCeti.SU2))
  have huniv : ({(1 : TauCeti.SU2)} : Set TauCeti.SU2) = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, hsrc_eq ▸ c.open_source⟩ (singleton_nonempty _)
  have hne : TauCeti.SU2.torusHom (-1 : Circle) ≠ (1 : TauCeti.SU2) := fun heq ↦ by
    have htr := congrArg (fun g : TauCeti.SU2 ↦ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) heq
    rw [TauCeti.SU2.coe_torusHom, TauCeti.SU2.trace_torusMatrix] at htr
    simp only [Circle.coe_neg, Circle.coe_one, inv_neg, inv_one] at htr; norm_num at htr
  exact hne (mem_singleton_iff.mp (huniv.symm ▸ mem_univ _))

/-- A fixed nonzero Lie algebra element in `GroupLieAlgebra su2Model TauCeti.SU2`. -/
def su2WitnessGenerator : GroupLieAlgebra su2Model TauCeti.SU2 :=
  let _ := nontrivial_groupLieAlgebra_su2
  (exists_ne (0 : GroupLieAlgebra su2Model TauCeti.SU2)).choose

theorem su2WitnessGenerator_ne_zero : su2WitnessGenerator ≠ 0 :=
  let _ := nontrivial_groupLieAlgebra_su2
  (exists_ne (0 : GroupLieAlgebra su2Model TauCeti.SU2)).choose_spec

/-- Explicit non-flat principal `SU(2)`-connection on `Space3 × SU(2)` with base 1-form
`a(x) = x₁ ξ₀ dx₀`. -/
def su2NonFlatConnection :
    PrincipalConnection 𝓘(ℝ, Space3) su2Model TauCeti.SU2 (Bundle.Trivial Space3 TauCeti.SU2) :=
  nonFlatConnectionOfGenerator su2WitnessGenerator

/-- The non-flat `SU(2)` connection has non-vanishing curvature `F(A) ≠ 0`. -/
theorem curvatureForm_su2NonFlatConnection_ne_zero : curvatureForm su2NonFlatConnection ≠ 0 :=
  curvatureForm_nonFlatConnectionOfGenerator_ne_zero su2WitnessGenerator_ne_zero

theorem su2NonFlatConnection_ne_flat :
    su2NonFlatConnection ≠ trivialBundleFlatConnection 𝓘(ℝ, Space3) su2Model TauCeti.SU2 := by
  intro heq; apply curvatureForm_su2NonFlatConnection_ne_zero; rw [heq]
  exact curvatureForm_trivialBundleFlatConnection 𝓘(ℝ, Space3) su2Model TauCeti.SU2

private theorem su2Trivial_nonempty :
    Nonempty (ManifoldTotalSpace TauCeti.SU2 (Bundle.Trivial Space3 TauCeti.SU2)) :=
  ⟨ManifoldTotalSpace.homeomorph TauCeti.SU2 (Bundle.Trivial Space3 TauCeti.SU2) ⟨0, 1⟩⟩

theorem not_isPrincipalConnection_su2NonFlat_add :
    ¬ IsPrincipalConnection (su2NonFlatConnection.toForm + su2NonFlatConnection.toForm) :=
  not_isPrincipalConnection_add nontrivial_groupLieAlgebra_su2 su2Trivial_nonempty
    su2NonFlatConnection su2NonFlatConnection

/-- Difference `su2NonFlatConnection - su2NonFlatConnection` (written `A + (-1 : ℝ) • A`) is not
a principal connection (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem not_isPrincipalConnection_su2NonFlat_sub :
    ¬ IsPrincipalConnection
      (su2NonFlatConnection.toForm + (-1 : ℝ) • su2NonFlatConnection.toForm) :=
  not_isPrincipalConnection_add_neg_one_smul nontrivial_groupLieAlgebra_su2 su2Trivial_nonempty
    su2NonFlatConnection su2NonFlatConnection

theorem not_isPrincipalConnection_su2NonFlat_add_flat :
    ¬ IsPrincipalConnection (su2NonFlatConnection.toForm +
      (trivialBundleFlatConnection (B := Space3) 𝓘(ℝ, Space3) su2Model TauCeti.SU2).toForm) :=
  not_isPrincipalConnection_add nontrivial_groupLieAlgebra_su2 su2Trivial_nonempty
    su2NonFlatConnection
    (trivialBundleFlatConnection (B := Space3) 𝓘(ℝ, Space3) su2Model TauCeti.SU2)

/-- Difference `su2NonFlatConnection - trivialBundleFlatConnection` (written `A + (-1 : ℝ) • A₀`)
is not a principal connection (`Remark \ref{affineremark}`, `SciPostversion2__1_.tex:224`). -/
theorem not_isPrincipalConnection_su2NonFlat_sub_flat :
    ¬ IsPrincipalConnection (su2NonFlatConnection.toForm +
      (-1 : ℝ) • (trivialBundleFlatConnection (B := Space3) 𝓘(ℝ, Space3) su2Model
        TauCeti.SU2).toForm) :=
  not_isPrincipalConnection_add_neg_one_smul nontrivial_groupLieAlgebra_su2 su2Trivial_nonempty
    su2NonFlatConnection
    (trivialBundleFlatConnection (B := Space3) 𝓘(ℝ, Space3) su2Model TauCeti.SU2)

end NonDegenerateWitness

end Papers.arxiv_2502_16151
