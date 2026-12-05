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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Lie.Basic
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Core Definitions for Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions

This module defines the foundational carriers used throughout the formalization of Borsboom and
Posthuma (arXiv:2502.16151):

* `AdjointLieFiber IG G`: a nominal normed/Lie/adjoint-action wrapper around
  `GroupLieAlgebra IG G`, avoiding orphan global instances on the model normed space `EG`.
* `AdjointLieSection`, `AdjointLieForm`, `TotalSpaceLieForm`: smooth sections and differential forms
  with values in the associated adjoint bundle `Ad(P) = P ×_Ad 𝔤` and on the total space `P`.
* `IsRightEquivariantForm`, `IsHorizontalForm`, `IsHorizontalAdForm`, `HorizontalAdForm`:
  horizontal forms of type `Ad` on a smooth principal bundle `P → B`.
* `IsPrincipalConnection`, `PrincipalConnection`, `curvatureForm`: principal connection 1-forms
  `A ∈ Ω¹(P, 𝔤)` and their curvature 2-forms `F(A) = dA + (1/2) [A ∧ A]`.
* `Space3`, `CompactSpace3`, `CompactBoundary3`, `CompactGaugeGroup`,
  `boundaryConstantGaugeSubgroup`, `boundaryTrivialGaugeSubgroup`, `CompactLieGaugeAlg`,
  `boundaryConstantLieSubalgebra`, `boundaryZeroLieIdeal`: the compactified spatial 3-ball `D³`
  with celestial 2-sphere boundary `S²`, smooth gauge groups, and asymptotic boundary subalgebras.
-/

public section

noncomputable section

open Bundle Manifold Metric MulOpposite Set TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2502_16151

/-! ### Adjoint Lie Algebra Fiber Wrapper -/

section AdjointLieFiber

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- A single-field wrapper around `GroupLieAlgebra IG G` carrying the normed vector space, Lie
algebra, and smooth adjoint `G`-action without creating orphan instances on the model space `EG`. -/
@[ext]
structure AdjointLieFiber where
  /-- The underlying Lie algebra element in `GroupLieAlgebra IG G = TangentSpace IG (1 : G)`. -/
  val : GroupLieAlgebra IG G

variable {IG G}

/-- Expose `x.val : GroupLieAlgebra IG G` directly in the normed tangent model space `EG`. -/
abbrev AdjointLieFiber.asModel (x : AdjointLieFiber IG G) : EG :=
  x.val

@[ext]
theorem AdjointLieFiber.ext_asModel {x y : AdjointLieFiber IG G}
    (h : x.asModel = y.asModel) : x = y := by
  cases x
  cases y
  congr

/-- Transfer the normed additive commutative group structure from `EG = GroupLieAlgebra IG G`.
All topological, uniform, metric, and additive group instances derive from this single instance. -/
instance instNormedAddCommGroupAdjointLieFiber :
    NormedAddCommGroup (AdjointLieFiber IG G) where
  add x y := ⟨x.asModel + y.asModel⟩
  add_assoc x y z := AdjointLieFiber.ext_asModel (add_assoc x.asModel y.asModel z.asModel)
  zero := ⟨(0 : EG)⟩
  zero_add x := AdjointLieFiber.ext_asModel (zero_add x.asModel)
  add_zero x := AdjointLieFiber.ext_asModel (add_zero x.asModel)
  nsmul n x := ⟨n • x.asModel⟩
  nsmul_zero x := AdjointLieFiber.ext_asModel (zero_nsmul x.asModel)
  nsmul_succ n x := AdjointLieFiber.ext_asModel (succ_nsmul x.asModel n)
  neg x := ⟨-x.asModel⟩
  sub x y := ⟨x.asModel - y.asModel⟩
  sub_eq_add_neg x y := AdjointLieFiber.ext_asModel (sub_eq_add_neg x.asModel y.asModel)
  zsmul n x := ⟨n • x.asModel⟩
  zsmul_zero' x := congrArg (fun v : EG ↦ (⟨v⟩ : AdjointLieFiber IG G))
    (SubNegMonoid.zsmul_zero' x.asModel)
  zsmul_succ' n x := congrArg (fun v : EG ↦ (⟨v⟩ : AdjointLieFiber IG G))
    (SubNegMonoid.zsmul_succ' n x.asModel)
  zsmul_neg' n x := congrArg (fun v : EG ↦ (⟨v⟩ : AdjointLieFiber IG G))
    (SubNegMonoid.zsmul_neg' n x.asModel)
  neg_add_cancel x := AdjointLieFiber.ext_asModel (neg_add_cancel x.asModel)
  add_comm x y := AdjointLieFiber.ext_asModel (add_comm x.asModel y.asModel)
  norm x := ‖x.asModel‖
  dist x y := dist x.asModel y.asModel
  dist_self x := dist_self x.asModel
  dist_comm x y := dist_comm x.asModel y.asModel
  dist_triangle x y z := dist_triangle x.asModel y.asModel z.asModel
  edist x y := edist x.asModel y.asModel
  edist_dist x y := edist_dist x.asModel y.asModel
  eq_of_dist_eq_zero h := AdjointLieFiber.ext_asModel (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.asModel y.asModel = ‖-x.asModel + y.asModel‖
    exact dist_eq_norm_neg_add x.asModel y.asModel

/-- Real normed vector space structure on `AdjointLieFiber IG G`. -/
instance instNormedSpaceAdjointLieFiber :
    NormedSpace ℝ (AdjointLieFiber IG G) where
  smul r x := ⟨r • x.asModel⟩
  one_smul x := AdjointLieFiber.ext_asModel (one_smul ℝ x.asModel)
  mul_smul r s x := AdjointLieFiber.ext_asModel (mul_smul r s x.asModel)
  smul_zero r := AdjointLieFiber.ext_asModel (smul_zero r)
  smul_add r x y := AdjointLieFiber.ext_asModel (smul_add r x.asModel y.asModel)
  add_smul r s x := AdjointLieFiber.ext_asModel (add_smul r s x.asModel)
  zero_smul x := AdjointLieFiber.ext_asModel (zero_smul ℝ x.asModel)
  norm_smul_le r x := norm_smul_le r x.asModel

theorem AdjointLieFiber.asModel_zero : (0 : AdjointLieFiber IG G).asModel = 0 := (rfl)

theorem AdjointLieFiber.asModel_add (x y : AdjointLieFiber IG G) :
    (x + y).asModel = x.asModel + y.asModel := (rfl)

theorem AdjointLieFiber.asModel_neg (x : AdjointLieFiber IG G) :
    (-x).asModel = -x.asModel := (rfl)

theorem AdjointLieFiber.asModel_sub (x y : AdjointLieFiber IG G) :
    (x - y).asModel = x.asModel - y.asModel := (rfl)

theorem AdjointLieFiber.asModel_smul (r : ℝ) (x : AdjointLieFiber IG G) :
    (r • x).asModel = r • x.asModel := (rfl)

@[simp]
theorem AdjointLieFiber.val_zero : ((0 : AdjointLieFiber IG G).val : EG) = 0 := (rfl)

@[simp]
theorem AdjointLieFiber.val_add (x y : AdjointLieFiber IG G) :
    ((x + y).val : EG) = (x.val : EG) + (y.val : EG) := (rfl)

@[simp]
theorem AdjointLieFiber.val_neg (x : AdjointLieFiber IG G) :
    ((-x).val : EG) = -(x.val : EG) := (rfl)

@[simp]
theorem AdjointLieFiber.val_sub (x y : AdjointLieFiber IG G) :
    ((x - y).val : EG) = (x.val : EG) - (y.val : EG) := (rfl)

@[simp]
theorem AdjointLieFiber.val_smul (r : ℝ) (x : AdjointLieFiber IG G) :
    ((r • x).val : EG) = r • (x.val : EG) := (rfl)

@[simp]
theorem AdjointLieFiber.norm_def (x : AdjointLieFiber IG G) : ‖x‖ = ‖x.asModel‖ := (rfl)

@[simp]
theorem AdjointLieFiber.dist_def (x y : AdjointLieFiber IG G) :
    dist x y = dist x.asModel y.asModel := (rfl)

variable (IG G) in
/-- Canonical linear isometry equivalence identifying `AdjointLieFiber IG G` with the tangent
model space `EG`. -/
def AdjointLieFiber.toModelEquiv : AdjointLieFiber IG G ≃ₗᵢ[ℝ] EG where
  toFun x := x.asModel
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem AdjointLieFiber.toModelEquiv_apply (x : AdjointLieFiber IG G) :
    AdjointLieFiber.toModelEquiv IG G x = x.asModel := (rfl)

@[simp]
theorem AdjointLieFiber.toModelEquiv_symm_apply (v : EG) :
    (AdjointLieFiber.toModelEquiv IG G).symm v = ⟨v⟩ := (rfl)

instance instCompleteSpaceAdjointLieFiber [CompleteSpace EG] :
    CompleteSpace (AdjointLieFiber IG G) :=
  (AdjointLieFiber.toModelEquiv IG G).toIsometryEquiv.completeSpace

instance instFiniteDimensionalAdjointLieFiber [FiniteDimensional ℝ EG] :
    FiniteDimensional ℝ (AdjointLieFiber IG G) :=
  (AdjointLieFiber.toModelEquiv IG G).symm.toLinearEquiv.finiteDimensional

section LieAlgebra

instance instBracketAdjointLieFiber :
    Bracket (AdjointLieFiber IG G) (AdjointLieFiber IG G) where
  bracket x y := ⟨⁅x.val, y.val⁆⟩

@[simp]
theorem AdjointLieFiber.val_bracket (x y : AdjointLieFiber IG G) :
    ⁅x, y⁆.val = ⁅x.val, y.val⁆ := (rfl)

variable [CompleteSpace EG] [LieGroup IG ∞ G]

instance instLieRingAdjointLieFiber : LieRing (AdjointLieFiber IG G) where
  toAddCommGroup := instNormedAddCommGroupAdjointLieFiber.toAddCommGroup
  toBracket := instBracketAdjointLieFiber
  add_lie x y z := by
    have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
    have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    apply AdjointLieFiber.ext
    exact add_lie x.val y.val z.val
  lie_add x y z := by
    have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
    have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    apply AdjointLieFiber.ext
    exact lie_add x.val y.val z.val
  lie_self x := by
    have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
    have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    apply AdjointLieFiber.ext
    exact lie_self x.val
  leibniz_lie x y z := by
    have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
    have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    apply AdjointLieFiber.ext
    exact leibniz_lie x.val y.val z.val

instance instLieAlgebraAdjointLieFiber : LieAlgebra ℝ (AdjointLieFiber IG G) where
  toModule := instNormedSpaceAdjointLieFiber.toModule
  lie_smul c x y := by
    have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
    have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    apply AdjointLieFiber.ext
    exact lie_smul c x.val y.val

section LieEquiv

variable (IG G) [LieGroup IG (minSmoothness ℝ 3) G] in
/-- Canonical Lie algebra isomorphism `AdjointLieFiber IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G`. -/
def AdjointLieFiber.toLieEquiv : AdjointLieFiber IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp]
theorem AdjointLieFiber.toLieEquiv_apply [LieGroup IG (minSmoothness ℝ 3) G]
    (x : AdjointLieFiber IG G) :
    AdjointLieFiber.toLieEquiv IG G x = x.val := (rfl)

@[simp]
theorem AdjointLieFiber.toLieEquiv_symm_apply [LieGroup IG (minSmoothness ℝ 3) G]
    (v : GroupLieAlgebra IG G) :
    (AdjointLieFiber.toLieEquiv IG G).symm v = ⟨v⟩ := (rfl)

end LieEquiv

variable (IG G) in
/-- Continuous bilinear Lie bracket on `AdjointLieFiber IG G` when finite-dimensional. -/
def AdjointLieFiber.lieBracketCLM [FiniteDimensional ℝ EG] :
    AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G :=
  let innerMap (x : AdjointLieFiber IG G) :
      AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G :=
    ({ toFun := fun y ↦ ⁅x, y⁆
       map_add' := fun y z ↦ lie_add x y z
       map_smul' := fun c y ↦ lie_smul c x y } :
        AdjointLieFiber IG G →ₗ[ℝ] AdjointLieFiber IG G).toContinuousLinearMap
  ({ toFun := innerMap
     map_add' := fun x y ↦ ContinuousLinearMap.ext fun z ↦ add_lie x y z
     map_smul' := fun c x ↦ ContinuousLinearMap.ext fun z ↦ smul_lie c x z } :
      AdjointLieFiber IG G →ₗ[ℝ]
        (AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G)).toContinuousLinearMap

@[simp]
theorem AdjointLieFiber.lieBracketCLM_apply [FiniteDimensional ℝ EG]
    (x y : AdjointLieFiber IG G) :
    AdjointLieFiber.lieBracketCLM IG G x y = ⁅x, y⁆ := (rfl)

end LieAlgebra

section AdjointAction

instance instDistribMulActionAdjointLieFiber [LieGroup IG 1 G] :
    DistribMulAction G (AdjointLieFiber IG G) where
  smul g x := ⟨TauCeti.Lie.adjointContinuousLinearMap (I := IG) g x.val⟩
  one_smul x := by
    apply AdjointLieFiber.ext
    change TauCeti.Lie.adjointContinuousLinearMap (I := IG) (1 : G) x.val = x.val
    rw [TauCeti.Lie.adjointContinuousLinearMap_one]
    rfl
  mul_smul g h x := by
    apply AdjointLieFiber.ext
    change TauCeti.Lie.adjointContinuousLinearMap (I := IG) (g * h) x.val =
      TauCeti.Lie.adjointContinuousLinearMap (I := IG) g
        (TauCeti.Lie.adjointContinuousLinearMap (I := IG) h x.val)
    rw [TauCeti.Lie.adjointContinuousLinearMap_mul]
    rfl
  smul_zero g := by
    apply AdjointLieFiber.ext
    change TauCeti.Lie.adjointContinuousLinearMap (I := IG) g (0 : GroupLieAlgebra IG G) = 0
    exact map_zero _
  smul_add g x y := by
    apply AdjointLieFiber.ext
    change TauCeti.Lie.adjointContinuousLinearMap (I := IG) g (x.val + y.val) =
      TauCeti.Lie.adjointContinuousLinearMap (I := IG) g x.val +
        TauCeti.Lie.adjointContinuousLinearMap (I := IG) g y.val
    exact map_add _ _ _

@[simp]
theorem AdjointLieFiber.val_gsmul [LieGroup IG 1 G] (g : G) (x : AdjointLieFiber IG G) :
    (g • x).val = TauCeti.Lie.adjointContinuousLinearMap (I := IG) g x.val := (rfl)

instance instSMulCommClassAdjointLieFiber [LieGroup IG 1 G] :
    SMulCommClass G ℝ (AdjointLieFiber IG G) where
  smul_comm g r x := by
    apply AdjointLieFiber.ext
    change TauCeti.Lie.adjointContinuousLinearMap (I := IG) g (r • x.val) =
      r • TauCeti.Lie.adjointContinuousLinearMap (I := IG) g x.val
    exact map_smul _ _ _

instance instContMDiffSMulAdjointLieFiber [LieGroup IG ∞ G] :
    ContMDiffSMul IG 𝓘(ℝ, AdjointLieFiber IG G) ∞ G (AdjointLieFiber IG G) where
  contMDiff_smul := by
    let e : AdjointLieFiber IG G →L[ℝ] EG :=
      (AdjointLieFiber.toModelEquiv IG G).toContinuousLinearEquiv
    let eSymm : EG →L[ℝ] AdjointLieFiber IG G :=
      (AdjointLieFiber.toModelEquiv IG G).symm.toContinuousLinearEquiv
    have he1 : ContMDiff (IG.prod 𝓘(ℝ, AdjointLieFiber IG G)) (IG.prod 𝓘(ℝ, EG)) ∞
        (fun p : G × AdjointLieFiber IG G ↦ (p.1, e p.2)) :=
      contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)
    have hact : ContMDiff (IG.prod 𝓘(ℝ, EG)) 𝓘(ℝ, EG) ∞
        (fun p : G × EG ↦
          (show EG →L[ℝ] EG from TauCeti.Lie.adjointContinuousLinearMap (I := IG) p.1) p.2) :=
      ((TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).comp
        contMDiff_fst).clm_apply contMDiff_snd
    have hfull := eSymm.contMDiff.comp (hact.comp he1)
    exact hfull.congr fun p ↦ AdjointLieFiber.ext (by rfl)

instance instContinuousSMulAdjointLieFiber [LieGroup IG ∞ G] :
    ContinuousSMul G (AdjointLieFiber IG G) where
  continuous_smul :=
    (contMDiff_smul (I := IG) (I' := 𝓘(ℝ, AdjointLieFiber IG G)) (n := ∞)).continuous

variable (IG) in
/-- The continuous linear adjoint action `Ad g : 𝔤 →L[ℝ] 𝔤` on `AdjointLieFiber IG G`. -/
def AdjointLieFiber.adjointCLM [LieGroup IG ∞ G] (g : G) :
    AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G where
  toFun x := g • x
  map_add' x y := smul_add g x y
  map_smul' r x := smul_comm g r x
  cont := continuous_const_smul g

@[simp]
theorem AdjointLieFiber.adjointCLM_apply [LieGroup IG ∞ G] (g : G)
    (x : AdjointLieFiber IG G) :
    AdjointLieFiber.adjointCLM IG g x = g • x := (rfl)

@[simp]
theorem AdjointLieFiber.adjointCLM_one [LieGroup IG ∞ G] :
    AdjointLieFiber.adjointCLM IG (1 : G) =
      ContinuousLinearMap.id ℝ (AdjointLieFiber IG G) :=
  ContinuousLinearMap.ext fun x ↦ by simp

theorem AdjointLieFiber.adjointCLM_mul [LieGroup IG ∞ G] (g h : G) :
    AdjointLieFiber.adjointCLM IG (g * h) =
      (AdjointLieFiber.adjointCLM IG g).comp (AdjointLieFiber.adjointCLM IG h) :=
  ContinuousLinearMap.ext fun x ↦ by simp [mul_smul]

theorem AdjointLieFiber.gsmul_bracket [CompleteSpace EG] [LieGroup IG ∞ G] (g : G)
    (x y : AdjointLieFiber IG G) :
    g • ⁅x, y⁆ = ⁅g • x, g • y⁆ := by
  have : LieGroup IG 3 G := LieGroup.of_le (n := ∞) (by simp)
  have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  apply AdjointLieFiber.ext
  exact TauCeti.Lie.adjointContinuousLinearMap_lie g x.val y.val

variable (IG) in
/-- Adjoint Lie algebra automorphism `Ad g : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤` on `AdjointLieFiber IG G`. -/
def AdjointLieFiber.adjointLieEquiv [CompleteSpace EG] [LieGroup IG ∞ G] (g : G) :
    AdjointLieFiber IG G ≃ₗ⁅ℝ⁆ AdjointLieFiber IG G where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  map_add' x y := smul_add g x y
  map_smul' r x := smul_comm g r x
  map_lie' {x y} := AdjointLieFiber.gsmul_bracket g x y

@[simp]
theorem AdjointLieFiber.adjointLieEquiv_apply [CompleteSpace EG] [LieGroup IG ∞ G] (g : G)
    (x : AdjointLieFiber IG G) :
    AdjointLieFiber.adjointLieEquiv IG g x = g • x := (rfl)

@[simp]
theorem AdjointLieFiber.adjointLieEquiv_symm_apply [CompleteSpace EG] [LieGroup IG ∞ G] (g : G)
    (x : AdjointLieFiber IG G) :
    (AdjointLieFiber.adjointLieEquiv IG g).symm x = g⁻¹ • x := (rfl)

end AdjointAction

end AdjointLieFiber

/-! ### Associated Adjoint Bundle, Forms, and Principal Connections -/

section TotalProj

variable {B G : Type*} {P : B → Type*} [TopologicalSpace (TotalSpace G P)]

/-- Projection from the charted principal bundle total space to the base manifold `B`. -/
def totalProj (x : ManifoldTotalSpace G P) : B :=
  ((ManifoldTotalSpace.homeomorph G P).symm x).proj

theorem totalProj_def :
    totalProj (G := G) (P := P) =
      fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj :=
  (rfl)

theorem totalProj_apply (x : ManifoldTotalSpace G P) :
    totalProj (G := G) (P := P) x =
      ((ManifoldTotalSpace.homeomorph G P).symm x).proj :=
  (rfl)

@[simp]
theorem totalProj_homeomorph (p : TotalSpace G P) :
    totalProj (ManifoldTotalSpace.homeomorph G P p) = p.proj := by
  simp [totalProj]

@[simp]
theorem totalProj_op_smul [∀ b, SMul Gᵐᵒᵖ (P b)] (h : G) (x : ManifoldTotalSpace G P) :
    totalProj (op h • x) = totalProj x := by
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, totalProj_homeomorph, totalProj_homeomorph]

end TotalProj

section PrincipalAndAdjointBundle

variable {EB HB B EG HG : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- Topological additive group structure on fibers of `Ad(P)` inherited from `AdjointLieFiber`. -/
scoped instance instIsTopologicalAddGroupAssociatedAdjoint (b : B) :
    IsTopologicalAddGroup (AssociatedBundle G P (AdjointLieFiber IG G) b) :=
  inferInstanceAs (IsTopologicalAddGroup (AdjointLieFiber IG G))

/-- Continuous scalar multiplication on fibers of `Ad(P)` inherited from `AdjointLieFiber`. -/
scoped instance instContinuousSMulAssociatedAdjoint (b : B) :
    ContinuousSMul ℝ (AssociatedBundle G P (AdjointLieFiber IG G) b) :=
  inferInstanceAs (ContinuousSMul ℝ (AdjointLieFiber IG G))

omit [IsManifold IB ∞ B] [CompleteSpace EG] in
/-- The smooth associated vector bundle `Ad(P) = P ×_Ad 𝔤` is a smooth vector bundle over `B`. -/
theorem adjointLieBundleContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (AdjointLieFiber IG G)
      (AssociatedBundle G P (AdjointLieFiber IG G)) IB :=
  TauCeti.AssociatedBundle.contMDiffVectorBundle IG

/-- Smooth sections of the adjoint bundle `Ad(P) = P ×_Ad 𝔤`. -/
abbrev AdjointLieSection :=
  ContMDiffSection IB (AdjointLieFiber IG G) ∞
    (AssociatedBundle G P (AdjointLieFiber IG G))

/-- Smooth differential `k`-forms on `B` with values in the adjoint bundle `Ad(P)`. -/
abbrev AdjointLieForm (k : ℕ) :=
  SmoothBundleForm IB (AdjointLieFiber IG G)
    (AssociatedBundle G P (AdjointLieFiber IG G)) k

/-- Smooth `𝔤`-valued differential `k`-forms on the total space `P`. -/
abbrev TotalSpaceLieForm (k : ℕ) :=
  SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k

variable {IB IG G P}

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
theorem contMDiff_totalProj :
    ContMDiff (IB.prod IG) IB ∞ (totalProj (G := G) (P := P)) :=
  ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG

/-- A `𝔤`-valued `k`-form `η` on `P` is of type `Ad` (right-equivariant) when
`r_h^* η = Ad_{h⁻¹} ∘ η` for all `h : G`. -/
def IsRightEquivariantForm {k : ℕ}
    (η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k) : Prop :=
  ∀ (h : G) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x),
    TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op h • y) η x v =
      h⁻¹ • η x v

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EG]
  [TauCeti.PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
theorem isRightEquivariantForm_def {k : ℕ}
    (η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k) :
    IsRightEquivariantForm η ↔
      ∀ (h : G) (x : ManifoldTotalSpace G P)
        (v : Fin k → TangentSpace (IB.prod IG) x),
        TauCeti.mpullback (IB.prod IG) (IB.prod IG)
          (fun y : ManifoldTotalSpace G P ↦ op h • y) η x v = h⁻¹ • η x v :=
  Iff.rfl

/-- A tangent vector at `x` in `P` is vertical if it lies in `ker (π_*)`. -/
def IsVerticalTangent (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) : Prop :=
  v ∈ (mfderiv (IB.prod IG) IB (totalProj (G := G) (P := P)) x).ker

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
theorem isVerticalTangent_iff {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} :
    IsVerticalTangent (IB := IB) x v ↔
      v ∈ (mfderiv (IB.prod IG) IB (totalProj (G := G) (P := P)) x).ker :=
  Iff.rfl

omit [IsManifold IB ∞ B] [CompleteSpace EG] [FiniteDimensional ℝ EG] in
theorem isVerticalTangent_iff_exists_fundamental {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} :
    IsVerticalTangent (IB := IB) x v ↔
      ∃ ξ : GroupLieAlgebra IG G,
        v = TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x := by
  rw [IsVerticalTangent, totalProj]
  change v ∈ (mfderiv (IB.prod IG) IB
      (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x).ker ↔
    _
  rw [← TauCeti.PrincipalBundle.range_rightFundamentalLinearMap_eq_ker_mfderiv_proj (IB := IB)
    (IG := IG) (P := P) x, LinearMap.mem_range]
  simp_rw [TauCeti.PrincipalBundle.rightFundamentalLinearMap_apply, eq_comm]

omit [IsManifold IB ∞ B] [CompleteSpace EG] [FiniteDimensional ℝ EG] in
theorem isVerticalTangent_fundamental (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    IsVerticalTangent (IB := IB) x (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x) :=
  isVerticalTangent_iff_exists_fundamental.mpr ⟨ξ, rfl⟩

/-- A `𝔤`-valued `k`-form `η` on `P` is horizontal when it vanishes if any argument is vertical. -/
def IsHorizontalForm {k : ℕ}
    (η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k) : Prop :=
  ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
    (∃ i, IsVerticalTangent (IB := IB) x (v i)) → η x v = 0

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EG]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
theorem isHorizontalForm_def {k : ℕ}
    (η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k) :
    IsHorizontalForm η ↔
      ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
        (∃ i, IsVerticalTangent (IB := IB) x (v i)) → η x v = 0 :=
  Iff.rfl

/-- A smooth `𝔤`-valued `k`-form on `P` is horizontal and of type `Ad`. -/
def IsHorizontalAdForm {k : ℕ} (η : TotalSpaceLieForm IB IG G P k) : Prop :=
  IsHorizontalForm η.1 ∧ IsRightEquivariantForm η.1

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
theorem isHorizontalAdForm_def {k : ℕ} (η : TotalSpaceLieForm IB IG G P k) :
    IsHorizontalAdForm η ↔ IsHorizontalForm η.1 ∧ IsRightEquivariantForm η.1 :=
  Iff.rfl

variable (IB IG G P) in
/-- The real vector space `Ω^k_hor(P, 𝔤)^Ad` of horizontal `k`-forms of type `Ad` on `P`. -/
def horizontalAdForms (k : ℕ) : Submodule ℝ (TotalSpaceLieForm IB IG G P k) where
  carrier := {η | IsHorizontalAdForm η}
  zero_mem' := by
    refine ⟨fun _ _ _ ↦ rfl, fun h x v ↦ ?_⟩
    change TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y)
      (0 : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k) x v =
      h⁻¹ • (0 : AdjointLieFiber IG G)
    rw [TauCeti.mpullback_zero, smul_zero]
    rfl
  add_mem' := by
    intro η₁ η₂ h₁ h₂
    refine ⟨fun x v hv ↦ ?_, fun h x v ↦ ?_⟩
    · simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]
      rw [h₁.1 x v hv, h₂.1 x v hv, add_zero]
    · simp only [SmoothForm.add_toRoughForm]
      rw [TauCeti.mpullback_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        h₁.2 h x v, h₂.2 h x v, ← smul_add]
      rfl
  smul_mem' := by
    intro c η hη
    refine ⟨fun x v hv ↦ ?_, fun h x v ↦ ?_⟩
    · change c • η.1 x v = 0
      rw [hη.1 x v hv, smul_zero]
    · change TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y)
        (c • η.1) x v = h⁻¹ • (c • η.1 x v)
      rw [TauCeti.mpullback_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        hη.2 h x v]
      exact (smul_comm (α := AdjointLieFiber IG G) h⁻¹ c _).symm

/-- Carrier type for `Ω^k_hor(P, 𝔤)^Ad`, horizontal `k`-forms of type `Ad` on `P`. -/
abbrev HorizontalAdForm (k : ℕ) :=
  ↥(horizontalAdForms IB IG G P k)

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
@[ext]
theorem HorizontalAdForm.ext {k : ℕ}
    {η₁ η₂ : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) k}
    (h : ∀ x v, η₁.1.1 x v = η₂.1.1 x v) : η₁ = η₂ :=
  Subtype.ext (SmoothBundleForm.ext h)

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
@[simp]
theorem mem_horizontalAdForms_iff {k : ℕ} (η : TotalSpaceLieForm IB IG G P k) :
    η ∈ horizontalAdForms IB IG G P k ↔ IsHorizontalAdForm η :=
  Iff.rfl

/-- A smooth 1-form `A ∈ Ω¹(P, 𝔤)` is a principal connection when it is right-equivariant of type
`Ad` and reproduces the Lie algebra generators of fundamental vector fields. -/
def IsPrincipalConnection (A : TotalSpaceLieForm IB IG G P 1) : Prop :=
  IsRightEquivariantForm A.1 ∧
    ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
      A.1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] = ⟨ξ⟩

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
theorem isPrincipalConnection_def (A : TotalSpaceLieForm IB IG G P 1) :
    IsPrincipalConnection A ↔
      IsRightEquivariantForm A.1 ∧
        ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
          A.1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] = ⟨ξ⟩ :=
  Iff.rfl

variable (IB IG G P) in
/-- Smooth principal connection 1-forms `Conn(P) ⊂ Ω¹(P, 𝔤)`. -/
@[ext]
structure PrincipalConnection where
  /-- The underlying `𝔤`-valued 1-form on the total space `P`. -/
  toForm : TotalSpaceLieForm IB IG G P 1
  /-- The connection satisfies `Ad`-equivariance and reproduces fundamental vector fields. -/
  isPrincipalConnection : IsPrincipalConnection toForm

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
@[simp]
theorem PrincipalConnection.vertical_eval (A : PrincipalConnection IB IG G P)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    A.toForm.1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] = ⟨ξ⟩ :=
  A.isPrincipalConnection.2 x ξ

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
theorem PrincipalConnection.right_equivariant (A : PrincipalConnection IB IG G P)
    (h : G) (x : ManifoldTotalSpace G P)
    (v : Fin 1 → TangentSpace (IB.prod IG) x) :
    TauCeti.mpullback (IB.prod IG) (IB.prod IG)
        (fun y : ManifoldTotalSpace G P ↦ op h • y) A.toForm.1 x v =
      h⁻¹ • A.toForm.1 x v :=
  A.isPrincipalConnection.1 h x v

/-- The curvature 2-form `F(A) = dA + (1/2) [A ∧ A] ∈ Ω²(P, 𝔤)` of a principal connection `A`. -/
def curvatureForm (A : PrincipalConnection IB IG G P) : TotalSpaceLieForm IB IG G P 2 :=
  TauCeti.mextDerivₗ (IB.prod IG) 1 A.toForm +
    (2⁻¹ : ℝ) • TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) A.toForm A.toForm

omit [TauCeti.PrincipalBundle G P] in
theorem curvatureForm_def (A : PrincipalConnection IB IG G P) :
    curvatureForm A =
      TauCeti.mextDerivₗ (IB.prod IG) 1 A.toForm +
        (2⁻¹ : ℝ) • TauCeti.SmoothForm.wedgeWith
          (AdjointLieFiber.lieBracketCLM IG G) A.toForm A.toForm :=
  (rfl)

omit [TauCeti.PrincipalBundle G P] in
theorem curvatureForm_apply (A : PrincipalConnection IB IG G P)
    (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x) :
    (curvatureForm A).1 x ![v, w] =
      TauCeti.mextDeriv A.toForm.1 x ![v, w] +
        ⁅A.toForm.1 x ![v], A.toForm.1 x ![w]⁆ := by
  have hskew : ⁅A.toForm.1 x ![w], A.toForm.1 x ![v]⁆ =
      -⁅A.toForm.1 x ![v], A.toForm.1 x ![w]⁆ :=
    (lie_skew _ _).symm
  have h1 : (TauCeti.mextDerivₗ (IB.prod IG) 1 A.toForm).1 x ![v, w] =
      TauCeti.mextDeriv A.toForm.1 x ![v, w] := by
    rw [TauCeti.mextDerivₗ_apply]
  have h2 : (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G)
        A.toForm A.toForm).1 x ![v, w] =
      (2 : ℝ) • ⁅A.toForm.1 x ![v], A.toForm.1 x ![w]⁆ := by
    rw [TauCeti.SmoothForm.wedgeWith_apply_one_one]
    simp only [AdjointLieFiber.lieBracketCLM_apply, hskew, sub_neg_eq_add, two_smul]
  simp only [curvatureForm, SmoothForm.add_toRoughForm, SetLike.val_smul,
    Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, h1, h2]
  rw [← mul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end PrincipalAndAdjointBundle

/-! ### Spatial Compactification and Asymptotic Gauge Symmetries -/

section CompactifiedSpace3

/-- Flat 3-dimensional spatial Euclidean slice `Σ ≅ ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Compactified spatial slice `D³` with boundary `∂D³ = S²`. -/
abbrev CompactSpace3 : Type := Metric.closedBall (0 : Space3) 1

/-- Asymptotic celestial boundary 2-sphere `∂D³ = S²`. -/
abbrev CompactBoundary3 : Type := Metric.sphere (0 : Space3) 1

/-- Base point on the boundary sphere `∂D³ = S²`. -/
def northPole3 : CompactSpace3 :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]
    simp⟩

theorem northPole3_coe :
    (northPole3 : Space3) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := (rfl)

theorem northPole3_norm : ‖(northPole3 : Space3)‖ = 1 := by
  simp [northPole3, PiLp.norm_single]

theorem isBoundaryPoint_northPole3 : (𝓡∂ 3).IsBoundaryPoint northPole3 := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.isBoundaryPoint_closedBall_iff.mpr northPole3_norm

theorem isBoundaryPoint_compactSpace3_iff {x : CompactSpace3} :
    (𝓡∂ 3).IsBoundaryPoint x ↔ ‖(x : Space3)‖ = 1 := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.isBoundaryPoint_closedBall_iff

theorem mem_boundary_compactSpace3_iff {x : CompactSpace3} :
    x ∈ (𝓡∂ 3).boundary CompactSpace3 ↔ ‖(x : Space3)‖ = 1 := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.isBoundaryPoint_closedBall_iff

/-- Inclusion of the boundary 2-sphere `CompactBoundary3` into `CompactSpace3`. -/
def compactBoundary3Incl (x : CompactBoundary3) : CompactSpace3 :=
  ⟨x.1, Metric.sphere_subset_closedBall x.2⟩

@[simp]
theorem compactBoundary3Incl_coe (x : CompactBoundary3) :
    (compactBoundary3Incl x : Space3) = x := (rfl)

theorem norm_compactBoundary3Incl (x : CompactBoundary3) :
    ‖(compactBoundary3Incl x : Space3)‖ = 1 := by
  rw [compactBoundary3Incl_coe, ← mem_sphere_zero_iff_norm]
  exact x.2

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]

section GaugeSubgroups

variable [LieGroup IG ∞ G]

/-- Smooth gauge transformations `C^∞(D³, G)` on the compactified 3-ball `D³`. -/
abbrev CompactGaugeGroup : Type _ := C^∞⟮𝓡∂ 3, CompactSpace3; IG, G⟯

/-- Asymptotically constant gauge transformations `𝒢^I` (constant on `∂D³ = S²`). -/
def boundaryConstantGaugeSubgroup : Subgroup (CompactGaugeGroup IG G) where
  carrier := {g | ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x = g northPole3}
  mul_mem' := fun hg hh x hx ↦ by
    simp only [mem_ofPred_eq, ContMDiffMap.coe_mul, Pi.mul_apply] at *
    rw [hg x hx, hh x hx]
  one_mem' := fun _ _ ↦ rfl
  inv_mem' := fun hg x hx ↦ by
    simp only [mem_ofPred_eq, ContMDiffMap.coe_inv, Pi.inv_apply] at *
    rw [hg x hx]

@[simp]
theorem mem_boundaryConstantGaugeSubgroup_iff (g : CompactGaugeGroup IG G) :
    g ∈ boundaryConstantGaugeSubgroup IG G ↔
      ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x = g northPole3 :=
  Iff.rfl

theorem mem_boundaryConstantGaugeSubgroup_iff_exists_const (g : CompactGaugeGroup IG G) :
    g ∈ boundaryConstantGaugeSubgroup IG G ↔
      ∃ c : G, ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x = c :=
  ⟨fun h ↦ ⟨g northPole3, h⟩, fun ⟨_, hc⟩ x hx ↦
    (hc x hx).trans (hc northPole3 northPole3_norm).symm⟩

/-- Evaluation of an asymptotically constant gauge transformation at the boundary `∂D³ = S²`. -/
def boundaryGaugeValue : boundaryConstantGaugeSubgroup IG G →* G where
  toFun g := g.1 northPole3
  map_one' := rfl
  map_mul' _ _ := rfl

theorem boundaryGaugeValue_def (g : boundaryConstantGaugeSubgroup IG G) :
    boundaryGaugeValue IG G g = g.1 northPole3 := (rfl)

@[simp]
theorem boundaryGaugeValue_apply (g : boundaryConstantGaugeSubgroup IG G)
    {x : CompactSpace3} (hx : ‖(x : Space3)‖ = 1) :
    g.1 x = boundaryGaugeValue IG G g :=
  g.2 x hx

/-- Asymptotically trivial gauge transformations `𝒢^∞` (equal to `1` on `∂D³ = S²`). -/
def boundaryTrivialGaugeSubgroup : Subgroup (CompactGaugeGroup IG G) where
  carrier := {g | ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x = 1}
  mul_mem' := fun hg hh x hx ↦ by
    simp only [mem_ofPred_eq, ContMDiffMap.coe_mul, Pi.mul_apply] at *
    rw [hg x hx, hh x hx, mul_one]
  one_mem' := fun _ _ ↦ rfl
  inv_mem' := fun hg x hx ↦ by
    simp only [mem_ofPred_eq, ContMDiffMap.coe_inv, Pi.inv_apply] at *
    rw [hg x hx, inv_one]

@[simp]
theorem mem_boundaryTrivialGaugeSubgroup_iff (g : CompactGaugeGroup IG G) :
    g ∈ boundaryTrivialGaugeSubgroup IG G ↔
      ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x = 1 :=
  Iff.rfl

theorem boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup :
    boundaryTrivialGaugeSubgroup IG G ≤ boundaryConstantGaugeSubgroup IG G :=
  fun _ hg x hx ↦ (hg x hx).trans (hg northPole3 northPole3_norm).symm

end GaugeSubgroups

/-- Smooth `𝔤`-valued gauge parameters `C^∞(D³, 𝔤)` wrapped to carry a pointwise Lie algebra
without orphan instances on `ContMDiffMap`. -/
@[ext]
structure CompactLieGaugeAlg where
  /-- Underlying smooth `AdjointLieFiber IG G`-valued function on `CompactSpace3`. -/
  toContMDiffMap : C^∞⟮𝓡∂ 3, CompactSpace3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯

instance instFunLikeCompactLieGaugeAlg :
    FunLike (CompactLieGaugeAlg IG G) CompactSpace3 (AdjointLieFiber IG G) where
  coe ξ := ξ.toContMDiffMap
  coe_injective ξ η h := by
    ext : 1
    exact DFunLike.coe_injective h

@[simp]
theorem CompactLieGaugeAlg.coe_toContMDiffMap (ξ : CompactLieGaugeAlg IG G) :
    ⇑ξ.toContMDiffMap = ⇑ξ := (rfl)

@[simp]
theorem CompactLieGaugeAlg.mk_coe
    (f : C^∞⟮𝓡∂ 3, CompactSpace3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯)
    (x : CompactSpace3) :
    (CompactLieGaugeAlg.mk f : CompactSpace3 → AdjointLieFiber IG G) x = f x := (rfl)

theorem CompactLieGaugeAlg.contMDiff (ξ : CompactLieGaugeAlg IG G) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, AdjointLieFiber IG G) ∞ ξ :=
  ξ.toContMDiffMap.contMDiff

theorem CompactLieGaugeAlg.continuous (ξ : CompactLieGaugeAlg IG G) :
    Continuous ξ :=
  ξ.toContMDiffMap.contMDiff.continuous

instance instAddCommGroupCompactLieGaugeAlg :
    AddCommGroup (CompactLieGaugeAlg IG G) where
  add ξ η := ⟨ξ.toContMDiffMap + η.toContMDiffMap⟩
  add_assoc ξ η ζ :=
    CompactLieGaugeAlg.ext (add_assoc ξ.toContMDiffMap η.toContMDiffMap ζ.toContMDiffMap)
  zero := ⟨0⟩
  zero_add ξ := CompactLieGaugeAlg.ext (zero_add ξ.toContMDiffMap)
  add_zero ξ := CompactLieGaugeAlg.ext (add_zero ξ.toContMDiffMap)
  nsmul n ξ := ⟨n • ξ.toContMDiffMap⟩
  nsmul_zero ξ := CompactLieGaugeAlg.ext (zero_nsmul ξ.toContMDiffMap)
  nsmul_succ n ξ := CompactLieGaugeAlg.ext (succ_nsmul ξ.toContMDiffMap n)
  neg ξ := ⟨-ξ.toContMDiffMap⟩
  sub ξ η := ⟨ξ.toContMDiffMap - η.toContMDiffMap⟩
  sub_eq_add_neg ξ η := CompactLieGaugeAlg.ext (sub_eq_add_neg ξ.toContMDiffMap η.toContMDiffMap)
  zsmul n ξ := ⟨n • ξ.toContMDiffMap⟩
  zsmul_zero' ξ := congrArg CompactLieGaugeAlg.mk (SubNegMonoid.zsmul_zero' ξ.toContMDiffMap)
  zsmul_succ' n ξ := congrArg CompactLieGaugeAlg.mk (SubNegMonoid.zsmul_succ' n ξ.toContMDiffMap)
  zsmul_neg' n ξ := congrArg CompactLieGaugeAlg.mk (SubNegMonoid.zsmul_neg' n ξ.toContMDiffMap)
  neg_add_cancel ξ := CompactLieGaugeAlg.ext (neg_add_cancel ξ.toContMDiffMap)
  add_comm ξ η := CompactLieGaugeAlg.ext (add_comm ξ.toContMDiffMap η.toContMDiffMap)

instance instModuleCompactLieGaugeAlg :
    Module ℝ (CompactLieGaugeAlg IG G) where
  smul c ξ := ⟨c • ξ.toContMDiffMap⟩
  one_smul ξ := CompactLieGaugeAlg.ext (one_smul ℝ ξ.toContMDiffMap)
  mul_smul c d ξ := CompactLieGaugeAlg.ext (mul_smul c d ξ.toContMDiffMap)
  smul_zero c := CompactLieGaugeAlg.ext (smul_zero c)
  smul_add c ξ η := CompactLieGaugeAlg.ext (smul_add c ξ.toContMDiffMap η.toContMDiffMap)
  add_smul c d ξ := CompactLieGaugeAlg.ext (add_smul c d ξ.toContMDiffMap)
  zero_smul ξ := CompactLieGaugeAlg.ext (zero_smul ℝ ξ.toContMDiffMap)

@[simp]
theorem CompactLieGaugeAlg.zero_apply (x : CompactSpace3) :
    (0 : CompactLieGaugeAlg IG G) x = 0 := (rfl)

@[simp]
theorem CompactLieGaugeAlg.add_apply (ξ η : CompactLieGaugeAlg IG G) (x : CompactSpace3) :
    (ξ + η) x = ξ x + η x := (rfl)

@[simp]
theorem CompactLieGaugeAlg.neg_apply (ξ : CompactLieGaugeAlg IG G) (x : CompactSpace3) :
    (-ξ) x = -ξ x := (rfl)

@[simp]
theorem CompactLieGaugeAlg.sub_apply (ξ η : CompactLieGaugeAlg IG G) (x : CompactSpace3) :
    (ξ - η) x = ξ x - η x := (rfl)

@[simp]
theorem CompactLieGaugeAlg.smul_apply (c : ℝ) (ξ : CompactLieGaugeAlg IG G)
    (x : CompactSpace3) : (c • ξ) x = c • ξ x := (rfl)

section CompactLieBracket

variable [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]

instance instBracketCompactLieGaugeAlg :
    Bracket (CompactLieGaugeAlg IG G) (CompactLieGaugeAlg IG G) where
  bracket ξ η := by
    let B := AdjointLieFiber.lieBracketCLM IG G
    refine ⟨⟨fun x ↦ ⁅ξ x, η x⁆, ?_⟩⟩
    have hB : ContMDiff (𝓡∂ 3)
        𝓘(ℝ, AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G) ∞
        (fun _ : CompactSpace3 ↦ B) := contMDiff_const
    have hsmooth := (hB.clm_apply ξ.toContMDiffMap.contMDiff).clm_apply η.toContMDiffMap.contMDiff
    exact hsmooth.congr fun x ↦ (AdjointLieFiber.lieBracketCLM_apply (ξ x) (η x)).symm

@[simp]
theorem CompactLieGaugeAlg.bracket_apply (ξ η : CompactLieGaugeAlg IG G) (x : CompactSpace3) :
    ⁅ξ, η⁆ x = ⁅ξ x, η x⁆ := (rfl)

instance instLieRingCompactLieGaugeAlg : LieRing (CompactLieGaugeAlg IG G) where
  toAddCommGroup := instAddCommGroupCompactLieGaugeAlg IG G
  toBracket := instBracketCompactLieGaugeAlg IG G
  add_lie ξ η ζ := by
    ext x : 2
    exact add_lie (ξ x) (η x) (ζ x)
  lie_add ξ η ζ := by
    ext x : 2
    exact lie_add (ξ x) (η x) (ζ x)
  lie_self ξ := by
    ext x : 2
    exact lie_self (ξ x)
  leibniz_lie ξ η ζ := by
    ext x : 2
    exact leibniz_lie (ξ x) (η x) (ζ x)

instance instLieAlgebraCompactLieGaugeAlg : LieAlgebra ℝ (CompactLieGaugeAlg IG G) where
  toModule := instModuleCompactLieGaugeAlg IG G
  lie_smul c ξ η := by
    ext x : 2
    exact lie_smul c (ξ x) (η x)

/-- Infinitesimal asymptotically constant gauge parameters `Lie(𝒢^I)` (constant on `∂D³ = S²`). -/
def boundaryConstantLieSubalgebra : LieSubalgebra ℝ (CompactLieGaugeAlg IG G) where
  carrier := {ξ | ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ξ x = ξ northPole3}
  add_mem' := fun hξ hη x hx ↦ by simp [hξ x hx, hη x hx]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun c _ hξ x hx ↦ by simp [hξ x hx]
  lie_mem' := fun hξ hη x hx ↦ by simp [hξ x hx, hη x hx]

@[simp]
theorem mem_boundaryConstantLieSubalgebra_iff (ξ : CompactLieGaugeAlg IG G) :
    ξ ∈ boundaryConstantLieSubalgebra IG G ↔
      ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ξ x = ξ northPole3 :=
  Iff.rfl

/-- Infinitesimal asymptotically trivial gauge parameters `𝔊_∞` (vanishing on `∂D³ = S²`). -/
def boundaryZeroLieIdeal : LieIdeal ℝ (CompactLieGaugeAlg IG G) where
  carrier := {ξ | ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ξ x = 0}
  add_mem' := fun hξ hη x hx ↦ by simp [hξ x hx, hη x hx]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun c _ hξ x hx ↦ by simp [hξ x hx]
  lie_mem := fun {ξ η} hη x hx ↦ by simp [hη x hx]

@[simp]
theorem mem_boundaryZeroLieIdeal_iff (ξ : CompactLieGaugeAlg IG G) :
    ξ ∈ boundaryZeroLieIdeal IG G ↔
      ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ξ x = 0 :=
  Iff.rfl

theorem boundaryZeroLieIdeal_le_boundaryConstantLieSubalgebra :
    (boundaryZeroLieIdeal IG G : LieSubalgebra ℝ (CompactLieGaugeAlg IG G)) ≤
      boundaryConstantLieSubalgebra IG G :=
  fun _ hξ x hx ↦ (hξ x hx).trans (hξ northPole3 northPole3_norm).symm

end CompactLieBracket

end CompactifiedSpace3

end Papers.arxiv_2502_16151
