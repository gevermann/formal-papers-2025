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

public import PaperLib.Geometry.Lie.SpecialOrthogonalThree
public import Papers.arxiv_2507_06104.HomogeneousPrincipal
public import Papers.arxiv_2507_06104.SpinModuli
public import Papers.arxiv_2507_06104.SpinStructures
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Topology.VectorBundle.Orientation.OrientedFrame
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Instances.Comap

/-!
# Bianchi Homogeneous Spaces and Homogeneous Spin Structures

Formalizes the Bianchi homogeneous geometry, oriented orthonormal frame bundle, and existence and
uniqueness (up to isomorphism) of the homogeneous spin structure from Section 3 (`paper.tex`,
lines 197–216) of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin connections on
three-dimensional homogeneous spaces"* (`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `su2ChartedSpace`, `isManifold_su2`, `lieGroup_su2`, `contMDiff_toSO3`, `toSO3LieAlgebraCLE`,
  `su2LieAlgebraLE`: local `C^∞` Lie group structure on `TauCeti.SU2` pulled back along
  `TauCeti.SU2.toSO3` and `Ad`-equivariant Lie algebra identifications `su(2) ≅ so(3) ≅ ℝ³`.
* `bianchiReductiveSpace`, `bianchiFrameBundle`, `bianchiFrameAction`,
  `bianchiOrientedFrameBundleHomeomorph`: Bianchi Lie group `G` as a reductive homogeneous space
  with trivial stabilizer, left-invariant Riemannian metric and orientation, and `G`-equivariant
  identification of the oriented orthonormal frame bundle with `G × SO(3)`.
* `bianchiSpinStructure`, `bianchiHomogeneousSpinStructure`,
  `bianchi_homogeneousSpinStructure_lift_unique`, `bianchi_homogeneousSpinStructure_equiv`:
  existence and uniqueness (up to isomorphism) of the homogeneous spin structure on `G`
  (Lawn 2022).

## Source correspondence

`arXiv:2507.06104v1`, Section 3 (`paper.tex`, lines 197–216):
Bianchi homogeneous spaces and Remark (Lawn 2022).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Bundle Function MulOpposite Set Topology TauCeti
open scoped ContDiff Manifold Matrix RealInnerProductSpace

/-! ### 1. Local Lie Group Structure on `SU(2)` and `Ad`-Equivariant Lie Algebra Maps -/

section SU2LieStructure

/-- Charted-space structure on `TauCeti.SU2` pulled back along the double cover `SU(2) → SO(3)`.
Kept non-instance so it is never registered globally on `TauCeti.SU2`. -/
@[instance_reducible]
def su2ChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) TauCeti.SU2 :=
  TauCeti.SU2.isCoveringMap_toSO3.isLocalHomeomorph.chartedSpaceComap

attribute [local instance] su2ChartedSpace

/-- Smooth manifold structure on `TauCeti.SU2` pulled back along `TauCeti.SU2.toSO3`. -/
theorem isManifold_su2 : IsManifold (𝓡 3) ω TauCeti.SU2 :=
  TauCeti.SU2.isCoveringMap_toSO3.isLocalHomeomorph.isManifold_chartedSpaceComap

attribute [local instance] isManifold_su2

/-- `C^ω` Lie group structure on `TauCeti.SU2` pulled back along `TauCeti.SU2.toSO3`. -/
theorem lieGroup_su2 : LieGroup (𝓡 3) ω TauCeti.SU2 :=
  TauCeti.SU2.isCoveringMap_toSO3.isLocalHomeomorph.lieGroup_chartedSpaceComap
    (fun x y ↦ map_mul TauCeti.SU2.toSO3 x y)

attribute [local instance] lieGroup_su2

/-- The double covering homomorphism `TauCeti.SU2.toSO3 : SU(2) →* SO(3)` is `C^∞`. -/
theorem contMDiff_toSO3 : ContMDiff (𝓡 3) (𝓡 3) ∞ TauCeti.SU2.toSO3 :=
  TauCeti.SU2.isCoveringMap_toSO3.isLocalHomeomorph.contMDiff_chartedSpaceComap.of_le le_top

/-- `TauCeti.SU2.toSO3` is a `C^ω` local diffeomorphism. -/
theorem isLocalDiffeomorph_toSO3 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω TauCeti.SU2.toSO3 :=
  TauCeti.SU2.isCoveringMap_toSO3.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap

/-- Continuous linear isomorphism
`GroupLieAlgebra (𝓡 3) SU2 ≃L[ℝ] GroupLieAlgebra (𝓡 3) SO(3)` induced by `d₁(SU2.toSO3)`. -/
def toSO3LieAlgebraCLE :
    GroupLieAlgebra (𝓡 3) TauCeti.SU2 ≃L[ℝ]
      GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  ((isLocalDiffeomorph_toSO3 1).isInvertible_mfderiv (by simp)).choose

@[simp]
theorem toSO3LieAlgebraCLE_apply (ξ : GroupLieAlgebra (𝓡 3) TauCeti.SU2) :
    toSO3LieAlgebraCLE ξ =
      TauCeti.SU2.toSO3.groupLieAlgebraMap (𝓡 3) (𝓡 3) ξ := by
  have he : (toSO3LieAlgebraCLE :
      GroupLieAlgebra (𝓡 3) TauCeti.SU2 →L[ℝ]
        GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      mfderiv (𝓡 3) (𝓡 3) TauCeti.SU2.toSO3 1 :=
    ((isLocalDiffeomorph_toSO3 1).isInvertible_mfderiv (by simp)).choose_spec
  rw [MonoidHom.groupLieAlgebraMap_apply]
  exact congrArg
    (fun f : GroupLieAlgebra (𝓡 3) TauCeti.SU2 →L[ℝ]
      GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ↦ f ξ) he

theorem toSO3LieAlgebraCLE_adjoint (s : TauCeti.SU2)
    (ξ : GroupLieAlgebra (𝓡 3) TauCeti.SU2) :
    toSO3LieAlgebraCLE (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3) s ξ) =
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3) (TauCeti.SU2.toSO3 s)
        (toSO3LieAlgebraCLE ξ) := by
  rw [toSO3LieAlgebraCLE_apply, toSO3LieAlgebraCLE_apply,
    MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap]

/-- `Ad`-equivariant `ℝ`-linear isomorphism `GroupLieAlgebra (𝓡 3) SU(2) ≃ₗ[ℝ] su2LieAlgebra`
matching `toSO3LieAlgebraCLE` and `so3LieAlgebraLE` with `su2ToSo3LinearEquiv`. -/
def su2LieAlgebraLE : GroupLieAlgebra (𝓡 3) TauCeti.SU2 ≃ₗ[ℝ] su2LieAlgebra :=
  (toSO3LieAlgebraCLE.toLinearEquiv.trans so3LieAlgebraLE).trans
    su2ToSo3LinearEquiv.symm

@[simp]
theorem su2ToSo3LinearEquiv_su2LieAlgebraLE (ξ : GroupLieAlgebra (𝓡 3) TauCeti.SU2) :
    su2ToSo3LinearEquiv (su2LieAlgebraLE ξ) = so3LieAlgebraLE (toSO3LieAlgebraCLE ξ) := by
  dsimp only [su2LieAlgebraLE, LinearEquiv.trans_apply]
  exact su2ToSo3LinearEquiv.apply_symm_apply _

theorem su2LieAlgebraLE_adjoint (s : TauCeti.SU2) (ξ : GroupLieAlgebra (𝓡 3) TauCeti.SU2) :
    su2LieAlgebraLE (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3) s ξ) =
      TauCeti.SU2.adjointRepresentation s (su2LieAlgebraLE ξ) := by
  apply su2ToSo3LinearEquiv.injective
  rw [su2ToSo3LinearEquiv_su2LieAlgebraLE, toSO3LieAlgebraCLE_adjoint, so3LieAlgebraLE_adjoint,
    su2ToSo3LinearEquiv_adjoint, su2ToSo3LinearEquiv_su2LieAlgebraLE]

end SU2LieStructure

/-! ### 2. Bianchi Homogeneous Spaces, Left-Invariant Metrics, and Frame Bundle -/

section BianchiHomogeneous

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- On any group `G` acting on itself by left multiplication, the stabilizer of `1` is trivial. -/
theorem stabilizer_one_eq_bot (G : Type*) [Group G] :
    MulAction.stabilizer G (1 : G) = ⊥ := by
  ext g
  simp

/-- The stabilizer `MulAction.stabilizer G (1 : G)` is a subsingleton. -/
theorem subsingleton_stabilizer_one (G : Type*) [Group G] :
    Subsingleton (MulAction.stabilizer G (1 : G)) :=
  ⟨fun a b ↦ Subtype.ext <| by
    have ha : a.1 = 1 := by simpa [stabilizer_one_eq_bot] using a.2
    have hb : b.1 = 1 := by simpa [stabilizer_one_eq_bot] using b.2
    exact ha.trans hb.symm⟩

private def trivialEquivariantLtilde (G : Type*) {EK HK : Type*} [NormedAddCommGroup EK]
    [NormedSpace ℝ EK] [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK)
    (K : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E3 G] [LieGroup (𝓡 3) ∞ G]
    [TopologicalSpace K] [ChartedSpace HK K] (g : G) :
    ManifoldTotalSpace K (Bundle.Trivial G K) ≃ₘ⟮(𝓡 3).prod IK, (𝓡 3).prod IK⟯
      ManifoldTotalSpace K (Bundle.Trivial G K) :=
  let e := ManifoldTotalSpace.diffeomorphProd ∞ G K (𝓡 3) IK
  let b : (G × K) ≃ₘ⟮(𝓡 3).prod IK, (𝓡 3).prod IK⟯ (G × K) :=
    { toFun := fun p ↦ (g * p.1, p.2)
      invFun := fun p ↦ (g⁻¹ * p.1, p.2)
      left_inv := fun p ↦ Prod.ext (inv_mul_cancel_left g p.1) rfl
      right_inv := fun p ↦ Prod.ext (mul_inv_cancel_left g p.1) rfl
      contMDiff_toFun := (contMDiff_mul_left.comp contMDiff_fst).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_mul_left.comp contMDiff_fst).prodMk contMDiff_snd }
  (e.trans b).trans e.symm

private theorem trivialEquivariantLtilde_homeomorph (G : Type*) {EK HK : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) (K : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E3 G] [LieGroup (𝓡 3) ∞ G] [TopologicalSpace K] [ChartedSpace HK K]
    (g b : G) (k : K) :
    trivialEquivariantLtilde G IK K g
        (ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K) ⟨b, k⟩) =
      ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K) ⟨g * b, k⟩ := by
  dsimp only [trivialEquivariantLtilde, Diffeomorph.coe_trans, Function.comp_apply]
  rw [ManifoldTotalSpace.diffeomorphProd_apply, Homeomorph.symm_apply_apply,
    ManifoldTotalSpace.diffeomorphProd_symm_apply]
  rfl

private def trivialEquivariantAction (G : Type*) {EK HK : Type*} [NormedAddCommGroup EK]
    [NormedSpace ℝ EK] [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK)
    (K : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E3 G] [LieGroup (𝓡 3) ∞ G]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] :
    EquivariantPrincipalAction (𝓡 3) (𝓡 3) IK G K (Bundle.Trivial G K) where
  Ltilde :=
    { toFun := trivialEquivariantLtilde G IK K
      map_one' := by
        ext x
        obtain ⟨⟨b, k⟩, rfl⟩ :=
          (ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K)).surjective x
        change trivialEquivariantLtilde G IK K 1 _ =
          ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K) ⟨b, k⟩
        rw [trivialEquivariantLtilde_homeomorph, one_mul]
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        obtain ⟨⟨b, k⟩, rfl⟩ :=
          (ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K)).surjective x
        change trivialEquivariantLtilde G IK K (g₁ * g₂) _ =
          trivialEquivariantLtilde G IK K g₁ (trivialEquivariantLtilde G IK K g₂ _)
        rw [trivialEquivariantLtilde_homeomorph, trivialEquivariantLtilde_homeomorph,
          trivialEquivariantLtilde_homeomorph, mul_assoc] }
  contMDiff_Ltilde := by
    let e := ManifoldTotalSpace.diffeomorphProd ∞ G K (𝓡 3) IK
    have hx : ContMDiff ((𝓡 3).prod ((𝓡 3).prod IK)) ((𝓡 3).prod IK) ∞
        (fun q : G × ManifoldTotalSpace K (Bundle.Trivial G K) ↦ e q.2) :=
      e.contMDiff.comp contMDiff_snd
    refine (e.symm.contMDiff.comp
      ((contMDiff_fst.mul (contMDiff_fst.comp hx)).prodMk (contMDiff_snd.comp hx))).congr
      fun _ ↦ rfl
  proj_Ltilde := fun g x ↦ by
    obtain ⟨⟨b, k⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K)).surjective x
    change ((ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K)).symm
      (trivialEquivariantLtilde G IK K g _)).proj = _
    rw [trivialEquivariantLtilde_homeomorph, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    rfl
  Ltilde_op_smul := fun g k x ↦ by
    obtain ⟨p, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K)).surjective x
    rcases p with ⟨b, k'⟩
    rw [ManifoldTotalSpace.smul_homeomorph (E := Bundle.Trivial G K) (op k)
      (⟨b, k'⟩ : TotalSpace K (Bundle.Trivial G K))]
    change trivialEquivariantLtilde G IK K g _ =
      op k • trivialEquivariantLtilde G IK K g _
    rw [trivialEquivariantLtilde_homeomorph, trivialEquivariantLtilde_homeomorph,
      ManifoldTotalSpace.smul_homeomorph (E := Bundle.Trivial G K) (op k)
        (⟨g * b, k'⟩ : TotalSpace K (Bundle.Trivial G K))]

private theorem trivialEquivariantAction_Ltilde_homeomorph (G : Type*) {EK HK : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) (K : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E3 G] [LieGroup (𝓡 3) ∞ G] [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (g b : G) (k : K) :
    (trivialEquivariantAction G IK K).Ltilde g
        (ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K) ⟨b, k⟩) =
      ManifoldTotalSpace.homeomorph K (Bundle.Trivial G K) ⟨g * b, k⟩ :=
  trivialEquivariantLtilde_homeomorph G IK K g b k

/-- Group isomorphism `Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃* TauCeti.specialOrthogonalGroup`
on `EuclideanSpace ℝ (Fin 3)` via `Matrix.toEuclideanCLM`. -/
def so3MulEquivSpecialOrthogonalEuclidean :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃*
      TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3)) where
  toFun O :=
    ⟨⟨Matrix.toEuclideanCLM (𝕜 := ℝ) O.1, by
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, Matrix.adjoint_toEuclideanCLM,
        ← map_mul, ← map_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2.1,
        (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2.1, map_one]
      exact ⟨rfl, rfl⟩⟩, by
      rw [TauCeti.mem_specialOrthogonalGroup_iff]
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) O.1).det = 1
      rw [Matrix.det_toEuclideanCLM]
      exact (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2⟩
  invFun g :=
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm g.1.1, by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      have hgU : g.1.1 ∈ unitary (E3 →L[ℝ] E3) := g.1.2
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hgU
      have hT : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm g.1.1)ᵀ =
          (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (ContinuousLinearMap.adjoint g.1.1) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
          ← map_star, ContinuousLinearMap.star_eq_adjoint]
      have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm g.1.1 *
          ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm g.1.1)ᵀ = 1 := by
        rw [hT, ← map_mul, hgU.2, map_one]
      have hdet : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm g.1.1).det = 1 := by
        rw [← Matrix.det_toEuclideanCLM, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]
        exact TauCeti.mem_specialOrthogonalGroup_iff.mp g.2
      exact ⟨hmul, hdet⟩⟩
  left_inv O := Subtype.ext ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply O.1)
  right_inv g := Subtype.ext (Subtype.ext ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply g.1.1))
  map_mul' O₁ O₂ := Subtype.ext (Subtype.ext (map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) O₁.1 O₂.1))

@[simp]
theorem coe_so3MulEquivSpecialOrthogonalEuclidean
    (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((so3MulEquivSpecialOrthogonalEuclidean O :
        unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) O.1 := by
  rw [so3MulEquivSpecialOrthogonalEuclidean]; rfl

/-- Topological isomorphism identifying `Matrix.specialOrthogonalGroup (Fin 3) ℝ` with
`TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))`. -/
def so3HomeomorphSpecialOrthogonalEuclidean :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₜ
      TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3)) where
  toEquiv := so3MulEquivSpecialOrthogonalEuclidean.toEquiv
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((Matrix.continuous_toEuclideanCLM (𝕜 := ℝ) (ι := Fin 3)).comp continuous_subtype_val) _) _
  continuous_invFun :=
    Continuous.subtype_mk ((Matrix.continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := Fin 3)).comp
      (continuous_subtype_val.comp continuous_subtype_val)) _

variable (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G]
  [LieGroup (𝓡 3) ∞ G]

/-- A `3`-dimensional Lie group `G` as a reductive homogeneous space with trivial isotropy
`h = ⊥` and complement `m = ⊤`. -/
def bianchiReductiveSpace : ReductiveHomogeneousSpace (𝓡 3) (𝓡 3) G G (1 : G) where
  trans := inferInstance
  𝔥 := ⊥
  𝔪 := ⊤
  isCompl := isCompl_bot_top
  le_ker_orbit := bot_le
  orbitEquiv := LinearEquiv.ofTop (⊤ : Submodule ℝ (GroupLieAlgebra (𝓡 3) G)) rfl
  orbitEquiv_apply v := by
    have hid : (fun g : G ↦ g • (1 : G)) = id := funext fun g ↦ mul_one g
    have hm := congrArg (fun φ : G → G ↦ (mfderiv (𝓡 3) (𝓡 3) φ 1 v.1 : E3)) hid
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at hm
    exact hm.symm
  ad_mem_m _ _ _ := trivial
  exists_local_section x :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ x, id, contMDiffOn_id, fun y _ ↦ mul_one y⟩

@[simp]
theorem bianchiReductiveSpace_𝔥 : (bianchiReductiveSpace G).𝔥 = ⊥ := by rfl

@[simp]
theorem bianchiReductiveSpace_𝔪 : (bianchiReductiveSpace G).𝔪 = ⊤ := by rfl

/-- Trivial principal `SO(3)`-bundle `G × SO(3) → G` representing the oriented orthonormal frame
bundle of a Bianchi Lie group `G`. -/
abbrev bianchiFrameBundle : G → Type _ :=
  Bundle.Trivial G (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- Canonical lifted left `G`-action `Ltilde g (x, O) = (g * x, O)` on `bianchiFrameBundle G`. -/
def bianchiFrameAction :
    EquivariantPrincipalAction (𝓡 3) (𝓡 3) (𝓡 3) G (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (bianchiFrameBundle G) :=
  trivialEquivariantAction G (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

@[simp, grind =]
theorem bianchiFrameAction_Ltilde_homeomorph (g b : G)
    (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (bianchiFrameAction G).Ltilde g
        (ManifoldTotalSpace.homeomorph (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
          (bianchiFrameBundle G) ⟨b, O⟩) =
      ManifoldTotalSpace.homeomorph (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (bianchiFrameBundle G) ⟨g * b, O⟩ :=
  trivialEquivariantAction_Ltilde_homeomorph G (𝓡 3)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ) g b O

@[simp]
theorem bianchiFrameAction_isotropyHom_eq_one
    (p₀ : bianchiFrameBundle G (1 : G)) (h : MulAction.stabilizer G (1 : G)) :
    (bianchiFrameAction G).isotropyHom (1 : G) p₀ h = 1 := by
  have _ := subsingleton_stabilizer_one G
  rw [Subsingleton.elim h 1, map_one]

/-- Left-invariant `C^∞` Riemannian metric on `G` determined by a symmetric positive-definite
inner product `b` on `T₁G`. -/
def bianchiLeftInvMetric
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : G ↦ TangentSpace (𝓡 3) x) :=
  TauCeti.leftInvariantMetric (I := 𝓡 3) (m := ∞) (n := ∞) (by simp) b hsymm hpos

/-- Left-invariant linear isomorphism `ℝ³ ≃ₗ[ℝ] T_x G` transporting a frame `u₀` at `1`
via left multiplication `d₁L_x`. -/
def bianchiLeftInvTangentEquiv
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G)) (x : G) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x where
  toFun v := mulInvariantVectorField (u₀ v) x
  invFun w := u₀.symm (mfderiv (𝓡 3) (𝓡 3) (x⁻¹ * ·) x w : EuclideanSpace ℝ (Fin 3))
  left_inv v := by
    dsimp only
    have h := mfderiv_inv_mul_mulInvariantVectorField (I := 𝓡 3) (u₀ v) x
    have hE : (mfderiv (𝓡 3) (𝓡 3) (x⁻¹ * ·) x (mulInvariantVectorField (u₀ v) x) : E3) =
        (u₀ v : E3) := congrArg (fun z ↦ (z : E3)) h
    rw [show (u₀.symm (mfderiv (𝓡 3) (𝓡 3) (x⁻¹ * ·) x
        (mulInvariantVectorField (u₀ v) x) : E3)) = u₀.symm (u₀ v) from
      congrArg u₀.symm hE, u₀.symm_apply_apply]
  right_inv w := by
    dsimp only
    have happ : u₀ (u₀.symm (mfderiv (𝓡 3) (𝓡 3) (x⁻¹ * ·) x w : E3)) =
        (mfderiv (𝓡 3) (𝓡 3) (x⁻¹ * ·) x w : GroupLieAlgebra (𝓡 3) G) :=
      u₀.apply_symm_apply _
    rw [happ]
    exact mulInvariantVectorField_mfderiv_inv_mul w
  map_add' v₁ v₂ := by
    rw [GroupLieAlgebra.mulInvariantVectorField_apply, map_add, map_add]; rfl
  map_smul' c v := by
    rw [GroupLieAlgebra.mulInvariantVectorField_apply, map_smul, map_smul]; rfl

@[simp]
theorem bianchiLeftInvTangentEquiv_apply
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G)) (x : G)
    (v : EuclideanSpace ℝ (Fin 3)) :
    bianchiLeftInvTangentEquiv G u₀ x v = mulInvariantVectorField (u₀ v) x := by
  rfl

/-- Left-invariant orientation of the tangent bundle of `G` transporting `o₀` from `ℝ³` via
`x ↦ d₁L_x ∘ u₀`. -/
def bianchiLeftInvOrientation
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) :
    VectorBundleOrientation (EuclideanSpace ℝ (Fin 3)) (fun x : G ↦ TangentSpace (𝓡 3) x)
      (Fin 3) where
  toFun x := Orientation.map (Fin 3) (bianchiLeftInvTangentEquiv G u₀ x) o₀
  eventually_mapOrientation_eq' x₀ := by
    let e := trivializationAt E3 (TangentSpace (𝓡 3)) x₀
    have he : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let T (x : G) (hx : x ∈ e.baseSet) : E3 ≃ₗ[ℝ] E3 :=
      (bianchiLeftInvTangentEquiv G u₀ x).trans (e.linearEquivAt ℝ x hx)
    let L : G → (E3 →L[ℝ] E3) := fun x ↦
      ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight
        (e ⟨x, mulInvariantVectorField (u₀ (EuclideanSpace.single i 1)) x⟩).2
    have hL_cont : ContinuousAt L x₀ := by
      have hi : ∀ i : Fin 3, ContinuousAt (fun x : G ↦ (EuclideanSpace.proj i).smulRight
          (e ⟨x, mulInvariantVectorField (u₀ (EuclideanSpace.single i 1)) x⟩).2) x₀ :=
        fun i ↦ ((ContinuousLinearMap.smulRightL ℝ E3 E3
          (EuclideanSpace.proj i)).continuous.continuousAt).comp
          (continuous_snd.continuousAt.comp ((e.continuousOn.continuousAt
            (e.open_source.mem_nhds (e.mem_source.2 he))).comp
            (contMDiff_mulInvariantVectorField_infty _).continuous.continuousAt))
      have hsum : ∀ s : Finset (Fin 3), ContinuousAt (fun x : G ↦
          ∑ i ∈ s, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
            (e ⟨x, mulInvariantVectorField (u₀ (EuclideanSpace.single i (1 : ℝ))) x⟩).2) x₀ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
          exact ((hi a).add ih).congr (Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [Finset.sum_insert ha]
            exact Pi.add_apply _ _ x)
      exact hsum Finset.univ
    have hL_single (x : G) (i : Fin 3) : L x (EuclideanSpace.single i (1 : ℝ)) =
        (e ⟨x, mulInvariantVectorField (u₀ (EuclideanSpace.single i (1 : ℝ))) x⟩).2 := by
      dsimp only [L]
      rw [sum_apply]
      have hproj (j : Fin 3) : EuclideanSpace.proj (𝕜 := ℝ) j
          (EuclideanSpace.single i (1 : ℝ)) = if j = i then 1 else 0 := by
        simp [PiLp.single_apply, eq_comm]
      simp [ContinuousLinearMap.smulRight_apply, hproj]
    have hL_eq : ∀ (x : G) (hx : x ∈ e.baseSet), (L x : E3 →ₗ[ℝ] E3) = T x hx := fun x hx ↦ by
      apply LinearMap.ext; intro v
      have hv : v = ∑ i : Fin 3, (v i) • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      change L x v = (e.linearEquivAt ℝ x hx) (bianchiLeftInvTangentEquiv G u₀ x v)
      conv_lhs => rw [hv, map_sum]
      conv_rhs => rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, map_smul, hL_single, bianchiLeftInvTangentEquiv_apply,
        ← e.linearEquivAt_apply (R := ℝ) x hx]
    let T₀ : E3 ≃ₗ[ℝ] E3 := T x₀ he
    let d : G → ℝ := fun x ↦ ((T₀.symm.toContinuousLinearMap).comp (L x)).det
    have hd_cont : ContinuousAt d x₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_const.clm_comp hL_cont)
    have hcomp (x : G) (hx : x ∈ e.baseSet) :
        ((T₀.symm.toContinuousLinearMap).comp (L x) : E3 →ₗ[ℝ] E3) =
          ((T x hx).trans T₀.symm).toLinearMap := by
      rw [ContinuousLinearMap.toLinearMap_comp, hL_eq x hx]; rfl
    have hd0 : d x₀ = 1 := by
      change ((T₀.symm.toContinuousLinearMap).comp (L x₀)).det = 1
      rw [ContinuousLinearMap.det, hcomp x₀ he, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    filter_upwards [hd_cont.eventually (lt_mem_nhds (hd0 ▸ one_pos))] with x hx_pos hx
    have hdet : 0 < ((T x hx).trans T₀.symm).toLinearMap.det := by
      simpa only [d, ContinuousLinearMap.det, hcomp x hx] using hx_pos
    have hpos := (o₀.map_eq_iff_det_pos ((T x hx).trans T₀.symm) (by simp)).mpr hdet
    have hT : Orientation.map (Fin 3) (T x hx) o₀ = Orientation.map (Fin 3) T₀ o₀ := by
      rw [show T x hx = ((T x hx).trans T₀.symm).trans T₀ from by ext v; simp,
        Orientation.map_trans, hpos]
    simpa only [Bundle.Trivialization.mapOrientation_apply, ← Orientation.map_trans] using hT

@[simp]
theorem bianchiLeftInvOrientation_apply
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (x : G) :
    bianchiLeftInvOrientation G u₀ o₀ x =
      Orientation.map (Fin 3) (bianchiLeftInvTangentEquiv G u₀ x) o₀ :=
  (rfl)

/-- Differential `d_x L_g : T_x G ≃ₗ[ℝ] T_{g * x} G` as a linear equivalence. -/
def bianchiMulLeftTangentEquiv (g x : G) :
    TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (g * x) where
  toFun := mfderiv (𝓡 3) (𝓡 3) (g * ·) x
  invFun := mfderiv (𝓡 3) (𝓡 3) (g⁻¹ * ·) (g * x)
  left_inv v := by
    have hcomp : (fun y : G ↦ g⁻¹ * y) ∘ (fun y : G ↦ g * y) = id :=
      funext fun y ↦ inv_mul_cancel_left g y
    have hm := congrArg (fun φ : G → G ↦ (mfderiv (𝓡 3) (𝓡 3) φ x v : E3)) hcomp
    have hc := mfderiv_comp_apply_of_eq x (mdifferentiableAt_mul_left (a := g⁻¹))
      (mdifferentiableAt_mul_left (a := g)) rfl v
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at hm
    exact (congrArg (fun z ↦ (z : E3)) hc).symm.trans hm
  right_inv v := by
    have hcomp : (fun y : G ↦ g * y) ∘ (fun y : G ↦ g⁻¹ * y) = id :=
      funext fun y ↦ mul_inv_cancel_left g y
    have hm := congrArg (fun φ : G → G ↦ (mfderiv (𝓡 3) (𝓡 3) φ (g * x) v : E3)) hcomp
    have hc := mfderiv_comp_apply_of_eq (g * x) (mdifferentiableAt_mul_left (a := g))
      (mdifferentiableAt_mul_left (a := g⁻¹)) (inv_mul_cancel_left g x) v
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at hm
    exact (congrArg (fun z ↦ (z : E3)) hc).symm.trans hm
  map_add' := map_add _
  map_smul' := map_smul _

@[simp]
theorem bianchiMulLeftTangentEquiv_apply (g x : G) (v : TangentSpace (𝓡 3) x) :
    bianchiMulLeftTangentEquiv G g x v = mfderiv (𝓡 3) (𝓡 3) (g * ·) x v := by
  rfl

/-- Left translation preserves `bianchiLeftInvOrientation`. -/
theorem bianchiLeftInvOrientation_mul_left
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (g x : G) :
    Orientation.map (Fin 3)
        (bianchiMulLeftTangentEquiv G g x) (bianchiLeftInvOrientation G u₀ o₀ x) =
      bianchiLeftInvOrientation G u₀ o₀ (g * x) := by
  rw [bianchiLeftInvOrientation_apply, bianchiLeftInvOrientation_apply, ← Orientation.map_trans]
  exact congrArg (fun e : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (g * x) ↦ Orientation.map (Fin 3) e o₀)
    (LinearEquiv.ext fun v ↦ mfderiv_mul_left_mulInvariantVectorField g x (u₀ v))

section BianchiRiemannian

open scoped Bundle

/-- `RiemannianBundle` structure on `G` induced by `bianchiLeftInvMetric G b hsymm hpos`. -/
@[instance_reducible]
def bianchiRiemannianBundle
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v) :
    RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y) :=
  ⟨(bianchiLeftInvMetric G b hsymm hpos).toRiemannianMetric⟩

/-- Left-invariant orthonormal frame at `x : G` induced by an orthonormal basis
`u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G)` for `b`. -/
def bianchiLeftInvFrame
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w) (x : G) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x where
  toLinearEquiv := bianchiLeftInvTangentEquiv G u₀ x
  norm_map' v := by
    have hsq : ‖bianchiLeftInvTangentEquiv G u₀ x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      subst hR
      rw [bianchiRiemannianBundle, Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]
      change (bianchiLeftInvMetric G b hsymm hpos).inner x
        (mulInvariantVectorField (u₀ v) x) (mulInvariantVectorField (u₀ v) x) = inner ℝ v v
      exact (TauCeti.leftInvariantMetric_inner_mulInvariantVectorField (I := 𝓡 3)
        (m := ∞) (n := ∞) (by simp) b hsymm hpos x (u₀ v) (u₀ v)).trans (hu₀ v v)
    nlinarith [norm_nonneg (bianchiLeftInvTangentEquiv G u₀ x v), norm_nonneg v]

@[simp]
theorem bianchiLeftInvFrame_apply
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w) (x : G) (v : EuclideanSpace ℝ (Fin 3)) :
    bianchiLeftInvFrame G b hsymm hpos hR u₀ hu₀ x v =
      mulInvariantVectorField (u₀ v) x :=
  (rfl)

/-- The left-invariant orthonormal frame `bianchiLeftInvFrame` belongs to `orientedFrames`. -/
theorem bianchiLeftInvFrame_mem_orientedFrames
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (x : G) :
    (⟨x, bianchiLeftInvFrame G b hsymm hpos hR u₀ hu₀ x⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) ∈
      OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ := by
  rw [OrthonormalFrameBundle.mem_orientedFrames_iff, bianchiLeftInvOrientation_apply]
  rfl

private theorem continuous_leftInvFrameCoord
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x) :
    Continuous (fun p : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3 ↦
      ((Unitary.linearIsometryEquiv.symm (p.frame.trans (L p.proj).symm) :
          unitary (E3 →L[ℝ] E3)) : E3 →L[ℝ] E3)) := by
  rw [continuous_clm_apply]; intro v
  let e₁ := trivializationAt E3 (TangentSpace (𝓡 3)) (1 : G)
  have he₁ : (1 : G) ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' (1 : G)
  let invDeriv (p : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) :
      TangentSpace (𝓡 3) (1 : G) :=
    (mfderiv (𝓡 3) (𝓡 3) (p.proj⁻¹ * ·) p.proj (p.frame v) : E3)
  have htm : Continuous (fun p :
      OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3 ↦
        (tangentMap% (fun q : G × G ↦ q.1 * q.2))
          ((equivTangentBundleProd (𝓡 3) G (𝓡 3) G).symm
            (⟨p.proj⁻¹, (0 : TangentSpace (𝓡 3) p.proj⁻¹)⟩, ⟨p.proj, p.frame v⟩))) :=
    (contMDiff_tangentMap_mul_prod (I := 𝓡 3) (G := G) (m := 0) (n := ∞)
      (by simp)).continuous.comp
      (((contMDiff_tangentBundle_mk_zero (I := 𝓡 3) (M := G) (n := ∞)
        (contMDiff_inv (𝓡 3) ∞)).continuous.comp
          OrthonormalFrameBundle.continuous_proj).prodMk
        (OrthonormalFrameBundle.continuous_totalSpaceMk_frame v))
  have htm_eq : ∀ p : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3,
      (tangentMap% (fun q : G × G ↦ q.1 * q.2))
        ((equivTangentBundleProd (𝓡 3) G (𝓡 3) G).symm
          (⟨p.proj⁻¹, 0⟩, ⟨p.proj, p.frame v⟩)) =
      (⟨(1 : G), invDeriv p⟩ : TangentBundle (𝓡 3) G) := fun p ↦ by
    rw [tangentMap_mul_prod_apply, map_zero, zero_add]
    exact TotalSpace.ext (inv_mul_cancel p.proj) (@HEq.rfl E3 (invDeriv p))
  have htriv : Continuous (fun p :
      OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3 ↦
        (e₁ ⟨(1 : G), invDeriv p⟩).2) :=
    continuous_snd.comp (e₁.continuousOn_toFun.comp_continuous (htm.congr htm_eq)
      fun _ ↦ e₁.mem_source.2 he₁)
  refine ((u₀.symm.toLinearMap.continuous_of_finiteDimensional).comp htriv).congr fun p ↦ ?_
  have hw : (e₁ ⟨(1 : G), invDeriv p⟩).2 = invDeriv p := by
    rw [← e₁.continuousLinearMapAt_apply_of_mem (R := ℝ) he₁]
    exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self (1 : G) (invDeriv p)
  change u₀.symm ((e₁ ⟨(1 : G), invDeriv p⟩).2) = (L p.proj).symm (p.frame v)
  rw [hw]
  have hsymm : (L p.proj).symm.toLinearEquiv =
      (bianchiLeftInvTangentEquiv G u₀ p.proj).symm :=
    congrArg LinearEquiv.symm (hL_lin p.proj)
  exact (congrArg (fun φ : TangentSpace (𝓡 3) p.proj ≃ₗ[ℝ] E3 ↦ φ (p.frame v)) hsymm).symm

private theorem continuous_leftInvFrameSection
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x) :
    Continuous (fun x : G ↦
      (⟨x, L x⟩ : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3)) := by
  refine OrthonormalFrameBundle.continuous_iff.2 fun v ↦ ?_
  refine (contMDiff_mulInvariantVectorField_infty (I := 𝓡 3) (G := G) (u₀ v)).continuous.congr
    fun x ↦ ?_
  have happ := congrArg (fun φ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x ↦ φ v) (hL_lin x)
  exact (congrArg (fun w ↦ (⟨x, w⟩ : TangentBundle (𝓡 3) G)) happ).symm

private theorem leftInvFrame_mem_orientedFrames
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x) (x : G) :
    (⟨x, L x⟩ : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) ∈
      OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ := by
  rw [OrthonormalFrameBundle.mem_orientedFrames_iff, bianchiLeftInvOrientation_apply, hL_lin x]

omit [Group G] [LieGroup (𝓡 3) ∞ G] in
private theorem op_smul_leftInvFrame_eq
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (p : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) :
    op (Unitary.linearIsometryEquiv.symm (p.frame.trans (L p.proj).symm)) •
      (⟨p.proj, L p.proj⟩ : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) =
      p := by
  cases p with | mk x f =>
    rw [show (op (Unitary.linearIsometryEquiv.symm (f.trans (L x).symm)) • ⟨x, L x⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) =
      ⟨x, (op (Unitary.linearIsometryEquiv.symm (f.trans (L x).symm)) • ⟨x, L x⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3).frame⟩ from rfl,
      OrthonormalFrameBundle.mk_eq_mk_iff]
    ext v
    simp [OrthonormalFrameBundle.frame_smul_apply]

private theorem leftInvFrame_coord_mem_so
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x)
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) :
    Unitary.linearIsometryEquiv.symm (p.1.frame.trans (L p.1.proj).symm) ∈
      TauCeti.specialOrthogonalGroup E3 := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  refine (OrthonormalFrameBundle.smul_mem_orientedFrames_iff hcard
    (leftInvFrame_mem_orientedFrames G u₀ o₀ L hL_lin p.1.proj)).mp ?_
  rw [op_smul_leftInvFrame_eq G L p.1]; exact p.2

private theorem orientedFrameBundle_left_inv
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x)
    (hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3)
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) :
    (⟨op (so3HomeomorphSpecialOrthogonalEuclidean
          (so3HomeomorphSpecialOrthogonalEuclidean.symm
            ⟨Unitary.linearIsometryEquiv.symm (p.1.frame.trans (L p.1.proj).symm),
              leftInvFrame_coord_mem_so G u₀ o₀ L hL_lin p⟩) : unitary (E3 →L[ℝ] E3)) •
        ⟨p.1.proj, L p.1.proj⟩,
      (OrthonormalFrameBundle.smul_mem_orientedFrames_iff hcard
        (leftInvFrame_mem_orientedFrames G u₀ o₀ L hL_lin p.1.proj)).2
        (so3HomeomorphSpecialOrthogonalEuclidean _).2⟩ :
      OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) = p :=
  Subtype.ext <| by
    dsimp only
    rw [so3HomeomorphSpecialOrthogonalEuclidean.apply_symm_apply]
    exact op_smul_leftInvFrame_eq G L p.1

private theorem orientedFrameBundle_right_inv
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x)
    (hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3)
    (q : G × SO3) :
    (let p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ :=
        ⟨op (so3HomeomorphSpecialOrthogonalEuclidean q.2 : unitary (E3 →L[ℝ] E3)) • ⟨q.1, L q.1⟩,
          (OrthonormalFrameBundle.smul_mem_orientedFrames_iff hcard
            (leftInvFrame_mem_orientedFrames G u₀ o₀ L hL_lin q.1)).2
            (so3HomeomorphSpecialOrthogonalEuclidean q.2).2⟩;
      (p.1.proj, so3HomeomorphSpecialOrthogonalEuclidean.symm
        ⟨Unitary.linearIsometryEquiv.symm (p.1.frame.trans (L p.1.proj).symm),
          leftInvFrame_coord_mem_so G u₀ o₀ L hL_lin p⟩)) = q :=
  Prod.ext rfl <| by
    dsimp only
    apply so3HomeomorphSpecialOrthogonalEuclidean.injective
    rw [so3HomeomorphSpecialOrthogonalEuclidean.apply_symm_apply]
    apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    let p₀ : OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3 := ⟨q.1, L q.1⟩
    let u : unitary (E3 →L[ℝ] E3) := so3HomeomorphSpecialOrthogonalEuclidean q.2
    change (L q.1).symm ((op u • p₀).frame v) = (u : E3 →L[ℝ] E3) v
    rw [OrthonormalFrameBundle.frame_smul_apply]
    simp [p₀]

private def orientedFrameBundleHomeomorphOfFrame
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x)
    (hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3) :
    OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ ≃ₜ
      G × SO3 where
  toFun p :=
    (p.1.proj, so3HomeomorphSpecialOrthogonalEuclidean.symm
      ⟨Unitary.linearIsometryEquiv.symm (p.1.frame.trans (L p.1.proj).symm),
        leftInvFrame_coord_mem_so G u₀ o₀ L hL_lin p⟩)
  invFun q :=
    ⟨op (so3HomeomorphSpecialOrthogonalEuclidean q.2 : unitary (E3 →L[ℝ] E3)) • ⟨q.1, L q.1⟩,
      (OrthonormalFrameBundle.smul_mem_orientedFrames_iff hcard
        (leftInvFrame_mem_orientedFrames G u₀ o₀ L hL_lin q.1)).2
        (so3HomeomorphSpecialOrthogonalEuclidean q.2).2⟩
  left_inv := orientedFrameBundle_left_inv G u₀ o₀ L hL_lin hcard
  right_inv := orientedFrameBundle_right_inv G u₀ o₀ L hL_lin hcard
  continuous_toFun :=
    (OrthonormalFrameBundle.continuous_proj.comp continuous_subtype_val).prodMk
      (so3HomeomorphSpecialOrthogonalEuclidean.symm.continuous.comp
        (Continuous.subtype_mk
          (Continuous.subtype_mk
            ((continuous_leftInvFrameCoord G u₀ L hL_lin).comp continuous_subtype_val) _) _))
  continuous_invFun :=
    Continuous.subtype_mk
      (((continuous_op.comp (continuous_subtype_val.comp
        (so3HomeomorphSpecialOrthogonalEuclidean.continuous.comp continuous_snd))).smul
          ((continuous_leftInvFrameSection G u₀ L hL_lin).comp continuous_fst))) _

/-- Canonical homeomorphism trivializing the oriented orthonormal frame bundle of
`(G, bianchiLeftInvMetric, bianchiLeftInvOrientation)` as `G × SO(3)`. -/
def bianchiOrientedFrameBundleHomeomorph
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) :
    OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ ≃ₜ
      G × Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  orientedFrameBundleHomeomorphOfFrame G u₀ o₀
    (bianchiLeftInvFrame G b hsymm hpos hR u₀ hu₀) (fun _ ↦ rfl) (by simp)

theorem bianchiOrientedFrameBundleHomeomorph_symm_coe
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
    (q : G × Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀).symm q).1 =
      op (so3MulEquivSpecialOrthogonalEuclidean q.2 :
          unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) •
        ⟨q.1, bianchiLeftInvFrame G b hsymm hpos hR u₀ hu₀ q.1⟩ :=
  (rfl)

/-- `bianchiOrientedFrameBundleHomeomorph` intertwines the right `SO(3)`-action on oriented
orthonormal frames with right multiplication `(x, O') ↦ (x, O' * O)`. -/
theorem bianchiOrientedFrameBundleHomeomorph_smul
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀)
    (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀
        ⟨op (so3MulEquivSpecialOrthogonalEuclidean O :
            unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) • p.1,
          (OrthonormalFrameBundle.smul_mem_orientedFrames_iff (by simp) p.2).2
            (so3MulEquivSpecialOrthogonalEuclidean O).2⟩ =
      ((bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀ p).1,
        (bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀ p).2 * O) := by
  let Φ := bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀
  let q := Φ p
  have hp : p.1 = (Φ.symm q).1 := congrArg Subtype.val (Φ.symm_apply_apply p).symm
  have hsymm_coe (r : G × SO3) : (Φ.symm r).1 =
      op (so3MulEquivSpecialOrthogonalEuclidean r.2 : unitary (E3 →L[ℝ] E3)) •
        ⟨r.1, bianchiLeftInvFrame G b hsymm hpos hR u₀ hu₀ r.1⟩ :=
    bianchiOrientedFrameBundleHomeomorph_symm_coe G b hsymm hpos hR u₀ hu₀ o₀ r
  have hL :
      (⟨op (so3MulEquivSpecialOrthogonalEuclidean O : unitary (E3 →L[ℝ] E3)) • p.1,
          (OrthonormalFrameBundle.smul_mem_orientedFrames_iff (by simp) p.2).2
            (so3MulEquivSpecialOrthogonalEuclidean O).2⟩ :
        OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) =
      Φ.symm (q.1, q.2 * O) := by
    apply Subtype.ext
    change op (so3MulEquivSpecialOrthogonalEuclidean O : unitary (E3 →L[ℝ] E3)) • p.1 =
      (Φ.symm (q.1, q.2 * O)).1
    rw [hp, hsymm_coe q, hsymm_coe (q.1, q.2 * O), smul_smul, ← op_mul, ← Submonoid.coe_mul,
      ← map_mul]
  rw [hL, Φ.apply_symm_apply]

/-- Differential `d_x L_g` as a linear isometry of `(G, bianchiLeftInvMetric)`. -/
def bianchiMulLeftIsom
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos) (g x : G) :
    TangentSpace (𝓡 3) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) (g * x) where
  toLinearEquiv := bianchiMulLeftTangentEquiv G g x
  norm_map' v := by
    have hsq : ‖bianchiMulLeftTangentEquiv G g x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      subst hR
      rw [bianchiRiemannianBundle, Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle,
        Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]
      exact TauCeti.leftInvariantMetric_inner_mfderiv_mul_left (by simp) b hsymm hpos g x v v
    nlinarith [norm_nonneg (bianchiMulLeftTangentEquiv G g x v), norm_nonneg v]

private theorem mulLeft_mem_orientedFrames
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (M : ∀ g x : G, TangentSpace (𝓡 3) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) (g * x))
    (hM_lin : ∀ g x : G, (M g x).toLinearEquiv = bianchiMulLeftTangentEquiv G g x)
    (g : G)
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) :
    (⟨g * p.1.proj, p.1.frame.trans (M g p.1.proj)⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) ∈
      OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ := by
  rw [OrthonormalFrameBundle.mem_orientedFrames_iff]
  change Orientation.map (Fin 3)
      (p.1.frame.toLinearEquiv.trans (M g p.1.proj).toLinearEquiv) o₀ =
    bianchiLeftInvOrientation G u₀ o₀ (g * p.1.proj)
  rw [hM_lin g p.1.proj, Orientation.map_trans,
    (OrthonormalFrameBundle.mem_orientedFrames_iff).mp p.2]
  exact bianchiLeftInvOrientation_mul_left G u₀ o₀ g p.1.proj

private theorem orientedFrameBundleHomeomorphOfFrame_mul_left
    [RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (u₀ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ E3 (Fin 3))
    (L : ∀ x : G, E3 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    (hL_lin : ∀ x : G, (L x).toLinearEquiv = bianchiLeftInvTangentEquiv G u₀ x)
    (M : ∀ g x : G, TangentSpace (𝓡 3) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) (g * x))
    (hM_lin : ∀ g x : G, (M g x).toLinearEquiv = bianchiMulLeftTangentEquiv G g x)
    (hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3)
    (g : G)
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀)
    (hmem : (⟨g * p.1.proj, p.1.frame.trans (M g p.1.proj)⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) ∈
      OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) :
    orientedFrameBundleHomeomorphOfFrame G u₀ o₀ L hL_lin hcard
        ⟨⟨g * p.1.proj, p.1.frame.trans (M g p.1.proj)⟩, hmem⟩ =
      (g * (orientedFrameBundleHomeomorphOfFrame G u₀ o₀ L hL_lin hcard p).1,
        (orientedFrameBundleHomeomorphOfFrame G u₀ o₀ L hL_lin hcard p).2) := by
  let Φ := orientedFrameBundleHomeomorphOfFrame G u₀ o₀ L hL_lin hcard
  let q := Φ p
  have hsymm_coe (r : G × SO3) : (Φ.symm r).1 =
      op (so3HomeomorphSpecialOrthogonalEuclidean r.2 : unitary (E3 →L[ℝ] E3)) •
        ⟨r.1, L r.1⟩ := rfl
  have hp1 : p.1 = op (so3HomeomorphSpecialOrthogonalEuclidean q.2 : unitary (E3 →L[ℝ] E3)) •
      ⟨q.1, L q.1⟩ :=
    (congrArg Subtype.val (Φ.symm_apply_apply p).symm).trans (hsymm_coe q)
  have hproj : p.1.proj = q.1 := rfl
  have hL :
      (⟨⟨g * p.1.proj, p.1.frame.trans (M g p.1.proj)⟩, hmem⟩ :
        OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) =
      Φ.symm (g * q.1, q.2) := by
    apply Subtype.ext
    change (⟨g * p.1.proj, p.1.frame.trans (M g p.1.proj)⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) =
      (Φ.symm (g * q.1, q.2)).1
    rw [hsymm_coe (g * q.1, q.2)]
    have hcast :
        (⟨g * p.1.proj, p.1.frame.trans (M g p.1.proj)⟩ :
          OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) =
        ⟨g * q.1, (hproj ▸ p.1.frame).trans (M g q.1)⟩ := by
      cases hproj; rfl
    rw [hcast]
    refine OrthonormalFrameBundle.mk_eq_mk_iff.mpr ?_
    ext v
    have hv := congrArg (fun z : OrthonormalFrameBundle ℝ E3
      (fun y : G ↦ TangentSpace (𝓡 3) y) E3 ↦ z.frame v) hp1
    have hpv : (hproj ▸ p.1.frame) v =
        L q.1 (((so3HomeomorphSpecialOrthogonalEuclidean q.2 : unitary (E3 →L[ℝ] E3)) :
          E3 →L[ℝ] E3) v) := by
      cases hproj; exact hv
    let w := ((so3HomeomorphSpecialOrthogonalEuclidean q.2 : unitary (E3 →L[ℝ] E3)) :
      E3 →L[ℝ] E3) v
    change M g q.1 ((hproj ▸ p.1.frame) v) = L (g * q.1) w
    rw [hpv]
    have hLw : L q.1 w = bianchiLeftInvTangentEquiv G u₀ q.1 w :=
      congrArg (fun φ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) q.1 ↦ φ w) (hL_lin q.1)
    have hLw' : L (g * q.1) w = bianchiLeftInvTangentEquiv G u₀ (g * q.1) w :=
      congrArg (fun φ : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (g * q.1) ↦ φ w) (hL_lin (g * q.1))
    have hMw : M g q.1 (L q.1 w) = bianchiMulLeftTangentEquiv G g q.1 (L q.1 w) :=
      congrArg (fun φ : TangentSpace (𝓡 3) q.1 ≃ₗ[ℝ] TangentSpace (𝓡 3) (g * q.1) ↦
        φ (L q.1 w)) (hM_lin g q.1)
    rw [hMw, hLw, hLw']
    exact mfderiv_mul_left_mulInvariantVectorField g q.1 (u₀ w)
  rw [hL, Φ.apply_symm_apply]

/-- Left translation preserves membership in `orientedFrames` for `(G, bianchiLeftInvMetric)`. -/
theorem bianchiMulLeft_mem_orientedFrames
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
    (g : G)
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) :
    (⟨g * p.1.proj, p.1.frame.trans (bianchiMulLeftIsom G b hsymm hpos hR g p.1.proj)⟩ :
        OrthonormalFrameBundle ℝ E3 (fun y : G ↦ TangentSpace (𝓡 3) y) E3) ∈
      OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀ :=
  mulLeft_mem_orientedFrames G u₀ o₀ (bianchiMulLeftIsom G b hsymm hpos hR)
    (fun _ _ ↦ rfl) g p

/-- Left translation `p ↦ (g * x, d_x L_g ∘ p.frame)` corresponds under
`bianchiOrientedFrameBundleHomeomorph` to `(x, O) ↦ (g * x, O)`. -/
theorem bianchiOrientedFrameBundleHomeomorph_mul_left
    (b : TangentSpace (𝓡 3) (1 : G) →L[ℝ] TangentSpace (𝓡 3) (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    [instR : RiemannianBundle (fun y : G ↦ TangentSpace (𝓡 3) y)]
    (hR : instR = bianchiRiemannianBundle G b hsymm hpos)
    (u₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (1 : G))
    (hu₀ : ∀ v w, b (u₀ v) (u₀ w) = inner ℝ v w)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
    (g : G)
    (p : OrthonormalFrameBundle.orientedFrames (bianchiLeftInvOrientation G u₀ o₀) o₀) :
    bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀
        ⟨⟨g * p.1.proj, p.1.frame.trans (bianchiMulLeftIsom G b hsymm hpos hR g p.1.proj)⟩,
          bianchiMulLeft_mem_orientedFrames G b hsymm hpos hR u₀ o₀ g p⟩ =
      (g * (bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀ p).1,
        (bianchiOrientedFrameBundleHomeomorph G b hsymm hpos hR u₀ hu₀ o₀ p).2) :=
  orientedFrameBundleHomeomorphOfFrame_mul_left G u₀ o₀
    (bianchiLeftInvFrame G b hsymm hpos hR u₀ hu₀) (fun _ ↦ rfl)
    (bianchiMulLeftIsom G b hsymm hpos hR) (fun _ _ ↦ rfl) (by simp) g p
    (bianchiMulLeft_mem_orientedFrames G b hsymm hpos hR u₀ o₀ g p)

end BianchiRiemannian

end BianchiHomogeneous

/-! ### 3. Existence and Uniqueness of Homogeneous Spin Structure (Lawn 2022) -/

section BianchiSpin

attribute [local instance] su2ChartedSpace isManifold_su2 lieGroup_su2

section BianchiSpinBase

variable (G : Type*) [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G]

/-- Trivial principal `SU(2)`-bundle `G × SU(2) → G` serving as the spin bundle of `G`. -/
abbrev bianchiSpinBundle : G → Type _ :=
  Bundle.Trivial G TauCeti.SU2

/-- Canonical spin structure on `bianchiSpinBundle G` over `bianchiFrameBundle G`. -/
def bianchiSpinStructure :
    SpinStructure (𝓡 3) (𝓡 3) (𝓡 3) TauCeti.SU2
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) (bianchiSpinBundle G)
      (bianchiFrameBundle G) where
  ρ := TauCeti.SU2.toSO3
  contMDiff_ρ := contMDiff_toSO3
  isDoubleCover_ρ := isDoubleCover_su2ToSO3
  dρ := toSO3LieAlgebraCLE
  hdρ := toSO3LieAlgebraCLE_apply
  ρBar _ s := TauCeti.SU2.toSO3 s
  ρBar_op_smul _ s p := by simp [map_mul]
  contMDiff_ρBarTotal := by
    let dSpin := ManifoldTotalSpace.diffeomorphProd ∞ G TauCeti.SU2 (𝓡 3) (𝓡 3)
    let dSO3 := ManifoldTotalSpace.diffeomorphProd ∞ G
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) (𝓡 3) (𝓡 3)
    have hcont : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun z : ManifoldTotalSpace TauCeti.SU2 (bianchiSpinBundle G) ↦
          dSO3.symm ((dSpin z).1, TauCeti.SU2.toSO3 (dSpin z).2)) :=
      dSO3.symm.contMDiff.comp
        ((contMDiff_fst.comp dSpin.contMDiff).prodMk
          (contMDiff_toSO3.comp (contMDiff_snd.comp dSpin.contMDiff)))
    refine hcont.congr fun z ↦ ?_
    rw [ManifoldTotalSpace.diffeomorphProd_apply, ManifoldTotalSpace.diffeomorphProd_symm_apply]

@[simp]
theorem bianchiSpinStructure_ρ :
    (bianchiSpinStructure G).ρ = TauCeti.SU2.toSO3 := by rfl

@[simp]
theorem bianchiSpinStructure_dρ :
    (bianchiSpinStructure G).dρ = toSO3LieAlgebraCLE := by rfl

@[simp]
theorem bianchiSpinStructure_ρBar (x : G) (s : TauCeti.SU2) :
    (bianchiSpinStructure G).ρBar x s = TauCeti.SU2.toSO3 s := by rfl

@[grind =]
theorem bianchiSpinStructure_ρBarTotal_homeomorph (x : G) (s : TauCeti.SU2) :
    (bianchiSpinStructure G).ρBarTotal
        (ManifoldTotalSpace.homeomorph TauCeti.SU2 (bianchiSpinBundle G) ⟨x, s⟩) =
      ManifoldTotalSpace.homeomorph (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (bianchiFrameBundle G) ⟨x, TauCeti.SU2.toSO3 s⟩ :=
  (bianchiSpinStructure G).ρBarTotal_homeomorph x s

end BianchiSpinBase

section BianchiSpinGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G]
  [LieGroup (𝓡 3) ∞ G]

/-- Canonical homogeneous spin structure on the Bianchi Lie group `G`. -/
def bianchiHomogeneousSpinStructure :
    HomogeneousSpinStructure (𝓡 3) (𝓡 3) (𝓡 3) (𝓡 3) G TauCeti.SU2
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) (bianchiSpinBundle G)
      (bianchiFrameBundle G) (bianchiFrameAction G) where
  toSpinStructure := bianchiSpinStructure G
  ABar := trivialEquivariantAction G (𝓡 3) TauCeti.SU2
  ρBarTotal_LBar' g z := by
    obtain ⟨⟨x, s⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph TauCeti.SU2 (bianchiSpinBundle G)).surjective z
    rw [trivialEquivariantAction_Ltilde_homeomorph, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    dsimp only
    rw [bianchiSpinStructure_ρBar, bianchiSpinStructure_ρBar,
      bianchiFrameAction_Ltilde_homeomorph]

@[simp]
theorem bianchiHomogeneousSpinStructure_toSpinStructure :
    (bianchiHomogeneousSpinStructure G).toSpinStructure = bianchiSpinStructure G :=
  (rfl)

@[simp, grind =]
theorem bianchiHomogeneousSpinStructure_Ltilde_homeomorph (g x : G) (s : TauCeti.SU2) :
    (bianchiHomogeneousSpinStructure G).ABar.Ltilde g
        (ManifoldTotalSpace.homeomorph TauCeti.SU2 (bianchiSpinBundle G) ⟨x, s⟩) =
      ManifoldTotalSpace.homeomorph TauCeti.SU2 (bianchiSpinBundle G) ⟨g * x, s⟩ :=
  trivialEquivariantAction_Ltilde_homeomorph G (𝓡 3) TauCeti.SU2 g x s

@[simp]
theorem bianchiHomogeneousSpinStructure_isotropyHom_eq_one
    (p₀ : bianchiSpinBundle G (1 : G)) (h : MulAction.stabilizer G (1 : G)) :
    (bianchiHomogeneousSpinStructure G).ABar.isotropyHom (1 : G) p₀ h = 1 := by
  have _ := subsingleton_stabilizer_one G
  rw [Subsingleton.elim h 1, map_one]

end BianchiSpinGroup

/-- Uniqueness of the lifted `G`-action on a fixed connected-base spin structure (Lawn 2022):
any two lifts of `A.Ltilde` to `S` coincide. -/
theorem bianchi_homogeneousSpinStructure_lift_unique
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G]
    [ConnectedSpace G]
    {EB HB M EK HK K : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace M]
    [ChartedSpace HB M] [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    [LieGroup IK ∞ K] [MulAction G M]
    {PSpin : M → Type*} [TopologicalSpace (TotalSpace TauCeti.SU2 PSpin)]
    [∀ b, TopologicalSpace (PSpin b)] [FiberBundle TauCeti.SU2 PSpin]
    [∀ b, MulAction TauCeti.SU2ᵐᵒᵖ (PSpin b)] [PrincipalBundle TauCeti.SU2 PSpin]
    {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [PrincipalBundle K P]
    {A : EquivariantPrincipalAction (𝓡 3) IB IK G K P}
    (H₁ H₂ : HomogeneousSpinStructure (𝓡 3) IB (𝓡 3) IK G TauCeti.SU2 K PSpin P A)
    (hS : H₁.toSpinStructure = H₂.toSpinStructure) :
    H₁.ABar = H₂.ABar := by
  rcases H₁ with ⟨S₁, ABar₁, hL₁⟩
  rcases H₂ with ⟨S₂, ABar₂, hL₂⟩
  dsimp only at hS ⊢
  subst hS
  have hLtilde : ∀ (g : G) (x : ManifoldTotalSpace TauCeti.SU2 PSpin),
      ABar₁.Ltilde g x = ABar₂.Ltilde g x := fun g x ↦ by
    let γ₁ : G → ManifoldTotalSpace TauCeti.SU2 PSpin := fun g' ↦ ABar₁.Ltilde g' x
    let γ₂ : G → ManifoldTotalSpace TauCeti.SU2 PSpin := fun g' ↦ ABar₂.Ltilde g' x
    have hcont₁ : Continuous γ₁ :=
      ABar₁.contMDiff_Ltilde.continuous.comp (continuous_id.prodMk continuous_const)
    have hcont₂ : Continuous γ₂ :=
      ABar₂.contMDiff_Ltilde.continuous.comp (continuous_id.prodMk continuous_const)
    have hcomp : S₁.ρBarTotal ∘ γ₁ = S₁.ρBarTotal ∘ γ₂ := funext fun g' ↦ by
      change S₁.ρBarTotal (ABar₁.Ltilde g' x) = S₁.ρBarTotal (ABar₂.Ltilde g' x)
      rw [S₁.ρBarTotal_def]
      exact (hL₁ g' x).trans (hL₂ g' x).symm
    have h1 : γ₁ 1 = γ₂ 1 := by simp [γ₁, γ₂]
    exact congrFun (S₁.isDoubleCover_ρBarTotal.isCoveringMap.eq_of_comp_eq hcont₁ hcont₂ hcomp
      1 h1) g
  have hLtilde_eq : ABar₁.Ltilde = ABar₂.Ltilde := by ext g x; exact hLtilde g x
  cases ABar₁; cases ABar₂; simp only at hLtilde_eq; subst hLtilde_eq; rfl

private theorem totalSpace_mk_cast_snd {F M : Type*} {E : M → Type*} {b : M}
    (z : TotalSpace F E) (hz : z.proj = b) : (⟨b, hz ▸ z.2⟩ : TotalSpace F E) = z := by
  rcases z with ⟨b', p'⟩; dsimp only at hz ⊢; cases hz; rfl

variable (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G]
  [LieGroup (𝓡 3) ∞ G]

/-- Any two homogeneous spin structures on `G` with the same covering homomorphism
`H₁.ρ = H₂.ρ` are isomorphic as homogeneous spin structures. -/
theorem bianchi_homogeneousSpinStructure_equiv
    {PSpin₁ PSpin₂ : G → Type*}
    [TopologicalSpace (TotalSpace TauCeti.SU2 PSpin₁)] [∀ b, TopologicalSpace (PSpin₁ b)]
    [FiberBundle TauCeti.SU2 PSpin₁] [∀ b, MulAction TauCeti.SU2ᵐᵒᵖ (PSpin₁ b)]
    [PrincipalBundle TauCeti.SU2 PSpin₁]
    [TopologicalSpace (TotalSpace TauCeti.SU2 PSpin₂)] [∀ b, TopologicalSpace (PSpin₂ b)]
    [FiberBundle TauCeti.SU2 PSpin₂] [∀ b, MulAction TauCeti.SU2ᵐᵒᵖ (PSpin₂ b)]
    [PrincipalBundle TauCeti.SU2 PSpin₂]
    (H₁ : HomogeneousSpinStructure (𝓡 3) (𝓡 3) (𝓡 3) (𝓡 3) G TauCeti.SU2
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) PSpin₁ (bianchiFrameBundle G)
      (bianchiFrameAction G))
    (H₂ : HomogeneousSpinStructure (𝓡 3) (𝓡 3) (𝓡 3) (𝓡 3) G TauCeti.SU2
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) PSpin₂ (bianchiFrameBundle G)
      (bianchiFrameAction G))
    (hρ : H₁.ρ = H₂.ρ) :
    ∃ F : ManifoldTotalSpace TauCeti.SU2 PSpin₁ ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
        ManifoldTotalSpace TauCeti.SU2 PSpin₂,
      (∀ (s : TauCeti.SU2) (x : ManifoldTotalSpace TauCeti.SU2 PSpin₁),
        F (op s • x) = op s • F x) ∧
      (∀ x : ManifoldTotalSpace TauCeti.SU2 PSpin₁, H₂.ρBarTotal (F x) = H₁.ρBarTotal x) ∧
      (∀ (g : G) (x : ManifoldTotalSpace TauCeti.SU2 PSpin₁),
        F (H₁.ABar.Ltilde g x) = H₂.ABar.Ltilde g (F x)) := by
  let x₀F : ManifoldTotalSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (bianchiFrameBundle G) :=
    ManifoldTotalSpace.homeomorph (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (bianchiFrameBundle G) ⟨(1 : G), (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)⟩
  obtain ⟨z₁, hz₁⟩ := H₁.toSpinStructure.ρBarTotal_surjective x₀F
  obtain ⟨z₂, hz₂⟩ := H₂.toSpinStructure.ρBarTotal_surjective x₀F
  let s₁ (b : G) : ManifoldTotalSpace TauCeti.SU2 PSpin₁ := H₁.ABar.Ltilde b z₁
  let s₂ (b : G) : ManifoldTotalSpace TauCeti.SU2 PSpin₂ := H₂.ABar.Ltilde b z₂
  have hz₁_proj : ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm z₁).proj = 1 := by
    have hp := H₁.ρBarTotal_proj z₁; rw [hz₁, Homeomorph.symm_apply_apply] at hp; exact hp.symm
  have hz₂_proj : ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂).symm z₂).proj = 1 := by
    have hp := H₂.ρBarTotal_proj z₂; rw [hz₂, Homeomorph.symm_apply_apply] at hp; exact hp.symm
  have hs₁_proj (b : G) :
      ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm (s₁ b)).proj = b := by
    dsimp only [s₁]; rw [H₁.ABar.proj_Ltilde, hz₁_proj, smul_eq_mul, mul_one]
  have hs₂_proj (b : G) :
      ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂).symm (s₂ b)).proj = b := by
    dsimp only [s₂]; rw [H₂.ABar.proj_Ltilde, hz₂_proj, smul_eq_mul, mul_one]
  let σ₁ (b : G) : PSpin₁ b :=
    (hs₁_proj b) ▸ ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm (s₁ b)).2
  let σ₂ (b : G) : PSpin₂ b :=
    (hs₂_proj b) ▸ ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂).symm (s₂ b)).2
  have hσ₁_eq (b : G) : ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁ ⟨b, σ₁ b⟩ = s₁ b :=
    (congrArg (ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁)
      (totalSpace_mk_cast_snd _ (hs₁_proj b))).trans
      ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).apply_symm_apply _)
  have hσ₂_eq (b : G) : ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂ ⟨b, σ₂ b⟩ = s₂ b :=
    (congrArg (ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂)
      (totalSpace_mk_cast_snd _ (hs₂_proj b))).trans
      ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂).apply_symm_apply _)
  let e : ∀ b : G, PSpin₁ b ≃ PSpin₂ b := fun b ↦
    { toFun := fun p ↦ op (PrincipalBundle.division TauCeti.SU2 (σ₁ b) p) • σ₂ b
      invFun := fun q ↦ op (PrincipalBundle.division TauCeti.SU2 (σ₂ b) q) • σ₁ b
      left_inv := fun p ↦ by
        dsimp only
        rw [PrincipalBundle.division_smul_right, PrincipalBundle.division_self, one_mul,
          PrincipalBundle.smul_division]
      right_inv := fun q ↦ by
        dsimp only
        rw [PrincipalBundle.division_smul_right, PrincipalBundle.division_self, one_mul,
          PrincipalBundle.smul_division] }
  have he_smul (b : G) (s : TauCeti.SU2) (p : PSpin₁ b) : e b (op s • p) = op s • e b p := by
    change op (PrincipalBundle.division TauCeti.SU2 (σ₁ b) (op s • p)) • σ₂ b =
      op s • (op (PrincipalBundle.division TauCeti.SU2 (σ₁ b) p) • σ₂ b)
    rw [PrincipalBundle.division_smul_right, op_mul, mul_smul]
  have hf_smooth : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := TauCeti.SU2) fun b ↦ e b) := fun x ↦ by
    let proj₁ : ManifoldTotalSpace TauCeti.SU2 PSpin₁ → G :=
      fun y ↦ ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm y).proj
    have hproj₁ : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ proj₁ :=
      ManifoldTotalSpace.contMDiff_proj ∞ TauCeti.SU2 PSpin₁ (𝓡 3) (𝓡 3)
    have hσ₁_at : ContMDiffAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun y ↦ ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁ ⟨proj₁ y, σ₁ (proj₁ y)⟩) x :=
      ((H₁.ABar.contMDiff_Ltilde.comp
        (contMDiff_id.prodMk (contMDiff_const (c := z₁)))).comp
          hproj₁).contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ hσ₁_eq (proj₁ y))
    have hσ₂_at : ContMDiffAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun y ↦ ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂ ⟨proj₁ y, σ₂ (proj₁ y)⟩) x :=
      ((H₂.ABar.contMDiff_Ltilde.comp
        (contMDiff_id.prodMk (contMDiff_const (c := z₂)))).comp
          hproj₁).contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ hσ₂_eq (proj₁ y))
    have hy_at : ContMDiffAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun y ↦ ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁
          ⟨proj₁ y, ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm y).2⟩) x :=
      contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        (ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).apply_symm_apply y)
    refine (hσ₂_at.totalSpaceMk_smul (hσ₁_at.division hy_at)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    apply (ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂).symm.injective
    simp only [Homeomorph.symm_apply_apply, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]
    rfl
  let F := TauCeti.PrincipalBundle.diffeomorphOfEquivariant TauCeti.SU2 e he_smul hf_smooth
  refine ⟨F, TauCeti.PrincipalBundle.diffeomorphOfEquivariant_op_smul e he_smul hf_smooth,
    ?_, ?_⟩
  · intro x
    let b := ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm x).proj
    let p := ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm x).2
    let s := PrincipalBundle.division TauCeti.SU2 (σ₁ b) p
    have hx_mk : x = ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁ ⟨b, p⟩ :=
      ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).apply_symm_apply x).symm
    have hx_eq : x = op s • s₁ b := by
      rw [← hσ₁_eq b, ManifoldTotalSpace.smul_homeomorph (E := PSpin₁) (op s)
        (⟨b, σ₁ b⟩ : TotalSpace TauCeti.SU2 PSpin₁), PrincipalBundle.smul_division]
      exact hx_mk
    have hFx_eq : F x = op s • s₂ b := by
      rw [hx_mk, TauCeti.PrincipalBundle.diffeomorphOfEquivariant_apply]
      change ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂ ⟨b, op s • σ₂ b⟩ = _
      rw [← ManifoldTotalSpace.smul_homeomorph (E := PSpin₂) (op s)
        (⟨b, σ₂ b⟩ : TotalSpace TauCeti.SU2 PSpin₂), hσ₂_eq b]
    rw [hFx_eq, hx_eq, H₁.toSpinStructure.ρBarTotal_op_smul,
      H₂.toSpinStructure.ρBarTotal_op_smul, hρ]
    dsimp only [s₁, s₂]
    rw [H₁.ρBarTotal_LBar, H₂.ρBarTotal_LBar, hz₁, hz₂]
  · intro g x
    let b := ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm x).proj
    let p := ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).symm x).2
    let s := PrincipalBundle.division TauCeti.SU2 (σ₁ b) p
    have hFs₁ (c : G) : F (s₁ c) = s₂ c := by
      rw [← hσ₁_eq c, TauCeti.PrincipalBundle.diffeomorphOfEquivariant_apply]
      change ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₂
        ⟨c, op (PrincipalBundle.division TauCeti.SU2 (σ₁ c) (σ₁ c)) • σ₂ c⟩ = s₂ c
      rw [PrincipalBundle.division_self, op_one, one_smul, hσ₂_eq c]
    have hx_eq : x = op s • s₁ b := by
      rw [← hσ₁_eq b, ManifoldTotalSpace.smul_homeomorph (E := PSpin₁) (op s)
        (⟨b, σ₁ b⟩ : TotalSpace TauCeti.SU2 PSpin₁), PrincipalBundle.smul_division]
      exact ((ManifoldTotalSpace.homeomorph TauCeti.SU2 PSpin₁).apply_symm_apply x).symm
    have hop := TauCeti.PrincipalBundle.diffeomorphOfEquivariant_op_smul e he_smul hf_smooth
    have hs1 : H₁.ABar.Ltilde g (s₁ b) = s₁ (g * b) := by
      dsimp only [s₁]; rw [← H₁.ABar.Ltilde_mul_apply]
    have hs2 : H₂.ABar.Ltilde g (s₂ b) = s₂ (g * b) := by
      dsimp only [s₂]; rw [← H₂.ABar.Ltilde_mul_apply]
    rw [hx_eq, H₁.ABar.Ltilde_op_smul, hop, hop, hs1, hFs₁ (g * b), hFs₁ b,
      H₂.ABar.Ltilde_op_smul, hs2]

/-- Every homogeneous spin structure on `G` with covering homomorphism `TauCeti.SU2.toSO3` is
isomorphic to `bianchiHomogeneousSpinStructure G`. -/
theorem bianchi_homogeneousSpinStructure_iso_trivial
    {PSpin : G → Type*}
    [TopologicalSpace (TotalSpace TauCeti.SU2 PSpin)] [∀ b, TopologicalSpace (PSpin b)]
    [FiberBundle TauCeti.SU2 PSpin] [∀ b, MulAction TauCeti.SU2ᵐᵒᵖ (PSpin b)]
    [PrincipalBundle TauCeti.SU2 PSpin]
    (H : HomogeneousSpinStructure (𝓡 3) (𝓡 3) (𝓡 3) (𝓡 3) G TauCeti.SU2
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) PSpin (bianchiFrameBundle G)
      (bianchiFrameAction G))
    (hρ : H.ρ = TauCeti.SU2.toSO3) :
    ∃ F : ManifoldTotalSpace TauCeti.SU2 PSpin ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯
        ManifoldTotalSpace TauCeti.SU2 (bianchiSpinBundle G),
      (∀ (s : TauCeti.SU2) (x : ManifoldTotalSpace TauCeti.SU2 PSpin),
        F (op s • x) = op s • F x) ∧
      (∀ x : ManifoldTotalSpace TauCeti.SU2 PSpin,
        (bianchiSpinStructure G).ρBarTotal (F x) = H.ρBarTotal x) ∧
      (∀ (g : G) (x : ManifoldTotalSpace TauCeti.SU2 PSpin),
        F (H.ABar.Ltilde g x) = (bianchiHomogeneousSpinStructure G).ABar.Ltilde g (F x)) :=
  bianchi_homogeneousSpinStructure_equiv G H (bianchiHomogeneousSpinStructure G) hρ

end BianchiSpin

end Papers.arxiv_2507_06104
