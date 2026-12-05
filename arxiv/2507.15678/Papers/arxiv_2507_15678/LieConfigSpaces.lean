module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Mohamed Aboussalah, Abdessalam
   Ed-dib, "GeoHNNs: Geometric Hamiltonian Neural Networks", arXiv:2507.15678 (v1),
   https://arxiv.org/abs/2507.15678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Lie Group Configuration Spaces: SO(3) and SE(3)

This module formalizes in Lean with standard Lean axioms the Lie-group, smooth-manifold,
dimension, and isometric-action foundations of the rigid-body configuration spaces
$\mathrm{SO}(3)$ and $\mathrm{SE}(3) = \mathbb{R}^3 \rtimes \mathrm{SO}(3)$ from Aboussalah and
Ed-dib, *GeoHNNs: Geometric Hamiltonian Neural Networks* (`arXiv:2507.15678v1`), Section 2.1
and Appendix A (Example A.6).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `so3_topology_facts`, `so3ToUnitaryHom`, `isOpenEmbedding_so3ToUnitary`, `so3ChartedSpace`,
  `so3_isManifold`, `so3_lieGroup`, `so3_contMDiff_val`, `so3_isImmersion_val`,
  `so3_isEmbeddedLieSubgroup_in_unitary`, `finrank_so3Model`, `finrank_tangentSpace_so3`:
  topology, embedded $3$-dimensional smooth Lie group structure, and ambient immersion of
  $\mathrm{SO}(3)$.
* `so3LinearIsometryEquiv`, `so3MulAutHom`, `SE3Group`, `SE3Group.toProd`, `se3_mul_eq`,
  `finrank_tangentSpace_se3`, `se3Action`, `se3_configSpace_topology`, `se3ToIsom`,
  `se3GroupAction_isometry`, `contMDiff_se3GroupAction`: semidirect-product Lie group
  $\mathrm{SE}(3) = \mathbb{R}^3 \rtimes \mathrm{SO}(3)$ of dimension $6$ and its smooth
  isometric rigid-body action on $\mathbb{R}^3$.

## Source correspondence

* `Project/Sections/background.tex:8--9` and `mathematical_formalism.tex:54` (Example A.6):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15678

open Module Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator

/-! ### 1. Topological Properties of SO(3) and SE(3) Action -/

section TopologyAndAction

/-- The special orthogonal group $\mathrm{SO}(3)$ is a closed, compact, Hausdorff,
second-countable, path-connected topological group in $\mathbb{R}^{3 \times 3}$. -/
theorem so3_topology_facts :
    IsClosed (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      IsCompact (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      CompactSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      T2Space (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      IsTopologicalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  have hsc : SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
    have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
      (inferInstance : SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact ⟨TauCeti.Matrix.isClosed_specialOrthogonalGroup,
    TauCeti.Matrix.isCompact_specialUnitaryGroup, inferInstance, inferInstance, hsc,
    inferInstance, inferInstance⟩

/-- Canonical rigid-body action of `SE(3) ≃ ℝ^3 × SO(3)` on `ℝ^3`, given by
`((t, R), x) ↦ R x + t`. -/
noncomputable def se3Action
    (g : EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (g.2 : Matrix (Fin 3) (Fin 3) ℝ) x + g.1

theorem se3Action_def
    (g : EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    se3Action g = fun x ↦ Matrix.toEuclideanLin (g.2 : Matrix (Fin 3) (Fin 3) ℝ) x + g.1 := by
  rfl

@[simp] theorem se3Action_apply
    (g : EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    se3Action g x = Matrix.toEuclideanLin (g.2 : Matrix (Fin 3) (Fin 3) ℝ) x + g.1 := by rfl

/-- The rigid-body configuration space $\mathrm{SE}(3) \simeq \mathbb{R}^3 \times \mathrm{SO}(3)$
is Hausdorff, second-countable, locally compact, $\sigma$-compact, and path-connected, and its
canonical action on $\mathbb{R}^3$ preserves distances and obeys the semidirect group laws. -/
theorem se3_configSpace_topology :
    T2Space (EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      SecondCountableTopology
        (EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      LocallyCompactSpace
        (EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      SigmaCompactSpace
        (EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      PathConnectedSpace
        (EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ g x y, dist (se3Action g x) (se3Action g y) = dist x y) ∧
      (∀ (t₁ t₂ : EuclideanSpace ℝ (Fin 3))
        (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        se3Action (t₁, R₁) (se3Action (t₂, R₂) x) =
          se3Action
            (t₁ + Matrix.toEuclideanLin (R₁ : Matrix (Fin 3) (Fin 3) ℝ) t₂, R₁ * R₂) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), se3Action (0, 1) x = x) := by
  have hsc : SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    so3_topology_facts.2.2.2.2.1
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro ⟨t, R⟩ x y
    let L := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩
    have hL : ∀ u, se3Action (t, R) u = L u + t := fun u ↦ by
      rw [se3Action_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
    rw [hL x, hL y, dist_add_right, L.isometry.dist_eq]
  · intro t₁ t₂ R₁ R₂ x
    simp only [se3Action_apply, map_add, Submonoid.coe_mul]
    change (Matrix.toLpLin 2 2 (R₁ : Matrix (Fin 3) (Fin 3) ℝ))
        ((Matrix.toLpLin 2 2 (R₂ : Matrix (Fin 3) (Fin 3) ℝ)) x) +
        Matrix.toEuclideanLin (R₁ : Matrix (Fin 3) (Fin 3) ℝ) t₂ + t₁ =
      (Matrix.toLpLin 2 2
        ((R₁ : Matrix (Fin 3) (Fin 3) ℝ) * (R₂ : Matrix (Fin 3) (Fin 3) ℝ))) x +
        (t₁ + Matrix.toEuclideanLin (R₁ : Matrix (Fin 3) (Fin 3) ℝ) t₂)
    rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, add_comm t₁ _, add_assoc]
  · intro x
    simp only [se3Action_apply, OneMemClass.coe_one, add_zero]
    change (Matrix.toLpLin 2 2 (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = x
    rw [Matrix.toLpLin_one, LinearMap.id_apply]

end TopologyAndAction

/-! ### 2. Smooth 3-Dimensional Lie Group Structure on SO(3) -/

section SO3Smooth

/-- Underlying Lie-algebra model vector space of the unitary/orthogonal group in
$\mathbb{R}^{3\times 3}$. -/
abbrev so3ModelSpace : Type :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ))
    (unitarySubgroup (Matrix (Fin 3) (Fin 3) ℝ)ˣ)).toSubmodule

/-- Inclusion of $\mathrm{SO}(3)$ into the unitary group $\mathrm{O}(3) = U(3, \mathbb{R})$ as
a group homomorphism. -/
def so3ToUnitaryHom :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* unitary (Matrix (Fin 3) (Fin 3) ℝ) where
  toFun R := ⟨R.1, R.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem so3ToUnitaryHom_def :
    so3ToUnitaryHom =
      ({ toFun := fun R ↦ ⟨R.1, R.2.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ →* unitary (Matrix (Fin 3) (Fin 3) ℝ)) := by
  rfl

@[simp] theorem coe_so3ToUnitaryHom (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((so3ToUnitaryHom R : unitary (Matrix (Fin 3) (Fin 3) ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

private lemma range_so3ToUnitaryHom :
    Set.range so3ToUnitaryHom =
      {U : unitary (Matrix (Fin 3) (Fin 3) ℝ) | 0 < (U : Matrix (Fin 3) (Fin 3) ℝ).det} := by
  ext U
  constructor
  · rintro ⟨R, rfl⟩
    rw [mem_ofPred_eq, coe_so3ToUnitaryHom]
    have hdet : (R : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := R.2.2
    linarith
  · intro hU
    have hmem : (U : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := U.2
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hmem with hdet | hdet
    · exact ⟨⟨U.1, U.2, hdet⟩, rfl⟩
    · exfalso
      rw [mem_ofPred_eq, hdet] at hU
      linarith

/-- The inclusion $\mathrm{SO}(3) \hookrightarrow \mathrm{O}(3)$ is a topological open embedding,
with image $\{U \in \mathrm{O}(3) \mid \det U > 0\}$. -/
theorem isOpenEmbedding_so3ToUnitary : Topology.IsOpenEmbedding so3ToUnitaryHom := by
  have hcont : Continuous so3ToUnitaryHom := continuous_induced_rng.2 continuous_subtype_val
  have hemb : Topology.IsEmbedding so3ToUnitaryHom :=
    Topology.IsEmbedding.of_comp hcont continuous_subtype_val Topology.IsEmbedding.subtypeVal
  have hopen : IsOpen (Set.range so3ToUnitaryHom) := by
    rw [range_so3ToUnitaryHom]
    exact isOpen_Ioi.preimage (Continuous.matrix_det continuous_subtype_val)
  exact ⟨hemb, hopen⟩

/-- Pulled-back charted-space atlas on $\mathrm{SO}(3)$ along the open embedding into
$\mathrm{O}(3)$ (explicit definition, not registered as a global instance on the Mathlib type). -/
@[instance_reducible]
noncomputable def so3ChartedSpace :
    ChartedSpace so3ModelSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  isOpenEmbedding_so3ToUnitary.isLocalHomeomorph.chartedSpaceComap

/-- With `so3ChartedSpace`, $\mathrm{SO}(3)$ is a $C^\infty$ smooth manifold modeled on
`Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem so3_isManifold :
    let _ := so3ChartedSpace
    IsManifold (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  let _ := so3ChartedSpace
  isOpenEmbedding_so3ToUnitary.isLocalHomeomorph.isManifold_chartedSpaceComap

/-- With `so3ChartedSpace`, $\mathrm{SO}(3)$ is a $C^\infty$ real Lie group. -/
theorem so3_lieGroup :
    let _ := so3ChartedSpace
    LieGroup (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  let _ := so3ChartedSpace
  isOpenEmbedding_so3ToUnitary.isLocalHomeomorph.lieGroup_chartedSpaceComap fun _ _ ↦ rfl

/-- The matrix entrywise inclusion $\mathrm{SO}(3) \hookrightarrow \mathbb{R}^{3\times 3}$ is
$C^\infty$-smooth. -/
theorem so3_contMDiff_val :
    let _ := so3ChartedSpace
    ContMDiff (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (R : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let _ := so3ChartedSpace
  have h1 : ContMDiff (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞ so3ToUnitaryHom :=
    isOpenEmbedding_so3ToUnitary.isLocalHomeomorph.contMDiff_chartedSpaceComap
  have h2 : ContMDiff (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (Units.val ∘ (Unitary.toUnits :
        unitary (Matrix (Fin 3) (Fin 3) ℝ) → (Matrix (Fin 3) (Fin 3) ℝ)ˣ)) :=
    Units.contMDiff_val.comp Unitary.contMDiff_toUnits
  exact (h2.comp h1).congr fun _ ↦ rfl

/-- The matrix inclusion $\mathrm{SO}(3) \hookrightarrow \mathbb{R}^{3\times 3}$ is a $C^\infty$
immersion. -/
theorem so3_isImmersion_val :
    let _ := so3ChartedSpace
    Manifold.IsImmersion (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (R : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let _ := so3ChartedSpace
  let _ := so3_isManifold
  have hloc : IsLocalDiffeomorph (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞ so3ToUnitaryHom :=
    isOpenEmbedding_so3ToUnitary.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap
  have himm1 : Manifold.IsImmersion (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ (Unitary.toUnits ∘ so3ToUnitaryHom) :=
    TauCeti.isImmersion_comp_isLocalDiffeomorph hloc Unitary.isImmersion_toUnits
  have hval : ContMDiff (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (R : Matrix (Fin 3) (Fin 3) ℝ)) :=
    so3_contMDiff_val
  refine hval.isImmersion_of_injective_mfderiv (by simp) fun R ↦ ?_
  have hdiff1 : MDifferentiableAt (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Unitary.toUnits ∘ so3ToUnitaryHom) R := by
    have h1 := isOpenEmbedding_so3ToUnitary.isLocalHomeomorph.contMDiff_chartedSpaceComap
      (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) (n := ∞)
    exact (Unitary.contMDiff_toUnits.comp h1).contMDiffAt.mdifferentiableAt (by simp)
  have hdiff2 : MDifferentiableAt 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Units.val : (Matrix (Fin 3) (Fin 3) ℝ)ˣ → _)
      (Unitary.toUnits (so3ToUnitaryHom R)) :=
    (Units.contMDiff_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (R : Matrix (Fin 3) (Fin 3) ℝ)) =
      Units.val ∘ (Unitary.toUnits ∘ so3ToUnitaryHom) :=
    funext fun _ ↦ rfl
  rw [hfun, mfderiv_comp R hdiff2 hdiff1]
  have hinj_units : Function.Injective
      (mfderiv 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        (Units.val : (Matrix (Fin 3) (Fin 3) ℝ)ˣ → _)
        (Unitary.toUnits (so3ToUnitaryHom R))) := by
    rw [← TauCeti.injective_mvfderiv_iff, Units.mvfderiv_val]
    exact Function.injective_id
  exact hinj_units.comp (himm1.mfderiv_injective (by simp) R)

/-- As the identity component `{U ∈ O(3) | det U = 1}`, $\mathrm{SO}(3)$ is an embedded Lie
subgroup of $\mathrm{O}(3)$. -/
theorem so3_isEmbeddedLieSubgroup_in_unitary :
    TauCeti.Lie.IsEmbeddedLieSubgroup
      (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) so3ToUnitaryHom.range := by
  have hclosed : IsClosed (so3ToUnitaryHom.range : Set (unitary (Matrix (Fin 3) (Fin 3) ℝ))) := by
    have hEq : (so3ToUnitaryHom.range : Set (unitary (Matrix (Fin 3) (Fin 3) ℝ))) =
        {U : unitary (Matrix (Fin 3) (Fin 3) ℝ) | (U : Matrix (Fin 3) (Fin 3) ℝ).det = 1} := by
      ext U
      simp only [SetLike.mem_coe, MonoidHom.mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨R, rfl⟩; exact R.2.2
      · intro hdet; exact ⟨⟨U.1, U.2, hdet⟩, rfl⟩
    rw [hEq]
    exact isClosed_singleton.preimage (Continuous.matrix_det continuous_subtype_val)
  exact TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed hclosed

/-- The Lie-algebra model vector space of $\mathrm{SO}(3)$ has real dimension $3$, proved via
the Stiefel homeomorphism $V_2(\mathbb{R}^3) \simeq_t \mathrm{SO}(3)$ and invariance of domain. -/
theorem finrank_so3Model : Module.finrank ℝ so3ModelSpace = 3 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 1 + 1 + 1) :=
    ⟨by simp⟩
  let S := TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2
  let M_st := Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ
  let h : S → unitary (Matrix (Fin 3) (Fin 3) ℝ) :=
    so3ToUnitaryHom ∘ TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup
  have hh : Topology.IsOpenEmbedding h :=
    isOpenEmbedding_so3ToUnitary.comp
      TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.isOpenEmbedding
  let p₁ : S := TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.symm 1
  let e₁ := chartAt M_st p₁
  let e₂ := chartAt so3ModelSpace (h p₁)
  let V : Set S := e₁.source ∩ h ⁻¹' e₂.source
  have hV_open : IsOpen V := e₁.open_source.inter (e₂.open_source.preimage hh.continuous)
  have hp₁V : p₁ ∈ V := ⟨mem_chart_source _ p₁, mem_chart_source _ (h p₁)⟩
  have : Nonempty V := ⟨⟨p₁, hp₁V⟩⟩
  have he₁_emb : Topology.IsOpenEmbedding (fun x : V ↦ e₁ x.1) := by
    have hemb1 : Topology.IsEmbedding (fun x : V ↦ (⟨x.1, x.2.1⟩ : e₁.source)) :=
      Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
        continuous_subtype_val hV_open.isOpenEmbedding_subtypeVal.isEmbedding
    have hopen1 : IsOpen (Set.range (fun x : V ↦ (⟨x.1, x.2.1⟩ : e₁.source))) := by
      have hr : Set.range (fun x : V ↦ (⟨x.1, x.2.1⟩ : e₁.source)) = Subtype.val ⁻¹' V := by
        ext ⟨y, hy⟩
        exact ⟨by rintro ⟨⟨x, hx⟩, hxy⟩; cases hxy; exact hx, fun hyV ↦ ⟨⟨y, hyV⟩, rfl⟩⟩
      rw [hr]
      exact hV_open.preimage continuous_subtype_val
    have hV1 : Topology.IsOpenEmbedding (fun x : V ↦ (⟨x.1, x.2.1⟩ : e₁.source)) :=
      ⟨hemb1, hopen1⟩
    have hsrc : Topology.IsOpenEmbedding (fun x : e₁.source ↦ e₁ x.1) :=
      e₁.open_target.isOpenEmbedding_subtypeVal.comp e₁.toHomeomorphSourceTarget.isOpenEmbedding
    exact hsrc.comp hV1
  have he₂_emb : Topology.IsOpenEmbedding (fun x : V ↦ e₂ (h x.1)) := by
    have hemb2 : Topology.IsEmbedding (fun x : V ↦ (⟨h x.1, x.2.2⟩ : e₂.source)) :=
      Topology.IsEmbedding.of_comp ((hh.continuous.comp continuous_subtype_val).subtype_mk _)
        continuous_subtype_val (hh.comp hV_open.isOpenEmbedding_subtypeVal).isEmbedding
    have hopen2 : IsOpen (Set.range (fun x : V ↦ (⟨h x.1, x.2.2⟩ : e₂.source))) := by
      have hr : Set.range (fun x : V ↦ (⟨h x.1, x.2.2⟩ : e₂.source)) =
          Subtype.val ⁻¹' (h '' V) := by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨⟨x, hx⟩, hxy⟩; refine ⟨x, hx, congrArg Subtype.val hxy⟩
        · rintro ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      rw [hr]
      exact (hh.isOpenMap V hV_open).preimage continuous_subtype_val
    have hV2 : Topology.IsOpenEmbedding (fun x : V ↦ (⟨h x.1, x.2.2⟩ : e₂.source)) :=
      ⟨hemb2, hopen2⟩
    have hsrc : Topology.IsOpenEmbedding (fun y : e₂.source ↦ e₂ y.1) :=
      e₂.open_target.isOpenEmbedding_subtypeVal.comp e₂.toHomeomorphSourceTarget.isOpenEmbedding
    exact hsrc.comp hV2
  have hdim : Module.finrank ℝ M_st = Module.finrank ℝ so3ModelSpace :=
    he₁_emb.finrank_eq he₂_emb
  rw [← hdim]
  exact TauCeti.finrank_stiefelTwoModel (E := EuclideanSpace ℝ (Fin 3)) (n := 1)

/-- Every tangent space $T_R \mathrm{SO}(3)$ has real dimension $3$. -/
theorem finrank_tangentSpace_so3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let _ := so3ChartedSpace
    Module.finrank ℝ (TangentSpace (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) R) = 3 :=
  finrank_so3Model

end SO3Smooth

/-! ### 3. Semidirect-Product Lie Group Structure on SE(3) -/

section SE3Group

/-- Linear isometry group homomorphism from $\mathrm{SO}(3)$ into linear isometries of
$\mathbb{R}^3$. -/
noncomputable def so3LinearIsometryEquivHom :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun R := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩
  map_one' := by
    ext x
    simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  map_mul' R₁ R₂ := by
    ext x
    simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]

/-- Linear isometry of $\mathbb{R}^3$ corresponding to $R \in \mathrm{SO}(3)$. -/
noncomputable def so3LinearIsometryEquiv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  so3LinearIsometryEquivHom R

@[simp] theorem so3LinearIsometryEquiv_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    so3LinearIsometryEquiv R x = Matrix.toEuclideanLin (R : Matrix (Fin 3) (Fin 3) ℝ) x := by
  simp only [so3LinearIsometryEquiv, so3LinearIsometryEquivHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

@[simp] theorem so3LinearIsometryEquiv_one :
    so3LinearIsometryEquiv 1 = LinearIsometryEquiv.refl ℝ _ :=
  so3LinearIsometryEquivHom.map_one

@[simp] theorem so3LinearIsometryEquiv_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3LinearIsometryEquiv (R₁ * R₂) =
      (so3LinearIsometryEquiv R₂).trans (so3LinearIsometryEquiv R₁) :=
  so3LinearIsometryEquivHom.map_mul R₁ R₂

@[simp] theorem so3LinearIsometryEquiv_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3LinearIsometryEquiv R⁻¹ = (so3LinearIsometryEquiv R).symm :=
  so3LinearIsometryEquivHom.map_inv R

/-- Group homomorphism $\mathrm{SO}(3) \to \mathrm{Aut}(\mathbb{R}^3, +)$ written
multiplicatively for the semidirect product $\mathbb{R}^3 \rtimes \mathrm{SO}(3)$. -/
noncomputable def so3MulAutHom :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      MulAut (Multiplicative (EuclideanSpace ℝ (Fin 3))) :=
  LinearIsometryEquiv.multiplicativeAutHom.comp so3LinearIsometryEquivHom

@[simp] theorem so3MulAutHom_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    so3MulAutHom R t = Multiplicative.ofAdd (so3LinearIsometryEquiv R t.toAdd) := by
  simp [so3MulAutHom, so3LinearIsometryEquiv]

/-- The special Euclidean group $\mathrm{SE}(3) = \mathbb{R}^3 \rtimes \mathrm{SO}(3)$ of rigid
motions in 3D space. -/
@[ext] structure SE3Group where
  /-- Underlying semidirect product element in `Multiplicative (ℝ^3) ⋊ SO(3)`. -/
  toSemidirect :
    Multiplicative (EuclideanSpace ℝ (Fin 3)) ⋊[so3MulAutHom]
      Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace SE3Group

/-- Construct an element of $\mathrm{SE}(3)$ from translation $t \in \mathbb{R}^3$ and rotation
$R \in \mathrm{SO}(3)$. -/
def mk' (t : EuclideanSpace ℝ (Fin 3)) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SE3Group :=
  ⟨⟨Multiplicative.ofAdd t, R⟩⟩

/-- Translation component $t \in \mathbb{R}^3$ of $g \in \mathrm{SE}(3)$. -/
def trans (g : SE3Group) : EuclideanSpace ℝ (Fin 3) := g.toSemidirect.left.toAdd

/-- Rotation component $R \in \mathrm{SO}(3)$ of $g \in \mathrm{SE}(3)$. -/
def rot (g : SE3Group) : Matrix.specialOrthogonalGroup (Fin 3) ℝ := g.toSemidirect.right

@[simp] theorem mk'_trans (t : EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : (mk' t R).trans = t := by rfl

@[simp] theorem mk'_rot (t : EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : (mk' t R).rot = R := by rfl

@[simp] theorem mk'_trans_rot (g : SE3Group) : mk' g.trans g.rot = g := by rfl

theorem ext_iff_trans_rot {g₁ g₂ : SE3Group} :
    g₁ = g₂ ↔ g₁.trans = g₂.trans ∧ g₁.rot = g₂.rot := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨ht, hr⟩
    exact SE3Group.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective ht) hr)

noncomputable instance instGroup : Group SE3Group where
  mul g₁ g₂ := ⟨g₁.toSemidirect * g₂.toSemidirect⟩
  one := ⟨1⟩
  inv g := ⟨g.toSemidirect⁻¹⟩
  mul_assoc a b c := by ext1; exact mul_assoc _ _ _
  one_mul a := by ext1; exact one_mul _
  mul_one a := by ext1; exact mul_one _
  inv_mul_cancel a := by ext1; exact inv_mul_cancel _

@[simp] theorem toSemidirect_one : (1 : SE3Group).toSemidirect = 1 := by rfl
@[simp] theorem toSemidirect_mul (g₁ g₂ : SE3Group) :
    (g₁ * g₂).toSemidirect = g₁.toSemidirect * g₂.toSemidirect := by rfl
@[simp] theorem toSemidirect_inv (g : SE3Group) :
    g⁻¹.toSemidirect = g.toSemidirect⁻¹ := by rfl

@[simp] theorem trans_one : (1 : SE3Group).trans = 0 := by rfl
@[simp] theorem rot_one : (1 : SE3Group).rot = 1 := by rfl

@[simp] theorem trans_mul (g₁ g₂ : SE3Group) :
    (g₁ * g₂).trans = g₁.trans + so3LinearIsometryEquiv g₁.rot g₂.trans := by
  simp [trans, rot]

@[simp] theorem rot_mul (g₁ g₂ : SE3Group) : (g₁ * g₂).rot = g₁.rot * g₂.rot := by rfl

@[simp] theorem trans_inv (g : SE3Group) :
    g⁻¹.trans = -(so3LinearIsometryEquiv g.rot⁻¹ g.trans) := by
  rw [trans, toSemidirect_inv, SemidirectProduct.inv_left, rot, so3MulAutHom_apply, toAdd_ofAdd,
    toAdd_inv, map_neg]
  rfl

@[simp] theorem rot_inv (g : SE3Group) : g⁻¹.rot = g.rot⁻¹ := by rfl

instance instTopologicalSpace : TopologicalSpace SE3Group :=
  TopologicalSpace.induced (fun g : SE3Group ↦ (g.trans, g.rot)) inferInstance

/-- Canonical homeomorphism $\mathrm{SE}(3) \simeq_t \mathbb{R}^3 \times \mathrm{SO}(3)$. -/
def toProd : SE3Group ≃ₜ EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun g := (g.trans, g.rot)
  invFun p := mk' p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp] theorem toProd_apply (g : SE3Group) : toProd g = (g.trans, g.rot) := by rfl
@[simp] theorem toProd_symm_apply
    (p : EuclideanSpace ℝ (Fin 3) × Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    toProd.symm p = mk' p.1 p.2 := by rfl

instance instT2Space : T2Space SE3Group := toProd.symm.t2Space

instance instSecondCountableTopology : SecondCountableTopology SE3Group :=
  have : SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    so3_topology_facts.2.2.2.2.1
  toProd.secondCountableTopology

instance instLocallyCompactSpace : LocallyCompactSpace SE3Group :=
  toProd.isClosedEmbedding.locallyCompactSpace

instance instSigmaCompactSpace : SigmaCompactSpace SE3Group :=
  toProd.isClosedEmbedding.sigmaCompactSpace

instance instPathConnectedSpace : PathConnectedSpace SE3Group :=
  toProd.symm.pathConnectedSpace

private lemma continuous_so3_action_pair :
    Continuous (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
      so3LinearIsometryEquiv p.1 p.2) := by
  have hmat : Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)) :=
    Matrix.continuous_toEuclideanCLM.comp continuous_subtype_val
  have hev : Continuous (fun q : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦ q.1 q.2) :=
    isBoundedBilinearMap_apply.continuous
  convert hev.comp ((hmat.comp continuous_fst).prodMk continuous_snd) using 1
  ext ⟨R, x⟩ i
  simp [Matrix.toEuclideanCLM_apply]

instance instIsTopologicalGroup : IsTopologicalGroup SE3Group where
  continuous_mul := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ ?_
    · have h1 : Continuous (fun p : SE3Group × SE3Group ↦ p.1.trans) :=
        continuous_fst.comp (toProd.continuous.comp continuous_fst)
      have h2 : Continuous (fun p : SE3Group × SE3Group ↦
          so3LinearIsometryEquiv p.1.rot p.2.trans) :=
        continuous_so3_action_pair.comp
          ((continuous_snd.comp (toProd.continuous.comp continuous_fst)).prodMk
            (continuous_fst.comp (toProd.continuous.comp continuous_snd)))
      exact (h1.add h2).congr fun p ↦ (trans_mul p.1 p.2).symm
    · exact (continuous_snd.comp (toProd.continuous.comp continuous_fst)).mul
        (continuous_snd.comp (toProd.continuous.comp continuous_snd))
  continuous_inv := by
    change Continuous (fun g : SE3Group ↦ g⁻¹)
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ ?_
    · have hrot : Continuous (fun g : SE3Group ↦ g.rot⁻¹) :=
        (continuous_snd.comp toProd.continuous).inv
      have hact : Continuous (fun g : SE3Group ↦
          so3LinearIsometryEquiv g.rot⁻¹ g.trans) :=
        continuous_so3_action_pair.comp (hrot.prodMk (continuous_fst.comp toProd.continuous))
      exact hact.neg.congr fun g ↦ (trans_inv g).symm
    · exact (continuous_snd.comp toProd.continuous).inv

noncomputable instance instChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) so3ModelSpace) SE3Group :=
  let _ := so3ChartedSpace
  toProd.pullbackChartedSpace

instance instIsManifold :
    IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)))
      ∞ SE3Group :=
  let _ := so3ChartedSpace
  let _ := so3_isManifold
  toProd.pullback_isManifold
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))) ∞

private lemma contMDiff_so3_action_pair :
    let _ := so3ChartedSpace
    ContMDiff ((Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        so3LinearIsometryEquiv p.1 p.2) := by
  let _ := so3ChartedSpace
  have hclm : ContMDiff (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)) := by
    let hlin : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      { toLinearMap :=
          { toFun := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
            map_add' := fun A B ↦ by ext x; simp [Matrix.toEuclideanCLM_apply]
            map_smul' := fun c A ↦ by ext x; simp [Matrix.toEuclideanCLM_apply] }
        cont := Matrix.continuous_toEuclideanCLM }
    exact (hlin.contDiff.contMDiff.comp so3_contMDiff_val).congr fun R ↦ by
      dsimp only [hlin, Function.comp_apply]; rfl
  have hcomp := (hclm.comp contMDiff_fst).clm_apply contMDiff_snd
  refine hcomp.congr fun ⟨R, x⟩ ↦ ?_
  simp [Matrix.toEuclideanCLM_apply]

instance instLieGroup :
    LieGroup (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)))
      ∞ SE3Group where
  contMDiff_mul := by
    let _ := so3ChartedSpace
    let _ := so3_isManifold
    let _ := so3_lieGroup
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
    let φ := toProd.pullbackDiffeomorph I ∞
    have hφ : ∀ g : SE3Group, φ g = (g.trans, g.rot) := fun g ↦ by
      rw [Homeomorph.coe_pullbackDiffeomorph]; rfl
    have hφs : ∀ p, φ.symm p = mk' p.1 p.2 := fun p ↦ by
      rw [Homeomorph.coe_pullbackDiffeomorph_symm]; rfl
    have htrans_self : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun g : SE3Group ↦ g.trans) :=
      (contMDiff_fst.comp φ.contMDiff).congr fun g ↦ by rw [Function.comp_apply, hφ g]
    have hrot_self : ContMDiff I (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
        (fun g : SE3Group ↦ g.rot) :=
      (contMDiff_snd.comp φ.contMDiff).congr fun g ↦ by rw [Function.comp_apply, hφ g]
    have hfst : ContMDiff (I.prod I) I ∞ (Prod.fst : SE3Group × SE3Group → SE3Group) :=
      contMDiff_fst
    have hsnd : ContMDiff (I.prod I) I ∞ (Prod.snd : SE3Group × SE3Group → SE3Group) :=
      contMDiff_snd
    have htrans : ContMDiff (I.prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun p : SE3Group × SE3Group ↦ (p.1 * p.2).trans) := by
      have h1 := htrans_self.comp hfst
      have h2 := contMDiff_so3_action_pair.comp
        ((hrot_self.comp hfst).prodMk (htrans_self.comp hsnd))
      exact (h1.add h2).congr fun p ↦ by simp [trans_mul]
    have hrot : ContMDiff (I.prod I) (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
        (fun p : SE3Group × SE3Group ↦ (p.1 * p.2).rot) :=
      ((hrot_self.comp hfst).mul (hrot_self.comp hsnd)).congr fun _ ↦ rfl
    exact (φ.symm.contMDiff.comp (htrans.prodMk hrot)).congr fun p ↦ by
      rw [Function.comp_apply, hφs]; rfl
  contMDiff_inv := by
    let _ := so3ChartedSpace
    let _ := so3_isManifold
    let _ := so3_lieGroup
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
    let φ := toProd.pullbackDiffeomorph I ∞
    have hφ : ∀ g : SE3Group, φ g = (g.trans, g.rot) := fun g ↦ by
      rw [Homeomorph.coe_pullbackDiffeomorph]; rfl
    have hφs : ∀ p, φ.symm p = mk' p.1 p.2 := fun p ↦ by
      rw [Homeomorph.coe_pullbackDiffeomorph_symm]; rfl
    have htrans_self : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun g : SE3Group ↦ g.trans) :=
      (contMDiff_fst.comp φ.contMDiff).congr fun g ↦ by rw [Function.comp_apply, hφ g]
    have hrot_self : ContMDiff I (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
        (fun g : SE3Group ↦ g.rot) :=
      (contMDiff_snd.comp φ.contMDiff).congr fun g ↦ by rw [Function.comp_apply, hφ g]
    have hrot : ContMDiff I (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
        (fun g : SE3Group ↦ g⁻¹.rot) := hrot_self.inv
    have htrans : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun g : SE3Group ↦ g⁻¹.trans) :=
      (contMDiff_so3_action_pair.comp (hrot.prodMk htrans_self)).neg.congr fun g ↦ by
        dsimp only [Function.comp_apply]; rw [trans_inv]; rfl
    exact (φ.symm.contMDiff.comp (htrans.prodMk hrot)).congr fun g ↦ by
      rw [Function.comp_apply, hφs]; rfl

end SE3Group

/-- Explicit semidirect-product multiplication law in $\mathrm{SE}(3)$:
`(t₁, R₁) * (t₂, R₂) = (t₁ + R₁ t₂, R₁ * R₂)`. -/
theorem se3_mul_eq (t₁ t₂ : EuclideanSpace ℝ (Fin 3))
    (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SE3Group.mk' t₁ R₁ * SE3Group.mk' t₂ R₂ =
      SE3Group.mk' (t₁ + so3LinearIsometryEquiv R₁ t₂) (R₁ * R₂) := by
  rw [SE3Group.ext_iff_trans_rot]
  simp

/-- Every tangent space $T_g \mathrm{SE}(3)$ has real dimension $6$. -/
theorem finrank_tangentSpace_se3 (g : SE3Group) :
    Module.finrank ℝ (TangentSpace
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))) g) = 6 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × so3ModelSpace) = 6
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_so3Model]

private noncomputable def se3ToSemidirectIsom :
    SE3Group →*
      Multiplicative (EuclideanSpace ℝ (Fin 3)) ⋊[LinearIsometryEquiv.multiplicativeAutHom]
        (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun g := ⟨Multiplicative.ofAdd g.trans, so3LinearIsometryEquiv g.rot⟩
  map_one' := by ext <;> simp
  map_mul' g₁ g₂ := by ext <;> simp

/-- Canonical group homomorphism $\mathrm{SE}(3) \to \mathrm{Isom}(\mathbb{R}^3)$ factoring
through `TauCeti.RiemannianIsometry.semidirectProductMulEquiv`. -/
noncomputable def se3ToIsom :
    SE3Group →* TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.RiemannianIsometry.semidirectProductMulEquiv.symm.toMonoidHom.comp se3ToSemidirectIsom

@[simp] theorem se3ToIsom_apply (g : SE3Group) (x : EuclideanSpace ℝ (Fin 3)) :
    se3ToIsom g x = se3Action (g.trans, g.rot) x := by
  simp only [se3ToIsom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, TauCeti.RiemannianIsometry.semidirectProductMulEquiv_symm_apply,
    se3ToSemidirectIsom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    so3LinearIsometryEquiv_apply, se3Action_apply]
  exact add_comm _ _

/-- Every $g \in \mathrm{SE}(3)$ acts on $\mathbb{R}^3$ by a distance-preserving isometry. -/
theorem se3GroupAction_isometry (g : SE3Group) :
    Isometry (fun x : EuclideanSpace ℝ (Fin 3) ↦ se3Action (g.trans, g.rot) x) := by
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ se3Action (g.trans, g.rot) x) = ⇑(se3ToIsom g) :=
    funext fun x ↦ (se3ToIsom_apply g x).symm
  rw [hfun]
  exact IsometryClass.isometry (se3ToIsom g)

/-- The rigid-body action $\mathrm{SE}(3) \times \mathbb{R}^3 \to \mathbb{R}^3$ is $C^\infty$-smooth
for the Lie-group manifold structure on $\mathrm{SE}(3)$. -/
theorem contMDiff_se3GroupAction :
    ContMDiff
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))).prod
        (𝓡 3))
      (𝓡 3) ∞
      (fun p : SE3Group × EuclideanSpace ℝ (Fin 3) ↦ se3Action (p.1.trans, p.1.rot) p.2) := by
  let _ := so3ChartedSpace
  let _ := so3_isManifold
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ))
  let φ := SE3Group.toProd.pullbackDiffeomorph I ∞
  have hφ : ∀ g : SE3Group, φ g = (g.trans, g.rot) := fun g ↦ by
    rw [Homeomorph.coe_pullbackDiffeomorph]; rfl
  have hrot_self : ContMDiff I (Unitary.model (Matrix (Fin 3) (Fin 3) ℝ)) ∞
      (fun g : SE3Group ↦ g.rot) :=
    (contMDiff_snd.comp φ.contMDiff).congr fun g ↦ by rw [Function.comp_apply, hφ g]
  have htrans_self : ContMDiff I (𝓡 3) ∞ (fun g : SE3Group ↦ g.trans) :=
    (contMDiff_fst.comp φ.contMDiff).congr fun g ↦ by rw [Function.comp_apply, hφ g]
  have hact : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞
      (fun p : SE3Group × EuclideanSpace ℝ (Fin 3) ↦ so3LinearIsometryEquiv p.1.rot p.2) :=
    SE3Group.contMDiff_so3_action_pair.comp ((hrot_self.comp contMDiff_fst).prodMk contMDiff_snd)
  have htr : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞
      (fun p : SE3Group × EuclideanSpace ℝ (Fin 3) ↦ p.1.trans) :=
    htrans_self.comp contMDiff_fst
  refine (hact.add htr).congr fun ⟨g, x⟩ ↦ ?_
  simp [se3Action_apply]

end SE3Group

end Papers.arxiv_2507_15678
