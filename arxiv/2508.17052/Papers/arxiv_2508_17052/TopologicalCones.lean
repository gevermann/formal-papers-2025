module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Order.Module
public import Papers.arxiv_2508_17052.LinearCones

/-!
# Topologies on Linear Cones and Their Span

This module formalizes topological linear cones over totally ordered fields and the universal and
quotient topologies on their Grothendieck spanned vector spaces from Ethan Kharitonov and Argam
Ohanyan, *Topological cones and positively polarizable hyperbolic norms* (`arXiv:2508.17052v2`,
Section 2.2, `Hypnorm.tex:401-559`).

Over a totally ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`) endowed with
its order topology (`[TopologicalSpace K] [OrderTopology K]`), `K` is a topological field
(`IsTopologicalRing K`, `ContinuousInv₀ K` from `Mathlib.Topology.Algebra.Order.Field`) and every
topological vector space `W` over `K` automatically carries continuous `Nonneg K`-scalar
multiplication (`ContinuousSMul (Nonneg K) W` from `Mathlib.Topology.Algebra.Order.Module`).
Furthermore, every `Nonneg K`-linear map between `K`-vector spaces is automatically `K`-linear, so
topological vector spaces over `K` form a full subcategory of topological linear cones over `K`.

For an arbitrary topological `Nonneg K`-cone `F`, we construct a small-indexed solution set of
topological quotient vector spaces of `Algebra.GrothendieckAddGroup F`, use it to define the
universal topology `LinearCone.univTopology K F` as the initial topology induced by the lifted
evaluation maps, and establish that `univTopology K F` is the unique compatible topological vector
space topology on `Algebra.GrothendieckAddGroup F` satisfying the reflective universal property
across all topological vector spaces over `K` (and is the finest compatible topological vector
space topology into which `toSpan K` maps continuously). We then prove that `univTopology K F`
coincides with any ambient topological vector space topology on `Algebra.GrothendieckAddGroup F` in
which `toSpan K` is a topological embedding with nonempty interior (verified positively on
finite-dimensional nonnegative orthants), exhibit the nonnegative cone in `ℓ¹(ℝ)`
(`lp (fun _ : ℕ ↦ ℝ) 1`) as a proper generating cone with empty norm interior, and compare
`univTopology K F` with the quotient topology `LinearCone.quotTopology K F` coinduced from
`F × F`.

## Main declarations

* Fullness of vector spaces inside `Nonneg K`-cones:
  `LinearCone.map_neg_of_nonnegLinear`, `LinearCone.map_smul_of_nonnegLinear`,
  `LinearCone.extendScalars`, `LinearCone.extendScalarsLinearEquiv`,
  `LinearCone.continuousExtendScalarsEquiv`.
* Small-indexed solution set for topological cones:
  `LinearCone.SolutionIndex`, `LinearCone.solutionSpace`, `LinearCone.solutionTopology`,
  `LinearCone.instAddCommGroupSolutionSpace`, `LinearCone.instModuleSolutionSpace`,
  `LinearCone.instTopologicalSpaceSolutionSpace`,
  `LinearCone.instIsTopologicalAddGroupSolutionSpace`,
  `LinearCone.instContinuousSMulSolutionSpace`, `LinearCone.solutionMap`,
  `LinearCone.continuous_solutionMap`, `LinearCone.exists_solution_factorization`.
* Universal topology, uniqueness, and reflective universal property:
  `LinearCone.univTopology`, `LinearCone.isTopologicalAddGroup_univTopology`,
  `LinearCone.continuousSMul_univTopology`, `LinearCone.continuous_toSpan_univTopology`,
  `LinearCone.continuous_spanLift_univTopology`,
  `LinearCone.existsUnique_continuous_linearMap_univTopology`,
  `LinearCone.univTopology_eq_of_isUniversal`, `LinearCone.univContinuousLinearEquiv`,
  `LinearCone.univMap`, `LinearCone.continuous_univMap`.
* Finest TVS topology, TVS neighborhood properties, and embedding characterization:
  `LinearCone.univTopology_le`, `LinearCone.isOpen_univTopology_of_isOpen`,
  `LinearCone.exists_pos_smul_mem_of_mem_nhds_zero`,
  `LinearCone.sub_self_mem_nhds_zero_of_nonempty_interior`,
  `LinearCone.exists_isOpen_zero_mem_sub_subset`,
  `LinearCone.nonempty_interior_image_toSpan`,
  `LinearCone.continuous_spanLift_of_isEmbedding`,
  `LinearCone.eq_univTopology_of_isEmbedding`,
  `LinearCone.nonempty_interior_positiveOrthant`,
  `LinearCone.univTopology_positiveOrthant_eq_induced`.
* Nonnegative cone in `ℓ¹(ℝ)` with empty norm interior:
  `LinearCone.l1NonnegCone`, `LinearCone.isZeroSumFree_l1NonnegCone`,
  `LinearCone.l1NonnegCone_sub_eq_univ`, `LinearCone.span_l1NonnegCone`,
  `LinearCone.l1NonnegConeSpanEquiv`, `LinearCone.interior_l1NonnegCone_eq_empty`.
* Quotient topology on `Algebra.GrothendieckAddGroup F`:
  `LinearCone.quotMap`, `LinearCone.quotTopology`, `LinearCone.surjective_quotMap`,
  `LinearCone.isQuotientMap_quotMap`, `LinearCone.continuous_toSpan_quotTopology`,
  `LinearCone.isOpen_quotTopology_iff`, `LinearCone.quotTopology_le_univTopology`,
  `LinearCone.isOpen_quotTopology_of_isOpen_univTopology`,
  `LinearCone.quotTopology_eq_univTopology_iff`.

## Source correspondence

* `Hypnorm.tex` (Section 2.2, lines 401-559, Topologies on linear
  cones and their span):
  * Remark 2.8 (`Hypnorm.tex:403-405`, order topology on totally ordered fields) and Definition 2.9
    (`Hypnorm.tex:407-409`, topological linear cones): provided directly by Mathlib's
    `IsTopologicalRing K` and `ContinuousInv₀ K` (`Mathlib.Topology.Algebra.Order.Field`),
    `ContinuousSMul (Nonneg K) W` (`Mathlib.Topology.Algebra.Order.Module`), and
    `[AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg K) F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul (Nonneg K) F]`.
  * Lemma 2.10 (`Hypnorm.tex:411-419`):
    `LinearCone.SolutionIndex`, `LinearCone.solutionSpace`, `LinearCone.solutionTopology`,
    `LinearCone.solutionMap`, `LinearCone.continuous_solutionMap`,
    `LinearCone.exists_solution_factorization`.
  * Theorem 2.11 (`Hypnorm.tex:433-440`):
    `LinearCone.univTopology`, `LinearCone.isTopologicalAddGroup_univTopology`,
    `LinearCone.continuousSMul_univTopology`, `LinearCone.continuous_toSpan_univTopology`,
    `LinearCone.continuous_spanLift_univTopology`,
    `LinearCone.existsUnique_continuous_linearMap_univTopology`.
  * Definition 2.12 (`Hypnorm.tex:476-478`, universal topology and its uniqueness):
    `LinearCone.univTopology`, `LinearCone.univTopology_eq_of_isUniversal`.
  * Remark 2.13 (`Hypnorm.tex:480-485`, reflective subcategory interpretation):
    `LinearCone.map_smul_of_nonnegLinear`, `LinearCone.extendScalarsLinearEquiv`,
    `LinearCone.continuousExtendScalarsEquiv`, `LinearCone.univContinuousLinearEquiv`,
    `LinearCone.univMap`, `LinearCone.continuous_univMap`.
  * Corollary 2.14 (`Hypnorm.tex:489-496`):
    `LinearCone.univTopology_le`, `LinearCone.isOpen_univTopology_of_isOpen`.
  * Remark 2.15 (`Hypnorm.tex:500-509`):
    `LinearCone.exists_pos_smul_mem_of_mem_nhds_zero`,
    `LinearCone.sub_self_mem_nhds_zero_of_nonempty_interior`,
    `LinearCone.exists_isOpen_zero_mem_sub_subset`.
  * Lemma 2.16 (`Hypnorm.tex:511-520`):
    `LinearCone.nonempty_interior_image_toSpan`.
  * Proposition 2.17 (`Hypnorm.tex:522-540`):
    `LinearCone.continuous_spanLift_of_isEmbedding`,
    `LinearCone.eq_univTopology_of_isEmbedding`,
    `LinearCone.nonempty_interior_positiveOrthant`,
    `LinearCone.univTopology_positiveOrthant_eq_induced`.
  * Example 2.18 (`Hypnorm.tex:544-546`, nonnegative cone in `ℓ¹(ℝ)`):
    `LinearCone.l1NonnegCone`, `LinearCone.isZeroSumFree_l1NonnegCone`,
    `LinearCone.l1NonnegCone_sub_eq_univ`, `LinearCone.span_l1NonnegCone`,
    `LinearCone.l1NonnegConeSpanEquiv`, `LinearCone.interior_l1NonnegCone_eq_empty`.
  * Proposition 2.19 (`Hypnorm.tex:550-557`):
    `LinearCone.quotMap`, `LinearCone.quotTopology`, `LinearCone.surjective_quotMap`,
    `LinearCone.isQuotientMap_quotMap`, `LinearCone.continuous_toSpan_quotTopology`,
    `LinearCone.isOpen_quotTopology_iff`, `LinearCone.quotTopology_le_univTopology`,
    `LinearCone.isOpen_quotTopology_of_isOpen_univTopology`,
    `LinearCone.quotTopology_eq_univTopology_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Topology

namespace Papers.arxiv_2508_17052

open scoped Papers.arxiv_2508_17052

namespace LinearCone

/-! ### Fullness of Vector Spaces Inside `Nonneg K`-Cones -/

section ExtendScalars

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Any `Nonneg K`-linear map between `K`-vector spaces preserves negation. -/
theorem map_neg_of_nonnegLinear (f : V →ₗ[Nonneg K] W) (v : V) :
    f (-v) = -f v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, neg_add_cancel, map_zero]

/-- Any `Nonneg K`-linear map between `K`-vector spaces commutes with full `K`-scalar
multiplication. -/
theorem map_smul_of_nonnegLinear (f : V →ₗ[Nonneg K] W) (r : K) (v : V) :
    f (r • v) = r • f v := by
  rcases le_or_gt 0 r with hr | hr
  · have hrv : r • v = (⟨r, hr⟩ : Nonneg K) • v := Nonneg.coe_smul ⟨r, hr⟩ v
    have hrfv : r • f v = (⟨r, hr⟩ : Nonneg K) • f v := Nonneg.coe_smul ⟨r, hr⟩ (f v)
    rw [hrv, hrfv, map_smul]
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have hEq : r • v = -((⟨-r, hnr⟩ : Nonneg K) • v) := by
      rw [← Nonneg.coe_smul, neg_smul, neg_neg]
    have hEqW : r • f v = -((⟨-r, hnr⟩ : Nonneg K) • f v) := by
      rw [← Nonneg.coe_smul, neg_smul, neg_neg]
    rw [hEq, hEqW, map_neg_of_nonnegLinear, map_smul]

/-- Upgrades a `Nonneg K`-linear map `V →ₗ[Nonneg K] W` between `K`-vector spaces to a `K`-linear
map `V →ₗ[K] W` with the same underlying function. -/
def extendScalars (f : V →ₗ[Nonneg K] W) : V →ₗ[K] W where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    simp only [RingHom.id_apply]
    exact map_smul_of_nonnegLinear f r v

theorem extendScalars_def (f : V →ₗ[Nonneg K] W) : (extendScalars f : V → W) = f := rfl

@[simp, grind =]
theorem extendScalars_apply (f : V →ₗ[Nonneg K] W) (v : V) : extendScalars f v = f v := rfl

@[simp]
theorem restrictScalars_extendScalars (f : V →ₗ[Nonneg K] W) :
    (extendScalars f).restrictScalars (Nonneg K) = f := by ext v; rfl

@[simp]
theorem extendScalars_restrictScalars (g : V →ₗ[K] W) :
    extendScalars (g.restrictScalars (Nonneg K)) = g := by ext v; rfl

/-- The `Nonneg K`-linear isomorphism identifying `Nonneg K`-linear maps and `K`-linear maps
between `K`-vector spaces. -/
def extendScalarsLinearEquiv : (V →ₗ[Nonneg K] W) ≃ₗ[Nonneg K] (V →ₗ[K] W) where
  toFun := extendScalars
  invFun g := g.restrictScalars (Nonneg K)
  left_inv := restrictScalars_extendScalars
  right_inv := extendScalars_restrictScalars
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

theorem extendScalarsLinearEquiv_def (f : V →ₗ[Nonneg K] W) :
    extendScalarsLinearEquiv f = extendScalars f := rfl

@[simp, grind =]
theorem extendScalarsLinearEquiv_apply (f : V →ₗ[Nonneg K] W) (v : V) :
    extendScalarsLinearEquiv f v = f v := rfl

@[simp, grind =]
theorem extendScalarsLinearEquiv_symm_apply (g : V →ₗ[K] W) (v : V) :
    extendScalarsLinearEquiv.symm g v = g v := rfl

/-- Bijection between continuous `K`-linear maps `V →L[K] W` and continuous `Nonneg K`-linear maps
from `V` to `W`, witnessing that topological vector spaces over `K` form a full subcategory of
topological cones over `K`. -/
def continuousExtendScalarsEquiv [TopologicalSpace V] [TopologicalSpace W] :
    (V →L[K] W) ≃ {f : V →ₗ[Nonneg K] W // Continuous f} where
  toFun g := ⟨g.toLinearMap.restrictScalars (Nonneg K), g.cont⟩
  invFun f := ⟨extendScalars f.1, f.2⟩
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl

theorem continuousExtendScalarsEquiv_def [TopologicalSpace V] [TopologicalSpace W]
    (g : V →L[K] W) :
    continuousExtendScalarsEquiv g = ⟨g.toLinearMap.restrictScalars (Nonneg K), g.cont⟩ := rfl

@[simp, grind =]
theorem continuousExtendScalarsEquiv_apply [TopologicalSpace V] [TopologicalSpace W]
    (g : V →L[K] W) (v : V) : (continuousExtendScalarsEquiv g).1 v = g v := rfl

@[simp, grind =]
theorem continuousExtendScalarsEquiv_symm_apply [TopologicalSpace V] [TopologicalSpace W]
    (f : {f : V →ₗ[Nonneg K] W // Continuous f}) (v : V) :
    continuousExtendScalarsEquiv.symm f v = f.1 v := rfl

end ExtendScalars

/-! ### Existence of a Small-Indexed Solution Set -/

section SolutionSet

universe u w

/-- Small index type parameterizing the canonical solution set of a topological `Nonneg K`-cone `F`
at the universe of `F`. Each element consists of a `K`-submodule `S` of
`Algebra.GrothendieckAddGroup F` and a topological vector space topology `τ` on the quotient
`Algebra.GrothendieckAddGroup F ⧸ S` for which `F → Algebra.GrothendieckAddGroup F ⧸ S` is
continuous. -/
def SolutionIndex (K : Type*) (F : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F] : Type u :=
  {p : Σ S : Submodule K (Algebra.GrothendieckAddGroup F),
      TopologicalSpace (Algebra.GrothendieckAddGroup F ⧸ S) //
    @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F ⧸ p.1) p.2 _ ∧
    @ContinuousSMul K (Algebra.GrothendieckAddGroup F ⧸ p.1) _ _ p.2 ∧
    @Continuous F (Algebra.GrothendieckAddGroup F ⧸ p.1) _ p.2
      (((Submodule.mkQ p.1).restrictScalars (Nonneg K)).comp (toSpan K))}

section IndexedSpace

variable {K : Type*} {F : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]

/-- The quotient vector space `Algebra.GrothendieckAddGroup F ⧸ i.1.1` associated with an index
`i : SolutionIndex K F` in the canonical solution set of `F`. -/
def solutionSpace (i : SolutionIndex K F) : Type u :=
  Algebra.GrothendieckAddGroup F ⧸ i.1.1

/-- Additive commutative group structure on `solutionSpace i`. -/
noncomputable instance instAddCommGroupSolutionSpace (i : SolutionIndex K F) :
    AddCommGroup (solutionSpace i) :=
  inferInstanceAs (AddCommGroup (Algebra.GrothendieckAddGroup F ⧸ i.1.1))

/-- `K`-vector space structure on `solutionSpace i`. -/
noncomputable instance instModuleSolutionSpace (i : SolutionIndex K F) :
    Module K (solutionSpace i) :=
  inferInstanceAs (Module K (Algebra.GrothendieckAddGroup F ⧸ i.1.1))

/-- The topological vector space topology carried by `solutionSpace i`. -/
@[instance_reducible]
def solutionTopology (i : SolutionIndex K F) : TopologicalSpace (solutionSpace i) :=
  i.1.2

/-- Topological space instance on `solutionSpace i`. -/
instance instTopologicalSpaceSolutionSpace (i : SolutionIndex K F) :
    TopologicalSpace (solutionSpace i) :=
  solutionTopology i

theorem solutionTopology_def (i : SolutionIndex K F) :
    solutionTopology i = i.1.2 :=
  rfl

/-- `solutionSpace i` is a topological additive group under `solutionTopology i`. -/
instance instIsTopologicalAddGroupSolutionSpace (i : SolutionIndex K F) :
    IsTopologicalAddGroup (solutionSpace i) :=
  i.2.1

/-- `solutionSpace i` has continuous `K`-scalar multiplication under `solutionTopology i`, making it
a topological vector space over `K`. -/
instance instContinuousSMulSolutionSpace (i : SolutionIndex K F) :
    ContinuousSMul K (solutionSpace i) :=
  i.2.2.1

/-- The canonical `Nonneg K`-linear map `F →ₗ[Nonneg K] solutionSpace i` sending `x : F` to the
quotient class of `toSpan K x`. -/
noncomputable def solutionMap (i : SolutionIndex K F) : F →ₗ[Nonneg K] solutionSpace i :=
  show F →ₗ[Nonneg K] Algebra.GrothendieckAddGroup F ⧸ i.1.1 from
    ((Submodule.mkQ i.1.1).restrictScalars (Nonneg K)).comp (toSpan K)

theorem solutionMap_def (i : SolutionIndex K F) :
    solutionMap i =
      (show F →ₗ[Nonneg K] Algebra.GrothendieckAddGroup F ⧸ i.1.1 from
        ((Submodule.mkQ i.1.1).restrictScalars (Nonneg K)).comp (toSpan K)) :=
  rfl

/-- Every map `solutionMap i : F →ₗ[Nonneg K] solutionSpace i` in the canonical solution set is
continuous. -/
theorem continuous_solutionMap (i : SolutionIndex K F) :
    Continuous (solutionMap i) :=
  i.2.2.2

/-- Solution-set factorization property across arbitrary target universes: for every topological
vector space `W : Type w` over `K` and every continuous `Nonneg K`-linear map
`f : F →ₗ[Nonneg K] W`, there exist `i : SolutionIndex K F` and a continuous `K`-linear map
`h : solutionSpace i →ₗ[K] W` such that `h (solutionMap i x) = f x` for all `x : F`. -/
theorem exists_solution_factorization {W : Type w} [AddCommGroup W] [Module K W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul K W]
    {f : F →ₗ[Nonneg K] W} (hf : Continuous f) :
    ∃ (i : SolutionIndex K F) (h : solutionSpace i →ₗ[K] W),
      Continuous h ∧ ∀ x : F, h (solutionMap i x) = f x := by
  let fLift : Algebra.GrothendieckAddGroup F →ₗ[K] W := spanLift f
  let S : Submodule K (Algebra.GrothendieckAddGroup F) := LinearMap.ker fLift
  let R : Submodule K W := LinearMap.range fLift
  let e : (Algebra.GrothendieckAddGroup F ⧸ S) ≃ₗ[K] R := fLift.quotKerEquivRange
  let τ : TopologicalSpace (Algebra.GrothendieckAddGroup F ⧸ S) :=
    TopologicalSpace.induced e inferInstance
  have hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F ⧸ S) τ _ :=
    isTopologicalAddGroup_induced e.toLinearMap
  have hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F ⧸ S) _ _ τ :=
    ContinuousSMul.induced e.toLinearMap
  let qMap : F →ₗ[Nonneg K] Algebra.GrothendieckAddGroup F ⧸ S :=
    ((Submodule.mkQ S).restrictScalars (Nonneg K)).comp (toSpan K)
  have hFactor : ∀ x : F, (R.subtype.comp e.toLinearMap) (qMap x) = f x := fun x ↦ by
    change R.subtype (fLift.quotKerEquivRange (Submodule.mkQ S (toSpan K x))) = f x
    simp [fLift]
  have hCont : @Continuous F (Algebra.GrothendieckAddGroup F ⧸ S) _ τ qMap := by
    rw [continuous_induced_rng]
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    change Continuous (fun x : F ↦ (R.subtype.comp e.toLinearMap) (qMap x))
    have hEq : (fun x : F ↦ (R.subtype.comp e.toLinearMap) (qMap x)) = f := funext hFactor
    rwa [hEq]
  let i : SolutionIndex K F := ⟨⟨S, τ⟩, hAddGrp, hSMul, hCont⟩
  let h : solutionSpace i →ₗ[K] W :=
    show (Algebra.GrothendieckAddGroup F ⧸ S) →ₗ[K] W from R.subtype.comp e.toLinearMap
  have hh_cont : Continuous h :=
    continuous_subtype_val.comp (continuous_induced_dom (f := e))
  exact ⟨i, h, hh_cont, hFactor⟩

end IndexedSpace

end SolutionSet

/-! ### Universal Topology on `Algebra.GrothendieckAddGroup F` -/

section UniversalTopology

universe u w

section UnivTopologyBasic

variable (K : Type*) (F : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]

/-- The universal topology on `Algebra.GrothendieckAddGroup F`, defined as the initial topology
induced by the `K`-linear extensions `spanLift (solutionMap i)` across all `i : SolutionIndex K F`.
-/
@[instance_reducible]
noncomputable def univTopology : TopologicalSpace (Algebra.GrothendieckAddGroup F) :=
  ⨅ i : SolutionIndex K F,
    TopologicalSpace.induced (spanLift (solutionMap i)) (solutionTopology i)

theorem univTopology_def :
    univTopology K F =
      ⨅ i : SolutionIndex K F,
        TopologicalSpace.induced (spanLift (solutionMap i)) (solutionTopology i) :=
  rfl

/-- Equipped with `univTopology K F`, `Algebra.GrothendieckAddGroup F` is a topological additive
group. -/
theorem isTopologicalAddGroup_univTopology :
    @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) (univTopology K F) _ :=
  isTopologicalAddGroup_iInf fun i ↦ isTopologicalAddGroup_induced (spanLift (solutionMap i))

/-- Equipped with `univTopology K F`, `Algebra.GrothendieckAddGroup F` has continuous `K`-scalar
multiplication and is therefore a topological vector space over `K`. -/
theorem continuousSMul_univTopology :
    @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ (univTopology K F) :=
  continuousSMul_iInf fun i ↦ ContinuousSMul.induced (spanLift (solutionMap i))

/-- The canonical map `toSpan K : F →ₗ[Nonneg K] Algebra.GrothendieckAddGroup F` is continuous into
`univTopology K F`. -/
theorem continuous_toSpan_univTopology :
    @Continuous F (Algebra.GrothendieckAddGroup F) _ (univTopology K F) (toSpan K) := by
  rw [univTopology_def, continuous_iInf_rng]
  intro i
  rw [continuous_induced_rng]
  have hEq : (spanLift (solutionMap i) : Algebra.GrothendieckAddGroup F → solutionSpace i) ∘
      toSpan K = solutionMap i := by
    ext x
    exact spanLift_toSpan (solutionMap i) x
  rw [hEq]
  exact continuous_solutionMap i

end UnivTopologyBasic

section LiftUniversal

variable {K : Type*} {F : Type u} {W : Type w}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]
  [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul K W]

/-- Universal property of `univTopology K F` across all target universes: for any topological vector
space `W : Type w` over `K` and any continuous `Nonneg K`-linear map `f : F →ₗ[Nonneg K] W`, its
unique `K`-linear extension `spanLift f : Algebra.GrothendieckAddGroup F →ₗ[K] W` is continuous with
respect to `univTopology K F`. -/
theorem continuous_spanLift_univTopology {f : F →ₗ[Nonneg K] W} (hf : Continuous f) :
    @Continuous (Algebra.GrothendieckAddGroup F) W (univTopology K F) _ (spanLift f) := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := univTopology K F
  obtain ⟨i, h, hh_cont, hh_eq⟩ := exists_solution_factorization hf
  have hLiftEq : h.comp (spanLift (solutionMap i)) = spanLift f :=
    eq_spanLift_of_comp_toSpan fun x ↦ by
      rw [LinearMap.comp_apply, spanLift_toSpan]
      exact hh_eq x
  have hi_cont : Continuous (spanLift (solutionMap i)) :=
    continuous_iff_le_induced.mpr
      (iInf_le (fun j : SolutionIndex K F ↦
        TopologicalSpace.induced (spanLift (solutionMap j)) (solutionTopology j)) i)
  have hComp : Continuous (h.comp (spanLift (solutionMap i))) := hh_cont.comp hi_cont
  rwa [hLiftEq] at hComp

/-- Combined existence and uniqueness statement for `univTopology K F`: every continuous
`Nonneg K`-linear map `f : F →ₗ[Nonneg K] W` into a topological vector space `W` over `K` extends to
a unique continuous `K`-linear map out of `(Algebra.GrothendieckAddGroup F, univTopology K F)`. -/
theorem existsUnique_continuous_linearMap_univTopology {f : F →ₗ[Nonneg K] W}
    (hf : Continuous f) :
    ∃! g : Algebra.GrothendieckAddGroup F →ₗ[K] W,
      @Continuous (Algebra.GrothendieckAddGroup F) W (univTopology K F) _ g ∧
      ∀ x : F, g (toSpan K x) = f x :=
  ⟨spanLift f, ⟨continuous_spanLift_univTopology hf, spanLift_toSpan f⟩,
    fun _ hg ↦ eq_spanLift_of_comp_toSpan hg.2⟩

/-- Reflective adjunction bijection between continuous `K`-linear maps out of
`(Algebra.GrothendieckAddGroup F, univTopology K F)` into a topological vector space `W` and
continuous `Nonneg K`-linear maps `F →ₗ[Nonneg K] W`. -/
noncomputable def univContinuousLinearEquiv :
    {g : Algebra.GrothendieckAddGroup F →ₗ[K] W //
        @Continuous (Algebra.GrothendieckAddGroup F) W (univTopology K F) _ g} ≃
      {f : F →ₗ[Nonneg K] W // Continuous f} where
  toFun g :=
    let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := univTopology K F
    ⟨(g.1.restrictScalars (Nonneg K)).comp (toSpan K),
      g.2.comp (continuous_toSpan_univTopology K F)⟩
  invFun f := ⟨spanLift f.1, continuous_spanLift_univTopology f.2⟩
  left_inv g :=
    Subtype.ext (eq_spanLift_of_comp_toSpan
      (f := (g.1.restrictScalars (Nonneg K)).comp (toSpan K)) fun _ ↦ rfl).symm
  right_inv f := Subtype.ext (spanLift_comp_toSpan f.1)

theorem univContinuousLinearEquiv_def
    (g : {g : Algebra.GrothendieckAddGroup F →ₗ[K] W //
        @Continuous (Algebra.GrothendieckAddGroup F) W (univTopology K F) _ g}) :
    univContinuousLinearEquiv g =
      (let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := univTopology K F
       ⟨(g.1.restrictScalars (Nonneg K)).comp (toSpan K),
         g.2.comp (continuous_toSpan_univTopology K F)⟩) :=
  rfl

@[simp, grind =]
theorem univContinuousLinearEquiv_apply
    (g : {g : Algebra.GrothendieckAddGroup F →ₗ[K] W //
        @Continuous (Algebra.GrothendieckAddGroup F) W (univTopology K F) _ g})
    (x : F) :
    (univContinuousLinearEquiv g).1 x = g.1 (toSpan K x) :=
  rfl

@[simp, grind =]
theorem univContinuousLinearEquiv_symm_apply
    (f : {f : F →ₗ[Nonneg K] W // Continuous f}) :
    (univContinuousLinearEquiv.symm f).1 = spanLift f.1 :=
  rfl

end LiftUniversal

section UnivMapBasic

variable {K F G : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommMonoid F] [Module (Nonneg K) F] [AddCommMonoid G] [Module (Nonneg K) G]

/-- Functorial action of the reflector on morphisms of cones: sends `f : F →ₗ[Nonneg K] G` to the
induced `K`-linear map `Algebra.GrothendieckAddGroup F →ₗ[K] Algebra.GrothendieckAddGroup G`. -/
noncomputable def univMap (f : F →ₗ[Nonneg K] G) :
    Algebra.GrothendieckAddGroup F →ₗ[K] Algebra.GrothendieckAddGroup G :=
  spanLift ((toSpan K).comp f)

theorem univMap_def (f : F →ₗ[Nonneg K] G) : univMap f = spanLift ((toSpan K).comp f) := rfl

@[simp, grind =]
theorem univMap_toSpan (f : F →ₗ[Nonneg K] G) (x : F) : univMap f (toSpan K x) = toSpan K (f x) :=
  spanLift_toSpan ((toSpan K).comp f) x

end UnivMapBasic

/-- If `f : F →ₗ[Nonneg K] G` is continuous between topological cones over `K`, then `univMap f` is
continuous from `univTopology K F` to `univTopology K G`. -/
theorem continuous_univMap {K F G : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]
    [AddCommMonoid G] [Module (Nonneg K) G] [TopologicalSpace G]
    {f : F →ₗ[Nonneg K] G} (hf : Continuous f) :
    @Continuous (Algebra.GrothendieckAddGroup F) (Algebra.GrothendieckAddGroup G)
      (univTopology K F) (univTopology K G) (univMap f) := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup G) := univTopology K G
  have _ : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup G) :=
    isTopologicalAddGroup_univTopology K G
  have _ : ContinuousSMul K (Algebra.GrothendieckAddGroup G) :=
    continuousSMul_univTopology K G
  have hComp : Continuous ((toSpan K).comp f) :=
    (continuous_toSpan_univTopology K G).comp hf
  exact continuous_spanLift_univTopology hComp

end UniversalTopology

/-! ### Finest Compatible TVS Topology and Embedding Characterization -/

section FinestAndEmbedding

universe u

/-- `univTopology K F` is finer than (`≤` in Mathlib's lattice of topologies) every topology `τ` on
`Algebra.GrothendieckAddGroup F` making it a topological vector space over `K` such that `toSpan K`
is continuous into `τ`. -/
theorem univTopology_le {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hCont : @Continuous F (Algebra.GrothendieckAddGroup F) _ τ (toSpan K)) :
    univTopology K F ≤ τ := by
  have hLift : @Continuous (Algebra.GrothendieckAddGroup F) (Algebra.GrothendieckAddGroup F)
      (univTopology K F) τ (spanLift (toSpan K (F := F))) :=
    @continuous_spanLift_univTopology K F (Algebra.GrothendieckAddGroup F) _ _ _ _ _ _ _ _ _
      τ hAddGrp hSMul (toSpan K) hCont
  have hId : (spanLift (toSpan K (F := F)) :
      Algebra.GrothendieckAddGroup F → Algebra.GrothendieckAddGroup F) = id := by
    have hLin : spanLift (toSpan K (F := F)) = LinearMap.id :=
      (eq_spanLift_of_comp_toSpan fun _ ↦ rfl).symm
    rw [hLin]
    rfl
  rw [hId] at hLift
  exact continuous_id_iff_le.mp hLift

/-- Open-set form of `univTopology_le`: every `τ`-open subset of `Algebra.GrothendieckAddGroup F` is
open in `univTopology K F` (`τ ⊆ τ_univ` as collections of open sets) whenever `τ` makes
`Algebra.GrothendieckAddGroup F` a topological vector space over `K` with `toSpan K` continuous. -/
theorem isOpen_univTopology_of_isOpen {K F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F]
    [TopologicalSpace F] {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hCont : @Continuous F (Algebra.GrothendieckAddGroup F) _ τ (toSpan K))
    {U : Set (Algebra.GrothendieckAddGroup F)} (hU : τ.IsOpen U) :
    (univTopology K F).IsOpen U :=
  univTopology_le hAddGrp hSMul hCont U hU

/-- Uniqueness of the universal topology: any topology `τ` on `Algebra.GrothendieckAddGroup F`
making it a topological vector space over `K` with `toSpan K` continuous and satisfying the
universal extension property for continuous `Nonneg K`-linear maps coincides with
`univTopology K F`. In particular, `univTopology K F` does not depend on the choice of solution
set. -/
theorem univTopology_eq_of_isUniversal {K : Type*} {F : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F]
    [TopologicalSpace F] {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hCont : @Continuous F (Algebra.GrothendieckAddGroup F) _ τ (toSpan K))
    (hUniv : ∀ {W : Type u} [AddCommGroup W] [Module K W] [TopologicalSpace W]
        [IsTopologicalAddGroup W] [ContinuousSMul K W] {f : F →ₗ[Nonneg K] W},
        Continuous f → @Continuous (Algebra.GrothendieckAddGroup F) W τ _ (spanLift f)) :
    τ = univTopology K F := by
  refine le_antisymm ?_ (univTopology_le hAddGrp hSMul hCont)
  rw [univTopology_def]
  refine le_iInf fun i ↦ ?_
  rw [← continuous_iff_le_induced]
  exact hUniv (W := solutionSpace i) (continuous_solutionMap i)

/-- Every neighborhood `N` of `0` in a topological module `V` over a totally ordered field `K`
(equipped with its order topology) is absorbing: for every `x : V` there exists `δ : K` with
`0 < δ` and `δ • x ∈ N`. -/
theorem exists_pos_smul_mem_of_mem_nhds_zero {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    [AddCommMonoid V] [Module K V] [TopologicalSpace V] [ContinuousSMul K V]
    {N : Set V} (hN : N ∈ 𝓝 (0 : V)) (x : V) :
    ∃ δ : K, 0 < δ ∧ δ • x ∈ N := by
  have hCont : Continuous (fun r : K ↦ r • x) := continuous_id.smul continuous_const
  have hPre : (fun r : K ↦ r • x) ⁻¹' N ∈ 𝓝 (0 : K) := by
    apply hCont.continuousAt.preimage_mem_nhds
    simpa only [zero_smul] using hN
  have hl : ∃ l : K, l < 0 := ⟨-1, neg_lt_zero.mpr zero_lt_one⟩
  have hu : ∃ u : K, 0 < u := ⟨1, zero_lt_one⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := (mem_nhds_iff_exists_Ioo_subset' hl hu).mp hPre
  refine ⟨b / 2, half_pos hb, ?_⟩
  exact hab ⟨ha.trans (half_pos hb), half_lt_self hb⟩

/-- In a topological additive group `V`, if `N : Set V` has nonempty interior, then the difference
set `N - N` is a neighborhood of `0`. -/
theorem sub_self_mem_nhds_zero_of_nonempty_interior {V : Type*} [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] {N : Set V}
    (hN : (interior N).Nonempty) :
    N - N ∈ 𝓝 (0 : V) := by
  obtain ⟨x, hx⟩ := hN
  have hx_nhds : N ∈ 𝓝 x := mem_nhds_iff.mpr ⟨interior N, interior_subset, isOpen_interior, hx⟩
  have hAddCont : Continuous (fun z : V ↦ z + x) := continuous_id.add continuous_const
  have hPre : (fun z : V ↦ z + x) ⁻¹' N ∈ 𝓝 (0 : V) := by
    apply hAddCont.continuousAt.preimage_mem_nhds
    simpa only [zero_add] using hx_nhds
  refine Filter.mem_of_superset hPre fun z hz ↦ ?_
  exact ⟨z + x, hz, x, interior_subset hx, add_sub_cancel_right z x⟩

/-- In a topological additive group `V`, every open set `U` containing `0` admits an open set `B`
containing `0` such that `B - B ⊆ U`. -/
theorem exists_isOpen_zero_mem_sub_subset {V : Type*} [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] {U : Set V}
    (hU_open : IsOpen U) (hU_zero : (0 : V) ∈ U) :
    ∃ B : Set V, IsOpen B ∧ (0 : V) ∈ B ∧ B - B ⊆ U := by
  have hPreOpen : IsOpen ((fun p : V × V ↦ p.1 + p.2) ⁻¹' U) :=
    hU_open.preimage continuous_add
  have hZeroMem : ((0 : V), (0 : V)) ∈ (fun p : V × V ↦ p.1 + p.2) ⁻¹' U := by
    simpa only [Set.mem_preimage, add_zero] using hU_zero
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h0₁, h0₂, hSub⟩ :=
    isOpen_prod_iff.mp hPreOpen 0 0 hZeroMem
  refine ⟨U₁ ∩ (-U₂), hU₁_open.inter hU₂_open.neg, ⟨h0₁, by simpa using h0₂⟩, ?_⟩
  rintro z ⟨x, ⟨hx₁, _⟩, y, ⟨_, hy₂⟩, rfl⟩
  have hny : -y ∈ U₂ := Set.mem_neg.mp hy₂
  have hPair : (x, -y) ∈ U₁ ×ˢ U₂ := ⟨hx₁, hny⟩
  simpa only [Set.mem_preimage, sub_eq_add_neg] using hSub hPair

section EmbeddingCharacterization

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]
  [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]
  {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}

/-- If `τ` equips `Algebra.GrothendieckAddGroup F` with continuous `K`-scalar multiplication,
`toSpan K` is a topological embedding into `τ`, and `Set.range (toSpan K)` has nonempty
`τ`-interior, then `toSpan K '' N` has nonempty `τ`-interior for every open neighborhood `N` of `0`
in `F`. -/
theorem nonempty_interior_image_toSpan
    (hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hemb : @Topology.IsEmbedding F (Algebra.GrothendieckAddGroup F) _ τ (toSpan K))
    (hint : (@interior (Algebra.GrothendieckAddGroup F) τ (Set.range (toSpan K))).Nonempty)
    {N : Set F} (hN_open : IsOpen N) (hN_zero : (0 : F) ∈ N) :
    (@interior (Algebra.GrothendieckAddGroup F) τ (toSpan K '' N)).Nonempty := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have _ : ContinuousSMul K (Algebra.GrothendieckAddGroup F) := hSMul
  rw [hemb.isInducing.isOpen_iff] at hN_open
  obtain ⟨M, hM_open, hM_pre⟩ := hN_open
  have hM_inter : M ∩ Set.range (toSpan K) = toSpan K '' N := by
    ext z
    constructor
    · rintro ⟨hzM, x, rfl⟩
      have hxN : x ∈ N := by rw [← hM_pre]; exact hzM
      exact ⟨x, hxN, rfl⟩
    · rintro ⟨x, hxN, rfl⟩
      have hxM : toSpan K x ∈ M := by change x ∈ toSpan K ⁻¹' M; rw [hM_pre]; exact hxN
      exact ⟨hxM, x, rfl⟩
  have h0M : (0 : Algebra.GrothendieckAddGroup F) ∈ M := by
    have h0_img : (0 : Algebra.GrothendieckAddGroup F) ∈ toSpan K '' N :=
      ⟨0, hN_zero, map_zero (toSpan K)⟩
    rw [← hM_inter] at h0_img
    exact h0_img.1
  obtain ⟨s, hs⟩ := hint
  obtain ⟨δ, hδ_pos, hδs_M⟩ :=
    exists_pos_smul_mem_of_mem_nhds_zero (K := K) (hM_open.mem_nhds h0M) s
  let U : Set (Algebra.GrothendieckAddGroup F) := interior (Set.range (toSpan K))
  have hInvCont : Continuous (fun z : Algebra.GrothendieckAddGroup F ↦ δ⁻¹ • z) :=
    continuous_const_smul δ⁻¹
  let W : Set (Algebra.GrothendieckAddGroup F) := M ∩ (fun z ↦ δ⁻¹ • z) ⁻¹' U
  have hW_open : IsOpen W := hM_open.inter (isOpen_interior.preimage hInvCont)
  have hδs_W : δ • s ∈ W := by
    refine ⟨hδs_M, ?_⟩
    change δ⁻¹ • (δ • s) ∈ U
    rw [inv_smul_smul₀ hδ_pos.ne']
    exact hs
  have hW_sub : W ⊆ toSpan K '' N := by
    rw [← hM_inter]
    rintro z ⟨hzM, hzU⟩
    refine ⟨hzM, ?_⟩
    have hz_range : δ⁻¹ • z ∈ Set.range (toSpan K) := interior_subset hzU
    obtain ⟨x, hx⟩ := hz_range
    refine ⟨(⟨δ, hδ_pos.le⟩ : Nonneg K) • x, ?_⟩
    rw [← smul_toSpan_of_nonneg hδ_pos.le, hx, smul_inv_smul₀ hδ_pos.ne']
  exact ⟨δ • s, mem_interior.mpr ⟨W, hW_sub, hW_open, hδs_W⟩⟩

/-- If `τ` makes `Algebra.GrothendieckAddGroup F` a topological vector space over `K`, `toSpan K` is
a topological embedding into `τ`, and `Set.range (toSpan K)` has nonempty `τ`-interior, then for
every `K`-module `W` equipped with a topological additive group structure and every continuous
`f : F →ₗ[Nonneg K] W`, its `K`-linear lift `spanLift f` is continuous on
`(Algebra.GrothendieckAddGroup F, τ)`. -/
theorem continuous_spanLift_of_isEmbedding {W : Type*}
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hemb : @Topology.IsEmbedding F (Algebra.GrothendieckAddGroup F) _ τ (toSpan K))
    (hint : (@interior (Algebra.GrothendieckAddGroup F) τ (Set.range (toSpan K))).Nonempty)
    {f : F →ₗ[Nonneg K] W} (hf : Continuous f) :
    @Continuous (Algebra.GrothendieckAddGroup F) W τ _ (spanLift f) := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have _ : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) := hAddGrp
  refine continuous_of_continuousAt_zero (spanLift f).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  intro UW hUW
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := mem_nhds_iff.mp hUW
  obtain ⟨BW, hBW_open, h0_BW, hBW_sub⟩ := exists_isOpen_zero_mem_sub_subset hU₀_open h0_U₀
  let NF : Set F := f ⁻¹' BW
  have hNF_open : IsOpen NF := hBW_open.preimage hf
  have h0_NF : (0 : F) ∈ NF := by change f 0 ∈ BW; simpa only [map_zero] using h0_BW
  have hIntImg : (interior (toSpan K '' NF)).Nonempty :=
    nonempty_interior_image_toSpan hSMul hemb hint hNF_open h0_NF
  have hS_nhds : toSpan K '' NF - toSpan K '' NF ∈ 𝓝 (0 : Algebra.GrothendieckAddGroup F) :=
    sub_self_mem_nhds_zero_of_nonempty_interior hIntImg
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hS_nhds ?_
  rintro y ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
  change spanLift f (toSpan K x₁ - toSpan K x₂) ∈ UW
  rw [spanLift_sub_toSpan]
  exact hU₀_sub (hBW_sub ⟨f x₁, hx₁, f x₂, hx₂, rfl⟩)

/-- Embedding characterization of the universal topology: if `τ` makes
`Algebra.GrothendieckAddGroup F` a topological vector space over `K`, `toSpan K` is a topological
embedding into `τ`, and `Set.range (toSpan K)` has nonempty `τ`-interior, then
`τ = univTopology K F`. -/
theorem eq_univTopology_of_isEmbedding
    (hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hemb : @Topology.IsEmbedding F (Algebra.GrothendieckAddGroup F) _ τ (toSpan K))
    (hint : (@interior (Algebra.GrothendieckAddGroup F) τ (Set.range (toSpan K))).Nonempty) :
    τ = univTopology K F := by
  refine le_antisymm ?_ (univTopology_le hAddGrp hSMul hemb.continuous)
  rw [univTopology_def]
  refine le_iInf fun i ↦ ?_
  rw [← continuous_iff_le_induced]
  exact continuous_spanLift_of_isEmbedding hAddGrp hSMul hemb hint (continuous_solutionMap i)

end EmbeddingCharacterization

/-! #### Positive Intended-Domain Benchmark: Finite-Dimensional Nonnegative Orthant -/

/-- Over any totally ordered field `K` (with its order topology) and any finite index type `ι`, the
nonnegative orthant `PointedCone.positive K (ι → K)` has nonempty interior in `ι → K`, witnessed by
the strictly positive vector `fun _ ↦ (1 : K)`. -/
theorem nonempty_interior_positiveOrthant (K ι : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [Finite ι] :
    (interior (PointedCone.positive K (ι → K) : Set (ι → K))).Nonempty := by
  let U : Set (ι → K) := ⋂ i : ι, (fun f : ι → K ↦ f i) ⁻¹' Set.Ioi (0 : K)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have h1_mem : (fun _ : ι ↦ (1 : K)) ∈ U :=
    Set.mem_iInter.mpr fun _ ↦ zero_lt_one
  have hU_sub : U ⊆ (PointedCone.positive K (ι → K) : Set (ι → K)) := by
    intro f hf i
    exact (Set.mem_iInter.mp hf i).le
  exact ⟨fun _ ↦ 1, mem_interior.mpr ⟨U, hU_sub, hU_open, h1_mem⟩⟩

/-- For any finite index type `ι` and totally ordered field `K` with order topology, the universal
topology `univTopology K (PointedCone.positive K (ι → K))` coincides with the topology induced from
the product topology on `ι → K` along `positiveOrthantSpanLinearEquiv K ι`. -/
theorem univTopology_positiveOrthant_eq_induced (K ι : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [Finite ι] :
    univTopology K (PointedCone.positive K (ι → K)) =
      TopologicalSpace.induced (positiveOrthantSpanLinearEquiv K ι) inferInstance := by
  let C := PointedCone.positive K (ι → K)
  let e := positiveOrthantSpanLinearEquiv K ι
  let τ : TopologicalSpace (Algebra.GrothendieckAddGroup C) :=
    TopologicalSpace.induced e inferInstance
  have hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup C) τ _ :=
    isTopologicalAddGroup_induced e.toLinearMap
  have hSMul : @ContinuousSMul K (Algebra.GrothendieckAddGroup C) _ _ τ :=
    ContinuousSMul.induced e.toLinearMap
  have hemb : @Topology.IsEmbedding C (Algebra.GrothendieckAddGroup C) _ τ (toSpan K) := by
    refine ⟨⟨?_⟩, toSpan_injective K⟩
    rw [induced_compose]
    have hComp : (e : Algebra.GrothendieckAddGroup C → ι → K) ∘ toSpan K = Subtype.val := by
      ext x i
      exact congrFun (positiveOrthantSpanLinearEquiv_toSpan x) i
    rw [hComp]
    rfl
  have hint : (@interior (Algebra.GrothendieckAddGroup C) τ (Set.range (toSpan K))).Nonempty := by
    obtain ⟨v, hv⟩ := nonempty_interior_positiveOrthant K ι
    obtain ⟨U, hU_sub, hU_open, hv_U⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    let _ : TopologicalSpace (Algebra.GrothendieckAddGroup C) := τ
    have hPreOpen : IsOpen (e ⁻¹' U) := hU_open.preimage (continuous_induced_dom (f := e))
    have hPreSub : e ⁻¹' U ⊆ Set.range (toSpan K) := by
      intro z hz
      have hez : e z ∈ (C : Set (ι → K)) := hU_sub hz
      refine ⟨⟨e z, hez⟩, ?_⟩
      apply e.injective
      exact positiveOrthantSpanLinearEquiv_toSpan ⟨e z, hez⟩
    exact ⟨e.symm v, mem_interior.mpr ⟨e ⁻¹' U, hPreSub, hPreOpen, by simpa using hv_U⟩⟩
  exact (eq_univTopology_of_isEmbedding hAddGrp hSMul hemb hint).symm

end FinestAndEmbedding

/-! ### Nonnegative Cone in `ℓ¹(ℝ)` with Empty Norm Interior -/

section L1NonnegCone

/-- The nonnegative cone `{a ∈ ℓ¹(ℕ, ℝ) | ∀ n, 0 ≤ a n}` inside `lp (fun _ : ℕ ↦ ℝ) 1` as a
`PointedCone ℝ`. -/
def l1NonnegCone : PointedCone ℝ (lp (fun _ : ℕ ↦ ℝ) 1) where
  carrier := {a : lp (fun _ : ℕ ↦ ℝ) 1 | ∀ n : ℕ, 0 ≤ (a : ℕ → ℝ) n}
  zero_mem' _ := le_rfl
  add_mem' {a b} ha hb n := add_nonneg (ha n) (hb n)
  smul_mem' c a ha n := by
    rw [← Nonneg.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg c.2 (ha n)

theorem l1NonnegCone_def :
    (l1NonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 1)) =
      {a : lp (fun _ : ℕ ↦ ℝ) 1 | ∀ n : ℕ, 0 ≤ (a : ℕ → ℝ) n} :=
  rfl

@[simp, grind =]
theorem mem_l1NonnegCone {a : lp (fun _ : ℕ ↦ ℝ) 1} :
    a ∈ l1NonnegCone ↔ ∀ n : ℕ, 0 ≤ (a : ℕ → ℝ) n :=
  Iff.rfl

/-- `l1NonnegCone` is a proper (`IsZeroSumFree`) cancellative linear cone over `ℝ`. -/
theorem isZeroSumFree_l1NonnegCone : IsZeroSumFree l1NonnegCone := by
  rw [PointedCone.isZeroSumFree_iff]
  intro a ha hna
  ext n
  exact le_antisymm (neg_nonneg.mp (hna n)) (ha n)

/-- Every sequence in `ℓ¹(ℕ, ℝ)` decomposes as a difference of two sequences in `l1NonnegCone`. -/
theorem l1NonnegCone_sub_eq_univ :
    (l1NonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 1)) -
      (l1NonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = Set.univ := by
  ext a
  simp only [Set.mem_sub, SetLike.mem_coe, mem_l1NonnegCone, Set.mem_univ, iff_true]
  have hPosMem : Memℓp (fun n : ℕ ↦ max (a n) 0) 1 := by
    refine a.2.mono' fun n ↦ ?_
    have hnn : 0 ≤ max (a n) 0 := le_max_right (a n) 0
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    exact max_le (le_abs_self (a n)) (abs_nonneg (a n))
  have hNegMem : Memℓp (fun n : ℕ ↦ max (-a n) 0) 1 := by
    refine a.2.mono' fun n ↦ ?_
    have hnn : 0 ≤ max (-a n) 0 := le_max_right (-a n) 0
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    exact max_le (neg_le_abs (a n)) (abs_nonneg (a n))
  let aPos : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun n ↦ max (a n) 0, hPosMem⟩
  let aNeg : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun n ↦ max (-a n) 0, hNegMem⟩
  refine ⟨aPos, fun n ↦ le_max_right (a n) 0, aNeg, fun n ↦ le_max_right (-a n) 0, ?_⟩
  ext n
  change max (a n) 0 - max (-a n) 0 = a n
  rcases le_total 0 (a n) with hn | hn
  · rw [max_eq_left hn, max_eq_right (neg_nonpos.mpr hn), sub_zero]
  · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]

/-- The `ℝ`-linear span of `l1NonnegCone` is all of `lp (fun _ : ℕ ↦ ℝ) 1`. -/
@[simp]
theorem span_l1NonnegCone :
    Submodule.span ℝ (l1NonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = ⊤ :=
  (PointedCone.span_eq_top_iff_sub_eq_univ l1NonnegCone).mpr l1NonnegCone_sub_eq_univ

/-- Canonical `ℝ`-linear isomorphism identifying `Algebra.GrothendieckAddGroup l1NonnegCone` with
`lp (fun _ : ℕ ↦ ℝ) 1`. -/
noncomputable def l1NonnegConeSpanEquiv :
    Algebra.GrothendieckAddGroup l1NonnegCone ≃ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  subconeSpanLinearEquiv l1NonnegCone l1NonnegCone_sub_eq_univ

theorem l1NonnegConeSpanEquiv_def :
    l1NonnegConeSpanEquiv = subconeSpanLinearEquiv l1NonnegCone l1NonnegCone_sub_eq_univ :=
  rfl

@[simp, grind =]
theorem l1NonnegConeSpanEquiv_toSpan (x : l1NonnegCone) :
    l1NonnegConeSpanEquiv (toSpan ℝ x) = (x : lp (fun _ : ℕ ↦ ℝ) 1) :=
  subconeSpanLinearEquiv_toSpan l1NonnegCone l1NonnegCone_sub_eq_univ x

/-- Although `l1NonnegCone` generates `lp (fun _ : ℕ ↦ ℝ) 1`, its interior in the `ℓ¹`-norm topology
is empty. -/
theorem interior_l1NonnegCone_eq_empty :
    interior (l1NonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have hSummable : Summable fun n : ℕ ↦ ‖a n‖ := by
    have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
    simpa using a.2.summable h1
  have hTendsto : Filter.Tendsto (fun n : ℕ ↦ ‖a n‖) Filter.atTop (𝓝 0) :=
    hSummable.tendsto_atTop_zero
  have hEv : ∀ᶠ n : ℕ in Filter.atTop, ‖a n‖ < r / 3 :=
    (tendsto_order.mp hTendsto).2 (r / 3) (by positivity)
  obtain ⟨N, hN⟩ := hEv.exists
  rw [Real.norm_eq_abs] at hN
  let c : ℝ := |a N| + r / 3
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < r := show |a N| + r / 3 < r by linarith
  let b : lp (fun _ : ℕ ↦ ℝ) 1 := a - lp.single 1 N c
  have hb_ball : b ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hSub : b - a = -lp.single 1 N c := sub_sub_cancel_left a (lp.single 1 N c)
    rw [hSub, norm_neg, lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_one N c,
      Real.norm_of_nonneg hc_pos.le]
    exact hc_lt
  have hb_nonneg : 0 ≤ b N := hr_ball hb_ball N
  have hb_neg : b N < 0 := by
    change a N - lp.single (E := fun _ : ℕ ↦ ℝ) 1 N c N < 0
    rw [lp.single_apply_self]
    have hle : a N ≤ |a N| := le_abs_self (a N)
    dsimp only [c]
    linarith
  exact not_lt_of_ge hb_nonneg hb_neg

end L1NonnegCone

/-! ### Quotient Topology on `Algebra.GrothendieckAddGroup F` -/

section QuotientTopology

section QuotMapBasic

variable (K : Type*) {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommMonoid F] [Module (Nonneg K) F]

/-- The canonical difference map `F × F → Algebra.GrothendieckAddGroup F` sending `(u, v)` to
`toSpan K u - toSpan K v`. -/
noncomputable def quotMap : F × F → Algebra.GrothendieckAddGroup F :=
  fun p ↦ toSpan K p.1 - toSpan K p.2

theorem quotMap_def : quotMap K (F := F) = fun p ↦ toSpan K p.1 - toSpan K p.2 := rfl

@[simp, grind =]
theorem quotMap_apply (p : F × F) : quotMap K p = toSpan K p.1 - toSpan K p.2 := rfl

/-- `quotMap K : F × F → Algebra.GrothendieckAddGroup F` is surjective. -/
theorem surjective_quotMap : Function.Surjective (quotMap K (F := F)) := fun z ↦ by
  obtain ⟨u, v, rfl⟩ := exists_toSpan_sub K z
  exact ⟨(u, v), rfl⟩

end QuotMapBasic

section QuotTopologyBasic

variable (K F : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]

/-- The quotient topology on `Algebra.GrothendieckAddGroup F`, coinduced from the product topology
on `F × F` along `quotMap K`. -/
@[instance_reducible]
noncomputable def quotTopology : TopologicalSpace (Algebra.GrothendieckAddGroup F) :=
  TopologicalSpace.coinduced (quotMap K) instTopologicalSpaceProd

theorem quotTopology_def :
    quotTopology K F = TopologicalSpace.coinduced (quotMap K) instTopologicalSpaceProd := rfl

/-- `quotMap K : F × F → Algebra.GrothendieckAddGroup F` is a quotient map onto `quotTopology K F`.
-/
theorem isQuotientMap_quotMap :
    @Topology.IsQuotientMap (F × F) (Algebra.GrothendieckAddGroup F) _ (quotTopology K F)
      (quotMap K) := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := quotTopology K F
  exact ⟨⟨rfl⟩, surjective_quotMap K⟩

/-- The canonical map `toSpan K : F →ₗ[Nonneg K] Algebra.GrothendieckAddGroup F` is continuous into
`quotTopology K F`. -/
theorem continuous_toSpan_quotTopology :
    @Continuous F (Algebra.GrothendieckAddGroup F) _ (quotTopology K F) (toSpan K) := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := quotTopology K F
  have hFactor : (toSpan K : F → Algebra.GrothendieckAddGroup F) =
      quotMap K ∘ fun x : F ↦ (x, (0 : F)) := by ext x; simp
  rw [hFactor]
  exact (continuous_coinduced_rng (f := quotMap K)).comp (continuous_id.prodMk continuous_const)

end QuotTopologyBasic

/-- Open sets in `quotTopology K F` are precisely those whose preimage under `quotMap K` is open in
`F × F`. -/
theorem isOpen_quotTopology_iff {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]
    {U : Set (Algebra.GrothendieckAddGroup F)} :
    (quotTopology K F).IsOpen U ↔ IsOpen (quotMap K ⁻¹' U) := Iff.rfl

section QuotVsUniv

variable (K F : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F] [TopologicalSpace F]

/-- The quotient topology `quotTopology K F` is always finer than (`≤` in Mathlib's lattice of
topologies) the universal topology `univTopology K F`. -/
theorem quotTopology_le_univTopology : quotTopology K F ≤ univTopology K F := by
  rw [univTopology_def]
  refine le_iInf fun i ↦ ?_
  rw [← continuous_iff_le_induced, quotTopology_def, continuous_coinduced_dom]
  have hEq : (spanLift (solutionMap i) : Algebra.GrothendieckAddGroup F → solutionSpace i) ∘
      quotMap K = fun p : F × F ↦ solutionMap i p.1 - solutionMap i p.2 := by
    ext p; exact spanLift_sub_toSpan (solutionMap i) p.1 p.2
  rw [hEq]
  exact ((continuous_solutionMap i).comp continuous_fst).sub
    ((continuous_solutionMap i).comp continuous_snd)

/-- `quotTopology K F` coincides with `univTopology K F` if and only if `quotTopology K F` makes
`Algebra.GrothendieckAddGroup F` a topological vector space over `K`. -/
theorem quotTopology_eq_univTopology_iff :
    quotTopology K F = univTopology K F ↔
      (@IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) (quotTopology K F) _ ∧
       @ContinuousSMul K (Algebra.GrothendieckAddGroup F) _ _ (quotTopology K F)) := by
  constructor
  · intro hEq
    rw [hEq]
    exact ⟨isTopologicalAddGroup_univTopology K F, continuousSMul_univTopology K F⟩
  · rintro ⟨hAddGrp, hSMul⟩
    exact le_antisymm (quotTopology_le_univTopology K F)
      (univTopology_le hAddGrp hSMul (continuous_toSpan_quotTopology K F))

end QuotVsUniv

/-- Open-set form of `quotTopology_le_univTopology`: every `univTopology K F`-open subset of
`Algebra.GrothendieckAddGroup F` is open in `quotTopology K F` (`τ_univ ⊆ τ_quot`). -/
theorem isOpen_quotTopology_of_isOpen_univTopology {K F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [AddCommMonoid F] [Module (Nonneg K) F]
    [TopologicalSpace F] {U : Set (Algebra.GrothendieckAddGroup F)}
    (hU : (univTopology K F).IsOpen U) :
    (quotTopology K F).IsOpen U :=
  quotTopology_le_univTopology K F U hU

end QuotientTopology

end LinearCone

end Papers.arxiv_2508_17052
