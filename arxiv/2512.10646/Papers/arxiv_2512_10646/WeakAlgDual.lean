module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.UniformSpace.Pi

/-!
# Weak-* Algebraic Duals and Dual Positive Cones

This module endows the algebraic dual `Module.Dual ℝ V` of an arbitrary real vector space `V`
with the weak-* topology of pointwise convergence (`WeakAlgDual V`), establishes its uniform
completeness, weak-* compactness and ultrafilter convergence criteria, dual transposes, and basic
properties of the weak-* positive cone `WeakAlgDual.positiveCone`. The countable-dominating-set
chapeau theorem and Lemma 2 of Monod (`arXiv:2512.10646v5`,
`WeakAlgDual.isWellCapped_positiveCone_*`) live in `Papers.arxiv_2512_10646.ChapeauDual`.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

- `WeakAlgDual`, `WeakAlgDual.toDual`, `WeakAlgDual.ofDual`, `WeakAlgDual.eval_continuous`,
  `WeakAlgDual.continuous_of_continuous_eval`, `WeakAlgDual.continuous_iff`,
  `WeakAlgDual.tendsto_iff`, `WeakAlgDual.isClosedEmbedding_coeFn`,
  `WeakAlgDual.uniformSpace_eq_comap`.
- `WeakAlgDual.isCompact_of_isClosed_of_forall_exists_abs_le`,
  `WeakAlgDual.exists_tendsto_ultrafilter_of_forall_exists_abs_le`.
- `WeakAlgDual.dualMap`, `WeakAlgDual.dualMap_def`, `WeakAlgDual.dualMap_apply`,
  `WeakAlgDual.dualMap_id`, `WeakAlgDual.dualMap_comp`, `WeakAlgDual.dualMap_mul`.
- `WeakAlgDual.positiveCone`, `WeakAlgDual.positiveCone_def`, `WeakAlgDual.mem_positiveCone`,
  `WeakAlgDual.isClosed_positiveCone`, `WeakAlgDual.positiveConeEquiv`,
  `WeakAlgDual.dualMap_mem_positiveCone`, `WeakAlgDual.dualMap_mem_positiveCone_of_monotone`,
  `WeakAlgDual.mono_of_mem_positiveCone`, `WeakAlgDual.abs_apply_le_of_mem_positiveCone`,
  `WeakAlgDual.eq_zero_of_mem_positiveCone_of_neg_mem`.

## Source correspondence

Corresponds to `eigenform_final.tex` (`arXiv:2512.10646v5`,
Section 2):
- Weak-* topology and uniform completeness of algebraic duals (`lines 318, 387–389`):
  `WeakAlgDual`, `WeakAlgDual.instUniformSpace`, `WeakAlgDual.instCompleteSpace`,
  `WeakAlgDual.dualMap`, `WeakAlgDual.dualMap_mem_positiveCone`.
- Properness of dual positive cones under order-dominating subsets (`line 324`):
  `WeakAlgDual.eq_zero_of_mem_positiveCone_of_neg_mem`.
- Weak-* compactness criterion (`lines 355–360, 418, 465, 490`):
  `WeakAlgDual.isCompact_of_isClosed_of_forall_exists_abs_le`,
  `WeakAlgDual.exists_tendsto_ultrafilter_of_forall_exists_abs_le`.
- Lemma 2 (`\label{lem:chapeau}`, `lines 337–374`, `WeakAlgDual.isWellCapped_positiveCone_*`)
  lives in `Papers.arxiv_2512_10646.ChapeauDual`.
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter Set
open scoped Topology

/-! ### Weak-* topology on algebraic duals -/

/-- The algebraic dual `Module.Dual ℝ V` of a real vector space `V` (with no topology assumed on
`V`), equipped with the weak-* topology of pointwise convergence on `V`. -/
def WeakAlgDual (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

namespace WeakAlgDual

noncomputable section Basic

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Additive commutative group structure on `WeakAlgDual V`. -/
instance instAddCommGroup : AddCommGroup (WeakAlgDual V) :=
  inferInstanceAs <| AddCommGroup
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Real vector space structure on `WeakAlgDual V`. -/
instance instModule : Module ℝ (WeakAlgDual V) :=
  inferInstanceAs <| Module ℝ
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Weak-* topology on `WeakAlgDual V`. -/
instance instTopologicalSpace : TopologicalSpace (WeakAlgDual V) :=
  inferInstanceAs <| TopologicalSpace
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Continuous addition on `WeakAlgDual V`. -/
instance instContinuousAdd : ContinuousAdd (WeakAlgDual V) :=
  inferInstanceAs <| ContinuousAdd
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Continuous real scalar multiplication on `WeakAlgDual V`. -/
instance instContinuousSMul : ContinuousSMul ℝ (WeakAlgDual V) :=
  inferInstanceAs <| ContinuousSMul ℝ
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Topological additive group structure on `WeakAlgDual V`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (WeakAlgDual V) :=
  inferInstanceAs <| IsTopologicalAddGroup
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Locally convex space structure on `WeakAlgDual V`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (WeakAlgDual V) :=
  inferInstanceAs <| LocallyConvexSpace ℝ
    (WeakBilin (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ))

/-- Default zero element of `WeakAlgDual V`. -/
instance instInhabited : Inhabited (WeakAlgDual V) := ⟨0⟩

/-- Function coercion on `WeakAlgDual V` inherited from `Module.Dual ℝ V`. -/
instance instFunLike : FunLike (WeakAlgDual V) V ℝ :=
  inferInstanceAs <| FunLike (Module.Dual ℝ V) V ℝ

/-- Linear map class structure on `WeakAlgDual V` inherited from `Module.Dual ℝ V`. -/
instance instLinearMapClass : LinearMapClass (WeakAlgDual V) ℝ V ℝ :=
  inferInstanceAs <| LinearMapClass (Module.Dual ℝ V) ℝ V ℝ

/-- Canonical linear equivalence from `WeakAlgDual V` to the algebraic dual `Module.Dual ℝ V`. -/
def toDual : WeakAlgDual V ≃ₗ[ℝ] Module.Dual ℝ V :=
  LinearEquiv.refl ℝ (Module.Dual ℝ V)

/-- Canonical linear equivalence from `Module.Dual ℝ V` to `WeakAlgDual V`. -/
def ofDual : Module.Dual ℝ V ≃ₗ[ℝ] WeakAlgDual V :=
  toDual.symm

@[simp, grind =]
theorem toDual_apply (ξ : WeakAlgDual V) (v : V) : toDual ξ v = ξ v :=
  rfl

@[simp, grind =]
theorem toDual_symm_apply (f : Module.Dual ℝ V) (v : V) : toDual.symm f v = f v :=
  rfl

@[simp, grind =]
theorem ofDual_apply (f : Module.Dual ℝ V) (v : V) : ofDual f v = f v :=
  rfl

@[simp, grind =]
theorem ofDual_symm_apply (ξ : WeakAlgDual V) (v : V) : ofDual.symm ξ v = ξ v :=
  rfl

@[ext]
theorem ext {ξ η : WeakAlgDual V} (h : ∀ v : V, ξ v = η v) : ξ = η :=
  DFunLike.ext ξ η h

@[simp, grind =]
theorem zero_apply (v : V) : (0 : WeakAlgDual V) v = 0 :=
  rfl

@[simp, grind =]
theorem add_apply (ξ η : WeakAlgDual V) (v : V) : (ξ + η) v = ξ v + η v :=
  rfl

@[simp, grind =]
theorem neg_apply (ξ : WeakAlgDual V) (v : V) : (-ξ) v = -ξ v :=
  rfl

@[simp, grind =]
theorem sub_apply (ξ η : WeakAlgDual V) (v : V) : (ξ - η) v = ξ v - η v :=
  rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (ξ : WeakAlgDual V) (v : V) : (c • ξ) v = c * ξ v :=
  rfl

/-- `WeakAlgDual V` is Hausdorff since linear functionals are separated by evaluation on `V`. -/
instance instT2Space : T2Space (WeakAlgDual V) :=
  (WeakBilin.isEmbedding
    (B := (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ)) Function.injective_id).t2Space

/-- Pointwise evaluation at any vector `v : V` is weak-* continuous on `WeakAlgDual V`. -/
@[fun_prop]
theorem eval_continuous (v : V) : Continuous fun ξ : WeakAlgDual V ↦ ξ v :=
  WeakBilin.eval_continuous (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ) v

/-- A map into `WeakAlgDual V` is continuous whenever every pointwise evaluation is continuous. -/
theorem continuous_of_continuous_eval {α : Type*} [TopologicalSpace α] {g : α → WeakAlgDual V}
    (h : ∀ v : V, Continuous fun a ↦ g a v) : Continuous g :=
  WeakBilin.continuous_of_continuous_eval
    (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ) h

/-- Continuity into `WeakAlgDual V` is equivalent to continuity of all coordinate evaluations. -/
theorem continuous_iff {α : Type*} [TopologicalSpace α] {g : α → WeakAlgDual V} :
    Continuous g ↔ ∀ v : V, Continuous fun a ↦ g a v :=
  ⟨fun hg v ↦ (eval_continuous v).comp hg, continuous_of_continuous_eval⟩

/-- Convergence in `WeakAlgDual V` is equivalent to pointwise convergence at every vector in `V`. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → WeakAlgDual V} {ξ : WeakAlgDual V} :
    Tendsto f l (𝓝 ξ) ↔ ∀ v : V, Tendsto (fun a ↦ f a v) l (𝓝 (ξ v)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto _ Function.injective_id

private lemma range_coeFn_eq :
    range (fun (ξ : WeakAlgDual V) (v : V) ↦ ξ v) =
      {f : V → ℝ | (∀ x y : V, f (x + y) = f x + f y) ∧
        ∀ (c : ℝ) (x : V), f (c • x) = c * f x} := by
  ext f
  refine ⟨?_, fun ⟨hadd, hsmul⟩ ↦ ?_⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨fun x y ↦ map_add ξ x y, fun c x ↦ by simp⟩
  · refine ⟨toDual.symm ⟨⟨f, hadd⟩, fun c x ↦ hsmul c x⟩, ?_⟩
    ext v
    rfl

private lemma isClosed_range_coeFn :
    IsClosed (range (fun (ξ : WeakAlgDual V) (v : V) ↦ ξ v)) := by
  rw [range_coeFn_eq]
  have h₁ : IsClosed {f : V → ℝ | ∀ x y : V, f (x + y) = f x + f y} := by
    have heq : {f : V → ℝ | ∀ x y : V, f (x + y) = f x + f y} =
        ⋂ (x : V) (y : V), {f : V → ℝ | f (x + y) = f x + f y} := by
      ext f; simp
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  have h₂ : IsClosed {f : V → ℝ | ∀ (c : ℝ) (x : V), f (c • x) = c * f x} := by
    have heq : {f : V → ℝ | ∀ (c : ℝ) (x : V), f (c • x) = c * f x} =
        ⋂ (c : ℝ) (x : V), {f : V → ℝ | f (c • x) = c * f x} := by
      ext f; simp
    rw [heq]
    exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x))
  exact h₁.inter h₂

/-- Function coercion embeds `WeakAlgDual V` as a closed subspace of `V → ℝ`. -/
theorem isClosedEmbedding_coeFn :
    Topology.IsClosedEmbedding (fun (ξ : WeakAlgDual V) (v : V) ↦ ξ v) :=
  ⟨WeakBilin.isEmbedding
    (B := (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ)) Function.injective_id,
    isClosed_range_coeFn⟩

/-- Canonical additive-group uniform structure on `WeakAlgDual V` compatible with the weak-*
topology. -/
instance instUniformSpace : UniformSpace (WeakAlgDual V) :=
  IsTopologicalAddGroup.rightUniformSpace (WeakAlgDual V)

/-- `WeakAlgDual V` is a uniform additive group under its weak-* uniformity. -/
instance instIsUniformAddGroup : IsUniformAddGroup (WeakAlgDual V) :=
  isUniformAddGroup_of_addCommGroup

private lemma isUniformInducing_coeFn :
    IsUniformInducing (fun (ξ : WeakAlgDual V) (v : V) ↦ ξ v) where
  comap_uniformity := by
    have hind := (isClosedEmbedding_coeFn (V := V)).isInducing
    simp only [uniformity_eq_comap_nhds_zero, Filter.comap_comap, Function.comp_def,
      hind.nhds_eq_comap]
    rfl

/-- The additive-group uniformity on `WeakAlgDual V` coincides with the uniformity induced from the
product space `V → ℝ` by function evaluation. -/
theorem uniformSpace_eq_comap :
    (inferInstance : UniformSpace (WeakAlgDual V)) =
      UniformSpace.comap (fun (ξ : WeakAlgDual V) (v : V) ↦ ξ v)
        (Pi.uniformSpace fun _ : V ↦ ℝ) :=
  isUniformInducing_coeFn.comap_uniformSpace.symm

/-- `WeakAlgDual V` is uniformly complete under its weak-* uniform structure. -/
instance instCompleteSpace : CompleteSpace (WeakAlgDual V) :=
  isUniformInducing_coeFn.completeSpace isClosed_range_coeFn.isComplete

/-- Weak-* compactness criterion on `WeakAlgDual V`: every weak-* closed, pointwise bounded subset
of `WeakAlgDual V` is compact. -/
theorem isCompact_of_isClosed_of_forall_exists_abs_le {K : Set (WeakAlgDual V)}
    (hclosed : IsClosed K) (hbdd : ∀ u : V, ∃ r : ℝ, ∀ ξ ∈ K, |ξ u| ≤ r) :
    IsCompact K := by
  choose r hr using hbdd
  let coeFn : WeakAlgDual V → (V → ℝ) := fun ξ v ↦ ξ v
  have hbox : IsCompact (univ.pi fun u : V ↦ Icc (-r u) (r u)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : coeFn '' K ⊆ univ.pi fun u : V ↦ Icc (-r u) (r u) := by
    rintro _ ⟨ξ, hξ, rfl⟩ u -
    exact abs_le.mp (hr u ξ hξ)
  have himg_closed : IsClosed (coeFn '' K) :=
    isClosedEmbedding_coeFn.isClosedMap K hclosed
  exact isClosedEmbedding_coeFn.isEmbedding.isCompact_iff.mpr
    (hbox.of_isClosed_subset himg_closed hsub)

/-- Any family in `WeakAlgDual V` that is eventually bounded at every vector along an ultrafilter
`U` converges in the weak-* topology along `U`. -/
theorem exists_tendsto_ultrafilter_of_forall_exists_abs_le {ι : Type*} (U : Ultrafilter ι)
    (f : ι → WeakAlgDual V) (hbdd : ∀ u : V, ∃ r : ℝ, {i : ι | |f i u| ≤ r} ∈ U) :
    ∃ ξ : WeakAlgDual V, Tendsto f U (𝓝 ξ) := by
  have hpt : ∀ u : V, ∃ c : ℝ, Tendsto (fun i ↦ f i u) U (𝓝 c) := by
    intro u
    obtain ⟨r, hr⟩ := hbdd u
    have hmem : Icc (-r) r ∈ Ultrafilter.map (fun i ↦ f i u) U := by
      change {i : ι | f i u ∈ Icc (-r) r} ∈ (U : Filter ι)
      exact Filter.mem_of_superset hr fun i hi ↦ abs_le.mp hi
    obtain ⟨c, _, hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map (fun i ↦ f i u) U) hmem
    exact ⟨c, hc⟩
  choose g hg using hpt
  have hadd : ∀ x y : V, g (x + y) = g x + g y := fun x y ↦ by
    have h₁ : Tendsto (fun i ↦ f i (x + y)) U (𝓝 (g (x + y))) := hg (x + y)
    have h₂ : Tendsto (fun i ↦ f i (x + y)) U (𝓝 (g x + g y)) := by
      simpa only [map_add] using (hg x).add (hg y)
    exact tendsto_nhds_unique h₁ h₂
  have hsmul : ∀ (c : ℝ) (x : V), g (c • x) = c * g x := fun c x ↦ by
    have h₁ : Tendsto (fun i ↦ f i (c • x)) U (𝓝 (g (c • x))) := hg (c • x)
    have h₂ : Tendsto (fun i ↦ f i (c • x)) U (𝓝 (c * g x)) := by
      simpa only [map_smul, smul_eq_mul] using (hg x).const_mul c
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨toDual.symm ⟨⟨g, hadd⟩, fun c x ↦ hsmul c x⟩, ?_⟩
  rw [tendsto_iff]
  exact hg

/-- The continuous linear dual transpose `T* : WeakAlgDual W →L[ℝ] WeakAlgDual V` of a linear map
`T : V →ₗ[ℝ] W`, acting by precomposition `(dualMap T ξ) v = ξ (T v)`. -/
def dualMap (T : V →ₗ[ℝ] W) : WeakAlgDual W →L[ℝ] WeakAlgDual V where
  toLinearMap :=
    { toFun := fun ξ ↦ toDual.symm ((toDual ξ).comp T)
      map_add' := fun ξ η ↦ by ext v; rfl
      map_smul' := fun c ξ ↦ by ext v; rfl }
  cont := continuous_of_continuous_eval fun v ↦ eval_continuous (T v)

/-- Definitional unfolding of `WeakAlgDual.dualMap`. -/
lemma dualMap_def (T : V →ₗ[ℝ] W) (ξ : WeakAlgDual W) :
    dualMap T ξ = toDual.symm ((toDual ξ).comp T) :=
  rfl

@[simp, grind =]
theorem dualMap_apply (T : V →ₗ[ℝ] W) (ξ : WeakAlgDual W) (v : V) :
    dualMap T ξ v = ξ (T v) :=
  rfl

@[simp]
theorem dualMap_id :
    dualMap (LinearMap.id : V →ₗ[ℝ] V) = ContinuousLinearMap.id ℝ (WeakAlgDual V) := by
  ext ξ v
  rfl

@[simp]
theorem dualMap_comp {U : Type*} [AddCommGroup U] [Module ℝ U]
    (T₁ : W →ₗ[ℝ] U) (T₂ : V →ₗ[ℝ] W) :
    dualMap (T₁ ∘ₗ T₂) = (dualMap T₂).comp (dualMap T₁) := by
  ext ξ v
  rfl

@[simp]
theorem dualMap_mul (T₁ T₂ : Module.End ℝ V) :
    dualMap (T₁ * T₂) = (dualMap T₂).comp (dualMap T₁) :=
  dualMap_comp T₁ T₂

end Basic

/-! ### Dual positive cone -/

noncomputable section PartialOrder

variable {V W : Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]
  [AddCommGroup W] [PartialOrder W] [Module ℝ W]

variable (V) in
/-- The pointed cone `(V*)⁺` of positive linear functionals in `WeakAlgDual V`. -/
def positiveCone : _root_.PointedCone ℝ (WeakAlgDual V) where
  carrier := {ξ : WeakAlgDual V | ∀ u : V, 0 ≤ u → 0 ≤ ξ u}
  zero_mem' _ _ := le_rfl
  add_mem' {_ _} hξ hη u hu := add_nonneg (hξ u hu) (hη u hu)
  smul_mem' c {_} hξ u hu := mul_nonneg c.2 (hξ u hu)

variable (V) in
/-- Definitional unfolding of `WeakAlgDual.positiveCone`. -/
lemma positiveCone_def :
    (positiveCone V : Set (WeakAlgDual V)) = {ξ : WeakAlgDual V | ∀ u : V, 0 ≤ u → 0 ≤ ξ u} :=
  rfl

@[simp, grind =]
theorem mem_positiveCone {ξ : WeakAlgDual V} :
    ξ ∈ positiveCone V ↔ ∀ u : V, 0 ≤ u → 0 ≤ ξ u :=
  Iff.rfl

/-- The positive cone `positiveCone V` is weak-* closed in `WeakAlgDual V`. -/
theorem isClosed_positiveCone : IsClosed (positiveCone V : Set (WeakAlgDual V)) := by
  have heq : (positiveCone V : Set (WeakAlgDual V)) =
      ⋂ (u : V) (_ : 0 ≤ u), {ξ : WeakAlgDual V | 0 ≤ ξ u} := by
    ext ξ; simp
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (eval_continuous u)

/-- The dual transpose of a positive linear map preserves the positive cones in `WeakAlgDual`. -/
theorem dualMap_mem_positiveCone (T : V →ₚ[ℝ] W) {ξ : WeakAlgDual W}
    (hξ : ξ ∈ positiveCone W) :
    dualMap T.toLinearMap ξ ∈ positiveCone V :=
  fun u hu ↦ hξ (T u) (T.map_nonneg hu)

/-- The dual transpose of a monotone linear map preserves positive cones in `WeakAlgDual`. -/
theorem dualMap_mem_positiveCone_of_monotone {T : V →ₗ[ℝ] W} (hT : Monotone T)
    {ξ : WeakAlgDual W} (hξ : ξ ∈ positiveCone W) :
    dualMap T ξ ∈ positiveCone V :=
  fun u hu ↦ hξ (T u) (by simpa only [map_zero] using hT hu)

end PartialOrder

noncomputable section OrderedAddCommGroup

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]

/-- Equivalence between the dual positive cone `positiveCone V` and bundled positive linear
functionals `V →ₚ[ℝ] ℝ`. -/
def positiveConeEquiv : positiveCone V ≃ (V →ₚ[ℝ] ℝ) where
  toFun ξ := PositiveLinearMap.mk₀ (toDual ξ.1) ξ.2
  invFun φ := ⟨toDual.symm φ.toLinearMap, fun _ hu ↦ φ.map_nonneg hu⟩
  left_inv ξ := by ext v; rfl
  right_inv φ := by ext v; rfl

@[simp, grind =]
theorem positiveConeEquiv_apply (ξ : positiveCone V) (v : V) :
    positiveConeEquiv ξ v = ξ.1 v :=
  rfl

@[simp, grind =]
theorem coe_positiveConeEquiv_symm_apply (φ : V →ₚ[ℝ] ℝ) (v : V) :
    ((positiveConeEquiv.symm φ : positiveCone V) : WeakAlgDual V) v = φ v :=
  rfl

/-- Every functional in `positiveCone V` is monotone on `V`. -/
theorem mono_of_mem_positiveCone {ξ : WeakAlgDual V} (hξ : ξ ∈ positiveCone V) :
    Monotone ξ := by
  intro u w huw
  have hsub : 0 ≤ ξ (w - u) := hξ (w - u) (sub_nonneg.mpr huw)
  rw [map_sub, sub_nonneg] at hsub
  exact hsub

/-- If `-w ≤ u` and `u ≤ w`, every functional `ξ ∈ positiveCone V` satisfies `|ξ u| ≤ ξ w`. -/
theorem abs_apply_le_of_mem_positiveCone {ξ : WeakAlgDual V} (hξ : ξ ∈ positiveCone V)
    {u w : V} (h₁ : -w ≤ u) (h₂ : u ≤ w) :
    |ξ u| ≤ ξ w :=
  abs_le.mpr ⟨by simpa only [map_neg] using mono_of_mem_positiveCone hξ h₁,
    mono_of_mem_positiveCone hξ h₂⟩

/-- When `V` is order-dominated by finite sums from a nonnegative set `A`, the dual positive cone
`positiveCone V` is salient (`positiveCone V ∩ -positiveCone V = {0}`). -/
theorem eq_zero_of_mem_positiveCone_of_neg_mem {A : Set V}
    (hA_pos : ∀ a ∈ A, 0 ≤ a)
    (hdom : ∀ u : V, ∃ (q : ℕ) (a : Fin q → V),
      (∀ i, a i ∈ A) ∧ -∑ i, a i ≤ u ∧ u ≤ ∑ i, a i)
    {ξ : WeakAlgDual V} (hξ : ξ ∈ positiveCone V) (hneg : -ξ ∈ positiveCone V) :
    ξ = 0 := by
  ext u
  obtain ⟨q, a, haA, hle1, hle2⟩ := hdom u
  have hsum_nonneg : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ hA_pos (a i) (haA i)
  have habs : |ξ u| ≤ ξ (∑ i, a i) := abs_apply_le_of_mem_positiveCone hξ hle1 hle2
  have hnonpos : ξ (∑ i, a i) ≤ 0 := by
    have h0 : 0 ≤ (-ξ) (∑ i, a i) := hneg _ hsum_nonneg
    simpa only [neg_apply, Left.nonneg_neg_iff] using h0
  exact abs_nonpos_iff.mp (habs.trans hnonpos)

end OrderedAddCommGroup

end WeakAlgDual

end Papers.arxiv_2512_10646
