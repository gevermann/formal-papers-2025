module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Venn Diagrams and Regions over $\mathbb{F}_2$

Boolean-ring and $\mathbb{F}_2$-vector space structure on power sets $\mathcal{P}(S)$ via
`AsBoolRing (Set α)`, singleton bases, Venn regions of set collections, the basis-independent
$\mathbb{F}_2$-vector space of formal Venn regions $\mathrm{Venn}(S, \mathcal{V})$ via
`Module.Dual (ZMod 2) V`, coordinate linear equivalences, containment counts, union-intersection
duality, and the $(M^T)^{-1}$ coordinate transformation formula.

## Main declarations

* `instModuleZModTwoAsBoolRing`, `instAlgebraZModTwoAsBoolRing`, `ofBoolRing_smul`,
  `mem_ofBoolRing_sum_iff_odd`, `mem_sum_toBoolRing_iff_odd`, `mem_fin_sum_toBoolRing_iff_odd`.
* `BoolSet.imageLinearMap`, `BoolSet.imageLinearEquiv`, `BoolSet.singletonBasis`,
  `finrank_asBoolRing_set`, `BoolSet.finrank_set_eq_natCard`,
  `BoolSet.singletons_linearIndependent_span_finrank`.
* `vennRegionOfFamily`, `isolatedPoints`, `vennRel`, `vennSetoid`, `vennClass`,
  `vennSetoid_image_eq_of_span_eq`.
* `VennRegion`, `vennRegionOf`, `VennRegion.nonemptyVennRegionEquivQuotient`, `zeroSumCoord`,
  `vennCoord`, `carrier_vennCoord`, `carrier_vennCoord_subset_zeroSumCoord_iff`.
* `ncard_subspace_containing_nonempty_vennRegion`, `ncard_subspace_containing_point`,
  `ncard_vennRegions_toDual_eq_one`, `ncard_nonempty_vennRegions_subset_le`,
  `ofBoolRing_eq_biUnion_vennRegionOf_carrier`, `eq_biInter_ofBoolRing_of_ne_isolatedPoints`,
  `isUnit_det_of_zeroSumCoord_eq_mulVec`, `vennCoord_eq_vennCoord_transpose_inv_mulVec`,
  `vennCoord_add_eq_of_bases`.

## Source correspondence

Formalizes Section 3 of `arXiv:2509.00556v1`:
* `\label{lem:sym-dif}`: `mem_sum_toBoolRing_iff_odd`, `mem_fin_sum_toBoolRing_iff_odd`.
* `\label{symdif-preserved}`: `Set.image_symmDiff` (Mathlib), `BoolSet.imageLinearMap`,
  `BoolSet.imageLinearEquiv`.
* `\label{prop:bases}`: `BoolSet.singletonBasis`, `finrank_asBoolRing_set`,
  `BoolSet.finrank_set_eq_natCard`, `BoolSet.singletons_linearIndependent_span_finrank`.
* Unlabelled Venn definitions/remarks: `vennRegionOfFamily`, `isolatedPoints`,
  `vennRel`, `vennSetoid`, `vennRegionOfFamily_empty`,
  `pairwiseDisjoint_vennRegionOfFamily`, `iUnion_vennRegionOfFamily`,
  `vennRel_range_iff`, `VennRegion`, `VennRegion.carrier`, `VennRegion.ncard`, `vennRegionOf`,
  `VennRegion.carrier_zero`, `VennRegion.nonemptyVennRegionEquivQuotient`, `zeroSumCoord`,
  `ofBoolRing_zeroSumCoord`, `vennCoord`, `carrier_vennCoord`.
* `\label{lem:venn-containment}`: `vennRegionOfFamily_inter_eq_empty_or_subset`,
  `eq_biUnion_vennRegionOfFamily`, `vennClass_inter_eq_empty_or_subset`,
  `eq_biUnion_vennClass`.
* `\label{lem:basis-is-enough}`: `vennSetoid_image_eq_of_span_eq`,
  `vennRel_image_iff_of_span_eq`.
* `\label{prop:venn-in-zero-sum}`: `carrier_vennCoord_subset_zeroSumCoord_iff`.
* `\label{cor:containment-number}`: `ncard_subspace_containing_nonempty_vennRegion`,
  `ncard_subspace_containing_point`, `exists_nonempty_mem_subspace_nonempty_vennRegions_ne`,
  `ncard_vennRegions_toDual_eq_one`, `ncard_nonempty_vennRegions_subset_le`,
  `ncard_nonempty_vennRegions_subset_eq_iff`.
* `\label{prop:intersect-and-union}`: `ofBoolRing_eq_biUnion_vennRegionOf_carrier`,
  `eq_biInter_ofBoolRing_of_ne_isolatedPoints`.
* `\label{thm:venn-transformation-formula}`: `isUnit_det_of_zeroSumCoord_eq_mulVec`,
  `isUnit_det_transpose_of_zeroSumCoord_eq_mulVec`, `vennCoord_eq_vennCoord_transpose_inv_mulVec`.
* `\label{cor:independent-addition}`: `vennCoord_symm_add`, `vennCoord_add_eq_of_bases`.

## Formalization Notes

* Third sentence of `\label{cor:containment-number}` (statement discrepancy between formal and
  nonempty Venn regions): the source states that each nonempty $X \in \mathcal{V}$ contains
  $2^{r-1}$ nonempty Venn regions, while its proof counts coordinate solutions
  $\boldsymbol{a} \in \mathbb{F}_2^r$ to $\boldsymbol{a} \cdot \boldsymbol{b} = 1$, some of which
  may index empty formal Venn regions. On $S = \mathrm{Fin}\, 2$ with $\mathcal{V} = \mathcal{P}(S)$
  ($r = 2$), $X = \{0\} \in \mathcal{V}$ contains $1 \neq 2^{2-1}$ nonempty Venn region
  (`exists_nonempty_mem_subspace_nonempty_vennRegions_ne`). Both the exact formal count $2^{r-1}$
  (`ncard_vennRegions_toDual_eq_one`) and the sharp nonempty bound $\le 2^{r-1}$
  (`ncard_nonempty_vennRegions_subset_le`, `ncard_nonempty_vennRegions_subset_eq_iff`) are proved.
-/

@[expose] public section

namespace Papers.arxiv_2509_00556

open scoped symmDiff

/-! ### Power Sets as Boolean Rings and $\mathbb{F}_2$-Vector Spaces -/

private lemma zmod_two_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private lemma natCast_zmod_two_eq_one_iff_odd (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, Nat.odd_add_one, ← ih]
    rcases zmod_two_eq_zero_or_one (n : ZMod 2) with h | h <;> rw [h] <;> decide

/-- Canonical `ZMod 2`-module structure on `AsBoolRing β` for any Boolean algebra `β`. -/
scoped instance instModuleZModTwoAsBoolRing {β : Type*} [BooleanAlgebra β] :
    Module (ZMod 2) (AsBoolRing β) :=
  AddCommGroup.zmodModule fun x ↦ by rw [two_nsmul, BooleanRing.add_self]
/-- Canonical `ZMod 2`-algebra structure on `AsBoolRing β` for any Boolean algebra `β`. -/
scoped instance instAlgebraZModTwoAsBoolRing {β : Type*} [BooleanAlgebra β] :
    Algebra (ZMod 2) (AsBoolRing β) :=
  ZMod.algebraOfModule 2 (AsBoolRing β)
/-- Finiteness of `AsBoolRing β` inherited from `β`. -/
scoped instance instFiniteAsBoolRing {β : Type*} [Finite β] : Finite (AsBoolRing β) :=
  Finite.of_equiv β toBoolRing
/-- `Fintype` structure on `AsBoolRing β` inherited from `β`. -/
scoped instance instFintypeAsBoolRing {β : Type*} [Fintype β] : Fintype (AsBoolRing β) :=
  Fintype.ofEquiv β toBoolRing

open scoped Papers.arxiv_2509_00556

namespace BoolSet

/-- Point-evaluation `ZMod 2`-linear functional on `AsBoolRing (Set α)`. -/
noncomputable def evalLinearMap {α : Type*} (x : α) : AsBoolRing (Set α) →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun A ↦ by classical exact if x ∈ ofBoolRing A then 1 else 0
      map_zero' := by simp
      map_add' := fun A B ↦ by
        classical rw [ofBoolRing_add]
        by_cases hA : x ∈ ofBoolRing A <;> by_cases hB : x ∈ ofBoolRing B <;>
          simp only [Set.mem_symmDiff, hA, hB, not_true_eq_false, not_false_eq_true, and_self,
            and_false, and_true, or_self, or_false, false_or, ↓reduceIte] <;>
          decide }
theorem evalLinearMap_apply {α : Type*} (x : α) (A : AsBoolRing (Set α))
    [Decidable (x ∈ ofBoolRing A)] : evalLinearMap x A = if x ∈ ofBoolRing A then 1 else 0 := by
  change @ite _ (x ∈ ofBoolRing A) (Classical.propDecidable _) 1 0 = _; congr
@[simp, grind =] theorem evalLinearMap_eq_one_iff {α : Type*} (x : α) (A : AsBoolRing (Set α)) :
    evalLinearMap x A = 1 ↔ x ∈ ofBoolRing A := by classical rw [evalLinearMap_apply]; simp
@[simp, grind =] theorem evalLinearMap_eq_zero_iff {α : Type*} (x : α) (A : AsBoolRing (Set α)) :
    evalLinearMap x A = 0 ↔ x ∉ ofBoolRing A := by classical rw [evalLinearMap_apply]; simp

/-- Pushforward of subsets along an injective map `f : α → β`, bundled as a `ZMod 2`-linear map. -/
def imageLinearMap {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    AsBoolRing (Set α) →ₗ[ZMod 2] AsBoolRing (Set β) :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun A ↦ toBoolRing (f '' ofBoolRing A)
      map_zero' := by rw [ofBoolRing_zero, Set.bot_eq_empty, Set.image_empty, ← Set.bot_eq_empty,
        toBoolRing_bot]
      map_add' := fun A B ↦ by rw [ofBoolRing_add, Set.image_symmDiff hf, toBoolRing_symmDiff] }
theorem imageLinearMap_def {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (A : AsBoolRing (Set α)) : imageLinearMap hf A = toBoolRing (f '' ofBoolRing A) := rfl
@[simp, grind =] theorem imageLinearMap_apply {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (A : AsBoolRing (Set α)) : imageLinearMap hf A = toBoolRing (f '' ofBoolRing A) := rfl

/-- Pushforward of subsets along `g : α ≃ β` as a `ZMod 2`-linear equivalence. -/
def imageLinearEquiv {α β : Type*} (g : α ≃ β) :
    AsBoolRing (Set α) ≃ₗ[ZMod 2] AsBoolRing (Set β) :=
  { imageLinearMap g.injective with
    invFun := imageLinearMap g.symm.injective
    left_inv := fun A ↦ by apply ofBoolRing.injective; simp [Set.image_image]
    right_inv := fun B ↦ by apply ofBoolRing.injective; simp [Set.image_image] }
theorem imageLinearEquiv_def {α β : Type*} (g : α ≃ β) :
    (imageLinearEquiv g).toLinearMap = imageLinearMap g.injective := rfl
@[simp, grind =] theorem imageLinearEquiv_apply {α β : Type*} (g : α ≃ β)
    (A : AsBoolRing (Set α)) : imageLinearEquiv g A = toBoolRing (g '' ofBoolRing A) := rfl
@[simp, grind =] theorem imageLinearEquiv_symm_apply {α β : Type*} (g : α ≃ β)
    (B : AsBoolRing (Set β)) : (imageLinearEquiv g).symm B = toBoolRing (g.symm '' ofBoolRing B) :=
  rfl
@[simp] theorem imageLinearEquiv_refl (α : Type*) :
    imageLinearEquiv (Equiv.refl α) = LinearEquiv.refl (ZMod 2) (AsBoolRing (Set α)) := by
  ext A; simp
theorem imageLinearEquiv_trans {α β γ : Type*} (g₁ : α ≃ β) (g₂ : β ≃ γ) :
    (imageLinearEquiv g₁).trans (imageLinearEquiv g₂) = imageLinearEquiv (g₁.trans g₂) := by
  ext A; simp [Set.image_image]

/-- Canonical `ZMod 2`-linear equivalence between `AsBoolRing (Set α)` and `α → ZMod 2`. -/
noncomputable def indicatorLinearEquiv (α : Type*) : AsBoolRing (Set α) ≃ₗ[ZMod 2] (α → ZMod 2) :=
  { AddMonoidHom.toZModLinearMap 2
      { toFun := fun A x ↦ evalLinearMap x A
        map_zero' := by ext x; simp
        map_add' := fun A B ↦ by ext x; exact map_add (evalLinearMap x) A B } with
    invFun := fun f ↦ toBoolRing {x : α | f x = 1}
    left_inv := fun A ↦ by apply ofBoolRing.injective; ext x; simp
    right_inv := fun f ↦ by
      ext x; change evalLinearMap x (toBoolRing {y : α | f y = 1}) = f x
      rcases zmod_two_eq_zero_or_one (f x) with h0 | h1
      · rw [h0, evalLinearMap_eq_zero_iff]; simp [h0]
      · rw [h1, evalLinearMap_eq_one_iff]; simp [h1] }
@[simp, grind =] theorem indicatorLinearEquiv_apply {α : Type*} (A : AsBoolRing (Set α)) (x : α) :
    indicatorLinearEquiv α A x = evalLinearMap x A := rfl
@[simp, grind =] theorem indicatorLinearEquiv_symm_apply {α : Type*} (f : α → ZMod 2) :
    (indicatorLinearEquiv α).symm f = toBoolRing {x : α | f x = 1} := rfl

/-- Basis of `AsBoolRing (Set α)` over `ZMod 2` consisting of singletons `toBoolRing {x}`. -/
noncomputable def singletonBasis (α : Type*) [Fintype α] :
    Module.Basis α (ZMod 2) (AsBoolRing (Set α)) :=
  Module.Basis.ofRepr
    ((indicatorLinearEquiv α).trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) α).symm)
theorem singletonBasis_def (α : Type*) [Fintype α] : (singletonBasis α).repr =
    (indicatorLinearEquiv α).trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) α).symm := rfl
@[simp, grind =] theorem singletonBasis_apply {α : Type*} [Fintype α] (x : α) :
    singletonBasis α x = toBoolRing ({x} : Set α) := by
  classical apply ofBoolRing.injective; ext y; simp [singletonBasis, Pi.single_apply, eq_comm]
@[simp, grind =] theorem singletonBasis_repr_apply {α : Type*} [Fintype α]
    (A : AsBoolRing (Set α)) (x : α) : (singletonBasis α).repr A x = evalLinearMap x A := rfl

/-- The `ZMod 2`-dimension of `AsBoolRing (Set α)` for `[Finite α]` equals `Nat.card α`. -/
theorem finrank_set_eq_natCard (α : Type*) [Finite α] :
    Module.finrank (ZMod 2) (AsBoolRing (Set α)) = Nat.card α := by
  cases nonempty_fintype α
  rw [Module.finrank_eq_card_basis (singletonBasis α), Nat.card_eq_fintype_card]

/-- On a nonempty finite type `α` of cardinality `k`, the singletons `toBoolRing {x}` form a
linearly independent spanning family and `Module.finrank (ZMod 2) (AsBoolRing (Set α)) = k`. -/
theorem singletons_linearIndependent_span_finrank {α : Type*} [Finite α] [Nonempty α] {k : ℕ}
    (hk : Nat.card α = k) :
    0 < k ∧ LinearIndependent (ZMod 2) (fun x : α ↦ toBoolRing ({x} : Set α)) ∧
      Submodule.span (ZMod 2) (Set.range fun x : α ↦ toBoolRing ({x} : Set α)) = ⊤ ∧
      Module.finrank (ZMod 2) (AsBoolRing (Set α)) = k := by
  cases nonempty_fintype α
  have hfn : (fun x : α ↦ toBoolRing ({x} : Set α)) = ⇑(singletonBasis α) := by
    ext x; exact (singletonBasis_apply x).symm
  refine ⟨hk ▸ Nat.card_pos, by rw [hfn]; exact (singletonBasis α).linearIndependent,
    by rw [hfn]; exact (singletonBasis α).span_eq, (finrank_set_eq_natCard α).trans hk⟩
end BoolSet

/-- The `ZMod 2`-dimension of `AsBoolRing (Set α)` for `[Fintype α]` equals `Fintype.card α`. -/
@[scoped simp] theorem finrank_asBoolRing_set (α : Type*) [Fintype α] :
    Module.finrank (ZMod 2) (AsBoolRing (Set α)) = Fintype.card α :=
  Module.finrank_eq_card_basis (BoolSet.singletonBasis α)

/-- Scalar multiplication by `c : ZMod 2` in `AsBoolRing β` sends `x` to `⊥` at `0` and fixes
`ofBoolRing x` at `1`. -/
@[scoped simp, scoped grind =] theorem ofBoolRing_smul {β : Type*} [BooleanAlgebra β] (c : ZMod 2)
    (x : AsBoolRing β) : ofBoolRing (c • x) = if c = 0 then ⊥ else ofBoolRing x := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

/-- Scalar multiplication by `c : ZMod 2` on `toBoolRing a` vanishes at `0` and fixes it at `1`. -/
theorem smul_toBoolRing {β : Type*} [BooleanAlgebra β] (c : ZMod 2) (a : β) :
    c • toBoolRing a = if c = 0 then 0 else toBoolRing a := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

/-- Membership in a finite sum in `AsBoolRing (Set α)` holds iff the summand count is odd. -/
theorem mem_ofBoolRing_sum_iff_odd {α ι : Type*} (s : Finset ι) (A : ι → AsBoolRing (Set α))
    (x : α) [DecidablePred fun i ↦ x ∈ ofBoolRing (A i)] :
    x ∈ ofBoolRing (∑ i ∈ s, A i) ↔ Odd {i ∈ s | x ∈ ofBoolRing (A i)}.card := by
  have hsum : (∑ i ∈ s, BoolSet.evalLinearMap x (A i)) =
      ({i ∈ s | x ∈ ofBoolRing (A i)}.card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ BoolSet.evalLinearMap_apply x (A i)
  rw [← BoolSet.evalLinearMap_eq_one_iff, map_sum, hsum, natCast_zmod_two_eq_one_iff_odd]

/-- Membership in the symmetric difference over `s` holds iff `x ∈ X i` for oddly many `i ∈ s`. -/
theorem mem_sum_toBoolRing_iff_odd {α ι : Type*} (s : Finset ι) (X : ι → Set α) (x : α)
    [DecidablePred fun i ↦ x ∈ X i] :
    x ∈ ofBoolRing (∑ i ∈ s, toBoolRing (X i)) ↔ Odd {i ∈ s | x ∈ X i}.card := by
  let _ : DecidablePred fun i ↦ x ∈ ofBoolRing (toBoolRing (X i)) := ‹_›
  exact mem_ofBoolRing_sum_iff_odd s (fun i ↦ toBoolRing (X i)) x

/-- Membership in the symmetric difference of `X 0, ..., X (r - 1)` holds iff `x ∈ X i` for oddly
many `i : Fin r`. -/
theorem mem_fin_sum_toBoolRing_iff_odd {α : Type*} {r : ℕ} (X : Fin r → Set α) (x : α)
    [DecidablePred fun i ↦ x ∈ X i] :
    x ∈ ofBoolRing (∑ i : Fin r, toBoolRing (X i)) ↔
      Odd {i ∈ (Finset.univ : Finset (Fin r)) | x ∈ X i}.card :=
  mem_sum_toBoolRing_iff_odd Finset.univ X x

/-! ### Venn Regions of Set Collections, Isolated Points, and $\sim_{\mathcal{U}}$ -/

section Family
variable {α ι : Type*} (X : ι → Set α)

/-- The Venn region of an indexed family `X : ι → Set α` corresponding to `I : Set ι`. -/
def vennRegionOfFamily (I : Set ι) : Set α := (⋂ i ∈ I, X i) ∩ (⋂ i ∈ Iᶜ, (X i)ᶜ)
theorem vennRegionOfFamily_def (I : Set ι) :
    vennRegionOfFamily X I = (⋂ i ∈ I, X i) ∩ (⋂ i ∈ Iᶜ, (X i)ᶜ) := rfl
@[simp, grind =] theorem mem_vennRegionOfFamily (I : Set ι) (x : α) :
    x ∈ vennRegionOfFamily X I ↔ ∀ i : ι, x ∈ X i ↔ i ∈ I := by
  simp only [vennRegionOfFamily, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨fun hx ↦ by_contra fun hi ↦ h₂ i hi hx, h₁ i⟩,
    fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi hx ↦ hi ((h i).mp hx)⟩⟩

end Family

section Collection
variable {α : Type*}

/-- The isolated point set $R_{\varnothing}$ of `U : Set (Set α)`, outside every set in `U`. -/
def isolatedPoints (U : Set (Set α)) : Set α := {x : α | ∀ A ∈ U, x ∉ A}
theorem isolatedPoints_def (U : Set (Set α)) : isolatedPoints U = {x : α | ∀ A ∈ U, x ∉ A} := rfl
@[simp, grind =] theorem mem_isolatedPoints (U : Set (Set α)) (x : α) :
    x ∈ isolatedPoints U ↔ ∀ A ∈ U, x ∉ A := Iff.rfl

/-- The empty-index Venn region `vennRegionOfFamily X ∅` equals `isolatedPoints (Set.range X)`. -/
@[simp] theorem vennRegionOfFamily_empty {ι : Type*} (X : ι → Set α) :
    vennRegionOfFamily X ∅ = isolatedPoints (Set.range X) := by ext x; simp

/-- The Venn equivalence relation $\sim_{\mathcal{U}}$ on `α` with respect to `U : Set (Set α)`. -/
def vennRel (U : Set (Set α)) (x y : α) : Prop := ∀ A ∈ U, x ∈ A ↔ y ∈ A
theorem vennRel_def (U : Set (Set α)) (x y : α) :
    vennRel U x y ↔ ∀ A ∈ U, x ∈ A ↔ y ∈ A := Iff.rfl
theorem vennRel_refl (U : Set (Set α)) (x : α) : vennRel U x x := fun _ _ ↦ Iff.rfl
theorem vennRel_symm {U : Set (Set α)} {x y : α} (h : vennRel U x y) : vennRel U y x :=
  fun A hA ↦ (h A hA).symm
theorem vennRel_trans {U : Set (Set α)} {x y z : α} (h₁ : vennRel U x y) (h₂ : vennRel U y z) :
    vennRel U x z := fun A hA ↦ (h₁ A hA).trans (h₂ A hA)

/-- The setoid on `α` whose equivalence relation is `vennRel U`. -/
def vennSetoid (U : Set (Set α)) : Setoid α :=
  ⟨vennRel U, vennRel_refl U, vennRel_symm, vennRel_trans⟩
theorem vennSetoid_def (U : Set (Set α)) : (vennSetoid U).r = vennRel U := rfl
theorem vennSetoid_rel (U : Set (Set α)) (x y : α) : (vennSetoid U).r x y ↔ vennRel U x y :=
  Iff.rfl

/-- Distinct index sets yield disjoint Venn regions of `X`. -/
theorem pairwiseDisjoint_vennRegionOfFamily {ι : Type*} (X : ι → Set α) :
    Pairwise fun I J : Set ι ↦ Disjoint (vennRegionOfFamily X I) (vennRegionOfFamily X J) :=
  fun I J hIJ ↦ Set.disjoint_left.mpr fun x hxI hxJ ↦ hIJ <| Set.ext fun i ↦ by
    rw [← (mem_vennRegionOfFamily X I x).mp hxI i, ← (mem_vennRegionOfFamily X J x).mp hxJ i]

/-- The Venn regions of any family `X : ι → Set α` cover `Set.univ`. -/
@[simp] theorem iUnion_vennRegionOfFamily {ι : Type*} (X : ι → Set α) :
    (⋃ I : Set ι, vennRegionOfFamily X I) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_vennRegionOfFamily, Set.mem_univ, iff_true]
  exact ⟨{i : ι | x ∈ X i}, fun _ ↦ Iff.rfl⟩

/-- Two points satisfy `vennRel (Set.range X) x y` iff they lie in a common Venn region of `X`. -/
theorem vennRel_range_iff {ι : Type*} (X : ι → Set α) (x y : α) :
    vennRel (Set.range X) x y ↔
      ∃ I : Set ι, x ∈ vennRegionOfFamily X I ∧ y ∈ vennRegionOfFamily X I := by
  refine ⟨fun h ↦ ⟨{i : ι | x ∈ X i}, by simp, ?_⟩, ?_⟩
  · rw [mem_vennRegionOfFamily]; exact fun i ↦ (h (X i) ⟨i, rfl⟩).symm
  · rintro ⟨I, hx, hy⟩ _ ⟨i, rfl⟩
    rw [(mem_vennRegionOfFamily X I x).mp hx i, (mem_vennRegionOfFamily X I y).mp hy i]

/-- Underlying nonempty subset of `α` corresponding to a quotient class of `vennSetoid U`. -/
def vennClass (U : Set (Set α)) (q : Quotient (vennSetoid U)) : Set α :=
  Quotient.mk (vennSetoid U) ⁻¹' {q}
@[simp, grind =] theorem mem_vennClass_mk (U : Set (Set α)) (x y : α) :
    y ∈ vennClass U (Quotient.mk (vennSetoid U) x) ↔ vennRel U x y := by
  simp only [vennClass, Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq]
  exact ⟨vennRel_symm, vennRel_symm⟩

/-- Every equivalence class of `vennSetoid U` is nonempty. -/
theorem vennClass_nonempty (U : Set (Set α)) (q : Quotient (vennSetoid U)) :
    (vennClass U q).Nonempty := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨x, (mem_vennClass_mk U x x).mpr (vennRel_refl U x)⟩

/-- Distinct quotient classes of `vennSetoid U` have disjoint underlying subsets. -/
theorem pairwiseDisjoint_vennClass (U : Set (Set α)) :
    Pairwise fun q₁ q₂ : Quotient (vennSetoid U) ↦ Disjoint (vennClass U q₁) (vennClass U q₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- Every Venn region of `X` either is disjoint from `X i` or is contained in `X i`. -/
theorem vennRegionOfFamily_inter_eq_empty_or_subset {ι : Type*} (X : ι → Set α) (i : ι)
    (I : Set ι) : vennRegionOfFamily X I ∩ X i = ∅ ∨ vennRegionOfFamily X I ⊆ X i := by
  by_cases hi : i ∈ I
  · exact Or.inr fun x hx ↦ ((mem_vennRegionOfFamily X I x).mp hx i).mpr hi
  · left; ext x
    simp only [Set.mem_inter_iff, mem_vennRegionOfFamily, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun hx hxi ↦ hi ((hx i).mp hxi)

/-- Every set `X i` in the family is the union of the Venn regions of `X` that intersect `X i`. -/
theorem eq_biUnion_vennRegionOfFamily {ι : Type*} (X : ι → Set α) (i : ι) :
    X i = ⋃ I ∈ {J : Set ι | (vennRegionOfFamily X J ∩ X i).Nonempty}, vennRegionOfFamily X I := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hxi ↦ ⟨{j : ι | x ∈ X j}, ⟨x, by simp, hxi⟩, by simp⟩,
    fun ⟨I, ⟨y, hyI, hyi⟩, hxI⟩ ↦ ((mem_vennRegionOfFamily X I x).mp hxI i).mpr
      (((mem_vennRegionOfFamily X I y).mp hyI i).mp hyi)⟩

/-- Every `vennSetoid U` class either is disjoint from `A ∈ U` or is contained in `A`. -/
theorem vennClass_inter_eq_empty_or_subset {U : Set (Set α)} {A : Set α} (hA : A ∈ U)
    (q : Quotient (vennSetoid U)) : vennClass U q ∩ A = ∅ ∨ vennClass U q ⊆ A := by
  by_cases hne : (vennClass U q ∩ A).Nonempty
  · right; obtain ⟨x, hxq, hxA⟩ := hne; obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    exact fun y hyq ↦ (vennRel_trans (vennRel_symm ((mem_vennClass_mk U z x).mp hxq))
      ((mem_vennClass_mk U z y).mp hyq) A hA).mp hxA
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Every `A ∈ U` equals the union of the `vennSetoid U` equivalence classes intersecting `A`. -/
theorem eq_biUnion_vennClass {U : Set (Set α)} {A : Set α} (hA : A ∈ U) :
    A = ⋃ q ∈ {q : Quotient (vennSetoid U) | (vennClass U q ∩ A).Nonempty}, vennClass U q := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hxA ↦ ?_, fun ⟨q, hne, hxq⟩ ↦ (vennClass_inter_eq_empty_or_subset hA q).elim
    (fun hemp ↦ False.elim (hne.ne_empty hemp)) fun hsub ↦ hsub hxq⟩
  have hmem : x ∈ vennClass U (Quotient.mk (vennSetoid U) x) :=
    (mem_vennClass_mk U x x).mpr (vennRel_refl U x)
  exact ⟨Quotient.mk (vennSetoid U) x, ⟨x, hmem, hxA⟩, hmem⟩

/-- Spanning subsets determine the same `vennRel` as the full subspace `V`. -/
theorem vennRel_image_iff_of_span_eq {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {U : Set (AsBoolRing (Set α))} (hspan : Submodule.span (ZMod 2) U = V) (x y : α) :
    vennRel (ofBoolRing '' U) x y ↔ vennRel (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) x y := by
  refine ⟨?_, ?_⟩
  · rintro hU _ ⟨B, hBV, rfl⟩
    change B ∈ V at hBV; rw [← hspan] at hBV
    induction hBV using Submodule.span_induction with
    | mem z hz => exact hU (ofBoolRing z) ⟨z, hz, rfl⟩
    | zero => simp
    | add z₁ z₂ _ _ ih₁ ih₂ => simp only [ofBoolRing_add, Set.mem_symmDiff, ih₁, ih₂]
    | smul c z _ ih => by_cases hc : c = 0 <;> simp [hc, ih]
  · rintro hV _ ⟨B, hBU, rfl⟩
    exact hV (ofBoolRing B) ⟨B, hspan ▸ Submodule.subset_span hBU, rfl⟩

/-- If `U` spans `V`, then `vennSetoid (ofBoolRing '' U) = vennSetoid (ofBoolRing '' V)`. -/
theorem vennSetoid_image_eq_of_span_eq {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {U : Set (AsBoolRing (Set α))} (hspan : Submodule.span (ZMod 2) U = V) :
    vennSetoid (ofBoolRing '' U) = vennSetoid (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) :=
  Setoid.ext fun x y ↦ vennRel_image_iff_of_span_eq hspan x y

end Collection

/-! ### Basis-Independent $\mathbb{F}_2$-Vector Space of Formal Venn Regions -/

/-- A formal Venn region of `α` with respect to an $\mathbb{F}_2$-subspace `V` of
`AsBoolRing (Set α)`, modeled canonically via an $\mathbb{F}_2$-linear functional on `V`. -/
@[ext]
structure VennRegion {α : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α))) where
  /-- The underlying $\mathbb{F}_2$-linear functional `V →ₗ[ZMod 2] ZMod 2`. -/
  toDual : Module.Dual (ZMod 2) V

namespace VennRegion

section ModuleStructure
variable {α : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}

/-- The zero formal Venn region. -/
instance instZero : Zero (VennRegion V) := ⟨⟨0⟩⟩
/-- Addition of formal Venn regions via `Module.Dual (ZMod 2) V`. -/
instance instAdd : Add (VennRegion V) := ⟨fun R₁ R₂ ↦ ⟨R₁.toDual + R₂.toDual⟩⟩
/-- Negation of formal Venn regions via `Module.Dual (ZMod 2) V`. -/
instance instNeg : Neg (VennRegion V) := ⟨fun R ↦ ⟨-R.toDual⟩⟩
/-- Subtraction of formal Venn regions via `Module.Dual (ZMod 2) V`. -/
instance instSub : Sub (VennRegion V) := ⟨fun R₁ R₂ ↦ ⟨R₁.toDual - R₂.toDual⟩⟩
/-- Scalar multiplication by `ZMod 2` on formal Venn regions. -/
instance instSMul : SMul (ZMod 2) (VennRegion V) := ⟨fun c R ↦ ⟨c • R.toDual⟩⟩

@[simp, grind =] theorem toDual_zero : (0 : VennRegion V).toDual = 0 := rfl
@[simp, grind =] theorem toDual_add (R₁ R₂ : VennRegion V) :
    (R₁ + R₂).toDual = R₁.toDual + R₂.toDual := rfl
@[simp, grind =] theorem toDual_neg (R : VennRegion V) : (-R).toDual = -R.toDual := rfl
@[simp, grind =] theorem toDual_sub (R₁ R₂ : VennRegion V) :
    (R₁ - R₂).toDual = R₁.toDual - R₂.toDual := rfl
@[simp, grind =] theorem toDual_smul (c : ZMod 2) (R : VennRegion V) :
    (c • R).toDual = c • R.toDual := rfl

/-- Additive commutative group structure on `VennRegion V`. -/
instance instAddCommGroup : AddCommGroup (VennRegion V) :=
  let _ : SMul ℕ (VennRegion V) := ⟨fun n R ↦ ⟨n • R.toDual⟩⟩
  let _ : SMul ℤ (VennRegion V) := ⟨fun z R ↦ ⟨z • R.toDual⟩⟩
  Function.Injective.addCommGroup toDual (fun _ _ ↦ VennRegion.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical `ZMod 2`-vector space structure on `VennRegion V`. -/
instance instModule : Module (ZMod 2) (VennRegion V) :=
  Function.Injective.module (ZMod 2) ⟨⟨toDual, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ VennRegion.ext) (fun _ _ ↦ rfl)

/-- Canonical `ZMod 2`-linear equivalence between `VennRegion V` and `Module.Dual (ZMod 2) V`. -/
def toDualLinearEquiv : VennRegion V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
  { toFun := toDual, invFun := mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
theorem toDualLinearEquiv_def (R : VennRegion V) : toDualLinearEquiv R = R.toDual := rfl
@[simp, grind =] theorem toDualLinearEquiv_apply (R : VennRegion V) :
    toDualLinearEquiv R = R.toDual := rfl
@[simp, grind =] theorem toDualLinearEquiv_symm_apply (φ : Module.Dual (ZMod 2) V) :
    toDualLinearEquiv.symm φ = ⟨φ⟩ := rfl

/-- Finiteness of `VennRegion V` when `V` is finite. -/
instance instFiniteOfFinite [Finite V] : Finite (VennRegion V) :=
  Finite.of_injective (fun R : VennRegion V ↦ (R.toDual : V → ZMod 2)) fun _ _ h ↦
    VennRegion.ext (DFunLike.coe_injective h)
/-- Finite-dimensionality of `VennRegion V` over `ZMod 2` when `V` is finite-dimensional. -/
instance instModuleFinite [Module.Finite (ZMod 2) V] : Module.Finite (ZMod 2) (VennRegion V) :=
  Module.Finite.equiv (toDualLinearEquiv (V := V)).symm
/-- Finiteness of `VennRegion V` when `V` is finite-dimensional over `ZMod 2`. -/
instance instFiniteOfModuleFinite [Module.Finite (ZMod 2) V] : Finite (VennRegion V) := by
  have hV : Finite V :=
    Finite.of_equiv _ (Module.Basis.ofVectorSpace (ZMod 2) V).equivFun.symm.toEquiv
  exact inferInstance
/-- `Fintype` structure on `VennRegion V` transported from `Module.Dual (ZMod 2) V`. -/
instance instFintype [Fintype (Module.Dual (ZMod 2) V)] : Fintype (VennRegion V) :=
  Fintype.ofEquiv (Module.Dual (ZMod 2) V) (toDualLinearEquiv (V := V)).symm.toEquiv

/-- The `ZMod 2`-dimension of `VennRegion V` equals the `ZMod 2`-dimension of `V`. -/
@[simp] theorem finrank_eq :
    Module.finrank (ZMod 2) (VennRegion V) = Module.finrank (ZMod 2) V := by
  rw [(toDualLinearEquiv (V := V)).finrank_eq, Subspace.dual_finrank_eq]

/-- The underlying subset of `α` represented by a formal Venn region `R : VennRegion V`. -/
def carrier (R : VennRegion V) : Set α :=
  {x : α | ∀ A : V, x ∈ ofBoolRing (A : AsBoolRing (Set α)) ↔ R.toDual A = 1}
theorem carrier_def (R : VennRegion V) :
    R.carrier = {x : α | ∀ A : V, x ∈ ofBoolRing (A : AsBoolRing (Set α)) ↔ R.toDual A = 1} := rfl

/-- Cardinality of the underlying subset of a formal Venn region via `Set.ncard`. -/
noncomputable def ncard (R : VennRegion V) : ℕ := R.carrier.ncard
theorem ncard_def (R : VennRegion V) : R.ncard = R.carrier.ncard := rfl

end ModuleStructure
end VennRegion

/-- The formal Venn region containing `x : α`, restricting `BoolSet.evalLinearMap x` to `V`. -/
noncomputable def vennRegionOf {α : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (x : α) : VennRegion V := ⟨(BoolSet.evalLinearMap x).comp V.subtype⟩
theorem vennRegionOf_def {α : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (x : α)
    (A : V) : (vennRegionOf V x).toDual A = BoolSet.evalLinearMap x A := rfl
theorem toDual_vennRegionOf_apply {α : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (x : α) (A : V) [Decidable (x ∈ ofBoolRing (A : AsBoolRing (Set α)))] :
    (vennRegionOf V x).toDual A = if x ∈ ofBoolRing (A : AsBoolRing (Set α)) then 1 else 0 :=
  BoolSet.evalLinearMap_apply x A
@[simp, grind =] theorem toDual_vennRegionOf_eq_one_iff {α : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (x : α) (A : V) :
    (vennRegionOf V x).toDual A = 1 ↔ x ∈ ofBoolRing (A : AsBoolRing (Set α)) :=
  BoolSet.evalLinearMap_eq_one_iff x A
@[simp, grind =] theorem toDual_vennRegionOf_eq_zero_iff {α : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (x : α) (A : V) :
    (vennRegionOf V x).toDual A = 0 ↔ x ∉ ofBoolRing (A : AsBoolRing (Set α)) :=
  BoolSet.evalLinearMap_eq_zero_iff x A

/-- Points `x, y` satisfy `vennRel` on `V` iff `vennRegionOf V x = vennRegionOf V y`. -/
theorem vennRel_iff_vennRegionOf_eq {α : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (x y : α) : vennRel (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) x y ↔
      vennRegionOf V x = vennRegionOf V y := by
  simp only [vennRel_def, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, VennRegion.ext_iff, LinearMap.ext_iff]
  refine ⟨fun h ⟨A, hA⟩ ↦ ?_, fun h A hA ↦ ?_⟩
  · rcases zmod_two_eq_zero_or_one ((vennRegionOf V y).toDual ⟨A, hA⟩) with h0 | h1
    · rw [h0, toDual_vennRegionOf_eq_zero_iff]
      exact mt (h A hA).mp ((toDual_vennRegionOf_eq_zero_iff V y ⟨A, hA⟩).mp h0)
    · rw [h1, toDual_vennRegionOf_eq_one_iff]
      exact (h A hA).mpr ((toDual_vennRegionOf_eq_one_iff V y ⟨A, hA⟩).mp h1)
  · rw [← toDual_vennRegionOf_eq_one_iff V x ⟨A, hA⟩, h ⟨A, hA⟩, toDual_vennRegionOf_eq_one_iff]

namespace VennRegion

section CarrierAndQuotient
variable {α : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}

/-- A point `x` belongs to `R.carrier` if and only if `vennRegionOf V x = R`. -/
@[simp, grind =] theorem mem_carrier_iff {R : VennRegion V} {x : α} :
    x ∈ R.carrier ↔ vennRegionOf V x = R := by
  simp only [carrier, Set.mem_ofPred_eq, VennRegion.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun A ↦ ?_
  rcases zmod_two_eq_zero_or_one (R.toDual A) with h0 | h1
  · rw [h0, toDual_vennRegionOf_eq_zero_iff]; simp
  · rw [h1, toDual_vennRegionOf_eq_one_iff]; simp

/-- Every point `x : α` belongs to `(vennRegionOf V x).carrier`. -/
theorem self_mem_carrier_vennRegionOf (x : α) : x ∈ (vennRegionOf V x).carrier :=
  mem_carrier_iff.mpr rfl
/-- The carrier of `vennRegionOf V x` is always nonempty. -/
theorem carrier_vennRegionOf_nonempty (x : α) : (vennRegionOf V x).carrier.Nonempty :=
  ⟨x, self_mem_carrier_vennRegionOf x⟩

/-- The carrier of `(0 : VennRegion V)` is the isolated point set of `V`. -/
@[simp] theorem carrier_zero :
    (0 : VennRegion V).carrier =
      isolatedPoints (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) := by
  ext x
  simp only [carrier, Set.mem_ofPred_eq, toDual_zero, LinearMap.zero_apply, zero_ne_one, iff_false,
    mem_isolatedPoints, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h A hA ↦ h ⟨A, hA⟩, fun h ⟨A, hA⟩ ↦ h A hA⟩

/-- Distinct formal Venn regions have disjoint underlying subsets. -/
theorem pairwiseDisjoint_carrier :
    Pairwise fun R₁ R₂ : VennRegion V ↦ Disjoint R₁.carrier R₂.carrier :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_carrier_iff.mp h₁).symm.trans (mem_carrier_iff.mp h₂))

/-- The carriers of all formal Venn regions in `VennRegion V` cover `Set.univ`. -/
@[simp] theorem iUnion_carrier : (⋃ R : VennRegion V, R.carrier) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_carrier_iff, Set.mem_univ, iff_true]
  exact ⟨vennRegionOf V x, rfl⟩

/-- Every `A : V` is the union of the carriers of all formal Venn regions with `R.toDual A = 1`. -/
theorem ofBoolRing_eq_biUnion_carrier (A : V) :
    ofBoolRing (A : AsBoolRing (Set α)) = ⋃ R ∈ {R : VennRegion V | R.toDual A = 1}, R.carrier := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_carrier_iff]
  exact ⟨fun hx ↦ ⟨vennRegionOf V x, (toDual_vennRegionOf_eq_one_iff V x A).mpr hx, rfl⟩,
    fun ⟨_, hR1, hEq⟩ ↦ (toDual_vennRegionOf_eq_one_iff V x A).mp (hEq.symm ▸ hR1)⟩

/-- A nonempty formal Venn region is contained in `ofBoolRing A` iff `R.toDual A = 1`. -/
theorem carrier_subset_iff_toDual_eq_one {R : VennRegion V} (hR : R.carrier.Nonempty) (A : V) :
    R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α)) ↔ R.toDual A = 1 := by
  obtain ⟨x, hx⟩ := hR; rw [carrier_def, Set.mem_ofPred_eq] at hx
  refine ⟨fun hsub ↦ (hx A).mp (hsub ?_), fun h1 y hy ↦ ((carrier_def R ▸ hy) A).mpr h1⟩
  rwa [carrier_def]

end CarrierAndQuotient

/-- Bijection between nonempty formal Venn regions of `V` and the quotient by `vennSetoid`. -/
noncomputable def nonemptyVennRegionEquivQuotient {α : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    {R : VennRegion V // R.carrier.Nonempty} ≃
      Quotient (vennSetoid (ofBoolRing '' (V : Set (AsBoolRing (Set α))))) where
  toFun R := Quotient.mk _ R.2.some
  invFun := Quotient.lift (fun x ↦ ⟨vennRegionOf V x, carrier_vennRegionOf_nonempty x⟩)
    fun x y hxy ↦ Subtype.ext ((vennRel_iff_vennRegionOf_eq V x y).mp hxy)
  left_inv R := Subtype.ext (mem_carrier_iff.mp R.2.some_mem)
  right_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound ((vennRel_iff_vennRegionOf_eq V _ x).mpr
      (mem_carrier_iff.mp (carrier_vennRegionOf_nonempty x).some_mem))
theorem nonemptyVennRegionEquivQuotient_def {α : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (R : {R : VennRegion V // R.carrier.Nonempty}) :
    nonemptyVennRegionEquivQuotient V R = Quotient.mk _ R.2.some := rfl
@[simp, grind =] theorem nonemptyVennRegionEquivQuotient_symm_mk {α : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (x : α) :
    ((nonemptyVennRegionEquivQuotient V).symm (Quotient.mk _ x)).1 = vennRegionOf V x := rfl
@[simp, grind =] theorem nonemptyVennRegionEquivQuotient_apply_vennRegionOf {α : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (x : α) :
    nonemptyVennRegionEquivQuotient V ⟨vennRegionOf V x, carrier_vennRegionOf_nonempty x⟩ =
      Quotient.mk _ x :=
  (nonemptyVennRegionEquivQuotient V).symm.injective <| by
    rw [Equiv.symm_apply_apply]; exact Subtype.ext rfl
end VennRegion

/-! ### Coordinate Linear Equivalences $z_{\mathscr{X}}$ and $v_{\mathscr{X}}$ -/

section Coordinates
variable {α : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))} {r : ℕ}

/-- Coordinate linear equivalence $z_{\mathscr{X}} : \mathbb{F}_2^r \simeq_{\mathbb{F}_2} V$ for an
ordered basis `b : Module.Basis (Fin r) (ZMod 2) V`. -/
noncomputable def zeroSumCoord (b : Module.Basis (Fin r) (ZMod 2) V) :
    (Fin r → ZMod 2) ≃ₗ[ZMod 2] V := b.equivFun.symm
theorem zeroSumCoord_def (b : Module.Basis (Fin r) (ZMod 2) V) :
    zeroSumCoord b = b.equivFun.symm := rfl
theorem zeroSumCoord_eq_sum (b : Module.Basis (Fin r) (ZMod 2) V) (a : Fin r → ZMod 2) :
    zeroSumCoord b a = ∑ i : Fin r, a i • b i := b.equivFun_symm_apply a
@[simp, grind =] theorem zeroSumCoord_symm_apply (b : Module.Basis (Fin r) (ZMod 2) V) (x : V)
    (i : Fin r) : (zeroSumCoord b).symm x i = b.equivFun x i := rfl

/-- Under `zeroSumCoord b`, `a : Fin r → ZMod 2` maps to the sum of `b i` over `{i | a i = 1}`. -/
theorem ofBoolRing_zeroSumCoord (b : Module.Basis (Fin r) (ZMod 2) V) (a : Fin r → ZMod 2) :
    ofBoolRing (zeroSumCoord b a : AsBoolRing (Set α)) =
      ofBoolRing (∑ i ∈ Finset.univ.filter (fun i ↦ a i = 1), (b i : AsBoolRing (Set α))) := by
  congr 1; rw [zeroSumCoord_eq_sum, Submodule.coe_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SetLike.val_smul]; rcases zmod_two_eq_zero_or_one (a i) with h | h <;> simp [h]

/-- Coordinate linear equivalence
$v_{\mathscr{X}} : \mathbb{F}_2^r \simeq_{\mathbb{F}_2} \mathrm{Venn}(S, \mathcal{V})$ pairing with
`zeroSumCoord b` via `dotProduct`. -/
noncomputable def vennCoord (b : Module.Basis (Fin r) (ZMod 2) V) :
    (Fin r → ZMod 2) ≃ₗ[ZMod 2] VennRegion V :=
  ((dotProductEquiv (ZMod 2) (Fin r)).trans b.equivFun.dualMap).trans
    VennRegion.toDualLinearEquiv.symm
theorem vennCoord_def (b : Module.Basis (Fin r) (ZMod 2) V) :
    vennCoord b = ((dotProductEquiv (ZMod 2) (Fin r)).trans b.equivFun.dualMap).trans
      VennRegion.toDualLinearEquiv.symm := rfl
@[simp, grind =] theorem toDual_vennCoord_apply (b : Module.Basis (Fin r) (ZMod 2) V)
    (a : Fin r → ZMod 2) (x : V) : (vennCoord b a).toDual x = dotProduct a (b.equivFun x) := rfl
/-- Evaluating `(vennCoord b a).toDual` on `zeroSumCoord b c` yields `dotProduct a c`. -/
@[grind =] theorem toDual_vennCoord_zeroSumCoord (b : Module.Basis (Fin r) (ZMod 2) V)
    (a c : Fin r → ZMod 2) : (vennCoord b a).toDual (zeroSumCoord b c) = dotProduct a c := by
  rw [toDual_vennCoord_apply, zeroSumCoord_def, b.equivFun.apply_symm_apply]
@[simp, grind =] theorem vennCoord_symm_apply (b : Module.Basis (Fin r) (ZMod 2) V)
    (R : VennRegion V) (i : Fin r) : (vennCoord b).symm R i = R.toDual (b i) := by
  have hsingle :
      b.equivFun.symm (LinearMap.single (ZMod 2) (fun _ : Fin r ↦ ZMod 2) i 1) = b i := by
    rw [Module.Basis.equivFun_symm_apply]; simp [LinearMap.single_apply, Pi.single_apply]
  change R.toDual (b.equivFun.symm (LinearMap.single (ZMod 2) _ i 1)) = R.toDual (b i)
  rw [hsingle]

/-- The carrier `(vennCoord b a).carrier` equals `vennRegionOfFamily` of the basis sets on the
support `{i | a i = 1}`. -/
theorem carrier_vennCoord (b : Module.Basis (Fin r) (ZMod 2) V) (a : Fin r → ZMod 2) :
    (vennCoord b a).carrier =
      vennRegionOfFamily (fun i ↦ ofBoolRing (b i : AsBoolRing (Set α))) {i | a i = 1} := by
  ext x
  rw [VennRegion.mem_carrier_iff, ← (vennCoord b).symm_apply_eq, funext_iff,
    mem_vennRegionOfFamily]
  refine forall_congr' fun i ↦ ?_
  rw [vennCoord_symm_apply, Set.mem_ofPred_eq]
  rcases zmod_two_eq_zero_or_one (a i) with h0 | h1
  · rw [h0, toDual_vennRegionOf_eq_zero_iff]; simp [h0]
  · rw [h1, toDual_vennRegionOf_eq_one_iff]; simp [h1]

/-- A nonempty formal Venn region `vennCoord b a` is contained in `ofBoolRing (zeroSumCoord b c)`
if and only if `dotProduct a c = 1`. -/
theorem carrier_vennCoord_subset_zeroSumCoord_iff (b : Module.Basis (Fin r) (ZMod 2) V)
    {a : Fin r → ZMod 2} (c : Fin r → ZMod 2) (ha : (vennCoord b a).carrier.Nonempty) :
    (vennCoord b a).carrier ⊆ ofBoolRing (zeroSumCoord b c : AsBoolRing (Set α)) ↔
      dotProduct a c = 1 := by
  rw [VennRegion.carrier_subset_iff_toDual_eq_one ha, toDual_vennCoord_zeroSumCoord]

end Coordinates

/-! ### Containment Counts, Duality, and Change-of-Basis Transformation -/

private lemma module_finite_of_finite {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Finite M] : Module.Finite (ZMod 2) M := by
  cases nonempty_fintype M
  exact ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩

private lemma ncard_fiber_one_of_ne_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Finite M] {φ : M →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    {v : M | φ v = 1}.ncard = 2 ^ (Module.finrank (ZMod 2) M - 1) := by
  have hex : ∃ v₀ : M, φ v₀ = 1 := by
    by_contra! h; apply hφ; ext v
    exact (zmod_two_eq_zero_or_one (φ v)).elim id fun h1 ↦ False.elim (h v h1)
  obtain ⟨v₀, hv₀⟩ := hex
  have hModFin : Module.Finite (ZMod 2) M := module_finite_of_finite
  let b := Module.Basis.ofVectorSpace (ZMod 2) M
  have hFinIdx : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) M) :=
    Finite.of_injective b b.injective
  cases nonempty_fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) M)
  have hcardM : Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
    have heq := Nat.card_congr b.equivFun.toEquiv
    rw [Nat.card_pi, Nat.card_zmod, Finset.prod_const, Finset.card_univ,
      ← Module.finrank_eq_card_basis b] at heq
    exact heq
  let S₀ : Set M := {v : M | φ v = 0}
  let S₁ : Set M := {v : M | φ v = 1}
  have hbij : S₀.ncard = S₁.ncard :=
    Set.ncard_congr (fun v _ ↦ v + v₀)
      (fun v hv ↦ by change φ (v + v₀) = 1; rw [map_add, hv, hv₀, zero_add])
      (fun _ _ _ _ h ↦ add_right_cancel h) fun w hw ↦
        ⟨w - v₀, by change φ (w - v₀) = 0; rw [map_sub, hw, hv₀, sub_self], sub_add_cancel w v₀⟩
  have hunion : S₀ ∪ S₁ = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]; exact zmod_two_eq_zero_or_one (φ v)
  have hdisj : Disjoint S₀ S₁ :=
    Set.disjoint_left.mpr fun _ hv0 hv1 ↦ zero_ne_one (hv0.symm.trans hv1)
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite S₀) (Set.toFinite S₁)
  rw [hunion, Set.ncard_univ, hcardM, hbij, ← two_mul] at hsum
  have hpos : 1 ≤ Module.finrank (ZMod 2) M := by
    by_contra! hlt; cases nonempty_fintype M
    rw [Nat.lt_one_iff.mp hlt, pow_zero, Nat.card_eq_fintype_card] at hcardM
    have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hcardM.le
    exact zero_ne_one (by rw [← map_zero φ, Subsingleton.elim (0 : M) v₀, hv₀])
  have hpow : 2 ^ Module.finrank (ZMod 2) M = 2 * 2 ^ (Module.finrank (ZMod 2) M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  rw [hpow] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hsum.symm

section ContainmentCounts
variable {α : Type*} [Finite α]

/-- Every nonempty formal Venn region `R` is contained in `0` or `2 ^ (finrank - 1)` sets in `V`. -/
theorem ncard_subspace_containing_nonempty_vennRegion
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) {R : VennRegion V} (hR : R.carrier.Nonempty) :
    {A : V | R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))}.ncard = 0 ∨
      {A : V | R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))}.ncard =
        2 ^ (Module.finrank (ZMod 2) V - 1) := by
  have hset : {A : V | R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))} =
      {A : V | R.toDual A = 1} := Set.ext fun A ↦ VennRegion.carrier_subset_iff_toDual_eq_one hR A
  rw [hset]
  by_cases h0 : R.toDual = 0
  · left; have hemp : {A : V | R.toDual A = 1} = ∅ := by ext A; simp [h0]
    rw [hemp, Set.ncard_empty]
  · exact Or.inr (ncard_fiber_one_of_ne_zero h0)

/-- Every point `x : α` belongs to `0` or `2 ^ (Module.finrank (ZMod 2) V - 1)` sets in `V`. -/
theorem ncard_subspace_containing_point
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) (x : α) :
    {A : V | x ∈ ofBoolRing (A : AsBoolRing (Set α))}.ncard = 0 ∨
      {A : V | x ∈ ofBoolRing (A : AsBoolRing (Set α))}.ncard =
        2 ^ (Module.finrank (ZMod 2) V - 1) := by
  have hset : {A : V | x ∈ ofBoolRing (A : AsBoolRing (Set α))} =
      {A : V | (vennRegionOf V x).carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))} := by
    ext A; simp only [Set.mem_ofPred_eq,
      VennRegion.carrier_subset_iff_toDual_eq_one (VennRegion.carrier_vennRegionOf_nonempty x),
      toDual_vennRegionOf_eq_one_iff]
  rw [hset]
  exact ncard_subspace_containing_nonempty_vennRegion V (VennRegion.carrier_vennRegionOf_nonempty x)

/-- Exact formal Venn region count: for `A ≠ 0` in `V`, `{R | R.toDual A = 1}.ncard` equals
`2 ^ (Module.finrank (ZMod 2) V - 1)`. -/
theorem ncard_vennRegions_toDual_eq_one {V : Submodule (ZMod 2) (AsBoolRing (Set α))} {A : V}
    (hA : A ≠ 0) :
    {R : VennRegion V | R.toDual A = 1}.ncard = 2 ^ (Module.finrank (ZMod 2) V - 1) := by
  have hModFin : Module.Finite (ZMod 2) V := module_finite_of_finite
  let evA : VennRegion V →ₗ[ZMod 2] ZMod 2 :=
    (Module.Dual.eval (ZMod 2) V A).comp VennRegion.toDualLinearEquiv.toLinearMap
  have hevA_ne : evA ≠ 0 := fun h0 ↦ hA <|
    Module.Basis.eval_injective (Module.Basis.ofVectorSpace (ZMod 2) V) <| LinearMap.ext fun φ ↦ by
      have happ : φ A = 0 := DFunLike.congr_fun h0 ⟨φ⟩; simpa using happ
  rw [← VennRegion.finrank_eq (V := V)]; exact ncard_fiber_one_of_ne_zero (φ := evA) hevA_ne

/-- Sharp upper bound on nonempty Venn regions contained in `ofBoolRing A` for `A ≠ 0` in `V`. -/
theorem ncard_nonempty_vennRegions_subset_le {V : Submodule (ZMod 2) (AsBoolRing (Set α))} {A : V}
    (hA : A ≠ 0) :
    {R : VennRegion V | R.carrier.Nonempty ∧
      R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))}.ncard ≤
        2 ^ (Module.finrank (ZMod 2) V - 1) := by
  have hModFin : Module.Finite (ZMod 2) V := module_finite_of_finite
  rw [← ncard_vennRegions_toDual_eq_one hA]
  exact Set.ncard_le_ncard
    (fun R hR ↦ (VennRegion.carrier_subset_iff_toDual_eq_one hR.1 A).mp hR.2) (Set.toFinite _)

/-- Equality in `ncard_nonempty_vennRegions_subset_le` holds iff every formal Venn region with
`R.toDual A = 1` has nonempty carrier. -/
theorem ncard_nonempty_vennRegions_subset_eq_iff {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {A : V} (hA : A ≠ 0) :
    {R : VennRegion V | R.carrier.Nonempty ∧
      R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))}.ncard =
        2 ^ (Module.finrank (ZMod 2) V - 1) ↔
      ∀ R : VennRegion V, R.toDual A = 1 → R.carrier.Nonempty := by
  have hModFin : Module.Finite (ZMod 2) V := module_finite_of_finite
  rw [← ncard_vennRegions_toDual_eq_one hA]
  have hsub : {R : VennRegion V | R.carrier.Nonempty ∧
      R.carrier ⊆ ofBoolRing (A : AsBoolRing (Set α))} ⊆ {R : VennRegion V | R.toDual A = 1} :=
    fun R hR ↦ (VennRegion.carrier_subset_iff_toDual_eq_one hR.1 A).mp hR.2
  refine ⟨fun heq R hR1 ↦ ?_, fun hall ↦ ?_⟩
  · have hseteq := Set.eq_of_subset_of_ncard_le hsub heq.ge (Set.toFinite _)
    have hmem : R ∈ {R : VennRegion V | R.toDual A = 1} := hR1
    rw [← hseteq] at hmem; exact hmem.1
  · rw [Set.Subset.antisymm hsub fun R hR1 ↦
      ⟨hall R hR1, (VennRegion.carrier_subset_iff_toDual_eq_one (hall R hR1) A).mpr hR1⟩]
end ContainmentCounts

/-- An element `A : V` is nonzero iff `ofBoolRing A` is nonempty. -/
theorem ne_zero_iff_ofBoolRing_nonempty {α : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    (A : V) : A ≠ 0 ↔ (ofBoolRing (A : AsBoolRing (Set α))).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ne_eq, ← Subtype.coe_inj, Submodule.coe_zero,
    ← ofBoolRing.injective.eq_iff, ofBoolRing_zero, Set.bot_eq_empty]

/-- Explicit witness on `α = Fin 2` and `V = ⊤` (`finrank = 2`) where `X = toBoolRing {0} ∈ V` is
nonempty yet contains only `1 ≠ 2 ^ (2 - 1)` nonempty Venn region. -/
theorem exists_nonempty_mem_subspace_nonempty_vennRegions_ne :
    let V : Submodule (ZMod 2) (AsBoolRing (Set (Fin 2))) := ⊤
    let X : V := ⟨toBoolRing ({0} : Set (Fin 2)), Submodule.mem_top⟩
    Module.finrank (ZMod 2) V = 2 ∧ (ofBoolRing (X : AsBoolRing (Set (Fin 2)))).Nonempty ∧
      {R : VennRegion V | R.carrier.Nonempty ∧
        R.carrier ⊆ ofBoolRing (X : AsBoolRing (Set (Fin 2)))}.ncard = 1 ∧
      1 ≠ 2 ^ (Module.finrank (ZMod 2) V - 1) := by
  intro V X
  have hfinrank : Module.finrank (ZMod 2) V = 2 := by
    rw [LinearEquiv.finrank_eq Submodule.topEquiv, finrank_asBoolRing_set, Fintype.card_fin]
  have hset : {R : VennRegion V | R.carrier.Nonempty ∧
      R.carrier ⊆ ofBoolRing (X : AsBoolRing (Set (Fin 2)))} = {vennRegionOf V 0} := by
    ext R; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨y, hy⟩, hsub⟩ ↦ ?_, ?_⟩
    · have hy0 : y = 0 := Set.mem_singleton_iff.mp (hsub hy)
      rw [hy0] at hy; exact (VennRegion.mem_carrier_iff.mp hy).symm
    · rintro rfl; refine ⟨VennRegion.carrier_vennRegionOf_nonempty 0, fun y hy ↦ ?_⟩
      have h1 : (vennRegionOf V y).toDual X = 1 := by
        rw [VennRegion.mem_carrier_iff.mp hy, toDual_vennRegionOf_eq_one_iff]
        exact Set.mem_singleton 0
      exact (toDual_vennRegionOf_eq_one_iff V y X).mp h1
  refine ⟨hfinrank, Set.singleton_nonempty 0, by rw [hset, Set.ncard_singleton], ?_⟩
  rw [hfinrank]; decide

section Duality
variable {α : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}

/-- Every `ofBoolRing A` (`A ∈ V`) equals the union of all nonempty Venn regions intersecting it. -/
theorem ofBoolRing_eq_biUnion_vennRegionOf_carrier {A : AsBoolRing (Set α)} (hA : A ∈ V) :
    ofBoolRing A = ⋃ R' ∈ {C : Set α | (∃ y : α, C = (vennRegionOf V y).carrier) ∧
      (C ∩ ofBoolRing A).Nonempty}, R' := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hxA ↦ ⟨(vennRegionOf V x).carrier,
    ⟨⟨x, rfl⟩, ⟨x, VennRegion.self_mem_carrier_vennRegionOf x, hxA⟩⟩,
    VennRegion.self_mem_carrier_vennRegionOf x⟩, ?_⟩
  rintro ⟨_, ⟨⟨y, rfl⟩, ⟨z, hzC, hzA⟩⟩, hxC⟩
  have hy1 : (vennRegionOf V y).toDual ⟨A, hA⟩ = 1 := by
    rw [← VennRegion.mem_carrier_iff.mp hzC, toDual_vennRegionOf_eq_one_iff]; exact hzA
  exact (VennRegion.carrier_subset_iff_toDual_eq_one ⟨z, hzC⟩ ⟨A, hA⟩).mpr hy1 hxC

/-- Every nonempty Venn region `R` distinct from `isolatedPoints` equals the intersection of all
`ofBoolRing A'` (`A' ∈ V`) intersecting `R`. -/
theorem eq_biInter_ofBoolRing_of_ne_isolatedPoints {R : Set α}
    (hR : ∃ y : α, R = (vennRegionOf V y).carrier)
    (hne : R ≠ isolatedPoints (ofBoolRing '' (V : Set (AsBoolRing (Set α))))) :
    R = ⋂ A' ∈ {B : AsBoolRing (Set α) | B ∈ V ∧ (R ∩ ofBoolRing B).Nonempty}, ofBoolRing A' := by
  obtain ⟨y, rfl⟩ := hR
  have hexB₀ : ∃ B₀ ∈ V, y ∈ ofBoolRing B₀ := by
    by_contra! hall; apply hne
    have hv0 : vennRegionOf V y = 0 := by
      ext ⟨B, hB⟩; exact (toDual_vennRegionOf_eq_zero_iff V y ⟨B, hB⟩).mpr (hall B hB)
    rw [hv0, VennRegion.carrier_zero]
  obtain ⟨B₀, hB₀V, hyB₀⟩ := hexB₀; ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
  refine ⟨fun hx B hBV ⟨z, hzR, hzB⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hx1 : (vennRegionOf V x).toDual ⟨B, hBV⟩ = 1 := by
      rw [VennRegion.mem_carrier_iff.mp hx, ← VennRegion.mem_carrier_iff.mp hzR,
        toDual_vennRegionOf_eq_one_iff]; exact hzB
    exact (toDual_vennRegionOf_eq_one_iff V x ⟨B, hBV⟩).mp hx1
  · rw [VennRegion.mem_carrier_iff]; ext ⟨C, hCV⟩
    by_cases hyC : y ∈ ofBoolRing C
    · have hxC := hx C hCV ⟨y, VennRegion.self_mem_carrier_vennRegionOf y, hyC⟩
      rw [(toDual_vennRegionOf_eq_one_iff V x ⟨C, hCV⟩).mpr hxC,
        (toDual_vennRegionOf_eq_one_iff V y ⟨C, hCV⟩).mpr hyC]
    · have hySum : y ∈ ofBoolRing (B₀ + C) := by
        rw [ofBoolRing_add, Set.mem_symmDiff]; exact Or.inl ⟨hyB₀, hyC⟩
      have hxB₀ := hx B₀ hB₀V ⟨y, VennRegion.self_mem_carrier_vennRegionOf y, hyB₀⟩
      have hxSum := hx (B₀ + C) (V.add_mem hB₀V hCV)
        ⟨y, VennRegion.self_mem_carrier_vennRegionOf y, hySum⟩
      rw [ofBoolRing_add, Set.mem_symmDiff] at hxSum
      have hxC : x ∉ ofBoolRing C := hxSum.elim (fun h ↦ h.2) (fun h ↦ False.elim (h.2 hxB₀))
      rw [(toDual_vennRegionOf_eq_zero_iff V x ⟨C, hCV⟩).mpr hxC,
        (toDual_vennRegionOf_eq_zero_iff V y ⟨C, hCV⟩).mpr hyC]
end Duality

section Transformation
variable {α : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))} {r : ℕ}

/-- If `zeroSumCoord bX v = zeroSumCoord bY (M.mulVec v)` for all `v`, then `IsUnit M.det`. -/
theorem isUnit_det_of_zeroSumCoord_eq_mulVec
    (bX bY : Module.Basis (Fin r) (ZMod 2) V) (M : Matrix (Fin r) (Fin r) (ZMod 2))
    (hM : ∀ v : Fin r → ZMod 2, zeroSumCoord bX v = zeroSumCoord bY (M.mulVec v)) :
    IsUnit M.det := by
  let e := (zeroSumCoord bX).trans (zeroSumCoord bY).symm
  have hmul : ∀ v : Fin r → ZMod 2, M.mulVec v = e v := fun v ↦ by
    have hv := congrArg (zeroSumCoord bY).symm (hM v)
    rw [LinearEquiv.symm_apply_apply] at hv; exact hv.symm
  let N : Matrix (Fin r) (Fin r) (ZMod 2) := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
  have hMN : M * N = 1 := by
    ext i j
    have hcol : (M * N).mulVec (Pi.single j 1) = e (e.symm (Pi.single j 1)) := by
      rw [← Matrix.mulVec_mulVec, hmul]
      congr 1; ext k; simp [N, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e.apply_symm_apply] at hcol
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun hcol i
  let _ : Invertible M.det := Matrix.detInvertibleOfRightInverse M N hMN
  exact isUnit_of_invertible M.det

/-- Under `zeroSumCoord bX v = zeroSumCoord bY (M.mulVec v)`, `M.transpose.det` is a unit. -/
theorem isUnit_det_transpose_of_zeroSumCoord_eq_mulVec
    (bX bY : Module.Basis (Fin r) (ZMod 2) V) (M : Matrix (Fin r) (Fin r) (ZMod 2))
    (hM : ∀ v : Fin r → ZMod 2, zeroSumCoord bX v = zeroSumCoord bY (M.mulVec v)) :
    IsUnit M.transpose.det := by
  rw [Matrix.det_transpose]; exact isUnit_det_of_zeroSumCoord_eq_mulVec bX bY M hM

/-- If `zeroSumCoord` transforms by `M`, then `vennCoord` transforms by `(M.transpose)⁻¹`. -/
theorem vennCoord_eq_vennCoord_transpose_inv_mulVec
    (bX bY : Module.Basis (Fin r) (ZMod 2) V) (M : Matrix (Fin r) (Fin r) (ZMod 2))
    (hM : ∀ v : Fin r → ZMod 2, zeroSumCoord bX v = zeroSumCoord bY (M.mulVec v))
    (a : Fin r → ZMod 2) : vennCoord bX a = vennCoord bY ((M.transpose)⁻¹.mulVec a) := by
  have hdet : IsUnit M.transpose.det := isUnit_det_transpose_of_zeroSumCoord_eq_mulVec bX bY M hM
  ext x; obtain ⟨v, rfl⟩ := (zeroSumCoord bX).surjective x
  rw [toDual_vennCoord_zeroSumCoord, hM v, toDual_vennCoord_zeroSumCoord,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Coordinate addition under `vennCoord b` agrees with the canonical addition in `VennRegion V`. -/
@[simp] theorem vennCoord_symm_add (b : Module.Basis (Fin r) (ZMod 2) V) (R₁ R₂ : VennRegion V) :
    vennCoord b ((vennCoord b).symm R₁ + (vennCoord b).symm R₂) = R₁ + R₂ := by
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Addition on `VennRegion V` induced by `vennCoord` is independent of the basis of `V`. -/
theorem vennCoord_add_eq_of_bases (bX bY : Module.Basis (Fin r) (ZMod 2) V)
    (R₁ R₂ : VennRegion V) :
    vennCoord bX ((vennCoord bX).symm R₁ + (vennCoord bX).symm R₂) =
      vennCoord bY ((vennCoord bY).symm R₁ + (vennCoord bY).symm R₂) := by
  rw [vennCoord_symm_add, vennCoord_symm_add]
end Transformation

end Papers.arxiv_2509_00556

end
