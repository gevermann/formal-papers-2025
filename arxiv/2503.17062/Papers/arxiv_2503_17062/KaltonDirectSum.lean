module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17062.Defs

/-!
# Kalton Direct Sums and Topological Independence with Absolute Cauchy Summability

This module develops the topological-group theory of Kalton direct sums from Jan Spěvák's preprint
*"Topologically independent sets in topological groups and vector spaces"* (`arXiv:2503.17062v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsKaltonDirectSum.of_isEmbedding`, `IsKaltonDirectSum.comp_isEmbedding`,
  `isAddKaltonDirectSum_iff_multiplicative`, `IsAddKaltonDirectSum.of_isEmbedding`,
  `IsAddKaltonDirectSum.comp_isEmbedding`: embedding invariance and multiplicative/additive bridges
  for `IsKaltonDirectSum` and `IsAddKaltonDirectSum`.
* `isKaltonDirectSum_of_topologicallyIndependent_of_absolutelyCauchySummable`,
  `topologicallyIndependent_and_absolutelyCauchySummable_of_isKaltonDirectSum`,
  `isKaltonDirectSum_iff_topologicallyIndependent_and_absolutelyCauchySummable`: characterization
  of Kalton direct sums via simultaneous topological independence and absolute Cauchy summability,
  together with additive counterparts
  `isAddKaltonDirectSum_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable`,
  `topologicallyAddIndependent_and_absolutelyCauchyAddSummable_of_isAddKaltonDirectSum`, and
  `isAddKaltonDirectSum_iff_topologicallyAddIndependent_and_absolutelyCauchyAddSummable`.

## Source correspondence

* Kalton map embedding invariance (`main.tex` lines 96–98 of `arXiv:2503.17062v1`):
  `IsKaltonDirectSum.of_isEmbedding`, `IsKaltonDirectSum.comp_isEmbedding`,
  `isAddKaltonDirectSum_iff_multiplicative`, `IsAddKaltonDirectSum.of_isEmbedding`,
  `IsAddKaltonDirectSum.comp_isEmbedding`.
* Theorem 2.1 (`\label{fact:from:DSS}`, `main.tex` lines 148–151 of `arXiv:2503.17062v1`):
  `isKaltonDirectSum_iff_topologicallyIndependent_and_absolutelyCauchySummable` and
  `isAddKaltonDirectSum_iff_topologicallyAddIndependent_and_absolutelyCauchyAddSummable`.

## Formalization Notes

* In Theorem 2.1 of `arXiv:2503.17062v1`, the reverse direction from the
  Kalton direct-sum embedding to topological independence requires excluding the identity element
  (`(1 : G) ∉ A`, resp. `(0 : E) ∉ A`), since `{1}` trivially generates a Kalton direct sum while
  failing `TopologicallyIndependent` (verified by `counterexample_one_singleton_isKaltonDirectSum`
  in `Papers/arxiv_2503_17062/FreeBasis.lean`).
-/

@[expose] public section

open Filter Function Set Topology PaperLib
open scoped BigOperators Pointwise

namespace Papers.arxiv_2503_17062

/-! ### 1. Kalton Direct Sum Bridges and Embedding Invariance -/

section KaltonEmbedding

private noncomputable def tsumMapEquiv {ι : Type*} {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ+ B i) :
    TychonoffDirectSum ι A ≃ₜ+ TychonoffDirectSum ι B :=
  let f : ∀ i, A i →ₜ+ B i := fun i ↦
    { toFun := e i
      map_zero' := map_zero (e i)
      map_add' := map_add (e i)
      continuous_toFun := (e i).continuous_toFun }
  let g : ∀ i, B i →ₜ+ A i := fun i ↦
    { toFun := (e i).symm
      map_zero' := map_zero (e i).symm
      map_add' := map_add (e i).symm
      continuous_toFun := (e i).continuous_invFun }
  { toFun := TychonoffDirectSum.map f
    invFun := TychonoffDirectSum.map g
    left_inv := fun x ↦ by
      ext i
      rw [TychonoffDirectSum.map_apply, TychonoffDirectSum.map_apply]
      exact (e i).left_inv (x i)
    right_inv := fun y ↦ by
      ext i
      rw [TychonoffDirectSum.map_apply, TychonoffDirectSum.map_apply]
      exact (e i).right_inv (y i)
    map_add' := (TychonoffDirectSum.map f).map_add'
    continuous_toFun := (TychonoffDirectSum.map f).continuous_toFun
    continuous_invFun := (TychonoffDirectSum.map g).continuous_toFun }

@[simp]
private theorem tsumMapEquiv_apply {ι : Type*} {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ+ B i) (x : TychonoffDirectSum ι A) (i : ι) :
    tsumMapEquiv e x i = e i (x i) :=
  TychonoffDirectSum.map_apply _ x i

private def mulMonoidHomOfAdd {E F : Type*} [AddCommGroup E] [AddCommGroup F] (φ : E →+ F) :
    Multiplicative E →* Multiplicative F where
  toFun x := Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
  map_one' := map_zero φ
  map_mul' x y := map_add φ (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private theorem mulMonoidHomOfAdd_image_ofAdd {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (φ : E →+ F) (A : Set E) :
    mulMonoidHomOfAdd φ '' (Multiplicative.ofAdd '' A) = Multiplicative.ofAdd '' (φ '' A) := by
  ext x
  simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨φ u, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd u, ⟨u, hu, rfl⟩, rfl⟩

private noncomputable def subtypeAddEquivOfIsEmbedding {G H : Type*} [CommGroup G]
    [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ)
    {a : G} {b : H} (hab : φ a = b) :
    Additive (Subgroup.closure ({a} : Set G)) ≃ₜ+ Additive (Subgroup.closure ({b} : Set H)) :=
  let S : Subgroup G := Subgroup.closure ({a} : Set G)
  let T : Subgroup H := Subgroup.closure ({b} : Set H)
  have hmap : S.map φ = T := by
    rw [MonoidHom.map_closure, Set.image_singleton, hab]
  have hmem : ∀ g ∈ S, φ g ∈ T := fun g hg ↦ hmap ▸ Subgroup.mem_map_of_mem φ hg
  let toAddHom : Additive S →+ Additive T :=
    { toFun := fun x ↦ Additive.ofMul ⟨φ (Additive.toMul x).1, hmem _ (Additive.toMul x).2⟩
      map_zero' := Subtype.ext (map_one φ)
      map_add' := fun x y ↦ Subtype.ext (map_mul φ _ _) }
  have hbij : Function.Bijective toAddHom := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · exact Additive.toMul.injective (Subtype.ext (hφ.injective (congrArg Subtype.val hxy)))
    · have hyT : (Additive.toMul y).1 ∈ S.map φ := hmap.symm ▸ (Additive.toMul y).2
      obtain ⟨g, hg, hwg⟩ := Subgroup.mem_map.mp hyT
      exact ⟨Additive.ofMul ⟨g, hg⟩, Additive.toMul.injective (Subtype.ext hwg)⟩
  let eAlg : Additive S ≃+ Additive T := AddEquiv.ofBijective toAddHom hbij
  have hcont : Continuous eAlg :=
    continuous_ofMul.comp ((hφ.continuous.comp
      (continuous_subtype_val.comp continuous_toMul)).subtype_mk _)
  have hinv : Continuous eAlg.symm := by
    refine continuous_ofMul.comp (IsEmbedding.subtypeVal.continuous_iff.mpr ?_)
    refine hφ.isInducing.continuous_iff.mpr ?_
    change Continuous (φ ∘ (Subtype.val : S → G) ∘ Additive.toMul ∘ eAlg.symm)
    have hcomp : (φ ∘ (Subtype.val : S → G) ∘ Additive.toMul ∘ eAlg.symm) =
        (Subtype.val : T → H) ∘ Additive.toMul := by
      ext y
      exact congrArg (Subtype.val : T → H) (eAlg.apply_symm_apply y)
    rw [hcomp]
    exact continuous_subtype_val.comp continuous_toMul
  { toAddEquiv := eAlg
    continuous_toFun := hcont
    continuous_invFun := hinv }

private noncomputable abbrev idxEquivOfIsEmbedding {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* H) (hφ : Function.Injective φ) (A : Set G) : A ≃ ↥(φ '' A) where
  toFun a := ⟨φ a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun b := ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
  left_inv a :=
    Subtype.ext (hφ (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : φ a.1 ∈ φ '' A)).2)
  right_inv b := Subtype.ext (Classical.choose_spec b.2).2

private noncomputable def domainEquivOfIsEmbedding {G H : Type*} [CommGroup G]
    [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ)
    (A : Set G) :
    TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) ≃ₜ*
      TychonoffMulDirectSum ↥(φ '' A)
        (fun b : ↥(φ '' A) ↦ Subgroup.closure ({(b : H)} : Set H)) :=
  let eIdx := idxEquivOfIsEmbedding φ hφ.injective A
  let step1 := TychonoffDirectSum.congrLeft
    (A := fun a : A ↦ Additive (Subgroup.closure ({(a : G)} : Set G))) eIdx
  let step2 := tsumMapEquiv
    (A := fun b : ↥(φ '' A) ↦ Additive (Subgroup.closure ({((eIdx.symm b : A) : G)} : Set G)))
    (B := fun b : ↥(φ '' A) ↦ Additive (Subgroup.closure ({(b : H)} : Set H)))
    fun b ↦ subtypeAddEquivOfIsEmbedding φ hφ (Classical.choose_spec b.2).2
  let eTotal := step1.trans step2
  { toFun := fun x ↦ ⟨eTotal x.toAdd⟩
    invFun := fun y ↦ ⟨eTotal.symm y.toAdd⟩
    left_inv := fun x ↦ by
      cases x
      exact congrArg TychonoffMulDirectSum.mk (eTotal.left_inv _)
    right_inv := fun y ↦ by
      cases y
      exact congrArg TychonoffMulDirectSum.mk (eTotal.right_inv _)
    map_mul' := fun x y ↦ congrArg TychonoffMulDirectSum.mk (map_add eTotal x.toAdd y.toAdd)
    continuous_toFun := TychonoffMulDirectSum.continuous_iff.mpr fun b ↦
      continuous_toMul.comp ((TychonoffDirectSum.continuous_apply b).comp
        (eTotal.continuous.comp
          (TychonoffDirectSum.continuous_iff.mpr TychonoffMulDirectSum.continuous_apply)))
    continuous_invFun := TychonoffMulDirectSum.continuous_iff.mpr fun a ↦
      continuous_toMul.comp ((TychonoffDirectSum.continuous_apply a).comp
        (eTotal.symm.continuous.comp
          (TychonoffDirectSum.continuous_iff.mpr TychonoffMulDirectSum.continuous_apply))) }

private theorem domainEquivOfIsEmbedding_apply {G H : Type*} [CommGroup G]
    [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ)
    (A : Set G) (x : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)))
    (b : ↥(φ '' A)) :
    ((domainEquivOfIsEmbedding φ hφ A x b : Subgroup.closure ({(b : H)} : Set H)) : H) =
      φ ((x ((idxEquivOfIsEmbedding φ hφ.injective A).symm b) :
        Subgroup.closure ({(((idxEquivOfIsEmbedding φ hφ.injective A).symm b : A) : G)} :
          Set G)) : G) := by
  let eIdx := idxEquivOfIsEmbedding φ hφ.injective A
  change ((Additive.toMul
    ((tsumMapEquiv
      (A := fun c : ↥(φ '' A) ↦ Additive (Subgroup.closure ({((eIdx.symm c : A) : G)} : Set G)))
      (B := fun c : ↥(φ '' A) ↦ Additive (Subgroup.closure ({(c : H)} : Set H)))
      (fun c ↦ subtypeAddEquivOfIsEmbedding φ hφ (Classical.choose_spec c.2).2)
      ((TychonoffDirectSum.congrLeft
        (A := fun a : A ↦ Additive (Subgroup.closure ({(a : G)} : Set G))) eIdx) x.toAdd)) b) :
    Subgroup.closure ({(b : H)} : Set H)) : H) = _
  rw [tsumMapEquiv_apply, TychonoffDirectSum.congrLeft_apply
    (A := fun a : A ↦ Additive (Subgroup.closure ({(a : G)} : Set G)))]
  rfl

private theorem kaltonHom_comp_domainEquivOfIsEmbedding {G H : Type*} [CommGroup G]
    [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ)
    (A : Set G)
    (x : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))) :
    TychonoffMulDirectSum.kaltonHom H (φ '' A) (domainEquivOfIsEmbedding φ hφ A x) =
      φ (TychonoffMulDirectSum.kaltonHom G A x) := by
  classical
  let eIdx := idxEquivOfIsEmbedding φ hφ.injective A
  have hsingle : ∀ (a : A) (y : Subgroup.closure ({(a : G)} : Set G)),
      TychonoffMulDirectSum.kaltonHom H (φ '' A)
        (domainEquivOfIsEmbedding φ hφ A (TychonoffMulDirectSum.single a y)) =
      φ (TychonoffMulDirectSum.kaltonHom G A (TychonoffMulDirectSum.single a y)) := by
    intro a y
    rw [TychonoffMulDirectSum.kaltonHom_single]
    have hy_mem : φ y.1 ∈ Subgroup.closure ({((eIdx a : ↥(φ '' A)) : H)} : Set H) := by
      change φ y.1 ∈ Subgroup.closure ({φ a.1} : Set H)
      rw [← Set.image_singleton, ← MonoidHom.map_closure]
      exact Subgroup.mem_map_of_mem φ y.2
    have hdom : domainEquivOfIsEmbedding φ hφ A (TychonoffMulDirectSum.single a y) =
        TychonoffMulDirectSum.single (eIdx a) ⟨φ y.1, hy_mem⟩ := by
      refine TychonoffMulDirectSum.ext fun b ↦ Subtype.ext ?_
      rw [domainEquivOfIsEmbedding_apply]
      by_cases hb : b = eIdx a
      · subst hb
        rw [eIdx.symm_apply_apply a,
          TychonoffMulDirectSum.single_apply_same, TychonoffMulDirectSum.single_apply_same]
      · have hne : eIdx.symm b ≠ a := fun h ↦
          hb ((eIdx.apply_symm_apply b).symm.trans (congrArg eIdx h))
        rw [TychonoffMulDirectSum.single_apply_ne hne, OneMemClass.coe_one, map_one,
          TychonoffMulDirectSum.single_apply_ne hb, OneMemClass.coe_one]
    rw [hdom, TychonoffMulDirectSum.kaltonHom_single]
  have hprod : x = ∏ a ∈ x.support, TychonoffMulDirectSum.single a (x a) :=
    TychonoffMulDirectSum.eq_prod_support x
  conv_lhs => rw [hprod, map_prod, map_prod]
  conv_rhs => rw [hprod, map_prod, map_prod]
  exact Finset.prod_congr rfl fun a _ ↦ hsingle a (x a)

/-- `IsKaltonDirectSum` is inherited backward along any topological group embedding. -/
theorem IsKaltonDirectSum.of_isEmbedding {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ) {A : Set G}
    (hA : IsKaltonDirectSum H (φ '' A)) : IsKaltonDirectSum G A := by
  let ψ := domainEquivOfIsEmbedding φ hφ A
  have hcomp : φ ∘ TychonoffMulDirectSum.kaltonHom G A =
      TychonoffMulDirectSum.kaltonHom H (φ '' A) ∘ ψ :=
    (funext fun x ↦ kaltonHom_comp_domainEquivOfIsEmbedding φ hφ A x).symm
  have hemb : IsEmbedding (φ ∘ TychonoffMulDirectSum.kaltonHom G A) :=
    hcomp ▸ hA.comp ψ.toHomeomorph.isEmbedding
  have hcont : Continuous (TychonoffMulDirectSum.kaltonHom G A) :=
    hφ.continuous_iff.mpr hemb.continuous
  exact hemb.of_comp hcont hφ.continuous

/-- `IsKaltonDirectSum` is preserved forward along any topological group embedding. -/
theorem IsKaltonDirectSum.comp_isEmbedding {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ) {A : Set G}
    (hA : IsKaltonDirectSum G A) : IsKaltonDirectSum H (φ '' A) := by
  let ψ := domainEquivOfIsEmbedding φ hφ A
  have hcomp : TychonoffMulDirectSum.kaltonHom H (φ '' A) =
      (φ ∘ TychonoffMulDirectSum.kaltonHom G A) ∘ ψ.symm := by
    ext x
    change TychonoffMulDirectSum.kaltonHom H (φ '' A) x =
      φ (TychonoffMulDirectSum.kaltonHom G A (ψ.symm x))
    rw [← kaltonHom_comp_domainEquivOfIsEmbedding φ hφ A (ψ.symm x), ψ.apply_symm_apply]
  rw [isKaltonDirectSum_def, hcomp]
  exact (hφ.comp hA).comp ψ.symm.toHomeomorph.isEmbedding

private theorem ofAdd_mem_closure_singleton {E : Type*} [AddCommGroup E] (a x : E) :
    Multiplicative.ofAdd x ∈ Subgroup.closure ({(Multiplicative.ofAdd a : Multiplicative E)} :
      Set _) ↔ x ∈ AddSubgroup.closure ({a} : Set E) := by
  constructor
  · intro hx
    suffices ∀ y ∈ Subgroup.closure ({(Multiplicative.ofAdd a : Multiplicative E)} : Set _),
        Multiplicative.toAdd y ∈ AddSubgroup.closure ({a} : Set E) from
      this (Multiplicative.ofAdd x) hx
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      have hza : Multiplicative.toAdd z = a := congrArg Multiplicative.toAdd hz
      rw [hza]
      exact AddSubgroup.subset_closure (Set.mem_singleton a)
    | one => exact zero_mem _
    | mul u v _ _ hu hv => exact add_mem hu hv
    | inv u _ hu => exact neg_mem hu
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem u hu =>
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact Subgroup.subset_closure (Set.mem_singleton _)
    | zero => exact one_mem _
    | add u v _ _ hu hv => exact mul_mem hu hv
    | neg u _ hu => exact inv_mem hu

private theorem mem_of_mem_image_ofAdd {E : Type*} {A : Set E}
    {x : Multiplicative E} (hx : x ∈ Multiplicative.ofAdd '' A) :
    Multiplicative.toAdd x ∈ A := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ha

private abbrev addToMulIdxEquiv (E : Type*) (A : Set E) :
    A ≃ ↥(Multiplicative.ofAdd '' A) where
  toFun a := ⟨Multiplicative.ofAdd a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun b := ⟨Multiplicative.toAdd b.1, mem_of_mem_image_ofAdd b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def addToMulFiberEquiv {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (b : Multiplicative E) :
    AddSubgroup.closure ({Multiplicative.toAdd b} : Set E) ≃ₜ+
      Additive (Subgroup.closure ({b} : Set (Multiplicative E))) where
  toFun x := Additive.ofMul ⟨Multiplicative.ofAdd x.1,
    (ofAdd_mem_closure_singleton (Multiplicative.toAdd b) x.1).mpr x.2⟩
  invFun y := ⟨Multiplicative.toAdd (Additive.toMul y).1,
    (ofAdd_mem_closure_singleton (Multiplicative.toAdd b) _).mp (Additive.toMul y).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun :=
    continuous_ofMul.comp ((continuous_ofAdd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    (continuous_toAdd.comp (continuous_subtype_val.comp continuous_toMul)).subtype_mk _

private noncomputable def addToMulKaltonDom {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) :
    TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) ≃ₜ
      TychonoffMulDirectSum ↥(Multiplicative.ofAdd '' A)
        (fun b : ↥(Multiplicative.ofAdd '' A) ↦
          Subgroup.closure ({(b : Multiplicative E)} : Set _)) :=
  let eIdx := addToMulIdxEquiv E A
  let m1 := TychonoffDirectSum.congrLeft
    (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) eIdx
  let m2 := tsumMapEquiv
    (A := fun b : ↥(Multiplicative.ofAdd '' A) ↦
      AddSubgroup.closure ({((eIdx.symm b : A) : E)} : Set E))
    (B := fun b : ↥(Multiplicative.ofAdd '' A) ↦
      Additive (Subgroup.closure ({(b : Multiplicative E)} : Set _)))
    fun b ↦ addToMulFiberEquiv b.1
  let eTotal := m1.trans m2
  { toFun := fun x ↦ ⟨eTotal x⟩
    invFun := fun y ↦ eTotal.symm y.toAdd
    left_inv := fun x ↦ eTotal.left_inv x
    right_inv := fun y ↦ by
      cases y
      exact congrArg TychonoffMulDirectSum.mk (eTotal.right_inv _)
    continuous_toFun := TychonoffMulDirectSum.continuous_iff.mpr fun b ↦
      continuous_toMul.comp ((TychonoffDirectSum.continuous_apply b).comp eTotal.continuous)
    continuous_invFun := eTotal.symm.continuous.comp
      (TychonoffDirectSum.continuous_iff.mpr TychonoffMulDirectSum.continuous_apply) }

private theorem addToMulKaltonDom_apply {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) (x : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)))
    (b : ↥(Multiplicative.ofAdd '' A)) :
    ((addToMulKaltonDom A x b : Subgroup.closure ({(b : Multiplicative E)} : Set _)) :
      Multiplicative E) =
      Multiplicative.ofAdd ((x ((addToMulIdxEquiv E A).symm b) :
        AddSubgroup.closure ({((addToMulIdxEquiv E A).symm b : E)} : Set E)) : E) := by
  let eIdx := addToMulIdxEquiv E A
  change ((Additive.toMul
    ((tsumMapEquiv
      (A := fun c : ↥(Multiplicative.ofAdd '' A) ↦
        AddSubgroup.closure ({((eIdx.symm c : A) : E)} : Set E))
      (B := fun c : ↥(Multiplicative.ofAdd '' A) ↦
        Additive (Subgroup.closure ({(c : Multiplicative E)} : Set _)))
      (fun c ↦ addToMulFiberEquiv c.1)
      ((TychonoffDirectSum.congrLeft
        (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) eIdx) x)) b) :
    Subgroup.closure ({(b : Multiplicative E)} : Set _)) : Multiplicative E) = _
  rw [tsumMapEquiv_apply, TychonoffDirectSum.congrLeft_apply
    (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E))]
  rfl

private theorem kaltonHom_addToMulKaltonDom {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (A : Set E)
    (x : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E))) :
    TychonoffMulDirectSum.kaltonHom (Multiplicative E) (Multiplicative.ofAdd '' A)
        (addToMulKaltonDom A x) =
      Multiplicative.ofAdd (TychonoffDirectSum.kaltonHom E A x) := by
  classical
  let eIdx := addToMulIdxEquiv E A
  have hsingle : ∀ (a : A) (y : AddSubgroup.closure ({(a : E)} : Set E)),
      TychonoffMulDirectSum.kaltonHom (Multiplicative E) (Multiplicative.ofAdd '' A)
        (addToMulKaltonDom A (TychonoffDirectSum.single a y)) =
      Multiplicative.ofAdd (TychonoffDirectSum.kaltonHom E A (TychonoffDirectSum.single a y)) := by
    intro a y
    rw [TychonoffDirectSum.kaltonHom_single]
    have hdom : addToMulKaltonDom A (TychonoffDirectSum.single a y) =
        TychonoffMulDirectSum.single (eIdx a)
          ⟨Multiplicative.ofAdd y.1, (ofAdd_mem_closure_singleton a.1 y.1).mpr y.2⟩ := by
      refine TychonoffMulDirectSum.ext fun b ↦ Subtype.ext ?_
      rw [addToMulKaltonDom_apply]
      by_cases hb : b = eIdx a
      · subst hb
        rw [eIdx.symm_apply_apply a,
          TychonoffDirectSum.single_apply_same, TychonoffMulDirectSum.single_apply_same]
      · have hne : eIdx.symm b ≠ a := fun h ↦
          hb ((eIdx.apply_symm_apply b).symm.trans (congrArg eIdx h))
        rw [TychonoffDirectSum.single_apply_ne hne, ZeroMemClass.coe_zero, ofAdd_zero,
          TychonoffMulDirectSum.single_apply_ne hb, OneMemClass.coe_one]
    rw [hdom, TychonoffMulDirectSum.kaltonHom_single]
  have hzero : addToMulKaltonDom A 0 = 1 := by
    refine TychonoffMulDirectSum.ext fun b ↦ Subtype.ext ?_
    rw [addToMulKaltonDom_apply, TychonoffDirectSum.zero_apply, ZeroMemClass.coe_zero,
      ofAdd_zero, TychonoffMulDirectSum.one_apply, OneMemClass.coe_one]
  have hadd : ∀ u v, addToMulKaltonDom A (u + v) =
      addToMulKaltonDom A u * addToMulKaltonDom A v := by
    intro u v
    refine TychonoffMulDirectSum.ext fun b ↦ Subtype.ext ?_
    rw [addToMulKaltonDom_apply, TychonoffDirectSum.add_apply, AddSubgroup.coe_add,
      ofAdd_add, TychonoffMulDirectSum.mul_apply, Subgroup.coe_mul,
      addToMulKaltonDom_apply, addToMulKaltonDom_apply]
  induction x using TychonoffDirectSum.induction_on with
  | zero => rw [hzero, map_one, map_zero, ofAdd_zero]
  | single a y => exact hsingle a y
  | add u v ihu ihv => rw [hadd, map_mul, ihu, ihv, map_add, ofAdd_add]

/-- Bridge between `IsAddKaltonDirectSum` on `E` and `IsKaltonDirectSum` on `Multiplicative E`. -/
theorem isAddKaltonDirectSum_iff_multiplicative {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] (A : Set E) :
    IsAddKaltonDirectSum E A ↔
      IsKaltonDirectSum (Multiplicative E) (Multiplicative.ofAdd '' A) := by
  let ψ := addToMulKaltonDom A
  have hcomp : Multiplicative.ofAdd ∘ TychonoffDirectSum.kaltonHom E A =
      TychonoffMulDirectSum.kaltonHom (Multiplicative E) (Multiplicative.ofAdd '' A) ∘ ψ :=
    (funext fun x ↦ kaltonHom_addToMulKaltonDom A x).symm
  constructor
  · intro hA
    have hcomp' :
        TychonoffMulDirectSum.kaltonHom (Multiplicative E) (Multiplicative.ofAdd '' A) =
          (Multiplicative.ofAdd ∘ TychonoffDirectSum.kaltonHom E A) ∘ ψ.symm := by
      ext x
      change TychonoffMulDirectSum.kaltonHom (Multiplicative E) (Multiplicative.ofAdd '' A) x =
        Multiplicative.ofAdd (TychonoffDirectSum.kaltonHom E A (ψ.symm x))
      rw [← kaltonHom_addToMulKaltonDom A (ψ.symm x), ψ.apply_symm_apply]
    rw [isKaltonDirectSum_def, hcomp']
    exact (Homeomorph.ofAdd.isEmbedding.comp hA).comp ψ.symm.isEmbedding
  · intro hA
    have hemb : IsEmbedding (Multiplicative.ofAdd ∘ TychonoffDirectSum.kaltonHom E A) :=
      hcomp ▸ hA.comp ψ.isEmbedding
    have hcont : Continuous (TychonoffDirectSum.kaltonHom E A) :=
      Homeomorph.ofAdd.isEmbedding.continuous_iff.mpr hemb.continuous
    exact hemb.of_comp hcont continuous_ofAdd

/-- `IsAddKaltonDirectSum` is inherited backward along any additive topological embedding. -/
theorem IsAddKaltonDirectSum.of_isEmbedding {E F : Type*} [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup F] [TopologicalSpace F] (φ : E →+ F) (hφ : IsEmbedding φ) {A : Set E}
    (hA : IsAddKaltonDirectSum F (φ '' A)) : IsAddKaltonDirectSum E A := by
  rw [isAddKaltonDirectSum_iff_multiplicative] at hA ⊢
  exact IsKaltonDirectSum.of_isEmbedding (mulMonoidHomOfAdd φ) hφ
    (mulMonoidHomOfAdd_image_ofAdd φ A ▸ hA)

/-- `IsAddKaltonDirectSum` is preserved forward along any additive topological embedding. -/
theorem IsAddKaltonDirectSum.comp_isEmbedding {E F : Type*} [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup F] [TopologicalSpace F] (φ : E →+ F) (hφ : IsEmbedding φ) {A : Set E}
    (hA : IsAddKaltonDirectSum E A) : IsAddKaltonDirectSum F (φ '' A) := by
  rw [isAddKaltonDirectSum_iff_multiplicative] at hA ⊢
  exact mulMonoidHomOfAdd_image_ofAdd φ A ▸
    IsKaltonDirectSum.comp_isEmbedding (mulMonoidHomOfAdd φ) hφ hA

end KaltonEmbedding

/-! ### 2. Kalton Direct Sums vs. Topological Independence and Absolute Cauchy Summability -/

section Theorem21

private theorem exists_nhds_one_mul_subset' {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ V₁ ∈ 𝓝 (1 : G), V₁ * V₁ ⊆ V := by
  have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hV)
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre
  obtain ⟨V₁, hV₁, hsub⟩ := hpre
  exact ⟨V₁, hV₁, Set.mul_subset_iff.mpr fun _ ha _ hb ↦ hsub (Set.mk_mem_prod ha hb)⟩

private theorem continuous_finset_prod' {ι G : Type*} [CommMonoid G] [TopologicalSpace G]
    [ContinuousMul G] (s : Finset ι) :
    Continuous (fun g : ι → G ↦ ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun g : ι → G ↦ ∏ i ∈ insert a s, g i) =
        (fun g : ι → G ↦ g a) * (fun g : ι → G ↦ ∏ i ∈ s, g i) :=
      funext fun g ↦ Finset.prod_insert ha
    rw [hfun]
    exact (continuous_apply a).mul ih

private theorem continuous_monoidHom_of_nhds_one {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) (hφ : ∀ W ∈ 𝓝 (1 : H), φ ⁻¹' W ∈ 𝓝 (1 : G)) : Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hx₀ : 𝓝 x₀ = Filter.map (fun y ↦ x₀ * y) (𝓝 (1 : G)) := by
    simpa only [mul_one] using (map_mul_left_nhds x₀ 1).symm
  rw [ContinuousAt, hx₀, Filter.tendsto_map'_iff]
  have hcomp : (φ ∘ fun y ↦ x₀ * y) = fun y ↦ φ x₀ * φ y :=
    funext fun y ↦ map_mul φ x₀ y
  rw [hcomp]
  have hφ1 : Tendsto φ (𝓝 (1 : G)) (𝓝 (1 : H)) := fun W hW ↦ hφ W hW
  simpa only [mul_one] using tendsto_const_nhds.mul hφ1

private theorem isInducing_monoidHom_of_nhds_one {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) (hcont : Continuous φ)
    (hopen : ∀ N ∈ 𝓝 (1 : G), ∃ U ∈ 𝓝 (1 : H), φ ⁻¹' U ⊆ N) : IsInducing φ := by
  refine isInducing_iff_nhds.mpr fun x₀ ↦ le_antisymm
    (Filter.tendsto_iff_comap.mp hcont.continuousAt) ?_
  intro N hN
  have hx₀ : 𝓝 x₀ = Filter.map (fun y ↦ x₀ * y) (𝓝 (1 : G)) := by
    simpa only [mul_one] using (map_mul_left_nhds x₀ 1).symm
  rw [hx₀, Filter.mem_map] at hN
  obtain ⟨U, hU, hUN⟩ := hopen _ hN
  refine Filter.mem_comap.mpr ⟨(fun z : H ↦ (φ x₀)⁻¹ * z) ⁻¹' U,
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU),
    fun y hy ↦ ?_⟩
  have hy1 : φ (x₀⁻¹ * y) ∈ U := by
    rw [map_mul, map_inv]
    exact hy
  have hx0y : x₀⁻¹ * y ∈ (fun t ↦ x₀ * t) ⁻¹' N := hUN hy1
  simpa [mul_inv_cancel_left] using hx0y

/-- If `A` is topologically independent and absolutely Cauchy summable in a Hausdorff commutative
topological group `G`, then `IsKaltonDirectSum G A` holds. -/
theorem isKaltonDirectSum_of_topologicallyIndependent_of_absolutelyCauchySummable
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A : Set G} (hind : TopologicallyIndependent G A) (hacs : AbsolutelyCauchySummable G A) :
    IsKaltonDirectSum G A := by
  classical
  let K := TychonoffMulDirectSum.kaltonHom G A
  have hcont : Continuous K := by
    refine continuous_monoidHom_of_nhds_one K fun V hV ↦ ?_
    obtain ⟨V₁, hV₁, hV₁mul⟩ := exists_nhds_one_mul_subset' hV
    obtain ⟨F, _, hFV₁⟩ := hacs V₁ hV₁
    let F₀ : Finset A := F.preimage Subtype.val Subtype.coe_injective.injOn
    have hprod_cont : Continuous (fun g : A → G ↦ ∏ a ∈ F₀, g a) :=
      continuous_finset_prod' F₀
    have hV₂ : (fun g : A → G ↦ ∏ a ∈ F₀, g a) ⁻¹' V₁ ∈ 𝓝 (1 : A → G) :=
      hprod_cont.continuousAt.preimage_mem_nhds (by simpa using hV₁)
    rw [nhds_pi, Filter.mem_pi] at hV₂
    obtain ⟨I, hIfin, t, ht, htV₁⟩ := hV₂
    let J : Finset A := F₀ ∪ hIfin.toFinset
    let Vsub : ∀ a : A, Set (Subgroup.closure ({(a : G)} : Set G)) :=
      fun a ↦ Subtype.val ⁻¹' t a
    rw [TychonoffMulDirectSum.nhds_one_iff]
    refine ⟨J, Vsub, fun a _ ↦ continuous_subtype_val.continuousAt.preimage_mem_nhds
      (by simpa [Vsub] using ht a), fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, TychonoffMulDirectSum.kaltonHom_eq_prod]
    have hsplit : (∏ a ∈ x.support, (x a : G)) =
        (∏ a ∈ x.support ∩ F₀, (x a : G)) * (∏ a ∈ x.support \ F₀, (x a : G)) :=
      (Finset.prod_inter_mul_prod_sdiff x.support F₀ (fun a : A ↦ (x a : G))).symm
    rw [hsplit]
    refine hV₁mul (Set.mul_mem_mul ?_ ?_)
    · have hg_prod : (∏ a ∈ x.support ∩ F₀, (x a : G)) = ∏ a ∈ F₀, (x a : G) := by
        refine Finset.prod_subset Finset.inter_subset_right fun a _ ha ↦ ?_
        have ha_not : a ∉ x.support := fun has ↦ ha (Finset.mem_inter.mpr ⟨has, ‹_›⟩)
        by_contra hne
        exact ha_not ((TychonoffMulDirectSum.mem_support_iff x a).mpr (Subtype.coe_ne_coe.mp hne))
      rw [hg_prod]
      refine htV₁ fun a haI ↦ hx a (Finset.mem_union_right F₀ (hIfin.mem_toFinset.mpr haI))
    · refine hFV₁ (Subgroup.prod_mem _ fun a ha ↦ ?_)
      have ha_diff : (a.1 : G) ∈ A \ (F : Set G) := by
        rw [Finset.mem_sdiff] at ha
        exact ⟨a.2, fun haF ↦ ha.2 (Finset.mem_preimage.mpr haF)⟩
      exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr ha_diff) (x a).2
  have hinj : Function.Injective K := by
    rw [injective_iff_map_eq_one]
    intro x hx
    ext a₀
    change (x a₀ : G) = 1
    by_contra ha₀
    have hW : ({(x a₀ : G)}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isOpen_compl_singleton.mem_nhds (Ne.symm ha₀)
    obtain ⟨U, hU, hUw⟩ := hind.witness hW
    let B : Finset A := insert a₀ x.support
    have hex_z : ∀ b : B, ∃ z : ℤ, (b.1 : G) ^ z = (x b.1 : G) := fun b ↦
      Subgroup.mem_zpowers_iff.mp ((Subgroup.zpowers_eq_closure (b.1 : G)).symm ▸ (x b.1).2)
    choose z hz using hex_z
    have hprod : (∏ b : B, (b.1 : G) ^ z b) = K x := by
      have hB : (∏ b : B, (b.1 : G) ^ z b) = ∏ b ∈ B, (x b : G) := by
        rw [Finset.univ_eq_attach]
        refine Eq.trans ?_ (Finset.prod_attach B (fun b : A ↦ (x b : G)))
        exact Finset.prod_congr rfl fun b _ ↦ hz b
      rw [hB, TychonoffMulDirectSum.kaltonHom_eq_prod]
      by_cases ha₀_sup : a₀ ∈ x.support
      · have hBeq : B = x.support := Finset.insert_eq_of_mem ha₀_sup
        rw [hBeq]
      · dsimp only [B]
        rw [Finset.prod_insert ha₀_sup]
        have hx1 : (x a₀ : G) = 1 := by
          by_contra hne
          exact ha₀_sup
            ((TychonoffMulDirectSum.mem_support_iff x a₀).mpr (Subtype.coe_ne_coe.mp hne))
        rw [hx1, one_mul]
    have hmemU : (∏ b : B, (b.1 : G) ^ z b) ∈ U := by
      rw [hprod, hx]
      exact mem_of_mem_nhds hU
    have hw := hUw B z hmemU ⟨a₀, Finset.mem_insert_self a₀ x.support⟩
    rw [hz ⟨a₀, Finset.mem_insert_self a₀ x.support⟩] at hw
    exact hw rfl
  have hinducing : IsInducing K := by
    refine isInducing_monoidHom_of_nhds_one K hcont fun N hN ↦ ?_
    rw [TychonoffMulDirectSum.nhds_one_iff] at hN
    obtain ⟨F, V, hV, hFN⟩ := hN
    have hexW : ∀ a : F, ∃ W : Set G, W ∈ 𝓝 (1 : G) ∧ Subtype.val ⁻¹' W ⊆ V a.1 := by
      intro a
      have haV := hV a.1 a.2
      rw [nhds_subtype_eq_comap, OneMemClass.coe_one, Filter.mem_comap] at haV
      exact haV
    choose W hW hWV using hexW
    let Wall : Set G := ⋂ a : F, W a
    have hWall : Wall ∈ 𝓝 (1 : G) := Filter.iInter_mem.mpr hW
    obtain ⟨U, hU, hUw⟩ := hind.witness hWall
    refine ⟨U, hU, fun x hx ↦ hFN fun a haF ↦ hWV ⟨a, haF⟩ ?_⟩
    let B : Finset A := F ∪ x.support
    have hex_z : ∀ b : B, ∃ z : ℤ, (b.1 : G) ^ z = (x b.1 : G) := fun b ↦
      Subgroup.mem_zpowers_iff.mp ((Subgroup.zpowers_eq_closure (b.1 : G)).symm ▸ (x b.1).2)
    choose z hz using hex_z
    have hprod : (∏ b : B, (b.1 : G) ^ z b) = K x := by
      have hB : (∏ b : B, (b.1 : G) ^ z b) = ∏ b ∈ B, (x b : G) := by
        rw [Finset.univ_eq_attach]
        refine Eq.trans ?_ (Finset.prod_attach B (fun b : A ↦ (x b : G)))
        exact Finset.prod_congr rfl fun b _ ↦ hz b
      rw [hB, TychonoffMulDirectSum.kaltonHom_eq_prod]
      have hsub : x.support ⊆ B := Finset.subset_union_right
      rw [← Finset.prod_subset hsub]
      intro b _ hb_not
      by_contra hne
      exact hb_not ((TychonoffMulDirectSum.mem_support_iff x b).mpr (Subtype.coe_ne_coe.mp hne))
    have hmemU : (∏ b : B, (b.1 : G) ^ z b) ∈ U := hprod ▸ hx
    have hw := hUw B z hmemU ⟨a, Finset.mem_union_left x.support haF⟩
    rw [hz ⟨a, Finset.mem_union_left x.support haF⟩] at hw
    exact Set.mem_iInter.mp hw ⟨a, haF⟩
  exact ⟨hinducing, hinj⟩

/-- If `IsKaltonDirectSum G A` holds and `(1 : G) ∉ A`, then `A` is both topologically independent
and absolutely Cauchy summable. -/
theorem topologicallyIndependent_and_absolutelyCauchySummable_of_isKaltonDirectSum
    {G : Type*} [CommGroup G] [TopologicalSpace G]
    {A : Set G} (h1 : (1 : G) ∉ A) (hK : IsKaltonDirectSum G A) :
    TopologicallyIndependent G A ∧ AbsolutelyCauchySummable G A := by
  classical
  let K := TychonoffMulDirectSum.kaltonHom G A
  have hacs : AbsolutelyCauchySummable G A := by
    intro V hV
    have hpre : K ⁻¹' V ∈ 𝓝 (1 : TychonoffMulDirectSum A
        (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))) :=
      hK.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
    rw [TychonoffMulDirectSum.nhds_one_iff] at hpre
    obtain ⟨F₀, Vsub, hVsub, hF₀V⟩ := hpre
    let F : Finset G := F₀.image (Subtype.val : A → G)
    refine ⟨F, ?_, ?_⟩
    · rw [Finset.coe_image]
      exact Set.image_subset_iff.mpr fun a _ ↦ a.2
    · intro y hy
      have hex : ∃ x : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)),
          K x = y ∧ ∀ a ∈ F₀, x a = 1 := by
        induction hy using Subgroup.closure_induction with
        | mem u hu =>
          refine ⟨TychonoffMulDirectSum.single ⟨u, hu.1⟩
            ⟨u, Subgroup.subset_closure (Set.mem_singleton u)⟩,
            TychonoffMulDirectSum.kaltonHom_single G A _ _, fun a haF ↦ ?_⟩
          have hne : (⟨u, hu.1⟩ : A) ≠ a := fun h ↦
            hu.2 (Finset.mem_image.mpr ⟨a, haF, (congrArg Subtype.val h).symm⟩)
          exact TychonoffMulDirectSum.single_apply_ne hne.symm _
        | one => exact ⟨1, map_one K, fun _ _ ↦ rfl⟩
        | mul u v _ _ hu hv =>
          obtain ⟨x₁, rfl, hx₁⟩ := hu
          obtain ⟨x₂, rfl, hx₂⟩ := hv
          exact ⟨x₁ * x₂, map_mul K x₁ x₂, fun a haF ↦ by
            rw [TychonoffMulDirectSum.mul_apply, hx₁ a haF, hx₂ a haF, mul_one]⟩
        | inv u _ hu =>
          obtain ⟨x₁, rfl, hx₁⟩ := hu
          exact ⟨x₁⁻¹, map_inv K x₁, fun a haF ↦ by
            rw [TychonoffMulDirectSum.inv_apply, hx₁ a haF, inv_one]⟩
      obtain ⟨x, rfl, hxF⟩ := hex
      exact hF₀V fun a haF ↦ (hxF a haF).symm ▸ mem_of_mem_nhds (hVsub a haF)
  have hind : TopologicallyIndependent G A := by
    refine ⟨h1, fun W hW ↦ ?_⟩
    obtain ⟨F₀, _, hF₀W⟩ := hacs W hW
    let F : Finset A := F₀.preimage Subtype.val Subtype.coe_injective.injOn
    let Vsub : ∀ a : A, Set (Subgroup.closure ({(a : G)} : Set G)) :=
      fun _ ↦ Subtype.val ⁻¹' W
    let N : Set (TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))) :=
      {x | ∀ a ∈ F, x a ∈ Vsub a}
    have hN_nhds : N ∈ 𝓝 (1 : TychonoffMulDirectSum A
        (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))) := by
      rw [TychonoffMulDirectSum.nhds_one_iff]
      refine ⟨F, Vsub, fun a _ ↦
        continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa [Vsub] using hW),
        fun _ hx ↦ hx⟩
    rw [hK.isInducing.nhds_eq_comap, map_one, Filter.mem_comap] at hN_nhds
    obtain ⟨U, hU, hUN⟩ := hN_nhds
    refine ⟨U, hU, fun B z hz b ↦ ?_⟩
    let x : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) :=
      ∏ a : B, TychonoffMulDirectSum.single a.1
        ⟨(a.1 : G) ^ z a, Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) (z a)⟩
    have hKx : K x = ∏ a : B, (a.1 : G) ^ z a := by
      dsimp only [K, x]
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      exact TychonoffMulDirectSum.kaltonHom_single G A _ _
    have hxN : x ∈ N := hUN (by rw [Set.mem_preimage, hKx]; exact hz)
    by_cases hbF : b.1 ∈ F
    · have hxb : (x b.1 : G) = (b.1 : G) ^ z b := by
        dsimp only [x]
        rw [TychonoffMulDirectSum.prod_apply, Finset.prod_eq_single b]
        · rw [TychonoffMulDirectSum.single_apply_same]
        · intro a _ hab
          rw [TychonoffMulDirectSum.single_apply_ne (Subtype.coe_injective.ne (Ne.symm hab))]
        · intro hb_not
          exact absurd (Finset.mem_univ b) hb_not
      have hWmem := hxN b.1 hbF
      rw [Set.mem_preimage, hxb] at hWmem
      exact hWmem
    · have hb_diff : (b.1 : G) ∈ A \ (F₀ : Set G) :=
        ⟨b.1.2, fun hbF₀ ↦ hbF (Finset.mem_preimage.mpr hbF₀)⟩
      exact hF₀W (Subgroup.zpow_mem _ (Subgroup.subset_closure hb_diff) (z b))
  exact ⟨hind, hacs⟩

/-- In a Hausdorff commutative topological group `G`, a set `A` with `(1 : G) ∉ A` is
simultaneously topologically independent and absolutely Cauchy summable if and only if
`IsKaltonDirectSum G A` holds. -/
theorem isKaltonDirectSum_iff_topologicallyIndependent_and_absolutelyCauchySummable
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A : Set G} (h1 : (1 : G) ∉ A) :
    IsKaltonDirectSum G A ↔ TopologicallyIndependent G A ∧ AbsolutelyCauchySummable G A :=
  ⟨topologicallyIndependent_and_absolutelyCauchySummable_of_isKaltonDirectSum h1,
    fun ⟨hind, hacs⟩ ↦ isKaltonDirectSum_of_topologicallyIndependent_of_absolutelyCauchySummable
      hind hacs⟩

/-- If `A` is additively topologically independent and additively absolutely Cauchy summable in a
Hausdorff commutative additive topological group `E`, then `IsAddKaltonDirectSum E A` holds. -/
theorem isAddKaltonDirectSum_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    {A : Set E} (hind : TopologicallyAddIndependent E A)
    (hacs : AbsolutelyCauchyAddSummable E A) : IsAddKaltonDirectSum E A := by
  let _ : T2Space (Multiplicative E) := inferInstanceAs (T2Space E)
  rw [isAddKaltonDirectSum_iff_multiplicative]
  exact isKaltonDirectSum_of_topologicallyIndependent_of_absolutelyCauchySummable
    ((topologicallyAddIndependent_iff_multiplicative A).mp hind)
    ((absolutelyCauchyAddSummable_iff_multiplicative A).mp hacs)

/-- If `IsAddKaltonDirectSum E A` holds and `(0 : E) ∉ A`, then `A` is additively topologically
independent and additively absolutely Cauchy summable. -/
theorem topologicallyAddIndependent_and_absolutelyCauchyAddSummable_of_isAddKaltonDirectSum
    {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {A : Set E} (h0 : (0 : E) ∉ A) (hK : IsAddKaltonDirectSum E A) :
    TopologicallyAddIndependent E A ∧ AbsolutelyCauchyAddSummable E A := by
  have h1 : (1 : Multiplicative E) ∉ Multiplicative.ofAdd '' A := by
    rintro ⟨a, ha, ha1⟩
    exact h0 (ha1 ▸ ha)
  have hmul := topologicallyIndependent_and_absolutelyCauchySummable_of_isKaltonDirectSum h1
    ((isAddKaltonDirectSum_iff_multiplicative A).mp hK)
  exact ⟨(topologicallyAddIndependent_iff_multiplicative A).mpr hmul.1,
    (absolutelyCauchyAddSummable_iff_multiplicative A).mpr hmul.2⟩

/-- In a Hausdorff commutative additive topological group `E`, a set `A` with `(0 : E) ∉ A` is
simultaneously additively topologically independent and additively absolutely Cauchy summable if
and only if `IsAddKaltonDirectSum E A` holds. -/
theorem isAddKaltonDirectSum_iff_topologicallyAddIndependent_and_absolutelyCauchyAddSummable
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    {A : Set E} (h0 : (0 : E) ∉ A) :
    IsAddKaltonDirectSum E A ↔
      TopologicallyAddIndependent E A ∧ AbsolutelyCauchyAddSummable E A :=
  ⟨topologicallyAddIndependent_and_absolutelyCauchyAddSummable_of_isAddKaltonDirectSum h0,
    fun ⟨hind, hacs⟩ ↦
      isAddKaltonDirectSum_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable hind hacs⟩

end Theorem21

end Papers.arxiv_2503_17062
