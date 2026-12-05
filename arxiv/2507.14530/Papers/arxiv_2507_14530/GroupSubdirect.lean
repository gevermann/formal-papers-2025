module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Sign

/-!
# Subdirect Products of Groups

Formalization of subdirect (fibered) products of groups from Yanga Bavuma, Francesco G. Russo, and
Stefano Spessato, *On the subdirect product of graph bundles* (`arXiv:2507.14530`,
`main.tex`, Section 5.1, lines 1285–1326), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Subdirect / fibered products**:
  - `fiberedProduct`, `mem_fiberedProduct_iff`, `fiberedProductFst`, `fiberedProductSnd`,
    `fiberedProductProj`, `fiberedProductProj_eq_comp_snd`.
  - `surjective_fiberedProductFst`, `surjective_fiberedProductSnd`,
    `surjective_fiberedProductProj`.
  - `ker_fiberedProductFst_eq_inf`, `kerFiberedProductFstMulEquiv`,
    `ker_fiberedProductSnd_eq_inf`, `kerFiberedProductSndMulEquiv`.
  - `fiberedProductKerProd`, `normal_fiberedProductKerProd`,
    `sup_ker_fiberedProductFst_snd_eq`, `coe_ker_fiberedProductFst_mul_ker_fiberedProductSnd`,
    `sup_ker_fiberedProductFst_snd_eq_fiberedProductKerProd`,
    `ker_fiberedProductProj_eq_prod`, `quotientFiberedProductKerProdMulEquiv`.
  - Bridges to canonical `PaperLib` carriers: `fiberedProduct_eq_goursatSubgroup`,
    `isSubdirectEmbedding_fiberedProduct`.
  - Non-abelian witness: `exists_nonabelian_fiberedProduct_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`, lines 1285–1326):
-  (lines 1288–1314): `fiberedProduct`, projections
  `fiberedProductFst`/`fiberedProductSnd`/`fiberedProductProj`, kernel isomorphisms, kernel
  product identity, and `quotientFiberedProductKerProdMulEquiv` (stated at natural generality
  without requiring finiteness).
-  (lines 1316–1326): `fiberedProduct`, bridged to
  `QuotientGroup.goursatSubgroup` and `MonoidHom.IsSubdirectEmbedding`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2507_14530

section FiberedProduct

universe u v

variable {A B C : Type*} [Group A] [Group B] [Group C]

/-- The fibered product (subdirect product when both homomorphisms are surjective) of `A` and `B`
over `C` along `εA : A →* C` and `εB : B →* C`. -/
def fiberedProduct (εA : A →* C) (εB : B →* C) : Subgroup (A × B) where
  carrier := {p : A × B | εA p.1 = εB p.2}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by simp_all
  inv_mem' {p} hp := by simp_all

/-- Definitional unfolding of `fiberedProduct` as a set. -/
theorem coe_fiberedProduct (εA : A →* C) (εB : B →* C) :
    (fiberedProduct εA εB : Set (A × B)) = {p : A × B | εA p.1 = εB p.2} :=
  rfl

@[simp, grind =]
theorem mem_fiberedProduct_iff {εA : A →* C} {εB : B →* C} {p : A × B} :
    p ∈ fiberedProduct εA εB ↔ εA p.1 = εB p.2 :=
  Iff.rfl

/-- Canonical projection from `fiberedProduct εA εB` onto the first factor `A`. -/
def fiberedProductFst (εA : A →* C) (εB : B →* C) : fiberedProduct εA εB →* A :=
  (MonoidHom.fst A B).comp (fiberedProduct εA εB).subtype

/-- Definitional unfolding of `fiberedProductFst`. -/
theorem fiberedProductFst_def (εA : A →* C) (εB : B →* C) :
    fiberedProductFst εA εB = (MonoidHom.fst A B).comp (fiberedProduct εA εB).subtype :=
  rfl

@[simp, grind =]
theorem fiberedProductFst_apply {εA : A →* C} {εB : B →* C} (x : fiberedProduct εA εB) :
    fiberedProductFst εA εB x = x.1.1 :=
  rfl

/-- Canonical projection from `fiberedProduct εA εB` onto the second factor `B`. -/
def fiberedProductSnd (εA : A →* C) (εB : B →* C) : fiberedProduct εA εB →* B :=
  (MonoidHom.snd A B).comp (fiberedProduct εA εB).subtype

/-- Definitional unfolding of `fiberedProductSnd`. -/
theorem fiberedProductSnd_def (εA : A →* C) (εB : B →* C) :
    fiberedProductSnd εA εB = (MonoidHom.snd A B).comp (fiberedProduct εA εB).subtype :=
  rfl

@[simp, grind =]
theorem fiberedProductSnd_apply {εA : A →* C} {εB : B →* C} (x : fiberedProduct εA εB) :
    fiberedProductSnd εA εB x = x.1.2 :=
  rfl

/-- Canonical diagonal homomorphism `fiberedProduct εA εB →* C` factoring through both factors. -/
def fiberedProductProj (εA : A →* C) (εB : B →* C) : fiberedProduct εA εB →* C :=
  εA.comp (fiberedProductFst εA εB)

/-- Definitional unfolding of `fiberedProductProj`. -/
theorem fiberedProductProj_def (εA : A →* C) (εB : B →* C) :
    fiberedProductProj εA εB = εA.comp (fiberedProductFst εA εB) :=
  rfl

@[simp, grind =]
theorem fiberedProductProj_apply {εA : A →* C} {εB : B →* C} (x : fiberedProduct εA εB) :
    fiberedProductProj εA εB x = εA x.1.1 :=
  rfl

/-- The diagonal map `fiberedProductProj εA εB` also factors through `εB` and
`fiberedProductSnd`. -/
theorem fiberedProductProj_eq_comp_snd (εA : A →* C) (εB : B →* C) :
    fiberedProductProj εA εB = εB.comp (fiberedProductSnd εA εB) :=
  MonoidHom.ext fun x ↦ x.2

/-- `fiberedProductFst εA εB` is surjective whenever `εB` is surjective. -/
theorem surjective_fiberedProductFst {εA : A →* C} {εB : B →* C}
    (hB : Function.Surjective εB) : Function.Surjective (fiberedProductFst εA εB) := by
  intro a
  obtain ⟨b, hb⟩ := hB (εA a)
  exact ⟨⟨(a, b), hb.symm⟩, rfl⟩

/-- `fiberedProductSnd εA εB` is surjective whenever `εA` is surjective. -/
theorem surjective_fiberedProductSnd {εA : A →* C} {εB : B →* C}
    (hA : Function.Surjective εA) : Function.Surjective (fiberedProductSnd εA εB) := by
  intro b
  obtain ⟨a, ha⟩ := hA (εB b)
  exact ⟨⟨(a, b), ha⟩, rfl⟩

/-- `fiberedProductProj εA εB` is surjective whenever both `εA` and `εB` are surjective. -/
theorem surjective_fiberedProductProj {εA : A →* C} {εB : B →* C}
    (hA : Function.Surjective εA) (hB : Function.Surjective εB) :
    Function.Surjective (fiberedProductProj εA εB) := by
  rw [fiberedProductProj_def, MonoidHom.coe_comp]
  exact hA.comp (surjective_fiberedProductFst hB)

/-- Inside `A × B`, the embedded kernel of `fiberedProductFst εA εB` equals
`fiberedProduct εA εB ⊓ (⊥ : Subgroup A).prod ⊤`. -/
theorem ker_fiberedProductFst_eq_inf (εA : A →* C) (εB : B →* C) :
    (fiberedProductFst εA εB).ker.map (fiberedProduct εA εB).subtype =
      fiberedProduct εA εB ⊓ (⊥ : Subgroup A).prod ⊤ := by
  ext ⟨a, b⟩
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, fiberedProductFst_apply, Subgroup.coe_subtype,
    Subgroup.mem_inf, mem_fiberedProduct_iff, Subgroup.mem_prod, Subgroup.mem_bot,
    Subgroup.mem_top, and_true]
  constructor
  · rintro ⟨⟨⟨a', b'⟩, hab⟩, ha', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨hab, ha'⟩
  · rintro ⟨hab, rfl⟩
    exact ⟨⟨(1, b), hab⟩, rfl, rfl⟩

private theorem ker_fiberedProductFst_map_eq_bot_prod (εA : A →* C) (εB : B →* C) :
    (fiberedProductFst εA εB).ker.map (fiberedProduct εA εB).subtype =
      (⊥ : Subgroup A).prod εB.ker := by
  rw [ker_fiberedProductFst_eq_inf]
  ext ⟨a, b⟩
  simp only [Subgroup.mem_inf, mem_fiberedProduct_iff, Subgroup.mem_prod, Subgroup.mem_bot,
    Subgroup.mem_top, and_true, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hab, rfl⟩
    exact ⟨rfl, by simpa using hab.symm⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨by simp [hb], rfl⟩

/-- Canonical isomorphism between the kernel of `fiberedProductFst εA εB` and `εB.ker`. -/
def kerFiberedProductFstMulEquiv (εA : A →* C) (εB : B →* C) :
    (fiberedProductFst εA εB).ker ≃* εB.ker where
  toFun x := ⟨x.1.1.2, by
    have ha : x.1.1.1 = 1 := x.2
    have hab : εA x.1.1.1 = εB x.1.1.2 := x.1.2
    rw [MonoidHom.mem_ker, ← hab, ha, map_one]⟩
  invFun y := ⟨⟨(1, y.1), by simp [MonoidHom.mem_ker.mp y.2]⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl))
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem kerFiberedProductFstMulEquiv_apply_coe (εA : A →* C) (εB : B →* C)
    (x : (fiberedProductFst εA εB).ker) :
    ((kerFiberedProductFstMulEquiv εA εB x : εB.ker) : B) = x.1.1.2 :=
  rfl

@[simp, grind =]
theorem kerFiberedProductFstMulEquiv_symm_apply_coe (εA : A →* C) (εB : B →* C)
    (y : εB.ker) :
    (((kerFiberedProductFstMulEquiv εA εB).symm y : (fiberedProductFst εA εB).ker).1 : A × B) =
      (1, y.1) :=
  rfl

/-- Inside `A × B`, the embedded kernel of `fiberedProductSnd εA εB` equals
`fiberedProduct εA εB ⊓ (⊤ : Subgroup A).prod ⊥`. -/
theorem ker_fiberedProductSnd_eq_inf (εA : A →* C) (εB : B →* C) :
    (fiberedProductSnd εA εB).ker.map (fiberedProduct εA εB).subtype =
      fiberedProduct εA εB ⊓ (⊤ : Subgroup A).prod ⊥ := by
  ext ⟨a, b⟩
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, fiberedProductSnd_apply, Subgroup.coe_subtype,
    Subgroup.mem_inf, mem_fiberedProduct_iff, Subgroup.mem_prod, Subgroup.mem_top,
    Subgroup.mem_bot, true_and]
  constructor
  · rintro ⟨⟨⟨a', b'⟩, hab⟩, hb', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨hab, hb'⟩
  · rintro ⟨hab, rfl⟩
    exact ⟨⟨(a, 1), hab⟩, rfl, rfl⟩

private theorem ker_fiberedProductSnd_map_eq_prod_bot (εA : A →* C) (εB : B →* C) :
    (fiberedProductSnd εA εB).ker.map (fiberedProduct εA εB).subtype =
      εA.ker.prod (⊥ : Subgroup B) := by
  rw [ker_fiberedProductSnd_eq_inf]
  ext ⟨a, b⟩
  simp only [Subgroup.mem_inf, mem_fiberedProduct_iff, Subgroup.mem_prod, Subgroup.mem_top,
    Subgroup.mem_bot, true_and, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hab, rfl⟩
    exact ⟨by simpa using hab, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨by simp [ha], rfl⟩

/-- Canonical isomorphism between the kernel of `fiberedProductSnd εA εB` and `εA.ker`. -/
def kerFiberedProductSndMulEquiv (εA : A →* C) (εB : B →* C) :
    (fiberedProductSnd εA εB).ker ≃* εA.ker where
  toFun x := ⟨x.1.1.1, by
    have hb : x.1.1.2 = 1 := x.2
    have hab : εA x.1.1.1 = εB x.1.1.2 := x.1.2
    rw [MonoidHom.mem_ker, hab, hb, map_one]⟩
  invFun x := ⟨⟨(x.1, 1), by simp [MonoidHom.mem_ker.mp x.2]⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem kerFiberedProductSndMulEquiv_apply_coe (εA : A →* C) (εB : B →* C)
    (x : (fiberedProductSnd εA εB).ker) :
    ((kerFiberedProductSndMulEquiv εA εB x : εA.ker) : A) = x.1.1.1 :=
  rfl

@[simp, grind =]
theorem kerFiberedProductSndMulEquiv_symm_apply_coe (εA : A →* C) (εB : B →* C)
    (x : εA.ker) :
    (((kerFiberedProductSndMulEquiv εA εB).symm x : (fiberedProductSnd εA εB).ker).1 : A × B) =
      (x.1, 1) :=
  rfl

/-- The subgroup of `fiberedProduct εA εB` corresponding to `εA.ker.prod εB.ker`. -/
def fiberedProductKerProd (εA : A →* C) (εB : B →* C) : Subgroup (fiberedProduct εA εB) :=
  (εA.ker.prod εB.ker).subgroupOf (fiberedProduct εA εB)

/-- Definitional unfolding of `fiberedProductKerProd`. -/
theorem fiberedProductKerProd_def (εA : A →* C) (εB : B →* C) :
    fiberedProductKerProd εA εB = (εA.ker.prod εB.ker).subgroupOf (fiberedProduct εA εB) :=
  rfl

@[simp, grind =]
theorem mem_fiberedProductKerProd_iff {εA : A →* C} {εB : B →* C}
    {x : fiberedProduct εA εB} :
    x ∈ fiberedProductKerProd εA εB ↔ εA x.1.1 = 1 ∧ εB x.1.2 = 1 :=
  Iff.rfl

/-- `fiberedProductKerProd εA εB` is a normal subgroup of `fiberedProduct εA εB`. -/
instance normal_fiberedProductKerProd (εA : A →* C) (εB : B →* C) :
    (fiberedProductKerProd εA εB).Normal :=
  Subgroup.normal_subgroupOf

/-- The image of `fiberedProductKerProd εA εB` in `A × B` equals `εA.ker.prod εB.ker`. -/
theorem map_fiberedProductKerProd_subtype (εA : A →* C) (εB : B →* C) :
    (fiberedProductKerProd εA εB).map (fiberedProduct εA εB).subtype = εA.ker.prod εB.ker := by
  refine Subgroup.map_subgroupOf_eq_of_le ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  simp [MonoidHom.mem_ker.mp ha, MonoidHom.mem_ker.mp hb]

/-- Inside `A × B`, the join of the embedded kernels of `fiberedProductFst` and
`fiberedProductSnd` equals `εA.ker.prod εB.ker`. -/
theorem sup_ker_fiberedProductFst_snd_eq (εA : A →* C) (εB : B →* C) :
    (fiberedProductFst εA εB).ker.map (fiberedProduct εA εB).subtype ⊔
        (fiberedProductSnd εA εB).ker.map (fiberedProduct εA εB).subtype =
      εA.ker.prod εB.ker := by
  rw [ker_fiberedProductFst_map_eq_bot_prod, ker_fiberedProductSnd_map_eq_prod_bot]
  refine le_antisymm (sup_le (Subgroup.prod_mono bot_le le_rfl) (Subgroup.prod_mono le_rfl bot_le))
    ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have h1 : (1, b) ∈ (⊥ : Subgroup A).prod εB.ker ⊔ εA.ker.prod (⊥ : Subgroup B) :=
    Subgroup.mem_sup_left ⟨rfl, hb⟩
  have h2 : (a, 1) ∈ (⊥ : Subgroup A).prod εB.ker ⊔ εA.ker.prod (⊥ : Subgroup B) :=
    Subgroup.mem_sup_right ⟨ha, rfl⟩
  simpa using Subgroup.mul_mem _ h1 h2

/-- Inside `A × B`, the pointwise product of the embedded kernels of `fiberedProductFst` and
`fiberedProductSnd` equals `εA.ker.prod εB.ker`. -/
theorem coe_ker_fiberedProductFst_mul_ker_fiberedProductSnd (εA : A →* C) (εB : B →* C) :
    ((fiberedProductFst εA εB).ker.map (fiberedProduct εA εB).subtype : Set (A × B)) *
        ((fiberedProductSnd εA εB).ker.map (fiberedProduct εA εB).subtype : Set (A × B)) =
      (εA.ker.prod εB.ker : Set (A × B)) := by
  have hnorm : ((fiberedProductSnd εA εB).ker.map (fiberedProduct εA εB).subtype).Normal := by
    rw [ker_fiberedProductSnd_map_eq_prod_bot]
    infer_instance
  rw [← Subgroup.mul_normal, sup_ker_fiberedProductFst_snd_eq]

/-- Inside `fiberedProduct εA εB`, the join of `(fiberedProductFst εA εB).ker` and
`(fiberedProductSnd εA εB).ker` equals `fiberedProductKerProd εA εB`. -/
theorem sup_ker_fiberedProductFst_snd_eq_fiberedProductKerProd (εA : A →* C) (εB : B →* C) :
    (fiberedProductFst εA εB).ker ⊔ (fiberedProductSnd εA εB).ker =
      fiberedProductKerProd εA εB := by
  apply Subgroup.map_injective (fiberedProduct εA εB).subtype_injective
  rw [Subgroup.map_sup, sup_ker_fiberedProductFst_snd_eq, map_fiberedProductKerProd_subtype]

/-- The kernel of `fiberedProductProj εA εB` inside `fiberedProduct εA εB` equals
`fiberedProductKerProd εA εB`. -/
theorem ker_fiberedProductProj_eq_prod (εA : A →* C) (εB : B →* C) :
    (fiberedProductProj εA εB).ker = fiberedProductKerProd εA εB := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [MonoidHom.mem_ker, fiberedProductProj_apply, mem_fiberedProductKerProd_iff]
  constructor
  · intro ha
    exact ⟨ha, by simpa [ha] using hab.symm⟩
  · exact And.left

/-- Canonical isomorphism `(fiberedProduct εA εB) ⧸ fiberedProductKerProd εA εB ≃* C` when `εA`
and `εB` are surjective. -/
noncomputable def quotientFiberedProductKerProdMulEquiv {εA : A →* C} {εB : B →* C}
    (hA : Function.Surjective εA) (hB : Function.Surjective εB) :
    (fiberedProduct εA εB) ⧸ fiberedProductKerProd εA εB ≃* C :=
  (QuotientGroup.quotientMulEquivOfEq (ker_fiberedProductProj_eq_prod εA εB).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (fiberedProductProj εA εB)
      (surjective_fiberedProductProj hA hB))

@[simp, grind =]
theorem quotientFiberedProductKerProdMulEquiv_mk {εA : A →* C} {εB : B →* C}
    (hA : Function.Surjective εA) (hB : Function.Surjective εB)
    (x : fiberedProduct εA εB) :
    quotientFiberedProductKerProdMulEquiv hA hB (QuotientGroup.mk x) = εA x.1.1 :=
  rfl

/-- Bridge to `QuotientGroup.goursatSubgroup`: when `εA` and `εB` are surjective,
`fiberedProduct εA εB` equals Goursat's subgroup for the canonical quotient isomorphism
`A ⧸ εA.ker ≃* C ≃* B ⧸ εB.ker`. -/
theorem fiberedProduct_eq_goursatSubgroup {εA : A →* C} {εB : B →* C}
    (hA : Function.Surjective εA) (hB : Function.Surjective εB) :
    fiberedProduct εA εB = QuotientGroup.goursatSubgroup εA.ker εB.ker
      ((QuotientGroup.quotientKerEquivOfSurjective εA hA).trans
        (QuotientGroup.quotientKerEquivOfSurjective εB hB).symm) := by
  ext ⟨a, b⟩
  rw [mem_fiberedProduct_iff, QuotientGroup.mem_goursatSubgroup_iff]
  change εA a = εB b ↔
    (QuotientGroup.quotientKerEquivOfSurjective εB hB).symm (εA a) = (b : B ⧸ εB.ker)
  rw [MulEquiv.symm_apply_eq]
  rfl

end FiberedProduct

section SubdirectEmbeddingBridge

universe u v

/-- Bridge to `MonoidHom.IsSubdirectEmbedding`: when `εA` and `εB` are surjective, the diagonal
projection `fiberedProduct εA εB →* ∀ i : Bool, cond i B A` is a subdirect embedding. -/
theorem isSubdirectEmbedding_fiberedProduct {A B : Type u} {C : Type v} [gA : Group A]
    [gB : Group B] [Group C] {εA : A →* C} {εB : B →* C}
    (hA : Function.Surjective εA) (hB : Function.Surjective εB) :
    @MonoidHom.IsSubdirectEmbedding (fiberedProduct εA εB) _ Bool (fun i ↦ cond i B A)
      (Bool.rec (motive := fun i ↦ Group (cond i B A)) gA gB)
      (@MonoidHom.pi Bool (fun i ↦ cond i B A)
        (fun i ↦ (Bool.rec (motive := fun j ↦ Group (cond j B A)) gA gB i).toMulOneClass)
        (fiberedProduct εA εB) _
        (Bool.rec
          (motive := fun i ↦
            @MonoidHom (fiberedProduct εA εB) (cond i B A) _
              (Bool.rec (motive := fun j ↦ Group (cond j B A)) gA gB i).toMulOneClass.toMulOne)
          (fiberedProductFst εA εB) (fiberedProductSnd εA εB))) := by
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · have h1 : fiberedProductFst εA εB x = fiberedProductFst εA εB y := congrFun hxy false
    have h2 : fiberedProductSnd εA εB x = fiberedProductSnd εA εB y := congrFun hxy true
    exact Subtype.ext (Prod.ext h1 h2)
  · rintro (_ | _)
    · intro (a : A); obtain ⟨x, hx⟩ := surjective_fiberedProductFst hB a; exact ⟨x, hx⟩
    · intro (b : B); obtain ⟨x, hx⟩ := surjective_fiberedProductSnd hA b; exact ⟨x, hx⟩

end SubdirectEmbeddingBridge

section FiberedProductWitness

/-- Intended-domain non-vacuity witness for subdirect products: on the non-abelian group
`Equiv.Perm (Fin 3)` and `Multiplicative (ZMod 4)` both projecting surjectively onto `ℤˣ`, the
projections from `fiberedProduct`, their nontrivial kernels, and the quotient isomorphism onto
`ℤˣ` are all jointly realized. -/
theorem exists_nonabelian_fiberedProduct_witness :
    ∃ (A B C : Type) (_ : Group A) (_ : Group B) (_ : Group C)
      (εA : A →* C) (εB : B →* C),
      ¬ (∀ x y : A, x * y = y * x) ∧
      Function.Surjective εA ∧ Function.Surjective εB ∧
      εA.ker ≠ ⊥ ∧ εB.ker ≠ ⊥ ∧
      Function.Surjective (fiberedProductFst εA εB) ∧
      Function.Surjective (fiberedProductSnd εA εB) ∧
      Function.Surjective (fiberedProductProj εA εB) ∧
      Nonempty ((fiberedProduct εA εB) ⧸ fiberedProductKerProd εA εB ≃* C) := by
  let uHom : Multiplicative (ZMod 2) →* ℤˣ :=
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else -1
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : x.toAdd = 0 ∨ x.toAdd = 1 := by generalize x.toAdd = a; revert a; decide
        have hy : y.toAdd = 0 ∨ y.toAdd = 1 := by generalize y.toAdd = b; revert b; decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hx with h | h <;> rcases hy with h' | h' <;>
          simp [h, h', h11, h10] }
  let z4ToUnits : Multiplicative (ZMod 4) →* ℤˣ :=
    uHom.comp (AddMonoidHom.toMultiplicative
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom)
  have hA_surj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have hB_surj : Function.Surjective z4ToUnits := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Multiplicative.ofAdd (1 : ZMod 4), ?_⟩
      have hc : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 1 := by decide
      simp [z4ToUnits, uHom, hc]
  have hA_noncomm : ¬ (∀ x y : Equiv.Perm (Fin 3), x * y = y * x) := by
    intro hcomm
    have hneq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    exact hneq (hcomm _ _)
  have hA_ker : (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker ≠ ⊥ := by
    intro hbot
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hmem : c ∈ (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker := by
      rw [MonoidHom.mem_ker, map_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      decide
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (by decide : c ≠ 1) hmem
  have hB_ker : z4ToUnits.ker ≠ ⊥ := by
    intro hbot
    let z2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)
    have hmem : z2 ∈ z4ToUnits.ker := by
      have hc : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0 := by decide
      simp [z4ToUnits, uHom, z2, hc]
    rw [hbot, Subgroup.mem_bot] at hmem
    have h20 : (2 : ZMod 4) = 0 := congrArg Multiplicative.toAdd hmem
    exact (by decide : (2 : ZMod 4) ≠ 0) h20
  exact ⟨Equiv.Perm (Fin 3), Multiplicative (ZMod 4), ℤˣ, inferInstance, inferInstance,
    inferInstance, Equiv.Perm.sign, z4ToUnits, hA_noncomm, hA_surj, hB_surj, hA_ker, hB_ker,
    surjective_fiberedProductFst hB_surj, surjective_fiberedProductSnd hA_surj,
    surjective_fiberedProductProj hA_surj hB_surj,
    ⟨quotientFiberedProductKerProdMulEquiv hA_surj hB_surj⟩⟩

end FiberedProductWitness

end Papers.arxiv_2507_14530
