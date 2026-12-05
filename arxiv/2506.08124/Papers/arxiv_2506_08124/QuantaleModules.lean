module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Elena Caviglia, Luca
   Mesiti, "Primitive quantales", arXiv:2506.08124, https://arxiv.org/abs/2506.08124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quantale.Basic
public import PaperLib.Algebra.Quantale.Endomorphism
public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Modules Over a Quantale

This file formalizes homomorphisms and subquantales of unital quantales, the endomorphism quantale
of a complete lattice, modules over a unital quantale, module homomorphisms, submodules, cyclic
submodules, simple modules, faithful and strongly faithful modules, and module annihilators under
standard Lean axioms, following Goswami, Caviglia, and Mesiti, *Primitive quantales*
(`arXiv:2506.08124`).

## Main declarations

- `Papers.arxiv_2506_08124.one_ne_bot_iff_nontrivial`, `Papers.arxiv_2506_08124.one_ne_bot`:
  characterization of nontrivial unital quantales via `(1 : Q) ≠ ⊥`.
- `Papers.arxiv_2506_08124.QuantaleHom`, `Papers.arxiv_2506_08124.QuantaleEquiv`,
  `Papers.arxiv_2506_08124.Subquantale`: homomorphisms, isomorphisms (reusing `Quantale.Iso`),
  and subquantales of unital quantales, bridges `QuantaleHom.toNonUnitalHom` and
  `Subquantale.toNonUnitalSubquantale`, and the equivalence between subquantales and injective
  quantale homomorphisms.
- `Papers.arxiv_2506_08124.isQuantale_sSupHom`: unital quantale structure on `sSupHom M M`
  via `PaperLib.Algebra.Quantale.Endomorphism`.
- `Papers.arxiv_2506_08124.IsQuantaleModule`, `Papers.arxiv_2506_08124.toEndHom`,
  `Papers.arxiv_2506_08124.quantaleModuleEquivHom`: modules over `Q` and their equivalence with
  quantale homomorphisms `Q → sSupHom M M`.
- `Papers.arxiv_2506_08124.instIsQuantaleModuleSelf`,
  `Papers.arxiv_2506_08124.TruthQuantale`,
  `Papers.arxiv_2506_08124.instIsQuantaleModuleTruthQuantale`: canonical self-module on `Q` and
  module structure of any complete lattice over the truth-value quantale `{⊥, ⊤}`.
- `Papers.arxiv_2506_08124.QuantaleModuleHom`, `Papers.arxiv_2506_08124.QuantaleModuleEquiv`,
  `Papers.arxiv_2506_08124.QuantaleSubmodule`, `Papers.arxiv_2506_08124.cyclicSubmodule`:
  module maps, submodules, kernels, images, spans, and cyclic submodules `Q • m`.
- `Papers.arxiv_2506_08124.IsSimpleQuantaleModule`,
  `Papers.arxiv_2506_08124.IsFaithfulQuantaleModule`,
  `Papers.arxiv_2506_08124.IsStronglyFaithfulQuantaleModule`,
  `Papers.arxiv_2506_08124.annihilator`: simple, faithful, and strongly faithful `Q`-modules and
  their cyclic / annihilator / endomorphism-representation characterizations.

## Source correspondence

Corresponds to `paper.tex`, Section `\label{moq}` (lines 95--256):
- Line 105: `one_ne_bot_iff_nontrivial`, `one_ne_bot`.
- Lines 109--117: `QuantaleHom`, `QuantaleEquiv` (`Quantale.Iso`), `Subquantale`,
  `Subquantale.subtype`, `QuantaleHom.range`, `QuantaleHom.rangeRestrict`,
  `QuantaleHom.equivRangeOfInjective`.
- Lines 119--132: `IsQuantaleModule`, `bot_smul`, `smul_bot`.
- `\label{remend}` (lines 133--136): `isQuantale_sSupHom`.
- Lines 138--152: `toEndHom`, `quantaleModuleEquivHom`.
- `\label{fex}` and `\label{exaeverylatticeismodule}` (lines 154--165):
  `instIsQuantaleModuleSelf`, `TruthQuantale`, `instMulActionTruthQuantale`,
  `instIsQuantaleModuleTruthQuantale`.
- Lines 167--200: `QuantaleModuleHom`, `QuantaleModuleEquiv`, `QuantaleSubmodule`,
  `QuantaleSubmodule.span`, `cyclicSubmodule`, `coe_cyclicSubmodule`, `cyclicSubmodule_bot`,
  `QuantaleModuleHom.range`, `QuantaleModuleHom.ker`, `QuantaleModuleHom.equivRangeOfInjective`.
- Lines 204--228: `IsSimpleQuantaleModule`,
  `isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top`, `IsFaithfulQuantaleModule`,
  `IsStronglyFaithfulQuantaleModule`.
- `\label{weaklyfaithful}`, `\label{remfaithfulann}` (lines 230--255):
  `instIsFaithfulOfIsStronglyFaithful`, `annihilator`,
  `isFaithfulQuantaleModule_iff_ker_toEndHom_eq_singleton_bot`,
  `isFaithfulQuantaleModule_iff_annihilator_eq_bot`,
  `isStronglyFaithfulQuantaleModule_iff_injective_toEndHom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_08124

open scoped PaperLib.sSupHom

/-! ### Nontriviality of Unital Quantales -/

section Nontrivial

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- In a unital quantale `Q`, `(1 : Q) ≠ ⊥` holds if and only if `Q` is nontrivial. -/
lemma one_ne_bot_iff_nontrivial : (1 : Q) ≠ ⊥ ↔ Nontrivial Q := by
  refine ⟨fun h ↦ ⟨⟨1, ⊥, h⟩⟩, ?_⟩
  rintro ⟨⟨x, y, hxy⟩⟩ h1
  have hbot : ∀ z : Q, z = ⊥ := fun z ↦ by rw [← one_mul z, h1, Quantale.bot_mul]
  exact hxy ((hbot x).trans (hbot y).symm)

/-- In a nontrivial unital quantale, the multiplicative identity is distinct from `⊥`. -/
@[scoped simp] lemma one_ne_bot [Nontrivial Q] : (1 : Q) ≠ ⊥ :=
  one_ne_bot_iff_nontrivial.mpr ‹_›

end Nontrivial

/-! ### Homomorphisms, Equivalences, and Subquantales -/

/-- A homomorphism of unital quantales preserves arbitrary suprema, binary multiplication, and `1`.
-/
structure QuantaleHom (Q Q' : Type*) [Monoid Q] [CompleteLattice Q]
    [Monoid Q'] [CompleteLattice Q'] extends sSupHom Q Q', Q →* Q'

/-- Underlying join-preserving map of a `QuantaleHom`. -/
add_decl_doc QuantaleHom.tosSupHom

/-- Underlying monoid homomorphism of a `QuantaleHom`. -/
add_decl_doc QuantaleHom.toMonoidHom

namespace QuantaleHom

variable {Q Q' Q'' : Type*} [Monoid Q] [CompleteLattice Q]
  [Monoid Q'] [CompleteLattice Q'] [Monoid Q''] [CompleteLattice Q'']

instance : FunLike (QuantaleHom Q Q') Q Q' where
  coe h := h.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance : sSupHomClass (QuantaleHom Q Q') Q Q' where map_sSup h := h.map_sSup'

instance : MonoidHomClass (QuantaleHom Q Q') Q Q' where
  map_mul h := h.map_mul'
  map_one h := h.map_one'

@[simp] lemma toFun_eq_coe (h : QuantaleHom Q Q') : h.toFun = h := rfl
@[simp] lemma coe_tosSupHom (h : QuantaleHom Q Q') : ⇑h.tosSupHom = h := rfl
@[simp] lemma coe_toMonoidHom (h : QuantaleHom Q Q') : ⇑h.toMonoidHom = h := rfl
@[simp] lemma coe_mk (f : sSupHom Q Q') (h1 hmul) : ⇑(mk f h1 hmul) = f := rfl
@[ext] lemma ext {f g : QuantaleHom Q Q'} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Reinterpret a unital quantale homomorphism as a non-unital `Quantale.Hom`. -/
def toNonUnitalHom (h : QuantaleHom Q Q') : Quantale.Hom Q Q' := ⟨h.tosSupHom, map_mul h⟩

@[simp] lemma coe_toNonUnitalHom (h : QuantaleHom Q Q') : ⇑h.toNonUnitalHom = h := rfl

/-- Every quantale homomorphism is monotone. -/
lemma monotone (h : QuantaleHom Q Q') : Monotone h := fun _ _ hab ↦ by
  rw [← sup_eq_right] at hab ⊢; rw [← map_sup, hab]

variable (Q) in
/-- Identity homomorphism of a unital quantale. -/
protected def id : QuantaleHom Q Q := ⟨sSupHom.id Q, rfl, fun _ _ ↦ rfl⟩

@[simp, norm_cast] lemma coe_id : ⇑(QuantaleHom.id Q) = _root_.id := rfl
@[simp] lemma id_apply (a : Q) : QuantaleHom.id Q a = a := rfl

/-- Composition of quantale homomorphisms. -/
def comp (g : QuantaleHom Q' Q'') (f : QuantaleHom Q Q') : QuantaleHom Q Q'' :=
  ⟨g.tosSupHom.comp f.tosSupHom, by simp, fun _ _ ↦ by simp⟩

@[simp] lemma coe_comp (g : QuantaleHom Q' Q'') (f : QuantaleHom Q Q') : ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : QuantaleHom Q' Q'') (f : QuantaleHom Q Q') (a : Q) :
    g.comp f a = g (f a) := rfl
@[simp] lemma comp_id (f : QuantaleHom Q Q') : f.comp (QuantaleHom.id Q) = f := ext fun _ ↦ rfl
@[simp] lemma id_comp (f : QuantaleHom Q Q') : (QuantaleHom.id Q').comp f = f := ext fun _ ↦ rfl

/-- The kernel `{a : Q | h a = ⊥}` of a quantale homomorphism `h`. -/
def ker (h : QuantaleHom Q Q') : Set Q := {a : Q | h a = ⊥}

lemma ker_def (h : QuantaleHom Q Q') : h.ker = {a : Q | h a = ⊥} := rfl
@[simp, grind =] lemma mem_ker {h : QuantaleHom Q Q'} {a : Q} : a ∈ h.ker ↔ h a = ⊥ := Iff.rfl
/-- The bottom element always lies in the kernel of a quantale homomorphism. -/
lemma bot_mem_ker (h : QuantaleHom Q Q') : (⊥ : Q) ∈ h.ker := map_bot h

end QuantaleHom

/-- An isomorphism of unital quantales is an order isomorphism preserving multiplication. -/
abbrev QuantaleEquiv (Q Q' : Type*) [Monoid Q] [CompleteLattice Q]
    [Monoid Q'] [CompleteLattice Q'] : Type _ := Quantale.Iso Q Q'

namespace QuantaleEquiv

variable {Q Q' : Type*} [Monoid Q] [CompleteLattice Q] [Monoid Q'] [CompleteLattice Q']

/-- Reinterpret a quantale isomorphism as a unital quantale homomorphism. -/
def toUnitalHom (e : QuantaleEquiv Q Q') : QuantaleHom Q Q' :=
  ⟨⟨e, map_sSup e⟩, map_one e, map_mul e⟩

@[simp] lemma coe_toUnitalHom (e : QuantaleEquiv Q Q') : ⇑e.toUnitalHom = e := rfl
@[simp] lemma toUnitalHom_apply (e : QuantaleEquiv Q Q') (a : Q) : e.toUnitalHom a = e a := rfl

/-- A bijective quantale homomorphism upgrades to a quantale isomorphism. -/
noncomputable def ofBijective (h : QuantaleHom Q Q') (hb : Function.Bijective h) :
    QuantaleEquiv Q Q' :=
  Quantale.Iso.ofBijective h.toNonUnitalHom hb.2 hb.1

@[simp] lemma ofBijective_apply (h : QuantaleHom Q Q') (hb : Function.Bijective h) (a : Q) :
    ofBijective h hb a = h a := rfl

end QuantaleEquiv

/-- A subquantale of a unital quantale `Q` is a subset containing `1` and closed under binary
multiplication and arbitrary suprema. -/
structure Subquantale (Q : Type*) [Monoid Q] [CompleteLattice Q] where
  /-- The underlying subset of `Q`. -/
  carrier : Set Q
  /-- Closure under the multiplicative identity. -/
  one_mem' : (1 : Q) ∈ carrier
  /-- Closure under binary multiplication. -/
  mul_mem' : ∀ {a b : Q}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under arbitrary suprema. -/
  sSup_mem' : ∀ {s : Set Q}, s ⊆ carrier → sSup s ∈ carrier

namespace Subquantale

section Monoid

variable {Q : Type*} [Monoid Q] [CompleteLattice Q]

instance : SetLike (Subquantale Q) Q where
  coe := Subquantale.carrier
  coe_injective A B h := by cases A; cases B; congr

instance : PartialOrder (Subquantale Q) := .ofSetLike (Subquantale Q)
@[simp] lemma mem_carrier {A : Subquantale Q} {x : Q} : x ∈ A.carrier ↔ x ∈ A := Iff.rfl
@[ext] lemma ext {A B : Subquantale Q} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

lemma one_mem (A : Subquantale Q) : (1 : Q) ∈ A := A.one_mem'
lemma mul_mem {A : Subquantale Q} {a b : Q} (ha : a ∈ A) (hb : b ∈ A) : a * b ∈ A :=
  A.mul_mem' ha hb
lemma sSup_mem {A : Subquantale Q} {s : Set Q} (hs : s ⊆ A) : sSup s ∈ A := A.sSup_mem' hs

/-- Every subquantale contains `⊥` as the empty join. -/
lemma bot_mem (A : Subquantale Q) : (⊥ : Q) ∈ A := by
  rw [← sSup_empty]; exact A.sSup_mem (Set.empty_subset _)

lemma sup_mem {A : Subquantale Q} {a b : Q} (ha : a ∈ A) (hb : b ∈ A) : a ⊔ b ∈ A := by
  rw [← sSup_pair]; exact A.sSup_mem (Set.pair_subset ha hb)

lemma iSup_mem {A : Subquantale Q} {ι : Sort*} {f : ι → Q} (hf : ∀ i, f i ∈ A) :
    (⨆ i, f i) ∈ A := by rw [iSup]; exact A.sSup_mem (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Intersection of a family of subquantales. -/
def infSetAux (S : Set (Subquantale Q)) : Subquantale Q where
  carrier := ⋂ A ∈ S, (A : Set Q)
  one_mem' := by simp [one_mem]
  mul_mem' ha hb := by
    simp only [Set.mem_iInter] at ha hb ⊢; exact fun A hA ↦ A.mul_mem (ha A hA) (hb A hA)
  sSup_mem' hs := by
    simp only [Set.mem_iInter]
    exact fun A hA ↦ A.sSup_mem fun _ hx ↦ Set.mem_iInter₂.mp (hs hx) A hA

instance : CompleteLattice (Subquantale Q) where
  __ := (inferInstance : PartialOrder (Subquantale Q))
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := infSetAux Set.univ
  bot_le A _ hx := Set.mem_iInter₂.mp hx A trivial
  inf A B := ⟨A ∩ B, ⟨A.one_mem, B.one_mem⟩, fun ha hb ↦ ⟨A.mul_mem ha.1 hb.1, B.mul_mem ha.2 hb.2⟩,
    fun hs ↦ ⟨A.sSup_mem fun _ hx ↦ (hs hx).1, B.sSup_mem fun _ hx ↦ (hs hx).2⟩⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h1 h2 _ hx := ⟨h1 hx, h2 hx⟩
  sup A B := infSetAux {C : Subquantale Q | A ≤ C ∧ B ≤ C}
  le_sup_left _ _ _ hx := Set.mem_iInter₂.mpr fun _ hC ↦ hC.1 hx
  le_sup_right _ _ _ hx := Set.mem_iInter₂.mpr fun _ hC ↦ hC.2 hx
  sup_le _ _ C hAC hBC _ hx := Set.mem_iInter₂.mp hx C ⟨hAC, hBC⟩
  sInf := infSetAux
  isGLB_sInf _ := ⟨fun A hA _ hx ↦ Set.mem_iInter₂.mp hx A hA,
    fun _ hB _ hx ↦ Set.mem_iInter₂.mpr fun _ hA ↦ hB hA hx⟩
  sSup S := infSetAux {B : Subquantale Q | ∀ A ∈ S, A ≤ B}
  isLUB_sSup _ := ⟨fun A hA _ hx ↦ Set.mem_iInter₂.mpr fun _ hB ↦ hB A hA hx,
    fun B hB _ hx ↦ Set.mem_iInter₂.mp hx B fun _ hA ↦ hB hA⟩

instance (A : Subquantale Q) : Monoid A where
  one := ⟨1, A.one_mem⟩
  mul x y := ⟨x.1 * y.1, A.mul_mem x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)

instance (A : Subquantale Q) : CompleteLattice A where
  __ := (inferInstance : PartialOrder A)
  bot := ⟨⊥, A.bot_mem⟩
  bot_le _ := bot_le
  top := ⟨sSup (A : Set Q), A.sSup_mem Set.Subset.rfl⟩
  le_top x := le_sSup x.2
  sup x y := ⟨x.1 ⊔ y.1, A.sup_mem x.2 y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨sSup {a : Q | a ∈ A ∧ a ≤ x.1 ∧ a ≤ y.1}, A.sSup_mem fun _ ha ↦ ha.1⟩
  inf_le_left _ _ := sSup_le fun _ ha ↦ ha.2.1
  inf_le_right _ _ := sSup_le fun _ ha ↦ ha.2.2
  le_inf z _ _ hzx hzy := le_sSup ⟨z.2, hzx, hzy⟩
  sSup S := ⟨sSup (Subtype.val '' S), A.sSup_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
  isLUB_sSup _ := ⟨fun x hx ↦ le_sSup ⟨x, hx, rfl⟩,
    fun _ hz ↦ sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  sInf S := ⟨sSup {a : Q | a ∈ A ∧ ∀ x ∈ S, a ≤ x.1}, A.sSup_mem fun _ ha ↦ ha.1⟩
  isGLB_sInf _ := ⟨fun x hx ↦ sSup_le fun _ ha ↦ ha.2 x hx,
    fun z hz ↦ le_sSup ⟨z.2, fun _ hx ↦ hz hx⟩⟩

@[simp] lemma coe_one (A : Subquantale Q) : ((1 : A) : Q) = 1 := rfl
@[simp] lemma coe_mul (A : Subquantale Q) (x y : A) : ((x * y : A) : Q) = x * y := rfl
@[simp] lemma coe_bot (A : Subquantale Q) : ((⊥ : A) : Q) = ⊥ := rfl
@[simp] lemma coe_sup (A : Subquantale Q) (x y : A) : ((x ⊔ y : A) : Q) = (x : Q) ⊔ (y : Q) := rfl
@[simp] lemma coe_sSup (A : Subquantale Q) (S : Set A) :
    ((sSup S : A) : Q) = sSup (Subtype.val '' S) := rfl

@[simp] lemma coe_iSup (A : Subquantale Q) {ι : Sort*} (f : ι → A) :
    ((⨆ i, f i : A) : Q) = ⨆ i, (f i : Q) := by
  change sSup (Subtype.val '' Set.range f) = ⨆ i, (f i : Q); rw [← Set.range_comp]; rfl

instance [IsQuantale Q] (A : Subquantale Q) : IsQuantale A where
  mul_sSup_distrib _ _ := Subtype.ext (by
    simp only [coe_mul, coe_sSup, mul_sSup_distrib, iSup_image, coe_iSup])
  sSup_mul_distrib _ _ := Subtype.ext (by
    simp only [coe_mul, coe_sSup, sSup_mul_distrib, iSup_image, coe_iSup])

instance [IsQuantale Q] [Nontrivial Q] (A : Subquantale Q) : Nontrivial A :=
  ⟨⟨1, ⊥, fun h ↦ one_ne_bot (Q := Q) (congrArg Subtype.val h)⟩⟩

/-- Canonical injective quantale homomorphism from a subquantale `A` into `Q`. -/
def subtype (A : Subquantale Q) : QuantaleHom A Q :=
  ⟨⟨Subtype.val, fun _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩

@[simp] lemma subtype_apply (A : Subquantale Q) (x : A) : A.subtype x = (x : Q) := rfl
lemma subtype_injective (A : Subquantale Q) : Function.Injective A.subtype := Subtype.val_injective

/-- Reinterpret a unital subquantale as a non-unital `Quantale.Subquantale`. -/
def toNonUnitalSubquantale [IsQuantale Q] (A : Subquantale Q) : Quantale.Subquantale Q :=
  ⟨A.carrier, fun _ hs ↦ A.sSup_mem' hs, fun _ _ ha hb ↦ A.mul_mem' ha hb⟩

@[simp] lemma coe_toNonUnitalSubquantale [IsQuantale Q] (A : Subquantale Q) :
    (A.toNonUnitalSubquantale : Set Q) = A := rfl

end Monoid

instance {Q : Type*} [CommMonoid Q] [CompleteLattice Q] (A : Subquantale Q) : CommMonoid A where
  __ := (inferInstance : Monoid A)
  mul_comm x y := Subtype.ext (mul_comm x.1 y.1)

end Subquantale

namespace QuantaleHom

variable {Q Q' : Type*} [Monoid Q] [CompleteLattice Q] [Monoid Q'] [CompleteLattice Q']

/-- The image of a quantale homomorphism `h : QuantaleHom Q Q'` as a subquantale of `Q'`. -/
def range (h : QuantaleHom Q Q') : Subquantale Q' where
  carrier := Set.range h
  one_mem' := ⟨1, map_one h⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul h a b⟩
  sSup_mem' {s} hs := ⟨sSup (h ⁻¹' s), by rw [map_sSup, Set.image_preimage_eq_iff.mpr hs]⟩

@[simp] lemma coe_range (h : QuantaleHom Q Q') : (h.range : Set Q') = Set.range h := rfl
@[simp, grind =] lemma mem_range {h : QuantaleHom Q Q'} {y : Q'} : y ∈ h.range ↔ ∃ x, h x = y :=
  Iff.rfl

/-- Restriction of the codomain of `h` to its image subquantale `h.range`. -/
def rangeRestrict (h : QuantaleHom Q Q') : QuantaleHom Q h.range where
  toFun a := ⟨h a, a, rfl⟩
  map_sSup' s := Subtype.ext (by
    change h (sSup s) = sSup (Subtype.val '' ((fun a ↦ (⟨h a, a, rfl⟩ : h.range)) '' s))
    rw [map_sSup, Set.image_image])
  map_one' := Subtype.ext (map_one h)
  map_mul' a b := Subtype.ext (map_mul h a b)

@[simp] lemma coe_rangeRestrict_apply (h : QuantaleHom Q Q') (a : Q) :
    (h.rangeRestrict a : Q') = h a := rfl

/-- An injective quantale homomorphism induces a quantale isomorphism onto its image subquantale. -/
noncomputable def equivRangeOfInjective {h : QuantaleHom Q Q'} (hinj : Function.Injective h) :
    QuantaleEquiv Q h.range :=
  QuantaleEquiv.ofBijective h.rangeRestrict
    ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab), fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩

@[simp] lemma coe_equivRangeOfInjective_apply {h : QuantaleHom Q Q'} (hinj : Function.Injective h)
    (a : Q) : (h.equivRangeOfInjective hinj a : Q') = h a := rfl

end QuantaleHom

/-! ### The Endomorphism Quantale of Join-Preserving Maps -/

section EndQuantale

/-- The endomorphisms `sSupHom M M` of a complete lattice `M` form a unital quantale. -/
theorem isQuantale_sSupHom (M : Type*) [CompleteLattice M] : IsQuantale (sSupHom M M) :=
  inferInstance

scoped instance instNontrivialSSupHom {M : Type*} [CompleteLattice M] [Nontrivial M] :
    Nontrivial (sSupHom M M) :=
  ⟨⟨1, ⊥, fun h ↦ top_ne_bot (congrArg (fun f : sSupHom M M ↦ f ⊤) h)⟩⟩

end EndQuantale

/-! ### Modules Over a Unital Quantale -/

/-- A module over a unital quantale `Q` is a complete lattice `M` equipped with a left `MulAction`
of `Q` that preserves arbitrary joins in both arguments. -/
class IsQuantaleModule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] : Prop where
  /-- Scalar multiplication preserves arbitrary joins in the quantale variable. -/
  sSup_smul (S : Set Q) (m : M) : sSup S • m = ⨆ a ∈ S, a • m
  /-- Scalar multiplication preserves arbitrary joins in the module variable. -/
  smul_sSup (a : Q) (T : Set M) : a • sSup T = ⨆ m ∈ T, a • m

section QuantaleModuleProps

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]

lemma sSup_smul (S : Set Q) (m : M) : sSup S • m = ⨆ a ∈ S, a • m := IsQuantaleModule.sSup_smul S m
lemma smul_sSup (a : Q) (T : Set M) : a • sSup T = ⨆ m ∈ T, a • m := IsQuantaleModule.smul_sSup a T

/-- Left absorption of `⊥` under quantale scalar multiplication. -/
@[scoped simp, scoped grind =] lemma bot_smul (m : M) : (⊥ : Q) • m = ⊥ := by
  rw [← sSup_empty, IsQuantaleModule.sSup_smul]; simp

/-- Right absorption of `⊥` under quantale scalar multiplication. -/
@[scoped simp, scoped grind =] lemma smul_bot (a : Q) : a • (⊥ : M) = ⊥ := by
  rw [← sSup_empty, IsQuantaleModule.smul_sSup]; simp

lemma sup_smul (a b : Q) (m : M) : (a ⊔ b) • m = a • m ⊔ b • m := by
  rw [← sSup_pair, IsQuantaleModule.sSup_smul, iSup_pair]
lemma smul_sup (a : Q) (m n : M) : a • (m ⊔ n) = a • m ⊔ a • n := by
  rw [← sSup_pair, IsQuantaleModule.smul_sSup, iSup_pair]
lemma iSup_smul {ι : Sort*} (f : ι → Q) (m : M) : (⨆ i, f i) • m = ⨆ i, f i • m := by
  rw [iSup, IsQuantaleModule.sSup_smul, iSup_range]
lemma smul_iSup {ι : Sort*} (a : Q) (g : ι → M) : a • (⨆ i, g i) = ⨆ i, a • g i := by
  rw [iSup, IsQuantaleModule.smul_sSup, iSup_range]
lemma smul_mono_left {a b : Q} (h : a ≤ b) (m : M) : a • m ≤ b • m := by
  rw [← sup_eq_right] at h ⊢; rw [← sup_smul, h]
lemma smul_mono_right (a : Q) {m n : M} (h : m ≤ n) : a • m ≤ a • n := by
  rw [← sup_eq_right] at h ⊢; rw [← smul_sup, h]
lemma smul_mono {a b : Q} {m n : M} (hab : a ≤ b) (hmn : m ≤ n) : a • m ≤ b • n :=
  (smul_mono_left hab m).trans (smul_mono_right b hmn)

end QuantaleModuleProps

section SubquantaleAction

/-- Restriction of a `Q`-action on `M` to a subquantale `A : Subquantale Q`. -/
instance instMulActionSubquantale {Q M : Type*} [Monoid Q] [CompleteLattice Q] [MulAction Q M]
    (A : Subquantale Q) : MulAction A M where
  smul a m := (a : Q) • m
  one_smul m := one_smul Q m
  mul_smul a b m := mul_smul (a : Q) (b : Q) m

@[simp] lemma subquantale_smul_def {Q M : Type*} [Monoid Q] [CompleteLattice Q] [MulAction Q M]
    (A : Subquantale Q) (a : A) (m : M) : a • m = (a : Q) • m := rfl

instance instIsQuantaleModuleSubquantale {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (A : Subquantale Q) : IsQuantaleModule A M where
  sSup_smul S m := by
    rw [subquantale_smul_def, Subquantale.coe_sSup, IsQuantaleModule.sSup_smul, iSup_image]; rfl
  smul_sSup a T := IsQuantaleModule.smul_sSup (a : Q) T

end SubquantaleAction

section EndRepresentation

private lemma sSupHom_sSup_apply {M N : Type*} [CompleteLattice M] [CompleteLattice N]
    (S : Set (sSupHom M N)) (m : M) : (sSup S) m = ⨆ f ∈ S, f m := by
  let g : sSupHom M N :=
    { toFun := fun x ↦ ⨆ f ∈ S, f x
      map_sSup' := fun T ↦ by
        apply le_antisymm
        · refine iSup₂_le fun f hf ↦ ?_
          rw [map_sSup]
          refine sSup_le ?_
          rintro _ ⟨x, hx, rfl⟩
          exact (le_iSup₂ (f := fun (h : sSupHom M N) (_ : h ∈ S) ↦ h x) f hf).trans
            (le_sSup ⟨x, hx, rfl⟩)
        · refine sSup_le ?_
          rintro _ ⟨x, hx, rfl⟩
          refine iSup₂_le fun f hf ↦ ?_
          have hfx : f x ≤ f (sSup T) := by rw [map_sSup]; exact le_sSup ⟨x, hx, rfl⟩
          exact hfx.trans
            (le_iSup₂ (f := fun (h : sSupHom M N) (_ : h ∈ S) ↦ h (sSup T)) f hf) }
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ le_sSup hf m)
  exact (sSup_le (fun f hf x ↦
    le_iSup₂ (f := fun (h : sSupHom M N) (_ : h ∈ S) ↦ h x) f hf) : sSup S ≤ g) m

/-- The quantale homomorphism `Q → sSupHom M M` associated to a `Q`-module `M`. -/
noncomputable def toEndHom (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    QuantaleHom Q (sSupHom M M) where
  toFun a := ⟨fun m ↦ a • m, fun T ↦ by rw [IsQuantaleModule.smul_sSup, sSup_image]⟩
  map_sSup' S := by
    ext m
    rw [sSupHom.coe_mk, IsQuantaleModule.sSup_smul, sSupHom_sSup_apply, iSup_image]
    rfl
  map_one' := by ext m; exact one_smul Q m
  map_mul' a b := by ext m; exact mul_smul a b m

@[simp, grind =] lemma toEndHom_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] (a : Q) (m : M) :
    toEndHom Q M a m = a • m := rfl

/-- Equivalence between `Q`-module structures on `M` and quantale homomorphisms
`QuantaleHom Q (sSupHom M M)`. -/
noncomputable def quantaleModuleEquivHom (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] :
    {act : MulAction Q M // @IsQuantaleModule Q M _ _ _ _ act} ≃ QuantaleHom Q (sSupHom M M) where
  toFun x := @toEndHom Q M _ _ _ _ x.1 x.2
  invFun φ :=
    ⟨{ smul := fun a m ↦ φ a m
       one_smul := fun m ↦ by change φ 1 m = m; rw [map_one]; rfl
       mul_smul := fun a b m ↦ by change φ (a * b) m = φ a (φ b m); rw [map_mul]; rfl },
     by
       let act : MulAction Q M :=
         { smul := fun a m ↦ φ a m
           one_smul := fun m ↦ by change φ 1 m = m; rw [map_one]; rfl
           mul_smul := fun a b m ↦ by change φ (a * b) m = φ a (φ b m); rw [map_mul]; rfl }
       refine @IsQuantaleModule.mk Q M _ _ _ _ act (fun S m ↦ ?_) (fun a T ↦ ?_)
       · change φ (sSup S) m = ⨆ a ∈ S, φ a m
         rw [map_sSup, sSupHom_sSup_apply, iSup_image]
       · change φ a (sSup T) = ⨆ m ∈ T, φ a m; rw [map_sSup, sSup_image]⟩
  left_inv x := by rcases x with ⟨act, _⟩; apply Subtype.ext; cases act; rfl
  right_inv _ := by ext; rfl

@[simp] lemma quantaleModuleEquivHom_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M]
    (x : {act : MulAction Q M // @IsQuantaleModule Q M _ _ _ _ act}) (a : Q) (m : M) :
    quantaleModuleEquivHom Q M x a m = @SMul.smul Q M x.1.toSMul a m := rfl

@[simp] lemma quantaleModuleEquivHom_symm_smul {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] (φ : QuantaleHom Q (sSupHom M M)) (a : Q) (m : M) :
    @SMul.smul Q M ((quantaleModuleEquivHom Q M).symm φ).1.toSMul a m = φ a m := rfl

end EndRepresentation

/-! ### Canonical Examples of Quantale Modules -/

section Examples

/-- Every unital quantale `Q` is a left module over itself under multiplication. -/
instance instIsQuantaleModuleSelf (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    IsQuantaleModule Q Q := ⟨fun _ _ ↦ sSup_mul_distrib, fun _ _ ↦ mul_sSup_distrib⟩

/-- The two-element truth-value quantale `{⊥, ⊤}`, modeled on the frame `Prop`. -/
abbrev TruthQuantale : Type := MultiplicativeLattice.OfFrame Prop

scoped instance instNontrivialTruthQuantale : Nontrivial TruthQuantale :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hprop : False = True := congrArg MultiplicativeLattice.OfFrame.of h
    exact hprop ▸ trivial⟩⟩

/-- Every element of `TruthQuantale` is either `⊥` or `⊤`. -/
lemma truthQuantale_eq_bot_or_eq_top (q : TruthQuantale) : q = ⊥ ∨ q = ⊤ := by
  classical
  exact if h : q.of then Or.inr (MultiplicativeLattice.OfFrame.ext (eq_true h))
    else Or.inl (MultiplicativeLattice.OfFrame.ext (eq_false h))

lemma truthQuantale_one_eq_top : (1 : TruthQuantale) = ⊤ := rfl

/-- Canonical scalar action of `TruthQuantale` on any complete lattice `N`. -/
scoped instance (priority := low) instMulActionTruthQuantale (N : Type*) [CompleteLattice N] :
    MulAction TruthQuantale N where
  smul q m := ⨆ (_ : q.of), m
  one_smul m := by change (⨆ (_ : True), m) = m; exact ciSup_unique
  mul_smul p q m := by
    rcases truthQuantale_eq_bot_or_eq_top p with rfl | rfl <;>
      rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
    · change (⨆ (_ : False ∧ False), m) = ⨆ (_ : False), ⨆ (_ : False), m; simp
    · change (⨆ (_ : False ∧ True), m) = ⨆ (_ : False), ⨆ (_ : True), m; simp
    · change (⨆ (_ : True ∧ False), m) = ⨆ (_ : True), ⨆ (_ : False), m; simp
    · change (⨆ (_ : True ∧ True), m) = ⨆ (_ : True), ⨆ (_ : True), m; simp

@[scoped simp] lemma truthQuantale_top_smul {N : Type*} [CompleteLattice N] (m : N) :
    (⊤ : TruthQuantale) • m = m := by change (⨆ (_ : True), m) = m; exact ciSup_unique

/-- Every complete lattice `N` is a module over `TruthQuantale`. -/
scoped instance instIsQuantaleModuleTruthQuantale (N : Type*) [CompleteLattice N] :
    IsQuantaleModule TruthQuantale N where
  sSup_smul S m := by
    have hbot : ∀ x : N, (⊥ : TruthQuantale) • x = ⊥ := fun x ↦ by
      change (⨆ (_ : False), x) = ⊥; simp
    rcases truthQuantale_eq_bot_or_eq_top (sSup S) with hs | hs
    · rw [hs, hbot]; refine (le_bot_iff.mp (iSup₂_le fun q hq ↦ ?_)).symm
      rw [le_bot_iff.mp ((le_sSup hq).trans hs.le), hbot]
    · rw [hs, truthQuantale_top_smul]
      have hex : ∃ q ∈ S, q = ⊤ := by
        by_contra h; push Not at h
        have hle : sSup S ≤ ⊥ := sSup_le fun q hq ↦
          (truthQuantale_eq_bot_or_eq_top q).elim (fun h0 ↦ h0.le) fun h1 ↦ absurd h1 (h q hq)
        exact top_ne_bot (α := TruthQuantale) (hs.symm.trans (le_bot_iff.mp hle))
      obtain ⟨_, hq₀S, rfl⟩ := hex
      refine le_antisymm ((truthQuantale_top_smul m).symm.le.trans
        (le_iSup₂ (f := fun (q : TruthQuantale) (_ : q ∈ S) ↦ q • m) ⊤ hq₀S))
        (iSup₂_le fun q _ ↦ ?_)
      rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
      · rw [hbot]; exact bot_le
      · rw [truthQuantale_top_smul]
  smul_sSup q T := by
    rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
    · change (⨆ (_ : False), sSup T) = ⨆ m ∈ T, ⨆ (_ : False), m; simp
    · simp only [truthQuantale_top_smul, sSup_eq_iSup]

/-- Acting by `⊥ : TruthQuantale` sends every element of a complete lattice to `⊥`. -/
lemma truthQuantale_bot_smul {N : Type*} [CompleteLattice N] (m : N) :
    (⊥ : TruthQuantale) • m = ⊥ := bot_smul (Q := TruthQuantale) m

end Examples

/-! ### Module Homomorphisms, Equivalences, Submodules, and Cyclic Submodules -/

/-- A homomorphism between `Q`-modules is an arbitrary-join-preserving `Q`-equivariant map. -/
structure QuantaleModuleHom (Q M N : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N] extends sSupHom M N where
  /-- Equivariance with respect to scalar multiplication by `Q`. -/
  map_smul' : ∀ (a : Q) (m : M), toFun (a • m) = a • toFun m

/-- Underlying join-preserving map of a `QuantaleModuleHom`. -/
add_decl_doc QuantaleModuleHom.tosSupHom

namespace QuantaleModuleHom

variable {Q M N K : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
  [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N]
  [CompleteLattice K] [MulAction Q K] [IsQuantaleModule Q K]

instance : FunLike (QuantaleModuleHom Q M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance : sSupHomClass (QuantaleModuleHom Q M N) M N where map_sSup f := f.map_sSup'
instance : MulActionHomClass (QuantaleModuleHom Q M N) Q M N where map_smulₛₗ f := f.map_smul'

@[simp] lemma toFun_eq_coe (f : QuantaleModuleHom Q M N) : f.toFun = f := rfl
@[simp] lemma coe_tosSupHom (f : QuantaleModuleHom Q M N) : ⇑f.tosSupHom = f := rfl
@[simp] lemma coe_mk (f : sSupHom M N) (hsmul) : ⇑(@mk Q M N _ _ _ _ _ _ _ _ _ f hsmul) = f := rfl
@[ext] lemma ext {f g : QuantaleModuleHom Q M N} (h : ∀ m, f m = g m) : f = g := DFunLike.ext f g h

lemma monotone (f : QuantaleModuleHom Q M N) : Monotone f := fun _ _ h ↦ by
  rw [← sup_eq_right] at h ⊢; rw [← map_sup, h]

variable (Q M) in
/-- Identity `Q`-module homomorphism. -/
protected def id : QuantaleModuleHom Q M M := ⟨sSupHom.id M, fun _ _ ↦ rfl⟩

@[simp, norm_cast] lemma coe_id : ⇑(QuantaleModuleHom.id Q M) = _root_.id := rfl
@[simp] lemma id_apply (m : M) : QuantaleModuleHom.id Q M m = m := rfl

/-- Composition of `Q`-module homomorphisms. -/
def comp (g : QuantaleModuleHom Q N K) (f : QuantaleModuleHom Q M N) : QuantaleModuleHom Q M K :=
  ⟨g.tosSupHom.comp f.tosSupHom, fun _ _ ↦ by simp⟩

@[simp] lemma coe_comp (g : QuantaleModuleHom Q N K) (f : QuantaleModuleHom Q M N) :
    ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : QuantaleModuleHom Q N K) (f : QuantaleModuleHom Q M N)
    (m : M) : g.comp f m = g (f m) := rfl

instance : PartialOrder (QuantaleModuleHom Q M N) := PartialOrder.lift _ DFunLike.coe_injective
instance : Bot (QuantaleModuleHom Q M N) := ⟨⟨⊥, fun _ _ ↦ by simp⟩⟩
instance : OrderBot (QuantaleModuleHom Q M N) where bot_le _ _ := bot_le
@[simp] lemma coe_bot : ⇑(⊥ : QuantaleModuleHom Q M N) = ⊥ := rfl
@[simp] lemma bot_apply (m : M) : (⊥ : QuantaleModuleHom Q M N) m = ⊥ := rfl

end QuantaleModuleHom

/-- An isomorphism between `Q`-modules is an order isomorphism that is `Q`-equivariant. -/
structure QuantaleModuleEquiv (Q M N : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N] extends M ≃o N where
  /-- Equivariance with respect to scalar multiplication by `Q`. -/
  map_smul' : ∀ (a : Q) (m : M), toFun (a • m) = a • toFun m

/-- Underlying relation isomorphism of a `QuantaleModuleEquiv`. -/
add_decl_doc QuantaleModuleEquiv.toRelIso

namespace QuantaleModuleEquiv

variable {Q M N K : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
  [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N]
  [CompleteLattice K] [MulAction Q K] [IsQuantaleModule Q K]

instance : EquivLike (QuantaleModuleEquiv Q M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact RelIso.toEquiv_injective (Equiv.ext (congrFun h₁))

instance : OrderIsoClass (QuantaleModuleEquiv Q M N) M N where map_le_map_iff e := e.map_rel_iff'
instance : MulActionHomClass (QuantaleModuleEquiv Q M N) Q M N where map_smulₛₗ e := e.map_smul'
@[ext] lemma ext {e₁ e₂ : QuantaleModuleEquiv Q M N} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (Q M) in
/-- Identity `Q`-module isomorphism. -/
protected def refl : QuantaleModuleEquiv Q M M := ⟨OrderIso.refl M, fun _ _ ↦ rfl⟩

@[simp] lemma refl_apply (m : M) : QuantaleModuleEquiv.refl Q M m = m := rfl

/-- Inverse of a `Q`-module isomorphism. -/
protected def symm (e : QuantaleModuleEquiv Q M N) : QuantaleModuleEquiv Q N M where
  toRelIso := e.toRelIso.symm
  map_smul' a n := by
    apply EquivLike.injective e
    change e (e.toRelIso.symm (a • n)) = e (a • e.toRelIso.symm n)
    rw [map_smul e]; exact (e.right_inv (a • n)).trans (congrArg (a • ·) (e.right_inv n).symm)

@[simp] lemma symm_apply_apply (e : QuantaleModuleEquiv Q M N) (m : M) :
    QuantaleModuleEquiv.symm e (e m) = m := e.left_inv m
@[simp] lemma apply_symm_apply (e : QuantaleModuleEquiv Q M N) (n : N) :
    e (QuantaleModuleEquiv.symm e n) = n := e.right_inv n
@[simp] lemma symm_symm (e : QuantaleModuleEquiv Q M N) :
    QuantaleModuleEquiv.symm (QuantaleModuleEquiv.symm e) = e := ext fun _ ↦ rfl

/-- Composition of `Q`-module isomorphisms. -/
protected def trans (e₁ : QuantaleModuleEquiv Q M N) (e₂ : QuantaleModuleEquiv Q N K) :
    QuantaleModuleEquiv Q M K where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_smul' a m := by change e₂ (e₁ (a • m)) = a • e₂ (e₁ m); rw [map_smul, map_smul]

@[simp] lemma trans_apply (e₁ : QuantaleModuleEquiv Q M N) (e₂ : QuantaleModuleEquiv Q N K)
    (m : M) : QuantaleModuleEquiv.trans e₁ e₂ m = e₂ (e₁ m) := rfl

/-- Reinterpret a `Q`-module isomorphism as a `Q`-module homomorphism. -/
def toQuantaleModuleHom (e : QuantaleModuleEquiv Q M N) : QuantaleModuleHom Q M N :=
  ⟨⟨e, map_sSup e⟩, map_smul e⟩

@[simp] lemma coe_toQuantaleModuleHom (e : QuantaleModuleEquiv Q M N) :
    ⇑e.toQuantaleModuleHom = e := rfl
@[simp] lemma toQuantaleModuleHom_apply (e : QuantaleModuleEquiv Q M N) (m : M) :
    e.toQuantaleModuleHom m = e m := rfl

/-- Upgrade a bijective `Q`-module homomorphism to a `Q`-module isomorphism. -/
noncomputable def ofBijective (f : QuantaleModuleHom Q M N) (hf : Function.Bijective f) :
    QuantaleModuleEquiv Q M N where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {m₁ m₂} := by
    change f m₁ ≤ f m₂ ↔ m₁ ≤ m₂
    rw [← sup_eq_right, ← map_sup, hf.1.eq_iff, sup_eq_right]
  map_smul' := map_smul f

@[simp] lemma ofBijective_apply (f : QuantaleModuleHom Q M N) (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := rfl

end QuantaleModuleEquiv

/-- A submodule of a `Q`-module `M` is a subset closed under arbitrary suprema and `Q`-scalar
multiplication. -/
structure QuantaleSubmodule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] where
  /-- The underlying subset of `M`. -/
  carrier : Set M
  /-- Closure under arbitrary suprema. -/
  sSup_mem' : ∀ {S : Set M}, S ⊆ carrier → sSup S ∈ carrier
  /-- Closure under scalar multiplication by `Q`. -/
  smul_mem' : ∀ (a : Q) {m : M}, m ∈ carrier → a • m ∈ carrier

namespace QuantaleSubmodule

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]

instance : SetLike (QuantaleSubmodule Q M) M where
  coe := QuantaleSubmodule.carrier
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr

instance : PartialOrder (QuantaleSubmodule Q M) := .ofSetLike (QuantaleSubmodule Q M)
@[simp] lemma mem_carrier {P : QuantaleSubmodule Q M} {m : M} : m ∈ P.carrier ↔ m ∈ P := Iff.rfl
@[ext] lemma ext {P₁ P₂ : QuantaleSubmodule Q M} (h : ∀ m, m ∈ P₁ ↔ m ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

lemma sSup_mem {P : QuantaleSubmodule Q M} {S : Set M} (hS : S ⊆ P) : sSup S ∈ P := P.sSup_mem' hS
lemma smul_mem (P : QuantaleSubmodule Q M) (a : Q) {m : M} (hm : m ∈ P) : a • m ∈ P :=
  P.smul_mem' a hm

/-- Every submodule contains `⊥` as the empty join. -/
lemma bot_mem (P : QuantaleSubmodule Q M) : (⊥ : M) ∈ P := by
  rw [← sSup_empty]; exact P.sSup_mem (Set.empty_subset _)

lemma sup_mem {P : QuantaleSubmodule Q M} {m n : M} (hm : m ∈ P) (hn : n ∈ P) : m ⊔ n ∈ P := by
  rw [← sSup_pair]; exact P.sSup_mem (Set.pair_subset hm hn)

lemma iSup_mem {P : QuantaleSubmodule Q M} {ι : Sort*} {f : ι → M} (hf : ∀ i, f i ∈ P) :
    (⨆ i, f i) ∈ P := by rw [iSup]; exact P.sSup_mem (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Intersection of a family of submodules. -/
def infSetAux (S : Set (QuantaleSubmodule Q M)) : QuantaleSubmodule Q M where
  carrier := ⋂ P ∈ S, (P : Set M)
  sSup_mem' hT := by
    simp only [Set.mem_iInter]
    exact fun P hP ↦ P.sSup_mem fun _ hm ↦ Set.mem_iInter₂.mp (hT hm) P hP
  smul_mem' a {_} hm := by
    simp only [Set.mem_iInter] at hm ⊢; exact fun P hP ↦ P.smul_mem a (hm P hP)

instance : CompleteLattice (QuantaleSubmodule Q M) where
  __ := (inferInstance : PartialOrder (QuantaleSubmodule Q M))
  bot := ⟨{⊥}, fun hS ↦ le_bot_iff.mp (sSup_le fun _ hm ↦ (Set.mem_singleton_iff.mp (hS hm)).le),
    fun a {_} hm ↦ by rw [Set.mem_singleton_iff.mp hm, smul_bot]; rfl⟩
  bot_le P _ hm := (Set.mem_singleton_iff.mp hm).symm ▸ P.bot_mem
  top := ⟨Set.univ, fun _ ↦ trivial, fun _ {_} _ ↦ trivial⟩
  le_top _ _ _ := trivial
  inf P₁ P₂ := ⟨P₁ ∩ P₂,
    fun hS ↦ ⟨P₁.sSup_mem fun _ hm ↦ (hS hm).1, P₂.sSup_mem fun _ hm ↦ (hS hm).2⟩,
    fun a {_} hm ↦ ⟨P₁.smul_mem a hm.1, P₂.smul_mem a hm.2⟩⟩
  inf_le_left _ _ _ hm := hm.1
  inf_le_right _ _ _ hm := hm.2
  le_inf _ _ _ h1 h2 _ hm := ⟨h1 hm, h2 hm⟩
  sup P₁ P₂ := infSetAux {P : QuantaleSubmodule Q M | P₁ ≤ P ∧ P₂ ≤ P}
  le_sup_left _ _ _ hm := Set.mem_iInter₂.mpr fun _ hP ↦ hP.1 hm
  le_sup_right _ _ _ hm := Set.mem_iInter₂.mpr fun _ hP ↦ hP.2 hm
  sup_le _ _ P h1 h2 _ hm := Set.mem_iInter₂.mp hm P ⟨h1, h2⟩
  sInf := infSetAux
  isGLB_sInf _ := ⟨fun P hP _ hm ↦ Set.mem_iInter₂.mp hm P hP,
    fun _ hP _ hm ↦ Set.mem_iInter₂.mpr fun _ hR ↦ hP hR hm⟩
  sSup S := infSetAux {R : QuantaleSubmodule Q M | ∀ P ∈ S, P ≤ R}
  isLUB_sSup _ := ⟨fun P hP _ hm ↦ Set.mem_iInter₂.mpr fun _ hR ↦ hR P hP hm,
    fun R hR _ hm ↦ Set.mem_iInter₂.mp hm R fun _ hP ↦ hR hP⟩

@[simp, grind =] lemma mem_bot {m : M} : m ∈ (⊥ : QuantaleSubmodule Q M) ↔ m = ⊥ := Iff.rfl
@[simp] lemma coe_bot_set : ((⊥ : QuantaleSubmodule Q M) : Set M) = {⊥} := rfl
@[simp] lemma mem_top (m : M) : m ∈ (⊤ : QuantaleSubmodule Q M) := trivial
@[simp] lemma coe_top_set : ((⊤ : QuantaleSubmodule Q M) : Set M) = Set.univ := rfl

lemma eq_bot_iff {P : QuantaleSubmodule Q M} : P = ⊥ ↔ ∀ m ∈ P, m = ⊥ := by
  refine ⟨fun h m hm ↦ ?_, fun h ↦ ext fun m ↦ ⟨fun hm ↦ mem_bot.mpr (h m hm),
    fun hm ↦ (mem_bot.mp hm).symm ▸ P.bot_mem⟩⟩
  rw [h] at hm; exact mem_bot.mp hm

lemma eq_top_iff {P : QuantaleSubmodule Q M} : P = ⊤ ↔ ∀ m : M, m ∈ P :=
  ⟨fun h m ↦ h ▸ mem_top m, fun h ↦ ext fun m ↦ ⟨fun _ ↦ mem_top m, fun _ ↦ h m⟩⟩

instance (P : QuantaleSubmodule Q M) : CompleteLattice P where
  __ := (inferInstance : PartialOrder P)
  bot := ⟨⊥, P.bot_mem⟩
  bot_le _ := bot_le
  top := ⟨sSup (P : Set M), P.sSup_mem Set.Subset.rfl⟩
  le_top x := le_sSup x.2
  sup x y := ⟨x.1 ⊔ y.1, P.sup_mem x.2 y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨sSup {m : M | m ∈ P ∧ m ≤ x.1 ∧ m ≤ y.1}, P.sSup_mem fun _ hm ↦ hm.1⟩
  inf_le_left _ _ := sSup_le fun _ hm ↦ hm.2.1
  inf_le_right _ _ := sSup_le fun _ hm ↦ hm.2.2
  le_inf z _ _ hzx hzy := le_sSup ⟨z.2, hzx, hzy⟩
  sSup S := ⟨sSup (Subtype.val '' S), P.sSup_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
  isLUB_sSup _ := ⟨fun x hx ↦ le_sSup ⟨x, hx, rfl⟩,
    fun _ hz ↦ sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  sInf S := ⟨sSup {m : M | m ∈ P ∧ ∀ x ∈ S, m ≤ x.1}, P.sSup_mem fun _ hm ↦ hm.1⟩
  isGLB_sInf _ := ⟨fun x hx ↦ sSup_le fun _ hm ↦ hm.2 x hx,
    fun z hz ↦ le_sSup ⟨z.2, fun _ hx ↦ hz hx⟩⟩

instance (P : QuantaleSubmodule Q M) : MulAction Q P where
  smul a x := ⟨a • x.1, P.smul_mem a x.2⟩
  one_smul x := Subtype.ext (one_smul Q x.1)
  mul_smul a b x := Subtype.ext (mul_smul a b x.1)

@[simp] lemma coe_bot (P : QuantaleSubmodule Q M) : ((⊥ : P) : M) = ⊥ := rfl
@[simp] lemma coe_sup (P : QuantaleSubmodule Q M) (x y : P) :
    ((x ⊔ y : P) : M) = (x : M) ⊔ (y : M) := rfl
@[simp] lemma coe_sSup (P : QuantaleSubmodule Q M) (S : Set P) :
    ((sSup S : P) : M) = sSup (Subtype.val '' S) := rfl
@[simp] lemma coe_iSup (P : QuantaleSubmodule Q M) {ι : Sort*} (f : ι → P) :
    ((⨆ i, f i : P) : M) = ⨆ i, (f i : M) := by
  change sSup (Subtype.val '' Set.range f) = ⨆ i, (f i : M); rw [← Set.range_comp]; rfl
@[simp] lemma coe_smul (P : QuantaleSubmodule Q M) (a : Q) (x : P) :
    ((a • x : P) : M) = a • x := rfl

instance (P : QuantaleSubmodule Q M) : IsQuantaleModule Q P where
  sSup_smul _ _ := Subtype.ext (by simp only [coe_smul, IsQuantaleModule.sSup_smul, coe_iSup])
  smul_sSup _ _ := Subtype.ext (by
    simp only [coe_smul, coe_sSup, IsQuantaleModule.smul_sSup, iSup_image, coe_iSup])

/-- Canonical injective `Q`-module homomorphism from a submodule `P` into `M`. -/
def subtype (P : QuantaleSubmodule Q M) : QuantaleModuleHom Q P M :=
  ⟨⟨Subtype.val, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] lemma subtype_apply (P : QuantaleSubmodule Q M) (x : P) : P.subtype x = (x : M) := rfl
lemma subtype_injective (P : QuantaleSubmodule Q M) : Function.Injective P.subtype :=
  Subtype.val_injective

variable (Q) in
/-- The `Q`-submodule of `M` generated by a subset `S ⊆ M`. -/
def span (S : Set M) : QuantaleSubmodule Q M := sInf {P : QuantaleSubmodule Q M | S ⊆ P}

lemma subset_span {S : Set M} : S ⊆ (span Q S : Set M) :=
  fun _ hm ↦ Set.mem_iInter₂.mpr fun _ hP ↦ hP hm

@[simp] lemma span_le {S : Set M} {P : QuantaleSubmodule Q M} : span Q S ≤ P ↔ S ⊆ P :=
  ⟨fun h _ hm ↦ h (subset_span hm), fun h ↦ sInf_le h⟩

end QuantaleSubmodule

namespace QuantaleModuleHom

variable {Q M N : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
  [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N]

/-- The image of a `Q`-module homomorphism `f` as a submodule of `N`. -/
def range (f : QuantaleModuleHom Q M N) : QuantaleSubmodule Q N where
  carrier := Set.range f
  sSup_mem' {S} hS := ⟨sSup (f ⁻¹' S), by rw [map_sSup, Set.image_preimage_eq_iff.mpr hS]⟩
  smul_mem' a := by rintro _ ⟨m, rfl⟩; exact ⟨a • m, map_smul f a m⟩

@[simp] lemma coe_range (f : QuantaleModuleHom Q M N) : (f.range : Set N) = Set.range f := rfl
@[simp, grind =] lemma mem_range {f : QuantaleModuleHom Q M N} {n : N} :
    n ∈ f.range ↔ ∃ m : M, f m = n := Iff.rfl

/-- The kernel `{m : M | f m = ⊥}` of a `Q`-module homomorphism `f` as a submodule of `M`. -/
def ker (f : QuantaleModuleHom Q M N) : QuantaleSubmodule Q M where
  carrier := {m : M | f m = ⊥}
  sSup_mem' {S} hS := by
    change f (sSup S) = ⊥; rw [map_sSup]
    exact le_bot_iff.mp (sSup_le (by rintro _ ⟨m, hm, rfl⟩; exact (hS hm).le))
  smul_mem' a {m} hm := by change f (a • m) = ⊥; rw [map_smul, hm, smul_bot]

@[simp, grind =] lemma mem_ker {f : QuantaleModuleHom Q M N} {m : M} : m ∈ f.ker ↔ f m = ⊥ :=
  Iff.rfl

/-- Codomain restriction of a `Q`-module homomorphism `f` to `f.range`. -/
def rangeRestrict (f : QuantaleModuleHom Q M N) : QuantaleModuleHom Q M f.range where
  toFun m := ⟨f m, m, rfl⟩
  map_sSup' S := Subtype.ext (by
    change f (sSup S) = sSup (Subtype.val '' ((fun m ↦ (⟨f m, m, rfl⟩ : f.range)) '' S))
    rw [map_sSup, Set.image_image])
  map_smul' a m := Subtype.ext (map_smul f a m)

@[simp] lemma coe_rangeRestrict_apply (f : QuantaleModuleHom Q M N) (m : M) :
    (f.rangeRestrict m : N) = f m := rfl

/-- An injective `Q`-module homomorphism induces a `Q`-module isomorphism onto its image. -/
noncomputable def equivRangeOfInjective {f : QuantaleModuleHom Q M N}
    (hinj : Function.Injective f) : QuantaleModuleEquiv Q M f.range :=
  QuantaleModuleEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, m, rfl⟩ ↦ ⟨m, rfl⟩⟩

@[simp] lemma coe_equivRangeOfInjective_apply {f : QuantaleModuleHom Q M N}
    (hinj : Function.Injective f) (m : M) : (f.equivRangeOfInjective hinj m : N) = f m := rfl

end QuantaleModuleHom

section CyclicSubmodule

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]

variable (Q) in
/-- The cyclic `Q`-submodule `⟨m⟩` of `M` generated by `m : M`. -/
def cyclicSubmodule (m : M) : QuantaleSubmodule Q M := QuantaleSubmodule.span Q {m}

/-- Explicit orbit description of the cyclic submodule generated by `m`:
`(cyclicSubmodule Q m : Set M) = {x : M | ∃ a : Q, a • m = x}`. -/
theorem coe_cyclicSubmodule (m : M) :
    (cyclicSubmodule Q m : Set M) = {x : M | ∃ a : Q, a • m = x} := by
  let P₀ : QuantaleSubmodule Q M :=
    { carrier := {x : M | ∃ a : Q, a • m = x}
      sSup_mem' := fun {S} hS ↦ ⟨sSup {a : Q | a • m ∈ S}, by
        rw [IsQuantaleModule.sSup_smul]
        refine le_antisymm (iSup₂_le fun a (ha : a • m ∈ S) ↦ le_sSup ha) (sSup_le fun x hx ↦ ?_)
        obtain ⟨a, rfl⟩ := hS hx
        exact le_iSup₂ (f := fun (b : Q) (_ : b • m ∈ S) ↦ b • m) a hx⟩
      smul_mem' := by rintro b _ ⟨a, rfl⟩; exact ⟨b * a, mul_smul b a m⟩ }
  have hle : cyclicSubmodule Q m ≤ P₀ :=
    QuantaleSubmodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨1, one_smul Q m⟩)
  have hge : P₀ ≤ cyclicSubmodule Q m := fun _ ⟨a, ha⟩ ↦
    ha ▸ (cyclicSubmodule Q m).smul_mem a (QuantaleSubmodule.subset_span rfl)
  exact congrArg SetLike.coe (le_antisymm hle hge)

@[simp, grind =] lemma mem_cyclicSubmodule_iff {m x : M} :
    x ∈ cyclicSubmodule Q m ↔ ∃ a : Q, a • m = x := by
  rw [← SetLike.mem_coe, coe_cyclicSubmodule]; rfl

lemma mem_self_cyclicSubmodule (m : M) : m ∈ cyclicSubmodule Q m :=
  mem_cyclicSubmodule_iff.mpr ⟨1, one_smul Q m⟩

@[simp] lemma cyclicSubmodule_le_iff {m : M} {P : QuantaleSubmodule Q M} :
    cyclicSubmodule Q m ≤ P ↔ m ∈ P := by
  rw [cyclicSubmodule, QuantaleSubmodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- The cyclic submodule generated by `⊥` is the zero submodule `⊥ = {⊥}`. -/
@[simp] lemma cyclicSubmodule_bot : cyclicSubmodule Q (⊥ : M) = ⊥ := by ext x; simp [eq_comm]

end CyclicSubmodule

/-! ### Simple, Faithful, and Strongly Faithful Modules and Annihilators -/

/-- A `Q`-module `M` is *simple* if its only submodules are `⊥` (`{⊥}`) and `⊤` (`M`). -/
class IsSimpleQuantaleModule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] : Prop where
  /-- Every submodule of `M` is either `⊥` or `⊤`. -/
  eq_bot_or_eq_top : ∀ P : QuantaleSubmodule Q M, P = ⊥ ∨ P = ⊤

/-- A `Q`-module `M` is *faithful* if only `⊥ : Q` annihilates every element of `M`. -/
class IsFaithfulQuantaleModule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] : Prop where
  /-- If `a • m = ⊥` for all `m : M`, then `a = ⊥`. -/
  eq_bot_of_forall_smul_eq_bot : ∀ ⦃a : Q⦄, (∀ m : M, a • m = ⊥) → a = ⊥

/-- A `Q`-module `M` is *strongly faithful* if distinct scalars act distinctly on `M`. -/
class IsStronglyFaithfulQuantaleModule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] : Prop where
  /-- If `a • m = b • m` for all `m : M`, then `a = b`. -/
  eq_of_forall_smul_eq : ∀ ⦃a b : Q⦄, (∀ m : M, a • m = b • m) → a = b

section SimpleFaithful

variable {Q M N : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
  [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N]

lemma isSimpleQuantaleModule_iff :
    IsSimpleQuantaleModule Q M ↔ ∀ P : QuantaleSubmodule Q M, P = ⊥ ∨ P = ⊤ :=
  ⟨fun h ↦ h.eq_bot_or_eq_top, fun h ↦ ⟨h⟩⟩

/-- A `Q`-module `M` is simple if and only if every nonzero element `m ≠ ⊥` generates all of `M`. -/
theorem isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top :
    IsSimpleQuantaleModule Q M ↔ ∀ m : M, m ≠ ⊥ → cyclicSubmodule Q m = ⊤ := by
  refine ⟨fun h m hm ↦ (h.eq_bot_or_eq_top (cyclicSubmodule Q m)).resolve_left fun hbot ↦
    hm (QuantaleSubmodule.mem_bot.mp (hbot ▸ mem_self_cyclicSubmodule m)), fun h ↦ ⟨fun P ↦ ?_⟩⟩
  classical
  refine if hP : P = ⊥ then Or.inl hP else Or.inr ?_
  have hex : ∃ m ∈ P, m ≠ ⊥ := by
    by_contra hall; push Not at hall; exact hP (QuantaleSubmodule.eq_bot_iff.mpr hall)
  obtain ⟨m, hmP, hmne⟩ := hex
  exact top_unique ((h m hmne).symm.le.trans (cyclicSubmodule_le_iff.mpr hmP))

/-- In a simple `Q`-module `M`, for any `m ≠ ⊥` and `n : M`, there exists `a : Q` with `a • m = n`.
-/
lemma IsSimpleQuantaleModule.exists_smul_eq [IsSimpleQuantaleModule Q M] {m : M} (hm : m ≠ ⊥)
    (n : M) : ∃ a : Q, a • m = n := by
  have htop := isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top.mp ‹_› m hm
  exact mem_cyclicSubmodule_iff.mp (htop ▸ QuantaleSubmodule.mem_top n)

/-- Simplicity of `Q`-modules is preserved along `Q`-module isomorphisms. -/
lemma QuantaleModuleEquiv.isSimpleQuantaleModule (e : QuantaleModuleEquiv Q M N)
    [IsSimpleQuantaleModule Q M] : IsSimpleQuantaleModule Q N := by
  rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
  intro n hn
  have hm : QuantaleModuleEquiv.symm e n ≠ ⊥ := fun h ↦ hn (by simpa using congrArg e h)
  refine QuantaleSubmodule.eq_top_iff.mpr fun y ↦ ?_
  obtain ⟨a, ha⟩ :=
    IsSimpleQuantaleModule.exists_smul_eq (Q := Q) hm (QuantaleModuleEquiv.symm e y)
  refine mem_cyclicSubmodule_iff.mpr ⟨a, ?_⟩
  rw [← e.apply_symm_apply n, ← map_smul e, ha, e.apply_symm_apply]

lemma QuantaleModuleEquiv.isSimpleQuantaleModule_iff (e : QuantaleModuleEquiv Q M N) :
    IsSimpleQuantaleModule Q M ↔ IsSimpleQuantaleModule Q N :=
  ⟨fun _ ↦ e.isSimpleQuantaleModule, fun _ ↦ (QuantaleModuleEquiv.symm e).isSimpleQuantaleModule⟩

lemma isFaithfulQuantaleModule_iff :
    IsFaithfulQuantaleModule Q M ↔ ∀ ⦃a : Q⦄, (∀ m : M, a • m = ⊥) → a = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_forall_smul_eq_bot, fun h ↦ ⟨h⟩⟩

lemma isStronglyFaithfulQuantaleModule_iff :
    IsStronglyFaithfulQuantaleModule Q M ↔ ∀ ⦃a b : Q⦄, (∀ m : M, a • m = b • m) → a = b :=
  ⟨fun h ↦ h.eq_of_forall_smul_eq, fun h ↦ ⟨h⟩⟩

/-- Every strongly faithful `Q`-module is faithful (specializing `a • m = b • m` to `b = ⊥`). -/
instance instIsFaithfulOfIsStronglyFaithful [IsStronglyFaithfulQuantaleModule Q M] :
    IsFaithfulQuantaleModule Q M where
  eq_bot_of_forall_smul_eq_bot a ha :=
    IsStronglyFaithfulQuantaleModule.eq_of_forall_smul_eq (M := M) fun m ↦ by rw [ha m, bot_smul]

/-- Any faithful module over a nontrivial unital quantale is nontrivial. -/
lemma IsFaithfulQuantaleModule.nontrivial [Nontrivial Q] [IsFaithfulQuantaleModule Q M] :
    Nontrivial M := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact one_ne_bot (Q := Q) (IsFaithfulQuantaleModule.eq_bot_of_forall_smul_eq_bot (Q := Q) (M := M)
    fun _ ↦ Subsingleton.elim _ _)

/-- Faithfulness is preserved along `Q`-module isomorphisms. -/
lemma QuantaleModuleEquiv.isFaithfulQuantaleModule (e : QuantaleModuleEquiv Q M N)
    [IsFaithfulQuantaleModule Q M] : IsFaithfulQuantaleModule Q N where
  eq_bot_of_forall_smul_eq_bot a ha :=
    IsFaithfulQuantaleModule.eq_bot_of_forall_smul_eq_bot (M := M) fun m ↦ by
      apply EquivLike.injective e; rw [map_smul, ha (e m), map_bot]

lemma QuantaleModuleEquiv.isFaithfulQuantaleModule_iff (e : QuantaleModuleEquiv Q M N) :
    IsFaithfulQuantaleModule Q M ↔ IsFaithfulQuantaleModule Q N :=
  ⟨fun _ ↦ e.isFaithfulQuantaleModule,
    fun _ ↦ (QuantaleModuleEquiv.symm e).isFaithfulQuantaleModule⟩

/-- Strong faithfulness is preserved along `Q`-module isomorphisms. -/
lemma QuantaleModuleEquiv.isStronglyFaithfulQuantaleModule (e : QuantaleModuleEquiv Q M N)
    [IsStronglyFaithfulQuantaleModule Q M] : IsStronglyFaithfulQuantaleModule Q N where
  eq_of_forall_smul_eq a b hab :=
    IsStronglyFaithfulQuantaleModule.eq_of_forall_smul_eq (M := M) fun m ↦ by
      apply EquivLike.injective e; rw [map_smul, map_smul, hab (e m)]

lemma QuantaleModuleEquiv.isStronglyFaithfulQuantaleModule_iff (e : QuantaleModuleEquiv Q M N) :
    IsStronglyFaithfulQuantaleModule Q M ↔ IsStronglyFaithfulQuantaleModule Q N :=
  ⟨fun _ ↦ e.isStronglyFaithfulQuantaleModule,
    fun _ ↦ (QuantaleModuleEquiv.symm e).isStronglyFaithfulQuantaleModule⟩

variable (Q M) in
/-- The *annihilator* of a `Q`-module `M`, realized as a `Q`-submodule of `Q` whose underlying
subset is `(toEndHom Q M).ker = {a : Q | ∀ m : M, a • m = ⊥}`. -/
noncomputable def annihilator : QuantaleSubmodule Q Q where
  carrier := (toEndHom Q M).ker
  sSup_mem' {S} hS := by
    rw [QuantaleHom.mem_ker, map_sSup]
    exact le_bot_iff.mp (sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact (hS ha).le))
  smul_mem' b {a} ha := by
    rw [QuantaleHom.mem_ker] at ha ⊢; change toEndHom Q M (b * a) = ⊥
    rw [map_mul, ha, Quantale.mul_bot]

variable (Q M) in
lemma coe_annihilator_eq_ker : (annihilator Q M : Set Q) = (toEndHom Q M).ker := rfl

@[simp, grind =] lemma mem_annihilator_iff {a : Q} : a ∈ annihilator Q M ↔ ∀ m : M, a • m = ⊥ := by
  change toEndHom Q M a = ⊥ ↔ ∀ m : M, a • m = ⊥; simp [sSupHom.ext_iff]

lemma mul_mem_annihilator_right {a : Q} (ha : a ∈ annihilator Q M) (b : Q) :
    a * b ∈ annihilator Q M := by
  rw [mem_annihilator_iff] at ha ⊢; intro m; rw [mul_smul, ha (b • m)]

lemma mul_mem_annihilator_left (b : Q) {a : Q} (ha : a ∈ annihilator Q M) :
    b * a ∈ annihilator Q M := (annihilator Q M).smul_mem b ha

/-- A `Q`-module `M` is faithful if and only if `toEndHom Q M` has trivial kernel `{⊥}`. -/
theorem isFaithfulQuantaleModule_iff_ker_toEndHom_eq_singleton_bot :
    IsFaithfulQuantaleModule Q M ↔ (toEndHom Q M).ker = {⊥} := by
  rw [isFaithfulQuantaleModule_iff, Set.ext_iff]
  simp only [QuantaleHom.mem_ker, sSupHom.ext_iff, toEndHom_apply, sSupHom.bot_apply,
    Set.mem_singleton_iff]
  exact ⟨fun h a ↦ ⟨fun ha ↦ h ha, fun ha m ↦ by rw [ha, bot_smul]⟩, fun h _ ha ↦ (h _).mp ha⟩

/-- A `Q`-module `M` is faithful if and only if its annihilator equals `⊥` (`{⊥}`). -/
theorem isFaithfulQuantaleModule_iff_annihilator_eq_bot :
    IsFaithfulQuantaleModule Q M ↔ annihilator Q M = ⊥ := by
  rw [isFaithfulQuantaleModule_iff_ker_toEndHom_eq_singleton_bot, ← coe_annihilator_eq_ker,
    ← QuantaleSubmodule.coe_bot_set (Q := Q) (M := Q), SetLike.coe_set_eq]

/-- A `Q`-module `M` is strongly faithful if and only if `toEndHom Q M` is injective. -/
theorem isStronglyFaithfulQuantaleModule_iff_injective_toEndHom :
    IsStronglyFaithfulQuantaleModule Q M ↔ Function.Injective (toEndHom Q M) := by
  rw [isStronglyFaithfulQuantaleModule_iff]; simp [Function.Injective, sSupHom.ext_iff]

end SimpleFaithful

/-! ### Concrete Witnesses for Simple and Strongly Faithful Modules -/

/-- Every unital quantale `Q` is strongly faithful as a module over itself. -/
instance instIsStronglyFaithfulQuantaleModuleSelf (Q : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] : IsStronglyFaithfulQuantaleModule Q Q where
  eq_of_forall_smul_eq _ _ hab := by simpa using hab 1

/-- `TruthQuantale` is a simple module over itself. -/
instance instIsSimpleQuantaleModuleTruthQuantaleSelf :
    IsSimpleQuantaleModule TruthQuantale TruthQuantale := by
  rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]; intro q hq
  rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
  · exact absurd rfl hq
  · exact QuantaleSubmodule.eq_top_iff.mpr fun x ↦ mem_cyclicSubmodule_iff.mpr ⟨x, mul_one x⟩

/-- Every nontrivial complete lattice `N` is strongly faithful over `TruthQuantale`. -/
scoped instance instIsStronglyFaithfulTruthQuantale (N : Type*) [CompleteLattice N] [Nontrivial N] :
    IsStronglyFaithfulQuantaleModule TruthQuantale N where
  eq_of_forall_smul_eq a b hab := by
    have htop := hab ⊤
    rcases truthQuantale_eq_bot_or_eq_top a with rfl | rfl <;>
      rcases truthQuantale_eq_bot_or_eq_top b with rfl | rfl
    · rfl
    · rw [bot_smul, truthQuantale_top_smul] at htop; exact absurd htop.symm top_ne_bot
    · rw [truthQuantale_top_smul, bot_smul] at htop; exact absurd htop top_ne_bot
    · rfl

end Papers.arxiv_2506_08124
