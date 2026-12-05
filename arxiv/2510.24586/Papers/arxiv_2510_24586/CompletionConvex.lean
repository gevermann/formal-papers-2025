module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Botur, Ivan Chajda, Helmut Länger,
   "Operators on complemented posets", arXiv:2510.24586, https://arxiv.org/abs/2510.24586.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24586.Basic
public import PaperLib.Order.Lattice.MacNeilleCompletion
public import Mathlib.Data.Fintype.Powerset

/-!
# Dedekind–MacNeille Completion Orthogonality and Convex Subsets

Section 5 of Michal Botur, Ivan Chajda, and Helmut Länger, *Operators on complemented posets*
(`arXiv:2510.24586`): Dedekind–MacNeille orthogonality, convex subsets under the Egli–Milner
order, convex hulls, the 12-element poset of nonempty convex subsets of `Bool × Bool`, and
setwise orthogonality vs. orthogonality of convex hulls.

## Main declarations

- `dedekindCut_iSup_left`, `dedekindCut_iInf_left`, `dedekindCut_sup_left`, `dedekindCut_inf_left`,
  `isLUB_image_principal_iff`, `isGLB_image_principal_iff`,
  `isCompl_principal_iff_isCompl_dedekindCut`: completion operations and principal cuts.
- `isCompl_dedekindCut_iff`, `isCompl_normalCut_iff`: Theorem 5.1.
- `ConvexSet`, `NonemptyConvexSet`, `egliMilnerLe`, `convexHullSet`, `convexHull`,
  `nonemptyConvexHull`, `instPartialOrderConvexSet`, `instPartialOrderNonemptyConvexSet`,
  `instBoundedOrderNonemptyConvexSet`: Lemmas 5.2–5.3 (`\label{lem2}`).
- `Fig9Poset`, `fig9PosetOrderIsoBoolProdBool`, `fig9Poset_nonemptyConvexSet_card`,
  `boolProdBool_nonemptyConvexSet_card`, `Fig9Poset.covBy_edges`, `Fig9Poset.hasse_chains`,
  `Fig9Poset.incomparabilities`: Example 5.4 (Figs. 9–10).
- `setIsCompl`, `setIsCompl_iff_isCompl_nonemptyConvexHull`, `fig9Poset_isCompl_ca_cb`: Theorem 5.5.

## Source correspondence

`Bot_Cha_Lae_Operators_on_complemented_posets.tex`
(`arXiv:2510.24586`, Section 5, lines 1082–1242): lines 1090–1100 (completion lattice),
1104–1114 (Theorem 5.1), 1116–1133 (Lemma 5.2), 1135–1153 (Lemma 5.3), 1155–1227 (Example 5.4),
1229–1242 (Theorem 5.5).
-/

@[expose] public section

namespace Papers.arxiv_2510_24586

/-! ### Dedekind–MacNeille completion orthogonality -/

section DedekindMacNeilleOrthogonality

section LatticeOps
variable {P : Type*} [PartialOrder P]

/-- Left set of an indexed supremum in `DedekindCut P` equals `Order.dmClosure P` of the union.
-/
theorem dedekindCut_iSup_left {ι : Sort*} (f : ι → DedekindCut P) :
    (⨆ i, f i).left = Order.dmClosure P (⋃ i, (f i).left) := by
  have h : upperBounds (⋃ i, (f i).left) = ⋂ i, (f i).right := Set.ext fun x ↦ by
    simp only [mem_upperBounds, Set.mem_iUnion, forall_exists_index, Set.mem_iInter]
    exact ⟨fun hx i ↦ (f i).upperBounds_left ▸ fun _ hy ↦ hx _ i hy,
      fun hx _ i hy ↦ ((f i).upperBounds_left ▸ hx i) hy⟩
  change (⨆ i, f i).extent = _
  rw [Concept.extent_iSup, Order.dmClosure_apply, h]; rfl

/-- Left set of an indexed infimum in `DedekindCut P` equals the intersection of left sets. -/
theorem dedekindCut_iInf_left {ι : Sort*} (f : ι → DedekindCut P) :
    (⨅ i, f i).left = ⋂ i, (f i).left := Concept.extent_iInf f

/-- Left set of a binary join in `DedekindCut P` equals `Order.dmClosure P (A.left ∪ B.left)`. -/
theorem dedekindCut_sup_left (A B : DedekindCut P) :
    (A ⊔ B).left = Order.dmClosure P (A.left ∪ B.left) := by
  have hsup : A ⊔ B = ⨆ b : Bool, cond b A B := le_antisymm
    (sup_le (le_iSup (fun b ↦ cond b A B) true) (le_iSup (fun b ↦ cond b A B) false))
    (iSup_le fun b ↦ by cases b <;> simp)
  rw [hsup, dedekindCut_iSup_left]; congr 1; ext x
  simp only [Set.mem_iUnion, Set.mem_union, Bool.exists_bool, Bool.cond_false, Bool.cond_true,
    or_comm]

/-- Left set of a binary meet in `DedekindCut P` equals `A.left ∩ B.left`. -/
theorem dedekindCut_inf_left (A B : DedekindCut P) : (A ⊓ B).left = A.left ∩ B.left := rfl

/-- `DedekindCut.principal x` is the supremum of `DedekindCut.principal '' S` iff `x` is the
supremum of `S` in `P`. -/
theorem isLUB_image_principal_iff {S : Set P} {x : P} :
    IsLUB (DedekindCut.principal '' S) (DedekindCut.principal x) ↔ IsLUB S x := by
  refine ⟨fun ⟨hup, hmin⟩ ↦ ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩, DedekindCut.isLUB_image_principal⟩
  · exact DedekindCut.principal_le_principal.mp (hup (Set.mem_image_of_mem _ hs))
  · exact DedekindCut.principal_le_principal.mp <| hmin <| by
      rintro _ ⟨s, hs, rfl⟩; exact DedekindCut.principal_le_principal.mpr (hu hs)

/-- `DedekindCut.principal x` is the infimum of `DedekindCut.principal '' S` iff `x` is the
infimum of `S` in `P`. -/
theorem isGLB_image_principal_iff {S : Set P} {x : P} :
    IsGLB (DedekindCut.principal '' S) (DedekindCut.principal x) ↔ IsGLB S x := by
  refine ⟨fun ⟨hlo, hmax⟩ ↦ ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩, DedekindCut.isGLB_image_principal⟩
  · exact DedekindCut.principal_le_principal.mp (hlo (Set.mem_image_of_mem _ hs))
  · exact DedekindCut.principal_le_principal.mp <| hmax <| by
      rintro _ ⟨s, hs, rfl⟩; exact DedekindCut.principal_le_principal.mpr (hu hs)

end LatticeOps

section BoundedCompl
variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Two elements `a` and `b` are complements in `P` iff their principal cuts are complements in
`DedekindCut P`. -/
theorem isCompl_principal_iff_isCompl_dedekindCut (a b : P) :
    IsCompl a b ↔ IsCompl (DedekindCut.principal a) (DedekindCut.principal b) := by
  simp only [isCompl_iff, Disjoint, Codisjoint]
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨fun C hCa hCb ↦ ?_, fun C haC hbC ↦ ?_⟩,
    fun ⟨hd, hc⟩ ↦ ⟨fun z hza hzb ↦ ?_, fun z haz hbz ↦ ?_⟩⟩
  · rw [← DedekindCut.principal_bot, ← DedekindCut.left_subset_left_iff, DedekindCut.left_principal]
    rw [← DedekindCut.left_subset_left_iff, DedekindCut.left_principal] at hCa hCb
    exact fun z hz ↦ hd (hCa hz) (hCb hz)
  · rw [← DedekindCut.principal_top, DedekindCut.principal_le_iff, ← C.lowerBounds_right]
    intro u hu; rw [← C.upperBounds_left] at hu
    exact hc (hu (DedekindCut.principal_le_iff.mp haC)) (hu (DedekindCut.principal_le_iff.mp hbC))
  · rw [← DedekindCut.principal_le_principal, DedekindCut.principal_bot]
    exact hd (DedekindCut.principal_le_principal.mpr hza)
      (DedekindCut.principal_le_principal.mpr hzb)
  · rw [← DedekindCut.principal_le_principal, DedekindCut.principal_top]
    exact hc (DedekindCut.principal_le_principal.mpr haz)
      (DedekindCut.principal_le_principal.mpr hbz)

/-- Two Dedekind cuts `A` and `B` are complements in `DedekindCut P` iff `⊤` is the supremum of
`A.left ∪ B.left` and every `x ∈ A.left`, `y ∈ B.left` satisfy `IsGLB {x, y} ⊥`. -/
theorem isCompl_dedekindCut_iff (A B : DedekindCut P) :
    IsCompl A B ↔
      IsLUB (A.left ∪ B.left) (⊤ : P) ∧
        ∀ x ∈ A.left, ∀ y ∈ B.left, IsGLB {x, y} (⊥ : P) := by
  have hsupR : (A ⊔ B).right = A.right ∩ B.right := Concept.intent_sup A B
  rw [isCompl_iff, disjoint_iff_inf_le, codisjoint_iff_le_sup]
  refine ⟨fun ⟨hinf, hsup⟩ ↦ ⟨⟨top_mem_upperBounds _, fun u hu ↦ ?_⟩, fun x hx y hy ↦
    ⟨bot_mem_lowerBounds _, fun z hz ↦ ?_⟩⟩, fun ⟨hlub, hglb⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← DedekindCut.principal_top, DedekindCut.principal_le_iff, ← (A ⊔ B).lowerBounds_right]
      at hsup
    exact hsup <| by
      rw [hsupR, ← A.upperBounds_left, ← B.upperBounds_left, ← upperBounds_union]; exact hu
  · rw [← DedekindCut.principal_bot, ← DedekindCut.left_subset_left_iff,
      DedekindCut.left_principal, dedekindCut_inf_left] at hinf
    exact hinf ⟨A.isLowerSet_left (hz (Set.mem_insert x {y})) hx,
      B.isLowerSet_left (hz (Set.mem_insert_of_mem x rfl)) hy⟩
  · rw [← DedekindCut.principal_bot, ← DedekindCut.left_subset_left_iff,
      DedekindCut.left_principal, dedekindCut_inf_left]
    rintro z ⟨hzA, hzB⟩
    exact (hglb z hzA z hzB).2 fun _ h ↦ by rcases h with rfl | rfl <;> exact le_rfl
  · rw [← DedekindCut.principal_top, DedekindCut.principal_le_iff, ← (A ⊔ B).lowerBounds_right]
    intro u hu
    rw [hsupR, ← A.upperBounds_left, ← B.upperBounds_left, ← upperBounds_union] at hu
    exact hlub.2 hu

/-- File-local bounded order on `{S : Set P // Order.IsNormalCut S}` ordered by inclusion,
sharing `Subtype.partialOrder`, with bottom `Set.Iic ⊥` and top `Set.univ`. -/
local instance instBoundedOrderNormalCut : BoundedOrder {S : Set P // Order.IsNormalCut S} where
  bot := ⟨Set.Iic ⊥, Order.isNormalCut_Iic ⊥⟩
  bot_le S _ hx := Order.isNormalCut_iff.mp S.2 ▸ fun _ _ ↦ (Set.mem_Iic.mp hx).trans bot_le
  top := ⟨Set.univ, Order.isNormalCut_univ⟩
  le_top _ := Set.subset_univ _

private lemma coe_bot_normalCut :
    ((⊥ : {S : Set P // Order.IsNormalCut S}) : Set P) = Set.Iic ⊥ := rfl
private lemma coe_top_normalCut :
    ((⊤ : {S : Set P // Order.IsNormalCut S}) : Set P) = Set.univ := rfl

private lemma isCompl_orderIso_iff {α β : Type*} [PartialOrder α] [BoundedOrder α]
    [PartialOrder β] [BoundedOrder β] (e : α ≃o β) (x y : α) :
    IsCompl (e x) (e y) ↔ IsCompl x y := by
  have hb : e ⊥ = ⊥ := le_bot_iff.mp ((e.monotone bot_le).trans_eq (e.apply_symm_apply ⊥))
  have ht : e ⊤ = ⊤ := top_le_iff.mp ((e.apply_symm_apply ⊤).symm.trans_le (e.monotone le_top))
  simp only [isCompl_iff, Disjoint, Codisjoint]
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨fun z h₁ h₂ ↦ ?_, fun z h₁ h₂ ↦ ?_⟩,
    fun ⟨hd, hc⟩ ↦ ⟨fun z h₁ h₂ ↦ ?_, fun z h₁ h₂ ↦ ?_⟩⟩
  · rw [← e.le_iff_le, hb]; exact hd (e.monotone h₁) (e.monotone h₂)
  · rw [← e.le_iff_le, ht]; exact hc (e.monotone h₁) (e.monotone h₂)
  · have h : e.symm z ≤ ⊥ := hd ((e.symm.monotone h₁).trans_eq (e.symm_apply_apply x))
      ((e.symm.monotone h₂).trans_eq (e.symm_apply_apply y))
    exact (e.apply_symm_apply z).symm.trans_le ((e.monotone h).trans_eq hb)
  · have h : ⊤ ≤ e.symm z := hc ((e.symm_apply_apply x).symm.trans_le (e.symm.monotone h₁))
      ((e.symm_apply_apply y).symm.trans_le (e.symm.monotone h₂))
    exact (ht.symm.trans_le (e.monotone h)).trans_eq (e.apply_symm_apply z)

/-- Two normal cuts `A` and `B` are complements in `{S : Set P // Order.IsNormalCut S}` iff `⊤`
is the supremum of `(A : Set P) ∪ (B : Set P)` and every `x ∈ (A : Set P)`, `y ∈ (B : Set P)`
satisfy `IsGLB {x, y} ⊥`. -/
theorem isCompl_normalCut_iff (A B : {S : Set P // Order.IsNormalCut S}) :
    IsCompl A B ↔
      IsLUB ((A : Set P) ∪ (B : Set P)) (⊤ : P) ∧
        ∀ x ∈ (A : Set P), ∀ y ∈ (B : Set P), IsGLB {x, y} (⊥ : P) := by
  let e := DedekindCut.normalCutOrderIso P
  have he : IsCompl A B ↔ IsCompl (e.symm A) (e.symm B) := by
    conv_lhs => rw [← e.apply_symm_apply A, ← e.apply_symm_apply B]
    exact isCompl_orderIso_iff e (e.symm A) (e.symm B)
  rw [he, isCompl_dedekindCut_iff, DedekindCut.left_normalCutOrderIso_symm_apply,
    DedekindCut.left_normalCutOrderIso_symm_apply]

end BoundedCompl

end DedekindMacNeilleOrthogonality

/-! ### Convex subsets, Egli–Milner order, and convex hulls -/

section ConvexSubsetsAndHull

/-- The type of order-convex subsets of a preordered set `P`. -/
def ConvexSet (P : Type*) [Preorder P] : Type _ := {A : Set P // A.OrdConnected}

namespace ConvexSet
variable {P : Type*} [Preorder P]

instance instSetLike : SetLike (ConvexSet P) P where
  coe A := A.1
  coe_injective := Subtype.val_injective

/-- Construct a `ConvexSet P` from `A : Set P` and `A.OrdConnected`. -/
def mk (A : Set P) (h : A.OrdConnected) : ConvexSet P := ⟨A, h⟩
@[simp] lemma coe_mk (A : Set P) (h : A.OrdConnected) : ((mk A h : ConvexSet P) : Set P) = A := rfl
@[simp] lemma mem_mk {A : Set P} (h : A.OrdConnected) {x : P} : x ∈ mk A h ↔ x ∈ A := Iff.rfl
theorem ordConnected (A : ConvexSet P) : (A : Set P).OrdConnected := A.2
@[ext] theorem ext {A B : ConvexSet P} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h
theorem ext' {A B : ConvexSet P} (h : (A : Set P) = (B : Set P)) : A = B := SetLike.coe_injective h

/-- Finite-type instance on `ConvexSet P` when `P` is finite. -/
noncomputable instance instFintype [Fintype P] : Fintype (ConvexSet P) := by
  classical
  exact inferInstanceAs (Fintype {A : Set P // A.OrdConnected})

end ConvexSet

/-- The type of nonempty order-convex subsets of a preordered set `P`. -/
def NonemptyConvexSet (P : Type*) [Preorder P] : Type _ :=
  {A : Set P // A.OrdConnected ∧ A.Nonempty}

namespace NonemptyConvexSet
variable {P : Type*} [Preorder P]

instance instSetLike : SetLike (NonemptyConvexSet P) P where
  coe A := A.1
  coe_injective := Subtype.val_injective

/-- Construct a `NonemptyConvexSet P` from `A : Set P` with convexity and nonemptiness proofs. -/
def mk (A : Set P) (hconv : A.OrdConnected) (hne : A.Nonempty) : NonemptyConvexSet P :=
  ⟨A, hconv, hne⟩
@[simp] lemma coe_mk (A : Set P) (hc : A.OrdConnected) (hn : A.Nonempty) :
    ((mk A hc hn : NonemptyConvexSet P) : Set P) = A := rfl
@[simp] lemma mem_mk {A : Set P} (hc : A.OrdConnected) (hn : A.Nonempty) {x : P} :
    x ∈ mk A hc hn ↔ x ∈ A := Iff.rfl
theorem ordConnected (A : NonemptyConvexSet P) : (A : Set P).OrdConnected := A.2.1
theorem nonempty (A : NonemptyConvexSet P) : (A : Set P).Nonempty := A.2.2

/-- Forget nonemptiness to view `A : NonemptyConvexSet P` in `ConvexSet P`. -/
def toConvexSet (A : NonemptyConvexSet P) : ConvexSet P := ConvexSet.mk A A.ordConnected
@[simp] lemma coe_toConvexSet (A : NonemptyConvexSet P) :
    (A.toConvexSet : Set P) = (A : Set P) := rfl
@[ext] theorem ext {A B : NonemptyConvexSet P} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h
theorem ext' {A B : NonemptyConvexSet P} (h : (A : Set P) = (B : Set P)) : A = B :=
  SetLike.coe_injective h

/-- Finite-type instance on `NonemptyConvexSet P` when `P` is finite. -/
noncomputable instance instFintype [Fintype P] : Fintype (NonemptyConvexSet P) := by
  classical
  exact inferInstanceAs (Fintype {A : Set P // A.OrdConnected ∧ A.Nonempty})

end NonemptyConvexSet

section EgliMilnerAndHull

/-- The Egli–Milner subset comparison `A ⊑ B`, defined as `setLe₁ A B ∧ setLe₂ A B`. -/
def egliMilnerLe {P : Type*} [LE P] (A B : Set P) : Prop := setLe₁ A B ∧ setLe₂ A B
theorem egliMilnerLe_def {P : Type*} [LE P] (A B : Set P) :
    egliMilnerLe A B = (setLe₁ A B ∧ setLe₂ A B) := rfl
@[simp, grind =] lemma egliMilnerLe_iff {P : Type*} [LE P] (A B : Set P) :
    egliMilnerLe A B ↔ setLe₁ A B ∧ setLe₂ A B := Iff.rfl

variable {P : Type*} [Preorder P]

@[refl] theorem egliMilnerLe_refl (A : Set P) : egliMilnerLe A A := ⟨setLe₁_refl A, setLe₂_refl A⟩
theorem egliMilnerLe_trans {A B C : Set P} (hAB : egliMilnerLe A B) (hBC : egliMilnerLe B C) :
    egliMilnerLe A C := ⟨setLe₁_trans hAB.1 hBC.1, setLe₂_trans hAB.2 hBC.2⟩

/-- The convex hull `convexHullSet A = downClosureSet A ∩ upClosureSet A` of `A : Set P`. -/
def convexHullSet (A : Set P) : Set P := downClosureSet A ∩ upClosureSet A
theorem convexHullSet_def (A : Set P) :
    convexHullSet A = downClosureSet A ∩ upClosureSet A := rfl
@[simp, grind =] lemma mem_convexHullSet_iff {A : Set P} {x : P} :
    x ∈ convexHullSet A ↔ x ∈ downClosureSet A ∧ x ∈ upClosureSet A := Iff.rfl

/-- Characterization of membership in `convexHullSet A` as lying between two elements of `A`. -/
theorem mem_convexHullSet_iff_exists_between {A : Set P} {x : P} :
    x ∈ convexHullSet A ↔ ∃ y ∈ A, ∃ z ∈ A, y ≤ x ∧ x ≤ z := by
  simp only [mem_convexHullSet_iff, mem_downClosureSet_iff, mem_upClosureSet_iff]
  exact ⟨fun ⟨⟨z, hz, hxz⟩, ⟨y, hy, hyx⟩⟩ ↦ ⟨y, hy, z, hz, hyx, hxz⟩,
    fun ⟨y, hy, z, hz, hyx, hxz⟩ ↦ ⟨⟨z, hz, hxz⟩, ⟨y, hy, hyx⟩⟩⟩

/-- The convex hull `convexHullSet A` is order-connected. -/
theorem ordConnected_convexHullSet (A : Set P) : (convexHullSet A).OrdConnected := by
  rw [Set.ordConnected_def]; intro a ha c hc b hb
  obtain ⟨d, hd, _, _, hda, _⟩ := mem_convexHullSet_iff_exists_between.mp ha
  obtain ⟨_, _, e, he, _, hce⟩ := mem_convexHullSet_iff_exists_between.mp hc
  exact mem_convexHullSet_iff_exists_between.mpr ⟨d, hd, e, he, hda.trans hb.1, hb.2.trans hce⟩

/-- Every subset is contained in its convex hull: `A ⊆ convexHullSet A`. -/
theorem subset_convexHullSet (A : Set P) : A ⊆ convexHullSet A :=
  Set.subset_inter (subset_downClosureSet A) (subset_upClosureSet A)

/-- Minimality of `convexHullSet A`: any order-connected set `B` containing `A` contains
`convexHullSet A`. -/
theorem convexHullSet_min {A B : Set P} (hB : B.OrdConnected) (hAB : A ⊆ B) :
    convexHullSet A ⊆ B := fun _ hf ↦
  let ⟨_, hg, _, hh, hgf, hfh⟩ := mem_convexHullSet_iff_exists_between.mp hf
  hB.out (hAB hg) (hAB hh) ⟨hgf, hfh⟩

/-- An order-connected set equals its own convex hull. -/
theorem convexHullSet_eq_self {A : Set P} (hA : A.OrdConnected) : convexHullSet A = A :=
  Set.Subset.antisymm (convexHullSet_min hA Set.Subset.rfl) (subset_convexHullSet A)

/-- Idempotence of `convexHullSet`. -/
@[simp, grind =] theorem convexHullSet_idem (A : Set P) :
    convexHullSet (convexHullSet A) = convexHullSet A :=
  convexHullSet_eq_self (ordConnected_convexHullSet A)

/-- The convex hull of `A : Set P` bundled in `ConvexSet P`. -/
def convexHull (A : Set P) : ConvexSet P :=
  ConvexSet.mk (convexHullSet A) (ordConnected_convexHullSet A)
@[simp] lemma coe_convexHull (A : Set P) : (convexHull A : Set P) = convexHullSet A := rfl

/-- The convex hull of a nonempty set `A : Set P` bundled in `NonemptyConvexSet P`. -/
def nonemptyConvexHull (A : Set P) (hA : A.Nonempty) : NonemptyConvexSet P :=
  NonemptyConvexSet.mk (convexHullSet A) (ordConnected_convexHullSet A)
    (hA.mono (subset_convexHullSet A))
@[simp] lemma coe_nonemptyConvexHull (A : Set P) (hA : A.Nonempty) :
    (nonemptyConvexHull A hA : Set P) = convexHullSet A := rfl

end EgliMilnerAndHull

section ConvexPosetInstances

theorem egliMilnerLe_antisymm {P : Type*} [Preorder P] {A B : Set P}
    (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hAB : egliMilnerLe A B) (hBA : egliMilnerLe B A) : A = B :=
  Set.Subset.antisymm
    (fun a ha ↦ let ⟨_, hx, hxa⟩ := setLe₂_iff.mp hBA.2 a ha
      let ⟨_, hy, hay⟩ := setLe₁_iff.mp hAB.1 a ha; hB.out hx hy ⟨hxa, hay⟩)
    (fun b hb ↦ let ⟨_, hx, hxb⟩ := setLe₂_iff.mp hAB.2 b hb
      let ⟨_, hy, hby⟩ := setLe₁_iff.mp hBA.1 b hb; hA.out hx hy ⟨hxb, hby⟩)

/-- Partial order on `ConvexSet P` induced by the Egli–Milner relation `egliMilnerLe`. -/
instance instPartialOrderConvexSet {P : Type*} [PartialOrder P] : PartialOrder (ConvexSet P) where
  le A B := egliMilnerLe (A : Set P) (B : Set P)
  le_refl A := egliMilnerLe_refl (A : Set P)
  le_trans _ _ _ := egliMilnerLe_trans
  le_antisymm A B hAB hBA :=
    ConvexSet.ext' (egliMilnerLe_antisymm A.ordConnected B.ordConnected hAB hBA)

@[simp, grind =] lemma convexSet_le_iff {P : Type*} [PartialOrder P] (A B : ConvexSet P) :
    A ≤ B ↔ egliMilnerLe (A : Set P) (B : Set P) := Iff.rfl

/-- Partial order on `NonemptyConvexSet P` induced by the Egli–Milner relation `egliMilnerLe`. -/
instance instPartialOrderNonemptyConvexSet {P : Type*} [PartialOrder P] :
    PartialOrder (NonemptyConvexSet P) where
  le A B := egliMilnerLe (A : Set P) (B : Set P)
  le_refl A := egliMilnerLe_refl (A : Set P)
  le_trans _ _ _ := egliMilnerLe_trans
  le_antisymm A B hAB hBA :=
    NonemptyConvexSet.ext' (egliMilnerLe_antisymm A.ordConnected B.ordConnected hAB hBA)

@[simp, grind =] lemma nonemptyConvexSet_le_iff {P : Type*} [PartialOrder P]
    (A B : NonemptyConvexSet P) :
    A ≤ B ↔ egliMilnerLe (A : Set P) (B : Set P) := Iff.rfl

/-- Bounded order on `NonemptyConvexSet P` with `⊥ = {⊥}` and `⊤ = {⊤}`. -/
instance instBoundedOrderNonemptyConvexSet {P : Type*} [PartialOrder P] [BoundedOrder P] :
    BoundedOrder (NonemptyConvexSet P) where
  bot := NonemptyConvexSet.mk {⊥} Set.ordConnected_singleton ⟨⊥, Set.mem_singleton ⊥⟩
  bot_le C := by
    rw [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff]
    obtain ⟨c, hc⟩ := C.nonempty
    exact ⟨fun _ hx ↦ ⟨c, hc, (Set.mem_singleton_iff.mp hx).symm ▸ bot_le⟩,
      fun _ _ ↦ ⟨⊥, Set.mem_singleton ⊥, bot_le⟩⟩
  top := NonemptyConvexSet.mk {⊤} Set.ordConnected_singleton ⟨⊤, Set.mem_singleton ⊤⟩
  le_top C := by
    rw [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff]
    obtain ⟨c, hc⟩ := C.nonempty
    exact ⟨fun _ _ ↦ ⟨⊤, Set.mem_singleton ⊤, le_top⟩,
      fun _ hy ↦ ⟨c, hc, (Set.mem_singleton_iff.mp hy).symm ▸ le_top⟩⟩

@[simp, grind =] lemma coe_bot_nonemptyConvexSet {P : Type*} [PartialOrder P] [BoundedOrder P] :
    ((⊥ : NonemptyConvexSet P) : Set P) = {⊥} := rfl
@[simp, grind =] lemma coe_top_nonemptyConvexSet {P : Type*} [PartialOrder P] [BoundedOrder P] :
    ((⊤ : NonemptyConvexSet P) : Set P) = {⊤} := rfl

instance instNontrivialNonemptyConvexSet {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Nontrivial P] : Nontrivial (NonemptyConvexSet P) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hmem : (⊥ : P) ∈ ({⊤} : Set P) := by
    rw [← coe_top_nonemptyConvexSet, ← h, coe_bot_nonemptyConvexSet]; exact Set.mem_singleton ⊥
  exact bot_ne_top (Set.mem_singleton_iff.mp hmem)

theorem egliMilnerLe_image_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (A B : Set P) :
    egliMilnerLe (e '' A) (e '' B) ↔ egliMilnerLe A B := by
  simp only [egliMilnerLe_iff, setLe₁_iff, setLe₂_iff, Set.mem_image]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, hle⟩ := h1 (e x) ⟨x, hx, rfl⟩; exact ⟨y, hy, e.le_iff_le.mp hle⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := h2 (e y) ⟨y, hy, rfl⟩; exact ⟨x, hx, e.le_iff_le.mp hle⟩
  · rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hle⟩ := h1 x hx; exact ⟨e y, ⟨y, hy, rfl⟩, e.monotone hle⟩
  · rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hle⟩ := h2 y hy; exact ⟨e x, ⟨x, hx, rfl⟩, e.monotone hle⟩

/-- Order isomorphism between `ConvexSet P` and `ConvexSet Q` induced by `e : P ≃o Q`. -/
def convexSetOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    ConvexSet P ≃o ConvexSet Q where
  toFun A := ConvexSet.mk (e '' (A : Set P)) <| by
    have := A.ordConnected; exact Set.ordConnected_image e
  invFun B := ConvexSet.mk (e.symm '' (B : Set Q)) <| by
    have := B.ordConnected; exact Set.ordConnected_image e.symm
  left_inv A := ConvexSet.ext' (by simp)
  right_inv B := ConvexSet.ext' (by simp)
  map_rel_iff' {A B} := egliMilnerLe_image_orderIso e (A : Set P) (B : Set P)

/-- Order isomorphism between `NonemptyConvexSet P` and `NonemptyConvexSet Q` induced by
`e : P ≃o Q`. -/
def nonemptyConvexSetOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    NonemptyConvexSet P ≃o NonemptyConvexSet Q where
  toFun A := NonemptyConvexSet.mk (e '' (A : Set P))
    (by have := A.ordConnected; exact Set.ordConnected_image e) (A.nonempty.image e)
  invFun B := NonemptyConvexSet.mk (e.symm '' (B : Set Q))
    (by have := B.ordConnected; exact Set.ordConnected_image e.symm) (B.nonempty.image e.symm)
  left_inv A := NonemptyConvexSet.ext' (by simp)
  right_inv B := NonemptyConvexSet.ext' (by simp)
  map_rel_iff' {A B} := egliMilnerLe_image_orderIso e (A : Set P) (B : Set P)

end ConvexPosetInstances

end ConvexSubsetsAndHull

/-! ### 4-element Boolean poset and its 12-element poset of nonempty convex subsets -/

/-- The 4-element Boolean poset `{0, a, b, 1}` with incomparable middle elements `a` and `b`. -/
inductive Fig9Poset : Type
  /-- Bottom element `0`. -/ | zero
  /-- Left middle element `a`. -/ | a
  /-- Right middle element `b`. -/ | b
  /-- Top element `1`. -/ | one

namespace Fig9Poset

/-- Index encoding `Fig9Poset → ℕ` in `{0, 1, 2, 3}`. -/
def toNat : Fig9Poset → ℕ | .zero => 0 | .a => 1 | .b => 2 | .one => 3
/-- Decoding map `ℕ → Fig9Poset` inverse to `toNat` on `{0, 1, 2, 3}`. -/
def ofNat : ℕ → Fig9Poset | 0 => .zero | 1 => .a | 2 => .b | 3 => .one | _ => .zero

@[simp, grind =] theorem ofNat_toNat (x : Fig9Poset) : ofNat (toNat x) = x := by cases x <;> rfl
theorem toNat_lt (x : Fig9Poset) : toNat x < 4 := by cases x <;> decide
theorem toNat_injective : Function.Injective toNat :=
  fun _ _ h ↦ by simpa only [ofNat_toNat] using congrArg ofNat h

instance instDecidableEq : DecidableEq Fig9Poset := fun x y ↦
  match decEq (toNat x) (toNat y) with
  | isTrue h => isTrue (toNat_injective h)
  | isFalse h => isFalse (fun hxy ↦ h (congrArg toNat hxy))

instance (priority := 1100) instDecidableForall (p : Fig9Poset → Prop) [DecidablePred p] :
    Decidable (∀ x : Fig9Poset, p x) :=
  decidable_of_iff (∀ i : Fin 4, p (ofNat i.val))
    ⟨fun h x ↦ ofNat_toNat x ▸ h ⟨toNat x, toNat_lt x⟩, fun h i ↦ h (ofNat i.val)⟩

instance (priority := 1100) instDecidableExists (p : Fig9Poset → Prop) [DecidablePred p] :
    Decidable (∃ x : Fig9Poset, p x) :=
  decidable_of_iff (∃ i : Fin 4, p (ofNat i.val))
    ⟨fun ⟨i, hi⟩ ↦ ⟨ofNat i.val, hi⟩,
      fun ⟨x, hx⟩ ↦ ⟨⟨toNat x, toNat_lt x⟩, (ofNat_toNat x).symm ▸ hx⟩⟩

/-- Bitmask encoding the upper cone `upperCone {x}` inside `{0, 1, 2, 3}`. -/
def upperMask : Fig9Poset → ℕ | .zero => 15 | .a => 10 | .b => 12 | .one => 8
/-- Bitmask encoding the lower cone `lowerCone {x}` inside `{0, 1, 2, 3}`. -/
def lowerMask : Fig9Poset → ℕ | .zero => 1 | .a => 3 | .b => 5 | .one => 15

instance instFintype : Fintype Fig9Poset where
  elems := ⟨([.zero, .a, .b, .one] : List Fig9Poset), by decide⟩
  complete x := by cases x <;> decide

@[simp, grind =] theorem card : Fintype.card Fig9Poset = 4 := by decide

instance instPartialOrder : PartialOrder Fig9Poset :=
  partialOrderOfBitmask toNat upperMask toNat_injective (by decide) (by decide) (by decide)
instance instDecidableLE : DecidableLE Fig9Poset :=
  fun x y ↦ inferInstanceAs (Decidable ((upperMask x).testBit (toNat y) = true))
instance instDecidableLT : DecidableLT Fig9Poset :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance instBoundedOrder : BoundedOrder Fig9Poset :=
  boundedOrderOfBitmask .zero .one (by decide) (by decide)
instance instNontrivial : Nontrivial Fig9Poset := ⟨⟨.zero, .one, by decide⟩⟩

theorem le_iff_upperMask {x y : Fig9Poset} : x ≤ y ↔ (upperMask x).testBit (toNat y) = true :=
  Iff.rfl
theorem le_iff_lowerMask {x y : Fig9Poset} : x ≤ y ↔ (lowerMask y).testBit (toNat x) = true := by
  revert x y; decide

/-- Build an element of `NonemptyConvexSet Fig9Poset` from a 4-bit membership mask. -/
def ofMask (m : ℕ)
    (hconv : ∀ x y z : Fig9Poset,
      m.testBit x.toNat = true → m.testBit z.toNat = true → x ≤ y → y ≤ z →
        m.testBit y.toNat = true)
    (hne : ∃ x : Fig9Poset, m.testBit x.toNat = true) : NonemptyConvexSet Fig9Poset :=
  NonemptyConvexSet.mk {x : Fig9Poset | m.testBit x.toNat = true}
    ⟨fun _ hx _ hz _ hy ↦ hconv _ _ _ hx hz (Set.mem_Icc.mp hy).1 (Set.mem_Icc.mp hy).2⟩ hne

/-- Bitmask table of the 12 nonempty convex subsets of `Fig9Poset`. -/
def maskOfFin : Fin 12 → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 2 | 5 => 6
  | 6 => 15 | 7 => 4 | 8 => 14 | 9 => 10 | 10 => 12 | 11 => 8

/-- Indexed enumeration `Fin 12 → NonemptyConvexSet Fig9Poset`. -/
def elemOfFin (i : Fin 12) : NonemptyConvexSet Fig9Poset :=
  ofMask (maskOfFin i) (by revert i; decide) (by revert i; decide)

/-- `{0}` in `NonemptyConvexSet Fig9Poset`. -/
def c0 : NonemptyConvexSet Fig9Poset := elemOfFin 0
/-- `{0, a}` in `NonemptyConvexSet Fig9Poset`. -/
def c0a : NonemptyConvexSet Fig9Poset := elemOfFin 1
/-- `{0, b}` in `NonemptyConvexSet Fig9Poset`. -/
def c0b : NonemptyConvexSet Fig9Poset := elemOfFin 2
/-- `{0, a, b}` in `NonemptyConvexSet Fig9Poset`. -/
def c0ab : NonemptyConvexSet Fig9Poset := elemOfFin 3
/-- `{a}` in `NonemptyConvexSet Fig9Poset`. -/
def ca : NonemptyConvexSet Fig9Poset := elemOfFin 4
/-- `{a, b}` in `NonemptyConvexSet Fig9Poset`. -/
def cab : NonemptyConvexSet Fig9Poset := elemOfFin 5
/-- `{0, a, b, 1}` in `NonemptyConvexSet Fig9Poset`. -/
def c0ab1 : NonemptyConvexSet Fig9Poset := elemOfFin 6
/-- `{b}` in `NonemptyConvexSet Fig9Poset`. -/
def cb : NonemptyConvexSet Fig9Poset := elemOfFin 7
/-- `{a, b, 1}` in `NonemptyConvexSet Fig9Poset`. -/
def cab1 : NonemptyConvexSet Fig9Poset := elemOfFin 8
/-- `{a, 1}` in `NonemptyConvexSet Fig9Poset`. -/
def ca1 : NonemptyConvexSet Fig9Poset := elemOfFin 9
/-- `{b, 1}` in `NonemptyConvexSet Fig9Poset`. -/
def cb1 : NonemptyConvexSet Fig9Poset := elemOfFin 10
/-- `{1}` in `NonemptyConvexSet Fig9Poset`. -/
def c1 : NonemptyConvexSet Fig9Poset := elemOfFin 11

private lemma mem_elemOfFin_iff (i : Fin 12) (x : Fig9Poset) :
    x ∈ elemOfFin i ↔ (maskOfFin i).testBit x.toNat = true := Iff.rfl

private lemma coe_elem_eq (i : Fin 12) (s : Set Fig9Poset)
    (hs : ∀ x : Fig9Poset, (maskOfFin i).testBit x.toNat = true ↔ x ∈ s) :
    (elemOfFin i : Set Fig9Poset) = s := Set.ext fun x ↦ (mem_elemOfFin_iff i x).trans (hs x)

@[simp] lemma coe_c0 : (c0 : Set Fig9Poset) = {.zero} := coe_elem_eq 0 _ fun x ↦ by
  simp only [Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_c0a : (c0a : Set Fig9Poset) = {.zero, .a} := coe_elem_eq 1 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_c0b : (c0b : Set Fig9Poset) = {.zero, .b} := coe_elem_eq 2 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_c0ab : (c0ab : Set Fig9Poset) = {.zero, .a, .b} := coe_elem_eq 3 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_ca : (ca : Set Fig9Poset) = {.a} := coe_elem_eq 4 _ fun x ↦ by
  simp only [Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_cab : (cab : Set Fig9Poset) = {.a, .b} := coe_elem_eq 5 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_c0ab1 : (c0ab1 : Set Fig9Poset) = {.zero, .a, .b, .one} := coe_elem_eq 6 _ fun x ↦
  by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_cb : (cb : Set Fig9Poset) = {.b} := coe_elem_eq 7 _ fun x ↦ by
  simp only [Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_cab1 : (cab1 : Set Fig9Poset) = {.a, .b, .one} := coe_elem_eq 8 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_ca1 : (ca1 : Set Fig9Poset) = {.a, .one} := coe_elem_eq 9 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_cb1 : (cb1 : Set Fig9Poset) = {.b, .one} := coe_elem_eq 10 _ fun x ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
@[simp] lemma coe_c1 : (c1 : Set Fig9Poset) = {.one} := coe_elem_eq 11 _ fun x ↦ by
  simp only [Set.mem_singleton_iff]; cases x <;> decide

private lemma elemOfFin_injective : Function.Injective elemOfFin := by
  intro i j hij
  have hmem : ∀ x : Fig9Poset,
      (maskOfFin i).testBit x.toNat = (maskOfFin j).testBit x.toNat := fun x ↦
    Bool.eq_iff_iff.mpr ((mem_elemOfFin_iff i x).symm.trans ((by rw [hij]) : x ∈ elemOfFin i ↔
      x ∈ elemOfFin j) |>.trans (mem_elemOfFin_iff j x))
  clear hij; revert i j hmem; decide

private lemma finOfBools_spec (b0 ba bb b1 : Bool)
    (hne : b0 = true ∨ ba = true ∨ bb = true ∨ b1 = true)
    (hc1 : b0 = true → b1 = true → ba = true) (hc2 : b0 = true → b1 = true → bb = true) :
    ∃ i : Fin 12, (maskOfFin i).testBit 0 = b0 ∧ (maskOfFin i).testBit 1 = ba ∧
      (maskOfFin i).testBit 2 = bb ∧ (maskOfFin i).testBit 3 = b1 := by
  revert b0 ba bb b1 hne hc1 hc2; decide

private lemma elemOfFin_surjective : Function.Surjective elemOfFin := by
  intro C
  classical
  have hc : Fig9Poset.zero ∈ C → Fig9Poset.one ∈ C → ∀ x : Fig9Poset, x ∈ C :=
    fun h0 h1 _ ↦ C.ordConnected.out h0 h1 ⟨bot_le, le_top⟩
  have hne : decide (Fig9Poset.zero ∈ C) = true ∨ decide (Fig9Poset.a ∈ C) = true ∨
      decide (Fig9Poset.b ∈ C) = true ∨ decide (Fig9Poset.one ∈ C) = true := by
    obtain ⟨x, hx⟩ := C.nonempty
    cases x
    · exact Or.inl (decide_eq_true hx)
    · exact Or.inr (Or.inl (decide_eq_true hx))
    · exact Or.inr (Or.inr (Or.inl (decide_eq_true hx)))
    · exact Or.inr (Or.inr (Or.inr (decide_eq_true hx)))
  obtain ⟨i, hi0, hia, hib, hi1⟩ := finOfBools_spec _ _ _ _ hne
    (fun h0 h1 ↦ decide_eq_true (hc (of_decide_eq_true h0) (of_decide_eq_true h1) .a))
    (fun h0 h1 ↦ decide_eq_true (hc (of_decide_eq_true h0) (of_decide_eq_true h1) .b))
  refine ⟨i, NonemptyConvexSet.ext fun x ↦ (mem_elemOfFin_iff i x).trans ?_⟩
  cases x <;> simp only [toNat, hi0, hia, hib, hi1] <;> exact ⟨of_decide_eq_true, decide_eq_true⟩

private def allElems : List Fig9Poset := [.zero, .a, .b, .one]
private lemma mem_allElems_iff (x : Fig9Poset) : x ∈ allElems ↔ True := by
  cases x <;> simp [allElems]

private def maskSetRel (r : Fig9Poset → Fig9Poset → Bool) (m₁ m₂ : ℕ) : Bool :=
  allElems.all fun x ↦ !m₁.testBit x.toNat || allElems.any fun y ↦ m₂.testBit y.toNat && r x y

private def maskLe (i j : Fin 12) : Bool :=
  maskSetRel (fun x y ↦ (upperMask x).testBit y.toNat) (maskOfFin i) (maskOfFin j) &&
    maskSetRel (fun y x ↦ (upperMask x).testBit y.toNat) (maskOfFin j) (maskOfFin i)

private def maskLt (i j : Fin 12) : Bool := maskLe i j && !maskLe j i
private def maskCov (i j : Fin 12) : Bool :=
  maskLt i j && (List.finRange 12).all fun k ↦ !(maskLt i k && maskLt k j)

private lemma maskSetRel_iff (r : Fig9Poset → Fig9Poset → Bool) (m₁ m₂ : ℕ) :
    maskSetRel r m₁ m₂ = true ↔ ∀ x : Fig9Poset, m₁.testBit x.toNat = true →
      ∃ y : Fig9Poset, m₂.testBit y.toNat = true ∧ r x y = true := by
  simp only [maskSetRel, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, mem_allElems_iff, true_implies, true_and, Bool.eq_false_iff]
  exact ⟨fun h x hx ↦ (h x).resolve_left (not_not.mpr hx),
    fun h x ↦ (em (m₁.testBit x.toNat = true)).symm.imp_right (h x)⟩

private lemma elemOfFin_le_iff (i j : Fin 12) : elemOfFin i ≤ elemOfFin j ↔ maskLe i j = true := by
  simp only [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff, SetLike.mem_coe,
    mem_elemOfFin_iff, maskLe, Bool.and_eq_true, maskSetRel_iff, ← le_iff_upperMask]

private lemma elemOfFin_lt_iff (i j : Fin 12) : elemOfFin i < elemOfFin j ↔ maskLt i j = true := by
  rw [lt_iff_le_not_ge, elemOfFin_le_iff, elemOfFin_le_iff]; simp [maskLt]

private lemma elemOfFin_covBy_iff (i j : Fin 12) :
    elemOfFin i ⋖ elemOfFin j ↔ maskCov i j = true := by
  simp only [CovBy, elemOfFin_lt_iff, maskCov, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨hlt, fun k ↦ (em (maskLt i k = true)).elim (fun h1 ↦ (em
    (maskLt k j = true)).elim (fun h2 ↦ False.elim (hcov ((elemOfFin_lt_iff i k).mpr h1)
    ((elemOfFin_lt_iff k j).mpr h2))) (Or.inr ∘ Bool.eq_false_iff.mpr))
    (Or.inl ∘ Bool.eq_false_iff.mpr)⟩, fun ⟨hlt, hcov⟩ ↦ ⟨hlt, fun C hCi hCj ↦ by
      obtain ⟨k, rfl⟩ := elemOfFin_surjective C
      rcases hcov k with hk | hk
      · exact absurd ((elemOfFin_lt_iff i k).mp hCi) (by simp [hk])
      · exact absurd ((elemOfFin_lt_iff k j).mp hCj) (by simp [hk])⟩⟩

/-- All 16 Hasse covering edges in the 12-element poset `NonemptyConvexSet Fig9Poset`. -/
theorem covBy_edges :
    c0 ⋖ c0a ∧ c0 ⋖ c0b ∧ c0a ⋖ ca ∧ c0a ⋖ c0ab ∧ c0b ⋖ cb ∧ c0b ⋖ c0ab ∧
      c0ab ⋖ cab ∧ c0ab ⋖ c0ab1 ∧ ca ⋖ ca1 ∧ cb ⋖ cb1 ∧ cab ⋖ cab1 ∧ c0ab1 ⋖ cab1 ∧
      cab1 ⋖ ca1 ∧ cab1 ⋖ cb1 ∧ ca1 ⋖ c1 ∧ cb1 ⋖ c1 := by
  simp only [c0, c0a, c0b, c0ab, ca, cab, c0ab1, cb, cab1, ca1, cb1, c1, elemOfFin_covBy_iff]
  decide

/-- Strict order chains in `NonemptyConvexSet Fig9Poset`. -/
theorem hasse_chains :
    (c0 < c0a ∧ c0a < c0ab ∧ c0ab < cab ∧ cab < cab1 ∧ cab1 < ca1 ∧ ca1 < c1) ∧
      (c0a < ca ∧ ca < ca1) ∧ (c0ab < c0ab1 ∧ c0ab1 < cab1) ∧
      (c0 < c0b ∧ c0b < c0ab ∧ c0b < cb ∧ cb < cb1 ∧ cab1 < cb1 ∧ cb1 < c1) := by
  simp only [c0, c0a, c0b, c0ab, ca, cab, c0ab1, cb, cab1, ca1, cb1, c1, elemOfFin_lt_iff]; decide

/-- Representative incomparabilities in `NonemptyConvexSet Fig9Poset`. -/
theorem incomparabilities :
    (¬ ca ≤ cab ∧ ¬ cab ≤ ca) ∧ (¬ ca ≤ c0ab ∧ ¬ c0ab ≤ ca) ∧
      (¬ cab ≤ c0ab1 ∧ ¬ c0ab1 ≤ cab) ∧ (¬ ca ≤ cb ∧ ¬ cb ≤ ca) := by
  simp only [ca, cab, c0ab, c0ab1, cb, elemOfFin_le_iff]; decide

end Fig9Poset

/-- Order isomorphism between `Fig9Poset` and `Bool × Bool`. -/
def fig9PosetOrderIsoBoolProdBool : Fig9Poset ≃o Bool × Bool where
  toFun
    | .zero => (false, false) | .a => (true, false) | .b => (false, true) | .one => (true, true)
  invFun
    | (false, false) => .zero | (true, false) => .a | (false, true) => .b | (true, true) => .one
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl
  map_rel_iff' {x y} := by cases x <;> cases y <;> decide

/-- `NonemptyConvexSet Fig9Poset` has cardinality 12. -/
theorem fig9Poset_nonemptyConvexSet_card : Fintype.card (NonemptyConvexSet Fig9Poset) = 12 := by
  have heq : Fin 12 ≃ NonemptyConvexSet Fig9Poset :=
    Equiv.ofBijective Fig9Poset.elemOfFin
      ⟨Fig9Poset.elemOfFin_injective, Fig9Poset.elemOfFin_surjective⟩
  exact (Fintype.card_congr heq.symm).trans (Fintype.card_fin 12)

/-- `NonemptyConvexSet (Bool × Bool)` has cardinality 12. -/
theorem boolProdBool_nonemptyConvexSet_card :
    Fintype.card (NonemptyConvexSet (Bool × Bool)) = 12 := by
  have heq := (nonemptyConvexSetOrderIso fig9PosetOrderIsoBoolProdBool).toEquiv
  exact (Fintype.card_congr heq.symm).trans fig9Poset_nonemptyConvexSet_card

/-! ### Setwise orthogonality and convex hulls -/

section SetwiseOrthogonality
variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Elementwise orthogonality of subsets: `setIsCompl A B` holds when every `x ∈ A` and `y ∈ B`
are complements in `P`. -/
def setIsCompl (A B : Set P) : Prop := ∀ x ∈ A, ∀ y ∈ B, IsCompl x y
theorem setIsCompl_def (A B : Set P) :
    setIsCompl A B = ∀ x ∈ A, ∀ y ∈ B, IsCompl x y := rfl
@[simp, grind =] lemma setIsCompl_iff (A B : Set P) :
    setIsCompl A B ↔ ∀ x ∈ A, ∀ y ∈ B, IsCompl x y := Iff.rfl
@[grind =] lemma setIsCompl_singleton (a b : P) :
    setIsCompl ({a} : Set P) {b} ↔ IsCompl a b := by simp [setIsCompl_iff]

private lemma Iic_le_nonemptyConvexHull {A : Set P} (hA : A.Nonempty) {m k : P}
    (hk : k ∈ A) (hmk : m ≤ k) :
    NonemptyConvexSet.mk (Set.Iic m) Set.ordConnected_Iic ⟨m, Set.self_mem_Iic⟩ ≤
      nonemptyConvexHull A hA := by
  rw [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff, coe_nonemptyConvexHull]
  exact ⟨fun _ hx ↦ ⟨k, subset_convexHullSet A hk, (Set.mem_Iic.mp hx).trans hmk⟩,
    fun _ _ ↦ ⟨⊥, Set.mem_Iic.mpr bot_le, bot_le⟩⟩

private lemma nonemptyConvexHull_le_Ici {A : Set P} (hA : A.Nonempty) {n k : P}
    (hk : k ∈ A) (hkn : k ≤ n) :
    nonemptyConvexHull A hA ≤
      NonemptyConvexSet.mk (Set.Ici n) Set.ordConnected_Ici ⟨n, Set.self_mem_Ici⟩ := by
  rw [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff, coe_nonemptyConvexHull]
  exact ⟨fun _ _ ↦ ⟨⊤, Set.mem_Ici.mpr le_top, le_top⟩,
    fun _ hy ↦ ⟨k, subset_convexHullSet A hk, hkn.trans (Set.mem_Ici.mp hy)⟩⟩

/-- Two nonempty subsets `A` and `B` of a bounded poset `P` are elementwise orthogonal iff their
convex hulls are complements in `NonemptyConvexSet P`. -/
theorem setIsCompl_iff_isCompl_nonemptyConvexHull (A B : Set P)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    setIsCompl A B ↔ IsCompl (nonemptyConvexHull A hA) (nonemptyConvexHull B hB) := by
  rw [setIsCompl_iff, isCompl_iff]
  refine ⟨fun hAB ↦ ⟨fun D hDA hDB ↦ ?_, fun C hAC hBC ↦ ?_⟩, fun ⟨hd, hc⟩ k hk l hl ↦ ?_⟩
  · have hDle : ∀ f ∈ D, f ≤ (⊥ : P) := fun f hf ↦ by
      obtain ⟨g, hg, hfg⟩ := ((nonemptyConvexSet_le_iff _ _).mp hDA).1 hf
      obtain ⟨i, hi, hgi⟩ := mem_downClosureSet_iff.mp (mem_convexHullSet_iff.mp hg).1
      obtain ⟨h, hh, hfh⟩ := ((nonemptyConvexSet_le_iff _ _).mp hDB).1 hf
      obtain ⟨j, hj, hhj⟩ := mem_downClosureSet_iff.mp (mem_convexHullSet_iff.mp hh).1
      exact (hAB i hi j hj).disjoint (hfg.trans hgi) (hfh.trans hhj)
    rw [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff,
      coe_bot_nonemptyConvexSet]
    obtain ⟨f₀, hf₀⟩ := D.nonempty
    exact ⟨fun f hf ↦ ⟨⊥, Set.mem_singleton ⊥, hDle f hf⟩,
      fun _ hz ↦ ⟨f₀, hf₀, (Set.mem_singleton_iff.mp hz).symm ▸ hDle f₀ hf₀⟩⟩
  · have hleC : ∀ a ∈ C, (⊤ : P) ≤ a := fun a ha ↦ by
      obtain ⟨b, hb, hba⟩ := ((nonemptyConvexSet_le_iff _ _).mp hAC).2 ha
      obtain ⟨d, hd, hdb⟩ := mem_upClosureSet_iff.mp (mem_convexHullSet_iff.mp hb).2
      obtain ⟨c, hcC, hca⟩ := ((nonemptyConvexSet_le_iff _ _).mp hBC).2 ha
      obtain ⟨e, he, hec⟩ := mem_upClosureSet_iff.mp (mem_convexHullSet_iff.mp hcC).2
      exact (hAB d hd e he).codisjoint (hdb.trans hba) (hec.trans hca)
    rw [nonemptyConvexSet_le_iff, egliMilnerLe_iff, setLe₁_iff, setLe₂_iff,
      coe_top_nonemptyConvexSet]
    obtain ⟨a₀, ha₀⟩ := C.nonempty
    exact ⟨fun _ hz ↦ ⟨a₀, ha₀, (Set.mem_singleton_iff.mp hz).symm ▸ hleC a₀ ha₀⟩,
      fun a ha ↦ ⟨⊤, Set.mem_singleton ⊤, hleC a ha⟩⟩
  · refine isCompl_iff.mpr ⟨fun m hmk hml ↦ ?_, fun n hkn hln ↦ ?_⟩
    · have hDbot := hd (Iic_le_nonemptyConvexHull hA hk hmk) (Iic_le_nonemptyConvexHull hB hl hml)
      obtain ⟨z, hz, hmz⟩ := ((nonemptyConvexSet_le_iff _ _).mp hDbot).1 Set.self_mem_Iic
      exact (Set.mem_singleton_iff.mp hz) ▸ hmz
    · have htopC := hc (nonemptyConvexHull_le_Ici hA hk hkn) (nonemptyConvexHull_le_Ici hB hl hln)
      obtain ⟨z, hz, hzn⟩ := ((nonemptyConvexSet_le_iff _ _).mp htopC).2 Set.self_mem_Ici
      exact (Set.mem_singleton_iff.mp hz) ▸ hzn

end SetwiseOrthogonality

/-- Non-vacuity witness on `Fig9Poset`: the convex hulls `{a}` and `{b}` are complements in
`NonemptyConvexSet Fig9Poset`. -/
theorem fig9Poset_isCompl_ca_cb : IsCompl Fig9Poset.ca Fig9Poset.cb := by
  have hAB : setIsCompl ({Fig9Poset.a} : Set Fig9Poset) {Fig9Poset.b} := by
    rw [setIsCompl_singleton, isCompl_iff]
    exact ⟨fun z _ _ ↦ by revert z; decide, fun z _ _ ↦ by revert z; decide⟩
  have hcompl := (setIsCompl_iff_isCompl_nonemptyConvexHull ({Fig9Poset.a} : Set Fig9Poset)
    {Fig9Poset.b} ⟨.a, Set.mem_singleton _⟩ ⟨.b, Set.mem_singleton _⟩).mp hAB
  have ha : nonemptyConvexHull ({Fig9Poset.a} : Set Fig9Poset) ⟨.a, Set.mem_singleton _⟩ =
      Fig9Poset.ca :=
    NonemptyConvexSet.ext' <| (convexHullSet_eq_self Set.ordConnected_singleton).trans
      Fig9Poset.coe_ca.symm
  have hb : nonemptyConvexHull ({Fig9Poset.b} : Set Fig9Poset) ⟨.b, Set.mem_singleton _⟩ =
      Fig9Poset.cb :=
    NonemptyConvexSet.ext' <| (convexHullSet_eq_self Set.ordConnected_singleton).trans
      Fig9Poset.coe_cb.symm
  rwa [ha, hb] at hcompl

end Papers.arxiv_2510_24586
