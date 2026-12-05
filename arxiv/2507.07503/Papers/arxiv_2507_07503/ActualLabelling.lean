module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2507_07503.GraphReroot

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Filter

/-!
# Actual Labellings, Pre-Actual Labellings, and the Canonical Graph $CG(\mathcal{T}, R)$

Section 2 of Roman Gorazd's *Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean
axioms: outgoing target multisets (`outTargetMultiset`), pre-actual and actual labellings
(`PreActualLabelling`, `ActualLabelling`, `Quiver.ComplSubquiver`), induced non-edge-collapsing
relations and canonical graphs (`necRelOfActualLabelling`, `actualLabellingQuotient`,
`actualLabellingOfCocompactTree`, `CanonicalGraph`), tree re-rooting invariance
(`actualLabellingTreeReroot`, `treeReroot_equiv_of_actualLabelling`), and quotient/unfolding
pullbacks (`actualLabellingOfNecQuotient`, `isCocompactRootedTree_unfolding_of_hasActualLabelling`).

## Source correspondence
Section 2 (`main.tex` lines 413–516) of `arXiv:2507.07503`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2507_07503
universe u u' v v' w w'

/-! ### 1. Star Finiteness, Directed-Tree Parents, and Outgoing Target Multisets -/

/-- Canonical equivalence between `Quiver.Star p` and `Quiver.Star p.target` on an unfolding. -/
@[expose] def unfoldingStarEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) : Quiver.Star p ≃ Quiver.Star p.target :=
  ⟨fun s ↦ ⟨s.1.target, s.2.down.arrow⟩, fun t ↦ ⟨⟨t.1, p.path.cons t.2⟩, ULift.up ⟨t.2, rfl⟩⟩,
    by rintro ⟨⟨_, _⟩, ⟨⟨arr, hp⟩⟩⟩; dsimp at arr hp; subst hp; rfl, fun _ ↦ rfl⟩
@[simp] theorem unfoldingStarEquiv_fst {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) (s : Quiver.Star p) :
    (unfoldingStarEquiv p s).1 = s.1.target := rfl
@[simp] theorem unfoldingStarEquiv_symm_fst {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) (t : Quiver.Star p.target) :
    ((unfoldingStarEquiv p).symm t).1 = ⟨t.1, p.path.cons t.2⟩ := rfl
/-- Finiteness of outgoing stars on `Quiver.UnfoldingVertex R`. -/
instance instFiniteStarUnfoldingVertex {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} (p : Quiver.UnfoldingVertex R) :
    Finite (Quiver.Star p) := Finite.of_equiv _ (unfoldingStarEquiv p).symm

namespace IsDirectedTree
variable {V : Type u} [Quiver.{v} V] {R : V}
/-- In a directed tree `(V, R)`, the root `R` has no incoming arrows. -/
theorem no_incoming_root (hT : IsDirectedTree V R) (u : V) : IsEmpty (u ⟶ R) := ⟨fun e ↦ by
  have h := congrArg Quiver.Path.length
    ((hT.rootPath_uniq ((hT.rootPath u).cons e)).trans (hT.rootPath_uniq .nil).symm)
  simp at h⟩
/-- In a directed tree `(V, R)`, every vertex `q : V` has at most one incoming arrow. -/
theorem subsingleton_costar (hT : IsDirectedTree V R) (q : V) : Subsingleton (Quiver.Costar q) :=
  ⟨fun ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ ↦ by
    obtain rfl : b₁ = b₂ := Quiver.Path.obj_eq_of_cons_eq_cons ((hT.rootPath_uniq
      ((hT.rootPath b₁).cons e₁)).trans (hT.rootPath_uniq ((hT.rootPath b₂).cons e₂)).symm)
    exact congrArg (Sigma.mk b₁) ((hT.subsingleton_hom b₁ q).allEq e₁ e₂)⟩
private def pathLastParent : ∀ {w : V}, Quiver.Path R w → w ≠ R → Σ u : V, u ⟶ w
  | _, .nil, hw => (hw rfl).elim | _, .cons (b := u) _ e, _ => ⟨u, e⟩
/-- The unique immediate predecessor (parent) of a non-root vertex `v` in a directed tree. -/
noncomputable def parent (hT : IsDirectedTree V R) (v : { v : V // v ≠ R }) : V :=
  (pathLastParent (hT.rootPath v.1) v.2).1
/-- The unique incoming arrow from `hT.parent v` to `v.1` in a directed tree. -/
noncomputable def parentHom (hT : IsDirectedTree V R) (v : { v : V // v ≠ R }) :
    hT.parent v ⟶ v.1 := (pathLastParent (hT.rootPath v.1) v.2).2
/-- Any arrow `e : u ⟶ v.1` into a non-root vertex `v` originates at `hT.parent v`. -/
theorem parent_eq_of_hom (hT : IsDirectedTree V R) {u : V} (v : { v : V // v ≠ R })
    (e : u ⟶ v.1) : u = hT.parent v := by
  rcases v with ⟨w, hw⟩; have heq : (hT.rootPath u).cons e = hT.rootPath w := hT.rootPath_uniq _
  unfold parent; dsimp only; rcases hp : hT.rootPath w with _ | ⟨_, _⟩
  · exact (hw rfl).elim
  · rw [hp] at heq; exact Quiver.Path.obj_eq_of_cons_eq_cons heq
end IsDirectedTree

/-- Re-rooting a directed tree with finite outgoing stars preserves finiteness of outgoing stars. -/
instance instFiniteStarTreeReroot {V : Type u} [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R)
    [instS : ∀ u : V, Finite (@Quiver.Star V _ u)] (p : V) (q : TreeReroot V hT p) :
    Finite (Quiver.Star q) := by
  let _ : Fintype (@Quiver.Star V _ q) := @Fintype.ofFinite _ (instS q)
  let _ : Fintype (@Quiver.Costar V _ q) :=
    @Fintype.ofFinite _ (@Finite.of_subsingleton _ (hT.subsingleton_costar q))
  have _ : Finite (@Quiver.Star V _ q ⊕ @Quiver.Costar V _ q) := Finite.of_fintype _
  let toSum : Quiver.Star q → @Quiver.Star V _ q ⊕ @Quiver.Costar V _ q := fun ⟨b, α⟩ ↦
    (treeRerootHomEquiv hT p q b α).map (fun e ↦ ⟨b, e.1⟩) (fun e ↦ ⟨b, e.1⟩)
  have hfst (s : Quiver.Star q) : Sum.elim Sigma.fst Sigma.fst (toSum s) = s.1 := by
    rcases s with ⟨b, α⟩; dsimp [toSum]; cases treeRerootHomEquiv hT p q b α <;> rfl
  refine Finite.of_injective toSum fun ⟨b₁, α₁⟩ ⟨b₂, α₂⟩ h ↦ ?_
  obtain rfl : b₁ = b₂ := (hfst ⟨b₁, α₁⟩).symm.trans ((congrArg _ h).trans (hfst ⟨b₂, α₂⟩))
  exact congrArg (Sigma.mk b₁) (((isDirectedTree_treeReroot hT p).subsingleton_hom q b₁).allEq _ _)

/-- Local `Finite` instance on outgoing stars in a complement subquiver. -/
local instance instFiniteStarComplSubquiverAL {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] (H : Set V) (u : Quiver.ComplSubquiver H) :
    Finite (Quiver.Star u) := Quiver.ComplSubquiver.finite_star u

section OutTargetMultiset
variable {V : Type u} [Quiver.{v} V]
/-- Multiset `t_m(o⁻¹(u))` of target vertices of all outgoing arrows from `u : V`. -/
@[expose] noncomputable def outTargetMultiset (u : V) [Finite (Quiver.Star u)] : Multiset V :=
  (@Finset.univ (Quiver.Star u) (Fintype.ofFinite (Quiver.Star u))).val.map Sigma.fst
/-- Definitional unfolding of `outTargetMultiset`. -/
lemma outTargetMultiset_def (u : V) [Finite (Quiver.Star u)] : outTargetMultiset u =
    (@Finset.univ (Quiver.Star u) (Fintype.ofFinite (Quiver.Star u))).val.map Sigma.fst := rfl
/-- Representation of `outTargetMultiset u` via any `Fintype (Quiver.Star u)` instance. -/
theorem outTargetMultiset_eq_univ_map (u : V) [Fintype (Quiver.Star u)] :
    outTargetMultiset u = (Finset.univ : Finset (Quiver.Star u)).val.map Sigma.fst :=
  congrArg (fun i ↦ (@Finset.univ _ i).val.map Sigma.fst) (Subsingleton.elim _ _)
/-- The cardinality of `outTargetMultiset u` equals `Nat.card (Quiver.Star u)`. -/
@[simp] theorem card_outTargetMultiset (u : V) [Finite (Quiver.Star u)] :
    (outTargetMultiset u).card = Nat.card (Quiver.Star u) := by
  let _ : Fintype (Quiver.Star u) := Fintype.ofFinite _
  rw [outTargetMultiset_eq_univ_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Nat.card_eq_fintype_card]
/-- The cardinality of `outTargetMultiset u` equals `Fintype.card (Quiver.Star u)`. -/
theorem card_outTargetMultiset_eq_fintype_card (u : V) [Fintype (Quiver.Star u)] :
    (outTargetMultiset u).card = Fintype.card (Quiver.Star u) :=
  (card_outTargetMultiset u).trans Nat.card_eq_fintype_card
/-- Membership in `outTargetMultiset u` characterizes existence of an arrow `u ⟶ w`. -/
@[simp, grind =] theorem mem_outTargetMultiset_iff {u w : V} [Finite (Quiver.Star u)] :
    w ∈ outTargetMultiset u ↔ Nonempty (u ⟶ w) := by
  let _ : Fintype (Quiver.Star u) := Fintype.ofFinite _
  rw [outTargetMultiset_eq_univ_map, Multiset.mem_map]
  exact ⟨fun ⟨⟨_, e⟩, _, hw⟩ ↦ ⟨hw ▸ e⟩, fun ⟨e⟩ ↦ ⟨⟨w, e⟩, Finset.mem_univ _, rfl⟩⟩
/-- The multiplicity of `w` in `outTargetMultiset u` equals `Nat.card (u ⟶ w)`. -/
theorem count_outTargetMultiset [DecidableEq V] (u w : V) [Finite (Quiver.Star u)] :
    (outTargetMultiset u).count w = Nat.card (u ⟶ w) := by
  let _ : Fintype (Quiver.Star u) := Fintype.ofFinite _
  rw [outTargetMultiset_eq_univ_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun ⟨⟨_, e⟩, hw⟩ ↦ Quiver.homOfEq e rfl hw.symm, fun e ↦ ⟨⟨w, e⟩, rfl⟩,
    fun ⟨⟨_, _⟩, hw⟩ ↦ by dsimp at hw; subst hw; rfl, fun _ ↦ rfl⟩
private lemma card_star_fiber_eq_count (u : V) [Fintype (Quiver.Star u)] {α : Type*}
    [DecidableEq α] (f : V → α) (c : α) :
    Fintype.card { s : Quiver.Star u // f s.1 = c } = ((outTargetMultiset u).map f).count c := by
  rw [outTargetMultiset_eq_univ_map, Multiset.map_map, Multiset.count_map, Function.comp_def,
    ← Finset.filter_val, ← Finset.card_def, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ eq_comm)
end OutTargetMultiset

section StarMultisetEquiv
variable {V : Type u} {W : Type u'} [Quiver.{v} V] [Quiver.{v'} W] {u : V} {u' : W}
  [Finite (Quiver.Star u)] [Finite (Quiver.Star u')]
/-- Transport of mapped outgoing target multisets along an outgoing-star equivalence. -/
theorem outTargetMultiset_map_of_starEquiv (e : Quiver.Star u ≃ Quiver.Star u') {α : Type*}
    (f : W → α) (g : V → α) (hfg : ∀ s : Quiver.Star u, f (e s).1 = g s.1) :
    (outTargetMultiset u').map f = (outTargetMultiset u).map g := by
  let _ := Fintype.ofFinite (Quiver.Star u); let _ := Fintype.ofFinite (Quiver.Star u')
  have huniv : (Finset.univ : Finset (Quiver.Star u')) =
      (Finset.univ : Finset (Quiver.Star u)).map e.toEmbedding := by ext; simp
  rw [outTargetMultiset_eq_univ_map u', outTargetMultiset_eq_univ_map u, huniv, Finset.map_val,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun s _ ↦ hfg s
private noncomputable def starFiberEquiv {α : Type*} {f : V → α} {g : W → α}
    (h : (outTargetMultiset u).map f = (outTargetMultiset u').map g) (c : α) :
    { s : Quiver.Star u // f s.1 = c } ≃ { t : Quiver.Star u' // g t.1 = c } := by
  classical
  let _ := Fintype.ofFinite (Quiver.Star u); let _ := Fintype.ofFinite (Quiver.Star u')
  exact Fintype.equivOfCardEq (by
    rw [card_star_fiber_eq_count u f c, card_star_fiber_eq_count u' g c, h])
/-- Equality of mapped outgoing target multisets induces a label-preserving star equivalence. -/
noncomputable def starEquivOfMapOutTargetMultisetEq {α : Type*} {f : V → α} {g : W → α}
    (h : (outTargetMultiset u).map f = (outTargetMultiset u').map g) :
    Quiver.Star u ≃ Quiver.Star u' := Equiv.ofFiberEquiv (starFiberEquiv h)
/-- `starEquivOfMapOutTargetMultisetEq h` preserves vertex labels on target endpoints. -/
theorem starEquivOfMapOutTargetMultisetEq_spec {α : Type*} {f : V → α} {g : W → α}
    (h : (outTargetMultiset u).map f = (outTargetMultiset u').map g) (s : Quiver.Star u) :
    g (starEquivOfMapOutTargetMultisetEq h s).1 = f s.1 :=
  Equiv.ofFiberEquiv_map (starFiberEquiv h) s
end StarMultisetEquiv

/-! ### 2. Pre-Actual Labellings and Actual Labellings -/

/-- A *pre-actual labelling* of `V` over a finite label set `X`. -/
structure PreActualLabelling (V : Type u) [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
    (X : Type w) [Finite X] where
  /-- Current-vertex label `l : V → X`. -/
  label : V → X
  /-- Predecessor label `l_p : V → X`. -/
  prevLabel : V → X
  /-- Target-label multiset `M_x` attached to each label `x : X`. -/
  multiset : X → Multiset X
  /-- Outgoing target labels plus `{prevLabel v}` equal `multiset (label v)`. -/
  out_add_prev : ∀ v : V, (outTargetMultiset v).map label + {prevLabel v} = multiset (label v)
  /-- Every arrow `u ⟶ v` satisfies `label u = prevLabel v`. -/
  incoming_eq : ∀ {u v : V}, (u ⟶ v) → label u = prevLabel v

namespace PreActualLabelling
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] {X : Type w} [Finite X]
/-- In any pre-actual labelling, `prevLabel v ∈ multiset (label v)`. -/
theorem prevLabel_mem (L : PreActualLabelling V X) (v : V) :
    L.prevLabel v ∈ L.multiset (L.label v) := by
  rw [← L.out_add_prev v, Multiset.mem_add]; exact Or.inr (Multiset.mem_singleton_self _)
/-- `(outTargetMultiset v).map L.label` equals `(L.multiset (L.label v)).erase (L.prevLabel v)`. -/
theorem map_outTargetMultiset_eq_erase [DecidableEq X] (L : PreActualLabelling V X) (v : V) :
    (outTargetMultiset v).map L.label = (L.multiset (L.label v)).erase (L.prevLabel v) := by
  rw [← L.out_add_prev v, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
/-- Cardinality of `L.multiset (L.label v)` in a pre-actual labelling. -/
theorem card_multiset (L : PreActualLabelling V X) (v : V) :
    (L.multiset (L.label v)).card = Nat.card (Quiver.Star v) + 1 := by
  rw [← L.out_add_prev v, Multiset.card_add, Multiset.card_map, card_outTargetMultiset,
    Multiset.card_singleton]
/-- Transport of a `PreActualLabelling` along an equivalence `X ≃ Y` of finite label sets. -/
@[expose] def reindexEquiv (L : PreActualLabelling V X) {Y : Type w'} [Finite Y] (e : X ≃ Y) :
    PreActualLabelling V Y where
  label v := e (L.label v); prevLabel v := e (L.prevLabel v)
  multiset y := (L.multiset (e.symm y)).map e
  out_add_prev v := by
    rw [e.symm_apply_apply, ← L.out_add_prev v, Multiset.map_add, Multiset.map_map,
      Multiset.map_singleton]; rfl
  incoming_eq f := congrArg e (L.incoming_eq f)
end PreActualLabelling

/-- Existence of a pre-actual labelling on `V` over a finite label type in universe `u`. -/
@[expose] def HasPreActualLabelling (V : Type u) [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] :
    Prop := ∃ (X : Type u) (_ : Finite X), Nonempty (PreActualLabelling V X)
/-- Definitional unfolding of `HasPreActualLabelling`. -/
lemma hasPreActualLabelling_def (V : Type u) [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] :
    HasPreActualLabelling V = ∃ (X : Type u) (_ : Finite X), Nonempty (PreActualLabelling V X) :=
  rfl
/-- Characterization of `HasPreActualLabelling`. -/
@[simp, grind =] theorem hasPreActualLabelling_iff (V : Type u) [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] :
    HasPreActualLabelling V ↔ ∃ (X : Type u) (_ : Finite X), Nonempty (PreActualLabelling V X) :=
  Iff.rfl
/-- Universe-polymorphic witness builder for `HasPreActualLabelling`. -/
theorem hasPreActualLabelling_of_nonempty {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {X : Type w} [Finite X] (L : PreActualLabelling V X) :
    HasPreActualLabelling V := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  exact ⟨ULift.{u} (Fin n), inferInstance, ⟨L.reindexEquiv (e.trans Equiv.ulift.symm)⟩⟩

/-- An *actual labelling* of `(V, R)` over a finite label set `X`. -/
structure ActualLabelling (V : Type u) [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
    (R : V) (X : Type w) [Finite X] where
  /-- The root `R` has no incoming arrows (`t⁻¹(R) = ∅`). -/
  no_incoming_root : ∀ u : V, IsEmpty (u ⟶ R)
  /-- Current-vertex label `l : V → X`. -/
  label : V → X
  /-- Predecessor label `l_p : V \ {R} → X`. -/
  prevLabel : { v : V // v ≠ R } → X
  /-- Target-label multiset `M_x` attached to each label `x : X`. -/
  multiset : X → Multiset X
  /-- Outgoing target labels plus `{prevLabel v}` equal `multiset (label v)` for `v ≠ R`. -/
  out_add_prev : ∀ v : { v : V // v ≠ R },
    (outTargetMultiset v.1).map label + {prevLabel v} = multiset (label v.1)
  /-- Every arrow `u ⟶ v` into `v ≠ R` satisfies `label u = prevLabel v`. -/
  incoming_eq : ∀ {u : V} (v : { v : V // v ≠ R }), (u ⟶ v.1) → label u = prevLabel v
  /-- Outgoing target labels from `R` equal `multiset (label R)`. -/
  root_multiset : (outTargetMultiset R).map label = multiset (label R)

/-- Outgoing-star equivalence `Quiver.Star u ≃ Quiver.Star u.1` on
`Quiver.ComplSubquiver ({R} : Set V)` when `R` has no incoming arrows. -/
def complSingletonStarEquiv {V : Type u} [Quiver.{v} V] {R : V} (hno : ∀ u : V, IsEmpty (u ⟶ R))
    (u : Quiver.ComplSubquiver ({R} : Set V)) : Quiver.Star u ≃ Quiver.Star u.1 where
  toFun s := ⟨s.1.1, s.2⟩
  invFun t :=
    ⟨⟨t.1, fun h ↦ (hno u.1).false (Quiver.homOfEq t.2 rfl (Set.mem_singleton_iff.mp h))⟩, t.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Inclusion of `V \ {R}` is bijective on outgoing stars when `R` has no incoming arrows. -/
theorem complRoot_incl_star_bijective {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (u : Quiver.ComplSubquiver ({R} : Set V)) :
    Function.Bijective ((Quiver.ComplSubquiver.incl ({R} : Set V)).star u) :=
  ⟨fun ⟨y₁, e₁⟩ ⟨y₂, e₂⟩ h ↦ by
    obtain rfl : y₁ = y₂ := Subtype.ext (congrArg Sigma.fst h)
    exact congrArg (Sigma.mk y₁) (eq_of_heq (Sigma.ext_iff.mp h).2),
   fun ⟨z, e⟩ ↦
     ⟨⟨⟨z, fun hR ↦ (hNoIn u.1).false (Quiver.homOfEq e rfl (Set.mem_singleton_iff.mp hR))⟩, e⟩,
       rfl⟩⟩

namespace ActualLabelling
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
  {R : V} {X : Type w} [Finite X]
/-- For every non-root vertex `v`, `L.prevLabel v ∈ L.multiset (L.label v.1)`. -/
theorem prevLabel_mem (L : ActualLabelling V R X) (v : { v : V // v ≠ R }) :
    L.prevLabel v ∈ L.multiset (L.label v.1) := by
  rw [← L.out_add_prev v, Multiset.mem_add]; exact Or.inr (Multiset.mem_singleton_self _)
/-- Outgoing target labels at `v ≠ R` equal `(L.multiset (L.label v.1)).erase (L.prevLabel v)`. -/
theorem map_outTargetMultiset_eq_erase [DecidableEq X] (L : ActualLabelling V R X)
    (v : { v : V // v ≠ R }) :
    (outTargetMultiset v.1).map L.label = (L.multiset (L.label v.1)).erase (L.prevLabel v) := by
  rw [← L.out_add_prev v, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
/-- Cardinality of `L.multiset (L.label v.1)` at a non-root vertex `v ≠ R`. -/
theorem card_multiset_nonroot (L : ActualLabelling V R X) (v : { v : V // v ≠ R }) :
    (L.multiset (L.label v.1)).card = Nat.card (Quiver.Star v.1) + 1 := by
  rw [← L.out_add_prev v, Multiset.card_add, Multiset.card_map, card_outTargetMultiset,
    Multiset.card_singleton]
/-- Cardinality of `L.multiset (L.label R)` at the root `R`. -/
theorem card_multiset_root (L : ActualLabelling V R X) :
    (L.multiset (L.label R)).card = Nat.card (Quiver.Star R) := by
  rw [← L.root_multiset, Multiset.card_map, card_outTargetMultiset]
/-- Restriction of `L : ActualLabelling V R X` to `Quiver.ComplSubquiver ({R} : Set V)`. -/
@[expose] def toPreActualLabelling (L : ActualLabelling V R X) :
    PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X where
  label v := L.label v.1
  prevLabel v := L.prevLabel ⟨v.1, Set.mem_singleton_iff.not.mp v.2⟩
  multiset := L.multiset
  out_add_prev v := by
    rw [outTargetMultiset_map_of_starEquiv (complSingletonStarEquiv L.no_incoming_root v).symm
      (fun w : Quiver.ComplSubquiver ({R} : Set V) ↦ L.label w.1) L.label fun _ ↦ rfl]
    exact L.out_add_prev ⟨v.1, Set.mem_singleton_iff.not.mp v.2⟩
  incoming_eq {_ v} e := L.incoming_eq ⟨v.1, Set.mem_singleton_iff.not.mp v.2⟩ e
/-- Transport of an `ActualLabelling` along an equivalence `X ≃ Y` of finite label sets. -/
@[expose] def reindexEquiv (L : ActualLabelling V R X) {Y : Type w'} [Finite Y] (e : X ≃ Y) :
    ActualLabelling V R Y where
  no_incoming_root := L.no_incoming_root; label v := e (L.label v); prevLabel v := e (L.prevLabel v)
  multiset y := (L.multiset (e.symm y)).map e
  out_add_prev v := by
    rw [e.symm_apply_apply, ← L.out_add_prev v, Multiset.map_add, Multiset.map_map,
      Multiset.map_singleton]; rfl
  incoming_eq v f := congrArg e (L.incoming_eq v f)
  root_multiset := by rw [e.symm_apply_apply, ← L.root_multiset, Multiset.map_map]; rfl
end ActualLabelling

section HasActualLabellingAPI
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
/-- Existence of an actual labelling on `(V, R)` over a finite label type in universe `u`. -/
@[expose] def HasActualLabelling (V : Type u) [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
    (R : V) : Prop := ∃ (X : Type u) (_ : Finite X), Nonempty (ActualLabelling V R X)
/-- Definitional unfolding of `HasActualLabelling`. -/
lemma hasActualLabelling_def (V : Type u) [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] (R : V) :
    HasActualLabelling V R = ∃ (X : Type u) (_ : Finite X), Nonempty (ActualLabelling V R X) := rfl
/-- Characterization of `HasActualLabelling`. -/
@[simp, grind =] theorem hasActualLabelling_iff (V : Type u) [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] (R : V) :
    HasActualLabelling V R ↔ ∃ (X : Type u) (_ : Finite X), Nonempty (ActualLabelling V R X) :=
  Iff.rfl
/-- Universe-polymorphic witness builder for `HasActualLabelling`. -/
theorem hasActualLabelling_of_nonempty {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) : HasActualLabelling V R := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  exact ⟨ULift.{u} (Fin n), inferInstance, ⟨L.reindexEquiv (e.trans Equiv.ulift.symm)⟩⟩
/-- Any quiver `(V, R)` admitting an actual labelling has no incoming arrows at `R`. -/
theorem HasActualLabelling.no_incoming_root {R : V} (h : HasActualLabelling V R) (u : V) :
    IsEmpty (u ⟶ R) := by obtain ⟨_, _, ⟨L⟩⟩ := h; exact L.no_incoming_root u
/-- Any actually labelled `(V, R)` admits a pre-actual labelling on
`Quiver.ComplSubquiver ({R} : Set V)`. -/
theorem HasActualLabelling.hasPreActualLabelling_nonRoot {R : V} (h : HasActualLabelling V R) :
    HasPreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) := by
  obtain ⟨_, _, ⟨L⟩⟩ := h; exact hasPreActualLabelling_of_nonempty L.toPreActualLabelling
end HasActualLabellingAPI

/-! ### 3. Non-Edge-Collapsing Relation Induced by an Actual Labelling -/

namespace ActualLabelling
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
  {R : V} {X : Type w} [Finite X]
/-- Combined vertex invariant `l_a(v) = (l_p(v), l(v)) : Option X × X`. -/
@[expose] noncomputable def fullLabel (L : ActualLabelling V R X) (v : V) : Option X × X := by
  classical exact (if h : v = R then none else some (L.prevLabel ⟨v, h⟩), L.label v)
@[simp] theorem fullLabel_snd (L : ActualLabelling V R X) (v : V) :
    (L.fullLabel v).2 = L.label v := rfl
@[simp] theorem fullLabel_root (L : ActualLabelling V R X) :
    L.fullLabel R = (none, L.label R) := by classical simp [fullLabel]
/-- Value of `L.fullLabel v` at a non-root vertex `v ≠ R`. -/
theorem fullLabel_of_ne_root (L : ActualLabelling V R X) {v : V} (hv : v ≠ R) :
    L.fullLabel v = (some (L.prevLabel ⟨v, hv⟩), L.label v) := by classical simp [fullLabel, hv]
theorem fullLabel_eq_root_iff (L : ActualLabelling V R X) (v : V) :
    L.fullLabel v = L.fullLabel R ↔ v = R := by
  refine ⟨fun h ↦ ?_, congrArg L.fullLabel⟩
  by_contra hv; have h1 := congrArg Prod.fst h
  rw [fullLabel_of_ne_root L hv, fullLabel_root] at h1; cases h1
@[simp] theorem fullLabel_eq_none_label_root_iff (L : ActualLabelling V R X) (v : V) :
    L.fullLabel v = (none, L.label R) ↔ v = R := by
  rw [← fullLabel_root, fullLabel_eq_root_iff]
/-- Characterization of `L.fullLabel v = L.fullLabel w` on non-root vertices. -/
theorem fullLabel_eq_iff_of_ne_root (L : ActualLabelling V R X) {v w : V} (hv : v ≠ R)
    (hw : w ≠ R) : L.fullLabel v = L.fullLabel w ↔
      L.prevLabel ⟨v, hv⟩ = L.prevLabel ⟨w, hw⟩ ∧ L.label v = L.label w := by
  rw [fullLabel_of_ne_root L hv, fullLabel_of_ne_root L hw, Prod.mk.injEq, Option.some.injEq]
/-- Outgoing target labels at `v` are uniquely determined by `L.fullLabel v` and `L.multiset`. -/
theorem map_outTargetMultiset_eq_match_fullLabel [DecidableEq X] (L : ActualLabelling V R X)
    (v : V) : (outTargetMultiset v).map L.label =
      match L.fullLabel v with
      | (none, x) => L.multiset x | (some p, x) => (L.multiset x).erase p := by
  by_cases hv : v = R
  · subst hv; rw [fullLabel_root]; exact L.root_multiset
  · rw [fullLabel_of_ne_root L hv]; exact L.map_outTargetMultiset_eq_erase ⟨v, hv⟩
/-- Equal full labels imply equal multisets of outgoing target labels. -/
theorem map_outTargetMultiset_eq_of_fullLabel_eq (L : ActualLabelling V R X) {u w : V}
    (h : L.fullLabel u = L.fullLabel w) :
    (outTargetMultiset u).map L.label = (outTargetMultiset w).map L.label := by
  classical
  rw [L.map_outTargetMultiset_eq_match_fullLabel u, L.map_outTargetMultiset_eq_match_fullLabel w, h]
/-- Along any arrow `e : u ⟶ v`, `L.fullLabel v` equals `(some (L.label u), L.label v)`. -/
theorem fullLabel_target_of_hom (L : ActualLabelling V R X) {u v : V} (e : u ⟶ v) :
    L.fullLabel v = (some (L.label u), L.label v) := by
  have hv : v ≠ R := fun hR ↦ (L.no_incoming_root u).false (hR ▸ e)
  rw [L.fullLabel_of_ne_root hv, L.incoming_eq ⟨v, hv⟩ e]
end ActualLabelling

private noncomputable def necRelOfCombinedLabel {W : Type u} [Quiver.{v} W]
    [∀ w : W, Finite (Quiver.Star w)] {α : Type*} {X : Type w'} (fl : W → α × X)
    (hout : ∀ w₁ w₂ : W, fl w₁ = fl w₂ → (outTargetMultiset w₁).map (fun z ↦ (fl z).2) =
      (outTargetMultiset w₂).map (fun z ↦ (fl z).2))
    (hedg : ∀ {w₁ z₁ w₂ z₂ : W}, (w₁ ⟶ z₁) → (w₂ ⟶ z₂) →
      (fl w₁).2 = (fl w₂).2 → (fl z₁).2 = (fl z₂).2 → fl z₁ = fl z₂) :
    Quiver.NonEdgeCollapsingRel W :=
  let srel : Setoid W := Setoid.ker fl
  let rep (u : W) : W := Quotient.out (Quotient.mk srel u)
  have hrep (u : W) : fl u = fl (rep u) :=
    (Quotient.exact (Quotient.out_eq (Quotient.mk srel u))).symm
  let eu (u : W) := starEquivOfMapOutTargetMultisetEq (hout u (rep u) (hrep u))
  have heu (u : W) (s : Quiver.Star u) :=
    starEquivOfMapOutTargetMultisetEq_spec (hout u (rep u) (hrep u)) s
  { vertSetoid := srel
    starEquiv := fun {u w} h ↦
      (eu u).trans
        ((Quiver.starTransport (congrArg Quotient.out (Quotient.sound h))).trans (eu w).symm)
    starEquiv_refl := fun u ↦ Equiv.ext fun s ↦ (eu u).left_inv s
    starEquiv_trans := fun {_ _ z} _ _ s ↦ by
      apply (eu z).injective; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact Sigma.ext rfl ((Quiver.homOfEq_heq _ rfl _).trans
        ((Quiver.homOfEq_heq _ rfl _).trans (Quiver.homOfEq_heq _ rfl _)).symm)
    target_rel := fun {u w} h s ↦ by
      let t : Quiver.Star w :=
        (eu w).symm (Quiver.starTransport (congrArg Quotient.out (Quotient.sound h)) (eu u s))
      have h2 := heu w t; rw [(eu w).apply_symm_apply] at h2
      exact hedg s.2 t.2 (congrArg Prod.snd h) ((heu u s).symm.trans h2) }

section NecQuotientOfActualLabelling
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
  {R : V} {X : Type w} [Finite X]
/-- Non-edge-collapsing equivalence relation `~_l` induced by an actual labelling `L`. -/
noncomputable def necRelOfActualLabelling (L : ActualLabelling V R X) :
    Quiver.NonEdgeCollapsingRel V :=
  necRelOfCombinedLabel L.fullLabel (fun _ _ h ↦ L.map_outTargetMultiset_eq_of_fullLabel_eq h)
    fun e₁ e₂ hw hz ↦ by
      rw [L.fullLabel_target_of_hom e₁, L.fullLabel_target_of_hom e₂]
      exact Prod.ext (congrArg some hw) hz
@[simp] theorem necRelOfActualLabelling_rel_iff (L : ActualLabelling V R X) {u w : V} :
    (necRelOfActualLabelling L).vertSetoid.r u w ↔ L.fullLabel u = L.fullLabel w := Iff.rfl
theorem necRelOfActualLabelling_rel_root_iff (L : ActualLabelling V R X) (u : V) :
    (necRelOfActualLabelling L).vertSetoid.r u R ↔ u = R := L.fullLabel_eq_root_iff u
theorem necRelOfActualLabelling_mk_eq_root_iff (L : ActualLabelling V R X) (u : V) :
    Quiver.NecQuotient.mk (necRelOfActualLabelling L) u =
      Quiver.NecQuotient.mk (necRelOfActualLabelling L) R ↔ u = R :=
  (Quiver.NecQuotient.mk_eq_iff _).trans (necRelOfActualLabelling_rel_root_iff L u)
/-- The quotient quiver `Quiver.NecQuotient (necRelOfActualLabelling L)` has finitely many
vertices. -/
instance instFiniteNecQuotientActualLabelling (L : ActualLabelling V R X) :
    Finite (Quiver.NecQuotient (necRelOfActualLabelling L)) :=
  Finite.of_injective (Quotient.lift L.fullLabel fun _ _ h ↦ h)
    fun x y h ↦ Quotient.inductionOn₂ x y (fun _ _ h' ↦ Quotient.sound h') h
/-- Induced actual labelling on `Quiver.NecQuotient (necRelOfActualLabelling L)`. -/
noncomputable def actualLabellingQuotient (L : ActualLabelling V R X) :
    ActualLabelling (Quiver.NecQuotient (necRelOfActualLabelling L))
      (Quiver.NecQuotient.mk (necRelOfActualLabelling L) R) X :=
  let rel := necRelOfActualLabelling L
  let qFull : Quiver.NecQuotient rel → Option X × X := Quotient.lift L.fullLabel fun _ _ h ↦ h
  let qLabel : Quiver.NecQuotient rel → X := fun x ↦ (qFull x).2
  have hmap (u : V) : (outTargetMultiset (Quiver.NecQuotient.mk rel u)).map qLabel =
      (outTargetMultiset u).map L.label :=
    outTargetMultiset_map_of_starEquiv (Quiver.NecQuotient.starEquiv rel u)
      qLabel L.label fun _ ↦ rfl
  { no_incoming_root := fun x ↦ ⟨fun α ↦ by
      obtain ⟨u, rfl⟩ := Quiver.NecQuotient.mk_surjective rel x
      let s := (Quiver.NecQuotient.starEquiv rel u).symm ⟨Quiver.NecQuotient.mk rel R, α⟩
      have hs : Quiver.NecQuotient.mk rel s.1 = Quiver.NecQuotient.mk rel R :=
        congrArg Sigma.fst ((Quiver.NecQuotient.starEquiv rel u).apply_symm_apply _)
      exact (L.no_incoming_root u).false (((necRelOfActualLabelling_mk_eq_root_iff L s.1).mp hs) ▸
        s.2)⟩,
    label := qLabel, prevLabel := fun x ↦ (qFull x.1).1.getD (L.label R), multiset := L.multiset,
    out_add_prev := fun ⟨x, hx⟩ ↦ by
      obtain ⟨v, rfl⟩ := Quiver.NecQuotient.mk_surjective rel x
      have hv : v ≠ R := fun hR ↦ hx (congrArg (Quiver.NecQuotient.mk rel) hR)
      change (outTargetMultiset (Quiver.NecQuotient.mk rel v)).map qLabel +
        {(L.fullLabel v).1.getD (L.label R)} = L.multiset (L.label v)
      rw [hmap v, L.fullLabel_of_ne_root hv]; exact L.out_add_prev ⟨v, hv⟩,
    incoming_eq := fun {x} ⟨y, _⟩ α ↦ by
      obtain ⟨u, rfl⟩ := Quiver.NecQuotient.mk_surjective rel x
      let s := (Quiver.NecQuotient.starEquiv rel u).symm ⟨y, α⟩
      have hs : Quiver.NecQuotient.mk rel s.1 = y :=
        congrArg Sigma.fst ((Quiver.NecQuotient.starEquiv rel u).apply_symm_apply ⟨y, α⟩)
      change L.label u = (qFull y).1.getD (L.label R); rw [← hs]
      change L.label u = (L.fullLabel s.1).1.getD (L.label R)
      rw [L.fullLabel_target_of_hom s.2]; rfl,
    root_multiset := (hmap R).trans L.root_multiset }
@[simp] theorem actualLabellingQuotient_label_mk (L : ActualLabelling V R X) (u : V) :
    (actualLabellingQuotient L).label (Quiver.NecQuotient.mk _ u) = L.label u := by rfl
@[simp] theorem actualLabellingQuotient_multiset (L : ActualLabelling V R X) :
    (actualLabellingQuotient L).multiset = L.multiset := by rfl
end NecQuotientOfActualLabelling

/-! ### 4. Canonical Graph $CG(\mathcal{T}, R)$ of a Cocompact Rooted Tree -/

section DirectedTreeUndirectedNeighbors
variable {V : Type u} [Quiver.{v} V] {R : V}
private noncomputable def treeRootNeighborEquiv (hT : IsDirectedTree V R) :
    (TauCeti.Quiver.underlyingGraph V).neighborSet R ≃ Quiver.Star R :=
  ⟨fun w ↦ ⟨w.1, ((TauCeti.Quiver.underlyingGraph_adj.mp w.2).2.resolve_right
      fun ⟨f⟩ ↦ (hT.no_incoming_root w.1).false f).some⟩,
    fun s ↦ ⟨s.1, TauCeti.Quiver.underlyingGraph_adj_of_hom s.2
      fun h ↦ (hT.empty_reverse_hom s.2).false (h ▸ s.2)⟩,
    fun ⟨_, _⟩ ↦ Subtype.ext rfl,
    fun ⟨w, e⟩ ↦ Sigma.ext rfl (heq_of_eq ((hT.subsingleton_hom R w).allEq _ e))⟩
private noncomputable def treeNonRootNeighborEquiv (hT : IsDirectedTree V R)
    (v : { v : V // v ≠ R }) :
    (TauCeti.Quiver.underlyingGraph V).neighborSet v.1 ≃ Quiver.Star v.1 ⊕ PUnit.{1} := by
  classical exact
    { toFun := fun w ↦ if h : Nonempty (v.1 ⟶ w.1) then .inl ⟨w.1, h.some⟩ else .inr PUnit.unit
      invFun := fun
        | .inl s => ⟨s.1, TauCeti.Quiver.underlyingGraph_adj_of_hom s.2
            fun h ↦ (hT.empty_reverse_hom s.2).false (h ▸ s.2)⟩
        | .inr _ => ⟨hT.parent v, (TauCeti.Quiver.underlyingGraph_adj_of_hom (hT.parentHom v)
            fun h ↦ (hT.empty_reverse_hom (hT.parentHom v)).false (h ▸ hT.parentHom v)).symm⟩
      left_inv := fun ⟨w, hadj⟩ ↦ by
        dsimp only; split_ifs with h
        · rfl
        · obtain ⟨f⟩ := (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2.resolve_left h
          exact Subtype.ext (hT.parent_eq_of_hom v f).symm
      right_inv := fun
        | .inl ⟨w, e⟩ => by
          dsimp only; split_ifs with h
          exacts [congrArg Sum.inl
            (Sigma.ext rfl (heq_of_eq ((hT.subsingleton_hom v.1 w).allEq _ e))), (h ⟨e⟩).elim]
        | .inr .unit => by
          dsimp only; split_ifs with h
          exacts [((hT.empty_reverse_hom (hT.parentHom v)).false h.some).elim, rfl] }
private lemma finite_neighborSet_of_isDirectedTree (hT : IsDirectedTree V R)
    [∀ u : V, Finite (Quiver.Star u)] (u : V) :
    Finite ((TauCeti.Quiver.underlyingGraph V).neighborSet u) := by
  let _ : Fintype (Quiver.Star u) := Fintype.ofFinite _
  by_cases hu : u = R
  · subst hu; exact Finite.of_equiv _ (treeRootNeighborEquiv hT).symm
  · have _ : Finite (Quiver.Star u ⊕ PUnit.{1}) := Finite.of_fintype _
    exact Finite.of_equiv _ (treeNonRootNeighborEquiv hT ⟨u, hu⟩).symm
private noncomputable def undirectedNeighborMultiset {W : Type u} (G : SimpleGraph W) (u : W)
    [Finite (G.neighborSet u)] : Multiset W :=
  (@Finset.univ (G.neighborSet u) (Fintype.ofFinite (G.neighborSet u))).val.map Subtype.val
private lemma undirectedNeighborMultiset_congr {W : Type u} {G₁ G₂ : SimpleGraph W}
    (hG : G₁ = G₂) (u : W) [Finite (G₁.neighborSet u)] [Finite (G₂.neighborSet u)] :
    undirectedNeighborMultiset G₁ u = undirectedNeighborMultiset G₂ u := by subst hG; rfl
private noncomputable def treeNeighborMultiset (hT : IsDirectedTree V R)
    [∀ u : V, Finite (Quiver.Star u)] (u : V) : Multiset V :=
  @undirectedNeighborMultiset V _ u (finite_neighborSet_of_isDirectedTree hT u)
private lemma treeNeighborMultiset_root (hT : IsDirectedTree V R)
    [∀ u : V, Finite (Quiver.Star u)] : treeNeighborMultiset hT R = outTargetMultiset R := by
  let _ := @Fintype.ofFinite _ (finite_neighborSet_of_isDirectedTree hT R)
  let _ := Fintype.ofFinite (Quiver.Star R)
  have huniv : (Finset.univ : Finset ((TauCeti.Quiver.underlyingGraph V).neighborSet R)) =
      (Finset.univ : Finset (Quiver.Star R)).map (treeRootNeighborEquiv hT).symm.toEmbedding := by
    ext; simp
  change (Finset.univ : Finset ((TauCeti.Quiver.underlyingGraph V).neighborSet R)).val.map
    Subtype.val = outTargetMultiset R
  rw [outTargetMultiset_eq_univ_map, huniv, Finset.map_val, Multiset.map_map]; rfl
private lemma treeNeighborMultiset_ne_root (hT : IsDirectedTree V R)
    [∀ u : V, Finite (Quiver.Star u)] (v : { v : V // v ≠ R }) :
    treeNeighborMultiset hT v.1 = outTargetMultiset v.1 + {hT.parent v} := by
  let _ := @Fintype.ofFinite _ (finite_neighborSet_of_isDirectedTree hT v.1)
  let _ := Fintype.ofFinite (Quiver.Star v.1)
  have huniv : (Finset.univ : Finset ((TauCeti.Quiver.underlyingGraph V).neighborSet v.1)) =
      (Finset.univ : Finset (Quiver.Star v.1 ⊕ PUnit.{1})).map
        (treeNonRootNeighborEquiv hT v).symm.toEmbedding := by ext; simp
  change (Finset.univ : Finset ((TauCeti.Quiver.underlyingGraph V).neighborSet v.1)).val.map
    Subtype.val = outTargetMultiset v.1 + {hT.parent v}
  rw [outTargetMultiset_eq_univ_map, huniv, Finset.map_val, ← Finset.univ_disjSum_univ,
    Finset.val_disjSum, Multiset.map_map, Multiset.map_disjSum]; rfl
end DirectedTreeUndirectedNeighbors

/-- Finite label set of undirected automorphism orbits `V(T) / Aut(underlyingGraph T)`. -/
@[expose] def CocompactOrbitQuot {T : Type u} [Quiver.{v} T] {R : T}
    (hT : IsDirectedTree T R) (_hcoc : IsCocompactRootedTree T hT) : Type u :=
  MulAction.orbitRel.Quotient
    (TauCeti.Quiver.underlyingGraph T ≃g TauCeti.Quiver.underlyingGraph T) T
/-- Finiteness of `CocompactOrbitQuot hT hcoc` deduced from cocompactness of `(T, R)`. -/
instance instFiniteCocompactOrbitQuot {T : Type u} [Quiver.{v} T] {R : T}
    (hT : IsDirectedTree T R) (hcoc : IsCocompactRootedTree T hT) :
    Finite (CocompactOrbitQuot hT hcoc) :=
  (SimpleGraph.isCocompact_iff _).mp
    ((isCocompactRootedTree_iff_isCocompact_underlyingGraph hT).mp hcoc)

section CocompactTreeLabelling
variable {T : Type u} [Quiver.{v} T] {R : T}
private noncomputable def orbitMk (hT : IsDirectedTree T R) (hcoc : IsCocompactRootedTree T hT)
    (q : T) : CocompactOrbitQuot hT hcoc := Quotient.mk'' q
private lemma neighborOrbitMultiset_aut_eq (hT : IsDirectedTree T R)
    [∀ u : T, Finite (Quiver.Star u)] (hcoc : IsCocompactRootedTree T hT)
    (g : TauCeti.Quiver.underlyingGraph T ≃g TauCeti.Quiver.underlyingGraph T) (u : T) :
    (treeNeighborMultiset hT (g u)).map (orbitMk hT hcoc) =
      (treeNeighborMultiset hT u).map (orbitMk hT hcoc) := by
  let G := TauCeti.Quiver.underlyingGraph T
  let _ := @Fintype.ofFinite _ (finite_neighborSet_of_isDirectedTree hT (g u))
  let _ := @Fintype.ofFinite _ (finite_neighborSet_of_isDirectedTree hT u)
  let eg : G.neighborSet u ≃ G.neighborSet (g u) :=
    ⟨fun w ↦ ⟨g w.1, g.map_adj_iff.mpr w.2⟩, fun z ↦ ⟨g.symm z.1, by
      have hadj : G.Adj (g.symm (g u)) (g.symm z.1) := g.symm.map_adj_iff.mpr z.2
      rwa [g.symm_apply_apply u] at hadj⟩,
      fun _ ↦ Subtype.ext (g.symm_apply_apply _), fun _ ↦ Subtype.ext (g.apply_symm_apply _)⟩
  have huniv : (Finset.univ : Finset (G.neighborSet (g u))) =
      (Finset.univ : Finset (G.neighborSet u)).map eg.toEmbedding := by ext; simp
  change ((Finset.univ : Finset (G.neighborSet (g u))).val.map Subtype.val).map (orbitMk hT hcoc) =
    ((Finset.univ : Finset (G.neighborSet u)).val.map Subtype.val).map (orbitMk hT hcoc)
  rw [huniv, Finset.map_val, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ Quotient.sound ⟨g, rfl⟩
/-- Canonical actual labelling on a cocompact directed tree `(T, R)` over `CocompactOrbitQuot`. -/
noncomputable def actualLabellingOfCocompactTree (hT : IsDirectedTree T R)
    [∀ u : T, Finite (Quiver.Star u)] (hcoc : IsCocompactRootedTree T hT) :
    ActualLabelling T R (CocompactOrbitQuot hT hcoc) where
  no_incoming_root := hT.no_incoming_root; label := orbitMk hT hcoc
  prevLabel v := orbitMk hT hcoc (hT.parent v)
  multiset := Quotient.lift (fun u : T ↦ (treeNeighborMultiset hT u).map (orbitMk hT hcoc))
    fun _ u₂ ⟨g, hg⟩ ↦ by dsimp at hg; subst hg; exact neighborOrbitMultiset_aut_eq hT hcoc g u₂
  out_add_prev v := by
    change (outTargetMultiset v.1).map (orbitMk hT hcoc) + {orbitMk hT hcoc (hT.parent v)} =
      (treeNeighborMultiset hT v.1).map (orbitMk hT hcoc)
    rw [treeNeighborMultiset_ne_root hT v, Multiset.map_add, Multiset.map_singleton]
  incoming_eq v e := congrArg (orbitMk hT hcoc) (hT.parent_eq_of_hom v e)
  root_multiset := congrArg (Multiset.map (orbitMk hT hcoc)) (treeNeighborMultiset_root hT).symm
/-- Equality of `actualLabellingOfCocompactTree` labels characterizes re-rooted tree isomorphism. -/
theorem actualLabellingOfCocompactTree_label_eq_iff (hT : IsDirectedTree T R)
    [∀ u : T, Finite (Quiver.Star u)] (hcoc : IsCocompactRootedTree T hT) (q₁ q₂ : T) :
    (actualLabellingOfCocompactTree hT hcoc).label q₁ =
        (actualLabellingOfCocompactTree hT hcoc).label q₂ ↔
      Nonempty (Quiver.RootedEquiv (TreeReroot T hT q₁) (treeRerootVertex hT q₁ q₁)
        (TreeReroot T hT q₂) (treeRerootVertex hT q₂ q₂)) := by
  change orbitMk hT hcoc q₁ = orbitMk hT hcoc q₂ ↔ _
  rw [nonempty_rootedEquiv_treeReroot_iff_exists_underlyingGraph_aut]
  exact ⟨fun h ↦ by obtain ⟨g, hg⟩ := Quotient.exact h
                    exact ⟨g.symm, (by simpa using congrArg g.symm hg : q₂ = g.symm q₁).symm⟩,
    fun ⟨g, hg⟩ ↦ Quotient.sound ⟨g.symm, by simpa using (congrArg g.symm hg).symm⟩⟩
/-- Predecessor-label equality characterizes isomorphism of trees re-rooted at parents. -/
theorem actualLabellingOfCocompactTree_prevLabel_eq_iff (hT : IsDirectedTree T R)
    [∀ u : T, Finite (Quiver.Star u)] (hcoc : IsCocompactRootedTree T hT)
    (q₁ q₂ : { v : T // v ≠ R }) :
    (actualLabellingOfCocompactTree hT hcoc).prevLabel q₁ =
        (actualLabellingOfCocompactTree hT hcoc).prevLabel q₂ ↔
      Nonempty (Quiver.RootedEquiv (TreeReroot T hT (hT.parent q₁))
        (treeRerootVertex hT (hT.parent q₁) (hT.parent q₁)) (TreeReroot T hT (hT.parent q₂))
        (treeRerootVertex hT (hT.parent q₂) (hT.parent q₂))) :=
  actualLabellingOfCocompactTree_label_eq_iff hT hcoc (hT.parent q₁) (hT.parent q₂)
/-- The *canonical graph* $CG(\mathcal{T}, R) = \mathcal{T} / {\sim}$ of a cocompact rooted tree. -/
@[expose] noncomputable def CanonicalGraph (hT : IsDirectedTree T R)
    [∀ u : T, Finite (Quiver.Star u)] (hcoc : IsCocompactRootedTree T hT) : Type u :=
  Quiver.NecQuotient (necRelOfActualLabelling (actualLabellingOfCocompactTree hT hcoc))
end CocompactTreeLabelling

namespace CanonicalGraph
variable {T : Type u} [Quiver.{v} T] {R : T} (hT : IsDirectedTree T R)
  [∀ u : T, Finite (Quiver.Star u)] (hcoc : IsCocompactRootedTree T hT)
/-- Quiver instance on `CanonicalGraph hT hcoc`. -/
noncomputable instance instQuiver : Quiver.{max u v} (CanonicalGraph hT hcoc) :=
  Quiver.NecQuotient.instQuiver _
/-- The distinguished root vertex `[R]` of `CanonicalGraph hT hcoc`. -/
@[expose] noncomputable def root : CanonicalGraph hT hcoc :=
  Quiver.NecQuotient.mk (necRelOfActualLabelling (actualLabellingOfCocompactTree hT hcoc)) R
/-- `CanonicalGraph hT hcoc` has finitely many vertices. -/
instance instFinite : Finite (CanonicalGraph hT hcoc) := instFiniteNecQuotientActualLabelling _
/-- Every vertex of `CanonicalGraph hT hcoc` has a finite outgoing star. -/
instance instFiniteStar (x : CanonicalGraph hT hcoc) : Finite (Quiver.Star x) :=
  Quiver.NecQuotient.instFiniteStar _ x
/-- Every hom-type of `CanonicalGraph hT hcoc` is finite. -/
instance instFiniteHom (x y : CanonicalGraph hT hcoc) : Finite (x ⟶ y) :=
  Quiver.NecQuotient.instFiniteHom _ x y
/-- `CanonicalGraph hT hcoc` is a rooted graph at `CanonicalGraph.root hT hcoc`. -/
theorem isRootedGraph : Quiver.IsRootedGraph (CanonicalGraph hT hcoc) (root hT hcoc) :=
  Quiver.NecQuotient.isRootedGraph _ hT.isRootedGraph
/-- Canonical actual labelling inherited by `CanonicalGraph hT hcoc`. -/
noncomputable def actualLabelling :
    ActualLabelling (CanonicalGraph hT hcoc) (root hT hcoc) (CocompactOrbitQuot hT hcoc) :=
  actualLabellingQuotient (actualLabellingOfCocompactTree hT hcoc)
/-- `CanonicalGraph hT hcoc` admits an actual labelling. -/
theorem hasActualLabelling : HasActualLabelling (CanonicalGraph hT hcoc) (root hT hcoc) :=
  hasActualLabelling_of_nonempty (actualLabelling hT hcoc)
/-- The unfolding tree of `(CanonicalGraph hT hcoc, root hT hcoc)` is isomorphic to `(T, R)`. -/
noncomputable def unfoldingEquiv : Quiver.RootedEquiv (Quiver.UnfoldingVertex (root hT hcoc))
    (Quiver.unfoldingRoot (root hT hcoc)) T R :=
  (hT.unfoldingEquiv.trans (Quiver.unfoldingEquivOfNecQuotient _ R)).symm
end CanonicalGraph

/-! ### 5. Re-Rooting Invariance on Directed Trees and Cocompactness -/

section TreeRerootActualLabelling
variable {T : Type u} [Quiver.{v} T] [∀ u : T, Finite (Quiver.Star u)] {R : T}
/-- Induced actual labelling on `TreeReroot T hT p` sharing `L.label` and `L.multiset`. -/
noncomputable def actualLabellingTreeReroot (hT : IsDirectedTree T R) {X : Type w} [Finite X]
    (L : ActualLabelling T R X) (p : T) :
    ActualLabelling (TreeReroot T hT p) (treeRerootVertex hT p p) X :=
  let hTp := isDirectedTree_treeReroot hT p
  have hundir (u : T) : (treeNeighborMultiset hT u).map L.label = L.multiset (L.label u) := by
    by_cases hu : u = R
    · subst hu; rw [treeNeighborMultiset_root hT]; exact L.root_multiset
    · change (treeNeighborMultiset hT (⟨u, hu⟩ : { v : T // v ≠ R }).1).map L.label = _
      rw [treeNeighborMultiset_ne_root hT ⟨u, hu⟩, Multiset.map_add, Multiset.map_singleton,
        L.incoming_eq ⟨u, hu⟩ (hT.parentHom ⟨u, hu⟩)]; exact L.out_add_prev ⟨u, hu⟩
  have hreroot (u : T) : (treeNeighborMultiset hTp (treeRerootVertex hT p u)).map
      (fun w : TreeReroot T hT p ↦ L.label w) = L.multiset (L.label u) := by
    have hc : treeNeighborMultiset hTp (treeRerootVertex hT p u) = treeNeighborMultiset hT u :=
      @undirectedNeighborMultiset_congr T _ _ (underlyingGraph_treeReroot T hT p) u
        (finite_neighborSet_of_isDirectedTree hTp _) (finite_neighborSet_of_isDirectedTree hT u)
    change (treeNeighborMultiset hTp (treeRerootVertex hT p u)).map L.label = _
    rw [hc]; exact hundir u
  { no_incoming_root := hTp.no_incoming_root, label := fun v ↦ L.label v,
    prevLabel := fun v ↦ L.label (hTp.parent v), multiset := L.multiset,
    out_add_prev := fun v ↦ by
      rw [← hreroot v.1, treeNeighborMultiset_ne_root hTp v, Multiset.map_add,
        Multiset.map_singleton],
    incoming_eq := fun v e ↦ congrArg L.label (hTp.parent_eq_of_hom v e),
    root_multiset := by rw [← hreroot p, treeNeighborMultiset_root hTp] }
@[simp] theorem actualLabellingTreeReroot_label (hT : IsDirectedTree T R) {X : Type w} [Finite X]
    (L : ActualLabelling T R X) (p : T) (v : TreeReroot T hT p) :
    (actualLabellingTreeReroot hT L p).label v = L.label v := by rfl
@[simp] theorem actualLabellingTreeReroot_multiset (hT : IsDirectedTree T R) {X : Type w}
    [Finite X] (L : ActualLabelling T R X) (p : T) :
    (actualLabellingTreeReroot hT L p).multiset = L.multiset := by rfl
end TreeRerootActualLabelling

section DisjointSumActualLabelling
private inductive SumQuiver (V₁ : Type u) (V₂ : Type u') : Type (max u u')
  | inl : V₁ → SumQuiver V₁ V₂ | inr : V₂ → SumQuiver V₁ V₂
variable {V₁ : Type u} {V₂ : Type u'} [Quiver.{v} V₁] [Quiver.{v'} V₂]
private instance instQuiverSumQuiver : Quiver.{max v v'} (SumQuiver V₁ V₂) where
  Hom | .inl a, .inl b => ULift.{max v v'} (a ⟶ b) | .inr a, .inr b => ULift.{max v v'} (a ⟶ b)
      | .inl _, .inr _ | .inr _, .inl _ => PEmpty.{max v v' + 1}
private def sumInlPrefunctor : V₁ ⥤q SumQuiver V₁ V₂ where obj := .inl; map := ULift.up
private def sumInrPrefunctor : V₂ ⥤q SumQuiver V₁ V₂ where obj := .inr; map := ULift.up
private lemma sumInl_star_bij (a : V₁) :
    Function.Bijective ((sumInlPrefunctor (V₂ := V₂)).star a) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases SumQuiver.inl.inj (congrArg Sigma.fst h); cases h; rfl,
    fun | ⟨.inl b, ⟨e⟩⟩ => ⟨⟨b, e⟩, rfl⟩ | ⟨.inr _, emp⟩ => PEmpty.elim emp⟩
private lemma sumInr_star_bij (a : V₂) :
    Function.Bijective ((sumInrPrefunctor (V₁ := V₁)).star a) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases SumQuiver.inr.inj (congrArg Sigma.fst h); cases h; rfl,
    fun | ⟨.inl _, emp⟩ => PEmpty.elim emp | ⟨.inr b, ⟨e⟩⟩ => ⟨⟨b, e⟩, rfl⟩⟩
private instance instFiniteStarSumQuiver [∀ a : V₁, Finite (Quiver.Star a)]
    [∀ b : V₂, Finite (Quiver.Star b)] : ∀ w : SumQuiver V₁ V₂, Finite (Quiver.Star w)
  | .inl a => Finite.of_equiv _ (Equiv.ofBijective _ (sumInl_star_bij a))
  | .inr b => Finite.of_equiv _ (Equiv.ofBijective _ (sumInr_star_bij b))
/-- Actual labellings sharing `multiset` and root label yield isomorphic unfolding trees. -/
noncomputable def unfoldingEquivOfActualLabelling
    [∀ a : V₁, Finite (Quiver.Star a)] [∀ b : V₂, Finite (Quiver.Star b)]
    {R₁ : V₁} {R₂ : V₂} {X : Type w} [Finite X]
    (L₁ : ActualLabelling V₁ R₁ X) (L₂ : ActualLabelling V₂ R₂ X)
    (hM : L₁.multiset = L₂.multiset) (hR : L₁.label R₁ = L₂.label R₂) :
    Quiver.RootedEquiv (Quiver.UnfoldingVertex R₁) (Quiver.unfoldingRoot R₁)
      (Quiver.UnfoldingVertex R₂) (Quiver.unfoldingRoot R₂) := by
  let fl : SumQuiver V₁ V₂ → Option X × X | .inl a => L₁.fullLabel a | .inr b => L₂.fullLabel b
  have hmatch (w : SumQuiver V₁ V₂) [DecidableEq X] :
      (outTargetMultiset w).map (fun z ↦ (fl z).2) =
        match fl w with | (none, x) => L₁.multiset x | (some p, x) => (L₁.multiset x).erase p := by
    rcases w with a | b
    · change (outTargetMultiset ((sumInlPrefunctor (V₂ := V₂)).obj a)).map (fun z ↦ (fl z).2) = _
      rw [outTargetMultiset_map_of_starEquiv (Equiv.ofBijective _ (sumInl_star_bij a))
        (fun z ↦ (fl z).2) L₁.label fun _ ↦ rfl]
      exact L₁.map_outTargetMultiset_eq_match_fullLabel a
    · change (outTargetMultiset ((sumInrPrefunctor (V₁ := V₁)).obj b)).map (fun z ↦ (fl z).2) = _
      rw [outTargetMultiset_map_of_starEquiv (Equiv.ofBijective _ (sumInr_star_bij b))
        (fun z ↦ (fl z).2) L₂.label fun _ ↦ rfl,
        L₂.map_outTargetMultiset_eq_match_fullLabel b, ← hM]
  have htarget {w z : SumQuiver V₁ V₂} (e : w ⟶ z) : fl z = (some (fl w).2, (fl z).2) := by
    rcases w with _ | _ <;> rcases z with _ | _
    exacts [L₁.fullLabel_target_of_hom e.down, PEmpty.elim e, PEmpty.elim e,
      L₂.fullLabel_target_of_hom e.down]
  let rel : Quiver.NonEdgeCollapsingRel (SumQuiver V₁ V₂) :=
    necRelOfCombinedLabel fl (fun w₁ w₂ h ↦ by classical rw [hmatch w₁, hmatch w₂, h])
      fun e₁ e₂ hw hz ↦ by rw [htarget e₁, htarget e₂]; exact Prod.ext (congrArg some hw) hz
  have hroot_eq : Quiver.NecQuotient.mk rel (.inl R₁) = Quiver.NecQuotient.mk rel (.inr R₂) := by
    rw [Quiver.NecQuotient.mk_eq_iff]; change L₁.fullLabel R₁ = L₂.fullLabel R₂
    rw [L₁.fullLabel_root, L₂.fullLabel_root, hR]
  exact (Quiver.unfoldingEquivOfStarBij sumInlPrefunctor sumInl_star_bij R₁).trans
    ((Quiver.unfoldingEquivOfNecQuotient rel (.inl R₁)).trans
      ((Quiver.unfoldingRootCast hroot_eq).trans
        ((Quiver.unfoldingEquivOfNecQuotient rel (.inr R₂)).symm.trans
          (Quiver.unfoldingEquivOfStarBij sumInrPrefunctor sumInr_star_bij R₂).symm)))
end DisjointSumActualLabelling

/-- Directed trees with actual labellings sharing `multiset` and root label are isomorphic. -/
noncomputable def directedTreeEquivOfActualLabelling
    {T₁ : Type u} {T₂ : Type u'} [Quiver.{v} T₁] [Quiver.{v'} T₂]
    [∀ a : T₁, Finite (Quiver.Star a)] [∀ b : T₂, Finite (Quiver.Star b)]
    {R₁ : T₁} {R₂ : T₂} (hT₁ : IsDirectedTree T₁ R₁) (hT₂ : IsDirectedTree T₂ R₂)
    {X : Type w} [Finite X] (L₁ : ActualLabelling T₁ R₁ X) (L₂ : ActualLabelling T₂ R₂ X)
    (hM : L₁.multiset = L₂.multiset) (hR : L₁.label R₁ = L₂.label R₂) :
    Quiver.RootedEquiv T₁ R₁ T₂ R₂ :=
  hT₁.unfoldingEquiv.trans
    ((unfoldingEquivOfActualLabelling L₁ L₂ hM hR).trans hT₂.unfoldingEquiv.symm)

section CocompactOfActualLabelling
variable {T : Type u} [Quiver.{v} T] [∀ u : T, Finite (Quiver.Star u)] {R : T}
/-- Isomorphism between `TreeReroot T hT p` and `TreeReroot T hT q` when `L.label p = L.label q`. -/
noncomputable def treeRerootEquivOfActualLabelling (hT : IsDirectedTree T R) {X : Type w}
    [Finite X] (L : ActualLabelling T R X) {p q : T} (hpq : L.label p = L.label q) :
    Quiver.RootedEquiv (TreeReroot T hT p) (treeRerootVertex hT p p)
      (TreeReroot T hT q) (treeRerootVertex hT q q) :=
  directedTreeEquivOfActualLabelling (isDirectedTree_treeReroot hT p)
    (isDirectedTree_treeReroot hT q) (actualLabellingTreeReroot hT L p)
    (actualLabellingTreeReroot hT L q) rfl hpq
/-- Equal labels in an actually labelled directed tree yield isomorphic re-rooted trees. -/
theorem treeReroot_equiv_of_actualLabelling (hT : IsDirectedTree T R) {X : Type w} [Finite X]
    (L : ActualLabelling T R X) {p q : T} (hpq : L.label p = L.label q) :
    Nonempty (Quiver.RootedEquiv (TreeReroot T hT p) (treeRerootVertex hT p p)
      (TreeReroot T hT q) (treeRerootVertex hT q q)) := ⟨treeRerootEquivOfActualLabelling hT L hpq⟩
/-- Every directed tree with finite outgoing stars admitting an actual labelling is cocompact. -/
theorem isCocompactRootedTree_of_hasActualLabelling (hT : IsDirectedTree T R)
    (hL : HasActualLabelling T R) : IsCocompactRootedTree T hT := by
  obtain ⟨X, hFin, ⟨L⟩⟩ := hL
  exact ⟨X, hFin, L.label, fun _ _ hpq ↦ treeReroot_equiv_of_actualLabelling hT L hpq⟩
/-- A directed tree with finite outgoing stars is cocompact iff it admits an actual labelling. -/
theorem isCocompactRootedTree_iff_hasActualLabelling (hT : IsDirectedTree T R) :
    IsCocompactRootedTree T hT ↔ HasActualLabelling T R :=
  ⟨fun hcoc ↦ hasActualLabelling_of_nonempty (actualLabellingOfCocompactTree hT hcoc),
    isCocompactRootedTree_of_hasActualLabelling hT⟩
end CocompactOfActualLabelling

/-! ### 6. Quotient Pullback, Unfolding Pullback, and Main-Theorem Sufficiency -/

section Pullbacks
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] {R : V}
private lemma mk_ne_root_of_isRootedGraph (hRoot : Quiver.IsRootedGraph V R)
    (rel : Quiver.NonEdgeCollapsingRel V) {X : Type w} [Finite X]
    (L : ActualLabelling (Quiver.NecQuotient rel) (Quiver.NecQuotient.mk rel R) X)
    {v : V} (hv : v ≠ R) :
    Quiver.NecQuotient.mk rel v ≠ Quiver.NecQuotient.mk rel R := fun hmk ↦ by
  obtain ⟨_ | @⟨u, _, _, e⟩⟩ := hRoot v
  · exact hv rfl
  · exact (L.no_incoming_root (Quiver.NecQuotient.mk rel u)).false
      (Quiver.homOfEq ((Quiver.NecQuotient.proj rel).map e) rfl hmk)
/-- Pullback of an actual labelling along a non-edge-collapsing quotient of a rooted graph. -/
noncomputable def actualLabellingOfNecQuotient (hRoot : Quiver.IsRootedGraph V R)
    (rel : Quiver.NonEdgeCollapsingRel V) {X : Type w} [Finite X]
    (L : ActualLabelling (Quiver.NecQuotient rel) (Quiver.NecQuotient.mk rel R) X) :
    ActualLabelling V R X :=
  have hmap (u : V) :
      (outTargetMultiset u).map (fun w ↦ L.label (Quiver.NecQuotient.mk rel w)) =
        (outTargetMultiset (Quiver.NecQuotient.mk rel u)).map L.label :=
    (outTargetMultiset_map_of_starEquiv (Quiver.NecQuotient.starEquiv rel u)
      L.label (fun w ↦ L.label (Quiver.NecQuotient.mk rel w)) fun _ ↦ rfl).symm
  { no_incoming_root := fun u ↦ ⟨fun e ↦
      (L.no_incoming_root (Quiver.NecQuotient.mk rel u)).false
        ((Quiver.NecQuotient.proj rel).map e)⟩,
    label := fun v ↦ L.label (Quiver.NecQuotient.mk rel v), multiset := L.multiset,
    prevLabel := fun v ↦ L.prevLabel ⟨Quiver.NecQuotient.mk rel v.1,
      mk_ne_root_of_isRootedGraph hRoot rel L v.2⟩,
    out_add_prev := fun v ↦ by
      rw [hmap v.1]
      exact L.out_add_prev ⟨Quiver.NecQuotient.mk rel v.1,
        mk_ne_root_of_isRootedGraph hRoot rel L v.2⟩,
    incoming_eq := fun {_} v e ↦ L.incoming_eq
      ⟨Quiver.NecQuotient.mk rel v.1, mk_ne_root_of_isRootedGraph hRoot rel L v.2⟩
      ((Quiver.NecQuotient.proj rel).map e),
    root_multiset := (hmap R).trans L.root_multiset }
/-- Any rooted graph `(V, R)` with an actually labelled n.e.c. quotient has an actual labelling. -/
theorem hasActualLabelling_of_necQuotient (hRoot : Quiver.IsRootedGraph V R)
    (rel : Quiver.NonEdgeCollapsingRel V)
    (hL : HasActualLabelling (Quiver.NecQuotient rel) (Quiver.NecQuotient.mk rel R)) :
    HasActualLabelling V R := by
  obtain ⟨_, _, ⟨L⟩⟩ := hL
  exact hasActualLabelling_of_nonempty (actualLabellingOfNecQuotient hRoot rel L)
private lemma target_ne_root_of_ne_unfoldingRoot {X : Type w} [Finite X]
    (L : ActualLabelling V R X) {p : Quiver.UnfoldingVertex R}
    (hp : p ≠ Quiver.unfoldingRoot R) : p.target ≠ R := by
  rcases p with ⟨v, _ | @⟨b, _, _, e⟩⟩
  · exact (hp rfl).elim
  · exact fun hR ↦ (L.no_incoming_root b).false (hR ▸ e)
/-- Pullback of `L : ActualLabelling V R X` along `p ↦ p.target` onto `Quiver.UnfoldingVertex R`. -/
noncomputable def actualLabellingUnfolding {X : Type w} [Finite X] (L : ActualLabelling V R X) :
    ActualLabelling (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R) X :=
  have hmap (p : Quiver.UnfoldingVertex R) :
      (outTargetMultiset p).map (fun q : Quiver.UnfoldingVertex R ↦ L.label q.target) =
        (outTargetMultiset p.target).map L.label :=
    outTargetMultiset_map_of_starEquiv (unfoldingStarEquiv p).symm
      (fun q : Quiver.UnfoldingVertex R ↦ L.label q.target) L.label fun _ ↦ rfl
  { no_incoming_root := (isDirectedTree_unfoldingVertex R).no_incoming_root,
    label := fun p ↦ L.label p.target, multiset := L.multiset,
    prevLabel := fun p ↦ L.prevLabel ⟨p.1.target, target_ne_root_of_ne_unfoldingRoot L p.2⟩,
    out_add_prev := fun p ↦ by
      rw [hmap p.1]
      exact L.out_add_prev ⟨p.1.target, target_ne_root_of_ne_unfoldingRoot L p.2⟩,
    incoming_eq := fun {_} p e ↦
      L.incoming_eq ⟨p.1.target, target_ne_root_of_ne_unfoldingRoot L p.2⟩ e.down.arrow,
    root_multiset := (hmap (Quiver.unfoldingRoot R)).trans L.root_multiset }
/-- Any quiver `(V, R)` admitting an actual labelling has an actually labelled unfolding tree. -/
theorem hasActualLabelling_unfolding_of_hasActualLabelling (hL : HasActualLabelling V R) :
    HasActualLabelling (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R) := by
  obtain ⟨_, _, ⟨L⟩⟩ := hL; exact hasActualLabelling_of_nonempty (actualLabellingUnfolding L)
/-- Sufficiency direction of the main theorem: if `(V, R)` admits an actual labelling, then its
unfolding tree is cocompact. -/
theorem isCocompactRootedTree_unfolding_of_hasActualLabelling (hL : HasActualLabelling V R) :
    IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) :=
  isCocompactRootedTree_of_hasActualLabelling (isDirectedTree_unfoldingVertex R)
    (hasActualLabelling_unfolding_of_hasActualLabelling hL)
end Pullbacks

/-! ### 7. Concrete Intended-Domain Witness (3-Regular Infinite Leafless Unfolding Tree) -/

private inductive ThreeRegBase : Type | root | loop deriving DecidableEq
private instance instFintypeThreeRegBase : Fintype ThreeRegBase :=
  ⟨{.root, .loop}, fun x ↦ by cases x <;> simp⟩
private instance instQuiverThreeRegBase : Quiver.{0} ThreeRegBase where
  Hom | .root, .loop => Fin 3 | .loop, .loop => Fin 2 | _, .root => Empty
private instance instFintypeThreeRegHom (a b : ThreeRegBase) :
    Fintype (@Quiver.Hom ThreeRegBase instQuiverThreeRegBase a b) :=
  match a, b with
  | .root, .loop => (inferInstance : Fintype (Fin 3))
  | .loop, .loop => (inferInstance : Fintype (Fin 2))
  | .root, .root | .loop, .root => (inferInstance : Fintype Empty)

/-- Non-vacuity witness: a finite sink-free rooted quiver whose root emits `3` arrows to a
2-loop vertex carries an actual labelling, and its unfolding tree is an infinite leafless
cocompact directed tree. -/
theorem exists_finite_sinkFree_actualLabelling_with_leafless_cocompact_unfolding :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ a b : V, Fintype (a ⟶ b)) (R : V),
      Quiver.IsRootedGraph V R ∧ Quiver.HasNoSinks V ∧ HasActualLabelling V R ∧
      IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) ∧
      (Quiver.unfoldingUnderlyingGraph R).IsLeafless := by
  have hroot : Quiver.IsRootedGraph ThreeRegBase .root :=
    fun | .root => ⟨.nil⟩ | .loop => ⟨Quiver.Path.nil.cons (0 : Fin 3)⟩
  have hns : Quiver.HasNoSinks ThreeRegBase := (Quiver.hasNoSinks_iff_nonempty_star _).mpr
    fun | .root => ⟨⟨.loop, (0 : Fin 3)⟩⟩ | .loop => ⟨⟨.loop, (0 : Fin 2)⟩⟩
  have hcr : Nat.card (Quiver.Star ThreeRegBase.root) = 3 := Nat.card_eq_fintype_card.trans
    (Fintype.card_congr (⟨fun | ⟨.root, e⟩ => Empty.elim e | ⟨.loop, i⟩ => i, fun i ↦ ⟨.loop, i⟩,
      fun | ⟨.root, e⟩ => Empty.elim e | ⟨.loop, _⟩ => rfl, fun _ ↦ rfl⟩ : _ ≃ Fin 3))
  have hcl : Nat.card (Quiver.Star ThreeRegBase.loop) = 2 := Nat.card_eq_fintype_card.trans
    (Fintype.card_congr (⟨fun | ⟨.root, e⟩ => Empty.elim e | ⟨.loop, i⟩ => i, fun i ↦ ⟨.loop, i⟩,
      fun | ⟨.root, e⟩ => Empty.elim e | ⟨.loop, _⟩ => rfl, fun _ ↦ rfl⟩ : _ ≃ Fin 2))
  have hunit (s t : Multiset Unit) (h : s.card = t.card) : s = t := by
    ext ⟨⟩; rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]; simpa using h
  let L : ActualLabelling ThreeRegBase .root Unit :=
    { no_incoming_root := fun | .root => ⟨Empty.elim⟩ | .loop => ⟨Empty.elim⟩,
      label := fun _ ↦ (), prevLabel := fun _ ↦ (), multiset := fun _ ↦ {(), (), ()},
      out_add_prev := fun | ⟨.root, hv⟩ => (hv rfl).elim | ⟨.loop, _⟩ => hunit _ _ (by
        rw [Multiset.card_add, Multiset.card_map, card_outTargetMultiset, hcl]; rfl),
      incoming_eq := fun _ _ ↦ rfl,
      root_multiset := hunit _ _ (by
        rw [Multiset.card_map, card_outTargetMultiset, hcr]; rfl) }
  have hL := hasActualLabelling_of_nonempty L
  have hcoc := isCocompactRootedTree_unfolding_of_hasActualLabelling hL
  exact ⟨ThreeRegBase, instQuiverThreeRegBase, instFintypeThreeRegBase, instFintypeThreeRegHom,
    .root, hroot, hns, hL, hcoc, isLeafless_unfoldingUnderlyingGraph hns hcoc⟩

end Papers.arxiv_2507_07503
