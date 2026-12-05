module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# First-Order Terms, Finite-Support Substitutions, and Term Contexts

This module defines ground and non-ground terms over a `FirstOrder.Language`, finite-support
substitutions (`Subst`), variable standardization apart (`exists_disjoint_perm`), one-hole term
contexts (`TermContext`), subterm relations, and the ground-context lifting lemma used in Section 2
and Section 4 of *Partial Redundancy in Saturation* (`arXiv:2505.22213`).

## Main definitions

- `GroundTerm`: ground terms `L.Term Empty` over signature `L`.
- `Subst`: finite-support substitutions `V → L.Term V` with composition and single-variable maps.
- `TermContext`: one-hole term contexts for subterm occurrences `s[l']` and replacement `s[r]`.
- `IsSubterm`, `IsStrictSubterm`: subterm (`⊴`) and strict subterm (`◁`) relations.

## Main results

- `exists_disjoint_perm`: variable standardization apart in an infinite variable universe.
- `TermContext.groundContext_lift`: lifting a ground subterm occurrence in `s.subst θ` to either
  a variable subterm or a non-variable subterm of `s`.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Ground terms and term utilities -/

/-- Ground terms over a first-order language `L`. -/
abbrev GroundTerm (L : Language.{u, v}) : Type u :=
  L.Term Empty

/-- Embed a ground term into `L.Term α`. -/
@[expose] def ofGroundTerm {L : Language.{u, v}} {α : Type w} (g : GroundTerm L) : L.Term α :=
  g.relabel Empty.elim

/-- A term is ground if it lies in the image of `ofGroundTerm`. -/
@[expose] def IsGroundTerm {L : Language.{u, v}} {α : Type w} (t : L.Term α) : Prop :=
  ∃ g : GroundTerm L, ofGroundTerm g = t

theorem term_func_inj {L : Language.{u, v}} {α : Type w} {n₁ n₂ : ℕ}
    {f₁ : L.Functions n₁} {f₂ : L.Functions n₂}
    {ts₁ : Fin n₁ → L.Term α} {ts₂ : Fin n₂ → L.Term α}
    (h : Term.func f₁ ts₁ = Term.func f₂ ts₂) :
    ∃ hn : n₁ = n₂, hn ▸ f₁ = f₂ ∧ hn ▸ ts₁ = ts₂ := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem ofGroundTerm_func {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → GroundTerm L) :
    ofGroundTerm (α := α) (Term.func f ts) = Term.func f (fun i ↦ ofGroundTerm (ts i)) :=
  rfl

theorem ofGroundTerm_injective {L : Language.{u, v}} {α : Type w} :
    Function.Injective (ofGroundTerm (L := L) (α := α)) := by
  intro g₁ g₂ h
  induction g₁ generalizing g₂ with
  | var e => exact Empty.elim e
  | func f₁ ts₁ ih =>
    cases g₂ with
    | var e => exact Empty.elim e
    | func f₂ ts₂ =>
      obtain ⟨hn, hf, hts⟩ := term_func_inj h
      subst hn
      subst hf
      congr 1
      funext i
      exact ih i (congrFun hts i)

theorem ofGroundTerm_relabel {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (g : GroundTerm L) (f : α → β) :
    (ofGroundTerm g).relabel f = ofGroundTerm g := by
  rw [ofGroundTerm, Term.relabel_relabel]
  congr 1
  funext e
  exact Empty.elim e

theorem ofGroundTerm_subst {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (g : GroundTerm L) (σ : α → L.Term β) :
    (ofGroundTerm g).subst σ = ofGroundTerm g := by
  rw [ofGroundTerm, Term.subst_relabel]
  have h : σ ∘ Empty.elim = Term.var ∘ (Empty.elim : Empty → β) := by
    funext e; exact Empty.elim e
  rw [h, ← Term.relabel_eq_subst]
  rfl

theorem ofGroundTerm_subst_ground {L : Language.{u, v}} {α : Type w}
    (g : GroundTerm L) (ρ : α → GroundTerm L) :
    (ofGroundTerm g).subst ρ = g := by
  rw [ofGroundTerm, Term.subst_relabel]
  have h : ρ ∘ Empty.elim = Term.var := by funext e; exact Empty.elim e
  rw [h, Term.subst_var]

theorem varFinset_ofGroundTerm {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (g : GroundTerm L) : (ofGroundTerm (α := α) g).varFinset = ∅ := by
  induction g with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rw [ofGroundTerm_func, Term.varFinset, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [ih i] at hi
    exact Finset.notMem_empty x hi

theorem term_subst_eq_of_eq_on_varFinset {L : Language.{u, v}} {α : Type w} {β : Type w'}
    [DecidableEq α] {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ t.varFinset, σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    apply ih i
    intro x hx
    exact h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

theorem term_realize_eq_of_eq_on_varFinset {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    {M : Type*} [L.Structure M] {t : L.Term α} {v₁ v₂ : α → M}
    (h : ∀ x ∈ t.varFinset, v₁ x = v₂ x) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.realize]
    congr 1
    funext i
    apply ih i
    intro x hx
    exact h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

theorem isGroundTerm_ofGroundTerm {L : Language.{u, v}} {α : Type w} (g : GroundTerm L) :
    IsGroundTerm (ofGroundTerm (α := α) g) :=
  ⟨g, rfl⟩

theorem isGroundTerm_iff_varFinset_empty {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (t : L.Term α) : IsGroundTerm t ↔ t.varFinset = ∅ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact varFinset_ofGroundTerm g
  · intro ht
    induction t with
    | var x => simp [Term.varFinset] at ht
    | func f ts ih =>
      have hts : ∀ i, ∃ g : GroundTerm L, ofGroundTerm g = ts i := by
        intro i
        apply ih i
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hmem : x ∈ (Term.func f ts).varFinset :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
        rw [ht] at hmem
        exact Finset.notMem_empty x hmem
      choose gs hgs using hts
      exact ⟨Term.func f gs, by simp [ofGroundTerm_func, hgs]⟩

/-- Extract the underlying `GroundTerm` from a ground term. -/
noncomputable def toGroundTerm {L : Language.{u, v}} {α : Type w} (t : L.Term α)
    (ht : IsGroundTerm t) : GroundTerm L :=
  Classical.choose ht

theorem ofGroundTerm_toGroundTerm {L : Language.{u, v}} {α : Type w}
    (t : L.Term α) (ht : IsGroundTerm t) :
    ofGroundTerm (toGroundTerm t ht) = t :=
  Classical.choose_spec ht

theorem toGroundTerm_ofGroundTerm {L : Language.{u, v}} {α : Type w} (g : GroundTerm L) :
    toGroundTerm (ofGroundTerm (α := α) g) (isGroundTerm_ofGroundTerm g) = g :=
  ofGroundTerm_injective (ofGroundTerm_toGroundTerm _ _)

theorem isGroundTerm_of_subst_ground {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (t : L.Term α) (θ : α → GroundTerm L) :
    IsGroundTerm (t.subst (fun x ↦ ofGroundTerm (α := β) (θ x))) := by
  refine ⟨t.subst θ, ?_⟩
  rw [ofGroundTerm, Term.relabel_subst]
  rfl

theorem toGroundTerm_subst {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (t : L.Term α) (θ : α → GroundTerm L) :
    ofGroundTerm (α := β) (t.subst θ) = t.subst (fun x ↦ ofGroundTerm (θ x)) := by
  rw [ofGroundTerm, Term.relabel_subst]
  rfl

theorem term_varFinset_relabel {L : Language.{u, v}} {α : Type w} {β : Type w'}
    [DecidableEq α] [DecidableEq β] (f : α → β) (t : L.Term α) :
    (t.relabel f).varFinset = t.varFinset.image f := by
  induction t with
  | var x => simp [Term.relabel, Term.varFinset]
  | func g ts ih =>
    ext y
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    constructor
    · rintro ⟨i, a, ha, rfl⟩; exact ⟨a, ⟨i, ha⟩, rfl⟩
    · rintro ⟨a, ⟨i, ha⟩, rfl⟩; exact ⟨i, a, ha, rfl⟩

theorem term_varFinset_subst {L : Language.{u, v}} {α : Type w} {β : Type w'}
    [DecidableEq α] [DecidableEq β] (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).varFinset = t.varFinset.biUnion (fun x ↦ (σ x).varFinset) := by
  induction t with
  | var x => simp [Term.subst, Term.varFinset]
  | func g ts ih =>
    simp only [Term.subst, Term.varFinset, Finset.biUnion_biUnion]
    congr 1
    funext i
    exact ih i

/-- Term size (number of nodes in the syntax tree). -/
def termSize {L : Language.{u, v}} {α : Type w} : L.Term α → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)

@[simp] theorem termSize_var {L : Language.{u, v}} {α : Type w} (x : α) :
    termSize (L := L) (Term.var x) = 1 := by rfl

@[simp] theorem termSize_func {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    termSize (Term.func f ts) = 1 + ∑ i, termSize (ts i) := by rfl

theorem termSize_pos {L : Language.{u, v}} {α : Type w} (t : L.Term α) : 0 < termSize t := by
  cases t with
  | var _ => simp
  | func f ts => simp only [termSize_func]; omega

theorem termSize_le_subst {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (t : L.Term α) (σ : α → L.Term β) : termSize t ≤ termSize (t.subst σ) := by
  induction t with
  | var x =>
    simp only [Term.subst, termSize_var]
    exact Nat.succ_le_of_lt (termSize_pos (σ x))
  | func f ts ih =>
    simp only [Term.subst, termSize_func, Nat.add_le_add_iff_left]
    exact Finset.sum_le_sum fun i _ ↦ ih i

theorem termSize_lt_subst_of_mem_ne_var {L : Language.{u, v}} {α : Type w} {β : Type w'}
    [DecidableEq α] {t : L.Term α} {x : α} (hx : x ∈ t.varFinset) (hne : t ≠ Term.var x)
    (σ : α → L.Term β) : termSize (σ x) < termSize (t.subst σ) := by
  induction t with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton] at hx
    exact absurd (hx ▸ rfl) hne
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    have hle : termSize (σ x) ≤ termSize ((ts i).subst σ) := by
      by_cases hts : ts i = Term.var x
      · simp [hts]
      · exact Nat.le_of_lt (ih i hi hts)
    have hsum : termSize ((ts i).subst σ) ≤ ∑ j, termSize ((ts j).subst σ) :=
      Finset.single_le_sum (f := fun j ↦ termSize ((ts j).subst σ))
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [Term.subst, termSize_func]
    omega

/-! ### Finite-support substitutions -/

/-- A finite-support substitution `V → L.Term V` (Section 2 of `arXiv:2505.22213`). -/
structure Subst (L : Language.{u, v}) (V : Type w) where
  /-- The underlying mapping from variables to terms. -/
  toFun : V → L.Term V
  /-- Only finitely many variables are moved. -/
  finite_support : {x : V | toFun x ≠ Term.var x}.Finite

namespace Subst

variable {L : Language.{u, v}} {V : Type w}

instance : FunLike (Subst L V) V (L.Term V) where
  coe := Subst.toFun
  coe_injective σ τ h := by cases σ; cases τ; congr

@[ext] theorem ext {σ τ : Subst L V} (h : ∀ x, σ x = τ x) : σ = τ :=
  DFunLike.ext σ τ h

@[simp] theorem coe_mk (f : V → L.Term V) (hf : {x : V | f x ≠ Term.var x}.Finite) :
    ⇑(Subst.mk f hf) = f := by rfl

/-- The identity substitution. -/
def id : Subst L V where
  toFun := Term.var
  finite_support := by simp

@[simp] theorem id_apply (x : V) : (Subst.id (L := L) (V := V)) x = Term.var x := by rfl

/-- Composition of substitutions `(σ.comp τ) x = (σ x).subst τ`, matching `E(στ) = (Eσ)τ`. -/
def comp (σ τ : Subst L V) : Subst L V where
  toFun x := (σ x).subst τ
  finite_support := by
    apply (σ.finite_support.union τ.finite_support).subset
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_cases hσ : σ.toFun x = Term.var x
    · right
      change τ.toFun x ≠ Term.var x
      simpa [DFunLike.coe, hσ] using hx
    · left
      exact hσ

@[simp] theorem comp_apply (σ τ : Subst L V) (x : V) : (σ.comp τ) x = (σ x).subst τ := by rfl

theorem comp_assoc (σ τ μ : Subst L V) : (σ.comp τ).comp μ = σ.comp (τ.comp μ) := by
  ext x
  rw [comp_apply, comp_apply, Term.subst_subst]
  rfl

@[simp] theorem id_comp (σ : Subst L V) : Subst.id.comp σ = σ := by
  ext x
  simp [comp_apply, id_apply]

@[simp] theorem comp_id (σ : Subst L V) : σ.comp Subst.id = σ := by
  ext x
  rw [comp_apply]
  exact Term.subst_var (σ x)

theorem term_subst_comp (t : L.Term V) (σ τ : Subst L V) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  Term.subst_subst t σ τ

/-- Single-variable substitution `{x ↦ t}`. -/
def single [DecidableEq V] (x : V) (t : L.Term V) : Subst L V where
  toFun y := if y = x then t else Term.var y
  finite_support := by
    apply (Set.finite_singleton x).subset
    intro y hy
    simp only [Set.mem_ofPred_eq, ne_eq] at hy
    by_contra hyx
    have hne : y ≠ x := hyx
    simp [hne] at hy

@[simp] theorem single_self [DecidableEq V] (x : V) (t : L.Term V) :
    Subst.single x t x = t := by simp [single, DFunLike.coe]

@[simp] theorem single_of_ne [DecidableEq V] {x y : V} (h : y ≠ x) (t : L.Term V) :
    Subst.single x t y = Term.var y := by simp [single, DFunLike.coe, h]

/-- Build a finite-support substitution that maps variables in `s` via `f` and fixes others. -/
def ofFinsetFun [DecidableEq V] (s : Finset V) (f : V → L.Term V) : Subst L V where
  toFun x := if x ∈ s then f x else Term.var x
  finite_support := by
    apply s.finite_toSet.subset
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_contra hxs
    have hxs' : x ∉ s := hxs
    simp [hxs'] at hx

@[simp] theorem ofFinsetFun_of_mem [DecidableEq V] {s : Finset V} {f : V → L.Term V} {x : V}
    (hx : x ∈ s) : Subst.ofFinsetFun s f x = f x := by simp [ofFinsetFun, DFunLike.coe, hx]

@[simp] theorem ofFinsetFun_of_notMem [DecidableEq V] {s : Finset V} {f : V → L.Term V} {x : V}
    (hx : x ∉ s) : Subst.ofFinsetFun s f x = Term.var x := by simp [ofFinsetFun, DFunLike.coe, hx]

/-- Build a finite-support substitution from a ground assignment on a finite set of variables. -/
def ofGroundOn [DecidableEq V] (s : Finset V) (ρ : V → GroundTerm L) : Subst L V :=
  ofFinsetFun s (fun x ↦ ofGroundTerm (ρ x))

theorem ofGroundOn_apply_mem [DecidableEq V] {s : Finset V} {ρ : V → GroundTerm L} {x : V}
    (hx : x ∈ s) : Subst.ofGroundOn s ρ x = ofGroundTerm (ρ x) :=
  ofFinsetFun_of_mem hx

/-- Extend a substitution `σ` to a total ground assignment using a fallback constant. -/
noncomputable def toGroundAssign [Nonempty L.Constants] (σ : Subst L V) : V → GroundTerm L :=
  fun x ↦
    @dite _ (IsGroundTerm (σ x)) (Classical.propDecidable _)
      (fun h ↦ toGroundTerm (σ x) h)
      (fun _ ↦ (Classical.arbitrary L.Constants).term)

theorem ofGroundTerm_toGroundAssign_of_isGround [Nonempty L.Constants] (σ : Subst L V) {x : V}
    (h : IsGroundTerm (σ x)) :
    ofGroundTerm (σ.toGroundAssign x) = σ x := by
  classical
  change ofGroundTerm (@dite _ (IsGroundTerm (σ x)) (Classical.propDecidable _)
    (fun h' ↦ toGroundTerm (σ x) h')
    (fun _ ↦ (Classical.arbitrary L.Constants).term)) = σ x
  split_ifs
  exact ofGroundTerm_toGroundTerm (σ x) h

end Subst

/-! ### Variable standardization apart -/

/-- Given finite sets `s, t` in an infinite type `V`, there is a permutation of `V` moving `t`
disjointly away from `s`. -/
theorem exists_disjoint_perm {V : Type w} [Infinite V] [DecidableEq V] (s t : Finset V) :
    ∃ π : Equiv.Perm V, Disjoint s (t.image π) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨Equiv.refl V, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨π, hdisj⟩ := ih
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (s ∪ t.image π ∪ {a, π a})
    have hbs : b ∉ s := fun h ↦ hb (by simp [h])
    have hbt : b ∉ t.image π := fun h ↦ hb (by simp [h])
    refine ⟨π.trans (Equiv.swap (π a) b), ?_⟩
    rw [Finset.disjoint_left]
    intro x hxs hximg
    rw [Finset.mem_image] at hximg
    obtain ⟨y, hy, rfl⟩ := hximg
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyt
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left] at hxs
      exact hbs hxs
    · have hpy : π y ≠ π a := fun h ↦ ha (π.injective h ▸ hyt)
      have hpb : π y ≠ b := fun h ↦ hbt (h ▸ Finset.mem_image_of_mem π hyt)
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hpy hpb] at hxs
      exact Finset.disjoint_left.mp hdisj hxs (Finset.mem_image_of_mem π hyt)

/-! ### One-hole term contexts and subterm lifting -/

/-- A one-hole term context over language `L` and variables `α`. -/
inductive TermContext (L : Language.{u, v}) (α : Type w) : Type max u w
  | hole : TermContext L α
  | func {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term α)
      (ctx : TermContext L α) : TermContext L α

namespace TermContext

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Fill the hole of a context with a term `t`. -/
@[expose] def fill : TermContext L α → L.Term α → L.Term α
  | .hole, t => t
  | .func f i args ctx, t =>
      Term.func f (fun j ↦ if j = i then ctx.fill t else args j)

@[simp] theorem fill_hole (t : L.Term α) : (TermContext.hole : TermContext L α).fill t = t :=
  rfl

@[simp] theorem fill_func {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term α)
    (ctx : TermContext L α) (t : L.Term α) :
    (TermContext.func f i args ctx).fill t =
      Term.func f (fun j ↦ if j = i then ctx.fill t else args j) :=
  rfl

/-- Relabel all free variables in a context. -/
@[expose] def relabel (g : α → β) : TermContext L α → TermContext L β
  | .hole => .hole
  | .func f i args ctx => .func f i (fun j ↦ (args j).relabel g) (ctx.relabel g)

@[simp] theorem relabel_hole (g : α → β) :
    (TermContext.hole : TermContext L α).relabel g = .hole :=
  rfl

@[simp] theorem relabel_func (g : α → β) {n : ℕ} (f : L.Functions n) (i : Fin n)
    (args : Fin n → L.Term α) (ctx : TermContext L α) :
    (TermContext.func f i args ctx).relabel g =
      .func f i (fun j ↦ (args j).relabel g) (ctx.relabel g) :=
  rfl

/-- Apply a substitution to all sibling arguments in a context. -/
@[expose] def subst (σ : α → L.Term β) : TermContext L α → TermContext L β
  | .hole => .hole
  | .func f i args ctx => .func f i (fun j ↦ (args j).subst σ) (ctx.subst σ)

@[simp] theorem subst_hole (σ : α → L.Term β) :
    (TermContext.hole : TermContext L α).subst σ = .hole :=
  rfl

@[simp] theorem subst_func (σ : α → L.Term β) {n : ℕ} (f : L.Functions n) (i : Fin n)
    (args : Fin n → L.Term α) (ctx : TermContext L α) :
    (TermContext.func f i args ctx).subst σ =
      .func f i (fun j ↦ (args j).subst σ) (ctx.subst σ) :=
  rfl

/-- Embed a ground context into `TermContext L α`. -/
@[expose] def ofGround (ctx : TermContext L Empty) : TermContext L α :=
  ctx.relabel Empty.elim

theorem fill_relabel (ctx : TermContext L α) (g : α → β) (t : L.Term α) :
    (ctx.fill t).relabel g = (ctx.relabel g).fill (t.relabel g) := by
  induction ctx with
  | hole => rfl
  | func f i args ctx ih =>
    simp only [fill, relabel, Term.relabel]
    congr 1
    funext j
    split_ifs <;> simp [ih]

theorem fill_subst (ctx : TermContext L α) (σ : α → L.Term β) (t : L.Term α) :
    (ctx.fill t).subst σ = (ctx.subst σ).fill (t.subst σ) := by
  induction ctx with
  | hole => rfl
  | func f i args ctx ih =>
    simp only [fill, subst, Term.subst]
    congr 1
    funext j
    split_ifs <;> simp [ih]

theorem subst_relabel {γ : Type*} (ctx : TermContext L α) (g : α → β) (σ : β → L.Term γ) :
    (ctx.relabel g).subst σ = ctx.subst (σ ∘ g) := by
  induction ctx with
  | hole => rfl
  | func f i args ctx ih =>
    simp only [relabel, subst, Term.subst_relabel, ih]

theorem subst_subst {γ : Type*} (ctx : TermContext L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (ctx.subst σ).subst τ = ctx.subst (fun x ↦ (σ x).subst τ) := by
  induction ctx with
  | hole => rfl
  | func f i args ctx ih =>
    simp only [subst, Term.subst_subst, ih]

/-- Composition of two contexts: `(c₁.comp c₂).fill t = c₁.fill (c₂.fill t)`. -/
def comp : TermContext L α → TermContext L α → TermContext L α
  | .hole, c₂ => c₂
  | .func f i args c₁, c₂ => .func f i args (c₁.comp c₂)

theorem fill_comp (c₁ c₂ : TermContext L α) (t : L.Term α) :
    (c₁.comp c₂).fill t = c₁.fill (c₂.fill t) := by
  induction c₁ with
  | hole => rfl
  | func f i args c₁ ih =>
    simp only [comp, fill]
    congr 1
    funext j
    split_ifs <;> simp [ih]

theorem comp_ne_hole_of_left {c₁ c₂ : TermContext L α} (h : c₁ ≠ .hole) :
    c₁.comp c₂ ≠ .hole := by
  cases c₁ with
  | hole => exact absurd rfl h
  | func _ _ _ _ => simp [comp]

theorem comp_ne_hole_of_right {c₁ c₂ : TermContext L α} (h : c₂ ≠ .hole) :
    c₁.comp c₂ ≠ .hole := by
  cases c₁ with
  | hole => exact h
  | func _ _ _ _ => simp [comp]

theorem varFinset_sub_fill [DecidableEq α] (ctx : TermContext L α) (t : L.Term α) :
    t.varFinset ⊆ (ctx.fill t).varFinset := by
  induction ctx with
  | hole => exact Finset.Subset.rfl
  | func f i args ctx ih =>
    intro x hx
    simp only [fill, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, by simpa using ih hx⟩

theorem realize_fill_congr {M : Type*} [L.Structure M] (ctx : TermContext L α)
    {s t : L.Term α} {v : α → M} (h : s.realize v = t.realize v) :
    (ctx.fill s).realize v = (ctx.fill t).realize v := by
  induction ctx with
  | hole => exact h
  | func f i args ctx ih =>
    simp only [fill, Term.realize]
    congr 1
    funext j
    split_ifs
    · exact ih
    · rfl

theorem subst_eq_of_eq_on_fill_varFinset [DecidableEq α] (ctx : TermContext L α)
    {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ (ctx.fill t).varFinset, σ x = τ x) (u : L.Term β) :
    (ctx.subst σ).fill u = (ctx.subst τ).fill u := by
  induction ctx with
  | hole => rfl
  | func f i args ctx ih =>
    simp only [subst, fill]
    congr 1
    funext j
    split_ifs with hji
    · apply ih
      intro x hx
      apply h x
      simp only [fill, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by simpa using hx⟩
    · apply term_subst_eq_of_eq_on_varFinset
      intro x hx
      apply h x
      simp only [fill, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simpa [hji] using hx⟩

/-- Ground-context lifting lemma: if a ground term `l'` occurs at context `cg` inside `s.subst θ`,
then either `l'` occurs inside `θ x` for some variable `x` of `s`, or `l'` matches a non-variable
subterm `l` of `s` at a context `cs` such that replacing `l` with any ground term `r'` yields
`cg.fill r'`. -/
theorem groundContext_lift [DecidableEq α] (s : L.Term α) (θ : α → GroundTerm L)
    (cg : TermContext L Empty) (l' : GroundTerm L) (h : cg.fill l' = s.subst θ) :
    (∃ x ∈ s.varFinset, ∃ cx : TermContext L Empty, cx.fill l' = θ x) ∨
    (∃ (cs : TermContext L α) (l : L.Term α),
      (∀ x, l ≠ Term.var x) ∧
      cs.fill l = s ∧
      l.subst θ = l' ∧
      ∀ r' : GroundTerm L, (cs.subst θ).fill r' = cg.fill r') := by
  induction s generalizing cg with
  | var x =>
    left
    exact ⟨x, by simp [Term.varFinset], cg, h⟩
  | func f ts ih =>
    cases cg with
    | hole =>
      right
      refine ⟨.hole, Term.func f ts, ?_, rfl, h.symm, fun _ ↦ rfl⟩
      intro x hcontra
      cases hcontra
    | func f' i args cg' =>
      simp only [fill, Term.subst] at h
      obtain ⟨hn, hf, hargs⟩ := term_func_inj h
      subst hn
      subst hf
      have hi : cg'.fill l' = (ts i).subst θ := by
        have := congrFun hargs i
        simpa using this
      rcases ih i cg' hi with ⟨x, hx, cx, hcx⟩ | ⟨cs', l, hnv, hfill, hsub, hrep⟩
      · left
        exact ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩, cx, hcx⟩
      · right
        refine ⟨.func f' i ts cs', l, hnv, ?_, hsub, ?_⟩
        · simp only [fill]
          congr 1
          funext j
          split_ifs with hji
          · subst hji; exact hfill
          · rfl
        · intro r'
          simp only [subst, fill]
          congr 1
          funext j
          split_ifs with hji
          · exact hrep r'
          · have := congrFun hargs j
            simpa [hji] using this.symm

end TermContext

/-- Subterm relation `t ⊴ s`. -/
@[expose] def IsSubterm {L : Language.{u, v}} {α : Type w} (t s : L.Term α) : Prop :=
  ∃ ctx : TermContext L α, ctx.fill t = s

/-- Strict subterm relation `t ◁ s`. -/
@[expose] def IsStrictSubterm {L : Language.{u, v}} {α : Type w} (t s : L.Term α) : Prop :=
  ∃ ctx : TermContext L α, ctx ≠ .hole ∧ ctx.fill t = s

theorem isSubterm_refl {L : Language.{u, v}} {α : Type w} (t : L.Term α) : IsSubterm t t :=
  ⟨.hole, rfl⟩

theorem isSubterm_of_isStrictSubterm {L : Language.{u, v}} {α : Type w} {t s : L.Term α}
    (h : IsStrictSubterm t s) : IsSubterm t s :=
  let ⟨ctx, _, hfill⟩ := h
  ⟨ctx, hfill⟩

theorem isSubterm_trans {L : Language.{u, v}} {α : Type w} {r s t : L.Term α}
    (h₁ : IsSubterm r s) (h₂ : IsSubterm s t) : IsSubterm r t := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₂.comp c₁, TermContext.fill_comp c₂ c₁ r⟩

theorem isStrictSubterm_of_subterm_strict {L : Language.{u, v}} {α : Type w} {r s t : L.Term α}
    (h₁ : IsSubterm r s) (h₂ : IsStrictSubterm s t) : IsStrictSubterm r t := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, hc₂, rfl⟩ := h₂
  exact ⟨c₂.comp c₁, TermContext.comp_ne_hole_of_left hc₂, TermContext.fill_comp c₂ c₁ r⟩

theorem isStrictSubterm_of_strict_subterm {L : Language.{u, v}} {α : Type w} {r s t : L.Term α}
    (h₁ : IsStrictSubterm r s) (h₂ : IsSubterm s t) : IsStrictSubterm r t := by
  obtain ⟨c₁, hc₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₂.comp c₁, TermContext.comp_ne_hole_of_right hc₁, TermContext.fill_comp c₂ c₁ r⟩

theorem isStrictSubterm_iff_isSubterm_and_ne {L : Language.{u, v}} {α : Type w} {t s : L.Term α} :
    IsStrictSubterm t s ↔ IsSubterm t s ∧ t ≠ s := by
  constructor
  · rintro ⟨ctx, hne, rfl⟩
    refine ⟨⟨ctx, rfl⟩, ?_⟩
    intro heq
    have hlt : termSize t < termSize (ctx.fill t) := by
      cases ctx with
      | hole => exact absurd rfl hne
      | func f i args ctx' =>
        have hle : termSize t ≤ termSize (ctx'.fill t) := by
          clear hne heq
          induction ctx' with
          | hole => exact le_rfl
          | func g j brgs c ih =>
            simp only [TermContext.fill, termSize_func]
            have h1 : termSize (c.fill t) ≤
                ∑ k, termSize (if k = j then c.fill t else brgs k) := by
              simpa using Finset.single_le_sum
                (f := fun k ↦ termSize (if k = j then c.fill t else brgs k))
                (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
        have h1 : termSize (ctx'.fill t) ≤
            ∑ k, termSize (if k = i then ctx'.fill t else args k) := by
          simpa using Finset.single_le_sum
            (f := fun k ↦ termSize (if k = i then ctx'.fill t else args k))
            (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [TermContext.fill, termSize_func]
        omega
    have hlt' : termSize t < termSize t := by
      conv_rhs => rw [heq]
      exact hlt
    exact Nat.lt_irrefl _ hlt'
  · rintro ⟨⟨ctx, rfl⟩, hne⟩
    refine ⟨ctx, ?_, rfl⟩
    rintro rfl
    exact hne rfl

end Papers.arxiv_2505_22213

end
