module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Ayala-Rincón, Thaynara Arielly de
   Lima, Georg Ehling, Temur Kutsia, "Graded Quantitative Narrowing", arXiv:2507.19630,
   https://arxiv.org/abs/2507.19630. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fintype
public import Papers.arxiv_2507_19630.Terms

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Finite-Domain Substitutions, Renamings, and Syntactic MGUs

This module formalizes finite-domain substitutions, substitution composition, subsumption,
idempotence, variable renamings, and syntactic unifiers/MGUs for Section 3–5 of *Graded
Quantitative Narrowing* (`arXiv:2507.19630`).

## Main definitions

* `Subst`, `Subst.id`, `Subst.comp`, `Subst.single`, `Subst.update`, `Subst.dom`,
  `Subst.ranVars`, `Subst.supportVars`: finite-domain substitutions (`main.tex:346-350`).
* `Subst.le`, `TermLe`: substitution and term subsumption `≦` (`main.tex:365-366`).
* `Subst.IsIdempotent`, `Subst.ofPerm`, `Subst.IsRenaming`: idempotent substitutions and
  finitely supported renaming permutations (`main.tex:630, 760`).
* `Unifies`, `IsMGU`, `IsPairMGU`: syntactic unifiers and most general unifiers
  (`main.tex:631, 747`).
* `embedSubst`: embedding a substitution over `L` into `extLang L`.

## Main results

* `Subst.isIdempotent_iff_disjoint`: `σ σ = σ ↔ Disjoint dom(σ) V(ran(σ))`.
* `Subst.exists_fresh_renaming`: existence of a finitely supported renaming permutation making
  a finite variable set disjoint from any forbidden finite set when `Infinite V`.
* `Subst.exists_perm_of_injOn`: extending any injection on a finite variable set to a finitely
  supported permutation of `V`.
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe v w u'

/-- A substitution `σ : V → T(ℱ, V)` mapping all but finitely many variables to themselves
(`main.tex:346-350`). -/
@[ext]
structure Subst (L : FirstOrder.Language.{v, w}) (V : Type u') where
  /-- Underlying variable-to-term map. -/
  toFun : V → L.Term V
  /-- The domain `{x | σ x ≠ var x}` is finite. -/
  finite_dom : {x : V | toFun x ≠ .var x}.Finite

instance {L : FirstOrder.Language.{v, w}} {V : Type u'} :
    FunLike (Subst L V) V (L.Term V) where
  coe := Subst.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace Subst

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

/-- The identity substitution `Id` (`main.tex:364`). -/
def id : Subst L V where
  toFun := Term.var
  finite_dom := by simp only [ne_eq, not_true_eq_false, Set.ofPred_false, Set.finite_empty]

@[simp]
theorem id_apply (x : V) : (Subst.id : Subst L V) x = .var x := by rfl

/-- Composition `σ τ` acting on the right: `t(στ) = (tσ)τ` (`main.tex:350, 365`). -/
def comp (σ τ : Subst L V) : Subst L V where
  toFun x := (σ x).subst τ
  finite_dom := by
    refine (σ.finite_dom.union τ.finite_dom).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_cases hσ : σ x = .var x
    · right
      simp only [Set.mem_ofPred_eq, ne_eq]
      rwa [hσ, Term.subst] at hx
    · exact Or.inl hσ

@[simp]
theorem comp_apply (σ τ : Subst L V) (x : V) : (σ.comp τ) x = (σ x).subst τ := by rfl

@[simp]
theorem subst_id (t : L.Term V) : t.subst (Subst.id : Subst L V) = t :=
  Term.subst_var t

@[simp]
theorem subst_comp (t : L.Term V) (σ τ : Subst L V) :
    t.subst (σ.comp τ) = (t.subst σ).subst τ :=
  (Term.subst_subst t σ τ).symm

@[simp]
theorem id_comp (σ : Subst L V) : Subst.id.comp σ = σ := by
  ext x; rfl

@[simp]
theorem comp_id (σ : Subst L V) : σ.comp Subst.id = σ := by
  ext x; exact Term.subst_var (σ x)

theorem comp_assoc (σ τ ρ : Subst L V) : (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) := by
  ext x
  exact Term.subst_subst (σ x) τ ρ

/-- Single-binding substitution `{x ↦ u}`. -/
def single [DecidableEq V] (x : V) (u : L.Term V) : Subst L V where
  toFun y := if y = x then u else .var y
  finite_dom := by
    refine (Set.finite_singleton x).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq, ne_eq] at hy
    by_contra hyx
    simp only [Set.mem_singleton_iff] at hyx
    simp only [hyx, ↓reduceIte, not_true_eq_false] at hy

@[simp]
theorem single_apply_self [DecidableEq V] (x : V) (u : L.Term V) :
    Subst.single x u x = u := by
  change (if x = x then u else .var x) = u
  simp only [↓reduceIte]

@[simp]
theorem single_apply_ne [DecidableEq V] {x y : V} (u : L.Term V) (h : y ≠ x) :
    Subst.single x u y = .var y := by
  change (if y = x then u else .var y) = .var y
  simp only [h, ↓reduceIte]

/-- Substitution updating a single variable `x ↦ u` inside an existing substitution `σ`. -/
def update [DecidableEq V] (σ : Subst L V) (x : V) (u : L.Term V) : Subst L V where
  toFun y := if y = x then u else σ y
  finite_dom := by
    refine ((Set.finite_singleton x).union σ.finite_dom).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq, ne_eq] at hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      simp only [hyx, ↓reduceIte] at hy
      exact hy

@[simp]
theorem update_apply_self [DecidableEq V] (σ : Subst L V) (x : V) (u : L.Term V) :
    σ.update x u x = u := by
  change (if x = x then u else σ x) = u
  simp only [↓reduceIte]

@[simp]
theorem update_apply_ne [DecidableEq V] (σ : Subst L V) {x y : V} (u : L.Term V) (h : y ≠ x) :
    σ.update x u y = σ y := by
  change (if y = x then u else σ y) = σ y
  simp only [h, ↓reduceIte]

/-- The finite domain `dom(σ) = {x | σ x ≠ x}` (`main.tex:348`). -/
noncomputable def dom (σ : Subst L V) : Finset V :=
  σ.finite_dom.toFinset

@[simp]
theorem mem_dom_iff (σ : Subst L V) (x : V) :
    x ∈ σ.dom ↔ σ x ≠ .var x := by
  simp only [dom, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

/-- Variables occurring in the range `V(ran(σ))` (`main.tex:348`). -/
noncomputable def ranVars [DecidableEq V] (σ : Subst L V) : Finset V :=
  σ.dom.biUnion fun x ↦ (σ x).varFinset

/-- All variables involved in `σ`, namely `dom(σ) ∪ V(ran(σ))`. -/
noncomputable def supportVars [DecidableEq V] (σ : Subst L V) : Finset V :=
  σ.dom ∪ σ.ranVars

theorem mem_ranVars_iff [DecidableEq V] (σ : Subst L V) (y : V) :
    y ∈ σ.ranVars ↔ ∃ x ∈ σ.dom, y ∈ (σ x).varFinset := by
  simp only [ranVars, Finset.mem_biUnion]

theorem mem_supportVars_iff [DecidableEq V] (σ : Subst L V) (x : V) :
    x ∈ σ.supportVars ↔ x ∈ σ.dom ∨ x ∈ σ.ranVars := by
  simp only [supportVars, Finset.mem_union]

theorem dom_subset_supportVars [DecidableEq V] (σ : Subst L V) : σ.dom ⊆ σ.supportVars :=
  Finset.subset_union_left

theorem ranVars_subset_supportVars [DecidableEq V] (σ : Subst L V) : σ.ranVars ⊆ σ.supportVars :=
  Finset.subset_union_right

theorem dom_id : (Subst.id : Subst L V).dom = ∅ := by
  ext x; simp only [mem_dom_iff, id_apply, ne_eq, not_true_eq_false, Finset.notMem_empty]

theorem supportVars_id [DecidableEq V] : (Subst.id : Subst L V).supportVars = ∅ := by
  simp only [supportVars, ranVars, dom_id, Finset.biUnion_empty, Finset.union_idempotent]

theorem dom_comp_subset [DecidableEq V] (σ τ : Subst L V) :
    (σ.comp τ).dom ⊆ σ.dom ∪ τ.dom := by
  intro x hx
  simp only [mem_dom_iff, comp_apply, Finset.mem_union] at hx ⊢
  by_cases hσ : σ x = .var x
  · right; rwa [hσ, Term.subst] at hx
  · exact Or.inl hσ

theorem ranVars_comp_subset [DecidableEq V] (σ τ : Subst L V) :
    (σ.comp τ).ranVars ⊆ σ.ranVars ∪ τ.ranVars := by
  intro y hy
  simp only [ranVars, Finset.mem_biUnion, mem_dom_iff, comp_apply] at hy
  rcases hy with ⟨x, hx, hyx⟩
  rw [varFinset_subst, Finset.mem_biUnion] at hyx
  rcases hyx with ⟨z, hz, hyz⟩
  by_cases hτ : τ z = .var z
  · rw [hτ] at hyz
    simp only [Term.varFinset, Finset.mem_singleton] at hyz
    subst hyz
    by_cases hσ : σ x = .var x
    · rw [hσ] at hz
      simp only [Term.varFinset, Finset.mem_singleton] at hz
      subst hz
      rw [hσ, Term.subst, hτ] at hx
      exact absurd rfl hx
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, (mem_dom_iff σ x).mpr hσ, hz⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, (mem_dom_iff τ z).mpr hτ, hyz⟩)

theorem supportVars_comp_subset [DecidableEq V] (σ τ : Subst L V) :
    (σ.comp τ).supportVars ⊆ σ.supportVars ∪ τ.supportVars := by
  intro x hx
  rcases Finset.mem_union.mp hx with hd | hr
  · rcases Finset.mem_union.mp (dom_comp_subset σ τ hd) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
  · rcases Finset.mem_union.mp (ranVars_comp_subset σ τ hr) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)

theorem subst_eq_self_of_disjoint_dom [DecidableEq V] {t : L.Term V} {σ : Subst L V}
    (h : Disjoint t.varFinset σ.dom) : t.subst σ = t := by
  have h1 : t.subst σ = t.subst Term.var := by
    apply subst_congr
    intro x hx
    have hnd : x ∉ σ.dom := Finset.disjoint_left.mp h hx
    rw [mem_dom_iff, not_not] at hnd
    exact hnd
  rwa [Term.subst_var] at h1

/-- Substitution subsumption `σ ≦ τ` iff `∃ ρ, σ ρ = τ` (`main.tex:365`). -/
def le (σ τ : Subst L V) : Prop :=
  ∃ ρ : Subst L V, σ.comp ρ = τ

theorem le_iff {σ τ : Subst L V} : σ.le τ ↔ ∃ ρ : Subst L V, σ.comp ρ = τ := by rfl

theorem le_refl (σ : Subst L V) : σ.le σ := ⟨Subst.id, comp_id σ⟩

theorem le_trans {σ τ ρ : Subst L V} (h₁ : σ.le τ) (h₂ : τ.le ρ) : σ.le ρ := by
  rcases h₁ with ⟨χ₁, rfl⟩
  rcases h₂ with ⟨χ₂, rfl⟩
  exact ⟨χ₁.comp χ₂, (comp_assoc σ χ₁ χ₂).symm⟩

/-- Idempotence of a substitution (`remark:idemp_substitutions`, `main.tex:760`). -/
def IsIdempotent (σ : Subst L V) : Prop :=
  σ.comp σ = σ

theorem isIdempotent_iff {σ : Subst L V} : σ.IsIdempotent ↔ σ.comp σ = σ := by rfl

theorem isIdempotent_id : (Subst.id : Subst L V).IsIdempotent := id_comp Subst.id

theorem isIdempotent_iff_disjoint [DecidableEq V] (σ : Subst L V) :
    σ.IsIdempotent ↔ Disjoint σ.dom σ.ranVars := by
  constructor
  · intro hid
    rw [Finset.disjoint_left]
    intro x hxd hxr
    rcases Finset.mem_biUnion.mp hxr with ⟨y, _, hxy⟩
    have hcomp : (σ y).subst σ = σ y := congrArg (fun f : Subst L V ↦ f y) hid
    have hsz : ∀ t : L.Term V, t.subst σ = t → ∀ z ∈ t.varFinset, σ z = .var z := by
      intro t
      induction t with
      | var z =>
        intro ht w hw
        simp only [Term.varFinset, Finset.mem_singleton] at hw
        subst hw
        exact ht
      | func f ts ih =>
        intro ht w hw
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨i, hi⟩
        simp only [Term.subst] at ht
        injection ht with _ _ hts
        exact ih i (congrFun hts i) w hi
    have hxvar := hsz (σ y) hcomp x hxy
    exact (mem_dom_iff σ x).mp hxd hxvar
  · intro hdisj
    ext x
    change (σ x).subst σ = σ x
    by_cases hx : x ∈ σ.dom
    · apply subst_eq_self_of_disjoint_dom
      rw [Finset.disjoint_left]
      intro y hy hyd
      have hyr : y ∈ σ.ranVars := Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
      exact Finset.disjoint_left.mp hdisj hyd hyr
    · rw [mem_dom_iff, not_not] at hx
      rw [hx, Term.subst, hx]

/-- Build a renaming substitution from a finitely supported permutation of variables. -/
def ofPerm (e : Equiv.Perm V) (hfin : {x : V | e x ≠ x}.Finite) : Subst L V where
  toFun x := .var (e x)
  finite_dom := by
    refine hfin.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq, Term.var.injEq] at hx ⊢
    exact hx

@[simp]
theorem ofPerm_apply (e : Equiv.Perm V) (hfin : {x : V | e x ≠ x}.Finite) (x : V) :
    (ofPerm (L := L) e hfin) x = .var (e x) := by rfl

theorem subst_ofPerm (t : L.Term V) (e : Equiv.Perm V) (hfin : {x : V | e x ≠ x}.Finite) :
    t.subst (ofPerm (L := L) e hfin) = t.relabel e :=
  (Term.relabel_eq_subst t e).symm

/-- A renaming substitution (`main.tex:630`) is induced by a finitely supported variable
permutation. -/
def IsRenaming (ρ : Subst L V) : Prop :=
  ∃ (e : Equiv.Perm V), ∀ x : V, ρ x = .var (e x)

theorem isRenaming_iff {ρ : Subst L V} :
    ρ.IsRenaming ↔ ∃ e : Equiv.Perm V, ∀ x : V, ρ x = .var (e x) := Iff.rfl

theorem isRenaming_id : (Subst.id : Subst L V).IsRenaming :=
  ⟨Equiv.refl V, fun _ ↦ rfl⟩

theorem isRenaming_ofPerm (e : Equiv.Perm V) (hfin : {x : V | e x ≠ x}.Finite) :
    (ofPerm (L := L) e hfin).IsRenaming :=
  ⟨e, fun _ ↦ rfl⟩

theorem isRenaming_inv {ρ : Subst L V} (h : ρ.IsRenaming) :
    ∃ ρ' : Subst L V, ρ'.IsRenaming ∧ ρ.comp ρ' = Subst.id ∧ ρ'.comp ρ = Subst.id := by
  rcases h with ⟨e, he⟩
  have hfin : {x : V | e x ≠ x}.Finite := by
    refine ρ.finite_dom.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx ⊢
    change ρ x ≠ .var x
    rw [he x]
    intro hvar
    exact hx (Term.var.inj hvar)
  have hfin_inv : {x : V | e.symm x ≠ x}.Finite := by
    refine (hfin.image e).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq, ne_eq] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Set.mem_ofPred_eq, ne_eq, e.apply_symm_apply]
    exact Ne.symm hy
  refine ⟨ofPerm e.symm hfin_inv, isRenaming_ofPerm e.symm hfin_inv, ?_, ?_⟩
  · ext x
    change (ρ x).subst (ofPerm e.symm hfin_inv) = .var x
    rw [he x, Term.subst, ofPerm_apply, e.symm_apply_apply]
  · ext x
    change (ofPerm e.symm hfin_inv x).subst ρ = .var x
    rw [ofPerm_apply, Term.subst, he, e.apply_symm_apply]

/-- When `V` is infinite, any finite set of variables `A` can be renamed disjoint from any
finite set of forbidden variables `B` via a finitely supported variable permutation. -/
theorem exists_fresh_renaming [DecidableEq V] [Infinite V] (A B : Finset V) :
    ∃ (e : Equiv.Perm V) (_hfin : {x : V | e x ≠ x}.Finite),
      Disjoint (A.image e) B := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl V, by simp only [Equiv.refl_apply, ne_eq, not_true_eq_false,
      Set.ofPred_false, Set.finite_empty], Finset.disjoint_empty_left B⟩
  | insert a s ha ih =>
    rcases ih with ⟨e, hfin, hdisj⟩
    by_cases hea : e a ∈ B
    · obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
        (B ∪ (insert a s).image e ∪ hfin.toFinset ∪ {a, e a})
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      rcases hb with ⟨⟨⟨hbB, hbImg⟩, _hbDom⟩, _hba, _hbea⟩
      let e' : Equiv.Perm V := e.trans (Equiv.swap (e a) b)
      have hfin' : {x : V | e' x ≠ x}.Finite := by
        refine (hfin.union ((Set.finite_singleton a).union
          (Set.finite_singleton (e.symm b)))).subset ?_
        intro x hx
        simp only [Set.mem_ofPred_eq, ne_eq, e', Equiv.trans_apply] at hx
        by_cases h1 : e x = e a
        · exact Or.inr (Or.inl (e.injective h1))
        · by_cases h2 : e x = b
          · exact Or.inr (Or.inr (e.injective (by rwa [e.apply_symm_apply])))
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hx
            exact Or.inl hx
      refine ⟨e', hfin', ?_⟩
      rw [Finset.image_insert, Finset.disjoint_insert_left]
      constructor
      · simp only [e', Equiv.trans_apply, Equiv.swap_apply_left]
        exact hbB
      · rw [Finset.disjoint_left]
        intro y hy hyB
        rcases Finset.mem_image.mp hy with ⟨x, hxs, rfl⟩
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        have h1 : e x ≠ e a := fun h ↦ hxa (e.injective h)
        have h2 : e x ≠ b := by
          intro heq
          apply hbImg
          exact Finset.mem_image.mpr ⟨x, Finset.mem_insert_of_mem hxs, heq⟩
        simp only [e', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] at hyB
        exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem e hxs) hyB
    · refine ⟨e, hfin, ?_⟩
      rw [Finset.image_insert, Finset.disjoint_insert_left]
      exact ⟨hea, hdisj⟩

/-- Given an injection on a finite set `S` into `V`, extend it to a finitely supported
permutation of `V`. -/
theorem exists_perm_of_injOn (S : Finset V) (f : V → V) (hinj : Set.InjOn f (S : Set V)) :
    ∃ (e : Equiv.Perm V) (_hfin : {x : V | e x ≠ x}.Finite), ∀ x ∈ S, e x = f x := by
  classical
  let U : Finset V := S ∪ S.image f
  have hSsub : S ⊆ U := Finset.subset_union_left
  have hfsub : S.image f ⊆ U := Finset.subset_union_right
  have hcard : (U \ S).card = (U \ S.image f).card := by
    have h1 : (U \ S).card = U.card - S.card := Finset.card_sdiff_of_subset hSsub
    have h2 : (U \ S.image f).card = U.card - (S.image f).card :=
      Finset.card_sdiff_of_subset hfsub
    have h3 : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
    omega
  let g : {x // x ∈ U \ S} ≃ {x // x ∈ U \ S.image f} := Finset.equivOfCardEq hcard
  let eFun : V → V := fun x ↦
    if hx : x ∈ S then f x
    else if hxU : x ∈ U then (g ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hx⟩⟩).val
    else x
  have heFun_inj : Function.Injective eFun := by
    intro x y hxy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp only [eFun, hxS, hyS, ↓reduceDIte] at hxy
      exact hinj hxS hyS hxy
    · by_cases hyU : y ∈ U
      · simp only [eFun, hxS, hyS, hyU, ↓reduceDIte] at hxy
        have hmem := (Finset.mem_sdiff.mp (g ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyS⟩⟩).prop).2
        rw [← hxy] at hmem
        exact absurd (Finset.mem_image_of_mem f hxS) hmem
      · simp only [eFun, hxS, hyS, hyU, ↓reduceDIte] at hxy
        have : y ∈ U := hxy ▸ hfsub (Finset.mem_image_of_mem f hxS)
        exact absurd this hyU
    · by_cases hxU : x ∈ U
      · simp only [eFun, hxS, hyS, hxU, ↓reduceDIte] at hxy
        have hmem := (Finset.mem_sdiff.mp (g ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩).prop).2
        rw [hxy] at hmem
        exact absurd (Finset.mem_image_of_mem f hyS) hmem
      · simp only [eFun, hxS, hyS, hxU, ↓reduceDIte] at hxy
        have : x ∈ U := hxy.symm ▸ hfsub (Finset.mem_image_of_mem f hyS)
        exact absurd this hxU
    · by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · simp only [eFun, hxS, hyS, hxU, hyU, ↓reduceDIte] at hxy
        have hEq := g.injective (Subtype.ext hxy)
        exact congrArg Subtype.val hEq
      · simp only [eFun, hxS, hyS, hxU, hyU, ↓reduceDIte] at hxy
        have : y ∈ U := hxy ▸ (Finset.mem_sdiff.mp
          (g ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩).prop).1
        exact absurd this hyU
      · simp only [eFun, hxS, hyS, hxU, hyU, ↓reduceDIte] at hxy
        have : x ∈ U := hxy.symm ▸ (Finset.mem_sdiff.mp
          (g ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyS⟩⟩).prop).1
        exact absurd this hxU
      · simp only [eFun, hxS, hyS, hxU, hyU, ↓reduceDIte] at hxy
        exact hxy
  have heFun_surj : Function.Surjective eFun := by
    intro y
    by_cases hyU : y ∈ U
    · by_cases hyImg : y ∈ S.image f
      · rcases Finset.mem_image.mp hyImg with ⟨x, hxS, rfl⟩
        exact ⟨x, by simp only [eFun, hxS, ↓reduceDIte]⟩
      · let z := g.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyImg⟩⟩
        have hzU : z.val ∈ U := (Finset.mem_sdiff.mp z.prop).1
        have hzS : z.val ∉ S := (Finset.mem_sdiff.mp z.prop).2
        refine ⟨z.val, ?_⟩
        simp only [eFun, hzS, hzU, ↓reduceDIte]
        have hgz : g ⟨z.val, Finset.mem_sdiff.mpr ⟨hzU, hzS⟩⟩ =
            ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyImg⟩⟩ := by
          have : (⟨z.val, Finset.mem_sdiff.mpr ⟨hzU, hzS⟩⟩ : {x // x ∈ U \ S}) = z :=
            Subtype.ext rfl
          rw [this]
          exact g.apply_symm_apply _
        exact congrArg Subtype.val hgz
    · have hyS : y ∉ S := fun h ↦ hyU (hSsub h)
      exact ⟨y, by simp only [eFun, hyS, hyU, ↓reduceDIte]⟩
  let e : Equiv.Perm V := Equiv.ofBijective eFun ⟨heFun_inj, heFun_surj⟩
  have hfin : {x : V | e x ≠ x}.Finite := by
    refine U.finite_toSet.subset ?_
    intro x hx
    change eFun x ≠ x at hx
    by_contra hxU
    have hxU' : x ∉ U := hxU
    have hxS : x ∉ S := fun h ↦ hxU' (hSsub h)
    apply hx
    simp only [eFun, hxS, hxU', ↓reduceDIte]
  refine ⟨e, hfin, fun x hxS ↦ ?_⟩
  change eFun x = f x
  simp only [eFun, hxS, ↓reduceDIte]

end Subst

/-- Term subsumption `t ≦ s` iff `∃ ρ, tρ = s` (`main.tex:366`). -/
def TermLe {L : FirstOrder.Language.{v, w}} {V : Type u'} (t s : L.Term V) : Prop :=
  ∃ ρ : Subst L V, t.subst ρ = s

theorem termLe_iff {L : FirstOrder.Language.{v, w}} {V : Type u'} {t s : L.Term V} :
    TermLe t s ↔ ∃ ρ : Subst L V, t.subst ρ = s := by rfl

/-- A substitution `σ` unifies a finite list of equations `C`. -/
def Unifies {L : FirstOrder.Language.{v, w}} {V : Type u'}
    (C : List (L.Term V × L.Term V)) (σ : Subst L V) : Prop :=
  ∀ eq ∈ C, eq.1.subst σ = eq.2.subst σ

theorem unifies_iff {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {C : List (L.Term V × L.Term V)} {σ : Subst L V} :
    Unifies C σ ↔ ∀ eq ∈ C, eq.1.subst σ = eq.2.subst σ := by rfl

/-- A substitution `σ` is a syntactic most general unifier (MGU) of `C` (`main.tex:631, 747`). -/
def IsMGU {L : FirstOrder.Language.{v, w}} {V : Type u'}
    (C : List (L.Term V × L.Term V)) (σ : Subst L V) : Prop :=
  Unifies C σ ∧ ∀ τ : Subst L V, Unifies C τ → σ.le τ

theorem isMGU_iff {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {C : List (L.Term V × L.Term V)} {σ : Subst L V} :
    IsMGU C σ ↔ Unifies C σ ∧ ∀ τ : Subst L V, Unifies C τ → σ.le τ := by rfl

/-- A substitution `σ` is an MGU of a pair of terms `(t, s)`. -/
def IsPairMGU {L : FirstOrder.Language.{v, w}} {V : Type u'}
    (t s : L.Term V) (σ : Subst L V) : Prop :=
  IsMGU [(t, s)] σ

theorem isPairMGU_iff_isMGU {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {t s : L.Term V} {σ : Subst L V} :
    IsPairMGU t s σ ↔ IsMGU [(t, s)] σ := by rfl

theorem isPairMGU_iff {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {t s : L.Term V} {σ : Subst L V} :
    IsPairMGU t s σ ↔
      t.subst σ = s.subst σ ∧ ∀ τ : Subst L V, t.subst τ = s.subst τ → σ.le τ := by
  simp only [IsPairMGU, IsMGU, Unifies, List.mem_singleton, forall_eq]

theorem isMGU_comp_perm {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {C : List (L.Term V × L.Term V)} {σ : Subst L V} (hσ : IsMGU C σ)
    (e : Equiv.Perm V) (hfin : {x : V | e x ≠ x}.Finite) :
    IsMGU C (σ.comp (Subst.ofPerm e hfin)) := by
  rcases Subst.isRenaming_inv (Subst.isRenaming_ofPerm (L := L) e hfin) with ⟨ρ', _, hrr', _⟩
  refine ⟨fun eq heq ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [Subst.subst_comp, Subst.subst_comp, hσ.1 eq heq]
  · rcases hσ.2 τ hτ with ⟨χ, rfl⟩
    refine ⟨ρ'.comp χ, ?_⟩
    rw [Subst.comp_assoc, ← Subst.comp_assoc (Subst.ofPerm e hfin), hrr', Subst.id_comp]

theorem isMGU_idempotent_comp_unifier {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {C : List (L.Term V × L.Term V)} {μ θ : Subst L V}
    (hid : μ.IsIdempotent) (hμ : IsMGU C μ) (hθ : Unifies C θ) :
    μ.comp θ = θ := by
  rcases hμ.2 θ hθ with ⟨χ, rfl⟩
  rw [← Subst.comp_assoc, hid]

/-- Embed a substitution over `L` into `extLang L`. -/
def embedSubst {L : FirstOrder.Language.{v, w}} {V : Type u'} (σ : Subst L V) :
    Subst (extLang L) V where
  toFun x := embedTerm (σ x)
  finite_dom := by
    refine σ.finite_dom.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx ⊢
    change σ x ≠ .var x
    intro h
    apply hx
    rw [h, embedTerm_var]

@[simp]
theorem embedSubst_apply {L : FirstOrder.Language.{v, w}} {V : Type u'}
    (σ : Subst L V) (x : V) : embedSubst σ x = embedTerm (σ x) := by rfl

theorem embedTerm_subst {L : FirstOrder.Language.{v, w}} {V : Type u'}
    (t : L.Term V) (σ : Subst L V) :
    embedTerm (t.subst σ) = (embedTerm t).subst (embedSubst σ) := by
  induction t with
  | var x => rw [Term.subst, embedTerm_var, Term.subst, embedSubst_apply]
  | func f ts ih =>
    simp only [Term.subst, embedTerm_func]
    congr 1; funext i; exact ih i

end Papers.arxiv_2507_19630
