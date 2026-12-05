module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Term.Substitution

/-!
# Term Substitutions and Partial-Substitution Closure

This module formalizes finitely supported term substitutions over Mathlib's
`FirstOrder.Language.Term`, atomic and composite substitutions, and the partial-substitution
closure `PSClosure` from Section 2.1 and Section 3.2 of Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`).

## Main definitions

* `Subst`: finitely supported term substitutions `Var → L.Term Var`.
* `Subst.comp`, `Subst.update`, `Subst.dom`, `Subst.img`: substitution composition, pointwise
  variable update, finite domain, and finite image.
* `Subst.IsAtomic`, `Subst.IsComposite`: atomic substitutions (values are variables or constants)
  versus composite substitutions (at least one value contains a positive-arity function symbol).
* `PSClosure`: the inductive partial-substitution closure $\mathcal{C}_{ps}(\Theta, X)$.

## Main results

* `psClosure_isAtomic`: every substitution in `PSClosure Θ X` is atomic when `Θ` is atomic
  (Lemma 3 / `lemm: psc atomic and finite`).
* `psClosure_finite`: `PSClosure Θ X` is finite when `Θ` is a finite set of atomic substitutions
  and `X` is finite (Lemma 3 / `lemm: psc atomic and finite`).
* `exists_atomic_fresh_rename`: atomic substitution fresh-variable renaming inside `PSClosure`,
  used to prove the substitution-application property for both `CLKID^ω` and `CSL^ω`.
* `psClosure_infinite_of_composite`: witness that `PSClosure` can be infinite when `Θ` contains a
  composite substitution (Remark after Lemma 3).
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w

section TermAtomicity

variable {L : Language.{u, v}} {α : Type w}

/-- A term is atomic if it is either a variable or a constant (a nullary function symbol). -/
@[expose]
def TermIsAtomic : L.Term α → Prop
  | .var _ => True
  | .func (l := 0) _ _ => True
  | .func (l := _ + 1) _ _ => False

@[simp]
theorem termIsAtomic_var (x : α) : TermIsAtomic (L := L) (.var x) := trivial

@[simp]
theorem termIsAtomic_const (c : L.Functions 0) (ts : Fin 0 → L.Term α) :
    TermIsAtomic (.func c ts) := trivial

@[simp]
theorem termIsAtomic_func_succ {l : ℕ} (f : L.Functions (l + 1))
    (ts : Fin (l + 1) → L.Term α) : ¬ TermIsAtomic (.func f ts) := fun h => h

theorem termIsAtomic_iff {t : L.Term α} :
    TermIsAtomic t ↔ (∃ x, t = .var x) ∨ (∃ (c : L.Functions 0) (ts : Fin 0 → L.Term α),
      t = .func c ts) := by
  cases t with
  | var x => exact ⟨fun _ => Or.inl ⟨x, rfl⟩, fun _ => trivial⟩
  | func f ts =>
    rename_i l
    cases l with
    | zero => exact ⟨fun _ => Or.inr ⟨f, ts, rfl⟩, fun _ => trivial⟩
    | succ l =>
      constructor
      · intro h; exact False.elim h
      · rintro (⟨x, hx⟩ | ⟨c, ts', h⟩)
        · exact absurd hx (by simp)
        · cases h

theorem card_varFinset_le_one_of_termIsAtomic [DecidableEq α] {t : L.Term α}
    (ht : TermIsAtomic t) : t.varFinset.card ≤ 1 := by
  cases t with
  | var x => simp [Term.varFinset]
  | func f ts =>
    rename_i l
    cases l with
    | zero => simp [Term.varFinset]
    | succ l => exact False.elim ht

theorem varFinset_subst_eq {β : Type*} [DecidableEq α] [DecidableEq β]
    (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun x => (σ x).varFinset := by
  induction t with
  | var x => simp [Term.subst, Term.varFinset]
  | func f ts ih =>
    ext y
    simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      rw [ih i, Finset.mem_biUnion] at hi
      rcases hi with ⟨x, hx, hy⟩
      exact ⟨x, ⟨i, hx⟩, hy⟩
    · rintro ⟨x, ⟨i, hx⟩, hy⟩
      refine ⟨i, ?_⟩
      rw [ih i, Finset.mem_biUnion]
      exact ⟨x, hx, hy⟩

theorem subst_congr_varFinset {β : Type*} [DecidableEq α] {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : ∀ x ∈ t.varFinset, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i fun x hx => h x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)

end TermAtomicity

/-- A finitely supported term substitution mapping variables in `Var` to terms in `L.Term Var`. -/
@[ext]
structure Subst (L : Language.{u, v}) (Var : Type w) where
  /-- Underlying function from variables to terms. -/
  toFun : Var → L.Term Var
  /-- Only finitely many variables are mapped to a term different from themselves. -/
  finite_support : {x : Var | toFun x ≠ .var x}.Finite

namespace Subst

variable {L : Language.{u, v}} {Var : Type w}

instance : FunLike (Subst L Var) Var (L.Term Var) where
  coe := Subst.toFun
  coe_injective _ _ h := Subst.ext h

@[simp]
theorem coe_mk (f : Var → L.Term Var) (hf : {x | f x ≠ .var x}.Finite) :
    ((Subst.mk f hf : Subst L Var) : Var → L.Term Var) = f := by
  rfl

theorem coe_toFun (θ : Subst L Var) (x : Var) : θ.toFun x = θ x := by
  rfl

/-- The identity substitution mapping every variable to itself. -/
def id : Subst L Var where
  toFun := Term.var
  finite_support := by simp

@[simp]
theorem id_apply (x : Var) : (Subst.id (L := L) (Var := Var)) x = .var x := by
  rfl

instance : Inhabited (Subst L Var) := ⟨Subst.id⟩

/-- Composition `θ₁.comp θ₂` satisfying `t.subst (θ₁.comp θ₂) = (t.subst θ₁).subst θ₂`. -/
def comp (θ₁ θ₂ : Subst L Var) : Subst L Var where
  toFun x := (θ₁ x).subst θ₂
  finite_support := by
    refine (θ₁.finite_support.union θ₂.finite_support).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_cases h₁ : θ₁ x = .var x
    · right
      rw [coe_toFun]
      simpa [h₁, Term.subst] using hx
    · left
      rwa [coe_toFun]

@[simp]
theorem comp_apply (θ₁ θ₂ : Subst L Var) (x : Var) :
    (θ₁.comp θ₂) x = (θ₁ x).subst θ₂ := by
  rfl

theorem comp_assoc (θ₁ θ₂ θ₃ : Subst L Var) :
    (θ₁.comp θ₂).comp θ₃ = θ₁.comp (θ₂.comp θ₃) := by
  ext x
  simp only [coe_toFun, comp_apply, Term.subst_subst]
  rfl

@[simp]
theorem id_comp (θ : Subst L Var) : Subst.id.comp θ = θ := by
  ext x
  simp only [coe_toFun, comp_apply, id_apply, Term.subst]

@[simp]
theorem comp_id (θ : Subst L Var) : θ.comp Subst.id = θ := by
  ext x
  simp only [coe_toFun, comp_apply]
  exact Term.subst_var (θ x)

/-- Pointwise update `θ[x ↦ t]`. -/
def update [DecidableEq Var] (θ : Subst L Var) (x : Var) (t : L.Term Var) : Subst L Var where
  toFun := Function.update θ x t
  finite_support := by
    refine (θ.finite_support.union (Set.finite_singleton x)).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at hy ⊢
    by_cases hyx : y = x
    · exact Or.inr hyx
    · left
      rw [coe_toFun]
      simpa [Function.update, hyx] using hy

@[simp]
theorem update_self [DecidableEq Var] (θ : Subst L Var) (x : Var) (t : L.Term Var) :
    θ.update x t x = t := by
  change Function.update (θ : Var → L.Term Var) x t x = t
  simp

@[simp]
theorem update_of_ne [DecidableEq Var] (θ : Subst L Var) {x y : Var} (h : y ≠ x)
    (t : L.Term Var) : θ.update x t y = θ y := by
  change Function.update (θ : Var → L.Term Var) x t y = θ y
  simp [h]

/-- Variable-to-variable update `θ[x ↦ y]`. -/
abbrev updateVar [DecidableEq Var] (θ : Subst L Var) (x y : Var) : Subst L Var :=
  θ.update x (.var y)

/-- Single-variable substitution `[x ↦ t]`. -/
abbrev single [DecidableEq Var] (x : Var) (t : L.Term Var) : Subst L Var :=
  Subst.id.update x t

/-- The finite domain of a substitution: `{x | θ x ≠ .var x}`. -/
noncomputable def dom (θ : Subst L Var) : Finset Var :=
  θ.finite_support.toFinset

@[simp]
theorem mem_dom {θ : Subst L Var} {x : Var} : x ∈ θ.dom ↔ θ x ≠ .var x := by
  simp [dom, coe_toFun]

theorem apply_eq_var_of_not_mem_dom {θ : Subst L Var} {x : Var} (hx : x ∉ θ.dom) :
    θ x = .var x := by
  rw [mem_dom, not_not] at hx
  exact hx

/-- The finite image of a substitution on its domain. -/
noncomputable def img (θ : Subst L Var) : Finset (L.Term Var) := by
  classical exact θ.dom.image θ

theorem mem_img {θ : Subst L Var} {t : L.Term Var} :
    t ∈ θ.img ↔ ∃ x ∈ θ.dom, θ x = t := by
  classical simp [img]

theorem dom_id : (Subst.id (L := L) (Var := Var)).dom = ∅ := by
  ext x; simp

theorem mem_dom_comp {θ₁ θ₂ : Subst L Var} {x : Var} (hx : x ∈ (θ₁.comp θ₂).dom) :
    x ∈ θ₁.dom ∨ x ∈ θ₂.dom := by
  rw [mem_dom] at hx
  rw [mem_dom, mem_dom]
  by_cases h₁ : θ₁ x = .var x
  · right
    simpa [comp_apply, h₁, Term.subst] using hx
  · exact Or.inl h₁

theorem mem_dom_update [DecidableEq Var] {θ : Subst L Var} {x y : Var} {t : L.Term Var}
    (hy : y ∈ (θ.update x t).dom) : y = x ∨ y ∈ θ.dom := by
  rw [mem_dom] at hy
  by_cases hyx : y = x
  · exact Or.inl hyx
  · right
    rw [mem_dom]
    simpa [update_of_ne _ hyx] using hy

/-- A substitution is atomic if its values are all variables or constants (no positive-arity
function symbols). -/
def IsAtomic (θ : Subst L Var) : Prop :=
  ∀ x, TermIsAtomic (θ x)

/-- A substitution is composite if some variable is mapped to a term with a positive-arity
function symbol. -/
def IsComposite (θ : Subst L Var) : Prop :=
  ¬ θ.IsAtomic

theorem isAtomic_iff_dom {θ : Subst L Var} :
    θ.IsAtomic ↔ ∀ x ∈ θ.dom, TermIsAtomic (θ x) := by
  constructor
  · intro h x _; exact h x
  · intro h x
    by_cases hx : x ∈ θ.dom
    · exact h x hx
    · rw [apply_eq_var_of_not_mem_dom hx]
      exact termIsAtomic_var x

theorem isAtomic_id : (Subst.id (L := L) (Var := Var)).IsAtomic :=
  fun x => termIsAtomic_var x

theorem isAtomic_update [DecidableEq Var] {θ : Subst L Var} (hθ : θ.IsAtomic)
    (x : Var) {t : L.Term Var} (ht : TermIsAtomic t) : (θ.update x t).IsAtomic := by
  intro y
  by_cases hy : y = x
  · subst hy; simpa using ht
  · simpa [update_of_ne _ hy] using hθ y

theorem isAtomic_comp {θ₁ θ₂ : Subst L Var} (h₁ : θ₁.IsAtomic) (h₂ : θ₂.IsAtomic) :
    (θ₁.comp θ₂).IsAtomic := by
  intro x
  rw [comp_apply]
  rcases termIsAtomic_iff.mp (h₁ x) with ⟨y, hy⟩ | ⟨c, ts, hct⟩
  · rw [hy]; exact h₂ y
  · rw [hct]; simp [Term.subst]

theorem subst_atomic_mem {θ₁ θ₂ : Subst L Var} (h₁ : θ₁.IsAtomic) (x : Var) :
    (θ₁ x).subst θ₂ = θ₁ x ∨ ∃ y, θ₁ x = .var y ∧ (θ₁ x).subst θ₂ = θ₂ y := by
  rcases termIsAtomic_iff.mp (h₁ x) with ⟨y, hy⟩ | ⟨c, ts, hct⟩
  · exact Or.inr ⟨y, hy, by simp [hy, Term.subst]⟩
  · left
    rw [hct]
    simp only [Term.subst]
    congr 1
    funext i
    exact Fin.elim0 i

theorem mem_img_comp {θ₁ θ₂ : Subst L Var} (h₁ : θ₁.IsAtomic) {t : L.Term Var}
    (ht : t ∈ (θ₁.comp θ₂).img) : t ∈ θ₁.img ∨ t ∈ θ₂.img := by
  rw [mem_img] at ht
  rcases ht with ⟨x, hx, rfl⟩
  by_cases hx₁ : x ∈ θ₁.dom
  · rcases subst_atomic_mem (θ₂ := θ₂) h₁ x with heq | ⟨y, hy, heq⟩
    · left
      rw [comp_apply, heq, mem_img]
      exact ⟨x, hx₁, rfl⟩
    · by_cases hy₂ : y ∈ θ₂.dom
      · right
        rw [comp_apply, heq, mem_img]
        exact ⟨y, hy₂, rfl⟩
      · left
        rw [comp_apply, heq, apply_eq_var_of_not_mem_dom hy₂, ← hy, mem_img]
        exact ⟨x, hx₁, rfl⟩
  · right
    have hx₁' : θ₁ x = .var x := apply_eq_var_of_not_mem_dom hx₁
    rw [mem_dom, comp_apply, hx₁', Term.subst] at hx
    rw [comp_apply, hx₁', Term.subst, mem_img]
    exact ⟨x, mem_dom.mpr hx, rfl⟩

theorem mem_img_updateVar [DecidableEq Var] {θ : Subst L Var} {x y : Var} {t : L.Term Var}
    (ht : t ∈ (θ.updateVar x y).img) : t = .var y ∨ t ∈ θ.img := by
  rw [mem_img] at ht
  rcases ht with ⟨z, hz, rfl⟩
  by_cases hzx : z = x
  · left; subst hzx; simp
  · right
    rw [mem_dom, update_of_ne _ hzx] at hz
    rw [update_of_ne _ hzx, mem_img]
    exact ⟨z, mem_dom.mpr hz, rfl⟩

/-- Applying a substitution to a term. -/
abbrev applyTerm (θ : Subst L Var) (t : L.Term Var) : L.Term Var :=
  t.subst θ

theorem applyTerm_comp (θ₁ θ₂ : Subst L Var) (t : L.Term Var) :
    (θ₁.comp θ₂).applyTerm t = θ₂.applyTerm (θ₁.applyTerm t) := by
  simp only [applyTerm, Term.subst_subst]
  rfl

@[simp]
theorem applyTerm_id (t : L.Term Var) : (Subst.id (L := L) (Var := Var)).applyTerm t = t :=
  Term.subst_var t

/-- Simultaneous update along a list of variable-to-variable pairs. -/
def updateVars [DecidableEq Var] (θ : Subst L Var) : List (Var × Var) → Subst L Var
  | [] => θ
  | (x, y) :: rest => (θ.updateVar x y).updateVars rest

theorem updateVars_apply_not_mem [DecidableEq Var] (θ : Subst L Var)
    (ps : List (Var × Var)) {z : Var} (hz : z ∉ ps.map Prod.fst) :
    θ.updateVars ps z = θ z := by
  induction ps generalizing θ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    rw [updateVars, ih _ hz.2, update_of_ne _ hz.1]

theorem updateVars_apply_mem [DecidableEq Var] (θ : Subst L Var)
    {ps : List (Var × Var)} (hnd : (ps.map Prod.fst).Nodup) {x y : Var}
    (hmem : (x, y) ∈ ps) : θ.updateVars ps x = .var y := by
  induction ps generalizing θ with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨x', y'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      rw [updateVars, updateVars_apply_not_mem _ _ hnd.1, update_self]
    · exact ih _ hnd.2 hmem'

end Subst

section PSClosure

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]

/-- Partial-substitution closure $\mathcal{C}_{ps}(\Theta, X)$ (Definition in Section 3.2):
the smallest set of substitutions containing $\Theta$ closed under variable updates
$\theta[x \to y]$ for $x, y \in X$ and substitution composition $\theta_1 \theta_2$. -/
inductive PSClosure (Θ : Set (Subst L Var)) (X : Finset Var) : Subst L Var → Prop
  | base {θ : Subst L Var} : θ ∈ Θ → PSClosure Θ X θ
  | update {θ : Subst L Var} {x y : Var} :
      PSClosure Θ X θ → x ∈ X → y ∈ X → PSClosure Θ X (θ.updateVar x y)
  | comp {θ₁ θ₂ : Subst L Var} :
      PSClosure Θ X θ₁ → PSClosure Θ X θ₂ → PSClosure Θ X (θ₁.comp θ₂)

theorem psClosure_mono {Θ₁ Θ₂ : Set (Subst L Var)} {X₁ X₂ : Finset Var}
    (hΘ : Θ₁ ⊆ Θ₂) (hX : X₁ ⊆ X₂) {θ : Subst L Var}
    (h : PSClosure Θ₁ X₁ θ) : PSClosure Θ₂ X₂ θ := by
  induction h with
  | base hθ => exact .base (hΘ hθ)
  | update _ hx hy ih => exact .update ih (hX hx) (hX hy)
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂

theorem psClosure_idem {Θ : Set (Subst L Var)} {X : Finset Var}
    {Θ' : Set (Subst L Var)} {X' : Finset Var}
    (hΘ' : ∀ θ ∈ Θ', PSClosure Θ X θ) (hX' : X' ⊆ X)
    {θ : Subst L Var} (h : PSClosure Θ' X' θ) : PSClosure Θ X θ := by
  induction h with
  | base hθ => exact hΘ' _ hθ
  | update _ hx hy ih => exact .update ih (hX' hx) (hX' hy)
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂

theorem psClosure_updateVars {Θ : Set (Subst L Var)} {X : Finset Var}
    {θ : Subst L Var} (hθ : PSClosure Θ X θ) {ps : List (Var × Var)}
    (hps : ∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ X) : PSClosure Θ X (θ.updateVars ps) := by
  induction ps generalizing θ with
  | nil => exact hθ
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    have hxy := hps (x, y) (by simp)
    exact ih (hθ.update hxy.1 hxy.2) (fun q hq => hps q (by simp [hq]))

/-- Lemma 3 (`lemm: psc atomic and finite`), Part 1:
Every substitution in `PSClosure Θ X` is atomic whenever every substitution in `Θ` is atomic. -/
theorem psClosure_isAtomic {Θ : Set (Subst L Var)} {X : Finset Var}
    (hΘ : ∀ θ ∈ Θ, θ.IsAtomic) {θ : Subst L Var} (h : PSClosure Θ X θ) :
    θ.IsAtomic := by
  induction h with
  | base hθ => exact hΘ _ hθ
  | update _ _ _ ih => exact Subst.isAtomic_update ih _ (termIsAtomic_var _)
  | comp _ _ ih₁ ih₂ => exact Subst.isAtomic_comp ih₁ ih₂

/-- Domain bound for elements of `PSClosure Θ X`. -/
theorem psClosure_dom_subset {Θ : Finset (Subst L Var)} {X : Finset Var}
    {θ : Subst L Var} (h : PSClosure (Θ : Set (Subst L Var)) X θ) :
    θ.dom ⊆ (Θ.biUnion Subst.dom) ∪ X := by
  induction h with
  | base hθ =>
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hθ, hx⟩)
  | update _ hx _ ih =>
    intro z hz
    rcases Subst.mem_dom_update hz with rfl | hz'
    · exact Finset.mem_union_right _ hx
    · exact ih hz'
  | comp _ _ ih₁ ih₂ =>
    intro z hz
    rcases Subst.mem_dom_comp hz with h₁ | h₂
    · exact ih₁ h₁
    · exact ih₂ h₂

/-- Image bound for elements of `PSClosure Θ X` when `Θ` is a finite set of atomic substitutions. -/
theorem psClosure_mem_img {Θ : Finset (Subst L Var)} {X : Finset Var}
    (hΘ : ∀ θ ∈ Θ, θ.IsAtomic) {θ : Subst L Var}
    (h : PSClosure (Θ : Set (Subst L Var)) X θ) {t : L.Term Var} (ht : t ∈ θ.img) :
    (∃ σ ∈ Θ, t ∈ σ.img) ∨ (∃ y ∈ X, t = .var y) := by
  induction h generalizing t with
  | base hθ => exact Or.inl ⟨_, hθ, ht⟩
  | update _ _ hy ih =>
    rcases Subst.mem_img_updateVar ht with rfl | ht'
    · exact Or.inr ⟨_, hy, rfl⟩
    · exact ih ht'
  | comp h₁ _ ih₁ ih₂ =>
    have hat₁ := psClosure_isAtomic (fun θ hθ => hΘ θ hθ) h₁
    rcases Subst.mem_img_comp hat₁ ht with ht₁ | ht₂
    · exact ih₁ ht₁
    · exact ih₂ ht₂

/-- Lemma 3 (`lemm: psc atomic and finite`), Part 2:
When `Θ` is a finite set of atomic substitutions and `X` is a finite set of variables,
`PSClosure Θ X` is finite. -/
theorem psClosure_finite {Θ : Set (Subst L Var)} {X : Finset Var}
    (hΘfin : Θ.Finite) (hΘ : ∀ θ ∈ Θ, θ.IsAtomic) :
    {θ : Subst L Var | PSClosure Θ X θ}.Finite := by
  classical
  let Θf : Finset (Subst L Var) := hΘfin.toFinset
  have hΘeq : (Θf : Set (Subst L Var)) = Θ := hΘfin.coe_toFinset
  have hΘf : ∀ θ ∈ Θf, θ.IsAtomic := fun θ hθ => hΘ θ (by simpa [Θf] using hθ)
  let D : Finset Var := (Θf.biUnion Subst.dom) ∪ X
  let R : Finset (L.Term Var) := (Θf.biUnion Subst.img) ∪ (D.image Term.var)
  -- Inject `{θ | PSClosure Θ X θ}` into the finite function space `D → R`.
  have hmem : ∀ θ, PSClosure Θ X θ → ∀ x : D, θ x.1 ∈ R := by
    intro θ hθ x
    have hθ' : PSClosure (Θf : Set (Subst L Var)) X θ := by rwa [hΘeq]
    by_cases hdom : x.1 ∈ θ.dom
    · have himg : θ x.1 ∈ θ.img := Subst.mem_img.mpr ⟨x.1, hdom, rfl⟩
      rcases psClosure_mem_img hΘf hθ' himg with ⟨σ, hσ, hmemσ⟩ | ⟨y, hyX, heq⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨σ, hσ, hmemσ⟩)
      · rw [heq]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hyX))
    · rw [Subst.apply_eq_var_of_not_mem_dom hdom]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.2)
  let φ : {θ : Subst L Var // PSClosure Θ X θ} → (D → R) :=
    fun ⟨θ, hθ⟩ x => ⟨θ x.1, hmem θ hθ x⟩
  have hinj : Function.Injective φ := by
    rintro ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩ heq
    apply Subtype.ext
    ext x
    change θ₁ x = θ₂ x
    by_cases hx : x ∈ D
    · exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
    · have h₁' : PSClosure (Θf : Set (Subst L Var)) X θ₁ := by rwa [hΘeq]
      have h₂' : PSClosure (Θf : Set (Subst L Var)) X θ₂ := by rwa [hΘeq]
      have hd₁ : x ∉ θ₁.dom := fun h => hx (psClosure_dom_subset h₁' h)
      have hd₂ : x ∉ θ₂.dom := fun h => hx (psClosure_dom_subset h₂' h)
      rw [Subst.apply_eq_var_of_not_mem_dom hd₁, Subst.apply_eq_var_of_not_mem_dom hd₂]
  have : Finite {θ : Subst L Var // PSClosure Θ X θ} := Finite.of_injective φ hinj
  exact Set.toFinite _

/-- If `Θ` is nonempty, `PSClosure Θ X` contains a substitution that fixes every variable in `X`. -/
theorem exists_psClosure_id_on {Θ : Set (Subst L Var)} {X : Finset Var}
    (hΘ : Θ.Nonempty) :
    ∃ θ : Subst L Var, PSClosure Θ X θ ∧ ∀ x ∈ X, θ x = .var x := by
  rcases hΘ with ⟨θ₀, hθ₀⟩
  let ps : List (Var × Var) := X.toList.map fun x => (x, x)
  refine ⟨θ₀.updateVars ps, ?_, ?_⟩
  · apply psClosure_updateVars (.base hθ₀)
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hx' : x ∈ X := Finset.mem_toList.mp hx
    exact ⟨hx', hx'⟩
  · intro x hx
    have hnd : (ps.map Prod.fst).Nodup := by
      have : ps.map Prod.fst = X.toList := by simp [ps, List.map_map, Function.comp_def]
      rw [this]
      exact X.nodup_toList
    have hmem : (x, x) ∈ ps := List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩
    exact Subst.updateVars_apply_mem θ₀ hnd hmem

/-- Counterexample showing that `PSClosure ∅ X` is empty (relevant to the edge case in Lemma 5
when a proof already contains no substitution rules). -/
theorem psClosure_empty_eq_empty (X : Finset Var) (θ : Subst L Var) :
    ¬ PSClosure (∅ : Set (Subst L Var)) X θ := by
  intro h
  induction h with
  | base hθ => exact hθ
  | update _ _ _ ih => exact ih
  | comp _ _ ih₁ _ => exact ih₁

/-- Core counting lemma for atomic fresh-variable renaming (used in Lemma 4 for `CLKID^ω` and
`CSL^ω`): given an atomic substitution `θ`, a conclusion variable set `A`, and a premise variable
set `B` disjoint from `A`, letting `X = A ∪ B` and `V = A.biUnion (fun x => (θ x).varFinset)`,
there exists `θ' ∈ PSClosure {θ} X` that agrees with `θ` on `A`, maps `B` injectively to variables
in `X \ V`, and therefore keeps all substituted variables inside `V ∪ X`. -/
theorem exists_atomic_fresh_rename {θ : Subst L Var} (hθ : θ.IsAtomic)
    (A B : Finset Var) (hdisj : Disjoint A B) :
    ∃ θ' : Subst L Var,
      PSClosure {θ} (A ∪ B) θ' ∧
      (∀ x ∈ A, θ' x = θ x) ∧
      (∃ f : Var → Var,
        (∀ x ∈ B, θ' x = .var (f x)) ∧
        (∀ x ∈ B, f x ∈ (A ∪ B) \ (A.biUnion fun a => (θ a).varFinset)) ∧
        Set.InjOn f B) := by
  let X : Finset Var := A ∪ B
  let V : Finset Var := A.biUnion fun a => (θ a).varFinset
  have hVcard : V.card ≤ A.card := by
    calc V.card
        ≤ ∑ a ∈ A, (θ a).varFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, 1 := Finset.sum_le_sum fun a _ => card_varFinset_le_one_of_termIsAtomic (hθ a)
      _ = A.card := by simp
  have hXcard : X.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hdiff_card : B.card ≤ (X \ V).card := by
    have h1 : X.card ≤ (X \ V).card + V.card := by
      have : X ⊆ (X \ V) ∪ V := by
        intro x hx
        by_cases hv : x ∈ V
        · exact Finset.mem_union_right _ hv
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hv⟩)
      calc X.card ≤ ((X \ V) ∪ V).card := Finset.card_le_card this
        _ ≤ (X \ V).card + V.card := Finset.card_union_le _ _
    omega
  -- Choose `B.card` distinct elements from `X \ V` via `Finset.exists_subset_card_eq`.
  rcases Finset.exists_subset_card_eq hdiff_card with ⟨T, hTsub, hTcard⟩
  have hBlist : B.toList.length = T.toList.length := by
    rw [Finset.length_toList, Finset.length_toList, hTcard]
  let ps : List (Var × Var) := B.toList.zip T.toList
  have hps_fst : ps.map Prod.fst = B.toList := by
    simp [ps, List.map_fst_zip (le_of_eq hBlist)]
  have hps_snd : ps.map Prod.snd = T.toList := by
    simp [ps, List.map_snd_zip (le_of_eq hBlist.symm)]
  have hnd_fst : (ps.map Prod.fst).Nodup := by rw [hps_fst]; exact B.nodup_toList
  have hnd_snd : (ps.map Prod.snd).Nodup := by rw [hps_snd]; exact T.nodup_toList
  let θ' : Subst L Var := θ.updateVars ps
  have hps_mem_X : ∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ X := by
    intro p hp
    have h1 : p.1 ∈ B := by
      have : p.1 ∈ ps.map Prod.fst := List.mem_map_of_mem hp
      rw [hps_fst] at this
      exact Finset.mem_toList.mp this
    have h2 : p.2 ∈ T := by
      have : p.2 ∈ ps.map Prod.snd := List.mem_map_of_mem hp
      rw [hps_snd] at this
      exact Finset.mem_toList.mp this
    exact ⟨Finset.mem_union_right _ h1, (Finset.mem_sdiff.mp (hTsub h2)).1⟩
  have hθ'_psc : PSClosure {θ} X θ' :=
    psClosure_updateVars (.base rfl) hps_mem_X
  have hθ'_A : ∀ x ∈ A, θ' x = θ x := by
    intro x hx
    apply Subst.updateVars_apply_not_mem
    rw [hps_fst]
    intro hmem
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_toList.mp hmem)
  -- Define `f : Var → Var` reading off the unique partner in `ps`.
  have hex : ∀ x ∈ B, ∃ y, (x, y) ∈ ps := by
    intro x hx
    have hx' : x ∈ ps.map Prod.fst := by rw [hps_fst]; exact Finset.mem_toList.mpr hx
    rcases List.mem_map.mp hx' with ⟨⟨x', y⟩, hmem, rfl⟩
    exact ⟨y, hmem⟩
  let f : Var → Var := fun x =>
    if hx : x ∈ B then Classical.choose (hex x hx) else x
  have hf_mem : ∀ x ∈ B, (x, f x) ∈ ps := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
    exact Classical.choose_spec (hex x hx)
  refine ⟨θ', hθ'_psc, hθ'_A, f, ?_, ?_, ?_⟩
  · intro x hx
    exact Subst.updateVars_apply_mem θ hnd_fst (hf_mem x hx)
  · intro x hx
    have h2 : f x ∈ T := by
      have : f x ∈ ps.map Prod.snd := List.mem_map.mpr ⟨(x, f x), hf_mem x hx, rfl⟩
      rw [hps_snd] at this
      exact Finset.mem_toList.mp this
    exact hTsub h2
  · intro x₁ hx₁ x₂ hx₂ hfeq
    have hm₁ : (x₁, f x₁) ∈ ps := hf_mem x₁ hx₁
    have hm₂ : (x₂, f x₁) ∈ ps := hfeq ▸ hf_mem x₂ hx₂
    rcases List.mem_iff_getElem.mp hm₁ with ⟨i₁, hi₁, hget₁⟩
    rcases List.mem_iff_getElem.mp hm₂ with ⟨i₂, hi₂, hget₂⟩
    have hi : i₁ = i₂ := by
      have hnd' := List.nodup_iff_injective_getElem.mp hnd_snd
      have hlen : (ps.map Prod.snd).length = ps.length := List.length_map _
      have heq_snd :
          (ps.map Prod.snd)[(⟨i₁, by omega⟩ : Fin (ps.map Prod.snd).length)] =
          (ps.map Prod.snd)[(⟨i₂, by omega⟩ : Fin (ps.map Prod.snd).length)] := by
        simp [hget₁, hget₂]
      exact Fin.val_eq_of_eq (hnd' heq_snd)
    subst hi
    have hpair : (x₁, f x₁) = (x₂, f x₁) := hget₁.symm.trans hget₂
    exact (Prod.mk.inj hpair).1

/-- Core lemma for non-fresh-variable rules in Lemma 4: overwriting `θ` to the identity on
`B = FV(premise) \ FV(conclusion)` keeps `θ' ∈ PSClosure {θ} (A ∪ B)` while agreeing with `θ` on
`A` and fixing every variable in `B`. -/
theorem exists_atomic_id_on_extra (θ : Subst L Var) (A B : Finset Var)
    (hdisj : Disjoint A B) :
    ∃ θ' : Subst L Var,
      PSClosure {θ} (A ∪ B) θ' ∧
      (∀ x ∈ A, θ' x = θ x) ∧
      (∀ x ∈ B, θ' x = .var x) := by
  let ps : List (Var × Var) := B.toList.map fun x => (x, x)
  have hps_fst : ps.map Prod.fst = B.toList := by
    simp [ps, List.map_map, Function.comp_def]
  refine ⟨θ.updateVars ps, ?_, ?_, ?_⟩
  · apply psClosure_updateVars (.base rfl)
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hx' : x ∈ A ∪ B := Finset.mem_union_right _ (Finset.mem_toList.mp hx)
    exact ⟨hx', hx'⟩
  · intro x hx
    apply Subst.updateVars_apply_not_mem
    rw [hps_fst]
    intro hmem
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_toList.mp hmem)
  · intro x hx
    have hnd : (ps.map Prod.fst).Nodup := by rw [hps_fst]; exact B.nodup_toList
    have hmem : (x, x) ∈ ps := List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩
    exact Subst.updateVars_apply_mem θ hnd hmem

end PSClosure

section CompositeInfiniteRemark

/-- Unary function language with a single unary function symbol `f`. -/
@[expose]
def unaryFuncLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- `n`-fold application of the unary function symbol `f` to variable `0`. -/
def iterUnary (n : ℕ) : unaryFuncLang.Term ℕ :=
  match n with
  | 0 => .var 0
  | n + 1 => .func (l := 1) () ![iterUnary n]

private theorem iterUnary_subst_step (θ : Subst unaryFuncLang ℕ)
    (hθ : θ 0 = .func (l := 1) () ![.var 0]) (n : ℕ) :
    (iterUnary n).subst θ = iterUnary (n + 1) := by
  induction n with
  | zero => exact hθ
  | succ n ih =>
    simp only [iterUnary, Term.subst]
    congr 1
    funext i
    fin_cases i
    exact ih

private def unaryDepth : unaryFuncLang.Term ℕ → ℕ
  | .var _ => 0
  | .func (l := 1) _ ts => unaryDepth (ts 0) + 1
  | .func (l := 0) c _ => Empty.elim c
  | .func (l := _ + 2) c _ => Empty.elim c

private theorem unaryDepth_iterUnary (n : ℕ) : unaryDepth (iterUnary n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem iterUnary_injective : Function.Injective iterUnary := by
  intro m n h
  have := congrArg unaryDepth h
  rwa [unaryDepth_iterUnary, unaryDepth_iterUnary] at this

/-- Remark after Lemma 3 (main.tex:618-621): when `Θ` contains a composite substitution
`θ = [0 ↦ f(0)]`, the partial-substitution closure `PSClosure {θ} {0}` is infinite. -/
theorem psClosure_infinite_of_composite :
    ∃ (θ : Subst unaryFuncLang ℕ),
      θ.IsComposite ∧
      {σ : Subst unaryFuncLang ℕ | PSClosure {θ} {0} σ}.Infinite := by
  let θ : Subst unaryFuncLang ℕ := Subst.single 0 (.func (l := 1) () ![.var 0])
  have hθ0 : θ 0 = .func (l := 1) () ![.var 0] := Subst.update_self _ _ _
  have hcomp : θ.IsComposite := by
    intro hat
    have h0 := hat 0
    rw [hθ0] at h0
    exact h0
  let iterSubst : ℕ → Subst unaryFuncLang ℕ :=
    Nat.rec θ (fun _ σ => σ.comp θ)
  have hpsc : ∀ n, PSClosure {θ} {0} (iterSubst n) := by
    intro n
    induction n with
    | zero => exact .base rfl
    | succ n ih => exact .comp ih (.base rfl)
  have heval : ∀ n, iterSubst n 0 = iterUnary (n + 1) := by
    intro n
    induction n with
    | zero => exact hθ0
    | succ n ih =>
      change (iterSubst n 0).subst θ = iterUnary (n + 2)
      rw [ih, iterUnary_subst_step θ hθ0 (n + 1)]
  refine ⟨θ, hcomp, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := iterSubst) ?_ hpsc
  intro m n hmn
  have hval : iterUnary (m + 1) = iterUnary (n + 1) := by
    rw [← heval m, ← heval n, hmn]
  exact Nat.succ.inj (iterUnary_injective hval)

end CompositeInfiniteRemark

end Papers.arxiv_2510_14749
