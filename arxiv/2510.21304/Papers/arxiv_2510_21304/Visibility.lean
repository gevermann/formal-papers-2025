module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2510_21304.Executions

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Push

/-!
# Visibility Formulas and Relation Expressions

This module formalizes primitive relations, regular relation expressions, generalized and basic
visibility formulas, exact simple-formula unfolding, suffixes, subsumption, and finiteness of
fixed-length simple formulas from Sections 4.1, 6, and 7.1 of Attiya, Enea, and Román-Calvo,
*Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`).

## Main definitions

- `BaseRel`, `RelExpr`: primitive relations (`so`, `wr`, `rb`, `ar`) and regular relation
  expressions (`id`, union, composition, `?`, `+`, `*`).
- `VisibilityFormula`: generalized visibility formulas with relation path `rels`, `xConflict`
  (`conflict_x(E_x)` with `0 ∈ E_x`), and `anyConflicts` (`conflict(E)`), specializing to basic
  visibility formulas when `xConflict = {0}` and `anyConflicts = ∅`.
- `VisibilityFormula.unfoldSimple`, `VisibilityFormula.lastArIdx`, `VisibilityFormula.suffix`,
  `VisibilityFormula.Subsumes`, `VisibilityFormula.arFreeSuffixIndices`.

## Main results

- `RelExpr.eval_iff_exists_word`, `VisibilityFormula.holds_iff_exists_unfoldSimple`: exact
  decomposition of composite visibility formulas into simple visibility formulas.
- `VisibilityFormula.holds_sub_rb_transGen_of_arFree`: arbitration-free formulas imply `rb⁺`.
- `VisibilityFormula.holds_of_subsumes`, `VisibilityFormula.suffix_holds_of_holdsAt`.
- `VisibilityFormula.finite_simple_of_len`: there are finitely many simple visibility formulas of
  any fixed length `n`.
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

/-- Primitive binary relations over events in an abstract execution: session order `so`,
write-read `wr`, receive-before `rb`, and arbitration order `ar`. -/
inductive BaseRel where
  /-- Session order (same-replica order, plus `init` before all other events). -/
  | so
  /-- Write-read dependency across some object. -/
  | wr
  /-- Receive-before relation abstracting inter-replica communication. -/
  | rb
  /-- Strict total arbitration order over all events. -/
  | ar
  deriving DecidableEq, Repr

instance : Fintype BaseRel where
  elems := {.so, .wr, .rb, .ar}
  complete := fun x ↦ by cases x <;> simp

namespace BaseRel

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Evaluate a primitive relation in an abstract execution `ξ`. -/
def eval (ξ : AbstractExecution Id Rep Op Obj Val) :
    BaseRel → Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  | .so => ξ.so
  | .wr => ξ.wrRel
  | .rb => ξ.rb
  | .ar => ξ.ar

@[simp]
theorem eval_so (ξ : AbstractExecution Id Rep Op Obj Val) (a b : Event Id Rep Op Obj Val) :
    BaseRel.so.eval ξ a b ↔ ξ.so a b := by rfl

@[simp]
theorem eval_wr (ξ : AbstractExecution Id Rep Op Obj Val) (a b : Event Id Rep Op Obj Val) :
    BaseRel.wr.eval ξ a b ↔ ξ.wrRel a b := by rfl

@[simp]
theorem eval_rb (ξ : AbstractExecution Id Rep Op Obj Val) (a b : Event Id Rep Op Obj Val) :
    BaseRel.rb.eval ξ a b ↔ ξ.rb a b := by rfl

@[simp]
theorem eval_ar (ξ : AbstractExecution Id Rep Op Obj Val) (a b : Event Id Rep Op Obj Val) :
    BaseRel.ar.eval ξ a b ↔ ξ.ar a b := by rfl

/-- Partial order of strength among primitive relations: `so ≤ rb ≤ ar` and `wr ≤ rb ≤ ar`. -/
def Le : BaseRel → BaseRel → Prop
  | .so, .so | .so, .rb | .so, .ar => True
  | .wr, .wr | .wr, .rb | .wr, .ar => True
  | .rb, .rb | .rb, .ar => True
  | .ar, .ar => True
  | _, _ => False

/-- Reflexivity of `BaseRel.Le`. -/
theorem le_refl (r : BaseRel) : r.Le r := by cases r <;> trivial

/-- Every primitive relation is contained in `ar`. -/
theorem eval_sub_ar {ξ : AbstractExecution Id Rep Op Obj Val} {r : BaseRel}
    {a b : Event Id Rep Op Obj Val} (h : r.eval ξ a b) : ξ.ar a b := by
  cases r with
  | so => exact ξ.so_sub_ar h
  | wr =>
    rw [eval_wr, History.wrRel_iff] at h
    obtain ⟨x, hx⟩ := h
    exact ξ.wr_sub_ar hx
  | rb => exact ξ.rb_sub_ar a b h
  | ar => exact h

/-- Every non-arbitration primitive relation is contained in `rb`. -/
theorem eval_sub_rb_of_ne_ar {ξ : AbstractExecution Id Rep Op Obj Val} {r : BaseRel}
    (hne : r ≠ .ar) {a b : Event Id Rep Op Obj Val} (h : r.eval ξ a b) : ξ.rb a b := by
  cases r with
  | so => exact ξ.so_sub_rb a b h
  | wr =>
    rw [eval_wr, History.wrRel_iff] at h
    obtain ⟨x, hx⟩ := h
    exact ξ.wr_sub_rb x a b hx
  | rb => exact h
  | ar => exact (hne rfl).elim

/-- Monotonicity of primitive relation evaluation under `BaseRel.Le`. -/
theorem eval_mono {ξ : AbstractExecution Id Rep Op Obj Val} {r₁ r₂ : BaseRel}
    (hle : r₁.Le r₂) {a b : Event Id Rep Op Obj Val} (h : r₁.eval ξ a b) : r₂.eval ξ a b := by
  cases r₁ with
  | so =>
    cases r₂ with
    | so => exact h
    | wr => exact hle.elim
    | rb => exact ξ.so_sub_rb a b h
    | ar => exact ξ.so_sub_ar h
  | wr =>
    cases r₂ with
    | so => exact hle.elim
    | wr => exact h
    | rb =>
      rw [eval_wr, History.wrRel_iff] at h
      obtain ⟨x, hx⟩ := h
      exact ξ.wr_sub_rb x a b hx
    | ar =>
      rw [eval_wr, History.wrRel_iff] at h
      obtain ⟨x, hx⟩ := h
      exact ξ.wr_sub_ar hx
  | rb =>
    cases r₂ with
    | so => exact hle.elim
    | wr => exact hle.elim
    | rb => exact h
    | ar => exact ξ.rb_sub_ar a b h
  | ar =>
    cases r₂ with
    | so => exact hle.elim
    | wr => exact hle.elim
    | rb => exact hle.elim
    | ar => exact h

/-- Primitive relations hold only between events present in `ξ.events`. -/
theorem eval_domain {ξ : AbstractExecution Id Rep Op Obj Val} {r : BaseRel}
    {a b : Event Id Rep Op Obj Val} (h : r.eval ξ a b) : a ∈ ξ.events ∧ b ∈ ξ.events :=
  ξ.ar_domain a b (eval_sub_ar h)

end BaseRel

/-- Composite relation expressions generated by the grammar of Section 4.1:
`Rel ::= id | so | wr | rb | ar | Rel ∪ Rel | Rel ; Rel | Rel^? | Rel^+ | Rel^*`. -/
inductive RelExpr where
  /-- Identity relation restricted to events in the execution. -/
  | id
  /-- Primitive relation (`so`, `wr`, `rb`, or `ar`). -/
  | base (r : BaseRel)
  /-- Union of two relation expressions. -/
  | union (r₁ r₂ : RelExpr)
  /-- Relational composition `r₁ ; r₂`. -/
  | comp (r₁ r₂ : RelExpr)
  /-- Reflexive closure `r^? = id ∪ r`. -/
  | opt (r : RelExpr)
  /-- Transitive closure `r^+`. -/
  | trans (r : RelExpr)
  /-- Reflexive-transitive closure `r^*`. -/
  | reflTrans (r : RelExpr)
  deriving DecidableEq, Repr

namespace RelExpr

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Evaluate a relation expression in an abstract execution `ξ`. -/
def eval (ξ : AbstractExecution Id Rep Op Obj Val) :
    RelExpr → Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  | .id, a, b => a = b ∧ a ∈ ξ.events
  | .base r, a, b => r.eval ξ a b
  | .union r₁ r₂, a, b => r₁.eval ξ a b ∨ r₂.eval ξ a b
  | .comp r₁ r₂, a, b => ∃ c, r₁.eval ξ a c ∧ r₂.eval ξ c b
  | .opt r, a, b => (a = b ∧ a ∈ ξ.events) ∨ r.eval ξ a b
  | .trans r, a, b => Relation.TransGen (r.eval ξ) a b
  | .reflTrans r, a, b => (a = b ∧ a ∈ ξ.events) ∨ Relation.TransGen (r.eval ξ) a b

@[simp]
theorem eval_base (ξ : AbstractExecution Id Rep Op Obj Val) (r : BaseRel)
    (a b : Event Id Rep Op Obj Val) : (RelExpr.base r).eval ξ a b ↔ r.eval ξ a b := by rfl

theorem eval_id_iff (ξ : AbstractExecution Id Rep Op Obj Val)
    (a b : Event Id Rep Op Obj Val) :
    RelExpr.id.eval ξ a b ↔ a = b ∧ a ∈ ξ.events := by rfl

theorem eval_union_iff (ξ : AbstractExecution Id Rep Op Obj Val) (r₁ r₂ : RelExpr)
    (a b : Event Id Rep Op Obj Val) :
    (RelExpr.union r₁ r₂).eval ξ a b ↔ r₁.eval ξ a b ∨ r₂.eval ξ a b := by rfl

theorem eval_comp_iff (ξ : AbstractExecution Id Rep Op Obj Val) (r₁ r₂ : RelExpr)
    (a b : Event Id Rep Op Obj Val) :
    (RelExpr.comp r₁ r₂).eval ξ a b ↔ ∃ c, r₁.eval ξ a c ∧ r₂.eval ξ c b := by rfl

theorem eval_opt_iff (ξ : AbstractExecution Id Rep Op Obj Val) (r : RelExpr)
    (a b : Event Id Rep Op Obj Val) :
    (RelExpr.opt r).eval ξ a b ↔ (a = b ∧ a ∈ ξ.events) ∨ r.eval ξ a b := by rfl

theorem eval_trans_iff (ξ : AbstractExecution Id Rep Op Obj Val) (r : RelExpr)
    (a b : Event Id Rep Op Obj Val) :
    (RelExpr.trans r).eval ξ a b ↔ Relation.TransGen (r.eval ξ) a b := by rfl

theorem eval_reflTrans_iff (ξ : AbstractExecution Id Rep Op Obj Val) (r : RelExpr)
    (a b : Event Id Rep Op Obj Val) :
    (RelExpr.reflTrans r).eval ξ a b ↔
      (a = b ∧ a ∈ ξ.events) ∨ Relation.TransGen (r.eval ξ) a b := by rfl

/-- Evaluate a finite sequence (word) of primitive relations by sequential composition. -/
def evalWord (ξ : AbstractExecution Id Rep Op Obj Val) :
    List BaseRel → Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  | [], a, b => a = b ∧ a ∈ ξ.events
  | r :: rs, a, b => ∃ c, r.eval ξ a c ∧ evalWord ξ rs c b

/-- Language of primitive-relation words generated by unfolding a `RelExpr`. -/
def words : RelExpr → Set (List BaseRel)
  | .id => {[]}
  | .base r => {[r]}
  | .union r₁ r₂ => r₁.words ∪ r₂.words
  | .comp r₁ r₂ => { w | ∃ w₁ ∈ r₁.words, ∃ w₂ ∈ r₂.words, w = w₁ ++ w₂ }
  | .opt r => {[]} ∪ r.words
  | .trans r => { w | ∃ l : List (List BaseRel), l ≠ [] ∧ (∀ u ∈ l, u ∈ r.words) ∧ w = l.flatten }
  | .reflTrans r => { w | ∃ l : List (List BaseRel), (∀ u ∈ l, u ∈ r.words) ∧ w = l.flatten }

/-- The empty word is never generated by a primitive relation `RelExpr.base r`. -/
theorem nil_not_mem_words_base (r : BaseRel) : [] ∉ (RelExpr.base r).words := by
  simp [words]

/-- If neither `r₁` nor `r₂` generates `[]`, then `r₁ ∪ r₂` does not generate `[]`. -/
theorem nil_not_mem_words_union {r₁ r₂ : RelExpr} (h₁ : [] ∉ r₁.words) (h₂ : [] ∉ r₂.words) :
    [] ∉ (RelExpr.union r₁ r₂).words := by
  intro h
  rcases h with h' | h'
  · exact h₁ h'
  · exact h₂ h'

/-- If `r₂` does not generate `[]`, then `r₁ ; r₂` does not generate `[]`. -/
theorem nil_not_mem_words_comp_right (r₁ : RelExpr) {r₂ : RelExpr} (h₂ : [] ∉ r₂.words) :
    [] ∉ (RelExpr.comp r₁ r₂).words := by
  rintro ⟨w₁, _, w₂, hw₂, hnil⟩
  have hw₂nil : w₂ = [] := (List.append_eq_nil_iff.mp hnil.symm).2
  exact h₂ (hw₂nil ▸ hw₂)

/-- If `r` does not generate `[]`, then `r⁺` does not generate `[]`. -/
theorem nil_not_mem_words_trans {r : RelExpr} (h : [] ∉ r.words) :
    [] ∉ (RelExpr.trans r).words := by
  rintro ⟨l, hlne, hlm, hflat⟩
  cases l with
  | nil => exact hlne rfl
  | cons u us =>
    have hunil : u = [] := (List.append_eq_nil_iff.mp hflat.symm).1
    exact h (hunil ▸ hlm u (by simp))

/-- Syntactic predicate indicating whether a relation expression uses `BaseRel.ar`. -/
def usesAr : RelExpr → Prop
  | .id => False
  | .base r => r = .ar
  | .union r₁ r₂ => r₁.usesAr ∨ r₂.usesAr
  | .comp r₁ r₂ => r₁.usesAr ∨ r₂.usesAr
  | .opt r => r.usesAr
  | .trans r => r.usesAr
  | .reflTrans r => r.usesAr

@[simp]
theorem usesAr_base (r : BaseRel) : (RelExpr.base r).usesAr ↔ r = .ar := by rfl

/-- `usesAr` on `union`. -/
theorem usesAr_union (r₁ r₂ : RelExpr) :
    (RelExpr.union r₁ r₂).usesAr ↔ r₁.usesAr ∨ r₂.usesAr := by rfl

/-- `usesAr` on `trans`. -/
theorem usesAr_trans (r : RelExpr) : (RelExpr.trans r).usesAr ↔ r.usesAr := by rfl

/-- Every relation expression evaluates only on events inside `ξ.events`. -/
theorem eval_domain {ξ : AbstractExecution Id Rep Op Obj Val} {r : RelExpr}
    {a b : Event Id Rep Op Obj Val} (h : r.eval ξ a b) : a ∈ ξ.events ∧ b ∈ ξ.events := by
  induction r generalizing a b with
  | id => rcases h with ⟨rfl, ha⟩; exact ⟨ha, ha⟩
  | base b' => exact BaseRel.eval_domain h
  | union r₁ r₂ ih₁ ih₂ =>
    rcases h with h₁ | h₂
    · exact ih₁ h₁
    · exact ih₂ h₂
  | comp r₁ r₂ ih₁ ih₂ =>
    rcases h with ⟨c, h₁, h₂⟩
    exact ⟨(ih₁ h₁).1, (ih₂ h₂).2⟩
  | opt r ih =>
    rcases h with ⟨rfl, ha⟩ | hr
    · exact ⟨ha, ha⟩
    · exact ih hr
  | trans r ih =>
    induction h with
    | single hr => exact ih hr
    | tail _ hr iha => exact ⟨iha.1, (ih hr).2⟩
  | reflTrans r ih =>
    rcases h with ⟨rfl, ha⟩ | ht
    · exact ⟨ha, ha⟩
    · induction ht with
      | single hr => exact ih hr
      | tail _ hr iha => exact ⟨iha.1, (ih hr).2⟩

/-- Word evaluation respects list concatenation. -/
theorem evalWord_append {ξ : AbstractExecution Id Rep Op Obj Val}
    {w₁ w₂ : List BaseRel} {a b : Event Id Rep Op Obj Val} :
    evalWord ξ (w₁ ++ w₂) a b ↔ ∃ c, evalWord ξ w₁ a c ∧ evalWord ξ w₂ c b := by
  induction w₁ generalizing a with
  | nil =>
    simp only [List.nil_append, evalWord]
    constructor
    · intro h
      have ha : a ∈ ξ.events := by
        cases w₂ with
        | nil => exact h.2
        | cons r rs =>
          obtain ⟨c, hr, _⟩ := h
          exact (BaseRel.eval_domain hr).1
      exact ⟨a, ⟨rfl, ha⟩, h⟩
    · rintro ⟨c, ⟨rfl, _⟩, h⟩
      exact h
  | cons r rs ih =>
    simp only [List.cons_append, evalWord]
    constructor
    · rintro ⟨c, hr, hrest⟩
      obtain ⟨d, h₁, h₂⟩ := ih.mp hrest
      exact ⟨d, ⟨c, hr, h₁⟩, h₂⟩
    · rintro ⟨d, ⟨c, hr, h₁⟩, h₂⟩
      exact ⟨c, hr, ih.mpr ⟨d, h₁, h₂⟩⟩

/-- Exact unfolding theorem: `r.eval ξ a b` holds iff `evalWord ξ w a b` holds for some word
`w ∈ r.words`. -/
theorem eval_iff_exists_word {ξ : AbstractExecution Id Rep Op Obj Val} {r : RelExpr}
    {a b : Event Id Rep Op Obj Val} :
    r.eval ξ a b ↔ ∃ w ∈ r.words, evalWord ξ w a b := by
  induction r generalizing a b with
  | id =>
    simp [eval, words, evalWord]
  | base br =>
    simp only [eval, words, Set.mem_singleton_iff, exists_eq_left, evalWord]
    constructor
    · intro h
      exact ⟨b, h, rfl, (BaseRel.eval_domain h).2⟩
    · rintro ⟨c, hc, rfl, _⟩
      exact hc
  | union r₁ r₂ ih₁ ih₂ =>
    simp only [eval, words, Set.mem_union, ih₁, ih₂]
    constructor
    · rintro (⟨w, hw, hev⟩ | ⟨w, hw, hev⟩)
      · exact ⟨w, Or.inl hw, hev⟩
      · exact ⟨w, Or.inr hw, hev⟩
    · rintro ⟨w, hw₁ | hw₂, hev⟩
      · exact Or.inl ⟨w, hw₁, hev⟩
      · exact Or.inr ⟨w, hw₂, hev⟩
  | comp r₁ r₂ ih₁ ih₂ =>
    simp only [eval, words, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, h₁, h₂⟩
      obtain ⟨w₁, hw₁, he₁⟩ := ih₁.mp h₁
      obtain ⟨w₂, hw₂, he₂⟩ := ih₂.mp h₂
      exact ⟨w₁ ++ w₂, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, evalWord_append.mpr ⟨c, he₁, he₂⟩⟩
    · rintro ⟨w, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, he⟩
      obtain ⟨c, he₁, he₂⟩ := evalWord_append.mp he
      exact ⟨c, ih₁.mpr ⟨w₁, hw₁, he₁⟩, ih₂.mpr ⟨w₂, hw₂, he₂⟩⟩
  | opt r ih =>
    simp only [eval, words, Set.mem_union, Set.mem_singleton_iff, ih]
    constructor
    · rintro (⟨rfl, ha⟩ | ⟨w, hw, he⟩)
      · exact ⟨[], Or.inl rfl, rfl, ha⟩
      · exact ⟨w, Or.inr hw, he⟩
    · rintro ⟨w, rfl | hw, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨w, hw, he⟩
  | trans r ih =>
    simp only [eval, words, Set.mem_ofPred_eq]
    constructor
    · intro h
      induction h with
      | single hr =>
        obtain ⟨w, hw, he⟩ := ih.mp hr
        refine ⟨w, ⟨[w], by simp, ?_, by simp⟩, he⟩
        intro u hu
        simp only [List.mem_singleton] at hu
        exact hu ▸ hw
      | tail _ hr iha =>
        obtain ⟨w₁, ⟨l, hlne, hlm, rfl⟩, he₁⟩ := iha
        obtain ⟨w₂, hw₂, he₂⟩ := ih.mp hr
        refine ⟨l.flatten ++ w₂, ⟨l ++ [w₂], by simp, ?_, by simp⟩,
          evalWord_append.mpr ⟨_, he₁, he₂⟩⟩
        intro u hu
        rcases List.mem_append.mp hu with hul | hur
        · exact hlm u hul
        · simp only [List.mem_singleton] at hur
          exact hur ▸ hw₂
    · rintro ⟨w, ⟨l, hlne, hlm, rfl⟩, he⟩
      induction l generalizing a with
      | nil => exact (hlne rfl).elim
      | cons u us ihs =>
        simp only [List.flatten_cons] at he
        obtain ⟨c, heu, heus⟩ := evalWord_append.mp he
        have hru : r.eval ξ a c := ih.mpr ⟨u, hlm u (by simp), heu⟩
        cases us with
        | nil =>
          simp only [List.flatten_nil, evalWord] at heus
          rcases heus with ⟨rfl, _⟩
          exact Relation.TransGen.single hru
        | cons v vs =>
          have htail := ihs (by simp) (fun x hx ↦ hlm x (List.mem_cons_of_mem u hx)) heus
          exact Relation.TransGen.head hru htail
  | reflTrans r ih =>
    simp only [eval, words, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨rfl, ha⟩ | ht)
      · exact ⟨[], ⟨[], by simp, rfl⟩, rfl, ha⟩
      · induction ht with
        | single hr =>
          obtain ⟨w, hw, he⟩ := ih.mp hr
          refine ⟨w, ⟨[w], ?_, by simp⟩, he⟩
          intro u hu
          simp only [List.mem_singleton] at hu
          exact hu ▸ hw
        | tail _ hr iha =>
          obtain ⟨w₁, ⟨l, hlm, rfl⟩, he₁⟩ := iha
          obtain ⟨w₂, hw₂, he₂⟩ := ih.mp hr
          refine ⟨l.flatten ++ w₂, ⟨l ++ [w₂], ?_, by simp⟩,
            evalWord_append.mpr ⟨_, he₁, he₂⟩⟩
          intro u hu
          rcases List.mem_append.mp hu with hul | hur
          · exact hlm u hul
          · simp only [List.mem_singleton] at hur
            exact hur ▸ hw₂
    · rintro ⟨w, ⟨l, hlm, rfl⟩, he⟩
      induction l generalizing a with
      | nil => exact Or.inl he
      | cons u us ihs =>
        simp only [List.flatten_cons] at he
        obtain ⟨c, heu, heus⟩ := evalWord_append.mp he
        have hru : r.eval ξ a c := ih.mpr ⟨u, hlm u (by simp), heu⟩
        rcases ihs (fun x hx ↦ hlm x (List.mem_cons_of_mem u hx)) heus with ⟨rfl, _⟩ | htail
        · exact Or.inr (Relation.TransGen.single hru)
        · exact Or.inr (Relation.TransGen.head hru htail)

/-- Any word unfolded from an arbitration-free relation expression does not contain `BaseRel.ar`. -/
theorem ar_not_mem_of_not_usesAr {r : RelExpr} (hn : ¬ r.usesAr) {w : List BaseRel}
    (hw : w ∈ r.words) : BaseRel.ar ∉ w := by
  induction r generalizing w with
  | id =>
    simp only [words, Set.mem_singleton_iff] at hw
    subst hw; simp
  | base b =>
    simp only [words, Set.mem_singleton_iff] at hw
    subst hw
    simp only [List.mem_singleton]
    exact fun h ↦ hn h.symm
  | union r₁ r₂ ih₁ ih₂ =>
    simp only [usesAr, not_or] at hn
    rcases hw with hw₁ | hw₂
    · exact ih₁ hn.1 hw₁
    · exact ih₂ hn.2 hw₂
  | comp r₁ r₂ ih₁ ih₂ =>
    simp only [usesAr, not_or] at hn
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    simp only [List.mem_append, not_or]
    exact ⟨ih₁ hn.1 hw₁, ih₂ hn.2 hw₂⟩
  | opt r ih =>
    rcases hw with rfl | hwr
    · simp
    · exact ih hn hwr
  | trans r ih =>
    rcases hw with ⟨l, _, hlm, rfl⟩
    simp only [List.mem_flatten, not_exists, not_and]
    intro u hu
    exact ih hn (hlm u hu)
  | reflTrans r ih =>
    rcases hw with ⟨l, hlm, rfl⟩
    simp only [List.mem_flatten, not_exists, not_and]
    intro u hu
    exact ih hn (hlm u hu)

/-- Evaluating any nonempty word of primitive relations implies `ξ.ar`. -/
theorem evalWord_sub_ar {ξ : AbstractExecution Id Rep Op Obj Val} {w : List BaseRel}
    (hne : w ≠ []) {a b : Event Id Rep Op Obj Val} (h : evalWord ξ w a b) : ξ.ar a b := by
  induction w generalizing a with
  | nil => exact (hne rfl).elim
  | cons r rs ih =>
    obtain ⟨c, hr, hrest⟩ := h
    have hac : ξ.ar a c := BaseRel.eval_sub_ar hr
    cases rs with
    | nil =>
      rcases hrest with ⟨rfl, _⟩
      exact hac
    | cons r' rs' =>
      exact ξ.ar_trans a c b hac (ih (by simp) hrest)

/-- Evaluating any nonempty word of non-arbitration primitive relations implies `rb⁺`. -/
theorem evalWord_sub_rb_transGen {ξ : AbstractExecution Id Rep Op Obj Val} {w : List BaseRel}
    (hne : w ≠ []) (hnar : BaseRel.ar ∉ w) {a b : Event Id Rep Op Obj Val}
    (h : evalWord ξ w a b) : Relation.TransGen ξ.rb a b := by
  induction w generalizing a with
  | nil => exact (hne rfl).elim
  | cons r rs ih =>
    obtain ⟨c, hr, hrest⟩ := h
    have hrne : r ≠ .ar := fun heq ↦ hnar (heq ▸ List.mem_cons_self)
    have hrb : ξ.rb a c := BaseRel.eval_sub_rb_of_ne_ar hrne hr
    cases rs with
    | nil =>
      rcases hrest with ⟨rfl, _⟩
      exact Relation.TransGen.single hrb
    | cons r' rs' =>
      have hnar' : BaseRel.ar ∉ r' :: rs' := fun hm ↦ hnar (List.mem_cons_of_mem r hm)
      exact Relation.TransGen.head hrb (ih (by simp) hnar' hrest)

/-- Any strict relation expression (`[] ∉ r.words`) evaluates inside `ξ.ar`. -/
theorem eval_sub_ar {ξ : AbstractExecution Id Rep Op Obj Val} {r : RelExpr}
    (hstrict : [] ∉ r.words) {a b : Event Id Rep Op Obj Val} (h : r.eval ξ a b) : ξ.ar a b := by
  obtain ⟨w, hw, he⟩ := eval_iff_exists_word.mp h
  exact evalWord_sub_ar (fun hnil ↦ hstrict (hnil ▸ hw)) he

end RelExpr

/-- A generalized visibility formula `v` (Section 7.1 of `arXiv:2510.21304`) with a nonempty list
of strict relation expressions `rels`, a distinguished `x`-conflict set `xConflict` containing `0`
(`conflict_x(E_x)`), and auxiliary conflict sets `anyConflicts` (`conflict(E)`).
Basic visibility formulas (Section 4.1) are the special case `xConflict = {0}` and
`anyConflicts = ∅`. -/
@[ext]
structure VisibilityFormula where
  /-- Nonempty sequence of relation expressions connecting `ε₀, ε₁, ..., εₙ`. -/
  rels : List RelExpr
  /-- Every visibility formula has positive path length (`n ≥ 1`). -/
  rels_ne_nil : rels ≠ []
  /-- Each step relation is strict (cannot evaluate via the empty path `[]`). -/
  step_strict : ∀ i : Fin rels.length, [] ∉ (rels[i]).words
  /-- Indices of events required to write the target object `x` (`conflict_x(E_x)`). -/
  xConflict : Finset (Fin (rels.length + 1))
  /-- Index `0` (`ε₀`) always writes `x`. -/
  zero_mem_xConflict : (0 : Fin (rels.length + 1)) ∈ xConflict
  /-- Additional object-existential conflict predicates `conflict(E)`. -/
  anyConflicts : Finset (Finset (Fin (rels.length + 1)))

namespace VisibilityFormula

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- The length `len(v)` of a visibility formula is the number of relation steps. -/
def len (v : VisibilityFormula) : ℕ := v.rels.length

/-- `v.len` equals `v.rels.length`. -/
@[simp]
theorem len_eq (v : VisibilityFormula) : v.len = v.rels.length := by rfl

/-- Every visibility formula has positive length. -/
theorem len_pos (v : VisibilityFormula) : 0 < v.len := List.length_pos_iff.mpr v.rels_ne_nil

/-- A visibility formula is *basic* (Section 4.1) if its write constraints are solely
`ε₀ writes x` (`xConflict = {0}` and `anyConflicts = ∅`). -/
def IsBasic (v : VisibilityFormula) : Prop :=
  v.xConflict = {0} ∧ v.anyConflicts = ∅

/-- Characterization of `VisibilityFormula.IsBasic`. -/
theorem isBasic_iff {v : VisibilityFormula} :
    v.IsBasic ↔ v.xConflict = {0} ∧ v.anyConflicts = ∅ := by rfl

/-- A visibility formula is *simple* (`main.tex:1135-1136`) if every step relation is a primitive
`BaseRel` (`so`, `wr`, `rb`, or `ar`). -/
def IsSimple (v : VisibilityFormula) : Prop :=
  ∀ i : Fin v.rels.length, ∃ b : BaseRel, v.rels[i] = RelExpr.base b

/-- Characterization of `VisibilityFormula.IsSimple`. -/
theorem isSimple_iff {v : VisibilityFormula} :
    v.IsSimple ↔ ∀ i : Fin v.rels.length, ∃ b : BaseRel, v.rels[i] = RelExpr.base b := by rfl

/-- A visibility formula is *arbitration-free* (`main.tex:1148`) if none of its relation
expressions uses `BaseRel.ar`. -/
def IsArbitrationFree (v : VisibilityFormula) : Prop :=
  ∀ i : Fin v.rels.length, ¬ (v.rels[i]).usesAr

/-- Characterization of `VisibilityFormula.IsArbitrationFree`. -/
theorem isArbitrationFree_iff {v : VisibilityFormula} :
    v.IsArbitrationFree ↔ ∀ i : Fin v.rels.length, ¬ (v.rels[i]).usesAr := by rfl

/-- Helper embedding `Fin (bs.length + 1) ↪ Fin ((bs.map RelExpr.base).length + 1)`. -/
private def mapFinEmb (bs : List BaseRel) :
    Fin (bs.length + 1) ↪ Fin ((bs.map RelExpr.base).length + 1) :=
  (Fin.castOrderIso (by simp)).toEquiv.toEmbedding

/-- Construct a simple visibility formula from a nonempty list of `BaseRel`s and conflict sets. -/
def ofBaseRels (bs : List BaseRel) (hbs : bs ≠ [])
    (xC : Finset (Fin (bs.length + 1))) (h0 : (0 : Fin (bs.length + 1)) ∈ xC)
    (anyC : Finset (Finset (Fin (bs.length + 1)))) : VisibilityFormula where
  rels := bs.map RelExpr.base
  rels_ne_nil := by simpa using hbs
  step_strict := by
    intro i hmem
    have hi : i.val < bs.length := by simpa using i.isLt
    change [] ∈ ((bs.map RelExpr.base)[i.val]'i.isLt).words at hmem
    rw [List.getElem_map] at hmem
    simp only [RelExpr.words, Set.mem_singleton_iff] at hmem
    exact List.cons_ne_nil _ _ hmem.symm
  xConflict := xC.map (mapFinEmb bs)
  zero_mem_xConflict := by
    rw [Finset.mem_map]
    exact ⟨0, h0, by ext; rfl⟩
  anyConflicts := anyC.map (Finset.mapEmbedding (mapFinEmb bs)).toEmbedding

/-- `ofBaseRels` produces a simple visibility formula. -/
theorem isSimple_ofBaseRels (bs : List BaseRel) (hbs : bs ≠ [])
    (xC : Finset (Fin (bs.length + 1))) (h0 : (0 : Fin (bs.length + 1)) ∈ xC)
    (anyC : Finset (Finset (Fin (bs.length + 1)))) :
    (ofBaseRels bs hbs xC h0 anyC).IsSimple := by
  intro i
  have hi : i.val < bs.length := by simpa [ofBaseRels] using i.isLt
  exact ⟨bs[i.val]'hi, List.getElem_map (f := RelExpr.base) (l := bs) (i := i.val)
    (h := by rw [List.length_map]; exact hi)⟩

private theorem mem_xConflict_ofBaseRels {bs : List BaseRel} {hbs : bs ≠ []}
    {xC : Finset (Fin (bs.length + 1))} {h0 : (0 : Fin (bs.length + 1)) ∈ xC}
    {anyC : Finset (Finset (Fin (bs.length + 1)))}
    {idx : Fin ((ofBaseRels bs hbs xC h0 anyC).rels.length + 1)} :
    idx ∈ (ofBaseRels bs hbs xC h0 anyC).xConflict ↔
      ∃ j ∈ xC, idx.val = j.val := by
  let idx' : Fin ((bs.map RelExpr.base).length + 1) := idx
  have h : idx' ∈ xC.map (mapFinEmb bs) ↔ ∃ j ∈ xC, idx'.val = j.val := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, hEq⟩
      exact ⟨j, hj, (congrArg Fin.val hEq).symm⟩
    · rintro ⟨j, hj, hval⟩
      exact ⟨j, hj, Fin.ext hval.symm⟩
  exact h

private theorem mem_anyConflicts_ofBaseRels {bs : List BaseRel} {hbs : bs ≠ []}
    {xC : Finset (Fin (bs.length + 1))} {h0 : (0 : Fin (bs.length + 1)) ∈ xC}
    {anyC : Finset (Finset (Fin (bs.length + 1)))}
    {E : Finset (Fin ((ofBaseRels bs hbs xC h0 anyC).rels.length + 1))} :
    E ∈ (ofBaseRels bs hbs xC h0 anyC).anyConflicts ↔
      ∃ E₀ ∈ anyC, ∀ idx : Fin ((ofBaseRels bs hbs xC h0 anyC).rels.length + 1),
        idx ∈ E ↔ ∃ j ∈ E₀, idx.val = j.val := by
  let E' : Finset (Fin ((bs.map RelExpr.base).length + 1)) := E
  have h : E' ∈ anyC.map (Finset.mapEmbedding (mapFinEmb bs)).toEmbedding ↔
      ∃ E₀ ∈ anyC, ∀ idx : Fin ((bs.map RelExpr.base).length + 1),
        idx ∈ E' ↔ ∃ j ∈ E₀, idx.val = j.val := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨E₀, hE₀, rfl⟩
      refine ⟨E₀, hE₀, fun idx ↦ ?_⟩
      change idx ∈ E₀.map (mapFinEmb bs) ↔ _
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, hj, hEq⟩
        exact ⟨j, hj, (congrArg Fin.val hEq).symm⟩
      · rintro ⟨j, hj, hval⟩
        exact ⟨j, hj, Fin.ext hval.symm⟩
    · rintro ⟨E₀, hE₀, hall⟩
      refine ⟨E₀, hE₀, ?_⟩
      ext idx
      rw [hall idx]
      change idx ∈ E₀.map (mapFinEmb bs) ↔ ∃ j ∈ E₀, idx.val = j.val
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, hj, hEq⟩
        exact ⟨j, hj, (congrArg Fin.val hEq).symm⟩
      · rintro ⟨j, hj, hval⟩
        exact ⟨j, hj, Fin.ext hval.symm⟩
  exact h

/-- Construct a basic visibility formula from a single strict `RelExpr`. -/
def basicSingle (r : RelExpr) (hstrict : [] ∉ r.words) : VisibilityFormula where
  rels := [r]
  rels_ne_nil := by simp
  step_strict := by
    intro i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    exact hstrict
  xConflict := {0}
  zero_mem_xConflict := Finset.mem_singleton_self 0
  anyConflicts := ∅

/-- `basicSingle` is always basic. -/
theorem isBasic_basicSingle (r : RelExpr) (hstrict : [] ∉ r.words) :
    (basicSingle r hstrict).IsBasic := ⟨rfl, rfl⟩

/-- `basicSingle r hstrict` has relation list `[r]`. -/
theorem basicSingle_rels (r : RelExpr) (hstrict : [] ∉ r.words) :
    (basicSingle r hstrict).rels = [r] := by rfl

/-- `basicSingle (.base b) hstrict` is simple. -/
theorem basicSingle_isSimple_base (b : BaseRel) (hstrict : [] ∉ (RelExpr.base b).words) :
    (basicSingle (.base b) hstrict).IsSimple := by
  intro i
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  exact ⟨b, rfl⟩

/-- `basicSingle r hstrict` is arbitration-free iff `¬ r.usesAr`. -/
theorem basicSingle_isArbitrationFree_iff (r : RelExpr) (hstrict : [] ∉ r.words) :
    (basicSingle r hstrict).IsArbitrationFree ↔ ¬ r.usesAr := by
  constructor
  · intro h
    exact h ⟨0, Nat.zero_lt_one⟩
  · intro h i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    exact h

/-- `v.holdsAt ξ x f` holds when the tuple of events `f : Fin (v.len + 1) → Event` satisfies all
step relations and write-conflict constraints of `v` in `ξ` for object `x`. -/
def holdsAt (v : VisibilityFormula) (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
    (f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val) : Prop :=
  (∀ i : Fin v.rels.length, (v.rels[i]).eval ξ (f i.castSucc) (f i.succ)) ∧
  (∀ i ∈ v.xConflict, (f i).writes x) ∧
  (∀ E ∈ v.anyConflicts, ∃ y : Obj, ∀ i ∈ E, (f i).writes y)

/-- `v.holds ξ x e₀ eₙ` holds when there exists an intermediate path witnessing `v` from `e₀` to
`eₙ` on object `x` in `ξ`. -/
def holds (v : VisibilityFormula) (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
    (e₀ eₙ : Event Id Rep Op Obj Val) : Prop :=
  ∃ f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val,
    f 0 = e₀ ∧ f (Fin.last v.rels.length) = eₙ ∧ v.holdsAt ξ x f

/-- Characterization of `VisibilityFormula.holdsAt`. -/
theorem holdsAt_iff {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj}
    {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val} :
    v.holdsAt ξ x f ↔
      (∀ i : Fin v.rels.length, (v.rels[i]).eval ξ (f i.castSucc) (f i.succ)) ∧
      (∀ i ∈ v.xConflict, (f i).writes x) ∧
      (∀ E ∈ v.anyConflicts, ∃ y : Obj, ∀ i ∈ E, (f i).writes y) := by rfl

/-- Characterization of `VisibilityFormula.holds`. -/
theorem holds_iff {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj}
    {e₀ eₙ : Event Id Rep Op Obj Val} :
    v.holds ξ x e₀ eₙ ↔
      ∃ f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val,
        f 0 = e₀ ∧ f (Fin.last v.rels.length) = eₙ ∧ v.holdsAt ξ x f := by rfl

/-- Characterization of `holds` for a single-step basic formula `basicSingle r hstrict`. -/
theorem holds_basicSingle_iff (r : RelExpr) (hstrict : [] ∉ r.words)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (w e : Event Id Rep Op Obj Val) :
    (basicSingle r hstrict).holds ξ x w e ↔ r.eval ξ w e ∧ w.writes x := by
  constructor
  · rintro ⟨f, rfl, rfl, hstep, hxC, _⟩
    exact ⟨hstep ⟨0, by simp [basicSingle]⟩, hxC 0 (Finset.mem_singleton_self 0)⟩
  · rintro ⟨hrel, hwr⟩
    refine ⟨fun i ↦ if i.val = 0 then w else e, rfl, rfl, ?_, ?_, ?_⟩
    · intro i
      have hi : i = ⟨0, by simp [basicSingle]⟩ :=
        Fin.ext (by have := i.isLt; simp [basicSingle] at this; omega)
      subst hi
      simpa [basicSingle] using hrel
    · intro i hi
      change i ∈ ({0} : Finset (Fin ((basicSingle r hstrict).rels.length + 1))) at hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact hwr
    · intro E hE
      exact (Finset.notMem_empty E hE).elim

/-- Along any tuple witnessing `v.holdsAt`, events strictly increase in `ξ.ar`. -/
theorem holdsAt_ar_of_lt {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val}
    {x : Obj} {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val}
    (hf : v.holdsAt ξ x f) {i j : Fin (v.rels.length + 1)} (hij : i < j) :
    ξ.ar (f i) (f j) := by
  rcases j with ⟨jv, hjv⟩
  induction jv generalizing i with
  | zero => exact (Nat.not_lt_zero i.val hij).elim
  | succ k ih =>
    have hk : k < v.rels.length := by omega
    have hstep : ξ.ar (f ⟨k, by omega⟩) (f ⟨k + 1, hjv⟩) :=
      RelExpr.eval_sub_ar (v.step_strict ⟨k, hk⟩) (hf.1 ⟨k, hk⟩)
    by_cases hik : i.val = k
    · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
      rw [hi_eq]
      exact hstep
    · have hik' : i < ⟨k, by omega⟩ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hij) hik
      exact ξ.ar_trans _ _ _ (ih (by omega) hik') hstep

/-- Every tuple witnessing `v.holdsAt` is injective. -/
theorem holdsAt_injective {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val}
    {x : Obj} {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val}
    (hf : v.holdsAt ξ x f) : Function.Injective f := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have har := holdsAt_ar_of_lt hf hlt
    rw [hij] at har
    exact ξ.ar_irrefl (f j) har
  · have har := holdsAt_ar_of_lt hf hgt
    rw [hij] at har
    exact ξ.ar_irrefl (f j) har

/-- Every event in a tuple witnessing `v.holdsAt` belongs to `ξ.events`. -/
theorem holdsAt_mem_events {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val}
    {x : Obj} {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val}
    (hf : v.holdsAt ξ x f) (i : Fin (v.rels.length + 1)) : f i ∈ ξ.events := by
  by_cases hi : i.val < v.rels.length
  · exact (RelExpr.eval_domain (hf.1 ⟨i.val, hi⟩)).1
  · have hlast : i.val = v.rels.length := by omega
    have hpos : 0 < v.rels.length := v.len_pos
    have hstep := RelExpr.eval_domain (hf.1 ⟨v.rels.length - 1, by omega⟩)
    have heq : (⟨v.rels.length - 1, by omega⟩ : Fin v.rels.length).succ = i := by
      ext; simp [hlast]; omega
    exact heq ▸ hstep.2

/-- If `v.holds ξ x e₀ eₙ`, then `v.len < ξ.events_finite.toFinset.card`. -/
theorem len_lt_card_of_holds {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val}
    {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val} (h : v.holds ξ x e₀ eₙ) :
    v.len < ξ.events_finite.toFinset.card := by
  obtain ⟨f, _, _, hf⟩ := h
  have hinj : Function.Injective (fun i : Fin (v.rels.length + 1) ↦
      (⟨f i, (Set.Finite.mem_toFinset ξ.events_finite).mpr (holdsAt_mem_events hf i)⟩ :
        ξ.events_finite.toFinset)) :=
    fun i j hij ↦ holdsAt_injective hf (congrArg Subtype.val hij)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  unfold len
  omega

/-- If `v.holds ξ x e₀ eₙ`, then `e₀ ∈ ξ.events`, `eₙ ∈ ξ.events`, `e₀.writes x`, and
`ξ.ar e₀ eₙ`. -/
theorem holds_basic_facts {v : VisibilityFormula} {ξ : AbstractExecution Id Rep Op Obj Val}
    {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val} (h : v.holds ξ x e₀ eₙ) :
    e₀ ∈ ξ.events ∧ eₙ ∈ ξ.events ∧ e₀.writes x ∧ ξ.ar e₀ eₙ := by
  obtain ⟨f, rfl, rfl, hf⟩ := h
  refine ⟨holdsAt_mem_events hf 0, holdsAt_mem_events hf (Fin.last _),
    hf.2.1 0 v.zero_mem_xConflict, holdsAt_ar_of_lt hf ?_⟩
  exact v.len_pos

/-- If `v` is arbitration-free and `v.holds ξ x e₀ eₙ`, then `Relation.TransGen ξ.rb e₀ eₙ`. -/
theorem holds_sub_rb_transGen_of_arFree {v : VisibilityFormula} (haf : v.IsArbitrationFree)
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val}
    (h : v.holds ξ x e₀ eₙ) : Relation.TransGen ξ.rb e₀ eₙ := by
  obtain ⟨f, rfl, rfl, hf⟩ := h
  have haux : ∀ (k : ℕ) (hk : k ≤ v.rels.length), 0 < k →
      Relation.TransGen ξ.rb (f 0) (f ⟨k, by omega⟩) := by
    intro k hk hpos
    induction k with
    | zero => omega
    | succ m ih =>
      have hm : m < v.rels.length := by omega
      obtain ⟨w, hw, hew⟩ := RelExpr.eval_iff_exists_word.mp (hf.1 ⟨m, hm⟩)
      have hwne : w ≠ [] := fun hnil ↦ v.step_strict ⟨m, hm⟩ (hnil ▸ hw)
      have hwnar : BaseRel.ar ∉ w := RelExpr.ar_not_mem_of_not_usesAr (haf ⟨m, hm⟩) hw
      have hstep : Relation.TransGen ξ.rb (f ⟨m, by omega⟩) (f ⟨m + 1, by omega⟩) :=
        RelExpr.evalWord_sub_rb_transGen hwne hwnar hew
      cases m with
      | zero => exact hstep
      | succ m' =>
        exact Relation.TransGen.trans (ih (by omega) (by omega)) hstep
  exact haux v.rels.length le_rfl v.len_pos

/-- Cumulative length offset of block `j : ℕ` when expanding each step `i : Fin n` to `ws i`. -/
def wordOffset {n : ℕ} (ws : Fin n → List BaseRel) (j : ℕ) : ℕ :=
  ((List.ofFn ws).take j).flatten.length

private theorem wordOffset_zero {n : ℕ} (ws : Fin n → List BaseRel) :
    wordOffset ws 0 = 0 := by simp [wordOffset]

private theorem wordOffset_succ {n : ℕ} (ws : Fin n → List BaseRel) {k : ℕ} (hk : k < n) :
    wordOffset ws (k + 1) = wordOffset ws k + (ws ⟨k, hk⟩).length := by
  simp only [wordOffset]
  have htake : (List.ofFn ws).take (k + 1) = (List.ofFn ws).take k ++ [ws ⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_ofFn,
      Option.toList_some]
  rw [htake, List.flatten_append, List.flatten_singleton, List.length_append]

private theorem wordOffset_succ_fin {n : ℕ} (ws : Fin n → List BaseRel) (i : Fin n) :
    wordOffset ws (i.val + 1) = wordOffset ws i.val + (ws i).length :=
  wordOffset_succ ws i.isLt

private theorem wordOffset_n {n : ℕ} (ws : Fin n → List BaseRel) :
    wordOffset ws n = (List.ofFn ws).flatten.length := by
  simp only [wordOffset]
  rw [List.take_of_length_le (by simp)]

private theorem wordOffset_mono {n : ℕ} (ws : Fin n → List BaseRel) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n) : wordOffset ws a ≤ wordOffset ws b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact le_rfl
    · have hk : k < n := by omega
      rw [wordOffset_succ ws hk]
      exact le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

private theorem wordOffset_strictMono {n : ℕ} (ws : Fin n → List BaseRel)
    (hws : ∀ i, ws i ≠ []) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    wordOffset ws a < wordOffset ws b := by
  induction b with
  | zero => omega
  | succ k ih =>
    have hk : k < n := by omega
    have hpos : 0 < (ws ⟨k, hk⟩).length := List.length_pos_iff.mpr (hws ⟨k, hk⟩)
    rw [wordOffset_succ ws hk]
    by_cases hak : a = k
    · subst hak; omega
    · have := ih (by omega) (by omega)
      omega

private def wordOffsetEmb {n : ℕ} (ws : Fin n → List BaseRel) (hws : ∀ i, ws i ≠ []) :
    Fin (n + 1) ↪ Fin ((List.ofFn ws).flatten.length + 1) where
  toFun j := ⟨wordOffset ws j.val, by
    rw [← wordOffset_n ws]
    exact Nat.lt_succ_of_le (wordOffset_mono ws (Nat.lt_succ_iff.mp j.isLt) le_rfl)⟩
  inj' := by
    intro j₁ j₂ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (wordOffset_strictMono ws hws hlt (Nat.lt_succ_iff.mp j₂.isLt))
        (congrArg Fin.val h)
    · exact ne_of_gt (wordOffset_strictMono ws hws hgt (Nat.lt_succ_iff.mp j₁.isLt))
        (congrArg Fin.val h)

/-- Build the simple visibility formula obtained by replacing each step `i` of `v` with a nonempty
word `ws i` of primitive relations. -/
def expandWithWords (v : VisibilityFormula) (ws : Fin v.rels.length → List BaseRel)
    (hws : ∀ i, ws i ≠ []) : VisibilityFormula :=
  let flat := (List.ofFn ws).flatten
  have hflat_ne : flat ≠ [] := by
    have h0 : 0 < v.rels.length := v.len_pos
    have hlt := wordOffset_strictMono ws hws (a := 0) (b := v.rels.length) h0 le_rfl
    rw [wordOffset_zero, wordOffset_n] at hlt
    exact List.ne_nil_of_length_pos hlt
  let off := wordOffsetEmb ws hws
  ofBaseRels flat hflat_ne (v.xConflict.map off)
    (by
      rw [Finset.mem_map]
      exact ⟨0, v.zero_mem_xConflict, Fin.ext (wordOffset_zero ws)⟩)
    (v.anyConflicts.map (Finset.mapEmbedding off).toEmbedding)

/-- The set of all simple visibility formulas obtained by unfolding all composite relation
expressions in `v`. -/
def unfoldSimple (v : VisibilityFormula) : Set VisibilityFormula :=
  { u | ∃ (ws : Fin v.rels.length → List BaseRel) (hws : ∀ i, ws i ≠ []),
      (∀ i, ws i ∈ (v.rels[i]).words) ∧ u = v.expandWithWords ws hws }

/-- Every formula in `v.unfoldSimple` is simple. -/
theorem isSimple_of_mem_unfoldSimple {v u : VisibilityFormula} (hu : u ∈ v.unfoldSimple) :
    u.IsSimple := by
  rcases hu with ⟨ws, hws, _, rfl⟩
  unfold expandWithWords
  exact isSimple_ofBaseRels _ _ _ _ _

private theorem mem_xConflict_expandWithWords {v : VisibilityFormula}
    {ws : Fin v.rels.length → List BaseRel} {hws : ∀ i, ws i ≠ []}
    {idx : Fin ((v.expandWithWords ws hws).rels.length + 1)} :
    idx ∈ (v.expandWithWords ws hws).xConflict ↔
      ∃ j ∈ v.xConflict, idx.val = wordOffset ws j.val := by
  have hbase := mem_xConflict_ofBaseRels (bs := (List.ofFn ws).flatten)
    (hbs := by
      have h0 : 0 < v.rels.length := v.len_pos
      have hlt := wordOffset_strictMono ws hws (a := 0) (b := v.rels.length) h0 le_rfl
      rw [wordOffset_zero, wordOffset_n] at hlt
      exact List.ne_nil_of_length_pos hlt)
    (xC := v.xConflict.map (wordOffsetEmb ws hws))
    (h0 := by
      rw [Finset.mem_map]
      exact ⟨0, v.zero_mem_xConflict, Fin.ext (wordOffset_zero ws)⟩)
    (anyC := v.anyConflicts.map (Finset.mapEmbedding (wordOffsetEmb ws hws)).toEmbedding)
    (idx := idx)
  refine hbase.trans ?_
  constructor
  · rintro ⟨idx₀, hidx₀, hval⟩
    rw [Finset.mem_map] at hidx₀
    obtain ⟨j, hj, rfl⟩ := hidx₀
    exact ⟨j, hj, hval⟩
  · rintro ⟨j, hj, hval⟩
    exact ⟨wordOffsetEmb ws hws j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, hval⟩

private theorem mem_anyConflicts_expandWithWords {v : VisibilityFormula}
    {ws : Fin v.rels.length → List BaseRel} {hws : ∀ i, ws i ≠ []}
    {E : Finset (Fin ((v.expandWithWords ws hws).rels.length + 1))} :
    E ∈ (v.expandWithWords ws hws).anyConflicts ↔
      ∃ E₀ ∈ v.anyConflicts, ∀ idx : Fin ((v.expandWithWords ws hws).rels.length + 1),
        idx ∈ E ↔ ∃ j ∈ E₀, idx.val = wordOffset ws j.val := by
  have hbase := mem_anyConflicts_ofBaseRels (bs := (List.ofFn ws).flatten)
    (hbs := by
      have h0 : 0 < v.rels.length := v.len_pos
      have hlt := wordOffset_strictMono ws hws (a := 0) (b := v.rels.length) h0 le_rfl
      rw [wordOffset_zero, wordOffset_n] at hlt
      exact List.ne_nil_of_length_pos hlt)
    (xC := v.xConflict.map (wordOffsetEmb ws hws))
    (h0 := by
      rw [Finset.mem_map]
      exact ⟨0, v.zero_mem_xConflict, Fin.ext (wordOffset_zero ws)⟩)
    (anyC := v.anyConflicts.map (Finset.mapEmbedding (wordOffsetEmb ws hws)).toEmbedding)
    (E := E)
  refine hbase.trans ?_
  constructor
  · rintro ⟨E₁, hE₁, hall⟩
    rw [Finset.mem_map] at hE₁
    obtain ⟨E₀, hE₀, rfl⟩ := hE₁
    refine ⟨E₀, hE₀, fun idx ↦ (hall idx).trans ?_⟩
    constructor
    · rintro ⟨idx₁, hidx₁, hval⟩
      have hidx₁' : idx₁ ∈ E₀.map (wordOffsetEmb ws hws) := hidx₁
      rw [Finset.mem_map] at hidx₁'
      obtain ⟨j, hj, rfl⟩ := hidx₁'
      exact ⟨j, hj, hval⟩
    · rintro ⟨j, hj, hval⟩
      refine ⟨wordOffsetEmb ws hws j, ?_, hval⟩
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
  · rintro ⟨E₀, hE₀, hall⟩
    refine ⟨E₀.map (wordOffsetEmb ws hws),
      Finset.mem_map.mpr ⟨E₀, hE₀, rfl⟩, fun idx ↦ (hall idx).trans ?_⟩
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, hval⟩
      exact ⟨wordOffsetEmb ws hws j, ⟨j, hj, rfl⟩, hval⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, hval⟩
      exact ⟨j, hj, hval⟩

/-- Every formula in `v.unfoldSimple` is basic when `v` is basic. -/
theorem isBasic_of_mem_unfoldSimple {v u : VisibilityFormula} (hb : v.IsBasic)
    (hu : u ∈ v.unfoldSimple) : u.IsBasic := by
  rcases hu with ⟨ws, hws, _, rfl⟩
  rcases hb with ⟨hxC, hanyC⟩
  constructor
  · ext i
    rw [mem_xConflict_expandWithWords]
    simp only [hxC, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl, hval⟩
      exact Fin.ext (hval.trans (wordOffset_zero ws))
    · rintro rfl
      exact ⟨0, rfl, (wordOffset_zero ws).symm⟩
  · ext E
    rw [mem_anyConflicts_expandWithWords]
    simp [hanyC]

/-- Every formula in `v.unfoldSimple` is arbitration-free when `v` is arbitration-free. -/
theorem isArbitrationFree_of_mem_unfoldSimple {v u : VisibilityFormula}
    (haf : v.IsArbitrationFree) (hu : u ∈ v.unfoldSimple) : u.IsArbitrationFree := by
  rcases hu with ⟨ws, hws, hmem, rfl⟩
  intro i har
  have hi : i.val < (List.ofFn ws).flatten.length := by
    have hlt := i.isLt
    simp only [expandWithWords, ofBaseRels, List.length_map] at hlt
    exact hlt
  have hget : (v.expandWithWords ws hws).rels[i] =
      RelExpr.base ((List.ofFn ws).flatten[i.val]'hi) :=
    List.getElem_map (f := RelExpr.base) (l := (List.ofFn ws).flatten) (i := i.val)
      (h := by rw [List.length_map]; exact hi)
  rw [hget, RelExpr.usesAr_base] at har
  have hmem_flat : BaseRel.ar ∈ (List.ofFn ws).flatten := by
    rw [← har]
    exact List.getElem_mem hi
  rw [List.mem_flatten] at hmem_flat
  obtain ⟨w, hw_ofFn, har_w⟩ := hmem_flat
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw_ofFn
  exact RelExpr.ar_not_mem_of_not_usesAr (haf j) (hmem j) har_w

/-- Helper: extract a concrete chain of events from `RelExpr.evalWord`. -/
private theorem exists_path_of_evalWord {ξ : AbstractExecution Id Rep Op Obj Val}
    {w : List BaseRel} {a b : Event Id Rep Op Obj Val} (h : RelExpr.evalWord ξ w a b) :
    ∃ g : Fin (w.length + 1) → Event Id Rep Op Obj Val,
      g 0 = a ∧ g (Fin.last w.length) = b ∧
      ∀ k : Fin w.length, (w[k]).eval ξ (g k.castSucc) (g k.succ) := by
  induction w generalizing a with
  | nil =>
    rcases h with ⟨rfl, _⟩
    exact ⟨fun _ ↦ a, rfl, rfl, fun k ↦ Fin.elim0 k⟩
  | cons r rs ih =>
    obtain ⟨c, hr, hrest⟩ := h
    obtain ⟨g, hg0, hglast, hsteps⟩ := ih hrest
    refine ⟨fun i ↦ Fin.cases a g i, rfl, ?_, ?_⟩
    · simpa [Fin.last] using hglast
    · intro k
      cases k using Fin.cases with
      | zero =>
        change r.eval ξ a (g 0)
        rw [hg0]
        exact hr
      | succ k' => exact hsteps k'

/-- Helper: reconstruct `RelExpr.evalWord` from a concrete chain of events. -/
private theorem evalWord_of_path {ξ : AbstractExecution Id Rep Op Obj Val}
    {w : List BaseRel} {g : Fin (w.length + 1) → Event Id Rep Op Obj Val}
    (hmem : g (Fin.last w.length) ∈ ξ.events)
    (hsteps : ∀ k : Fin w.length, (w[k]).eval ξ (g k.castSucc) (g k.succ)) :
    RelExpr.evalWord ξ w (g 0) (g (Fin.last w.length)) := by
  induction w with
  | nil => exact ⟨rfl, hmem⟩
  | cons r rs ih =>
    refine ⟨g 1, hsteps 0, ?_⟩
    exact ih (g := fun i ↦ g i.succ) hmem (fun k ↦ hsteps k.succ)

/-- Helper: locate the unique block `(i, k)` for an index `t < (List.ofFn ws).flatten.length`. -/
private theorem flatten_ofFn_getElem {n : ℕ} (ws : Fin n → List BaseRel) (t : ℕ)
    (ht : t < (List.ofFn ws).flatten.length) :
    ∃ (i : Fin n) (k : Fin (ws i).length),
      t = wordOffset ws i.val + k.val ∧ (List.ofFn ws).flatten[t]'ht = (ws i)[k] := by
  have hind : ∀ (m : ℕ) (hm : m ≤ n), t < wordOffset ws m →
      ∃ i : Fin n, i.val < m ∧ wordOffset ws i.val ≤ t ∧ t < wordOffset ws (i.val + 1) := by
    intro m hm htm
    induction m with
    | zero => rw [wordOffset_zero] at htm; omega
    | succ m' ih =>
      by_cases hlt' : t < wordOffset ws m'
      · obtain ⟨i, him', h1, h2⟩ := ih (by omega) hlt'
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨⟨m', by omega⟩, Nat.lt_succ_self m', by dsimp only; omega, htm⟩
  obtain ⟨i, _, hlo, hhi⟩ := hind n le_rfl (by simpa [wordOffset_n] using ht)
  have hsucc := wordOffset_succ_fin ws i
  let k : Fin (ws i).length := ⟨t - wordOffset ws i.val, by omega⟩
  refine ⟨i, k, by dsimp [k]; omega, ?_⟩
  have hsplit : List.ofFn ws =
      (List.ofFn ws).take i.val ++ ws i :: (List.ofFn ws).drop (i.val + 1) := by
    have hget : (List.ofFn ws)[i.val]'(by simp) = ws i := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.ofFn ws)]
    rw [List.drop_eq_getElem_cons (by simp), hget]
  have hflat_eq : (List.ofFn ws).flatten = ((List.ofFn ws).take i.val).flatten ++
      (ws i ++ ((List.ofFn ws).drop (i.val + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    simp [List.flatten_append]
  have hlo' : ((List.ofFn ws).take i.val).flatten.length ≤ t := hlo
  have hlt_tail : t - wordOffset ws i.val <
      (ws i ++ ((List.ofFn ws).drop (i.val + 1)).flatten).length := by
    have hlen : (List.ofFn ws).flatten.length = ((List.ofFn ws).take i.val).flatten.length +
        (ws i ++ ((List.ofFn ws).drop (i.val + 1)).flatten).length := by
      rw [hflat_eq, List.length_append]
    dsimp only [wordOffset]
    omega
  have hget_eq : (List.ofFn ws).flatten[t]'ht =
      (ws i ++ ((List.ofFn ws).drop (i.val + 1)).flatten)[t - wordOffset ws i.val]'hlt_tail := by
    conv_lhs => simp only [hflat_eq]
    rw [List.getElem_append_right hlo']
    rfl
  rw [hget_eq, List.getElem_append_left (by omega : t - wordOffset ws i.val < (ws i).length)]
  rfl

/-- Helper: `(List.ofFn ws).flatten[wordOffset ws i + k] = (ws i)[k]`. -/
private theorem flatten_ofFn_getElem_at {n : ℕ} (ws : Fin n → List BaseRel)
    (i : Fin n) (k : Fin (ws i).length)
    (ht : wordOffset ws i.val + k.val < (List.ofFn ws).flatten.length) :
    (List.ofFn ws).flatten[wordOffset ws i.val + k.val]'ht = (ws i)[k] := by
  obtain ⟨i', k', heq, hget⟩ := flatten_ofFn_getElem ws _ ht
  have hii' : i = i' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := wordOffset_mono ws (a := i.val + 1) (b := i'.val) hlt (Nat.le_of_lt i'.isLt)
      have h2 := wordOffset_succ_fin ws i
      omega
    · have h1 := wordOffset_mono ws (a := i'.val + 1) (b := i.val) hgt (Nat.le_of_lt i.isLt)
      have h2 := wordOffset_succ_fin ws i'
      omega
  subst hii'
  have hkk' : k = k' := Fin.ext (by omega)
  subst hkk'
  exact hget

/-- Exact semantic unfolding of a visibility formula into simple visibility formulas. -/
theorem holds_iff_exists_unfoldSimple {v : VisibilityFormula}
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val} :
    v.holds ξ x e₀ eₙ ↔ ∃ u ∈ v.unfoldSimple, u.holds ξ x e₀ eₙ := by
  constructor
  · rintro ⟨f, rfl, rfl, hsteps, hxC, hanyC⟩
    have hword : ∀ i : Fin v.rels.length,
        ∃ w ∈ (v.rels[i]).words, RelExpr.evalWord ξ w (f i.castSucc) (f i.succ) :=
      fun i ↦ RelExpr.eval_iff_exists_word.mp (hsteps i)
    classical
    choose ws hws_mem hws_eval using hword
    have hws_ne : ∀ i, ws i ≠ [] := fun i hnil ↦ v.step_strict i (hnil ▸ hws_mem i)
    refine ⟨v.expandWithWords ws hws_ne, ⟨ws, hws_ne, hws_mem, rfl⟩, ?_⟩
    have hpath : ∀ i : Fin v.rels.length,
        ∃ g : Fin ((ws i).length + 1) → Event Id Rep Op Obj Val,
          g 0 = f i.castSucc ∧ g (Fin.last (ws i).length) = f i.succ ∧
          ∀ k : Fin (ws i).length, ((ws i)[k]).eval ξ (g k.castSucc) (g k.succ) :=
      fun i ↦ exists_path_of_evalWord (hws_eval i)
    choose gs hgs0 hgslast hgssteps using hpath
    let flat := (List.ofFn ws).flatten
    have hlen : (v.expandWithWords ws hws_ne).rels.length = flat.length := by
      simp only [expandWithWords, ofBaseRels, List.length_map, flat]
    let F : Fin ((v.expandWithWords ws hws_ne).rels.length + 1) → Event Id Rep Op Obj Val :=
      fun idx ↦
        if hlt : idx.val < flat.length then
          let h := flatten_ofFn_getElem ws idx.val hlt
          gs h.choose h.choose_spec.choose.castSucc
        else
          f (Fin.last v.rels.length)
    have hF_at_block : ∀ (i : Fin v.rels.length) (k : Fin (ws i).length)
        (hidx : wordOffset ws i.val + k.val < (v.expandWithWords ws hws_ne).rels.length + 1),
        F ⟨wordOffset ws i.val + k.val, hidx⟩ = gs i k.castSucc := by
      intro i k hidx
      have hlt_flat : wordOffset ws i.val + k.val < flat.length := by
        have h1 := wordOffset_succ_fin ws i
        have h2 := wordOffset_mono ws (a := i.val + 1) (b := v.rels.length) i.isLt le_rfl
        rw [wordOffset_n] at h2
        dsimp [flat] at h2 ⊢; omega
      dsimp [F]
      simp only [hlt_flat, ↓reduceDIte]
      have huniq : ∀ (i₁ i₂ : Fin v.rels.length) (k₁ : Fin (ws i₁).length)
          (k₂ : Fin (ws i₂).length),
          wordOffset ws i₁.val + k₁.val = wordOffset ws i₂.val + k₂.val →
          gs i₁ k₁.castSucc = gs i₂ k₂.castSucc := by
        intro i₁ i₂ k₁ k₂ heq
        have hii : i₁ = i₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := wordOffset_mono ws (a := i₁.val + 1) (b := i₂.val) hlt
              (Nat.le_of_lt i₂.isLt)
            have h2 := wordOffset_succ_fin ws i₁; omega
          · have h1 := wordOffset_mono ws (a := i₂.val + 1) (b := i₁.val) hgt
              (Nat.le_of_lt i₁.isLt)
            have h2 := wordOffset_succ_fin ws i₂; omega
        subst hii
        congr 1
        exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      have hspec :=
        (flatten_ofFn_getElem ws (wordOffset ws i.val + k.val) hlt_flat).choose_spec.choose_spec.1
      exact huniq _ i _ k hspec.symm
    have hF_off : ∀ (j : Fin (v.rels.length + 1))
        (hj : wordOffset ws j.val < (v.expandWithWords ws hws_ne).rels.length + 1),
        F ⟨wordOffset ws j.val, hj⟩ = f j := by
      intro j hj
      by_cases hlt : j.val < v.rels.length
      · let i : Fin v.rels.length := ⟨j.val, hlt⟩
        have hpos : 0 < (ws i).length := List.length_pos_iff.mpr (hws_ne i)
        have h0 : wordOffset ws i.val + 0 = wordOffset ws j.val := Nat.add_zero _
        have heq := hF_at_block i ⟨0, hpos⟩ (by simpa [h0] using hj)
        simpa [h0, hgs0 i, i] using heq
      · have hjlast : j = Fin.last v.rels.length := by
          ext; dsimp [Fin.last]; omega
        subst hjlast
        dsimp [F]
        split_ifs with hlt'
        · exfalso
          rw [wordOffset_n] at hlt'
          exact Nat.lt_irrefl _ hlt'
        · rfl
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [wordOffset_zero] using hF_off 0 (by simp [wordOffset_zero])
    · dsimp [F]
      split_ifs with hlt'
      · exfalso
        have : (Fin.last (v.expandWithWords ws hws_ne).rels.length).val = flat.length := by
          simp [hlen]
        omega
      · rfl
    · intro idx
      have hlt : idx.val < flat.length := hlen ▸ idx.isLt
      obtain ⟨i, k, hidx_eq, hflat_eq⟩ := flatten_ofFn_getElem ws idx.val hlt
      have hrel_eq : (v.expandWithWords ws hws_ne).rels[idx] = RelExpr.base ((ws i)[k]) := by
        have hm := List.getElem_map (f := RelExpr.base) (l := flat) (i := idx.val)
          (h := by rw [List.length_map]; exact hlt)
        exact hm.trans (congrArg RelExpr.base hflat_eq)
      rw [hrel_eq, RelExpr.eval_base]
      have hleft : F idx.castSucc = gs i k.castSucc := by
        have hcast : idx.castSucc = ⟨wordOffset ws i.val + k.val, by omega⟩ :=
          Fin.ext (by simpa using hidx_eq)
        rw [hcast]
        exact hF_at_block i k (by omega)
      have hright : F idx.succ = gs i k.succ := by
        by_cases hk : k.val + 1 < (ws i).length
        · have hcast : idx.succ = ⟨wordOffset ws i.val + (k.val + 1), by omega⟩ :=
            Fin.ext (by simp [hidx_eq]; omega)
          rw [hcast]
          exact hF_at_block i ⟨k.val + 1, hk⟩ (by dsimp only; omega)
        · have hklast : k.succ = Fin.last (ws i).length := Fin.ext (by simp; omega)
          rw [hklast, hgslast i]
          have hsucc := wordOffset_succ_fin ws i
          have hcast : idx.succ = ⟨wordOffset ws i.succ.val, by
              rw [Fin.val_succ, hsucc]; omega⟩ := by
            ext; simp [hidx_eq, hsucc]; omega
          rw [hcast]
          exact hF_off i.succ _
      rw [hleft, hright]
      exact hgssteps i k
    · intro idx hidx
      rw [mem_xConflict_expandWithWords] at hidx
      obtain ⟨j, hj, hval⟩ := hidx
      have hfin : idx = ⟨wordOffset ws j.val, by
            rw [hlen, ← wordOffset_n ws]
            exact Nat.lt_succ_of_le (wordOffset_mono ws (Nat.lt_succ_iff.mp j.isLt) le_rfl)⟩ :=
        Fin.ext hval
      rw [hfin, hF_off j]
      exact hxC j hj
    · intro E hE
      rw [mem_anyConflicts_expandWithWords] at hE
      obtain ⟨E₀, hE₀, hall⟩ := hE
      obtain ⟨y, hy⟩ := hanyC E₀ hE₀
      refine ⟨y, fun idx hidx ↦ ?_⟩
      obtain ⟨j, hj, hval⟩ := (hall idx).mp hidx
      have hfin : idx = ⟨wordOffset ws j.val, by
            rw [hlen, ← wordOffset_n ws]
            exact Nat.lt_succ_of_le (wordOffset_mono ws (Nat.lt_succ_iff.mp j.isLt) le_rfl)⟩ :=
        Fin.ext hval
      rw [hfin, hF_off j]
      exact hy j hj
  · rintro ⟨u, ⟨ws, hws_ne, hws_mem, rfl⟩, ⟨F, hF0, hFlast, hFsteps, hFxC, hFanyC⟩⟩
    let flat := (List.ofFn ws).flatten
    have hlen : (v.expandWithWords ws hws_ne).rels.length = flat.length := by
      simp only [expandWithWords, ofBaseRels, List.length_map, flat]
    let f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val :=
      fun j ↦ F ⟨wordOffset ws j.val, by
        rw [hlen, ← wordOffset_n ws]
        exact Nat.lt_succ_of_le (wordOffset_mono ws (Nat.lt_succ_iff.mp j.isLt) le_rfl)⟩
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [f, wordOffset_zero] using hF0
    · simpa [f, wordOffset_n, flat, Fin.last, hlen] using hFlast
    · intro i
      rw [RelExpr.eval_iff_exists_word]
      refine ⟨ws i, hws_mem i, ?_⟩
      let g : Fin ((ws i).length + 1) → Event Id Rep Op Obj Val :=
        fun k ↦ F ⟨wordOffset ws i.val + k.val, by
          have h1 := wordOffset_succ_fin ws i
          have h2 := wordOffset_mono ws (a := i.val + 1) (b := v.rels.length) i.isLt le_rfl
          rw [wordOffset_n] at h2
          rw [hlen]; dsimp [flat] at h2 ⊢; omega⟩
      have hg0 : g 0 = f i.castSucc := by simp [g, f]
      have hglast : g (Fin.last (ws i).length) = f i.succ := by
        simp only [g, f, Fin.val_last]
        congr 1; ext; exact (wordOffset_succ_fin ws i).symm
      rw [← hg0, ← hglast]
      apply evalWord_of_path
      · exact holdsAt_mem_events ⟨hFsteps, hFxC, hFanyC⟩ _
      · intro k
        have hstep_idx : wordOffset ws i.val + k.val < flat.length := by
          have h1 := wordOffset_succ_fin ws i
          have h2 := wordOffset_mono ws (a := i.val + 1) (b := v.rels.length) i.isLt le_rfl
          rw [wordOffset_n] at h2; dsimp [flat] at h2 ⊢; omega
        have hstep := hFsteps ⟨wordOffset ws i.val + k.val, by rw [hlen]; exact hstep_idx⟩
        have hflat_get := flatten_ofFn_getElem_at ws i k hstep_idx
        have hrel : (v.expandWithWords ws hws_ne).rels[wordOffset ws i.val + k.val]'(by
            rw [hlen]; exact hstep_idx) = RelExpr.base ((ws i)[k]) := by
          have hm := List.getElem_map (f := RelExpr.base) (l := flat)
            (i := wordOffset ws i.val + k.val) (h := by rw [List.length_map]; exact hstep_idx)
          exact hm.trans (congrArg RelExpr.base hflat_get)
        simpa [g, hrel, RelExpr.eval_base, Nat.add_assoc] using hstep
    · intro j hj
      let idx : Fin ((v.expandWithWords ws hws_ne).rels.length + 1) :=
        ⟨wordOffset ws j.val, by
          rw [hlen, ← wordOffset_n ws]
          exact Nat.lt_succ_of_le (wordOffset_mono ws (Nat.lt_succ_iff.mp j.isLt) le_rfl)⟩
      have hmem : idx ∈ (v.expandWithWords ws hws_ne).xConflict :=
        mem_xConflict_expandWithWords.mpr ⟨j, hj, rfl⟩
      exact hFxC idx hmem
    · intro E hE
      let emb : Fin (v.rels.length + 1) ↪
          Fin ((v.expandWithWords ws hws_ne).rels.length + 1) :=
        (wordOffsetEmb ws hws_ne).trans
          (Fin.castOrderIso (by simp [hlen, flat])).toEquiv.toEmbedding
      let E' : Finset (Fin ((v.expandWithWords ws hws_ne).rels.length + 1)) := E.map emb
      have hmemE : E' ∈ (v.expandWithWords ws hws_ne).anyConflicts := by
        rw [mem_anyConflicts_expandWithWords]
        refine ⟨E, hE, fun idx ↦ ?_⟩
        simp only [E', Finset.mem_map]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, hval⟩
          exact ⟨j, hj, Fin.ext hval.symm⟩
      obtain ⟨y, hy⟩ := hFanyC E' hmemE
      refine ⟨y, fun j hj ↦ ?_⟩
      let idx : Fin ((v.expandWithWords ws hws_ne).rels.length + 1) :=
        ⟨wordOffset ws j.val, by
          rw [hlen, ← wordOffset_n ws]
          exact Nat.lt_succ_of_le (wordOffset_mono ws (Nat.lt_succ_iff.mp j.isLt) le_rfl)⟩
      have hmemj : idx ∈ E' := by
        simp only [E', Finset.mem_map]
        exact ⟨j, hj, Fin.ext rfl⟩
      exact hy idx hmemj

/-- Enlarge `v.xConflict` by inserting an additional index `j`. -/
@[expose] def addXConflict (v : VisibilityFormula) (j : Fin (v.rels.length + 1)) :
    VisibilityFormula where
  rels := v.rels
  rels_ne_nil := v.rels_ne_nil
  step_strict := v.step_strict
  xConflict := insert j v.xConflict
  zero_mem_xConflict := Finset.mem_insert_of_mem v.zero_mem_xConflict
  anyConflicts := v.anyConflicts

/-- Enlarge `v.xConflict` to any superset `E ⊇ v.xConflict`. -/
@[expose] def enlargeXConflict (v : VisibilityFormula) (E : Finset (Fin (v.rels.length + 1)))
    (hE : v.xConflict ⊆ E) : VisibilityFormula where
  rels := v.rels
  rels_ne_nil := v.rels_ne_nil
  step_strict := v.step_strict
  xConflict := E
  zero_mem_xConflict := hE v.zero_mem_xConflict
  anyConflicts := v.anyConflicts

/-- Strict `xConflict`-strengthenings of `v`: inserting any single index `j ∉ v.xConflict`. -/
def strictXStrengthenings (v : VisibilityFormula) : Set VisibilityFormula :=
  { u | ∃ j : Fin (v.rels.length + 1), j ∉ v.xConflict ∧ u = v.addXConflict j }

/-- Characterization of membership in `strictXStrengthenings`. -/
theorem mem_strictXStrengthenings_iff {v u : VisibilityFormula} :
    u ∈ v.strictXStrengthenings ↔
      ∃ j : Fin (v.rels.length + 1), j ∉ v.xConflict ∧ u = v.addXConflict j := by rfl

/-- `addXConflict` preserves `rels`, inserts `j` into `xConflict`, and preserves `anyConflicts`. -/
theorem addXConflict_rels (v : VisibilityFormula) (j : Fin (v.rels.length + 1)) :
    (v.addXConflict j).rels = v.rels := by rfl

/-- `addXConflict` inserts `j` into `xConflict`. -/
theorem addXConflict_xConflict (v : VisibilityFormula) (j : Fin (v.rels.length + 1)) :
    (v.addXConflict j).xConflict = insert j v.xConflict := by rfl

/-- `addXConflict` preserves `anyConflicts`. -/
theorem addXConflict_anyConflicts (v : VisibilityFormula) (j : Fin (v.rels.length + 1)) :
    (v.addXConflict j).anyConflicts = v.anyConflicts := by rfl

/-- `addXConflict` preserves simplicity. -/
theorem addXConflict_isSimple {v : VisibilityFormula} (hv : v.IsSimple)
    (j : Fin (v.rels.length + 1)) : (v.addXConflict j).IsSimple := hv

/-- `addXConflict` preserves arbitration-freeness. -/
theorem addXConflict_isArbitrationFree {v : VisibilityFormula} (hv : v.IsArbitrationFree)
    (j : Fin (v.rels.length + 1)) : (v.addXConflict j).IsArbitrationFree := hv

/-- `holds` of `addXConflict` implies `holds` of `v`. -/
theorem holds_of_addXConflict {v : VisibilityFormula} {j : Fin (v.rels.length + 1)}
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val}
    (h : (v.addXConflict j).holds ξ x e₀ eₙ) : v.holds ξ x e₀ eₙ := by
  obtain ⟨f, h0, hn, hs, hxC, hanyC⟩ := h
  exact ⟨f, h0, hn, hs, fun i hi ↦ hxC i (Finset.mem_insert_of_mem hi), hanyC⟩

/-- Any `xConflict`-strengthening of `v` implies `v`. -/
theorem holds_of_enlargeXConflict {v : VisibilityFormula}
    {E : Finset (Fin (v.rels.length + 1))} (hE : v.xConflict ⊆ E)
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val}
    (h : (v.enlargeXConflict E hE).holds ξ x e₀ eₙ) : v.holds ξ x e₀ eₙ := by
  obtain ⟨f, h0, hn, hs, hxC, hanyC⟩ := h
  exact ⟨f, h0, hn, hs, fun i hi ↦ hxC i (hE hi), hanyC⟩

/-- Extract the primitive relation at index `i` of a simple visibility formula. -/
noncomputable def baseRelAt (v : VisibilityFormula) (hv : v.IsSimple)
    (i : Fin v.rels.length) : BaseRel :=
  (hv i).choose

/-- `v.rels[i] = RelExpr.base (v.baseRelAt hv i)` for any simple formula `v`. -/
theorem rels_eq_baseRelAt {v : VisibilityFormula} (hv : v.IsSimple) (i : Fin v.rels.length) :
    v.rels[i] = RelExpr.base (v.baseRelAt hv i) :=
  (hv i).choose_spec

end VisibilityFormula

end Papers.arxiv_2510_21304
