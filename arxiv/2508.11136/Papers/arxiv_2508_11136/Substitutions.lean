module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Waldinger, "Automating the
   Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis",
   arXiv:2508.11136, https://arxiv.org/abs/2508.11136. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11136.Expressions

/-!
# Substitutions, Composition, Permutations, and Idempotence

This module formalizes the subject-domain theory of substitutions on symbolic expressions from
Richard Waldinger's paper *"Automating the Derivation of Unification Algorithms: A Case Study in
Deductive Program Synthesis"* (`arXiv:2508.11136`, Section "A Theory of Expressions,
Substitutions, and Unifiers", Subsection "Substitutions").

Proper substitutions act simultaneously on finitely many variables while fixing constants and
distributing over binary `cons` cells; the improper failure substitution `Subst.fail` collapses
every symbolic expression to the distinguished black-hole constant `SExpr.blackHole`. All
definitions and theorems are universe-polymorphic over `{C : Type u}` and `{V : Type v}` without
decidable-equality assumptions.

## Main declarations

* `Papers.arxiv_2508_11136.ProperSubst`, `Papers.arxiv_2508_11136.Subst`,
  `Papers.arxiv_2508_11136.Subst.empty`, `Papers.arxiv_2508_11136.Subst.IsProper`: proper and
  improper substitutions.
* `Papers.arxiv_2508_11136.SExpr.apply`, `Papers.arxiv_2508_11136.SExpr.applySet`,
  `Papers.arxiv_2508_11136.Subst.applyVarSet`: application of substitutions to expressions,
  expression sets, and variable sets, with distributivity, unconditional extensionality
  (`Subst.ext`), and subexpression preservation.
* `Papers.arxiv_2508_11136.Subst.dom`, `Papers.arxiv_2508_11136.Subst.range`,
  `Papers.arxiv_2508_11136.Subst.vars`, `Papers.arxiv_2508_11136.Subst.Misses`: domain,
  range, variable set, and misses relation of a substitution.
* `Papers.arxiv_2508_11136.Subst.add`, `Papers.arxiv_2508_11136.Subst.single`,
  `Papers.arxiv_2508_11136.Subst.replacement`, `Papers.arxiv_2508_11136.Subst.comp`: parallel
  addition, single-variable and expression-indexed replacements, and sequential composition.
* `Papers.arxiv_2508_11136.Subst.ofPerm`, `Papers.arxiv_2508_11136.Subst.IsPermutation`,
  `Papers.arxiv_2508_11136.Subst.permInv`, `Papers.arxiv_2508_11136.Subst.IsIdempotent`:
  permutation substitutions, standardizing apart, idempotence, and vars-range subset properties.

## Source correspondence

* `unify.tex`, lines 434–460 (`def:empty-subst`, `def:blackhole`, `def:isproper`,
  `prop:cons-dist`, `prop:nonatom-apply`, `prop:distr-tup`, `prop:distr-set`, `def:subst-eq`,
  `prop:subst-eq-vars`): `ProperSubst`, `Subst`, `Subst.empty`, `Subst.IsProper`, `SExpr.apply`,
  `SExpr.applySet`, `Subst.ext_iff`, `Subst.eq_iff_forall_var_apply_eq_of_isProper`.
* `unify.tex`, lines 462–507 (`prop:subst-propsubexp`, `prop-subst-subexp`, `prop-distr-vars`,
  `def:dom`, `def:range`, `def:subst-vars`, `def:miss`, `prop:dom-apply`, `prop:range-apply`,
  `prop:substs-agree-vars`): `SExpr.OccursProperly.apply_of_isProper`, `SExpr.OccursIn.apply`,
  `Subst.applyVarSet`, `Subst.applyVarSet_vars`, `Subst.dom`, `Subst.range`, `Subst.vars`,
  `Subst.Misses`, `Subst.apply_eq_apply_iff_forall_mem_vars_of_isProper`.
* `unify.tex`, lines 510–548 & 3356, 3404 (`def:subst-add`, `prop:repl-ident`,
  `prop:repl-nonocc`, `prop-repl-dom`, `prop-repl-range`, `prop:subst-comp`, `prop:comp-emp`,
  `prop:comp-assoc`, `prop-domain-comp`, `prop-range-comp`): `Subst.add`, `Subst.single`,
  `Subst.replacement`, `Subst.comp`, `Subst.dom_comp_subset`, `Subst.range_comp_subset`,
  `Subst.comp_single_swap_strict`.
* `unify.tex`, lines 550–585 (`def:idem`, `prop:idem-dom-ran`, `prop:vars-range-subset`,
  `prop:vars-range-proper-subset`): `Subst.ofPerm`, `Subst.IsPermutation`, `Subst.permInv`,
  `Subst.exists_standardizeApart`, `Subst.exists_standardizeApart_single`, `Subst.IsIdempotent`,
  `Subst.isIdempotent_iff_disjoint_dom_range`, `Subst.vars_apply_subset`,
  `Subst.vars_apply_union_range_ssubset`.

## Formalization Notes

* In `unify.tex`, lines 3592–3595, the deductive-tableau derivation invokes the range property
  of replacement as `is-var(X) ⇒ range({X ↦ E}) = vars(E)` without the distinctness guard `X ≠ E`
  stated at line 524 (`{x ↦ x} = {}`). When `E = X` is a variable,
  `range({X ↦ X}) = range({}) = ∅ ≠ {X} = vars(X)` (`Subst.range_replacement_self_ne_vars`). The
  tableau step at lines 3588–3614 only requires `range({X ↦ E}) ⊆ vars(E)`, which holds
  unconditionally (`Subst.range_single_subset`, `Subst.range_replacement_subset`).
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe u v

/-! ### Proper and Improper Substitutions -/

/-- A proper substitution over constants `C` and variables `V`, represented by its action on
variables together with finiteness of the set of moved variables. -/
@[ext]
structure ProperSubst (C : Type u) (V : Type v) : Type (max u v) where
  /-- Action of the proper substitution on variables. -/
  toFun : V → SExpr C V
  /-- Only finitely many variables are mapped to an expression distinct from themselves. -/
  finite_dom : {x : V | toFun x ≠ .var x}.Finite

/-- Substitutions over constants `C` and variables `V`: either the improper failure substitution
`fail` (`⊥`) or a `proper` substitution. -/
inductive Subst (C : Type u) (V : Type v) : Type (max u v)
  /-- The improper failure substitution `⊥`. -/
  | fail : Subst C V
  /-- A proper substitution wrapped as a `Subst`. -/
  | proper (σ : ProperSubst C V) : Subst C V

namespace ProperSubst

variable {C : Type u} {V : Type v}

/-- Identity proper substitution leaving every variable unchanged. -/
def empty : ProperSubst C V where
  toFun := SExpr.var
  finite_dom := by simp

/-- Applying `ProperSubst.empty` to a variable returns that variable. -/
@[simp, grind =]
theorem empty_toFun (x : V) : (ProperSubst.empty : ProperSubst C V).toFun x = .var x := rfl

end ProperSubst

namespace Subst

variable {C : Type u} {V : Type v}

/-- The empty substitution `{}` leaving every expression unchanged. -/
def empty : Subst C V := .proper ⟨SExpr.var, by simp⟩

/-- Definitional unfolding of `Subst.empty`. -/
theorem empty_def : (Subst.empty : Subst C V) = .proper ⟨SExpr.var, by simp⟩ := rfl

/-- Predicate characterizing proper substitutions (`is-proper(θ) ↔ θ ≠ ⊥`). -/
def IsProper (θ : Subst C V) : Prop := θ ≠ .fail

/-- Definitional unfolding of `Subst.IsProper`. -/
theorem isProper_def (θ : Subst C V) : θ.IsProper = (θ ≠ .fail) := rfl

/-- A substitution is proper if and only if it is distinct from `Subst.fail`. -/
@[grind =]
theorem isProper_iff_ne_fail {θ : Subst C V} : θ.IsProper ↔ θ ≠ .fail := Iff.rfl

/-- A substitution is proper if and only if it is constructed via `Subst.proper`. -/
theorem isProper_iff_exists_proper {θ : Subst C V} :
    θ.IsProper ↔ ∃ σ : ProperSubst C V, θ = .proper σ := by
  cases θ with
  | fail => simp [IsProper]
  | proper σ => exact ⟨fun _ => ⟨σ, rfl⟩, fun _ => by simp [IsProper]⟩

/-- The failure substitution `⊥` is not proper. -/
@[simp, grind .]
theorem not_isProper_fail : ¬ (Subst.fail : Subst C V).IsProper := fun h => h rfl

/-- Every `Subst.proper σ` satisfies `IsProper`. -/
@[simp, grind .]
theorem isProper_proper (σ : ProperSubst C V) : (Subst.proper σ).IsProper := fun h => by cases h

/-- The empty substitution `{}` is proper. -/
@[simp, grind .]
theorem isProper_empty : (Subst.empty : Subst C V).IsProper := isProper_proper _

/-- The empty substitution is distinct from `Subst.fail`. -/
@[simp]
theorem empty_ne_fail : (Subst.empty : Subst C V) ≠ .fail := isProper_empty

/-- Injectivity of `Subst.proper`. -/
@[grind =]
theorem proper_inj {σ₁ σ₂ : ProperSubst C V} :
    (Subst.proper σ₁ : Subst C V) = .proper σ₂ ↔ σ₁ = σ₂ :=
  ⟨fun h => by injection h, congrArg Subst.proper⟩

end Subst

/-! ### Application of Substitutions and Distributivity -/

namespace SExpr

variable {C : Type u} {V : Type v}

/-- Apply a proper substitution `σ` recursively to a symbolic expression `e`, replacing each
variable `x` simultaneously with `σ.toFun x`. -/
def applyProper (σ : ProperSubst C V) : SExpr C V → SExpr C V
  | .const c => .const c
  | .var x => σ.toFun x
  | .cons d e => .cons (applyProper σ d) (applyProper σ e)

/-- Result `e ◁ θ` of applying a substitution `θ` to a symbolic expression `e`: `Subst.fail` maps
every expression to `SExpr.blackHole`, whereas `Subst.proper σ` replaces variables simultaneously
via `σ.toFun`. -/
def apply (e : SExpr C V) (θ : Subst C V) : SExpr C V :=
  match θ with
  | .fail => .blackHole
  | .proper σ => applyProper σ e

/-- Black-hole property of the improper failure substitution (`e ◁ ⊥ = *`). -/
@[simp, grind =]
theorem apply_fail (e : SExpr C V) : e.apply .fail = .blackHole := rfl

/-- Applying `Subst.proper σ` to a constant fixes the constant. -/
@[simp, grind =]
theorem const_apply_proper (c : SConst C) (σ : ProperSubst C V) :
    (SExpr.const c : SExpr C V).apply (.proper σ) = .const c := rfl

/-- Applying `Subst.proper σ` to a variable `x` evaluates `σ.toFun x`. -/
@[simp, grind =]
theorem var_apply_proper (x : V) (σ : ProperSubst C V) :
    (SExpr.var x : SExpr C V).apply (.proper σ) = σ.toFun x := rfl

/-- Applying `Subst.proper σ` distributes over `SExpr.cons`. -/
@[simp, grind =]
theorem cons_apply_proper (d e : SExpr C V) (σ : ProperSubst C V) :
    (SExpr.cons d e).apply (.proper σ) = .cons (d.apply (.proper σ)) (e.apply (.proper σ)) := rfl

/-- Empty-substitution identity property (`e ◁ {} = e`). -/
@[simp, grind =]
theorem apply_empty (e : SExpr C V) : e.apply .empty = e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | cons _ _ ihd ihe => exact congrArg₂ SExpr.cons ihd ihe

/-- Proper substitutions fix every constant expression. -/
@[simp, grind =]
theorem const_apply_of_isProper (c : SConst C) {θ : Subst C V} (hθ : θ.IsProper) :
    (SExpr.const c : SExpr C V).apply θ = .const c := by
  rcases Subst.isProper_iff_exists_proper.mp hθ with ⟨σ, rfl⟩; rfl

/-- Proper substitutions fix `SExpr.nil`. -/
@[simp, grind =]
theorem nil_apply_of_isProper {θ : Subst C V} (hθ : θ.IsProper) :
    (SExpr.nil : SExpr C V).apply θ = .nil := by rw [nil_def, const_apply_of_isProper _ hθ]

/-- Every substitution—proper or improper—fixes `SExpr.blackHole`. -/
@[simp, grind =]
theorem blackHole_apply (θ : Subst C V) :
    (SExpr.blackHole : SExpr C V).apply θ = .blackHole := by cases θ <;> rfl

/-- Distributivity of proper substitutions over `SExpr.cons` (`(d • e) ◁ θ = (d ◁ θ) • (e ◁ θ)`). -/
@[simp, grind =]
theorem cons_apply_of_isProper (d e : SExpr C V) {θ : Subst C V} (hθ : θ.IsProper) :
    (SExpr.cons d e).apply θ = .cons (d.apply θ) (e.apply θ) := by
  rcases Subst.isProper_iff_exists_proper.mp hθ with ⟨σ, rfl⟩; rfl

/-- Apply left-right property: applying a proper substitution to a nonatomic expression distributes
over `left` and `right`. -/
theorem apply_eq_cons_left_right_of_not_isAtom {e : SExpr C V} {θ : Subst C V}
    (he : ¬ e.IsAtom) (hθ : θ.IsProper) :
    e.apply θ = .cons (e.left.apply θ) (e.right.apply θ) := by
  rcases not_isAtom_iff_exists_cons.mp he with ⟨d₁, d₂, rfl⟩
  simp [cons_apply_of_isProper _ _ hθ]

/-- Applying a proper substitution to a nonatomic expression yields a nonatomic expression. -/
theorem not_isAtom_apply_of_not_isAtom_of_isProper {e : SExpr C V} {θ : Subst C V}
    (he : ¬ e.IsAtom) (hθ : θ.IsProper) : ¬ (e.apply θ).IsAtom := by
  rw [apply_eq_cons_left_right_of_not_isAtom he hθ]; exact not_isAtom_cons _ _

/-- Applying any substitution (including `Subst.fail`) to a constant yields a constant. -/
theorem isConst_apply_of_isConst {e : SExpr C V} (he : e.IsConst) (θ : Subst C V) :
    (e.apply θ).IsConst := by
  rcases isConst_iff.mp he with ⟨c, rfl⟩; cases θ <;> simp

/-- Proper substitutions fix every expression satisfying `IsConst`. -/
theorem apply_eq_self_of_isConst_of_isProper {e : SExpr C V} {θ : Subst C V}
    (he : e.IsConst) (hθ : θ.IsProper) : e.apply θ = e := by
  rcases isConst_iff.mp he with ⟨c, rfl⟩; exact const_apply_of_isProper c hθ

/-- Distributivity of proper substitutions over Lisp-style tuples
(`⟨e₁, ..., eₙ⟩ ◁ θ = ⟨e₁ ◁ θ, ..., eₙ ◁ θ⟩`). -/
@[simp, grind =]
theorem tuple_apply_of_isProper (es : List (SExpr C V)) {θ : Subst C V} (hθ : θ.IsProper) :
    (tuple es).apply θ = tuple (es.map (·.apply θ)) := by
  induction es with
  | nil => exact nil_apply_of_isProper hθ
  | cons e es ih => simp [cons_apply_of_isProper _ _ hθ, ih]

/-- Distributivity of proper substitutions over singleton tuples. -/
@[grind =]
theorem singletonTuple_apply_of_isProper (e : SExpr C V) {θ : Subst C V} (hθ : θ.IsProper) :
    (singletonTuple e).apply θ = singletonTuple (e.apply θ) := by
  rw [singletonTuple_def, tuple_apply_of_isProper _ hθ]; rfl

/-- Distributivity of proper substitutions over ordered pairs. -/
@[grind =]
theorem pair_apply_of_isProper (e₁ e₂ : SExpr C V) {θ : Subst C V} (hθ : θ.IsProper) :
    (pair e₁ e₂).apply θ = pair (e₁.apply θ) (e₂.apply θ) := by
  rw [pair_def, tuple_apply_of_isProper _ hθ]; rfl

/-- Distributivity of proper substitutions over ordered triples. -/
@[grind =]
theorem triple_apply_of_isProper (e₁ e₂ e₃ : SExpr C V) {θ : Subst C V} (hθ : θ.IsProper) :
    (triple e₁ e₂ e₃).apply θ = triple (e₁.apply θ) (e₂.apply θ) (e₃.apply θ) := by
  rw [triple_def, tuple_apply_of_isProper _ hθ]; rfl

/-- Elementwise application of a substitution `θ` to a set of expressions (`S ◁ θ`). -/
def applySet (S : Set (SExpr C V)) (θ : Subst C V) : Set (SExpr C V) := (·.apply θ) '' S

/-- Definitional unfolding of `SExpr.applySet`. -/
theorem applySet_def (S : Set (SExpr C V)) (θ : Subst C V) : applySet S θ = (·.apply θ) '' S := rfl

/-- Membership in `SExpr.applySet S θ`. -/
@[simp]
theorem mem_applySet_iff {d : SExpr C V} {S : Set (SExpr C V)} {θ : Subst C V} :
    d ∈ applySet S θ ↔ ∃ e ∈ S, e.apply θ = d := Iff.rfl

/-- Applying a substitution to the empty expression set yields `∅`. -/
@[simp]
theorem applySet_empty (θ : Subst C V) : applySet (∅ : Set (SExpr C V)) θ = ∅ := by
  simp [applySet_def]

/-- Applying a substitution to a singleton expression set `{e}` yields `{e.apply θ}`. -/
@[simp]
theorem applySet_singleton (e : SExpr C V) (θ : Subst C V) :
    applySet ({e} : Set (SExpr C V)) θ = {e.apply θ} := by simp [applySet_def]

/-- Distributivity of `SExpr.applySet` over `insert`. -/
@[simp]
theorem applySet_insert (e : SExpr C V) (S : Set (SExpr C V)) (θ : Subst C V) :
    applySet (insert e S) θ = insert (e.apply θ) (applySet S θ) := by simp [applySet_def]

/-- Distributivity of `SExpr.applySet` over binary set union. -/
@[simp]
theorem applySet_union (S₁ S₂ : Set (SExpr C V)) (θ : Subst C V) :
    applySet (S₁ ∪ S₂) θ = applySet S₁ θ ∪ applySet S₂ θ := by simp [applySet_def, Set.image_union]

/-- Applying `Subst.empty` to a set of expressions leaves it unchanged. -/
@[simp]
theorem applySet_empty_subst (S : Set (SExpr C V)) : applySet S .empty = S := by simp [applySet_def]

/-! ### Subexpression Preservation under Application -/

/-- Applying any substitution preserves reflexive subexpression occurrence
(`e₁ ε̲ e₂ ⇒ (e₁ ◁ θ) ε̲ (e₂ ◁ θ)`). -/
theorem OccursIn.apply {e₁ e₂ : SExpr C V} (θ : Subst C V) (h : e₁.OccursIn e₂) :
    (e₁.apply θ).OccursIn (e₂.apply θ) := by
  cases θ with
  | fail => simp
  | proper σ =>
    induction e₂ with
    | const _ => rcases occursIn_const_iff.mp h with rfl; exact occursIn_refl _
    | var _ => rcases occursIn_var_iff.mp h with rfl; exact occursIn_refl _
    | cons a b iha ihb =>
      rcases occursIn_cons_iff.mp h with (ha | hb) | rfl
      · rw [cons_apply_proper]; exact occursIn_cons_iff.mpr (Or.inl (Or.inl (iha ha)))
      · rw [cons_apply_proper]; exact occursIn_cons_iff.mpr (Or.inl (Or.inr (ihb hb)))
      · exact occursIn_refl _

/-- Applying a proper substitution preserves proper subexpression occurrence
(`e₁ ε e₂ ⇒ (e₁ ◁ θ) ε (e₂ ◁ θ)`). -/
theorem OccursProperly.apply_of_isProper {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (hθ : θ.IsProper) (h : e₁.OccursProperly e₂) :
    (e₁.apply θ).OccursProperly (e₂.apply θ) := by
  rcases Subst.isProper_iff_exists_proper.mp hθ with ⟨σ, rfl⟩
  induction e₂ with
  | const _ => exact False.elim (not_occursProperly_const _ _ h)
  | var _ => exact False.elim (not_occursProperly_var _ _ h)
  | cons a b _ _ =>
    simp only [cons_apply_proper, occursProperly_cons_iff] at h ⊢
    exact h.elim (fun ha => Or.inl (ha.apply (.proper σ)))
      (fun hb => Or.inr (hb.apply (.proper σ)))

end SExpr

/-! ### Extensionality and Distributivity of `vars` -/

namespace Subst

variable {C : Type u} {V : Type v}

/-- Unconditional extensionality of substitutions: two substitutions are equal if and only if they
have the same effect on every symbolic expression, even when `C` or `V` is empty. -/
theorem ext_iff {θ₁ θ₂ : Subst C V} :
    θ₁ = θ₂ ↔ ∀ e : SExpr C V, e.apply θ₁ = e.apply θ₂ := by
  refine ⟨fun h e => h ▸ rfl, fun h => ?_⟩
  cases θ₁ with
  | fail =>
    cases θ₂ with
    | fail => rfl
    | proper σ₂ =>
      have hc := h (.cons .blackHole .blackHole)
      simp only [SExpr.apply_fail, SExpr.cons_apply_proper, SExpr.blackHole_apply] at hc
      exact False.elim (SExpr.ne_cons_of_isAtom SExpr.isAtom_blackHole _ _ hc)
  | proper σ₁ =>
    cases θ₂ with
    | fail =>
      have hc := h (.cons .blackHole .blackHole)
      simp only [SExpr.cons_apply_proper, SExpr.blackHole_apply, SExpr.apply_fail] at hc
      exact False.elim (SExpr.ne_cons_of_isAtom SExpr.isAtom_blackHole _ _ hc.symm)
    | proper σ₂ =>
      rw [proper_inj]; ext x; simpa using h (.var x)

/-- Two substitutions that agree on every symbolic expression are equal. -/
@[ext]
theorem ext {θ₁ θ₂ : Subst C V} (h : ∀ e : SExpr C V, e.apply θ₁ = e.apply θ₂) : θ₁ = θ₂ :=
  ext_iff.mpr h

/-- Variable equality property: two proper substitutions are equal if and only if they agree on all
variables. -/
theorem eq_iff_forall_var_apply_eq_of_isProper {θ₁ θ₂ : Subst C V}
    (h₁ : θ₁.IsProper) (h₂ : θ₂.IsProper) :
    θ₁ = θ₂ ↔ ∀ x : V, (SExpr.var x : SExpr C V).apply θ₁ = (SExpr.var x).apply θ₂ := by
  rcases isProper_iff_exists_proper.mp h₁ with ⟨σ₁, rfl⟩
  rcases isProper_iff_exists_proper.mp h₂ with ⟨σ₂, rfl⟩
  simp [ProperSubst.ext_iff, funext_iff]

/-- Action `v ◁ θ` of a substitution `θ` on a set of variables `v`, collecting all variables that
occur in `(SExpr.var x).apply θ` for `x ∈ v`. -/
def applyVarSet (v : Set V) (θ : Subst C V) : Set V :=
  ⋃ x ∈ v, ((SExpr.var x : SExpr C V).apply θ).vars

/-- Definitional unfolding of `Subst.applyVarSet`. -/
theorem applyVarSet_def (v : Set V) (θ : Subst C V) :
    applyVarSet v θ = ⋃ x ∈ v, ((SExpr.var x : SExpr C V).apply θ).vars := rfl

/-- Membership characterization for `Subst.applyVarSet`. -/
@[simp]
theorem mem_applyVarSet_iff {y : V} {v : Set V} {θ : Subst C V} :
    y ∈ applyVarSet v θ ↔ ∃ x ∈ v, y ∈ ((SExpr.var x : SExpr C V).apply θ).vars := by
  simp [applyVarSet_def]

/-- Applying any substitution to the empty variable set yields `∅`. -/
@[simp]
theorem applyVarSet_empty (θ : Subst C V) : applyVarSet (∅ : Set V) θ = ∅ := by
  simp [applyVarSet_def]

/-- Applying `θ` to a singleton variable set `{x}` yields `((SExpr.var x).apply θ).vars`. -/
@[simp]
theorem applyVarSet_singleton (x : V) (θ : Subst C V) :
    applyVarSet ({x} : Set V) θ = ((SExpr.var x : SExpr C V).apply θ).vars := by
  simp [applyVarSet_def]

/-- Distributivity of `Subst.applyVarSet` over binary union of variable sets. -/
@[simp]
theorem applyVarSet_union (v₁ v₂ : Set V) (θ : Subst C V) :
    applyVarSet (v₁ ∪ v₂) θ = applyVarSet v₁ θ ∪ applyVarSet v₂ θ := by
  ext y; simp [or_and_right, exists_or]

/-- Applying `Subst.fail` to any variable set yields `∅`. -/
@[simp]
theorem applyVarSet_fail (v : Set V) : applyVarSet v (.fail : Subst C V) = ∅ := by
  simp [applyVarSet_def]

/-- Applying `Subst.empty` to any variable set leaves it unchanged. -/
@[simp]
theorem applyVarSet_empty_subst (v : Set V) : applyVarSet v (.empty : Subst C V) = v := by
  ext y; simp

/-- Monotonicity of `Subst.applyVarSet` in the variable set. -/
theorem applyVarSet_mono {v₁ v₂ : Set V} (h : v₁ ⊆ v₂) (θ : Subst C V) :
    applyVarSet v₁ θ ⊆ applyVarSet v₂ θ := by
  intro y hy
  rcases mem_applyVarSet_iff.mp hy with ⟨x, hx, hyx⟩
  exact mem_applyVarSet_iff.mpr ⟨x, h hx, hyx⟩

/-- Applying a substitution to a finite set of variables yields a finite set of variables. -/
theorem finite_applyVarSet {v : Set V} (hv : v.Finite) (θ : Subst C V) :
    (applyVarSet v θ).Finite :=
  hv.biUnion fun x _ => SExpr.finite_vars ((SExpr.var x).apply θ)

/-- Distributivity of `vars` over substitution application (`vars(e) ◁ θ = vars(e ◁ θ)`), holding
unconditionally for both proper and improper substitutions. -/
@[simp, grind =]
theorem applyVarSet_vars (e : SExpr C V) (θ : Subst C V) :
    applyVarSet e.vars θ = (e.apply θ).vars := by
  cases θ with
  | fail => simp
  | proper σ =>
    induction e with
    | const _ => simp
    | var _ => simp
    | cons _ _ ihd ihe => simp [ihd, ihe]

/-- Distributivity of binary `varsPair` over substitution application. -/
@[grind =]
theorem applyVarSet_varsPair (e₁ e₂ : SExpr C V) (θ : Subst C V) :
    applyVarSet (SExpr.varsPair e₁ e₂) θ = SExpr.varsPair (e₁.apply θ) (e₂.apply θ) := by simp

/-- Distributivity of multi-argument `varsList` over substitution application
(`vars(e₁, ..., eₙ) ◁ θ = vars(e₁ ◁ θ, ..., eₙ ◁ θ)`). -/
@[simp]
theorem applyVarSet_varsList (es : List (SExpr C V)) (θ : Subst C V) :
    applyVarSet (SExpr.varsList es) θ = SExpr.varsList (es.map (·.apply θ)) := by
  induction es with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Distributivity of set-level `varsSet` over substitution application. -/
@[simp]
theorem applyVarSet_varsSet (S : Set (SExpr C V)) (θ : Subst C V) :
    applyVarSet (SExpr.varsSet S) θ = SExpr.varsSet (SExpr.applySet S θ) := by
  ext y
  simp only [mem_applyVarSet_iff, SExpr.mem_varsSet_iff, SExpr.mem_applySet_iff]
  refine ⟨fun ⟨x, ⟨e, heS, hxe⟩, hyx⟩ => ⟨e.apply θ, ⟨e, heS, rfl⟩, ?_⟩,
    fun ⟨_, ⟨e, heS, rfl⟩, hy⟩ => ?_⟩
  · rw [← applyVarSet_vars]; exact mem_applyVarSet_iff.mpr ⟨x, hxe, hyx⟩
  · rw [← applyVarSet_vars] at hy
    rcases mem_applyVarSet_iff.mp hy with ⟨x, hxe, hyx⟩
    exact ⟨x, ⟨e, heS, hxe⟩, hyx⟩

/-! ### Domain, Range, Variables, Misses, and Agreement -/

/-- Domain `dom(θ)` of a substitution: the set of replaced variables for a proper substitution,
and `∅` for `Subst.fail`. -/
def dom : Subst C V → Set V
  | .fail => ∅
  | .proper σ => {x : V | σ.toFun x ≠ .var x}

/-- Range `range(θ)` of a substitution: the set of variables occurring in expressions introduced
for variables in `dom(θ)`, and `∅` for `Subst.fail`. -/
def range : Subst C V → Set V
  | .fail => ∅
  | .proper σ => ⋃ x ∈ {y : V | σ.toFun y ≠ .var y}, (σ.toFun x).vars

/-- Set of all variables `vars(θ) = dom(θ) ∪ range(θ)` associated with a substitution. -/
def vars (θ : Subst C V) : Set V := θ.dom ∪ θ.range

/-- Definitional unfolding of `Subst.vars`. -/
theorem vars_def (θ : Subst C V) : θ.vars = θ.dom ∪ θ.range := rfl

/-- The domain of `Subst.fail` is empty. -/
@[simp, grind =]
theorem dom_fail : (Subst.fail : Subst C V).dom = ∅ := rfl

/-- The range of `Subst.fail` is empty. -/
@[simp, grind =]
theorem range_fail : (Subst.fail : Subst C V).range = ∅ := rfl

/-- The variable set of `Subst.fail` is empty. -/
@[simp, grind =]
theorem vars_fail : (Subst.fail : Subst C V).vars = ∅ := by simp [vars_def]

/-- Unfolding `Subst.dom` on `Subst.proper σ`. -/
@[simp]
theorem dom_proper (σ : ProperSubst C V) :
    (Subst.proper σ).dom = {x : V | σ.toFun x ≠ .var x} := rfl

/-- Unfolding `Subst.range` on `Subst.proper σ`. -/
@[simp]
theorem range_proper (σ : ProperSubst C V) :
    (Subst.proper σ).range = ⋃ x ∈ {y : V | σ.toFun y ≠ .var y}, (σ.toFun x).vars := rfl

/-- The domain of `Subst.empty` is empty. -/
@[simp, grind =]
theorem dom_empty : (Subst.empty : Subst C V).dom = ∅ := by simp [empty_def]

/-- The range of `Subst.empty` is empty. -/
@[simp, grind =]
theorem range_empty : (Subst.empty : Subst C V).range = ∅ := by simp [empty_def]

/-- The variable set of `Subst.empty` is empty. -/
@[simp, grind =]
theorem vars_empty : (Subst.empty : Subst C V).vars = ∅ := by simp [vars_def]

/-- The domain of a substitution is contained in its variable set (`dom(θ) ⊆ vars(θ)`). -/
theorem dom_subset_vars (θ : Subst C V) : θ.dom ⊆ θ.vars := Set.subset_union_left

/-- The range of a substitution is contained in its variable set (`range(θ) ⊆ vars(θ)`). -/
theorem range_subset_vars (θ : Subst C V) : θ.range ⊆ θ.vars := Set.subset_union_right

/-- Every substitution has a finite domain. -/
theorem finite_dom (θ : Subst C V) : θ.dom.Finite := by
  cases θ with
  | fail => exact Set.finite_empty
  | proper σ => exact σ.finite_dom

/-- Every substitution has a finite range. -/
theorem finite_range (θ : Subst C V) : θ.range.Finite := by
  cases θ with
  | fail => exact Set.finite_empty
  | proper σ => exact σ.finite_dom.biUnion fun x _ => SExpr.finite_vars (σ.toFun x)

/-- Every substitution involves only finitely many variables in total. -/
theorem finite_vars (θ : Subst C V) : θ.vars.Finite := θ.finite_dom.union θ.finite_range

/-- Domain-application characterization for proper substitutions (`u ∈ dom(θ) ↔ u ◁ θ ≠ u`). -/
theorem mem_dom_iff_of_isProper {θ : Subst C V} (hθ : θ.IsProper) {u : V} :
    u ∈ θ.dom ↔ (SExpr.var u : SExpr C V).apply θ ≠ .var u := by
  rcases isProper_iff_exists_proper.mp hθ with ⟨σ, rfl⟩; simp

/-- If `u ∉ dom(θ)` for a proper substitution `θ`, then `θ` fixes `SExpr.var u`. -/
theorem var_apply_eq_of_notMem_dom_of_isProper {θ : Subst C V} (hθ : θ.IsProper)
    {u : V} (hu : u ∉ θ.dom) :
    (SExpr.var u : SExpr C V).apply θ = .var u := by
  by_contra hne; exact hu ((mem_dom_iff_of_isProper hθ).mpr hne)

/-- A proper substitution has empty domain if and only if it equals `Subst.empty`. -/
theorem dom_eq_empty_iff_of_isProper {θ : Subst C V} (hθ : θ.IsProper) :
    θ.dom = ∅ ↔ θ = .empty := by
  rw [eq_iff_forall_var_apply_eq_of_isProper hθ isProper_empty, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x => ?_, fun h x hx => ?_⟩
  · simpa using var_apply_eq_of_notMem_dom_of_isProper hθ (h x)
  · have hx' := (mem_dom_iff_of_isProper hθ).mp hx; simp [h x] at hx'

/-- Characterization of `range(θ)` in terms of `vars` of images of domain variables, holding
unconditionally for all substitutions. -/
theorem mem_range_iff_mem_vars {θ : Subst C V} {v : V} :
    v ∈ θ.range ↔ ∃ u ∈ θ.dom, v ∈ ((SExpr.var u : SExpr C V).apply θ).vars := by
  cases θ <;> simp

/-- Range-application characterization (`v ∈ range(θ) ↔ ∃ u ∈ dom(θ), v ε̲ (u ◁ θ)`), holding
unconditionally for all substitutions. -/
theorem mem_range_iff {θ : Subst C V} {v : V} :
    v ∈ θ.range ↔
      ∃ u ∈ θ.dom, (SExpr.var v : SExpr C V).OccursIn ((SExpr.var u).apply θ) := by
  simp_rw [mem_range_iff_mem_vars, SExpr.mem_vars_iff_var_occursIn]

/-- The range of any substitution equals `applyVarSet θ.dom θ`. -/
theorem range_eq_applyVarSet_dom (θ : Subst C V) :
    θ.range = applyVarSet θ.dom θ := by ext v; simp [mem_range_iff_mem_vars]

/-- Agreement property: two proper substitutions agree on an expression `e` if and only if they
agree on every variable occurring in `e`. -/
theorem apply_eq_apply_iff_forall_mem_vars_of_isProper {θ₁ θ₂ : Subst C V} {e : SExpr C V}
    (h₁ : θ₁.IsProper) (h₂ : θ₂.IsProper) :
    e.apply θ₁ = e.apply θ₂ ↔
      ∀ v ∈ e.vars, (SExpr.var v : SExpr C V).apply θ₁ = (SExpr.var v).apply θ₂ := by
  rcases isProper_iff_exists_proper.mp h₁ with ⟨σ₁, rfl⟩
  rcases isProper_iff_exists_proper.mp h₂ with ⟨σ₂, rfl⟩
  induction e with
  | const _ => simp
  | var _ => simp
  | cons d e ihd ihe =>
    simp only [SExpr.cons_apply_proper, SExpr.cons.injEq, SExpr.vars_cons, Set.mem_union]
    rw [ihd, ihe]
    exact ⟨fun ⟨hd, he⟩ v hv => hv.elim (hd v) (he v),
      fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩⟩

/-- Predicate `misses(θ, e)` stating that applying `θ` to `e` leaves `e` unchanged (`e ◁ θ = e`). -/
def Misses (θ : Subst C V) (e : SExpr C V) : Prop := e.apply θ = e

/-- Definitional unfolding of `Subst.Misses`. -/
theorem misses_def (θ : Subst C V) (e : SExpr C V) : θ.Misses e = (e.apply θ = e) := rfl

/-- Characterization of `Subst.Misses` as fixed-point application. -/
@[grind =]
theorem misses_iff {θ : Subst C V} {e : SExpr C V} : θ.Misses e ↔ e.apply θ = e := Iff.rfl

/-- The empty substitution misses every expression. -/
@[simp, grind .]
theorem misses_empty (e : SExpr C V) : (Subst.empty : Subst C V).Misses e := SExpr.apply_empty e

/-- The failure substitution does not miss any expression distinct from `SExpr.blackHole`. -/
@[simp]
theorem not_misses_fail_of_ne_blackHole {e : SExpr C V} (he : e ≠ .blackHole) :
    ¬ (Subst.fail : Subst C V).Misses e := by simp [misses_iff, he.symm]

/-- A proper substitution misses `e` if and only if its domain is disjoint from `e.vars`. -/
theorem misses_iff_disjoint_dom_vars_of_isProper {θ : Subst C V} {e : SExpr C V}
    (hθ : θ.IsProper) : θ.Misses e ↔ Disjoint θ.dom e.vars := by
  rw [misses_iff]
  conv_lhs => rhs; rw [← SExpr.apply_empty e]
  rw [apply_eq_apply_iff_forall_mem_vars_of_isProper hθ isProper_empty, Set.disjoint_right]
  refine ⟨fun h v hve hvd => ?_, fun h v hve => ?_⟩
  · have hv := h v hve; rw [SExpr.apply_empty] at hv
    exact (mem_dom_iff_of_isProper hθ).mp hvd hv
  · rw [SExpr.apply_empty]; exact var_apply_eq_of_notMem_dom_of_isProper hθ (h hve)

/-- A proper substitution misses an ordered pair `⟨e₁, e₂⟩` if and only if it misses both `e₁`
and `e₂`. -/
theorem misses_pair_iff_of_isProper {θ : Subst C V} {e₁ e₂ : SExpr C V} (hθ : θ.IsProper) :
    θ.Misses (.pair e₁ e₂) ↔ θ.Misses e₁ ∧ θ.Misses e₂ := by
  simp only [misses_iff_disjoint_dom_vars_of_isProper hθ, SExpr.vars_pair,
    Set.disjoint_union_right]

/-- A proper substitution misses a tuple `⟨e₁, ..., eₙ⟩` if and only if it misses every element. -/
theorem misses_tuple_iff_of_isProper {θ : Subst C V} {es : List (SExpr C V)} (hθ : θ.IsProper) :
    θ.Misses (.tuple es) ↔ ∀ e ∈ es, θ.Misses e := by
  induction es with
  | nil => simp [misses_iff, SExpr.nil_apply_of_isProper hθ]
  | cons e es ih =>
    simp only [SExpr.tuple_cons, misses_iff, SExpr.cons_apply_of_isProper _ _ hθ,
      SExpr.cons.injEq, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- If `θ` misses `e`, then `applyVarSet e.vars θ = e.vars` (unconditionally for all `θ`). -/
theorem applyVarSet_vars_of_misses {θ : Subst C V} {e : SExpr C V} (h : θ.Misses e) :
    applyVarSet e.vars θ = e.vars := by rw [applyVarSet_vars, h]

/-! ### Replacement `{x ↦ e}` and Parallel Addition `θ₁ ⊎ θ₂` -/

/-- Single-variable replacement substitution `{x ↦ e}`, mapping `x` to `e` and leaving all other
variables unchanged (reducing to `Subst.empty` when `e = .var x`). -/
noncomputable def single (x : V) (e : SExpr C V) : Subst C V := by
  classical
  exact .proper ⟨fun y => if y = x then e else .var y,
    (Set.finite_singleton x).subset fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy
      by_contra hne; have hyx : y ≠ x := hne; simp [hyx] at hy⟩

/-- Every single-variable replacement `{x ↦ e}` is a proper substitution. -/
@[simp, grind .]
theorem isProper_single (x : V) (e : SExpr C V) : (single x e).IsProper := by
  unfold single; exact isProper_proper _

/-- Replacement identity property (`x ◁ {x ↦ e} = e`). -/
@[simp, grind =]
theorem var_apply_single_self (x : V) (e : SExpr C V) :
    (SExpr.var x : SExpr C V).apply (single x e) = e := by unfold single; simp

/-- Applying `{x ↦ e}` to a variable `y ≠ x` leaves `y` unchanged. -/
theorem var_apply_single_of_ne {x y : V} (e : SExpr C V) (h : y ≠ x) :
    (SExpr.var y : SExpr C V).apply (single x e) = .var y := by unfold single; simp [h]

/-- Trivial self-replacement `{x ↦ x}` equals `Subst.empty`. -/
@[simp, grind =]
theorem single_var_self (x : V) : (single x (.var x) : Subst C V) = .empty := by
  rw [eq_iff_forall_var_apply_eq_of_isProper (isProper_single _ _) isProper_empty]
  intro y; classical
  by_cases hy : y = x
  · subst hy; simp
  · simp [var_apply_single_of_ne _ hy]

/-- Replacement non-occurrence property: if `x` does not occur in `d`, then `d ◁ {x ↦ e} = d`. -/
theorem apply_single_of_not_occursIn {x : V} {d e : SExpr C V}
    (h : ¬ (SExpr.var x : SExpr C V).OccursIn d) : d.apply (single x e) = d := by
  conv_rhs => rw [← SExpr.apply_empty d]
  rw [apply_eq_apply_iff_forall_mem_vars_of_isProper (isProper_single x e) isProper_empty]
  intro y hyd
  have hyx : y ≠ x := by rintro rfl; exact h (SExpr.mem_vars_iff_var_occursIn.mp hyd)
  simp [var_apply_single_of_ne e hyx]

/-- If `x ∉ d.vars`, then `{x ↦ e}` leaves `d` unchanged. -/
theorem apply_single_of_notMem_vars {x : V} {d e : SExpr C V} (h : x ∉ d.vars) :
    d.apply (single x e) = d :=
  apply_single_of_not_occursIn fun hocc => h (SExpr.mem_vars_iff_var_occursIn.mpr hocc)

/-- The domain of `{x ↦ e}` is always a subset of `{x}`. -/
theorem dom_single_subset (x : V) (e : SExpr C V) : (single x e).dom ⊆ {x} := by
  intro y hy; rw [mem_dom_iff_of_isProper (isProper_single x e)] at hy
  by_contra hyx; exact hy (var_apply_single_of_ne e hyx)

/-- Domain property of replacement: if `e ≠ .var x`, then `dom({x ↦ e}) = {x}`. -/
theorem dom_single_of_ne {x : V} {e : SExpr C V} (h : e ≠ .var x) : (single x e).dom = {x} := by
  refine Set.Subset.antisymm (dom_single_subset x e) ?_
  rwa [Set.singleton_subset_iff, mem_dom_iff_of_isProper (isProper_single x e),
    var_apply_single_self]

/-- Range property of replacement: if `e ≠ .var x`, then `range({x ↦ e}) = vars(e)`. -/
theorem range_single_of_ne {x : V} {e : SExpr C V} (h : e ≠ .var x) :
    (single x e).range = e.vars := by
  rw [range_eq_applyVarSet_dom, dom_single_of_ne h, applyVarSet_singleton, var_apply_single_self]

/-- Unconditional range inclusion for replacement (`range({x ↦ e}) ⊆ vars(e)`), valid even when
`e = .var x`. -/
theorem range_single_subset (x : V) (e : SExpr C V) : (single x e).range ⊆ e.vars := by
  classical
  by_cases h : e = .var x
  · subst h; simp
  · rw [range_single_of_ne h]

/-- Expression-indexed replacement `{e₁ ↦ e₂}` used in the deductive-tableau synthesis rules:
when `e₁ = .var x` is a variable, it coincides with `Subst.single x e₂`; otherwise it defaults to
`Subst.empty`. -/
noncomputable def replacement (e₁ e₂ : SExpr C V) : Subst C V := by
  classical
  exact if h : e₁.IsVar then single (SExpr.isVar_iff.mp h).choose e₂ else .empty

/-- On variable expressions `SExpr.var x`, `Subst.replacement` agrees with `Subst.single`. -/
@[simp, grind =]
theorem replacement_var (x : V) (e : SExpr C V) : replacement (.var x) e = single x e := by
  unfold replacement; split_ifs with h
  · have hx : SExpr.var (SExpr.isVar_iff.mp h).choose = (SExpr.var x : SExpr C V) :=
      (SExpr.isVar_iff.mp h).choose_spec.symm
    rw [SExpr.var_inj.mp hx]
  · exact absurd (SExpr.isVar_var x) h

/-- On non-variable first arguments, `Subst.replacement` reduces to `Subst.empty`. -/
theorem replacement_of_not_isVar {e₁ e₂ : SExpr C V} (h : ¬ e₁.IsVar) :
    replacement e₁ e₂ = .empty := by unfold replacement; split_ifs; rfl

/-- Every expression-indexed replacement `{e₁ ↦ e₂}` is a proper substitution. -/
@[simp, grind .]
theorem isProper_replacement (e₁ e₂ : SExpr C V) : (replacement e₁ e₂).IsProper := by
  classical
  by_cases h : e₁.IsVar
  · rcases SExpr.isVar_iff.mp h with ⟨x, rfl⟩; simp
  · simp [replacement_of_not_isVar h]

/-- Trivial self-replacement `{e ↦ e}` equals `Subst.empty` for every expression `e`. -/
@[simp, grind =]
theorem replacement_self (e : SExpr C V) : replacement e e = .empty := by
  classical
  by_cases h : e.IsVar
  · rcases SExpr.isVar_iff.mp h with ⟨x, rfl⟩; simp
  · exact replacement_of_not_isVar h

/-- Tableau replacement identity property (`is-var(e₁) ⇒ e₁ ◁ {e₁ ↦ e₂} = e₂`). -/
theorem apply_replacement_self_of_isVar {e₁ : SExpr C V} (h : e₁.IsVar) (e₂ : SExpr C V) :
    e₁.apply (replacement e₁ e₂) = e₂ := by rcases SExpr.isVar_iff.mp h with ⟨x, rfl⟩; simp

/-- Tableau replacement non-occurrence property
(`is-var(e₁) ∧ ¬ (e₁ ε̲ d) ⇒ d ◁ {e₁ ↦ e₂} = d`). -/
theorem apply_replacement_of_isVar_of_not_occursIn {e₁ d e₂ : SExpr C V}
    (hv : e₁.IsVar) (hocc : ¬ e₁.OccursIn d) : d.apply (replacement e₁ e₂) = d := by
  rcases SExpr.isVar_iff.mp hv with ⟨x, rfl⟩
  rw [replacement_var]; exact apply_single_of_not_occursIn hocc

/-- Domain property of expression-indexed replacement when `e₁` is a variable distinct from `e₂`. -/
theorem dom_replacement_of_isVar_of_ne {e₁ e₂ : SExpr C V}
    (hv : e₁.IsVar) (hne : e₁ ≠ e₂) : (replacement e₁ e₂).dom = e₁.vars := by
  rcases SExpr.isVar_iff.mp hv with ⟨x, rfl⟩; simp [dom_single_of_ne hne.symm]

/-- Range property of expression-indexed replacement when `e₁` is a variable distinct from `e₂`. -/
theorem range_replacement_of_isVar_of_ne {e₁ e₂ : SExpr C V}
    (hv : e₁.IsVar) (hne : e₁ ≠ e₂) : (replacement e₁ e₂).range = e₂.vars := by
  rcases SExpr.isVar_iff.mp hv with ⟨x, rfl⟩; simp [range_single_of_ne hne.symm]

/-- Unconditional range inclusion `range({e₁ ↦ e₂}) ⊆ vars(e₂)`, justifying the tableau reduction
step even when `e₁ = e₂`. -/
theorem range_replacement_subset (e₁ e₂ : SExpr C V) : (replacement e₁ e₂).range ⊆ e₂.vars := by
  classical
  by_cases hv : e₁.IsVar
  · rcases SExpr.isVar_iff.mp hv with ⟨x, rfl⟩; simpa using range_single_subset x e₂
  · simp [replacement_of_not_isVar hv]

/-- Counterexample to the unguarded tableau assertion `is-var(X) ⇒ range({X ↦ E}) = vars(E)` when
`E = X`: for any variable `x`, `SExpr.var x` satisfies `IsVar`, yet
`range({x ↦ x}) = ∅ ≠ {x} = vars(x)`. -/
theorem range_replacement_self_ne_vars (x : V) :
    (SExpr.var x : SExpr C V).IsVar ∧
      (replacement (SExpr.var x : SExpr C V) (.var x)).range ≠
        (SExpr.var x : SExpr C V).vars := by
  refine ⟨SExpr.isVar_var x, fun heq => ?_⟩
  simp only [replacement_self, range_empty, SExpr.vars_var] at heq
  exact (Set.singleton_nonempty x).ne_empty heq.symm

/-- Parallel addition `θ₁ ⊎ θ₂` of two substitutions: when both are proper, variables in `dom(θ₁)`
are mapped by `θ₁` and variables outside `dom(θ₁)` are mapped by `θ₂`; if either is `Subst.fail`,
the sum is `Subst.fail`. -/
noncomputable def add (θ₁ θ₂ : Subst C V) : Subst C V := by
  classical
  exact match θ₁, θ₂ with
  | .proper σ₁, .proper σ₂ =>
    .proper ⟨fun x => if σ₁.toFun x ≠ .var x then σ₁.toFun x else σ₂.toFun x,
      (σ₁.finite_dom.union σ₂.finite_dom).subset fun x hx => by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        split_ifs at hx with h₁
        · exact Or.inl h₁
        · exact Or.inr hx⟩
  | _, _ => .fail

/-- Parallel addition of two substitutions is proper if and only if both summands are proper. -/
@[simp]
theorem isProper_add_iff {θ₁ θ₂ : Subst C V} :
    (θ₁.add θ₂).IsProper ↔ θ₁.IsProper ∧ θ₂.IsProper := by
  unfold add; cases θ₁ <;> cases θ₂ <;> simp

/-- Parallel addition preserves properness. -/
theorem isProper_add {θ₁ θ₂ : Subst C V} (h₁ : θ₁.IsProper) (h₂ : θ₂.IsProper) :
    (θ₁.add θ₂).IsProper := isProper_add_iff.mpr ⟨h₁, h₂⟩

/-- On variables belonging to `dom(θ₁)`, `θ₁ ⊎ θ₂` agrees with `θ₁` (when `θ₁` and `θ₂` are
proper). -/
theorem var_apply_add_of_mem_dom {θ₁ θ₂ : Subst C V}
    (h₁ : θ₁.IsProper) (h₂ : θ₂.IsProper) {x : V} (hx : x ∈ θ₁.dom) :
    (SExpr.var x : SExpr C V).apply (θ₁.add θ₂) = (SExpr.var x).apply θ₁ := by
  rcases isProper_iff_exists_proper.mp h₁ with ⟨σ₁, rfl⟩
  rcases isProper_iff_exists_proper.mp h₂ with ⟨σ₂, rfl⟩
  unfold add; simp only [dom_proper, Set.mem_ofPred_eq] at hx; simp [hx]

/-- On variables outside `dom(θ₁)`, `θ₁ ⊎ θ₂` agrees with `θ₂` (when `θ₁` and `θ₂` are proper). -/
theorem var_apply_add_of_notMem_dom {θ₁ θ₂ : Subst C V}
    (h₁ : θ₁.IsProper) (h₂ : θ₂.IsProper) {x : V} (hx : x ∉ θ₁.dom) :
    (SExpr.var x : SExpr C V).apply (θ₁.add θ₂) = (SExpr.var x).apply θ₂ := by
  rcases isProper_iff_exists_proper.mp h₁ with ⟨σ₁, rfl⟩
  rcases isProper_iff_exists_proper.mp h₂ with ⟨σ₂, rfl⟩
  unfold add; simp only [dom_proper, Set.mem_ofPred_eq] at hx; simp [hx]

/-- Noncommutativity witness for parallel addition: for any variable `x`,
`{x ↦ nil} ⊎ {x ↦ *} ≠ {x ↦ *} ⊎ {x ↦ nil}`. -/
theorem exists_add_ne_add_comm (x : V) :
    add (single x .nil : Subst C V) (single x .blackHole) ≠
      add (single x .blackHole) (single x .nil) := by
  intro h
  have hnil : (SExpr.nil : SExpr C V) ≠ .var x := fun hc =>
    SExpr.not_isConst_var x (hc ▸ SExpr.isConst_nil)
  have hblk : (SExpr.blackHole : SExpr C V) ≠ .var x := fun hc =>
    SExpr.not_isConst_var x (hc ▸ SExpr.isConst_blackHole)
  have hd₁ : x ∈ (single x .nil : Subst C V).dom := by
    rw [dom_single_of_ne hnil]; exact Set.mem_singleton x
  have hd₂ : x ∈ (single x .blackHole : Subst C V).dom := by
    rw [dom_single_of_ne hblk]; exact Set.mem_singleton x
  have heq := congrArg (fun θ => (SExpr.var x : SExpr C V).apply θ) h
  rw [var_apply_add_of_mem_dom (isProper_single _ _) (isProper_single _ _) hd₁,
    var_apply_add_of_mem_dom (isProper_single _ _) (isProper_single _ _) hd₂,
    var_apply_single_self, var_apply_single_self] at heq
  exact SExpr.nil_ne_blackHole heq

/-! ### Sequential Composition `θ₁ ◆ θ₂` -/

/-- Sequential composition `θ₁ ◆ θ₂` of two substitutions: `Subst.fail` acts as a two-sided
annihilator, and for two proper substitutions `σ₁` and `σ₂`, `x` is mapped to
`(σ₁.toFun x).apply (.proper σ₂)`. -/
def comp (θ₁ θ₂ : Subst C V) : Subst C V :=
  match θ₁, θ₂ with
  | .proper σ₁, .proper σ₂ =>
    .proper ⟨fun x => (σ₁.toFun x).apply (.proper σ₂),
      (σ₁.finite_dom.union σ₂.finite_dom).subset fun x hx => by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        by_contra hnor; push Not at hnor
        rw [hnor.1, SExpr.var_apply_proper, hnor.2] at hx; exact hx rfl⟩
  | _, _ => .fail

/-- Composition property (`e ◁ (θ₁ ◆ θ₂) = (e ◁ θ₁) ◁ θ₂`), holding unconditionally for all
substitutions `θ₁` and `θ₂`. -/
@[simp, grind =]
theorem apply_comp (e : SExpr C V) (θ₁ θ₂ : Subst C V) :
    e.apply (θ₁.comp θ₂) = (e.apply θ₁).apply θ₂ := by
  cases θ₁ with
  | fail => simp [comp]
  | proper σ₁ =>
    cases θ₂ with
    | fail => simp [comp]
    | proper σ₂ =>
      induction e with
      | const _ => rfl
      | var _ => rfl
      | cons _ _ ihd ihe =>
        simp only [comp, SExpr.cons_apply_proper] at ihd ihe ⊢
        exact congrArg₂ SExpr.cons ihd ihe

/-- Sequential composition of `applyVarSet`: `v ◁ (θ₁ ◆ θ₂) = (v ◁ θ₁) ◁ θ₂`. -/
@[simp]
theorem applyVarSet_comp (v : Set V) (θ₁ θ₂ : Subst C V) :
    applyVarSet v (θ₁.comp θ₂) = applyVarSet (applyVarSet v θ₁) θ₂ := by
  ext y; simp only [mem_applyVarSet_iff, apply_comp]
  refine ⟨fun ⟨x, hxv, hy⟩ => ?_, fun ⟨z, ⟨x, hxv, hzx⟩, hyz⟩ => ⟨x, hxv, ?_⟩⟩
  · rw [← applyVarSet_vars] at hy
    rcases mem_applyVarSet_iff.mp hy with ⟨z, hzx, hyz⟩
    exact ⟨z, ⟨x, hxv, hzx⟩, hyz⟩
  · rw [← applyVarSet_vars]; exact mem_applyVarSet_iff.mpr ⟨z, hzx, hyz⟩

/-- Right identity law for composition (`θ ◆ {} = θ`), holding even for `Subst.fail`. -/
@[simp, grind =]
theorem comp_empty (θ : Subst C V) : θ.comp .empty = θ := by ext e; simp

/-- Left identity law for composition (`{} ◆ θ = θ`), holding even for `Subst.fail`. -/
@[simp, grind =]
theorem empty_comp (θ : Subst C V) : (Subst.empty : Subst C V).comp θ = θ := by ext e; simp

/-- Right annihilator law for `Subst.fail` (`θ ◆ ⊥ = ⊥`). -/
@[simp, grind =]
theorem comp_fail (θ : Subst C V) : θ.comp .fail = .fail := by cases θ <;> rfl

/-- Left annihilator law for `Subst.fail` (`⊥ ◆ θ = ⊥`). -/
@[simp, grind =]
theorem fail_comp (θ : Subst C V) : (Subst.fail : Subst C V).comp θ = .fail := rfl

/-- Associativity of substitution composition (`(θ₁ ◆ θ₂) ◆ θ₃ = θ₁ ◆ (θ₂ ◆ θ₃)`), holding
unconditionally for proper and improper substitutions alike. -/
theorem comp_assoc (θ₁ θ₂ θ₃ : Subst C V) :
    (θ₁.comp θ₂).comp θ₃ = θ₁.comp (θ₂.comp θ₃) := by ext e; simp

/-- A composition `θ₁ ◆ θ₂` is proper if and only if both `θ₁` and `θ₂` are proper. -/
@[simp]
theorem isProper_comp_iff {θ₁ θ₂ : Subst C V} :
    (θ₁.comp θ₂).IsProper ↔ θ₁.IsProper ∧ θ₂.IsProper := by
  cases θ₁ <;> cases θ₂ <;> simp [comp]

/-- Domain property of composition (`dom(θ₁ ◆ θ₂) ⊆ dom(θ₁) ∪ dom(θ₂)`), holding unconditionally
for all substitutions. -/
theorem dom_comp_subset (θ₁ θ₂ : Subst C V) : (θ₁.comp θ₂).dom ⊆ θ₁.dom ∪ θ₂.dom := by
  cases θ₁ with
  | fail => simp
  | proper σ₁ =>
    cases θ₂ with
    | fail => simp
    | proper σ₂ =>
      intro x hx
      rw [mem_dom_iff_of_isProper (isProper_comp_iff.mpr ⟨isProper_proper _, isProper_proper _⟩),
        apply_comp] at hx
      by_contra hnor; simp only [Set.mem_union, not_or] at hnor
      rw [var_apply_eq_of_notMem_dom_of_isProper (isProper_proper _) hnor.1,
        var_apply_eq_of_notMem_dom_of_isProper (isProper_proper _) hnor.2] at hx
      exact hx rfl

/-- Range property of composition (`range(θ₁ ◆ θ₂) ⊆ range(θ₁) ∪ range(θ₂)`), holding
unconditionally for all substitutions. -/
theorem range_comp_subset (θ₁ θ₂ : Subst C V) : (θ₁.comp θ₂).range ⊆ θ₁.range ∪ θ₂.range := by
  cases θ₁ with
  | fail => simp
  | proper σ₁ =>
    cases θ₂ with
    | fail => simp
    | proper σ₂ =>
      intro y hy
      rcases mem_range_iff_mem_vars.mp hy with ⟨x, hxd, hyx⟩
      rw [apply_comp, ← applyVarSet_vars] at hyx
      rcases mem_applyVarSet_iff.mp hyx with ⟨z, hzx, hyz⟩
      classical
      by_cases hxdom : x ∈ (Subst.proper σ₁).dom
      · have hzran : z ∈ (Subst.proper σ₁).range := mem_range_iff_mem_vars.mpr ⟨x, hxdom, hzx⟩
        by_cases hzdom : z ∈ (Subst.proper σ₂).dom
        · exact Or.inr (mem_range_iff_mem_vars.mpr ⟨z, hzdom, hyz⟩)
        · rw [var_apply_eq_of_notMem_dom_of_isProper (isProper_proper _) hzdom,
            SExpr.vars_var, Set.mem_singleton_iff] at hyz
          exact hyz ▸ Or.inl hzran
      · rw [var_apply_eq_of_notMem_dom_of_isProper (isProper_proper _) hxdom,
          SExpr.vars_var, Set.mem_singleton_iff] at hzx
        subst hzx
        exact Or.inr (mem_range_iff_mem_vars.mpr
          ⟨z, (dom_comp_subset _ _ hxd).resolve_left hxdom, hyz⟩)

/-- Strictness witness for `dom_comp_subset` and `range_comp_subset`: for distinct variables
`x ≠ y`, `{x ↦ y} ◆ {y ↦ x} = {y ↦ x}`, so its domain `{y}` and range `{x}` are strict subsets of
`dom({x ↦ y}) ∪ dom({y ↦ x}) = {x, y}` and `range({x ↦ y}) ∪ range({y ↦ x}) = {x, y}`. -/
theorem comp_single_swap_strict {x y : V} (hxy : x ≠ y) :
    (single x (.var y) : Subst C V).comp (single y (.var x)) = single y (.var x) ∧
      ((single x (.var y) : Subst C V).comp (single y (.var x))).dom ⊂
        (single x (.var y) : Subst C V).dom ∪ (single y (.var x) : Subst C V).dom ∧
      ((single x (.var y) : Subst C V).comp (single y (.var x))).range ⊂
        (single x (.var y) : Subst C V).range ∪ (single y (.var x) : Subst C V).range := by
  have hcomp : (single x (.var y) : Subst C V).comp (single y (.var x)) = single y (.var x) := by
    rw [eq_iff_forall_var_apply_eq_of_isProper
      (isProper_comp_iff.mpr ⟨isProper_single _ _, isProper_single _ _⟩) (isProper_single _ _)]
    intro z; rw [apply_comp]; classical
    by_cases hzx : z = x
    · subst hzx; rw [var_apply_single_self, var_apply_single_self, var_apply_single_of_ne _ hxy]
    · rw [var_apply_single_of_ne _ hzx]
  have hyx_var : (SExpr.var y : SExpr C V) ≠ .var x := fun h => hxy (SExpr.var_inj.mp h).symm
  have hxy_var : (SExpr.var x : SExpr C V) ≠ .var y := fun h => hxy (SExpr.var_inj.mp h)
  refine ⟨hcomp, ?_, ?_⟩
  · rw [hcomp, dom_single_of_ne hyx_var, dom_single_of_ne hxy_var, Set.ssubset_iff_subset_ne]
    exact ⟨Set.subset_union_right, fun heq =>
      hxy (Set.mem_singleton_iff.mp (heq ▸ Or.inl (Set.mem_singleton x)))⟩
  · rw [hcomp, range_single_of_ne hyx_var, range_single_of_ne hxy_var, SExpr.vars_var,
      SExpr.vars_var, Set.ssubset_iff_subset_ne]
    exact ⟨Set.subset_union_right, fun heq =>
      hxy (Set.mem_singleton_iff.mp (heq ▸ Or.inl (Set.mem_singleton y))).symm⟩

/-! ### Permutation Substitutions and Standardizing Apart -/

/-- Proper substitution induced by a finitely supported permutation `p : Equiv.Perm V`. -/
def ofPerm (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) : Subst C V :=
  .proper ⟨fun x => .var (p x), by
    refine hp.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq, ne_eq, SExpr.var_inj] at hx ⊢; exact hx⟩

/-- Every `ofPerm p hp` is proper. -/
@[simp, grind .]
theorem isProper_ofPerm (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) :
    (ofPerm p hp : Subst C V).IsProper := isProper_proper _

/-- Applying `ofPerm p hp` to a variable `x` yields `SExpr.var (p x)`. -/
@[simp]
theorem var_apply_ofPerm (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) (x : V) :
    (SExpr.var x : SExpr C V).apply (ofPerm p hp) = .var (p x) := rfl

/-- Domain of `ofPerm p hp` as the support `{x : V | p x ≠ x}`. -/
@[simp]
theorem dom_ofPerm (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) :
    (ofPerm p hp : Subst C V).dom = {x : V | p x ≠ x} := by ext x; simp [ofPerm]

/-- Variables of `e ◁ ofPerm p hp` equal the image `p '' e.vars`. -/
@[simp]
theorem vars_apply_ofPerm (e : SExpr C V) (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) :
    (e.apply (ofPerm p hp)).vars = p '' e.vars := by
  rw [← applyVarSet_vars]; ext y
  simp only [mem_applyVarSet_iff, var_apply_ofPerm, SExpr.vars_var, Set.mem_singleton_iff,
    Set.mem_image]
  exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hx, hy.symm⟩, fun ⟨x, hx, hy⟩ => ⟨x, hx, hy.symm⟩⟩

/-- Composition of permutation substitutions mirrors group composition of permutations. -/
theorem ofPerm_comp_ofPerm (p₁ p₂ : Equiv.Perm V)
    (hp₁ : {x : V | p₁ x ≠ x}.Finite) (hp₂ : {x : V | p₂ x ≠ x}.Finite) :
    (ofPerm p₁ hp₁ : Subst C V).comp (ofPerm p₂ hp₂) =
      ofPerm (p₁.trans p₂)
        ((hp₁.union hp₂).subset fun x hx => by
          simp only [Set.mem_ofPred_eq, Equiv.trans_apply, Set.mem_union] at hx ⊢
          by_contra hnor; push Not at hnor; rw [hnor.1, hnor.2] at hx; exact hx rfl) := by
  rw [eq_iff_forall_var_apply_eq_of_isProper
    (isProper_comp_iff.mpr ⟨isProper_ofPerm _ _, isProper_ofPerm _ _⟩) (isProper_ofPerm _ _)]
  intro x; simp

/-- Predicate characterizing permutation substitutions, i.e., proper substitutions arising from a
finitely supported bijection `Equiv.Perm V`. -/
def IsPermutation (π : Subst C V) : Prop :=
  ∃ (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite), π = ofPerm p hp

/-- Definitional unfolding of `Subst.IsPermutation`. -/
theorem isPermutation_def (π : Subst C V) :
    π.IsPermutation = ∃ (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite), π = ofPerm p hp := rfl

/-- Every `ofPerm p hp` is a permutation substitution. -/
theorem isPermutation_ofPerm (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) :
    (ofPerm p hp : Subst C V).IsPermutation := ⟨p, hp, rfl⟩

/-- Every permutation substitution is proper. -/
theorem IsPermutation.isProper {π : Subst C V} (hπ : π.IsPermutation) : π.IsProper := by
  rcases hπ with ⟨p, hp, rfl⟩; exact isProper_ofPerm p hp

/-- The empty substitution `{}` is a permutation substitution. -/
@[simp, grind .]
theorem isPermutation_empty : (Subst.empty : Subst C V).IsPermutation := by
  refine ⟨Equiv.refl V, by simp, ?_⟩
  rw [eq_iff_forall_var_apply_eq_of_isProper isProper_empty (isProper_ofPerm _ _)]; intro x; rfl

/-- For any permutation substitution, its domain and range coincide (`dom(π) = range(π)`). -/
theorem IsPermutation.dom_eq_range {π : Subst C V} (hπ : π.IsPermutation) : π.dom = π.range := by
  rcases hπ with ⟨p, hp, rfl⟩; ext y
  simp only [dom_ofPerm, Set.mem_ofPred_eq, mem_range_iff_mem_vars, var_apply_ofPerm,
    SExpr.vars_var, Set.mem_singleton_iff]
  refine ⟨fun hy => ⟨p.symm y, fun hsymm => hy ?_, (p.apply_symm_apply y).symm⟩, ?_⟩
  · have hpy := congrArg p hsymm; rwa [p.apply_symm_apply] at hpy
  · rintro ⟨u, hu, rfl⟩ hpu; exact hu (p.injective hpu)

/-- Finiteness of the support of `p.symm` given finiteness of the support of `p`. -/
theorem finite_support_symm {p : Equiv.Perm V} (hp : {x : V | p x ≠ x}.Finite) :
    {y : V | p.symm y ≠ y}.Finite :=
  (hp.image p).subset fun y hy => by
    simp only [Set.mem_ofPred_eq, Set.mem_image] at hy ⊢
    refine ⟨p.symm y, fun hps => hy ?_, p.apply_symm_apply y⟩
    rw [p.apply_symm_apply] at hps; exact hps.symm

/-- Inverse `π⁻¹` of a permutation substitution `π` (returning `Subst.empty` on non-permutations).
-/
noncomputable def permInv (π : Subst C V) : Subst C V := by
  classical
  exact if h : π.IsPermutation then
    ofPerm h.choose.symm (finite_support_symm h.choose_spec.choose)
  else .empty

/-- Characterization of `permInv` on `ofPerm p hp`. -/
@[simp]
theorem permInv_ofPerm (p : Equiv.Perm V) (hp : {x : V | p x ≠ x}.Finite) :
    (ofPerm p hp : Subst C V).permInv = ofPerm p.symm (finite_support_symm hp) := by
  unfold permInv; split_ifs with h
  · have heq : ofPerm h.choose h.choose_spec.choose = (ofPerm p hp : Subst C V) :=
      h.choose_spec.choose_spec.symm
    have hp_eq : h.choose = p := by
      ext x
      have hx := congrArg (fun θ => (SExpr.var x : SExpr C V).apply θ) heq
      simp only [var_apply_ofPerm] at hx; exact SExpr.var_inj.mp hx
    rw [eq_iff_forall_var_apply_eq_of_isProper (isProper_ofPerm _ _) (isProper_ofPerm _ _)]
    intro y; simp [hp_eq]
  · exact absurd (isPermutation_ofPerm p hp) h

/-- The inverse of any permutation substitution is itself a permutation substitution. -/
theorem IsPermutation.isPermutation_permInv {π : Subst C V} (hπ : π.IsPermutation) :
    π.permInv.IsPermutation := by
  rcases hπ with ⟨p, hp, rfl⟩; rw [permInv_ofPerm]; exact isPermutation_ofPerm _ _

/-- Right inverse law for permutation substitutions (`π ◆ π⁻¹ = {}`). -/
@[simp]
theorem IsPermutation.comp_permInv {π : Subst C V} (hπ : π.IsPermutation) :
    π.comp π.permInv = .empty := by
  rcases hπ with ⟨p, hp, rfl⟩
  rw [permInv_ofPerm, ofPerm_comp_ofPerm,
    eq_iff_forall_var_apply_eq_of_isProper (isProper_ofPerm _ _) isProper_empty]
  intro x; simp

/-- Left inverse law for permutation substitutions (`π⁻¹ ◆ π = {}`). -/
@[simp]
theorem IsPermutation.permInv_comp {π : Subst C V} (hπ : π.IsPermutation) :
    π.permInv.comp π = .empty := by
  rcases hπ with ⟨p, hp, rfl⟩
  rw [permInv_ofPerm, ofPerm_comp_ofPerm,
    eq_iff_forall_var_apply_eq_of_isProper (isProper_ofPerm _ _) isProper_empty]
  intro x; simp

/-- Auxiliary construction: in an infinite variable type `V`, any finite set `S` can be mapped by a
finitely supported permutation `p : Equiv.Perm V` into a set disjoint from any given finite
avoidance set `T`. -/
private theorem exists_perm_disjoint_of_finite [Infinite V] {S T : Set V}
    (hS : S.Finite) (hT : T.Finite) :
    ∃ (p : Equiv.Perm V) (_ : {x : V | p x ≠ x}.Finite), Disjoint (p '' S) T := by
  classical
  have h_ex : ∀ n : ℕ, ∀ s : Finset V, s.card = n → ∀ t : Finset V,
      ∃ (p : Equiv.Perm V) (_ : {x : V | p x ≠ x}.Finite),
        Disjoint (p '' (s : Set V)) (t : Set V) := by
    intro n; induction n with
    | zero =>
      intro s hs t; rw [Finset.card_eq_zero.mp hs]; exact ⟨Equiv.refl V, by simp, by simp⟩
    | succ n ih =>
      intro s hs t
      obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      have hcard : (s.erase a).card = n := by rw [Finset.card_erase_of_mem ha, hs]; omega
      obtain ⟨z, hz⟩ := (s ∪ t).exists_notMem
      have hzt : z ∉ (t : Set V) := fun h => hz (Finset.mem_union_right s h)
      obtain ⟨p₀, hp₀, hdisj₀⟩ := ih (s.erase a) hcard (insert z (insert a t))
      let y := p₀.symm z
      let q : Equiv.Perm V := Equiv.swap a y
      let p : Equiv.Perm V := q.trans p₀
      have hsupp_q : {x : V | q x ≠ x}.Finite :=
        ((Set.finite_singleton a).insert y).subset fun x hx => by
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          by_contra hne; push Not at hne
          exact hx (Equiv.swap_apply_of_ne_of_ne hne.2 hne.1)
      have hsupp_p : {x : V | p x ≠ x}.Finite :=
        (hsupp_q.union hp₀).subset fun x hx => by
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
          by_contra hnor; push Not at hnor
          have hpx : p x = x := by simp [p, hnor.1, hnor.2]
          exact hx hpx
      refine ⟨p, hsupp_p, Set.disjoint_left.mpr ?_⟩
      rintro w ⟨x, hxs, rfl⟩ hwt
      by_cases hxa : x = a
      · have hpa : p x = z := by simp [hxa, p, q, y]
        exact hzt (hpa ▸ hwt)
      · have hx_er : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hxs⟩
        have hxy : x ≠ y := fun hxy' =>
          Set.disjoint_left.mp hdisj₀
            ⟨x, hx_er, by rw [hxy']; exact p₀.apply_symm_apply z⟩
            (Finset.mem_coe.mpr (Finset.mem_insert_self z _))
        have hpx : p x = p₀ x := by simp [p, q, Equiv.swap_apply_of_ne_of_ne hxa hxy]
        rw [hpx] at hwt
        exact Set.disjoint_left.mp hdisj₀ ⟨x, hx_er, rfl⟩
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwt)))
  obtain ⟨p, hp, hdisj⟩ := h_ex hS.toFinset.card hS.toFinset rfl hT.toFinset
  rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at hdisj
  exact ⟨p, hp, hdisj⟩

/-- Standardizing apart with a single permutation substitution: in an infinite variable supply `V`,
any two expressions `e₁` and `e₂` admit a permutation substitution `π` such that `e₁ ◁ π` and `e₂`
share no variables. -/
theorem exists_standardizeApart_single [Infinite V] (e₁ e₂ : SExpr C V) :
    ∃ π : Subst C V, π.IsPermutation ∧ Disjoint (e₁.apply π).vars e₂.vars := by
  obtain ⟨p, hp, hdisj⟩ :=
    exists_perm_disjoint_of_finite (SExpr.finite_vars e₁) (SExpr.finite_vars e₂)
  exact ⟨ofPerm p hp, isPermutation_ofPerm p hp, by rwa [vars_apply_ofPerm]⟩

/-- Standardizing apart with two permutation substitutions: in an infinite variable supply `V`,
any two expressions `e₁` and `e₂` admit permutation substitutions `π₁` and `π₂` such that
`e₁ ◁ π₁` and `e₂ ◁ π₂` share no variables. -/
theorem exists_standardizeApart [Infinite V] (e₁ e₂ : SExpr C V) :
    ∃ π₁ π₂ : Subst C V,
      π₁.IsPermutation ∧ π₂.IsPermutation ∧ Disjoint (e₁.apply π₁).vars (e₂.apply π₂).vars := by
  obtain ⟨π, hπ, hdisj⟩ := exists_standardizeApart_single e₁ e₂
  exact ⟨π, .empty, hπ, isPermutation_empty, by simpa using hdisj⟩

/-! ### Idempotent Substitutions and Vars-Range Subset Properties -/

/-- Predicate `idem(θ)` stating that `θ` is idempotent under sequential composition
(`θ ◆ θ = θ`). -/
def IsIdempotent (θ : Subst C V) : Prop := θ.comp θ = θ

/-- Definitional unfolding of `Subst.IsIdempotent`. -/
theorem isIdempotent_def (θ : Subst C V) : θ.IsIdempotent = (θ.comp θ = θ) := rfl

/-- Characterization of `Subst.IsIdempotent` as `θ.comp θ = θ`. -/
@[grind =]
theorem isIdempotent_iff {θ : Subst C V} : θ.IsIdempotent ↔ θ.comp θ = θ := Iff.rfl

/-- The empty substitution `{}` is idempotent. -/
@[simp, grind .]
theorem isIdempotent_empty : (Subst.empty : Subst C V).IsIdempotent := comp_empty .empty

/-- The failure substitution `⊥` is idempotent. -/
@[grind .]
theorem isIdempotent_fail : (Subst.fail : Subst C V).IsIdempotent := rfl

/-- Domain-range characterization of idempotence (`idem(θ) ↔ Disjoint dom(θ) range(θ)`), holding
unconditionally for all substitutions (including `Subst.fail`). -/
theorem isIdempotent_iff_disjoint_dom_range {θ : Subst C V} :
    θ.IsIdempotent ↔ Disjoint θ.dom θ.range := by
  cases θ with
  | fail => simp [isIdempotent_iff]
  | proper σ =>
    rw [isIdempotent_iff,
      eq_iff_forall_var_apply_eq_of_isProper
        (isProper_comp_iff.mpr ⟨isProper_proper σ, isProper_proper σ⟩) (isProper_proper σ)]
    refine ⟨fun hidem => Set.disjoint_left.mpr fun y hydom hyran => ?_, fun hdisj x => ?_⟩
    · rcases mem_range_iff_mem_vars.mp hyran with ⟨x, _, hyx⟩
      have hmiss : (Subst.proper σ).Misses ((SExpr.var x).apply (.proper σ)) := by
        simpa [misses_iff, apply_comp] using hidem x
      exact Set.disjoint_left.mp
        ((misses_iff_disjoint_dom_vars_of_isProper (isProper_proper σ)).mp hmiss) hydom hyx
    · rw [apply_comp]; classical
      by_cases hxdom : x ∈ (Subst.proper σ).dom
      · exact (misses_iff_disjoint_dom_vars_of_isProper (isProper_proper σ)).mpr
          (Set.disjoint_left.mpr fun y hydom hyx =>
            Set.disjoint_left.mp hdisj hydom (mem_range_iff_mem_vars.mpr ⟨x, hxdom, hyx⟩))
      · have hfix := var_apply_eq_of_notMem_dom_of_isProper (isProper_proper σ) hxdom
        rw [hfix, hfix]

/-- A single-variable replacement `{x ↦ e}` is idempotent whenever `x ∉ e.vars`. -/
theorem isIdempotent_single_of_notMem_vars {x : V} {e : SExpr C V} (hx : x ∉ e.vars) :
    (single x e).IsIdempotent := by
  rw [isIdempotent_iff_disjoint_dom_range, Set.disjoint_left]
  intro y hyd hyr
  have hyx : y = x := Set.mem_singleton_iff.mp (dom_single_subset x e hyd)
  subst hyx; exact hx (range_single_subset y e hyr)

/-- The self-duplicating replacement `{x ↦ x • x}` is not idempotent. -/
@[simp]
theorem not_isIdempotent_single_cons_self (x : V) :
    ¬ (single x (.cons (.var x) (.var x)) : Subst C V).IsIdempotent := by
  rw [isIdempotent_iff_disjoint_dom_range]; intro hdisj
  have hne : (SExpr.cons (.var x) (.var x) : SExpr C V) ≠ .var x :=
    (SExpr.ne_cons_of_isAtom (SExpr.isAtom_var x) _ _).symm
  have hdom : x ∈ (single x (.cons (.var x) (.var x)) : Subst C V).dom := by
    rw [dom_single_of_ne hne]; exact Set.mem_singleton x
  have hran : x ∈ (single x (.cons (.var x) (.var x)) : Subst C V).range := by
    rw [range_single_of_ne hne]; simp
  exact Set.disjoint_left.mp hdisj hdom hran

/-- The empty substitution is the unique idempotent permutation substitution. -/
theorem IsPermutation.isIdempotent_iff_eq_empty {π : Subst C V} (hπ : π.IsPermutation) :
    π.IsIdempotent ↔ π = .empty := by
  refine ⟨fun hidem => ?_, fun h => h ▸ isIdempotent_empty⟩
  rwa [isIdempotent_iff_disjoint_dom_range, ← hπ.dom_eq_range, disjoint_self,
    Set.bot_eq_empty, dom_eq_empty_iff_of_isProper hπ.isProper] at hidem

/-- Non-closure of idempotent substitutions under composition: for distinct variables `x ≠ y`,
both `{x ↦ y}` and `{y ↦ x • x}` are idempotent, yet their composition
`{x ↦ y} ◆ {y ↦ x • x}` is not idempotent. -/
theorem isIdempotent_single_and_not_isIdempotent_comp {x y : V} (hxy : x ≠ y) :
    (single x (.var y) : Subst C V).IsIdempotent ∧
      (single y (.cons (.var x) (.var x)) : Subst C V).IsIdempotent ∧
      ¬ ((single x (.var y) : Subst C V).comp
          (single y (.cons (.var x) (.var x)))).IsIdempotent := by
  refine ⟨isIdempotent_single_of_notMem_vars (by simp [hxy]),
    isIdempotent_single_of_notMem_vars (by simp [hxy.symm]), ?_⟩
  rw [isIdempotent_iff_disjoint_dom_range]; intro hdisj
  let θ := (single x (.var y) : Subst C V).comp (single y (.cons (.var x) (.var x)))
  have hθ_prop : θ.IsProper := isProper_comp_iff.mpr ⟨isProper_single _ _, isProper_single _ _⟩
  have hx_apply : (SExpr.var x : SExpr C V).apply θ = .cons (.var x) (.var x) := by simp [θ]
  have hx_dom : x ∈ θ.dom := by
    rw [mem_dom_iff_of_isProper hθ_prop, hx_apply]
    exact (SExpr.ne_cons_of_isAtom (SExpr.isAtom_var x) _ _).symm
  exact Set.disjoint_left.mp hdisj hx_dom
    (mem_range_iff_mem_vars.mpr ⟨x, hx_dom, by rw [hx_apply]; simp⟩)

/-- Variable-set version of the vars-range subset property (`v ◁ θ ⊆ v ∪ range(θ)`), holding
unconditionally for all substitutions. -/
theorem applyVarSet_subset (v : Set V) (θ : Subst C V) : applyVarSet v θ ⊆ v ∪ θ.range := by
  cases θ with
  | fail => simp
  | proper σ =>
    intro y hy; rcases mem_applyVarSet_iff.mp hy with ⟨x, hxv, hyx⟩; classical
    by_cases hxdom : x ∈ (Subst.proper σ).dom
    · exact Or.inr (mem_range_iff_mem_vars.mpr ⟨x, hxdom, hyx⟩)
    · rw [var_apply_eq_of_notMem_dom_of_isProper (isProper_proper σ) hxdom,
        SExpr.vars_var, Set.mem_singleton_iff] at hyx
      exact hyx ▸ Or.inl hxv

/-- Vars-range subset property (`vars(e ◁ θ) ⊆ vars(e) ∪ range(θ)`), holding unconditionally for
all expressions `e` and substitutions `θ`. -/
theorem vars_apply_subset (e : SExpr C V) (θ : Subst C V) :
    (e.apply θ).vars ⊆ e.vars ∪ θ.range := by
  rw [← applyVarSet_vars]; exact applyVarSet_subset e.vars θ

/-- Iterated `applyVarSet` absorbed into `θ.range`:
`range(θ) ∪ ((v ◁ θ) ◁ θ) = range(θ) ∪ (v ◁ θ)`, holding unconditionally for all substitutions. -/
theorem range_union_applyVarSet_applyVarSet_eq (v : Set V) (θ : Subst C V) :
    θ.range ∪ applyVarSet (applyVarSet v θ) θ = θ.range ∪ applyVarSet v θ := by
  cases θ with
  | fail => simp
  | proper σ =>
    refine Set.Subset.antisymm
      (Set.union_subset Set.subset_union_left
        (Set.Subset.trans (applyVarSet_subset (applyVarSet v (.proper σ)) (.proper σ))
          (Set.union_subset Set.subset_union_right Set.subset_union_left)))
      (Set.union_subset Set.subset_union_left fun y hy => ?_)
    classical
    by_cases hydom : y ∈ (Subst.proper σ).dom
    · rcases mem_applyVarSet_iff.mp hy with ⟨x, _, hyx⟩
      by_cases hxdom : x ∈ (Subst.proper σ).dom
      · exact Or.inl (mem_range_iff_mem_vars.mpr ⟨x, hxdom, hyx⟩)
      · rw [var_apply_eq_of_notMem_dom_of_isProper (isProper_proper σ) hxdom,
          SExpr.vars_var, Set.mem_singleton_iff] at hyx
        exact absurd (hyx ▸ hydom) hxdom
    · exact Or.inr (mem_applyVarSet_iff.mpr ⟨y, hy, by
        rw [var_apply_eq_of_notMem_dom_of_isProper (isProper_proper σ) hydom]
        exact Set.mem_singleton y⟩)

/-- If `θ` is a proper idempotent substitution, then `(e ◁ θ).vars` is disjoint from `θ.dom`. -/
theorem disjoint_dom_vars_apply_of_isProper_of_isIdempotent {θ : Subst C V}
    (hprop : θ.IsProper) (hidem : θ.IsIdempotent) (e : SExpr C V) :
    Disjoint θ.dom (e.apply θ).vars := by
  rw [← misses_iff_disjoint_dom_vars_of_isProper hprop, misses_iff, ← apply_comp,
    isIdempotent_iff.mp hidem]

/-- Vars-range proper-subset property: if `θ` is a proper idempotent substitution that does not
miss `e`, then `vars(e ◁ θ) ∪ range(θ) ⊂ vars(e) ∪ range(θ)`. -/
theorem vars_apply_union_range_ssubset {θ : Subst C V} {e : SExpr C V}
    (hprop : θ.IsProper) (hidem : θ.IsIdempotent) (hmiss : ¬ θ.Misses e) :
    (e.apply θ).vars ∪ θ.range ⊂ e.vars ∪ θ.range := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨Set.union_subset (vars_apply_subset e θ) Set.subset_union_right, fun heq => ?_⟩
  rw [misses_iff_disjoint_dom_vars_of_isProper hprop, Set.not_disjoint_iff] at hmiss
  rcases hmiss with ⟨x, hxdom, hxvars⟩
  have hx_rhs : x ∈ e.vars ∪ θ.range := Or.inl hxvars
  rw [← heq] at hx_rhs
  rcases hx_rhs with hx_app | hx_ran
  · exact Set.disjoint_left.mp
      (disjoint_dom_vars_apply_of_isProper_of_isIdempotent hprop hidem e) hxdom hx_app
  · exact Set.disjoint_left.mp (isIdempotent_iff_disjoint_dom_range.mp hidem) hxdom hx_ran

/-- Commuted-union form of the vars-range proper-subset property:
`range(θ) ∪ vars(e ◁ θ) ⊂ range(θ) ∪ vars(e)` for any proper idempotent substitution `θ` that does
not miss `e`. -/
theorem range_union_vars_apply_ssubset {θ : Subst C V} {e : SExpr C V}
    (hprop : θ.IsProper) (hidem : θ.IsIdempotent) (hmiss : ¬ θ.Misses e) :
    θ.range ∪ (e.apply θ).vars ⊂ θ.range ∪ e.vars := by
  simpa only [Set.union_comm θ.range] using vars_apply_union_range_ssubset hprop hidem hmiss

end Subst

end Papers.arxiv_2508_11136
