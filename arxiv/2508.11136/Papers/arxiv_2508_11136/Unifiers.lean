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

public import Papers.arxiv_2508_11136.Substitutions

/-!
# Unifiers, More-Generality, Reductions, and Most-General Idempotent Unifiers

This module formalizes the subject-domain theory of unifiers, generality orderings on
substitutions, most-general idempotence, variable-set reductions, and most-general idempotent
reducing unifiers from Richard Waldinger's paper *"Automating the Derivation of Unification
Algorithms: A Case Study in Deductive Program Synthesis"* (`arXiv:2508.11136`, Section
"A Theory of Expressions, Substitutions, and Unifiers", Subsection "Unifiers"), in Lean with
standard axioms. All definitions and theorems are universe-polymorphic over `{C : Type u}` and
`{V : Type v}` without decidable-equality assumptions.

## Main declarations

* `Papers.arxiv_2508_11136.Subst.IsUnifier`, `Papers.arxiv_2508_11136.SExpr.Unifiable`:
  unifier predicate (`e₁ ◁ θ = e₂ ◁ θ`) and proper unifiability, together with worked
  non-uniqueness examples, structural ununifiability criteria, composition closure, infinitude of
  proper unifiers over infinite variable supplies, and the unconditional left-right decomposition
  law (`Subst.isUnifier_iff_left_and_right_of_not_isAtom`).
* `Papers.arxiv_2508_11136.Subst.MoreGeneral`,
  `Papers.arxiv_2508_11136.Subst.WeaklyMoreGeneral`: strong (`θ₁ ◆ θ₂ = θ₂`) and weak
  (`∃ δ, θ₁ ◆ δ = θ₂`) generality relations on substitutions, equivalence when `θ₁` is
  idempotent (`Subst.weaklyMoreGeneral_iff_moreGeneral_of_isIdempotent`), swap-permutation
  counterexample without idempotence, idempotence characterization
  (`Subst.isIdempotent_iff_moreGeneral_self`), and transitivity (`Subst.MoreGeneral.trans`).
* `Papers.arxiv_2508_11136.Mgi`: relative most-general idempotence relation
  `Mgi θ₀ e₁ e₂ θ`, with symmetry, reflexivity, ununifiability and failure characterizations,
  replacement (`mgi_comp_replacement_of_isVar`, `mgi_comp_single`), instance invariance
  (`mgi_apply_iff`), and nonatomic transitivity (`Mgi.cons`,
  `mgi_cons_left_right_of_not_isAtom`, `mgi_of_not_isAtom_of_left_of_right`).
* `Papers.arxiv_2508_11136.Reduce`: variable-set reduction relation `Reduce θ₀ v θ`
  (`range(θ) ⊆ range(θ₀) ∪ v`), worked examples, reflexivity, transitivity, failure, and sharp
  instance properties (`Reduce.of_applyVarSet`, `exists_reduce_and_not_reduce_applyVarSet`,
  `reduce_iff_reduce_applyVarSet_of_disjoint`, `reduce_applyVarSet_applyVarSet_iff`).
* `Papers.arxiv_2508_11136.Mgiu`: most-general idempotent reducing unifier relation
  `Mgiu θ₀ e₁ e₂ θ`, worked benchmark examples (including non-uniqueness and failure of a
  non-extending unifier), idempotence (`Mgiu.isIdempotent`), symmetry (`mgiu_comm`), instance
  invariance (`mgiu_apply_iff`, `mgiu_apply_iff_of_isIdempotent`), and synthesis combinators for
  equal expressions, failure, variable replacement, and nonatomic expressions.

## Source correspondence

* `unify.tex`, lines 587–612 (`prop:unif-blk`, `def:unifiable`, `prop:unify-left-right`):
  `Subst.IsUnifier`, `Subst.isUnifier_example_nonunique`, `Subst.isUnifier_empty_iff`,
  `Subst.isUnifier_fail`, `SExpr.Unifiable`, `SExpr.not_unifiable_of_isConst_of_ne`,
  `SExpr.not_unifiable_of_isConst_of_not_isAtom`, `SExpr.not_unifiable_of_occursProperly`,
  `Subst.IsUnifier.comp_right`, `SExpr.infinite_proper_unifiers_of_unifiable`,
  `Subst.isUnifier_iff_left_and_right_of_not_isAtom`.
* `unify.tex`, lines 613–655 (`def:more-gen`, `prop:more-gen-empty`, `not-more-gen-empty`,
  `prop:fail-not-more-gen`, `prop:more-gen-comp`, `prop:unif-ext`, `prop:idem-more-gen`,
  `prop:more-gen-refl`, `prop:moregen-trans`): `Subst.MoreGeneral`, `Subst.empty_moreGeneral`,
  `Subst.moreGeneral_empty_iff`, `Subst.not_fail_moreGeneral_of_isProper`,
  `Subst.fail_moreGeneral_iff`, `Subst.moreGeneral_fail`, `Subst.MoreGeneral.comp_right`,
  `Subst.MoreGeneral.isUnifier`, `Subst.WeaklyMoreGeneral`,
  `Subst.weaklyMoreGeneral_iff_moreGeneral_of_isIdempotent`,
  `Subst.swap_isPermutation_and_weaklyMoreGeneral_empty`,
  `Subst.isIdempotent_iff_moreGeneral_self`, `Subst.MoreGeneral.trans`.
* `unify.tex`, lines 663–825 (`def-mgi`, `prop:sym-mgi`, `prop:reflex-mgi`, `prop:unun-mgi`,
  `prop-mgi-const`, `prop:mgi-occ`, `prop:mgi-fail`, `prop:repl-mgi`, `prop:mgi-instance`,
  `prop:mgi-trans`, `prop:mgi-trans-LR`): `Mgi`, `mgi_comm`, `mgi_of_eq`, `mgi_self`,
  `mgi_of_not_unifiable`, `mgi_of_isConst_of_ne`, `mgi_of_isConst_of_not_isAtom`,
  `mgi_of_occursProperly`, `mgi_fail_iff`, `mgi_comp_replacement_of_isVar`, `mgi_comp_single`,
  `mgi_apply_iff`, `Mgi.cons`, `mgi_cons_left_right_of_not_isAtom`,
  `mgi_of_not_isAtom_of_left_of_right`.
* `unify.tex`, lines 826–888 (`def:reduct`, `prop:red-def`, `prop:reflex-reduce`,
  `prop:trans-reduce`, `prop:instance-reduce`, `prop-red-fail`): `Reduce`,
  `reduce_single_self_and_not_reduce_single_swap`, `reduce_self`, `Reduce.trans`, `reduce_fail`,
  `Reduce.mono`, `Reduce.of_applyVarSet`, `exists_reduce_and_not_reduce_applyVarSet`,
  `reduce_iff_reduce_applyVarSet_of_disjoint`, `reduce_applyVarSet_applyVarSet_iff`.
* `unify.tex`, lines 889–1064 (`def:mgiu`, `prop:def-mgiu`, `prop:idem-mgiu`, `prop:mgiu-red`,
  `prop:sym-mgiu`, `prop:mgiu-instance`): `Mgiu`, `Mgiu.isUnifier`, `Mgiu.moreGeneral`,
  `Mgiu.mgi`, `Mgiu.reduce`, `mgiu_example_first`, `mgiu_example_second`,
  `mgiu_example_nonunique`, `isUnifier_and_not_mgiu_single`, `Mgiu.isIdempotent`, `mgiu_comm`,
  `mgiu_apply_iff`, `mgiu_apply_iff_of_isIdempotent`.

## Formalization Notes

* In `unify.tex`, lines 865–883 (`prop:instance-reduce`), the instance property of the reduction
  relation is stated as the equivalence `reduce(θ₀, v, θ) ↔ reduce(θ₀, v ◁ θ₀, θ)`. In lines
  873–877 of the proof, the one-way inclusion `v ◁ θ₀ ⊆ v ∪ range(θ₀)` (`prop:vars-range-subset`)
  is treated as an equivalence (`range(θ) ⊆ range(θ₀) ∪ (v ◁ θ₀)` "precisely when"
  `range(θ) ⊆ range(θ₀) ∪ v ∪ range(θ₀)`). While the reverse implication
  `reduce(θ₀, v ◁ θ₀, θ) ⇒ reduce(θ₀, v, θ)` holds unconditionally (`Reduce.of_applyVarSet`), the
  forward implication fails when `v` meets `dom(θ₀)`: for any distinct variables `x ≠ y`, taking
  `θ₀ = {x ↦ y}`, `v = {x}`, and `θ = {y ↦ x}` gives proper idempotent substitutions satisfying
  `θ₀ ⊒_gen θ` and `reduce(θ₀, v, θ)` (`range(θ) = {x} ⊆ {y} ∪ {x}`), whereas `v ◁ θ₀ = {y}` so
  `range(θ₀) ∪ (v ◁ θ₀) = {y}` does not contain `x` (`exists_reduce_and_not_reduce_applyVarSet`).
  Both the sharp equivalence when `dom(θ₀)` is disjoint from `v`
  (`reduce_iff_reduce_applyVarSet_of_disjoint`) and the unconditional iterated stabilization
  `reduce(θ₀, (v ◁ θ₀) ◁ θ₀, θ) ↔ reduce(θ₀, v ◁ θ₀, θ)` (`reduce_applyVarSet_applyVarSet_iff`,
  which suffices to establish `mgiu_apply_iff` without any idempotence assumption on `θ₀`) are
  formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe u v

/-! ### Unifiers and Unifiability -/

namespace Subst

section

variable {C : Type u} {V : Type v}

/-- Predicate stating that a substitution `θ` unifies two symbolic expressions `e₁` and `e₂`
(`e₁ ◁ θ = e₂ ◁ θ`). -/
def IsUnifier (θ : Subst C V) (e₁ e₂ : SExpr C V) : Prop :=
  e₁.apply θ = e₂.apply θ

/-- Definitional unfolding of `Subst.IsUnifier`. -/
theorem isUnifier_def (θ : Subst C V) (e₁ e₂ : SExpr C V) :
    θ.IsUnifier e₁ e₂ = (e₁.apply θ = e₂.apply θ) :=
  rfl

/-- Characterization of `Subst.IsUnifier` as equality after applying `θ`. -/
@[grind =]
theorem isUnifier_iff {θ : Subst C V} {e₁ e₂ : SExpr C V} :
    θ.IsUnifier e₁ e₂ ↔ e₁.apply θ = e₂.apply θ :=
  Iff.rfl

/-- Symmetry of the unifier relation in the unified expressions. -/
theorem IsUnifier.symm {θ : Subst C V} {e₁ e₂ : SExpr C V} (h : θ.IsUnifier e₁ e₂) :
    θ.IsUnifier e₂ e₁ :=
  Eq.symm h

/-- Commutativity of `Subst.IsUnifier` in its expression arguments. -/
theorem isUnifier_comm {θ : Subst C V} {e₁ e₂ : SExpr C V} :
    θ.IsUnifier e₁ e₂ ↔ θ.IsUnifier e₂ e₁ :=
  ⟨IsUnifier.symm, IsUnifier.symm⟩

/-- Every substitution unifies any expression with itself. -/
@[grind .]
theorem isUnifier_refl (θ : Subst C V) (e : SExpr C V) : θ.IsUnifier e e :=
  rfl

/-- Equal expressions are unified by every substitution. -/
theorem isUnifier_of_eq (θ : Subst C V) {e₁ e₂ : SExpr C V} (h : e₁ = e₂) :
    θ.IsUnifier e₁ e₂ :=
  h ▸ isUnifier_refl θ e₁

/-- Transitivity of unification under a fixed substitution `θ`. -/
theorem IsUnifier.trans {θ : Subst C V} {e₁ e₂ e₃ : SExpr C V}
    (h₁ : θ.IsUnifier e₁ e₂) (h₂ : θ.IsUnifier e₂ e₃) : θ.IsUnifier e₁ e₃ :=
  Eq.trans h₁ h₂

/-- Worked non-uniqueness example for unifiers: for pairwise distinct variables `X, Y, Z` and
constants `a, b, c`, both `{X ↦ a, Y ↦ b}` and `{X ↦ a, Y ↦ b, Z ↦ c}` are distinct proper
unifiers of `X • b` and `a • Y`, mapping each expression to `a • b`. -/
theorem isUnifier_example_nonunique {X Y Z : V} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (a b c : SConst C) :
    let θ₁ : Subst C V := add (single X (.const a)) (single Y (.const b))
    let θ₂ : Subst C V :=
      add (single X (.const a)) (add (single Y (.const b)) (single Z (.const c)))
    θ₁.IsProper ∧ θ₂.IsProper ∧ θ₁ ≠ θ₂ ∧
      (SExpr.cons (.var X) (.const b)).apply θ₁ = .cons (.const a) (.const b) ∧
      θ₁.IsUnifier (.cons (.var X) (.const b)) (.cons (.const a) (.var Y)) ∧
      θ₂.IsUnifier (.cons (.var X) (.const b)) (.cons (.const a) (.var Y)) := by
  intro θ₁ θ₂
  have hpX : (single X (.const a) : Subst C V).IsProper := isProper_single X (.const a)
  have hpY : (single Y (.const b) : Subst C V).IsProper := isProper_single Y (.const b)
  have hpZ : (single Z (.const c) : Subst C V).IsProper := isProper_single Z (.const c)
  have hpYZ : (add (single Y (.const b)) (single Z (.const c))).IsProper := isProper_add hpY hpZ
  have hp₁ : θ₁.IsProper := isProper_add hpX hpY
  have hp₂ : θ₂.IsProper := isProper_add hpX hpYZ
  have haX : (SExpr.const a : SExpr C V) ≠ .var X := fun h =>
    SExpr.not_isConst_var X (h ▸ SExpr.isConst_const a)
  have hbY : (SExpr.const b : SExpr C V) ≠ .var Y := fun h =>
    SExpr.not_isConst_var Y (h ▸ SExpr.isConst_const b)
  have hXdom : X ∈ (single X (.const a) : Subst C V).dom := by
    rw [dom_single_of_ne haX]
    exact Set.mem_singleton X
  have hYnotX : Y ∉ (single X (.const a) : Subst C V).dom := fun h =>
    hXY (Set.mem_singleton_iff.mp (dom_single_subset X (.const a) h)).symm
  have hZnotX : Z ∉ (single X (.const a) : Subst C V).dom := fun h =>
    hXZ (Set.mem_singleton_iff.mp (dom_single_subset X (.const a) h)).symm
  have hYdom : Y ∈ (single Y (.const b) : Subst C V).dom := by
    rw [dom_single_of_ne hbY]
    exact Set.mem_singleton Y
  have hZnotY : Z ∉ (single Y (.const b) : Subst C V).dom := fun h =>
    hYZ (Set.mem_singleton_iff.mp (dom_single_subset Y (.const b) h)).symm
  have hne : θ₁ ≠ θ₂ := by
    intro heq
    have hZ := congrArg (fun σ : Subst C V => (SExpr.var Z : SExpr C V).apply σ) heq
    rw [var_apply_add_of_notMem_dom hpX hpY hZnotX,
      var_apply_single_of_ne (.const b) hYZ.symm,
      var_apply_add_of_notMem_dom hpX hpYZ hZnotX,
      var_apply_add_of_notMem_dom hpY hpZ hZnotY,
      var_apply_single_self] at hZ
    exact SExpr.not_isConst_var Z (hZ.symm ▸ SExpr.isConst_const c)
  have happ₁_lhs :
      (SExpr.cons (.var X) (.const b)).apply θ₁ = .cons (.const a) (.const b) := by
    rw [SExpr.cons_apply_of_isProper _ _ hp₁, var_apply_add_of_mem_dom hpX hpY hXdom,
      var_apply_single_self, SExpr.const_apply_of_isProper b hp₁]
  have happ₁_rhs :
      (SExpr.cons (.const a) (.var Y)).apply θ₁ = .cons (.const a) (.const b) := by
    rw [SExpr.cons_apply_of_isProper _ _ hp₁, SExpr.const_apply_of_isProper a hp₁,
      var_apply_add_of_notMem_dom hpX hpY hYnotX, var_apply_single_self]
  have happ₂_lhs :
      (SExpr.cons (.var X) (.const b)).apply θ₂ = .cons (.const a) (.const b) := by
    rw [SExpr.cons_apply_of_isProper _ _ hp₂, var_apply_add_of_mem_dom hpX hpYZ hXdom,
      var_apply_single_self, SExpr.const_apply_of_isProper b hp₂]
  have happ₂_rhs :
      (SExpr.cons (.const a) (.var Y)).apply θ₂ = .cons (.const a) (.const b) := by
    rw [SExpr.cons_apply_of_isProper _ _ hp₂, SExpr.const_apply_of_isProper a hp₂,
      var_apply_add_of_notMem_dom hpX hpYZ hYnotX, var_apply_add_of_mem_dom hpY hpZ hYdom,
      var_apply_single_self]
  exact ⟨hp₁, hp₂, hne, happ₁_lhs,
    isUnifier_iff.mpr (happ₁_lhs.trans happ₁_rhs.symm),
    isUnifier_iff.mpr (happ₂_lhs.trans happ₂_rhs.symm)⟩

/-- The empty substitution `{}` unifies `e₁` and `e₂` if and only if `e₁ = e₂`. -/
@[simp, grind =]
theorem isUnifier_empty_iff {e₁ e₂ : SExpr C V} :
    (Subst.empty : Subst C V).IsUnifier e₁ e₂ ↔ e₁ = e₂ := by
  simp [isUnifier_iff]

/-- Black-hole unifier property: the improper failure substitution `⊥` unifies every pair of
expressions. -/
@[simp, grind .]
theorem isUnifier_fail (e₁ e₂ : SExpr C V) : (Subst.fail : Subst C V).IsUnifier e₁ e₂ := by
  simp [isUnifier_iff]

/-- Right composition closure of unifiers: if `θ` unifies `e₁` and `e₂`, then `θ ◆ δ` also
unifies `e₁` and `e₂` for every substitution `δ`. -/
theorem IsUnifier.comp_right {θ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : θ.IsUnifier e₁ e₂) (δ : Subst C V) : (θ.comp δ).IsUnifier e₁ e₂ := by
  rw [isUnifier_iff, apply_comp, apply_comp, isUnifier_iff.mp h]

/-- Unify-left-right property: for any two nonatomic expressions `e₁` and `e₂` and any
substitution `θ` (proper or `Subst.fail`), `θ` unifies `e₁` and `e₂` if and only if `θ` unifies
both `e₁.left` with `e₂.left` and `e₁.right` with `e₂.right`. -/
theorem isUnifier_iff_left_and_right_of_not_isAtom {θ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : ¬ e₂.IsAtom) :
    θ.IsUnifier e₁ e₂ ↔
      θ.IsUnifier e₁.left e₂.left ∧ θ.IsUnifier e₁.right e₂.right := by
  by_cases hθ : θ.IsProper
  · rw [isUnifier_iff, isUnifier_iff, isUnifier_iff,
      SExpr.apply_eq_cons_left_right_of_not_isAtom h₁ hθ,
      SExpr.apply_eq_cons_left_right_of_not_isAtom h₂ hθ, SExpr.cons.injEq]
  · have hfail : θ = .fail := Classical.not_not.mp (isProper_iff_ne_fail.not.mp hθ)
    subst hfail
    simp

/-- A substitution `θ` (proper or `Subst.fail`) unifies `d₁ • d₂` and `e₁ • e₂` if and only if it
unifies `d₁` with `e₁` and `d₂` with `e₂`. -/
@[simp, grind =]
theorem isUnifier_cons_iff {θ : Subst C V} {d₁ d₂ e₁ e₂ : SExpr C V} :
    θ.IsUnifier (.cons d₁ d₂) (.cons e₁ e₂) ↔
      θ.IsUnifier d₁ e₁ ∧ θ.IsUnifier d₂ e₂ := by
  simpa using isUnifier_iff_left_and_right_of_not_isAtom (θ := θ)
    (SExpr.not_isAtom_cons d₁ d₂) (SExpr.not_isAtom_cons e₁ e₂)

end

end Subst

namespace SExpr

section

variable {C : Type u} {V : Type v}

/-- Two symbolic expressions `e₁` and `e₂` are unifiable if they admit a proper unifier. -/
def Unifiable (e₁ e₂ : SExpr C V) : Prop :=
  ∃ θ : Subst C V, θ.IsProper ∧ θ.IsUnifier e₁ e₂

/-- Definitional unfolding of `SExpr.Unifiable`. -/
theorem unifiable_def (e₁ e₂ : SExpr C V) :
    e₁.Unifiable e₂ = ∃ θ : Subst C V, θ.IsProper ∧ θ.IsUnifier e₁ e₂ :=
  rfl

/-- Characterization of `SExpr.Unifiable` by existence of a proper unifier. -/
@[grind =]
theorem unifiable_iff {e₁ e₂ : SExpr C V} :
    e₁.Unifiable e₂ ↔ ∃ θ : Subst C V, θ.IsProper ∧ θ.IsUnifier e₁ e₂ :=
  Iff.rfl

/-- Symmetry of unifiability. -/
theorem Unifiable.symm {e₁ e₂ : SExpr C V} (h : e₁.Unifiable e₂) : e₂.Unifiable e₁ := by
  rcases unifiable_iff.mp h with ⟨θ, hθ, hunif⟩
  exact unifiable_iff.mpr ⟨θ, hθ, hunif.symm⟩

/-- Commutativity of `SExpr.Unifiable`. -/
theorem unifiable_comm {e₁ e₂ : SExpr C V} : e₁.Unifiable e₂ ↔ e₂.Unifiable e₁ :=
  ⟨Unifiable.symm, Unifiable.symm⟩

/-- Reflexivity of unifiability, witnessed by `Subst.empty`. -/
@[simp, grind .]
theorem unifiable_refl (e : SExpr C V) : e.Unifiable e :=
  ⟨.empty, Subst.isProper_empty, Subst.isUnifier_refl _ _⟩

/-- Equal expressions are unifiable. -/
theorem unifiable_of_eq {e₁ e₂ : SExpr C V} (h : e₁ = e₂) : e₁.Unifiable e₂ :=
  h ▸ unifiable_refl e₁

/-- Two distinct constant expressions are not unifiable. -/
theorem not_unifiable_of_isConst_of_ne {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : e₂.IsConst) (hne : e₁ ≠ e₂) : ¬ e₁.Unifiable e₂ := by
  rintro ⟨θ, hθ, hunif⟩
  rw [Subst.isUnifier_iff, apply_eq_self_of_isConst_of_isProper h₁ hθ,
    apply_eq_self_of_isConst_of_isProper h₂ hθ] at hunif
  exact hne hunif

/-- Two constant expressions `const c₁` and `const c₂` are unifiable if and only if `c₁ = c₂`. -/
@[simp]
theorem unifiable_const_iff {c₁ c₂ : SConst C} :
    (SExpr.const c₁ : SExpr C V).Unifiable (.const c₂) ↔ c₁ = c₂ := by
  refine ⟨fun h => ?_, fun h => h ▸ unifiable_refl _⟩
  by_contra hne
  exact not_unifiable_of_isConst_of_ne (isConst_const c₁) (isConst_const c₂)
    (fun hc => hne (const_inj.mp hc)) h

/-- A constant expression and a nonatomic expression are never unifiable. -/
theorem not_unifiable_of_isConst_of_not_isAtom {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : ¬ e₂.IsAtom) : ¬ e₁.Unifiable e₂ := by
  rintro ⟨θ, hθ, hunif⟩
  rw [Subst.isUnifier_iff, apply_eq_self_of_isConst_of_isProper h₁ hθ] at hunif
  have hatom : e₁.IsAtom := isAtom_iff.mpr (Or.inl h₁)
  exact not_isAtom_apply_of_not_isAtom_of_isProper h₂ hθ (hunif ▸ hatom)

/-- A nonatomic expression and a constant expression are never unifiable. -/
theorem not_unifiable_of_not_isAtom_of_isConst {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : e₂.IsConst) : ¬ e₁.Unifiable e₂ :=
  fun h => not_unifiable_of_isConst_of_not_isAtom h₂ h₁ h.symm

/-- Occurs-check ununifiability: if `e₁` is a proper subexpression of `e₂`, then `e₁` and `e₂`
are not unifiable. -/
theorem not_unifiable_of_occursProperly {e₁ e₂ : SExpr C V}
    (h : e₁.OccursProperly e₂) : ¬ e₁.Unifiable e₂ := by
  rintro ⟨θ, hθ, hunif⟩
  have hocc : (e₁.apply θ).OccursProperly (e₂.apply θ) := h.apply_of_isProper hθ
  rw [Subst.isUnifier_iff.mp hunif] at hocc
  exact occursProperly_irrefl _ hocc

/-- Symmetric occurs-check ununifiability: if `e₂` is a proper subexpression of `e₁`, then `e₁`
and `e₂` are not unifiable. -/
theorem not_unifiable_of_occursProperly_symm {e₁ e₂ : SExpr C V}
    (h : e₂.OccursProperly e₁) : ¬ e₁.Unifiable e₂ :=
  fun hu => not_unifiable_of_occursProperly h hu.symm

/-- Over an infinite variable supply `V`, any two unifiable expressions admit infinitely many
proper unifiers. -/
theorem infinite_proper_unifiers_of_unifiable [Infinite V] {e₁ e₂ : SExpr C V}
    (h : e₁.Unifiable e₂) :
    {θ : Subst C V | θ.IsProper ∧ θ.IsUnifier e₁ e₂}.Infinite := by
  rcases unifiable_iff.mp h with ⟨θ, hθ, hunif⟩
  let f : V → Subst C V := fun z => θ.comp (Subst.single z .blackHole)
  have hdom_inf : θ.domᶜ.Infinite := θ.finite_dom.infinite_compl
  have hinj : Set.InjOn f θ.domᶜ := by
    intro z₁ hz₁ z₂ _ heq
    by_contra hne
    have happ := congrArg (fun σ : Subst C V => (SExpr.var z₁ : SExpr C V).apply σ) heq
    simp only [f, Subst.apply_comp, Subst.var_apply_eq_of_notMem_dom_of_isProper hθ hz₁,
      Subst.var_apply_single_self, Subst.var_apply_single_of_ne .blackHole hne] at happ
    exact not_isConst_var z₁ (happ ▸ isConst_blackHole)
  refine (hdom_inf.image hinj).mono ?_
  rintro _ ⟨z, _, rfl⟩
  exact ⟨Subst.isProper_comp_iff.mpr ⟨hθ, Subst.isProper_single z .blackHole⟩, hunif.comp_right _⟩

end

end SExpr

/-! ### Strong and Weak More-Generality Relations -/

namespace Subst

section

variable {C : Type u} {V : Type v}

/-- Strong more-generality relation `θ₁ ⊒_gen θ₂`, holding when `θ₂` is an extension of `θ₁` in
the sense that `θ₁ ◆ θ₂ = θ₂`. -/
def MoreGeneral (θ₁ θ₂ : Subst C V) : Prop :=
  θ₁.comp θ₂ = θ₂

/-- Definitional unfolding of `Subst.MoreGeneral`. -/
theorem moreGeneral_def (θ₁ θ₂ : Subst C V) :
    θ₁.MoreGeneral θ₂ = (θ₁.comp θ₂ = θ₂) :=
  rfl

/-- Characterization of `Subst.MoreGeneral` as `θ₁ ◆ θ₂ = θ₂`. -/
@[grind =]
theorem moreGeneral_iff {θ₁ θ₂ : Subst C V} :
    θ₁.MoreGeneral θ₂ ↔ θ₁.comp θ₂ = θ₂ :=
  Iff.rfl

/-- Worked example of strong more-generality: for distinct variables `X ≠ Y` and any constant
`A`, `{X ↦ Y}` is strongly more general than `{X ↦ A, Y ↦ A}`. -/
theorem moreGeneral_single_var_add_const {X Y : V} (hXY : X ≠ Y) (A : SConst C) :
    (single X (.var Y) : Subst C V).MoreGeneral
      (add (single X (.const A)) (single Y (.const A))) := by
  let θ₂ : Subst C V := add (single X (.const A)) (single Y (.const A))
  have hpX : (single X (.const A) : Subst C V).IsProper := isProper_single X (.const A)
  have hpY : (single Y (.const A) : Subst C V).IsProper := isProper_single Y (.const A)
  have hp₂ : θ₂.IsProper := isProper_add hpX hpY
  rw [moreGeneral_iff, eq_iff_forall_var_apply_eq_of_isProper
    (isProper_comp_iff.mpr ⟨isProper_single X (.var Y), hp₂⟩) hp₂]
  intro v
  rw [apply_comp]
  classical
  by_cases hvX : v = X
  · subst hvX
    have hAX : (SExpr.const A : SExpr C V) ≠ .var v := fun h =>
      SExpr.not_isConst_var v (h ▸ SExpr.isConst_const A)
    have hvdom : v ∈ (single v (.const A) : Subst C V).dom := by
      rw [dom_single_of_ne hAX]
      exact Set.mem_singleton v
    have hYnot : Y ∉ (single v (.const A) : Subst C V).dom := fun h =>
      hXY (Set.mem_singleton_iff.mp (dom_single_subset v (.const A) h)).symm
    rw [var_apply_single_self, var_apply_add_of_notMem_dom hpX hpY hYnot,
      var_apply_single_self, var_apply_add_of_mem_dom hpX hpY hvdom, var_apply_single_self]
  · rw [var_apply_single_of_ne (.var Y) hvX]

/-- The empty substitution `{}` is strongly more general than every substitution. -/
@[simp, grind .]
theorem empty_moreGeneral (θ : Subst C V) : (Subst.empty : Subst C V).MoreGeneral θ :=
  empty_comp θ

/-- A substitution `θ` is strongly more general than `Subst.empty` if and only if `θ = .empty`. -/
@[simp, grind =]
theorem moreGeneral_empty_iff {θ : Subst C V} : θ.MoreGeneral .empty ↔ θ = .empty := by
  rw [moreGeneral_iff, comp_empty]

/-- No non-empty substitution is strongly more general than `Subst.empty`. -/
theorem not_moreGeneral_empty_of_ne {θ : Subst C V} (h : θ ≠ .empty) :
    ¬ θ.MoreGeneral .empty :=
  mt moreGeneral_empty_iff.mp h

/-- The failure substitution `⊥` is not strongly more general than any proper substitution. -/
theorem not_fail_moreGeneral_of_isProper {θ : Subst C V} (hθ : θ.IsProper) :
    ¬ (Subst.fail : Subst C V).MoreGeneral θ := by
  rw [moreGeneral_iff, fail_comp]
  exact hθ.symm

/-- The failure substitution `⊥` is strongly more general than `θ` if and only if `θ = .fail`. -/
@[simp, grind =]
theorem fail_moreGeneral_iff {θ : Subst C V} :
    (Subst.fail : Subst C V).MoreGeneral θ ↔ θ = .fail := by
  rw [moreGeneral_iff, fail_comp, eq_comm]

/-- Every substitution is strongly more general than `Subst.fail`. -/
@[simp, grind .]
theorem moreGeneral_fail (θ : Subst C V) : θ.MoreGeneral .fail :=
  comp_fail θ

/-- Any substitution strongly more general than a proper substitution is itself proper. -/
theorem MoreGeneral.isProper_left {θ₁ θ₂ : Subst C V}
    (h : θ₁.MoreGeneral θ₂) (h₂ : θ₂.IsProper) : θ₁.IsProper := by
  rw [moreGeneral_iff] at h
  exact (isProper_comp_iff.mp (h.symm ▸ h₂)).1

/-- Composition property of strong more-generality: if `θ₀ ⊒_gen θ₁`, then
`θ₀ ⊒_gen (θ₁ ◆ θ₂)` for every substitution `θ₂`. -/
theorem MoreGeneral.comp_right {θ₀ θ₁ : Subst C V}
    (h : θ₀.MoreGeneral θ₁) (θ₂ : Subst C V) : θ₀.MoreGeneral (θ₁.comp θ₂) := by
  rw [moreGeneral_iff, ← comp_assoc, moreGeneral_iff.mp h]

/-- Any extension of a unifier is also a unifier: if `θ₁ ⊒_gen θ₂` and `θ₁` unifies `e₁` and
`e₂`, then `θ₂` unifies `e₁` and `e₂`. -/
theorem MoreGeneral.isUnifier {θ₁ θ₂ : Subst C V} {e₁ e₂ : SExpr C V}
    (hgen : θ₁.MoreGeneral θ₂) (hunif : θ₁.IsUnifier e₁ e₂) : θ₂.IsUnifier e₁ e₂ := by
  rw [← moreGeneral_iff.mp hgen]
  exact hunif.comp_right θ₂

/-- Weak more-generality relation `θ₁ ⊒_w θ₂`, holding when `θ₁ ◆ δ = θ₂` for some substitution
`δ`. -/
def WeaklyMoreGeneral (θ₁ θ₂ : Subst C V) : Prop :=
  ∃ δ : Subst C V, θ₁.comp δ = θ₂

/-- Definitional unfolding of `Subst.WeaklyMoreGeneral`. -/
theorem weaklyMoreGeneral_def (θ₁ θ₂ : Subst C V) :
    θ₁.WeaklyMoreGeneral θ₂ = ∃ δ : Subst C V, θ₁.comp δ = θ₂ :=
  rfl

/-- Characterization of `Subst.WeaklyMoreGeneral` by existence of a right factor `δ`. -/
@[grind =]
theorem weaklyMoreGeneral_iff {θ₁ θ₂ : Subst C V} :
    θ₁.WeaklyMoreGeneral θ₂ ↔ ∃ δ : Subst C V, θ₁.comp δ = θ₂ :=
  Iff.rfl

/-- Strong more-generality implies weak more-generality. -/
theorem MoreGeneral.weaklyMoreGeneral {θ₁ θ₂ : Subst C V} (h : θ₁.MoreGeneral θ₂) :
    θ₁.WeaklyMoreGeneral θ₂ :=
  ⟨θ₂, h⟩

/-- Weak more-generality is reflexive on all substitutions (witnessed by `Subst.empty`). -/
@[simp, grind .]
theorem weaklyMoreGeneral_refl (θ : Subst C V) : θ.WeaklyMoreGeneral θ :=
  ⟨.empty, comp_empty θ⟩

/-- Weak more-generality is transitive. -/
theorem WeaklyMoreGeneral.trans {θ₁ θ₂ θ₃ : Subst C V}
    (h₁₂ : θ₁.WeaklyMoreGeneral θ₂) (h₂₃ : θ₂.WeaklyMoreGeneral θ₃) :
    θ₁.WeaklyMoreGeneral θ₃ := by
  rcases h₁₂ with ⟨δ₁, rfl⟩
  rcases h₂₃ with ⟨δ₂, rfl⟩
  exact ⟨δ₁.comp δ₂, (comp_assoc _ _ _).symm⟩

/-- When `θ₁` is idempotent, weak more-generality and strong more-generality coincide. -/
theorem weaklyMoreGeneral_iff_moreGeneral_of_isIdempotent {θ₁ θ₂ : Subst C V}
    (hidem : θ₁.IsIdempotent) : θ₁.WeaklyMoreGeneral θ₂ ↔ θ₁.MoreGeneral θ₂ := by
  refine ⟨fun ⟨δ, hδ⟩ => ?_, MoreGeneral.weaklyMoreGeneral⟩
  rw [moreGeneral_iff, ← hδ, ← comp_assoc, isIdempotent_iff.mp hidem]

/-- Non-idempotent permutation counterexample: for distinct variables `x ≠ y`, the swap
substitution `π = {x ↦ y, y ↦ x}` is a permutation substitution satisfying `π ◆ π = {}` and
`π ⊒_w {}`, yet `¬ (π ⊒_gen {})`. -/
theorem swap_isPermutation_and_weaklyMoreGeneral_empty {x y : V} (hxy : x ≠ y) :
    let π : Subst C V := add (single x (.var y)) (single y (.var x))
    π.IsPermutation ∧ π.WeaklyMoreGeneral .empty ∧ ¬ π.MoreGeneral .empty := by
  intro π
  classical
  let p : Equiv.Perm V := Equiv.swap x y
  have hp : {z : V | p z ≠ z}.Finite :=
    ((Set.finite_singleton x).insert y).subset fun z hz => by
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      by_contra hnor
      push Not at hnor
      exact hz (Equiv.swap_apply_of_ne_of_ne hnor.2 hnor.1)
  have hpx : (single x (.var y) : Subst C V).IsProper := isProper_single x (.var y)
  have hpy : (single y (.var x) : Subst C V).IsProper := isProper_single y (.var x)
  have hpπ : π.IsProper := isProper_add hpx hpy
  have hyx_var : (SExpr.var y : SExpr C V) ≠ .var x := fun h => hxy (SExpr.var_inj.mp h).symm
  have hxdom : x ∈ (single x (.var y) : Subst C V).dom := by
    rw [dom_single_of_ne hyx_var]
    exact Set.mem_singleton x
  have hπ_eq : π = ofPerm p hp := by
    rw [eq_iff_forall_var_apply_eq_of_isProper hpπ (isProper_ofPerm p hp)]
    intro z
    rw [var_apply_ofPerm]
    by_cases hzx : z = x
    · subst hzx
      rw [var_apply_add_of_mem_dom hpx hpy hxdom, var_apply_single_self]
      simp [p]
    · have hznot : z ∉ (single x (.var y) : Subst C V).dom := fun h =>
        hzx (Set.mem_singleton_iff.mp (dom_single_subset x (.var y) h))
      rw [var_apply_add_of_notMem_dom hpx hpy hznot]
      by_cases hzy : z = y
      · subst hzy
        rw [var_apply_single_self]
        simp [p]
      · rw [var_apply_single_of_ne (.var x) hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hperm : π.IsPermutation := ⟨p, hp, hπ_eq⟩
  have hweak : π.WeaklyMoreGeneral .empty := ⟨π.permInv, hperm.comp_permInv⟩
  have hnot_strong : ¬ π.MoreGeneral .empty := by
    rw [moreGeneral_empty_iff]
    intro heq
    have hx := congrArg (fun σ : Subst C V => (SExpr.var x : SExpr C V).apply σ) heq
    rw [var_apply_add_of_mem_dom hpx hpy hxdom, var_apply_single_self, SExpr.apply_empty] at hx
    exact hxy (SExpr.var_inj.mp hx).symm
  exact ⟨hperm, hweak, hnot_strong⟩

/-- Idempotent-more-general property: a substitution `θ` is idempotent if and only if it is
strongly more general than itself (`θ ⊒_gen θ`). -/
theorem isIdempotent_iff_moreGeneral_self {θ : Subst C V} :
    θ.IsIdempotent ↔ θ.MoreGeneral θ :=
  Iff.rfl

/-- Reflexivity of strong more-generality on idempotent substitutions. -/
theorem IsIdempotent.moreGeneral_self {θ : Subst C V} (h : θ.IsIdempotent) :
    θ.MoreGeneral θ :=
  h

/-- Any substitution strongly more general than itself is idempotent. -/
theorem MoreGeneral.isIdempotent {θ : Subst C V} (h : θ.MoreGeneral θ) :
    θ.IsIdempotent :=
  h

/-- Transitivity of the strong more-generality relation. -/
theorem MoreGeneral.trans {θ₁ θ₂ θ₃ : Subst C V}
    (h₁₂ : θ₁.MoreGeneral θ₂) (h₂₃ : θ₂.MoreGeneral θ₃) : θ₁.MoreGeneral θ₃ := by
  rw [moreGeneral_iff] at h₁₂ h₂₃ ⊢
  rw [← h₂₃, ← comp_assoc, h₁₂]

end

end Subst

/-! ### Most-General Idempotence Relation (`Mgi`) -/

section

variable {C : Type u} {V : Type v}

/-- Relative most-general idempotence relation `Mgi θ₀ e₁ e₂ θ`, stating that `θ` is strongly more
general than every substitution `θ'` that unifies `e₁` and `e₂` and extends `θ₀`. -/
def Mgi (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) (θ : Subst C V) : Prop :=
  ∀ θ' : Subst C V, e₁.apply θ' = e₂.apply θ' ∧ θ₀.MoreGeneral θ' → θ.MoreGeneral θ'

/-- Definitional unfolding of `Mgi`. -/
theorem mgi_def (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) (θ : Subst C V) :
    Mgi θ₀ e₁ e₂ θ =
      ∀ θ' : Subst C V, e₁.apply θ' = e₂.apply θ' ∧ θ₀.MoreGeneral θ' → θ.MoreGeneral θ' :=
  rfl

/-- Characterization of `Mgi` via universal quantification over extending unifiers `θ'`. -/
@[grind =]
theorem mgi_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    Mgi θ₀ e₁ e₂ θ ↔
      ∀ θ' : Subst C V, e₁.apply θ' = e₂.apply θ' ∧ θ₀.MoreGeneral θ' → θ.MoreGeneral θ' :=
  Iff.rfl

/-- Symmetry of `Mgi` in the expression arguments `e₁` and `e₂`. -/
theorem Mgi.symm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgi θ₀ e₁ e₂ θ) : Mgi θ₀ e₂ e₁ θ :=
  fun θ' ⟨heq, hgen⟩ => h θ' ⟨heq.symm, hgen⟩

/-- Equivalence of `Mgi θ₀ e₁ e₂ θ` and `Mgi θ₀ e₂ e₁ θ`. -/
theorem mgi_comm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    Mgi θ₀ e₁ e₂ θ ↔ Mgi θ₀ e₂ e₁ θ :=
  ⟨Mgi.symm, Mgi.symm⟩

/-- Reflexivity property of `Mgi`: whenever `θ₀ = θ`, `Mgi θ₀ e₁ e₂ θ` holds for all expressions
`e₁` and `e₂`. -/
theorem mgi_of_eq {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} (h : θ₀ = θ) :
    Mgi θ₀ e₁ e₂ θ :=
  fun _ ⟨_, hgen⟩ => h ▸ hgen

/-- The environment substitution `θ₀` is always most-general idempotent with respect to itself. -/
@[simp, grind .]
theorem mgi_self (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) : Mgi θ₀ e₁ e₂ θ₀ :=
  mgi_of_eq rfl

/-- Ununifiable property of `Mgi`: if `e₁` and `e₂` are not unifiable, then every substitution `θ`
satisfies `Mgi θ₀ e₁ e₂ θ` with respect to every environment `θ₀`. -/
theorem mgi_of_not_unifiable {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : ¬ e₁.Unifiable e₂) : Mgi θ₀ e₁ e₂ θ := by
  intro θ' ⟨heq, _⟩
  by_cases hθ' : θ'.IsProper
  · exact False.elim (h ⟨θ', hθ', heq⟩)
  · have hfail : θ' = .fail := Classical.not_not.mp (Subst.isProper_iff_ne_fail.not.mp hθ')
    rw [hfail]
    exact Subst.moreGeneral_fail θ

/-- Distinct constants satisfy `Mgi θ₀ e₁ e₂ θ` for any environment `θ₀` and substitution `θ`. -/
theorem mgi_of_isConst_of_ne {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h₁ : e₁.IsConst) (h₂ : e₂.IsConst) (hne : e₁ ≠ e₂) : Mgi θ₀ e₁ e₂ θ :=
  mgi_of_not_unifiable (SExpr.not_unifiable_of_isConst_of_ne h₁ h₂ hne)

/-- If `e₁` is a constant and `e₂` is nonatomic, then `Mgi θ₀ e₁ e₂ θ` holds for any `θ₀` and
`θ`. -/
theorem mgi_of_isConst_of_not_isAtom {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h₁ : e₁.IsConst) (h₂ : ¬ e₂.IsAtom) : Mgi θ₀ e₁ e₂ θ :=
  mgi_of_not_unifiable (SExpr.not_unifiable_of_isConst_of_not_isAtom h₁ h₂)

/-- If `e₁` is nonatomic and `e₂` is a constant, then `Mgi θ₀ e₁ e₂ θ` holds for any `θ₀` and
`θ`. -/
theorem mgi_of_not_isAtom_of_isConst {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : e₂.IsConst) : Mgi θ₀ e₁ e₂ θ :=
  (mgi_of_isConst_of_not_isAtom h₂ h₁).symm

/-- Occurs-check property of `Mgi`: if `e₁` occurs properly in `e₂`, then `Mgi θ₀ e₁ e₂ θ` holds
for any `θ₀` and `θ`. -/
theorem mgi_of_occursProperly {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : e₁.OccursProperly e₂) : Mgi θ₀ e₁ e₂ θ :=
  mgi_of_not_unifiable (SExpr.not_unifiable_of_occursProperly h)

/-- Symmetric occurs-check property of `Mgi`: if `e₂` occurs properly in `e₁`, then
`Mgi θ₀ e₁ e₂ θ` holds for any `θ₀` and `θ`. -/
theorem mgi_of_occursProperly_symm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : e₂.OccursProperly e₁) : Mgi θ₀ e₁ e₂ θ :=
  (mgi_of_occursProperly h).symm

/-- Failure property of `Mgi`: `Subst.fail` satisfies `Mgi θ₀ e₁ e₂ .fail` if and only if no
proper extension `θ'` of `θ₀` unifies `e₁` and `e₂`. -/
theorem mgi_fail_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} :
    Mgi θ₀ e₁ e₂ .fail ↔
      ∀ θ' : Subst C V, θ'.IsProper → θ₀.MoreGeneral θ' → e₁.apply θ' ≠ e₂.apply θ' := by
  rw [mgi_iff]
  refine ⟨fun hmgi θ' hprop hgen heq =>
    Subst.not_fail_moreGeneral_of_isProper hprop (hmgi θ' ⟨heq, hgen⟩),
    fun h θ' ⟨heq, hgen⟩ => ?_⟩
  by_cases hprop : θ'.IsProper
  · exact False.elim (h θ' hprop hgen heq)
  · have hfail : θ' = .fail := Classical.not_not.mp (Subst.isProper_iff_ne_fail.not.mp hprop)
    rw [hfail]
    exact Subst.moreGeneral_fail .fail

/-- Single-variable replacement property of `Mgi`: `θ₀ ◆ {x ↦ e}` satisfies
`Mgi θ₀ (.var x) e (θ₀ ◆ {x ↦ e})` for every environment `θ₀`, variable `x`, and expression `e`. -/
theorem mgi_comp_single (θ₀ : Subst C V) (x : V) (e : SExpr C V) :
    Mgi θ₀ (.var x) e (θ₀.comp (Subst.single x e)) := by
  intro θ' ⟨heq, hgen⟩
  rw [Subst.moreGeneral_iff, Subst.comp_assoc]
  suffices hsingle : (Subst.single x e).comp θ' = θ' by
    rw [hsingle, Subst.moreGeneral_iff.mp hgen]
  by_cases hprop : θ'.IsProper
  · rw [Subst.eq_iff_forall_var_apply_eq_of_isProper
      (Subst.isProper_comp_iff.mpr ⟨Subst.isProper_single x e, hprop⟩) hprop]
    intro v
    rw [Subst.apply_comp]
    classical
    by_cases hv : v = x
    · subst hv
      rw [Subst.var_apply_single_self, heq.symm]
    · rw [Subst.var_apply_single_of_ne e hv]
  · have hfail : θ' = .fail := Classical.not_not.mp (Subst.isProper_iff_ne_fail.not.mp hprop)
    rw [hfail, Subst.comp_fail]

/-- Replacement property of `Mgi`: whenever `e₁` is a variable expression, `θ₀ ◆ {e₁ ↦ e₂}`
satisfies `Mgi θ₀ e₁ e₂ (θ₀ ◆ {e₁ ↦ e₂})`. -/
theorem mgi_comp_replacement_of_isVar {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} (hv : e₁.IsVar) :
    Mgi θ₀ e₁ e₂ (θ₀.comp (Subst.replacement e₁ e₂)) := by
  rcases SExpr.isVar_iff.mp hv with ⟨x, rfl⟩
  rw [Subst.replacement_var]
  exact mgi_comp_single θ₀ x e₂

/-- Instance property of `Mgi`: `Mgi θ₀ e₁ e₂ θ` holds if and only if
`Mgi θ₀ (e₁ ◁ θ₀) (e₂ ◁ θ₀) θ` holds, unconditionally for all substitutions `θ₀` and `θ`. -/
theorem mgi_apply_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    Mgi θ₀ e₁ e₂ θ ↔ Mgi θ₀ (e₁.apply θ₀) (e₂.apply θ₀) θ := by
  simp only [mgi_iff]
  refine forall_congr' fun θ' => imp_congr_left ?_
  refine ⟨fun ⟨heq, hgen⟩ => ?_, fun ⟨heq, hgen⟩ => ?_⟩
  · rw [← Subst.apply_comp, ← Subst.apply_comp, Subst.moreGeneral_iff.mp hgen]
    exact ⟨heq, hgen⟩
  · rw [← Subst.apply_comp, ← Subst.apply_comp, Subst.moreGeneral_iff.mp hgen] at heq
    exact ⟨heq, hgen⟩

/-- Transitivity property of `Mgi` on `cons` expressions: if `θ₁` is most-general idempotent for
`d₁` and `e₁` relative to `θ₀`, and `θ₂` is most-general idempotent for `d₂` and `e₂` relative to
`θ₁`, then `θ₂` is most-general idempotent for `d₁ • d₂` and `e₁ • e₂` relative to `θ₀`. -/
theorem Mgi.cons {θ₀ θ₁ θ₂ : Subst C V} {d₁ d₂ e₁ e₂ : SExpr C V}
    (h₁ : Mgi θ₀ d₁ e₁ θ₁) (h₂ : Mgi θ₁ d₂ e₂ θ₂) :
    Mgi θ₀ (.cons d₁ d₂) (.cons e₁ e₂) θ₂ := by
  intro θ' ⟨heq, hgen₀⟩
  obtain ⟨hl, hr⟩ := Subst.isUnifier_cons_iff.mp heq
  exact h₂ θ' ⟨hr, h₁ θ' ⟨hl, hgen₀⟩⟩

/-- For nonatomic expressions `e₁` and `e₂`, `Mgi` on `e₁.left • e₁.right` and
`e₂.left • e₂.right` is equivalent to `Mgi` on `e₁` and `e₂`. -/
theorem mgi_cons_left_right_of_not_isAtom {θ₀ θ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) :
    Mgi θ₀ (.cons e₁.left e₁.right) (.cons e₂.left e₂.right) θ ↔ Mgi θ₀ e₁ e₂ θ := by
  rw [← SExpr.cons_left_right_of_not_isAtom he₁, ← SExpr.cons_left_right_of_not_isAtom he₂]

/-- Left-right transitivity property of `Mgi` on nonatomic expressions: if `e₁` and `e₂` are
nonatomic, `Mgi θ₀ e₁.left e₂.left θ₁`, and `Mgi θ₁ e₁.right e₂.right θ₂`, then
`Mgi θ₀ e₁ e₂ θ₂`. -/
theorem mgi_of_not_isAtom_of_left_of_right {θ₀ θ₁ θ₂ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hl : Mgi θ₀ e₁.left e₂.left θ₁) (hr : Mgi θ₁ e₁.right e₂.right θ₂) :
    Mgi θ₀ e₁ e₂ θ₂ :=
  (mgi_cons_left_right_of_not_isAtom he₁ he₂).mp (hl.cons hr)

end

/-! ### Reduction Substitutions (`Reduce`) -/

section

variable {C : Type u} {V : Type v}

/-- Variable-set reduction relation `Reduce θ₀ v θ`, stating that every variable in `range(θ)`
belongs to `range(θ₀) ∪ v`. -/
def Reduce (θ₀ : Subst C V) (v : Set V) (θ : Subst C V) : Prop :=
  θ.range ⊆ θ₀.range ∪ v

/-- Definitional unfolding of `Reduce`. -/
theorem reduce_def (θ₀ : Subst C V) (v : Set V) (θ : Subst C V) :
    Reduce θ₀ v θ = (θ.range ⊆ θ₀.range ∪ v) :=
  rfl

/-- Characterization of `Reduce` via range inclusion `θ.range ⊆ θ₀.range ∪ v`. -/
@[grind =]
theorem reduce_iff {θ₀ : Subst C V} {v : Set V} {θ : Subst C V} :
    Reduce θ₀ v θ ↔ θ.range ⊆ θ₀.range ∪ v :=
  Iff.rfl

/-- Reflexivity property of `Reduce`: every substitution `θ` is a reduction with respect to itself
and any variable set `v`. -/
@[simp, grind .]
theorem reduce_self (θ : Subst C V) (v : Set V) : Reduce θ v θ :=
  Set.subset_union_left

/-- Equal substitutions satisfy `Reduce θ₀ v θ` for every variable set `v`. -/
theorem reduce_of_eq {θ₀ : Subst C V} {v : Set V} {θ : Subst C V} (h : θ₀ = θ) :
    Reduce θ₀ v θ :=
  h ▸ reduce_self θ₀ v

/-- Worked positive and negative examples for `Reduce`: for distinct variables `x ≠ y`,
`{x ↦ y}` is a reduction with respect to environment `{x ↦ y}` and `{y}`, whereas `{y ↦ x}` is
not. -/
theorem reduce_single_self_and_not_reduce_single_swap {x y : V} (hxy : x ≠ y) :
    Reduce (Subst.single x (.var y) : Subst C V) {y} (Subst.single x (.var y)) ∧
      ¬ Reduce (Subst.single x (.var y) : Subst C V) {y} (Subst.single y (.var x)) := by
  refine ⟨reduce_self _ _, fun hred => ?_⟩
  have hxy_var : (SExpr.var x : SExpr C V) ≠ .var y := fun h => hxy (SExpr.var_inj.mp h)
  have hyx_var : (SExpr.var y : SExpr C V) ≠ .var x := fun h => hxy (SExpr.var_inj.mp h).symm
  rw [reduce_iff, Subst.range_single_of_ne hxy_var, Subst.range_single_of_ne hyx_var,
    SExpr.vars_var, SExpr.vars_var, Set.union_self, Set.singleton_subset_iff,
    Set.mem_singleton_iff] at hred
  exact hxy hred

/-- Transitivity property of `Reduce`: if `Reduce θ₀ v₁ θ₁` and `Reduce θ₁ v₂ θ₂`, then
`Reduce θ₀ (v₁ ∪ v₂) θ₂`. -/
theorem Reduce.trans {θ₀ θ₁ θ₂ : Subst C V} {v₁ v₂ : Set V}
    (h₁ : Reduce θ₀ v₁ θ₁) (h₂ : Reduce θ₁ v₂ θ₂) : Reduce θ₀ (v₁ ∪ v₂) θ₂ := by
  rw [reduce_iff] at h₁ h₂ ⊢
  refine Set.Subset.trans h₂ ?_
  rw [← Set.union_assoc]
  exact Set.union_subset_union_left v₂ h₁

/-- Reduction fail property: `Subst.fail` is a reduction with respect to any environment `θ₀` and
variable set `v`. -/
@[simp, grind .]
theorem reduce_fail (θ₀ : Subst C V) (v : Set V) : Reduce θ₀ v .fail := by
  simp [reduce_iff]

/-- Monotonicity of `Reduce` in the allowed variable set `v`. -/
theorem Reduce.mono {θ₀ : Subst C V} {v₁ v₂ : Set V} {θ : Subst C V}
    (h : Reduce θ₀ v₁ θ) (hv : v₁ ⊆ v₂) : Reduce θ₀ v₂ θ := by
  rw [reduce_iff] at h ⊢
  exact Set.Subset.trans h (Set.union_subset_union_right θ₀.range hv)

/-- Composing `θ₀` with an expression-indexed replacement `{e₁ ↦ e₂}` yields a reduction whenever
`e₂.vars ⊆ θ₀.range ∪ v`. -/
theorem Reduce.comp_replacement (θ₀ : Subst C V) {v : Set V} (e₁ : SExpr C V) {e₂ : SExpr C V}
    (he₂ : e₂.vars ⊆ θ₀.range ∪ v) :
    Reduce θ₀ v (θ₀.comp (Subst.replacement e₁ e₂)) := by
  rw [reduce_iff]
  refine Set.Subset.trans (Subst.range_comp_subset θ₀ (Subst.replacement e₁ e₂)) ?_
  exact Set.union_subset Set.subset_union_left
    (Set.Subset.trans (Subst.range_replacement_subset e₁ e₂) he₂)

/-- Composing `θ₀` with `{x ↦ e}` yields a reduction whenever `e.vars ⊆ θ₀.range ∪ v`. -/
theorem Reduce.comp_single (θ₀ : Subst C V) {v : Set V} (x : V) {e : SExpr C V}
    (he : e.vars ⊆ θ₀.range ∪ v) :
    Reduce θ₀ v (θ₀.comp (Subst.single x e)) := by
  simpa using Reduce.comp_replacement θ₀ (.var x) he

/-- Unconditional reverse direction of the instance property of `Reduce`: if
`Reduce θ₀ (v ◁ θ₀) θ`, then `Reduce θ₀ v θ`. -/
theorem Reduce.of_applyVarSet {θ₀ : Subst C V} {v : Set V} {θ : Subst C V}
    (h : Reduce θ₀ (Subst.applyVarSet v θ₀) θ) : Reduce θ₀ v θ := by
  rw [reduce_iff] at h ⊢
  refine Set.Subset.trans h (Set.union_subset Set.subset_union_left ?_)
  refine Set.Subset.trans (Subst.applyVarSet_subset v θ₀) ?_
  exact Set.union_subset Set.subset_union_right Set.subset_union_left

/-- Explicit witness refuting the unguarded forward direction of the instance property of `Reduce`:
for any distinct variables `x ≠ y`, `θ₀ = {x ↦ y}`, `v = {x}`, and `θ = {y ↦ x}` satisfy `θ₀` and
`θ` proper and idempotent, `θ₀ ⊒_gen θ`, and `Reduce θ₀ v θ`, while
`¬ Reduce θ₀ (v ◁ θ₀) θ`. -/
theorem reduce_single_and_not_reduce_applyVarSet {x y : V} (hxy : x ≠ y) :
    let θ₀ : Subst C V := Subst.single x (.var y)
    let v : Set V := {x}
    let θ : Subst C V := Subst.single y (.var x)
    θ₀.IsProper ∧ θ₀.IsIdempotent ∧ θ.IsProper ∧ θ.IsIdempotent ∧
      θ₀.MoreGeneral θ ∧ Reduce θ₀ v θ ∧ ¬ Reduce θ₀ (Subst.applyVarSet v θ₀) θ := by
  intro θ₀ v θ
  have hxy_var : (SExpr.var x : SExpr C V) ≠ .var y := fun h => hxy (SExpr.var_inj.mp h)
  have hyx_var : (SExpr.var y : SExpr C V) ≠ .var x := fun h => hxy (SExpr.var_inj.mp h).symm
  have hp₀ : θ₀.IsProper := Subst.isProper_single x (.var y)
  have hidem₀ : θ₀.IsIdempotent := Subst.isIdempotent_single_of_notMem_vars (by simp [hxy])
  have hp : θ.IsProper := Subst.isProper_single y (.var x)
  have hidem : θ.IsIdempotent := Subst.isIdempotent_single_of_notMem_vars (by simp [hxy.symm])
  have hgen : θ₀.MoreGeneral θ := (Subst.comp_single_swap_strict (C := C) hxy).1
  have hred : Reduce θ₀ v θ := by
    rw [reduce_iff]
    exact Set.Subset.trans (Subst.range_single_subset y (.var x)) (by simp [v])
  have hnot_red : ¬ Reduce θ₀ (Subst.applyVarSet v θ₀) θ := by
    rw [reduce_iff, Subst.range_single_of_ne hxy_var, Subst.range_single_of_ne hyx_var]
    simp only [v, θ₀, Subst.applyVarSet_singleton, Subst.var_apply_single_self, SExpr.vars_var,
      Set.union_self, Set.singleton_subset_iff, Set.mem_singleton_iff]
    exact hxy
  exact ⟨hp₀, hidem₀, hp, hidem, hgen, hred, hnot_red⟩

/-- Counterexample to the forward direction of `Reduce θ₀ v θ ↔ Reduce θ₀ (v ◁ θ₀) θ`: whenever
`V` contains two distinct variables `x ≠ y`, there exist proper idempotent substitutions `θ₀, θ`
and a variable set `v` with `θ₀ ⊒_gen θ`, `Reduce θ₀ v θ`, and `¬ Reduce θ₀ (v ◁ θ₀) θ`. -/
theorem exists_reduce_and_not_reduce_applyVarSet {x y : V} (hxy : x ≠ y) :
    ∃ (θ₀ : Subst C V) (v : Set V) (θ : Subst C V),
      θ₀.IsProper ∧ θ₀.IsIdempotent ∧ θ.IsProper ∧ θ.IsIdempotent ∧
        θ₀.MoreGeneral θ ∧ Reduce θ₀ v θ ∧ ¬ Reduce θ₀ (Subst.applyVarSet v θ₀) θ :=
  ⟨Subst.single x (.var y), {x}, Subst.single y (.var x),
    reduce_single_and_not_reduce_applyVarSet hxy⟩

/-- If `θ` is proper and `θ.dom` is disjoint from `v`, then `Subst.applyVarSet v θ = v`. -/
theorem Subst.applyVarSet_eq_self_of_disjoint {θ : Subst C V} {v : Set V}
    (hθ : θ.IsProper) (hdisj : Disjoint θ.dom v) : Subst.applyVarSet v θ = v := by
  ext y
  rw [Subst.mem_applyVarSet_iff]
  refine ⟨fun ⟨x, hxv, hy⟩ => ?_, fun hyv => ⟨y, hyv, ?_⟩⟩
  · rw [Subst.var_apply_eq_of_notMem_dom_of_isProper hθ (Set.disjoint_right.mp hdisj hxv),
      SExpr.vars_var, Set.mem_singleton_iff] at hy
    exact hy ▸ hxv
  · rw [Subst.var_apply_eq_of_notMem_dom_of_isProper hθ (Set.disjoint_right.mp hdisj hyv),
      SExpr.vars_var]
    exact Set.mem_singleton y

/-- Sharp instance property of `Reduce` under domain disjointness: if `θ₀` is proper and
`Disjoint θ₀.dom v`, then `Reduce θ₀ v θ ↔ Reduce θ₀ (v ◁ θ₀) θ`. -/
theorem reduce_iff_reduce_applyVarSet_of_disjoint {θ₀ : Subst C V} {v : Set V} {θ : Subst C V}
    (hθ₀ : θ₀.IsProper) (hdisj : Disjoint θ₀.dom v) :
    Reduce θ₀ v θ ↔ Reduce θ₀ (Subst.applyVarSet v θ₀) θ := by
  rw [Subst.applyVarSet_eq_self_of_disjoint hθ₀ hdisj]

/-- Unconditional stabilization of `Reduce` under iterated variable-set application:
`Reduce θ₀ ((v ◁ θ₀) ◁ θ₀) θ ↔ Reduce θ₀ (v ◁ θ₀) θ` holds for all substitutions `θ₀, θ` and
variable sets `v`, without any properness or idempotence assumption. -/
theorem reduce_applyVarSet_applyVarSet_iff {θ₀ : Subst C V} {v : Set V} {θ : Subst C V} :
    Reduce θ₀ (Subst.applyVarSet (Subst.applyVarSet v θ₀) θ₀) θ ↔
      Reduce θ₀ (Subst.applyVarSet v θ₀) θ := by
  rw [reduce_iff, reduce_iff, Subst.range_union_applyVarSet_applyVarSet_eq]

end

/-! ### Most-General Idempotent Reducing Unifier (`Mgiu`) -/

section

variable {C : Type u} {V : Type v}

/-- Most-general idempotent reducing unifier relation `Mgiu θ₀ e₁ e₂ θ`, holding when `θ` unifies
`e₁` and `e₂`, extends `θ₀`, is most-general idempotent for `e₁` and `e₂` relative to `θ₀`, and is
a reduction with respect to `θ₀` and `vars(e₁, e₂) ◁ θ₀`. -/
def Mgiu (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) (θ : Subst C V) : Prop :=
  e₁.apply θ = e₂.apply θ ∧
    θ₀.MoreGeneral θ ∧
    Mgi θ₀ e₁ e₂ θ ∧
    Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ

/-- Definitional unfolding of `Mgiu`. -/
theorem mgiu_def (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) (θ : Subst C V) :
    Mgiu θ₀ e₁ e₂ θ =
      (e₁.apply θ = e₂.apply θ ∧
        θ₀.MoreGeneral θ ∧
        Mgi θ₀ e₁ e₂ θ ∧
        Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ) :=
  rfl

/-- Four-conjunct characterization of `Mgiu`. -/
@[grind =]
theorem mgiu_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    Mgiu θ₀ e₁ e₂ θ ↔
      e₁.apply θ = e₂.apply θ ∧
        θ₀.MoreGeneral θ ∧
        Mgi θ₀ e₁ e₂ θ ∧
        Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ :=
  Iff.rfl

/-- Unifier projection of `Mgiu`: any `θ` satisfying `Mgiu θ₀ e₁ e₂ θ` unifies `e₁` and `e₂`. -/
theorem Mgiu.isUnifier {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : θ.IsUnifier e₁ e₂ :=
  h.1

/-- Application-equality projection of `Mgiu`. -/
theorem Mgiu.apply_eq {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : e₁.apply θ = e₂.apply θ :=
  h.1

/-- More-generality projection of `Mgiu`: `θ` extends the environment `θ₀`. -/
theorem Mgiu.moreGeneral {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : θ₀.MoreGeneral θ :=
  h.2.1

/-- Most-general-idempotence projection of `Mgiu`. -/
theorem Mgiu.mgi {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : Mgi θ₀ e₁ e₂ θ :=
  h.2.2.1

/-- Reduction property of `Mgiu`: every most-general idempotent reducing unifier is a reduction
with respect to `θ₀` and `vars(e₁, e₂) ◁ θ₀`. -/
theorem Mgiu.reduce {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ :=
  h.2.2.2

/-- Idempotence property of `Mgiu`: any substitution `θ` satisfying `Mgiu θ₀ e₁ e₂ θ` is
idempotent. -/
theorem Mgiu.isIdempotent {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : θ.IsIdempotent := by
  rw [Subst.isIdempotent_iff_moreGeneral_self]
  exact h.mgi θ ⟨h.apply_eq, h.moreGeneral⟩

/-- Symmetry property of `Mgiu` in `e₁` and `e₂`. -/
theorem Mgiu.symm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : Mgiu θ₀ e₂ e₁ θ := by
  refine ⟨h.apply_eq.symm, h.moreGeneral, h.mgi.symm, ?_⟩
  rw [SExpr.varsPair_comm]
  exact h.reduce

/-- Equivalence of `Mgiu θ₀ e₁ e₂ θ` and `Mgiu θ₀ e₂ e₁ θ`. -/
theorem mgiu_comm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    Mgiu θ₀ e₁ e₂ θ ↔ Mgiu θ₀ e₂ e₁ θ :=
  ⟨Mgiu.symm, Mgiu.symm⟩

/-- Unconditional instance property of `Mgiu`: `Mgiu θ₀ e₁ e₂ θ` holds if and only if
`Mgiu θ₀ (e₁ ◁ θ₀) (e₂ ◁ θ₀) θ` holds, for arbitrary substitutions `θ₀` and `θ` without any
idempotence hypothesis on `θ₀`. -/
theorem mgiu_apply_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    Mgiu θ₀ e₁ e₂ θ ↔ Mgiu θ₀ (e₁.apply θ₀) (e₂.apply θ₀) θ := by
  simp only [mgiu_iff, ← mgi_apply_iff, ← Subst.applyVarSet_varsPair,
    reduce_applyVarSet_applyVarSet_iff]
  refine ⟨fun ⟨heq, hgen, hmgi, hred⟩ => ?_, fun ⟨heq, hgen, hmgi, hred⟩ => ?_⟩
  · rw [← Subst.apply_comp, ← Subst.apply_comp, Subst.moreGeneral_iff.mp hgen]
    exact ⟨heq, hgen, hmgi, hred⟩
  · rw [← Subst.apply_comp, ← Subst.apply_comp, Subst.moreGeneral_iff.mp hgen] at heq
    exact ⟨heq, hgen, hmgi, hred⟩

/-- Stated instance property of `Mgiu` under idempotence of the environment substitution `θ₀`,
proved directly via `θ₀ ◆ θ₀ = θ₀` as in the source text. -/
theorem mgiu_apply_iff_of_isIdempotent {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (hidem : θ₀.IsIdempotent) :
    Mgiu θ₀ e₁ e₂ θ ↔ Mgiu θ₀ (e₁.apply θ₀) (e₂.apply θ₀) θ := by
  simp only [mgiu_iff, ← mgi_apply_iff, ← Subst.applyVarSet_varsPair, ← Subst.applyVarSet_comp,
    Subst.isIdempotent_iff.mp hidem]
  refine ⟨fun ⟨heq, hgen, hmgi, hred⟩ => ?_, fun ⟨heq, hgen, hmgi, hred⟩ => ?_⟩
  · rw [← Subst.apply_comp, ← Subst.apply_comp, Subst.moreGeneral_iff.mp hgen]
    exact ⟨heq, hgen, hmgi, hred⟩
  · rw [← Subst.apply_comp, ← Subst.apply_comp, Subst.moreGeneral_iff.mp hgen] at heq
    exact ⟨heq, hgen, hmgi, hred⟩

/-! ### Synthesis Combinators and Worked Benchmark Examples for `Mgiu` -/

/-- The environment `θ₀` satisfies `Mgiu θ₀ e₁ e₂ θ₀` if and only if `e₁ ◁ θ₀ = e₂ ◁ θ₀` and `θ₀`
is idempotent. -/
theorem mgiu_self_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} :
    Mgiu θ₀ e₁ e₂ θ₀ ↔ e₁.apply θ₀ = e₂.apply θ₀ ∧ θ₀.IsIdempotent :=
  ⟨fun h => ⟨h.apply_eq, h.isIdempotent⟩,
    fun ⟨heq, hidem⟩ => ⟨heq, hidem.moreGeneral_self, mgi_self θ₀ e₁ e₂, reduce_self θ₀ _⟩⟩

/-- Failure characterization of `Mgiu`: `Subst.fail` is a most-general idempotent reducing unifier
of `e₁` and `e₂` relative to `θ₀` if and only if no proper extension of `θ₀` unifies `e₁` and
`e₂`. -/
theorem mgiu_fail_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} :
    Mgiu θ₀ e₁ e₂ .fail ↔
      ∀ θ' : Subst C V, θ'.IsProper → θ₀.MoreGeneral θ' → e₁.apply θ' ≠ e₂.apply θ' := by
  simp [mgiu_iff, mgi_fail_iff]

/-- If `e₁` and `e₂` are not unifiable, then `Subst.fail` satisfies `Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_not_unifiable {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : ¬ e₁.Unifiable e₂) : Mgiu θ₀ e₁ e₂ .fail :=
  ⟨by simp, Subst.moreGeneral_fail θ₀, mgi_of_not_unifiable h, reduce_fail θ₀ _⟩

/-- Replacement property for `Mgiu`: if `θ₀` is idempotent, `e₁` is a variable that does not occur
properly in `e₂`, and `θ₀` misses both `e₁` and `e₂`, then `θ₀ ◆ {e₁ ↦ e₂}` satisfies
`Mgiu θ₀ e₁ e₂ (θ₀ ◆ {e₁ ↦ e₂})`. -/
theorem mgiu_comp_replacement_of_isVar {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hidem : θ₀.IsIdempotent) (hv : e₁.IsVar) (hocc : ¬ e₁.OccursProperly e₂)
    (hm₁ : θ₀.Misses e₁) (hm₂ : θ₀.Misses e₂) :
    Mgiu θ₀ e₁ e₂ (θ₀.comp (Subst.replacement e₁ e₂)) := by
  have hunif :
      e₁.apply (θ₀.comp (Subst.replacement e₁ e₂)) =
        e₂.apply (θ₀.comp (Subst.replacement e₁ e₂)) := by
    rw [Subst.apply_comp, Subst.apply_comp, Subst.misses_iff.mp hm₁, Subst.misses_iff.mp hm₂,
      Subst.apply_replacement_self_of_isVar hv]
    classical
    by_cases heq : e₁ = e₂
    · subst heq
      rw [Subst.replacement_self, SExpr.apply_empty]
    · have hnocc : ¬ e₁.OccursIn e₂ := fun hin =>
        (SExpr.occursIn_iff.mp hin).elim hocc heq
      rw [Subst.apply_replacement_of_isVar_of_not_occursIn hv hnocc]
  have hred :
      Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀)
        (θ₀.comp (Subst.replacement e₁ e₂)) := by
    refine Reduce.comp_replacement θ₀ e₁ ?_
    rw [SExpr.varsPair_def, Subst.applyVarSet_union, Subst.applyVarSet_vars_of_misses hm₂]
    exact Set.Subset.trans Set.subset_union_right Set.subset_union_right
  exact ⟨hunif, hidem.moreGeneral_self.comp_right _, mgi_comp_replacement_of_isVar hv, hred⟩

/-- Instantiated replacement property for `Mgiu`: if `θ₀` is idempotent, `e₁ ◁ θ₀` is a variable,
and `e₁ ◁ θ₀` does not occur properly in `e₂ ◁ θ₀`, then
`θ₀ ◆ {(e₁ ◁ θ₀) ↦ (e₂ ◁ θ₀)}` satisfies `Mgiu θ₀ e₁ e₂ (θ₀ ◆ {(e₁ ◁ θ₀) ↦ (e₂ ◁ θ₀)})`. -/
theorem mgiu_comp_replacement_apply_of_isVar {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hidem : θ₀.IsIdempotent) (hv : (e₁.apply θ₀).IsVar)
    (hocc : ¬ (e₁.apply θ₀).OccursProperly (e₂.apply θ₀)) :
    Mgiu θ₀ e₁ e₂ (θ₀.comp (Subst.replacement (e₁.apply θ₀) (e₂.apply θ₀))) := by
  rw [mgiu_apply_iff]
  refine mgiu_comp_replacement_of_isVar hidem hv hocc ?_ ?_
  · rw [Subst.misses_iff, ← Subst.apply_comp, Subst.isIdempotent_iff.mp hidem]
  · rw [Subst.misses_iff, ← Subst.apply_comp, Subst.isIdempotent_iff.mp hidem]

/-- Sequential composition of `Mgiu` across `cons` expressions: if `Mgiu θ₀ d₁ e₁ θ₁` and
`Mgiu θ₁ d₂ e₂ θ₂`, then `Mgiu θ₀ (d₁ • d₂) (e₁ • e₂) θ₂`. -/
theorem Mgiu.cons {θ₀ θ₁ θ₂ : Subst C V} {d₁ d₂ e₁ e₂ : SExpr C V}
    (h₁ : Mgiu θ₀ d₁ e₁ θ₁) (h₂ : Mgiu θ₁ d₂ e₂ θ₂) :
    Mgiu θ₀ (.cons d₁ d₂) (.cons e₁ e₂) θ₂ := by
  have hunif : Subst.IsUnifier θ₂ (.cons d₁ d₂) (.cons e₁ e₂) :=
    Subst.isUnifier_cons_iff.mpr ⟨h₂.moreGeneral.isUnifier h₁.isUnifier, h₂.isUnifier⟩
  have hgen : θ₀.MoreGeneral θ₂ := h₁.moreGeneral.trans h₂.moreGeneral
  have hmgi : Mgi θ₀ (.cons d₁ d₂) (.cons e₁ e₂) θ₂ := h₁.mgi.cons h₂.mgi
  have hred : Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair (.cons d₁ d₂) (.cons e₁ e₂)) θ₀) θ₂ := by
    have hpair :
        SExpr.varsPair (.cons d₁ d₂) (.cons e₁ e₂) =
          SExpr.varsPair d₁ e₁ ∪ SExpr.varsPair d₂ e₂ := by
      ext x
      simp only [SExpr.varsPair_def, SExpr.vars_cons, Set.mem_union]
      tauto
    rw [reduce_iff, hpair, Subst.applyVarSet_union]
    have hr₁ := reduce_iff.mp h₁.reduce
    have hr₂ := reduce_iff.mp h₂.reduce
    have hsub₂ :
        Subst.applyVarSet (SExpr.varsPair d₂ e₂) θ₁ ⊆
          Subst.applyVarSet (SExpr.varsPair d₂ e₂) θ₀ ∪ θ₁.range := by
      conv_lhs => rw [← Subst.moreGeneral_iff.mp h₁.moreGeneral]
      rw [Subst.applyVarSet_comp]
      exact Subst.applyVarSet_subset _ θ₁
    refine Set.Subset.trans hr₂ (Set.union_subset ?_ ?_)
    · exact Set.Subset.trans hr₁
        (Set.union_subset Set.subset_union_left
          (Set.Subset.trans Set.subset_union_left Set.subset_union_right))
    · refine Set.Subset.trans hsub₂ (Set.union_subset ?_ ?_)
      · exact Set.Subset.trans Set.subset_union_right Set.subset_union_right
      · exact Set.Subset.trans hr₁
          (Set.union_subset Set.subset_union_left
            (Set.Subset.trans Set.subset_union_left Set.subset_union_right))
  exact ⟨Subst.isUnifier_iff.mp hunif, hgen, hmgi, hred⟩

/-- Left-right synthesis property of `Mgiu` on nonatomic expressions: if `e₁` and `e₂` are
nonatomic, `Mgiu θ₀ e₁.left e₂.left θ₁`, and `Mgiu θ₁ e₁.right e₂.right θ₂`, then
`Mgiu θ₀ e₁ e₂ θ₂`. -/
theorem mgiu_of_not_isAtom_of_left_of_right {θ₀ θ₁ θ₂ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hl : Mgiu θ₀ e₁.left e₂.left θ₁) (hr : Mgiu θ₁ e₁.right e₂.right θ₂) :
    Mgiu θ₀ e₁ e₂ θ₂ := by
  have hc := hl.cons hr
  rwa [← SExpr.cons_left_right_of_not_isAtom he₁, ← SExpr.cons_left_right_of_not_isAtom he₂] at hc

/-- First worked benchmark example for `Mgiu`: for distinct variables `X ≠ Y` and `X ≠ Z` and
`θ₀ = {X ↦ Y}`, the substitution `θ₁ = {X ↦ Z, Y ↦ Z}` satisfies `Mgiu θ₀ (.var Y) (.var Z) θ₁`. -/
theorem mgiu_example_first {X Y Z : V} (hXY : X ≠ Y) (hXZ : X ≠ Z) :
    Mgiu (Subst.single X (.var Y) : Subst C V) (.var Y) (.var Z)
      (Subst.add (Subst.single X (.var Z)) (Subst.single Y (.var Z))) := by
  have hpX : (Subst.single X (.var Z) : Subst C V).IsProper := Subst.isProper_single X (.var Z)
  have hpY : (Subst.single Y (.var Z) : Subst C V).IsProper := Subst.isProper_single Y (.var Z)
  have hZX : (SExpr.var Z : SExpr C V) ≠ .var X := fun h => hXZ (SExpr.var_inj.mp h).symm
  have hXdom : X ∈ (Subst.single X (.var Z) : Subst C V).dom := by
    rw [Subst.dom_single_of_ne hZX]
    exact Set.mem_singleton X
  have hcomp_eq :
      (Subst.single X (.var Y) : Subst C V).comp (Subst.single Y (.var Z)) =
        Subst.add (Subst.single X (.var Z)) (Subst.single Y (.var Z)) := by
    rw [Subst.eq_iff_forall_var_apply_eq_of_isProper
      (Subst.isProper_comp_iff.mpr ⟨Subst.isProper_single X (.var Y), hpY⟩)
      (Subst.isProper_add hpX hpY)]
    intro v
    rw [Subst.apply_comp]
    classical
    by_cases hvX : v = X
    · subst hvX
      rw [Subst.var_apply_single_self, Subst.var_apply_single_self,
        Subst.var_apply_add_of_mem_dom hpX hpY hXdom, Subst.var_apply_single_self]
    · have hvnot : v ∉ (Subst.single X (.var Z) : Subst C V).dom := fun h =>
        hvX (Set.mem_singleton_iff.mp (Subst.dom_single_subset X (.var Z) h))
      rw [Subst.var_apply_single_of_ne (.var Y) hvX,
        Subst.var_apply_add_of_notMem_dom hpX hpY hvnot]
  rw [← hcomp_eq, ← Subst.replacement_var Y (.var Z)]
  refine mgiu_comp_replacement_of_isVar ?_ (SExpr.isVar_var Y)
    (SExpr.not_occursProperly_var _ Z) ?_ ?_
  · exact Subst.isIdempotent_single_of_notMem_vars (by simp [hXY])
  · rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.var Y) hXY.symm
  · rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.var Y) hXZ.symm

/-- Second worked benchmark example for `Mgiu`: for pairwise distinct variables `X, Y, Z` and
`θ₀ = {X ↦ Y}`, the substitution `θ₂ = {X ↦ Y, Z ↦ Y}` also satisfies
`Mgiu θ₀ (.var Y) (.var Z) θ₂`. -/
theorem mgiu_example_second {X Y Z : V} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    Mgiu (Subst.single X (.var Y) : Subst C V) (.var Y) (.var Z)
      (Subst.add (Subst.single X (.var Y)) (Subst.single Z (.var Y))) := by
  have hpX : (Subst.single X (.var Y) : Subst C V).IsProper := Subst.isProper_single X (.var Y)
  have hpZ : (Subst.single Z (.var Y) : Subst C V).IsProper := Subst.isProper_single Z (.var Y)
  have hYX : (SExpr.var Y : SExpr C V) ≠ .var X := fun h => hXY (SExpr.var_inj.mp h).symm
  have hXdom : X ∈ (Subst.single X (.var Y) : Subst C V).dom := by
    rw [Subst.dom_single_of_ne hYX]
    exact Set.mem_singleton X
  have hcomp_eq :
      (Subst.single X (.var Y) : Subst C V).comp (Subst.single Z (.var Y)) =
        Subst.add (Subst.single X (.var Y)) (Subst.single Z (.var Y)) := by
    rw [Subst.eq_iff_forall_var_apply_eq_of_isProper
      (Subst.isProper_comp_iff.mpr ⟨hpX, hpZ⟩) (Subst.isProper_add hpX hpZ)]
    intro v
    rw [Subst.apply_comp]
    classical
    by_cases hvX : v = X
    · subst hvX
      rw [Subst.var_apply_single_self, Subst.var_apply_single_of_ne (.var Y) hYZ,
        Subst.var_apply_add_of_mem_dom hpX hpZ hXdom, Subst.var_apply_single_self]
    · have hvnot : v ∉ (Subst.single X (.var Y) : Subst C V).dom := fun h =>
        hvX (Set.mem_singleton_iff.mp (Subst.dom_single_subset X (.var Y) h))
      rw [Subst.var_apply_single_of_ne (.var Y) hvX,
        Subst.var_apply_add_of_notMem_dom hpX hpZ hvnot]
  apply Mgiu.symm
  rw [← hcomp_eq, ← Subst.replacement_var Z (.var Y)]
  refine mgiu_comp_replacement_of_isVar ?_ (SExpr.isVar_var Z)
    (SExpr.not_occursProperly_var _ Y) ?_ ?_
  · exact Subst.isIdempotent_single_of_notMem_vars (by simp [hXY])
  · rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.var Y) hXZ.symm
  · rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.var Y) hXY.symm

/-- Non-uniqueness of `Mgiu`: for pairwise distinct variables `X, Y, Z` and `θ₀ = {X ↦ Y}`,
`θ₁ = {X ↦ Z, Y ↦ Z}` and `θ₂ = {X ↦ Y, Z ↦ Y}` are distinct substitutions both satisfying
`Mgiu θ₀ (.var Y) (.var Z) ·`. -/
theorem mgiu_example_nonunique {X Y Z : V} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    let θ₀ : Subst C V := Subst.single X (.var Y)
    let θ₁ : Subst C V := Subst.add (Subst.single X (.var Z)) (Subst.single Y (.var Z))
    let θ₂ : Subst C V := Subst.add (Subst.single X (.var Y)) (Subst.single Z (.var Y))
    Mgiu θ₀ (.var Y) (.var Z) θ₁ ∧ Mgiu θ₀ (.var Y) (.var Z) θ₂ ∧ θ₁ ≠ θ₂ := by
  intro θ₀ θ₁ θ₂
  refine ⟨mgiu_example_first hXY hXZ, mgiu_example_second hXY hXZ hYZ, fun heq => ?_⟩
  have hY₁ : Y ∉ (Subst.single X (.var Z) : Subst C V).dom := fun h =>
    hXY (Set.mem_singleton_iff.mp (Subst.dom_single_subset X (.var Z) h)).symm
  have hY₀ : Y ∉ θ₀.dom := fun h =>
    hXY (Set.mem_singleton_iff.mp (Subst.dom_single_subset X (.var Y) h)).symm
  have happ := congrArg (fun σ : Subst C V => (SExpr.var Y : SExpr C V).apply σ) heq
  rw [Subst.var_apply_add_of_notMem_dom
      (Subst.isProper_single X (.var Z)) (Subst.isProper_single Y (.var Z)) hY₁,
    Subst.var_apply_single_self,
    Subst.var_apply_add_of_notMem_dom
      (Subst.isProper_single X (.var Y)) (Subst.isProper_single Z (.var Y)) hY₀,
    Subst.var_apply_single_of_ne (.var Y) hYZ] at happ
  exact hYZ (SExpr.var_inj.mp happ).symm

/-- Third worked benchmark example for `Mgiu`: for pairwise distinct variables `X, Y, Z` and
`θ₀ = {X ↦ Y}`, the substitution `θ₃ = {Y ↦ Z}` unifies `.var Y` and `.var Z`, yet fails to
extend `θ₀` and therefore does not satisfy `Mgiu θ₀ (.var Y) (.var Z) θ₃`. -/
theorem isUnifier_and_not_mgiu_single {X Y Z : V} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    let θ₀ : Subst C V := Subst.single X (.var Y)
    let θ₃ : Subst C V := Subst.single Y (.var Z)
    θ₃.IsUnifier (.var Y) (.var Z) ∧
      ¬ θ₀.MoreGeneral θ₃ ∧
      ¬ Mgiu θ₀ (.var Y) (.var Z) θ₃ := by
  intro θ₀ θ₃
  have hunif : θ₃.IsUnifier (.var Y) (.var Z) := by
    rw [Subst.isUnifier_iff, Subst.var_apply_single_self,
      Subst.var_apply_single_of_ne (.var Z) hYZ.symm]
  have hnot_gen : ¬ θ₀.MoreGeneral θ₃ := by
    rw [Subst.moreGeneral_iff]
    intro heq
    have hX := congrArg (fun σ : Subst C V => (SExpr.var X : SExpr C V).apply σ) heq
    rw [Subst.apply_comp, Subst.var_apply_single_self, Subst.var_apply_single_self,
      Subst.var_apply_single_of_ne (.var Z) hXY] at hX
    exact hXZ (SExpr.var_inj.mp hX).symm
  exact ⟨hunif, hnot_gen, fun hmgiu => hnot_gen hmgiu.moreGeneral⟩

end

end Papers.arxiv_2508_11136
