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

public import Papers.arxiv_2508_11136.Unifiers
public import Papers.arxiv_2508_11136.WellFoundedRelations
import Mathlib.Order.WellFounded

/-!
# Unification Specification, Non-Recursive Branches, and Termination Order

This module formalizes the declarative specification, non-recursive synthesis branches,
lexicographic well-founded unification relation, and recursive step and termination theorems from
Richard Waldinger's paper *"Automating the Derivation of Unification Algorithms: A Case Study in
Deductive Program Synthesis"* (`arXiv:2508.11136`, Section "The Derivation of the Unification
Algorithm"), under standard Lean axioms. All definitions and theorems are universe-polymorphic
over `{C : Type u}` and `{V : Type v}` without decidable-equality assumptions.

## Main declarations

* `Papers.arxiv_2508_11136.UnifyIO`, `Papers.arxiv_2508_11136.unifyIO_iff_expanded`:
  declarative input-output specification `θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂ θ` and its expanded
  four-conjunct characterization under the paraphrased idempotence assumption `θ₀.MoreGeneral θ₀`.
* Non-recursive derivation branches:
  `mgiu_self_of_isIdempotent_of_eq`, `unifyIO_self_of_eq`, `mgiu_fail_iff_mgi_fail`,
  `mgiu_fail_of_not_isProper`, `mgiu_fail_of_isConst_of_isConst_of_ne`,
  `mgiu_fail_of_isConst_of_not_isAtom`, `mgiu_fail_of_not_isAtom_of_isConst`,
  `mgiu_fail_of_occursProperly`, `mgiu_ite_eq_fail_of_occursIn`, and
  `mgiu_comp_replacement_of_not_occursIn`.
* `Papers.arxiv_2508_11136.UnifyInput`, `Papers.arxiv_2508_11136.rangeVarsSet`,
  `Papers.arxiv_2508_11136.rangeVarsRel`, `Papers.arxiv_2508_11136.sizeFirstRel`,
  `Papers.arxiv_2508_11136.sizeSecondRel`, `Papers.arxiv_2508_11136.uRel`,
  `Papers.arxiv_2508_11136.uRelSecond`: input triple carrier, `range-vars` and `size` component
  orders, and the lexicographic unification well-founded relations (`wellFounded_uRel`,
  `wellFounded_uRelSecond`, `uRel_iff_subset`, `uRel_of_rangeVars`, `uRel_of_sizeFirst`).
* Recursive call termination and step theorems:
  argument-swapping decreases (`uRel_swap_of_size_lt`, `uRel_swap_of_isConst_of_isVar`,
  `uRel_swap_of_not_isAtom_of_isVar`), environment-application decreases
  (`rangeVarsRel_apply_of_not_misses_pair`, `uRel_apply_of_not_misses_pair`, together with the
  non-idempotent swap-permutation counterexample `swap_not_isIdempotent_and_not_uRel_apply`), and
  nested nonatomic decreases and reduction bounds (`uRel_left_of_range_subset`,
  `uRel_right_of_range_subset`, `uRel_left_of_not_isAtom`, `range_subset_of_mgiu_left`,
  `isIdempotent_and_uRel_right_of_mgiu_left`, `uRel_right_self_of_not_isAtom`,
  `uRel_left_of_mgiu_right`, `mgiu_of_not_isAtom_of_right_of_left`,
  `reduce_and_range_subset_of_not_isAtom_of_left_of_right`).

## Source correspondence

* `unify.tex`, lines 2295–2464 (`sec:spec-first`, `unif:cond-IO`, `unif:spec`, `ass:init`,
  `goal:init`, `ass:idem`, `goal-exp-init`): `UnifyIO`, `unifyIO_def`, `unifyIO_iff`,
  `unifyIO_iff_isIdempotent_imp_expanded`, `unifyIO_iff_expanded`.
* `unify.tex`, lines 2465–2658 (`sec:eq-exps`, `ass:neq`): `mgiu_self_of_isIdempotent_of_eq`,
  `unifyIO_self_of_eq`.
* `unify.tex`, lines 2659–2861 (`sec:fail-env`, `goal-mgi-failure`, `ass:prop`):
  `mgiu_fail_iff_mgi_fail`, `mgi_fail_of_not_isProper`, `mgiu_fail_of_not_isProper`,
  `unifyIO_fail_of_not_isProper`.
* `unify.tex`, lines 2863–2920 and 5915–5943: `mgiu_fail_of_isConst_of_isConst_of_ne`,
  `mgiu_fail_of_isConst_of_not_isAtom`, `mgiu_fail_of_not_isAtom_of_isConst`, and `UnifyIO`
  corollaries.
* `unify.tex`, lines 2923–3181 (`sec:occurs-check`, `ass:not-occ`, `ass:non-sub`):
  `mgiu_fail_of_occursProperly`, `mgiu_fail_of_occursProperly_symm`, `unifyIO_ite_isProper`,
  `mgiu_ite_eq_fail_of_occursIn`, `unifyIO_ite_eq_fail_of_occursIn`.
* `unify.tex`, lines 3182–3625 (`sec:replacement`, `ass:is-var`, `ass:miss`, `ass:miss-para`):
  `mgiu_comp_replacement_of_not_occursIn`, `unifyIO_comp_replacement_of_not_occursIn`,
  `unifyIO_comp_replacement_of_isVar`, `range_comp_replacement_eq_of_not_occursIn`.
* `unify.tex`, lines 3681–3905 (`par:wfrelunif`, `def:range-vars`, `def:size-first`, `def:u-rel`,
  `prop:range-vars`, `prop:size-first`, `prop:range-vars-hyp`, `hyp:ind-size1`): `UnifyInput`,
  `rangeVarsSet`, `rangeVarsRel`, `wellFounded_rangeVarsRel`, `sizeFirstRel`, `sizeSecondRel`,
  `uRel`, `uRelSecond`, `uRel_iff_subset`, `uRel_of_rangeVars`, `uRel_of_sizeFirst`,
  `wellFounded_uRel`, `wellFounded_uRelSecond`, `rangeVars_indHyp_of_uRel_indHyp`,
  `sizeFirst_indHyp_of_uRel_indHyp`.
* `unify.tex`, lines 3907–4265: `uRel_swap_of_size_lt`, `uRel_swap_of_isConst_of_isVar`,
  `uRel_swap_of_not_isAtom_of_isVar`, `not_uRel_swap_cons_var_const`,
  `rangeVarsRel_apply_of_not_misses_pair`, `uRel_apply_of_not_misses_pair`,
  `uRel_apply_of_not_misses_left`, `uRel_apply_of_not_misses_right`,
  `swap_not_isIdempotent_and_not_uRel_apply`, `fail_isIdempotent_not_misses_and_not_rangeVarsRel`.
* `unify.tex`, lines 4266–5884 (`par:nonatomicindhyp`, `ass:left-int-ind`, `ass:right-int-ind`,
  `hyp:L-ind`, `ass:left-idem`, `ass:left-range-vars`, `hyp:R-ind`, `def:nest`, `goal:red-nest`):
  `uRel_left_of_range_subset`, `uRel_right_of_range_subset`, `uRel_left_of_not_isAtom`,
  `Mgiu.range_subset`, `range_subset_of_mgiu_left`, `isIdempotent_and_uRel_right_of_mgiu_left`,
  `uRel_right_of_mgiu_left`, `uRel_right_self_of_not_isAtom`, `uRel_left_of_mgiu_right`,
  `mgiu_of_not_isAtom_of_right_of_left`, `varsPair_eq_right_union_left_of_not_isAtom`,
  `reduce_and_range_subset_of_not_isAtom_of_left_of_right`.

## Formalization Notes

* In `unify.tex`, line 4059, an informal prose remark states that arguments can be reversed with
  strictly decreasing size *"if the second argument is an atom and the first is not"*. When the
  second argument is a constant atom `c` (of size `1`) and the first is `x • y` for variables
  `x, y` (also of size `1 + 0 + 0 = 1`), `size(e₂) < size(e₁)` does not hold and `uRel` fails to
  decrease (`not_uRel_swap_cons_var_const`). Consistent with this, the synthesized algorithm in
  `unify.tex`, lines 5941–5946, tests `is-const(e₂)` first (returning `⊥`) and reverses arguments
  only when `is-var(e₂)` (`uRel_swap_of_not_isAtom_of_isVar`).
* In `unify.tex`, lines 4193–4199, the intermediate tableau assertion box omits `is-proper(Θ)` from
  the antecedent `idem(Θ) ∧ ¬ misses(Θ, E)` of the vars-range proper-subset property, whereas the
  original statement at line 580 and the surrounding goal rows at lines 4179, 4214, and 4225
  explicitly require `is-proper(θ₀)`. Without `Subst.IsProper`, `Θ = ⊥` satisfies `idem(⊥)` and
  `¬ misses(⊥, ⟨nil, nil⟩)` while both range-union-vars sets equal `∅`
  (`fail_isIdempotent_not_misses_and_not_rangeVarsRel`).
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe u v

/-! ### Input-Output Specification and Initial Expansion -/

section Specification

variable {C : Type u} {V : Type v}

/-- Input-output specification `idem(θ₀) ⇒ mgiu(θ₀, e₁, e₂, θ)` for the three-argument unification
algorithm with environment substitution `θ₀`. -/
def UnifyIO (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) (θ : Subst C V) : Prop :=
  θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂ θ

/-- Definitional unfolding of `UnifyIO`. -/
theorem unifyIO_def (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) (θ : Subst C V) :
    UnifyIO θ₀ e₁ e₂ θ = (θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂ θ) :=
  rfl

/-- Characterization of `UnifyIO` as `θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂ θ`. -/
@[simp, grind =]
theorem unifyIO_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    UnifyIO θ₀ e₁ e₂ θ ↔ (θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂ θ) :=
  Iff.rfl

/-- Any substitution satisfies `UnifyIO θ₀ e₁ e₂ θ` vacuously when `θ₀` is not idempotent. -/
theorem unifyIO_of_not_isIdempotent {θ₀ : Subst C V} (h : ¬ θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) (θ : Subst C V) : UnifyIO θ₀ e₁ e₂ θ :=
  fun hidem ↦ absurd hidem h

/-- Any substitution satisfying `Mgiu θ₀ e₁ e₂ θ` satisfies `UnifyIO θ₀ e₁ e₂ θ`. -/
theorem Mgiu.unifyIO {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : Mgiu θ₀ e₁ e₂ θ) : UnifyIO θ₀ e₁ e₂ θ :=
  fun _ ↦ h

/-- Symmetry of `UnifyIO` in the unified expressions `e₁` and `e₂`. -/
theorem UnifyIO.symm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : UnifyIO θ₀ e₁ e₂ θ) : UnifyIO θ₀ e₂ e₁ θ :=
  fun hidem ↦ (h hidem).symm

/-- Commutativity of `UnifyIO` in its expression arguments. -/
theorem unifyIO_comm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    UnifyIO θ₀ e₁ e₂ θ ↔ UnifyIO θ₀ e₂ e₁ θ :=
  ⟨UnifyIO.symm, UnifyIO.symm⟩

/-- Instance invariance of `UnifyIO`: `UnifyIO θ₀ e₁ e₂ θ` is equivalent to
`UnifyIO θ₀ (e₁ ◁ θ₀) (e₂ ◁ θ₀) θ`. -/
theorem unifyIO_apply_iff {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    UnifyIO θ₀ e₁ e₂ θ ↔ UnifyIO θ₀ (e₁.apply θ₀) (e₂.apply θ₀) θ :=
  imp_congr_right fun _ ↦ mgiu_apply_iff

/-- Expanded four-conjunct characterization of `UnifyIO` under `θ₀.IsIdempotent`. -/
theorem unifyIO_iff_isIdempotent_imp_expanded {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    {θ : Subst C V} :
    UnifyIO θ₀ e₁ e₂ θ ↔
      (θ₀.IsIdempotent →
        e₁.apply θ = e₂.apply θ ∧
          θ₀.MoreGeneral θ ∧
          Mgi θ₀ e₁ e₂ θ ∧
          Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ) := by
  rw [unifyIO_iff, mgiu_iff]

/-- Expanded initial-goal characterization of `UnifyIO` using the paraphrased idempotence
assumption `θ₀.MoreGeneral θ₀`. -/
theorem unifyIO_iff_expanded {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V} :
    UnifyIO θ₀ e₁ e₂ θ ↔
      (θ₀.MoreGeneral θ₀ →
        e₁.apply θ = e₂.apply θ ∧
          θ₀.MoreGeneral θ ∧
          Mgi θ₀ e₁ e₂ θ ∧
          Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ) := by
  rw [unifyIO_iff_isIdempotent_imp_expanded, Subst.isIdempotent_iff_moreGeneral_self]

end Specification

/-! ### Non-Recursive Synthesis Branches -/

section NonRecursiveBranches

variable {C : Type u} {V : Type v}

/-- Equal-expression branch: when `θ₀` is idempotent and `e₁ = e₂`, the environment `θ₀` itself is
a most-general idempotent reducing unifier of `e₁` and `e₂` relative to `θ₀`. -/
theorem mgiu_self_of_isIdempotent_of_eq {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hidem : θ₀.IsIdempotent) (heq : e₁ = e₂) : Mgiu θ₀ e₁ e₂ θ₀ :=
  mgiu_self_iff.mpr ⟨congrArg (·.apply θ₀) heq, hidem⟩

/-- Equal-expression specification branch: when `e₁ = e₂`, `θ₀` satisfies `UnifyIO θ₀ e₁ e₂ θ₀`. -/
theorem unifyIO_self_of_eq {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} (heq : e₁ = e₂) :
    UnifyIO θ₀ e₁ e₂ θ₀ :=
  fun hidem ↦ mgiu_self_of_isIdempotent_of_eq hidem heq

/-- Most-general idempotent failure goal equivalence: `Mgiu θ₀ e₁ e₂ .fail` holds if and only if
`Mgi θ₀ e₁ e₂ .fail` holds, since `Subst.fail` unconditionally unifies `e₁` and `e₂`, extends `θ₀`,
and satisfies `Reduce`. -/
theorem mgiu_fail_iff_mgi_fail {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} :
    Mgiu θ₀ e₁ e₂ .fail ↔ Mgi θ₀ e₁ e₂ .fail := by
  simp [mgiu_iff]

/-- Failure-environment property for `Mgi`: when `θ₀` is not proper (`θ₀ = .fail`), `Subst.fail`
satisfies `Mgi θ₀ e₁ e₂ .fail`. -/
theorem mgi_fail_of_not_isProper {θ₀ : Subst C V} (h : ¬ θ₀.IsProper) (e₁ e₂ : SExpr C V) :
    Mgi θ₀ e₁ e₂ .fail := by
  have hfail : θ₀ = .fail := Classical.not_not.mp (Subst.isProper_iff_ne_fail.not.mp h)
  exact mgi_of_eq hfail

/-- Failure-environment branch: when `θ₀` is not proper, `Subst.fail` satisfies
`Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_not_isProper {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : ¬ θ₀.IsProper) : Mgiu θ₀ e₁ e₂ .fail :=
  mgiu_fail_iff_mgi_fail.mpr (mgi_fail_of_not_isProper h e₁ e₂)

/-- Failure-environment specification branch: when `θ₀` is not proper, `Subst.fail` satisfies
`UnifyIO θ₀ e₁ e₂ .fail`. -/
theorem unifyIO_fail_of_not_isProper {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : ¬ θ₀.IsProper) : UnifyIO θ₀ e₁ e₂ .fail :=
  (mgiu_fail_of_not_isProper h).unifyIO

/-- Distinct-constants branch: if `e₁` and `e₂` are distinct constant expressions, `Subst.fail`
satisfies `Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_isConst_of_isConst_of_ne {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : e₂.IsConst) (hne : e₁ ≠ e₂) : Mgiu θ₀ e₁ e₂ .fail :=
  mgiu_fail_iff_mgi_fail.mpr (mgi_of_isConst_of_ne h₁ h₂ hne)

/-- Distinct-constants specification branch for `UnifyIO`. -/
theorem unifyIO_fail_of_isConst_of_isConst_of_ne {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : e₂.IsConst) (hne : e₁ ≠ e₂) : UnifyIO θ₀ e₁ e₂ .fail :=
  (mgiu_fail_of_isConst_of_isConst_of_ne h₁ h₂ hne).unifyIO

/-- Constant-versus-nonatomic branch: if `e₁` is a constant and `e₂` is nonatomic, `Subst.fail`
satisfies `Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_isConst_of_not_isAtom {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : ¬ e₂.IsAtom) : Mgiu θ₀ e₁ e₂ .fail :=
  mgiu_fail_iff_mgi_fail.mpr (mgi_of_isConst_of_not_isAtom h₁ h₂)

/-- Constant-versus-nonatomic specification branch for `UnifyIO`. -/
theorem unifyIO_fail_of_isConst_of_not_isAtom {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : ¬ e₂.IsAtom) : UnifyIO θ₀ e₁ e₂ .fail :=
  (mgiu_fail_of_isConst_of_not_isAtom h₁ h₂).unifyIO

/-- Nonatomic-versus-constant branch: if `e₁` is nonatomic and `e₂` is a constant, `Subst.fail`
satisfies `Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_not_isAtom_of_isConst {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : e₂.IsConst) : Mgiu θ₀ e₁ e₂ .fail :=
  mgiu_fail_iff_mgi_fail.mpr (mgi_of_not_isAtom_of_isConst h₁ h₂)

/-- Nonatomic-versus-constant specification branch for `UnifyIO`. -/
theorem unifyIO_fail_of_not_isAtom_of_isConst {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : e₂.IsConst) : UnifyIO θ₀ e₁ e₂ .fail :=
  (mgiu_fail_of_not_isAtom_of_isConst h₁ h₂).unifyIO

/-- Occurs-check branch: if `e₁` occurs properly in `e₂`, `Subst.fail` satisfies
`Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_occursProperly {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : e₁.OccursProperly e₂) : Mgiu θ₀ e₁ e₂ .fail :=
  mgiu_fail_iff_mgi_fail.mpr (mgi_of_occursProperly h)

/-- Occurs-check specification branch for `UnifyIO`. -/
theorem unifyIO_fail_of_occursProperly {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : e₁.OccursProperly e₂) : UnifyIO θ₀ e₁ e₂ .fail :=
  (mgiu_fail_of_occursProperly h).unifyIO

/-- Symmetric occurs-check branch: if `e₂` occurs properly in `e₁`, `Subst.fail` satisfies
`Mgiu θ₀ e₁ e₂ .fail`. -/
theorem mgiu_fail_of_occursProperly_symm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : e₂.OccursProperly e₁) : Mgiu θ₀ e₁ e₂ .fail :=
  mgiu_fail_iff_mgi_fail.mpr (mgi_of_occursProperly_symm h)

/-- Symmetric occurs-check specification branch for `UnifyIO`. -/
theorem unifyIO_fail_of_occursProperly_symm {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : e₂.OccursProperly e₁) : UnifyIO θ₀ e₁ e₂ .fail :=
  (mgiu_fail_of_occursProperly_symm h).unifyIO

/-- Outer properness conditional: if `t` satisfies `UnifyIO θ₀ e₁ e₂ t` whenever `θ₀` is proper,
then `if θ₀.IsProper then t else .fail` unconditionally satisfies `UnifyIO θ₀ e₁ e₂`. -/
theorem unifyIO_ite_isProper {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {t : Subst C V}
    (ht : θ₀.IsProper → UnifyIO θ₀ e₁ e₂ t) :
    UnifyIO θ₀ e₁ e₂ (by classical exact if θ₀.IsProper then t else .fail) := by
  classical
  split_ifs with hprop
  · exact ht hprop
  · exact unifyIO_fail_of_not_isProper hprop

/-- Conditional output derived from the `non-sub` case analysis: when `θ₀` is idempotent and `e₁`
occurs in `e₂` (`e₁ ε̲ e₂`), the classical conditional `if e₁ = e₂ then θ₀ else .fail` satisfies
`Mgiu θ₀ e₁ e₂`. -/
theorem mgiu_ite_eq_fail_of_occursIn {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hidem : θ₀.IsIdempotent) (hocc : e₁.OccursIn e₂) :
    Mgiu θ₀ e₁ e₂ (by classical exact if e₁ = e₂ then θ₀ else .fail) := by
  classical
  split_ifs with heq
  · exact mgiu_self_of_isIdempotent_of_eq hidem heq
  · rcases SExpr.occursIn_iff.mp hocc with hprop | heq'
    · exact mgiu_fail_of_occursProperly hprop
    · exact absurd heq' heq

/-- Specification version of the `non-sub` conditional when `e₁` occurs in `e₂`. -/
theorem unifyIO_ite_eq_fail_of_occursIn {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hocc : e₁.OccursIn e₂) :
    UnifyIO θ₀ e₁ e₂ (by classical exact if e₁ = e₂ then θ₀ else .fail) :=
  fun hidem ↦ mgiu_ite_eq_fail_of_occursIn hidem hocc

/-- Under the `non-sub` hypothesis `¬ e₁.OccursIn e₂`, `e₁` is distinct from `e₂`, so when `e₁` is
a variable the replacement `{e₁ ↦ e₂}` has exact range `e₂.vars`. -/
theorem range_comp_replacement_eq_of_not_occursIn {e₁ e₂ : SExpr C V}
    (hv : e₁.IsVar) (hocc : ¬ e₁.OccursIn e₂) :
    (Subst.replacement e₁ e₂).range = e₂.vars :=
  Subst.range_replacement_of_isVar_of_ne hv fun heq ↦ hocc (heq ▸ SExpr.occursIn_refl e₁)

/-- Replacement branch under the `non-sub` hypothesis `¬ e₁.OccursIn e₂`: when `θ₀` is idempotent,
`e₁` is a variable not occurring in `e₂`, and `θ₀` misses both `e₁` and `e₂`, the composition
`θ₀ ◆ {e₁ ↦ e₂}` satisfies `Mgiu θ₀ e₁ e₂ (θ₀ ◆ {e₁ ↦ e₂})`. -/
theorem mgiu_comp_replacement_of_not_occursIn {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hidem : θ₀.IsIdempotent) (hv : e₁.IsVar) (hocc : ¬ e₁.OccursIn e₂)
    (hm₁ : θ₀.Misses e₁) (hm₂ : θ₀.Misses e₂) :
    Mgiu θ₀ e₁ e₂ (θ₀.comp (Subst.replacement e₁ e₂)) :=
  mgiu_comp_replacement_of_isVar hidem hv (fun hp ↦ hocc hp.occursIn) hm₁ hm₂

/-- Specification form of the replacement branch under `¬ e₁.OccursIn e₂`. -/
theorem unifyIO_comp_replacement_of_not_occursIn {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hv : e₁.IsVar) (hocc : ¬ e₁.OccursIn e₂)
    (hm₁ : θ₀.Misses e₁) (hm₂ : θ₀.Misses e₂) :
    UnifyIO θ₀ e₁ e₂ (θ₀.comp (Subst.replacement e₁ e₂)) :=
  fun hidem ↦ mgiu_comp_replacement_of_not_occursIn hidem hv hocc hm₁ hm₂

/-- Specification form of the replacement branch under `¬ e₁.OccursProperly e₂`. -/
theorem unifyIO_comp_replacement_of_isVar {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hv : e₁.IsVar) (hocc : ¬ e₁.OccursProperly e₂)
    (hm₁ : θ₀.Misses e₁) (hm₂ : θ₀.Misses e₂) :
    UnifyIO θ₀ e₁ e₂ (θ₀.comp (Subst.replacement e₁ e₂)) :=
  fun hidem ↦ mgiu_comp_replacement_of_isVar hidem hv hocc hm₁ hm₂

end NonRecursiveBranches

/-! ### Unification Well-Founded Relations -/

section UnificationWellFoundedOrder

variable {C : Type u} {V : Type v}

/-- Input triple type `Subst C V × SExpr C V × SExpr C V` for the three-argument unification
algorithm. -/
abbrev UnifyInput (C : Type u) (V : Type v) : Type (max u v) :=
  Subst C V × SExpr C V × SExpr C V

/-- Combined variable set `range(θ₀) ∪ vars(⟨e₁, e₂⟩)` of an input triple `p = (θ₀, e₁, e₂)`. -/
def rangeVarsSet (p : Subst C V × SExpr C V × SExpr C V) : Set V :=
  p.1.range ∪ (SExpr.pair p.2.1 p.2.2).vars

/-- Definitional unfolding of `rangeVarsSet`. -/
theorem rangeVarsSet_def (p : Subst C V × SExpr C V × SExpr C V) :
    rangeVarsSet p = p.1.range ∪ (SExpr.pair p.2.1 p.2.2).vars :=
  rfl

/-- Explicit formula for `rangeVarsSet` on `(θ₀, e₁, e₂)` in terms of `SExpr.pair`. -/
theorem rangeVarsSet_mk (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    rangeVarsSet (θ₀, e₁, e₂) = θ₀.range ∪ (SExpr.pair e₁ e₂).vars :=
  rfl

/-- Equivalence between `rangeVarsSet (θ₀, e₁, e₂)` and `θ₀.range ∪ SExpr.varsPair e₁ e₂`. -/
theorem rangeVarsSet_eq_range_union_varsPair (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    rangeVarsSet (θ₀, e₁, e₂) = θ₀.range ∪ SExpr.varsPair e₁ e₂ := by
  simp [rangeVarsSet_def]

/-- Expanded union normal form of `rangeVarsSet (θ₀, e₁, e₂)`. -/
@[simp, grind =]
theorem rangeVarsSet_eq_union (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    rangeVarsSet (θ₀, e₁, e₂) = θ₀.range ∪ (e₁.vars ∪ e₂.vars) := by
  simp [rangeVarsSet_def]

/-- Every unification input triple has a finite `rangeVarsSet`. -/
theorem finite_rangeVarsSet (p : Subst C V × SExpr C V × SExpr C V) :
    (rangeVarsSet p).Finite :=
  p.1.finite_range.union (SExpr.finite_vars (SExpr.pair p.2.1 p.2.2))

/-- The `range-vars` relation `≺_{range-vars}` on unification input triples, holding when
`rangeVarsSet p ⊂ rangeVarsSet q`. -/
def rangeVarsRel (p q : Subst C V × SExpr C V × SExpr C V) : Prop :=
  rangeVarsSet p ⊂ rangeVarsSet q

/-- Definitional unfolding of `rangeVarsRel`. -/
theorem rangeVarsRel_def (p q : Subst C V × SExpr C V × SExpr C V) :
    rangeVarsRel p q = (rangeVarsSet p ⊂ rangeVarsSet q) :=
  rfl

/-- Characterization of `rangeVarsRel` via strict inclusion of `rangeVarsSet`. -/
@[simp, grind =]
theorem rangeVarsRel_iff {p q : Subst C V × SExpr C V × SExpr C V} :
    rangeVarsRel p q ↔ rangeVarsSet p ⊂ rangeVarsSet q :=
  Iff.rfl

/-- Explicit triple characterization of `rangeVarsRel`. -/
theorem rangeVarsRel_mk_iff {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V} :
    rangeVarsRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) ↔
      θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊂ θ₀.range ∪ (SExpr.pair e₁ e₂).vars :=
  Iff.rfl

/-- `rangeVarsRel` is the relation induced by `rangeVarsSet` and `(· ⊂ ·)`. -/
theorem rangeVarsRel_eq_inducedRel :
    (rangeVarsRel : (Subst C V × SExpr C V × SExpr C V) → _ → Prop) =
      InducedRel rangeVarsSet (· ⊂ ·) :=
  rfl

/-- The `range-vars` relation is well-founded on unification input triples. -/
theorem wellFounded_rangeVarsRel :
    WellFounded (rangeVarsRel : (Subst C V × SExpr C V × SExpr C V) → _ → Prop) :=
  wellFounded_ssubset_of_finite rangeVarsSet finite_rangeVarsSet

/-- The `size-first` relation `≺_{size1}` on unification input triples, comparing the sizes of the
first expression arguments (`size(e₁') < size(e₁)`). -/
def sizeFirstRel (p q : Subst C V × SExpr C V × SExpr C V) : Prop :=
  p.2.1.size < q.2.1.size

/-- Definitional unfolding of `sizeFirstRel`. -/
theorem sizeFirstRel_def (p q : Subst C V × SExpr C V × SExpr C V) :
    sizeFirstRel p q = (p.2.1.size < q.2.1.size) :=
  rfl

/-- Characterization of `sizeFirstRel`. -/
@[simp, grind =]
theorem sizeFirstRel_iff {p q : Subst C V × SExpr C V × SExpr C V} :
    sizeFirstRel p q ↔ p.2.1.size < q.2.1.size :=
  Iff.rfl

/-- The `size-first` relation is well-founded on unification input triples. -/
theorem wellFounded_sizeFirstRel :
    WellFounded (sizeFirstRel : (Subst C V × SExpr C V × SExpr C V) → _ → Prop) :=
  wellFounded_inducedRel (g := fun p : Subst C V × SExpr C V × SExpr C V ↦ p.2.1.size)
    Nat.lt_wfRel.wf

/-- Symmetric `size-second` relation `≺_{size2}` on unification input triples, comparing the sizes
of the second expression arguments (`size(e₂') < size(e₂)`). -/
def sizeSecondRel (p q : Subst C V × SExpr C V × SExpr C V) : Prop :=
  p.2.2.size < q.2.2.size

/-- Definitional unfolding of `sizeSecondRel`. -/
theorem sizeSecondRel_def (p q : Subst C V × SExpr C V × SExpr C V) :
    sizeSecondRel p q = (p.2.2.size < q.2.2.size) :=
  rfl

/-- Characterization of `sizeSecondRel`. -/
@[simp, grind =]
theorem sizeSecondRel_iff {p q : Subst C V × SExpr C V × SExpr C V} :
    sizeSecondRel p q ↔ p.2.2.size < q.2.2.size :=
  Iff.rfl

/-- The `size-second` relation is well-founded on unification input triples. -/
theorem wellFounded_sizeSecondRel :
    WellFounded (sizeSecondRel : (Subst C V × SExpr C V × SExpr C V) → _ → Prop) :=
  wellFounded_inducedRel (g := fun p : Subst C V × SExpr C V × SExpr C V ↦ p.2.2.size)
    Nat.lt_wfRel.wf

/-- The unification well-founded relation `≺_U` (`u-relation`), defined as the lexicographic
combination `InducedLex rangeVarsSet (· ⊂ ·) (fun x ↦ x.2.1.size) (· < ·)`. -/
def uRel (p q : Subst C V × SExpr C V × SExpr C V) : Prop :=
  InducedLex rangeVarsSet (· ⊂ ·) (fun x ↦ x.2.1.size) (· < ·) p q

/-- Definitional unfolding of `uRel`. -/
theorem uRel_def (p q : Subst C V × SExpr C V × SExpr C V) :
    uRel p q = InducedLex rangeVarsSet (· ⊂ ·) (fun x ↦ x.2.1.size) (· < ·) p q :=
  rfl

/-- Characterization of `uRel` in terms of `rangeVarsSet` and first-argument size. -/
@[simp, grind =]
theorem uRel_iff {p q : Subst C V × SExpr C V × SExpr C V} :
    uRel p q ↔
      rangeVarsSet p ⊂ rangeVarsSet q ∨
        (rangeVarsSet p = rangeVarsSet q ∧ p.2.1.size < q.2.1.size) :=
  Iff.rfl

/-- Reflexive lexicographic characterization of `uRel` on general triples, replacing equality of
`rangeVarsSet` in the second disjunct by weak inclusion `⊆`. -/
theorem uRel_iff_subset_rangeVarsSet {p q : Subst C V × SExpr C V × SExpr C V} :
    uRel p q ↔
      rangeVarsSet p ⊂ rangeVarsSet q ∨
        (rangeVarsSet p ⊆ rangeVarsSet q ∧ p.2.1.size < q.2.1.size) := by
  rw [uRel_def, inducedLex_iff_reflClosure, reflClosureRel_iff]
  refine or_congr_right (and_congr_left fun _ ↦ ⟨?_, ?_⟩)
  · rintro (hss | heq)
    · exact hss.subset
    · exact heq.subset
  · intro hsub
    rcases hsub.eq_or_ssubset with heq | hss
    · exact Or.inr heq
    · exact Or.inl hss

/-- Reflexive lexicographic property of `uRel` on explicit triples `(θ₀', e₁', e₂')` and
`(θ₀, e₁, e₂)`. -/
theorem uRel_iff_subset {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V} :
    uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) ↔
      (θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊂ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) ∨
        (θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars ∧
          e₁'.size < e₁.size) :=
  uRel_iff_subset_rangeVarsSet

/-- `range-vars` property of `uRel`: strict decrease in `range(θ₀) ∪ vars(⟨e₁, e₂⟩)` implies
`uRel`. -/
theorem uRel_of_rangeVars {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V}
    (h : θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊂ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) :
    uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) :=
  uRel_iff_subset.mpr (Or.inl h)

/-- Any pair related by `rangeVarsRel` is related by `uRel`. -/
theorem rangeVarsRel.uRel {p q : Subst C V × SExpr C V × SExpr C V} (h : rangeVarsRel p q) :
    uRel p q :=
  Or.inl h

/-- `size-first` property of `uRel`: weak inclusion in `range(θ₀) ∪ vars(⟨e₁, e₂⟩)` combined with
strict decrease `e₁'.size < e₁.size` implies `uRel`. -/
theorem uRel_of_sizeFirst {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V}
    (hsub : θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars)
    (hsz : e₁'.size < e₁.size) :
    uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) :=
  uRel_iff_subset.mpr (Or.inr ⟨hsub, hsz⟩)

/-- Transitivity of `uRel`. -/
theorem uRel.trans {p q r : Subst C V × SExpr C V × SExpr C V}
    (hpq : uRel p q) (hqr : uRel q r) : uRel p r := by
  rw [uRel_iff_subset_rangeVarsSet] at hpq hqr ⊢
  rcases hpq with hss₁ | ⟨hsub₁, hsz₁⟩
  · rcases hqr with hss₂ | ⟨hsub₂, _⟩
    · exact Or.inl (hss₁.trans hss₂)
    · exact Or.inl (hss₁.trans_subset hsub₂)
  · rcases hqr with hss₂ | ⟨hsub₂, hsz₂⟩
    · exact Or.inl (hsub₁.trans_ssubset hss₂)
    · exact Or.inr ⟨hsub₁.trans hsub₂, Nat.lt_trans hsz₁ hsz₂⟩

/-- The unification relation `uRel` is well-founded on `Subst C V × SExpr C V × SExpr C V`. -/
theorem wellFounded_uRel :
    WellFounded (uRel : (Subst C V × SExpr C V × SExpr C V) → _ → Prop) := by
  let wfFinSet : WellFounded (fun x y : {s : Set V // s.Finite} ↦ x.1 ⊂ y.1) :=
    wellFounded_ssubset_of_finite Subtype.val (fun x ↦ x.2)
  exact Subrelation.wf
    (r := InducedLex
      (fun p : Subst C V × SExpr C V × SExpr C V ↦
        (⟨rangeVarsSet p, finite_rangeVarsSet p⟩ : {s : Set V // s.Finite}))
      (fun x y ↦ x.1 ⊂ y.1)
      (fun p ↦ p.2.1.size) (· < ·))
    (fun {p q} h ↦ by
      rcases uRel_iff.mp h with hss | ⟨heq, hsz⟩
      · exact Or.inl hss
      · exact Or.inr ⟨Subtype.ext heq, hsz⟩)
    (wellFounded_inducedLex wfFinSet Nat.lt_wfRel.wf)

/-- Derivation of the `range-vars` induction hypothesis from the `uRel` induction hypothesis for
any candidate recursive unification map `f`. -/
theorem rangeVars_indHyp_of_uRel_indHyp {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    {f : Subst C V → SExpr C V → SExpr C V → Subst C V}
    (hind : ∀ θ₀' e₁' e₂', uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) →
      UnifyIO θ₀' e₁' e₂' (f θ₀' e₁' e₂')) :
    ∀ θ₀' e₁' e₂',
      θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊂ θ₀.range ∪ (SExpr.pair e₁ e₂).vars →
      UnifyIO θ₀' e₁' e₂' (f θ₀' e₁' e₂') :=
  fun θ₀' e₁' e₂' hrv ↦ hind θ₀' e₁' e₂' (uRel_of_rangeVars hrv)

/-- Derivation of the `size-first` induction hypothesis from the `uRel` induction hypothesis for
any candidate recursive unification map `f`. -/
theorem sizeFirst_indHyp_of_uRel_indHyp {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    {f : Subst C V → SExpr C V → SExpr C V → Subst C V}
    (hind : ∀ θ₀' e₁' e₂', uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) →
      UnifyIO θ₀' e₁' e₂' (f θ₀' e₁' e₂')) :
    ∀ θ₀' e₁' e₂',
      θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars →
      e₁'.size < e₁.size →
      UnifyIO θ₀' e₁' e₂' (f θ₀' e₁' e₂') :=
  fun θ₀' e₁' e₂' hsub hsz ↦ hind θ₀' e₁' e₂' (uRel_of_sizeFirst hsub hsz)

/-- Symmetric unification well-founded relation `uRelSecond`, combining `rangeVarsRel`
lexicographically with `sizeSecondRel`. -/
def uRelSecond (p q : Subst C V × SExpr C V × SExpr C V) : Prop :=
  InducedLex rangeVarsSet (· ⊂ ·) (fun x ↦ x.2.2.size) (· < ·) p q

/-- Definitional unfolding of `uRelSecond`. -/
theorem uRelSecond_def (p q : Subst C V × SExpr C V × SExpr C V) :
    uRelSecond p q = InducedLex rangeVarsSet (· ⊂ ·) (fun x ↦ x.2.2.size) (· < ·) p q :=
  rfl

/-- Characterization of `uRelSecond` in terms of `rangeVarsSet` and second-argument size. -/
@[simp, grind =]
theorem uRelSecond_iff {p q : Subst C V × SExpr C V × SExpr C V} :
    uRelSecond p q ↔
      rangeVarsSet p ⊂ rangeVarsSet q ∨
        (rangeVarsSet p = rangeVarsSet q ∧ p.2.2.size < q.2.2.size) :=
  Iff.rfl

/-- Reflexive lexicographic characterization of `uRelSecond` on explicit triples. -/
theorem uRelSecond_iff_subset {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V} :
    uRelSecond (θ₀', e₁', e₂') (θ₀, e₁, e₂) ↔
      (θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊂ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) ∨
        (θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars ∧
          e₂'.size < e₂.size) := by
  rw [uRelSecond_def, inducedLex_iff_reflClosure, reflClosureRel_iff, rangeVarsSet_mk,
    rangeVarsSet_mk]
  refine or_congr_right (and_congr_left fun _ ↦ ⟨?_, ?_⟩)
  · rintro (hss | heq)
    · exact hss.subset
    · exact heq.subset
  · intro hsub
    rcases hsub.eq_or_ssubset with heq | hss
    · exact Or.inr heq
    · exact Or.inl hss

/-- `range-vars` property of `uRelSecond`. -/
theorem uRelSecond_of_rangeVars {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V}
    (h : θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊂ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) :
    uRelSecond (θ₀', e₁', e₂') (θ₀, e₁, e₂) :=
  uRelSecond_iff_subset.mpr (Or.inl h)

/-- `size-second` property of `uRelSecond`. -/
theorem uRelSecond_of_sizeSecond {θ₀' θ₀ : Subst C V} {e₁' e₂' e₁ e₂ : SExpr C V}
    (hsub : θ₀'.range ∪ (SExpr.pair e₁' e₂').vars ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars)
    (hsz : e₂'.size < e₂.size) :
    uRelSecond (θ₀', e₁', e₂') (θ₀, e₁, e₂) :=
  uRelSecond_iff_subset.mpr (Or.inr ⟨hsub, hsz⟩)

/-- The symmetric unification relation `uRelSecond` is well-founded on
`Subst C V × SExpr C V × SExpr C V`. -/
theorem wellFounded_uRelSecond :
    WellFounded (uRelSecond : (Subst C V × SExpr C V × SExpr C V) → _ → Prop) := by
  let wfFinSet : WellFounded (fun x y : {s : Set V // s.Finite} ↦ x.1 ⊂ y.1) :=
    wellFounded_ssubset_of_finite Subtype.val (fun x ↦ x.2)
  exact Subrelation.wf
    (r := InducedLex
      (fun p : Subst C V × SExpr C V × SExpr C V ↦
        (⟨rangeVarsSet p, finite_rangeVarsSet p⟩ : {s : Set V // s.Finite}))
      (fun x y ↦ x.1 ⊂ y.1)
      (fun p ↦ p.2.2.size) (· < ·))
    (fun {p q} h ↦ by
      rcases uRelSecond_iff.mp h with hss | ⟨heq, hsz⟩
      · exact Or.inl hss
      · exact Or.inr ⟨Subtype.ext heq, hsz⟩)
    (wellFounded_inducedLex wfFinSet Nat.lt_wfRel.wf)

end UnificationWellFoundedOrder

/-! ### Recursive Call Termination and Step Theorems -/

section ArgumentReversal

variable {C : Type u} {V : Type v}

/-- Swapping the expression arguments preserves `rangeVarsSet`. -/
theorem rangeVarsSet_swap (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    rangeVarsSet (θ₀, e₂, e₁) = rangeVarsSet (θ₀, e₁, e₂) := by
  simp [Set.union_comm e₂.vars e₁.vars]

/-- Reversing the expression arguments strictly decreases `(θ₀, e₁, e₂)` under `uRel` whenever
`e₂.size < e₁.size`. -/
theorem uRel_swap_of_size_lt {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : e₂.size < e₁.size) : uRel (θ₀, e₂, e₁) (θ₀, e₁, e₂) :=
  uRel_iff.mpr (Or.inr ⟨rangeVarsSet_swap θ₀ e₁ e₂, h⟩)

/-- Reversing the expression arguments strictly decreases `(θ₀, e₁, e₂)` under `uRelSecond` whenever
`e₁.size < e₂.size`. -/
theorem uRelSecond_swap_of_size_lt {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h : e₁.size < e₂.size) : uRelSecond (θ₀, e₂, e₁) (θ₀, e₁, e₂) :=
  uRelSecond_iff.mpr (Or.inr ⟨rangeVarsSet_swap θ₀ e₁ e₂, h⟩)

/-- If a recursive call satisfies `UnifyIO θ₀ e₂ e₁ θ`, it also satisfies `UnifyIO θ₀ e₁ e₂ θ`. -/
theorem unifyIO_of_swap {θ₀ : Subst C V} {e₁ e₂ : SExpr C V} {θ : Subst C V}
    (h : UnifyIO θ₀ e₂ e₁ θ) : UnifyIO θ₀ e₁ e₂ θ :=
  h.symm

/-- Constant-versus-variable swap decrease: if `e₁` is a constant (size `1`) and `e₂` is a variable
(size `0`), then `uRel (θ₀, e₂, e₁) (θ₀, e₁, e₂)`. -/
theorem uRel_swap_of_isConst_of_isVar {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : e₁.IsConst) (h₂ : e₂.IsVar) : uRel (θ₀, e₂, e₁) (θ₀, e₁, e₂) := by
  refine uRel_swap_of_size_lt ?_
  rw [SExpr.size_eq_zero_iff_isVar.mpr h₂, SExpr.size_eq_one_of_isConst h₁]
  exact Nat.zero_lt_one

/-- Nonatomic-versus-variable swap decrease: if `e₁` is nonatomic (size `≥ 1`) and `e₂` is a
variable (size `0`), then `uRel (θ₀, e₂, e₁) (θ₀, e₁, e₂)`. -/
theorem uRel_swap_of_not_isAtom_of_isVar {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : e₂.IsVar) : uRel (θ₀, e₂, e₁) (θ₀, e₁, e₂) := by
  refine uRel_swap_of_size_lt ?_
  rw [SExpr.size_eq_zero_iff_isVar.mpr h₂]
  exact SExpr.one_le_size_of_not_isAtom h₁

/-- Counterexample to reversing arguments whenever `¬ e₁.IsAtom` and `e₂.IsAtom`: for any variables
`x, y` and constant `c`, `e₁ = x • y` is nonatomic and `e₂ = const c` is atomic, yet both have size
`1`, so `uRel (θ₀, e₂, e₁) (θ₀, e₁, e₂)` fails. -/
theorem not_uRel_swap_cons_var_const (θ₀ : Subst C V) (x y : V) (c : SConst C) :
    ¬ (SExpr.cons (.var x) (.var y) : SExpr C V).IsAtom ∧
      (SExpr.const c : SExpr C V).IsAtom ∧
      ¬ uRel (θ₀, .const c, .cons (.var x) (.var y))
          (θ₀, .cons (.var x) (.var y), .const c) := by
  refine ⟨SExpr.not_isAtom_cons _ _, SExpr.isAtom_const c, ?_⟩
  rw [uRel_iff, rangeVarsSet_swap]
  rintro (hss | ⟨_, hsz⟩)
  · exact hss.ne rfl
  · simp at hsz

end ArgumentReversal

section InstanceRecursiveCall

variable {C : Type u} {V : Type v}

/-- Instance recursive call decrease in `rangeVarsRel`: if `θ₀` is proper, idempotent, and does not
miss the pair `⟨e₁, e₂⟩`, then `(θ₀, e₁ ◁ θ₀, e₂ ◁ θ₀)` strictly precedes `(θ₀, e₁, e₂)` under
`rangeVarsRel`. -/
theorem rangeVarsRel_apply_of_not_misses_pair {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hprop : θ₀.IsProper) (hidem : θ₀.IsIdempotent)
    (hmiss : ¬ θ₀.Misses (SExpr.pair e₁ e₂)) :
    rangeVarsRel (θ₀, e₁.apply θ₀, e₂.apply θ₀) (θ₀, e₁, e₂) := by
  rw [rangeVarsRel_mk_iff, ← SExpr.pair_apply_of_isProper e₁ e₂ hprop]
  exact Subst.range_union_vars_apply_ssubset hprop hidem hmiss

/-- Instance recursive call decrease in `uRel`: if `θ₀` is proper, idempotent, and does not miss
`⟨e₁, e₂⟩`, then `uRel (θ₀, e₁ ◁ θ₀, e₂ ◁ θ₀) (θ₀, e₁, e₂)`. -/
theorem uRel_apply_of_not_misses_pair {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hprop : θ₀.IsProper) (hidem : θ₀.IsIdempotent)
    (hmiss : ¬ θ₀.Misses (SExpr.pair e₁ e₂)) :
    uRel (θ₀, e₁.apply θ₀, e₂.apply θ₀) (θ₀, e₁, e₂) :=
  (rangeVarsRel_apply_of_not_misses_pair hprop hidem hmiss).uRel

/-- Branch corollary for the instance recursive call when `¬ θ₀.Misses e₁`. -/
theorem uRel_apply_of_not_misses_left {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hprop : θ₀.IsProper) (hidem : θ₀.IsIdempotent) (hm₁ : ¬ θ₀.Misses e₁) :
    uRel (θ₀, e₁.apply θ₀, e₂.apply θ₀) (θ₀, e₁, e₂) :=
  uRel_apply_of_not_misses_pair hprop hidem fun hmp ↦
    hm₁ ((Subst.misses_pair_iff_of_isProper hprop).mp hmp).1

/-- Branch corollary for the instance recursive call when `¬ θ₀.Misses e₂`. -/
theorem uRel_apply_of_not_misses_right {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hprop : θ₀.IsProper) (hidem : θ₀.IsIdempotent) (hm₂ : ¬ θ₀.Misses e₂) :
    uRel (θ₀, e₁.apply θ₀, e₂.apply θ₀) (θ₀, e₁, e₂) :=
  uRel_apply_of_not_misses_pair hprop hidem fun hmp ↦
    hm₂ ((Subst.misses_pair_iff_of_isProper hprop).mp hmp).2

/-- Symmetric `uRelSecond` decrease for the instance recursive call when `¬ θ₀.Misses ⟨e₁, e₂⟩`. -/
theorem uRelSecond_apply_of_not_misses_pair {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (hprop : θ₀.IsProper) (hidem : θ₀.IsIdempotent)
    (hmiss : ¬ θ₀.Misses (SExpr.pair e₁ e₂)) :
    uRelSecond (θ₀, e₁.apply θ₀, e₂.apply θ₀) (θ₀, e₁, e₂) :=
  Or.inl (rangeVarsRel_apply_of_not_misses_pair hprop hidem hmiss)

/-- Sharpness of idempotence in the instance recursive call: for any distinct variables `x ≠ y` and
constant `a`, the swap permutation `π = {x ↦ y, y ↦ x}` is proper and a permutation, is not
idempotent, does not miss `⟨x, a⟩`, and fails to decrease `(π, x, a)` under `uRel` when applied to
the expression arguments. -/
theorem swap_not_isIdempotent_and_not_uRel_apply {x y : V} (hxy : x ≠ y) (a : SConst C) :
    let π : Subst C V := Subst.add (Subst.single x (.var y)) (Subst.single y (.var x))
    π.IsProper ∧
      π.IsPermutation ∧
      ¬ π.IsIdempotent ∧
      ¬ π.Misses (SExpr.pair (.var x) (.const a)) ∧
      ¬ uRel (π, (SExpr.var x).apply π, (SExpr.const a).apply π) (π, .var x, .const a) := by
  intro π
  obtain ⟨hperm, _, hnot_gen⟩ :=
    Subst.swap_isPermutation_and_weaklyMoreGeneral_empty (C := C) hxy
  have hprop : π.IsProper := hperm.isProper
  have hnot_idem : ¬ π.IsIdempotent := by
    rw [hperm.isIdempotent_iff_eq_empty]
    exact fun heq ↦ hnot_gen (Subst.moreGeneral_empty_iff.mpr heq)
  have hpx : (Subst.single x (.var y) : Subst C V).IsProper := Subst.isProper_single x (.var y)
  have hpy : (Subst.single y (.var x) : Subst C V).IsProper := Subst.isProper_single y (.var x)
  have hyx_var : (SExpr.var y : SExpr C V) ≠ .var x := fun h ↦ hxy (SExpr.var_inj.mp h).symm
  have hxy_var : (SExpr.var x : SExpr C V) ≠ .var y := fun h ↦ hxy (SExpr.var_inj.mp h)
  have hxdom_single : x ∈ (Subst.single x (.var y) : Subst C V).dom := by
    rw [Subst.dom_single_of_ne hyx_var]
    exact Set.mem_singleton x
  have hynot_single : y ∉ (Subst.single x (.var y) : Subst C V).dom := fun h ↦
    hxy (Set.mem_singleton_iff.mp (Subst.dom_single_subset x (.var y) h)).symm
  have hx_app : (SExpr.var x : SExpr C V).apply π = .var y := by
    rw [Subst.var_apply_add_of_mem_dom hpx hpy hxdom_single, Subst.var_apply_single_self]
  have hy_app : (SExpr.var y : SExpr C V).apply π = .var x := by
    rw [Subst.var_apply_add_of_notMem_dom hpx hpy hynot_single, Subst.var_apply_single_self]
  have hx_dom : x ∈ π.dom := by
    rw [Subst.mem_dom_iff_of_isProper hprop, hx_app]
    exact hyx_var
  have hy_dom : y ∈ π.dom := by
    rw [Subst.mem_dom_iff_of_isProper hprop, hy_app]
    exact hxy_var
  have hx_ran : x ∈ π.range := hperm.dom_eq_range ▸ hx_dom
  have hy_ran : y ∈ π.range := hperm.dom_eq_range ▸ hy_dom
  have hnot_miss : ¬ π.Misses (SExpr.pair (.var x) (.const a)) := by
    rw [Subst.misses_pair_iff_of_isProper hprop, Subst.misses_iff, hx_app]
    exact fun ⟨heq, _⟩ ↦ hyx_var heq
  have hnot_urel :
      ¬ uRel (π, (SExpr.var x).apply π, (SExpr.const a).apply π) (π, .var x, .const a) := by
    rw [hx_app, SExpr.const_apply_of_isProper a hprop, uRel_iff]
    have hrv_eq :
        rangeVarsSet (π, .var y, .const a) = rangeVarsSet (π, .var x, .const a) := by
      ext z
      simp only [rangeVarsSet_eq_union, SExpr.vars_var, SExpr.vars_const, Set.union_empty,
        Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim Or.inl (fun hzy ↦ Or.inl (hzy ▸ hy_ran)),
        fun h ↦ h.elim Or.inl (fun hzx ↦ Or.inl (hzx ▸ hx_ran))⟩
    rw [hrv_eq]
    rintro (hss | ⟨_, hsz⟩)
    · exact hss.ne rfl
    · simp at hsz
  exact ⟨hprop, hperm, hnot_idem, hnot_miss, hnot_urel⟩

/-- Sharpness of `Subst.IsProper` in the vars-range proper-subset step: `Subst.fail` is idempotent
and does not miss `⟨nil, nil⟩`, yet fails to decrease `rangeVarsRel` upon application. -/
theorem fail_isIdempotent_not_misses_and_not_rangeVarsRel :
    (Subst.fail : Subst C V).IsIdempotent ∧
      ¬ (Subst.fail : Subst C V).Misses (SExpr.pair .nil .nil) ∧
      ¬ rangeVarsRel (.fail, (SExpr.nil : SExpr C V).apply .fail, (SExpr.nil).apply .fail)
          (.fail, .nil, .nil) := by
  refine ⟨Subst.isIdempotent_fail, ?_, ?_⟩
  · rw [Subst.misses_iff, SExpr.apply_fail]
    exact fun h ↦ SExpr.ne_cons_of_isAtom SExpr.isAtom_blackHole _ _ h
  · simp

end InstanceRecursiveCall

section NonatomicRecursiveCalls

variable {C : Type u} {V : Type v}

/-- Left interim inductive step: if `e₁` and `e₂` are nonatomic and
`θ₀'.range ⊆ θ₀.range ∪ vars(⟨e₁, e₂⟩)`, then `uRel (θ₀', e₁.left, e₂.left) (θ₀, e₁, e₂)`. -/
theorem uRel_left_of_range_subset {θ₀' θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hrange : θ₀'.range ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) :
    uRel (θ₀', e₁.left, e₂.left) (θ₀, e₁, e₂) := by
  refine uRel_of_sizeFirst ?_ (SExpr.size_left_lt_of_not_isAtom he₁)
  exact Set.union_subset hrange
    (Set.Subset.trans (SExpr.vars_pair_left_subset_of_not_isAtom he₁ he₂) Set.subset_union_right)

/-- Right interim inductive step: if `e₁` and `e₂` are nonatomic and
`θ₀'.range ⊆ θ₀.range ∪ vars(⟨e₁, e₂⟩)`, then `uRel (θ₀', e₁.right, e₂.right) (θ₀, e₁, e₂)`. -/
theorem uRel_right_of_range_subset {θ₀' θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hrange : θ₀'.range ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) :
    uRel (θ₀', e₁.right, e₂.right) (θ₀, e₁, e₂) := by
  refine uRel_of_sizeFirst ?_ (SExpr.size_right_lt_of_not_isAtom he₁)
  exact Set.union_subset hrange
    (Set.Subset.trans (SExpr.vars_pair_right_subset_of_not_isAtom he₁ he₂) Set.subset_union_right)

/-- Symmetric `uRelSecond` left interim inductive step. -/
theorem uRelSecond_left_of_range_subset {θ₀' θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hrange : θ₀'.range ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) :
    uRelSecond (θ₀', e₁.left, e₂.left) (θ₀, e₁, e₂) := by
  refine uRelSecond_of_sizeSecond ?_ (SExpr.size_left_lt_of_not_isAtom he₂)
  exact Set.union_subset hrange
    (Set.Subset.trans (SExpr.vars_pair_left_subset_of_not_isAtom he₁ he₂) Set.subset_union_right)

/-- Symmetric `uRelSecond` right interim inductive step. -/
theorem uRelSecond_right_of_range_subset {θ₀' θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hrange : θ₀'.range ⊆ θ₀.range ∪ (SExpr.pair e₁ e₂).vars) :
    uRelSecond (θ₀', e₁.right, e₂.right) (θ₀, e₁, e₂) := by
  refine uRelSecond_of_sizeSecond ?_ (SExpr.size_right_lt_of_not_isAtom he₂)
  exact Set.union_subset hrange
    (Set.Subset.trans (SExpr.vars_pair_right_subset_of_not_isAtom he₁ he₂) Set.subset_union_right)

/-- Left recursive call decrease: for nonatomic `e₁` and `e₂`, `(θ₀, e₁.left, e₂.left)` strictly
precedes `(θ₀, e₁, e₂)` under `uRel`. -/
theorem uRel_left_of_not_isAtom {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) :
    uRel (θ₀, e₁.left, e₂.left) (θ₀, e₁, e₂) :=
  uRel_left_of_range_subset he₁ he₂ Set.subset_union_left

/-- Unconditional `range-vars` bound for any `Mgiu`: if `Mgiu θ₀ d₁ d₂ θ`, then
`θ.range ⊆ θ₀.range ∪ SExpr.varsPair d₁ d₂` (holding even without `Misses` assumptions). -/
theorem Mgiu.range_subset {θ₀ θ : Subst C V} {d₁ d₂ : SExpr C V} (h : Mgiu θ₀ d₁ d₂ θ) :
    θ.range ⊆ θ₀.range ∪ SExpr.varsPair d₁ d₂ :=
  reduce_iff.mp (Reduce.of_applyVarSet h.reduce)

/-- Left `range-vars` bound: from `Mgiu θ₀ e₁.left e₂.left θ_l`, every variable in `θ_l.range`
belongs to `θ₀.range ∪ SExpr.varsPair e₁.left e₂.left`. -/
theorem range_subset_of_mgiu_left {θ₀ θ_l : Subst C V} {e₁ e₂ : SExpr C V}
    (hl : Mgiu θ₀ e₁.left e₂.left θ_l) :
    θ_l.range ⊆ θ₀.range ∪ SExpr.varsPair e₁.left e₂.left :=
  hl.range_subset

/-- Nested right recursive call decrease: for nonatomic `e₁` and `e₂`, if `θ_l` satisfies
`Mgiu θ₀ e₁.left e₂.left θ_l`, then `(θ_l, e₁.right, e₂.right)` strictly precedes `(θ₀, e₁, e₂)`
under `uRel`. -/
theorem uRel_right_of_mgiu_left {θ₀ θ_l : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) (hl : Mgiu θ₀ e₁.left e₂.left θ_l) :
    uRel (θ_l, e₁.right, e₂.right) (θ₀, e₁, e₂) := by
  refine uRel_right_of_range_subset he₁ he₂ ?_
  refine Set.Subset.trans (range_subset_of_mgiu_left hl)
    (Set.union_subset Set.subset_union_left ?_)
  refine Set.Subset.trans ?_ Set.subset_union_right
  simpa only [SExpr.vars_pair, SExpr.varsPair_def] using
    SExpr.vars_pair_left_subset_of_not_isAtom he₁ he₂

/-- Combined idempotence and `uRel` decrease for the nested right recursive call. -/
theorem isIdempotent_and_uRel_right_of_mgiu_left {θ₀ θ_l : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) (hl : Mgiu θ₀ e₁.left e₂.left θ_l) :
    θ_l.IsIdempotent ∧ uRel (θ_l, e₁.right, e₂.right) (θ₀, e₁, e₂) :=
  ⟨hl.isIdempotent, uRel_right_of_mgiu_left he₁ he₂ hl⟩

/-- Symmetric right-first outer recursive call decrease: for nonatomic `e₁` and `e₂`,
`uRel (θ₀, e₁.right, e₂.right) (θ₀, e₁, e₂)`. -/
theorem uRel_right_self_of_not_isAtom {θ₀ : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) :
    uRel (θ₀, e₁.right, e₂.right) (θ₀, e₁, e₂) :=
  uRel_right_of_range_subset he₁ he₂ Set.subset_union_left

/-- Right `range-vars` bound: from `Mgiu θ₀ e₁.right e₂.right θ_r`, every variable in `θ_r.range`
belongs to `θ₀.range ∪ SExpr.varsPair e₁.right e₂.right`. -/
theorem range_subset_of_mgiu_right {θ₀ θ_r : Subst C V} {e₁ e₂ : SExpr C V}
    (hr : Mgiu θ₀ e₁.right e₂.right θ_r) :
    θ_r.range ⊆ θ₀.range ∪ SExpr.varsPair e₁.right e₂.right :=
  hr.range_subset

/-- Symmetric right-first nested left recursive call decrease: for nonatomic `e₁` and `e₂`, if
`Mgiu θ₀ e₁.right e₂.right θ_r`, then `uRel (θ_r, e₁.left, e₂.left) (θ₀, e₁, e₂)`. -/
theorem uRel_left_of_mgiu_right {θ₀ θ_r : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) (hr : Mgiu θ₀ e₁.right e₂.right θ_r) :
    uRel (θ_r, e₁.left, e₂.left) (θ₀, e₁, e₂) := by
  refine uRel_left_of_range_subset he₁ he₂ ?_
  refine Set.Subset.trans (range_subset_of_mgiu_right hr)
    (Set.union_subset Set.subset_union_left ?_)
  refine Set.Subset.trans ?_ Set.subset_union_right
  simpa only [SExpr.vars_pair, SExpr.varsPair_def] using
    SExpr.vars_pair_right_subset_of_not_isAtom he₁ he₂

/-- Swapping left and right components simultaneously in both `cons` arguments preserves `Mgiu`. -/
private theorem mgiu_cons_swap_iff {θ₀ θ : Subst C V} {d₁ d₂ e₁ e₂ : SExpr C V} :
    Mgiu θ₀ (.cons d₁ d₂) (.cons e₁ e₂) θ ↔ Mgiu θ₀ (.cons d₂ d₁) (.cons e₂ e₁) θ := by
  have hunif_swap : ∀ σ : Subst C V,
      (SExpr.cons d₁ d₂).apply σ = (SExpr.cons e₁ e₂).apply σ ↔
        (SExpr.cons d₂ d₁).apply σ = (SExpr.cons e₂ e₁).apply σ := fun σ ↦ by
    rw [← Subst.isUnifier_iff, ← Subst.isUnifier_iff, Subst.isUnifier_cons_iff,
      Subst.isUnifier_cons_iff, and_comm]
  have hvpair :
      SExpr.varsPair (.cons d₁ d₂) (.cons e₁ e₂) =
        SExpr.varsPair (.cons d₂ d₁) (.cons e₂ e₁) := by
    ext x
    simp only [SExpr.varsPair_def, SExpr.vars_cons, Set.mem_union]
    tauto
  simp only [mgiu_iff, mgi_iff, hunif_swap, hvpair]

/-- Right-then-left composition of `Mgiu` on `cons` expressions: if `Mgiu θ₀ d₂ e₂ θ_r` and
`Mgiu θ_r d₁ e₁ θ_l`, then `Mgiu θ₀ (d₁ • d₂) (e₁ • e₂) θ_l`. -/
theorem Mgiu.cons_right_first {θ₀ θ_r θ_l : Subst C V} {d₁ d₂ e₁ e₂ : SExpr C V}
    (hr : Mgiu θ₀ d₂ e₂ θ_r) (hl : Mgiu θ_r d₁ e₁ θ_l) :
    Mgiu θ₀ (.cons d₁ d₂) (.cons e₁ e₂) θ_l :=
  mgiu_cons_swap_iff.mpr (hr.cons hl)

/-- Symmetric right-first synthesis property of `Mgiu` on nonatomic expressions: if `e₁` and `e₂`
are nonatomic, `Mgiu θ₀ e₁.right e₂.right θ_r`, and `Mgiu θ_r e₁.left e₂.left θ_l`, then
`Mgiu θ₀ e₁ e₂ θ_l`. -/
theorem mgiu_of_not_isAtom_of_right_of_left {θ₀ θ_r θ_l : Subst C V} {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hr : Mgiu θ₀ e₁.right e₂.right θ_r) (hl : Mgiu θ_r e₁.left e₂.left θ_l) :
    Mgiu θ₀ e₁ e₂ θ_l := by
  have hc := hr.cons_right_first hl
  rwa [← SExpr.cons_left_right_of_not_isAtom he₁,
    ← SExpr.cons_left_right_of_not_isAtom he₂] at hc

/-- Variable-set decomposition for two nonatomic expressions:
`vars(e₁, e₂) = vars(right(e₁), right(e₂)) ∪ vars(left(e₁), left(e₂))`. -/
theorem varsPair_eq_right_union_left_of_not_isAtom {e₁ e₂ : SExpr C V}
    (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom) :
    SExpr.varsPair e₁ e₂ =
      SExpr.varsPair e₁.right e₂.right ∪ SExpr.varsPair e₁.left e₂.left := by
  ext x
  simp only [SExpr.varsPair_def, SExpr.vars_eq_left_union_right_of_not_isAtom he₁,
    SExpr.vars_eq_left_union_right_of_not_isAtom he₂, Set.mem_union]
  tauto

/-- Nested reduction theorem: for nonatomic `e₁` and `e₂`, if `Mgiu θ₀ e₁.left e₂.left θ_l` and
`Mgiu θ_l e₁.right e₂.right θ_r`, then `θ_r` satisfies both
`Reduce θ₀ (vars(e₁, e₂) ◁ θ₀) θ_r` and `θ_r.range ⊆ θ₀.range ∪ vars(e₁, e₂)`. -/
theorem reduce_and_range_subset_of_not_isAtom_of_left_of_right {θ₀ θ_l θ_r : Subst C V}
    {e₁ e₂ : SExpr C V} (he₁ : ¬ e₁.IsAtom) (he₂ : ¬ e₂.IsAtom)
    (hl : Mgiu θ₀ e₁.left e₂.left θ_l) (hr : Mgiu θ_l e₁.right e₂.right θ_r) :
    Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ_r ∧
      θ_r.range ⊆ θ₀.range ∪ SExpr.varsPair e₁ e₂ := by
  have hmgiu := mgiu_of_not_isAtom_of_left_of_right he₁ he₂ hl hr
  exact ⟨hmgiu.reduce, hmgiu.range_subset⟩

end NonatomicRecursiveCalls

end Papers.arxiv_2508_11136
