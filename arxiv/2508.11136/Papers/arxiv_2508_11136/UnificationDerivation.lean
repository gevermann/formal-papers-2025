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

public import Papers.arxiv_2508_11136.UnificationOrder
public import Papers.arxiv_2508_11136.DeductiveTableau

/-!
# Synthesized Unification Algorithms and Deductive-Tableau End-to-End Verification

This module formalizes the synthesized three-argument unification algorithm, its empty-environment
specialization, its symmetric right-first and occurs-check-first variants, concrete benchmark
evaluations, and the end-to-end deductive-tableau program synthesis connection from Richard
Waldinger's paper *"Automating the Derivation of Unification Algorithms: A Case Study in Deductive
Program Synthesis"* (`arXiv:2508.11136`, Section "The Derivation of the Unification Algorithm",
including Subsection "The Final Program"), under standard Lean axioms. All definitions and
theorems are universe-polymorphic over `{C : Type u}` and `{V : Type v}` without
decidable-equality assumptions.

## Main declarations

* `Papers.arxiv_2508_11136.unify`, `Papers.arxiv_2508_11136.unify_eq`:
  the synthesized recursive three-argument unification function over environment substitution `θ₀`
  and symbolic expressions `e₁, e₂`, together with its exact conditional unfolding equation on
  idempotent environments.
* Total correctness and completeness of `unify`:
  `unify_unifyIO`, `unify_mgiu`, `unify_isIdempotent`, `unify_moreGeneral`,
  `unify_apply_eq_of_isIdempotent`, `unify_isProper_iff_exists_unifier`, and
  `unify_eq_fail_iff_no_proper_extension`.
* `Papers.arxiv_2508_11136.unifyEmpty`: two-argument specialization `unify .empty e₁ e₂`, with
  `unifyEmpty_mgiu`, `unifyEmpty_isIdempotent`, `unifyEmpty_isProper_iff_unifiable`,
  `unifyEmpty_eq_fail_iff_not_unifiable`, and `unifyEmpty_mostGeneral_unifier`.
* Symmetric synthesized variants:
  `Papers.arxiv_2508_11136.unifyRightFirst` (recursing on `right` before `left`, with
  `unifyRightFirst_eq`, `unifyRightFirst_unifyIO`, `unifyRightFirst_mgiu`) and
  `Papers.arxiv_2508_11136.unifyOccursFirst` (performing the occurs check before the properness
  test, with `unifyOccursFirst_eq`, `unifyOccursFirst_unifyIO`, `unifyOccursFirst_mgiu`).
* Deductive-tableau synthesis instantiation (`UnifySig`, `unifyPrimSpec`, `UnifyVal`,
  `unifyInterp`, `unifySpec`, `unifyInitialSplit_allowableOutput`, `unifyIndHypFormula`,
  `unifyBodySynTerm`, `unifyBodySynTerm_isPrimitive`, `unifyTableau_inductiveStep_holds`,
  `unify_synthesized_via_wellFounded_recursion`) connecting the first-order deductive-tableau
  calculus directly to `unify`.

## Source correspondence

* `unify.tex`, lines 255–258: `unifyEmpty`, `unifyEmpty_mgiu`, `unifyEmpty_isIdempotent`,
  `unifyEmpty_isProper_iff_unifiable`, `unifyEmpty_eq_fail_iff_not_unifiable`,
  `unifyEmpty_mostGeneral_unifier`.
* `unify.tex`, lines 2295–2372 and 3003–3071 (`unif:spec`, `unif:tab-init`, `ass:init`,
  `goal:init`): `UnifySig`, `unifyPrimSpec`, `unifySpec`, `unifyInitialSplit_allowableOutput`,
  `unifyInitialSplit_isCorrectInModel`.
* `unify.tex`, lines 3627–3680 and 5904–5960 (`sec:program`): `unify`, `unify_eq`,
  `unify_unifyIO`, `unify_mgiu`, `unify_isIdempotent`, `unify_moreGeneral`,
  `unify_apply_eq_of_isIdempotent`, `unify_isProper_iff_exists_unifier`,
  `unify_eq_fail_iff_no_proper_extension`, `unifyIndHypFormula`, `unifyBodySynTerm`,
  `unifyBodySynTerm_isPrimitive`, `eval_unifyBodySynTerm`, `unifyTableau_inductiveStep_holds`,
  `unify_synthesized_via_wellFounded_recursion`.
* `unify.tex`, lines 5017–5028 and 5964–5973 (`proof`): `unifyRightFirst`, `unifyRightFirst_eq`,
  `unifyRightFirst_unifyIO`, `unifyRightFirst_mgiu`, `unifyOccursFirst`, `unifyOccursFirst_eq`,
  `unifyOccursFirst_unifyIO`, `unifyOccursFirst_mgiu`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11136

universe u v

/-! ### 1. Synthesized Three-Argument Unification Algorithm (`unify`) -/

section SynthesizedUnify

variable {C : Type u} {V : Type v}

/-- Subtype of unification input triples whose environment substitution is idempotent. -/
private abbrev IdemUnifyInput (C : Type u) (V : Type v) : Type (max u v) :=
  {p : Subst C V × SExpr C V × SExpr C V // p.1.IsIdempotent}

/-- Pullback of `uRel` to `IdemUnifyInput`. -/
private def idemURel (p q : IdemUnifyInput C V) : Prop :=
  uRel p.1 q.1

/-- Well-foundedness of `idemURel` on `IdemUnifyInput`. -/
private theorem wellFounded_idemURel :
    WellFounded (idemURel : IdemUnifyInput C V → IdemUnifyInput C V → Prop) :=
  InvImage.wf Subtype.val wellFounded_uRel

/-- One-step guarded body of the synthesized unification algorithm, returning a substitution paired
with its proof of `Mgiu` on idempotent environments. -/
private noncomputable def unifyIdemStep (p : IdemUnifyInput C V)
    (rec : ∀ q : IdemUnifyInput C V, idemURel q p →
      {θ : Subst C V // Mgiu q.1.1 q.1.2.1 q.1.2.2 θ}) :
    {θ : Subst C V // Mgiu p.1.1 p.1.2.1 p.1.2.2 θ} := by
  classical
  let θ₀ := p.1.1
  let e₁ := p.1.2.1
  let e₂ := p.1.2.2
  have hidem : θ₀.IsIdempotent := p.2
  exact
    if hprop : θ₀.IsProper then
      if hocc : e₁.OccursProperly e₂ then
        ⟨.fail, mgiu_fail_of_occursProperly hocc⟩
      else if heq : e₁ = e₂ then
        ⟨θ₀, mgiu_self_of_isIdempotent_of_eq hidem heq⟩
      else if hc₁ : e₁.IsConst then
        if hc₂ : e₂.IsConst then
          ⟨.fail, mgiu_fail_of_isConst_of_isConst_of_ne hc₁ hc₂ heq⟩
        else if hv₂ : e₂.IsVar then
          let r := rec ⟨(θ₀, e₂, e₁), hidem⟩ (uRel_swap_of_isConst_of_isVar hc₁ hv₂)
          ⟨r.1, r.2.symm⟩
        else
          have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
          ⟨.fail, mgiu_fail_of_isConst_of_not_isAtom hc₁ hna₂⟩
      else if hv₁ : e₁.IsVar then
        if hm₂ : θ₀.Misses e₂ then
          if hm₁ : θ₀.Misses e₁ then
            ⟨θ₀.comp (Subst.replacement e₁ e₂),
              mgiu_comp_replacement_of_isVar hidem hv₁ hocc hm₁ hm₂⟩
          else
            let r := rec ⟨(θ₀, e₁.apply θ₀, e₂.apply θ₀), hidem⟩
              (uRel_apply_of_not_misses_left hprop hidem hm₁)
            ⟨r.1, mgiu_apply_iff.mpr r.2⟩
        else
          let r := rec ⟨(θ₀, e₁.apply θ₀, e₂.apply θ₀), hidem⟩
            (uRel_apply_of_not_misses_right hprop hidem hm₂)
          ⟨r.1, mgiu_apply_iff.mpr r.2⟩
      else
        have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
        if hc₂ : e₂.IsConst then
          ⟨.fail, mgiu_fail_of_not_isAtom_of_isConst hna₁ hc₂⟩
        else if hv₂ : e₂.IsVar then
          let r := rec ⟨(θ₀, e₂, e₁), hidem⟩ (uRel_swap_of_not_isAtom_of_isVar hna₁ hv₂)
          ⟨r.1, r.2.symm⟩
        else
          have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
          let rl := rec ⟨(θ₀, e₁.left, e₂.left), hidem⟩ (uRel_left_of_not_isAtom hna₁ hna₂)
          let rr := rec ⟨(rl.1, e₁.right, e₂.right), rl.2.isIdempotent⟩
            (uRel_right_of_mgiu_left hna₁ hna₂ rl.2)
          ⟨rr.1, mgiu_of_not_isAtom_of_left_of_right hna₁ hna₂ rl.2 rr.2⟩
    else
      ⟨.fail, mgiu_fail_of_not_isProper hprop⟩

/-- Bundled well-founded fixpoint on idempotent unification inputs. -/
private noncomputable def unifyIdemAux :
    ∀ p : IdemUnifyInput C V, {θ : Subst C V // Mgiu p.1.1 p.1.2.1 p.1.2.2 θ} :=
  WellFounded.fix wellFounded_idemURel unifyIdemStep

/-- Synthesized three-argument unification function `unify θ₀ e₁ e₂`, defined by well-founded
recursion along `uRel` on idempotent environments (and returning `Subst.fail` outside its
idempotent domain). -/
noncomputable def unify (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) : Subst C V := by
  classical
  exact if hidem : θ₀.IsIdempotent then (unifyIdemAux ⟨(θ₀, e₁, e₂), hidem⟩).1 else .fail

/-- On idempotent environments, `unify θ₀ e₁ e₂` agrees with
`(unifyIdemAux ⟨(θ₀, e₁, e₂), hidem⟩).1`. -/
private theorem unify_eq_aux {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent) (e₁ e₂ : SExpr C V) :
    unify θ₀ e₁ e₂ = (unifyIdemAux ⟨(θ₀, e₁, e₂), hidem⟩).1 := by
  unfold unify
  exact dite_eq_left hidem

/-- Total correctness with respect to `Mgiu`: whenever `θ₀` is idempotent, `unify θ₀ e₁ e₂` is a
most-general idempotent reducing unifier of `e₁` and `e₂` relative to `θ₀`. -/
theorem unify_mgiu {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent) (e₁ e₂ : SExpr C V) :
    Mgiu θ₀ e₁ e₂ (unify θ₀ e₁ e₂) := by
  rw [unify_eq_aux hidem e₁ e₂]
  exact (unifyIdemAux ⟨(θ₀, e₁, e₂), hidem⟩).2

/-- Unconditional satisfaction of the synthesis input-output specification `UnifyIO`. -/
theorem unify_unifyIO (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    UnifyIO θ₀ e₁ e₂ (unify θ₀ e₁ e₂) :=
  fun hidem ↦ unify_mgiu hidem e₁ e₂

/-- Exact conditional unfolding equation of the synthesized `unify` program on idempotent
environments, matching every branch and recursive call of the extracted algorithm. -/
theorem unify_eq {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent) (e₁ e₂ : SExpr C V) :
    unify θ₀ e₁ e₂ = by
      classical
      exact
        if θ₀.IsProper then
          if e₁.OccursProperly e₂ then .fail
          else if e₁ = e₂ then θ₀
          else if e₁.IsConst then
            if e₂.IsConst then .fail else if e₂.IsVar then unify θ₀ e₂ e₁ else .fail
          else if e₁.IsVar then
            if θ₀.Misses e₂ then
              if θ₀.Misses e₁ then θ₀.comp (Subst.replacement e₁ e₂)
              else unify θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
            else unify θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
          else
            if e₂.IsConst then .fail
            else if e₂.IsVar then unify θ₀ e₂ e₁
            else unify (unify θ₀ e₁.left e₂.left) e₁.right e₂.right
        else .fail := by
  classical
  rw [unify_eq_aux hidem e₁ e₂]
  have hfix := WellFounded.fix_eq wellFounded_idemURel unifyIdemStep ⟨(θ₀, e₁, e₂), hidem⟩
  change (WellFounded.fix wellFounded_idemURel unifyIdemStep ⟨(θ₀, e₁, e₂), hidem⟩).1 = _
  rw [hfix]
  unfold unifyIdemStep
  dsimp only
  by_cases hprop : θ₀.IsProper <;> simp only [hprop, ↓reduceDIte, ↓reduceIte]
  by_cases hocc : e₁.OccursProperly e₂ <;> simp only [hocc, ↓reduceDIte, ↓reduceIte]
  by_cases heq : e₁ = e₂ <;> simp only [heq, ↓reduceDIte, ↓reduceIte]
  by_cases hc₁ : e₁.IsConst <;> simp only [hc₁, ↓reduceDIte, ↓reduceIte]
  · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceDIte, ↓reduceIte]
    by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceDIte, ↓reduceIte]
    exact (unify_eq_aux hidem e₂ e₁).symm
  · by_cases hv₁ : e₁.IsVar <;> simp only [hv₁, ↓reduceDIte, ↓reduceIte]
    · by_cases hm₂ : θ₀.Misses e₂ <;> simp only [hm₂, ↓reduceDIte, ↓reduceIte]
      · by_cases hm₁ : θ₀.Misses e₁ <;> simp only [hm₁, ↓reduceDIte, ↓reduceIte]
        exact (unify_eq_aux hidem (e₁.apply θ₀) (e₂.apply θ₀)).symm
      · exact (unify_eq_aux hidem (e₁.apply θ₀) (e₂.apply θ₀)).symm
    · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceDIte, ↓reduceIte]
      by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceDIte, ↓reduceIte]
      · exact (unify_eq_aux hidem e₂ e₁).symm
      · let rl := unifyIdemAux ⟨(θ₀, e₁.left, e₂.left), hidem⟩
        have hrl : unify θ₀ e₁.left e₂.left = rl.1 := unify_eq_aux hidem e₁.left e₂.left
        rw [hrl]
        exact (unify_eq_aux rl.2.isIdempotent e₁.right e₂.right).symm

/-- The output of `unify θ₀ e₁ e₂` is always an idempotent substitution (for every `θ₀`, idempotent
or not). -/
theorem unify_isIdempotent (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    (unify θ₀ e₁ e₂).IsIdempotent := by
  classical
  by_cases hidem : θ₀.IsIdempotent
  · exact (unify_mgiu hidem e₁ e₂).isIdempotent
  · unfold unify
    rw [dite_eq_right hidem]
    exact Subst.isIdempotent_fail

/-- Whenever `θ₀` is idempotent, `unify θ₀ e₁ e₂` extends `θ₀` (`θ₀ ⊒_gen unify θ₀ e₁ e₂`). -/
theorem unify_moreGeneral {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent) (e₁ e₂ : SExpr C V) :
    θ₀.MoreGeneral (unify θ₀ e₁ e₂) :=
  (unify_mgiu hidem e₁ e₂).moreGeneral

/-- Whenever `θ₀` is idempotent, `unify θ₀ e₁ e₂` unifies `e₁` and `e₂`. -/
theorem unify_apply_eq_of_isIdempotent {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    e₁.apply (unify θ₀ e₁ e₂) = e₂.apply (unify θ₀ e₁ e₂) :=
  (unify_mgiu hidem e₁ e₂).apply_eq

/-- Completeness of `unify`: for an idempotent environment `θ₀`, `unify θ₀ e₁ e₂` is proper if and
only if there exists a proper substitution `θ'` extending `θ₀` that unifies `e₁` and `e₂`. -/
theorem unify_isProper_iff_exists_unifier {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    {e₁ e₂ : SExpr C V} :
    (unify θ₀ e₁ e₂).IsProper ↔
      ∃ θ' : Subst C V, θ'.IsProper ∧ θ₀.MoreGeneral θ' ∧ e₁.apply θ' = e₂.apply θ' := by
  have hm := unify_mgiu hidem e₁ e₂
  refine ⟨fun hprop ↦ ⟨unify θ₀ e₁ e₂, hprop, hm.moreGeneral, hm.apply_eq⟩, ?_⟩
  rintro ⟨θ', hprop', hgen', heq'⟩
  exact (hm.mgi θ' ⟨heq', hgen'⟩).isProper_left hprop'

/-- Failure completeness of `unify`: for an idempotent environment `θ₀`, `unify θ₀ e₁ e₂ = .fail`
if and only if no proper extension of `θ₀` unifies `e₁` and `e₂`. -/
theorem unify_eq_fail_iff_no_proper_extension {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    {e₁ e₂ : SExpr C V} :
    unify θ₀ e₁ e₂ = .fail ↔
      ∀ θ' : Subst C V, θ'.IsProper → θ₀.MoreGeneral θ' → e₁.apply θ' ≠ e₂.apply θ' := by
  have hiff := (unify_isProper_iff_exists_unifier hidem (e₁ := e₁) (e₂ := e₂)).not
  rw [Subst.isProper_iff_ne_fail, Classical.not_not] at hiff
  rw [hiff]
  push Not
  rfl

/-! ### 2. Empty-Environment Specialization (`unifyEmpty`) -/

/-- Standard two-argument unification algorithm `unifyEmpty e₁ e₂ := unify .empty e₁ e₂` starting
from the empty environment substitution `{}`. -/
@[expose] noncomputable def unifyEmpty (e₁ e₂ : SExpr C V) : Subst C V :=
  unify .empty e₁ e₂

/-- Definitional unfolding of `unifyEmpty`. -/
theorem unifyEmpty_def (e₁ e₂ : SExpr C V) :
    unifyEmpty e₁ e₂ = unify .empty e₁ e₂ :=
  rfl

/-- `unifyEmpty e₁ e₂` is unconditionally a most-general idempotent reducing unifier of `e₁` and
`e₂` relative to `Subst.empty`. -/
theorem unifyEmpty_mgiu (e₁ e₂ : SExpr C V) :
    Mgiu .empty e₁ e₂ (unifyEmpty e₁ e₂) :=
  unify_mgiu Subst.isIdempotent_empty e₁ e₂

/-- `unifyEmpty e₁ e₂` is always idempotent. -/
theorem unifyEmpty_isIdempotent (e₁ e₂ : SExpr C V) :
    (unifyEmpty e₁ e₂).IsIdempotent :=
  (unifyEmpty_mgiu e₁ e₂).isIdempotent

/-- `unifyEmpty e₁ e₂` unifies `e₁` and `e₂`. -/
theorem unifyEmpty_isUnifier (e₁ e₂ : SExpr C V) :
    (unifyEmpty e₁ e₂).IsUnifier e₁ e₂ :=
  (unifyEmpty_mgiu e₁ e₂).isUnifier

/-- Every variable in `(unifyEmpty e₁ e₂).range` occurs in `e₁` or `e₂`. -/
theorem unifyEmpty_range_subset (e₁ e₂ : SExpr C V) :
    (unifyEmpty e₁ e₂).range ⊆ e₁.vars ∪ e₂.vars := by
  simpa using (unifyEmpty_mgiu e₁ e₂).range_subset

/-- `unifyEmpty e₁ e₂` is proper if and only if `e₁` and `e₂` are unifiable. -/
theorem unifyEmpty_isProper_iff_unifiable {e₁ e₂ : SExpr C V} :
    (unifyEmpty e₁ e₂).IsProper ↔ e₁.Unifiable e₂ := by
  rw [unifyEmpty_def, unify_isProper_iff_exists_unifier Subst.isIdempotent_empty,
    SExpr.unifiable_iff]
  refine exists_congr fun θ' ↦ and_congr_right fun _ ↦ ?_
  simp [Subst.isUnifier_iff]

/-- `unifyEmpty e₁ e₂ = .fail` if and only if `e₁` and `e₂` are not unifiable. -/
theorem unifyEmpty_eq_fail_iff_not_unifiable {e₁ e₂ : SExpr C V} :
    unifyEmpty e₁ e₂ = .fail ↔ ¬ e₁.Unifiable e₂ := by
  have h := unifyEmpty_isProper_iff_unifiable (e₁ := e₁) (e₂ := e₂).not
  rwa [Subst.isProper_iff_ne_fail, Classical.not_not] at h

/-- Most-generality of `unifyEmpty`: every unifier `θ'` of `e₁` and `e₂` satisfies
`(unifyEmpty e₁ e₂).MoreGeneral θ'`. -/
theorem unifyEmpty_mostGeneral_unifier {e₁ e₂ : SExpr C V} {θ' : Subst C V}
    (hunif : θ'.IsUnifier e₁ e₂) :
    (unifyEmpty e₁ e₂).MoreGeneral θ' :=
  (unifyEmpty_mgiu e₁ e₂).mgi θ' ⟨Subst.isUnifier_iff.mp hunif, Subst.empty_moreGeneral θ'⟩

/-! ### 3. Symmetric Synthesized Variants (`unifyRightFirst` and `unifyOccursFirst`) -/

/-- Step functional for the symmetric right-first unification algorithm, which unifies `right`
components before `left` components on nonatomic pairs. -/
private noncomputable def unifyRightFirstStep (p : IdemUnifyInput C V)
    (rec : ∀ q : IdemUnifyInput C V, idemURel q p →
      {θ : Subst C V // Mgiu q.1.1 q.1.2.1 q.1.2.2 θ}) :
    {θ : Subst C V // Mgiu p.1.1 p.1.2.1 p.1.2.2 θ} := by
  classical
  let θ₀ := p.1.1
  let e₁ := p.1.2.1
  let e₂ := p.1.2.2
  have hidem : θ₀.IsIdempotent := p.2
  exact
    if hprop : θ₀.IsProper then
      if hocc : e₁.OccursProperly e₂ then
        ⟨.fail, mgiu_fail_of_occursProperly hocc⟩
      else if heq : e₁ = e₂ then
        ⟨θ₀, mgiu_self_of_isIdempotent_of_eq hidem heq⟩
      else if hc₁ : e₁.IsConst then
        if hc₂ : e₂.IsConst then
          ⟨.fail, mgiu_fail_of_isConst_of_isConst_of_ne hc₁ hc₂ heq⟩
        else if hv₂ : e₂.IsVar then
          let r := rec ⟨(θ₀, e₂, e₁), hidem⟩ (uRel_swap_of_isConst_of_isVar hc₁ hv₂)
          ⟨r.1, r.2.symm⟩
        else
          have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
          ⟨.fail, mgiu_fail_of_isConst_of_not_isAtom hc₁ hna₂⟩
      else if hv₁ : e₁.IsVar then
        if hm₂ : θ₀.Misses e₂ then
          if hm₁ : θ₀.Misses e₁ then
            ⟨θ₀.comp (Subst.replacement e₁ e₂),
              mgiu_comp_replacement_of_isVar hidem hv₁ hocc hm₁ hm₂⟩
          else
            let r := rec ⟨(θ₀, e₁.apply θ₀, e₂.apply θ₀), hidem⟩
              (uRel_apply_of_not_misses_left hprop hidem hm₁)
            ⟨r.1, mgiu_apply_iff.mpr r.2⟩
        else
          let r := rec ⟨(θ₀, e₁.apply θ₀, e₂.apply θ₀), hidem⟩
            (uRel_apply_of_not_misses_right hprop hidem hm₂)
          ⟨r.1, mgiu_apply_iff.mpr r.2⟩
      else
        have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
        if hc₂ : e₂.IsConst then
          ⟨.fail, mgiu_fail_of_not_isAtom_of_isConst hna₁ hc₂⟩
        else if hv₂ : e₂.IsVar then
          let r := rec ⟨(θ₀, e₂, e₁), hidem⟩ (uRel_swap_of_not_isAtom_of_isVar hna₁ hv₂)
          ⟨r.1, r.2.symm⟩
        else
          have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
          let rr := rec ⟨(θ₀, e₁.right, e₂.right), hidem⟩
            (uRel_right_self_of_not_isAtom hna₁ hna₂)
          let rl := rec ⟨(rr.1, e₁.left, e₂.left), rr.2.isIdempotent⟩
            (uRel_left_of_mgiu_right hna₁ hna₂ rr.2)
          ⟨rl.1, mgiu_of_not_isAtom_of_right_of_left hna₁ hna₂ rr.2 rl.2⟩
    else
      ⟨.fail, mgiu_fail_of_not_isProper hprop⟩

/-- Bundled well-founded fixpoint for `unifyRightFirst`. -/
private noncomputable def unifyRightFirstAux :
    ∀ p : IdemUnifyInput C V, {θ : Subst C V // Mgiu p.1.1 p.1.2.1 p.1.2.2 θ} :=
  WellFounded.fix wellFounded_idemURel unifyRightFirstStep

/-- Symmetric synthesized unification algorithm `unifyRightFirst`, recursing on `right(e₁)` and
`right(e₂)` first and passing the resulting environment into `left(e₁)` and `left(e₂)`. -/
noncomputable def unifyRightFirst (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) : Subst C V := by
  classical
  exact if hidem : θ₀.IsIdempotent then (unifyRightFirstAux ⟨(θ₀, e₁, e₂), hidem⟩).1 else .fail

private theorem unifyRightFirst_eq_aux {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    unifyRightFirst θ₀ e₁ e₂ = (unifyRightFirstAux ⟨(θ₀, e₁, e₂), hidem⟩).1 := by
  unfold unifyRightFirst
  exact dite_eq_left hidem

/-- Total `Mgiu` correctness of `unifyRightFirst` on idempotent environments. -/
theorem unifyRightFirst_mgiu {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    Mgiu θ₀ e₁ e₂ (unifyRightFirst θ₀ e₁ e₂) := by
  rw [unifyRightFirst_eq_aux hidem e₁ e₂]
  exact (unifyRightFirstAux ⟨(θ₀, e₁, e₂), hidem⟩).2

/-- Unconditional `UnifyIO` correctness of `unifyRightFirst`. -/
theorem unifyRightFirst_unifyIO (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    UnifyIO θ₀ e₁ e₂ (unifyRightFirst θ₀ e₁ e₂) :=
  fun hidem ↦ unifyRightFirst_mgiu hidem e₁ e₂

/-- Exact conditional unfolding equation of `unifyRightFirst` on idempotent environments, featuring
the nested call `unifyRightFirst (unifyRightFirst θ₀ e₁.right e₂.right) e₁.left e₂.left`. -/
theorem unifyRightFirst_eq {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    unifyRightFirst θ₀ e₁ e₂ =
      by
        classical
        exact
          if θ₀.IsProper then
            if e₁.OccursProperly e₂ then
              .fail
            else if e₁ = e₂ then
              θ₀
            else if e₁.IsConst then
              if e₂.IsConst then
                .fail
              else if e₂.IsVar then
                unifyRightFirst θ₀ e₂ e₁
              else
                .fail
            else if e₁.IsVar then
              if θ₀.Misses e₂ then
                if θ₀.Misses e₁ then
                  θ₀.comp (Subst.replacement e₁ e₂)
                else
                  unifyRightFirst θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
              else
                unifyRightFirst θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
            else
              if e₂.IsConst then
                .fail
              else if e₂.IsVar then
                unifyRightFirst θ₀ e₂ e₁
              else
                unifyRightFirst (unifyRightFirst θ₀ e₁.right e₂.right) e₁.left e₂.left
          else
            .fail := by
  classical
  rw [unifyRightFirst_eq_aux hidem e₁ e₂]
  have hfix := WellFounded.fix_eq wellFounded_idemURel unifyRightFirstStep ⟨(θ₀, e₁, e₂), hidem⟩
  change (WellFounded.fix wellFounded_idemURel unifyRightFirstStep ⟨(θ₀, e₁, e₂), hidem⟩).1 = _
  rw [hfix]
  unfold unifyRightFirstStep
  dsimp only
  by_cases hprop : θ₀.IsProper <;> simp only [hprop, ↓reduceDIte, ↓reduceIte]
  by_cases hocc : e₁.OccursProperly e₂ <;> simp only [hocc, ↓reduceDIte, ↓reduceIte]
  by_cases heq : e₁ = e₂ <;> simp only [heq, ↓reduceDIte, ↓reduceIte]
  by_cases hc₁ : e₁.IsConst <;> simp only [hc₁, ↓reduceDIte, ↓reduceIte]
  · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceDIte, ↓reduceIte]
    by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceDIte, ↓reduceIte]
    exact (unifyRightFirst_eq_aux hidem e₂ e₁).symm
  · by_cases hv₁ : e₁.IsVar <;> simp only [hv₁, ↓reduceDIte, ↓reduceIte]
    · by_cases hm₂ : θ₀.Misses e₂ <;> simp only [hm₂, ↓reduceDIte, ↓reduceIte]
      · by_cases hm₁ : θ₀.Misses e₁ <;> simp only [hm₁, ↓reduceDIte, ↓reduceIte]
        exact (unifyRightFirst_eq_aux hidem (e₁.apply θ₀) (e₂.apply θ₀)).symm
      · exact (unifyRightFirst_eq_aux hidem (e₁.apply θ₀) (e₂.apply θ₀)).symm
    · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceDIte, ↓reduceIte]
      by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceDIte, ↓reduceIte]
      · exact (unifyRightFirst_eq_aux hidem e₂ e₁).symm
      · let rr := unifyRightFirstAux ⟨(θ₀, e₁.right, e₂.right), hidem⟩
        have hrr : unifyRightFirst θ₀ e₁.right e₂.right = rr.1 :=
          unifyRightFirst_eq_aux hidem e₁.right e₂.right
        rw [hrr]
        exact (unifyRightFirst_eq_aux rr.2.isIdempotent e₁.left e₂.left).symm

/-- Step functional for the symbol-reordered variant `unifyOccursFirst`, testing `OccursProperly`
before testing `Subst.IsProper`. -/
private noncomputable def unifyOccursFirstStep (p : IdemUnifyInput C V)
    (rec : ∀ q : IdemUnifyInput C V, idemURel q p →
      {θ : Subst C V // Mgiu q.1.1 q.1.2.1 q.1.2.2 θ}) :
    {θ : Subst C V // Mgiu p.1.1 p.1.2.1 p.1.2.2 θ} := by
  classical
  let θ₀ := p.1.1
  let e₁ := p.1.2.1
  let e₂ := p.1.2.2
  have hidem : θ₀.IsIdempotent := p.2
  exact
    if hocc : e₁.OccursProperly e₂ then
      ⟨.fail, mgiu_fail_of_occursProperly hocc⟩
    else if hprop : θ₀.IsProper then
      if heq : e₁ = e₂ then
        ⟨θ₀, mgiu_self_of_isIdempotent_of_eq hidem heq⟩
      else if hc₁ : e₁.IsConst then
        if hc₂ : e₂.IsConst then
          ⟨.fail, mgiu_fail_of_isConst_of_isConst_of_ne hc₁ hc₂ heq⟩
        else if hv₂ : e₂.IsVar then
          let r := rec ⟨(θ₀, e₂, e₁), hidem⟩ (uRel_swap_of_isConst_of_isVar hc₁ hv₂)
          ⟨r.1, r.2.symm⟩
        else
          have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
          ⟨.fail, mgiu_fail_of_isConst_of_not_isAtom hc₁ hna₂⟩
      else if hv₁ : e₁.IsVar then
        if hm₂ : θ₀.Misses e₂ then
          if hm₁ : θ₀.Misses e₁ then
            ⟨θ₀.comp (Subst.replacement e₁ e₂),
              mgiu_comp_replacement_of_isVar hidem hv₁ hocc hm₁ hm₂⟩
          else
            let r := rec ⟨(θ₀, e₁.apply θ₀, e₂.apply θ₀), hidem⟩
              (uRel_apply_of_not_misses_left hprop hidem hm₁)
            ⟨r.1, mgiu_apply_iff.mpr r.2⟩
        else
          let r := rec ⟨(θ₀, e₁.apply θ₀, e₂.apply θ₀), hidem⟩
            (uRel_apply_of_not_misses_right hprop hidem hm₂)
          ⟨r.1, mgiu_apply_iff.mpr r.2⟩
      else
        have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
        if hc₂ : e₂.IsConst then
          ⟨.fail, mgiu_fail_of_not_isAtom_of_isConst hna₁ hc₂⟩
        else if hv₂ : e₂.IsVar then
          let r := rec ⟨(θ₀, e₂, e₁), hidem⟩ (uRel_swap_of_not_isAtom_of_isVar hna₁ hv₂)
          ⟨r.1, r.2.symm⟩
        else
          have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
          let rl := rec ⟨(θ₀, e₁.left, e₂.left), hidem⟩ (uRel_left_of_not_isAtom hna₁ hna₂)
          let rr := rec ⟨(rl.1, e₁.right, e₂.right), rl.2.isIdempotent⟩
            (uRel_right_of_mgiu_left hna₁ hna₂ rl.2)
          ⟨rr.1, mgiu_of_not_isAtom_of_left_of_right hna₁ hna₂ rl.2 rr.2⟩
    else
      ⟨.fail, mgiu_fail_of_not_isProper hprop⟩

private noncomputable def unifyOccursFirstAux :
    ∀ p : IdemUnifyInput C V, {θ : Subst C V // Mgiu p.1.1 p.1.2.1 p.1.2.2 θ} :=
  WellFounded.fix wellFounded_idemURel unifyOccursFirstStep

/-- Alternate synthesized unification algorithm `unifyOccursFirst`, obtained when the symbol
ordering places `OccursProperly` before `IsProper`. -/
noncomputable def unifyOccursFirst (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) : Subst C V := by
  classical
  exact if hidem : θ₀.IsIdempotent then (unifyOccursFirstAux ⟨(θ₀, e₁, e₂), hidem⟩).1 else .fail

private theorem unifyOccursFirst_eq_aux {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    unifyOccursFirst θ₀ e₁ e₂ = (unifyOccursFirstAux ⟨(θ₀, e₁, e₂), hidem⟩).1 := by
  unfold unifyOccursFirst
  exact dite_eq_left hidem

/-- Total `Mgiu` correctness of `unifyOccursFirst` on idempotent environments. -/
theorem unifyOccursFirst_mgiu {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    Mgiu θ₀ e₁ e₂ (unifyOccursFirst θ₀ e₁ e₂) := by
  rw [unifyOccursFirst_eq_aux hidem e₁ e₂]
  exact (unifyOccursFirstAux ⟨(θ₀, e₁, e₂), hidem⟩).2

/-- Unconditional `UnifyIO` correctness of `unifyOccursFirst`. -/
theorem unifyOccursFirst_unifyIO (θ₀ : Subst C V) (e₁ e₂ : SExpr C V) :
    UnifyIO θ₀ e₁ e₂ (unifyOccursFirst θ₀ e₁ e₂) :=
  fun hidem ↦ unifyOccursFirst_mgiu hidem e₁ e₂

/-- Exact conditional unfolding equation of `unifyOccursFirst` on idempotent environments, testing
`e₁.OccursProperly e₂` prior to `θ₀.IsProper`. -/
theorem unifyOccursFirst_eq {θ₀ : Subst C V} (hidem : θ₀.IsIdempotent)
    (e₁ e₂ : SExpr C V) :
    unifyOccursFirst θ₀ e₁ e₂ =
      by
        classical
        exact
          if e₁.OccursProperly e₂ then
            .fail
          else if θ₀.IsProper then
            if e₁ = e₂ then
              θ₀
            else if e₁.IsConst then
              if e₂.IsConst then
                .fail
              else if e₂.IsVar then
                unifyOccursFirst θ₀ e₂ e₁
              else
                .fail
            else if e₁.IsVar then
              if θ₀.Misses e₂ then
                if θ₀.Misses e₁ then
                  θ₀.comp (Subst.replacement e₁ e₂)
                else
                  unifyOccursFirst θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
              else
                unifyOccursFirst θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
            else
              if e₂.IsConst then
                .fail
              else if e₂.IsVar then
                unifyOccursFirst θ₀ e₂ e₁
              else
                unifyOccursFirst (unifyOccursFirst θ₀ e₁.left e₂.left) e₁.right e₂.right
          else
            .fail := by
  classical
  rw [unifyOccursFirst_eq_aux hidem e₁ e₂]
  have hfix := WellFounded.fix_eq wellFounded_idemURel unifyOccursFirstStep ⟨(θ₀, e₁, e₂), hidem⟩
  change (WellFounded.fix wellFounded_idemURel unifyOccursFirstStep ⟨(θ₀, e₁, e₂), hidem⟩).1 = _
  rw [hfix]
  unfold unifyOccursFirstStep
  dsimp only
  by_cases hocc : e₁.OccursProperly e₂ <;> simp only [hocc, ↓reduceDIte, ↓reduceIte]
  by_cases hprop : θ₀.IsProper <;> simp only [hprop, ↓reduceDIte, ↓reduceIte]
  by_cases heq : e₁ = e₂ <;> simp only [heq, ↓reduceDIte, ↓reduceIte]
  by_cases hc₁ : e₁.IsConst <;> simp only [hc₁, ↓reduceDIte, ↓reduceIte]
  · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceDIte, ↓reduceIte]
    by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceDIte, ↓reduceIte]
    exact (unifyOccursFirst_eq_aux hidem e₂ e₁).symm
  · by_cases hv₁ : e₁.IsVar <;> simp only [hv₁, ↓reduceDIte, ↓reduceIte]
    · by_cases hm₂ : θ₀.Misses e₂ <;> simp only [hm₂, ↓reduceDIte, ↓reduceIte]
      · by_cases hm₁ : θ₀.Misses e₁ <;> simp only [hm₁, ↓reduceDIte, ↓reduceIte]
        exact (unifyOccursFirst_eq_aux hidem (e₁.apply θ₀) (e₂.apply θ₀)).symm
      · exact (unifyOccursFirst_eq_aux hidem (e₁.apply θ₀) (e₂.apply θ₀)).symm
    · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceDIte, ↓reduceIte]
      by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceDIte, ↓reduceIte]
      · exact (unifyOccursFirst_eq_aux hidem e₂ e₁).symm
      · let rl := unifyOccursFirstAux ⟨(θ₀, e₁.left, e₂.left), hidem⟩
        have hrl : unifyOccursFirst θ₀ e₁.left e₂.left = rl.1 :=
          unifyOccursFirst_eq_aux hidem e₁.left e₂.left
        rw [hrl]
        exact (unifyOccursFirst_eq_aux rl.2.isIdempotent e₁.right e₂.right).symm

end SynthesizedUnify

/-! ### 4. Concrete Benchmark Evaluations -/

section ConcreteBenchmarks

variable {C : Type u} {V : Type v}

/-- Worked benchmark: for distinct variables `X ≠ Y` and constants `a, b`, `unifyEmpty` on
`X • b` and `a • Y` produces the substitution `{X ↦ a, Y ↦ b}` mapping `X` to `a` and `Y` to `b`. -/
theorem unifyEmpty_cons_var_const_benchmark {X Y : V} (hXY : X ≠ Y) (a b : SConst C) :
    unifyEmpty (.cons (.var X) (.const b)) (.cons (.const a) (.var Y)) =
      Subst.add (Subst.single X (.const a)) (Subst.single Y (.const b)) := by
  have hmX : (Subst.empty : Subst C V).Misses (.var X) := Subst.misses_empty _
  have hma : (Subst.empty : Subst C V).Misses (.const a) := Subst.misses_empty _
  have hneXa : (SExpr.var X : SExpr C V) ≠ .const a := fun h ↦
    SExpr.not_isConst_var X (h ▸ SExpr.isConst_const a)
  have hl :
      unify .empty (.var X) (.const a) = Subst.single X (.const a) := by
    rw [unify_eq Subst.isIdempotent_empty]
    simp [hneXa, hmX, hma]
  have hidemX : (Subst.single X (.const a) : Subst C V).IsIdempotent :=
    Subst.isIdempotent_single_of_notMem_vars (by simp)
  have hneba : (SExpr.const b : SExpr C V) ≠ .var Y := fun h ↦
    SExpr.not_isConst_var Y (h.symm ▸ SExpr.isConst_const b)
  have hmY : (Subst.single X (.const a) : Subst C V).Misses (.var Y) := by
    rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.const a) hXY.symm
  have hmb : (Subst.single X (.const a) : Subst C V).Misses (.const b) := by
    rw [Subst.misses_iff, SExpr.const_apply_of_isProper b (Subst.isProper_single X (.const a))]
  have hr_swap :
      unify (Subst.single X (.const a)) (.var Y) (.const b) =
        (Subst.single X (.const a)).comp (Subst.single Y (.const b)) := by
    rw [unify_eq hidemX]
    simp [Subst.isProper_single, hneba.symm, hmY, hmb]
  have hr :
      unify (Subst.single X (.const a)) (.const b) (.var Y) =
        (Subst.single X (.const a)).comp (Subst.single Y (.const b)) := by
    rw [unify_eq hidemX]
    simp [Subst.isProper_single, hneba, hr_swap]
  have hcomp_add :
      (Subst.single X (.const a) : Subst C V).comp (Subst.single Y (.const b)) =
        Subst.add (Subst.single X (.const a)) (Subst.single Y (.const b)) := by
    have hpX : (Subst.single X (.const a) : Subst C V).IsProper :=
      Subst.isProper_single X (.const a)
    have hpY : (Subst.single Y (.const b) : Subst C V).IsProper :=
      Subst.isProper_single Y (.const b)
    have haX : (SExpr.const a : SExpr C V) ≠ .var X := fun h ↦
      SExpr.not_isConst_var X (h ▸ SExpr.isConst_const a)
    have hXdom : X ∈ (Subst.single X (.const a) : Subst C V).dom := by
      rw [Subst.dom_single_of_ne haX]
      exact Set.mem_singleton X
    rw [Subst.eq_iff_forall_var_apply_eq_of_isProper
      (Subst.isProper_comp_iff.mpr ⟨hpX, hpY⟩) (Subst.isProper_add hpX hpY)]
    intro z
    rw [Subst.apply_comp]
    classical
    by_cases hzX : z = X
    · subst hzX
      rw [Subst.var_apply_single_self, SExpr.const_apply_of_isProper a hpY,
        Subst.var_apply_add_of_mem_dom hpX hpY hXdom, Subst.var_apply_single_self]
    · have hznot : z ∉ (Subst.single X (.const a) : Subst C V).dom := fun h ↦
        hzX (Set.mem_singleton_iff.mp (Subst.dom_single_subset X (.const a) h))
      rw [Subst.var_apply_single_of_ne (.const a) hzX,
        Subst.var_apply_add_of_notMem_dom hpX hpY hznot]
  rw [unifyEmpty_def, unify_eq Subst.isIdempotent_empty]
  have hne_cons :
      (SExpr.cons (.var X) (.const b) : SExpr C V) ≠ .cons (.const a) (.var Y) := by
    intro h
    injection h with h1 _
    exact hneXa h1
  have hnot_occ :
      ¬ (SExpr.cons (.var X) (.const b) : SExpr C V).OccursProperly
          (.cons (.const a) (.var Y)) := by
    intro hocc
    have hsz := SExpr.size_lt_of_occursProperly hocc
    simp at hsz
  simp [hnot_occ, hne_cons, hl, hr, hcomp_add]

/-- Worked benchmark: occurs-check failure `unifyEmpty (.var X) (.cons (.var X) e) = .fail`. -/
theorem unifyEmpty_occursCheck_fail_benchmark (X : V) (e : SExpr C V) :
    unifyEmpty (.var X) (.cons (.var X) e) = .fail :=
  unifyEmpty_eq_fail_iff_not_unifiable.mpr
    (SExpr.not_unifiable_of_occursProperly (SExpr.occursProperly_left_cons (.var X) e))

/-- Worked benchmark: distinct-constant failure `unifyEmpty (.const a) (.const b) = .fail` for
`a ≠ b`. -/
theorem unifyEmpty_distinct_const_fail_benchmark {a b : SConst C} (hab : a ≠ b) :
    unifyEmpty (.const a : SExpr C V) (.const b) = .fail :=
  unifyEmpty_eq_fail_iff_not_unifiable.mpr
    (SExpr.not_unifiable_of_isConst_of_ne (SExpr.isConst_const a) (SExpr.isConst_const b)
      fun h ↦ hab (SExpr.const_inj.mp h))

/-- Worked benchmark with non-empty environment: for distinct variables `X ≠ Y` and `X ≠ Z`,
`unify {X ↦ Y} (.var X) (.var Z)` chains through the instance recursive call to produce
`{X ↦ Z, Y ↦ Z}` when `Y ≠ Z`. -/
theorem unify_chained_env_benchmark {X Y Z : V} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    unify (Subst.single X (.var Y) : Subst C V) (.var X) (.var Z) =
      Subst.add (Subst.single X (.var Z)) (Subst.single Y (.var Z)) := by
  let θ₀ : Subst C V := Subst.single X (.var Y)
  have hidem₀ : θ₀.IsIdempotent := Subst.isIdempotent_single_of_notMem_vars (by simp [hXY])
  have hp₀ : θ₀.IsProper := Subst.isProper_single X (.var Y)
  have hneXZ : (SExpr.var X : SExpr C V) ≠ .var Z := fun h ↦ hXZ (SExpr.var_inj.mp h)
  have hmZ : θ₀.Misses (.var Z) := by
    rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.var Y) hXZ.symm
  have hnmX : ¬ θ₀.Misses (.var X) := by
    rw [Subst.misses_iff, Subst.var_apply_single_self]
    exact fun h ↦ hXY (SExpr.var_inj.mp h).symm
  have hmY : θ₀.Misses (.var Y) := by
    rw [Subst.misses_iff]
    exact Subst.var_apply_single_of_ne (.var Y) hXY.symm
  have hneYZ : (SExpr.var Y : SExpr C V) ≠ .var Z := fun h ↦ hYZ (SExpr.var_inj.mp h)
  have hstep1 : unify θ₀ (.var X) (.var Z) = unify θ₀ (.var Y) (.var Z) := by
    rw [unify_eq hidem₀]
    simp [hp₀, hneXZ, hmZ, hnmX, Subst.misses_iff.mp hmZ, θ₀]
  have hstep2 : unify θ₀ (.var Y) (.var Z) = θ₀.comp (Subst.single Y (.var Z)) := by
    rw [unify_eq hidem₀]
    simp [hp₀, hneYZ, hmZ, hmY]
  have hpX : (Subst.single X (.var Z) : Subst C V).IsProper := Subst.isProper_single X (.var Z)
  have hpY : (Subst.single Y (.var Z) : Subst C V).IsProper := Subst.isProper_single Y (.var Z)
  have hZX : (SExpr.var Z : SExpr C V) ≠ .var X := fun h ↦ hXZ (SExpr.var_inj.mp h).symm
  have hXdom : X ∈ (Subst.single X (.var Z) : Subst C V).dom := by
    rw [Subst.dom_single_of_ne hZX]
    exact Set.mem_singleton X
  have hcomp :
      θ₀.comp (Subst.single Y (.var Z)) =
        Subst.add (Subst.single X (.var Z)) (Subst.single Y (.var Z)) := by
    rw [Subst.eq_iff_forall_var_apply_eq_of_isProper
      (Subst.isProper_comp_iff.mpr ⟨hp₀, hpY⟩) (Subst.isProper_add hpX hpY)]
    intro v
    rw [Subst.apply_comp]
    classical
    by_cases hvX : v = X
    · subst hvX
      rw [Subst.var_apply_single_self, Subst.var_apply_single_self,
        Subst.var_apply_add_of_mem_dom hpX hpY hXdom, Subst.var_apply_single_self]
    · have hvnot : v ∉ (Subst.single X (.var Z) : Subst C V).dom := fun h ↦
        hvX (Set.mem_singleton_iff.mp (Subst.dom_single_subset X (.var Z) h))
      rw [Subst.var_apply_single_of_ne (.var Y) hvX,
        Subst.var_apply_add_of_notMem_dom hpX hpY hvnot]
  rw [hstep1, hstep2, hcomp]

end ConcreteBenchmarks

/-! ### 5. Deductive-Tableau Bridge and End-to-End Program Synthesis -/

section DeductiveTableauBridge

/-- Constant symbols of the first-order unification synthesis signature, including the input
parameters `envParam` (`θ₀`), `exprParam1` (`e₁`), and `exprParam2` (`e₂`) together with `failC`
and `emptyC`. -/
inductive UnifyConst : Type
  /-- Failure substitution constant `⊥`. -/
  | failC
  /-- Empty substitution constant `{}`. -/
  | emptyC
  /-- Input environment substitution parameter `θ₀`. -/
  | envParam
  /-- First input expression parameter `e₁`. -/
  | exprParam1
  /-- Second input expression parameter `e₂`. -/
  | exprParam2
  deriving DecidableEq

/-- Arity-indexed function symbols of the first-order unification synthesis signature. -/
inductive UnifyFunc : ℕ → Type
  /-- Left decomposer `left(e)`. -/
  | leftF : UnifyFunc 1
  /-- Right decomposer `right(e)`. -/
  | rightF : UnifyFunc 1
  /-- Binary cons constructor `e₁ • e₂`. -/
  | consF : UnifyFunc 2
  /-- Substitution application `e ◁ θ`. -/
  | applyF : UnifyFunc 2
  /-- Substitution composition `θ₁ ◆ θ₂`. -/
  | compF : UnifyFunc 2
  /-- Expression-indexed replacement `{e₁ ↦ e₂}`. -/
  | replF : UnifyFunc 2
  /-- Recursive unification call `unify(θ', e₁', e₂')`. -/
  | unifyCallF : UnifyFunc 3

/-- Arity-indexed relation symbols of the first-order unification synthesis signature. -/
inductive UnifyRel : ℕ → Type
  /-- Sort predicate `is-subst`. -/
  | isSubstR : UnifyRel 1
  /-- Properness predicate `is-proper`. -/
  | isProperR : UnifyRel 1
  /-- Idempotence predicate `idem` (non-primitive specification symbol). -/
  | isIdemR : UnifyRel 1
  /-- Atomicity predicate `is-atom`. -/
  | isAtomR : UnifyRel 1
  /-- Constant predicate `is-const`. -/
  | isConstR : UnifyRel 1
  /-- Variable predicate `is-var`. -/
  | isVarR : UnifyRel 1
  /-- Proper subexpression relation `ε`. -/
  | occursProperlyR : UnifyRel 2
  /-- Reflexive subexpression relation `ε̲` (non-primitive specification symbol). -/
  | occursInR : UnifyRel 2
  /-- Misses relation `misses(θ, e)`. -/
  | missesR : UnifyRel 2
  /-- Strong more-generality relation `θ₁ ⊒_gen θ₂` (non-primitive specification symbol). -/
  | moreGenR : UnifyRel 2
  /-- Relative most-general idempotence `mgi(θ₀, e₁, e₂, θ)` (non-primitive). -/
  | mgiR : UnifyRel 4
  /-- Most-general idempotent reducing unifier `mgiu(θ₀, e₁, e₂, θ)` (non-primitive). -/
  | mgiuR : UnifyRel 4
  /-- Well-founded unification order `⟨θ₀', e₁', e₂'⟩ ≺_U ⟨θ₀, e₁, e₂⟩` (non-primitive). -/
  | uRelR : UnifyRel 6

/-- First-order signature `UnifySig` for deductive synthesis of the unification algorithm. -/
abbrev UnifySig : Signature.{0, 0, 0} where
  Const := UnifyConst
  Func := UnifyFunc
  Rel := UnifyRel

/-- Computable primitive specification `unifyPrimSpec` for `UnifySig`: includes `⊥`, `{}`, input
parameters, `left`, `right`, `◁`, `◆`, `↦`, recursive calls `unifyCallF`, equality `=`, `is-subst`,
`is-proper`, `is-atom`, `is-const`, `is-var`, `ε`, and `misses`, while excluding specification-only
relations (`idem`, `ε̲`, `⊒_gen`, `mgi`, `mgiu`, `≺_U`). -/
@[expose] def unifyPrimSpec : PrimitiveSpec UnifySig where
  primConst := Set.univ
  primFunc
    | 1 => {.leftF, .rightF}
    | 2 => {.applyF, .compF, .replF}
    | 3 => {.unifyCallF}
    | _ => ∅
  primRel
    | 1 => {.isSubstR, .isProperR, .isAtomR, .isConstR, .isVarR}
    | 2 => {.occursProperlyR, .missesR}
    | _ => ∅
  primEq := True

/-- Specification symbols `isIdemR` and `mgiuR` are non-primitive under `unifyPrimSpec`. -/
theorem not_mem_unifyPrimSpec_specRels :
    UnifyRel.isIdemR ∉ unifyPrimSpec.primRel 1 ∧
      UnifyRel.mgiuR ∉ unifyPrimSpec.primRel 4 ∧
      UnifyRel.uRelR ∉ unifyPrimSpec.primRel 6 := by
  refine ⟨?_, Set.notMem_empty _, Set.notMem_empty _⟩
  dsimp only [unifyPrimSpec]
  rintro (h | h | h | h | h) <;> cases h

/-- Two-sorted semantic domain for `UnifySig` over constants `C` and variables `V`, summing
substitutions `Subst C V` and symbolic expressions `SExpr C V`. -/
inductive UnifyVal (C : Type u) (V : Type v) : Type (max u v)
  /-- Substitution value in the unification domain. -/
  | subst (θ : Subst C V)
  /-- Symbolic expression value in the unification domain. -/
  | expr (e : SExpr C V)

namespace UnifyVal

variable {C : Type u} {V : Type v}

/-- Extract a substitution from `UnifyVal` (defaulting to `Subst.fail` on expressions). -/
@[expose] def toSubst : UnifyVal C V → Subst C V
  | .subst θ => θ
  | .expr _ => .fail

/-- Extract a symbolic expression from `UnifyVal` (defaulting to `SExpr.blackHole` on
substitutions). -/
@[expose] def toExpr : UnifyVal C V → SExpr C V
  | .subst _ => .blackHole
  | .expr e => e

@[simp]
theorem toSubst_subst (θ : Subst C V) : (UnifyVal.subst θ).toSubst = θ := rfl

@[simp]
theorem toExpr_expr (e : SExpr C V) : (UnifyVal.expr e).toExpr = e := rfl

end UnifyVal

private def vec1 {α : Type*} (a : α) : Fin 1 → α :=
  fun _ ↦ a

private def vec2 {α : Type*} (a b : α) : Fin 2 → α :=
  fun i ↦ if i.1 = 0 then a else b

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c

private def vec4 {α : Type*} (a b c d : α) : Fin 4 → α :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d

private def vec6 {α : Type*} (a b c d e f : α) : Fin 6 → α :=
  fun i ↦
    if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c
    else if i.1 = 3 then d else if i.1 = 4 then e else f

private theorem forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i, P i :=
  Fin.cases h0 fun i ↦ i.elim0

private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  Fin.cases h0 (Fin.cases h1 fun i ↦ i.elim0)

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 fun i ↦ i.elim0))

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 fun i ↦ i.elim0)))

/-- Standard first-order interpretation `unifyInterp θ₀ e₁ e₂ unifyRec` of `UnifySig`, binding the
input parameters to `(θ₀, e₁, e₂)` and recursive calls `unifyCallF` to `unifyRec`. -/
noncomputable abbrev unifyInterp {C : Type u} {V : Type v}
    (θ₀ : Subst C V) (e₁ e₂ : SExpr C V)
    (unifyRec : Subst C V → SExpr C V → SExpr C V → Subst C V) :
    Interp.{0, 0, 0, max u v} UnifySig where
  Carrier := UnifyVal C V
  nonempty := ⟨.subst .empty⟩
  interpConst
    | .failC => .subst .fail
    | .emptyC => .subst .empty
    | .envParam => .subst θ₀
    | .exprParam1 => .expr e₁
    | .exprParam2 => .expr e₂
  interpFunc
    | .leftF, args => .expr (args 0).toExpr.left
    | .rightF, args => .expr (args 0).toExpr.right
    | .consF, args => .expr (.cons (args 0).toExpr (args 1).toExpr)
    | .applyF, args => .expr ((args 0).toExpr.apply (args 1).toSubst)
    | .compF, args => .subst ((args 0).toSubst.comp (args 1).toSubst)
    | .replF, args => .subst (Subst.replacement (args 0).toExpr (args 1).toExpr)
    | .unifyCallF, args =>
        .subst (unifyRec (args 0).toSubst (args 1).toExpr (args 2).toExpr)
  interpRel
    | .isSubstR, args => ∃ θ, args 0 = .subst θ
    | .isProperR, args => (args 0).toSubst.IsProper
    | .isIdemR, args => (args 0).toSubst.IsIdempotent
    | .isAtomR, args => (args 0).toExpr.IsAtom
    | .isConstR, args => (args 0).toExpr.IsConst
    | .isVarR, args => (args 0).toExpr.IsVar
    | .occursProperlyR, args => (args 0).toExpr.OccursProperly (args 1).toExpr
    | .occursInR, args => (args 0).toExpr.OccursIn (args 1).toExpr
    | .missesR, args => (args 0).toSubst.Misses (args 1).toExpr
    | .moreGenR, args => (args 0).toSubst.MoreGeneral (args 1).toSubst
    | .mgiR, args =>
        Mgi (args 0).toSubst (args 1).toExpr (args 2).toExpr (args 3).toSubst
    | .mgiuR, args =>
        Mgiu (args 0).toSubst (args 1).toExpr (args 2).toExpr (args 3).toSubst
    | .uRelR, args =>
        uRel ((args 0).toSubst, (args 1).toExpr, (args 2).toExpr)
          ((args 3).toSubst, (args 4).toExpr, (args 5).toExpr)

/-- Initial assertion formula `idem(θ₀)` in `UnifySig`. -/
def unifyInitAssertFormula {W : Type*} : SynFormula UnifySig W :=
  .rel .isIdemR (vec1 (.const .envParam))

/-- Initial goal formula `mgiu(θ₀, e₁, e₂, Θ)` in `UnifySig` with output variable `outVar`. -/
def unifyInitGoalFormula {W : Type*} (outVar : W) : SynFormula UnifySig W :=
  .rel .mgiuR (vec4 (.const .envParam) (.const .exprParam1) (.const .exprParam2) (.var outVar))

/-- Declarative synthesis specification `unify(θ₀, e₁, e₂) ⟸ find Θ such that idem(θ₀) ⇒
mgiu(θ₀, e₁, e₂, Θ)` as a `DeductiveTableau.Spec`. -/
def unifySpec {W : Type*} (outVar : W) : Spec UnifySig W where
  outVar := outVar
  ioCond := .impF unifyInitAssertFormula (unifyInitGoalFormula outVar)
  freeVars_subset := by
    intro x hx
    dsimp only [unifyInitAssertFormula, unifyInitGoalFormula, SynFormula.freeVars] at hx
    rcases hx with h1 | h2
    · rcases Set.mem_iUnion.mp h1 with ⟨i, hxi⟩
      exact False.elim ((forall_fin1
        (P := fun j ↦ x ∉
          (vec1 (SynTerm.const UnifyConst.envParam : SynTerm UnifySig W) j).freeVars)
        (fun h ↦ h) i) hxi)
    · rcases Set.mem_iUnion.mp h2 with ⟨i, hxi⟩
      exact forall_fin4
        (P := fun j ↦ x ∈ (vec4 (SynTerm.const UnifyConst.envParam : SynTerm UnifySig W)
          (SynTerm.const UnifyConst.exprParam1) (SynTerm.const UnifyConst.exprParam2)
          (SynTerm.var outVar) j).freeVars → x ∈ ({outVar} : Set W))
        False.elim False.elim False.elim id i hxi

/-- First tableau derivation steps (`unify.tex`, lines 2326–2372): applying implication splitting
and orphaned output-entry elimination to `initTableau (unifySpec outVar)` preserves
`AllowableOutput` identically in every model. -/
theorem unifyInitialSplit_allowableOutput.{uM} {W : Type*} (outVar : W)
    (M : Interp.{0, 0, 0, uM} UnifySig) (ρ : W → M.Carrier) (u : SynTerm UnifySig W) :
    AllowableOutput unifyPrimSpec M ρ (initTableau (unifySpec outVar)) u ↔
      AllowableOutput unifyPrimSpec M ρ
        {assertionRow unifyInitAssertFormula none,
          goalRow (unifyInitGoalFormula outVar) (some (.var outVar))} u := by
  have horph : outVar ∉ (unifyInitAssertFormula : SynFormula UnifySig W).freeVars := by
    dsimp only [unifyInitAssertFormula, SynFormula.freeVars]
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hx⟩
    exact (forall_fin1
      (P := fun j ↦ outVar ∉
        (vec1 (SynTerm.const UnifyConst.envParam : SynTerm UnifySig W) j).freeVars)
      (fun h ↦ h) i) hx
  have hsing : ∀ r : TableauRow UnifySig W, ({r} : Tableau UnifySig W) = insert r ∅ :=
    fun r ↦ Set.ext fun y ↦ ⟨Or.inl, fun h ↦ h.elim id False.elim⟩
  change AllowableOutput unifyPrimSpec M ρ
      {goalRow (.impF unifyInitAssertFormula (unifyInitGoalFormula outVar))
        (some (.var outVar))} u ↔ _
  rw [hsing, impSplit_allowableOutput, orphanedAssertion_allowableOutput _ M ρ _ horph, ← hsing]

/-- Correctness of the split initial tableau `{idem(θ₀), mgiu(θ₀, e₁, e₂, Θ) | Θ}` in every
interpretation. -/
theorem unifyInitialSplit_isCorrectInModel.{uM} {W : Type*} (outVar : W)
    (M : Interp.{0, 0, 0, uM} UnifySig) :
    IsCorrectInModel unifyPrimSpec (unifySpec outVar) M
      {assertionRow unifyInitAssertFormula none,
        goalRow (unifyInitGoalFormula outVar) (some (.var outVar))} :=
  (isCorrectInModel_iff_of_allowableOutput_iff
    (unifyInitialSplit_allowableOutput outVar M)).mp
    (initTableau_isCorrectInModel unifyPrimSpec (unifySpec outVar) M)

/-- Well-founded inductive assertion formula
`⟨Θ₀', E₁', E₂'⟩ ≺_U ⟨θ₀, e₁, e₂⟩ ⇒ (idem(Θ₀') ⇒ mgiu(Θ₀', E₁', E₂', unify(Θ₀', E₁', E₂')))`
over variables `vΘ, v₁, v₂ : W`. -/
def unifyIndHypFormula {W : Type*} (vΘ v₁ v₂ : W) : SynFormula UnifySig W :=
  .impF
    (.rel .uRelR (vec6 (.var vΘ) (.var v₁) (.var v₂)
      (.const .envParam) (.const .exprParam1) (.const .exprParam2)))
    (.impF
      (.rel .isIdemR (vec1 (.var vΘ)))
      (.rel .mgiuR (vec4 (.var vΘ) (.var v₁) (.var v₂)
        (.func .unifyCallF (vec3 (.var vΘ) (.var v₁) (.var v₂))))))

/-- Soundness of the unification induction hypothesis in `unifyInterp`: whenever `unifyRec`
satisfies `UnifyIO` on all triples strictly smaller than `(θ₀, e₁, e₂)` under `uRel`,
`ModelsFormula` holds for `unifyIndHypFormula`, so adjoining it to `initTableau` preserves
`IsCorrectInModel`. -/
theorem unifyIndHyp_modelsFormula {C : Type u} {V : Type v} {W : Type*}
    (θ₀ : Subst C V) (e₁ e₂ : SExpr C V)
    (unifyRec : Subst C V → SExpr C V → SExpr C V → Subst C V)
    (hind : ∀ θ₀' e₁' e₂', uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) →
      UnifyIO θ₀' e₁' e₂' (unifyRec θ₀' e₁' e₂'))
    (vΘ v₁ v₂ : W) :
    ModelsFormula (unifyInterp θ₀ e₁ e₂ unifyRec) (unifyIndHypFormula vΘ v₁ v₂) :=
  fun ρ hlt hidem' ↦ hind (ρ vΘ).toSubst (ρ v₁).toExpr (ρ v₂).toExpr hlt hidem'

/-- Syntactic program term `unifyBodySynTerm` in `SynTerm UnifySig W` encoding the exact nested
conditional body of the extracted unification algorithm (`unify.tex`, lines 5904–5960). -/
def unifyBodySynTerm {W : Type*} : SynTerm UnifySig W :=
  let tθ₀ : SynTerm UnifySig W := .const .envParam
  let te₁ : SynTerm UnifySig W := .const .exprParam1
  let te₂ : SynTerm UnifySig W := .const .exprParam2
  let tfail : SynTerm UnifySig W := .const .failC
  let tleft (t : SynTerm UnifySig W) : SynTerm UnifySig W := .func .leftF (vec1 t)
  let tright (t : SynTerm UnifySig W) : SynTerm UnifySig W := .func .rightF (vec1 t)
  let tapply (e θ : SynTerm UnifySig W) : SynTerm UnifySig W := .func .applyF (vec2 e θ)
  let tcomp (θ₁ θ₂ : SynTerm UnifySig W) : SynTerm UnifySig W := .func .compF (vec2 θ₁ θ₂)
  let trepl (d e : SynTerm UnifySig W) : SynTerm UnifySig W := .func .replF (vec2 d e)
  let tcall (θ d e : SynTerm UnifySig W) : SynTerm UnifySig W := .func .unifyCallF (vec3 θ d e)
  .cond (.rel .isProperR (vec1 tθ₀))
    (.cond (.rel .occursProperlyR (vec2 te₁ te₂))
      tfail
      (.cond (.eqF te₁ te₂)
        tθ₀
        (.cond (.rel .isConstR (vec1 te₁))
          (.cond (.rel .isConstR (vec1 te₂))
            tfail
            (.cond (.rel .isVarR (vec1 te₂))
              (tcall tθ₀ te₂ te₁)
              tfail))
          (.cond (.rel .isVarR (vec1 te₁))
            (.cond (.rel .missesR (vec2 tθ₀ te₂))
              (.cond (.rel .missesR (vec2 tθ₀ te₁))
                (tcomp tθ₀ (trepl te₁ te₂))
                (tcall tθ₀ (tapply te₁ tθ₀) (tapply te₂ tθ₀)))
              (tcall tθ₀ (tapply te₁ tθ₀) (tapply te₂ tθ₀)))
            (.cond (.rel .isConstR (vec1 te₂))
              tfail
              (.cond (.rel .isVarR (vec1 te₂))
                (tcall tθ₀ te₂ te₁)
                (tcall (tcall tθ₀ (tleft te₁) (tleft te₂)) (tright te₁) (tright te₂))))))))
    tfail

/-- The synthesized program term `unifyBodySynTerm` is ground (contains no free variables). -/
theorem unifyBodySynTerm_isGround {W : Type*} :
    (unifyBodySynTerm : SynTerm UnifySig W).IsGround := by
  rw [SynTerm.isGround_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hc : ∀ c : UnifySig.Const, x ∉ (SynTerm.const c : SynTerm UnifySig W).freeVars :=
    fun _ h ↦ h
  have hf1 : ∀ {f : UnifySig.Func 1} {a : SynTerm UnifySig W},
      x ∉ a.freeVars → x ∉ (SynTerm.func f (vec1 a)).freeVars := by
    intro f a ha hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, h⟩
    exact forall_fin1 (P := fun j ↦ x ∉ (vec1 a j).freeVars) ha i h
  have hf2 : ∀ {f : UnifySig.Func 2} {a b : SynTerm UnifySig W},
      x ∉ a.freeVars → x ∉ b.freeVars → x ∉ (SynTerm.func f (vec2 a b)).freeVars := by
    intro f a b ha hb hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, h⟩
    exact forall_fin2 (P := fun j ↦ x ∉ (vec2 a b j).freeVars) ha hb i h
  have hf3 : ∀ {f : UnifySig.Func 3} {a b c : SynTerm UnifySig W},
      x ∉ a.freeVars → x ∉ b.freeVars → x ∉ c.freeVars →
      x ∉ (SynTerm.func f (vec3 a b c)).freeVars := by
    intro f a b c ha hb hc' hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, h⟩
    exact forall_fin3 (P := fun j ↦ x ∉ (vec3 a b c j).freeVars) ha hb hc' i h
  have hr1 : ∀ {r : UnifySig.Rel 1} {a : SynTerm UnifySig W},
      x ∉ a.freeVars → x ∉ (SynFormula.rel r (vec1 a)).freeVars := by
    intro r a ha hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, h⟩
    exact forall_fin1 (P := fun j ↦ x ∉ (vec1 a j).freeVars) ha i h
  have hr2 : ∀ {r : UnifySig.Rel 2} {a b : SynTerm UnifySig W},
      x ∉ a.freeVars → x ∉ b.freeVars → x ∉ (SynFormula.rel r (vec2 a b)).freeVars := by
    intro r a b ha hb hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, h⟩
    exact forall_fin2 (P := fun j ↦ x ∉ (vec2 a b j).freeVars) ha hb i h
  have hcond : ∀ {P : SynFormula UnifySig W} {a b : SynTerm UnifySig W},
      x ∉ P.freeVars → x ∉ a.freeVars → x ∉ b.freeVars →
      x ∉ (SynTerm.cond P a b).freeVars := fun hP ha hb hmem ↦
    hmem.elim (fun h ↦ h.elim hP ha) hb
  have heqF : ∀ {a b : SynTerm UnifySig W},
      x ∉ a.freeVars → x ∉ b.freeVars → x ∉ (SynFormula.eqF a b).freeVars :=
    fun ha hb hmem ↦ hmem.elim ha hb
  dsimp only [unifyBodySynTerm] at hx
  exact hcond (hr1 (hc _))
    (hcond (hr2 (hc _) (hc _)) (hc _)
      (hcond (heqF (hc _) (hc _)) (hc _)
        (hcond (hr1 (hc _))
          (hcond (hr1 (hc _)) (hc _)
            (hcond (hr1 (hc _)) (hf3 (hc _) (hc _) (hc _)) (hc _)))
          (hcond (hr1 (hc _))
            (hcond (hr2 (hc _) (hc _))
              (hcond (hr2 (hc _) (hc _))
                (hf2 (hc _) (hf2 (hc _) (hc _)))
                (hf3 (hc _) (hf2 (hc _) (hc _)) (hf2 (hc _) (hc _))))
              (hf3 (hc _) (hf2 (hc _) (hc _)) (hf2 (hc _) (hc _))))
            (hcond (hr1 (hc _)) (hc _)
              (hcond (hr1 (hc _)) (hf3 (hc _) (hc _) (hc _))
                (hf3 (hf3 (hc _) (hf1 (hc _)) (hf1 (hc _)))
                  (hf1 (hc _)) (hf1 (hc _)))))))))
    (hc _) hx

/-- Every symbol in the synthesized program term `unifyBodySynTerm` belongs to `unifyPrimSpec`
(zero non-primitive specification symbols occur in the synthesized code). -/
theorem unifyBodySynTerm_isPrimitive {W : Type*} :
    (unifyBodySynTerm : SynTerm UnifySig W).IsPrimitive unifyPrimSpec := by
  have hc : ∀ c : UnifySig.Const, (SynTerm.const c : SynTerm UnifySig W).IsPrimitive
      unifyPrimSpec := fun _ ↦ trivial
  have h1 : ∀ {f : UnifySig.Func 1} {a : SynTerm UnifySig W},
      f ∈ unifyPrimSpec.primFunc 1 → a.IsPrimitive unifyPrimSpec →
      (SynTerm.func f (vec1 a)).IsPrimitive unifyPrimSpec :=
    fun hf ha ↦ ⟨hf, forall_fin1 ha⟩
  have h2 : ∀ {f : UnifySig.Func 2} {a b : SynTerm UnifySig W},
      f ∈ unifyPrimSpec.primFunc 2 → a.IsPrimitive unifyPrimSpec →
      b.IsPrimitive unifyPrimSpec →
      (SynTerm.func f (vec2 a b)).IsPrimitive unifyPrimSpec :=
    fun hf ha hb ↦ ⟨hf, forall_fin2 ha hb⟩
  have h3 : ∀ {f : UnifySig.Func 3} {a b c : SynTerm UnifySig W},
      f ∈ unifyPrimSpec.primFunc 3 → a.IsPrimitive unifyPrimSpec →
      b.IsPrimitive unifyPrimSpec → c.IsPrimitive unifyPrimSpec →
      (SynTerm.func f (vec3 a b c)).IsPrimitive unifyPrimSpec :=
    fun hf ha hb hc' ↦ ⟨hf, forall_fin3 ha hb hc'⟩
  have hr1 : ∀ {r : UnifySig.Rel 1} {a : SynTerm UnifySig W},
      r ∈ unifyPrimSpec.primRel 1 → a.IsPrimitive unifyPrimSpec →
      (SynFormula.rel r (vec1 a)).IsPrimitive unifyPrimSpec :=
    fun hr ha ↦ ⟨hr, forall_fin1 ha⟩
  have hr2 : ∀ {r : UnifySig.Rel 2} {a b : SynTerm UnifySig W},
      r ∈ unifyPrimSpec.primRel 2 → a.IsPrimitive unifyPrimSpec →
      b.IsPrimitive unifyPrimSpec →
      (SynFormula.rel r (vec2 a b)).IsPrimitive unifyPrimSpec :=
    fun hr ha hb ↦ ⟨hr, forall_fin2 ha hb⟩
  have hm_prop : UnifyRel.isProperR ∈ unifyPrimSpec.primRel 1 := Or.inr (Or.inl rfl)
  have hm_const : UnifyRel.isConstR ∈ unifyPrimSpec.primRel 1 :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hm_var : UnifyRel.isVarR ∈ unifyPrimSpec.primRel 1 :=
    Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hm_occ : UnifyRel.occursProperlyR ∈ unifyPrimSpec.primRel 2 := Or.inl rfl
  have hm_miss : UnifyRel.missesR ∈ unifyPrimSpec.primRel 2 := Or.inr rfl
  have hm_left : UnifyFunc.leftF ∈ unifyPrimSpec.primFunc 1 := Or.inl rfl
  have hm_right : UnifyFunc.rightF ∈ unifyPrimSpec.primFunc 1 := Or.inr rfl
  have hm_app : UnifyFunc.applyF ∈ unifyPrimSpec.primFunc 2 := Or.inl rfl
  have hm_comp : UnifyFunc.compF ∈ unifyPrimSpec.primFunc 2 := Or.inr (Or.inl rfl)
  have hm_repl : UnifyFunc.replF ∈ unifyPrimSpec.primFunc 2 := Or.inr (Or.inr rfl)
  have hm_call : UnifyFunc.unifyCallF ∈ unifyPrimSpec.primFunc 3 := rfl
  dsimp only [unifyBodySynTerm]
  refine ⟨hr1 hm_prop (hc _), ?_, hc _⟩
  refine ⟨hr2 hm_occ (hc _) (hc _), hc _, ?_⟩
  refine ⟨⟨trivial, hc _, hc _⟩, hc _, ?_⟩
  refine ⟨hr1 hm_const (hc _), ?_, ?_⟩
  · refine ⟨hr1 hm_const (hc _), hc _, ?_⟩
    exact ⟨hr1 hm_var (hc _), h3 hm_call (hc _) (hc _) (hc _), hc _⟩
  · refine ⟨hr1 hm_var (hc _), ?_, ?_⟩
    · have happ : (SynTerm.func .unifyCallF
          (vec3 (.const .envParam) (.func .applyF (vec2 (.const .exprParam1) (.const .envParam)))
            (.func .applyF (vec2 (.const .exprParam2) (.const .envParam)))) :
          SynTerm UnifySig W).IsPrimitive unifyPrimSpec :=
        h3 hm_call (hc _) (h2 hm_app (hc _) (hc _)) (h2 hm_app (hc _) (hc _))
      refine ⟨hr2 hm_miss (hc _) (hc _), ?_, happ⟩
      exact ⟨hr2 hm_miss (hc _) (hc _), h2 hm_comp (hc _) (h2 hm_repl (hc _) (hc _)), happ⟩
    · refine ⟨hr1 hm_const (hc _), hc _, ?_⟩
      refine ⟨hr1 hm_var (hc _), h3 hm_call (hc _) (hc _) (hc _), ?_⟩
      exact h3 hm_call (h3 hm_call (hc _) (h1 hm_left (hc _)) (h1 hm_left (hc _)))
        (h1 hm_right (hc _)) (h1 hm_right (hc _))

/-- Step functional `unifyStepFun` corresponding directly to evaluating `unifyBodySynTerm` against
a candidate recursive function `unifyRec`. -/
noncomputable def unifyStepFun {C : Type u} {V : Type v}
    (θ₀ : Subst C V) (e₁ e₂ : SExpr C V)
    (unifyRec : Subst C V → SExpr C V → SExpr C V → Subst C V) : Subst C V := by
  classical
  exact
    if θ₀.IsProper then
      if e₁.OccursProperly e₂ then
        .fail
      else if e₁ = e₂ then
        θ₀
      else if e₁.IsConst then
        if e₂.IsConst then
          .fail
        else if e₂.IsVar then
          unifyRec θ₀ e₂ e₁
        else
          .fail
      else if e₁.IsVar then
        if θ₀.Misses e₂ then
          if θ₀.Misses e₁ then
            θ₀.comp (Subst.replacement e₁ e₂)
          else
            unifyRec θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
        else
          unifyRec θ₀ (e₁.apply θ₀) (e₂.apply θ₀)
      else
        if e₂.IsConst then
          .fail
        else if e₂.IsVar then
          unifyRec θ₀ e₂ e₁
        else
          unifyRec (unifyRec θ₀ e₁.left e₂.left) e₁.right e₂.right
    else
      .fail

/-- Evaluating the syntactic conditional term `unifyBodySynTerm` in `unifyInterp` produces
`UnifyVal.subst (unifyStepFun θ₀ e₁ e₂ unifyRec)`. -/
theorem eval_unifyBodySynTerm {C : Type u} {V : Type v} {W : Type*}
    (θ₀ : Subst C V) (e₁ e₂ : SExpr C V)
    (unifyRec : Subst C V → SExpr C V → SExpr C V → Subst C V)
    (ρ : W → (unifyInterp θ₀ e₁ e₂ unifyRec).Carrier) :
    (unifyInterp θ₀ e₁ e₂ unifyRec).eval ρ unifyBodySynTerm =
      .subst (unifyStepFun θ₀ e₁ e₂ unifyRec) := by
  classical
  let M := unifyInterp θ₀ e₁ e₂ unifyRec
  have h_prop : M.Holds ρ (.rel .isProperR (vec1 (.const .envParam))) ↔ θ₀.IsProper := by
    rw [M.holds_rel]; rfl
  have h_occ : M.Holds ρ (.rel .occursProperlyR (vec2 (.const .exprParam1) (.const .exprParam2))) ↔
      e₁.OccursProperly e₂ := by
    rw [M.holds_rel]; rfl
  have h_eq : M.Holds ρ (.eqF (.const .exprParam1) (.const .exprParam2)) ↔ e₁ = e₂ := by
    rw [M.holds_eqF]; exact ⟨fun h ↦ by injection h, congrArg UnifyVal.expr⟩
  have h_c1 : M.Holds ρ (.rel .isConstR (vec1 (.const .exprParam1))) ↔ e₁.IsConst := by
    rw [M.holds_rel]; rfl
  have h_c2 : M.Holds ρ (.rel .isConstR (vec1 (.const .exprParam2))) ↔ e₂.IsConst := by
    rw [M.holds_rel]; rfl
  have h_v1 : M.Holds ρ (.rel .isVarR (vec1 (.const .exprParam1))) ↔ e₁.IsVar := by
    rw [M.holds_rel]; rfl
  have h_v2 : M.Holds ρ (.rel .isVarR (vec1 (.const .exprParam2))) ↔ e₂.IsVar := by
    rw [M.holds_rel]; rfl
  have h_m1 : M.Holds ρ (.rel .missesR (vec2 (.const .envParam) (.const .exprParam1))) ↔
      θ₀.Misses e₁ := by
    rw [M.holds_rel]; rfl
  have h_m2 : M.Holds ρ (.rel .missesR (vec2 (.const .envParam) (.const .exprParam2))) ↔
      θ₀.Misses e₂ := by
    rw [M.holds_rel]; rfl
  change M.eval ρ unifyBodySynTerm = .subst (unifyStepFun θ₀ e₁ e₂ unifyRec)
  unfold unifyBodySynTerm unifyStepFun
  simp only [Interp.eval_cond, h_prop, h_occ, h_eq, h_c1, h_c2, h_v1, h_v2, h_m1, h_m2]
  split_ifs <;> rfl

/-- Step soundness of `unifyStepFun`: if `unifyRec` satisfies `UnifyIO` on every `uRel`-smaller
triple, then `unifyStepFun θ₀ e₁ e₂ unifyRec` satisfies `UnifyIO θ₀ e₁ e₂`. -/
theorem unifyStepFun_unifyIO {C : Type u} {V : Type v}
    (θ₀ : Subst C V) (e₁ e₂ : SExpr C V)
    (unifyRec : Subst C V → SExpr C V → SExpr C V → Subst C V)
    (hind : ∀ θ₀' e₁' e₂', uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) →
      UnifyIO θ₀' e₁' e₂' (unifyRec θ₀' e₁' e₂')) :
    UnifyIO θ₀ e₁ e₂ (unifyStepFun θ₀ e₁ e₂ unifyRec) := by
  classical
  intro hidem
  unfold unifyStepFun
  split_ifs with hprop hocc heq hc₁ hc₂ hv₂ hv₁ hm₂ hm₁ hc₂' hv₂'
  · exact mgiu_fail_of_occursProperly hocc
  · exact mgiu_self_of_isIdempotent_of_eq hidem heq
  · exact mgiu_fail_of_isConst_of_isConst_of_ne hc₁ hc₂ heq
  · exact (hind θ₀ e₂ e₁ (uRel_swap_of_isConst_of_isVar hc₁ hv₂) hidem).symm
  · have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
    exact mgiu_fail_of_isConst_of_not_isAtom hc₁ hna₂
  · exact mgiu_comp_replacement_of_isVar hidem hv₁ hocc hm₁ hm₂
  · exact mgiu_apply_iff.mpr
      (hind θ₀ (e₁.apply θ₀) (e₂.apply θ₀) (uRel_apply_of_not_misses_left hprop hidem hm₁) hidem)
  · exact mgiu_apply_iff.mpr
      (hind θ₀ (e₁.apply θ₀) (e₂.apply θ₀) (uRel_apply_of_not_misses_right hprop hidem hm₂) hidem)
  · have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
    exact mgiu_fail_of_not_isAtom_of_isConst hna₁ hc₂'
  · have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
    exact (hind θ₀ e₂ e₁ (uRel_swap_of_not_isAtom_of_isVar hna₁ hv₂') hidem).symm
  · have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
    have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂' hv₂'
    have hl : Mgiu θ₀ e₁.left e₂.left (unifyRec θ₀ e₁.left e₂.left) :=
      hind θ₀ e₁.left e₂.left (uRel_left_of_not_isAtom hna₁ hna₂) hidem
    have hr : Mgiu (unifyRec θ₀ e₁.left e₂.left) e₁.right e₂.right
        (unifyRec (unifyRec θ₀ e₁.left e₂.left) e₁.right e₂.right) :=
      hind (unifyRec θ₀ e₁.left e₂.left) e₁.right e₂.right
        (uRel_right_of_mgiu_left hna₁ hna₂ hl) hl.isIdempotent
    exact mgiu_of_not_isAtom_of_left_of_right hna₁ hna₂ hl hr
  · exact mgiu_fail_of_not_isProper hprop

/-- Deductive-tableau inductive step theorem: adjoining the final goal row
`goalRow .trueF (some unifyBodySynTerm)` to the initial tableau with `unifyIndHypFormula` preserves
`IsCorrectInModel` in `unifyInterp`, and extracting `unifyBodySynTerm` via
`inductiveStep_of_finalRow` establishes `Q[θ₀, e₁, e₂, unifyBodySynTerm]`. -/
theorem unifyTableau_inductiveStep_holds {C : Type u} {V : Type v} {W : Type*}
    (outVar vΘ v₁ v₂ : W)
    (θ₀ : Subst C V) (e₁ e₂ : SExpr C V)
    (unifyRec : Subst C V → SExpr C V → SExpr C V → Subst C V)
    (hind : ∀ θ₀' e₁' e₂', uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) →
      UnifyIO θ₀' e₁' e₂' (unifyRec θ₀' e₁' e₂')) :
    let M := unifyInterp θ₀ e₁ e₂ unifyRec
    let baseTab := insert (assertionRow (unifyIndHypFormula vΘ v₁ v₂) none)
      (initTableau (unifySpec outVar))
    let finalTab := insert (goalRow .trueF (some unifyBodySynTerm)) baseTab
    IsCorrectInModel unifyPrimSpec (unifySpec outVar) M finalTab ∧
      ∀ ρ : W → M.Carrier,
        M.Holds ρ
          ((unifySpec outVar).ioCond.apply (TermSubst.single outVar unifyBodySynTerm)) := by
  intro M baseTab finalTab
  have hbase : IsCorrectInModel unifyPrimSpec (unifySpec outVar) M baseTab :=
    inductiveAssertion_preserves_isCorrectInModel unifyPrimSpec (unifySpec outVar) M
      (unifyIndHyp_modelsFormula θ₀ e₁ e₂ unifyRec hind vΘ v₁ v₂)
  have hbody_holds : ∀ ρ : W → M.Carrier,
      M.Holds ρ ((unifySpec outVar).ioCond.apply (TermSubst.single outVar unifyBodySynTerm)) := by
    intro ρ
    rw [M.holds_apply]
    dsimp only [unifySpec, unifyInitAssertFormula, unifyInitGoalFormula]
    simp only [Interp.holds_impF, Interp.holds_rel]
    dsimp only [M, unifyInterp, vec1, vec4, UnifyVal.toSubst_subst, UnifyVal.toExpr_expr]
    change θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂
      ((unifyInterp θ₀ e₁ e₂ unifyRec).eval ρ
        ((TermSubst.single outVar unifyBodySynTerm).toFun outVar)).toSubst
    rw [TermSubst.single_apply_self, eval_unifyBodySynTerm, UnifyVal.toSubst_subst]
    exact unifyStepFun_unifyIO θ₀ e₁ e₂ unifyRec hind
  have hfinal : IsCorrectInModel unifyPrimSpec (unifySpec outVar) M finalTab := by
    intro ρ u ⟨hprim, row, hmem, hallow⟩
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem_base
    · rcases (rowAllows_goalRow M ρ .trueF (some unifyBodySynTerm) u).mp hallow with ⟨θ, _, heval⟩
      dsimp only at heval
      have hground : unifyBodySynTerm.apply θ = unifyBodySynTerm := by
        refine (SynTerm.apply_congr_freeVars fun x hx ↦ ?_).trans
          (TermSubst.apply_empty_term _)
        rw [(SynTerm.isGround_iff unifyBodySynTerm).mp unifyBodySynTerm_isGround] at hx
        exact False.elim hx
      rw [hground] at heval
      have hspec_body := hbody_holds ρ
      dsimp only [unifySpec] at hspec_body ⊢
      rw [M.holds_apply] at hspec_body ⊢
      refine (M.holds_congr_freeVars ?_).mp hspec_body
      intro x hx
      have hxout : x = outVar := Set.mem_singleton_iff.mp ((unifySpec outVar).freeVars_subset hx)
      subst hxout
      simp [heval]
    · exact hbase ρ u ⟨hprim, row, hmem_base, hallow⟩
  exact ⟨hfinal, fun ρ ↦
    inductiveStep_of_finalRow hfinal (Set.mem_insert _ _) (Or.inl rfl)
      unifyBodySynTerm_isPrimitive ρ⟩

/-- End-to-end recursive synthesis via `DeductiveTableau.wellFounded_recursive_synthesis`:
applying `WellFounded.fix wellFounded_uRel` directly to the tableau-derived step functional
`unifyStepFun` yields a total program satisfying both its global fixed-point equation on all input
triples and `UnifyIO`, agreeing with `unify` on all idempotent environments. -/
theorem unify_synthesized_via_wellFounded_recursion {C : Type u} {V : Type v} :
    let step : ∀ a : Subst C V × SExpr C V × SExpr C V,
        (∀ x, uRel x a → Subst C V) → Subst C V :=
      fun a rec ↦ unifyStepFun a.1 a.2.1 a.2.2
        (fun θ₀' e₁' e₂' ↦ by
          classical
          exact if h : uRel (θ₀', e₁', e₂') a then rec (θ₀', e₁', e₂') h else .fail)
    let prog := recursiveProgram wellFounded_uRel step
    (∀ θ₀ e₁ e₂, prog (θ₀, e₁, e₂) =
      unifyStepFun θ₀ e₁ e₂
        (fun θ₀' e₁' e₂' ↦ by
          classical
          exact if uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) then prog (θ₀', e₁', e₂') else .fail)) ∧
      (∀ θ₀ e₁ e₂, UnifyIO θ₀ e₁ e₂ (prog (θ₀, e₁, e₂))) ∧
      (∀ {θ₀ : Subst C V}, θ₀.IsIdempotent → ∀ e₁ e₂,
        prog (θ₀, e₁, e₂) = unify θ₀ e₁ e₂) := by
  intro step prog
  have hsynth := wellFounded_recursive_synthesis wellFounded_uRel
    (fun p : Subst C V × SExpr C V × SExpr C V ↦ fun θ ↦ UnifyIO p.1 p.2.1 p.2.2 θ)
    step
    (fun a f ih ↦ by
      rcases a with ⟨θ₀, e₁, e₂⟩
      refine unifyStepFun_unifyIO θ₀ e₁ e₂ _ ?_
      intro θ₀' e₁' e₂' hlt
      classical
      rw [dite_eq_left hlt]
      exact ih (θ₀', e₁', e₂') hlt)
  refine ⟨fun θ₀ e₁ e₂ ↦ hsynth.1 (θ₀, e₁, e₂),
    fun θ₀ e₁ e₂ ↦ hsynth.2 (θ₀, e₁, e₂), ?_⟩
  have heq : ∀ p : Subst C V × SExpr C V × SExpr C V,
      p.1.IsIdempotent → prog p = unify p.1 p.2.1 p.2.2 := fun p ↦
    WellFounded.induction wellFounded_uRel p
      (C := fun q ↦ q.1.IsIdempotent → prog q = unify q.1 q.2.1 q.2.2)
      fun q ih hidem ↦ by
        classical
        rcases q with ⟨θ₀, e₁, e₂⟩
        dsimp only at hidem ⊢
        have hp_step : prog (θ₀, e₁, e₂) = step (θ₀, e₁, e₂) (fun x _ ↦ prog x) :=
          hsynth.1 (θ₀, e₁, e₂)
        rw [hp_step, unify_eq hidem e₁ e₂]
        dsimp only [step]
        have hfun_eq : (fun θ₀' e₁' e₂' ↦
            if h : uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) then prog (θ₀', e₁', e₂') else .fail) =
            (fun θ₀' e₁' e₂' ↦
              if uRel (θ₀', e₁', e₂') (θ₀, e₁, e₂) then prog (θ₀', e₁', e₂') else .fail) := by
          funext θ₀' e₁' e₂'
          split_ifs <;> rfl
        rw [hfun_eq]
        unfold unifyStepFun
        by_cases hprop : θ₀.IsProper <;> simp only [hprop, ↓reduceIte]
        by_cases hocc : e₁.OccursProperly e₂ <;> simp only [hocc, ↓reduceIte]
        by_cases heq_e : e₁ = e₂ <;> simp only [heq_e, ↓reduceIte]
        by_cases hc₁ : e₁.IsConst <;> simp only [hc₁, ↓reduceIte]
        · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceIte]
          by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceIte]
          have hlt := uRel_swap_of_isConst_of_isVar (θ₀ := θ₀) hc₁ hv₂
          rw [ite_eq_left hlt, ih (θ₀, e₂, e₁) hlt hidem]
        · by_cases hv₁ : e₁.IsVar <;> simp only [hv₁, ↓reduceIte]
          · by_cases hm₂ : θ₀.Misses e₂ <;> simp only [hm₂, ↓reduceIte]
            · by_cases hm₁ : θ₀.Misses e₁ <;> simp only [hm₁, ↓reduceIte]
              have hlt := uRel_apply_of_not_misses_left (e₂ := e₂) hprop hidem hm₁
              rw [ite_eq_left hlt, ih (θ₀, e₁.apply θ₀, e₂.apply θ₀) hlt hidem]
            · have hlt := uRel_apply_of_not_misses_right (e₁ := e₁) hprop hidem hm₂
              rw [ite_eq_left hlt, ih (θ₀, e₁.apply θ₀, e₂.apply θ₀) hlt hidem]
          · by_cases hc₂ : e₂.IsConst <;> simp only [hc₂, ↓reduceIte]
            by_cases hv₂ : e₂.IsVar <;> simp only [hv₂, ↓reduceIte]
            · have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
              have hlt := uRel_swap_of_not_isAtom_of_isVar (θ₀ := θ₀) hna₁ hv₂
              rw [ite_eq_left hlt, ih (θ₀, e₂, e₁) hlt hidem]
            · have hna₁ : ¬ e₁.IsAtom := fun ha₁ ↦ (SExpr.isAtom_iff.mp ha₁).elim hc₁ hv₁
              have hna₂ : ¬ e₂.IsAtom := fun ha₂ ↦ (SExpr.isAtom_iff.mp ha₂).elim hc₂ hv₂
              have hlt_l := uRel_left_of_not_isAtom (θ₀ := θ₀) hna₁ hna₂
              have heq_l : prog (θ₀, e₁.left, e₂.left) = unify θ₀ e₁.left e₂.left :=
                ih (θ₀, e₁.left, e₂.left) hlt_l hidem
              have hmgiu_l : Mgiu θ₀ e₁.left e₂.left (unify θ₀ e₁.left e₂.left) :=
                unify_mgiu hidem e₁.left e₂.left
              have hlt_r := uRel_right_of_mgiu_left hna₁ hna₂ hmgiu_l
              rw [ite_eq_left hlt_l, heq_l, ite_eq_left hlt_r,
                ih (unify θ₀ e₁.left e₂.left, e₁.right, e₂.right) hlt_r hmgiu_l.isIdempotent]
  exact fun {θ₀} hidem e₁ e₂ ↦ heq (θ₀, e₁, e₂) hidem

end DeductiveTableauBridge

end Papers.arxiv_2508_11136
