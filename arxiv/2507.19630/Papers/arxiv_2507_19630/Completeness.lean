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

public import Papers.arxiv_2507_19630.LinearUnification
public import Papers.arxiv_2507_19630.Narrowing

import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Weak Completeness of Quantitative Narrowing and `BQNarrow`

This module formalizes Section 5 of *Graded Quantitative Narrowing* (`arXiv:2507.19630`,
`main.tex:898-1066`): weak completeness of ordinary quantitative narrowing for right-linear TRSs
and linear terms (`lem:weak:completeness`), the open conjecture on basic narrowing for confluent
balanced right-linear TRSs (`main.tex:1005-1008`), lifting basic narrowing derivations over `R'`
to `BQNarrow` (`cor:basic:narrowing:to:calculus`), weak completeness of `BQNarrow` for
convertibility (`cor:weak:completeness:qnarrow:rewriting`), and weak completeness of `BQNarrow`
for graded equational theories over totally ordered Lawverean quantales
(`cor:weak:completeness:qnarrow:theory`).

## Main definitions

* `BasicNarrowingCompletenessConjecture`: the paper's open conjecture (`main.tex:1005-1008`).

## Main results

* `narrowing_weak_completeness` and `narrowing_weak_completeness_star`: Theorem
  `lem:weak:completeness` (`main.tex:951-993`).
* `basicNarrowing_ext_to_bqNarrow`: Theorem `cor:basic:narrowing:to:calculus`
  (`main.tex:1018-1036`).
* `bqNarrow_weak_completeness_convertible`: Corollary `cor:weak:completeness:qnarrow:rewriting`
  (`main.tex:1039-1048`).
* `bqNarrow_weak_completeness_gradedEq`: Corollary `cor:weak:completeness:qnarrow:theory`
  (`main.tex:1050-1058`).
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe u v w u'

/-! ### Weak Completeness of Ordinary Quantitative Narrowing (`lem:weak:completeness`) -/

section WeakCompleteness

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Theorem `lem:weak:completeness` (`main.tex:951-993`): if `R` is a right-linear TRS over an
integral (in particular Lawverean) quantale, `t` is linear, and `t τ →*_{R, ε} s`, then there
exists a standardized-apart quantitative narrowing derivation `t ⇝*_{R, σ, δ} s'` with `ε ≤ δ`
and `s' ≦ s`. -/
theorem narrowing_weak_completeness [IsIntegralQuantale Ω] [DecidableEq V] [Infinite V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (hrl : IsRightLinear R) {t s : S.lang.Term V} {τ : Subst S.lang V} {ε : Ω}
    (hlin : IsLinear t) (hrew : RewriteStar S R (t.subst τ) ε s) :
    ∃ (σ : Subst S.lang V) (δ : Ω) (s' : S.lang.Term V)
      (D : NarrowDerivation S R t σ δ s'),
      IsStandardizedApart D ∧ ε ≤ δ ∧ TermLe s' s := by
  have hgen : ∀ (n : ℕ) (t : S.lang.Term V) (τ : Subst S.lang V) (ε : Ω) (used : Finset V),
      IsLinear t →
      t.varFinset ⊆ used →
      QRel.pow (RewriteStep S R) n (t.subst τ) ε s →
      ∃ (σ : Subst S.lang V) (δ : Ω) (s' : S.lang.Term V)
        (D : NarrowDerivation S R t σ δ s'),
        IsStandardizedApartFrom used D ∧ ε ≤ δ ∧ TermLe s' s := by
    intro n
    induction n with
    | zero =>
      intro t τ ε used _ _ h0
      rcases QRel.pow_zero_iff.mp h0 with ⟨hs, rfl⟩
      exact ⟨Subst.id, 1, t, NarrowDerivation.nil t, isStandardizedApartFrom_nil, le_refl 1,
        termLe_iff.mpr ⟨τ, hs⟩⟩
    | succ k ih =>
      intro t τ ε used hlt hused hk
      rcases QRel.pow_succ_iff.mp hk with ⟨t₁, ε₁, ε₂, hstep, hrest, rfl⟩
      rcases rewriteStep_iff.mp hstep with ⟨l, r, p, ζ, ρ, hsub, hrule, rfl, rfl⟩
      by_cases hp_nv : p ∈ nvposFinset t
      · -- Combined cases (1) and (3): `p ∈ nvpos(t)`.
        have hp_pos : p ∈ posFinset t := nvposFinset_subset_posFinset t hp_nv
        rcases subtermAt_eq_some_of_mem_posFinset hp_pos with ⟨u, hu⟩
        have hu_eq : u.subst τ = l.subst ρ := by
          have h1 := subtermAt_subst τ hp_pos
          rw [hu, hsub, Option.map_some, Option.some.injEq] at h1
          exact h1.symm
        rcases Subst.exists_fresh_renaming l.varFinset (used ∪ τ.supportVars ∪ ρ.supportVars) with
          ⟨e, hfin, hdisj_img⟩
        let η : Subst S.lang V := Subst.ofPerm e hfin
        have hη_ren : η.IsRenaming := Subst.isRenaming_ofPerm e hfin
        rcases Subst.isRenaming_inv hη_ren with ⟨η_inv, _, hη_inv_r, hη_inv_l⟩
        let l' : S.lang.Term V := l.subst η
        let r' : S.lang.Term V := r.subst η
        have hl'_vars : l'.varFinset = l.varFinset.image e := by
          change (l.subst (Subst.ofPerm e hfin)).varFinset = _
          rw [Subst.subst_ofPerm, varFinset_relabel]
        have hr'_sub_l' : r'.varFinset ⊆ l'.varFinset := by
          change (r.subst η).varFinset ⊆ (l.subst η).varFinset
          rw [varFinset_subst, varFinset_subst]
          exact Finset.biUnion_subset_biUnion_of_subset_left _ (R.vars_rhs_subset _ _ _ hrule)
        have hdisj_used : Disjoint used l'.varFinset := by
          rw [hl'_vars]
          exact (hdisj_img.symm).mono_left
            (Finset.subset_union_left.trans Finset.subset_union_left)
        have hdisj_tl' : Disjoint t.varFinset l'.varFinset := hdisj_used.mono_left hused
        have hdisj_tr' : Disjoint t.varFinset r'.varFinset := hdisj_tl'.mono_right hr'_sub_l'
        have hu_sub_t : u.varFinset ⊆ t.varFinset := varFinset_subtermAt_subset hu
        have hdisj_ul' : Disjoint u.varFinset l'.varFinset := hdisj_tl'.mono_left hu_sub_t
        let ρ' : Subst S.lang V := η_inv.comp ρ
        have hl'_ρ' : l'.subst ρ' = l.subst ρ := by
          change (l.subst η).subst (η_inv.comp ρ) = l.subst ρ
          rw [← Subst.subst_comp, ← Subst.comp_assoc, hη_inv_r, Subst.id_comp]
        have hr'_ρ' : r'.subst ρ' = r.subst ρ := by
          change (r.subst η).subst (η_inv.comp ρ) = r.subst ρ
          rw [← Subst.subst_comp, ← Subst.comp_assoc, hη_inv_r, Subst.id_comp]
        classical
        let θ : Subst S.lang V :=
          { toFun := fun x ↦ if x ∈ l'.varFinset then ρ' x else τ x
            finite_dom := (l'.varFinset.finite_toSet.union τ.finite_dom).subset fun x hx ↦ by
              simp only [Set.mem_ofPred_eq, ne_eq] at hx
              by_cases hxl : x ∈ l'.varFinset
              · exact Or.inl hxl
              · right
                simp only [hxl, ↓reduceIte] at hx
                exact hx }
        have hθ_on_l' : ∀ w : S.lang.Term V,
            w.varFinset ⊆ l'.varFinset → w.subst θ = w.subst ρ' := by
          intro w hw
          apply subst_congr
          intro x hx
          change (if x ∈ l'.varFinset then ρ' x else τ x) = ρ' x
          simp only [hw hx, ↓reduceIte]
        have hθ_on_t : ∀ w : S.lang.Term V,
            w.varFinset ⊆ t.varFinset → w.subst θ = w.subst τ := by
          intro w hw
          apply subst_congr
          intro x hx
          have hnot : x ∉ l'.varFinset := Finset.disjoint_left.mp hdisj_tl' (hw hx)
          change (if x ∈ l'.varFinset then ρ' x else τ x) = τ x
          simp only [hnot, ↓reduceIte]
        have hθ_unif : u.subst θ = l'.subst θ := by
          rw [hθ_on_t u hu_sub_t, hθ_on_l' l' (Finset.Subset.refl _), hl'_ρ', hu_eq]
        have hlin_u : IsLinear u := isLinear_subtermAt hlt hu
        rcases exists_linear_mgu u l' hlin_u hdisj_ul' ⟨θ, hθ_unif⟩ with
          ⟨φ, hidφ, hmguφ, hsuppφ, hlin_l', hdisj_l'⟩
        have hlin_r' : IsLinear r' := by
          change IsLinear (r.subst (Subst.ofPerm e hfin))
          rw [Subst.subst_ofPerm]
          exact isLinear_relabel_of_injOn (isRightLinear_iff.mp hrl _ _ _ hrule)
            (e.injective.injOn)
        have hlin_next : IsLinear ((replaceAt t p r').subst φ) :=
          mgu_replaceAt_isLinear hlt hlin_r' hu hr'_sub_l' hdisj_tl' hsuppφ hlin_l' hdisj_l'
        have hφθ : φ.comp θ = θ :=
          isMGU_idempotent_comp_unifier hidφ (isPairMGU_iff_isMGU.mp hmguφ)
            (unifies_iff.mpr fun q hq ↦ by rcases List.mem_singleton.mp hq with rfl; exact hθ_unif)
        have ht₁_eq : replaceAt (t.subst τ) p (r.subst ρ) =
            ((replaceAt t p r').subst φ).subst θ := by
          rw [← Subst.subst_comp, hφθ, subst_replaceAt θ hp_pos,
            hθ_on_t t (Finset.Subset.refl _), hθ_on_l' r' hr'_sub_l', hr'_ρ']
        let step : NarrowStepData S R t :=
          { l := l
            r := r
            ruleDeg := ζ
            hrule := hrule
            ρ := η
            hren := hη_ren
            hdisj_l := hdisj_tl'
            hdisj_r := hdisj_tr'
            p := p
            hp := hp_nv
            sub := u
            hsub := hu
            σ := φ
            hmgu := hmguφ }
        have hdeg_eq : step.degree = posGrade S p (t.subst τ) ζ := by
          rw [NarrowStepData.degree_eq]
          exact congrFun (congrArg DFunLike.coe (posGrade_subst S τ hp_pos).symm) ζ
        have htarget_vars : step.target.varFinset ⊆ used ∪ l'.varFinset ∪ φ.supportVars := by
          intro x hx
          rw [NarrowStepData.target_eq] at hx
          rw [varFinset_subst, Finset.mem_biUnion] at hx
          rcases hx with ⟨y, hy, hxy⟩
          by_cases hyd : y ∈ φ.dom
          · exact Finset.mem_union_right _
              (φ.ranVars_subset_supportVars ((φ.mem_ranVars_iff x).mpr ⟨y, hyd, hxy⟩))
          · rw [Subst.mem_dom_iff, not_not] at hyd
            rw [hyd] at hxy
            simp only [Term.varFinset, Finset.mem_singleton] at hxy
            subst hxy
            rcases (mem_varFinset_iff_exists_subtermAt _ _).mp hy with ⟨q, hq⟩
            by_cases hpq : p <+: q
            · rcases hpq with ⟨q', rfl⟩
              rw [subtermAt_append (subtermAt_replaceAt_self hp_pos)] at hq
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (hr'_sub_l' ((mem_varFinset_iff_exists_subtermAt r' x).mpr ⟨q', hq⟩)))
            · have hqp : ¬ q <+: p := by
                intro hqpref
                rcases hqpref with ⟨q', hqq'⟩
                cases q' with
                | nil =>
                  rw [List.append_nil] at hqq'
                  rw [← hqq'] at hpq
                  exact hpq (List.prefix_refl q)
                | cons j r'' =>
                  have hbad := subtermAt_append hq (q := j :: r'')
                  rw [subtermAt_var_cons, hqq', subtermAt_replaceAt_self hp_pos] at hbad
                  cases hbad
              rw [subtermAt_replaceAt_of_not_prefix hpq hqp] at hq
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (hused ((mem_varFinset_iff_exists_subtermAt t x).mpr ⟨q, hq⟩)))
        rw [ht₁_eq] at hrest
        have hlin_target : IsLinear step.target := by
          rw [NarrowStepData.target_eq]; exact hlin_next
        have hrest' : QRel.pow (RewriteStep S R) k (step.target.subst θ) ε₂ s := by
          rw [NarrowStepData.target_eq]; exact hrest
        rcases ih step.target θ ε₂ (used ∪ l'.varFinset ∪ φ.supportVars)
            hlin_target htarget_vars hrest' with
          ⟨σ₂, δ₂, s', rest, hstd_rest, hle₂, hterm_le⟩
        refine ⟨step.σ.comp σ₂, step.degree * δ₂, s', NarrowDerivation.cons step rest,
          isStandardizedApartFrom_cons_iff.mpr ⟨hdisj_used, hstd_rest⟩, ?_, hterm_le⟩
        rw [← hdeg_eq]
        exact quantale_mul_le_mul_left step.degree hle₂
      · -- Combined cases (2) and (4): `p ∉ nvpos(t)`.
        have hp_pos_sub : p ∈ posFinset (t.subst τ) := mem_posFinset_of_subtermAt_eq_some hsub
        rcases posFinset_subst_split τ hp_pos_sub with
          hnv | ⟨q, p', y, _, hq_var, rfl, _⟩
        · exact absurd hnv hp_nv
        · let τ' : Subst S.lang V := τ.update y (replaceAt (τ y) p' (r.subst ρ))
          have ht₁_eq : replaceAt (t.subst τ) (q ++ p') (r.subst ρ) = t.subst τ' := by
            have hupd : t.subst τ' = replaceAt (t.subst τ) q (τ' y) :=
              isLinear_subst_update_var hlt hq_var fun z hzy ↦ Subst.update_apply_ne _ _ hzy
            have hrep_app : replaceAt (t.subst τ) (q ++ p') (r.subst ρ) =
                replaceAt (t.subst τ) q (replaceAt (τ y) p' (r.subst ρ)) := by
              have hsub_q : subtermAt (t.subst τ) q = some (τ y) := by
                rw [subtermAt_subst τ (mem_posFinset_of_subtermAt_eq_some hq_var),
                  hq_var, Option.map_some, Term.subst]
              exact replaceAt_append hsub_q
            rw [hrep_app, hupd, Subst.update_apply_self]
          rw [ht₁_eq] at hrest
          rcases ih t τ' ε₂ used hlt hused hrest with ⟨σ, δ, s', D, hstd, hle₂, hterm_le⟩
          refine ⟨σ, δ, s', D, hstd, ?_, hterm_le⟩
          exact (mul_le_right_of_integral _ ε₂).trans hle₂
  rcases rewriteStar_iff.mp hrew with ⟨n, hn⟩
  rcases hgen n t τ ε t.varFinset hlin (Finset.Subset.refl _) hn with
    ⟨σ, δ, s', D, hstd, hle, hterm⟩
  exact ⟨σ, δ, s', D, isStandardizedApart_iff.mpr hstd, hle, hterm⟩

/-- `NarrowStar` packaging of Theorem `lem:weak:completeness` (`main.tex:951-954`). -/
theorem narrowing_weak_completeness_star [IsIntegralQuantale Ω] [DecidableEq V] [Infinite V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (hrl : IsRightLinear R) {t s : S.lang.Term V} {τ : Subst S.lang V} {ε : Ω}
    (hlin : IsLinear t) (hrew : RewriteStar S R (t.subst τ) ε s) :
    ∃ (σ : Subst S.lang V) (δ : Ω) (s' : S.lang.Term V),
      NarrowStar S R t σ δ s' ∧ ε ≤ δ ∧ TermLe s' s := by
  rcases narrowing_weak_completeness hrl hlin hrew with ⟨σ, δ, s', D, _, hle, hterm⟩
  exact ⟨σ, δ, s', narrowStar_iff.mpr ⟨D⟩, hle, hterm⟩

/-- Open Conjecture (`main.tex:1005-1008`): for every confluent, balanced, right-linear TRS `R`
over a Lawverean quantale and every linear term `t`, every narrowing derivation `t ⇝*_{R, σ, ε} s`
admits a basic narrowing derivation with the same substitution `σ` and degree `ε`. -/
def BasicNarrowingCompletenessConjecture : Prop :=
  ∀ (Ω : Type u) [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω] [IsLawvereanQuantale Ω]
    (V : Type u') [DecidableEq V]
    (S : GradedSignature.{u, v, w} Ω) (R : GradedTRS S V),
    IsConfluent S R → IsBalancedRel S R.rules → IsRightLinear R →
    ∀ (t s : S.lang.Term V) (σ : Subst S.lang V) (ε : Ω),
      IsLinear t → NarrowStar S R t σ ε s →
      ∃ D : NarrowDerivation S R t σ ε s, IsBasic D

end WeakCompleteness

/-! ### From Basic Narrowing over `R'` to `BQNarrow` (`cor:basic:narrowing:to:calculus`) -/

section BasicNarrowingToCalculus

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

private theorem extRules_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {l r : (extLang S.lang).Term V} {ε : Ω} :
    extRules S R l ε r ↔
      (∃ l₀ r₀ : S.lang.Term V, l = embedTerm l₀ ∧ r = embedTerm r₀ ∧ R.rules l₀ ε r₀) ∨
      (∃ x : V, l = eqTerm (.var x) (.var x) ∧ ε = 1 ∧ r = trueTerm) := by
  constructor
  · intro h
    cases h with
    | of_rule hR => exact Or.inl ⟨_, _, rfl, rfl, hR⟩
    | eq_refl x => exact Or.inr ⟨x, rfl, rfl, rfl⟩
  · rintro (⟨l₀, r₀, rfl, rfl, hR⟩ | ⟨x, rfl, rfl, rfl⟩)
    · exact extRules.of_rule hR
    · exact extRules.eq_refl x

/-- No narrowing step of `extTRS S R` can apply to `trueTerm`. -/
private theorem extNarrowStep_trueTerm_false [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (step : NarrowStepData (extSig S) (extTRS S R) trueTerm) : False := by
  have hp_nil : step.p = [] := by
    cases hp0 : step.p with
    | nil => rfl
    | cons k q =>
      have hsub := step.hsub
      rw [hp0, subtermAt_trueTerm_cons] at hsub
      cases hsub
  have hsub := step.hsub
  rw [hp_nil, subtermAt_nil, Option.some.injEq] at hsub
  have hunif := (isPairMGU_iff.mp step.hmgu).1
  rw [← hsub, trueTerm_subst] at hunif
  rcases extRules_iff.mp (extTRS_rules_iff.mp step.hrule) with ⟨l₀, r₀, hl, _, hR⟩ | ⟨x, hl, _, _⟩
  · rw [hl, ← Subst.subst_comp] at hunif
    exact absurd hunif.symm (embedTerm_subst_ne_trueTerm (R.lhs_not_var l₀ _ r₀ hR) _)
  · rw [hl, eqTerm_subst, eqTerm_subst] at hunif
    exact eqTerm_ne_trueTerm _ _ hunif.symm

/-- Splitting a standardized-apart basic `extTRS`-narrowing derivation from `t =? s` to `true`
into an `embedTRS`-prefix reaching `u =? v` plus a single root `eq_refl` step. -/
private theorem split_ext_narrowing_aux [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {e endTerm : (extSig S).lang.Term V} {σ : Subst (extSig S).lang V} {ε : Ω}
    (D : NarrowDerivation (extSig S) (extTRS S R) e σ ε endTerm)
    (a b : S.lang.Term V) (B : Finset Position) (used : Finset V)
    (he : e = eqTerm (embedTerm a) (embedTerm b))
    (hend : endTerm = trueTerm)
    (hused : e.varFinset ⊆ used)
    (hbas : IsBasicFrom B D)
    (hstd : IsStandardizedApartFrom used D) :
    ∃ (u v : S.lang.Term V) (τ ρ : Subst (extLang S.lang) V) (x₀ : V)
      (D₀ : NarrowDerivation (extSig S) (embedTRS S R) (eqTerm (embedTerm a) (embedTerm b))
        τ ε (eqTerm (embedTerm u) (embedTerm v))),
      IsBasicFrom B D₀ ∧
      IsStandardizedApartFrom used D₀ ∧
      [] ∈ finalBasicPosFrom B D₀ ∧
      x₀ ∉ used ∧
      x₀ ∉ τ.supportVars ∧
      x₀ ∉ u.varFinset ∪ v.varFinset ∧
      IsPairMGU (eqTerm (embedTerm u) (embedTerm v)) (eqTerm (.var x₀) (.var x₀)) ρ ∧
      σ = τ.comp ρ := by
  induction D generalizing a b B used with
  | nil e₀ =>
    subst hend
    exact absurd he.symm (eqTerm_ne_trueTerm (embedTerm a) (embedTerm b))
  | @cons e₀ endTerm₀ σ₂ ε₂ step rest ih =>
    subst he
    subst hend
    rcases isBasicFrom_cons_iff.mp hbas with ⟨hpB, hbas_rest⟩
    rcases isStandardizedApartFrom_cons_iff.mp hstd with ⟨hdisj_used, hstd_rest⟩
    rcases extRules_iff.mp (extTRS_rules_iff.mp step.hrule) with
      ⟨l₀, r₀, hl_eq, hr_eq, hR⟩ | ⟨x, hl_eq, hdeg1, hr_eq⟩
    · -- Case `of_rule`: step is inside `a` or `b`, never at root `[]`.
      have hp_ne_nil : step.p ≠ [] := by
        intro hnil
        have hsub := step.hsub
        rw [hnil, subtermAt_nil, Option.some.injEq] at hsub
        have hunif := (isPairMGU_iff.mp step.hmgu).1
        rw [← hsub, eqTerm_subst, hl_eq, ← Subst.subst_comp] at hunif
        exact absurd hunif.symm
          (embedTerm_subst_ne_eqTerm (R.lhs_not_var l₀ _ r₀ hR) _ _ _)
      rcases Subst.isRenaming_iff.mp step.hren with ⟨e_perm, he_perm⟩
      have hfin : {z : V | e_perm z ≠ z}.Finite := by
        refine step.ρ.finite_dom.subset fun z hz ↦ ?_
        simp only [Set.mem_ofPred_eq, ne_eq] at hz ⊢
        change step.ρ z ≠ .var z
        rw [he_perm z]
        intro hvar; exact hz (Term.var.inj hvar)
      let ρ₀ : Subst S.lang V := Subst.ofPerm e_perm hfin
      have hl_emb : step.l.subst step.ρ = embedTerm (l₀.subst ρ₀) := by
        rw [hl_eq, embedTerm_subst]
        exact subst_congr fun z _ ↦ by
          rw [he_perm z, embedSubst_apply, Subst.ofPerm_apply, embedTerm_var]
      have hr_emb : step.r.subst step.ρ = embedTerm (r₀.subst ρ₀) := by
        rw [hr_eq, embedTerm_subst]
        exact subst_congr fun z _ ↦ by
          rw [he_perm z, embedSubst_apply, Subst.ofPerm_apply, embedTerm_var]
      have hsub_emb : ∃ sub₀ : S.lang.Term V, step.sub = embedTerm sub₀ := by
        have hsub := step.hsub
        cases hp0 : step.p with
        | nil => exact absurd hp0 hp_ne_nil
        | cons idx q =>
          rw [hp0] at hsub
          cases idx with
          | zero =>
            rw [subtermAt_eqTerm_left, embedTerm_subtermAt] at hsub
            cases haq : subtermAt a q with
            | none => rw [haq, Option.map_none] at hsub; cases hsub
            | some u₀ => rw [haq, Option.map_some, Option.some.injEq] at hsub; exact ⟨u₀, hsub.symm⟩
          | succ idx' =>
            cases idx' with
            | zero =>
              rw [subtermAt_eqTerm_right, embedTerm_subtermAt] at hsub
              cases hbq : subtermAt b q with
              | none => rw [hbq, Option.map_none] at hsub; cases hsub
              | some u₀ =>
                rw [hbq, Option.map_some, Option.some.injEq] at hsub
                exact ⟨u₀, hsub.symm⟩
            | succ m =>
              rw [subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub; cases hsub
      rcases hsub_emb with ⟨sub₀, hsub₀⟩
      have hσ_emb : ∀ z : V, ∃ w : S.lang.Term V, step.σ z = embedTerm w := by
        refine mgu_embedded_range (C := [(step.sub, step.l.subst step.ρ)]) ?_
          (isPairMGU_iff_isMGU.mp step.hmgu)
        intro pair hpair
        rcases List.mem_singleton.mp hpair with rfl
        exact ⟨⟨sub₀, hsub₀⟩, ⟨l₀.subst ρ₀, hl_emb⟩⟩
      classical
      let σ₀ : Subst S.lang V :=
        { toFun := fun z ↦ (hσ_emb z).choose
          finite_dom := step.σ.finite_dom.subset fun z hz ↦ by
            simp only [Set.mem_ofPred_eq, ne_eq] at hz ⊢
            intro hvar
            change step.σ z = .var z at hvar
            apply hz
            exact embedTerm_injective
              ((hσ_emb z).choose_spec.symm.trans (hvar.trans (embedTerm_var z).symm)) }
      have hσ_eq : step.σ = embedSubst σ₀ := by
        ext z; change step.σ z = embedSubst σ₀ z; rw [embedSubst_apply]
        exact (hσ_emb z).choose_spec
      have htarget_eq : ∃ a₁ b₁ : S.lang.Term V,
          step.target = eqTerm (embedTerm a₁) (embedTerm b₁) := by
        rw [NarrowStepData.target_eq, hr_emb, hσ_eq]
        cases hp0 : step.p with
        | nil => exact absurd hp0 hp_ne_nil
        | cons idx q =>
          cases idx with
          | zero =>
            refine ⟨(replaceAt a q (r₀.subst ρ₀)).subst σ₀, b.subst σ₀, ?_⟩
            rw [replaceAt_eqTerm_left, eqTerm_subst, ← embedTerm_replaceAt,
              ← embedTerm_subst, ← embedTerm_subst]
          | succ idx' =>
            cases idx' with
            | zero =>
              refine ⟨a.subst σ₀, (replaceAt b q (r₀.subst ρ₀)).subst σ₀, ?_⟩
              rw [replaceAt_eqTerm_right, eqTerm_subst, ← embedTerm_replaceAt,
                ← embedTerm_subst, ← embedTerm_subst]
            | succ m =>
              have hsub := step.hsub
              rw [hp0, subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub
              cases hsub
      rcases htarget_eq with ⟨a₁, b₁, htarget_ab⟩
      have htarget_vars : step.target.varFinset ⊆
          used ∪ (step.l.subst step.ρ).varFinset ∪ step.σ.supportVars := by
        intro z hz
        rw [NarrowStepData.target_eq] at hz
        rw [varFinset_subst, Finset.mem_biUnion] at hz
        rcases hz with ⟨y, hy, hzy⟩
        by_cases hyd : y ∈ step.σ.dom
        · exact Finset.mem_union_right _
            (step.σ.ranVars_subset_supportVars ((step.σ.mem_ranVars_iff z).mpr ⟨y, hyd, hzy⟩))
        · rw [Subst.mem_dom_iff, not_not] at hyd
          rw [hyd] at hzy
          simp only [Term.varFinset, Finset.mem_singleton] at hzy
          subst hzy
          have hp_pos : step.p ∈ posFinset _ := nvposFinset_subset_posFinset _ step.hp
          rcases (mem_varFinset_iff_exists_subtermAt _ _).mp hy with ⟨q, hq⟩
          by_cases hpq : step.p <+: q
          · rcases hpq with ⟨q', rfl⟩
            rw [subtermAt_append (subtermAt_replaceAt_self hp_pos)] at hq
            have hzr : z ∈ (step.r.subst step.ρ).varFinset :=
              (mem_varFinset_iff_exists_subtermAt _ _).mpr ⟨q', hq⟩
            have hsub_lr : (step.r.subst step.ρ).varFinset ⊆ (step.l.subst step.ρ).varFinset := by
              rw [hr_emb, hl_emb, embedTerm_varFinset, embedTerm_varFinset,
                varFinset_subst, varFinset_subst]
              exact Finset.biUnion_subset_biUnion_of_subset_left _ (R.vars_rhs_subset _ _ _ hR)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsub_lr hzr))
          · have hqp : ¬ q <+: step.p := by
              intro hqpref
              rcases hqpref with ⟨q', hqq'⟩
              cases q' with
              | nil =>
                rw [List.append_nil] at hqq'
                rw [← hqq'] at hpq
                exact hpq (List.prefix_refl q)
              | cons j r'' =>
                have hbad := subtermAt_append hq (q := j :: r'')
                rw [subtermAt_var_cons, hqq', subtermAt_replaceAt_self hp_pos] at hbad
                cases hbad
            rw [subtermAt_replaceAt_of_not_prefix hpq hqp] at hq
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (hused ((mem_varFinset_iff_exists_subtermAt _ z).mpr ⟨q, hq⟩)))
      rcases ih a₁ b₁ (basicStep B step.p (step.r.subst step.ρ))
          (used ∪ (step.l.subst step.ρ).varFinset ∪ step.σ.supportVars)
          htarget_ab rfl htarget_vars hbas_rest hstd_rest with
        ⟨u, v, τ_rest, ρ_fin, x₀, D_rest, hbas₀, hstd₀, hroot₀, hx₀_used', hx₀_τ, hx₀_uv,
         hmgu_fin, hσ_rest⟩
      let step₀ : NarrowStepData (extSig S) (embedTRS S R) (eqTerm (embedTerm a) (embedTerm b)) :=
        { l := step.l
          r := step.r
          ruleDeg := step.ruleDeg
          hrule := embedTRS_rules_iff.mpr (embedRules_iff.mpr ⟨l₀, r₀, hl_eq, hr_eq, hR⟩)
          ρ := step.ρ
          hren := step.hren
          hdisj_l := step.hdisj_l
          hdisj_r := step.hdisj_r
          p := step.p
          hp := step.hp
          sub := step.sub
          hsub := step.hsub
          σ := step.σ
          hmgu := step.hmgu }
      have hstep₀_target : step₀.target = eqTerm (embedTerm a₁) (embedTerm b₁) := by
        rw [NarrowStepData.target_eq]
        have h1 : (replaceAt (eqTerm (embedTerm a) (embedTerm b)) step.p
            (step.r.subst step.ρ)).subst step.σ = step.target := by
          rw [NarrowStepData.target_eq]
        exact h1.trans htarget_ab
      have hstep₀_deg : step₀.degree = step.degree := by
        rw [NarrowStepData.degree_eq, NarrowStepData.degree_eq]
      have hcast_t : ∀ {t₁ t₂ : (extSig S).lang.Term V} (ht : t₁ = t₂)
          (D' : NarrowDerivation (extSig S) (embedTRS S R) t₂ τ_rest ε₂
            (eqTerm (embedTerm u) (embedTerm v))),
          IsBasicFrom (basicStep B step₀.p (step₀.r.subst step₀.ρ)) D' →
          IsStandardizedApartFrom
            (used ∪ (step₀.l.subst step₀.ρ).varFinset ∪ step₀.σ.supportVars) D' →
          [] ∈ finalBasicPosFrom (basicStep B step₀.p (step₀.r.subst step₀.ρ)) D' →
          IsBasicFrom (basicStep B step₀.p (step₀.r.subst step₀.ρ)) (ht ▸ D') ∧
          IsStandardizedApartFrom
            (used ∪ (step₀.l.subst step₀.ρ).varFinset ∪ step₀.σ.supportVars) (ht ▸ D') ∧
          [] ∈ finalBasicPosFrom (basicStep B step₀.p (step₀.r.subst step₀.ρ)) (ht ▸ D') := by
        rintro t₁ _ rfl D' h1 h2 h3; exact ⟨h1, h2, h3⟩
      rcases hcast_t hstep₀_target D_rest hbas₀ hstd₀ hroot₀ with
        ⟨hbas_rest', hstd_rest', hroot_rest'⟩
      have hx₀_used : x₀ ∉ used := fun h ↦ hx₀_used'
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hx₀_stepσ : x₀ ∉ step.σ.supportVars := fun h ↦ hx₀_used' (Finset.mem_union_right _ h)
      have hx₀_comp : x₀ ∉ (step.σ.comp τ_rest).supportVars := fun h ↦ by
        rcases Finset.mem_union.mp (Subst.supportVars_comp_subset step.σ τ_rest h) with h1 | h2
        · exact hx₀_stepσ h1
        · exact hx₀_τ h2
      have hcast_deg : ∀ {d₁ d₂ : Ω} (hd : d₁ = d₂)
          (D' : NarrowDerivation (extSig S) (embedTRS S R) (eqTerm (embedTerm a) (embedTerm b))
            (step.σ.comp τ_rest) d₁ (eqTerm (embedTerm u) (embedTerm v))),
          IsBasicFrom B D' → IsStandardizedApartFrom used D' → [] ∈ finalBasicPosFrom B D' →
          IsBasicFrom B (hd ▸ D') ∧ IsStandardizedApartFrom used (hd ▸ D') ∧
            [] ∈ finalBasicPosFrom B (hd ▸ D') := by
        rintro d₁ _ rfl D' h1 h2 h3; exact ⟨h1, h2, h3⟩
      have hdeg_mul : step₀.degree * ε₂ = step.degree * ε₂ := congrArg (· * ε₂) hstep₀_deg
      rcases hcast_deg hdeg_mul (NarrowDerivation.cons step₀ (hstep₀_target ▸ D_rest))
          (isBasicFrom_cons_iff.mpr ⟨hpB, hbas_rest'⟩)
          (isStandardizedApartFrom_cons_iff.mpr ⟨hdisj_used, hstd_rest'⟩)
          (by rw [finalBasicPosFrom_cons]; exact hroot_rest') with
        ⟨hbas_fin, hstd_fin, hroot_fin⟩
      exact ⟨u, v, step.σ.comp τ_rest, ρ_fin, x₀,
        hdeg_mul ▸ NarrowDerivation.cons step₀ (hstep₀_target ▸ D_rest),
        hbas_fin, hstd_fin, hroot_fin, hx₀_used, hx₀_comp, hx₀_uv, hmgu_fin,
        by rw [hσ_rest, Subst.comp_assoc]⟩
    · -- Case `eq_refl`: step MUST be at root `[]`, and `rest` MUST be `.nil`.
      have hp_nil : step.p = [] := by
        cases hp0 : step.p with
        | nil => rfl
        | cons idx q =>
          exfalso
          have hnv : idx :: q ∈ nvposFinset (eqTerm (embedTerm a) (embedTerm b)) :=
            hp0 ▸ step.hp
          have hsub := step.hsub
          rw [hp0] at hsub
          have hunif := (isPairMGU_iff.mp step.hmgu).1
          rw [hl_eq, eqTerm_subst, eqTerm_subst] at hunif
          cases idx with
          | zero =>
            rw [subtermAt_eqTerm_left, embedTerm_subtermAt] at hsub
            cases haq : subtermAt a q with
            | none => rw [haq, Option.map_none] at hsub; cases hsub
            | some u₀ =>
              rw [haq, Option.map_some, Option.some.injEq] at hsub
              rcases (mem_nvposFinset_iff _ _).mp hnv with ⟨m, f, ts, hfn⟩
              rw [subtermAt_eqTerm_left, embedTerm_subtermAt, haq, Option.map_some,
                Option.some.injEq] at hfn
              have hnv_u₀ : isVar u₀ = false := by
                cases hu0 : u₀ with
                | var z => rw [hu0, embedTerm_var] at hfn; cases hfn
                | func _ _ => rfl
              rw [← hsub] at hunif
              exact embedTerm_subst_ne_eqTerm hnv_u₀ _ _ _ hunif
          | succ idx' =>
            cases idx' with
            | zero =>
              rw [subtermAt_eqTerm_right, embedTerm_subtermAt] at hsub
              cases hbq : subtermAt b q with
              | none => rw [hbq, Option.map_none] at hsub; cases hsub
              | some u₀ =>
                rw [hbq, Option.map_some, Option.some.injEq] at hsub
                rcases (mem_nvposFinset_iff _ _).mp hnv with ⟨m, f, ts, hfn⟩
                rw [subtermAt_eqTerm_right, embedTerm_subtermAt, hbq, Option.map_some,
                  Option.some.injEq] at hfn
                have hnv_u₀ : isVar u₀ = false := by
                  cases hu0 : u₀ with
                  | var z => rw [hu0, embedTerm_var] at hfn; cases hfn
                  | func _ _ => rfl
                rw [← hsub] at hunif
                exact embedTerm_subst_ne_eqTerm hnv_u₀ _ _ _ hunif
            | succ m =>
              rw [subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub; cases hsub
      have hroot_B : [] ∈ B := hp_nil ▸ hpB
      have hstep_deg : step.degree = 1 := by
        rw [NarrowStepData.degree_eq, hp_nil, hdeg1, posGrade_nil, CBE.id_apply]
      have hstep_target : step.target = trueTerm := by
        rw [NarrowStepData.target_eq, hp_nil, hr_eq, replaceAt_nil, trueTerm_subst, trueTerm_subst]
      have hrest_nil : ∀ {t' u' : (extSig S).lang.Term V} {σ₃ : Subst (extSig S).lang V}
          {ε₃ : Ω} (R' : NarrowDerivation (extSig S) (extTRS S R) t' σ₃ ε₃ u'),
          t' = trueTerm → σ₃ = Subst.id ∧ ε₃ = 1 := by
        intro t' u' σ₃ ε₃ R' ht'
        cases R' with
        | nil _ => exact ⟨rfl, rfl⟩
        | cons step₂ _ =>
          subst ht'
          exact (extNarrowStep_trueTerm_false step₂).elim
      rcases hrest_nil rest hstep_target with ⟨hσ_rest, hε_rest⟩
      rcases Subst.isRenaming_iff.mp step.hren with ⟨e_perm, he_perm⟩
      let x₀ : V := e_perm x
      have hl_x₀ : step.l.subst step.ρ = eqTerm (.var x₀) (.var x₀) := by
        rw [hl_eq, eqTerm_subst, Term.subst, he_perm x]
      have hl_vars : (step.l.subst step.ρ).varFinset = {x₀} := by
        rw [hl_x₀, eqTerm_varFinset, Term.varFinset, Finset.union_idempotent]
      have hx₀_used : x₀ ∉ used := by
        rw [hl_vars, Finset.disjoint_singleton_right] at hdisj_used
        exact hdisj_used
      have hx₀_uv : x₀ ∉ a.varFinset ∪ b.varFinset := by
        intro hmem
        apply hx₀_used
        apply hused
        rw [eqTerm_varFinset, embedTerm_varFinset, embedTerm_varFinset]
        exact hmem
      have hsub_eq : step.sub = eqTerm (embedTerm a) (embedTerm b) := by
        have h1 := step.hsub
        rw [hp_nil, subtermAt_nil, Option.some.injEq] at h1
        exact h1.symm
      have hmgu_eq : IsPairMGU (eqTerm (embedTerm a) (embedTerm b))
          (eqTerm (.var x₀) (.var x₀)) step.σ := by
        have h := step.hmgu
        rw [hsub_eq, hl_x₀] at h
        exact h
      have hε_tot : (1 : Ω) = step.degree * ε₂ := by rw [hstep_deg, hε_rest, mul_one]
      have hcast_one : ∀ {d₁ d₂ : Ω} (hd : d₁ = d₂)
          (D' : NarrowDerivation (extSig S) (embedTRS S R) (eqTerm (embedTerm a) (embedTerm b))
            Subst.id d₁ (eqTerm (embedTerm a) (embedTerm b))),
          IsBasicFrom B D' → IsStandardizedApartFrom used D' → [] ∈ finalBasicPosFrom B D' →
          IsBasicFrom B (hd ▸ D') ∧ IsStandardizedApartFrom used (hd ▸ D') ∧
            [] ∈ finalBasicPosFrom B (hd ▸ D') := by
        rintro d₁ _ rfl D' h1 h2 h3; exact ⟨h1, h2, h3⟩
      rcases hcast_one hε_tot
          (NarrowDerivation.nil (S := extSig S) (R := embedTRS S R)
            (eqTerm (embedTerm a) (embedTerm b)))
          isBasicFrom_nil isStandardizedApartFrom_nil
          (by rw [finalBasicPosFrom_nil]; exact hroot_B) with
        ⟨hbas_fin, hstd_fin, hroot_fin⟩
      exact ⟨a, b, Subst.id, step.σ, x₀,
        hε_tot ▸ NarrowDerivation.nil (S := extSig S) (R := embedTRS S R)
          (eqTerm (embedTerm a) (embedTerm b)),
        hbas_fin, hstd_fin, hroot_fin, hx₀_used,
        by rw [Subst.supportVars_id]; exact Finset.notMem_empty x₀,
        hx₀_uv, hmgu_eq, by rw [hσ_rest, Subst.comp_id, Subst.id_comp]⟩

/-- Theorem `cor:basic:narrowing:to:calculus` (`main.tex:1018-1036`): if `t, s ∈ T(ℱ, V)` and
there is a standardized-apart basic narrowing derivation `t =? s ⇝*_{R', σ, ε} true`, then
`BQNarrow` (w.r.t. `R`) admits a derivation `t =? s; ∅; Id; 1 ⟹*_ε true; ∅; σ'; ε` such that
`σ` and `σ'` agree on all variables of `t` and `s`. -/
theorem basicNarrowing_ext_to_bqNarrow [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst (extLang S.lang) V} {ε : Ω}
    (D : NarrowDerivation (extSig S) (extTRS S R)
      (eqTerm (embedTerm t) (embedTerm s)) σ ε trueTerm)
    (hbas : IsBasic D) (hstd : IsStandardizedApart D) :
    ∃ σ' : Subst (extLang S.lang) V,
      BQNarrowStar S R (.state (eqTerm (embedTerm t) (embedTerm s)) [] Subst.id 1) ε
        (.state trueTerm [] σ' ε) ∧
      ∀ x ∈ t.varFinset ∪ s.varFinset, σ x = σ' x := by
  rcases split_ext_narrowing_aux D t s (nvposFinset (eqTerm (embedTerm t) (embedTerm s)))
      (eqTerm (embedTerm t) (embedTerm s)).varFinset rfl rfl (Finset.Subset.refl _)
      (isBasic_iff.mp hbas) (isStandardizedApart_iff.mp hstd) with
    ⟨u, v, τ, ρ, x₀, D₀, hbas₀, hstd₀, hroot₀, hx₀_ts, hx₀_τ, hx₀_uv, hmgu_fin, hσ_eq⟩
  rcases basicNarrowing_to_bqNarrow D₀ (isBasic_iff.mpr hbas₀) (isStandardizedApart_iff.mpr hstd₀)
    with ⟨e', hbq₀, he'_subst, hfin₀⟩
  rw [finalBasicPos_eq] at hfin₀
  have hroot_e' : [] ∈ nvposFinset e' := hfin₀ ▸ hroot₀
  have he'_eq : ∃ u' v' : (extLang S.lang).Term V,
      e' = eqTerm u' v' ∧ u'.subst τ = embedTerm u ∧ v'.subst τ = embedTerm v := by
    have hnv : isVar e' = false := by
      cases e' with
      | var _ =>
        rw [nvposFinset_var] at hroot_e'
        exact absurd hroot_e' (Finset.notMem_empty [])
      | func _ _ => rfl
    exact subst_eq_eqTerm_of_nonvar hnv he'_subst
  rcases he'_eq with ⟨u', v', rfl, hu', hv'⟩
  let F : Finset V := (t.varFinset ∪ s.varFinset).biUnion fun a ↦ (τ a).varFinset
  have hx₀_F : x₀ ∉ F := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨a, ha_ts, hx₀_a⟩
    by_cases had : a ∈ τ.dom
    · exact hx₀_τ (τ.ranVars_subset_supportVars ((τ.mem_ranVars_iff x₀).mpr ⟨a, had, hx₀_a⟩))
    · rw [Subst.mem_dom_iff, not_not] at had
      rw [had] at hx₀_a
      simp only [Term.varFinset, Finset.mem_singleton] at hx₀_a
      subst hx₀_a
      apply hx₀_ts
      rw [eqTerm_varFinset, embedTerm_varFinset, embedTerm_varFinset]
      exact ha_ts
  have hx₀_uv' : x₀ ∉ (embedTerm u).varFinset ∪ (embedTerm v).varFinset := by
    rw [embedTerm_varFinset, embedTerm_varFinset]; exact hx₀_uv
  rcases exists_mgu_of_eqTerm_fresh_var hx₀_uv' hx₀_F hmgu_fin with ⟨ρ', hρ'_mgu, hρ'_agree⟩
  have hstep_con : BQNarrowStep S R (.state (eqTerm u' v') [] τ ε) 1
      (.state trueTerm [(u'.subst τ, v'.subst τ)] τ ε) := BQNarrowStep.con
  have hmgu_c : IsMGU [(u'.subst τ, v'.subst τ)] ρ' := by
    rw [hu', hv']
    exact isPairMGU_iff_isMGU.mp hρ'_mgu
  have hstep_su : BQNarrowStep S R (.state trueTerm [(u'.subst τ, v'.subst τ)] τ ε) 1
      (.state trueTerm [] (τ.comp ρ') ε) :=
    BQNarrowStep.su (List.cons_ne_nil _ _) hmgu_c
  have hbq_tail : BQNarrowStar S R (.state (eqTerm u' v') [] τ ε) 1
      (.state trueTerm [] (τ.comp ρ') ε) := by
    have h12 := bqNarrowStar_trans (bqNarrowStar_single hstep_con) (bqNarrowStar_single hstep_su)
    rwa [mul_one] at h12
  have hbq_all : BQNarrowStar S R
      (.state (eqTerm (embedTerm t) (embedTerm s)) [] Subst.id 1) ε
      (.state trueTerm [] (τ.comp ρ') ε) := by
    have h0 := bqNarrowStar_trans hbq₀ hbq_tail
    rwa [mul_one] at h0
  refine ⟨τ.comp ρ', hbq_all, fun a ha ↦ ?_⟩
  rw [hσ_eq, Subst.comp_apply, Subst.comp_apply]
  apply subst_congr
  intro b hb
  exact (hρ'_agree b (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)).symm

end BasicNarrowingToCalculus

/-! ### Weak Completeness of `BQNarrow` (`cor:weak:completeness:qnarrow:*`) -/

section BQNarrowCompleteness

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Any `extTRS` narrowing derivation starting from `eqTerm a b` or `trueTerm` ends in a
non-variable term. -/
private theorem extNarrowDerivation_nonvar [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {e s' : (extSig S).lang.Term V} {σ : Subst (extSig S).lang V} {ε : Ω}
    (D : NarrowDerivation (extSig S) (extTRS S R) e σ ε s')
    (hstart : (∃ a b, e = eqTerm a b) ∨ e = trueTerm) :
    isVar s' = false := by
  induction D with
  | nil _ =>
    rcases hstart with ⟨a, b, rfl⟩ | rfl
    · exact isVar_eqTerm a b
    · exact isVar_trueTerm
  | cons step rest ih =>
    rcases hstart with ⟨a, b, rfl⟩ | rfl
    · cases hp0 : step.p with
      | nil =>
        rcases extRules_iff.mp (extTRS_rules_iff.mp step.hrule) with
          ⟨l₀, r₀, hl, _, hR⟩ | ⟨_, _, _, hr⟩
        · exfalso
          have hsub := step.hsub
          rw [hp0, subtermAt_nil, Option.some.injEq] at hsub
          have hunif := (isPairMGU_iff.mp step.hmgu).1
          rw [← hsub, eqTerm_subst, hl, ← Subst.subst_comp] at hunif
          exact absurd hunif.symm
            (embedTerm_subst_ne_eqTerm (R.lhs_not_var l₀ _ r₀ hR) _ _ _)
        · have ht_true : step.target = trueTerm := by
            rw [NarrowStepData.target_eq, hp0, hr, replaceAt_nil, trueTerm_subst, trueTerm_subst]
          exact ih (Or.inr ht_true)
      | cons idx q =>
        cases idx with
        | zero =>
          have ht_eq : ∃ a' b', step.target = eqTerm a' b' := by
            rw [NarrowStepData.target_eq, hp0, replaceAt_eqTerm_left, eqTerm_subst]
            exact ⟨_, _, rfl⟩
          exact ih (Or.inl ht_eq)
        | succ idx' =>
          cases idx' with
          | zero =>
            have ht_eq : ∃ a' b', step.target = eqTerm a' b' := by
              rw [NarrowStepData.target_eq, hp0, replaceAt_eqTerm_right, eqTerm_subst]
              exact ⟨_, _, rfl⟩
            exact ih (Or.inl ht_eq)
          | succ m =>
            have hsub := step.hsub
            rw [hp0, subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub
            cases hsub
    · exact (extNarrowStep_trueTerm_false step).elim

/-- Corollary `cor:weak:completeness:qnarrow:rewriting` (`main.tex:1039-1048`): for a confluent,
right-ground TRS `R` and a linear problem `t =? s`, if `t τ ↔*_{R, ε} s τ`, then `BQNarrow`
admits a derivation `t =? s; ∅; Id; 1 ⟹*_δ true; ∅; σ; δ` with `ε ≤ δ`. -/
theorem bqNarrow_weak_completeness_convertible [IsIntegralQuantale Ω] [DecidableEq V] [Infinite V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (hconf : IsConfluent S R) (hrg : IsRightGround R)
    {t s : S.lang.Term V} {τ : Subst S.lang V} {ε : Ω}
    (hlin : IsLinear (eqTerm (embedTerm t) (embedTerm s)))
    (hconv : Convertible S R (t.subst τ) ε (s.subst τ)) :
    ∃ (σ : Subst (extLang S.lang) V) (δ : Ω),
      BQNarrowStar S R (.state (eqTerm (embedTerm t) (embedTerm s)) [] Subst.id 1) δ
        (.state trueTerm [] σ δ) ∧
      ε ≤ δ := by
  rcases quantitative_church_rosser hconf hconv with ⟨ζ, hεζ, hjoin⟩
  have hrew : RewriteStar (extSig S) (extTRS S R)
      ((eqTerm (embedTerm t) (embedTerm s)).subst (embedSubst τ)) ζ trueTerm := by
    rw [eqTerm_subst, ← embedTerm_subst, ← embedTerm_subst]
    exact joinable_iff_extRewriteStar_true.mp hjoin
  have hrg' : IsRightGround (extTRS S R) := isRightGround_extTRS hrg
  have hrl' : IsRightLinear (extTRS S R) := isRightLinear_of_isRightGround hrg'
  rcases narrowing_weak_completeness hrl' hlin hrew with
    ⟨σ₀, δ, s', D, hstd, hζδ, hterm_le⟩
  have hs'_eq : s' = trueTerm := by
    have hnv := extNarrowDerivation_nonvar D (Or.inl ⟨embedTerm t, embedTerm s, rfl⟩)
    rcases termLe_iff.mp hterm_le with ⟨χ, hχ⟩
    exact subst_eq_trueTerm_of_nonvar hnv hχ
  subst hs'_eq
  have hbas : IsBasic D := (isBasic_of_isLinear_of_isRightGround hlin hrg' D).1
  rcases basicNarrowing_ext_to_bqNarrow D hbas hstd with ⟨σ, hbq, _⟩
  exact ⟨σ, δ, hbq, hεζ.trans hζδ⟩

omit [CommMonoid Ω] [IsQuantale Ω] in
/-- On a totally ordered complete lattice, the join of any nonempty finite set belongs to the
set. -/
private theorem exists_mem_ge_sup'_of_total
    (htotal : ∀ a b : Ω, a ≤ b ∨ b ≤ a) (D : Finset Ω) (hD : D.Nonempty) :
    ∃ γ ∈ D, D.sup' hD id ≤ γ := by
  classical
  induction hD using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, by simp only [Finset.sup'_singleton, id_eq, le_refl]⟩
  | cons a s' ha hs' ih =>
    rcases ih with ⟨b, hb, hsup⟩
    rw [Finset.sup'_cons hs']
    rcases htotal a b with hab | hba
    · exact ⟨b, Finset.mem_cons_of_mem hb, sup_le hab hsup⟩
    · exact ⟨a, Finset.mem_cons_self a s', sup_le (le_refl a) (hsup.trans hba)⟩

/-- Corollary `cor:weak:completeness:qnarrow:theory` (`main.tex:1050-1058`): if `Ω` is a totally
ordered Lawverean (integral) quantale, `R` is confluent and right-ground, `t =? s` is linear, and
`ε ⊢ t τ =_R s τ`, then `BQNarrow` admits a derivation `t =? s; ∅; Id; 1 ⟹*_δ true; ∅; σ; δ`
with `ε ≤ δ`. -/
theorem bqNarrow_weak_completeness_gradedEq [IsIntegralQuantale Ω] [DecidableEq V] [Infinite V]
    (htotal : ∀ a b : Ω, a ≤ b ∨ b ≤ a)
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (hconf : IsConfluent S R) (hrg : IsRightGround R)
    {t s : S.lang.Term V} {τ : Subst S.lang V} {ε : Ω}
    (hlin : IsLinear (eqTerm (embedTerm t) (embedTerm s)))
    (heq : GradedEq S R.rules ε (t.subst τ) (s.subst τ)) :
    ∃ (σ : Subst (extLang S.lang) V) (δ : Ω),
      BQNarrowStar S R (.state (eqTerm (embedTerm t) (embedTerm s)) [] Subst.id 1) δ
        (.state trueTerm [] σ δ) ∧
      ε ≤ δ := by
  rcases gradedEq_imp_finset_convertible heq with ⟨D, hD, hle, hconv⟩
  rcases exists_mem_ge_sup'_of_total htotal D hD with ⟨γ, hγD, hsup⟩
  rcases bqNarrow_weak_completeness_convertible hconf hrg hlin (hconv γ hγD) with
    ⟨σ, δ, hbq, hγδ⟩
  exact ⟨σ, δ, hbq, (hle.trans hsup).trans hγδ⟩

end BQNarrowCompleteness

end Papers.arxiv_2507_19630
