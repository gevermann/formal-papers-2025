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

public import Papers.arxiv_2507_19630.Rewriting
public import Papers.arxiv_2507_19630.Unification

import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Graded Quantitative Narrowing, Basic Narrowing, and the `BQNarrow` Calculus

This module formalizes Section 4 of *Graded Quantitative Narrowing* (`arXiv:2507.19630`,
`main.tex:618-896`): the graded narrowing relation `NarrowStep` and explicit derivations
`NarrowDerivation` (`def:narrowing_alt`), basic narrowing positions and derivations (`IsBasic`),
Remark `rem:rightground:basic` (every narrowing derivation from a linear term in a right-ground
TRS is basic, proved for arbitrary MGUs), the `BQNarrow` calculus (Table 2), the idempotence
invariant of Remark `remark:idemp_substitutions`, the simulation of standardized-apart basic
narrowing by `BQNarrow` (`lem:narrowing:relation:to:calculus`), unification of accumulated
constraints (`lem:unifSetEquations`), and unconditional soundness of `BQNarrow`
(Theorem `main.tex:840` and Corollary `cor:soundness`).

## Main definitions

* `embedRules`, `embedTRS`: lifting a graded TRS `R` into the extended signature `ℱ'` without the
  `x =? x ↦ true` rule.
* `NarrowStepData`, `NarrowStep`, `NarrowDerivation`, `NarrowStar`: graded quantitative narrowing
  (`def:narrowing_alt`, `main.tex:621-641`).
* `basicStep`, `IsBasic`, `finalBasicPos`: basic narrowing positions and derivations
  (`main.tex:685-696`).
* `IsStandardizedApart`: step-wise variable freshness along a narrowing derivation.
* `BQConfig`, `BQNarrowStep`, `BQNarrowStar`, `BQNarrowPlus`: the `BQNarrow` calculus
  (`Table 2`, `main.tex:724-756`).
* `BQIdempInv`: idempotence and variable-disjointness invariant (`remark:idemp_substitutions`).

## Main results

* `isBasic_of_isLinear_of_isRightGround`: Remark `rem:rightground:basic` (`main.tex:699-718`).
* `bqNarrowStep_preserves_idempInv`: preservation of `BQIdempInv` under idempotent variable-bounded
  MGUs (`remark:idemp_substitutions`, `main.tex:759-765`).
* `basicNarrowing_to_bqNarrow`: `lem:narrowing:relation:to:calculus` (`main.tex:774-805`).
* `bqNarrow_unifSetEquations_factor` and `bqNarrow_unifSetEquations`: unconditional factorization
  and `lem:unifSetEquations` (`main.tex:813-838`).
* `bqNarrow_sound_ext`, `bqNarrow_sound`, `bqNarrow_sound_unifier`: Theorem `Soundness of BQNarrow`
  (`main.tex:840-892`) and Corollary `cor:soundness` (`main.tex:894-896`).
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe u v w u'

/-! ### Embedding `R` into `ℱ'` and Descending Back to `ℱ` -/

section EmbeddedTRS

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Rules of `R` embedded into the extended signature `ℱ'` (without `x =? x ↦ true`). -/
inductive embedRules (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (R : GradedTRS S V) :
    QRel Ω ((extLang S.lang).Term V) ((extLang S.lang).Term V) where
  | of_rule {l r : S.lang.Term V} {ε : Ω} (h : R.rules l ε r) :
      embedRules S R (embedTerm l) ε (embedTerm r)

theorem embedRules_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {l' r' : (extLang S.lang).Term V} {ε : Ω} :
    embedRules S R l' ε r' ↔
      ∃ l r : S.lang.Term V, l' = embedTerm l ∧ r' = embedTerm r ∧ R.rules l ε r := by
  constructor
  · rintro ⟨h⟩; exact ⟨_, _, rfl, rfl, h⟩
  · rintro ⟨l, r, rfl, rfl, h⟩; exact ⟨h⟩

/-- The TRS `R` viewed inside the extended graded signature `extSig S`. -/
def embedTRS (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (R : GradedTRS S V) : GradedTRS (extSig S) V where
  rules := embedRules S R
  lhs_not_var := by
    intro l ε r hr
    cases hr with
    | of_rule h => rw [isVar_embedTerm]; exact R.lhs_not_var _ _ _ h
  vars_rhs_subset := by
    intro l ε r hr
    cases hr with
    | of_rule h =>
      rw [embedTerm_varFinset, embedTerm_varFinset]
      exact R.vars_rhs_subset _ _ _ h

theorem embedTRS_rules_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {l r : (extLang S.lang).Term V} {ε : Ω} :
    (embedTRS S R).rules l ε r ↔ embedRules S R l ε r := Iff.rfl

theorem isRightLinear_embedTRS [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} (h : IsRightLinear R) : IsRightLinear (embedTRS S R) := by
  rw [isRightLinear_iff]
  intro l ε r hr
  cases hr with
  | of_rule hr' => exact (isLinear_embedTerm _).mpr (isRightLinear_iff.mp h _ _ _ hr')

theorem isRightGround_embedTRS [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} (h : IsRightGround R) : IsRightGround (embedTRS S R) := by
  rw [isRightGround_iff]
  intro l ε r hr
  cases hr with
  | of_rule hr' => exact (isGround_embedTerm _).mpr (isRightGround_iff.mp h _ _ _ hr')

/-- Projection of extended terms into `L.Term V`, mapping `true` and `=?` to a chosen variable
`x₀` while acting as the left inverse of `embedTerm`. -/
def projTerm {L : FirstOrder.Language.{v, w}} (x₀ : V) : (extLang L).Term V → L.Term V
  | .var x => .var x
  | .func (l := 0) none _ => .var x₀
  | .func (l := 0) (some f) ts => .func f (fun i ↦ projTerm x₀ (ts i))
  | .func (l := 1) f ts => .func f (fun i ↦ projTerm x₀ (ts i))
  | .func (l := 2) none _ => .var x₀
  | .func (l := 2) (some f) ts => .func f (fun i ↦ projTerm x₀ (ts i))
  | .func (l := _ + 3) f ts => .func f (fun i ↦ projTerm x₀ (ts i))

theorem projTerm_embedTerm {L : FirstOrder.Language.{v, w}} (x₀ : V) (t : L.Term V) :
    projTerm x₀ (embedTerm t) = t := by
  induction t with
  | var x => rw [embedTerm_var]; rfl
  | @func n f ts ih =>
    rw [embedTerm_func]
    match n with
    | 0 => change Term.func f _ = _; congr 1; funext i; exact ih i
    | 1 => change Term.func f _ = _; congr 1; funext i; exact ih i
    | 2 => change Term.func f _ = _; congr 1; funext i; exact ih i
    | _ + 3 => change Term.func f _ = _; congr 1; funext i; exact ih i

theorem projTerm_embedTerm_subst {L : FirstOrder.Language.{v, w}} (x₀ : V)
    (t : L.Term V) (σ : V → (extLang L).Term V) :
    projTerm x₀ ((embedTerm t).subst σ) = t.subst (fun y ↦ projTerm x₀ (σ y)) := by
  induction t with
  | var x => rw [embedTerm_var, Term.subst, Term.subst]
  | @func n f ts ih =>
    rw [embedTerm_func, Term.subst, Term.subst]
    match n with
    | 0 => change Term.func f _ = _; congr 1; funext i; exact ih i
    | 1 => change Term.func f _ = _; congr 1; funext i; exact ih i
    | 2 => change Term.func f _ = _; congr 1; funext i; exact ih i
    | _ + 3 => change Term.func f _ = _; congr 1; funext i; exact ih i

/-- Project a substitution over `extLang L` to one over `L`. -/
def projSubst {L : FirstOrder.Language.{v, w}} (x₀ : V) (σ : Subst (extLang L) V) :
    Subst L V where
  toFun y := projTerm x₀ (σ y)
  finite_dom := σ.finite_dom.subset fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq] at hy ⊢
    intro h
    change σ y = .var y at h
    apply hy
    rw [h]; rfl

theorem projSubst_apply {L : FirstOrder.Language.{v, w}} (x₀ : V)
    (σ : Subst (extLang L) V) (y : V) :
    projSubst x₀ σ y = projTerm x₀ (σ y) := by rfl

/-- If `u.subst χ` is an embedded `L`-term, then `u` itself is an embedded `L`-term. -/
theorem embedTerm_of_subst_eq_embedTerm {L : FirstOrder.Language.{v, w}}
    {u : (extLang L).Term V} {w : L.Term V} {χ : V → (extLang L).Term V}
    (h : u.subst χ = embedTerm w) :
    ∃ u₀ : L.Term V, u = embedTerm u₀ := by
  induction u generalizing w with
  | var x => exact ⟨.var x, (embedTerm_var x).symm⟩
  | @func n f ts ih =>
    match n, f with
    | 0, none =>
      exfalso
      have h0 := func_ext_zero_none_eq_trueTerm ts
      rw [h0, trueTerm_subst] at h
      exact trueTerm_ne_embedTerm w h
    | 2, none =>
      exfalso
      have h2 := func_ext_two_none_eq_eqTerm ts
      rw [h2, eqTerm_subst] at h
      exact eqTerm_ne_embedTerm _ _ w h
    | 0, some g =>
      cases w with
      | var _ => simp only [Term.subst, embedTerm_var] at h; cases h
      | @func m g' ws =>
        simp only [Term.subst, embedTerm_func] at h
        injection h with hnm _ _
        subst hnm
        exact ⟨.func g Fin.elim0, by rw [embedTerm_func]; congr 1; funext i; exact i.elim0⟩
    | 1, g =>
      cases w with
      | var _ => simp only [Term.subst, embedTerm_var] at h; cases h
      | @func m g' ws =>
        simp only [Term.subst, embedTerm_func] at h
        injection h with hnm hfg hts
        subst hnm
        have hfg' : g = (embedLHom L).onFunction g' := eq_of_heq hfg
        have hch : ∀ i : Fin 1, ∃ u₀, ts i = embedTerm u₀ :=
          fun i ↦ ih i (congrFun (eq_of_heq hts) i)
        classical
        refine ⟨.func g' (fun i ↦ (hch i).choose), ?_⟩
        rw [embedTerm_func, ← hfg']
        congr 1; funext i; exact (hch i).choose_spec
    | 2, some g =>
      cases w with
      | var _ => simp only [Term.subst, embedTerm_var] at h; cases h
      | @func m g' ws =>
        simp only [Term.subst, embedTerm_func] at h
        injection h with hnm _ hts
        subst hnm
        have hch : ∀ i : Fin 2, ∃ u₀, ts i = embedTerm u₀ :=
          fun i ↦ ih i (congrFun (eq_of_heq hts) i)
        classical
        exact ⟨.func g (fun i ↦ (hch i).choose), by
          rw [embedTerm_func]; congr 1; funext i; exact (hch i).choose_spec⟩
    | k + 3, g =>
      cases w with
      | var _ => simp only [Term.subst, embedTerm_var] at h; cases h
      | @func m g' ws =>
        simp only [Term.subst, embedTerm_func] at h
        injection h with hnm hfg hts
        subst hnm
        have hfg' : g = (embedLHom L).onFunction g' := eq_of_heq hfg
        have hch : ∀ i : Fin (k + 3), ∃ u₀, ts i = embedTerm u₀ :=
          fun i ↦ ih i (congrFun (eq_of_heq hts) i)
        classical
        refine ⟨.func g' (fun i ↦ (hch i).choose), ?_⟩
        rw [embedTerm_func, ← hfg']
        congr 1; funext i; exact (hch i).choose_spec

/-- Every MGU of an equation list consisting solely of embedded `L`-terms maps every variable to
an embedded `L`-term. -/
theorem mgu_embedded_range {L : FirstOrder.Language.{v, w}}
    {C : List ((extLang L).Term V × (extLang L).Term V)}
    (hemb : ∀ p ∈ C, (∃ a : L.Term V, p.1 = embedTerm a) ∧ (∃ b : L.Term V, p.2 = embedTerm b))
    {ρ : Subst (extLang L) V} (hρ : IsMGU C ρ) :
    ∀ x : V, ∃ w : L.Term V, ρ x = embedTerm w := by
  intro x
  let θ₀ : Subst L V := projSubst x ρ
  have hunif : Unifies C (embedSubst θ₀) := by
    rw [unifies_iff]
    intro p hp
    rcases hemb p hp with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [ha, hb, ← embedTerm_subst, ← embedTerm_subst]
    have hρp : (embedTerm a).subst ρ = (embedTerm b).subst ρ := by
      rw [← ha, ← hb]
      exact unifies_iff.mp (isMGU_iff.mp hρ).1 p hp
    have hproj := congrArg (projTerm x) hρp
    rw [projTerm_embedTerm_subst, projTerm_embedTerm_subst] at hproj
    exact congrArg embedTerm hproj
  rcases Subst.le_iff.mp ((isMGU_iff.mp hρ).2 (embedSubst θ₀) hunif) with ⟨χ, hχ⟩
  have hEq : (ρ x).subst χ = embedTerm (θ₀ x) := by
    rw [← Subst.comp_apply, hχ, embedSubst_apply]
  exact embedTerm_of_subst_eq_embedTerm hEq

/-- Factor any substitution whose values are embedded `L`-terms as `embedSubst σ₀`. -/
private theorem exists_embedSubst_of_range {L : FirstOrder.Language.{v, w}}
    {σ : Subst (extLang L) V} (hσ : ∀ x : V, ∃ w : L.Term V, σ x = embedTerm w) :
    ∃ σ₀ : Subst L V, σ = embedSubst σ₀ := by
  classical
  let σ₀ : Subst L V :=
    { toFun := fun x ↦ (hσ x).choose
      finite_dom := σ.finite_dom.subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq] at hx ⊢
        intro hvar
        change σ x = .var x at hvar
        apply hx
        exact embedTerm_injective
          ((hσ x).choose_spec.symm.trans (hvar.trans (embedTerm_var x).symm)) }
  refine ⟨σ₀, ?_⟩
  ext x
  change σ x = embedSubst σ₀ x
  rw [embedSubst_apply]
  exact (hσ x).choose_spec

/-- Projecting a single `embedTRS` rewrite step along `projTerm x₀` yields a derivable graded
equality in `R` (using integrality when the step occurs beneath a collapsed `true`/`=?` node). -/
private theorem embedRewriteStep_projTerm [IsIntegralQuantale Ω] [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (x₀ : V) {u v : (extLang S.lang).Term V} {ε : Ω}
    (h : RewriteStep (extSig S) (embedTRS S R) u ε v) :
    GradedEq S R.rules ε (projTerm x₀ u) (projTerm x₀ v) := by
  rcases rewriteStep_iff.mp h with ⟨l', r', p, ζ, σ, hsub, hrule, rfl, rfl⟩
  cases hrule with
  | @of_rule l r _ hR =>
    suffices hgen : ∀ (p : Position) (u : (extLang S.lang).Term V),
        subtermAt u p = some ((embedTerm l).subst σ) →
        GradedEq S R.rules (posGrade (extSig S) p u ζ)
          (projTerm x₀ u) (projTerm x₀ (replaceAt u p ((embedTerm r).subst σ))) from
      hgen p u hsub
    intro p
    induction p with
    | nil =>
      intro u hsub0
      rw [subtermAt_nil, Option.some.injEq] at hsub0
      subst hsub0
      rw [posGrade_nil, CBE.id_apply, replaceAt_nil,
        projTerm_embedTerm_subst, projTerm_embedTerm_subst]
      exact (GradedEq.ax hR).subst (projSubst x₀ σ)
    | cons i q ih =>
      intro u hsub1
      cases u with
      | var _ => rw [subtermAt_var_cons] at hsub1; cases hsub1
      | @func n f ts =>
        rw [subtermAt_func_cons] at hsub1
        split_ifs at hsub1 with hi
        rw [replaceAt_func_cons, posGrade_func_cons]
        simp only [hi, ↓reduceDIte, CBE.comp_apply]
        match n, f with
        | 0, none => exact absurd hi (Nat.not_lt_zero i)
        | 2, none =>
          exact GradedEq.ord (GradedEq.refl (.var x₀)) (le_one_of_integral _)
        | 0, some _ => exact absurd hi (Nat.not_lt_zero i)
        | 1, g =>
          have hih := ih (ts ⟨i, hi⟩) hsub1
          let εs : Fin 1 → Ω := fun j ↦
            if j.val = i then posGrade (extSig S) q (ts j) ζ else 1
          have hampl : GradedEq S R.rules (∏ j : Fin 1, S.sensitivity g j (εs j))
              (.func g fun j ↦ projTerm x₀ (ts j))
              (.func g fun j ↦ projTerm x₀
                (if j.val = i then replaceAt (ts j) q ((embedTerm r).subst σ) else ts j)) := by
            refine GradedEq.ampl g (εs := εs) fun j ↦ ?_
            dsimp only [εs]
            split_ifs with hji
            · have hj : j = ⟨i, hi⟩ := Fin.ext hji; subst hj; exact hih
            · exact GradedEq.refl _
          have hprod : (∏ j : Fin 1, S.sensitivity g j (εs j)) =
              S.sensitivity g ⟨i, hi⟩ (posGrade (extSig S) q (ts ⟨i, hi⟩) ζ) := by
            rw [Finset.prod_eq_single (a := (⟨i, hi⟩ : Fin 1))]
            · simp only [εs, ↓reduceIte]
            · intro j _ hne
              have hjne : j.val ≠ i := fun hv ↦ hne (Fin.ext hv)
              simp only [εs, hjne, ↓reduceIte, CBE.map_one]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rwa [hprod] at hampl
        | 2, some g =>
          have hih := ih (ts ⟨i, hi⟩) hsub1
          let εs : Fin 2 → Ω := fun j ↦
            if j.val = i then posGrade (extSig S) q (ts j) ζ else 1
          have hampl : GradedEq S R.rules (∏ j : Fin 2, S.sensitivity g j (εs j))
              (.func g fun j ↦ projTerm x₀ (ts j))
              (.func g fun j ↦ projTerm x₀
                (if j.val = i then replaceAt (ts j) q ((embedTerm r).subst σ) else ts j)) := by
            refine GradedEq.ampl g (εs := εs) fun j ↦ ?_
            dsimp only [εs]
            split_ifs with hji
            · have hj : j = ⟨i, hi⟩ := Fin.ext hji; subst hj; exact hih
            · exact GradedEq.refl _
          have hprod : (∏ j : Fin 2, S.sensitivity g j (εs j)) =
              S.sensitivity g ⟨i, hi⟩ (posGrade (extSig S) q (ts ⟨i, hi⟩) ζ) := by
            rw [Finset.prod_eq_single (a := (⟨i, hi⟩ : Fin 2))]
            · simp only [εs, ↓reduceIte]
            · intro j _ hne
              have hjne : j.val ≠ i := fun hv ↦ hne (Fin.ext hv)
              simp only [εs, hjne, ↓reduceIte, CBE.map_one]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rwa [hprod] at hampl
        | k + 3, g =>
          have hih := ih (ts ⟨i, hi⟩) hsub1
          let εs : Fin (k + 3) → Ω := fun j ↦
            if j.val = i then posGrade (extSig S) q (ts j) ζ else 1
          have hampl : GradedEq S R.rules (∏ j : Fin (k + 3), S.sensitivity g j (εs j))
              (.func g fun j ↦ projTerm x₀ (ts j))
              (.func g fun j ↦ projTerm x₀
                (if j.val = i then replaceAt (ts j) q ((embedTerm r).subst σ) else ts j)) := by
            refine GradedEq.ampl g (εs := εs) fun j ↦ ?_
            dsimp only [εs]
            split_ifs with hji
            · have hj : j = ⟨i, hi⟩ := Fin.ext hji; subst hj; exact hih
            · exact GradedEq.refl _
          have hprod : (∏ j : Fin (k + 3), S.sensitivity g j (εs j)) =
              S.sensitivity g ⟨i, hi⟩ (posGrade (extSig S) q (ts ⟨i, hi⟩) ζ) := by
            rw [Finset.prod_eq_single (a := (⟨i, hi⟩ : Fin (k + 3)))]
            · simp only [εs, ↓reduceIte]
            · intro j _ hne
              have hjne : j.val ≠ i := fun hv ↦ hne (Fin.ext hv)
              simp only [εs, hjne, ↓reduceIte, CBE.map_one]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rwa [hprod] at hampl

/-- Conservativity of `embedRules S R`: any graded equality derived between embedded `S`-terms
using only the rules of `R` is already derivable in `S` itself. -/
theorem gradedEq_embedRules_descend [IsIntegralQuantale Ω] [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {ε : Ω} {a b : S.lang.Term V}
    (h : GradedEq (extSig S) (embedRules S R) ε (embedTerm a) (embedTerm b)) :
    GradedEq S R.rules ε a b := by
  by_cases hV : Nonempty V
  · obtain ⟨x₀⟩ := hV
    rcases gradedEq_imp_finset_convertible (S := extSig S) (R := embedTRS S R) h with
      ⟨D, hD, hle, hconv⟩
    have hproj : ∀ {u v : (extLang S.lang).Term V} {δ : Ω},
        Convertible (extSig S) (embedTRS S R) u δ v →
        GradedEq S R.rules δ (projTerm x₀ u) (projTerm x₀ v) := by
      intro u v δ hc
      rcases convertible_iff.mp hc with ⟨n, hn⟩
      clear hc
      induction n generalizing u δ with
      | zero =>
        rcases QRel.pow_zero_iff.mp hn with ⟨rfl, rfl⟩
        exact GradedEq.refl _
      | succ k ih =>
        rcases QRel.pow_succ_iff.mp hn with ⟨w, δ₁, δ₂, h1, h2, rfl⟩
        have hstep : GradedEq S R.rules δ₁ (projTerm x₀ u) (projTerm x₀ w) :=
          (convertStep_iff.mp h1).elim (embedRewriteStep_projTerm x₀)
            (fun hr ↦ (embedRewriteStep_projTerm x₀ hr).sym)
        exact GradedEq.trans hstep (ih h2)
    have hD_eq : ∀ δ ∈ D, GradedEq S R.rules δ a b := by
      intro δ hδ
      have hp := hproj (hconv δ hδ)
      rwa [projTerm_embedTerm, projTerm_embedTerm] at hp
    exact GradedEq.ord (GradedEq.join_finset D hD hD_eq) hle
  · have hemp : IsEmpty V := not_nonempty_iff.mp hV
    rcases gradedEq_imp_finset_convertible (S := extSig S) (R := embedTRS S R) h with
      ⟨D, hD, hle, hconv⟩
    have hstep_fwd : ∀ {u : S.lang.Term V} {δ : Ω} {v : (extLang S.lang).Term V},
        RewriteStep (extSig S) (embedTRS S R) (embedTerm u) δ v →
        ∃ v₀ : S.lang.Term V, v = embedTerm v₀ ∧ RewriteStep S R u δ v₀ := by
      intro u δ v hs
      rcases rewriteStep_iff.mp hs with ⟨l', r', p, ζ, σ, hsub, hrule, rfl, rfl⟩
      cases hrule with
      | @of_rule l r _ hR =>
        have hσ_id : σ = Subst.id := by ext x; exact hemp.elim x
        have hlσ : (embedTerm l).subst σ = embedTerm l := by rw [hσ_id, Subst.subst_id]
        have hrσ : (embedTerm r).subst σ = embedTerm r := by rw [hσ_id, Subst.subst_id]
        rw [hlσ, embedTerm_subtermAt] at hsub
        cases hst : subtermAt u p with
        | none => rw [hst, Option.map_none] at hsub; cases hsub
        | some w =>
          rw [hst, Option.map_some, Option.some.injEq] at hsub
          have hwl : w = l := embedTerm_injective hsub
          subst hwl
          have hst' : subtermAt u p = some (w.subst Subst.id) := by rw [Subst.subst_id]; exact hst
          refine ⟨replaceAt u p r, ?_, ?_⟩
          · rw [hrσ, embedTerm_replaceAt]
          · rw [posGrade_embedTerm]
            have hrw := RewriteStep.mk (S := S) (R := R) Subst.id hst' hR
            rwa [Subst.subst_id] at hrw
    have hstep_bwd : ∀ {v : (extLang S.lang).Term V} {δ : Ω} {u : S.lang.Term V},
        RewriteStep (extSig S) (embedTRS S R) v δ (embedTerm u) →
        ∃ v₀ : S.lang.Term V, v = embedTerm v₀ ∧ RewriteStep S R v₀ δ u := by
      intro v δ u hs
      rcases rewriteStep_iff.mp hs with ⟨l', r', p, ζ, σ, hsub, hrule, rfl, hrep⟩
      cases hrule with
      | @of_rule l r _ hR =>
        have hσ_id : σ = Subst.id := by ext x; exact hemp.elim x
        have hlσ : (embedTerm l).subst σ = embedTerm l := by rw [hσ_id, Subst.subst_id]
        have hrσ : (embedTerm r).subst σ = embedTerm r := by rw [hσ_id, Subst.subst_id]
        rw [hrσ] at hrep
        have hp : p ∈ posFinset v := mem_posFinset_of_subtermAt_eq_some hsub
        have hv_emb : ∃ v₀ : S.lang.Term V, v = embedTerm v₀ := by
          have hrep_l : replaceAt (embedTerm u) p (embedTerm l) = v := by
            rw [hrep, replaceAt_replaceAt_self hp, ← hlσ, replaceAt_self hsub]
          exact ⟨replaceAt u p l, by rw [← hrep_l, embedTerm_replaceAt]⟩
        rcases hv_emb with ⟨v₀, rfl⟩
        have hfwd := hstep_fwd (RewriteStep.mk (S := extSig S) (R := embedTRS S R) σ hsub
          (embedRules.of_rule hR))
        rcases hfwd with ⟨u₀, hu₀, hstep0⟩
        have hu_eq : u₀ = u := embedTerm_injective (hu₀.symm.trans (by rw [hrσ, ← hrep]))
        exact ⟨v₀, rfl, hu_eq ▸ hstep0⟩
    have hconv_desc : ∀ {n : ℕ} {a₀ b₀ : S.lang.Term V} {δ : Ω},
        QRel.pow (ConvertStep (extSig S) (embedTRS S R)) n (embedTerm a₀) δ (embedTerm b₀) →
        Convertible S R a₀ δ b₀ := by
      intro n
      induction n with
      | zero =>
        intro a₀ b₀ δ h0
        rcases QRel.pow_zero_iff.mp h0 with ⟨hab, rfl⟩
        rw [embedTerm_injective hab]
        exact convertible_iff.mpr ⟨0, QRel.pow_zero_iff.mpr ⟨rfl, rfl⟩⟩
      | succ k ih =>
        intro a₀ b₀ δ hk
        rcases QRel.pow_succ_iff.mp hk with ⟨mid, δ₁, δ₂, h1, h2, rfl⟩
        rcases convertStep_iff.mp h1 with hfwd | hrev
        · rcases hstep_fwd hfwd with ⟨m₀, rfl, hm₀⟩
          rcases convertible_iff.mp (ih h2) with ⟨m, hm⟩
          exact convertible_iff.mpr ⟨m + 1, QRel.pow_succ_iff.mpr
            ⟨m₀, δ₁, δ₂, convertStep_iff.mpr (Or.inl hm₀), hm, rfl⟩⟩
        · rcases hstep_bwd hrev with ⟨m₀, rfl, hm₀⟩
          rcases convertible_iff.mp (ih h2) with ⟨m, hm⟩
          exact convertible_iff.mpr ⟨m + 1, QRel.pow_succ_iff.mpr
            ⟨m₀, δ₁, δ₂, convertStep_iff.mpr (Or.inr hm₀), hm, rfl⟩⟩
    have hD_eq : ∀ δ ∈ D, GradedEq S R.rules δ a b := by
      intro δ hδ
      rcases convertible_iff.mp (hconv δ hδ) with ⟨n, hn⟩
      exact (convertible_imp_gradedEq (hconv_desc hn)).sym
    exact GradedEq.ord (GradedEq.join_finset D hD hD_eq) hle

end EmbeddedTRS

/-! ### Graded Narrowing Relation and Basic Narrowing (`main.tex:621-718`) -/

section NarrowingRelation

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Witness data for a single graded quantitative narrowing step
`s ⇝_{R, σ, ∂_p(s)(ε)} (s[rρ]_p)σ` (`def:narrowing_alt`, `main.tex:621-634`). -/
structure NarrowStepData (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (R : GradedTRS S V) (s : S.lang.Term V) where
  /-- Rule left-hand side `l`. -/
  l : S.lang.Term V
  /-- Rule right-hand side `r`. -/
  r : S.lang.Term V
  /-- Rule quantitative degree `ε`. -/
  ruleDeg : Ω
  hrule : R.rules l ruleDeg r
  /-- Fresh-variable renaming `ρ` applied to the rule `l ↦ r`. -/
  ρ : Subst S.lang V
  hren : ρ.IsRenaming
  hdisj_l : Disjoint s.varFinset (l.subst ρ).varFinset
  hdisj_r : Disjoint s.varFinset (r.subst ρ).varFinset
  /-- Non-variable narrowing position `p ∈ Pos_F(s)`. -/
  p : Position
  hp : p ∈ nvposFinset s
  /-- Subterm `s|_p` matched at position `p`. -/
  sub : S.lang.Term V
  hsub : subtermAt s p = some sub
  /-- Most general unifier `σ` of `s|_p` and `lρ`. -/
  σ : Subst S.lang V
  hmgu : IsPairMGU sub (l.subst ρ) σ

/-- The quantitative degree `∂_p(s)(ε)` of a narrowing step. -/
def NarrowStepData.degree [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {s : S.lang.Term V} (d : NarrowStepData S R s) : Ω :=
  posGrade S d.p s d.ruleDeg

theorem NarrowStepData.degree_eq [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {s : S.lang.Term V} (d : NarrowStepData S R s) :
    d.degree = posGrade S d.p s d.ruleDeg := by rfl

/-- The resulting term `(s[rρ]_p)σ` of a narrowing step. -/
def NarrowStepData.target [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {s : S.lang.Term V} (d : NarrowStepData S R s) : S.lang.Term V :=
  (replaceAt s d.p (d.r.subst d.ρ)).subst d.σ

theorem NarrowStepData.target_eq [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {s : S.lang.Term V} (d : NarrowStepData S R s) :
    d.target = (replaceAt s d.p (d.r.subst d.ρ)).subst d.σ := by rfl

/-- Single-step graded quantitative narrowing relation `s ⇝_{R, σ, ε} t`
(`def:narrowing_alt`, `main.tex:621-634`). -/
def NarrowStep (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] (R : GradedTRS S V)
    (s : S.lang.Term V) (σ : Subst S.lang V) (ε : Ω) (t : S.lang.Term V) : Prop :=
  ∃ d : NarrowStepData S R s, d.σ = σ ∧ d.degree = ε ∧ d.target = t

/-- Explicit multi-step graded quantitative narrowing derivation `t ⇝*_{R, σ, ε} s`, recording
the step positions and rules needed to define basic narrowing (`main.tex:635-696`). -/
inductive NarrowDerivation (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (R : GradedTRS S V) :
    S.lang.Term V → Subst S.lang V → Ω → S.lang.Term V → Type (max u v w u') where
  | nil (t : S.lang.Term V) : NarrowDerivation S R t Subst.id 1 t
  | cons {t u : S.lang.Term V} {σ₂ : Subst S.lang V} {ε₂ : Ω}
      (step : NarrowStepData S R t)
      (rest : NarrowDerivation S R step.target σ₂ ε₂ u) :
      NarrowDerivation S R t (step.σ.comp σ₂) (step.degree * ε₂) u

/-- Reflexive-transitive graded quantitative narrowing `t ⇝*_{R, σ, ε} s` (`main.tex:641`). -/
def NarrowStar (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] (R : GradedTRS S V)
    (t : S.lang.Term V) (σ : Subst S.lang V) (ε : Ω) (s : S.lang.Term V) : Prop :=
  Nonempty (NarrowDerivation S R t σ ε s)

theorem narrowStar_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω} :
    NarrowStar S R t σ ε s ↔ Nonempty (NarrowDerivation S R t σ ε s) := Iff.rfl

/-- Update of the basic-position set across one narrowing step at position `p` with right-hand side
`r` (`main.tex:692`). -/
def basicStep {L : FirstOrder.Language.{v, w}}
    (B : Finset Position) (p : Position) (r : L.Term V) : Finset Position :=
  B.filter (fun q ↦ ¬ p <+: q) ∪ (nvposFinset r).image (p ++ ·)

theorem mem_basicStep_iff {L : FirstOrder.Language.{v, w}} {B : Finset Position}
    {p q : Position} {r : L.Term V} :
    q ∈ basicStep B p r ↔ (q ∈ B ∧ ¬ p <+: q) ∨ ∃ q' ∈ nvposFinset r, p ++ q' = q := by
  simp only [basicStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image]

/-- A narrowing derivation is basic starting from basic position set `B` (`main.tex:685-696`). -/
def IsBasicFrom [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V} :
    Finset Position → {t s : S.lang.Term V} → {σ : Subst S.lang V} → {ε : Ω} →
    NarrowDerivation S R t σ ε s → Prop
  | _, _, _, _, _, .nil _ => True
  | B, _, _, _, _, .cons step rest =>
      step.p ∈ B ∧ IsBasicFrom (basicStep B step.p (step.r.subst step.ρ)) rest

theorem isBasicFrom_nil [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {B : Finset Position} {t : S.lang.Term V} :
    IsBasicFrom (S := S) (R := R) B (.nil t) := trivial

theorem isBasicFrom_cons_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {B : Finset Position} {t u : S.lang.Term V} {σ₂ : Subst S.lang V} {ε₂ : Ω}
    {step : NarrowStepData S R t} {rest : NarrowDerivation S R step.target σ₂ ε₂ u} :
    IsBasicFrom B (.cons step rest) ↔
      step.p ∈ B ∧ IsBasicFrom (basicStep B step.p (step.r.subst step.ρ)) rest := Iff.rfl

/-- Final set of basic positions `bpos(s)` at the end of a narrowing derivation from `B`. -/
def finalBasicPosFrom [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V} :
    Finset Position → {t s : S.lang.Term V} → {σ : Subst S.lang V} → {ε : Ω} →
    NarrowDerivation S R t σ ε s → Finset Position
  | B, _, _, _, _, .nil _ => B
  | B, _, _, _, _, .cons step rest =>
      finalBasicPosFrom (basicStep B step.p (step.r.subst step.ρ)) rest

theorem finalBasicPosFrom_nil [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {B : Finset Position} {t : S.lang.Term V} :
    finalBasicPosFrom (S := S) (R := R) B (.nil t) = B := by rfl

theorem finalBasicPosFrom_cons [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {B : Finset Position} {t u : S.lang.Term V} {σ₂ : Subst S.lang V} {ε₂ : Ω}
    {step : NarrowStepData S R t} {rest : NarrowDerivation S R step.target σ₂ ε₂ u} :
    finalBasicPosFrom B (.cons step rest) =
      finalBasicPosFrom (basicStep B step.p (step.r.subst step.ρ)) rest := by rfl

/-- Basic narrowing derivation (`main.tex:685-696`), starting from `B₁ = nvpos(t)`. -/
def IsBasic [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    (D : NarrowDerivation S R t σ ε s) : Prop :=
  IsBasicFrom (nvposFinset t) D

theorem isBasic_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    {D : NarrowDerivation S R t σ ε s} :
    IsBasic D ↔ IsBasicFrom (nvposFinset t) D := Iff.rfl

/-- Final basic position set `bpos(s)` of a narrowing derivation starting from `nvpos(t)`. -/
def finalBasicPos [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    (D : NarrowDerivation S R t σ ε s) : Finset Position :=
  finalBasicPosFrom (nvposFinset t) D

theorem finalBasicPos_eq [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    (D : NarrowDerivation S R t σ ε s) :
    finalBasicPos D = finalBasicPosFrom (nvposFinset t) D := by rfl

/-- Standardized-apart freshness invariant along a narrowing derivation: each step's renamed rule
uses variables disjoint from all previously encountered term, rule, and MGU support variables. -/
def IsStandardizedApartFrom [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} :
    Finset V → {t s : S.lang.Term V} → {σ : Subst S.lang V} → {ε : Ω} →
    NarrowDerivation S R t σ ε s → Prop
  | _, _, _, _, _, .nil _ => True
  | used, _, _, _, _, .cons step rest =>
      Disjoint used (step.l.subst step.ρ).varFinset ∧
      IsStandardizedApartFrom (used ∪ (step.l.subst step.ρ).varFinset ∪ step.σ.supportVars) rest

theorem isStandardizedApartFrom_nil [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {used : Finset V} {t : S.lang.Term V} :
    IsStandardizedApartFrom (S := S) (R := R) used (.nil t) := trivial

theorem isStandardizedApartFrom_cons_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {used : Finset V} {t u : S.lang.Term V} {σ₂ : Subst S.lang V} {ε₂ : Ω}
    {step : NarrowStepData S R t} {rest : NarrowDerivation S R step.target σ₂ ε₂ u} :
    IsStandardizedApartFrom used (.cons step rest) ↔
      Disjoint used (step.l.subst step.ρ).varFinset ∧
      IsStandardizedApartFrom (used ∪ (step.l.subst step.ρ).varFinset ∪ step.σ.supportVars)
        rest := Iff.rfl

/-- Standardized-apart narrowing derivation starting from `used = t.varFinset`. -/
def IsStandardizedApart [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    (D : NarrowDerivation S R t σ ε s) : Prop :=
  IsStandardizedApartFrom t.varFinset D

theorem isStandardizedApart_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    {D : NarrowDerivation S R t σ ε s} :
    IsStandardizedApart D ↔ IsStandardizedApartFrom t.varFinset D := Iff.rfl

/-- Remark `rem:rightground:basic` (`main.tex:699-718`): if `t` is a linear term and `R` is
right-ground, then every narrowing derivation from `t` (with arbitrary MGUs) is basic, maintains
`bpos(tᵢ) = nvpos(tᵢ)`, and preserves linearity of every intermediate term. -/
theorem isBasic_of_isLinear_of_isRightGround [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
    (hlin : IsLinear t) (hrg : IsRightGround R)
    (D : NarrowDerivation S R t σ ε s) :
    IsBasic D ∧ finalBasicPos D = nvposFinset s ∧ IsLinear s := by
  have hgen : ∀ {t s : S.lang.Term V} {σ : Subst S.lang V} {ε : Ω}
      (D : NarrowDerivation S R t σ ε s) (B : Finset Position),
      IsLinear t → B = nvposFinset t →
      IsBasicFrom B D ∧ finalBasicPosFrom B D = nvposFinset s ∧ IsLinear s := by
    intro t s σ ε D
    induction D with
    | nil t =>
      intro B hlt hB
      exact ⟨trivial, hB, hlt⟩
    | @cons t u σ₂ ε₂ step rest ih =>
      intro B hlt hB
      have hp_pos : step.p ∈ posFinset t := nvposFinset_subset_posFinset t step.hp
      have hr_g : IsGround step.r := isRightGround_iff.mp hrg step.l step.ruleDeg step.r step.hrule
      have hr_ground : IsGround (step.r.subst step.ρ) := by
        rw [isGround_subst hr_g step.ρ]; exact hr_g
      let w : S.lang.Term V := replaceAt t step.p (step.r.subst step.ρ)
      have hw_lin : IsLinear w := by
        refine isLinear_replaceAt hlt (isLinear_of_isGround hr_ground) step.hsub ?_
        rw [isGround_iff.mp hr_ground]
        exact Finset.disjoint_empty_right _
      have hw_out : ∀ x ∈ w.varFinset, x ∉ eqListVars [(step.sub, step.l.subst step.ρ)] := by
        intro x hx hmem
        simp only [eqListVars_cons, eqListVars_nil, Finset.union_empty, Finset.mem_union] at hmem
        rcases (mem_varFinset_iff_exists_subtermAt w x).mp hx with ⟨q, hq⟩
        have hnotpref : ¬ step.p <+: q := by
          intro hpq
          rcases hpq with ⟨q', rfl⟩
          rw [subtermAt_append (subtermAt_replaceAt_self hp_pos)] at hq
          have hxr : x ∈ (step.r.subst step.ρ).varFinset :=
            (mem_varFinset_iff_exists_subtermAt _ _).mpr ⟨q', hq⟩
          rw [isGround_iff.mp hr_ground] at hxr
          exact Finset.notMem_empty x hxr
        have hq_not_pref_p : ¬ q <+: step.p := by
          intro hqp
          rcases hqp with ⟨q', hqq'⟩
          cases q' with
          | nil =>
            rw [List.append_nil] at hqq'
            rw [← hqq'] at hnotpref
            exact hnotpref (List.prefix_refl q)
          | cons k r' =>
            have hvar_sub := subtermAt_append hq (q := k :: r')
            rw [subtermAt_var_cons, hqq'] at hvar_sub
            have hpp := subtermAt_replaceAt_self (u := step.r.subst step.ρ) hp_pos
            rw [hpp] at hvar_sub
            cases hvar_sub
        rw [subtermAt_replaceAt_of_not_prefix hnotpref hq_not_pref_p] at hq
        have hxt : x ∈ t.varFinset := (mem_varFinset_iff_exists_subtermAt t x).mpr ⟨q, hq⟩
        rcases hmem with hsub_x | hl_x
        · exact isLinear_not_mem_varFinset_outside hlt step.hsub hq hnotpref hsub_x
        · exact Finset.disjoint_left.mp step.hdisj_l hxt hl_x
      have hmgu_props := mgu_maps_outside_to_var_inj (isPairMGU_iff_isMGU.mp step.hmgu)
      have hvar_w : ∀ x ∈ w.varFinset, ∃ y : V, step.σ x = .var y :=
        fun x hx ↦ hmgu_props.1 x (hw_out x hx)
      have hnv_eq : nvposFinset step.target =
          basicStep B step.p (step.r.subst step.ρ) := by
        change nvposFinset (w.subst step.σ) = _
        rw [nvposFinset_subst_of_maps_to_var hvar_w, nvposFinset_replaceAt hp_pos, hB]
        rfl
      have htarget_lin : IsLinear step.target := by
        classical
        let g : V → V := fun x ↦ if hx : x ∈ w.varFinset then (hvar_w x hx).choose else x
        have hg_eq : w.subst step.σ = w.relabel g := by
          rw [Term.relabel_eq_subst]
          apply subst_congr
          intro x hx
          simp only [Function.comp_apply, g, hx, ↓reduceDIte]
          exact (hvar_w x hx).choose_spec
        have hg_inj : Set.InjOn g (w.varFinset : Set V) := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' : x₁ ∈ w.varFinset := hx₁
          have hx₂' : x₂ ∈ w.varFinset := hx₂
          have h1 : step.σ x₁ = .var (g x₁) := by
            dsimp only [g]; simp only [hx₁', ↓reduceDIte]; exact (hvar_w x₁ hx₁').choose_spec
          have h2 : step.σ x₂ = .var (g x₂) := by
            dsimp only [g]; simp only [hx₂', ↓reduceDIte]; exact (hvar_w x₂ hx₂').choose_spec
          exact hmgu_props.2 x₁ (hw_out x₁ hx₁') x₂ (hw_out x₂ hx₂') (by rw [h1, h2, heq])
        change IsLinear (w.subst step.σ)
        rw [hg_eq]
        exact isLinear_relabel_of_injOn hw_lin hg_inj
      rcases ih (basicStep B step.p (step.r.subst step.ρ)) htarget_lin hnv_eq.symm with
        ⟨hbas, hfin, hlin_u⟩
      exact ⟨⟨hB ▸ step.hp, hbas⟩, hfin, hlin_u⟩
  exact hgen D (nvposFinset t) hlin rfl

end NarrowingRelation

/-! ### The `BQNarrow` Calculus (`Table 2`, `main.tex:724-896`) -/

section BQNarrowCalculus

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Configuration of the `BQNarrow` calculus (`main.tex:725-733`): either a tuple `e; C; σ; δ`
or the failure configuration `F`. -/
inductive BQConfig (Ω : Type u) (L : FirstOrder.Language.{v, w}) (V : Type u') where
  | state (e : (extLang L).Term V)
      (C : List ((extLang L).Term V × (extLang L).Term V))
      (σ : Subst (extLang L) V) (δ : Ω)
  | fail

/-- Single-step transition relation `⟹_γ` of the `BQNarrow` calculus
(`Table 2`, `main.tex:736-756`). -/
inductive BQNarrowStep (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (R : GradedTRS S V) : QRel Ω (BQConfig Ω S.lang V) (BQConfig Ω S.lang V) where
  | lp {e t : (extLang S.lang).Term V}
      {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
      {σ : Subst (extLang S.lang) V} {δ : Ω}
      {p : Position} {l r : S.lang.Term V} {ε : Ω} (ρ : Subst S.lang V)
      (hne : e ≠ trueTerm) (hp : p ∈ nvposFinset e) (hsub : subtermAt e p = some t)
      (hrule : R.rules l ε r) (hren : ρ.IsRenaming)
      (hfresh : Disjoint (e.varFinset ∪ eqListVars C ∪ σ.supportVars)
        (embedTerm (l.subst ρ)).varFinset) :
      BQNarrowStep S R
        (.state e C σ δ)
        (posGrade (extSig S) p e ε)
        (.state (replaceAt e p (embedTerm (r.subst ρ)))
          (((embedTerm (l.subst ρ)).subst σ, t.subst σ) :: C)
          σ (δ * posGrade (extSig S) p e ε))
  | su {e : (extLang S.lang).Term V} {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
      {σ ρ : Subst (extLang S.lang) V} {δ : Ω}
      (hne : C ≠ []) (hmgu : IsMGU C ρ) :
      BQNarrowStep S R (.state e C σ δ) 1 (.state e [] (σ.comp ρ) δ)
  | cla {e : (extLang S.lang).Term V} {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
      {σ : Subst (extLang S.lang) V} {δ : Ω}
      (hnunif : ¬ ∃ θ : Subst (extLang S.lang) V, Unifies C θ) :
      BQNarrowStep S R (.state e C σ δ) 1 .fail
  | con {a b : (extLang S.lang).Term V}
      {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
      {σ : Subst (extLang S.lang) V} {δ : Ω} :
      BQNarrowStep S R (.state (eqTerm a b) C σ δ) 1
        (.state trueTerm ((a.subst σ, b.subst σ) :: C) σ δ)

/-- Reflexive-transitive closure `⟹*` of `BQNarrowStep`. -/
def BQNarrowStar (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] (R : GradedTRS S V) :
    QRel Ω (BQConfig Ω S.lang V) (BQConfig Ω S.lang V) :=
  QRel.reflTransGen (BQNarrowStep S R)

theorem bqNarrowStar_refl [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (c : BQConfig Ω S.lang V) :
    BQNarrowStar S R c 1 c :=
  QRel.reflTransGen_refl _ c

theorem bqNarrowStar_single [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {c₁ c₂ : BQConfig Ω S.lang V} {ε : Ω} (h : BQNarrowStep S R c₁ ε c₂) :
    BQNarrowStar S R c₁ ε c₂ :=
  QRel.reflTransGen_single h

theorem bqNarrowStar_trans [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {c₁ c₂ c₃ : BQConfig Ω S.lang V} {ε₁ ε₂ : Ω}
    (h₁ : BQNarrowStar S R c₁ ε₁ c₂) (h₂ : BQNarrowStar S R c₂ ε₂ c₃) :
    BQNarrowStar S R c₁ (ε₁ * ε₂) c₃ :=
  QRel.reflTransGen_trans h₁ h₂

theorem bqNarrowStar_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {c₁ c₂ : BQConfig Ω S.lang V} {ε : Ω} :
    BQNarrowStar S R c₁ ε c₂ ↔ ∃ n, QRel.pow (BQNarrowStep S R) n c₁ ε c₂ :=
  QRel.reflTransGen_iff

/-- Transitive closure `⟹+` of `BQNarrowStep`. -/
def BQNarrowPlus (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] (R : GradedTRS S V) :
    QRel Ω (BQConfig Ω S.lang V) (BQConfig Ω S.lang V) :=
  QRel.transGen (BQNarrowStep S R)

theorem bqNarrowPlus_iff [DecidableEq V] {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {c₁ c₂ : BQConfig Ω S.lang V} {ε : Ω} :
    BQNarrowPlus S R c₁ ε c₂ ↔ ∃ n, QRel.pow (BQNarrowStep S R) (n + 1) c₁ ε c₂ :=
  QRel.transGen_iff

/-- Every non-failing `BQNarrow` derivation multiplies the accumulated degree `δ` by the
derivation degree `ε`. -/
theorem bqNarrowStar_deg_eq [DecidableEq V] {S : GradedSignature.{u, v, w} Ω}
    {R : GradedTRS S V} {e e' : (extLang S.lang).Term V}
    {C C' : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (h : BQNarrowStar S R (.state e C σ δ) ε (.state e' C' σ' δ')) :
    δ' = δ * ε := by
  rcases QRel.reflTransGen_iff.mp h with ⟨n, hn⟩
  clear h
  induction n generalizing e C σ δ ε with
  | zero =>
    rcases QRel.pow_zero_iff.mp hn with ⟨heq, rfl⟩
    injection heq with _ _ _ hδ
    rw [hδ, mul_one]
  | succ k ih =>
    rcases QRel.pow_succ_iff.mp hn with ⟨mid, ε₁, ε₂, hstep, hrest, rfl⟩
    cases hstep with
    | lp _ _ _ _ _ _ _ =>
      rw [ih hrest, mul_assoc]
    | su _ _ =>
      rw [ih hrest, one_mul]
    | cla _ =>
      cases k with
      | zero => rcases QRel.pow_zero_iff.mp hrest with ⟨hbad, _⟩; cases hbad
      | succ m => rcases QRel.pow_succ_iff.mp hrest with ⟨_, _, _, hbad, _, _⟩; cases hbad
    | con =>
      rw [ih hrest, one_mul]

/-- The Remark 4 (`remark:idemp_substitutions`, `main.tex:759-765`) configuration invariant:
`σ` is idempotent and no variable of `dom(σ)` occurs in any equation of `C`. -/
def BQIdempInv [DecidableEq V] {L : FirstOrder.Language.{v, w}}
    (C : List ((extLang L).Term V × (extLang L).Term V)) (σ : Subst (extLang L) V) : Prop :=
  σ.IsIdempotent ∧ ∀ p ∈ C, Disjoint p.1.varFinset σ.dom ∧ Disjoint p.2.varFinset σ.dom

theorem bqIdempInv_init [DecidableEq V] {L : FirstOrder.Language.{v, w}} :
    BQIdempInv ([] : List ((extLang L).Term V × (extLang L).Term V)) Subst.id :=
  ⟨Subst.isIdempotent_id, fun _ h ↦ nomatch h⟩

private theorem disjoint_subst_dom_of_isIdempotent [DecidableEq V]
    {L : FirstOrder.Language.{v, w}} {σ : Subst L V}
    (hid : σ.IsIdempotent) (t : L.Term V) :
    Disjoint (t.subst σ).varFinset σ.dom := by
  rw [Finset.disjoint_left]
  intro x hx hxd
  rw [varFinset_subst, Finset.mem_biUnion] at hx
  rcases hx with ⟨y, _, hxy⟩
  by_cases hyd : y ∈ σ.dom
  · exact Finset.disjoint_left.mp ((Subst.isIdempotent_iff_disjoint σ).mp hid)
      hxd ((σ.mem_ranVars_iff x).mpr ⟨y, hyd, hxy⟩)
  · have hnd : y ∉ σ.dom := hyd
    rw [Subst.mem_dom_iff, not_not] at hyd
    rw [hyd] at hxy
    simp only [Term.varFinset, Finset.mem_singleton] at hxy
    exact hnd (hxy ▸ hxd)

/-- Remark `remark:idemp_substitutions` (`main.tex:759-765`): `LP`, `Con`, and `SU` (when using an
idempotent MGU with `supportVars ⊆ eqListVars C`, which always exists by `exists_idempotent_mgu`)
preserve `BQIdempInv`. -/
theorem bqNarrowStep_preserves_idempInv [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {e e' : (extLang S.lang).Term V}
    {C C' : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (hinv : BQIdempInv C σ)
    (hstep : BQNarrowStep S R (.state e C σ δ) ε (.state e' C' σ' δ'))
    (hsu : ∀ {ρ : Subst (extLang S.lang) V},
      C' = [] → σ' = σ.comp ρ → IsMGU C ρ → ρ.IsIdempotent ∧ ρ.supportVars ⊆ eqListVars C) :
    BQIdempInv C' σ' := by
  cases hstep with
  | lp _ _ _ _ _ _ _ =>
    refine ⟨hinv.1, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨disjoint_subst_dom_of_isIdempotent hinv.1 _,
        disjoint_subst_dom_of_isIdempotent hinv.1 _⟩
    · exact hinv.2 p hmem
  | @su _ _ _ ρ _ _ hmgu =>
    rcases hsu rfl rfl hmgu with ⟨hidρ, hsuppρ⟩
    refine ⟨isIdempotent_comp_of_disjoint hinv.1 hidρ ?_, fun _ h ↦ nomatch h⟩
    rw [Finset.disjoint_left]
    intro x hxr hxd
    have hxc : x ∈ eqListVars C := hsuppρ (ρ.ranVars_subset_supportVars hxr)
    have hmem_pair : ∀ (L' : List ((extLang S.lang).Term V × (extLang S.lang).Term V)),
        x ∈ eqListVars L' → ∃ q ∈ L', x ∈ q.1.varFinset ∨ x ∈ q.2.varFinset := by
      intro L'
      induction L' with
      | nil => intro h; rw [eqListVars_nil] at h; exact absurd h (Finset.notMem_empty x)
      | cons q rest ih =>
        intro h
        rw [eqListVars_cons, Finset.mem_union, Finset.mem_union] at h
        rcases h with (h1 | h2) | h3
        · exact ⟨q, List.mem_cons_self, Or.inl h1⟩
        · exact ⟨q, List.mem_cons_self, Or.inr h2⟩
        · rcases ih h3 with ⟨q', hq', hor⟩
          exact ⟨q', List.mem_cons_of_mem _ hq', hor⟩
    rcases hmem_pair C hxc with ⟨q, hq, hq1 | hq2⟩
    · exact Finset.disjoint_left.mp (hinv.2 q hq).1 hq1 hxd
    · exact Finset.disjoint_left.mp (hinv.2 q hq).2 hq2 hxd
  | con =>
    refine ⟨hinv.1, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨disjoint_subst_dom_of_isIdempotent hinv.1 _,
        disjoint_subst_dom_of_isIdempotent hinv.1 _⟩
    · exact hinv.2 p hmem

private theorem basicNarrowing_to_bqNarrow_aux [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {u s : (extLang S.lang).Term V} {σ₂ : Subst (extLang S.lang) V} {ε₂ : Ω} :
    ∀ (D : NarrowDerivation (extSig S) (embedTRS S R) u σ₂ ε₂ s)
      (u' : (extLang S.lang).Term V) (σ₁ : Subst (extLang S.lang) V) (ε₁ : Ω)
      (B : Finset Position) (used : Finset V),
      u'.subst σ₁ = u →
      B = nvposFinset u' →
      u'.varFinset ∪ σ₁.supportVars ⊆ used →
      IsBasicFrom B D →
      IsStandardizedApartFrom used D →
      ∃ s' : (extLang S.lang).Term V,
        BQNarrowStar S R (.state u' [] σ₁ ε₁) ε₂ (.state s' [] (σ₁.comp σ₂) (ε₁ * ε₂)) ∧
        s'.subst (σ₁.comp σ₂) = s ∧
        finalBasicPosFrom B D = nvposFinset s'
  | .nil u, u', σ₁, ε₁, B, _, hu', hB, _, _, _ => by
      refine ⟨u', ?_, ?_, hB⟩
      · rw [Subst.comp_id, mul_one]
        exact QRel.reflTransGen_refl _ _
      · rw [Subst.comp_id]; exact hu'
  | .cons step rest, u', σ₁, ε₁, B, used, hu', hB, hused, hbas_c, hstd_c => by
      rcases hbas_c with ⟨hpB, hbas_rest⟩
      rcases hstd_c with ⟨hdisj_used, hstd_rest⟩
      have hp_nv : step.p ∈ nvposFinset u' := hB ▸ hpB
      have hp_pos : step.p ∈ posFinset u' := nvposFinset_subset_posFinset u' hp_nv
      rcases subtermAt_eq_some_of_mem_posFinset hp_pos with ⟨sub', hsub'⟩
      have hsub_eq : step.sub = sub'.subst σ₁ := by
        have h1 := subtermAt_subst σ₁ hp_pos
        rw [hu', step.hsub, hsub', Option.map_some, Option.some.injEq] at h1
        exact h1
      rcases embedRules_iff.mp step.hrule with ⟨l₀, r₀, hl₀_eq, hr₀_eq, hR⟩
      rcases Subst.isRenaming_iff.mp step.hren with ⟨e, he_eq⟩
      have hfin : {x : V | e x ≠ x}.Finite := by
        refine step.ρ.finite_dom.subset fun x hx ↦ ?_
        simp only [Set.mem_ofPred_eq, ne_eq] at hx ⊢
        change step.ρ x ≠ .var x
        rw [he_eq x]
        intro hvar
        exact hx (Term.var.inj hvar)
      let ρ₀ : Subst S.lang V := Subst.ofPerm e hfin
      have hρ₀_ren : ρ₀.IsRenaming := Subst.isRenaming_ofPerm e hfin
      have hl_emb : step.l.subst step.ρ = embedTerm (l₀.subst ρ₀) := by
        rw [hl₀_eq, embedTerm_subst]
        apply subst_congr
        intro x _
        rw [he_eq x, embedSubst_apply, Subst.ofPerm_apply, embedTerm_var]
      have hr_emb : step.r.subst step.ρ = embedTerm (r₀.subst ρ₀) := by
        rw [hr₀_eq, embedTerm_subst]
        apply subst_congr
        intro x _
        rw [he_eq x, embedSubst_apply, Subst.ofPerm_apply, embedTerm_var]
      have hu'_ne_true : u' ≠ trueTerm := by
        intro htr
        subst htr
        have hp_nil : step.p = [] := by
          cases hp0 : step.p with
          | nil => rfl
          | cons k q' =>
            rw [hp0, subtermAt_trueTerm_cons] at hsub'
            cases hsub'
        rw [hp_nil, subtermAt_nil, Option.some.injEq] at hsub'
        subst hsub'
        rw [trueTerm_subst] at hsub_eq
        have hunif := (isPairMGU_iff.mp step.hmgu).1
        rw [hsub_eq, trueTerm_subst, hl_emb, embedTerm_subst, ← Subst.subst_comp] at hunif
        exact absurd hunif.symm
          (embedTerm_subst_ne_trueTerm (R.lhs_not_var l₀ step.ruleDeg r₀ hR) _)
      have hfresh_lp : Disjoint
          (u'.varFinset ∪
            eqListVars ([] : List ((extLang S.lang).Term V × (extLang S.lang).Term V)) ∪
            σ₁.supportVars)
          (embedTerm (l₀.subst ρ₀)).varFinset := by
        rw [eqListVars_nil, Finset.union_empty, ← hl_emb]
        exact hdisj_used.mono_left hused
      have hstep_lp := BQNarrowStep.lp (S := S) (R := R) (C := []) (σ := σ₁) (δ := ε₁)
        ρ₀ hu'_ne_true hp_nv hsub' hR hρ₀_ren hfresh_lp
      have hdeg_eq : posGrade (extSig S) step.p u' step.ruleDeg = step.degree := by
        change posGrade (extSig S) step.p u' step.ruleDeg =
          posGrade (extSig S) step.p _ step.ruleDeg
        rw [← posGrade_subst (extSig S) σ₁ hp_pos, hu']
      have hl_fix : (embedTerm (l₀.subst ρ₀)).subst σ₁ = embedTerm (l₀.subst ρ₀) := by
        apply Subst.subst_eq_self_of_disjoint_dom
        exact (hfresh_lp.symm).mono_right
          (σ₁.dom_subset_supportVars.trans Finset.subset_union_right)
      have hr_fix : (embedTerm (r₀.subst ρ₀)).subst σ₁ = embedTerm (r₀.subst ρ₀) := by
        apply Subst.subst_eq_self_of_disjoint_dom
        have hsub_lr : (embedTerm (r₀.subst ρ₀)).varFinset ⊆
            (embedTerm (l₀.subst ρ₀)).varFinset := by
          rw [embedTerm_varFinset, embedTerm_varFinset, varFinset_subst, varFinset_subst]
          exact Finset.biUnion_subset_biUnion_of_subset_left _ (R.vars_rhs_subset _ _ _ hR)
        exact ((hfresh_lp.symm).mono_left hsub_lr).mono_right
          (σ₁.dom_subset_supportVars.trans Finset.subset_union_right)
      have hmgu_c : IsMGU [((embedTerm (l₀.subst ρ₀)).subst σ₁, sub'.subst σ₁)] step.σ := by
        rw [hl_fix, ← hl_emb, ← hsub_eq]
        have hpair := isPairMGU_iff.mp step.hmgu
        refine isMGU_iff.mpr ⟨unifies_iff.mpr fun q hq ↦ ?_, fun τ hτ ↦ ?_⟩
        · rcases List.mem_singleton.mp hq with rfl; exact hpair.1.symm
        · exact hpair.2 τ (unifies_iff.mp hτ _ List.mem_cons_self).symm
      have hstep_su := BQNarrowStep.su (S := S) (R := R)
        (e := replaceAt u' step.p (embedTerm (r₀.subst ρ₀)))
        (σ := σ₁) (δ := ε₁ * posGrade (extSig S) step.p u' step.ruleDeg)
        (List.cons_ne_nil _ _) hmgu_c
      have htwo : BQNarrowStar S R (.state u' [] σ₁ ε₁) step.degree
          (.state (replaceAt u' step.p (embedTerm (r₀.subst ρ₀))) []
            (σ₁.comp step.σ) (ε₁ * step.degree)) := by
        have h12 := QRel.reflTransGen_trans (QRel.reflTransGen_single hstep_lp)
          (QRel.reflTransGen_single hstep_su)
        rwa [mul_one, hdeg_eq] at h12
      let u'' : (extLang S.lang).Term V := replaceAt u' step.p (embedTerm (r₀.subst ρ₀))
      have hu''_subst : u''.subst (σ₁.comp step.σ) = step.target := by
        change (replaceAt u' step.p (embedTerm (r₀.subst ρ₀))).subst (σ₁.comp step.σ) =
          (replaceAt _ step.p (step.r.subst step.ρ)).subst step.σ
        rw [Subst.subst_comp, subst_replaceAt σ₁ hp_pos, hu', hr_fix, hr_emb]
      have hB'' : basicStep B step.p (step.r.subst step.ρ) = nvposFinset u'' := by
        change B.filter (fun q ↦ ¬ step.p <+: q) ∪
            (nvposFinset (step.r.subst step.ρ)).image (step.p ++ ·) =
          nvposFinset (replaceAt u' step.p (embedTerm (r₀.subst ρ₀)))
        rw [nvposFinset_replaceAt hp_pos, hB, hr_emb]
      have hused'' : u''.varFinset ∪ (σ₁.comp step.σ).supportVars ⊆
          used ∪ (step.l.subst step.ρ).varFinset ∪ step.σ.supportVars := by
        refine Finset.union_subset ?_ ?_
        · intro x hx
          rcases (mem_varFinset_iff_exists_subtermAt u'' x).mp hx with ⟨q, hq⟩
          by_cases hpq : step.p <+: q
          · rcases hpq with ⟨q', rfl⟩
            rw [subtermAt_append (subtermAt_replaceAt_self hp_pos)] at hq
            have hxr : x ∈ (embedTerm (r₀.subst ρ₀)).varFinset :=
              (mem_varFinset_iff_exists_subtermAt _ _).mpr ⟨q', hq⟩
            have hsub_lr : (embedTerm (r₀.subst ρ₀)).varFinset ⊆
                (step.l.subst step.ρ).varFinset := by
              rw [hl_emb, embedTerm_varFinset, embedTerm_varFinset,
                varFinset_subst, varFinset_subst]
              exact Finset.biUnion_subset_biUnion_of_subset_left _ (R.vars_rhs_subset _ _ _ hR)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsub_lr hxr))
          · have hqp : ¬ q <+: step.p := by
              intro hqpref
              rcases hqpref with ⟨q', hqq'⟩
              cases q' with
              | nil =>
                rw [List.append_nil] at hqq'
                rw [← hqq'] at hpq
                exact hpq (List.prefix_refl q)
              | cons k r' =>
                have hbad := subtermAt_append hq (q := k :: r')
                rw [subtermAt_var_cons, hqq', subtermAt_replaceAt_self hp_pos] at hbad
                cases hbad
            rw [subtermAt_replaceAt_of_not_prefix hpq hqp] at hq
            have hxu' : x ∈ u'.varFinset := (mem_varFinset_iff_exists_subtermAt u' x).mpr ⟨q, hq⟩
            exact Finset.mem_union_left _
              (Finset.mem_union_left _ (hused (Finset.mem_union_left _ hxu')))
        · refine (Subst.supportVars_comp_subset σ₁ step.σ).trans (Finset.union_subset ?_ ?_)
          · exact (Finset.subset_union_right.trans hused).trans
              (Finset.subset_union_left.trans Finset.subset_union_left)
          · exact Finset.subset_union_right
      rcases basicNarrowing_to_bqNarrow_aux rest u'' (σ₁.comp step.σ) (ε₁ * step.degree)
          (basicStep B step.p (step.r.subst step.ρ))
          (used ∪ (step.l.subst step.ρ).varFinset ∪ step.σ.supportVars)
          hu''_subst hB'' hused'' hbas_rest hstd_rest with
        ⟨s', hrest_bq, hs'_eq, hfin_eq⟩
      refine ⟨s', ?_, ?_, hfin_eq⟩
      · have hall := QRel.reflTransGen_trans htwo hrest_bq
        rwa [Subst.comp_assoc, mul_assoc] at hall
      · rwa [← Subst.comp_assoc]

/-- Lemma `lem:narrowing:relation:to:calculus` (`main.tex:774-805`): every standardized-apart basic
narrowing derivation `t ⇝*_{R, σ, ε} s` (over `ℱ'` using embedded rules of `R`) is simulated by a
`BQNarrow` derivation `t; ∅; Id; 1 ⟹*_ε s'; ∅; σ; ε` with `s' σ = s` and `bpos(s) = nvpos(s')`. -/
theorem basicNarrowing_to_bqNarrow [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : (extLang S.lang).Term V} {σ : Subst (extLang S.lang) V} {ε : Ω}
    (D : NarrowDerivation (extSig S) (embedTRS S R) t σ ε s)
    (hbas : IsBasic D) (hstd : IsStandardizedApart D) :
    ∃ s' : (extLang S.lang).Term V,
      BQNarrowStar S R (.state t [] Subst.id 1) ε (.state s' [] σ ε) ∧
      s'.subst σ = s ∧
      finalBasicPos D = nvposFinset s' := by
  rcases basicNarrowing_to_bqNarrow_aux D t Subst.id 1 (nvposFinset t) t.varFinset
      (Subst.subst_id t) rfl (by rw [Subst.supportVars_id, Finset.union_empty]) hbas hstd with
    ⟨s', hbq, hs', hfin⟩
  rw [Subst.id_comp, one_mul] at hbq
  rw [Subst.id_comp] at hs'
  exact ⟨s', hbq, hs', hfin⟩

/-- Unconditional constraint-factorization lemma: if `BQNarrow` empties the constraint set `C`
from `e; C; σ; δ` to `e'; ∅; σ'; δ'`, then `σ' = σ ∘ θ` for some unifier `θ` of `C`. -/
theorem bqNarrow_unifSetEquations_factor [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {e e' : (extLang S.lang).Term V}
    {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (h : BQNarrowStar S R (.state e C σ δ) ε (.state e' [] σ' δ')) :
    ∃ θ : Subst (extLang S.lang) V, σ' = σ.comp θ ∧ Unifies C θ := by
  rcases QRel.reflTransGen_iff.mp h with ⟨n, hn⟩
  clear h
  induction n generalizing e C σ δ ε with
  | zero =>
    rcases QRel.pow_zero_iff.mp hn with ⟨heq, _⟩
    injection heq with _ hC hσ _
    subst hC; subst hσ
    exact ⟨Subst.id, (Subst.comp_id σ).symm, unifies_iff.mpr fun _ h ↦ nomatch h⟩
  | succ k ih =>
    rcases QRel.pow_succ_iff.mp hn with ⟨mid, ε₁, ε₂, hstep, hrest, _⟩
    cases hstep with
    | lp _ _ _ _ _ _ _ =>
      rcases ih hrest with ⟨θ, hθeq, hθu⟩
      exact ⟨θ, hθeq, unifies_iff.mpr fun p hp ↦
        unifies_iff.mp hθu p (List.mem_cons_of_mem _ hp)⟩
    | @su _ _ _ ρ _ _ hmgu =>
      rcases ih hrest with ⟨θ₁, hθ₁, _⟩
      refine ⟨ρ.comp θ₁, by rw [hθ₁, Subst.comp_assoc], unifies_iff.mpr fun p hp ↦ ?_⟩
      rw [Subst.subst_comp, Subst.subst_comp, unifies_iff.mp (isMGU_iff.mp hmgu).1 p hp]
    | cla _ =>
      cases k with
      | zero => rcases QRel.pow_zero_iff.mp hrest with ⟨hbad, _⟩; cases hbad
      | succ m => rcases QRel.pow_succ_iff.mp hrest with ⟨_, _, _, hbad, _, _⟩; cases hbad
    | con =>
      rcases ih hrest with ⟨θ, hθeq, hθu⟩
      exact ⟨θ, hθeq, unifies_iff.mpr fun p hp ↦
        unifies_iff.mp hθu p (List.mem_cons_of_mem _ hp)⟩

/-- Lemma `lem:unifSetEquations` (`main.tex:813-838`): under the Remark 4 invariant that equations
in `C` are already fixed by `σ` (as guaranteed whenever `C` is built from `∅; Id; 1` via
`BQIdempInv`), any `BQNarrow` derivation emptying `C` yields a unifier `σ'` of `C`. -/
theorem bqNarrow_unifSetEquations [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {e e' : (extLang S.lang).Term V}
    {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (hfix : ∀ p ∈ C, p.1.subst σ = p.1 ∧ p.2.subst σ = p.2)
    (h : BQNarrowStar S R (.state e C σ δ) ε (.state e' [] σ' δ')) :
    Unifies C σ' := by
  rcases bqNarrow_unifSetEquations_factor h with ⟨θ, rfl, hθ⟩
  rw [unifies_iff]
  intro p hp
  rw [Subst.subst_comp, Subst.subst_comp, (hfix p hp).1, (hfix p hp).2]
  exact unifies_iff.mp hθ p hp

/-- Any `BQNarrow` derivation starting from `true` has degree `1` (only `SU` can fire). -/
private theorem bqNarrowStar_from_true_deg [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {C C' : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (h : BQNarrowStar S R (.state trueTerm C σ δ) ε (.state trueTerm C' σ' δ')) :
    ε = 1 := by
  rcases QRel.reflTransGen_iff.mp h with ⟨n, hn⟩
  clear h
  induction n generalizing C σ δ ε with
  | zero =>
    rcases QRel.pow_zero_iff.mp hn with ⟨_, rfl⟩
    rfl
  | succ k ih =>
    rcases QRel.pow_succ_iff.mp hn with ⟨mid, ε₁, ε₂, hstep, hrest, rfl⟩
    cases hstep with
    | lp _ hne _ _ _ _ _ => exact absurd rfl hne
    | su _ _ =>
      rw [ih hrest, one_mul]
    | cla _ =>
      cases k with
      | zero => rcases QRel.pow_zero_iff.mp hrest with ⟨hbad, _⟩; cases hbad
      | succ m => rcases QRel.pow_succ_iff.mp hrest with ⟨_, _, _, hbad, _, _⟩; cases hbad

/-- Unconditional Soundness of `BQNarrow` at the extended-signature level (`main.tex:840-892`):
if `t =? s; C; σ; δ ⟹⁺_ε true; ∅; σ'; δ'`, then `ε ⊢ t σ' =_R s σ'` (no idempotence assumption on
`σ` or `C` is required). -/
theorem bqNarrow_sound_ext [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : (extLang S.lang).Term V}
    {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (h : BQNarrowPlus S R (.state (eqTerm t s) C σ δ) ε (.state trueTerm [] σ' δ')) :
    GradedEq (extSig S) (embedRules S R) ε (t.subst σ') (s.subst σ') := by
  rcases QRel.transGen_iff.mp h with ⟨n, hn⟩
  clear h
  induction n generalizing t s C σ δ ε with
  | zero =>
    rw [QRel.pow_one_iff] at hn
    generalize hc1 : BQConfig.state (eqTerm t s) C σ δ = c1 at hn
    generalize hc2 : BQConfig.state trueTerm [] σ' δ' = c2 at hn
    cases hn with
    | lp _ _ _ _ _ _ _ =>
      injection hc2 with _ hCnil _ _
      exact absurd hCnil.symm (List.cons_ne_nil _ _)
    | su _ _ =>
      injection hc1 with he1 _ _ _
      injection hc2 with he2 _ _ _
      exact absurd (he1.trans he2.symm) (eqTerm_ne_trueTerm t s)
    | cla _ => cases hc2
    | con =>
      injection hc2 with _ hCnil _ _
      exact absurd hCnil.symm (List.cons_ne_nil _ _)
  | succ k ih =>
    rcases QRel.pow_succ_iff.mp hn with ⟨mid, ε₁, ε₂, hstep, hrest, rfl⟩
    generalize hc1 : BQConfig.state (eqTerm t s) C σ δ = c1 at hstep
    cases hstep with
    | @lp e u C₀ σ₀ δ₀ p l r ι ρ _ hp hsub hrule _ _ =>
      cases hc1
      have hrest_star : BQNarrowStar S R
          (.state (replaceAt (eqTerm t s) p (embedTerm (r.subst ρ)))
            (((embedTerm (l.subst ρ)).subst σ, u.subst σ) :: C) σ
            (δ * posGrade (extSig S) p (eqTerm t s) ι))
          ε₂ (.state trueTerm [] σ' δ') :=
        QRel.reflTransGen_iff.mpr ⟨k + 1, hrest⟩
      rcases bqNarrow_unifSetEquations_factor hrest_star with ⟨θ, hσ', hθ⟩
      have hlu_eq : (embedTerm (l.subst ρ)).subst σ' = u.subst σ' := by
        rw [hσ', Subst.subst_comp, Subst.subst_comp]
        exact unifies_iff.mp hθ _ List.mem_cons_self
      cases p with
      | nil =>
        exfalso
        rw [subtermAt_nil, Option.some.injEq] at hsub
        subst hsub
        rw [eqTerm_subst, embedTerm_subst, ← Subst.subst_comp] at hlu_eq
        exact absurd hlu_eq
          (embedTerm_subst_ne_eqTerm (R.lhs_not_var l ι r hrule) _ (t.subst σ') (s.subst σ'))
      | cons idx q =>
        cases idx with
        | zero =>
          rw [subtermAt_eqTerm_left] at hsub
          rw [replaceAt_eqTerm_left] at hrest
          rw [posGrade_eqTerm_left] at hrest ⊢
          have hih := ih hrest
          have hq : q ∈ posFinset t := mem_posFinset_of_subtermAt_eq_some hsub
          have hq' : q ∈ posFinset (t.subst σ') := posFinset_subset_subst σ' hq
          have hax : GradedEq (extSig S) (embedRules S R) ι
              ((embedTerm (l.subst ρ)).subst σ') ((embedTerm (r.subst ρ)).subst σ') := by
            rw [embedTerm_subst, embedTerm_subst, ← Subst.subst_comp, ← Subst.subst_comp]
            exact GradedEq.subst (S := extSig S) ((embedSubst ρ).comp σ')
              (GradedEq.ax (embedRules.of_rule hrule))
          rw [hlu_eq] at hax
          have hctx := hax.context (t := t.subst σ') hq'
          rw [posGrade_subst (extSig S) σ' hq, ← subst_replaceAt σ' hq,
            ← subst_replaceAt σ' hq, replaceAt_self hsub] at hctx
          exact GradedEq.trans hctx hih
        | succ idx' =>
          cases idx' with
          | zero =>
            rw [subtermAt_eqTerm_right] at hsub
            rw [replaceAt_eqTerm_right] at hrest
            rw [posGrade_eqTerm_right] at hrest ⊢
            have hih := ih hrest
            have hq : q ∈ posFinset s := mem_posFinset_of_subtermAt_eq_some hsub
            have hq' : q ∈ posFinset (s.subst σ') := posFinset_subset_subst σ' hq
            have hax : GradedEq (extSig S) (embedRules S R) ι
                ((embedTerm (l.subst ρ)).subst σ') ((embedTerm (r.subst ρ)).subst σ') := by
              rw [embedTerm_subst, embedTerm_subst, ← Subst.subst_comp, ← Subst.subst_comp]
              exact GradedEq.subst (S := extSig S) ((embedSubst ρ).comp σ')
                (GradedEq.ax (embedRules.of_rule hrule))
            rw [hlu_eq] at hax
            have hctx := hax.context (t := s.subst σ') hq'
            rw [posGrade_subst (extSig S) σ' hq, ← subst_replaceAt σ' hq,
              ← subst_replaceAt σ' hq, replaceAt_self hsub] at hctx
            have htr := GradedEq.trans hih hctx.sym
            rwa [mul_comm] at htr
          | succ m =>
            rw [subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub
            cases hsub
    | su _ _ =>
      cases hc1
      rw [one_mul]
      exact ih hrest
    | cla _ =>
      rcases QRel.pow_succ_iff.mp hrest with ⟨_, _, _, hbad, _, _⟩
      cases hbad
    | @con a b C₀ σ₀ δ₀ =>
      injection hc1 with heq hCeq hσeq hδeq
      rcases eqTerm_inj heq with ⟨rfl, rfl⟩
      subst hCeq; subst hσeq; subst hδeq
      have hrest_star : BQNarrowStar S R
          (.state trueTerm ((t.subst σ, s.subst σ) :: C) σ δ) ε₂ (.state trueTerm [] σ' δ') :=
        QRel.reflTransGen_iff.mpr ⟨k + 1, hrest⟩
      have hε₂ : ε₂ = 1 := bqNarrowStar_from_true_deg hrest_star
      rcases bqNarrow_unifSetEquations_factor hrest_star with ⟨θ, hσ', hθ⟩
      have hts : t.subst σ' = s.subst σ' := by
        rw [hσ', Subst.subst_comp, Subst.subst_comp]
        exact unifies_iff.mp hθ _ List.mem_cons_self
      rw [hε₂, one_mul, hts]
      exact GradedEq.refl _

/-- Invariant: embeddedness of `e`, `C`, and `σ` along a non-root `BQNarrow` derivation. -/
private def BQEmbeddedInv {L : FirstOrder.Language.{v, w}}
    (cfg : BQConfig Ω L V) : Prop :=
  match cfg with
  | .fail => True
  | .state e C σ _ =>
      ((∃ a b : L.Term V, e = eqTerm (embedTerm a) (embedTerm b)) ∨ e = trueTerm) ∧
      (∀ p ∈ C, (∃ a : L.Term V, p.1 = embedTerm a) ∧ (∃ b : L.Term V, p.2 = embedTerm b)) ∧
      (∀ x : V, ∃ w : L.Term V, σ x = embedTerm w)

/-- Theorem (Soundness of `BQNarrow`, `main.tex:840-892`) descended to the original signature `S`:
if `t =? s; C; σ; δ ⟹⁺_ε true; ∅; σ'; δ'` with embedded initial `C, σ`, then `σ'` factors as
`embedSubst σ₀` for a genuine `(R, ε)`-unifier `σ₀ : Subst S.lang V` of `t` and `s`. -/
theorem bqNarrow_sound [IsIntegralQuantale Ω] [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V}
    {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
    {σ σ' : Subst (extLang S.lang) V} {δ δ' ε : Ω}
    (hC : ∀ p ∈ C, (∃ a : S.lang.Term V, p.1 = embedTerm a) ∧
      (∃ b : S.lang.Term V, p.2 = embedTerm b))
    (hσ : ∀ x : V, ∃ w : S.lang.Term V, σ x = embedTerm w)
    (h : BQNarrowPlus S R (.state (eqTerm (embedTerm t) (embedTerm s)) C σ δ) ε
      (.state trueTerm [] σ' δ')) :
    ∃ σ₀ : Subst S.lang V, σ' = embedSubst σ₀ ∧ IsEUnifier S R.rules ε t s σ₀ := by
  have hext := bqNarrow_sound_ext h
  have hwalk : ∀ {n : ℕ} {e : (extLang S.lang).Term V}
      {C : List ((extLang S.lang).Term V × (extLang S.lang).Term V)}
      {σ : Subst (extLang S.lang) V} {δ ε : Ω},
      BQEmbeddedInv (Ω := Ω) (.state e C σ δ) →
      QRel.pow (BQNarrowStep S R) n (.state e C σ δ) ε (.state trueTerm [] σ' δ') →
      ∀ x : V, ∃ w : S.lang.Term V, σ' x = embedTerm w := by
    intro n
    induction n with
    | zero =>
      intro e C σ δ ε hinv h0
      rcases QRel.pow_zero_iff.mp h0 with ⟨heq, _⟩
      injection heq with _ _ hσeq _
      subst hσeq
      exact hinv.2.2
    | succ k ih =>
      intro e C σ δ ε hinv hk
      rcases QRel.pow_succ_iff.mp hk with ⟨mid, ε₁, ε₂, hstep, hrest, _⟩
      cases hstep with
      | @lp e u C σ δ p l r ι ρ hne hp hsub hrule _ _ =>
        rcases hinv with ⟨he, hC_i, hσ_i⟩
        rcases exists_embedSubst_of_range hσ_i with ⟨σ₀, rfl⟩
        rcases he with ⟨a, b, rfl⟩ | rfl
        · cases p with
          | nil =>
            exfalso
            have hrest_star : BQNarrowStar S R
                (.state (replaceAt (eqTerm (embedTerm a) (embedTerm b)) [] (embedTerm (r.subst ρ)))
                  (((embedTerm (l.subst ρ)).subst (embedSubst σ₀),
                    u.subst (embedSubst σ₀)) :: C) (embedSubst σ₀)
                  (δ * posGrade (extSig S) [] (eqTerm (embedTerm a) (embedTerm b)) ι))
                ε₂ (.state trueTerm [] σ' δ') :=
              QRel.reflTransGen_iff.mpr ⟨k, hrest⟩
            rcases bqNarrow_unifSetEquations_factor hrest_star with ⟨θ, hσeq, hθ⟩
            have hlu : (embedTerm (l.subst ρ)).subst σ' = u.subst σ' := by
              rw [hσeq, Subst.subst_comp, Subst.subst_comp]
              exact unifies_iff.mp hθ _ List.mem_cons_self
            rw [subtermAt_nil, Option.some.injEq] at hsub
            subst hsub
            rw [eqTerm_subst, embedTerm_subst, ← Subst.subst_comp] at hlu
            exact absurd hlu
              (embedTerm_subst_ne_eqTerm (R.lhs_not_var l ι r hrule) _
                ((embedTerm a).subst σ') ((embedTerm b).subst σ'))
          | cons idx q =>
            cases idx with
            | zero =>
              rw [subtermAt_eqTerm_left, embedTerm_subtermAt] at hsub
              cases haq : subtermAt a q with
              | none => rw [haq, Option.map_none] at hsub; cases hsub
              | some u₀ =>
                rw [haq, Option.map_some, Option.some.injEq] at hsub
                subst hsub
                rw [replaceAt_eqTerm_left, ← embedTerm_replaceAt] at hrest
                refine ih ⟨Or.inl ⟨_, b, rfl⟩, fun pair hpair ↦ ?_, hσ_i⟩ hrest
                rcases List.mem_cons.mp hpair with rfl | hmem
                · exact ⟨⟨(l.subst ρ).subst σ₀, (embedTerm_subst _ _).symm⟩,
                    ⟨u₀.subst σ₀, (embedTerm_subst _ _).symm⟩⟩
                · exact hC_i pair hmem
            | succ idx' =>
              cases idx' with
              | zero =>
                rw [subtermAt_eqTerm_right, embedTerm_subtermAt] at hsub
                cases hbq : subtermAt b q with
                | none => rw [hbq, Option.map_none] at hsub; cases hsub
                | some u₀ =>
                  rw [hbq, Option.map_some, Option.some.injEq] at hsub
                  subst hsub
                  rw [replaceAt_eqTerm_right, ← embedTerm_replaceAt] at hrest
                  refine ih ⟨Or.inl ⟨a, _, rfl⟩, fun pair hpair ↦ ?_, hσ_i⟩ hrest
                  rcases List.mem_cons.mp hpair with rfl | hmem
                  · exact ⟨⟨(l.subst ρ).subst σ₀, (embedTerm_subst _ _).symm⟩,
                      ⟨u₀.subst σ₀, (embedTerm_subst _ _).symm⟩⟩
                  · exact hC_i pair hmem
              | succ m =>
                rw [subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub
                cases hsub
        · exact absurd rfl hne
      | @su e C σ ρ δ _ hmgu =>
        rcases hinv with ⟨he, hC_i, hσ_i⟩
        rcases exists_embedSubst_of_range hσ_i with ⟨σ₀, rfl⟩
        rcases exists_embedSubst_of_range (mgu_embedded_range hC_i hmgu) with ⟨ρ₀, rfl⟩
        refine ih ⟨he, (fun _ hm ↦ absurd hm List.not_mem_nil), fun x ↦ ?_⟩ hrest
        refine ⟨(σ₀ x).subst ρ₀, ?_⟩
        rw [Subst.comp_apply, embedSubst_apply, ← embedTerm_subst]
      | cla _ =>
        cases k with
        | zero => rcases QRel.pow_zero_iff.mp hrest with ⟨hbad, _⟩; cases hbad
        | succ m => rcases QRel.pow_succ_iff.mp hrest with ⟨_, _, _, hbad, _, _⟩; cases hbad
      | @con a b C σ δ =>
        rcases hinv with ⟨he, hC_i, hσ_i⟩
        rcases exists_embedSubst_of_range hσ_i with ⟨σ₀, rfl⟩
        rcases he with ⟨a₀, b₀, heq⟩ | hbad
        · rcases eqTerm_inj heq with ⟨rfl, rfl⟩
          refine ih ⟨Or.inr rfl, fun pair hpair ↦ ?_, hσ_i⟩ hrest
          rcases List.mem_cons.mp hpair with rfl | hmem
          · exact ⟨⟨a₀.subst σ₀, (embedTerm_subst _ _).symm⟩,
              ⟨b₀.subst σ₀, (embedTerm_subst _ _).symm⟩⟩
          · exact hC_i pair hmem
        · exact absurd hbad (eqTerm_ne_trueTerm a b)
  rcases QRel.transGen_iff.mp h with ⟨k, hk⟩
  rcases exists_embedSubst_of_range (hwalk ⟨Or.inl ⟨t, s, rfl⟩, hC, hσ⟩ hk) with ⟨σ₀, hσ'_eq⟩
  refine ⟨σ₀, hσ'_eq, ?_⟩
  rw [hσ'_eq, ← embedTerm_subst, ← embedTerm_subst] at hext
  exact isEUnifier_iff.mpr (gradedEq_embedRules_descend hext)

/-- Corollary `cor:soundness` (`main.tex:894-896`): if
`t =? s; ∅; Id; 1 ⟹*_ε true; ∅; σ; ε`, then `σ` factors as `embedSubst σ₀` where `σ₀` is an
`(R, ε)`-unifier of `t` and `s`. -/
theorem bqNarrow_sound_unifier [IsIntegralQuantale Ω] [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    {t s : S.lang.Term V} {σ : Subst (extLang S.lang) V} {ε : Ω}
    (h : BQNarrowStar S R (.state (eqTerm (embedTerm t) (embedTerm s)) [] Subst.id 1) ε
      (.state trueTerm [] σ ε)) :
    ∃ σ₀ : Subst S.lang V, σ = embedSubst σ₀ ∧ IsEUnifier S R.rules ε t s σ₀ := by
  rcases QRel.reflTransGen_iff_diag_or_transGen.mp h with h0 | hplus
  · rcases QRel.diag_iff.mp h0 with ⟨heq, _⟩
    injection heq with hbad _ _ _
    exact absurd hbad (eqTerm_ne_trueTerm _ _)
  · exact bqNarrow_sound (fun _ hm ↦ absurd hm List.not_mem_nil)
      (fun x ↦ ⟨.var x, by rw [Subst.id_apply, embedTerm_var]⟩) hplus

end BQNarrowCalculus

end Papers.arxiv_2507_19630
