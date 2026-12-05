module

/- Source paper attribution (adapted work):
Yichi Xu, Daniel J. Dougherty, and Rose Bohrer,
"A Coq Formalization of Unification Modulo Exclusive-Or", arXiv:2502.09225 (2025-02-13),
EPTCS 416, 2025, pp. 267-273, doi:10.4204/EPTCS.416.23, https://arxiv.org/abs/2502.09225.
Copyright © 2025 Yichi Xu, Daniel J. Dougherty, and Rose Bohrer.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2502_09225.ListTerm

/-!
# XOR Unification Rewrite System, Algorithm, Soundness, Completeness, MGU, and Idempotence

Formalizes the modified Liu–Lynch inference rules (`Trivial` and `Variable Substitution`), the
terminating XOR unification algorithm `xorUnification`, and all five headline theorems of
Section 4.3:

* **Inference rules (`RewriteStep`) and state invariant (`IsValidState`)**:
  * `XORUnification.RewriteStep`: the two-rule state transition relation on pairs
    `Γ ‖ Λ` (zero-RHS equations `Γ : List LTerm` and solved bindings `Λ : SolvedBindings`),
    capturing **Trivial** deletion of `[]` (`0 ≈ 0`) and **Variable Substitution** eliminating
    `x ⊕ S ≈ 0` (`x ∉ S`) across both `Γ` and `Λ`.
  * `XORUnification.IsValidState`: state invariant requiring every equation in `Γ` to be
    canonical, `Λ` to be in solved form (`IsSolvedForm`), and keys of `Λ` to be disjoint from all
    variables appearing in `Γ`.
  * `XORUnification.RewriteStep.preserves_solves`,
    `XORUnification.RewriteStep.preserves_isValidState`: invariance of unifier sets and state
    well-formedness under every inference step.
* **Executable XOR unification algorithm (`xorUnification`)**:
  * `XORUnification.problemToLTerms`, `XORUnification.solvedToSubst`,
    `XORUnification.unifyLoop`, `XORUnification.xorUnification`: converts input equations
    `t₁ ≈? t₂` to normalized `t₁ ⊕ t₂ ≈? 0` list terms, applies the first applicable inference rule
    (deleting `[]` or substituting on the first solvable equation) until no rule applies, and
    returns `some (solvedToSubst Λ)` if `Γ = []` and `none` otherwise.
* **Correctness, MGU, idempotence, and completeness theorems**:
  * `XORUnification.xorUnification_solves`: if `xorUnification ps = some σ`, then
    `SolvesProblems σ ps`.
  * `XORUnification.xorUnification_mgu`: if `xorUnification ps = some σ`, then `IsMGU σ ps`.
  * `XORUnification.xorUnification_idpt`: if `xorUnification ps = some σ`, then
    `σ.IsIdempotent` (with syntactic idempotence `XORUnification.xorUnification_strictIdempotent`).
  * `XORUnification.unifiable_return_sub`: if `ProblemsUnifiable ps`, then
    `∃ σ, xorUnification ps = some σ`.
  * `XORUnification.not_unifiable_return_none`: if `¬ ProblemsUnifiable ps`, then
    `xorUnification ps = none`.

## Source correspondence

* Section 3, Equations (2)–(3) (**Trivial** and **Variable Substitution** inference rules
  on `Γ ‖ Λ`): `XORUnification.RewriteStep`, `XORUnification.unifyLoop`.
* Section 4.3, Figure 3: `XORUnification.xorUnification_solves`,
  `XORUnification.xorUnification_mgu`, `XORUnification.xorUnification_idpt`.
* Section 4.3, Figure 4: `XORUnification.unifiable_return_sub`,
  `XORUnification.not_unifiable_return_none`.

## Formalization Notes

None.
-/

@[expose] public section

namespace XORUnification

/-! ### 1. Solved-Form Bindings, State `Γ ‖ Λ`, and Inference Rules -/

/-- A list of solved bindings `(x, S)` representing `x ≈ S`. -/
abbrev SolvedBindings := List (Var × LTerm)

/-- Interprets a list of solved bindings `Λ` as equations `(Term.var p.1, normalListToTerm p.2)`. -/
def solvedToProblems (Λ : SolvedBindings) : Problems :=
  Λ.map fun p ↦ (Term.var p.1, normalListToTerm p.2)

@[simp]
theorem solvedToProblems_nil : solvedToProblems [] = [] := rfl

@[simp]
theorem solvedToProblems_cons (p : Var × LTerm) (Λ : SolvedBindings) :
    solvedToProblems (p :: Λ) = (Term.var p.1, normalListToTerm p.2) :: solvedToProblems Λ := rfl

/-- Interprets a solved-form association list `Λ` directly as a `Subst`. -/
def solvedToSubst (Λ : SolvedBindings) : Subst :=
  Subst.ofAssocList (Λ.map fun p ↦ (p.1, normalListToTerm p.2))

@[simp]
theorem solvedToSubst_nil : solvedToSubst [] = Subst.id := rfl

@[simp]
theorem solvedToSubst_cons (p : Var × LTerm) (Λ : SolvedBindings) (v : Var) :
    solvedToSubst (p :: Λ) v = if p.1 = v then normalListToTerm p.2 else solvedToSubst Λ v := by
  simp only [solvedToSubst, List.map_cons, Subst.ofAssocList_cons]

/-- Interprets a list of reduced zero-RHS equations `Γ` as `Problems` of the form
`listToTerm l ≈ 0`. -/
def ltermsToProblems (Γ : List LTerm) : Problems :=
  Γ.map fun l ↦ (listToTerm l, zeroTerm)

@[simp]
theorem ltermsToProblems_nil : ltermsToProblems [] = [] := rfl

@[simp]
theorem ltermsToProblems_cons (l : LTerm) (Γ : List LTerm) :
    ltermsToProblems (l :: Γ) = (listToTerm l, zeroTerm) :: ltermsToProblems Γ := rfl

/-- Converts a unification problem `ps` into normalized zero-RHS `LTerm`s (`t₁ ⊕ t₂ ≈ 0`). -/
def problemToLTerms (ps : Problems) : List LTerm :=
  ps.map fun e ↦ normalizeTermToLTerm (Term.oplus e.1 e.2)

@[simp]
theorem problemToLTerms_nil : problemToLTerms [] = [] := rfl

@[simp]
theorem problemToLTerms_cons (e : Equation) (ps : Problems) :
    problemToLTerms (e :: ps) = normalizeTermToLTerm (Term.oplus e.1 e.2) :: problemToLTerms ps :=
  rfl

/-- Every `LTerm` produced by `problemToLTerms ps` is canonical. -/
theorem forall_isCanonical_problemToLTerms (ps : Problems) :
    ∀ l ∈ problemToLTerms ps, IsCanonical l := by
  intro l hl
  rw [problemToLTerms, List.mem_map] at hl
  rcases hl with ⟨e, _, rfl⟩
  exact isCanonical_normalizeTermToLTerm _

/-- A substitution solves `ps` if and only if it solves `ltermsToProblems (problemToLTerms ps)`. -/
theorem solvesProblems_ltermsToProblems_problemToLTerms_iff {σ : Subst} {ps : Problems} :
    SolvesProblems σ (ltermsToProblems (problemToLTerms ps)) ↔ SolvesProblems σ ps := by
  induction ps with
  | nil => simp
  | cons e ps ih =>
    rw [problemToLTerms_cons, ltermsToProblems_cons, solvesProblems_cons, solvesProblems_cons, ih]
    refine and_congr_left' ?_
    rw [solvesEquation_iff, solvesEquation_iff, ← Eqv.oplus_eqv_zero_iff (t₁ := e.1.subst σ),
      ← Term.subst_oplus]
    have h1 := Eqv.subst_compat (σ := σ) (listToTerm_normalizeTermToLTerm (Term.oplus e.1 e.2))
    exact ⟨fun h ↦ h1.symm.trans h, fun h ↦ h1.trans h⟩

/-- Solved-form invariant on `Λ`: distinct keys, canonical RHSs, and no key variable of `Λ` occurs
inside any RHS term of `Λ`. -/
def IsSolvedForm (Λ : SolvedBindings) : Prop :=
  (Λ.map Prod.fst).Nodup ∧
  (∀ p ∈ Λ, IsCanonical p.2) ∧
  (∀ p ∈ Λ, ∀ q ∈ Λ, Atom.var p.1 ∉ q.2)

@[simp]
theorem isSolvedForm_nil : IsSolvedForm [] :=
  ⟨List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h),
    fun _ h ↦ False.elim (List.not_mem_nil h)⟩

private theorem solvedToSubst_eq_of_mem_of_nodup {Λ : SolvedBindings}
    (hnodup : (Λ.map Prod.fst).Nodup) {p : Var × LTerm} (hp : p ∈ Λ) :
    solvedToSubst Λ p.1 = normalListToTerm p.2 := by
  induction Λ with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with rfl | hrest
    · simp only [solvedToSubst_cons, ↓reduceIte]
    · have hne : q.1 ≠ p.1 := by
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨p, hrest, rfl⟩
      rw [solvedToSubst_cons, ite_eq_right hne]
      exact ih hnodup.2 hrest

private theorem solvedToSubst_eq_var_of_not_key {Λ : SolvedBindings} {v : Var}
    (hv : ∀ p ∈ Λ, p.1 ≠ v) : solvedToSubst Λ v = Term.var v := by
  refine Subst.ofAssocList_eq_var_of_forall_ne ?_
  intro r hr heq
  rw [List.mem_map] at hr
  rcases hr with ⟨q, hq, rfl⟩
  exact hv q hq heq

/-- If `Λ` is in `IsSolvedForm`, then `solvedToSubst Λ` solves every binding in `Λ`. -/
theorem IsSolvedForm.solves_solvedToProblems {Λ : SolvedBindings} (h : IsSolvedForm Λ) :
    SolvesProblems (solvedToSubst Λ) (solvedToProblems Λ) := by
  intro e he
  rw [solvedToProblems, List.mem_map] at he
  rcases he with ⟨p, hp, rfl⟩
  rw [solvesEquation_iff, Term.subst_var, solvedToSubst_eq_of_mem_of_nodup h.1 hp]
  have hfix : (normalListToTerm p.2).subst (solvedToSubst Λ) = normalListToTerm p.2 := by
    refine (Term.subst_eq_of_eq_on_vars (σ₂ := Subst.id) fun v hv ↦ ?_).trans (Term.subst_id _)
    rw [mem_vars_normalListToTerm_iff] at hv
    refine solvedToSubst_eq_var_of_not_key fun q hq heq ↦ ?_
    rw [← heq] at hv
    exact h.2.2 q hq p hp hv
  rw [hfix]

/-- If `Λ` is in `IsSolvedForm`, then `solvedToSubst Λ` is strictly idempotent (`σ ∘ σ = σ`). -/
theorem IsSolvedForm.isStrictIdempotent_solvedToSubst {Λ : SolvedBindings} (h : IsSolvedForm Λ) :
    (solvedToSubst Λ).IsStrictIdempotent := by
  rw [Subst.isStrictIdempotent_iff]
  intro v
  by_cases hv : ∃ p ∈ Λ, p.1 = v
  · rcases hv with ⟨p, hp, rfl⟩
    rw [solvedToSubst_eq_of_mem_of_nodup h.1 hp]
    refine (Term.subst_eq_of_eq_on_vars (σ₂ := Subst.id) fun u hu ↦ ?_).trans (Term.subst_id _)
    rw [mem_vars_normalListToTerm_iff] at hu
    refine solvedToSubst_eq_var_of_not_key fun q hq heq ↦ ?_
    rw [← heq] at hu
    exact h.2.2 q hq p hp hu
  · have hnone : solvedToSubst Λ v = Term.var v :=
      solvedToSubst_eq_var_of_not_key fun q hq heq ↦ hv ⟨q, hq, heq⟩
    rw [hnone, Term.subst_var, hnone]

/-- Any unifier `τ` that solves `solvedToProblems Λ` witnesses `MoreGeneral (solvedToSubst Λ) τ`. -/
theorem moreGeneral_solvedToSubst_of_solves {Λ : SolvedBindings} {τ : Subst}
    (hτ : SolvesProblems τ (solvedToProblems Λ)) :
    MoreGeneral (solvedToSubst Λ) τ := by
  refine ⟨τ, fun v ↦ ?_⟩
  rw [Subst.comp_apply]
  by_cases hv : ∃ p ∈ Λ, p.1 = v
  · rcases hv with ⟨p, hp, rfl⟩
    have hval : ∃ q ∈ Λ, q.1 = p.1 ∧ solvedToSubst Λ p.1 = normalListToTerm q.2 := by
      clear hτ
      induction Λ with
      | nil => cases hp
      | cons q rest ih =>
        by_cases hqp : q.1 = p.1
        · exact ⟨q, List.mem_cons_self, hqp, by simp only [solvedToSubst_cons, hqp, ↓reduceIte]⟩
        · have hp_rest : p ∈ rest := (List.mem_cons.mp hp).resolve_left fun hEq ↦ hqp (hEq ▸ rfl)
          rcases ih hp_rest with ⟨q', hq', hq'p, heqv⟩
          exact ⟨q', List.mem_cons_of_mem q hq', hq'p,
            by rw [solvedToSubst_cons, ite_eq_right hqp, heqv]⟩
    rcases hval with ⟨q, hq, hqp, hsub⟩
    have hsol_q : Eqv (τ q.1) ((normalListToTerm q.2).subst τ) := by
      have := hτ _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simpa [solvesEquation_iff] using this
    rw [hsub, ← hqp]
    exact hsol_q.symm
  · have hnone : solvedToSubst Λ v = Term.var v :=
      solvedToSubst_eq_var_of_not_key fun q hq heq ↦ hv ⟨q, hq, heq⟩
    rw [hnone, Term.subst_var]

/-- Inference state `Γ ‖ Λ` consisting of active zero-RHS equations `Γ` and solved bindings
`Λ`. -/
abbrev UnifyState := List LTerm × SolvedBindings

/-- Well-formedness invariant on a unification state `st = (Γ, Λ)`: every equation in `Γ` is
canonical, `Λ` is in solved form, and no solved key variable of `Λ` occurs anywhere in `Γ`. -/
def IsValidState (st : UnifyState) : Prop :=
  (∀ m ∈ st.1, IsCanonical m) ∧
  IsSolvedForm st.2 ∧
  (∀ p ∈ st.2, ∀ m ∈ st.1, Atom.var p.1 ∉ m)

/-- Every initial state `(problemToLTerms ps, [])` satisfies `IsValidState`. -/
theorem isValidState_init (ps : Problems) : IsValidState (problemToLTerms ps, []) :=
  ⟨forall_isCanonical_problemToLTerms ps, isSolvedForm_nil,
    fun _ h ↦ False.elim (List.not_mem_nil h)⟩

/-- Two-rule XOR unification rewrite step on `Γ ‖ Λ`:
* `trivial`: deletes a solved equation `[]` (`0 ≈ 0`) from `Γ`.
* `varSubst`: picks an equation `l ∈ Γ` containing variable `x`, sets `S := l.erase (Atom.var x)`
  (so `x ∉ S` when `l` is canonical), applies `{x ↦ S}` to all remaining equations in `Γ` and all
  RHSs in `Λ`, and adds `(x, S)` to `Λ`. -/
inductive RewriteStep : UnifyState → UnifyState → Prop
  | trivial (Γ₁ Γ₂ : List LTerm) (Λ : SolvedBindings) :
      RewriteStep (Γ₁ ++ [] :: Γ₂, Λ) (Γ₁ ++ Γ₂, Λ)
  | varSubst (Γ₁ Γ₂ : List LTerm) (Λ : SolvedBindings) (l : LTerm) (x : Var) :
      Atom.var x ∈ l →
      IsCanonical l →
      RewriteStep (Γ₁ ++ l :: Γ₂, Λ)
        (((Γ₁ ++ Γ₂).map (ltermSubst x (l.erase (Atom.var x)))),
          (x, l.erase (Atom.var x)) ::
            Λ.map fun p ↦ (p.1, ltermSubst x (l.erase (Atom.var x)) p.2))

private theorem solvesProblems_solvedToProblems_map_iff {σ : Subst} {x : Var} {s : LTerm}
    (hx : Eqv (σ x) ((normalListToTerm s).subst σ)) (Λ : SolvedBindings) :
    SolvesProblems σ (solvedToProblems (Λ.map fun p ↦ (p.1, ltermSubst x s p.2))) ↔
      SolvesProblems σ (solvedToProblems Λ) := by
  induction Λ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, solvedToProblems_cons, solvesProblems_cons, ih]
    refine and_congr_left' ?_
    simp only [solvesEquation_iff, Term.subst_var]
    have hsubst := Eqv.subst_compat (σ := σ) (normalListToTerm_ltermSubst x s p.2)
    have hcomp := Eqv.subst_of_single_eqv (t := normalListToTerm p.2) hx
    have hbridge : Eqv ((normalListToTerm (ltermSubst x s p.2)).subst σ)
        ((normalListToTerm p.2).subst σ) := hsubst.trans hcomp
    exact ⟨fun h ↦ h.trans hbridge, fun h ↦ h.trans hbridge.symm⟩

/-- Every inference step preserves the exact set of solutions `σ` of `Γ ‖ Λ`. -/
theorem RewriteStep.preserves_solves {st₁ st₂ : UnifyState} (hstep : RewriteStep st₁ st₂)
    (σ : Subst) :
    (SolvesProblems σ (ltermsToProblems st₁.1) ∧ SolvesProblems σ (solvedToProblems st₁.2)) ↔
      (SolvesProblems σ (ltermsToProblems st₂.1) ∧ SolvesProblems σ (solvedToProblems st₂.2)) := by
  cases hstep with
  | trivial Γ₁ Γ₂ Λ =>
    simp only [ltermsToProblems, List.map_append, List.map_cons, solvesProblems_append,
      solvesProblems_cons, solvesEquation_iff, listToTerm_nil, Term.subst_zeroTerm, eqv_self,
      true_and]
  | varSubst Γ₁ Γ₂ Λ l x hx _ =>
    set s := l.erase (Atom.var x)
    have hx_eqv : Eqv (listToTerm l) (Term.oplus (Term.var x) (normalListToTerm s)) := by
      have h1 : LEqv l (Atom.var x :: s) := (leqv_cons_erase_of_mem hx).symm
      exact (Eqv.of_leqv_listToTerm h1).trans
        (Eqv.oplus_compat_right _ (normalListToTerm_eqv_listToTerm s).symm)
    have hsol_l : SolvesEquation σ (listToTerm l, zeroTerm) ↔
        Eqv (σ x) ((normalListToTerm s).subst σ) := by
      rw [solvesEquation_iff, Term.subst_zeroTerm]
      have hsub := Eqv.subst_compat (σ := σ) hx_eqv
      rw [Term.subst_oplus, Term.subst_var] at hsub
      exact ⟨fun h ↦ Eqv.oplus_eqv_zero_iff.mp (hsub.symm.trans h),
        fun h ↦ hsub.trans (Eqv.oplus_eqv_zero_iff.mpr h)⟩
    have hl_mid : SolvesProblems σ (ltermsToProblems (Γ₁ ++ l :: Γ₂)) ↔
        SolvesEquation σ (listToTerm l, zeroTerm) ∧
          SolvesProblems σ (ltermsToProblems (Γ₁ ++ Γ₂)) := by
      simp only [ltermsToProblems, List.map_append, List.map_cons, solvesProblems_append,
        solvesProblems_cons]
      tauto
    have hmap_Γ : Eqv (σ x) ((normalListToTerm s).subst σ) →
        (SolvesProblems σ (ltermsToProblems ((Γ₁ ++ Γ₂).map (ltermSubst x s))) ↔
          SolvesProblems σ (ltermsToProblems (Γ₁ ++ Γ₂))) := by
      intro hxσ
      induction (Γ₁ ++ Γ₂) with
      | nil => simp
      | cons m rest ihm =>
        simp only [List.map_cons, ltermsToProblems_cons, solvesProblems_cons, ihm]
        refine and_congr_left' ?_
        simp only [solvesEquation_iff, Term.subst_zeroTerm]
        have h1 := Eqv.subst_compat (σ := σ) (listToTerm_ltermSubst x s m)
        have h2 : Eqv ((listToTerm m).subst (Subst.single x (listToTerm s)))
            ((listToTerm m).subst (Subst.single x (normalListToTerm s))) :=
          Eqv.subst_congr fun v ↦ by
            by_cases hv : v = x
            · subst hv
              simp only [Subst.single_apply_self]
              exact (normalListToTerm_eqv_listToTerm s).symm
            · simp only [Subst.single_apply_ne _ hv, eqv_self]
        have h3 := Eqv.subst_of_single_eqv (t := listToTerm m) hxσ
        have hbridge : Eqv ((listToTerm (ltermSubst x s m)).subst σ)
            ((listToTerm m).subst σ) := (h1.trans (Eqv.subst_compat h2)).trans h3
        exact ⟨fun h ↦ hbridge.symm.trans h, fun h ↦ hbridge.trans h⟩
    constructor
    · rintro ⟨hΓ, hΛ⟩
      rw [hl_mid, hsol_l] at hΓ
      rcases hΓ with ⟨hxσ, hΓrest⟩
      refine ⟨(hmap_Γ hxσ).mpr hΓrest, ?_⟩
      rw [solvedToProblems_cons, solvesProblems_cons]
      refine ⟨?_, (solvesProblems_solvedToProblems_map_iff hxσ Λ).mpr hΛ⟩
      simpa only [solvesEquation_iff, Term.subst_var] using hxσ
    · rintro ⟨hΓ', hΛ'⟩
      rw [solvedToProblems_cons, solvesProblems_cons] at hΛ'
      rcases hΛ' with ⟨hxσ', hΛrest⟩
      have hxσ : Eqv (σ x) ((normalListToTerm s).subst σ) := by
        simpa only [solvesEquation_iff, Term.subst_var] using hxσ'
      rw [hl_mid, hsol_l]
      refine ⟨⟨hxσ, (hmap_Γ hxσ).mp hΓ'⟩,
        (solvesProblems_solvedToProblems_map_iff hxσ Λ).mp hΛrest⟩

/-- Every inference step preserves `IsValidState`. -/
theorem RewriteStep.preserves_isValidState {st₁ st₂ : UnifyState} (hstep : RewriteStep st₁ st₂)
    (hvalid : IsValidState st₁) : IsValidState st₂ := by
  rcases hvalid with ⟨hΓ, hΛ, hdisj⟩
  cases hstep with
  | trivial Γ₁ Γ₂ Λ =>
    have hmem : ∀ m ∈ Γ₁ ++ Γ₂, m ∈ Γ₁ ++ [] :: Γ₂ := by
      intro m hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact List.mem_append_left _ hm1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2)
    exact ⟨fun m hm ↦ hΓ m (hmem m hm), hΛ, fun p hp m hm ↦ hdisj p hp m (hmem m hm)⟩
  | varSubst Γ₁ Γ₂ Λ l x hx hl =>
    set s := l.erase (Atom.var x)
    have hxs : Atom.var x ∉ s := not_mem_erase_of_isCanonical hl
    have hs_can : IsCanonical s := isCanonical_erase hl
    have hl_in : l ∈ Γ₁ ++ l :: Γ₂ := List.mem_append_right _ List.mem_cons_self
    have hx_not_key : ∀ p ∈ Λ, p.1 ≠ x := by
      intro p hp heq
      rw [← heq] at hx
      exact hdisj p hp l hl_in hx
    have hs_disj_keys : ∀ p ∈ Λ, Atom.var p.1 ∉ s := by
      intro p hp hmem
      exact hdisj p hp l hl_in (List.mem_of_mem_erase hmem)
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro m hm
      rw [List.mem_map] at hm
      rcases hm with ⟨_, _, rfl⟩
      exact isCanonical_ltermSubst x s _
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hxmem
        rw [List.mem_map] at hxmem
        rcases hxmem with ⟨p, hp, hpx⟩
        rw [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        exact hx_not_key q hq hpx
      · have hcomp : (fun p : Var × LTerm ↦ p.1) ∘ (fun p ↦ (p.1, ltermSubst x s p.2)) =
            Prod.fst := rfl
        rw [List.map_map, hcomp]
        exact hΛ.1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpmap
      · exact hs_can
      · rw [List.mem_map] at hpmap
        rcases hpmap with ⟨q, _, rfl⟩
        exact isCanonical_ltermSubst x s q.2
    · intro p hp q hq hmem
      rcases List.mem_cons.mp hp with rfl | hpmap
      · rcases List.mem_cons.mp hq with rfl | hqmap
        · exact hxs hmem
        · rw [List.mem_map] at hqmap
          rcases hqmap with ⟨q', _, rfl⟩
          exact not_mem_var_ltermSubst hxs hmem
      · rw [List.mem_map] at hpmap
        rcases hpmap with ⟨p', hp', rfl⟩
        rcases List.mem_cons.mp hq with rfl | hqmap
        · exact hs_disj_keys p' hp' hmem
        · rw [List.mem_map] at hqmap
          rcases hqmap with ⟨q', hq', rfl⟩
          dsimp only at hmem
          rcases mem_var_ltermSubst_imp hmem with ⟨hpq, _⟩ | hps
          · exact hΛ.2.2 p' hp' q' hq' hpq
          · exact hs_disj_keys p' hp' hps
    · intro p hp m hm hmem
      rw [List.mem_map] at hm
      rcases hm with ⟨m', hm', rfl⟩
      have hm'_in : m' ∈ Γ₁ ++ l :: Γ₂ := by
        rcases List.mem_append.mp hm' with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      rcases List.mem_cons.mp hp with rfl | hpmap
      · exact not_mem_var_ltermSubst hxs hmem
      · rw [List.mem_map] at hpmap
        rcases hpmap with ⟨p', hp', rfl⟩
        dsimp only at hmem
        rcases mem_var_ltermSubst_imp hmem with ⟨hm_mem, _⟩ | hs_mem
        · exact hdisj p' hp' m' hm'_in hm_mem
        · exact hs_disj_keys p' hp' hs_mem

/-! ### 2. Computable Algorithm (`unifyLoop`, `xorUnification`) and Termination -/

/-- Searches `Γ` for the first empty equation `[]`, returning `(Γ₁, Γ₂)` with
`Γ = Γ₁ ++ [] :: Γ₂`. -/
def splitTrivial? : List LTerm → Option (List LTerm × List LTerm)
  | [] => none
  | [] :: Γ₂ => some ([], Γ₂)
  | l :: Γ =>
    match splitTrivial? Γ with
    | none => none
    | some (Γ₁, Γ₂) => some (l :: Γ₁, Γ₂)

/-- Correctness of `splitTrivial? = some (Γ₁, Γ₂)`: decomposes `Γ = Γ₁ ++ [] :: Γ₂`. -/
theorem eq_append_nil_of_splitTrivial? {Γ Γ₁ Γ₂ : List LTerm}
    (h : splitTrivial? Γ = some (Γ₁, Γ₂)) : Γ = Γ₁ ++ [] :: Γ₂ := by
  induction Γ generalizing Γ₁ Γ₂ with
  | nil => cases h
  | cons l Γ ih =>
    cases l with
    | nil =>
      simp only [splitTrivial?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | cons a l' =>
      simp only [splitTrivial?] at h
      cases hsplit : splitTrivial? Γ with
      | none =>
        rw [hsplit] at h
        cases h
      | some p =>
        rw [hsplit] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [List.cons_append, ih hsplit]

/-- If `splitTrivial? Γ = none`, then `[] ∉ Γ`. -/
theorem not_mem_nil_of_splitTrivial?_none {Γ : List LTerm}
    (h : splitTrivial? Γ = none) : [] ∉ Γ := by
  induction Γ with
  | nil => simp
  | cons l Γ ih =>
    cases l with
    | nil => cases h
    | cons a l' =>
      simp only [splitTrivial?] at h
      cases hsplit : splitTrivial? Γ with
      | none =>
        intro hmem
        rcases List.mem_cons.mp hmem with h0 | hrest
        · cases h0
        · exact ih hsplit hrest
      | some p =>
        rw [hsplit] at h
        cases h

/-- Searches `Γ` for the first equation containing at least one variable (`firstVar? l = some x`),
returning `(Γ₁, l, x, Γ₂)` with `Γ = Γ₁ ++ l :: Γ₂`. -/
def splitVarSubst? : List LTerm → Option (List LTerm × LTerm × Var × List LTerm)
  | [] => none
  | l :: Γ =>
    match firstVar? l with
    | some x => some ([], l, x, Γ)
    | none =>
      match splitVarSubst? Γ with
      | none => none
      | some (Γ₁, l', x, Γ₂) => some (l :: Γ₁, l', x, Γ₂)

/-- Correctness of `splitVarSubst? = some (Γ₁, l, x, Γ₂)`: decomposes `Γ = Γ₁ ++ l :: Γ₂` with
`firstVar? l = some x` and `Atom.var x ∈ l`. -/
theorem spec_of_splitVarSubst? {Γ Γ₁ Γ₂ : List LTerm} {l : LTerm} {x : Var}
    (h : splitVarSubst? Γ = some (Γ₁, l, x, Γ₂)) :
    Γ = Γ₁ ++ l :: Γ₂ ∧ firstVar? l = some x ∧ Atom.var x ∈ l := by
  induction Γ generalizing Γ₁ Γ₂ l x with
  | nil => cases h
  | cons m Γ ih =>
    simp only [splitVarSubst?] at h
    cases hf : firstVar? m with
    | some y =>
      rw [hf] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, hf, mem_of_firstVar?_eq_some hf⟩
    | none =>
      rw [hf] at h
      cases hs : splitVarSubst? Γ with
      | none =>
        rw [hs] at h
        cases h
      | some p =>
        rw [hs] at h
        rcases p with ⟨Γ₁', l', x', Γ₂'⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih hs with ⟨hΓ, hf', hmem⟩
        exact ⟨by rw [List.cons_append, hΓ], hf', hmem⟩

/-- If `splitVarSubst? Γ = none`, then `firstVar? l = none` for every `l ∈ Γ`. -/
theorem firstVar?_eq_none_of_splitVarSubst?_none {Γ : List LTerm}
    (h : splitVarSubst? Γ = none) {l : LTerm} (hl : l ∈ Γ) : firstVar? l = none := by
  induction Γ with
  | nil => cases hl
  | cons m Γ ih =>
    simp only [splitVarSubst?] at h
    cases hf : firstVar? m with
    | some y =>
      rw [hf] at h
      cases h
    | none =>
      rw [hf] at h
      cases hs : splitVarSubst? Γ with
      | none =>
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact hf
        · exact ih hs hrest
      | some p =>
        rw [hs] at h
        cases h

/-- One deterministic Liu–Lynch inference step on `Γ ‖ Λ`:
1. Apply **Trivial** if any `[] ∈ Γ`.
2. Otherwise apply **Variable Substitution** if any `l ∈ Γ` contains a variable.
3. Otherwise return `none` (normal form). -/
def unifyStep (st : UnifyState) : Option UnifyState :=
  match splitTrivial? st.1 with
  | some (Γ₁, Γ₂) => some (Γ₁ ++ Γ₂, st.2)
  | none =>
    match splitVarSubst? st.1 with
    | some (Γ₁, l, x, Γ₂) =>
      let s := l.erase (Atom.var x)
      some ((Γ₁ ++ Γ₂).map (ltermSubst x s),
        (x, s) :: st.2.map fun p ↦ (p.1, ltermSubst x s p.2))
    | none => none

/-- Whenever `unifyStep st = some st'` on a valid state `st`, the transition is a valid
`RewriteStep` and `st'.1.length < st.1.length`. -/
theorem unifyStep_spec {st st' : UnifyState} (hvalid : IsValidState st)
    (hstep : unifyStep st = some st') :
    RewriteStep st st' ∧ st'.1.length < st.1.length := by
  rcases st with ⟨Γ, Λ⟩
  dsimp only [unifyStep] at hstep
  cases htriv : splitTrivial? Γ with
  | some p =>
    rw [htriv] at hstep
    rcases p with ⟨Γ₁, Γ₂⟩
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hΓ := eq_append_nil_of_splitTrivial? htriv
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hΓ]
      exact RewriteStep.trivial Γ₁ Γ₂ Λ
    · dsimp only
      rw [hΓ, List.length_append, List.length_append, List.length_cons]
      omega
  | none =>
    rw [htriv] at hstep
    cases hvs : splitVarSubst? Γ with
    | none =>
      rw [hvs] at hstep
      cases hstep
    | some q =>
      rw [hvs] at hstep
      rcases q with ⟨Γ₁, l, x, Γ₂⟩
      simp only [Option.some.injEq] at hstep
      subst hstep
      rcases spec_of_splitVarSubst? hvs with ⟨hΓ, _, hmem⟩
      have hl_can : IsCanonical l := hvalid.1 l (hΓ ▸ List.mem_append_right _ List.mem_cons_self)
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hΓ]
        exact RewriteStep.varSubst Γ₁ Γ₂ Λ l x hmem hl_can
      · dsimp only
        rw [List.length_map, hΓ, List.length_append, List.length_append, List.length_cons]
        omega

/-- Normal-form characterization when `unifyStep st = none` on a valid state `st`:
either `st.1 = []` (solved) or `st.1` contains a nonempty purely constant equation that has no
unifier. -/
theorem unifyStep_none_spec {st : UnifyState} (hvalid : IsValidState st)
    (hnone : unifyStep st = none) :
    st.1 = [] ∨ ¬ ∃ σ : Subst, SolvesProblems σ (ltermsToProblems st.1) := by
  rcases st with ⟨Γ, Λ⟩
  dsimp only [unifyStep] at hnone
  cases htriv : splitTrivial? Γ with
  | some p =>
    rw [htriv] at hnone
    cases hnone
  | none =>
    rw [htriv] at hnone
    cases hvs : splitVarSubst? Γ with
    | some q =>
      rw [hvs] at hnone
      cases hnone
    | none =>
      cases Γ with
      | nil => exact Or.inl rfl
      | cons l Γrest =>
        right
        rintro ⟨σ, hσ⟩
        have hnotnil : l ≠ [] := fun h0 ↦
          not_mem_nil_of_splitTrivial?_none htriv (h0 ▸ List.mem_cons_self)
        have hfv : firstVar? l = none :=
          firstVar?_eq_none_of_splitVarSubst?_none hvs List.mem_cons_self
        have hl_can : IsCanonical l := hvalid.1 l List.mem_cons_self
        have hsol_l : Eqv ((listToTerm l).subst σ) zeroTerm := by
          have := hσ (listToTerm l, zeroTerm) List.mem_cons_self
          simpa [solvesEquation_iff] using this
        exact not_eqv_subst_zeroTerm_of_isCanonical_of_firstVar?_none hl_can hnotnil hfv σ hsol_l

/-- Iterates `unifyStep` up to `n` steps until reaching a normal form `st'`, terminating
structurally on the step budget `n`. -/
def unifyLoopFuel : ℕ → UnifyState → UnifyState
  | 0, st => st
  | n + 1, st =>
    match unifyStep st with
    | none => st
    | some st' => unifyLoopFuel n st'

/-- Terminating rewrite normalizer on `UnifyState` using fuel `st.1.length`. -/
def unifyLoop (st : UnifyState) : UnifyState :=
  unifyLoopFuel st.1.length st

/-- Invariant, solution-preservation, and normal-form specification of `unifyLoopFuel` whenever the
supplied fuel `n` bounds `st.1.length`. -/
theorem unifyLoopFuel_spec (n : ℕ) (st : UnifyState) (hvalid : IsValidState st)
    (hlen : st.1.length ≤ n) :
    let res := unifyLoopFuel n st
    IsValidState res ∧
    (∀ σ : Subst,
      (SolvesProblems σ (ltermsToProblems st.1) ∧ SolvesProblems σ (solvedToProblems st.2)) ↔
        (SolvesProblems σ (ltermsToProblems res.1) ∧ SolvesProblems σ (solvedToProblems res.2))) ∧
    (res.1 = [] ∨ ¬ ∃ σ : Subst, SolvesProblems σ (ltermsToProblems res.1)) := by
  induction n generalizing st with
  | zero =>
    have h0 : st.1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨hvalid, fun _ ↦ Iff.rfl, Or.inl h0⟩
  | succ n ih =>
    dsimp only [unifyLoopFuel]
    cases hstep : unifyStep st with
    | none =>
      exact ⟨hvalid, fun _ ↦ Iff.rfl, unifyStep_none_spec hvalid hstep⟩
    | some st' =>
      rcases unifyStep_spec hvalid hstep with ⟨hrw, hlt⟩
      have hvalid' : IsValidState st' := hrw.preserves_isValidState hvalid
      have hlen' : st'.1.length ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hlen)
      rcases ih st' hvalid' hlen' with ⟨hval_res, hsol_res, hnf_res⟩
      refine ⟨hval_res, fun σ ↦ (hrw.preserves_solves σ).trans (hsol_res σ), hnf_res⟩

/-- Top-level executable XOR unification algorithm: reduces `ps` to normalized zero-RHS list form,
runs `unifyLoop`, and returns `some (solvedToSubst res.2)` iff `res.1 = []`. -/
def xorUnification (ps : Problems) : Option Subst :=
  let res := unifyLoop (problemToLTerms ps, [])
  if res.1.isEmpty then some (solvedToSubst res.2) else none

/-! ### 3. Main Theorems -/

private theorem xorUnification_core (ps : Problems) :
    let res := unifyLoop (problemToLTerms ps, [])
    IsValidState res ∧
    (∀ σ : Subst,
      SolvesProblems σ ps ↔
        (SolvesProblems σ (ltermsToProblems res.1) ∧ SolvesProblems σ (solvedToProblems res.2))) ∧
    (res.1 = [] ∨ ¬ ∃ σ : Subst, SolvesProblems σ (ltermsToProblems res.1)) := by
  have h := unifyLoopFuel_spec (problemToLTerms ps).length (problemToLTerms ps, [])
    (isValidState_init ps) le_rfl
  refine ⟨h.1, fun σ ↦ ?_, h.2.2⟩
  have hinit : SolvesProblems σ ps ↔
      SolvesProblems σ (ltermsToProblems (problemToLTerms ps)) ∧
        SolvesProblems σ (solvedToProblems []) := by
    simp [solvesProblems_ltermsToProblems_problemToLTerms_iff]
  exact hinit.trans (h.2.1 σ)

private theorem xorUnification_some_spec {ps : Problems} {σ : Subst}
    (h : xorUnification ps = some σ) :
    let res := unifyLoop (problemToLTerms ps, [])
    res.1 = [] ∧
    σ = solvedToSubst res.2 ∧
    IsSolvedForm res.2 ∧
    (∀ τ : Subst, SolvesProblems τ ps ↔ SolvesProblems τ (solvedToProblems res.2)) := by
  have hcore := xorUnification_core ps
  dsimp only [xorUnification] at h
  set res := unifyLoop (problemToLTerms ps, [])
  cases hempty : res.1.isEmpty with
  | false =>
    rw [hempty] at h
    cases h
  | true =>
    rw [hempty] at h
    simp only [↓reduceIte, Option.some.injEq] at h
    have hnil : res.1 = [] := List.isEmpty_iff.mp hempty
    refine ⟨hnil, h.symm, hcore.1.2.1, fun τ ↦ ?_⟩
    rw [hcore.2.1 τ, hnil, ltermsToProblems_nil]
    exact ⟨fun hτ ↦ hτ.2, fun hτ ↦ ⟨solvesProblems_nil τ, hτ⟩⟩

/-- Soundness of `xorUnification`: if `xorUnification ps = some σ`, then `σ` solves every equation
in `ps`. -/
theorem xorUnification_solves (ps : Problems) (σ : Subst)
    (h : xorUnification ps = some σ) : SolvesProblems σ ps := by
  rcases xorUnification_some_spec h with ⟨_, rfl, hsolved, hiff⟩
  exact (hiff _).mpr hsolved.solves_solvedToProblems

/-- Most-general-unifier property of `xorUnification`: if `xorUnification ps = some σ`, then `σ` is
a most general unifier of `ps` modulo XOR. -/
theorem xorUnification_mgu (ps : Problems) (σ : Subst)
    (h : xorUnification ps = some σ) : IsMGU σ ps := by
  refine ⟨xorUnification_solves ps σ h, fun τ hτ ↦ ?_⟩
  rcases xorUnification_some_spec h with ⟨_, rfl, _, hiff⟩
  exact moreGeneral_solvedToSubst_of_solves ((hiff τ).mp hτ)

/-- Strict syntactic idempotence of `xorUnification`: if `xorUnification ps = some σ`, then
`σ.comp σ = σ`. -/
theorem xorUnification_strictIdempotent (ps : Problems) (σ : Subst)
    (h : xorUnification ps = some σ) : σ.IsStrictIdempotent := by
  rcases xorUnification_some_spec h with ⟨_, rfl, hsolved, _⟩
  exact hsolved.isStrictIdempotent_solvedToSubst

/-- Idempotence of `xorUnification`: if `xorUnification ps = some σ`, then `σ` is idempotent modulo
XOR (`σ ∘ σ ≈ σ`). -/
theorem xorUnification_idpt (ps : Problems) (σ : Subst)
    (h : xorUnification ps = some σ) : σ.IsIdempotent :=
  (xorUnification_strictIdempotent ps σ h).isIdempotent

/-- Completeness for unifiable problems: if `ps` is unifiable modulo XOR, then `xorUnification ps`
returns `some σ` for some substitution `σ`. -/
theorem unifiable_return_sub (ps : Problems) (h : ProblemsUnifiable ps) :
    ∃ σ : Subst, xorUnification ps = some σ := by
  rcases h with ⟨τ, hτ⟩
  have hcore := xorUnification_core ps
  have hτ_res := (hcore.2.1 τ).mp hτ
  have hnil : (unifyLoop (problemToLTerms ps, [])).1 = [] := by
    rcases hcore.2.2 with h0 | hno
    · exact h0
    · exact False.elim (hno ⟨τ, hτ_res.1⟩)
  refine ⟨solvedToSubst (unifyLoop (problemToLTerms ps, [])).2, ?_⟩
  dsimp only [xorUnification]
  rw [hnil]
  rfl

/-- Completeness for non-unifiable problems: if `ps` is not unifiable modulo XOR, then
`xorUnification ps = none`. -/
theorem not_unifiable_return_none (ps : Problems) (h : ¬ ProblemsUnifiable ps) :
    xorUnification ps = none := by
  cases hx : xorUnification ps with
  | none => rfl
  | some σ =>
    exact False.elim (h ⟨σ, xorUnification_solves ps σ hx⟩)

/-- Decidable characterization of `ProblemsUnifiable` via `xorUnification`. -/
theorem problemsUnifiable_iff_isSome (ps : Problems) :
    ProblemsUnifiable ps ↔ (xorUnification ps).isSome = true := by
  constructor
  · intro h
    rcases unifiable_return_sub ps h with ⟨σ, hσ⟩
    rw [hσ]
    rfl
  · intro h
    cases hx : xorUnification ps with
    | none =>
      rw [hx] at h
      cases h
    | some σ =>
      exact ⟨σ, xorUnification_solves ps σ hx⟩

/-- Concrete non-degenerate unifiable system:
`x ⊕ y ≈ 1`, `y ⊕ z ≈ 2`, `x ⊕ z ≈ 1 ⊕ 2` is solved by `xorUnification` with an idempotent MGU. -/
theorem benchmark_unifiable_three_var_system :
    let ps : Problems :=
      [(Term.oplus (Term.var "x") (Term.var "y"), Term.const 1),
       (Term.oplus (Term.var "y") (Term.var "z"), Term.const 2),
       (Term.oplus (Term.var "x") (Term.var "z"), Term.oplus (Term.const 1) (Term.const 2))]
    ∃ σ : Subst,
      xorUnification ps = some σ ∧ SolvesProblems σ ps ∧ IsMGU σ ps ∧ σ.IsIdempotent := by
  intro ps
  have hunif : ProblemsUnifiable ps := by
    refine ⟨fun v ↦ if v = "x" then Term.const 1 else if v = "y" then zeroTerm else Term.const 2,
      ?_⟩
    simp only [ps, solvesProblems_cons, solvesProblems_nil, and_true, solvesEquation_iff,
      Term.subst_oplus, Term.subst_var, Term.subst_const]
    refine ⟨?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  rcases unifiable_return_sub ps hunif with ⟨σ, hσ⟩
  exact ⟨σ, hσ, xorUnification_solves ps σ hσ, xorUnification_mgu ps σ hσ,
    xorUnification_idpt ps σ hσ⟩

/-- Concrete non-degenerate unsolvable system:
`x ⊕ y ≈ 1` and `x ⊕ y ≈ 2` has no XOR unifier, and `xorUnification` returns `none`. -/
theorem benchmark_nonunifiable_system :
    let ps : Problems :=
      [(Term.oplus (Term.var "x") (Term.var "y"), Term.const 1),
       (Term.oplus (Term.var "x") (Term.var "y"), Term.const 2)]
    ¬ ProblemsUnifiable ps ∧ xorUnification ps = none := by
  intro ps
  have hnot : ¬ ProblemsUnifiable ps := by
    rintro ⟨σ, hσ⟩
    have h1 : Eqv ((Term.var "x").subst σ |>.oplus ((Term.var "y").subst σ)) (Term.const 1) :=
      hσ _ List.mem_cons_self
    have h2 : Eqv ((Term.var "x").subst σ |>.oplus ((Term.var "y").subst σ)) (Term.const 2) :=
      hσ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact not_eqv_const_one_const_two (h1.symm.trans h2)
  exact ⟨hnot, not_unifiable_return_none ps hnot⟩

end XORUnification
