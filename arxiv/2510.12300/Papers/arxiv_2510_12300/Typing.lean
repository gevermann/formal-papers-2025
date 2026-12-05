module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "On the Formal
   Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple
   Substitutions", arXiv:2510.12300, https://arxiv.org/abs/2510.12300, DOI:
   https://doi.org/10.4204/EPTCS.431.2. Original paper copyright (c) 2025 Sebastián Urciuoli,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12300.Conversion

/-!
# Infinitary Pure Type Systems, Thinning, Syntactic Validity, and Alpha-Closure

This module formalizes typing contexts, the mutually inductive context well-formedness and typing
judgments of infinitary Pure Type Systems, free-variable and freshness invariants, context
validity, $\Pi$-type generation, thinning, syntactic validity, and closure of contexts, subjects,
and predicates under $\alpha$-conversion from `arXiv:2510.12300` (Section 3 and Sections 4.1–4.3),
proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12300.Cxt`, `Papers.arxiv_2510_12300.dom`: typing contexts as association
  lists of variable-type pairs and extraction of declared variable domains.
* `Papers.arxiv_2510_12300.WfCxt`, `Papers.arxiv_2510_12300.HasType`,
  `Papers.arxiv_2510_12300.IsType`: mutually inductive context validity and typing judgments for
  an infinitary Pure Type System parameterized by sort axioms `A` and product rules `R`, together
  with the sort-inhabitedness predicate `IsType`.
* `Papers.arxiv_2510_12300.fvCxt`, `Papers.arxiv_2510_12300.fvAsg`,
  `Papers.arxiv_2510_12300.not_fvAsg_literal_typo`, `Papers.arxiv_2510_12300.freshCxt`,
  `Papers.arxiv_2510_12300.freshAsg`: scoping of free variables in well-formed contexts and
  typing judgments, a counterexample recording the literal variable-name slip on line 671, and
  freshness corollaries.
* `Papers.arxiv_2510_12300.validCxt`, `Papers.arxiv_2510_12300.genProd`: context well-formedness
  from any typing judgment and inversion ($\Pi$-generation) for typed dependent products.
* `Papers.arxiv_2510_12300.thinning`, `Papers.arxiv_2510_12300.thinning_cons`: weakening of
  typing judgments along context inclusion into any well-formed target context.
* `Papers.arxiv_2510_12300.validDecl`, `Papers.arxiv_2510_12300.syntacticValidity`:
  well-sortedness of context declarations and syntactic validity of types assigned by `HasType`.
* `Papers.arxiv_2510_12300.AlphaConvCxt`, `Papers.arxiv_2510_12300.closAlphaCxt`,
  `Papers.arxiv_2510_12300.closAlphaAsg`, `Papers.arxiv_2510_12300.closAlphaPr`,
  `Papers.arxiv_2510_12300.closAlphaBoth`: pointwise $\alpha$-conversion on contexts and closure
  of context validity and typing judgments under $\alpha$-conversion of contexts, subjects, and
  predicates.

## Source correspondence

* `\label{sec:calculus}` (Section 3) and `\label{fig:system}` (Figure 2): `Cxt`, `dom`, `WfCxt`,
  `HasType`, `IsType`.
* `\label{lemma:declaration}`:
  - item (i): `fvCxt`,
  - item (ii): `fvAsg` (repaired variable name) and `not_fvAsg_literal_typo`.
* `\label{lemma:freshness}`:
  - item (i): `freshCxt`,
  - item (ii): `freshAsg`, `freshAsg_left`, `freshAsg_right`.
* `\label{lemma:contextValidityAsg}`: `validCxt`.
* `\label{lemma:genProd}`: `genProd`.
* `\label{lemma:weakening}` (Section 4.1): `thinning`, `thinning_cons`.
* `\label{lemma:validDecl}` (Section 4.2): `validDecl`.
* `\label{lemma:typeValidity}` (Section 4.2): `syntacticValidity`.
* `\label{lemma:closureAlpha}` (Section 4.3): `AlphaConvCxt`, `closAlphaCxt`, `closAlphaAsg`,
  together with the predicate-closure corollary `closAlphaPr` and combined helper `closAlphaBoth`.

## Formalization Notes

* In `arXiv:2510.12300` (`main.tex`, line 671,
  `\label{lemma:declaration}` item (ii)), the displayed signature of `fvAsg` quantifies
  `{Γ M A w}` and concludes `w ∈ dom Γ`, but writes `x * M · A` with an unbound variable `x` in
  place of `w * M · A` (whereas the accompanying proof on lines 679–688 analyzes occurrences of
  `w` in `M · A`). Taken literally with `x` universally quantified independently of `w`, this
  fails whenever `w ∉ dom Γ` and `x ∈ fv (M · A)`, as witnessed in `not_fvAsg_literal_typo`;
  `fvAsg` formalizes the intended statement with `FreeIn w (.app M D)`.
-/

@[expose] public section

namespace Papers.arxiv_2510_12300

/-! ### Typing contexts and domains -/

/-- Typing contexts associating variable names with their declared types, ordered with the most
recent declaration at the head. -/
abbrev Cxt (C V : Type*) : Type _ := List (V × Term C V)

/-- Extracts the list of declared variable names of a typing context in order. -/
def dom {C V : Type*} (Γ : Cxt C V) : List V :=
  Γ.map Prod.fst

/-- Definitional unfolding of `dom` in terms of `List.map Prod.fst`. -/
lemma dom_def {C V : Type*} (Γ : Cxt C V) :
    dom Γ = Γ.map Prod.fst := rfl

/-- The domain of the empty context is empty. -/
@[simp, grind =]
lemma dom_nil {C V : Type*} : dom ([] : Cxt C V) = [] := rfl

/-- Extending a context with `(x, D)` prepends `x` to its domain. -/
@[simp, grind =]
lemma dom_cons {C V : Type*} (x : V) (D : Term C V) (Γ : Cxt C V) :
    dom ((x, D) :: Γ) = x :: dom Γ := rfl

/-- A variable `x` belongs to `dom Γ` if and only if `(x, A) ∈ Γ` for some type `A`. -/
@[simp, grind =]
lemma mem_dom_iff {C V : Type*} {x : V} {Γ : Cxt C V} :
    x ∈ dom Γ ↔ ∃ A, (x, A) ∈ Γ := by
  rw [dom_def, List.mem_map]
  constructor
  · rintro ⟨⟨y, A⟩, hmem, rfl⟩
    exact ⟨A, hmem⟩
  · rintro ⟨A, hmem⟩
    exact ⟨(x, A), hmem, rfl⟩

/-- Any declaration `(x, A) ∈ Γ` witnesses membership of `x` in `dom Γ`. -/
lemma mem_dom_of_mem {C V : Type*} {x : V} {A : Term C V} {Γ : Cxt C V}
    (h : (x, A) ∈ Γ) : x ∈ dom Γ :=
  mem_dom_iff.mpr ⟨A, h⟩

/-- Context inclusion induces inclusion of variable domains. -/
lemma dom_subset_of_subset {C V : Type*} {Γ Δ : Cxt C V}
    (h : Γ ⊆ Δ) : dom Γ ⊆ dom Δ := by
  intro x hx
  obtain ⟨A, hmem⟩ := mem_dom_iff.mp hx
  exact mem_dom_of_mem (h hmem)

/-- If `x ∉ dom Γ`, any declaration `(x, B)` in `(x, A) :: Γ` has `B = A`. -/
lemma eq_of_mem_cons_of_not_mem_dom {C V : Type*} {x : V} {A B : Term C V} {Γ : Cxt C V}
    (hx : x ∉ dom Γ) (hmem : (x, B) ∈ (x, A) :: Γ) : B = A := by
  rcases List.mem_cons.mp hmem with heq | htail
  · exact (Prod.mk.inj heq).2
  · exact False.elim (hx (mem_dom_of_mem htail))

/-! ### Infinitary Pure Type Systems -/

section
universe u v

mutual
/-- Context well-formedness judgment `Γ ok` in an infinitary Pure Type System parameterized by sort
axiom relation `A` and product-formation rule relation `R`. -/
inductive WfCxt {C : Type u} {V : Type v} [VarSupply V] (A : C → C → Prop)
    (R : C → C → C → Prop) : Cxt C V → Prop where
  /-- The empty context is well-formed. -/
  | nil : WfCxt A R []
  /-- Extending a well-formed context `Γ` by a fresh variable `x ∉ dom Γ` whose declared type `D`
  inhabits some sort `.const s` preserves context well-formedness. -/
  | cons {Γ : Cxt C V} {x : V} {D : Term C V} {s : C} :
      WfCxt A R Γ → HasType A R Γ D (.const s) → x ∉ dom Γ → WfCxt A R ((x, D) :: Γ)

/-- Typing judgment `Γ ⊢ M : D` in an infinitary Pure Type System parameterized by sort axiom
relation `A` and product-formation rule relation `R`. -/
inductive HasType {C : Type u} {V : Type v} [VarSupply V] (A : C → C → Prop)
    (R : C → C → C → Prop) : Cxt C V → Term C V → Term C V → Prop where
  /-- Sort axiom rule assigning sort `.const s₂` to `.const s₁` when `A s₁ s₂` holds in a
  well-formed context. -/
  | sort {Γ : Cxt C V} {s₁ s₂ : C} :
      WfCxt A R Γ → A s₁ s₂ → HasType A R Γ (.const s₁) (.const s₂)
  /-- Infinitary dependent product formation rule quantifying over all fresh names `y ∉ dom Γ`. -/
  | prod {Γ : Cxt C V} {x : V} {D B : Term C V} {s₁ s₂ s₃ : C} :
      HasType A R Γ D (.const s₁) →
      (∀ y, y ∉ dom Γ → HasType A R ((y, D) :: Γ) (unarySub B x (.var y)) (.const s₂)) →
      R s₁ s₂ s₃ →
      HasType A R Γ (.pi x D B) (.const s₃)
  /-- Variable lookup rule in a well-formed context. -/
  | var {Γ : Cxt C V} {x : V} {D : Term C V} :
      WfCxt A R Γ → (x, D) ∈ Γ → HasType A R Γ (.var x) D
  /-- Infinitary Church-style $\lambda$-abstraction rule allowing distinct binder names `x` and `y`
  in the abstraction term and its $\Pi$-type. -/
  | abs {Γ : Cxt C V} {x y : V} {D M B : Term C V} {s₁ s₂ s₃ : C} :
      HasType A R Γ D (.const s₁) →
      (∀ z, z ∉ dom Γ → HasType A R ((z, D) :: Γ) (unarySub B y (.var z)) (.const s₂)) →
      (∀ z, z ∉ dom Γ →
        HasType A R ((z, D) :: Γ) (unarySub M x (.var z)) (unarySub B y (.var z))) →
      R s₁ s₂ s₃ →
      HasType A R Γ (.lam x D M) (.pi y D B)
  /-- Application typing rule carrying the explicit well-sortedness premise for `unarySub B x N`. -/
  | app {Γ : Cxt C V} {x : V} {M N D B : Term C V} {s : C} :
      HasType A R Γ M (.pi x D B) →
      HasType A R Γ N D →
      HasType A R Γ (unarySub B x N) (.const s) →
      HasType A R Γ (.app M N) (unarySub B x N)
  /-- Type conversion rule along $\beta$-conversion into a well-sorted target type `B`. -/
  | conv {Γ : Cxt C V} {M D B : Term C V} {s : C} :
      HasType A R Γ M D →
      BetaConv D B →
      HasType A R Γ B (.const s) →
      HasType A R Γ M B
end

end

/-- Two-place well-sortedness judgment asserting that `D` has type `.const s` in `Γ` for some sort
`s`. -/
def IsType {C V : Type*} [VarSupply V] (A : C → C → Prop) (R : C → C → C → Prop)
    (Γ : Cxt C V) (D : Term C V) : Prop :=
  ∃ s, HasType A R Γ D (.const s)

/-- Definitional unfolding of `IsType`. -/
lemma isType_def {C V : Type*} [VarSupply V] (A : C → C → Prop) (R : C → C → C → Prop)
    (Γ : Cxt C V) (D : Term C V) :
    IsType A R Γ D = (∃ s, HasType A R Γ D (.const s)) := rfl

/-- Existential characterization of `IsType`. -/
@[simp, grind =]
lemma isType_iff {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {D : Term C V} :
    IsType A R Γ D ↔ ∃ s, HasType A R Γ D (.const s) := Iff.rfl

/-- Inversion of context well-formedness on a non-empty context `(x, D) :: Γ`. -/
lemma wfCxt_cons_inv {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x : V} {D : Term C V} (h : WfCxt A R ((x, D) :: Γ)) :
    WfCxt A R Γ ∧ IsType A R Γ D ∧ x ∉ dom Γ := by
  cases h with
  | cons hΓ hD hx => exact ⟨hΓ, ⟨_, hD⟩, hx⟩

/-! ### Free variables, freshness, context validity, and $\Pi$-generation -/

private lemma freeIn_unarySub_var_of_ne {C V : Type*} [VarSupply V] {w x z : V} {M : Term C V}
    (hwx : w ≠ x) (hwM : FreeIn w M) : FreeIn w (unarySub M x (.var z)) :=
  freeIn_iff.mpr (mem_fv_unarySub_iff.mpr (Or.inr ⟨hwx, freeIn_iff.mp hwM⟩))

private lemma mem_dom_of_binder_ih {C V : Type*} [VarSupply V] {Γ : Cxt C V} {D M : Term C V}
    {x w : V} (hwx : w ≠ x) (hwM : FreeIn w M)
    (ih : ∀ z, z ∉ dom Γ → FreeIn w (unarySub M x (.var z)) → w ∈ dom ((z, D) :: Γ)) :
    w ∈ dom Γ := by
  let z := chiVar (w :: dom Γ)
  have hz : z ∉ w :: dom Γ := Xpfresh (w :: dom Γ)
  have hzw : z ≠ w := fun h ↦ hz (h ▸ List.Mem.head _)
  have hzΓ : z ∉ dom Γ := fun h ↦ hz (List.mem_cons_of_mem w h)
  have hmem := ih z hzΓ (freeIn_unarySub_var_of_ne hwx hwM)
  rcases List.mem_cons.mp hmem with hwz | hwΓ
  · exact False.elim (hzw hwz.symm)
  · exact hwΓ

/-- Every variable `w` occurring free in either the subject `M` or the predicate `D` of a typing
judgment `HasType A R Γ M D` is declared in `dom Γ`. -/
theorem fvAsg {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} {w : V}
    (h : HasType A R Γ M D) (hw : FreeIn w (.app M D)) : w ∈ dom Γ := by
  revert w
  refine
    @HasType.rec C V _ A R
      (fun Γ _ ↦ ∀ {x D w}, (x, D) ∈ Γ → FreeIn w D → w ∈ dom Γ)
      (fun Γ M D _ ↦ ∀ {w}, FreeIn w (.app M D) → w ∈ dom Γ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Γ M D h
  · intro _ _ _ hmem
    cases hmem
  · intro Γ₀ y E s _ _ _ ihΓ₀ ihE _ D₀ w hmem hwD
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      exact List.mem_cons_of_mem y (ihE (freeIn_app_iff.mpr (Or.inl hwD)))
    · exact List.mem_cons_of_mem y (ihΓ₀ htail hwD)
  · intro _ s₁ s₂ _ _ _ w hw
    rcases freeIn_app_iff.mp hw with hw₁ | hw₂
    · exact False.elim (not_freeIn_const w s₁ hw₁)
    · exact False.elim (not_freeIn_const w s₂ hw₂)
  · intro Γ₀ x D₀ B s₁ s₂ s₃ _ _ _ ihD ihB w hw
    rcases freeIn_app_iff.mp hw with hwPi | hwConst
    · rcases freeIn_pi_iff.mp hwPi with hwD | ⟨hwx, hwB⟩
      · exact ihD (freeIn_app_iff.mpr (Or.inl hwD))
      · exact mem_dom_of_binder_ih hwx hwB fun z hz hfree ↦
          ihB z hz (freeIn_app_iff.mpr (Or.inl hfree))
    · exact False.elim (not_freeIn_const w s₃ hwConst)
  · intro Γ₀ x D₀ _ hmem ihΓ₀ w hw
    rcases freeIn_app_iff.mp hw with hwVar | hwD
    · rw [freeIn_var_iff.mp hwVar]
      exact mem_dom_of_mem hmem
    · exact ihΓ₀ hmem hwD
  · intro Γ₀ x y D₀ M₀ B s₁ s₂ s₃ _ _ _ _ ihD ihB ihM w hw
    rcases freeIn_app_iff.mp hw with hwLam | hwPi
    · rcases freeIn_lam_iff.mp hwLam with hwD | ⟨hwx, hwM⟩
      · exact ihD (freeIn_app_iff.mpr (Or.inl hwD))
      · exact mem_dom_of_binder_ih hwx hwM fun z hz hfree ↦
          ihM z hz (freeIn_app_iff.mpr (Or.inl hfree))
    · rcases freeIn_pi_iff.mp hwPi with hwD | ⟨hwy, hwB⟩
      · exact ihD (freeIn_app_iff.mpr (Or.inl hwD))
      · exact mem_dom_of_binder_ih hwy hwB fun z hz hfree ↦
          ihB z hz (freeIn_app_iff.mpr (Or.inl hfree))
  · intro _ x M₀ N₀ D₀ B s _ _ _ ihM ihN ihBN w hw
    rcases freeIn_app_iff.mp hw with hwMN | hwBN
    · rcases freeIn_app_iff.mp hwMN with hwM | hwN
      · exact ihM (freeIn_app_iff.mpr (Or.inl hwM))
      · exact ihN (freeIn_app_iff.mpr (Or.inl hwN))
    · exact ihBN (freeIn_app_iff.mpr (Or.inl hwBN))
  · intro _ M₀ D₀ B s _ _ _ ihM ihB w hw
    rcases freeIn_app_iff.mp hw with hwM | hwB
    · exact ihM (freeIn_app_iff.mpr (Or.inl hwM))
    · exact ihB (freeIn_app_iff.mpr (Or.inl hwB))

/-- Every variable `w` occurring free in a type `D` declared in a well-formed context `Γ` belongs
to `dom Γ`. -/
theorem fvCxt {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x : V} {D : Term C V} {w : V}
    (hΓ : WfCxt A R Γ) (hmem : (x, D) ∈ Γ) (hw : FreeIn w D) : w ∈ dom Γ := by
  induction Γ with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨y, E⟩
    cases hΓ with
    | cons htl hE _ =>
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact List.mem_cons_of_mem _ (fvAsg hE (freeIn_app_iff.mpr (Or.inl hw)))
      · exact List.mem_cons_of_mem y (ih htl htail)

/-- Counterexample showing that replacing `FreeIn w (.app M D)` by `FreeIn x (.app M D)` for an
independent variable `x` in `fvAsg` is false: in `Γ = [(0, .const ())]`, `.var 0` has type
`.const ()` and `0` occurs free in `.app (.var 0) (.const ())`, yet `1 ∉ dom Γ`. -/
theorem not_fvAsg_literal_typo :
    ¬ (∀ (Γ : Cxt Unit ℕ) (M D : Term Unit ℕ) (w x : ℕ),
      HasType (fun _ _ ↦ True) (fun _ _ _ ↦ True) Γ M D →
      FreeIn x (.app M D) → w ∈ dom Γ) := by
  intro hall
  have hsort : HasType (fun _ _ ↦ True) (fun _ _ _ ↦ True)
      ([] : Cxt Unit ℕ) (.const ()) (.const ()) :=
    .sort .nil trivial
  have hwf : WfCxt (fun _ _ ↦ True) (fun _ _ _ ↦ True) [(0, .const ())] :=
    .cons .nil hsort (by simp)
  have hvar : HasType (fun _ _ ↦ True) (fun _ _ _ ↦ True)
      [(0, .const ())] (.var 0) (.const ()) :=
    .var hwf (List.Mem.head _)
  have hfree : FreeIn (0 : ℕ) (.app (.var 0) (.const () : Term Unit ℕ)) :=
    freeIn_app_iff.mpr (Or.inl (freeIn_var_iff.mpr rfl))
  have hmem : (1 : ℕ) ∈ dom ([(0, .const ())] : Cxt Unit ℕ) :=
    hall [(0, .const ())] (.var 0) (.const ()) 1 0 hvar hfree
  simp at hmem

/-- Any variable `w ∉ dom Γ` is fresh for every type `D` declared in a well-formed context `Γ`. -/
theorem freshCxt {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {y : V} {D : Term C V} {w : V}
    (hΓ : WfCxt A R Γ) (hw : w ∉ dom Γ) (hmem : (y, D) ∈ Γ) : FreshFor w D :=
  freshFor_iff_not_freeIn.mpr fun hfree ↦ hw (fvCxt hΓ hmem hfree)

/-- Any variable `w ∉ dom Γ` is fresh for `.app M D` whenever `HasType A R Γ M D` holds. -/
theorem freshAsg {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} {w : V}
    (hw : w ∉ dom Γ) (h : HasType A R Γ M D) : FreshFor w (.app M D) :=
  freshFor_iff_not_freeIn.mpr fun hfree ↦ hw (fvAsg h hfree)

/-- Any variable `w ∉ dom Γ` is fresh for the subject `M` of a typing judgment
`HasType A R Γ M D`. -/
theorem freshAsg_left {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} {w : V}
    (hw : w ∉ dom Γ) (h : HasType A R Γ M D) : FreshFor w M :=
  (freshFor_app_iff.mp (freshAsg hw h)).1

/-- Any variable `w ∉ dom Γ` is fresh for the predicate `D` of a typing judgment
`HasType A R Γ M D`. -/
theorem freshAsg_right {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} {w : V}
    (hw : w ∉ dom Γ) (h : HasType A R Γ M D) : FreshFor w D :=
  (freshFor_app_iff.mp (freshAsg hw h)).2

/-- Every typing derivation `HasType A R Γ M D` takes place in a well-formed context `Γ`. -/
theorem validCxt {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} (h : HasType A R Γ M D) : WfCxt A R Γ := by
  refine
    @HasType.rec C V _ A R
      (fun _ _ ↦ True)
      (fun Γ _ _ _ ↦ WfCxt A R Γ)
      trivial
      (fun _ _ _ _ _ ↦ trivial)
      (fun hΓ _ _ ↦ hΓ)
      (fun _ _ _ ihD _ ↦ ihD)
      (fun hΓ _ _ ↦ hΓ)
      (fun _ _ _ _ ihD _ _ ↦ ihD)
      (fun _ _ _ ihM _ _ ↦ ihM)
      (fun _ _ _ ihM _ ↦ ihM)
      Γ M D h

/-- Generation ($\Pi$-inversion) for dependent product types: whenever `.pi x D B` has type `E` in
`Γ`, there exist sorts `s₁, s₂, s₃` related by `R s₁ s₂ s₃` typing the domain `D`, typing the
codomain `unarySub B x (.var y)` at every fresh variable `y ∉ dom Γ`, and satisfying
`BetaConv E (.const s₃)`. -/
theorem genProd {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x : V} {D B E : Term C V} (h : HasType A R Γ (.pi x D B) E) :
    ∃ s₁ s₂ s₃, R s₁ s₂ s₃ ∧
      HasType A R Γ D (.const s₁) ∧
      (∀ y, y ∉ dom Γ → HasType A R ((y, D) :: Γ) (unarySub B x (.var y)) (.const s₂)) ∧
      BetaConv E (.const s₃) := by
  suffices ∀ {P : Term C V}, HasType A R Γ P E → P = .pi x D B →
      ∃ s₁ s₂ s₃, R s₁ s₂ s₃ ∧
        HasType A R Γ D (.const s₁) ∧
        (∀ y, y ∉ dom Γ → HasType A R ((y, D) :: Γ) (unarySub B x (.var y)) (.const s₂)) ∧
        BetaConv E (.const s₃) from this h rfl
  intro P hP
  refine
    @HasType.rec C V _ A R
      (fun _ _ ↦ True)
      (fun Γ P E _ ↦ P = .pi x D B →
        ∃ s₁ s₂ s₃, R s₁ s₂ s₃ ∧
          HasType A R Γ D (.const s₁) ∧
          (∀ y, y ∉ dom Γ → HasType A R ((y, D) :: Γ) (unarySub B x (.var y)) (.const s₂)) ∧
          BetaConv E (.const s₃))
      trivial
      (fun _ _ _ _ _ ↦ trivial)
      (fun _ _ _ heq ↦ nomatch heq)
      ?_
      (fun _ _ _ heq ↦ nomatch heq)
      (fun _ _ _ _ _ _ _ heq ↦ nomatch heq)
      (fun _ _ _ _ _ _ heq ↦ nomatch heq)
      ?_
      Γ P E hP
  · intro Γ₀ x' D' B' s₁ s₂ s₃ hD hB hR _ _ heq
    cases heq
    exact ⟨s₁, s₂, s₃, hR, hD, hB, betaConv_refl (.const s₃)⟩
  · intro Γ₀ M₀ E₀ E₁ _ _ hconv _ ihM _ heq
    obtain ⟨s₁, s₂, s₃, hR, hD, hB, hE₀⟩ := ihM heq
    exact ⟨s₁, s₂, s₃, hR, hD, hB, betaConv_trans (betaConv_symm hconv) hE₀⟩

/-! ### Thinning -/

/-- Thinning (weakening): any typing derivation in `Γ` remains valid in any well-formed context `Δ`
containing all declarations of `Γ`. -/
theorem thinning {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {M D : Term C V}
    (hsub : Γ ⊆ Δ) (hΔ : WfCxt A R Δ) (h : HasType A R Γ M D) : HasType A R Δ M D := by
  revert Δ hsub hΔ
  refine
    @HasType.rec C V _ A R
      (fun _ _ ↦ True)
      (fun Γ M D _ ↦ ∀ {Δ : Cxt C V}, Γ ⊆ Δ → WfCxt A R Δ → HasType A R Δ M D)
      trivial
      (fun _ _ _ _ _ ↦ trivial)
      (fun _ hA _ _ _ hΔ ↦ .sort hΔ hA)
      ?_
      (fun _ hmem _ _ hsub hΔ ↦ .var hΔ (hsub hmem))
      ?_
      (fun _ _ _ ihM ihN ihBN _ hsub hΔ ↦ .app (ihM hsub hΔ) (ihN hsub hΔ) (ihBN hsub hΔ))
      (fun _ hconv _ ihM ihB _ hsub hΔ ↦ .conv (ihM hsub hΔ) hconv (ihB hsub hΔ))
      Γ M D h
  · intro Γ₀ x D₀ B s₁ s₂ s₃ _ _ hR ihD ihB Δ hsub hΔ
    have hD' := ihD hsub hΔ
    refine .prod hD' (fun y hyΔ ↦ ?_) hR
    have hyΓ : y ∉ dom Γ₀ := fun hyΓ ↦ hyΔ (dom_subset_of_subset hsub hyΓ)
    exact ihB y hyΓ (List.cons_subset_cons (y, D₀) hsub) (.cons hΔ hD' hyΔ)
  · intro Γ₀ x y D₀ M₀ B s₁ s₂ s₃ _ _ _ hR ihD ihB ihM Δ hsub hΔ
    have hD' := ihD hsub hΔ
    refine .abs hD' (fun z hzΔ ↦ ?_) (fun z hzΔ ↦ ?_) hR
    · have hzΓ : z ∉ dom Γ₀ := fun hzΓ ↦ hzΔ (dom_subset_of_subset hsub hzΓ)
      exact ihB z hzΓ (List.cons_subset_cons (z, D₀) hsub) (.cons hΔ hD' hzΔ)
    · have hzΓ : z ∉ dom Γ₀ := fun hzΓ ↦ hzΔ (dom_subset_of_subset hsub hzΓ)
      exact ihM z hzΓ (List.cons_subset_cons (z, D₀) hsub) (.cons hΔ hD' hzΔ)

/-- Weakening a typing derivation by a single well-formed context extension `(x, E) :: Γ`. -/
lemma thinning_cons {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x : V} {E M D : Term C V}
    (hΓx : WfCxt A R ((x, E) :: Γ)) (h : HasType A R Γ M D) :
    HasType A R ((x, E) :: Γ) M D :=
  thinning (fun _ hm ↦ List.mem_cons_of_mem (x, E) hm) hΓx h

/-- Weakening a well-sortedness judgment `IsType` along context inclusion into a well-formed
context. -/
lemma IsType.thinning {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {D : Term C V}
    (hsub : Γ ⊆ Δ) (hΔ : WfCxt A R Δ) (h : IsType A R Γ D) : IsType A R Δ D := by
  obtain ⟨s, hs⟩ := isType_iff.mp h
  exact isType_iff.mpr ⟨s, Papers.arxiv_2510_12300.thinning hsub hΔ hs⟩

/-! ### Syntactic validity -/

/-- Every declaration `(x, D)` in a well-formed context `Γ` is well-sorted in `Γ`. -/
theorem validDecl {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {x : V} {D : Term C V}
    (hΓ : WfCxt A R Γ) (hmem : (x, D) ∈ Γ) : ∃ s, HasType A R Γ D (.const s) := by
  induction Γ with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨y, E⟩
    cases hΓ with
    | @cons _ _ _ s htl hE hy =>
      have hwf : WfCxt A R ((y, E) :: tl) := .cons htl hE hy
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact ⟨s, thinning_cons hwf hE⟩
      · obtain ⟨s', hs'⟩ := ih htl htail
        exact ⟨s', thinning_cons hwf hs'⟩

/-- Syntactic validity: whenever `HasType A R Γ M D` holds, `D` is either a sort `.const s` or
itself inhabits some sort `.const s` in `Γ`. -/
theorem syntacticValidity {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ : Cxt C V} {M D : Term C V} (h : HasType A R Γ M D) :
    ∃ s, D = .const s ∨ HasType A R Γ D (.const s) := by
  cases h with
  | @sort _ _ s₂ _ _ => exact ⟨s₂, Or.inl rfl⟩
  | @prod _ _ _ _ _ _ s₃ _ _ _ => exact ⟨s₃, Or.inl rfl⟩
  | var hΓ hmem =>
    obtain ⟨s, hs⟩ := validDecl hΓ hmem
    exact ⟨s, Or.inr hs⟩
  | @abs _ _ _ _ _ _ _ _ s₃ hD hB _ hR =>
    exact ⟨s₃, Or.inr (.prod hD hB hR)⟩
  | @app _ _ _ _ _ _ s _ _ hBN =>
    exact ⟨s, Or.inr hBN⟩
  | @conv _ _ _ _ s _ _ hB =>
    exact ⟨s, Or.inr hB⟩

/-! ### Closure under $\alpha$-conversion -/

/-- Pointwise extension of $\alpha$-conversion to typing contexts with identical variable names. -/
inductive AlphaConvCxt {C V : Type*} [VarSupply V] : Cxt C V → Cxt C V → Prop where
  /-- Empty contexts are pointwise $\alpha$-convertible. -/
  | nil : AlphaConvCxt [] []
  /-- Extending pointwise $\alpha$-convertible contexts with the same variable name `x` and
  $\alpha$-convertible declared types preserves context $\alpha$-conversion. -/
  | cons {x : V} {D E : Term C V} {Γ Δ : Cxt C V} :
      AlphaConv D E → AlphaConvCxt Γ Δ → AlphaConvCxt ((x, D) :: Γ) ((x, E) :: Δ)

/-- Characterization of `AlphaConvCxt` via `List.Forall₂`. -/
lemma alphaConvCxt_iff_forall₂ {C V : Type*} [VarSupply V] {Γ Δ : Cxt C V} :
    AlphaConvCxt Γ Δ ↔
      List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ AlphaConv p.2 q.2) Γ Δ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons hDE _ ih => exact .cons ⟨rfl, hDE⟩ ih
  · intro h
    induction h with
    | nil => exact .nil
    | @cons p q _ _ hpq _ ih =>
      rcases p with ⟨x, D⟩
      rcases q with ⟨y, E⟩
      obtain ⟨rfl, hDE⟩ := hpq
      exact .cons hDE ih

/-- Reflexivity of context $\alpha$-conversion. -/
theorem alphaConvCxt_refl {C V : Type*} [VarSupply V] (Γ : Cxt C V) : AlphaConvCxt Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (alphaConv_refl hd.2) ih

/-- Symmetry of context $\alpha$-conversion. -/
theorem alphaConvCxt_symm {C V : Type*} [VarSupply V] {Γ Δ : Cxt C V}
    (h : AlphaConvCxt Γ Δ) : AlphaConvCxt Δ Γ := by
  induction h with
  | nil => exact .nil
  | cons hDE _ ih => exact .cons (alphaConv_symm hDE) ih

/-- Transitivity of context $\alpha$-conversion. -/
theorem alphaConvCxt_trans {C V : Type*} [VarSupply V] {Γ Δ Ξ : Cxt C V}
    (h₁ : AlphaConvCxt Γ Δ) (h₂ : AlphaConvCxt Δ Ξ) : AlphaConvCxt Γ Ξ := by
  induction h₁ generalizing Ξ with
  | nil =>
    cases h₂
    exact .nil
  | cons hDE _ ih =>
    cases h₂ with
    | cons hEF hΔΞ => exact .cons (alphaConv_trans hDE hEF) (ih hΔΞ)

/-- Pointwise $\alpha$-conversion is an equivalence relation on typing contexts. -/
theorem equivalence_alphaConvCxt (C V : Type*) [VarSupply V] :
    Equivalence (AlphaConvCxt (C := C) (V := V)) :=
  ⟨alphaConvCxt_refl, alphaConvCxt_symm, alphaConvCxt_trans⟩

/-- Pointwise $\alpha$-convertible contexts have identical variable domains. -/
lemma AlphaConvCxt.dom_eq {C V : Type*} [VarSupply V] {Γ Δ : Cxt C V}
    (h : AlphaConvCxt Γ Δ) : dom Γ = dom Δ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Looking up `(x, D) ∈ Γ` across `AlphaConvCxt Γ Δ` yields a matching declaration `(x, E) ∈ Δ`
with `AlphaConv D E`. -/
lemma AlphaConvCxt.exists_mem_right {C V : Type*} [VarSupply V] {Γ Δ : Cxt C V}
    {x : V} {D : Term C V} (h : AlphaConvCxt Γ Δ) (hmem : (x, D) ∈ Γ) :
    ∃ E, (x, E) ∈ Δ ∧ AlphaConv D E := by
  induction h with
  | nil => cases hmem
  | cons hDE _ ih =>
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      exact ⟨_, List.Mem.head _, hDE⟩
    · obtain ⟨E', hmem', hDE'⟩ := ih htail
      exact ⟨E', List.mem_cons_of_mem _ hmem', hDE'⟩

/-- Closure of typing judgments under $\alpha$-conversion of the context and subject term. -/
theorem closAlphaAsg {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {M N D : Term C V}
    (hΓΔ : AlphaConvCxt Γ Δ) (hMN : AlphaConv M N) (h : HasType A R Γ M D) :
    HasType A R Δ N D := by
  revert Δ N hΓΔ hMN
  refine
    @HasType.rec C V _ A R
      (fun Γ _ ↦ ∀ {Δ : Cxt C V}, AlphaConvCxt Γ Δ →
        WfCxt A R Δ ∧ ∀ {x : V} {D : Term C V}, (x, D) ∈ Γ → ∃ s, HasType A R Δ D (.const s))
      (fun Γ M D _ ↦ ∀ {Δ : Cxt C V} {N : Term C V},
        AlphaConvCxt Γ Δ → AlphaConv M N → HasType A R Δ N D)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Γ M D h
  · intro Δ hα
    cases hα
    exact ⟨.nil, fun hmem ↦ nomatch hmem⟩
  · intro Γ₀ y B s _ _ hy ihΓ₀ ihB Δ hα
    cases hα with
    | @cons _ _ B' _ Δ₀ hBB' hΓ₀Δ₀ =>
      have hyΔ₀ : y ∉ dom Δ₀ := hΓ₀Δ₀.dom_eq ▸ hy
      have hΔ : WfCxt A R ((y, B') :: Δ₀) := .cons (ihΓ₀ hΓ₀Δ₀).1 (ihB hΓ₀Δ₀ hBB') hyΔ₀
      refine ⟨hΔ, fun hmem ↦ ?_⟩
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact ⟨s, thinning_cons hΔ (ihB hΓ₀Δ₀ (alphaConv_refl B))⟩
      · obtain ⟨s', hs'⟩ := (ihΓ₀ hΓ₀Δ₀).2 htail
        exact ⟨s', thinning_cons hΔ hs'⟩
  · intro _ s₁ s₂ _ hA ihΓ Δ N hΓΔ hMN
    rw [hMN.eq_of_const_left]
    exact .sort (ihΓ hΓΔ).1 hA
  · intro Γ₀ x D₀ B s₁ s₂ s₃ _ _ hR ihD ihB Δ N hΓΔ hMN
    cases hMN with
    | @pi _ x' w _ D₀' _ B' hDD' hw hw' hbody =>
      have hPi : AlphaConv (.pi x D₀ B) (.pi x' D₀' B') := .pi hDD' hw hw' hbody
      refine .prod (ihD hΓΔ hDD') (fun z hzΔ ↦ ?_) hR
      have hzΓ : z ∉ dom Γ₀ := hΓΔ.dom_eq ▸ hzΔ
      have hαz : AlphaConv (unarySub B x (.var z)) (unarySub B' x' (.var z)) :=
        hPi.unarySub_eq_of_pi (.var z) ▸ alphaConv_refl _
      exact ihB z hzΓ (.cons hDD' hΓΔ) hαz
  · intro Γ₀ x D₀ _ hmem ihΓ Δ N hΓΔ hMN
    rw [hMN.eq_of_var_left]
    obtain ⟨hΔ, hdecl⟩ := ihΓ hΓΔ
    obtain ⟨s, hD_sort⟩ := hdecl hmem
    obtain ⟨D₀', hmem', hDD'⟩ := hΓΔ.exists_mem_right hmem
    exact .conv (.var hΔ hmem') (.of_alphaConv (alphaConv_symm hDD')) hD_sort
  · intro Γ₀ x y D₀ M₀ B s₁ s₂ s₃ _ _ _ hR ihD ihB ihM Δ N hΓΔ hMN
    cases hMN with
    | @lam _ x' w _ D₀' _ M₀' hDD' hw hw' hbody =>
      have hLam : AlphaConv (.lam x D₀ M₀) (.lam x' D₀' M₀') := .lam hDD' hw hw' hbody
      have hlamΔ : HasType A R Δ (.lam x' D₀' M₀') (.pi y D₀' B) := by
        refine .abs (ihD hΓΔ hDD') (fun z hzΔ ↦ ?_) (fun z hzΔ ↦ ?_) hR
        · have hzΓ : z ∉ dom Γ₀ := hΓΔ.dom_eq ▸ hzΔ
          exact ihB z hzΓ (.cons hDD' hΓΔ) (alphaConv_refl _)
        · have hzΓ : z ∉ dom Γ₀ := hΓΔ.dom_eq ▸ hzΔ
          have hαz : AlphaConv (unarySub M₀ x (.var z)) (unarySub M₀' x' (.var z)) :=
            hLam.unarySub_eq_of_lam (.var z) ▸ alphaConv_refl _
          exact ihM z hzΓ (.cons hDD' hΓΔ) hαz
      have hpiΔ : HasType A R Δ (.pi y D₀ B) (.const s₃) := by
        refine .prod (ihD hΓΔ (alphaConv_refl D₀)) (fun z hzΔ ↦ ?_) hR
        have hzΓ : z ∉ dom Γ₀ := hΓΔ.dom_eq ▸ hzΔ
        exact ihB z hzΓ (.cons (alphaConv_refl D₀) hΓΔ) (alphaConv_refl _)
      have hconv : BetaConv (.pi y D₀' B) (.pi y D₀ B) :=
        .of_alphaConv (AlphaConv.pi_congr (alphaConv_symm hDD') (alphaConv_refl B))
      exact .conv hlamΔ hconv hpiΔ
  · intro _ x M₀ N₀ D₀ B s _ _ _ ihM ihN ihBN Δ P hΓΔ hApp
    cases hApp with
    | @app _ M₀' _ N₀' hMM' hNN' =>
      have hBN' : AlphaConv (unarySub B x N₀) (unarySub B x N₀') :=
        AlphaConv.unarySub_congr (alphaConv_refl B) hNN'
      have happΔ : HasType A R Δ (.app M₀' N₀') (unarySub B x N₀') :=
        .app (ihM hΓΔ hMM') (ihN hΓΔ hNN') (ihBN hΓΔ hBN')
      exact .conv happΔ (.of_alphaConv (alphaConv_symm hBN')) (ihBN hΓΔ (alphaConv_refl _))
  · intro _ M₀ D₀ B s _ hconv _ ihM ihB Δ N hΓΔ hMN
    exact .conv (ihM hΓΔ hMN) hconv (ihB hΓΔ (alphaConv_refl B))

/-- Closure of context well-formedness under pointwise $\alpha$-conversion. -/
theorem closAlphaCxt {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} (hα : AlphaConvCxt Γ Δ) (hΓ : WfCxt A R Γ) : WfCxt A R Δ := by
  induction hα with
  | nil => exact .nil
  | cons hDE hΓ₀Δ₀ ih =>
    cases hΓ with
    | cons hΓ₀ hD hx =>
      exact .cons (ih hΓ₀) (closAlphaAsg hΓ₀Δ₀ hDE hD) (hΓ₀Δ₀.dom_eq ▸ hx)

/-- Closure of typing judgments under $\alpha$-conversion of the context and predicate type. -/
theorem closAlphaPr {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {M D B : Term C V}
    (hΓΔ : AlphaConvCxt Γ Δ) (hDB : AlphaConv D B) (h : HasType A R Γ M D) :
    HasType A R Δ M B := by
  have hMΔ : HasType A R Δ M D := closAlphaAsg hΓΔ (alphaConv_refl M) h
  obtain ⟨s, rfl | hD_sort⟩ := syntacticValidity h
  · rw [hDB.eq_of_const_left]
    exact hMΔ
  · exact .conv hMΔ (.of_alphaConv hDB) (closAlphaAsg hΓΔ hDB hD_sort)

/-- Combined closure of typing judgments under simultaneous $\alpha$-conversion of the context,
subject term, and predicate type. -/
theorem closAlphaBoth {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {M N D B : Term C V}
    (hΓΔ : AlphaConvCxt Γ Δ) (hMN : AlphaConv M N) (hDB : AlphaConv D B)
    (h : HasType A R Γ M D) : HasType A R Δ N B :=
  closAlphaPr (alphaConvCxt_refl Δ) hDB (closAlphaAsg hΓΔ hMN h)

/-- Closure of the well-sortedness judgment `IsType` under $\alpha$-conversion of the context and
type. -/
lemma IsType.closAlpha {C V : Type*} [VarSupply V] {A : C → C → Prop} {R : C → C → C → Prop}
    {Γ Δ : Cxt C V} {D E : Term C V}
    (hΓΔ : AlphaConvCxt Γ Δ) (hDE : AlphaConv D E) (h : IsType A R Γ D) :
    IsType A R Δ E := by
  obtain ⟨s, hs⟩ := isType_iff.mp h
  exact isType_iff.mpr ⟨s, closAlphaAsg hΓΔ hDE hs⟩

end Papers.arxiv_2510_12300

end
