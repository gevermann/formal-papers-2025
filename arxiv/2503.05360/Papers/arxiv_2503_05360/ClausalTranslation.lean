module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander V. Gheorghiu, "On an inferential semantics for intuitionistic sentential logic",
arXiv:2503.05360, https://arxiv.org/abs/2503.05360 (Journal of Logic and Computation, 2025).
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_05360.SequentCalculus
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Mints' Clausal Representation Theorem and Reductions

Formalization of Section 3 ("Mints' Clausal Representation Theorem") and the clausal metatheorems
of Section 4 of Alexander V. Gheorghiu, *On an inferential semantics for intuitionistic sentential
logic* (`arXiv:2503.05360`).

## Main declarations

- `IntFormula.subformulaList`, `IntFormula.IsSubformulaClosed`: subformula enumeration and closure
  predicate.
- `IntFormula.conjFormulas`, `IntFormula.IsBasicClause`, `IntFormula.IsClause`: conjunction folding
  and intuitionistic/basic clause syntactic classes.
- `ClausalTranslation.mintsComplexClauses`, `ClausalTranslation.mintsClauses`,
  `ClausalTranslation.modMintsClauses`: Mints' clausal encoding `M_X` and modified encoding `N`,
  using the repaired implication clauses (see `README.md#formalization-notes`).
- `ClausalTranslation.intProvable_mints_iff`: repaired Mints' clausal representation theorem
  (Lemma 2, `main.tex:221–227`).
- `ClausalTranslation.inf_resolution`, `ClausalTranslation.inf_resolution_basicClause`:
  extension characterization for clausal derivability (Lemma 3, `main.tex:239–245`).
- `ClausalTranslation.intProvable_modMints_iff`: modified Mints' theorem (Lemma 4,
  `main.tex:256–261`).
- `ClausalTranslation.modMints_and_iff`, `ClausalTranslation.modMints_or_iff`,
  `ClausalTranslation.modMints_imp_iff`, `ClausalTranslation.modMints_bot_iff`: clausal reduction
  equivalences relative to `N` (Lemma 5, `main.tex:273–282`).
- `IntFormula.exists_flat_injOn`: existence of subformula-injective flattening maps preserving
  atomic variables over any `[Infinite P]`.

## Source correspondence

- `main.tex` (Sections 3–4, lines 190–299):
  - Intuitionistic and basic clauses: `IntFormula.IsClause`, `IntFormula.IsBasicClause`.
  - Mints' clausal translation: `ClausalTranslation.mintsComplexClauses`,
    `ClausalTranslation.mintsClauses`.
  - Lemma 2 (`main.tex:221–227`, repaired): `ClausalTranslation.intProvable_mints_iff`.
  - Lemma 3 (`main.tex:239–245`): `ClausalTranslation.inf_resolution`,
    `ClausalTranslation.inf_resolution_basicClause`.
  - Modified clausal system `N` and Lemma 4 (`main.tex:253–261`):
    `ClausalTranslation.modMintsClauses`, `ClausalTranslation.intProvable_modMints_iff`.
  - Lemma 5 (`main.tex:273–282`): `ClausalTranslation.modMints_and_iff`,
    `ClausalTranslation.modMints_or_iff`, `ClausalTranslation.modMints_imp_iff`,
    `ClausalTranslation.modMints_bot_iff`.

## Formalization notes

- Repaired implication clause translation from `main.tex:210` in
  `ClausalTranslation.mintsComplexClauses`, and repaired the left-hand side of Lemma 2
  (`main.tex:225`) from `⊢ φ[♭⊥/⊥]` to `⊢ φ`. Counterexamples on `ℕ` appear in `Errata.lean`.
-/

public section

universe u

namespace Papers.arxiv_2503_05360

namespace IntFormula

open _root_.IntFormula

section SubformulasAndConjunction

variable {P : Type u}

/-- List enumerating all syntactic subformulas of `φ : IntFormula P`. -/
@[expose] def subformulaList : IntFormula P → List (IntFormula P)
  | .var p => [.var p]
  | .bot => [.bot]
  | .and φ ψ => (φ.and ψ) :: (subformulaList φ ++ subformulaList ψ)
  | .or φ ψ => (φ.or ψ) :: (subformulaList φ ++ subformulaList ψ)
  | .imp φ ψ => (φ.imp ψ) :: (subformulaList φ ++ subformulaList ψ)

/-- Subformula list of an atomic variable is `[var p]`. -/
@[simp, grind =] lemma subformulaList_var (p : P) : subformulaList (var p) = [var p] := rfl

/-- Subformula list of falsum `⊥` is `[bot]`. -/
@[simp, grind =] lemma subformulaList_bot : subformulaList (bot : IntFormula P) = [bot] := rfl

/-- Subformula list of a conjunction prepends `φ.and ψ` to the concatenated subformula lists. -/
@[simp, grind =] lemma subformulaList_and (φ ψ : IntFormula P) :
    subformulaList (φ.and ψ) = (φ.and ψ) :: (subformulaList φ ++ subformulaList ψ) := rfl

/-- Subformula list of a disjunction prepends `φ.or ψ` to the concatenated subformula lists. -/
@[simp, grind =] lemma subformulaList_or (φ ψ : IntFormula P) :
    subformulaList (φ.or ψ) = (φ.or ψ) :: (subformulaList φ ++ subformulaList ψ) := rfl

/-- Subformula list of an implication prepends `φ.imp ψ` to the concatenated subformula lists. -/
@[simp, grind =] lemma subformulaList_imp (φ ψ : IntFormula P) :
    subformulaList (φ.imp ψ) = (φ.imp ψ) :: (subformulaList φ ++ subformulaList ψ) := rfl

/-- Membership in `subformulaList φ` coincides with `IntFormula.IsSubformula`. -/
theorem mem_subformulaList_iff {χ φ : IntFormula P} :
    χ ∈ subformulaList φ ↔ IsSubformula χ φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction φ with
    | var p =>
      rcases List.mem_singleton.mp h with rfl
      exact .refl _
    | bot =>
      rcases List.mem_singleton.mp h with rfl
      exact .refl _
    | and a b iha ihb =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .refl _
      · rcases List.mem_append.mp h with ha | hb
        · exact (iha ha).and_left b
        · exact (ihb hb).and_right a
    | or a b iha ihb =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .refl _
      · rcases List.mem_append.mp h with ha | hb
        · exact (iha ha).or_left b
        · exact (ihb hb).or_right a
    | imp a b iha ihb =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .refl _
      · rcases List.mem_append.mp h with ha | hb
        · exact (iha ha).imp_left b
        · exact (ihb hb).imp_right a
  · induction h with
    | refl =>
      cases χ <;> simp
    | @tail b c _ hstep ih =>
      cases c with
      | var _ => exact hstep.elim
      | bot => exact hstep.elim
      | and c d =>
        rcases hstep with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)
      | or c d =>
        rcases hstep with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)
      | imp c d =>
        rcases hstep with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)

/-- Every formula belongs to its own `subformulaList`. -/
theorem self_mem_subformulaList (φ : IntFormula P) : φ ∈ subformulaList φ :=
  mem_subformulaList_iff.mpr (.refl φ)

/-- A set `Ξ : Set (IntFormula P)` is subformula-closed when it contains every subformula of any
formula in `Ξ`. -/
@[expose] def IsSubformulaClosed (Ξ : Set (IntFormula P)) : Prop :=
  ∀ ⦃χ φ : IntFormula P⦄, IsSubformula χ φ → φ ∈ Ξ → χ ∈ Ξ

/-- Definitional unfolding of `IntFormula.IsSubformulaClosed`. -/
lemma isSubformulaClosed_def (Ξ : Set (IntFormula P)) :
    IsSubformulaClosed Ξ = ∀ ⦃χ φ : IntFormula P⦄, IsSubformula χ φ → φ ∈ Ξ → χ ∈ Ξ := rfl

/-- Characterization of `IntFormula.IsSubformulaClosed`. -/
@[grind =] theorem isSubformulaClosed_iff {Ξ : Set (IntFormula P)} :
    IsSubformulaClosed Ξ ↔ ∀ ⦃χ φ : IntFormula P⦄, IsSubformula χ φ → φ ∈ Ξ → χ ∈ Ξ := Iff.rfl

/-- The set `{χ | χ ∈ subformulaList φ}` is subformula-closed. -/
theorem isSubformulaClosed_subformulaList (φ : IntFormula P) :
    IsSubformulaClosed {χ | χ ∈ subformulaList φ} := by
  intro χ ψ hsub hψ
  exact mem_subformulaList_iff.mpr (hsub.trans (mem_subformulaList_iff.mp hψ))

/-- Right-associated conjunction of a list of formulas, defaulting to `IntFormula.top` on `[]`
and returning `φ` directly on `[φ]`. -/
@[expose] def conjFormulas : List (IntFormula P) → IntFormula P
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest => φ.and (conjFormulas (ψ :: rest))

/-- Empty conjunction equals `IntFormula.top`. -/
@[simp, grind =] lemma conjFormulas_nil : (conjFormulas ([] : List (IntFormula P))) = .top := rfl

/-- Singleton conjunction equals the element itself. -/
@[simp, grind =] lemma conjFormulas_singleton (φ : IntFormula P) : conjFormulas [φ] = φ := rfl

/-- Conjunction of two or more formulas associates to the right. -/
@[simp, grind =] lemma conjFormulas_cons_cons (φ ψ : IntFormula P) (rest : List (IntFormula P)) :
    conjFormulas (φ :: ψ :: rest) = φ.and (conjFormulas (ψ :: rest)) := rfl

/-- Substitution distributes through `conjFormulas`. -/
@[simp, grind =] theorem conjFormulas_bind {Q : Type*} (σ : P → IntFormula Q)
    (l : List (IntFormula P)) :
    (conjFormulas l).bind σ = conjFormulas (l.map (IntFormula.bind σ)) := by
  match l with
  | [] => rfl
  | [φ] => rfl
  | φ :: ψ :: rest =>
    rw [conjFormulas_cons_cons, bind_and, List.map_cons, List.map_cons, conjFormulas_cons_cons]
    congr 1
    exact conjFormulas_bind σ (ψ :: rest)

/-- Predicate asserting that `φ` is not a conjunction `and _ _` and not `top`. -/
@[expose] def IsNonConjNonTop : IntFormula P → Prop
  | .and _ _ => False
  | .imp .bot .bot => False
  | _ => True

/-- Definitional unfolding of `IntFormula.IsNonConjNonTop`. -/
lemma isNonConjNonTop_def (φ : IntFormula P) :
    IsNonConjNonTop φ =
      match φ with
      | .and _ _ => False
      | .imp .bot .bot => False
      | _ => True := rfl

/-- Atomic variables are non-conjunction non-top formulas. -/
@[simp] lemma isNonConjNonTop_var (p : P) : IsNonConjNonTop (var p) := trivial

/-- Falsum `⊥` is a non-conjunction non-top formula. -/
@[simp] lemma isNonConjNonTop_bot : IsNonConjNonTop (bot : IntFormula P) := trivial

/-- Conjunctions do not satisfy `IsNonConjNonTop`. -/
@[simp] lemma isNonConjNonTop_and (φ ψ : IntFormula P) : ¬ IsNonConjNonTop (φ.and ψ) :=
  False.elim

/-- Disjunctions satisfy `IsNonConjNonTop`. -/
@[simp] lemma isNonConjNonTop_or (φ ψ : IntFormula P) : IsNonConjNonTop (φ.or ψ) := trivial

/-- Implications with atomic variable consequents are non-conjunction non-top formulas. -/
@[simp] lemma isNonConjNonTop_imp_var (a : IntFormula P) (p : P) :
    IsNonConjNonTop (a.imp (var p)) := by
  cases a <;> trivial

/-- Syntactic verum `top` does not satisfy `IsNonConjNonTop`. -/
@[simp] lemma isNonConjNonTop_top : ¬ IsNonConjNonTop (top : IntFormula P) :=
  False.elim

/-- Characterization of `IsNonConjNonTop` on implications `φ.imp ψ`. -/
@[grind =] lemma isNonConjNonTop_imp_iff (φ ψ : IntFormula P) :
    IsNonConjNonTop (φ.imp ψ) ↔ ¬ (φ = .bot ∧ ψ = .bot) := by
  cases φ <;> cases ψ <;> simp [IsNonConjNonTop]

/-- `conjFormulas` is injective on lists of non-conjunction non-top formulas. -/
theorem conjFormulas_inj_of_nonConjNonTop :
    ∀ {l₁ l₂ : List (IntFormula P)},
      (∀ a ∈ l₁, IsNonConjNonTop a) →
      (∀ b ∈ l₂, IsNonConjNonTop b) →
      conjFormulas l₁ = conjFormulas l₂ → l₁ = l₂ := by
  intro l₁
  match l₁ with
  | [] =>
    intro l₂ _ hl₂ heq
    match l₂ with
    | [] => rfl
    | [b] =>
      have hb := hl₂ b List.mem_cons_self
      rw [conjFormulas_nil, conjFormulas_singleton] at heq
      rw [← heq] at hb
      exact hb.elim
    | b :: c :: rest =>
      rw [conjFormulas_nil, conjFormulas_cons_cons] at heq
      cases heq
  | [a] =>
    intro l₂ hl₁ hl₂ heq
    have ha := hl₁ a List.mem_cons_self
    match l₂ with
    | [] =>
      rw [conjFormulas_singleton, conjFormulas_nil] at heq
      rw [heq] at ha
      exact ha.elim
    | [b] =>
      rw [conjFormulas_singleton, conjFormulas_singleton] at heq
      exact congrArg (fun x ↦ [x]) heq
    | b :: c :: rest =>
      rw [conjFormulas_singleton, conjFormulas_cons_cons] at heq
      rw [heq] at ha
      exact ha.elim
  | a :: b :: rest₁ =>
    intro l₂ hl₁ hl₂ heq
    match l₂ with
    | [] =>
      rw [conjFormulas_cons_cons, conjFormulas_nil] at heq
      cases heq
    | [c] =>
      have hc := hl₂ c List.mem_cons_self
      rw [conjFormulas_cons_cons, conjFormulas_singleton] at heq
      rw [← heq] at hc
      exact hc.elim
    | c :: d :: rest₂ =>
      rw [conjFormulas_cons_cons, conjFormulas_cons_cons] at heq
      rcases IntFormula.and.inj heq with ⟨hac, htail⟩
      subst hac
      have ih := conjFormulas_inj_of_nonConjNonTop
        (l₁ := b :: rest₁) (l₂ := d :: rest₂)
        (fun x hx ↦ hl₁ x (List.mem_cons_of_mem _ hx))
        (fun y hy ↦ hl₂ y (List.mem_cons_of_mem _ hy))
        htail
      exact congrArg (a :: ·) ih

/-- Conjunction of atomic variables. -/
@[expose] def IsAtomConj : IntFormula P → Prop
  | .var _ => True
  | .bot => False
  | .and φ ψ => IsAtomConj φ ∧ IsAtomConj ψ
  | .or _ _ | .imp _ _ => False

/-- Definitional unfolding of `IntFormula.IsAtomConj`. -/
lemma isAtomConj_def (φ : IntFormula P) :
    IsAtomConj φ =
      match φ with
      | .var _ => True
      | .bot => False
      | .and a b => IsAtomConj a ∧ IsAtomConj b
      | .or _ _ | .imp _ _ => False := by
  cases φ <;> rfl

/-- Atomic variables satisfy `IsAtomConj`. -/
@[simp] lemma isAtomConj_var (p : P) : IsAtomConj (var p) := trivial

/-- Falsum `⊥` does not satisfy `IsAtomConj`. -/
@[simp] lemma isAtomConj_bot : ¬ IsAtomConj (bot : IntFormula P) := False.elim

/-- Conjunction `φ.and ψ` satisfies `IsAtomConj` iff both conjuncts do. -/
@[simp] lemma isAtomConj_and (φ ψ : IntFormula P) :
    IsAtomConj (φ.and ψ) ↔ IsAtomConj φ ∧ IsAtomConj ψ := Iff.rfl

/-- Disjunctions do not satisfy `IsAtomConj`. -/
@[simp] lemma isAtomConj_or (φ ψ : IntFormula P) : ¬ IsAtomConj (φ.or ψ) := False.elim

/-- Implications do not satisfy `IsAtomConj`. -/
@[simp] lemma isAtomConj_imp (φ ψ : IntFormula P) : ¬ IsAtomConj (φ.imp ψ) := False.elim

/-- Basic premise formulas `(⋀ Pᵢ) → pᵢ` or atomic variables `pᵢ`. -/
@[expose] def IsClausePremise : IntFormula P → Prop
  | .var _ => True
  | .imp φ (.var _) => IsAtomConj φ
  | _ => False

/-- Definitional unfolding of `IntFormula.IsClausePremise`. -/
lemma isClausePremise_def (φ : IntFormula P) :
    IsClausePremise φ =
      match φ with
      | .var _ => True
      | .imp a (.var _) => IsAtomConj a
      | _ => False := rfl

/-- Atomic variables satisfy `IsClausePremise`. -/
@[simp] lemma isClausePremise_var (p : P) : IsClausePremise (var p) := trivial

/-- Falsum `⊥` does not satisfy `IsClausePremise`. -/
@[simp] lemma isClausePremise_bot : ¬ IsClausePremise (bot : IntFormula P) := False.elim

/-- Conjunctions do not satisfy `IsClausePremise`. -/
@[simp] lemma isClausePremise_and (φ ψ : IntFormula P) : ¬ IsClausePremise (φ.and ψ) := False.elim

/-- Disjunctions do not satisfy `IsClausePremise`. -/
@[simp] lemma isClausePremise_or (φ ψ : IntFormula P) : ¬ IsClausePremise (φ.or ψ) := False.elim

/-- Generalized premise formulas `(⋀ Pᵢ) → qᵢ*` allowing either a basic proposition or `⊥` as
premise consequent, or atomic variables `pᵢ`. -/
@[expose] def IsGenClausePremise : IntFormula P → Prop
  | .var _ => True
  | .imp φ (.var _) => IsAtomConj φ
  | .imp φ .bot => IsAtomConj φ
  | _ => False

/-- Definitional unfolding of `IntFormula.IsGenClausePremise`. -/
lemma isGenClausePremise_def (φ : IntFormula P) :
    IsGenClausePremise φ =
      match φ with
      | .var _ => True
      | .imp a (.var _) => IsAtomConj a
      | .imp a .bot => IsAtomConj a
      | _ => False := rfl

/-- Atomic variables satisfy `IsGenClausePremise`. -/
@[simp] lemma isGenClausePremise_var (p : P) : IsGenClausePremise (var p) := trivial

/-- Falsum `⊥` does not satisfy `IsGenClausePremise`. -/
@[simp] lemma isGenClausePremise_bot : ¬ IsGenClausePremise (bot : IntFormula P) := False.elim

/-- Conjunctions do not satisfy `IsGenClausePremise`. -/
@[simp] lemma isGenClausePremise_and (φ ψ : IntFormula P) : ¬ IsGenClausePremise (φ.and ψ) :=
  False.elim

/-- Disjunctions do not satisfy `IsGenClausePremise`. -/
@[simp] lemma isGenClausePremise_or (φ ψ : IntFormula P) : ¬ IsGenClausePremise (φ.or ψ) :=
  False.elim

/-- Every basic clause premise is a generalized clause premise. -/
theorem IsClausePremise.isGenClausePremise {φ : IntFormula P} (h : IsClausePremise φ) :
    IsGenClausePremise φ := by
  cases φ with
  | var _ => trivial
  | bot | and _ _ | or _ _ => exact h.elim
  | imp a b =>
    cases b with
    | var _ => exact h
    | bot | and _ _ | or _ _ | imp _ _ => exact h.elim

/-- Rule-body conjunctions of basic clause premises. -/
@[expose] def IsClauseBody : IntFormula P → Prop
  | .and φ ψ => IsClauseBody φ ∧ IsClauseBody ψ
  | φ => IsClausePremise φ

/-- Definitional unfolding of `IntFormula.IsClauseBody`. -/
lemma isClauseBody_def (φ : IntFormula P) :
    IsClauseBody φ =
      match φ with
      | .and a b => IsClauseBody a ∧ IsClauseBody b
      | a => IsClausePremise a := by
  cases φ <;> rfl

/-- Conjunction `φ.and ψ` satisfies `IsClauseBody` iff both conjuncts do. -/
@[simp] lemma isClauseBody_and (φ ψ : IntFormula P) :
    IsClauseBody (φ.and ψ) ↔ IsClauseBody φ ∧ IsClauseBody ψ := Iff.rfl

/-- Generalized rule-body conjunctions of premises allowing `⊥`-consequents. -/
@[expose] def IsGenClauseBody : IntFormula P → Prop
  | .and φ ψ => IsGenClauseBody φ ∧ IsGenClauseBody ψ
  | φ => IsGenClausePremise φ

/-- Definitional unfolding of `IntFormula.IsGenClauseBody`. -/
lemma isGenClauseBody_def (φ : IntFormula P) :
    IsGenClauseBody φ =
      match φ with
      | .and a b => IsGenClauseBody a ∧ IsGenClauseBody b
      | a => IsGenClausePremise a := by
  cases φ <;> rfl

/-- Conjunction `φ.and ψ` satisfies `IsGenClauseBody` iff both conjuncts do. -/
@[simp] lemma isGenClauseBody_and (φ ψ : IntFormula P) :
    IsGenClauseBody (φ.and ψ) ↔ IsGenClauseBody φ ∧ IsGenClauseBody ψ := Iff.rfl

/-- Every basic clause body is a generalized clause body. -/
theorem IsClauseBody.isGenClauseBody {φ : IntFormula P} (h : IsClauseBody φ) :
    IsGenClauseBody φ := by
  induction φ with
  | var _ => trivial
  | bot => exact h.elim
  | and a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | or _ _ => exact h.elim
  | imp a b =>
    cases b with
    | var _ => exact h
    | bot | and _ _ | or _ _ | imp _ _ => exact h.elim

/-- Basic intuitionistic clauses (atomic, conjunctive/implicational rule clauses, or atomic
disjunction-introduction clauses) containing no occurrences of `⊥`. -/
@[expose] def IsBasicClause : IntFormula P → Prop
  | .var _ => True
  | .imp (.var _) (.or (.var _) (.var _)) => True
  | .imp φ (.var _) => IsClauseBody φ
  | _ => False

/-- Definitional unfolding of `IntFormula.IsBasicClause`. -/
lemma isBasicClause_def (φ : IntFormula P) :
    IsBasicClause φ =
      match φ with
      | .var _ => True
      | .imp (.var _) (.or (.var _) (.var _)) => True
      | .imp a (.var _) => IsClauseBody a
      | _ => False := rfl

/-- Intuitionistic clauses covering atomic propositions, basic disjunction-introduction clauses
`p → (q ∨ r)`, rule-body implications `(⋀ᵢ (⋀ Pᵢ → qᵢ*)) → r` (including `(p → ⊥) → r`), and
conjunctive falsum-consequent clauses `(p₁ ∧ ... ∧ pₙ) → ⊥`. -/
@[expose] def IsClause : IntFormula P → Prop
  | .var _ => True
  | .imp (.var _) (.or (.var _) (.var _)) => True
  | .imp φ (.var _) => IsGenClauseBody φ
  | .imp φ .bot => IsAtomConj φ
  | _ => False

/-- Definitional unfolding of `IntFormula.IsClause`. -/
lemma isClause_def (φ : IntFormula P) :
    IsClause φ =
      match φ with
      | .var _ => True
      | .imp (.var _) (.or (.var _) (.var _)) => True
      | .imp a (.var _) => IsGenClauseBody a
      | .imp a .bot => IsAtomConj a
      | _ => False := rfl

/-- Every atomic variable conjunction is also a valid clause body. -/
theorem IsAtomConj.isClauseBody {φ : IntFormula P} (h : IsAtomConj φ) : IsClauseBody φ := by
  induction φ with
  | var _ => trivial
  | bot => exact h
  | and _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | or _ _ | imp _ _ => exact h.elim

/-- Every basic clause is an intuitionistic clause. -/
theorem IsBasicClause.isClause {φ : IntFormula P} (h : IsBasicClause φ) : IsClause φ := by
  cases φ with
  | var _ => trivial
  | bot | and _ _ | or _ _ => exact h.elim
  | imp a b =>
    cases b with
    | var r =>
      have hb : IsClauseBody a := by cases a <;> exact h
      have hg : IsGenClauseBody a := hb.isGenClauseBody
      cases a <;> exact hg
    | bot | and _ _ | imp _ _ => cases a <;> exact False.elim h
    | or c d => cases a <;> cases c <;> cases d <;> exact h

/-- Every atomic variable `var p` is a basic clause. -/
@[simp] theorem isBasicClause_var (p : P) : IsBasicClause (var p) := trivial

/-- Atomic disjunction-introduction formulas `p → (q ∨ r)` are basic clauses. -/
@[simp] theorem isBasicClause_imp_or_var (p q r : P) :
    IsBasicClause ((var p).imp ((var q).or (var r))) := trivial

/-- Falsum `⊥` is not a basic clause. -/
@[simp] theorem not_isBasicClause_bot : ¬ IsBasicClause (bot : IntFormula P) := False.elim

/-- Every atomic variable `var p` is an intuitionistic clause. -/
@[simp] theorem isClause_var (p : P) : IsClause (var p) := trivial

/-- Atomic disjunction-introduction formulas `p → (q ∨ r)` are intuitionistic clauses. -/
@[simp] theorem isClause_imp_or_var (p q r : P) :
    IsClause ((var p).imp ((var q).or (var r))) := trivial

/-- Falsum `⊥` is not an intuitionistic clause. -/
@[simp] theorem not_isClause_bot : ¬ IsClause (bot : IntFormula P) := False.elim

/-- Characterization of `IsClause` on falsum-consequent implications `φ → ⊥`. -/
@[simp] theorem isClause_imp_bot_iff (φ : IntFormula P) :
    IsClause (φ.imp .bot) ↔ IsAtomConj φ := by
  cases φ <;> exact Iff.rfl

/-- The falsum-premise clause `(p → ⊥) → r` is an intuitionistic clause. -/
@[simp] theorem isClause_imp_bot_imp_var (p r : P) :
    IsClause (((var p).imp .bot).imp (var r)) := trivial

/-- The falsum-premise clause `(p → ⊥) → r` is not a basic clause. -/
theorem not_isBasicClause_imp_bot_imp_var (p r : P) :
    ¬ IsBasicClause (((var p).imp .bot).imp (var r)) := False.elim

/-- Conjunctive falsum clauses `(p ∧ q) → ⊥` satisfy `IsClause`. -/
theorem isClause_atomConj_imp_bot {φ : IntFormula P} (h : IsAtomConj φ) :
    IsClause (φ.imp .bot) := by
  cases φ <;> exact h

/-- Higher-order implications `(p → q) → ⊥` do not satisfy `IsClause`. -/
theorem not_isClause_imp_var_imp_bot (p q : P) :
    ¬ IsClause (((var p).imp (var q)).imp .bot) := False.elim

end SubformulasAndConjunction

end IntFormula

/-- `IntProvable` of `IntFormula.conjFormulas l` holds iff every formula in `l` is provable. -/
theorem IntProvable.conjFormulas_iff {P : Type u} {Γ : Set (IntFormula P)}
    {l : List (IntFormula P)} :
    IntProvable Γ (IntFormula.conjFormulas l) ↔ ∀ φ ∈ l, IntProvable Γ φ := by
  match l with
  | [] => simp [IntProvable.top]
  | [φ] => simp
  | φ :: ψ :: rest =>
    rw [IntFormula.conjFormulas_cons_cons]
    refine ⟨fun h θ hθ ↦ ?_, fun h ↦ ?_⟩
    · rcases List.mem_cons.mp hθ with rfl | hθ
      · exact h.and_elim_left
      · exact (IntProvable.conjFormulas_iff.mp h.and_elim_right) θ hθ
    · refine .and_intro (h φ List.mem_cons_self) ?_
      exact IntProvable.conjFormulas_iff.mpr fun θ hθ ↦ h θ (List.mem_cons_of_mem _ hθ)

namespace ClausalTranslation

section Clauses

variable {P : Type u}

/-- Complex-subformula Mints clauses `M_X(χ)` for a flattening map `flat : IntFormula P → P`
and target atom set `X : Set P`. -/
@[expose] def mintsComplexClauses (flat : IntFormula P → P) (X : Set P) :
    IntFormula P → Set (IntFormula P)
  | .var _ | .bot => ∅
  | .and φ₁ φ₂ =>
    { (IntFormula.var (flat (φ₁.and φ₂))).imp (.var (flat φ₁)),
      (IntFormula.var (flat (φ₁.and φ₂))).imp (.var (flat φ₂)),
      ((IntFormula.var (flat φ₁)).and (.var (flat φ₂))).imp (.var (flat (φ₁.and φ₂))) }
  | .or φ₁ φ₂ =>
    { (IntFormula.var (flat φ₁)).imp (.var (flat (φ₁.or φ₂))),
      (IntFormula.var (flat φ₂)).imp (.var (flat (φ₁.or φ₂))) } ∪
      { θ | ∃ x ∈ X, θ = (((IntFormula.var (flat (φ₁.or φ₂))).and
        ((IntFormula.var (flat φ₁)).imp (.var x))).and
        ((IntFormula.var (flat φ₂)).imp (.var x))).imp (.var x) }
  | .imp φ₁ φ₂ =>
    { ((IntFormula.var (flat (φ₁.imp φ₂))).and (.var (flat φ₁))).imp (.var (flat φ₂)),
      ((IntFormula.var (flat φ₁)).imp (.var (flat φ₂))).imp (.var (flat (φ₁.imp φ₂))) }

/-- Complex-subformula Mints clauses for an atomic variable are empty. -/
@[simp] lemma mintsComplexClauses_var (flat : IntFormula P → P) (X : Set P) (p : P) :
    mintsComplexClauses flat X (.var p) = ∅ := rfl

/-- Complex-subformula Mints clauses for falsum `⊥` are empty. -/
@[simp] lemma mintsComplexClauses_bot (flat : IntFormula P → P) (X : Set P) :
    mintsComplexClauses flat X .bot = ∅ := rfl

/-- Definitional unfolding of `mintsComplexClauses` on conjunctions. -/
lemma mintsComplexClauses_and (flat : IntFormula P → P) (X : Set P) (φ₁ φ₂ : IntFormula P) :
    mintsComplexClauses flat X (φ₁.and φ₂) =
      { (IntFormula.var (flat (φ₁.and φ₂))).imp (.var (flat φ₁)),
        (IntFormula.var (flat (φ₁.and φ₂))).imp (.var (flat φ₂)),
        ((IntFormula.var (flat φ₁)).and (.var (flat φ₂))).imp (.var (flat (φ₁.and φ₂))) } := rfl

/-- Definitional unfolding of `mintsComplexClauses` on disjunctions. -/
lemma mintsComplexClauses_or (flat : IntFormula P → P) (X : Set P) (φ₁ φ₂ : IntFormula P) :
    mintsComplexClauses flat X (φ₁.or φ₂) =
      { (IntFormula.var (flat φ₁)).imp (.var (flat (φ₁.or φ₂))),
        (IntFormula.var (flat φ₂)).imp (.var (flat (φ₁.or φ₂))) } ∪
      { θ | ∃ x ∈ X, θ = (((IntFormula.var (flat (φ₁.or φ₂))).and
        ((IntFormula.var (flat φ₁)).imp (.var x))).and
        ((IntFormula.var (flat φ₂)).imp (.var x))).imp (.var x) } := rfl

/-- Definitional unfolding of `mintsComplexClauses` on implications. -/
lemma mintsComplexClauses_imp (flat : IntFormula P → P) (X : Set P) (φ₁ φ₂ : IntFormula P) :
    mintsComplexClauses flat X (φ₁.imp φ₂) =
      { ((IntFormula.var (flat (φ₁.imp φ₂))).and (.var (flat φ₁))).imp (.var (flat φ₂)),
        ((IntFormula.var (flat φ₁)).imp (.var (flat φ₂))).imp (.var (flat (φ₁.imp φ₂))) } := rfl

/-- Every formula in `mintsComplexClauses flat X χ` is a basic clause. -/
theorem isBasicClause_of_mem_mintsComplexClauses {flat : IntFormula P → P} {X : Set P}
    {χ θ : IntFormula P} (h : θ ∈ mintsComplexClauses flat X χ) : IntFormula.IsBasicClause θ := by
  cases χ with
  | var _ | bot => exact h.elim
  | and a b =>
    rcases h with rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · exact ⟨trivial, trivial⟩
  | or a b =>
    rcases h with (rfl | rfl) | ⟨x, _, rfl⟩
    · exact trivial
    · exact trivial
    · exact ⟨⟨trivial, trivial⟩, trivial⟩
  | imp a b =>
    rcases h with rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact trivial

/-- Mints' full clausal system `M_X` for a subformula list `Ξ : List (IntFormula P)`, flattening
map `flat : IntFormula P → P`, and fresh atom `y : P`. -/
@[expose] def mintsClauses (flat : IntFormula P → P) (Ξ : List (IntFormula P)) (y : P) :
    Set (IntFormula P) :=
  (⋃ χ ∈ Ξ, mintsComplexClauses flat {x | ∃ ψ ∈ Ξ, flat ψ = x} χ) ∪
    { ((IntFormula.conjFormulas (Ξ.map (fun ψ ↦ IntFormula.var (flat ψ)))).and (.var y)).imp
        (.var (flat .bot)),
      (IntFormula.var (flat .bot)).imp (.var y) } ∪
    { θ | ∃ ψ ∈ Ξ, θ = (IntFormula.var (flat .bot)).imp (.var (flat ψ)) }

/-- Definitional unfolding of `mintsClauses`. -/
lemma mintsClauses_def (flat : IntFormula P → P) (Ξ : List (IntFormula P)) (y : P) :
    mintsClauses flat Ξ y =
      (⋃ χ ∈ Ξ, mintsComplexClauses flat {x | ∃ ψ ∈ Ξ, flat ψ = x} χ) ∪
        { ((IntFormula.conjFormulas (Ξ.map (fun ψ ↦ IntFormula.var (flat ψ)))).and (.var y)).imp
            (.var (flat .bot)),
          (IntFormula.var (flat .bot)).imp (.var y) } ∪
        { θ | ∃ ψ ∈ Ξ, θ = (IntFormula.var (flat .bot)).imp (.var (flat ψ)) } := rfl

/-- Modified Mints' clausal system `N` relative to a subformula set `Ξ : Set (IntFormula P)` and
flattening map `flat : IntFormula P → P`, quantifying over all basic sentences `P`. -/
@[expose] def modMintsClauses (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) :
    Set (IntFormula P) :=
  (⋃ χ ∈ Ξ, mintsComplexClauses flat Set.univ χ) ∪
    { θ | ∃ x : P, θ = (IntFormula.var (flat .bot)).imp (.var x) }

/-- Definitional unfolding of `modMintsClauses`. -/
lemma modMintsClauses_def (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) :
    modMintsClauses flat Ξ =
      (⋃ χ ∈ Ξ, mintsComplexClauses flat Set.univ χ) ∪
        { θ | ∃ x : P, θ = (IntFormula.var (flat .bot)).imp (.var x) } := rfl

private theorem isAtomConj_conjFormulas_map_var (l : List P) (hne : l ≠ []) :
    IntFormula.IsAtomConj (IntFormula.conjFormulas (l.map IntFormula.var)) := by
  match l with
  | [] => exact (hne rfl).elim
  | [p] => simp
  | p :: q :: rest =>
    rw [List.map_cons, List.map_cons, IntFormula.conjFormulas_cons_cons]
    exact ⟨trivial, isAtomConj_conjFormulas_map_var (q :: rest) (List.cons_ne_nil q rest)⟩

/-- Every clause in `modMintsClauses flat Ξ` is a basic clause. -/
theorem isBasicClause_of_mem_modMintsClauses {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {θ : IntFormula P} (h : θ ∈ modMintsClauses flat Ξ) : IntFormula.IsBasicClause θ := by
  rcases h with hcomplex | ⟨x, rfl⟩
  · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, _, hθ⟩
    exact isBasicClause_of_mem_mintsComplexClauses hθ
  · exact trivial

/-- Every clause in `mintsClauses flat Ξ y` is a basic clause when `Ξ` is nonempty. -/
theorem isBasicClause_of_mem_mintsClauses {flat : IntFormula P → P} {Ξ : List (IntFormula P)}
    (hΞ : Ξ ≠ []) {y : P} {θ : IntFormula P} (h : θ ∈ mintsClauses flat Ξ y) :
    IntFormula.IsBasicClause θ := by
  rcases h with (hcomplex | (rfl | rfl)) | ⟨ψ, _, rfl⟩
  · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, _, hθ⟩
    exact isBasicClause_of_mem_mintsComplexClauses hθ
  · have hmap : (Ξ.map (fun ψ ↦ IntFormula.var (flat ψ))) = (Ξ.map flat).map IntFormula.var := by
      simp [List.map_map, Function.comp_def]
    change IntFormula.IsClauseBody
        (IntFormula.conjFormulas (Ξ.map (fun ψ ↦ IntFormula.var (flat ψ)))) ∧ True
    rw [hmap]
    exact ⟨(isAtomConj_conjFormulas_map_var (Ξ.map flat) (by simpa using hΞ)).isClauseBody,
      trivial⟩
  · exact trivial
  · exact trivial

end Clauses

section MintsAndModifiedMints

variable {P : Type u}

private theorem intProvable_of_intG3DerivN_clauses
    {flat : IntFormula P → P} {Ξ : Set (IntFormula P)} {X : Set P} {C : Set (IntFormula P)}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hX : flat '' Ξ ⊆ X)
    (hcomplex : ∀ χ ∈ Ξ, mintsComplexClauses flat X χ ⊆ C)
    (hbot : ∀ x ∈ X, (IntFormula.var (flat .bot)).imp (.var x) ∈ C)
    {n : ℕ} {Γ : List (IntFormula P)} {ψ : IntFormula P}
    (hΓ : ∀ γ ∈ Γ, γ ∈ Ξ) (hψ : ψ ∈ Ξ) (hd : IntG3DerivN n Γ ψ) :
    IntProvable (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Γ}) (.var (flat ψ)) := by
  induction hd with
  | ax hp =>
    exact .hyp (Set.mem_union_right _ ⟨_, hp, rfl⟩)
  | @botL _ Δ χ hb =>
    have hbotC : (IntFormula.var (flat .bot)).imp (.var (flat χ)) ∈ C := hbot _ (hX ⟨χ, hψ, rfl⟩)
    exact .mp (.hyp (Set.mem_union_left _ hbotC)) (.hyp (Set.mem_union_right _ ⟨.bot, hb, rfl⟩))
  | @andR _ Δ a b ha hb iha ihb =>
    have haΞ : a ∈ Ξ := hclosed (IntFormula.IsSubformula.and_left b (.refl a)) hψ
    have hbΞ : b ∈ Ξ := hclosed (IntFormula.IsSubformula.and_right a (.refl b)) hψ
    have hcl : ((IntFormula.var (flat a)).and (.var (flat b))).imp (.var (flat (a.and b))) ∈ C :=
      hcomplex _ hψ (by simp [mintsComplexClauses_and])
    exact .mp (.hyp (Set.mem_union_left _ hcl)) (.and_intro (iha hΓ haΞ) (ihb hΓ hbΞ))
  | @andL _ Δ a b χ hm _ ih =>
    have habΞ : a.and b ∈ Ξ := hΓ _ hm
    have haΞ : a ∈ Ξ := hclosed (IntFormula.IsSubformula.and_left b (.refl a)) habΞ
    have hbΞ : b ∈ Ξ := hclosed (IntFormula.IsSubformula.and_right a (.refl b)) habΞ
    have hΔ' : ∀ γ ∈ a :: b :: Δ, γ ∈ Ξ := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact haΞ
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hbΞ
        · exact hΓ _ hγ
    have ih' := ih hΔ' hψ
    have hcl₁ : (IntFormula.var (flat (a.and b))).imp (.var (flat a)) ∈ C :=
      hcomplex _ habΞ (by simp [mintsComplexClauses_and])
    have hcl₂ : (IntFormula.var (flat (a.and b))).imp (.var (flat b)) ∈ C :=
      hcomplex _ habΞ (by simp [mintsComplexClauses_and])
    have haP : IntProvable (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Δ})
        (.var (flat a)) :=
      .mp (.hyp (Set.mem_union_left _ hcl₁)) (.hyp (Set.mem_union_right _ ⟨_, hm, rfl⟩))
    have hbP : IntProvable (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Δ})
        (.var (flat b)) :=
      .mp (.hyp (Set.mem_union_left _ hcl₂)) (.hyp (Set.mem_union_right _ ⟨_, hm, rfl⟩))
    refine ih'.of_forall_provable fun θ hθ ↦ ?_
    rcases hθ with hθC | ⟨γ, hγ, rfl⟩
    · exact .hyp (Set.mem_union_left _ hθC)
    · rcases List.mem_cons.mp hγ with rfl | hγ
      · exact haP
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hbP
        · exact .hyp (Set.mem_union_right _ ⟨γ, hγ, rfl⟩)
  | @orR₁ _ Δ a b ha ih =>
    have haΞ : a ∈ Ξ := hclosed (IntFormula.IsSubformula.or_left b (.refl a)) hψ
    have hcl : (IntFormula.var (flat a)).imp (.var (flat (a.or b))) ∈ C :=
      hcomplex _ hψ (by simp [mintsComplexClauses_or])
    exact .mp (.hyp (Set.mem_union_left _ hcl)) (ih hΓ haΞ)
  | @orR₂ _ Δ a b hb ih =>
    have hbΞ : b ∈ Ξ := hclosed (IntFormula.IsSubformula.or_right a (.refl b)) hψ
    have hcl : (IntFormula.var (flat b)).imp (.var (flat (a.or b))) ∈ C :=
      hcomplex _ hψ (by simp [mintsComplexClauses_or])
    exact .mp (.hyp (Set.mem_union_left _ hcl)) (ih hΓ hbΞ)
  | @orL _ Δ a b χ hm _ _ iha ihb =>
    have habΞ : a.or b ∈ Ξ := hΓ _ hm
    have haΞ : a ∈ Ξ := hclosed (IntFormula.IsSubformula.or_left b (.refl a)) habΞ
    have hbΞ : b ∈ Ξ := hclosed (IntFormula.IsSubformula.or_right a (.refl b)) habΞ
    have hΔa : ∀ γ ∈ a :: Δ, γ ∈ Ξ :=
      fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun h ↦ h ▸ haΞ) (hΓ γ)
    have hΔb : ∀ γ ∈ b :: Δ, γ ∈ Ξ :=
      fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun h ↦ h ▸ hbΞ) (hΓ γ)
    have hia : IntProvable (insert (.var (flat a))
        (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Δ})) (.var (flat χ)) := by
      refine (iha hΔa hψ).mono fun θ hθ ↦ ?_
      rcases hθ with hθC | ⟨γ, hγ, rfl⟩
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hθC)
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨γ, hγ, rfl⟩)
    have hib : IntProvable (insert (.var (flat b))
        (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Δ})) (.var (flat χ)) := by
      refine (ihb hΔb hψ).mono fun θ hθ ↦ ?_
      rcases hθ with hθC | ⟨γ, hγ, rfl⟩
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hθC)
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨γ, hγ, rfl⟩)
    have hcl : (((IntFormula.var (flat (a.or b))).and ((IntFormula.var (flat a)).imp
        (.var (flat χ)))).and ((IntFormula.var (flat b)).imp (.var (flat χ)))).imp
        (.var (flat χ)) ∈ C :=
      hcomplex _ habΞ (Set.mem_union_right _ ⟨flat χ, hX ⟨χ, hψ, rfl⟩, rfl⟩)
    exact .mp (.hyp (Set.mem_union_left _ hcl))
      (.and_intro (.and_intro (.hyp (Set.mem_union_right _ ⟨_, hm, rfl⟩))
        (IntProvable.insert_iff.mp hia)) (IntProvable.insert_iff.mp hib))
  | @impR _ Δ a b _ ih =>
    have haΞ : a ∈ Ξ := hclosed (IntFormula.IsSubformula.imp_left b (.refl a)) hψ
    have hbΞ : b ∈ Ξ := hclosed (IntFormula.IsSubformula.imp_right a (.refl b)) hψ
    have hΔa : ∀ γ ∈ a :: Δ, γ ∈ Ξ :=
      fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun h ↦ h ▸ haΞ) (hΓ γ)
    have hi : IntProvable (insert (.var (flat a))
        (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Δ})) (.var (flat b)) := by
      refine (ih hΔa hbΞ).mono fun θ hθ ↦ ?_
      rcases hθ with hθC | ⟨γ, hγ, rfl⟩
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hθC)
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨γ, hγ, rfl⟩)
    have hcl : ((IntFormula.var (flat a)).imp (.var (flat b))).imp (.var (flat (a.imp b))) ∈ C :=
      hcomplex _ hψ (by simp [mintsComplexClauses_imp])
    exact .mp (.hyp (Set.mem_union_left _ hcl)) (IntProvable.insert_iff.mp hi)
  | @impL _ Δ a b χ hm _ _ iha ihb =>
    have habΞ : a.imp b ∈ Ξ := hΓ _ hm
    have haΞ : a ∈ Ξ := hclosed (IntFormula.IsSubformula.imp_left b (.refl a)) habΞ
    have hbΞ : b ∈ Ξ := hclosed (IntFormula.IsSubformula.imp_right a (.refl b)) habΞ
    have hΔb : ∀ γ ∈ b :: Δ, γ ∈ Ξ :=
      fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun h ↦ h ▸ hbΞ) (hΓ γ)
    have hcl : ((IntFormula.var (flat (a.imp b))).and (.var (flat a))).imp (.var (flat b)) ∈ C :=
      hcomplex _ habΞ (by simp [mintsComplexClauses_imp])
    have hbP : IntProvable (C ∪ (fun γ ↦ IntFormula.var (flat γ)) '' {γ | γ ∈ Δ})
        (.var (flat b)) :=
      .mp (.hyp (Set.mem_union_left _ hcl))
        (.and_intro (.hyp (Set.mem_union_right _ ⟨_, hm, rfl⟩)) (iha hΓ haΞ))
    refine (ihb hΔb hψ).of_forall_provable fun θ hθ ↦ ?_
    rcases hθ with hθC | ⟨γ, hγ, rfl⟩
    · exact .hyp (Set.mem_union_left _ hθC)
    · rcases List.mem_cons.mp hγ with rfl | hγ
      · exact hbP
      · exact .hyp (Set.mem_union_right _ ⟨γ, hγ, rfl⟩)

/-- Unflattening substitution mapping `flat χ ↦ χ` on `Ξ`, `flat ⊥ ↦ ⊥`, `extraBot ↦ ⊥`,
and leaving all remaining atoms untouched. -/
@[expose] noncomputable def unflatSubst (flat : IntFormula P → P) (Ξ : Set (IntFormula P))
    (extraBot : Set P) (a : P) : IntFormula P :=
  @ite _ (a = flat .bot ∨ a ∈ extraBot) (Classical.propDecidable _) .bot
    (@dite _ (∃ χ ∈ Ξ, flat χ = a) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ .var a))

/-- Definitional unfolding of `unflatSubst`. -/
lemma unflatSubst_def (flat : IntFormula P → P) (Ξ : Set (IntFormula P))
    (extraBot : Set P) (a : P) :
    unflatSubst flat Ξ extraBot a =
      @ite _ (a = flat .bot ∨ a ∈ extraBot) (Classical.propDecidable _) .bot
        (@dite _ (∃ χ ∈ Ξ, flat χ = a) (Classical.propDecidable _)
          (fun h ↦ h.choose) (fun _ ↦ .var a)) := rfl

/-- Unflattening substitution evaluates to `⊥` on `flat ⊥`. -/
@[simp] theorem unflatSubst_flat_bot (flat : IntFormula P → P) (Ξ : Set (IntFormula P))
    (extraBot : Set P) : unflatSubst flat Ξ extraBot (flat .bot) = .bot := by
  classical
  simp [unflatSubst]

/-- Unflattening substitution evaluates to `⊥` on every designated auxiliary atom in
`extraBot`. -/
theorem unflatSubst_of_mem_extraBot {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {extraBot : Set P} {a : P} (ha : a ∈ extraBot) :
    unflatSubst flat Ξ extraBot a = .bot := by
  classical
  simp [unflatSubst, ha]

/-- Unflattening substitution recovers `χ` on `flat χ` for every `χ ∈ Ξ` when `flat` is
injective on `insert ⊥ Ξ` and `extraBot` is disjoint from `flat '' insert ⊥ Ξ`. -/
theorem unflatSubst_flat_of_mem {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {extraBot : Set P} (hinj : Set.InjOn flat (insert .bot Ξ))
    (hdisj : ∀ a ∈ extraBot, a ∉ flat '' insert .bot Ξ)
    {χ : IntFormula P} (hχ : χ ∈ Ξ) :
    unflatSubst flat Ξ extraBot (flat χ) = χ := by
  classical
  by_cases hbot : χ = .bot
  · subst hbot; exact unflatSubst_flat_bot flat Ξ extraBot
  · have hneBot : flat χ ≠ flat .bot := fun heq ↦
      hbot (hinj (Set.mem_insert_of_mem _ hχ) (Set.mem_insert _ _) heq)
    have hnotEx : flat χ ∉ extraBot := fun hex ↦
      hdisj _ hex ⟨χ, Set.mem_insert_of_mem _ hχ, rfl⟩
    have hex : ∃ ψ ∈ Ξ, flat ψ = flat χ := ⟨χ, hχ, rfl⟩
    simp only [unflatSubst, hneBot, hnotEx, or_self, hex, ↓reduceIte, ↓reduceDIte]
    exact hinj (Set.mem_insert_of_mem _ hex.choose_spec.1) (Set.mem_insert_of_mem _ hχ)
      hex.choose_spec.2

/-- Unflattening substitution fixes atoms outside both `flat '' insert ⊥ Ξ` and `extraBot`. -/
theorem unflatSubst_of_notMem {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {extraBot : Set P} {a : P}
    (hnotImg : a ∉ flat '' insert .bot Ξ) (hnotEx : a ∉ extraBot) :
    unflatSubst flat Ξ extraBot a = .var a := by
  classical
  have h1 : a ≠ flat .bot := fun heq ↦ hnotImg ⟨.bot, Set.mem_insert _ _, heq.symm⟩
  have h2 : ¬ ∃ χ ∈ Ξ, flat χ = a := fun ⟨χ, hχ, heq⟩ ↦
    hnotImg ⟨χ, Set.mem_insert_of_mem _ hχ, heq⟩
  simp [unflatSubst, h1, hnotEx, h2]

/-- Every complex-subformula clause in `mintsComplexClauses flat X χ` (`χ ∈ Ξ`) becomes
intuitionistically provable from `∅` under `unflatSubst`. -/
theorem intProvable_bind_unflatSubst_mintsComplexClauses
    {flat : IntFormula P → P} {Ξ : Set (IntFormula P)} {X : Set P} {extraBot : Set P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hinj : Set.InjOn flat (insert .bot Ξ))
    (hdisj : ∀ a ∈ extraBot, a ∉ flat '' insert .bot Ξ)
    {χ θ : IntFormula P} (hχ : χ ∈ Ξ) (hθ : θ ∈ mintsComplexClauses flat X χ) :
    IntProvable ∅ (θ.bind (unflatSubst flat Ξ extraBot)) := by
  let σ := unflatSubst flat Ξ extraBot
  cases χ with
  | var _ | bot => exact hθ.elim
  | and a b =>
    have ha := unflatSubst_flat_of_mem hinj hdisj
      (hclosed (IntFormula.IsSubformula.and_left b (.refl a)) hχ)
    have hb := unflatSubst_flat_of_mem hinj hdisj
      (hclosed (IntFormula.IsSubformula.and_right a (.refl b)) hχ)
    have hab := unflatSubst_flat_of_mem hinj hdisj hχ
    rcases hθ with rfl | rfl | rfl
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, hab, ha]
      exact .axC1 a b
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, hab, hb]
      exact .axC2 a b
    · simp only [IntFormula.bind_imp, IntFormula.bind_and, IntFormula.bind_var, ha, hb, hab]
      exact IntProvable.and_imp_iff.mpr (.axC3 a b)
  | or a b =>
    have ha := unflatSubst_flat_of_mem hinj hdisj
      (hclosed (IntFormula.IsSubformula.or_left b (.refl a)) hχ)
    have hb := unflatSubst_flat_of_mem hinj hdisj
      (hclosed (IntFormula.IsSubformula.or_right a (.refl b)) hχ)
    have hab := unflatSubst_flat_of_mem hinj hdisj hχ
    rcases hθ with (rfl | rfl) | ⟨x, _, rfl⟩
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, ha, hab]
      exact .axD1 a b
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, hb, hab]
      exact .axD2 a b
    · simp only [IntFormula.bind_imp, IntFormula.bind_and, IntFormula.bind_var, ha, hb, hab]
      rw [← IntProvable.insert_iff]
      have htop : IntProvable (insert (((a.or b).and (a.imp (σ x))).and (b.imp (σ x))) ∅)
          (((a.or b).and (a.imp (σ x))).and (b.imp (σ x))) := .hyp (Set.mem_insert _ _)
      have hleft := htop.and_elim_left
      exact .or_elim hleft.and_elim_right htop.and_elim_right hleft.and_elim_left
  | imp a b =>
    have ha := unflatSubst_flat_of_mem hinj hdisj
      (hclosed (IntFormula.IsSubformula.imp_left b (.refl a)) hχ)
    have hb := unflatSubst_flat_of_mem hinj hdisj
      (hclosed (IntFormula.IsSubformula.imp_right a (.refl b)) hχ)
    have hab := unflatSubst_flat_of_mem hinj hdisj hχ
    rcases hθ with rfl | rfl
    · simp only [IntFormula.bind_imp, IntFormula.bind_and, IntFormula.bind_var, hab, ha, hb]
      rw [← IntProvable.insert_iff]
      have htop : IntProvable (insert ((a.imp b).and a) ∅) ((a.imp b).and a) :=
        .hyp (Set.mem_insert _ _)
      exact .mp htop.and_elim_left htop.and_elim_right
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, ha, hb, hab]
      exact IntProvable.imp_refl (a.imp b)

/-- Repaired Mints' clausal representation theorem: for any subformula-closed list
`Ξ : List (IntFormula P)` containing `φ`, flattening map `flat : IntFormula P → P` injective
on `insert .bot {χ | χ ∈ Ξ}`, and fresh basic sentence `y ∉ flat '' insert .bot {χ | χ ∈ Ξ}`,
`IntProvable ∅ φ ↔ IntProvable (mintsClauses flat Ξ y) (.var (flat φ))`. -/
theorem intProvable_mints_iff {φ : IntFormula P} {Ξ : List (IntFormula P)}
    {flat : IntFormula P → P} {y : P}
    (hclosed : IntFormula.IsSubformulaClosed {χ | χ ∈ Ξ})
    (hφ : φ ∈ Ξ)
    (hinj : Set.InjOn flat (insert .bot {χ | χ ∈ Ξ}))
    (hy : y ∉ flat '' insert .bot {χ | χ ∈ Ξ}) :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      IntProvable (mintsClauses flat Ξ y) (.var (flat φ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hd⟩ := IntProvable.empty_iff_intG3Deriv.mp h
    have hsim := intProvable_of_intG3DerivN_clauses
      (flat := flat) (Ξ := {χ | χ ∈ Ξ}) (X := {x | ∃ ψ ∈ Ξ, flat ψ = x})
      (C := mintsClauses flat Ξ y)
      hclosed
      (fun x ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ, heq⟩)
      (fun χ hχ θ hθ ↦ Set.mem_union_left _ (Set.mem_union_left _
        ((Set.mem_iUnion₂).mpr ⟨χ, hχ, hθ⟩)))
      (fun x ⟨ψ, hψ, heq⟩ ↦ heq ▸ Set.mem_union_right _ ⟨ψ, hψ, rfl⟩)
      (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hφ hd
    refine hsim.mono fun θ hθ ↦ ?_
    rcases hθ with hθM | ⟨γ, hγ, _⟩
    · exact hθM
    · exact False.elim (List.not_mem_nil hγ)
  · let σ := unflatSubst flat {χ | χ ∈ Ξ} {y}
    have hdisj : ∀ a ∈ ({y} : Set P), a ∉ flat '' insert .bot {χ | χ ∈ Ξ} := by
      rintro a rfl; exact hy
    have hbind := h.bind σ
    dsimp only [σ] at hbind
    rw [IntFormula.bind_var, unflatSubst_flat_of_mem hinj hdisj hφ] at hbind
    refine hbind.of_forall_provable fun θ hθ ↦ ?_
    rcases hθ with ⟨ψ, hψM, rfl⟩
    rcases hψM with (hcomplex | (rfl | rfl)) | ⟨ψ', _, rfl⟩
    · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, hχ, hθ'⟩
      exact intProvable_bind_unflatSubst_mintsComplexClauses hclosed hinj hdisj hχ hθ'
    · simp only [IntFormula.bind_imp, IntFormula.bind_and, IntFormula.bind_var,
        unflatSubst_of_mem_extraBot (Set.mem_singleton y), unflatSubst_flat_bot]
      rw [← IntProvable.insert_iff]
      exact (.hyp (Set.mem_insert _ _) : IntProvable _ _).and_elim_right
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, unflatSubst_flat_bot]
      exact .axEFQ (σ y)
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, unflatSubst_flat_bot]
      exact .axEFQ (σ (flat ψ'))

/-- Modified Mints' clausal representation theorem: for any subformula-closed set `Ξ` containing
`φ` and flattening map `flat : IntFormula P → P` injective on `insert .bot Ξ`,
`IntProvable ∅ φ ↔ IntProvable (modMintsClauses flat Ξ) (.var (flat φ))`. -/
theorem intProvable_modMints_iff {φ : IntFormula P} {Ξ : Set (IntFormula P)}
    {flat : IntFormula P → P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hφ : φ ∈ Ξ)
    (hinj : Set.InjOn flat (insert .bot Ξ)) :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      IntProvable (modMintsClauses flat Ξ) (.var (flat φ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hd⟩ := IntProvable.empty_iff_intG3Deriv.mp h
    have hsim := intProvable_of_intG3DerivN_clauses
      (flat := flat) (Ξ := Ξ) (X := Set.univ) (C := modMintsClauses flat Ξ)
      hclosed (fun _ _ ↦ Set.mem_univ _)
      (fun χ hχ θ hθ ↦ Set.mem_union_left _ ((Set.mem_iUnion₂).mpr ⟨χ, hχ, hθ⟩))
      (fun x _ ↦ Set.mem_union_right _ ⟨x, rfl⟩)
      (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hφ hd
    refine hsim.mono fun θ hθ ↦ ?_
    rcases hθ with hθN | ⟨γ, hγ, _⟩
    · exact hθN
    · exact False.elim (List.not_mem_nil hγ)
  · let σ := unflatSubst flat Ξ ∅
    have hdisj : ∀ a ∈ (∅ : Set P), a ∉ flat '' insert .bot Ξ := fun _ ha ↦ ha.elim
    have hbind := h.bind σ
    dsimp only [σ] at hbind
    rw [IntFormula.bind_var, unflatSubst_flat_of_mem hinj hdisj hφ] at hbind
    refine hbind.of_forall_provable fun θ hθ ↦ ?_
    rcases hθ with ⟨ψ, hψN, rfl⟩
    rcases hψN with hcomplex | ⟨x, rfl⟩
    · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, hχ, hθ'⟩
      exact intProvable_bind_unflatSubst_mintsComplexClauses hclosed hinj hdisj hχ hθ'
    · simp only [IntFormula.bind_imp, IntFormula.bind_var, unflatSubst_flat_bot]
      exact .axEFQ (σ x)

/-- Deductive equivalence between modified Mints clauses `modMintsClauses flat {χ | χ ∈ Ξ}` and
Mints' clausal system `mintsClauses flat Ξ y` on `var (flat φ)`. -/
theorem intProvable_modMints_iff_mintsClauses {φ : IntFormula P} {Ξ : List (IntFormula P)}
    {flat : IntFormula P → P} {y : P}
    (hclosed : IntFormula.IsSubformulaClosed {χ | χ ∈ Ξ})
    (hφ : φ ∈ Ξ)
    (hinj : Set.InjOn flat (insert .bot {χ | χ ∈ Ξ}))
    (hy : y ∉ flat '' insert .bot {χ | χ ∈ Ξ}) :
    IntProvable (modMintsClauses flat {χ | χ ∈ Ξ}) (.var (flat φ)) ↔
      IntProvable (mintsClauses flat Ξ y) (.var (flat φ)) :=
  (intProvable_modMints_iff hclosed hφ hinj).symm.trans
    (intProvable_mints_iff hclosed hφ hinj hy)

end MintsAndModifiedMints

section ResolutionAndReductions

variable {P : Type u}

/-- Extension characterization of atomic derivability: `insert (.var p) C ⊢ .var q` iff every
superset `D ⊇ C` deriving `.var p` also derives `.var q`. -/
theorem inf_resolution {C : Set (IntFormula P)} {p q : P} :
    IntProvable (insert (.var p) C) (.var q) ↔
      ∀ D : Set (IntFormula P), C ⊆ D → IntProvable D (.var p) → IntProvable D (.var q) := by
  refine ⟨fun h D hCD hp ↦ h.of_forall_provable fun θ hθ ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hθ with rfl | hθC
    · exact hp
    · exact .hyp (hCD hθC)
  · exact h (insert (.var p) C) (Set.subset_insert _ _) (.hyp (Set.mem_insert _ _))

/-- Basic-clausal extension characterization: when `C` consists of basic clauses,
`insert (.var p) C ⊢ .var q` iff every basic-clausal superset `D ⊇ C` deriving `.var p` also
derives `.var q`. -/
theorem inf_resolution_basicClause {C : Set (IntFormula P)}
    (hC : ∀ θ ∈ C, IntFormula.IsBasicClause θ) {p q : P} :
    IntProvable (insert (.var p) C) (.var q) ↔
      ∀ D : Set (IntFormula P), C ⊆ D → (∀ θ ∈ D, IntFormula.IsBasicClause θ) →
        IntProvable D (.var p) → IntProvable D (.var q) := by
  refine ⟨fun h D hCD _ hp ↦ inf_resolution.mp h D hCD hp, fun h ↦ ?_⟩
  refine h (insert (.var p) C) (Set.subset_insert _ _) (fun θ hθ ↦ ?_) (.hyp (Set.mem_insert _ _))
  rcases Set.mem_insert_iff.mp hθ with rfl | hθC
  · exact IntFormula.isBasicClause_var p
  · exact hC θ hθC

/-- Conjunction reduction relative to `C ∪ modMintsClauses flat Ξ`: `♭(χ₁ ∧ χ₂)` is provable
iff `♭χ₁ ∧ ♭χ₂` is provable. -/
theorem modMints_and_iff {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {C : Set (IntFormula P)} {χ₁ χ₂ : IntFormula P} (hχ : (χ₁.and χ₂) ∈ Ξ) :
    IntProvable (C ∪ modMintsClauses flat Ξ) (.var (flat (χ₁.and χ₂))) ↔
      IntProvable (C ∪ modMintsClauses flat Ξ)
        ((IntFormula.var (flat χ₁)).and (.var (flat χ₂))) := by
  have hmem : ∀ θ ∈ mintsComplexClauses flat Set.univ (χ₁.and χ₂),
      θ ∈ C ∪ modMintsClauses flat Ξ := fun θ hθ ↦
    Set.mem_union_right _ (Set.mem_union_left _ ((Set.mem_iUnion₂).mpr ⟨χ₁.and χ₂, hχ, hθ⟩))
  have h1 : (IntFormula.var (flat (χ₁.and χ₂))).imp (.var (flat χ₁)) ∈
      C ∪ modMintsClauses flat Ξ := hmem _ (by simp [mintsComplexClauses_and])
  have h2 : (IntFormula.var (flat (χ₁.and χ₂))).imp (.var (flat χ₂)) ∈
      C ∪ modMintsClauses flat Ξ := hmem _ (by simp [mintsComplexClauses_and])
  have h3 : ((IntFormula.var (flat χ₁)).and (.var (flat χ₂))).imp (.var (flat (χ₁.and χ₂))) ∈
      C ∪ modMintsClauses flat Ξ :=
    hmem _ (by simp [mintsComplexClauses_and])
  exact ⟨fun h ↦ .and_intro (.mp (.hyp h1) h) (.mp (.hyp h2) h), fun h ↦ .mp (.hyp h3) h⟩

/-- Disjunction reduction relative to `C ∪ modMintsClauses flat Ξ`: `♭(χ₁ ∨ χ₂)` is provable iff
`((♭χ₁ → x) ∧ (♭χ₂ → x)) → x` is provable for every `x : P`. -/
theorem modMints_or_iff {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {C : Set (IntFormula P)} {χ₁ χ₂ : IntFormula P} (hχ : (χ₁.or χ₂) ∈ Ξ) :
    IntProvable (C ∪ modMintsClauses flat Ξ) (.var (flat (χ₁.or χ₂))) ↔
      ∀ x : P, IntProvable (C ∪ modMintsClauses flat Ξ)
        ((((IntFormula.var (flat χ₁)).imp (.var x)).and
          ((IntFormula.var (flat χ₂)).imp (.var x))).imp (.var x)) := by
  have hmem : ∀ θ ∈ mintsComplexClauses flat Set.univ (χ₁.or χ₂),
      θ ∈ C ∪ modMintsClauses flat Ξ := fun θ hθ ↦
    Set.mem_union_right _ (Set.mem_union_left _ ((Set.mem_iUnion₂).mpr ⟨χ₁.or χ₂, hχ, hθ⟩))
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hcl : (((IntFormula.var (flat (χ₁.or χ₂))).and
        ((IntFormula.var (flat χ₁)).imp (.var x))).and
        ((IntFormula.var (flat χ₂)).imp (.var x))).imp (.var x) ∈
        C ∪ modMintsClauses flat Ξ :=
      hmem _ (Set.mem_union_right _ ⟨x, Set.mem_univ x, rfl⟩)
    rw [← IntProvable.insert_iff]
    let S := insert (((IntFormula.var (flat χ₁)).imp (.var x)).and
      ((IntFormula.var (flat χ₂)).imp (.var x))) (C ∪ modMintsClauses flat Ξ)
    have hp : IntProvable S
        (((IntFormula.var (flat χ₁)).imp (.var x)).and
          ((IntFormula.var (flat χ₂)).imp (.var x))) :=
      .hyp (Set.mem_insert _ _)
    have hw : IntProvable S (.var (flat (χ₁.or χ₂))) := h.mono (Set.subset_insert _ _)
    exact .mp (.hyp (Set.mem_insert_of_mem _ hcl))
      (.and_intro (.and_intro hw hp.and_elim_left) hp.and_elim_right)
  · have h1 : (IntFormula.var (flat χ₁)).imp (.var (flat (χ₁.or χ₂))) ∈
        C ∪ modMintsClauses flat Ξ := hmem _ (by simp [mintsComplexClauses_or])
    have h2 : (IntFormula.var (flat χ₂)).imp (.var (flat (χ₁.or χ₂))) ∈
        C ∪ modMintsClauses flat Ξ := hmem _ (by simp [mintsComplexClauses_or])
    exact .mp (h (flat (χ₁.or χ₂))) (.and_intro (.hyp h1) (.hyp h2))

/-- Implication reduction relative to `C ∪ modMintsClauses flat Ξ`: `♭(χ₁ → χ₂)` is provable
iff `♭χ₂` is provable from `insert (var (flat χ₁)) (C ∪ modMintsClauses flat Ξ)`. -/
theorem modMints_imp_iff {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {C : Set (IntFormula P)} {χ₁ χ₂ : IntFormula P} (hχ : (χ₁.imp χ₂) ∈ Ξ) :
    IntProvable (C ∪ modMintsClauses flat Ξ) (.var (flat (χ₁.imp χ₂))) ↔
      IntProvable (insert (.var (flat χ₁)) (C ∪ modMintsClauses flat Ξ)) (.var (flat χ₂)) := by
  have hmem : ∀ θ ∈ mintsComplexClauses flat Set.univ (χ₁.imp χ₂),
      θ ∈ C ∪ modMintsClauses flat Ξ := fun θ hθ ↦
    Set.mem_union_right _ (Set.mem_union_left _ ((Set.mem_iUnion₂).mpr ⟨χ₁.imp χ₂, hχ, hθ⟩))
  have h1 : ((IntFormula.var (flat (χ₁.imp χ₂))).and (.var (flat χ₁))).imp (.var (flat χ₂)) ∈
      C ∪ modMintsClauses flat Ξ := hmem _ (by simp [mintsComplexClauses_imp])
  have h2 : ((IntFormula.var (flat χ₁)).imp (.var (flat χ₂))).imp (.var (flat (χ₁.imp χ₂))) ∈
      C ∪ modMintsClauses flat Ξ := hmem _ (by simp [mintsComplexClauses_imp])
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact .mp (.hyp (Set.mem_insert_of_mem _ h1))
      (.and_intro (h.mono (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))
  · exact .mp (.hyp h2) (IntProvable.insert_iff.mp h)

/-- Falsum reduction relative to `C ∪ modMintsClauses flat Ξ`: `♭⊥` is provable iff every atom
`var x` is provable. -/
theorem modMints_bot_iff {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {C : Set (IntFormula P)} :
    IntProvable (C ∪ modMintsClauses flat Ξ) (.var (flat .bot)) ↔
      ∀ x : P, IntProvable (C ∪ modMintsClauses flat Ξ) (.var x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ h (flat .bot)⟩
  have hcl : (IntFormula.var (flat .bot)).imp (.var x) ∈ C ∪ modMintsClauses flat Ξ :=
    Set.mem_union_right _ (Set.mem_union_right _ ⟨x, rfl⟩)
  exact .mp (.hyp hcl) h

end ResolutionAndReductions

end ClausalTranslation

namespace IntFormula

section FlatteningExistence

private def isVarFormula {P : Type u} : IntFormula P → Prop
  | .var _ => True
  | _ => False

private lemma exists_flat_list_aux {P : Type u} [Infinite P] (reserved : Finset P) :
    ∀ l : List (IntFormula P), ∃ f : IntFormula P → P,
      (∀ p : P, f (.var p) = p) ∧
      Set.InjOn f {χ | χ ∈ l ∧ ¬ isVarFormula χ} ∧
      (∀ χ ∈ l, ¬ isVarFormula χ → f χ ∉ reserved) := by
  classical
  intro l
  induction l with
  | nil =>
    refine ⟨fun | .var p => p | _ => Classical.arbitrary P, fun _ ↦ rfl, ?_, ?_⟩
    · intro χ hχ
      exact (List.not_mem_nil hχ.1).elim
    · intro χ hχ
      exact (List.not_mem_nil hχ).elim
  | cons hd tl ih =>
    rcases ih with ⟨f, hvar, hinj, hres⟩
    by_cases hcond : isVarFormula hd ∨ hd ∈ tl
    · refine ⟨f, hvar, ?_, ?_⟩
      · intro χ₁ h₁ χ₂ h₂ heq
        have ht₁ : χ₁ ∈ tl ∧ ¬ isVarFormula χ₁ := by
          rcases List.mem_cons.mp h₁.1 with rfl | htl
          · exact ⟨hcond.resolve_left h₁.2, h₁.2⟩
          · exact ⟨htl, h₁.2⟩
        have ht₂ : χ₂ ∈ tl ∧ ¬ isVarFormula χ₂ := by
          rcases List.mem_cons.mp h₂.1 with rfl | htl
          · exact ⟨hcond.resolve_left h₂.2, h₂.2⟩
          · exact ⟨htl, h₂.2⟩
        exact hinj ht₁ ht₂ heq
      · intro χ hχ hnv
        rcases List.mem_cons.mp hχ with rfl | htl
        · exact hres χ (hcond.resolve_left hnv) hnv
        · exact hres χ htl hnv
    · push Not at hcond
      rcases hcond with ⟨hnvhd, hnotmem⟩
      let forbidden : Finset P := reserved ∪ tl.toFinset.image f
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset forbidden
      have haRes : a ∉ reserved := fun h ↦ ha (Finset.mem_union_left _ h)
      have haImg : ∀ ψ ∈ tl, f ψ ≠ a := fun ψ hψ heq ↦
        ha (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ψ, List.mem_toFinset.mpr hψ, heq⟩))
      let f' : IntFormula P → P := fun χ ↦ if χ = hd then a else f χ
      refine ⟨f', fun p ↦ ?_, ?_, ?_⟩
      · have hne : IntFormula.var p ≠ hd := fun heq ↦ hnvhd (heq ▸ trivial)
        simp [f', hne, hvar]
      · intro χ₁ h₁ χ₂ h₂ heq
        rcases List.mem_cons.mp h₁.1 with h₁eq | h₁tl <;>
          rcases List.mem_cons.mp h₂.1 with h₂eq | h₂tl
        · exact h₁eq.trans h₂eq.symm
        · have hne₂ : χ₂ ≠ hd := fun h ↦ hnotmem (h ▸ h₂tl)
          simp only [f', h₁eq, ite_true] at heq
          simp only [hne₂, ite_false] at heq
          exact (haImg χ₂ h₂tl heq.symm).elim
        · have hne₁ : χ₁ ≠ hd := fun h ↦ hnotmem (h ▸ h₁tl)
          simp only [f', h₂eq, ite_true] at heq
          simp only [hne₁, ite_false] at heq
          exact (haImg χ₁ h₁tl heq).elim
        · have hne₁ : χ₁ ≠ hd := fun h ↦ hnotmem (h ▸ h₁tl)
          have hne₂ : χ₂ ≠ hd := fun h ↦ hnotmem (h ▸ h₂tl)
          simp only [f', hne₁, hne₂, ite_false] at heq
          exact hinj ⟨h₁tl, h₁.2⟩ ⟨h₂tl, h₂.2⟩ heq
      · intro χ hχ hnv
        rcases List.mem_cons.mp hχ with rfl | htl
        · simp [f', haRes]
        · have hne : χ ≠ hd := fun h ↦ hnotmem (h ▸ htl)
          simp [f', hne, hres χ htl hnv]

/-- Over any infinite type `P` of basic sentences, every formula `φ : IntFormula P` admits a
flattening map `flat : IntFormula P → P` fixing all atomic variables (`flat (var p) = p`) and
injective on `insert ⊥ φ.subformulaList`. -/
theorem exists_flat_injOn {P : Type u} [Infinite P] (φ : IntFormula P) :
    ∃ flat : IntFormula P → P,
      (∀ p : P, flat (.var p) = p) ∧
      Set.InjOn flat (insert .bot {χ | χ ∈ subformulaList φ}) := by
  classical
  let l : List (IntFormula P) := .bot :: subformulaList φ
  let reserved : Finset P :=
    (l.filterMap fun | .var p => some p | _ => none).toFinset
  obtain ⟨flat, hvar, hinj, hres⟩ := exists_flat_list_aux reserved l
  refine ⟨flat, hvar, ?_⟩
  intro χ₁ h₁ χ₂ h₂ heq
  have h₁l : χ₁ ∈ l := List.mem_cons.mpr (by simpa using h₁)
  have h₂l : χ₂ ∈ l := List.mem_cons.mpr (by simpa using h₂)
  by_cases hv₁ : isVarFormula χ₁ <;> by_cases hv₂ : isVarFormula χ₂
  · cases χ₁ with
    | var p₁ =>
      cases χ₂ with
      | var p₂ =>
        rw [hvar p₁, hvar p₂] at heq
        exact congrArg IntFormula.var heq
      | bot | and _ _ | or _ _ | imp _ _ => exact hv₂.elim
    | bot | and _ _ | or _ _ | imp _ _ => exact hv₁.elim
  · cases χ₁ with
    | var p₁ =>
      have hp₁ : p₁ ∈ reserved := by
        simp only [reserved, List.mem_toFinset, List.mem_filterMap]
        exact ⟨.var p₁, h₁l, rfl⟩
      rw [hvar p₁] at heq
      exact (hres χ₂ h₂l hv₂ (heq.symm ▸ hp₁)).elim
    | bot | and _ _ | or _ _ | imp _ _ => exact hv₁.elim
  · cases χ₂ with
    | var p₂ =>
      have hp₂ : p₂ ∈ reserved := by
        simp only [reserved, List.mem_toFinset, List.mem_filterMap]
        exact ⟨.var p₂, h₂l, rfl⟩
      rw [hvar p₂] at heq
      exact (hres χ₁ h₁l hv₁ (heq ▸ hp₂)).elim
    | bot | and _ _ | or _ _ | imp _ _ => exact hv₂.elim
  · exact hinj ⟨h₁l, hv₁⟩ ⟨h₂l, hv₂⟩ heq

end FlatteningExistence

end IntFormula

namespace ClausalTranslation

section SanityChecks

/-- Non-vacuity and consistency check over any infinite carrier `P` of basic sentences: there
exists an injective flattening map `flat` on
`insert .bot {χ | χ ∈ (.bot : IntFormula P).subformulaList}` for which
`modMintsClauses flat {χ | χ ∈ (.bot : IntFormula P).subformulaList}` does not derive
`.var (flat .bot)`. -/
theorem not_intProvable_modMints_bot {P : Type u} [Infinite P] :
    ∃ (flat : IntFormula P → P),
      Set.InjOn flat (insert .bot {χ | χ ∈ IntFormula.subformulaList (.bot : IntFormula P)}) ∧
      ¬ IntProvable
          (modMintsClauses flat {χ | χ ∈ IntFormula.subformulaList (.bot : IntFormula P)})
          (.var (flat .bot)) := by
  obtain ⟨flat, _, hinj⟩ := IntFormula.exists_flat_injOn (.bot : IntFormula P)
  refine ⟨flat, hinj, fun h ↦ ?_⟩
  have hbot : IntProvable (∅ : Set (IntFormula P)) .bot :=
    (intProvable_modMints_iff (IntFormula.isSubformulaClosed_subformulaList .bot)
      (IntFormula.self_mem_subformulaList .bot) hinj).mpr h
  exact IntProvable.not_intProvable_empty_bot hbot

end SanityChecks

end ClausalTranslation

end Papers.arxiv_2503_05360
