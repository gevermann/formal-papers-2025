module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barreto Joaquim Reizi, "A 2-Categorical
   Bridge Between Henkin Constructions and Lawvere's Fixed-Point Theorem: Unifying Completeness
   and Compactness", arXiv:2504.03797 (v1), https://arxiv.org/abs/2504.03797. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Decidability.ProofSystem
public import Papers.arxiv_2504_03797.Categories

/-!
# Henkin Construction, Evaluation Homomorphism, and Functor Refutations (`arXiv:2504.03797v1`)

This module formalizes the paper's syntactic Henkin construction, proves that provable equality
`t ~_T s` (`T* ⊢ t = s`) is an
equivalence relation compatible with the term-model operations,
builds the quotient term model `TermQuotModel T*`, formalizes the canonical evaluation
homomorphism `[t] ↦ t^M` whenever `M ⊨ T*`, and refutes the
paper's two core claims about `F`:

1. **Failure of one-step Henkin completeness (`main.tex:88-99, 151-167, 516-536, 1417-1429`)**:
   adding witnesses `c_φ` only once for `L`-formulas (without iterating across formulas in `L*`,
   unlike `PaperLib.ModelTheory.Decidability.ProofSystem`'s ω-stage construction) does not
   guarantee that `TermQuotModel T*` models `T`, refuted explicitly on the consistent 2-cycle
   theory `{∀ x ∃ y R x y, ∀ x ¬ R x x}` (`one_step_henkin_not_model_false`).
2. **Impossibility of functorial action `F(φ)([t]) := [φ(t)]` (`main.tex:168-174, 538-555,
   805-808`)**: for every choice of witness constants `C` and maximal consistent extensions `T*`
   of consistent theories, extending the inclusion translations out of `T = {a = b ∨ b = c}` to
   `T₁ = {a = b ∨ b = c, a ≠ b}` and `T₂ = {a = b ∨ b = c, b ≠ c}` cannot simultaneously preserve
   provable equality (`henkin_functor_morphisms_false`).

## Main declarations

* `Papers.arxiv_2504_03797.closedTermLift`,
  `Papers.arxiv_2504_03797.termRel`,
  `Papers.arxiv_2504_03797.lem_equiv_relation`,
  `Papers.arxiv_2504_03797.termSetoid`,
  `Papers.arxiv_2504_03797.TermQuotModel`: formalization of `\label{def:henkin-construction}` and
  `\label{lem:equiv-relation}`.
* `Papers.arxiv_2504_03797.termEvalHom`,
  `Papers.arxiv_2504_03797.termEvalHom_mk`: sound syntactic-to-semantic evaluation map when `M`
  models `T*`.
* `Papers.arxiv_2504_03797.IsOneStepHenkinMaximal`,
  `Papers.arxiv_2504_03797.one_step_henkin_not_model_false`: formal refutation of one-step
  Henkin term-model completeness.
* `Papers.arxiv_2504_03797.henkin_functor_morphisms_false`,
  `Papers.arxiv_2504_03797.henkin_oneStep_functor_morphisms_false`: formal refutation of
  `F(φ)([t]) = [φ(t)]` for all choices of maximal consistent Henkin extensions.
* `Papers.arxiv_2504_03797.henkin_extension_nonvacuity`: joint non-vacuity witness showing
  consistent maximal witness extensions, nontrivial term models, and surjective `termEvalHom`.

## Source correspondence

* `main.tex`:
  - Section 1.1–1.2 (`L88-99`, `L142-174`), Section 3.1 (`L504-555`), Section 4.4 (`L794-808`),
    Definition `\label{def:henkin-construction}` (`L1417-1429`), Lemma `\label{lem:equiv-relation}`
    (`L1440-1449`): `lem_equiv_relation`, `TermQuotModel`, `IsOneStepHenkinMaximal`,
    `one_step_henkin_not_model_false`, `henkin_functor_morphisms_false`.
  - Remark `\label{rem:syntax-semantics}` (`L1532-1535`): `termEvalHom`, `termEvalHom_mk`.

## Formalization Notes

* **Section 3.1 / `def:henkin-construction` (`main.tex:88-99, 516-536, 1417-1429`)**: One-step
  witnessing over `L` fails to witness `L*`-formulas and can leave `Term(T*)/~_T` a subsingleton
  failing `T` (`one_step_henkin_not_model_false`).
* **Section 3.1(3) / `thm:main-rigorous-enhanced`(iii) (`main.tex:168-174, 538-555, 805-808`)**:
  Maximal completions `T*` of incomplete theories cannot admit provable-equality-preserving
  extensions along branching translations (`henkin_functor_morphisms_false`).
-/

public section

namespace Papers.arxiv_2504_03797

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open scoped FirstOrder

universe u v w

/-! ### 1. Closed Term Equivalence Relation and Quotient Term Model (`lem:equiv-relation`) -/

/-- Lift a closed `L'`-term `L'.Term Empty` to `L'.Term (Empty ⊕ Fin 0)` for syntactic equality
statements in `Theory.Provable`. -/
@[expose] def closedTermLift {L' : Language.{u, v}} (t : L'.Term Empty) :
    L'.Term (Empty ⊕ Fin 0) :=
  t.relabel (Sum.map id Fin.elim0 ∘ Sum.inl)

@[simp]
lemma realize_closedTermLift {L' : Language.{u, v}} {M : Type w} [L'.Structure M]
    (v : Empty → M) (xs : Fin 0 → M) (t : L'.Term Empty) :
    (closedTermLift t).realize (Sum.elim v xs) = t.realize v := by
  simp only [closedTermLift, Term.realize_relabel]
  congr 1

/-- Provable equality relation `t ~_T s ↔ T' ⊢ t = s` on closed terms
(`\label{def:henkin-construction}`, `main.tex:1440-1449`). -/
@[expose] def termRel {L' : Language.{u, v}} (T' : L'.Theory) (t s : L'.Term Empty) : Prop :=
  Theory.Provable T' ((closedTermLift t).bdEqual (closedTermLift s))

/-- **Lemma (`lem:equiv-relation`, `main.tex:1440-1449`)**: provable equality `termRel T'` on
closed terms is an equivalence relation. -/
theorem lem_equiv_relation {L' : Language.{u, v}} (T' : L'.Theory) : Equivalence (termRel T') where
  refl _ := .eqRefl _
  symm h := .mp (.eqSymm _ _) h
  trans h₁ h₂ := .mp (.mp (.eqTrans _ _ _) h₁) h₂

/-- Setoid of closed `L'`-terms modulo provable equality in `T'`. -/
@[expose] def termSetoid {L' : Language.{u, v}} (T' : L'.Theory) : Setoid (L'.Term Empty) where
  r := termRel T'
  iseqv := lem_equiv_relation T'

private lemma provable_foldr_imp_mp {L' : Language.{u, v}} {T' : L'.Theory}
    {l : List L'.Sentence} {ψ : L'.Sentence}
    (h : Theory.Provable T' (l.foldr BoundedFormula.imp ψ))
    (hl : ∀ φ ∈ l, Theory.Provable T' φ) : Theory.Provable T' ψ := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    exact ih (.mp h (hl a (List.mem_cons_self ..))) fun φ hφ ↦ hl φ (List.mem_cons_of_mem a hφ)

/-- Function-symbol congruence for `termRel T'`. -/
theorem termRel_funcCong {L' : Language.{u, v}} (T' : L'.Theory) {m : ℕ}
    (f : L'.Functions m) {ts₁ ts₂ : Fin m → L'.Term Empty}
    (h : ∀ i, termRel T' (ts₁ i) (ts₂ i)) :
    termRel T' (Term.func f ts₁) (Term.func f ts₂) := by
  let us : Fin m → L'.Term (Empty ⊕ Fin 0) := fun i ↦ closedTermLift (ts₁ i)
  let vs : Fin m → L'.Term (Empty ⊕ Fin 0) := fun i ↦ closedTermLift (ts₂ i)
  change Theory.Provable T' ((Term.func f us).bdEqual (Term.func f vs))
  refine provable_foldr_imp_mp (.funcCong f us vs) fun φ hφ ↦ ?_
  rw [List.mem_ofFn] at hφ
  obtain ⟨i, rfl⟩ := hφ
  exact h i

/-- Relation-symbol congruence for `termRel T'`. -/
theorem termRel_relCong {L' : Language.{u, v}} (T' : L'.Theory) {m : ℕ}
    (R : L'.Relations m) {ts₁ ts₂ : Fin m → L'.Term Empty}
    (h : ∀ i, termRel T' (ts₁ i) (ts₂ i)) :
    Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (ts₁ i)) →
      Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (ts₂ i)) := fun hr ↦ by
  refine .mp (provable_foldr_imp_mp (.relCong R _ _) fun φ hφ ↦ ?_) hr
  rw [List.mem_ofFn] at hφ
  obtain ⟨i, rfl⟩ := hφ
  exact h i

/-- Henkin term-quotient carrier `Term(T*) / ~_T`. -/
@[ext]
structure TermQuotModel {L' : Language.{u, v}} (T' : L'.Theory) : Type u where
  /-- Constructor from the underlying equivalence class of closed terms. -/
  mkQuot ::
  /-- Underlying equivalence class of closed terms modulo provable equality in `T'`. -/
  toQuot : Quotient (termSetoid T')

namespace TermQuotModel

/-- Canonical quotient projection `[t] : TermQuotModel T'`. -/
@[expose] def mk {L' : Language.{u, v}} (T' : L'.Theory) (t : L'.Term Empty) :
    TermQuotModel T' :=
  ⟨Quotient.mk (termSetoid T') t⟩

/-- Soundness of `TermQuotModel.mk` with respect to provable equality `termRel T'`. -/
theorem sound {L' : Language.{u, v}} {T' : L'.Theory} {t s : L'.Term Empty}
    (h : termRel T' t s) : mk T' t = mk T' s :=
  congrArg TermQuotModel.mkQuot (Quotient.sound h)

/-- Exactness of `TermQuotModel.mk`: `[t] = [s]` implies `T' ⊢ t = s`. -/
theorem exact {L' : Language.{u, v}} {T' : L'.Theory} {t s : L'.Term Empty}
    (h : mk T' t = mk T' s) : termRel T' t s :=
  Quotient.exact (congrArg TermQuotModel.toQuot h)

/-- Equality characterization on `TermQuotModel.mk`. -/
@[simp]
theorem mk_eq_iff {L' : Language.{u, v}} {T' : L'.Theory} {t s : L'.Term Empty} :
    mk T' t = mk T' s ↔ termRel T' t s :=
  ⟨exact, sound⟩

/-- Induction principle for `TermQuotModel T'`. -/
theorem inductionOn {L' : Language.{u, v}} {T' : L'.Theory}
    {motive : TermQuotModel T' → Prop} (x : TermQuotModel T')
    (h : ∀ t : L'.Term Empty, motive (mk T' t)) : motive x := by
  rcases x with ⟨q⟩
  exact Quotient.inductionOn q h

/-- Existence of a closed term representative for any element of `TermQuotModel T'`. -/
theorem exists_rep {L' : Language.{u, v}} {T' : L'.Theory} (x : TermQuotModel T') :
    ∃ t : L'.Term Empty, mk T' t = x := by
  rcases x with ⟨q⟩
  obtain ⟨t, rfl⟩ := Quotient.exists_rep q
  exact ⟨t, rfl⟩

/-- Chosen representative closed term of an equivalence class in `TermQuotModel T'`. -/
noncomputable def out {L' : Language.{u, v}} {T' : L'.Theory} (x : TermQuotModel T') :
    L'.Term Empty :=
  Quotient.out x.toQuot

/-- Applying `mk` to `x.out` recovers `x`. -/
@[simp]
theorem mk_out {L' : Language.{u, v}} {T' : L'.Theory} (x : TermQuotModel T') :
    mk T' x.out = x := by
  rcases x with ⟨q⟩
  exact congrArg TermQuotModel.mkQuot (Quotient.out_eq q)

/-- Whenever `L'` has at least one constant symbol, `TermQuotModel T'` is nonempty. -/
theorem nonempty {L' : Language.{u, v}} (T' : L'.Theory) [h : Nonempty L'.Constants] :
    Nonempty (TermQuotModel T') :=
  ⟨mk T' (Constants.term h.some)⟩

/-- Canonical `L'`-structure on `TermQuotModel T'`, induced by syntactic term application and
provability of atomic formulas in `T'` (`main.tex:166, 535`). -/
noncomputable instance instStructure {L' : Language.{u, v}} (T' : L'.Theory) :
    L'.Structure (TermQuotModel T') where
  funMap f xs := mk T' (Term.func f fun i ↦ (xs i).out)
  RelMap R xs := Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (xs i).out)

/-- Interpretation of function symbols on representatives in `TermQuotModel T'`. -/
@[simp]
theorem funMap_mk {L' : Language.{u, v}} (T' : L'.Theory) {m : ℕ}
    (f : L'.Functions m) (ts : Fin m → L'.Term Empty) :
    Structure.funMap (M := TermQuotModel T') f (fun i ↦ mk T' (ts i)) =
      mk T' (Term.func f ts) := by
  apply sound
  apply termRel_funcCong
  intro i
  exact exact (mk_out (mk T' (ts i)))

/-- Interpretation of relation symbols on representatives in `TermQuotModel T'`. -/
@[simp]
theorem relMap_mk {L' : Language.{u, v}} (T' : L'.Theory) {m : ℕ}
    (R : L'.Relations m) (ts : Fin m → L'.Term Empty) :
    Structure.RelMap (M := TermQuotModel T') R (fun i ↦ mk T' (ts i)) ↔
      Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (ts i)) := by
  change Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (mk T' (ts i)).out) ↔ _
  constructor
  · exact termRel_relCong T' R fun i ↦ exact (mk_out (mk T' (ts i)))
  · exact termRel_relCong T' R fun i ↦ exact (mk_out (mk T' (ts i))).symm

/-- Term evaluation inside `TermQuotModel T'` maps closed terms to their equivalence classes. -/
@[simp]
theorem realize_term {L' : Language.{u, v}} (T' : L'.Theory) (t : L'.Term Empty) :
    t.realize (M := TermQuotModel T') Empty.elim = mk T' t := by
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    simp only [Term.realize_func, ih]
    exact funMap_mk T' f ts

end TermQuotModel

/-! ### 2. Evaluation Homomorphism When `M ⊨ T*` (`rem:syntax-semantics`) -/

/-- Whenever a nonempty structure `M` models the expanded theory `T'`, evaluating closed term
representatives in `M` (`[t] ↦ ⟦t⟧_M`) yields a well-defined `L'`-homomorphism
`TermQuotModel T' →[L'] M` (`\label{rem:syntax-semantics}`, `main.tex:660-666, 1532-1535`). -/
noncomputable def termEvalHom {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w)
    [L'.Structure M] [M ⊨ T'] [Nonempty M] : TermQuotModel T' →[L'] M where
  toFun x := x.out.realize default
  map_fun' {n} f xs := by
    have hrel : termRel T' (TermQuotModel.mk T' (Term.func f fun i ↦ (xs i).out)).out
        (Term.func f fun i ↦ (xs i).out) :=
      TermQuotModel.exact (TermQuotModel.mk_out _)
    have hmod := (Theory.Provable.models hrel).realize_sentence M
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      realize_closedTermLift, Term.realize_func] at hmod
    exact hmod
  map_rel' {n} R xs hxs := by
    change Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (xs i).out) at hxs
    have hmod := (Theory.Provable.models hxs).realize_sentence M
    dsimp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize] at hmod
    simp only [realize_closedTermLift] at hmod
    exact hmod

/-- Evaluation of `termEvalHom` on `[t]` is `t.realize default`. -/
@[simp]
theorem termEvalHom_mk {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w)
    [L'.Structure M] [M ⊨ T'] [Nonempty M] (t : L'.Term Empty) :
    termEvalHom T' M (TermQuotModel.mk T' t) = t.realize default := by
  have hrel : termRel T' (TermQuotModel.mk T' t).out t :=
    TermQuotModel.exact (TermQuotModel.mk_out (TermQuotModel.mk T' t))
  have hmod := (Theory.Provable.models hrel).realize_sentence M
  change (TermQuotModel.mk T' t).out.realize default = t.realize default
  simpa only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_closedTermLift] using hmod

/-! ### 3. Refutation of One-Step Henkin Completeness (`def:henkin-construction`, Sec. 3.1) -/

/-- One-step Henkin expanded language `L* = L[[L.BoundedFormula Empty 1]]` adding one new constant
`c_φ` for each `L`-formula `φ(x)` with one free variable (`main.tex:88-91, 516, 1419`). -/
abbrev oneStepHenkinLang (L : Language.{u, v}) : Language.{max u v, v} :=
  L[[L.BoundedFormula Empty 1]]

/-- Closed term corresponding to the one-step Henkin witness constant `c_φ` in
`oneStepHenkinLang L`. -/
@[expose] def oneStepHenkinConstTerm {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) :
    (oneStepHenkinLang L).Term (Empty ⊕ Fin 0) :=
  Constants.term (L := oneStepHenkinLang L) (L.con φ)

/-- The one-step Henkin witness sentence `φ(c_φ)` in `oneStepHenkinLang L` (`main.tex:90, 519`). -/
@[expose] def oneStepHenkinWitness {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) :
    (oneStepHenkinLang L).Sentence :=
  ((L.lhomWithConstants (L.BoundedFormula Empty 1)).onBoundedFormula φ).substLast
    (oneStepHenkinConstTerm φ)

/-- Definitional equation for `oneStepHenkinWitness`. -/
theorem oneStepHenkinWitness_def {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) :
    oneStepHenkinWitness φ =
      ((L.lhomWithConstants (L.BoundedFormula Empty 1)).onBoundedFormula φ).substLast
        (oneStepHenkinConstTerm φ) := rfl

/-- Predicate capturing literally the paper's one-step maximal Henkin extension `T*` of `T`
(`main.tex:88-95, 151-155, 516-520, 1417-1429`): `T*` extends `T`, is syntactically consistent
and maximal (complete for sentences), satisfies `T ⊢ ∃ x φ(x) → T* ⊢ φ(c_φ)`, and even contains
every witness conditional `(∃ x φ(x)) → φ(c_φ)`. -/
@[expose] def IsOneStepHenkinMaximal {L : Language.{u, v}} (T : L.Theory)
    (Tstar : (oneStepHenkinLang L).Theory) : Prop :=
  (L.lhomWithConstants (L.BoundedFormula Empty 1)).onTheory T ⊆ Tstar ∧
    ¬ Theory.Provable Tstar (⊥ : (oneStepHenkinLang L).Sentence) ∧
    (∀ σ : (oneStepHenkinLang L).Sentence, σ ∈ Tstar ∨ σ.not ∈ Tstar) ∧
    (∀ φ : L.BoundedFormula Empty 1,
      Theory.Provable T φ.ex → Theory.Provable Tstar (oneStepHenkinWitness φ)) ∧
    (∀ φ : L.BoundedFormula Empty 1,
      ((L.lhomWithConstants (L.BoundedFormula Empty 1)).onSentence φ.ex).imp
        (oneStepHenkinWitness φ) ∈ Tstar)

/-- Unfolding characterization for `IsOneStepHenkinMaximal`. -/
@[simp]
theorem isOneStepHenkinMaximal_iff {L : Language.{u, v}} (T : L.Theory)
    (Tstar : (oneStepHenkinLang L).Theory) :
    IsOneStepHenkinMaximal T Tstar ↔
      (L.lhomWithConstants (L.BoundedFormula Empty 1)).onTheory T ⊆ Tstar ∧
        ¬ Theory.Provable Tstar (⊥ : (oneStepHenkinLang L).Sentence) ∧
        (∀ σ : (oneStepHenkinLang L).Sentence, σ ∈ Tstar ∨ σ.not ∈ Tstar) ∧
        (∀ φ : L.BoundedFormula Empty 1,
          Theory.Provable T φ.ex → Theory.Provable Tstar (oneStepHenkinWitness φ)) ∧
        (∀ φ : L.BoundedFormula Empty 1,
          ((L.lhomWithConstants (L.BoundedFormula Empty 1)).onSentence φ.ex).imp
            (oneStepHenkinWitness φ) ∈ Tstar) :=
  Iff.rfl

/-- Language with a single binary relation symbol `R` and no function symbols, used to refute
one-step Henkin completeness. -/
@[expose] def cycleLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => PUnit
    | _ => Empty

/-- The binary relation symbol of `cycleLang`. -/
@[expose] def cycleRel : cycleLang.Relations 2 := .unit

/-- The sentence `∀ x ∃ y R x y` in `cycleLang`. -/
@[expose] def cycleExSentence : cycleLang.Sentence :=
  (cycleRel.boundedFormula₂ (&0) &1).ex.all

/-- The consistent theory `{∀ x ∃ y R x y, ∀ x ¬ R x x}` over `cycleLang`. -/
@[expose] def cycleTheory : cycleLang.Theory :=
  {cycleExSentence, cycleRel.irreflexive}

@[instance_reducible]
private def cycleBoolStruct : cycleLang.Structure Bool where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs := match n, r with
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | 2, .unit => (xs 0 != xs 1) = true
    | _ + 3, r => Empty.elim r

private lemma snoc_snoc_eq {M : Type*} (xs : Fin 0 → M) (a b : M) :
    Fin.snoc (Fin.snoc xs a) b = ![a, b] := by
  ext i
  fin_cases i <;> rfl

private lemma realize_substLast_any {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (u : L.Term (Empty ⊕ Fin k))
    (v : Empty → M) (xs : Fin k → M) :
    (φ.substLast u).Realize v xs ↔
      φ.Realize v (Fin.snoc xs (u.realize (Sum.elim v xs))) := by
  obtain rfl : v = Empty.elim := Subsingleton.elim _ _
  exact BoundedFormula.realize_substLast φ u xs

private lemma cycleBool_models_cycleTheory :
    @Theory.Model cycleLang Bool cycleBoolStruct cycleTheory := by
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  rw [Theory.model_iff]
  rintro σ (rfl | rfl)
  · simp only [cycleExSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, snoc_snoc_eq, Matrix.cons_val_zero]
    intro x
    refine ⟨!x, ?_⟩
    change (x != !x) = true
    cases x <;> decide
  · rw [Relations.realize_irreflexive]
    refine ⟨fun x h ↦ ?_⟩
    change (x != x) = true at h
    cases x <;> simp at h

private def cycleBoolSwap :
    @Language.Equiv cycleLang Bool Bool cycleBoolStruct cycleBoolStruct := by
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  refine
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      map_fun' := fun {_} f ↦ Empty.elim f
      map_rel' := fun {n} r xs ↦ ?_ }
  cases n with
  | zero => exact Empty.elim r
  | succ k =>
    cases k with
    | zero => exact Empty.elim r
    | succ m =>
      cases m with
      | zero =>
        cases r
        dsimp only [Structure.RelMap, cycleBoolStruct, Function.comp_apply]
        exact (by decide : ∀ a b : Bool, (((!a) != (!b)) = true ↔ (a != b) = true)) (xs 0) (xs 1)
      | succ _ => exact Empty.elim r

private lemma cycleTheory_consistent :
    ¬ Theory.Provable cycleTheory (⊥ : cycleLang.Sentence) := fun hbot ↦ by
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  have _ : Bool ⊨ cycleTheory := cycleBool_models_cycleTheory
  exact (Theory.Provable.models hbot).realize_sentence Bool

@[instance_reducible]
private def cycleBoolWitnessConstStruct :
    (constantsOn (cycleLang.BoundedFormula Empty 1)).Structure Bool :=
  constantsOn.structure (fun _ ↦ false)

private lemma cycleBoolWitness_realize_witness (φ : cycleLang.BoundedFormula Empty 1)
    (v : Empty → Bool)
    (h : ∃ x : Bool, @BoundedFormula.Realize cycleLang Bool cycleBoolStruct Empty 1 φ v ![x]) :
    @Sentence.Realize (oneStepHenkinLang cycleLang) Bool
      (@Language.withConstantsStructure cycleLang Bool cycleBoolStruct
        (cycleLang.BoundedFormula Empty 1) cycleBoolWitnessConstStruct)
      (oneStepHenkinWitness φ) := by
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  let _ : (constantsOn (cycleLang.BoundedFormula Empty 1)).Structure Bool :=
    cycleBoolWitnessConstStruct
  change Bool ⊨ oneStepHenkinWitness φ
  rcases h with ⟨x, hx⟩
  obtain rfl : v = Empty.elim := Subsingleton.elim _ _
  rw [oneStepHenkinWitness, Sentence.Realize, Formula.Realize, realize_substLast_any,
    LHom.realize_onBoundedFormula]
  have hconst : ∀ (w : Empty → Bool) (xs : Fin 0 → Bool),
      (oneStepHenkinConstTerm φ).realize (Sum.elim w xs) = false := fun w xs ↦ by
    simp only [oneStepHenkinConstTerm, Term.realize_constants]
    rfl
  rw [hconst]
  have hsnoc : ∀ xs : Fin 0 → Bool, Fin.snoc xs false = ![false] := fun xs ↦ by
    ext i; fin_cases i; rfl
  rw [hsnoc]
  have hw : ∀ w : Empty → Bool, φ.Realize w ![false] ↔ φ.Realize Empty.elim ![false] :=
    fun w ↦ by obtain rfl : w = Empty.elim := Subsingleton.elim _ _; rfl
  rw [hw]
  cases x
  · exact hx
  · have hswap := @StrongHomClass.realize_boundedFormula cycleLang Bool Bool
      cycleBoolStruct cycleBoolStruct Empty 1 _ _ _ cycleBoolSwap φ Empty.elim ![true]
    have hcomp : cycleBoolSwap ∘ ![true] = ![false] := by
      ext i; fin_cases i; rfl
    have hev : cycleBoolSwap ∘ (Empty.elim : Empty → Bool) = Empty.elim := funext fun e ↦ e.elim
    rw [hev, hcomp] at hswap
    exact hswap.mpr hx

private noncomputable def cycleWitnessTheory : (oneStepHenkinLang cycleLang).Theory :=
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  let _ : (constantsOn (cycleLang.BoundedFormula Empty 1)).Structure Bool :=
    cycleBoolWitnessConstStruct
  (oneStepHenkinLang cycleLang).completeTheory Bool

private lemma cycleWitnessTheory_isOneStepHenkinMaximal :
    IsOneStepHenkinMaximal cycleTheory cycleWitnessTheory := by
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  let _ : (constantsOn (cycleLang.BoundedFormula Empty 1)).Structure Bool :=
    cycleBoolWitnessConstStruct
  have hB_mod : Bool ⊨ (cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).onTheory
      cycleTheory :=
    (LHom.onTheory_model _ cycleTheory).mpr cycleBool_models_cycleTheory
  have _ : Bool ⊨ cycleTheory := cycleBool_models_cycleTheory
  have himp_mem : ∀ φ : cycleLang.BoundedFormula Empty 1,
      ((cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).onSentence φ.ex).imp
        (oneStepHenkinWitness φ) ∈ cycleWitnessTheory := by
    intro φ
    change Sentence.Realize Bool _
    rw [Sentence.realize_imp, LHom.realize_onSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex]
    rintro ⟨x, hx⟩
    have hsnoc : ∀ xs : Fin 0 → Bool, Fin.snoc xs x = ![x] := fun xs ↦ by
      ext i; fin_cases i; rfl
    rw [hsnoc] at hx
    exact cycleBoolWitness_realize_witness φ _ ⟨x, hx⟩
  refine ⟨Theory.completeTheory.subset, fun hbot ↦ ?_,
    completeTheory.mem_or_not_mem _ _, fun φ hprov ↦ ?_, himp_mem⟩
  · have _ : Bool ⊨ cycleWitnessTheory := model_completeTheory
    exact (Theory.Provable.models hbot).realize_sentence Bool
  · have hmod := (Theory.Provable.models hprov).realize_sentence Bool
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hmod
    obtain ⟨x, hx⟩ := hmod
    have hsnoc : ∀ xs : Fin 0 → Bool, Fin.snoc xs x = ![x] := fun xs ↦ by
      ext i; fin_cases i; rfl
    rw [hsnoc] at hx
    exact .ax (cycleBoolWitness_realize_witness φ _ ⟨x, hx⟩)

private lemma cycleLang_term_eq_const (t : (oneStepHenkinLang cycleLang).Term Empty) :
    ∃ φ : cycleLang.BoundedFormula Empty 1,
      t = Constants.term (L := oneStepHenkinLang cycleLang) (cycleLang.con φ) := by
  cases t with
  | var e => exact e.elim
  | @func l f ts =>
    cases l with
    | zero =>
      cases f with
      | inl f0 => exact Empty.elim f0
      | inr c =>
        refine ⟨c, ?_⟩
        dsimp only [Constants.term, Language.con]
        congr 1
        ext i
        exact i.elim0
    | succ _ =>
      cases f with
      | inl f0 => exact Empty.elim f0
      | inr c => exact PEmpty.elim c

private lemma cycleWitnessTheory_termQuot_subsingleton :
    Subsingleton (TermQuotModel cycleWitnessTheory) := by
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  let _ : (constantsOn (cycleLang.BoundedFormula Empty 1)).Structure Bool :=
    cycleBoolWitnessConstStruct
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨t, rfl⟩ := TermQuotModel.exists_rep x
  obtain ⟨s, rfl⟩ := TermQuotModel.exists_rep y
  apply TermQuotModel.sound
  apply Theory.Provable.ax
  change Sentence.Realize Bool ((closedTermLift t).bdEqual (closedTermLift s))
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_closedTermLift, realize_closedTermLift]
  obtain ⟨φ, rfl⟩ := cycleLang_term_eq_const t
  obtain ⟨ψ, rfl⟩ := cycleLang_term_eq_const s
  simp only [Term.realize_constants]
  rfl

private lemma cycleWitnessTheory_termQuot_not_model :
    ¬ TermQuotModel cycleWitnessTheory ⊨
      (cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).onTheory cycleTheory := by
  intro hmod
  have _ : Subsingleton (TermQuotModel cycleWitnessTheory) :=
    cycleWitnessTheory_termQuot_subsingleton
  let _ : cycleLang.Structure (TermQuotModel cycleWitnessTheory) :=
    (cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).reduct
      (TermQuotModel cycleWitnessTheory)
  have hex : TermQuotModel cycleWitnessTheory ⊨
      (cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).onSentence cycleExSentence :=
    Theory.realize_sentence_of_mem
      ((cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).onTheory cycleTheory)
      (LHom.mem_onTheory.mpr ⟨cycleExSentence, Set.mem_insert _ _, rfl⟩)
  rw [LHom.realize_onSentence] at hex
  simp only [cycleExSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, snoc_snoc_eq, Matrix.cons_val_zero] at hex
  let t₀ : (oneStepHenkinLang cycleLang).Term Empty :=
    Constants.term (L := oneStepHenkinLang cycleLang)
      (cycleLang.con (⊥ : cycleLang.BoundedFormula Empty 1))
  let x₀ : TermQuotModel cycleWitnessTheory := TermQuotModel.mk cycleWitnessTheory t₀
  obtain ⟨y, hy⟩ := hex x₀
  have hyx : y = x₀ := Subsingleton.elim y x₀
  subst hyx
  let r₀ : (oneStepHenkinLang cycleLang).Relations 2 :=
    (cycleLang.lhomWithConstants (cycleLang.BoundedFormula Empty 1)).onRelation cycleRel
  change Structure.RelMap (M := TermQuotModel cycleWitnessTheory) r₀ ![x₀, x₀] at hy
  have hprov : Theory.Provable cycleWitnessTheory
      (BoundedFormula.rel r₀ fun _ : Fin 2 ↦ closedTermLift t₀) := by
    have hrel := (TermQuotModel.relMap_mk cycleWitnessTheory r₀ ![t₀, t₀]).mp
    have hvec : (fun i : Fin 2 ↦ TermQuotModel.mk cycleWitnessTheory (![t₀, t₀] i)) =
        ![x₀, x₀] := by
      ext i; fin_cases i <;> rfl
    rw [hvec] at hrel
    have hres := hrel hy
    refine (congrArg (Theory.Provable cycleWitnessTheory) ?_).mp hres
    congr 1; ext i; fin_cases i <;> rfl
  let _ : cycleLang.Structure Bool := cycleBoolStruct
  let _ : (constantsOn (cycleLang.BoundedFormula Empty 1)).Structure Bool :=
    cycleBoolWitnessConstStruct
  have _ : Bool ⊨ cycleWitnessTheory := model_completeTheory
  have hBrel := (Theory.Provable.models hprov).realize_sentence Bool
  dsimp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize] at hBrel
  simp only [realize_closedTermLift] at hBrel
  change (false != false) = true at hBrel
  revert hBrel
  decide

/-- **Refutation of one-step Henkin term-model completeness** (`main.tex:88-99, 151-167,
516-536, 1417-1429`): there exists a consistent first-order theory `T` (namely `cycleTheory` over
`cycleLang`) and a maximal consistent one-step Henkin extension `T*` satisfying
`IsOneStepHenkinMaximal` whose quotient term model `TermQuotModel T*` is a subsingleton failing
to model `T`. -/
theorem one_step_henkin_not_model_false :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (Tstar : (oneStepHenkinLang L).Theory),
      (¬ Theory.Provable T (⊥ : L.Sentence)) ∧
        IsOneStepHenkinMaximal T Tstar ∧
        ¬ TermQuotModel Tstar ⊨ (L.lhomWithConstants (L.BoundedFormula Empty 1)).onTheory T :=
  ⟨cycleLang, cycleTheory, cycleWitnessTheory, cycleTheory_consistent,
    cycleWitnessTheory_isOneStepHenkinMaximal, cycleWitnessTheory_termQuot_not_model⟩

/-! ### 4. Refutation of Henkin Functoriality on Morphisms (`main.tex:538-555`, `805-808`) -/

private lemma consistent_maximal_disj_branch {C : Type u}
    (Tstar : (threeConstLang[[C]]).Theory)
    (hsub : (threeConstLang.lhomWithConstants C).onTheory threeConstDisjSet ⊆ Tstar)
    (hcomp : ∀ σ : (threeConstLang[[C]]).Sentence, σ ∈ Tstar ∨ σ.not ∈ Tstar) :
    Theory.Provable Tstar
      ((closedTermLift ((threeConstLang.lhomWithConstants C).onTerm (threeConstTerm 0))).bdEqual
        (closedTermLift ((threeConstLang.lhomWithConstants C).onTerm (threeConstTerm 1)))) ∨
    Theory.Provable Tstar
      ((closedTermLift ((threeConstLang.lhomWithConstants C).onTerm (threeConstTerm 1))).bdEqual
        (closedTermLift ((threeConstLang.lhomWithConstants C).onTerm (threeConstTerm 2)))) := by
  let ι := threeConstLang.lhomWithConstants C
  let eq01 : (threeConstLang[[C]]).Sentence :=
    (closedTermLift (ι.onTerm (threeConstTerm 0))).bdEqual
      (closedTermLift (ι.onTerm (threeConstTerm 1)))
  let eq12 : (threeConstLang[[C]]).Sentence :=
    (closedTermLift (ι.onTerm (threeConstTerm 1))).bdEqual
      (closedTermLift (ι.onTerm (threeConstTerm 2)))
  rcases hcomp eq01 with h01 | hnot01
  · exact Or.inl (.ax h01)
  · right
    rw [Theory.provable_iff_models, Theory.models_sentence_iff]
    intro M
    have _ : M ⊨ Tstar := M.is_model
    let _ : threeConstLang.Structure M := ι.reduct M
    have hdisjM : (M : Type _) ⊨ ι.onSentence disjEqSentence :=
      Theory.realize_sentence_of_mem Tstar
        (hsub (LHom.mem_onTheory.mpr ⟨disjEqSentence, Set.mem_singleton _, rfl⟩))
    have hnot01M : (M : Type _) ⊨ eq01.not := Theory.realize_sentence_of_mem Tstar hnot01
    rw [LHom.realize_onSentence, realize_disjEqSentence] at hdisjM
    rw [Sentence.realize_not, Sentence.Realize, Formula.Realize] at hnot01M
    dsimp only [eq01] at hnot01M
    rw [BoundedFormula.realize_bdEqual] at hnot01M
    have h01' : ((threeConstSymb 0 : threeConstLang.Constants) : M) =
        (threeConstSymb 1 : threeConstLang.Constants) → False := by
      intro heq
      apply hnot01M
      simpa only [realize_closedTermLift, LHom.realize_onTerm, threeConstTerm_realize] using heq
    have h12' := hdisjM.resolve_left h01'
    simpa only [eq12, Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      realize_closedTermLift, LHom.realize_onTerm, threeConstTerm_realize] using h12'

/-- **Refutation of Section 3.1(3)'s functoriality of `F` on morphisms (`main.tex:168-174, 538-555,
805-808`)**: for **every** choice of witness-constant types `C`, **every** assignment of maximal
consistent extensions `T*` of consistent theories, and **every** extensions `φ₁, φ₂` of the
branching theory translations `disjToNeABHom : T → T₁` and `disjToNeBCHom : T → T₂`, it is
impossible that both `φ₁` and `φ₂` preserve provable equality `termRel`. -/
theorem henkin_functor_morphisms_false
    (C : ConsistentTheory.{0, 0} → Type u)
    (Tstar : ∀ T : ConsistentTheory.{0, 0}, (T.toTheoryObj.lang[[C T]]).Theory)
    (hsub : ∀ T : ConsistentTheory.{0, 0},
      (T.toTheoryObj.lang.lhomWithConstants (C T)).onTheory T.toTheoryObj.theory ⊆ Tstar T)
    (hcons : ∀ T : ConsistentTheory.{0, 0},
      ¬ Theory.Provable (Tstar T) (⊥ : (T.toTheoryObj.lang[[C T]]).Sentence))
    (hcomp : ∀ (T : ConsistentTheory.{0, 0}) (σ : (T.toTheoryObj.lang[[C T]]).Sentence),
      σ ∈ Tstar T ∨ σ.not ∈ Tstar T)
    (φ₁ : threeConstLang[[C threeConstDisjConsistent]] →ᴸ
      threeConstLang[[C threeConstNeABConsistent]])
    (φ₂ : threeConstLang[[C threeConstDisjConsistent]] →ᴸ
      threeConstLang[[C threeConstNeBCConsistent]])
    (hφ₁ : φ₁.comp (threeConstLang.lhomWithConstants (C threeConstDisjConsistent)) =
      threeConstLang.lhomWithConstants (C threeConstNeABConsistent))
    (hφ₂ : φ₂.comp (threeConstLang.lhomWithConstants (C threeConstDisjConsistent)) =
      threeConstLang.lhomWithConstants (C threeConstNeBCConsistent)) :
    ¬ ((∀ t s : (threeConstLang[[C threeConstDisjConsistent]]).Term Empty,
          termRel (Tstar threeConstDisjConsistent) t s →
            termRel (Tstar threeConstNeABConsistent) (φ₁.onTerm t) (φ₁.onTerm s)) ∧
       (∀ t s : (threeConstLang[[C threeConstDisjConsistent]]).Term Empty,
          termRel (Tstar threeConstDisjConsistent) t s →
            termRel (Tstar threeConstNeBCConsistent) (φ₂.onTerm t) (φ₂.onTerm s))) := by
  rintro ⟨hpres₁, hpres₂⟩
  let T0 := threeConstDisjConsistent
  let T1 := threeConstNeABConsistent
  let T2 := threeConstNeBCConsistent
  let ι0 := threeConstLang.lhomWithConstants (C T0)
  let ι1 := threeConstLang.lhomWithConstants (C T1)
  let ι2 := threeConstLang.lhomWithConstants (C T2)
  rcases consistent_maximal_disj_branch (Tstar T0) (hsub T0) (hcomp T0) with h01 | h12
  · have hp1 := hpres₁ (ι0.onTerm (threeConstTerm 0)) (ι0.onTerm (threeConstTerm 1)) h01
    have ht0 : φ₁.onTerm (ι0.onTerm (threeConstTerm 0)) = ι1.onTerm (threeConstTerm 0) := by
      rw [← Function.comp_apply (f := φ₁.onTerm) (g := ι0.onTerm), ← LHom.comp_onTerm, hφ₁]
    have ht1 : φ₁.onTerm (ι0.onTerm (threeConstTerm 1)) = ι1.onTerm (threeConstTerm 1) := by
      rw [← Function.comp_apply (f := φ₁.onTerm) (g := ι0.onTerm), ← LHom.comp_onTerm, hφ₁]
    have hsat := Theory.isSatisfiable_of_not_provable_bot (hcons T1)
    obtain ⟨M1⟩ := hsat
    let _ : (threeConstLang[[C T1]]).Structure M1 := M1.struc
    have _ : (M1 : Type _) ⊨ Tstar T1 := M1.is_model
    let _ : threeConstLang.Structure M1 := ι1.reduct M1
    have hmem1 : neABSentence ∈ threeConstNeABConsistent.toTheoryObj.theory := by
      change neABSentence ∈ threeConstNeABSet
      rw [mem_threeConstNeABSet_iff]
      exact Or.inr rfl
    have hne : (M1 : Type _) ⊨ ι1.onSentence neABSentence :=
      Theory.realize_sentence_of_mem (Tstar T1)
        (hsub T1 (LHom.mem_onTheory.mpr ⟨neABSentence, hmem1, rfl⟩))
    have hp1' : termRel (Tstar T1) (ι1.onTerm (threeConstTerm 0))
        (ι1.onTerm (threeConstTerm 1)) := by
      simpa only [ht0, ht1] using hp1
    have heq : (M1 : Type _) ⊨
        ((closedTermLift (ι1.onTerm (threeConstTerm 0))).bdEqual
          (closedTermLift (ι1.onTerm (threeConstTerm 1)))) :=
      (Theory.Provable.models hp1').realize_sentence M1
    rw [LHom.realize_onSentence, realize_neABSentence] at hne
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_closedTermLift,
      realize_closedTermLift, LHom.realize_onTerm, LHom.realize_onTerm,
      threeConstTerm_realize, threeConstTerm_realize] at heq
    exact hne heq
  · have hp2 := hpres₂ (ι0.onTerm (threeConstTerm 1)) (ι0.onTerm (threeConstTerm 2)) h12
    have ht1 : φ₂.onTerm (ι0.onTerm (threeConstTerm 1)) = ι2.onTerm (threeConstTerm 1) := by
      rw [← Function.comp_apply (f := φ₂.onTerm) (g := ι0.onTerm), ← LHom.comp_onTerm, hφ₂]
    have ht2 : φ₂.onTerm (ι0.onTerm (threeConstTerm 2)) = ι2.onTerm (threeConstTerm 2) := by
      rw [← Function.comp_apply (f := φ₂.onTerm) (g := ι0.onTerm), ← LHom.comp_onTerm, hφ₂]
    have hsat := Theory.isSatisfiable_of_not_provable_bot (hcons T2)
    obtain ⟨M2⟩ := hsat
    let _ : (threeConstLang[[C T2]]).Structure M2 := M2.struc
    have _ : (M2 : Type _) ⊨ Tstar T2 := M2.is_model
    let _ : threeConstLang.Structure M2 := ι2.reduct M2
    have hmem2 : neBCSentence ∈ threeConstNeBCConsistent.toTheoryObj.theory := by
      change neBCSentence ∈ threeConstNeBCSet
      rw [mem_threeConstNeBCSet_iff]
      exact Or.inr rfl
    have hne : (M2 : Type _) ⊨ ι2.onSentence neBCSentence :=
      Theory.realize_sentence_of_mem (Tstar T2)
        (hsub T2 (LHom.mem_onTheory.mpr ⟨neBCSentence, hmem2, rfl⟩))
    have hp2' : termRel (Tstar T2) (ι2.onTerm (threeConstTerm 1))
        (ι2.onTerm (threeConstTerm 2)) := by
      simpa only [ht1, ht2] using hp2
    have heq : (M2 : Type _) ⊨
        ((closedTermLift (ι2.onTerm (threeConstTerm 1))).bdEqual
          (closedTermLift (ι2.onTerm (threeConstTerm 2)))) :=
      (Theory.Provable.models hp2').realize_sentence M2
    rw [LHom.realize_onSentence, realize_neBCSentence] at hne
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_closedTermLift,
      realize_closedTermLift, LHom.realize_onTerm, LHom.realize_onTerm,
      threeConstTerm_realize, threeConstTerm_realize] at heq
    exact hne heq

/-- Specialization of `henkin_functor_morphisms_false` directly to the paper's one-step Henkin
languages `oneStepHenkinLang T.toTheoryObj.lang`. -/
theorem henkin_oneStep_functor_morphisms_false
    (Tstar : ∀ T : ConsistentTheory.{0, 0}, (oneStepHenkinLang T.toTheoryObj.lang).Theory)
    (hsub : ∀ T : ConsistentTheory.{0, 0},
      (T.toTheoryObj.lang.lhomWithConstants (T.toTheoryObj.lang.BoundedFormula Empty 1)).onTheory
        T.toTheoryObj.theory ⊆ Tstar T)
    (hcons : ∀ T : ConsistentTheory.{0, 0},
      ¬ Theory.Provable (Tstar T) (⊥ : (oneStepHenkinLang T.toTheoryObj.lang).Sentence))
    (hcomp : ∀ (T : ConsistentTheory.{0, 0})
        (σ : (oneStepHenkinLang T.toTheoryObj.lang).Sentence),
      σ ∈ Tstar T ∨ σ.not ∈ Tstar T)
    (φ₁ : oneStepHenkinLang threeConstLang →ᴸ oneStepHenkinLang threeConstLang)
    (φ₂ : oneStepHenkinLang threeConstLang →ᴸ oneStepHenkinLang threeConstLang)
    (hφ₁ : φ₁.comp (threeConstLang.lhomWithConstants _) = threeConstLang.lhomWithConstants _)
    (hφ₂ : φ₂.comp (threeConstLang.lhomWithConstants _) = threeConstLang.lhomWithConstants _) :
    ¬ ((∀ t s : (oneStepHenkinLang threeConstLang).Term Empty,
          termRel (Tstar threeConstDisjConsistent) t s →
            termRel (Tstar threeConstNeABConsistent) (φ₁.onTerm t) (φ₁.onTerm s)) ∧
       (∀ t s : (oneStepHenkinLang threeConstLang).Term Empty,
          termRel (Tstar threeConstDisjConsistent) t s →
            termRel (Tstar threeConstNeBCConsistent) (φ₂.onTerm t) (φ₂.onTerm s))) :=
  henkin_functor_morphisms_false (fun T ↦ T.toTheoryObj.lang.BoundedFormula Empty 1)
    Tstar hsub hcons hcomp φ₁ φ₂ hφ₁ hφ₂

/-! ### 5. Non-Vacuity Witness for Henkin Extensions and `termEvalHom` -/

/-- Non-vacuity witness: `threeConstNeABSet` admits a consistent maximal witness extension
`Tstar` (`IsOneStepHenkinMaximal`) whose `TermQuotModel Tstar` is `Nontrivial` and admits a
surjective evaluation homomorphism `termEvalHom Tstar (Fin 2)`. -/
theorem henkin_extension_nonvacuity :
    ∃ (Tstar : (oneStepHenkinLang threeConstLang).Theory),
      IsOneStepHenkinMaximal threeConstNeABSet Tstar ∧
        Nontrivial (TermQuotModel Tstar) ∧
        ∃ (_ : (oneStepHenkinLang threeConstLang).Structure (Fin 2))
          (_ : Fin 2 ⊨ Tstar), Function.Surjective (termEvalHom Tstar (Fin 2)) := by
  classical
  let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
  have hfin2 : (Fin 2) ⊨ threeConstNeABSet := fin2ModelNeAB_models
  let _ : (constantsOn (threeConstLang.BoundedFormula Empty 1)).Structure (Fin 2) :=
    constantsOn.structure fun φ ↦
      if φ.Realize Empty.elim ![(0 : Fin 2)] then (0 : Fin 2)
      else if φ.Realize Empty.elim ![(1 : Fin 2)] then 1
      else 0
  let Tstar : (oneStepHenkinLang threeConstLang).Theory :=
    (oneStepHenkinLang threeConstLang).completeTheory (Fin 2)
  have hB_mod : (Fin 2) ⊨ Tstar := model_completeTheory
  have hcons : ¬ Theory.Provable Tstar (⊥ : (oneStepHenkinLang threeConstLang).Sentence) :=
    fun hbot ↦ (Theory.Provable.models hbot).realize_sentence (Fin 2)
  have hwit : ∀ φ : threeConstLang.BoundedFormula Empty 1,
      ((threeConstLang.lhomWithConstants (threeConstLang.BoundedFormula Empty 1)).onSentence
        φ.ex).imp (oneStepHenkinWitness φ) ∈ Tstar := by
    intro φ
    change Sentence.Realize (Fin 2) _
    rw [Sentence.realize_imp, LHom.realize_onSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex]
    rintro ⟨x, hx⟩
    have hsnocx : ∀ xs : Fin 0 → Fin 2, Fin.snoc xs x = ![x] := fun xs ↦ by
      ext i; fin_cases i; rfl
    rw [hsnocx] at hx
    have hx' : φ.Realize Empty.elim ![x] := by
      have hw : ∀ w : Empty → Fin 2, φ.Realize w ![x] → φ.Realize Empty.elim ![x] := fun w h ↦ by
        obtain rfl : w = Empty.elim := Subsingleton.elim _ _; exact h
      exact hw _ hx
    rw [oneStepHenkinWitness, Sentence.Realize, Formula.Realize, realize_substLast_any,
      LHom.realize_onBoundedFormula]
    have hsnoc : ∀ (xs : Fin 0 → Fin 2) (c : Fin 2), Fin.snoc xs c = ![c] := fun xs c ↦ by
      ext i; fin_cases i; rfl
    rw [hsnoc]
    have hval : ∀ (w : Empty → Fin 2) (xs : Fin 0 → Fin 2),
        (oneStepHenkinConstTerm φ).realize (Sum.elim w xs) =
          if φ.Realize Empty.elim ![(0 : Fin 2)] then (0 : Fin 2)
          else if φ.Realize Empty.elim ![(1 : Fin 2)] then 1
          else 0 := fun w xs ↦ by
      simp only [oneStepHenkinConstTerm, Term.realize_constants]
      rfl
    rw [hval]
    have hw_any : ∀ (w : Empty → Fin 2) (c : Fin 2),
        φ.Realize w ![c] ↔ φ.Realize Empty.elim ![c] := fun w c ↦ by
      obtain rfl : w = Empty.elim := Subsingleton.elim _ _; rfl
    rw [hw_any]
    by_cases h0 : φ.Realize Empty.elim ![(0 : Fin 2)]
    · simp [h0]
    · have hx1 : x = 1 := by
        fin_cases x
        · exact absurd hx' h0
        · rfl
      subst hx1
      simp [h0, hx']
  have hmax : IsOneStepHenkinMaximal threeConstNeABSet Tstar := by
    have _ : (Fin 2) ⊨ (threeConstLang.lhomWithConstants
        (threeConstLang.BoundedFormula Empty 1)).onTheory threeConstNeABSet :=
      (LHom.onTheory_model _ _).mpr hfin2
    refine ⟨Theory.completeTheory.subset, hcons, completeTheory.mem_or_not_mem _ _,
      fun φ hprov ↦ ?_, hwit⟩
    have hmod := (Theory.Provable.models hprov).realize_sentence (Fin 2)
    have hexB : (Fin 2) ⊨ (threeConstLang.lhomWithConstants
        (threeConstLang.BoundedFormula Empty 1)).onSentence φ.ex := by
      rw [LHom.realize_onSentence]
      exact hmod
    exact .ax ((Sentence.realize_imp (Fin 2)).mp (hwit φ) hexB)
  let t0 : (oneStepHenkinLang threeConstLang).Term Empty :=
    (threeConstLang.lhomWithConstants (threeConstLang.BoundedFormula Empty 1)).onTerm
      (threeConstTerm 0)
  let t1 : (oneStepHenkinLang threeConstLang).Term Empty :=
    (threeConstLang.lhomWithConstants (threeConstLang.BoundedFormula Empty 1)).onTerm
      (threeConstTerm 1)
  have hne : TermQuotModel.mk Tstar t0 ≠ TermQuotModel.mk Tstar t1 := by
    intro heq
    have hrel := TermQuotModel.exact heq
    have hmod := (Theory.Provable.models hrel).realize_sentence (Fin 2)
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_closedTermLift,
      realize_closedTermLift] at hmod
    dsimp only [t0, t1] at hmod
    rw [LHom.realize_onTerm, LHom.realize_onTerm, threeConstTerm_realize,
      threeConstTerm_realize] at hmod
    change (![0, 1, 1] : Fin 3 → Fin 2) 0 = (![0, 1, 1] : Fin 3 → Fin 2) 1 at hmod
    revert hmod
    decide
  have hsurj : Function.Surjective (termEvalHom Tstar (Fin 2)) := by
    intro y
    fin_cases y
    · refine ⟨TermQuotModel.mk Tstar t0, ?_⟩
      rw [termEvalHom_mk]
      rfl
    · refine ⟨TermQuotModel.mk Tstar t1, ?_⟩
      rw [termEvalHom_mk]
      rfl
  exact ⟨Tstar, hmax, ⟨⟨TermQuotModel.mk Tstar t0, TermQuotModel.mk Tstar t1, hne⟩⟩,
    ⟨inferInstance, hB_mod, hsurj⟩⟩

end Papers.arxiv_2504_03797
