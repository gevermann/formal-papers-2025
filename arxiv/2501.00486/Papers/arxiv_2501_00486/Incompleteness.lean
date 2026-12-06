module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Sawasaki, "Semantic Incompleteness
   of Liberman et al. (2020)'s Hilbert-style System for Term-modal Logic K with Equality and
   Non-rigid Terms", arXiv:2501.00486, https://arxiv.org/abs/2501.00486, DOI:
   https://doi.org/10.4204/EPTCS.415.9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00486.Semantics
import Mathlib.Data.List.OfFn

/-!
# Non-Standard Semantics and Semantic Incompleteness of $\mathsf{H}\mathbf{K}$

This module formalizes under standard Lean axioms the non-standard semantics and the semantic
incompleteness proof for the Hilbert-style system $\mathsf{H}\mathbf{K}$ of two-sorted minimal
normal term-modal logic $\mathbf{K}$ with equality and non-rigid terms presented in Section 3 of
Takahiro Sawasaki's paper (`arXiv:2501.00486`).

In a non-standard model $N = \langle D, W, R, J \rangle$, the interpretations $J(c, w, X)$ and
$J(f, w, X)$ of constants and function symbols depend not only on the world $w \in W$ but also on a
uniform-arity relation extension $X \in \bigcup_{n \in \mathbb{N}} \mathcal{P}(D^n)$. Atomic
formulas $P(t_1, \dots, t_n)$ evaluate each argument term relative to the context $X = J(P, w)$,
whereas epistemic modalities $K_s \varphi$ evaluate the agent term $s$ relative to the empty
relation extension $\emptyset$. Because variables ignore the relation-extension parameter $X$, the
variable-restricted axioms $\mathsf{UE}$ and $\mathsf{PS}$ as well as all remaining axioms and
inference rules of $\mathsf{H}\mathbf{K}$ remain sound with respect to non-standard models, while
the TML-valid formula $x = c \to (P(x) \to P(c))$ fails in a two-element non-standard countermodel
whenever $\mathtt{t}(x) = \mathtt{t}(c)$ and $\mathtt{t}(P) = \langle \mathtt{agt\_or\_obj}
\rangle$. Combining soundness for non-standard models with TML validity establishes the
unprovability of $x = c \to (P(x) \to P(c))$ in $\mathsf{H}\mathbf{K}$ and hence the semantic
incompleteness of $\mathsf{H}\mathbf{K}$ with respect to TML-semantics.

## Main declarations

* `Papers.arxiv_2501_00486.NonStandardModel`: Two-sorted non-standard Kripke models with
  relation-extension-indexed constant and function interpretations, relation lookup
  `NonStandardModel.relContext` and `NonStandardModel.relSet`, term extension
  `NonStandardModel.evalTerm`, and formula satisfaction `NonStandardModel.Satisfies`.
* `Papers.arxiv_2501_00486.Model.toNonStandardModel`: Conservative embedding of standard Kripke
  models into non-standard models, with `Model.evalTerm_toNonStandardModel` and
  `Model.satisfies_toNonStandardModel`.
* `Papers.arxiv_2501_00486.Formula.IsNonStandardValid`: Validity across all non-standard models,
  worlds, and valuations, together with `Formula.IsNonStandardValid.isValid`.
* `Papers.arxiv_2501_00486.lewisSignature`, `Papers.arxiv_2501_00486.lewisModel`,
  `Papers.arxiv_2501_00486.lewisNonMemberModel`,
  `Papers.arxiv_2501_00486.lewisModel_denotation_ne`,
  `Papers.arxiv_2501_00486.lewisNonMemberModel_not_satisfies_sl`: Concrete formalization of the
  *Symbolic Logic* / *Counterfactuals* context-sensitivity example and its non-membership variant.
* `Papers.arxiv_2501_00486.Formula.not_isNonStandardValid_eqImpRelImpRel`: Invalidity of
  $x = c \to (P(x) \to P(c))$ in the non-standard semantics when $\mathtt{t}(x) = \mathtt{t}(c)$
  and $\mathtt{t}(P) = \langle \mathtt{agt\_or\_obj} \rangle$, paired with the sharpness result
  `Papers.arxiv_2501_00486.Formula.isNonStandardValid_eqImpRelImpRel_of_varSort_ne`.
* `Papers.arxiv_2501_00486.NonStandardModel.evalTerm_substVar`,
  `Papers.arxiv_2501_00486.NonStandardModel.satisfies_substVar`: Variable-for-variable term and
  formula substitution lemmas in non-standard models.
* `Papers.arxiv_2501_00486.Provable.isNonStandardValid`: Soundness of $\mathsf{H}\mathbf{K}$ with
  respect to the non-standard semantics.
* `Papers.arxiv_2501_00486.not_isNonStandardValid_eid_of_varSort_ne`: Refutation of unrestricted
  $c = c \to \exists x (x = c)$ in non-standard semantics whenever $\mathtt{t}(x) \neq
  \mathtt{t}(c)$.
* `Papers.arxiv_2501_00486.not_provable_eqImpRelImpRel`: Unprovability of
  $x = c \to (P(x) \to P(c))$ in $\mathsf{H}\mathbf{K}$ when $\mathtt{t}(x) = \mathtt{t}(c)$ and
  $\mathtt{t}(P) = \langle \mathtt{agt\_or\_obj} \rangle$.
* `Papers.arxiv_2501_00486.exists_isValid_and_not_provable`,
  `Papers.arxiv_2501_00486.exists_isValid_and_not_provable_of_const_rel`: Semantic incompleteness
  of $\mathsf{H}\mathbf{K}$ with respect to TML-semantics.

## Source correspondence

* `NonStandardModel`, `NonStandardModel.relContext`, `NonStandardModel.relSet`,
  `NonStandardModel.evalTerm` — `def:col-model` and term-extension paragraph (`arXiv:2501.00486`,
  Section 3).
* `NonStandardModel.Satisfies`, `Formula.IsNonStandardValid` — `def:col-satisfaction` and validity
  paragraph (`arXiv:2501.00486`, Section 3).
* `lewisSignature`, `lewisModel`, `lewisNonMemberModel`, `lewisModel_denotation_ne`,
  `lewisNonMemberModel_not_satisfies_sl` — `ex:lewis` (`arXiv:2501.00486`, Section 3).
* `Formula.not_isNonStandardValid_eqImpRelImpRel` — `prop:invalidity-of-unprovable-formula`
  (`arXiv:2501.00486`, Section 3).
* `NonStandardModel.evalTerm_substVar` — `prop:valuation` (`arXiv:2501.00486`, Section 3).
* `NonStandardModel.satisfies_substVar` — `prop:forall` (`arXiv:2501.00486`, Section 3).
* `Provable.isNonStandardValid` — `thm:soundness` (`arXiv:2501.00486`, Section 3).
* `not_provable_eqImpRelImpRel` — `thm:unprovability` (`arXiv:2501.00486`, Section 3).
* `exists_isValid_and_not_provable`, `exists_isValid_and_not_provable_of_const_rel` —
  `cor:semantic-incompleteness` (`arXiv:2501.00486`, Section 3).

## Formalization Notes

* In `table:logicK` (`arXiv:2501.00486`, Section 2, p. 6) and the $\exists\mathsf{Id}$ bullet in
  the proof of `thm:soundness` (`arXiv:2501.00486`, Section 3, p. 9), the existential identity
  axiom schema $\exists\mathsf{Id}$ ($c = c \to \exists x (x = c)$) requires the tacit sort-matching
  side condition $\mathtt{t}(x) = \mathtt{t}(c)$ so that the witness
  $J(c, w, J(=, w)) \in D_{\mathtt{t}(c)}$ belongs to $D_{\mathtt{t}(x)}$. When
  $\mathtt{t}(x) \neq \mathtt{t}(c)$, the formula remains syntactically well-typed because $=$ has
  argument sorts $\langle \mathtt{agt\_or\_obj}, \mathtt{agt\_or\_obj} \rangle$, but it is false at
  every world of every non-standard model (`NonStandardModel.not_satisfies_eid_of_varSort_ne`,
  `not_isNonStandardValid_eid_of_varSort_ne`, `exists_canonical_nonStandard_eid_counterexample`).
-/

public section

namespace Papers.arxiv_2501_00486

universe u v

private theorem ns_list_ofFn_len_one {α : Type*} {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩] := by
  subst hn; rfl

private theorem ns_list_ofFn_len_two {α : Type*} {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst hn; rfl

/-! ### Non-standard models and context-indexed term evaluation -/

/-- A non-standard two-sorted term-modal Kripke model $N = \langle D, W, R, J \rangle$ over
signature `S`, extending a constant-domain frame with relation-extension-indexed non-rigid
interpretations $J(c, w, X) \in D_{\mathtt{t}(c)}$ and
$J(f, w, X) : D_{\tau_1} \times \cdots \times D_{\tau_n} \to D_{\tau_{n+1}}$ for uniform-arity
relation extensions $X \in \bigcup_{n \in \mathbb{N}} \mathcal{P}(D^n)$, while interpreting equality
as the diagonal on $D_{\mathtt{agt\_or\_obj}}$ and every $P \in \mathtt{Rel} \setminus \{=\}$ as a
world-indexed subset of typed tuples. -/
structure NonStandardModel (S : Signature.{u}) : Type (max u (v + 1)) extends Frame.{v} where
  /-- Context-sensitive constant interpretation $J(c, w, X) \in D_{\mathtt{t}(c)}$. -/
  interpConst : (c : S.Const) → World → toFrame.RelExtension → toFrame.Elem (S.constSort c)
  /-- Context-sensitive function interpretation
  $J(f, w, X) : D_{\tau_1} \times \cdots \times D_{\tau_n} \to D_{\tau_{n+1}}$. -/
  interpFunc : (f : S.Func) → World → toFrame.RelExtension →
    toFrame.Tuple (S.funcArgSorts f) → toFrame.Elem (S.funcRetSort f)
  /-- Relation interpretation $J(P, w) \subseteq D_{\tau_1} \times \cdots \times D_{\tau_n}$ for
  $P \in \mathtt{Rel} \setminus \{=\}$. -/
  interpRel : (P : { P : S.Rel // P ≠ S.eqRel }) → World → Set (toFrame.Tuple (S.relArgSorts P.1))

private def canonicalNonStdElem : (τ : SortType) → canonicalFrame.{v}.Elem τ
  | .agt => canonicalFrame.ofAgent ⟨false⟩
  | .obj => canonicalFrame.ofObject ⟨false⟩
  | .agtOrObj => (canonicalFrame.ofAgent ⟨false⟩).ofLE (SortType.le_agtOrObj .agt)

/-- Concrete benchmark non-standard model over `canonicalFrame` for any signature `S`. -/
def canonicalNonStandardModel (S : Signature.{u}) : NonStandardModel.{u, v} S where
  toFrame := canonicalFrame.{v}
  interpConst c _ _ := canonicalNonStdElem (S.constSort c)
  interpFunc f _ _ _ := canonicalNonStdElem (S.funcRetSort f)
  interpRel _ _ := ∅

/-- `NonStandardModel.{u, v} S` is inhabited for every signature `S` and universe `v`. -/
instance instNonemptyNonStandardModel (S : Signature.{u}) :
    Nonempty (NonStandardModel.{u, v} S) :=
  ⟨canonicalNonStandardModel.{u, v} S⟩

namespace NonStandardModel

section Semantics

variable {S : Signature.{u}}

/-- Bundled uniform-arity relation extension $J(P, w) \in \bigcup_{n \in \mathbb{N}}
\mathcal{P}(D^n)$ for an arbitrary relation symbol $P \in \mathtt{Rel}$ (including $=$), sending
`S.eqRel` to `N.toFrame.diagRelExtension` and every $P \neq {=}$ to
`Frame.Tuple.setToRelExtension (N.interpRel ⟨P, h⟩ w)`. -/
noncomputable def relContext (N : NonStandardModel.{u, v} S) (P : S.Rel) (w : N.World) :
    N.toFrame.RelExtension := by
  classical
  exact if h : P = S.eqRel then N.toFrame.diagRelExtension
    else Frame.Tuple.setToRelExtension (N.interpRel ⟨P, h⟩ w)

/-- Explicit unfolding of `NonStandardModel.relContext`. -/
theorem relContext_def (N : NonStandardModel.{u, v} S) (P : S.Rel) (w : N.World) :
    N.relContext P w =
      @dite _ (P = S.eqRel) (Classical.propDecidable (P = S.eqRel))
        (fun _ ↦ N.toFrame.diagRelExtension)
        (fun h ↦ Frame.Tuple.setToRelExtension (N.interpRel ⟨P, h⟩ w)) := by rfl

@[simp] theorem relContext_eqRel (N : NonStandardModel.{u, v} S) (w : N.World) :
    N.relContext S.eqRel w = N.toFrame.diagRelExtension := by
  classical
  change (if h : S.eqRel = S.eqRel then N.toFrame.diagRelExtension
    else Frame.Tuple.setToRelExtension (N.interpRel ⟨S.eqRel, h⟩ w)) = N.toFrame.diagRelExtension
  simp

/-- For $P \neq {=}$, `N.relContext P w` is the bundled uniform-arity extension of
`N.interpRel ⟨P, h⟩ w`. -/
theorem relContext_of_ne (N : NonStandardModel.{u, v} S) {P : S.Rel} (h : P ≠ S.eqRel)
    (w : N.World) :
    N.relContext P w = Frame.Tuple.setToRelExtension (N.interpRel ⟨P, h⟩ w) := by
  classical
  change (if h' : P = S.eqRel then N.toFrame.diagRelExtension
    else Frame.Tuple.setToRelExtension (N.interpRel ⟨P, h'⟩ w)) = _
  split_ifs with heq
  · exact absurd heq h
  · rfl

/-- Underlying erased tuple set $J(P, w) \subseteq D^n$ of `N.relContext P w`. -/
noncomputable def relSet (N : NonStandardModel.{u, v} S) (P : S.Rel) (w : N.World) :
    Set (List N.Domain) :=
  (N.relContext P w).1

/-- Explicit unfolding of `NonStandardModel.relSet`. -/
theorem relSet_def (N : NonStandardModel.{u, v} S) (P : S.Rel) (w : N.World) :
    N.relSet P w = (N.relContext P w).1 := by rfl

@[simp] theorem relSet_eqRel (N : NonStandardModel.{u, v} S) (w : N.World) :
    N.relSet S.eqRel w = N.toFrame.diagRelSet := by
  rw [N.relSet_def, N.relContext_eqRel, Frame.val_diagRelExtension]

/-- For $P \neq {=}$, `N.relSet P w` is the image under `Tuple.toList` of `N.interpRel ⟨P, h⟩ w`. -/
theorem relSet_of_ne (N : NonStandardModel.{u, v} S) {P : S.Rel} (h : P ≠ S.eqRel) (w : N.World) :
    N.relSet P w = Frame.Tuple.toList '' N.interpRel ⟨P, h⟩ w := by
  rw [relSet_def, N.relContext_of_ne h w, Frame.Tuple.val_setToRelExtension]

/-- Membership of an erased tuple `ds.toList` in `N.relSet P w` for $P \neq {=}$ coincides with
`ds ∈ N.interpRel ⟨P, h⟩ w`. -/
theorem mem_relSet_of_ne (N : NonStandardModel.{u, v} S) {P : S.Rel} (h : P ≠ S.eqRel)
    (w : N.World) (ds : N.toFrame.Tuple (S.relArgSorts P)) :
    ds.toList ∈ N.relSet P w ↔ ds ∈ N.interpRel ⟨P, h⟩ w := by
  rw [relSet_def, N.relContext_of_ne h w]
  exact Frame.Tuple.mem_val_setToRelExtension

/-- Context-indexed extension $\llbracket t \rrbracket^{J, v}_{w, X} \in D_{\mathtt{t}(t)}$ of a
term `t` in non-standard model `N` at world `w`, relation extension `X`, and valuation `v`. -/
def evalTerm (N : NonStandardModel.{u, v} S) (w : N.World) (X : N.toFrame.RelExtension)
    (v : Valuation N.toFrame S) (t : Term S) : N.toFrame.Elem t.sort :=
  Term.recOnTerm
    (motive := fun t ↦ N.toFrame.Elem t.sort)
    (fun x ↦ (v x).castSort (Term.sort_var x).symm)
    (fun c ↦ (N.interpConst c w X).castSort (Term.sort_const c).symm)
    (fun f args hargs ih ↦
      (N.interpFunc f w X (fun i ↦ (ih i).ofLE (hargs i))).castSort
        (Term.sort_app f args hargs).symm)
    t

@[simp] theorem evalTerm_var (N : NonStandardModel.{u, v} S) (w : N.World)
    (X : N.toFrame.RelExtension) (v : Valuation N.toFrame S) (x : S.Var) :
    N.evalTerm w X v (Term.var x) = (v x).castSort (Term.sort_var x).symm := by
  unfold evalTerm
  rw [Term.recOnTerm_var (motive := fun t ↦ N.toFrame.Elem t.sort)]

@[simp] theorem evalTerm_const (N : NonStandardModel.{u, v} S) (w : N.World)
    (X : N.toFrame.RelExtension) (v : Valuation N.toFrame S) (c : S.Const) :
    N.evalTerm w X v (Term.const c) =
      (N.interpConst c w X).castSort (Term.sort_const c).symm := by
  unfold evalTerm
  rw [Term.recOnTerm_const (motive := fun t ↦ N.toFrame.Elem t.sort)]

@[simp] theorem evalTerm_app (N : NonStandardModel.{u, v} S) (w : N.World)
    (X : N.toFrame.RelExtension) (v : Valuation N.toFrame S) (f : S.Func)
    (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    N.evalTerm w X v (Term.app f args hargs) =
      (N.interpFunc f w X (fun i ↦ (N.evalTerm w X v (args i)).ofLE (hargs i))).castSort
        (Term.sort_app f args hargs).symm := by
  unfold evalTerm
  rw [Term.recOnTerm_app (motive := fun t ↦ N.toFrame.Elem t.sort)]

/-- Underlying domain congruence of `NonStandardModel.evalTerm` across equal terms. -/
theorem evalTerm_val_congr (N : NonStandardModel.{u, v} S) (w : N.World)
    (X : N.toFrame.RelExtension) (v : Valuation N.toFrame S) {t₁ t₂ : Term S} (h : t₁ = t₂) :
    (N.evalTerm w X v t₁).1 = (N.evalTerm w X v t₂).1 := by
  cases h
  exact congrArg Subtype.val (rfl : N.evalTerm w X v t₁ = N.evalTerm w X v t₁)

/-- Updating `v` at a variable `x` not occurring in `t` leaves the non-standard extension of `t`
unchanged. -/
theorem evalTerm_update_of_not_mem_vars (N : NonStandardModel.{u, v} S) (w : N.World)
    (X : N.toFrame.RelExtension) (v : Valuation N.toFrame S) {t : Term S} {x : S.Var}
    (d : N.toFrame.Elem (S.varSort x)) (hx : x ∉ t.vars) :
    N.evalTerm w X (v.update x d) t = N.evalTerm w X v t := by
  induction t using Term.induction_on with
  | var y =>
    have hyx : y ≠ x := fun h ↦ hx (by simp [h])
    simp [hyx]
  | const _ => simp
  | app _ _ _ ih =>
    simp only [Term.mem_vars_app, not_exists] at hx
    simp only [N.evalTerm_app]
    congr 1; congr 1; funext i
    rw [ih i (hx i)]

/-! ### Non-standard satisfaction relation -/

/-- Satisfaction relation $N, w \models_v \varphi$ in the non-standard semantics for a non-standard
model `N`, world `w`, valuation `v`, and formula `φ`. Atomic formulas $P(t_1, \dots, t_n)$ evaluate
each argument term relative to `N.relContext P w`, whereas epistemic modalities $K_s \varphi$
evaluate the agent term $s$ relative to `N.toFrame.emptyRelExtension`. -/
noncomputable def Satisfies (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) (φ : Formula S) : Prop :=
  Formula.recOnFormula
    (motive := fun _ ↦ N.World → Valuation N.toFrame S → Prop)
    (fun P args _ w v ↦
      List.ofFn (fun i ↦ (N.evalTerm w (N.relContext P w) v (args i)).1) ∈ N.relSet P w)
    (fun _ ih w v ↦ ¬ ih w v)
    (fun _ _ ih₁ ih₂ w v ↦ ih₁ w v ∧ ih₂ w v)
    (fun s hs _ ih w v ↦
      ∀ w' : N.World,
        (w, w') ∈ N.rel
          (N.toFrame.toAgent ((N.evalTerm w N.toFrame.emptyRelExtension v s).castSort hs)) →
        ih w' v)
    (fun x _ ih w v ↦ ∀ d : N.toFrame.Elem (S.varSort x), ih w (v.update x d))
    φ w v

@[simp]
theorem satisfies_rel (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    N.Satisfies w v (Formula.rel P args hargs) ↔
      List.ofFn (fun i ↦ (N.evalTerm w (N.relContext P w) v (args i)).1) ∈ N.relSet P w := by
  unfold Satisfies
  rw [Formula.recOnFormula_rel (motive := fun _ ↦ N.World → Valuation N.toFrame S → Prop)]

/-- For a non-equality relation symbol $P \neq {=}$, non-standard satisfaction of
$P(t_1, \dots, t_n)$ holds if and only if the coerced tuple of context-evaluated term extensions
belongs to `N.interpRel ⟨P, hP⟩ w`. -/
theorem satisfies_rel_of_ne (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) {P : S.Rel} (hP : P ≠ S.eqRel)
    (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    N.Satisfies w v (Formula.rel P args hargs) ↔
      ((fun i ↦ (N.evalTerm w (N.relContext P w) v (args i)).ofLE (hargs i)) :
        N.toFrame.Tuple (S.relArgSorts P)) ∈ N.interpRel ⟨P, hP⟩ w := by
  let ds : N.toFrame.Tuple (S.relArgSorts P) :=
    fun i ↦ (N.evalTerm w (N.relContext P w) v (args i)).ofLE (hargs i)
  have hlist : ds.toList = List.ofFn (fun i ↦ (N.evalTerm w (N.relContext P w) v (args i)).1) := by
    rw [Frame.Tuple.toList_def]
    simp [ds]
  exact (N.satisfies_rel w v P args hargs).trans (hlist ▸ N.mem_relSet_of_ne hP w ds)

@[simp]
theorem satisfies_neg (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (φ : Formula S) :
    N.Satisfies w v φ.neg ↔ ¬ N.Satisfies w v φ := by
  unfold Satisfies
  rw [Formula.recOnFormula_neg (motive := fun _ ↦ N.World → Valuation N.toFrame S → Prop)]

@[simp]
theorem satisfies_conj (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (φ ψ : Formula S) :
    N.Satisfies w v (φ.conj ψ) ↔ N.Satisfies w v φ ∧ N.Satisfies w v ψ := by
  unfold Satisfies
  rw [Formula.recOnFormula_conj (motive := fun _ ↦ N.World → Valuation N.toFrame S → Prop)]

@[simp]
theorem satisfies_knows (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (s : Term S) (hs : s.sort = .agt) (φ : Formula S) :
    N.Satisfies w v (Formula.knows s hs φ) ↔
      ∀ w' : N.World,
        (w, w') ∈ N.rel
          (N.toFrame.toAgent ((N.evalTerm w N.toFrame.emptyRelExtension v s).castSort hs)) →
        N.Satisfies w' v φ := by
  unfold Satisfies
  rw [Formula.recOnFormula_knows (motive := fun _ ↦ N.World → Valuation N.toFrame S → Prop)]

@[simp]
theorem satisfies_all (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (x : S.Var) (φ : Formula S) :
    N.Satisfies w v (Formula.all x φ) ↔
      ∀ d : N.toFrame.Elem (S.varSort x), N.Satisfies w (v.update x d) φ := by
  unfold Satisfies
  rw [Formula.recOnFormula_all (motive := fun _ ↦ N.World → Valuation N.toFrame S → Prop)]

@[simp]
theorem satisfies_eqTerm (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (t s : Term S) :
    N.Satisfies w v (Formula.eqTerm t s) ↔
      (N.evalTerm w N.toFrame.diagRelExtension v t).1 =
        (N.evalTerm w N.toFrame.diagRelExtension v s).1 := by
  have hlen : (S.relArgSorts S.eqRel).length = 2 := by simp
  rw [Formula.eqTerm_def, N.satisfies_rel, N.relContext_eqRel, N.relSet_eqRel,
    ns_list_ofFn_len_two hlen]
  simpa using Frame.pair_mem_diagRelSet

@[simp]
theorem satisfies_neTerm (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (t s : Term S) :
    N.Satisfies w v (Formula.neTerm t s) ↔
      (N.evalTerm w N.toFrame.diagRelExtension v t).1 ≠
        (N.evalTerm w N.toFrame.diagRelExtension v s).1 := by
  rw [Formula.neTerm_def, N.satisfies_neg, N.satisfies_eqTerm]

@[simp]
theorem satisfies_imp (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (φ ψ : Formula S) :
    N.Satisfies w v (φ.imp ψ) ↔ (N.Satisfies w v φ → N.Satisfies w v ψ) := by
  rw [Formula.imp_def, satisfies_neg, satisfies_conj, satisfies_neg]
  exact ⟨fun h hφ ↦ Classical.byContradiction fun hψ ↦ h ⟨hφ, hψ⟩,
    fun h ⟨hφ, hψ⟩ ↦ hψ (h hφ)⟩

@[simp]
theorem satisfies_ex (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    (x : S.Var) (φ : Formula S) :
    N.Satisfies w v (Formula.ex x φ) ↔
      ∃ d : N.toFrame.Elem (S.varSort x), N.Satisfies w (v.update x d) φ := by
  rw [Formula.ex_def, N.satisfies_neg, N.satisfies_all]
  simp only [satisfies_neg, Classical.not_forall, Classical.not_not]

@[simp]
theorem satisfies_unaryRel (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    N.Satisfies w v (Formula.unaryRel P t hP ht) ↔
      [(N.evalTerm w (N.relContext P w) v t).1] ∈ N.relSet P w := by
  have hlen : (S.relArgSorts P).length = 1 := by simp [hP]
  rw [Formula.unaryRel_def, N.satisfies_rel, ns_list_ofFn_len_one hlen]

/-- Characterization of `NonStandardModel.satisfies_unaryRel` directly in terms of
`N.interpRel`. -/
theorem satisfies_unaryRel_iff_mem_interpRel (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    N.Satisfies w v (Formula.unaryRel P t hP ht) ↔
      ((fun i ↦ (N.evalTerm w (N.relContext P w) v t).ofLE (by
        have hi : (i : ℕ) = 0 := by
          have hi' := i.2
          simp only [hP, List.length_cons, List.length_nil] at hi'
          omega
        simpa [hP, hi] using ht)) : N.toFrame.Tuple (S.relArgSorts P)) ∈
        N.interpRel ⟨P, Signature.ne_eqRel_of_relArgSorts_eq_singleton hP⟩ w := by
  rw [Formula.unaryRel_def]
  exact N.satisfies_rel_of_ne w v (Signature.ne_eqRel_of_relArgSorts_eq_singleton hP) _ _

/-- Equivalence between update-based universal satisfaction $\forall d \in D_{\mathtt{t}(x)}, \,
N, w \models_{v[x \mapsto d]} \varphi$ and quantification over all $x$-variants $v'$ of $v$ in a
non-standard model. -/
theorem satisfies_all_iff_xVariant (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) (x : S.Var) (φ : Formula S) :
    N.Satisfies w v (Formula.all x φ) ↔
      ∀ v' : Valuation N.toFrame S, (∀ z, z ≠ x → v' z = v z) → N.Satisfies w v' φ := by
  rw [satisfies_all]
  refine ⟨fun hall v' hv' ↦ ?_, fun h d ↦ h (v.update x d) (fun z hz ↦ v.update_of_ne d hz)⟩
  have hv'_eq : v' = v.update x (v' x) := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, hv' z hzx]
  exact hv'_eq ▸ hall (v' x)

/-- Updating `v` at a variable `x` not free in `φ` does not affect satisfaction of `φ` in a
non-standard model. -/
theorem satisfies_update_of_not_mem_freeVars (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) {φ : Formula S} {x : S.Var}
    (d : N.toFrame.Elem (S.varSort x)) (hx : x ∉ φ.freeVars) :
    N.Satisfies w (v.update x d) φ ↔ N.Satisfies w v φ := by
  induction φ using Formula.induction_on generalizing w v with
  | rel P args hargs =>
    simp only [Formula.mem_freeVars_rel, not_exists] at hx
    simp only [satisfies_rel]
    have hfn :
        (fun i ↦ (N.evalTerm w (N.relContext P w) (v.update x d) (args i)).1) =
          (fun i ↦ (N.evalTerm w (N.relContext P w) v (args i)).1) :=
      funext fun i ↦
        congrArg Subtype.val (N.evalTerm_update_of_not_mem_vars w (N.relContext P w) v d (hx i))
    rw [hfn]
  | neg ψ ih =>
    simp only [Formula.freeVars_neg] at hx
    simp only [satisfies_neg, ih w v hx]
  | conj ψ γ ih₁ ih₂ =>
    simp only [Formula.mem_freeVars_conj, not_or] at hx
    simp only [satisfies_conj, ih₁ w v hx.1, ih₂ w v hx.2]
  | knows s hs ψ ih =>
    simp only [Formula.mem_freeVars_knows, not_or] at hx
    simp only [satisfies_knows,
      N.evalTerm_update_of_not_mem_vars w N.toFrame.emptyRelExtension v d hx.1]
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ih w' v hx.2
  | all z ψ ih =>
    simp only [satisfies_all]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hxz : x ≠ z := fun h ↦ hzx h.symm
      have hx' : x ∉ ψ.freeVars :=
        fun hmem ↦ hx (Formula.mem_freeVars_all.mpr ⟨hxz, hmem⟩)
      refine forall_congr' fun dz ↦ ?_
      rw [v.update_comm hxz d dz]
      exact ih w (v.update z dz) hx'

private noncomputable def nsPropAssign (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) (θ : Formula S) : Bool := by
  classical
  exact decide (N.Satisfies w v θ)

private theorem evalProp_nsPropAssign (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) (φ : Formula S) :
    φ.evalProp (nsPropAssign N w v) = true ↔ N.Satisfies w v φ := by
  induction φ using Formula.induction_on with
  | rel _ _ _ => classical simp [nsPropAssign]
  | neg ψ ih =>
    rw [Formula.evalProp_neg, satisfies_neg, ← ih]
    cases ψ.evalProp (nsPropAssign N w v) <;> simp
  | conj _ _ ih₁ ih₂ =>
    rw [Formula.evalProp_conj, Bool.and_eq_true, satisfies_conj, ih₁, ih₂]
  | knows _ _ _ _ => classical simp [nsPropAssign]
  | all _ _ _ => classical simp [nsPropAssign]

/-- Every propositional tautology holds at every world and valuation of every non-standard
model. -/
theorem satisfies_of_isPropTautology (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) {φ : Formula S} (h : φ.IsPropTautology) :
    N.Satisfies w v φ :=
  (evalProp_nsPropAssign N w v φ).mp ((Formula.isPropTautology_def φ).mp h (nsPropAssign N w v))

end Semantics

end NonStandardModel

/-! ### Conservative embedding of standard models and non-standard validity -/

namespace Model

section ToNonStandard

variable {S : Signature.{u}}

private abbrev toNonStdAux (M : Model.{u, v} S) : NonStandardModel.{u, v} S where
  toFrame := M.toFrame
  interpConst c w _ := M.interpConst c w
  interpFunc f w _ args := M.interpFunc f w args
  interpRel P w := M.interpRel P w

/-- Canonical embedding of a standard Kripke model $M = \langle D, W, R, I \rangle$ into a
non-standard model by ignoring the relation-extension parameter $X$ on constants and function
symbols. -/
@[expose]
def toNonStandardModel (M : Model.{u, v} S) : NonStandardModel.{u, v} S where
  toFrame := M.toFrame
  interpConst c w _ := M.interpConst c w
  interpFunc f w _ args := M.interpFunc f w args
  interpRel P w := M.interpRel P w

private theorem relSet_toNonStdAux (M : Model.{u, v} S) (P : S.Rel) (w : M.World) :
    (toNonStdAux M).relSet P w = M.relSet P w := by
  by_cases h : P = S.eqRel
  · subst h
    rw [NonStandardModel.relSet_eqRel, Model.relSet_eqRel]
  · rw [NonStandardModel.relSet_of_ne _ h, Model.relSet_of_ne _ h]

private theorem evalTerm_toNonStdAux (M : Model.{u, v} S) (w : M.World)
    (X : M.toFrame.RelExtension) (v : Valuation M.toFrame S) (t : Term S) :
    (toNonStdAux M).evalTerm w X v t = M.evalTerm w v t := by
  induction t using Term.induction_on with
  | var x => simp
  | const c => simp [toNonStdAux]
  | app f args hargs ih =>
    simp only [NonStandardModel.evalTerm_app, Model.evalTerm_app, toNonStdAux]
    congr 1
    exact congrArg (M.interpFunc f w) (Frame.Tuple.ext fun i ↦ by rw [ih i])

private theorem satisfies_toNonStdAux (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) (φ : Formula S) :
    (toNonStdAux M).Satisfies w v φ ↔ M.Satisfies w v φ := by
  induction φ using Formula.induction_on generalizing w v with
  | rel P args hargs =>
    simp [evalTerm_toNonStdAux, relSet_toNonStdAux]
  | neg ψ ih =>
    simp [ih w v]
  | conj ψ γ ih₁ ih₂ =>
    simp [ih₁ w v, ih₂ w v]
  | knows s hs ψ ih =>
    simp only [NonStandardModel.satisfies_knows, Model.satisfies_knows, evalTerm_toNonStdAux]
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ih w' v
  | all x ψ ih =>
    simp only [NonStandardModel.satisfies_all, Model.satisfies_all]
    exact forall_congr' fun d ↦ ih w (v.update x d)

@[simp]
theorem relSet_toNonStandardModel (M : Model.{u, v} S) (P : S.Rel) (w : M.World) :
    M.toNonStandardModel.relSet P w = M.relSet P w :=
  relSet_toNonStdAux M P w

@[simp]
theorem evalTerm_toNonStandardModel (M : Model.{u, v} S) (w : M.World)
    (X : M.toFrame.RelExtension) (v : Valuation M.toFrame S) (t : Term S) :
    M.toNonStandardModel.evalTerm w X v t = M.evalTerm w v t :=
  evalTerm_toNonStdAux M w X v t

@[simp]
theorem satisfies_toNonStandardModel (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) (φ : Formula S) :
    M.toNonStandardModel.Satisfies w v φ ↔ M.Satisfies w v φ :=
  satisfies_toNonStdAux M w v φ

end ToNonStandard

end Model

namespace Formula

/-- Validity of a formula $\varphi$ over the class of all frames in the non-standard semantics (at
domain/world universe `v`): for every non-standard model $N$, world $w$, and valuation $v$,
$N, w \models_v \varphi$. -/
def IsNonStandardValid {S : Signature.{u}} (φ : Formula S) : Prop :=
  ∀ (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S), N.Satisfies w v φ

/-- Explicit unfolding of `Formula.IsNonStandardValid`. -/
theorem isNonStandardValid_def {S : Signature.{u}} (φ : Formula S) :
    Formula.IsNonStandardValid.{u, v} φ ↔
      ∀ (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S),
        N.Satisfies w v φ := by rfl

/-- Every formula valid in the non-standard semantics is valid in standard TML-semantics, since
every standard model embeds conservatively into a non-standard model. -/
theorem IsNonStandardValid.isValid {S : Signature.{u}} {φ : Formula S}
    (h : Formula.IsNonStandardValid.{u, v} φ) : Formula.IsValid.{u, v} φ := by
  rw [Formula.isValid_def]
  intro M w v
  exact (M.satisfies_toNonStandardModel w v φ).mp (h M.toNonStandardModel w v)

end Formula

/-! ### Context-sensitive constant denotation example (*Symbolic Logic* vs. *Counterfactuals*) -/

/-- Relation symbol tags for the `lewis` context-sensitivity benchmark: equality `eq`,
*Symbolic Logic* authorship `sl`, and *Counterfactuals* authorship `cf`. -/
inductive LewisRel : Type where
  /-- Distinguished binary equality symbol $=$. -/
  | eq : LewisRel
  /-- Unary agent predicate $\mathit{SL}$ ("is one of the authors of *Symbolic Logic*"). -/
  | sl : LewisRel
  /-- Unary agent predicate $\mathit{CF}$ ("is the author of *Counterfactuals*"). -/
  | cf : LewisRel
  deriving DecidableEq, Repr

private def lewisRelToNat : LewisRel → ℕ
  | .eq => 0
  | .sl => 1
  | .cf => 2

private theorem lewisRelToNat_injective : Function.Injective lewisRelToNat := by
  intro a b h
  cases a <;> cases b <;> simp [lewisRelToNat] at h <;> rfl

/-- Countability of `LewisRel`. -/
instance instCountableLewisRel : Countable LewisRel :=
  Function.Injective.countable lewisRelToNat_injective

/-- Agent carrier tags representing C. I. Lewis (co-author of *Symbolic Logic*) and David Lewis
(author of *Counterfactuals*). -/
inductive LewisAgent : Type where
  /-- Clarence Irving Lewis, co-author of *Symbolic Logic*. -/
  | ciLewis : LewisAgent
  /-- David Kellogg Lewis, author of *Counterfactuals*. -/
  | dLewis : LewisAgent
  deriving DecidableEq, Repr

/-- Concrete two-sorted signature containing an agent constant `lewisConst`
($\mathtt{t}(\mathit{lewis}) = \mathtt{agt}$) and two distinct unary agent relation symbols `slRel`
and `cfRel` ($\mathtt{t}(\mathit{SL}) = \mathtt{t}(\mathit{CF}) = \langle \mathtt{agt} \rangle$). -/
@[expose]
def lewisSignature : Signature.{u} where
  Var := canonicalSignature.{u}.Var
  Const := ULift.{u} Unit
  Func := ULift.{u} Empty
  Rel := ULift.{u} LewisRel
  eqRel := ⟨.eq⟩
  varSort := canonicalSignature.{u}.varSort
  constSort _ := .agt
  funcArgSorts f := nomatch f.down
  funcRetSort f := nomatch f.down
  relArgSorts r :=
    match r.down with
    | .eq => [.agtOrObj, .agtOrObj]
    | .sl => [.agt]
    | .cf => [.agt]
  varSort_isBase := canonicalSignature.{u}.varSort_isBase
  countable_var_agt := canonicalSignature.{u}.countable_var_agt
  infinite_var_agt := canonicalSignature.{u}.infinite_var_agt
  countable_var_obj := canonicalSignature.{u}.countable_var_obj
  infinite_var_obj := canonicalSignature.{u}.infinite_var_obj
  countable_const := inferInstance
  constSort_isBase _ := SortType.isBase_agt
  countable_func := inferInstance
  funcRetSort_isBase f := nomatch f.down
  countable_rel := inferInstance
  relArgSorts_eqRel := rfl

/-- The agent constant $\mathit{lewis} \in \mathtt{Cn}$ in `lewisSignature`. -/
@[expose]
def lewisConst : lewisSignature.{u}.Const := ⟨()⟩

@[simp]
theorem constSort_lewisConst : lewisSignature.{u}.constSort lewisConst.{u} = .agt := by rfl

/-- The unary agent relation symbol $\mathit{SL} \in \mathtt{Rel}$ in `lewisSignature`. -/
@[expose]
def slRel : lewisSignature.{u}.Rel := ⟨.sl⟩

/-- The unary agent relation symbol $\mathit{CF} \in \mathtt{Rel}$ in `lewisSignature`. -/
@[expose]
def cfRel : lewisSignature.{u}.Rel := ⟨.cf⟩

@[simp]
theorem relArgSorts_slRel : lewisSignature.{u}.relArgSorts slRel.{u} = [.agt] := by rfl

@[simp]
theorem relArgSorts_cfRel : lewisSignature.{u}.relArgSorts cfRel.{u} = [.agt] := by rfl

/-- `slRel` is distinct from `eqRel` in `lewisSignature`. -/
theorem slRel_ne_eqRel : slRel.{u} ≠ lewisSignature.{u}.eqRel :=
  fun h ↦ by nomatch ULift.up.inj h

/-- `cfRel` is distinct from `eqRel` in `lewisSignature`. -/
theorem cfRel_ne_eqRel : cfRel.{u} ≠ lewisSignature.{u}.eqRel :=
  fun h ↦ by nomatch ULift.up.inj h

/-- `slRel` and `cfRel` are distinct relation symbols in `lewisSignature`. -/
theorem slRel_ne_cfRel : slRel.{u} ≠ cfRel.{u} :=
  fun h ↦ by nomatch ULift.up.inj h

/-- Atomic formula $\mathit{SL}(\mathit{lewis})$ in `lewisSignature`. -/
def slLewisFormula : Formula lewisSignature.{u} :=
  Formula.unaryRel slRel.{u} (Term.const lewisConst.{u}) relArgSorts_slRel.{u}
    (by simp [constSort_lewisConst])

/-- Atomic formula $\mathit{CF}(\mathit{lewis})$ in `lewisSignature`. -/
def cfLewisFormula : Formula lewisSignature.{u} :=
  Formula.unaryRel cfRel.{u} (Term.const lewisConst.{u}) relArgSorts_cfRel.{u}
    (by simp [constSort_lewisConst])

/-- Concrete frame whose agent domain consists of C. I. Lewis and D. Lewis over a single world. -/
@[expose]
def lewisFrame : Frame.{v} where
  Agent := ULift.{v} LewisAgent
  Object := ULift.{v} Unit
  World := ULift.{v} Unit
  nonempty_agent := ⟨⟨.ciLewis⟩⟩
  nonempty_object := ⟨⟨()⟩⟩
  nonempty_world := ⟨⟨()⟩⟩
  rel _ := ∅

/-- Agent-sorted domain element representing C. I. Lewis in `lewisFrame`. -/
def ciLewisElem : lewisFrame.{v}.Elem .agt :=
  lewisFrame.ofAgent ⟨.ciLewis⟩

/-- Agent-sorted domain element representing D. Lewis in `lewisFrame`. -/
def dLewisElem : lewisFrame.{v}.Elem .agt :=
  lewisFrame.ofAgent ⟨.dLewis⟩

/-- C. I. Lewis and D. Lewis have distinct underlying values in `lewisFrame.Domain`. -/
theorem ciLewisElem_val_ne_dLewisElem_val :
    (ciLewisElem.{v}).1 ≠ (dLewisElem.{v}).1 := by
  dsimp only [ciLewisElem, dLewisElem]
  rw [Frame.val_ofAgent lewisFrame ⟨.ciLewis⟩, Frame.val_ofAgent lewisFrame ⟨.dLewis⟩]
  intro h
  nomatch ULift.up.inj (Sum.inl.inj h)

/-- C. I. Lewis and D. Lewis are distinct agent elements in `lewisFrame.Elem .agt`. -/
theorem ciLewisElem_ne_dLewisElem : ciLewisElem.{v} ≠ dLewisElem.{v} :=
  fun h ↦ ciLewisElem_val_ne_dLewisElem_val (congrArg Subtype.val h)

private def singleAgtTuple {P : lewisSignature.{u}.Rel}
    (hP : lewisSignature.{u}.relArgSorts P = [.agt]) (e : lewisFrame.{v}.Elem .agt) :
    lewisFrame.{v}.Tuple (lewisSignature.{u}.relArgSorts P) :=
  fun i ↦ e.castSort (by
    have hi : (i : ℕ) = 0 := by
      have hi' := i.2
      simp only [hP, List.length_cons, List.length_nil] at hi'
      omega
    simp [hP, hi])

private theorem singleAgtTuple_toList {P : lewisSignature.{u}.Rel}
    (hP : lewisSignature.{u}.relArgSorts P = [.agt]) (e : lewisFrame.{v}.Elem .agt) :
    (singleAgtTuple hP e).toList = [e.1] := by
  rw [Frame.Tuple.toList_def, ns_list_ofFn_len_one (by simp [hP])]
  simp [singleAgtTuple]

private noncomputable abbrev lewisModelAux : NonStandardModel.{u, v} lewisSignature.{u} where
  toFrame := lewisFrame.{v}
  interpConst _ _ X := by
    classical
    exact if X.1 = {[(ciLewisElem.{v}).1]} then ciLewisElem.{v} else dLewisElem.{v}
  interpFunc f := nomatch f.down
  interpRel P _ :=
    match P.1.down with
    | .eq => ∅
    | .sl => { ds | ds.toList = [(ciLewisElem.{v}).1] }
    | .cf => { ds | ds.toList = [(dLewisElem.{v}).1] }

/-- Concrete non-standard model for `lewisSignature` in which $J(\mathit{SL}, w) = \{\text{C. I.
Lewis}\}$, $J(\mathit{CF}, w) = \{\text{D. Lewis}\}$, $J(\mathit{lewis}, w, J(\mathit{SL}, w))$ is
C. I. Lewis, and $J(\mathit{lewis}, w, J(\mathit{CF}, w))$ is D. Lewis. -/
@[expose]
noncomputable def lewisModel : NonStandardModel.{u, v} lewisSignature.{u} where
  toFrame := lewisFrame.{v}
  interpConst _ _ X := by
    classical
    exact if X.1 = {[(ciLewisElem.{v}).1]} then ciLewisElem.{v} else dLewisElem.{v}
  interpFunc f := nomatch f.down
  interpRel P _ :=
    match P.1.down with
    | .eq => ∅
    | .sl => { ds | ds.toList = [(ciLewisElem.{v}).1] }
    | .cf => { ds | ds.toList = [(dLewisElem.{v}).1] }

private theorem lewisModelAux_relSet_slRel (w : lewisFrame.{v}.World) :
    (lewisModelAux.{u, v}).relSet slRel.{u} w = {[(ciLewisElem.{v}).1]} := by
  rw [NonStandardModel.relSet_of_ne _ slRel_ne_eqRel]
  ext xs
  simp only [lewisModelAux, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hds, hxs⟩ ↦ hxs.symm.trans hds, fun hxs ↦ ?_⟩
  exact ⟨singleAgtTuple relArgSorts_slRel.{u} ciLewisElem.{v}, singleAgtTuple_toList _ _,
    (singleAgtTuple_toList _ _).trans hxs.symm⟩

private theorem lewisModelAux_relSet_cfRel (w : lewisFrame.{v}.World) :
    (lewisModelAux.{u, v}).relSet cfRel.{u} w = {[(dLewisElem.{v}).1]} := by
  rw [NonStandardModel.relSet_of_ne _ cfRel_ne_eqRel]
  ext xs
  simp only [lewisModelAux, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hds, hxs⟩ ↦ hxs.symm.trans hds, fun hxs ↦ ?_⟩
  exact ⟨singleAgtTuple relArgSorts_cfRel.{u} dLewisElem.{v}, singleAgtTuple_toList _ _,
    (singleAgtTuple_toList _ _).trans hxs.symm⟩

@[simp] theorem lewisModel_relSet_slRel (w : (lewisModel.{u, v}).World) :
    (lewisModel.{u, v}).relSet slRel.{u} w = {[(ciLewisElem.{v}).1]} :=
  lewisModelAux_relSet_slRel w

@[simp] theorem lewisModel_relSet_cfRel (w : (lewisModel.{u, v}).World) :
    (lewisModel.{u, v}).relSet cfRel.{u} w = {[(dLewisElem.{v}).1]} :=
  lewisModelAux_relSet_cfRel w

private theorem lewisModelAux_interpConst_slRel (w : lewisFrame.{v}.World) :
    (lewisModelAux.{u, v}).interpConst lewisConst.{u} w
        ((lewisModelAux.{u, v}).relContext slRel.{u} w) = ciLewisElem.{v} := by
  have hset : ((lewisModelAux.{u, v}).relContext slRel.{u} w).1 = {[(ciLewisElem.{v}).1]} :=
    lewisModelAux_relSet_slRel w
  dsimp only [lewisModelAux]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hset h

private theorem lewisModelAux_interpConst_cfRel (w : lewisFrame.{v}.World) :
    (lewisModelAux.{u, v}).interpConst lewisConst.{u} w
        ((lewisModelAux.{u, v}).relContext cfRel.{u} w) = dLewisElem.{v} := by
  have hset : ((lewisModelAux.{u, v}).relContext cfRel.{u} w).1 ≠ {[(ciLewisElem.{v}).1]} := by
    change (lewisModelAux.{u, v}).relSet cfRel.{u} w ≠ {[(ciLewisElem.{v}).1]}
    rw [lewisModelAux_relSet_cfRel]
    intro heq
    have hmem : [(dLewisElem.{v}).1] ∈ ({[(ciLewisElem.{v}).1]} : Set (List lewisFrame.Domain)) :=
      heq ▸ Set.mem_singleton _
    exact ciLewisElem_val_ne_dLewisElem_val (List.cons.inj hmem).1.symm
  dsimp only [lewisModelAux]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hset

@[simp] theorem lewisModel_interpConst_slRel (w : (lewisModel.{u, v}).World) :
    (lewisModel.{u, v}).interpConst lewisConst.{u} w ((lewisModel.{u, v}).relContext slRel.{u} w) =
      ciLewisElem.{v} :=
  lewisModelAux_interpConst_slRel w

@[simp] theorem lewisModel_interpConst_cfRel (w : (lewisModel.{u, v}).World) :
    (lewisModel.{u, v}).interpConst lewisConst.{u} w ((lewisModel.{u, v}).relContext cfRel.{u} w) =
      dLewisElem.{v} :=
  lewisModelAux_interpConst_cfRel w

private theorem lewisModelAux_denotation_ne (w : lewisFrame.{v}.World)
    (v : Valuation lewisFrame.{v} lewisSignature.{u}) :
    (lewisModelAux.{u, v}).interpConst lewisConst.{u} w
          ((lewisModelAux.{u, v}).relContext slRel.{u} w) ≠
        (lewisModelAux.{u, v}).interpConst lewisConst.{u} w
          ((lewisModelAux.{u, v}).relContext cfRel.{u} w) ∧
      (lewisModelAux.{u, v}).Satisfies w v slLewisFormula.{u} ∧
      (lewisModelAux.{u, v}).Satisfies w v cfLewisFormula.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lewisModelAux_interpConst_slRel, lewisModelAux_interpConst_cfRel]
    exact ciLewisElem_ne_dLewisElem
  · rw [slLewisFormula, NonStandardModel.satisfies_unaryRel, NonStandardModel.evalTerm_const,
      Frame.Elem.val_castSort, lewisModelAux_interpConst_slRel, lewisModelAux_relSet_slRel]
    exact Set.mem_singleton _
  · rw [cfLewisFormula, NonStandardModel.satisfies_unaryRel, NonStandardModel.evalTerm_const,
      Frame.Elem.val_castSort, lewisModelAux_interpConst_cfRel, lewisModelAux_relSet_cfRel]
    exact Set.mem_singleton _

/-- In `lewisModel`, the denotation $J(\mathit{lewis}, w, J(\mathit{SL}, w))$ (C. I. Lewis) differs
from $J(\mathit{lewis}, w, J(\mathit{CF}, w))$ (D. Lewis), while both $\mathit{SL}(\mathit{lewis})$
and $\mathit{CF}(\mathit{lewis})$ are satisfied at $w$. -/
theorem lewisModel_denotation_ne (w : (lewisModel.{u, v}).World)
    (v : Valuation (lewisModel.{u, v}).toFrame lewisSignature.{u}) :
    (lewisModel.{u, v}).interpConst lewisConst.{u} w ((lewisModel.{u, v}).relContext slRel.{u} w) ≠
        (lewisModel.{u, v}).interpConst lewisConst.{u} w
          ((lewisModel.{u, v}).relContext cfRel.{u} w) ∧
      (lewisModel.{u, v}).Satisfies w v slLewisFormula.{u} ∧
      (lewisModel.{u, v}).Satisfies w v cfLewisFormula.{u} :=
  lewisModelAux_denotation_ne w v

private abbrev lewisNonMemberModelAux : NonStandardModel.{u, v} lewisSignature.{u} where
  toFrame := lewisFrame.{v}
  interpConst _ _ _ := dLewisElem.{v}
  interpFunc f := nomatch f.down
  interpRel P _ :=
    match P.1.down with
    | .eq => ∅
    | .sl => { ds | ds.toList = [(ciLewisElem.{v}).1] }
    | .cf => { ds | ds.toList = [(dLewisElem.{v}).1] }

/-- Variant non-standard model for `lewisSignature` in which $J(\mathit{SL}, w) = \{\text{C. I.
Lewis}\}$ as before, but $J(\mathit{lewis}, w, J(\mathit{SL}, w))$ is assigned D. Lewis, so that
$J(\mathit{lewis}, w, J(\mathit{SL}, w)) \notin J(\mathit{SL}, w)$. -/
@[expose]
def lewisNonMemberModel : NonStandardModel.{u, v} lewisSignature.{u} where
  toFrame := lewisFrame.{v}
  interpConst _ _ _ := dLewisElem.{v}
  interpFunc f := nomatch f.down
  interpRel P _ :=
    match P.1.down with
    | .eq => ∅
    | .sl => { ds | ds.toList = [(ciLewisElem.{v}).1] }
    | .cf => { ds | ds.toList = [(dLewisElem.{v}).1] }

private theorem lewisNonMemberModelAux_relSet_slRel (w : lewisFrame.{v}.World) :
    (lewisNonMemberModelAux.{u, v}).relSet slRel.{u} w = {[(ciLewisElem.{v}).1]} := by
  rw [NonStandardModel.relSet_of_ne _ slRel_ne_eqRel]
  ext xs
  simp only [lewisNonMemberModelAux, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hds, hxs⟩ ↦ hxs.symm.trans hds, fun hxs ↦ ?_⟩
  exact ⟨singleAgtTuple relArgSorts_slRel.{u} ciLewisElem.{v}, singleAgtTuple_toList _ _,
    (singleAgtTuple_toList _ _).trans hxs.symm⟩

@[simp] theorem lewisNonMemberModel_relSet_slRel (w : (lewisNonMemberModel.{u, v}).World) :
    (lewisNonMemberModel.{u, v}).relSet slRel.{u} w = {[(ciLewisElem.{v}).1]} :=
  lewisNonMemberModelAux_relSet_slRel w

private theorem lewisNonMemberModelAux_not_satisfies_sl (w : lewisFrame.{v}.World)
    (v : Valuation lewisFrame.{v} lewisSignature.{u}) :
    [(lewisNonMemberModelAux.{u, v}.interpConst lewisConst.{u} w
        ((lewisNonMemberModelAux.{u, v}).relContext slRel.{u} w)).1] ∉
        (lewisNonMemberModelAux.{u, v}).relSet slRel.{u} w ∧
      ¬ (lewisNonMemberModelAux.{u, v}).Satisfies w v slLewisFormula.{u} := by
  have hnotmem :
      [(dLewisElem.{v}).1] ∉ (lewisNonMemberModelAux.{u, v}).relSet slRel.{u} w := by
    rw [lewisNonMemberModelAux_relSet_slRel, Set.mem_singleton_iff]
    exact fun h ↦ ciLewisElem_val_ne_dLewisElem_val (List.cons.inj h).1.symm
  refine ⟨hnotmem, ?_⟩
  rw [slLewisFormula, NonStandardModel.satisfies_unaryRel, NonStandardModel.evalTerm_const,
    Frame.Elem.val_castSort]
  exact hnotmem

/-- In `lewisNonMemberModel`, assigning D. Lewis to $J(\mathit{lewis}, w, J(\mathit{SL}, w))$ yields
$J(\mathit{lewis}, w, J(\mathit{SL}, w)) \notin J(\mathit{SL}, w)$ and hence
$N, w \not\models_v \mathit{SL}(\mathit{lewis})$. -/
theorem lewisNonMemberModel_not_satisfies_sl (w : (lewisNonMemberModel.{u, v}).World)
    (v : Valuation (lewisNonMemberModel.{u, v}).toFrame lewisSignature.{u}) :
    [(lewisNonMemberModel.{u, v}.interpConst lewisConst.{u} w
        ((lewisNonMemberModel.{u, v}).relContext slRel.{u} w)).1] ∉
        (lewisNonMemberModel.{u, v}).relSet slRel.{u} w ∧
      ¬ (lewisNonMemberModel.{u, v}).Satisfies w v slLewisFormula.{u} :=
  lewisNonMemberModelAux_not_satisfies_sl w v

/-! ### Invalidity of $x = c \to (P(x) \to P(c))$ in the non-standard semantics -/

private def prop2Alpha : (τ : SortType) → canonicalFrame.{v}.Elem τ
  | .agt => canonicalFrame.ofAgent ⟨true⟩
  | .obj => canonicalFrame.ofObject ⟨true⟩
  | .agtOrObj => (canonicalFrame.ofAgent ⟨true⟩).ofLE (SortType.le_agtOrObj .agt)

private def prop2Beta : (τ : SortType) → canonicalFrame.{v}.Elem τ
  | .agt => canonicalFrame.ofAgent ⟨false⟩
  | .obj => canonicalFrame.ofObject ⟨false⟩
  | .agtOrObj => (canonicalFrame.ofAgent ⟨false⟩).ofLE (SortType.le_agtOrObj .agt)

private theorem prop2Alpha_val_ne_prop2Beta_val (τ : SortType) :
    (prop2Alpha.{v} τ).1 ≠ (prop2Beta.{v} τ).1 := by
  cases τ
  · dsimp only [prop2Alpha, prop2Beta]
    rw [Frame.val_ofAgent canonicalFrame ⟨true⟩, Frame.val_ofAgent canonicalFrame ⟨false⟩]
    intro h
    nomatch ULift.up.inj (Sum.inl.inj h)
  · dsimp only [prop2Alpha, prop2Beta]
    rw [Frame.val_ofObject canonicalFrame ⟨true⟩, Frame.val_ofObject canonicalFrame ⟨false⟩]
    intro h
    nomatch ULift.up.inj (Sum.inr.inj h)
  · dsimp only [prop2Alpha, prop2Beta]
    rw [Frame.Elem.val_ofLE, Frame.Elem.val_ofLE,
      Frame.val_ofAgent canonicalFrame ⟨true⟩, Frame.val_ofAgent canonicalFrame ⟨false⟩]
    intro h
    nomatch ULift.up.inj (Sum.inl.inj h)

private theorem canonicalFrame_diagRelSet_ne_singleton (d : canonicalFrame.{v}.Domain) :
    canonicalFrame.{v}.diagRelSet ≠ {[d]} := by
  intro heq
  have hmem : [d, d] ∈ canonicalFrame.{v}.diagRelSet := Frame.mem_diagRelSet.mpr ⟨d, rfl⟩
  rw [heq, Set.mem_singleton_iff] at hmem
  nomatch (List.cons.inj hmem).2

private noncomputable abbrev counterexampleModel {S : Signature.{u}} (c : S.Const) (P : S.Rel) :
    NonStandardModel.{u, v} S where
  toFrame := canonicalFrame.{v}
  interpConst c' _ X := by
    classical
    exact if hc : c' = c then
      if X.1 = {[(prop2Alpha.{v} (S.constSort c)).1]} then
        (prop2Beta.{v} (S.constSort c)).castSort (congrArg S.constSort hc.symm)
      else
        (prop2Alpha.{v} (S.constSort c)).castSort (congrArg S.constSort hc.symm)
    else prop2Alpha.{v} (S.constSort c')
  interpFunc f _ _ _ := prop2Alpha.{v} (S.funcRetSort f)
  interpRel Q _ := by
    classical
    exact if Q.1 = P then { ds | ds.toList = [(prop2Alpha.{v} (S.constSort c)).1] } else ∅

private theorem counterexampleModel_relSet_target {S : Signature.{u}} (c : S.Const) {P : S.Rel}
    (hP : S.relArgSorts P = [.agtOrObj]) (w : canonicalFrame.{v}.World) :
    (counterexampleModel.{u, v} c P).relSet P w = {[(prop2Alpha.{v} (S.constSort c)).1]} := by
  classical
  have hPne : P ≠ S.eqRel := S.ne_eqRel_of_relArgSorts_eq_singleton hP
  rw [NonStandardModel.relSet_of_ne _ hPne]
  ext xs
  simp only [counterexampleModel, ↓reduceIte, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hds, hxs⟩ ↦ hxs.symm.trans hds, fun hxs ↦ ?_⟩
  have hlen : (S.relArgSorts P).length = 1 := by simp [hP]
  let ds₀ : canonicalFrame.{v}.Tuple (S.relArgSorts P) := fun i ↦
    (prop2Alpha.{v} (S.constSort c)).ofLE (by
      have hi : (i : ℕ) = 0 := by
        have hi' := i.2
        simp only [hP, List.length_cons, List.length_nil] at hi'
        omega
      simp [hP, hi])
  have hds₀ : ds₀.toList = [(prop2Alpha.{v} (S.constSort c)).1] := by
    rw [Frame.Tuple.toList_def, ns_list_ofFn_len_one hlen]
    simp [ds₀]
  exact ⟨ds₀, hds₀, hds₀.trans hxs.symm⟩

private theorem counterexampleModel_interpConst_diag {S : Signature.{u}} (c : S.Const) (P : S.Rel)
    (w : canonicalFrame.{v}.World) :
    ((counterexampleModel.{u, v} c P).interpConst c w
        (counterexampleModel.{u, v} c P).toFrame.diagRelExtension).1 =
      (prop2Alpha.{v} (S.constSort c)).1 := by
  have hne :
      canonicalFrame.{v}.diagRelExtension.1 ≠ {[(prop2Alpha.{v} (S.constSort c)).1]} := by
    rw [Frame.val_diagRelExtension]
    exact canonicalFrame_diagRelSet_ne_singleton _
  dsimp only [counterexampleModel]
  simp only [↓reduceDIte]
  have hite :
      (if canonicalFrame.{v}.diagRelExtension.1 = {[(prop2Alpha.{v} (S.constSort c)).1]} then
        (prop2Beta.{v} (S.constSort c)).castSort rfl
      else
        (prop2Alpha.{v} (S.constSort c)).castSort rfl) =
        (prop2Alpha.{v} (S.constSort c)).castSort rfl :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hne
  exact (congrArg Subtype.val hite).trans (Frame.Elem.val_castSort rfl _)

private theorem counterexampleModel_interpConst_relContext {S : Signature.{u}} (c : S.Const)
    {P : S.Rel} (hP : S.relArgSorts P = [.agtOrObj]) (w : canonicalFrame.{v}.World) :
    ((counterexampleModel.{u, v} c P).interpConst c w
        ((counterexampleModel.{u, v} c P).relContext P w)).1 =
      (prop2Beta.{v} (S.constSort c)).1 := by
  have heq : ((counterexampleModel.{u, v} c P).relContext P w).1 =
      {[(prop2Alpha.{v} (S.constSort c)).1]} :=
    counterexampleModel_relSet_target c hP w
  dsimp only [counterexampleModel]
  simp only [↓reduceDIte]
  have hite :
      (if ((counterexampleModel.{u, v} c P).relContext P w).1 =
          {[(prop2Alpha.{v} (S.constSort c)).1]} then
        (prop2Beta.{v} (S.constSort c)).castSort rfl
      else
        (prop2Alpha.{v} (S.constSort c)).castSort rfl) =
        (prop2Beta.{v} (S.constSort c)).castSort rfl :=
    ite_eq_left_iff.mpr fun h ↦ absurd heq h
  exact (congrArg Subtype.val hite).trans (Frame.Elem.val_castSort rfl _)

namespace Formula

/-- Whenever $\mathtt{t}(x) = \mathtt{t}(c)$ and $\mathtt{t}(P) = \langle \mathtt{agt\_or\_obj}
\rangle$, the formula $x = c \to (P(x) \to P(c))$ is not valid in the non-standard semantics:
a non-standard model can interpret $c$ as $\alpha = v(x)$ in the diagonal equality context
$J(=, w)$ and as $\beta \neq \alpha$ in the unary predicate context $J(P, w) = \{[\alpha]\}$. -/
theorem not_isNonStandardValid_eqImpRelImpRel {S : Signature.{u}} {x : S.Var} {c : S.Const}
    (hxc : S.varSort x = S.constSort c) {P : S.Rel} (hP : S.relArgSorts P = [.agtOrObj]) :
    ¬ Formula.IsNonStandardValid.{u, v} (Formula.eqImpRelImpRel x c P hP) := by
  intro hvalid
  let N := counterexampleModel.{u, v} c P
  let w : canonicalFrame.{v}.World := ⟨false⟩
  let α : canonicalFrame.{v}.Elem (S.constSort c) := prop2Alpha.{v} (S.constSort c)
  let β : canonicalFrame.{v}.Elem (S.constSort c) := prop2Beta.{v} (S.constSort c)
  let v₀ : Valuation N.toFrame S := ⟨fun z ↦ prop2Alpha.{v} (S.varSort z)⟩
  let v : Valuation N.toFrame S := v₀.update x (α.castSort hxc.symm)
  have hrelP : N.relSet P w = {[α.1]} := counterexampleModel_relSet_target c hP w
  have hc_diag : (N.interpConst c w N.toFrame.diagRelExtension).1 = α.1 :=
    counterexampleModel_interpConst_diag c P w
  have hc_relP : (N.interpConst c w (N.relContext P w)).1 = β.1 :=
    counterexampleModel_interpConst_relContext c hP w
  have hsat := hvalid N w v
  rw [Formula.eqImpRelImpRel_def] at hsat
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_eqTerm,
    NonStandardModel.satisfies_unaryRel, NonStandardModel.evalTerm_var,
    NonStandardModel.evalTerm_const, Frame.Elem.val_castSort] at hsat
  have hvx : (v x).1 = α.1 := by
    dsimp only [v]
    rw [Valuation.update_same, Frame.Elem.val_castSort]
  have heq_xc : (v x).1 = (N.interpConst c w N.toFrame.diagRelExtension).1 :=
    hvx.trans hc_diag.symm
  have hPx : [(v x).1] ∈ N.relSet P w := by
    rw [hvx, hrelP]
    exact Set.mem_singleton _
  have hPc : [(N.interpConst c w (N.relContext P w)).1] ∈ N.relSet P w := hsat heq_xc hPx
  have hβmem : [β.1] ∈ ({[α.1]} : Set (List canonicalFrame.{v}.Domain)) := by
    rwa [hc_relP, hrelP] at hPc
  rw [Set.mem_singleton_iff] at hβmem
  exact prop2Alpha_val_ne_prop2Beta_val (S.constSort c) (List.cons.inj hβmem).1.symm

end Formula

namespace NonStandardModel

/-- Whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$, the atomic equality $x = c$ is false at every
world and valuation of every non-standard model because $D_{\mathtt{t}(x)}$ and $D_{\mathtt{t}(c)}$
are disjoint. -/
theorem not_satisfies_eqTerm_var_const_of_varSort_ne {S : Signature.{u}}
    (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    {x : S.Var} {c : S.Const} (hne : S.varSort x ≠ S.constSort c) :
    ¬ N.Satisfies w v (Formula.eqTerm (Term.var x) (Term.const c)) := by
  simp only [satisfies_eqTerm, evalTerm_var, evalTerm_const, Frame.Elem.val_castSort]
  exact Frame.Elem.val_ne_of_isBase_of_ne (S.varSort_isBase x) (S.constSort_isBase c) hne
    (v x) (N.interpConst c w N.toFrame.diagRelExtension)

end NonStandardModel

namespace Formula

/-- Sharpness of the sort-matching hypothesis $\mathtt{t}(x) = \mathtt{t}(c)$: when
$\mathtt{t}(x) \neq \mathtt{t}(c)$, the antecedent $x = c$ is refuted in every non-standard model,
so $x = c \to (P(x) \to P(c))$ is vacuously valid in the non-standard semantics. -/
theorem isNonStandardValid_eqImpRelImpRel_of_varSort_ne {S : Signature.{u}} {x : S.Var}
    {c : S.Const} (hne : S.varSort x ≠ S.constSort c) {P : S.Rel}
    (hP : S.relArgSorts P = [.agtOrObj]) :
    Formula.IsNonStandardValid.{u, v} (Formula.eqImpRelImpRel x c P hP) := by
  intro N w v
  rw [Formula.eqImpRelImpRel_def, NonStandardModel.satisfies_imp]
  intro heq
  exact False.elim (N.not_satisfies_eqTerm_var_const_of_varSort_ne w v hne heq)

end Formula

/-! ### Variable-for-variable substitution lemmas in non-standard models -/

namespace NonStandardModel

section Substitution

variable {S : Signature.{u}}

/-- Non-standard term substitution lemma: for matching variable sorts $\mathtt{t}(x) =
\mathtt{t}(y)$, $\llbracket t(y/x) \rrbracket^{J, v}_{w, X} =
\llbracket t \rrbracket^{J, v[x \mapsto v(y)]}_{w, X}$ across all worlds $w$, relation extensions
$X$, and valuations $v$. -/
theorem evalTerm_substVar (N : NonStandardModel.{u, v} S) (w : N.World)
    (X : N.toFrame.RelExtension) (v : Valuation N.toFrame S) (t : Term S)
    {x y : S.Var} (hxy : S.varSort x = S.varSort y) :
    (N.evalTerm w X v (t.substVar x y hxy)).1 = (N.evalTerm w X (v.substVar x y hxy) t).1 := by
  induction t using Term.induction_on with
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      rw [N.evalTerm_val_congr w X v (Term.substVar_var_same z y hxy)]
      simp
    · rw [N.evalTerm_val_congr w X v (Term.substVar_var_of_ne hzx hxy)]
      simp [hzx]
  | const c =>
    rw [N.evalTerm_val_congr w X v (Term.substVar_const c x y hxy)]
    simp
  | app f args hargs ih =>
    rw [N.evalTerm_val_congr w X v (Term.substVar_app f args hargs x y hxy)]
    simp only [evalTerm_app, Frame.Elem.val_castSort]
    congr 2
    exact Frame.Tuple.ext fun i ↦ Frame.Elem.ext (by simp [ih i])

/-- Non-standard formula substitution lemma: for matching variable sorts $\mathtt{t}(x) =
\mathtt{t}(y)$ with $y$ not bound in $\varphi$,
$N, w \models_v \varphi(y/x) \iff N, w \models_{v[x \mapsto v(y)]} \varphi$. -/
theorem satisfies_substVar (N : NonStandardModel.{u, v} S) (w : N.World)
    (v : Valuation N.toFrame S) {φ : Formula S} {x y : S.Var}
    (hxy : S.varSort x = S.varSort y) (hby : y ∉ φ.boundVars) :
    N.Satisfies w v (φ.substVar x y hxy) ↔ N.Satisfies w (v.substVar x y hxy) φ := by
  induction φ using Formula.induction_on generalizing w v with
  | rel P args hargs =>
    simp only [Formula.substVar_rel, satisfies_rel]
    have hfn :
        (fun i ↦ (N.evalTerm w (N.relContext P w) v ((args i).substVar x y hxy)).1) =
          (fun i ↦ (N.evalTerm w (N.relContext P w) (v.substVar x y hxy) (args i)).1) :=
      funext fun i ↦ N.evalTerm_substVar w (N.relContext P w) v (args i) hxy
    rw [hfn]
  | neg ψ ih =>
    simp only [Formula.boundVars_neg] at hby
    simp only [Formula.substVar_neg, satisfies_neg, ih w v hby]
  | conj ψ γ ih₁ ih₂ =>
    simp only [Formula.mem_boundVars_conj, not_or] at hby
    simp only [Formula.substVar_conj, satisfies_conj, ih₁ w v hby.1, ih₂ w v hby.2]
  | knows s hs ψ ih =>
    simp only [Formula.boundVars_knows] at hby
    simp only [Formula.substVar_knows, satisfies_knows]
    have hagt :
        N.toFrame.toAgent
            ((N.evalTerm w N.toFrame.emptyRelExtension v (s.substVar x y hxy)).castSort
              ((Term.sort_substVar s x y hxy).trans hs)) =
          N.toFrame.toAgent
            ((N.evalTerm w N.toFrame.emptyRelExtension (v.substVar x y hxy) s).castSort hs) :=
      Frame.toAgent_eq_of_val_eq
        (by simp [N.evalTerm_substVar w N.toFrame.emptyRelExtension v s hxy])
    rw [hagt]
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ih w' v hby
  | all z ψ ih =>
    simp only [Formula.mem_boundVars_all, not_or] at hby
    by_cases hzx : z = x
    · subst hzx
      simp [Valuation.substVar_def]
    · simp only [Formula.substVar_all_of_ne hzx, satisfies_all]
      refine forall_congr' fun dz ↦ ?_
      rw [ih w (v.update z dz) hby.2, v.update_substVar_comm hxy hzx (Ne.symm hby.1) dz]

end Substitution

end NonStandardModel

/-! ### Non-standard soundness of $\mathsf{H}\mathbf{K}$ and cross-sort $\exists\mathsf{Id}$ -/

namespace Formula

section AxiomSoundness

variable {S : Signature.{u}}

/-- Every propositional tautology is valid in the non-standard semantics. -/
theorem isNonStandardValid_of_isPropTautology {φ : Formula S} (h : φ.IsPropTautology) :
    Formula.IsNonStandardValid.{u, v} φ :=
  fun N w v ↦ N.satisfies_of_isPropTautology w v h

/-- Universal elimination $\mathsf{UE}$ ($\forall x \, \varphi \to \varphi(y/x)$) is valid in the
non-standard semantics when $\mathtt{t}(x) = \mathtt{t}(y)$ and $y \notin \mathrm{BV}(\varphi)$. -/
theorem isNonStandardValid_ue (x y : S.Var) (φ : Formula S) (hsort : S.varSort x = S.varSort y)
    (hbound : y ∉ φ.boundVars) :
    Formula.IsNonStandardValid.{u, v} ((Formula.all x φ).imp (φ.substVar x y hsort)) := by
  intro N w v
  rw [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_all,
    N.satisfies_substVar w v hsort hbound, Valuation.substVar_def]
  intro hall
  exact hall ((v y).castSort hsort.symm)

/-- Reflexivity of equality $\mathsf{Id}$ ($t = t$) is valid in the non-standard semantics. -/
theorem isNonStandardValid_idAx (t : Term S) :
    Formula.IsNonStandardValid.{u, v} (Formula.eqTerm t t) := by
  intro N w v
  simp

/-- Variable-restricted predicate substitution $\mathsf{PS}$
($x = y \to (\varphi(x/z) \to \varphi(y/z))$) is valid in the non-standard semantics when
$\mathtt{t}(z) = \mathtt{t}(x) = \mathtt{t}(y)$ and $x, y \notin \mathrm{BV}(\varphi)$. -/
theorem isNonStandardValid_ps (x y z : S.Var) (φ : Formula S) (hzx : S.varSort z = S.varSort x)
    (hzy : S.varSort z = S.varSort y) (hbx : x ∉ φ.boundVars) (hby : y ∉ φ.boundVars) :
    Formula.IsNonStandardValid.{u, v}
      ((Formula.eqTerm (Term.var x) (Term.var y)).imp
        ((φ.substVar z x hzx).imp (φ.substVar z y hzy))) := by
  intro N w v
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_eqTerm,
    NonStandardModel.evalTerm_var, Frame.Elem.val_castSort]
  intro hxy hφx
  rw [N.satisfies_substVar w v hzy hby, ← v.substVar_eq_of_val_eq hzx hzy hxy]
  exact (N.satisfies_substVar w v hzx hbx).mp hφx

/-- Existential identity $\exists\mathsf{Id}$ ($c = c \to \exists x (x = c)$) is valid in the
non-standard semantics when $\mathtt{t}(x) = \mathtt{t}(c)$, witnessed by
$d = J(c, w, J(=, w)) \in D_{\mathtt{t}(c)}$. -/
theorem isNonStandardValid_eid (x : S.Var) (c : S.Const) (hsort : S.varSort x = S.constSort c) :
    Formula.IsNonStandardValid.{u, v}
      ((Formula.eqTerm (Term.const c) (Term.const c)).imp
        (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  intro N w v
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_eqTerm,
    NonStandardModel.satisfies_ex, NonStandardModel.evalTerm_var,
    NonStandardModel.evalTerm_const, Frame.Elem.val_castSort]
  exact fun _ ↦ ⟨(N.interpConst c w N.toFrame.diagRelExtension).castSort hsort.symm, by simp⟩

/-- Domain disjointness $\mathsf{DD}$ ($x \neq y$ when $\mathtt{t}(x) \neq \mathtt{t}(y)$) is valid
in the non-standard semantics. -/
theorem isNonStandardValid_dd (x y : S.Var) (hsort : S.varSort x ≠ S.varSort y) :
    Formula.IsNonStandardValid.{u, v} (Formula.neTerm (Term.var x) (Term.var y)) := by
  intro N w v
  simp only [NonStandardModel.satisfies_neTerm, NonStandardModel.evalTerm_var,
    Frame.Elem.val_castSort]
  exact Frame.Elem.val_ne_of_isBase_of_ne (S.varSort_isBase x) (S.varSort_isBase y) hsort
    (v x) (v y)

/-- Epistemic distribution $\mathsf{K}$ ($K_t(\varphi \to \psi) \to (K_t \varphi \to K_t \psi)$) is
valid in the non-standard semantics because $K_t$ evaluates $t$ at the fixed context $\emptyset$. -/
theorem isNonStandardValid_axK (t : Term S) (ht : t.sort = .agt) (φ ψ : Formula S) :
    Formula.IsNonStandardValid.{u, v}
      ((Formula.knows t ht (φ.imp ψ)).imp ((Formula.knows t ht φ).imp (Formula.knows t ht ψ))) := by
  intro N w v
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_knows]
  exact fun h1 h2 w' hw' ↦ h1 w' hw' (h2 w' hw')

/-- Barcan formula $\mathsf{BF}$ ($\forall x \, K_t \varphi \to K_t \forall x \, \varphi$ for
$x \notin \mathrm{Vars}(t)$) is valid in the non-standard semantics. -/
theorem isNonStandardValid_barcan (x : S.Var) (t : Term S) (ht : t.sort = .agt) (φ : Formula S)
    (hx : x ∉ t.vars) :
    Formula.IsNonStandardValid.{u, v}
      ((Formula.all x (Formula.knows t ht φ)).imp (Formula.knows t ht (Formula.all x φ))) := by
  intro N w v
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_all,
    NonStandardModel.satisfies_knows]
  intro hall w' hw' d
  have hteq :
      N.toFrame.toAgent
          ((N.evalTerm w N.toFrame.emptyRelExtension (v.update x d) t).castSort ht) =
        N.toFrame.toAgent
          ((N.evalTerm w N.toFrame.emptyRelExtension v t).castSort ht) := by
    rw [N.evalTerm_update_of_not_mem_vars w N.toFrame.emptyRelExtension v d hx]
  exact hall d w' (hteq.symm ▸ hw')

/-- Knowledge of non-identity $\mathsf{KNI}$ ($x \neq y \to K_t (x \neq y)$) is valid in the
non-standard semantics because variable valuations are world-independent. -/
theorem isNonStandardValid_kni (x y : S.Var) (t : Term S) (ht : t.sort = .agt) :
    Formula.IsNonStandardValid.{u, v}
      ((Formula.neTerm (Term.var x) (Term.var y)).imp
        (Formula.knows t ht (Formula.neTerm (Term.var x) (Term.var y)))) := by
  intro N w v
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_knows,
    NonStandardModel.satisfies_neTerm, NonStandardModel.evalTerm_var, Frame.Elem.val_castSort]
  exact fun hne _ _ ↦ hne

/-- Non-standard validity is preserved under modus ponens $\mathsf{MP}$. -/
theorem IsNonStandardValid.mp {φ ψ : Formula S} (hφ : Formula.IsNonStandardValid.{u, v} φ)
    (himp : Formula.IsNonStandardValid.{u, v} (φ.imp ψ)) :
    Formula.IsNonStandardValid.{u, v} ψ :=
  fun N w v ↦ (NonStandardModel.satisfies_imp N w v φ ψ).mp (himp N w v) (hφ N w v)

/-- Non-standard validity is preserved under epistemic necessitation $\mathsf{KG}$. -/
theorem IsNonStandardValid.kg {φ : Formula S} (t : Term S) (ht : t.sort = .agt)
    (hφ : Formula.IsNonStandardValid.{u, v} φ) :
    Formula.IsNonStandardValid.{u, v} (Formula.knows t ht φ) := by
  intro N w v
  rw [NonStandardModel.satisfies_knows]
  exact fun w' _ ↦ hφ N w' v

/-- Non-standard validity is preserved under universal generalization $\mathsf{UG}$ when
$x \notin \mathrm{FV}(\varphi)$. -/
theorem IsNonStandardValid.ug {φ ψ : Formula S} (x : S.Var) (hx : x ∉ φ.freeVars)
    (h : Formula.IsNonStandardValid.{u, v} (φ.imp ψ)) :
    Formula.IsNonStandardValid.{u, v} (φ.imp (Formula.all x ψ)) := by
  intro N w v
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_all]
  intro hφ d
  have hφ' := (N.satisfies_update_of_not_mem_freeVars w v d hx).mpr hφ
  exact (NonStandardModel.satisfies_imp N w (v.update x d) φ ψ).mp (h N w (v.update x d)) hφ'

end AxiomSoundness

end Formula

/-- Soundness of the Hilbert-style system $\mathsf{H}\mathbf{K}$ with respect to the non-standard
semantics: every provable formula is valid over all non-standard models, worlds, and valuations. -/
theorem Provable.isNonStandardValid {S : Signature.{u}} {φ : Formula S} (h : Provable φ) :
    Formula.IsNonStandardValid.{u, v} φ := by
  induction h with
  | taut h => exact Formula.isNonStandardValid_of_isPropTautology h
  | ue x y φ hsort hbound => exact Formula.isNonStandardValid_ue x y φ hsort hbound
  | idAx t => exact Formula.isNonStandardValid_idAx t
  | ps x y z φ hzx hzy hbx hby => exact Formula.isNonStandardValid_ps x y z φ hzx hzy hbx hby
  | eid x c hsort => exact Formula.isNonStandardValid_eid x c hsort
  | dd x y hsort => exact Formula.isNonStandardValid_dd x y hsort
  | axK t ht φ ψ => exact Formula.isNonStandardValid_axK t ht φ ψ
  | barcan x t ht φ hx => exact Formula.isNonStandardValid_barcan x t ht φ hx
  | kni x y t ht => exact Formula.isNonStandardValid_kni x y t ht
  | mp _ _ ihφ ihimp => exact ihφ.mp ihimp
  | kg t ht _ ihφ => exact ihφ.kg t ht
  | ug x hx _ ih => exact ih.ug x hx

/-- In every non-standard model $N$, at every world $w$ and valuation $v$, the cross-sort
existential identity formula $c = c \to \exists x (x = c)$ is false whenever
$\mathtt{t}(x) \neq \mathtt{t}(c)$, because $J(c, w, J(=, w)) \in D_{\mathtt{t}(c)}$ is disjoint
from $D_{\mathtt{t}(x)}$. -/
theorem NonStandardModel.not_satisfies_eid_of_varSort_ne {S : Signature.{u}}
    (N : NonStandardModel.{u, v} S) (w : N.World) (v : Valuation N.toFrame S)
    {x : S.Var} {c : S.Const} (hne : S.varSort x ≠ S.constSort c) :
    ¬ N.Satisfies w v ((Formula.eqTerm (Term.const c) (Term.const c)).imp
      (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  simp only [NonStandardModel.satisfies_imp, NonStandardModel.satisfies_eqTerm,
    NonStandardModel.satisfies_ex, NonStandardModel.evalTerm_var,
    NonStandardModel.evalTerm_const, Frame.Elem.val_castSort, Valuation.update_same,
    forall_true_left, not_exists]
  intro d hd
  exact Frame.Elem.val_ne_of_isBase_of_ne (S.varSort_isBase x) (S.constSort_isBase c) hne
    d (N.interpConst c w N.toFrame.diagRelExtension) hd

/-- Whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$, the unrestricted $\exists\mathsf{Id}$ instance
$c = c \to \exists x (x = c)$ is not valid in the non-standard semantics. -/
theorem not_isNonStandardValid_eid_of_varSort_ne {S : Signature.{u}} {x : S.Var} {c : S.Const}
    (hne : S.varSort x ≠ S.constSort c) :
    ¬ Formula.IsNonStandardValid.{u, v} ((Formula.eqTerm (Term.const c) (Term.const c)).imp
      (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  intro hval
  let N := canonicalNonStandardModel.{u, v} S
  obtain ⟨w⟩ := N.nonempty_world
  obtain ⟨v⟩ := (inferInstance : Nonempty (Valuation N.toFrame S))
  exact N.not_satisfies_eid_of_varSort_ne w v hne (hval N w v)

/-- Concrete inhabited refutation witness on `canonicalSignature` in the non-standard semantics:
there exist a variable $x$ and a constant $c$ of mismatching base sorts for which
$c = c \to \exists x (x = c)$ is well-typed and invalid in the non-standard semantics. -/
theorem exists_canonical_nonStandard_eid_counterexample :
    ∃ (x : canonicalSignature.{u}.Var) (c : canonicalSignature.{u}.Const),
      canonicalSignature.{u}.varSort x ≠ canonicalSignature.{u}.constSort c ∧
      ¬ Formula.IsNonStandardValid.{u, v} ((Formula.eqTerm (Term.const c) (Term.const c)).imp
        (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  obtain ⟨_, c, _, _, _, _⟩ := exists_canonical_witness.{u}
  obtain ⟨x, hne⟩ := canonicalSignature.{u}.exists_var_varSort_ne_constSort c
  exact ⟨x, c, hne, not_isNonStandardValid_eid_of_varSort_ne hne⟩

/-! ### Unprovability and semantic incompleteness of $\mathsf{H}\mathbf{K}$ -/

/-- Whenever $\mathtt{t}(x) = \mathtt{t}(c)$ and $\mathtt{t}(P) = \langle \mathtt{agt\_or\_obj}
\rangle$, the formula $x = c \to (P(x) \to P(c))$ is not provable in $\mathsf{H}\mathbf{K}$. -/
theorem not_provable_eqImpRelImpRel {S : Signature.{u}} {x : S.Var} {c : S.Const}
    (hxc : S.varSort x = S.constSort c) {P : S.Rel} (hP : S.relArgSorts P = [.agtOrObj]) :
    ¬ Provable (Formula.eqImpRelImpRel x c P hP) :=
  fun hprov ↦
    Formula.not_isNonStandardValid_eqImpRelImpRel.{u, 0} hxc hP (hprov.isNonStandardValid.{u, 0})

/-- Semantic incompleteness of $\mathsf{H}\mathbf{K}$ with respect to TML-semantics: in every
signature universe `u` and model universe `v`, there exist a two-sorted signature $S$ and a formula
$\varphi$ over $S$ that is valid in TML-semantics yet not provable in $\mathsf{H}\mathbf{K}$. -/
theorem exists_isValid_and_not_provable :
    ∃ (S : Signature.{u}) (φ : Formula S), Formula.IsValid.{u, v} φ ∧ ¬ Provable φ := by
  obtain ⟨x, c, P, hx, hc, hP⟩ := exists_canonical_witness.{u}
  exact ⟨canonicalSignature.{u}, Formula.eqImpRelImpRel x c P hP,
    Formula.isValid_eqImpRelImpRel x c P hP,
    not_provable_eqImpRelImpRel (hx.trans hc.symm) hP⟩

/-- Signature-parametric semantic incompleteness of $\mathsf{H}\mathbf{K}$: over any signature $S$
equipped with a constant $c$ and a unary relation symbol $P$ of argument sort
$\langle \mathtt{agt\_or\_obj} \rangle$, there exists a formula $\varphi$ over $S$ that is valid in
TML-semantics yet not provable in $\mathsf{H}\mathbf{K}$. -/
theorem exists_isValid_and_not_provable_of_const_rel {S : Signature.{u}} (c : S.Const)
    {P : S.Rel} (hP : S.relArgSorts P = [.agtOrObj]) :
    ∃ φ : Formula S, Formula.IsValid.{u, v} φ ∧ ¬ Provable φ := by
  obtain ⟨x, hxc⟩ := S.exists_var_varSort_eq_constSort c
  exact ⟨Formula.eqImpRelImpRel x c P hP,
    Formula.isValid_eqImpRelImpRel x c P hP,
    not_provable_eqImpRelImpRel hxc hP⟩

/-- Explicit refutation of equivalence between TML validity and $\mathsf{H}\mathbf{K}$ provability
across signatures. -/
theorem not_forall_isValid_iff_provable :
    ¬ ∀ (S : Signature.{u}) (φ : Formula S), Formula.IsValid.{u, v} φ ↔ Provable φ := by
  intro hall
  obtain ⟨S, φ, hval, hnprov⟩ := exists_isValid_and_not_provable.{u, v}
  exact hnprov ((hall S φ).mp hval)

/-- Explicit refutation of equivalence between TML validity and $\mathsf{H}\mathbf{K}$ provability
over any signature containing a constant $c$ and a unary relation symbol $P$ of argument sort
$\langle \mathtt{agt\_or\_obj} \rangle$. -/
theorem not_forall_isValid_iff_provable_of_const_rel {S : Signature.{u}} (c : S.Const)
    {P : S.Rel} (hP : S.relArgSorts P = [.agtOrObj]) :
    ¬ ∀ φ : Formula S, Formula.IsValid.{u, v} φ ↔ Provable φ := by
  intro hall
  obtain ⟨φ, hval, hnprov⟩ := exists_isValid_and_not_provable_of_const_rel.{u, v} c hP
  exact hnprov ((hall φ).mp hval)

end Papers.arxiv_2501_00486

end
