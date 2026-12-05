module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00489.SyntaxSemantics

/-!
# Many-Valued Modal Logic: Intuitionistic Embedding

Many-valued intuitionistic logic `mvIL`, G\"odel-style necessity translations into `mv-S4`,
semantic faithfulness, finite-countermodel equivalence, locality for monotonic principal
connectives, and canonical three-valued benchmarks for Karniel and Kaminski's many-valued modal
logics, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.LabelledPropFormula`,
  `Papers.arxiv_2501_00489.PropSequent`,
  `Papers.arxiv_2501_00489.PropSequent.toSequent`: labelled propositional formulas, finite
  propositional sequents, and canonical embedding into modal sequents.
- `Papers.arxiv_2501_00489.IntuitionisticModel`,
  `Papers.arxiv_2501_00489.IntuitionisticModel.eval`,
  `Papers.arxiv_2501_00489.IntuitionisticModel.eval_mono`,
  `Papers.arxiv_2501_00489.IntuitionisticEntails`: preordered monotonic Kripke models,
  recursive intuitionistic valuation, hereditary monotonicity, and semantic entailment.
- `Papers.arxiv_2501_00489.PropFormula.boxTranslate`,
  `Papers.arxiv_2501_00489.inducedIntuitionisticModel`,
  `Papers.arxiv_2501_00489.inducedIntuitionisticModel_eval_eq_boxTranslate`,
  `Papers.arxiv_2501_00489.intuitionisticEntails_iff_semanticallyEntailsIn_mvs4`,
  `Papers.arxiv_2501_00489.exists_finite_intuitionistic_countermodel_iff`: G\"odel box
  translation, induced intuitionistic model, semantic faithfulness in `mv-S4`, and finite
  countermodel equivalence.
- `Papers.arxiv_2501_00489.PropSignature.IsMonotoneConn`,
  `Papers.arxiv_2501_00489.IntuitionisticModel.eval_conn_eq_of_isMonotoneConn`,
  `Papers.arxiv_2501_00489.PropFormula.boxTranslateMod`,
  `Papers.arxiv_2501_00489.intuitionisticEntails_iff_semanticallyEntailsIn_mvs4_mod`: locality
  for monotonic principal connectives and optimized translation omitting unnecessary boxes.

## Source correspondence

- Section 7: propositional language of `mvIL`, `mvIL`-interpretations
  and recursive valuation (eq. 38), hereditary monotonicity on formulas, Definition 30 for
  $\varphi^t$, Lemma 31 for
  $\widehat{M}$ and $\widehat{I}(u, \varphi) = I(u, \varphi^t)$, Theorem 32 for semantic
  embedding into `mv-S4`, strong decidability reduction via finite countermodels, and Remark 33
  for monotonic connectives.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uW uW' uV uC uP

section IntuitionisticSequents

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- A labelled modal-free propositional formula $(\varphi, k)$ pairing `φ : PropFormula S P`
with a truth value `k : V`. -/
abbrev LabelledPropFormula (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV) :=
  PropFormula S P × V

namespace LabelledPropFormula

/-- Canonical embedding of a labelled propositional formula into `LabelledFormula S P`. -/
def toLabelledFormula (lf : LabelledPropFormula S P) : LabelledFormula S P :=
  (lf.1.toFormula, lf.2)

@[simp, grind =] theorem toLabelledFormula_mk (φ : PropFormula S P) (k : V) :
    toLabelledFormula (S := S) (P := P) (φ, k) = (φ.toFormula, k) := rfl

theorem toLabelledFormula_injective :
    Function.Injective (toLabelledFormula (S := S) (P := P)) := by
  rintro ⟨φ₁, k₁⟩ ⟨φ₂, k₂⟩ h
  simp only [toLabelledFormula_mk, Prod.mk.injEq, PropFormula.toFormula_inj] at h
  exact Prod.ext h.1 h.2

@[simp] theorem toLabelledFormula_inj {lf₁ lf₂ : LabelledPropFormula S P} :
    lf₁.toLabelledFormula = lf₂.toLabelledFormula ↔ lf₁ = lf₂ :=
  toLabelledFormula_injective.eq_iff

end LabelledPropFormula

/-- A finite propositional sequent $\Gamma \rightarrow \Delta$ of labelled modal-free formulas,
consisting of a finite antecedent set $\Gamma$ and a finite succedent set $\Delta$. -/
@[ext]
structure PropSequent (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV) where
  /-- Finite antecedent set $\Gamma$ of labelled propositional formulas. -/
  antecedent : Set (LabelledPropFormula S P)
  /-- Finiteness proof for `antecedent`. -/
  antecedent_finite : antecedent.Finite
  /-- Finite succedent set $\Delta$ of labelled propositional formulas. -/
  succedent : Set (LabelledPropFormula S P)
  /-- Finiteness proof for `succedent`. -/
  succedent_finite : succedent.Finite

namespace PropSequent

/-- The empty propositional sequent $\rightarrow$. -/
def empty : PropSequent S P where
  antecedent := ∅
  antecedent_finite := Set.finite_empty
  succedent := ∅
  succedent_finite := Set.finite_empty

@[simp, grind =]
theorem antecedent_empty : (PropSequent.empty : PropSequent S P).antecedent = ∅ := rfl
@[simp, grind =]
theorem succedent_empty : (PropSequent.empty : PropSequent S P).succedent = ∅ := rfl

/-- Singleton propositional sequent `(lhs) → (rhs)`. -/
def singleton (lhs rhs : LabelledPropFormula S P) : PropSequent S P where
  antecedent := {lhs}
  antecedent_finite := Set.finite_singleton lhs
  succedent := {rhs}
  succedent_finite := Set.finite_singleton rhs

@[simp, grind =] theorem antecedent_singleton (lhs rhs : LabelledPropFormula S P) :
    (PropSequent.singleton lhs rhs).antecedent = {lhs} := rfl
@[simp, grind =] theorem succedent_singleton (lhs rhs : LabelledPropFormula S P) :
    (PropSequent.singleton lhs rhs).succedent = {rhs} := rfl

/-- Construct a `PropSequent` from a pair of `Finset`s of labelled propositional formulas. -/
def ofFinset (Γ Δ : Finset (LabelledPropFormula S P)) : PropSequent S P where
  antecedent := (Γ : Set (LabelledPropFormula S P))
  antecedent_finite := Γ.finite_toSet
  succedent := (Δ : Set (LabelledPropFormula S P))
  succedent_finite := Δ.finite_toSet

@[simp, grind =] theorem antecedent_ofFinset (Γ Δ : Finset (LabelledPropFormula S P)) :
    (PropSequent.ofFinset Γ Δ).antecedent = (Γ : Set (LabelledPropFormula S P)) := rfl
@[simp, grind =] theorem succedent_ofFinset (Γ Δ : Finset (LabelledPropFormula S P)) :
    (PropSequent.ofFinset Γ Δ).succedent = (Δ : Set (LabelledPropFormula S P)) := rfl

/-- Canonical embedding of a propositional sequent into `Sequent S P` via
`PropFormula.toFormula`. -/
def toSequent (s : PropSequent S P) : Sequent S P where
  antecedent := LabelledPropFormula.toLabelledFormula '' s.antecedent
  antecedent_finite := s.antecedent_finite.image _
  succedent := LabelledPropFormula.toLabelledFormula '' s.succedent
  succedent_finite := s.succedent_finite.image _

@[simp, grind =] theorem antecedent_toSequent (s : PropSequent S P) :
    s.toSequent.antecedent = LabelledPropFormula.toLabelledFormula '' s.antecedent := rfl
@[simp, grind =] theorem succedent_toSequent (s : PropSequent S P) :
    s.toSequent.succedent = LabelledPropFormula.toLabelledFormula '' s.succedent := rfl
@[simp] theorem toSequent_empty :
    (PropSequent.empty : PropSequent S P).toSequent = Sequent.empty := by ext lf <;> simp
@[simp] theorem toSequent_singleton (lhs rhs : LabelledPropFormula S P) :
    (PropSequent.singleton lhs rhs).toSequent =
      Sequent.singleton lhs.toLabelledFormula rhs.toLabelledFormula := by ext lf <;> simp

theorem toSequent_injective : Function.Injective (toSequent (S := S) (P := P)) := by
  intro s₁ s₂ h
  have ha := congrArg Sequent.antecedent h
  have hs := congrArg Sequent.succedent h
  simp only [antecedent_toSequent, succedent_toSequent] at ha hs
  ext lf
  · rw [Set.image_injective.mpr LabelledPropFormula.toLabelledFormula_injective ha]
  · rw [Set.image_injective.mpr LabelledPropFormula.toLabelledFormula_injective hs]

@[simp] theorem toSequent_inj {s₁ s₂ : PropSequent S P} :
    s₁.toSequent = s₂.toSequent ↔ s₁ = s₂ := toSequent_injective.eq_iff

end PropSequent

end IntuitionisticSequents

section IntuitionisticSemantics

/-- A many-valued intuitionistic interpretation $M = \langle W, R, I \rangle$: a preordered
(reflexive and transitive) many-valued Kripke model whose atomic valuation is monotonic along
the accessibility relation. -/
structure IntuitionisticModel.{uW0, uV0, uC0, uP0} {V : Type uV0} [LinearOrder V]
    (S : PropSignature.{uC0, uV0} V) (P : Type uP0) :
    Type (max (uW0 + 1) uC0 uP0 uV0) where
  /-- Underlying many-valued Kripke model. -/
  toKripkeModel : KripkeModel.{uW0} S P
  /-- Preorderedness (reflexivity and transitivity) of the accessibility relation. -/
  isPreordered : toKripkeModel.IsPreordered
  /-- Hereditary monotonicity of the atomic valuation along accessibility. -/
  val_mono : ∀ ⦃u v : toKripkeModel.World⦄,
    (u, v) ∈ toKripkeModel.rel → ∀ p : P, toKripkeModel.val u p ≤ toKripkeModel.val v p

namespace IntuitionisticModel

section BasicOrder

variable {V : Type uV} [LinearOrder V] {S : PropSignature.{uC, uV} V} {P : Type uP}

instance instNonemptyWorld (M : IntuitionisticModel.{uW} S P) :
    Nonempty M.toKripkeModel.World := M.toKripkeModel.world_nonempty

/-- Reflexivity of the underlying accessibility relation of an intuitionistic model. -/
theorem isReflexive (M : IntuitionisticModel.{uW} S P) : M.toKripkeModel.IsReflexive :=
  M.isPreordered.1

/-- Transitivity of the underlying accessibility relation of an intuitionistic model. -/
theorem isTransitive (M : IntuitionisticModel.{uW} S P) : M.toKripkeModel.IsTransitive :=
  M.isPreordered.2

/-- Every intuitionistic model belongs to the `mv-S4` frame class. -/
theorem inClass_mvs4 (M : IntuitionisticModel.{uW} S P) : M.toKripkeModel.InClass .mvs4 :=
  M.isPreordered

theorem self_mem_succ (M : IntuitionisticModel.{uW} S P) (u : M.toKripkeModel.World) :
    u ∈ M.toKripkeModel.succ u :=
  (KripkeModel.isReflexive_iff.mp M.isReflexive) u

theorem succ_subset_of_mem_rel (M : IntuitionisticModel.{uW} S P)
    {u v : M.toKripkeModel.World} (huv : (u, v) ∈ M.toKripkeModel.rel) :
    M.toKripkeModel.succ v ⊆ M.toKripkeModel.succ u :=
  fun _ hvw ↦ (KripkeModel.isTransitive_iff.mp M.isTransitive) huv hvw

/-- An intuitionistic model is *finite* if its world carrier is finite. -/
def IsFinite (M : IntuitionisticModel.{uW} S P) : Prop := M.toKripkeModel.IsFinite

@[simp, grind =] theorem isFinite_iff {M : IntuitionisticModel.{uW} S P} :
    M.IsFinite ↔ Finite M.toKripkeModel.World := Iff.rfl

/-- Transport an intuitionistic model along a bijection `e : M.toKripkeModel.World ≃ W'`. -/
def ofEquiv (M : IntuitionisticModel.{uW} S P) {W' : Type uW'}
    (e : M.toKripkeModel.World ≃ W') : IntuitionisticModel.{uW'} S P where
  toKripkeModel := M.toKripkeModel.ofEquiv e
  isPreordered := (M.toKripkeModel.isPreordered_ofEquiv_iff e).mpr M.isPreordered
  val_mono _ _ huv p := M.val_mono huv p

@[simp] theorem toKripkeModel_ofEquiv (M : IntuitionisticModel.{uW} S P) {W' : Type uW'}
    (e : M.toKripkeModel.World ≃ W') :
    (M.ofEquiv e).toKripkeModel = M.toKripkeModel.ofEquiv e := rfl

theorem isFinite_ofEquiv_iff (M : IntuitionisticModel.{uW} S P) {W' : Type uW'}
    (e : M.toKripkeModel.World ≃ W') : (M.ofEquiv e).IsFinite ↔ M.IsFinite :=
  M.toKripkeModel.isFinite_ofEquiv_iff e

/-- Universe-lifting of an intuitionistic model from `Type uW` to `Type (max uW uW')`. -/
def ulift (M : IntuitionisticModel.{uW} S P) : IntuitionisticModel.{max uW uW'} S P :=
  M.ofEquiv Equiv.ulift.symm

@[simp] theorem toKripkeModel_ulift (M : IntuitionisticModel.{uW} S P) :
    (ulift.{uW, uW'} M).toKripkeModel = KripkeModel.ulift.{uW, uW'} M.toKripkeModel := rfl

theorem isFinite_ulift_iff (M : IntuitionisticModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsFinite ↔ M.IsFinite := M.toKripkeModel.isFinite_ulift_iff

end BasicOrder

section Evaluation

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Recursive intuitionistic valuation $I(u, \varphi) \in \mathbf{V}$ of a modal-free
propositional formula $\varphi$ at world $u$ in an `IntuitionisticModel`:
$I(u, \ast(\varphi_1, \dots, \varphi_\ell)) =
\inf \{\ast(I(v, \varphi_1), \dots, I(v, \varphi_\ell)) \mid v \in S(u)\}$. -/
noncomputable def eval (M : IntuitionisticModel.{uW} S P) :
    PropFormula S P → M.toKripkeModel.World → V
  | .var p, u => M.toKripkeModel.val u p
  | .conn c args, u =>
    finInf ((fun v ↦ S.table c (fun i ↦ M.eval (args i) v)) '' M.toKripkeModel.succ u)

lemma eval_def (M : IntuitionisticModel.{uW} S P) (φ : PropFormula S P)
    (u : M.toKripkeModel.World) :
    M.eval φ u = match φ with
      | .var p => M.toKripkeModel.val u p
      | .conn c args =>
        finInf ((fun v ↦ S.table c (fun i ↦ M.eval (args i) v)) '' M.toKripkeModel.succ u) := by
  cases φ <;> rfl

@[simp, grind =] theorem eval_var (M : IntuitionisticModel.{uW} S P) (p : P)
    (u : M.toKripkeModel.World) : M.eval (.var p) u = M.toKripkeModel.val u p := rfl

@[simp, grind =] theorem eval_conn (M : IntuitionisticModel.{uW} S P) (c : S.Conn)
    (args : Fin (S.arity c) → PropFormula S P) (u : M.toKripkeModel.World) :
    M.eval (.conn c args) u =
      finInf ((fun v ↦ S.table c (fun i ↦ M.eval (args i) v)) '' M.toKripkeModel.succ u) :=
  rfl

theorem le_eval_conn_iff {M : IntuitionisticModel.{uW} S P} {c : S.Conn}
    {args : Fin (S.arity c) → PropFormula S P} {u : M.toKripkeModel.World} {k : V} :
    k ≤ M.eval (.conn c args) u ↔
      ∀ v ∈ M.toKripkeModel.succ u, k ≤ S.table c (fun i ↦ M.eval (args i) v) := by
  simp [le_finInf_iff]

/-- Hereditary monotonicity of the intuitionistic valuation on all formulas `φ : PropFormula S P`:
if `u R v`, then `M.eval φ u ≤ M.eval φ v`. -/
theorem eval_mono (M : IntuitionisticModel.{uW} S P) {u v : M.toKripkeModel.World}
    (huv : (u, v) ∈ M.toKripkeModel.rel) (φ : PropFormula S P) :
    M.eval φ u ≤ M.eval φ v := by
  cases φ with
  | var p => exact M.val_mono huv p
  | conn c args =>
    rw [eval_conn, eval_conn]
    exact finInf_anti (Set.image_mono (M.succ_subset_of_mem_rel huv))

/-- Satisfaction of a labelled propositional formula $M, u \models_{\mathrm{mvIL}} (\varphi, k)$.
-/
def SatisfiesLabelled (M : IntuitionisticModel.{uW} S P) (u : M.toKripkeModel.World)
    (lf : LabelledPropFormula S P) : Prop := M.eval lf.1 u = lf.2

@[simp, grind =] theorem satisfiesLabelled_iff {M : IntuitionisticModel.{uW} S P}
    {u : M.toKripkeModel.World} {lf : LabelledPropFormula S P} :
    M.SatisfiesLabelled u lf ↔ M.eval lf.1 u = lf.2 := Iff.rfl

/-- World satisfaction of a propositional sequent
$M, u \models_{\mathrm{mvIL}} \Gamma \rightarrow \Delta$. -/
def SatisfiesSequent (M : IntuitionisticModel.{uW} S P) (u : M.toKripkeModel.World)
    (s : PropSequent S P) : Prop :=
  (∀ lf ∈ s.antecedent, M.SatisfiesLabelled u lf) →
    ∃ lf ∈ s.succedent, M.SatisfiesLabelled u lf

@[simp, grind =] theorem satisfiesSequent_iff {M : IntuitionisticModel.{uW} S P}
    {u : M.toKripkeModel.World} {s : PropSequent S P} :
    M.SatisfiesSequent u s ↔
      ((∀ lf ∈ s.antecedent, M.SatisfiesLabelled u lf) →
        ∃ lf ∈ s.succedent, M.SatisfiesLabelled u lf) := Iff.rfl

/-- Model satisfaction of a propositional sequent
$M \models_{\mathrm{mvIL}} \Gamma \rightarrow \Delta$. -/
def ModelsSequent (M : IntuitionisticModel.{uW} S P) (s : PropSequent S P) : Prop :=
  ∀ u : M.toKripkeModel.World, M.SatisfiesSequent u s

@[simp, grind =] theorem modelsSequent_iff {M : IntuitionisticModel.{uW} S P}
    {s : PropSequent S P} :
    M.ModelsSequent s ↔ ∀ u : M.toKripkeModel.World, M.SatisfiesSequent u s := Iff.rfl

/-- Model satisfaction of a set of propositional sequents
$M \models_{\mathrm{mvIL}} \Sigma$. -/
def ModelsTheory (M : IntuitionisticModel.{uW} S P) (Th : Set (PropSequent S P)) : Prop :=
  ∀ s ∈ Th, M.ModelsSequent s

@[simp, grind =] theorem modelsTheory_iff {M : IntuitionisticModel.{uW} S P}
    {Th : Set (PropSequent S P)} :
    M.ModelsTheory Th ↔ ∀ s ∈ Th, M.ModelsSequent s := Iff.rfl

@[simp] theorem eval_ofEquiv (M : IntuitionisticModel.{uW} S P) {W' : Type uW'}
    (e : M.toKripkeModel.World ≃ W') (φ : PropFormula S P) (u : W') :
    (M.ofEquiv e).eval φ u = M.eval φ (e.symm u) := by
  induction φ generalizing u with
  | var p => rfl
  | conn c args ih =>
    have himg :
        (fun v : (M.ofEquiv e).toKripkeModel.World ↦
          S.table c (fun i ↦ (M.ofEquiv e).eval (args i) v)) ''
            (M.ofEquiv e).toKripkeModel.succ u =
          (fun x ↦ S.table c (fun i ↦ M.eval (args i) x)) ''
            M.toKripkeModel.succ (e.symm u) := by
      ext k
      simp only [Set.mem_image, toKripkeModel_ofEquiv, KripkeModel.succ_ofEquiv]
      constructor
      · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, congrArg (S.table c) (funext fun i ↦
          ((ih i (e x)).trans (by rw [e.symm_apply_apply])).symm)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, congrArg (S.table c) (funext fun i ↦
          (ih i (e x)).trans (by rw [e.symm_apply_apply]))⟩
    change finInf ((fun v ↦ S.table c (fun i ↦ (M.ofEquiv e).eval (args i) v)) ''
        (M.ofEquiv e).toKripkeModel.succ u) =
      finInf ((fun x ↦ S.table c (fun i ↦ M.eval (args i) x)) '' M.toKripkeModel.succ (e.symm u))
    rw [himg]

theorem satisfiesLabelled_ofEquiv_iff (M : IntuitionisticModel.{uW} S P)
    {W' : Type uW'} (e : M.toKripkeModel.World ≃ W') (u : W')
    (lf : LabelledPropFormula S P) :
    (M.ofEquiv e).SatisfiesLabelled u lf ↔ M.SatisfiesLabelled (e.symm u) lf := by
  simp [SatisfiesLabelled]

theorem satisfiesSequent_ofEquiv_iff (M : IntuitionisticModel.{uW} S P)
    {W' : Type uW'} (e : M.toKripkeModel.World ≃ W') (u : W') (s : PropSequent S P) :
    (M.ofEquiv e).SatisfiesSequent u s ↔ M.SatisfiesSequent (e.symm u) s := by
  simp [SatisfiesSequent, satisfiesLabelled_ofEquiv_iff]

theorem modelsSequent_ofEquiv_iff (M : IntuitionisticModel.{uW} S P) {W' : Type uW'}
    (e : M.toKripkeModel.World ≃ W') (s : PropSequent S P) :
    (M.ofEquiv e).ModelsSequent s ↔ M.ModelsSequent s := by
  refine ⟨fun h u ↦ ?_, fun h u' ↦ (satisfiesSequent_ofEquiv_iff M e u' s).mpr (h (e.symm u'))⟩
  have h' := h (e u)
  rwa [satisfiesSequent_ofEquiv_iff, e.symm_apply_apply] at h'

theorem modelsTheory_ofEquiv_iff (M : IntuitionisticModel.{uW} S P) {W' : Type uW'}
    (e : M.toKripkeModel.World ≃ W') (Th : Set (PropSequent S P)) :
    (M.ofEquiv e).ModelsTheory Th ↔ M.ModelsTheory Th := by
  simp only [ModelsTheory]
  exact forall₂_congr fun s _ ↦ modelsSequent_ofEquiv_iff M e s

@[simp] theorem eval_ulift (M : IntuitionisticModel.{uW} S P) (φ : PropFormula S P)
    (u : ULift.{uW'} M.toKripkeModel.World) :
    (ulift.{uW, uW'} M).eval φ u = M.eval φ u.down := M.eval_ofEquiv Equiv.ulift.symm φ u

theorem satisfiesLabelled_ulift_iff (M : IntuitionisticModel.{uW} S P)
    (u : ULift.{uW'} M.toKripkeModel.World) (lf : LabelledPropFormula S P) :
    (ulift.{uW, uW'} M).SatisfiesLabelled u lf ↔ M.SatisfiesLabelled u.down lf :=
  M.satisfiesLabelled_ofEquiv_iff Equiv.ulift.symm u lf

theorem satisfiesSequent_ulift_iff (M : IntuitionisticModel.{uW} S P)
    (u : ULift.{uW'} M.toKripkeModel.World) (s : PropSequent S P) :
    (ulift.{uW, uW'} M).SatisfiesSequent u s ↔ M.SatisfiesSequent u.down s :=
  M.satisfiesSequent_ofEquiv_iff Equiv.ulift.symm u s

theorem modelsSequent_ulift_iff (M : IntuitionisticModel.{uW} S P) (s : PropSequent S P) :
    (ulift.{uW, uW'} M).ModelsSequent s ↔ M.ModelsSequent s :=
  M.modelsSequent_ofEquiv_iff Equiv.ulift.symm s

theorem modelsTheory_ulift_iff (M : IntuitionisticModel.{uW} S P)
    (Th : Set (PropSequent S P)) :
    (ulift.{uW, uW'} M).ModelsTheory Th ↔ M.ModelsTheory Th :=
  M.modelsTheory_ofEquiv_iff Equiv.ulift.symm Th

end Evaluation

end IntuitionisticModel

/-- Semantic entailment $\Sigma \models_{\mathrm{mvIL}} \Gamma \rightarrow \Delta$ over all
many-valued intuitionistic interpretations whose world carrier lives in `Type uW`. -/
def IntuitionisticEntails {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Th : Set (PropSequent S P)) (s : PropSequent S P) : Prop :=
  ∀ M : IntuitionisticModel.{uW} S P, M.ModelsTheory Th → M.ModelsSequent s

lemma intuitionisticEntails_def {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Th : Set (PropSequent S P)) (s : PropSequent S P) :
    IntuitionisticEntails.{uW, uV, uC, uP} Th s =
      ∀ M : IntuitionisticModel.{uW} S P, M.ModelsTheory Th → M.ModelsSequent s := rfl

@[simp, grind =] theorem intuitionisticEntails_iff
    {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Th : Set (PropSequent S P)} {s : PropSequent S P} :
    IntuitionisticEntails.{uW, uV, uC, uP} Th s ↔
      ∀ M : IntuitionisticModel.{uW} S P, M.ModelsTheory Th → M.ModelsSequent s := Iff.rfl

theorem intuitionisticEntails_of_ulift
    {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Th : Set (PropSequent S P)} {s : PropSequent S P}
    (h : IntuitionisticEntails.{max uW uW', uV, uC, uP} Th s) :
    IntuitionisticEntails.{uW, uV, uC, uP} Th s := by
  intro M hTh
  have hM := h (IntuitionisticModel.ulift.{uW, uW'} M) ((M.modelsTheory_ulift_iff Th).mpr hTh)
  exact (M.modelsSequent_ulift_iff s).mp hM

end IntuitionisticSemantics

section GodelTranslation

section TranslationSyntax

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- G\"odel-style modal translation $\varphi^t$ inserting $\Box$ before every subformula of a
modal-free propositional formula `φ`. -/
def PropFormula.boxTranslate : PropFormula S P → Formula S P
  | .var p => .box (.var p)
  | .conn c args => .box (.conn c (fun i ↦ (args i).boxTranslate))

lemma PropFormula.boxTranslate_def (φ : PropFormula S P) :
    φ.boxTranslate = match φ with
      | .var p => .box (.var p)
      | .conn c args => .box (.conn c (fun i ↦ (args i).boxTranslate)) := by
  cases φ <;> rfl

@[simp, grind =] theorem PropFormula.boxTranslate_var (p : P) :
    (PropFormula.var p : PropFormula S P).boxTranslate = .box (.var p) := rfl

@[simp, grind =] theorem PropFormula.boxTranslate_conn (c : S.Conn)
    (args : Fin (S.arity c) → PropFormula S P) :
    (PropFormula.conn c args).boxTranslate =
      .box (.conn c (fun i ↦ (args i).boxTranslate)) := rfl

theorem PropFormula.boxTranslate_injective :
    Function.Injective (boxTranslate (S := S) (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p =>
    cases ψ with
    | var q => exact congrArg var (Formula.var.inj (Formula.box.inj h))
    | conn _ _ => cases Formula.box.inj h
  | conn c₁ a₁ ih =>
    cases ψ with
    | var _ => cases Formula.box.inj h
    | conn c₂ a₂ =>
      have h' := Formula.box.inj h
      simp only [Formula.conn.injEq] at h'
      rcases h' with ⟨rfl, ha⟩
      exact congrArg (conn c₁) (funext fun i ↦ ih i (congrFun (heq_iff_eq.mp ha) i))

@[simp] theorem PropFormula.boxTranslate_inj {φ ψ : PropFormula S P} :
    φ.boxTranslate = ψ.boxTranslate ↔ φ = ψ := boxTranslate_injective.eq_iff

/-- G\"odel-style box translation of a labelled propositional formula. -/
def LabelledPropFormula.boxTranslate (lf : LabelledPropFormula S P) : LabelledFormula S P :=
  (lf.1.boxTranslate, lf.2)

@[simp, grind =] theorem LabelledPropFormula.boxTranslate_mk (φ : PropFormula S P) (k : V) :
    boxTranslate (S := S) (P := P) (φ, k) = (φ.boxTranslate, k) := rfl

@[simp, grind =] theorem LabelledPropFormula.fst_boxTranslate (lf : LabelledPropFormula S P) :
    lf.boxTranslate.1 = lf.1.boxTranslate := rfl

@[simp, grind =] theorem LabelledPropFormula.snd_boxTranslate (lf : LabelledPropFormula S P) :
    lf.boxTranslate.2 = lf.2 := rfl

theorem LabelledPropFormula.boxTranslate_injective :
    Function.Injective (boxTranslate (S := S) (P := P)) := by
  rintro ⟨φ₁, k₁⟩ ⟨φ₂, k₂⟩ h
  simp only [boxTranslate_mk, Prod.mk.injEq, PropFormula.boxTranslate_inj] at h
  exact Prod.ext h.1 h.2

@[simp] theorem LabelledPropFormula.boxTranslate_inj {lf₁ lf₂ : LabelledPropFormula S P} :
    lf₁.boxTranslate = lf₂.boxTranslate ↔ lf₁ = lf₂ := boxTranslate_injective.eq_iff

/-- G\"odel-style box translation $\Gamma^t \rightarrow \Delta^t$ of a propositional sequent. -/
def PropSequent.boxTranslate (s : PropSequent S P) : Sequent S P where
  antecedent := LabelledPropFormula.boxTranslate '' s.antecedent
  antecedent_finite := s.antecedent_finite.image _
  succedent := LabelledPropFormula.boxTranslate '' s.succedent
  succedent_finite := s.succedent_finite.image _

@[simp, grind =] theorem PropSequent.antecedent_boxTranslate (s : PropSequent S P) :
    s.boxTranslate.antecedent = LabelledPropFormula.boxTranslate '' s.antecedent := rfl
@[simp, grind =] theorem PropSequent.succedent_boxTranslate (s : PropSequent S P) :
    s.boxTranslate.succedent = LabelledPropFormula.boxTranslate '' s.succedent := rfl
@[simp] theorem PropSequent.boxTranslate_empty :
    (PropSequent.empty : PropSequent S P).boxTranslate = Sequent.empty := by ext lf <;> simp
@[simp] theorem PropSequent.boxTranslate_singleton (lhs rhs : LabelledPropFormula S P) :
    (PropSequent.singleton lhs rhs).boxTranslate =
      Sequent.singleton lhs.boxTranslate rhs.boxTranslate := by ext lf <;> simp

theorem PropSequent.boxTranslate_injective :
    Function.Injective (boxTranslate (S := S) (P := P)) := by
  intro s₁ s₂ h
  have ha := congrArg Sequent.antecedent h
  have hs := congrArg Sequent.succedent h
  simp only [antecedent_boxTranslate, succedent_boxTranslate] at ha hs
  ext lf
  · rw [Set.image_injective.mpr LabelledPropFormula.boxTranslate_injective ha]
  · rw [Set.image_injective.mpr LabelledPropFormula.boxTranslate_injective hs]

@[simp] theorem PropSequent.boxTranslate_inj {s₁ s₂ : PropSequent S P} :
    s₁.boxTranslate = s₂.boxTranslate ↔ s₁ = s₂ := boxTranslate_injective.eq_iff

/-- Box translation $\Sigma^t$ of a set of propositional sequents. -/
def boxTranslateTheory (Th : Set (PropSequent S P)) : Set (Sequent S P) :=
  PropSequent.boxTranslate '' Th

lemma boxTranslateTheory_def (Th : Set (PropSequent S P)) :
    boxTranslateTheory Th = PropSequent.boxTranslate '' Th := rfl

@[simp, grind =] theorem mem_boxTranslateTheory_iff
    {Th : Set (PropSequent S P)} {s : Sequent S P} :
    s ∈ boxTranslateTheory Th ↔ ∃ s' ∈ Th, s'.boxTranslate = s := Iff.rfl

end TranslationSyntax

section InducedModelAndEmbedding

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The intuitionistic interpretation $\widehat{M} = \langle W, R, \widehat{I} \rangle$ induced
by a preordered Kripke model $M = \langle W, R, I \rangle$, setting
$\widehat{I}(u, p) = I(u, \Box p)$. -/
noncomputable def inducedIntuitionisticModel (M : KripkeModel.{uW} S P) (hM : M.IsPreordered) :
    IntuitionisticModel.{uW} S P where
  toKripkeModel :=
    { World := M.World
      world_nonempty := M.world_nonempty
      rel := M.rel
      val := fun u p ↦ M.eval (.box (.var p)) u }
  isPreordered := hM
  val_mono := by
    intro u v huv p
    refine le_finInf_iff.mpr fun x hx ↦ ?_
    rcases hx with ⟨w, hw, rfl⟩
    exact KripkeModel.eval_box_le_of_mem_succ
      ((KripkeModel.isTransitive_iff.mp hM.2) huv hw) (.var p)

@[simp] theorem inducedIntuitionisticModel_val (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    (u : M.World) (p : P) :
    (inducedIntuitionisticModel M hM).toKripkeModel.val u p = M.eval (.box (.var p)) u := rfl

theorem inducedIntuitionisticModel_isFinite_iff (M : KripkeModel.{uW} S P)
    (hM : M.IsPreordered) : (inducedIntuitionisticModel M hM).IsFinite ↔ M.IsFinite := Iff.rfl

/-- Valuation equivalence between an induced intuitionistic interpretation $\widehat{M}$ and
the G\"odel box translation $\varphi^t$ in $M$: $\widehat{I}(u, \varphi) = I(u, \varphi^t)$. -/
theorem inducedIntuitionisticModel_eval_eq_boxTranslate
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered) (φ : PropFormula S P) (u : M.World) :
    (inducedIntuitionisticModel M hM).eval φ u = M.eval φ.boxTranslate u := by
  induction φ generalizing u with
  | var p => rfl
  | conn c args ih =>
    have hfun :
        (fun v : M.World ↦
          S.table c (fun i ↦ (inducedIntuitionisticModel M hM).eval (args i) v)) =
          (fun v ↦ M.eval (.conn c (fun i ↦ (args i).boxTranslate)) v) :=
      funext fun v ↦ congrArg (S.table c) (funext fun i ↦ ih i v)
    have hlhs :
        (inducedIntuitionisticModel M hM).eval (.conn c args) u =
          finInf ((fun v : M.World ↦
            S.table c (fun i ↦ (inducedIntuitionisticModel M hM).eval (args i) v)) ''
              M.succ u) := rfl
    rw [hlhs, hfun, PropFormula.boxTranslate_conn, KripkeModel.eval_box]

theorem inducedIntuitionisticModel_satisfiesLabelled_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    (u : M.World) (lf : LabelledPropFormula S P) :
    (inducedIntuitionisticModel M hM).SatisfiesLabelled u lf ↔
      M.SatisfiesLabelled u lf.boxTranslate := by
  refine (IntuitionisticModel.satisfiesLabelled_iff
    (M := inducedIntuitionisticModel M hM) (u := u) (lf := lf)).trans ?_
  rw [inducedIntuitionisticModel_eval_eq_boxTranslate, KripkeModel.satisfiesLabelled_iff,
    LabelledPropFormula.fst_boxTranslate, LabelledPropFormula.snd_boxTranslate]

theorem inducedIntuitionisticModel_satisfiesSequent_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered) (u : M.World) (s : PropSequent S P) :
    (inducedIntuitionisticModel M hM).SatisfiesSequent u s ↔
      M.SatisfiesSequent u s.boxTranslate := by
  refine (IntuitionisticModel.satisfiesSequent_iff
    (M := inducedIntuitionisticModel M hM) (u := u) (s := s)).trans ?_
  rw [KripkeModel.satisfiesSequent_iff]
  simp only [PropSequent.antecedent_boxTranslate, PropSequent.succedent_boxTranslate,
    Set.forall_mem_image, Set.exists_mem_image,
    inducedIntuitionisticModel_satisfiesLabelled_iff]

theorem inducedIntuitionisticModel_modelsSequent_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered) (s : PropSequent S P) :
    (inducedIntuitionisticModel M hM).ModelsSequent s ↔ M.ModelsSequent s.boxTranslate :=
  forall_congr' fun u ↦ inducedIntuitionisticModel_satisfiesSequent_iff M hM u s

theorem inducedIntuitionisticModel_modelsTheory_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered) (Th : Set (PropSequent S P)) :
    (inducedIntuitionisticModel M hM).ModelsTheory Th ↔
      M.ModelsTheory (boxTranslateTheory Th) := by
  simp only [IntuitionisticModel.modelsTheory_iff, KripkeModel.modelsTheory_iff,
    boxTranslateTheory, Set.forall_mem_image]
  exact forall₂_congr fun s _ ↦ inducedIntuitionisticModel_modelsSequent_iff M hM s

namespace IntuitionisticModel

theorem eval_box_var_toKripkeModel (M : IntuitionisticModel.{uW} S P)
    (p : P) (u : M.toKripkeModel.World) :
    M.toKripkeModel.eval (.box (.var p)) u = M.toKripkeModel.val u p := by
  refine le_antisymm (KripkeModel.eval_box_le_of_mem_succ (M.self_mem_succ u) (.var p)) ?_
  rw [KripkeModel.le_eval_box_iff]
  exact fun _ hv ↦ M.val_mono hv p

theorem inducedIntuitionisticModel_toKripkeModel_eval (M : IntuitionisticModel.{uW} S P)
    (φ : PropFormula S P) (u : M.toKripkeModel.World) :
    (inducedIntuitionisticModel M.toKripkeModel M.isPreordered).eval φ u = M.eval φ u := by
  induction φ generalizing u with
  | var p => exact M.eval_box_var_toKripkeModel p u
  | conn c args ih =>
    have hfun :
        (fun v : M.toKripkeModel.World ↦ S.table c (fun i ↦
          (inducedIntuitionisticModel M.toKripkeModel M.isPreordered).eval (args i) v)) =
          (fun v ↦ S.table c (fun i ↦ M.eval (args i) v)) :=
      funext fun v ↦ congrArg (S.table c) (funext fun i ↦ ih i v)
    have hlhs :
        (inducedIntuitionisticModel M.toKripkeModel M.isPreordered).eval (.conn c args) u =
          finInf ((fun v : M.toKripkeModel.World ↦ S.table c (fun i ↦
            (inducedIntuitionisticModel M.toKripkeModel M.isPreordered).eval (args i) v)) ''
              M.toKripkeModel.succ u) := rfl
    rw [hlhs, hfun, M.eval_conn]

theorem eval_boxTranslate_toKripkeModel (M : IntuitionisticModel.{uW} S P)
    (φ : PropFormula S P) (u : M.toKripkeModel.World) :
    M.toKripkeModel.eval φ.boxTranslate u = M.eval φ u :=
  (inducedIntuitionisticModel_eval_eq_boxTranslate M.toKripkeModel M.isPreordered φ u).symm.trans
    (M.inducedIntuitionisticModel_toKripkeModel_eval φ u)

theorem satisfiesLabelled_boxTranslate_iff (M : IntuitionisticModel.{uW} S P)
    (u : M.toKripkeModel.World) (lf : LabelledPropFormula S P) :
    M.toKripkeModel.SatisfiesLabelled u lf.boxTranslate ↔ M.SatisfiesLabelled u lf := by
  simp [KripkeModel.satisfiesLabelled_iff, satisfiesLabelled_iff, eval_boxTranslate_toKripkeModel]

theorem satisfiesSequent_boxTranslate_iff (M : IntuitionisticModel.{uW} S P)
    (u : M.toKripkeModel.World) (s : PropSequent S P) :
    M.toKripkeModel.SatisfiesSequent u s.boxTranslate ↔ M.SatisfiesSequent u s := by
  simp only [KripkeModel.satisfiesSequent_iff, satisfiesSequent_iff,
    PropSequent.antecedent_boxTranslate, PropSequent.succedent_boxTranslate,
    Set.forall_mem_image, Set.exists_mem_image, satisfiesLabelled_boxTranslate_iff]

theorem modelsSequent_boxTranslate_iff (M : IntuitionisticModel.{uW} S P)
    (s : PropSequent S P) :
    M.toKripkeModel.ModelsSequent s.boxTranslate ↔ M.ModelsSequent s :=
  forall_congr' fun u ↦ M.satisfiesSequent_boxTranslate_iff u s

theorem modelsTheory_boxTranslate_iff (M : IntuitionisticModel.{uW} S P)
    (Th : Set (PropSequent S P)) :
    M.toKripkeModel.ModelsTheory (boxTranslateTheory Th) ↔ M.ModelsTheory Th := by
  simp only [KripkeModel.modelsTheory_iff, modelsTheory_iff,
    boxTranslateTheory, Set.forall_mem_image]
  exact forall₂_congr fun s _ ↦ M.modelsSequent_boxTranslate_iff s

end IntuitionisticModel

/-- Faithfulness of the G\"odel box translation from `mvIL` into `mv-S4`:
`Σ ⊨_{mvIL} Γ → Δ` if and only if `Σ^t ⊨_{mv-S4} Γ^t → Δ^t`. -/
theorem intuitionisticEntails_iff_semanticallyEntailsIn_mvs4
    (Th : Set (PropSequent S P)) (s : PropSequent S P) :
    IntuitionisticEntails.{uW, uV, uC, uP} Th s ↔
      SemanticallyEntailsIn.{uW, uV, uC, uP} .mvs4
        (boxTranslateTheory Th) s.boxTranslate := by
  constructor
  · intro h M hM hTh
    rw [← inducedIntuitionisticModel_modelsSequent_iff M hM s]
    exact h (inducedIntuitionisticModel M hM)
      ((inducedIntuitionisticModel_modelsTheory_iff M hM Th).mpr hTh)
  · intro h M hTh
    rw [← M.modelsSequent_boxTranslate_iff s]
    exact h M.toKripkeModel M.isPreordered ((M.modelsTheory_boxTranslate_iff Th).mpr hTh)

/-- Equivalence of finite countermodels for `mvIL` and translated `mv-S4`, reducing strong
decidability of `mvIL` to strong decidability of `mv-S4`. -/
theorem exists_finite_intuitionistic_countermodel_iff
    (Th : Set (PropSequent S P)) (s : PropSequent S P) :
    (∃ M : IntuitionisticModel.{0} S P,
      M.IsFinite ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s) ↔
      (∃ M : KripkeModel.{0} S P, M.IsFinite ∧ M.InClass .mvs4 ∧
        M.ModelsTheory (boxTranslateTheory Th) ∧ ¬ M.ModelsSequent s.boxTranslate) := by
  constructor
  · rintro ⟨M, hfin, hTh, hns⟩
    refine ⟨M.toKripkeModel, hfin, M.isPreordered, (M.modelsTheory_boxTranslate_iff Th).mpr hTh,
      ?_⟩
    rwa [M.modelsSequent_boxTranslate_iff]
  · rintro ⟨M, hfin, hM, hTh, hns⟩
    refine ⟨inducedIntuitionisticModel M hM, hfin,
      (inducedIntuitionisticModel_modelsTheory_iff M hM Th).mpr hTh, ?_⟩
    rwa [inducedIntuitionisticModel_modelsSequent_iff M hM s]

end InducedModelAndEmbedding

end GodelTranslation

section MonotonicConnectives

section Locality

/-- A propositional connective `c : S.Conn` is *monotonic* if its truth table preserves
coordinatewise order. -/
def PropSignature.IsMonotoneConn {V : Type uV} [Preorder V]
    (S : PropSignature.{uC, uV} V) (c : S.Conn) : Prop :=
  ∀ x y : Fin (S.arity c) → V, (∀ i, x i ≤ y i) → S.table c x ≤ S.table c y

lemma PropSignature.isMonotoneConn_def {V : Type uV} [Preorder V]
    (S : PropSignature.{uC, uV} V) (c : S.Conn) :
    S.IsMonotoneConn c =
      (∀ x y : Fin (S.arity c) → V, (∀ i, x i ≤ y i) → S.table c x ≤ S.table c y) := rfl

@[simp, grind =] theorem PropSignature.isMonotoneConn_iff {V : Type uV} [Preorder V]
    {S : PropSignature.{uC, uV} V} {c : S.Conn} :
    S.IsMonotoneConn c ↔
      ∀ x y : Fin (S.arity c) → V, (∀ i, x i ≤ y i) → S.table c x ≤ S.table c y := Iff.rfl

/-- Locality of monotonic principal connectives: when `c` is monotonic, the intuitionistic
valuation of `.conn c args` at `u` equals the local truth-table application at `u`. -/
theorem IntuitionisticModel.eval_conn_eq_of_isMonotoneConn
    {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (M : IntuitionisticModel.{uW} S P) {c : S.Conn} (hc : S.IsMonotoneConn c)
    (args : Fin (S.arity c) → PropFormula S P) (u : M.toKripkeModel.World) :
    M.eval (.conn c args) u = S.table c (fun i ↦ M.eval (args i) u) := by
  rw [eval_conn]
  refine le_antisymm (finInf_le_of_mem ⟨u, M.self_mem_succ u, rfl⟩) ?_
  rw [le_finInf_iff]
  rintro _ ⟨v, hv, rfl⟩
  exact hc _ _ fun i ↦ M.eval_mono hv (args i)

end Locality

section OptimizedTranslation

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Optimized G\"odel translation omitting the outer $\Box$ before any connective belonging to a
designated set `M_conn : Set S.Conn` of monotonic connectives. -/
noncomputable def PropFormula.boxTranslateMod (M_conn : Set S.Conn) :
    PropFormula S P → Formula S P
  | .var p => .box (.var p)
  | .conn c args => by
    classical
    let inner := Formula.conn c (fun i ↦ (args i).boxTranslateMod M_conn)
    exact if c ∈ M_conn then inner else .box inner

lemma PropFormula.boxTranslateMod_def (M_conn : Set S.Conn) (φ : PropFormula S P) :
    φ.boxTranslateMod M_conn = match φ with
      | .var p => .box (.var p)
      | .conn c args => by
        classical
        let inner := Formula.conn c (fun i ↦ (args i).boxTranslateMod M_conn)
        exact if c ∈ M_conn then inner else .box inner := by
  cases φ <;> rfl

@[simp, grind =] theorem PropFormula.boxTranslateMod_var (M_conn : Set S.Conn) (p : P) :
    (PropFormula.var p : PropFormula S P).boxTranslateMod M_conn = .box (.var p) := rfl

theorem PropFormula.boxTranslateMod_conn_mem {M_conn : Set S.Conn} {c : S.Conn}
    (hc : c ∈ M_conn) (args : Fin (S.arity c) → PropFormula S P) :
    (PropFormula.conn c args).boxTranslateMod M_conn =
      .conn c (fun i ↦ (args i).boxTranslateMod M_conn) := by
  simp only [boxTranslateMod]; split_ifs; rfl

theorem PropFormula.boxTranslateMod_conn_not_mem {M_conn : Set S.Conn} {c : S.Conn}
    (hc : c ∉ M_conn) (args : Fin (S.arity c) → PropFormula S P) :
    (PropFormula.conn c args).boxTranslateMod M_conn =
      .box (.conn c (fun i ↦ (args i).boxTranslateMod M_conn)) := by
  simp only [boxTranslateMod]; split_ifs; rfl

@[simp] theorem PropFormula.boxTranslateMod_empty (φ : PropFormula S P) :
    φ.boxTranslateMod ∅ = φ.boxTranslate := by
  induction φ with
  | var p => rfl
  | conn c args ih =>
    rw [boxTranslateMod_conn_not_mem (Set.notMem_empty c), boxTranslate_conn]
    exact congrArg (fun f ↦ Formula.box (.conn c f)) (funext ih)

theorem PropFormula.boxTranslateMod_injective (M_conn : Set S.Conn) :
    Function.Injective (boxTranslateMod (S := S) (P := P) M_conn) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p =>
    cases ψ with
    | var q => exact congrArg var (Formula.var.inj (Formula.box.inj h))
    | conn c a =>
      by_cases hc : c ∈ M_conn
      · rw [boxTranslateMod_var, boxTranslateMod_conn_mem hc] at h; cases h
      · rw [boxTranslateMod_var, boxTranslateMod_conn_not_mem hc] at h; cases Formula.box.inj h
  | conn c₁ a₁ ih =>
    cases ψ with
    | var q =>
      by_cases hc : c₁ ∈ M_conn
      · rw [boxTranslateMod_conn_mem hc, boxTranslateMod_var] at h; cases h
      · rw [boxTranslateMod_conn_not_mem hc, boxTranslateMod_var] at h; cases Formula.box.inj h
    | conn c₂ a₂ =>
      by_cases hc₁ : c₁ ∈ M_conn <;> by_cases hc₂ : c₂ ∈ M_conn
      · rw [boxTranslateMod_conn_mem hc₁, boxTranslateMod_conn_mem hc₂] at h
        simp only [Formula.conn.injEq] at h
        rcases h with ⟨rfl, ha⟩
        exact congrArg (conn c₁) (funext fun i ↦ ih i (congrFun (heq_iff_eq.mp ha) i))
      · rw [boxTranslateMod_conn_mem hc₁, boxTranslateMod_conn_not_mem hc₂] at h; cases h
      · rw [boxTranslateMod_conn_not_mem hc₁, boxTranslateMod_conn_mem hc₂] at h; cases h
      · rw [boxTranslateMod_conn_not_mem hc₁, boxTranslateMod_conn_not_mem hc₂] at h
        have h' := Formula.box.inj h
        simp only [Formula.conn.injEq] at h'
        rcases h' with ⟨rfl, ha⟩
        exact congrArg (conn c₁) (funext fun i ↦ ih i (congrFun (heq_iff_eq.mp ha) i))

@[simp] theorem PropFormula.boxTranslateMod_inj
    {M_conn : Set S.Conn} {φ ψ : PropFormula S P} :
    φ.boxTranslateMod M_conn = ψ.boxTranslateMod M_conn ↔ φ = ψ :=
  (boxTranslateMod_injective M_conn).eq_iff

/-- Optimized G\"odel translation of a labelled propositional formula. -/
noncomputable def LabelledPropFormula.boxTranslateMod (M_conn : Set S.Conn)
    (lf : LabelledPropFormula S P) : LabelledFormula S P :=
  (lf.1.boxTranslateMod M_conn, lf.2)

@[simp, grind =] theorem LabelledPropFormula.boxTranslateMod_mk (M_conn : Set S.Conn)
    (φ : PropFormula S P) (k : V) :
    boxTranslateMod (S := S) (P := P) M_conn (φ, k) = (φ.boxTranslateMod M_conn, k) := rfl

@[simp, grind =] theorem LabelledPropFormula.fst_boxTranslateMod (M_conn : Set S.Conn)
    (lf : LabelledPropFormula S P) :
    (lf.boxTranslateMod M_conn).1 = lf.1.boxTranslateMod M_conn := rfl

@[simp, grind =] theorem LabelledPropFormula.snd_boxTranslateMod (M_conn : Set S.Conn)
    (lf : LabelledPropFormula S P) :
    (lf.boxTranslateMod M_conn).2 = lf.2 := rfl

/-- Optimized G\"odel translation of a propositional sequent. -/
noncomputable def PropSequent.boxTranslateMod (M_conn : Set S.Conn)
    (s : PropSequent S P) : Sequent S P where
  antecedent := LabelledPropFormula.boxTranslateMod M_conn '' s.antecedent
  antecedent_finite := s.antecedent_finite.image _
  succedent := LabelledPropFormula.boxTranslateMod M_conn '' s.succedent
  succedent_finite := s.succedent_finite.image _

@[simp, grind =] theorem PropSequent.antecedent_boxTranslateMod (M_conn : Set S.Conn)
    (s : PropSequent S P) :
    (s.boxTranslateMod M_conn).antecedent =
      LabelledPropFormula.boxTranslateMod M_conn '' s.antecedent := rfl

@[simp, grind =] theorem PropSequent.succedent_boxTranslateMod (M_conn : Set S.Conn)
    (s : PropSequent S P) :
    (s.boxTranslateMod M_conn).succedent =
      LabelledPropFormula.boxTranslateMod M_conn '' s.succedent := rfl

/-- Optimized G\"odel translation of a set of propositional sequents. -/
noncomputable def boxTranslateModTheory (M_conn : Set S.Conn)
    (Th : Set (PropSequent S P)) : Set (Sequent S P) :=
  PropSequent.boxTranslateMod M_conn '' Th

@[simp, grind =] theorem mem_boxTranslateModTheory_iff {M_conn : Set S.Conn}
    {Th : Set (PropSequent S P)} {s : Sequent S P} :
    s ∈ boxTranslateModTheory M_conn Th ↔
      ∃ s' ∈ Th, s'.boxTranslateMod M_conn = s := Iff.rfl

end OptimizedTranslation

section OptimizedEmbedding

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Valuation equivalence between $\widehat{M}$ and the optimized translation omitting outer
$\Box$ before monotonic connectives in `M_conn`. -/
theorem inducedIntuitionisticModel_eval_eq_boxTranslateMod
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (φ : PropFormula S P) (u : M.World) :
    (inducedIntuitionisticModel M hM).eval φ u = M.eval (φ.boxTranslateMod M_conn) u := by
  induction φ generalizing u with
  | var p => rfl
  | conn c args ih =>
    by_cases hc : c ∈ M_conn
    · have hlhs :
          (inducedIntuitionisticModel M hM).eval (.conn c args) u =
            S.table c (fun i ↦ (inducedIntuitionisticModel M hM).eval (args i) u) :=
        IntuitionisticModel.eval_conn_eq_of_isMonotoneConn
          (inducedIntuitionisticModel M hM) (hmono c hc) args u
      rw [hlhs, PropFormula.boxTranslateMod_conn_mem hc, KripkeModel.eval_conn]
      exact congrArg (S.table c) (funext fun i ↦ ih i u)
    · have hfun :
          (fun v : M.World ↦
            S.table c (fun i ↦ (inducedIntuitionisticModel M hM).eval (args i) v)) =
            (fun v ↦ M.eval (.conn c (fun i ↦ (args i).boxTranslateMod M_conn)) v) :=
        funext fun v ↦ congrArg (S.table c) (funext fun i ↦ ih i v)
      have hlhs :
          (inducedIntuitionisticModel M hM).eval (.conn c args) u =
            finInf ((fun v : M.World ↦
              S.table c (fun i ↦ (inducedIntuitionisticModel M hM).eval (args i) v)) ''
                M.succ u) := rfl
      rw [hlhs, hfun, PropFormula.boxTranslateMod_conn_not_mem hc, KripkeModel.eval_box]

theorem inducedIntuitionisticModel_satisfiesLabelled_mod_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (u : M.World) (lf : LabelledPropFormula S P) :
    (inducedIntuitionisticModel M hM).SatisfiesLabelled u lf ↔
      M.SatisfiesLabelled u (lf.boxTranslateMod M_conn) := by
  refine (IntuitionisticModel.satisfiesLabelled_iff
    (M := inducedIntuitionisticModel M hM) (u := u) (lf := lf)).trans ?_
  rw [inducedIntuitionisticModel_eval_eq_boxTranslateMod M hM hmono,
    KripkeModel.satisfiesLabelled_iff, LabelledPropFormula.fst_boxTranslateMod,
    LabelledPropFormula.snd_boxTranslateMod]

theorem inducedIntuitionisticModel_satisfiesSequent_mod_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (u : M.World) (s : PropSequent S P) :
    (inducedIntuitionisticModel M hM).SatisfiesSequent u s ↔
      M.SatisfiesSequent u (s.boxTranslateMod M_conn) := by
  refine (IntuitionisticModel.satisfiesSequent_iff
    (M := inducedIntuitionisticModel M hM) (u := u) (s := s)).trans ?_
  rw [KripkeModel.satisfiesSequent_iff]
  simp only [PropSequent.antecedent_boxTranslateMod, PropSequent.succedent_boxTranslateMod,
    Set.forall_mem_image, Set.exists_mem_image,
    inducedIntuitionisticModel_satisfiesLabelled_mod_iff M hM hmono]

theorem inducedIntuitionisticModel_modelsSequent_mod_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (s : PropSequent S P) :
    (inducedIntuitionisticModel M hM).ModelsSequent s ↔
      M.ModelsSequent (s.boxTranslateMod M_conn) :=
  forall_congr' fun u ↦ inducedIntuitionisticModel_satisfiesSequent_mod_iff M hM hmono u s

theorem inducedIntuitionisticModel_modelsTheory_mod_iff
    (M : KripkeModel.{uW} S P) (hM : M.IsPreordered)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (Th : Set (PropSequent S P)) :
    (inducedIntuitionisticModel M hM).ModelsTheory Th ↔
      M.ModelsTheory (boxTranslateModTheory M_conn Th) := by
  simp only [IntuitionisticModel.modelsTheory_iff, KripkeModel.modelsTheory_iff,
    boxTranslateModTheory, Set.forall_mem_image]
  exact forall₂_congr fun s _ ↦ inducedIntuitionisticModel_modelsSequent_mod_iff M hM hmono s

namespace IntuitionisticModel

theorem eval_boxTranslateMod_toKripkeModel (M : IntuitionisticModel.{uW} S P)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (φ : PropFormula S P) (u : M.toKripkeModel.World) :
    M.toKripkeModel.eval (φ.boxTranslateMod M_conn) u = M.eval φ u :=
  (inducedIntuitionisticModel_eval_eq_boxTranslateMod
    M.toKripkeModel M.isPreordered hmono φ u).symm.trans
    (M.inducedIntuitionisticModel_toKripkeModel_eval φ u)

theorem satisfiesLabelled_boxTranslateMod_iff (M : IntuitionisticModel.{uW} S P)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (u : M.toKripkeModel.World) (lf : LabelledPropFormula S P) :
    M.toKripkeModel.SatisfiesLabelled u (lf.boxTranslateMod M_conn) ↔
      M.SatisfiesLabelled u lf := by
  simp [KripkeModel.satisfiesLabelled_iff, satisfiesLabelled_iff,
    eval_boxTranslateMod_toKripkeModel M hmono]

theorem satisfiesSequent_boxTranslateMod_iff (M : IntuitionisticModel.{uW} S P)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (u : M.toKripkeModel.World) (s : PropSequent S P) :
    M.toKripkeModel.SatisfiesSequent u (s.boxTranslateMod M_conn) ↔
      M.SatisfiesSequent u s := by
  simp only [KripkeModel.satisfiesSequent_iff, satisfiesSequent_iff,
    PropSequent.antecedent_boxTranslateMod, PropSequent.succedent_boxTranslateMod,
    Set.forall_mem_image, Set.exists_mem_image,
    satisfiesLabelled_boxTranslateMod_iff M hmono]

theorem modelsSequent_boxTranslateMod_iff (M : IntuitionisticModel.{uW} S P)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (s : PropSequent S P) :
    M.toKripkeModel.ModelsSequent (s.boxTranslateMod M_conn) ↔ M.ModelsSequent s :=
  forall_congr' fun u ↦ M.satisfiesSequent_boxTranslateMod_iff hmono u s

theorem modelsTheory_boxTranslateMod_iff (M : IntuitionisticModel.{uW} S P)
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (Th : Set (PropSequent S P)) :
    M.toKripkeModel.ModelsTheory (boxTranslateModTheory M_conn Th) ↔ M.ModelsTheory Th := by
  simp only [KripkeModel.modelsTheory_iff, modelsTheory_iff,
    boxTranslateModTheory, Set.forall_mem_image]
  exact forall₂_congr fun s _ ↦ M.modelsSequent_boxTranslateMod_iff hmono s

end IntuitionisticModel

/-- Faithfulness of the optimized G\"odel translation omitting $\Box$ before monotonic
connectives in `M_conn`. -/
theorem intuitionisticEntails_iff_semanticallyEntailsIn_mvs4_mod
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (Th : Set (PropSequent S P)) (s : PropSequent S P) :
    IntuitionisticEntails.{uW, uV, uC, uP} Th s ↔
      SemanticallyEntailsIn.{uW, uV, uC, uP} .mvs4
        (boxTranslateModTheory M_conn Th) (s.boxTranslateMod M_conn) := by
  constructor
  · intro h M hM hTh
    rw [← inducedIntuitionisticModel_modelsSequent_mod_iff M hM hmono s]
    exact h (inducedIntuitionisticModel M hM)
      ((inducedIntuitionisticModel_modelsTheory_mod_iff M hM hmono Th).mpr hTh)
  · intro h M hTh
    rw [← M.modelsSequent_boxTranslateMod_iff hmono s]
    exact h M.toKripkeModel M.isPreordered
      ((M.modelsTheory_boxTranslateMod_iff hmono Th).mpr hTh)

end OptimizedEmbedding

end MonotonicConnectives

section CanonicalBenchmarks

/-- Connective symbols for a canonical three-valued signature over `Fin 3`: monotonic
conjunction and disjunction together with non-monotonic {\L}ukasiewicz implication. -/
inductive ThreeValuedConn : Type
  | and
  | or
  | imp
  deriving DecidableEq, Repr

/-- Three-valued signature over `Fin 3` (`0 < 1 < 2`) combining monotonic conjunction (`min`)
and disjunction (`max`) with {\L}ukasiewicz implication. -/
def lukasiewicz3FullSignature : PropSignature.{0, 0} (Fin 3) where
  Conn := ThreeValuedConn
  arity _ := 2
  table c args := match c with
    | .and => min (args 0) (args 1)
    | .or => max (args 0) (args 1)
    | .imp =>
      if args 0 ≤ args 1 then 2
      else if args 0 = 2 ∧ args 1 = 1 then 1
      else if args 0 = 2 ∧ args 1 = 0 then 0
      else 1

theorem isMonotoneConn_and : lukasiewicz3FullSignature.IsMonotoneConn .and := by
  dsimp only [PropSignature.IsMonotoneConn, lukasiewicz3FullSignature]
  exact fun _ _ h ↦ min_le_min (h 0) (h 1)

theorem isMonotoneConn_or : lukasiewicz3FullSignature.IsMonotoneConn .or := by
  dsimp only [PropSignature.IsMonotoneConn, lukasiewicz3FullSignature]
  exact fun _ _ h ↦ max_le_max (h 0) (h 1)

theorem not_isMonotoneConn_imp : ¬ lukasiewicz3FullSignature.IsMonotoneConn .imp := by
  dsimp only [PropSignature.IsMonotoneConn, lukasiewicz3FullSignature]
  intro hmono
  have hle : ∀ i : Fin 2, (fun _ : Fin 2 ↦ (0 : Fin 3)) i ≤
      (fun i : Fin 2 ↦ if i = 0 then (2 : Fin 3) else 0) i :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have htab := hmono _ _ hle
  revert htab
  decide

/-- Nontrivial preordered two-world intuitionistic model on `Bool` (`false < true`) over
`lukasiewicz3FullSignature` with non-constant monotonic valuation across accessible worlds. -/
def twoWorldIntuitionisticModel : IntuitionisticModel.{0} lukasiewicz3FullSignature Bool where
  toKripkeModel :=
    { World := Bool
      world_nonempty := ⟨false⟩
      rel := {p : Bool × Bool | p.1 = false ∨ p.2 = true}
      val w b := match w, b with
        | false, false => 0
        | true, false => 2
        | false, true => 0
        | true, true => 1 }
  isPreordered := by
    refine ⟨KripkeModel.isReflexive_iff.mpr fun u ↦ ?_,
      KripkeModel.isTransitive_iff.mpr fun u v w huv hvw ↦ ?_⟩
    · cases u <;> simp
    · cases u <;> cases v <;> cases w <;> simp_all
  val_mono := by
    intro u v huv p
    cases u <;> cases v <;> cases p <;> simp_all

/-- Non-vacuity and sharpness benchmark on `Fin 3`: on `twoWorldIntuitionisticModel`, monotonic
conjunction and disjunction evaluate locally via `eval_conn_eq_of_isMonotoneConn`, non-monotonic
implication fails locality (`1 ≠ 2`), and the optimized translation omits outer $\Box$ before
`.and` and `.or` for a valid entailment. -/
theorem fin3_monotonic_locality_and_embedding_benchmark :
    let M := twoWorldIntuitionisticModel
    let pAndQ : PropFormula lukasiewicz3FullSignature Bool :=
      .conn .and (fun i : Fin 2 ↦ if i = 0 then .var false else .var true)
    let pImpQ : PropFormula lukasiewicz3FullSignature Bool :=
      .conn .imp (fun i : Fin 2 ↦ if i = 0 then .var false else .var true)
    let M_conn : Set ThreeValuedConn := {.and, .or}
    let s : PropSequent lukasiewicz3FullSignature Bool :=
      PropSequent.singleton (pAndQ, 2) (.var false, 2)
    Nontrivial M.toKripkeModel.World ∧ M.IsFinite ∧
      M.eval pAndQ false = 0 ∧
      M.eval pImpQ false = 1 ∧
      M.eval pImpQ false ≠ lukasiewicz3FullSignature.table .imp
        (fun i : Fin 2 ↦ M.eval (if i = 0 then .var false else .var true) false) ∧
      SemanticallyEntailsIn.{0, 0, 0, 0} .mvs4
        (boxTranslateModTheory M_conn ∅) (s.boxTranslateMod M_conn) := by
  refine ⟨inferInstanceAs (Nontrivial Bool), inferInstanceAs (Finite Bool), ?_, ?_, ?_, ?_⟩
  · have heq := twoWorldIntuitionisticModel.eval_conn_eq_of_isMonotoneConn
      isMonotoneConn_and (fun i : Fin 2 ↦ if i = 0 then .var false else .var true) false
    rw [heq]
    decide
  · refine finInf_eq_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩
      cases v <;> decide
    · exact fun _ ↦ ⟨true, Or.inl rfl, by decide⟩
  · have himp : twoWorldIntuitionisticModel.eval
        (.conn .imp (fun i : Fin 2 ↦ if i = 0 then .var false else .var true)) false = 1 := by
      refine finInf_eq_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨v, _, rfl⟩
        cases v <;> decide
      · exact fun _ ↦ ⟨true, Or.inl rfl, by decide⟩
    rw [himp]
    decide
  · have hmono : ∀ c ∈ ({.and, .or} : Set ThreeValuedConn),
        lukasiewicz3FullSignature.IsMonotoneConn c := by
      rintro c (rfl | rfl)
      · exact isMonotoneConn_and
      · exact isMonotoneConn_or
    refine (intuitionisticEntails_iff_semanticallyEntailsIn_mvs4_mod hmono ∅ _).mp ?_
    intro N _ u hante
    have hsat : N.eval
        (.conn .and (fun i : Fin 2 ↦ if i = 0 then .var false else .var true)) u = 2 :=
      hante _ rfl
    have heq := N.eval_conn_eq_of_isMonotoneConn isMonotoneConn_and
      (fun i : Fin 2 ↦ if i = 0 then .var false else .var true) u
    rw [heq] at hsat
    refine ⟨(.var false, 2), rfl, ?_⟩
    change N.eval (.var false) u = 2
    have hmin : min (N.eval (.var false) u) (N.eval (.var true) u) = 2 := by
      simpa [lukasiewicz3FullSignature] using hsat
    exact le_antisymm (Fin.le_last _) (hmin ▸ min_le_left _ _)

end CanonicalBenchmarks

end Papers.arxiv_2501_00489
