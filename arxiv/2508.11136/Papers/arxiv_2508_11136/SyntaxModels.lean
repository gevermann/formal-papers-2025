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

public import Papers.arxiv_2508_11136.SyntaxTerms

/-!
# Interpretations, Contexts, Substitutivity, and Theory Validity

This module formalizes first-order interpretations, mutual term/formula evaluation,
substitution evaluation, propositional equivalences, formula and term hole contexts,
substitutivity of equivalence and equality, and theory validity/consistency from
Richard Waldinger, *"Automating the Derivation of Unification Algorithms: A Case Study in
Deductive Program Synthesis"* (`arXiv:2508.11136`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_11136.Interp`: first-order interpretations with nonempty carrier,
  mutual evaluation `Interp.eval` and `Interp.Holds`, substitution evaluation, and free-variable
  congruence.
* `Papers.arxiv_2508_11136.FormulaHoleCtx`, `Papers.arxiv_2508_11136.TermHoleFormulaCtx`:
  syntactic contexts with formula holes and term holes, commuting substitution laws, and
  substitutivity theorems (`FormulaHoleCtx.holds_fill_congr`,
  `holds_eqF_iff_forall_termHoleCtx`, `TermHoleFormulaCtx.holds_fill_congr`).
* `Papers.arxiv_2508_11136.ModelsFormula`, `Papers.arxiv_2508_11136.IsValid`,
  `Papers.arxiv_2508_11136.Theory`, `Papers.arxiv_2508_11136.ModelsTheory`,
  `Papers.arxiv_2508_11136.ValidInTheory`, `Papers.arxiv_2508_11136.IsConsistent`.

## Source correspondence

* Subject Domain Theory, Conditionals, Models & Validity:
  `unify.tex`, lines 1070–1143 (`prop:equiv-subst`,
  `prop:eql-subst`, `prop:eq-ref`, `prop:eq-sym`, `prop:eq-trans`, `prop-cond-same`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe uC uF uR uV uW uM

/-! ### 2. Interpretations, Substitutivity, Conditionals, Models, and Validity -/

/-- First-order interpretation for signature `L` with a nonempty carrier domain. -/
structure Interp (L : Signature.{uC, uF, uR}) where
  /-- Domain of discourse of the interpretation. -/
  Carrier : Type uM
  /-- Witness that the domain of discourse is nonempty. -/
  nonempty : Nonempty Carrier
  /-- Interpretation of constant symbols. -/
  interpConst : L.Const → Carrier
  /-- Interpretation of `n`-ary function symbols. -/
  interpFunc : ∀ {n : ℕ}, L.Func n → (Fin n → Carrier) → Carrier
  /-- Interpretation of `n`-ary relation symbols. -/
  interpRel : ∀ {n : ℕ}, L.Rel n → (Fin n → Carrier) → Prop

namespace Interp

variable {L : Signature.{uC, uF, uR}} {V : Type uV} {W : Type uW}

instance (M : Interp.{uC, uF, uR, uM} L) : Nonempty M.Carrier := M.nonempty

mutual
  /-- Auxiliary mutual term evaluator lifted to `Type (max 1 uM)`. -/
  noncomputable def evalTermAux (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) :
      SynTerm L V → ULift.{1, uM} M.Carrier
    | .const c => ⟨M.interpConst c⟩
    | .var x => ⟨ρ x⟩
    | .func f args => ⟨M.interpFunc f fun i ↦ (evalTermAux M ρ (args i)).down⟩
    | .cond P t₁ t₂ =>
        ⟨@ite _ (evalFormAux M ρ P).down.down (Classical.propDecidable _)
          (evalTermAux M ρ t₁).down (evalTermAux M ρ t₂).down⟩

  /-- Auxiliary mutual formula evaluator lifted into `Type (max 1 uM)`. -/
  noncomputable def evalFormAux (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) :
      SynFormula L V → ULift.{uM, 1} (PLift Prop)
    | .trueF => ⟨⟨True⟩⟩
    | .falseF => ⟨⟨False⟩⟩
    | .rel r args => ⟨⟨M.interpRel r fun i ↦ (evalTermAux M ρ (args i)).down⟩⟩
    | .eqF t₁ t₂ => ⟨⟨(evalTermAux M ρ t₁).down = (evalTermAux M ρ t₂).down⟩⟩
    | .notF P => ⟨⟨¬ (evalFormAux M ρ P).down.down⟩⟩
    | .andF P Q => ⟨⟨(evalFormAux M ρ P).down.down ∧ (evalFormAux M ρ Q).down.down⟩⟩
    | .orF P Q => ⟨⟨(evalFormAux M ρ P).down.down ∨ (evalFormAux M ρ Q).down.down⟩⟩
    | .impF P Q => ⟨⟨(evalFormAux M ρ P).down.down → (evalFormAux M ρ Q).down.down⟩⟩
    | .impByF P Q => ⟨⟨(evalFormAux M ρ Q).down.down → (evalFormAux M ρ P).down.down⟩⟩
    | .iffF P Q => ⟨⟨(evalFormAux M ρ P).down.down ↔ (evalFormAux M ρ Q).down.down⟩⟩
end

/-- Evaluate a term `t` in interpretation `M` under valuation `ρ`. -/
noncomputable def eval (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (t : SynTerm L V) : M.Carrier :=
  (evalTermAux M ρ t).down

/-- Truth of a formula `F` in interpretation `M` under valuation `ρ`. -/
def Holds (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (F : SynFormula L V) : Prop :=
  (evalFormAux M ρ F).down.down

/-- Evaluation of a constant symbol. -/
@[simp, grind =]
theorem eval_const (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (c : L.Const) :
    M.eval ρ (.const c) = M.interpConst c := rfl

/-- Evaluation of a variable. -/
@[simp, grind =]
theorem eval_var (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (x : V) :
    M.eval ρ (.var x) = ρ x := rfl

/-- Evaluation of an `n`-ary function application. -/
@[simp, grind =]
theorem eval_func (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {n : ℕ} (f : L.Func n)
    (args : Fin n → SynTerm L V) :
    M.eval ρ (.func f args) = M.interpFunc f fun i ↦ M.eval ρ (args i) := rfl

/-- Evaluation of a conditional term `cond P t₁ t₂`. -/
@[simp, grind =]
theorem eval_cond (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (P : SynFormula L V)
    (t₁ t₂ : SynTerm L V) :
    M.eval ρ (.cond P t₁ t₂) =
      @ite _ (M.Holds ρ P) (Classical.propDecidable _) (M.eval ρ t₁) (M.eval ρ t₂) := rfl

/-- Same-branch property of conditional terms (`prop-cond-same`): `cond P t t` evaluates to `t`. -/
theorem eval_cond_same (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (P : SynFormula L V)
    (t : SynTerm L V) : M.eval ρ (.cond P t t) = M.eval ρ t := by
  rw [eval_cond]; split_ifs <;> rfl

/-- Truth table for `trueF`. -/
@[simp, grind =]
theorem holds_trueF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) :
    M.Holds ρ (.trueF : SynFormula L V) ↔ True := by
  change (evalFormAux M ρ .trueF).down.down ↔ True
  rw [evalFormAux]

/-- Truth table for `falseF`. -/
@[simp, grind =]
theorem holds_falseF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) :
    M.Holds ρ (.falseF : SynFormula L V) ↔ False := by
  change (evalFormAux M ρ .falseF).down.down ↔ False
  rw [evalFormAux]

/-- Truth table for `n`-ary relation symbols. -/
@[simp, grind =]
theorem holds_rel (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {n : ℕ} (r : L.Rel n)
    (args : Fin n → SynTerm L V) :
    M.Holds ρ (.rel r args) ↔ M.interpRel r fun i ↦ M.eval ρ (args i) := Iff.rfl

/-- Truth table for term equality `t₁ = t₂`. -/
@[simp, grind =]
theorem holds_eqF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (t₁ t₂ : SynTerm L V) :
    M.Holds ρ (.eqF t₁ t₂) ↔ M.eval ρ t₁ = M.eval ρ t₂ := Iff.rfl

/-- Truth table for negation `¬ P`. -/
@[simp, grind =]
theorem holds_notF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (P : SynFormula L V) :
    M.Holds ρ (.notF P) ↔ ¬ M.Holds ρ P := by
  change (evalFormAux M ρ (.notF P)).down.down ↔ _
  rw [evalFormAux]
  rfl

/-- Truth table for conjunction `P ∧ Q`. -/
@[simp, grind =]
theorem holds_andF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P Q : SynFormula L V) :
    M.Holds ρ (.andF P Q) ↔ M.Holds ρ P ∧ M.Holds ρ Q := by
  change (evalFormAux M ρ (.andF P Q)).down.down ↔ _
  rw [evalFormAux]
  rfl

/-- Truth table for disjunction `P ∨ Q`. -/
@[simp, grind =]
theorem holds_orF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P Q : SynFormula L V) :
    M.Holds ρ (.orF P Q) ↔ M.Holds ρ P ∨ M.Holds ρ Q := by
  change (evalFormAux M ρ (.orF P Q)).down.down ↔ _
  rw [evalFormAux]
  rfl

/-- Truth table for implication `P ⇒ Q`. -/
@[simp, grind =]
theorem holds_impF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P Q : SynFormula L V) :
    M.Holds ρ (.impF P Q) ↔ (M.Holds ρ P → M.Holds ρ Q) := by
  change (evalFormAux M ρ (.impF P Q)).down.down ↔ _
  rw [evalFormAux]
  rfl

/-- Truth table for reverse implication `P ⇐ Q`. -/
@[simp, grind =]
theorem holds_impByF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P Q : SynFormula L V) :
    M.Holds ρ (.impByF P Q) ↔ (M.Holds ρ Q → M.Holds ρ P) := by
  change (evalFormAux M ρ (.impByF P Q)).down.down ↔ _
  rw [evalFormAux]
  rfl

/-- Truth table for equivalence `P ⇔ Q`. -/
@[simp, grind =]
theorem holds_iffF (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P Q : SynFormula L V) :
    M.Holds ρ (.iffF P Q) ↔ (M.Holds ρ P ↔ M.Holds ρ Q) := by
  change (evalFormAux M ρ (.iffF P Q)).down.down ↔ _
  rw [evalFormAux]
  rfl

mutual
  /-- Evaluation of a variable-substituted term `t.substVars σ`. -/
  theorem eval_substVars (M : Interp.{uC, uF, uR, uM} L) (ρ : W → M.Carrier)
      (σ : V → SynTerm L W) :
      ∀ t : SynTerm L V, M.eval ρ (t.substVars σ) = M.eval (fun x ↦ M.eval ρ (σ x)) t
    | .const _ => rfl
    | .var _ => rfl
    | .func f args => by
        simp only [SynTerm.substVars, eval_func]
        exact congrArg (M.interpFunc f) (funext fun i ↦ eval_substVars M ρ σ (args i))
    | .cond P t₁ t₂ => by
        simp only [SynTerm.substVars, eval_cond]
        rw [eval_substVars M ρ σ t₁, eval_substVars M ρ σ t₂,
          propext (holds_substVars M ρ σ P)]

  /-- Truth of a variable-substituted formula `F.substVars σ`. -/
  theorem holds_substVars (M : Interp.{uC, uF, uR, uM} L) (ρ : W → M.Carrier)
      (σ : V → SynTerm L W) :
      ∀ F : SynFormula L V, M.Holds ρ (F.substVars σ) ↔ M.Holds (fun x ↦ M.eval ρ (σ x)) F
    | .trueF => by simp [SynFormula.substVars]
    | .falseF => by simp [SynFormula.substVars]
    | .rel r args => by
        simp only [SynFormula.substVars, holds_rel]
        rw [show (fun i ↦ M.eval ρ ((args i).substVars σ)) =
          (fun i ↦ M.eval (fun x ↦ M.eval ρ (σ x)) (args i)) from
          funext fun i ↦ eval_substVars M ρ σ (args i)]
    | .eqF t₁ t₂ => by simp only [SynFormula.substVars, holds_eqF, eval_substVars]
    | .notF P => by
        simp only [SynFormula.substVars, holds_notF]
        exact not_congr (holds_substVars M ρ σ P)
    | .andF P Q => by
        simp only [SynFormula.substVars, holds_andF]
        exact and_congr (holds_substVars M ρ σ P) (holds_substVars M ρ σ Q)
    | .orF P Q => by
        simp only [SynFormula.substVars, holds_orF]
        exact or_congr (holds_substVars M ρ σ P) (holds_substVars M ρ σ Q)
    | .impF P Q => by
        simp only [SynFormula.substVars, holds_impF]
        exact imp_congr (holds_substVars M ρ σ P) (holds_substVars M ρ σ Q)
    | .impByF P Q => by
        simp only [SynFormula.substVars, holds_impByF]
        exact imp_congr (holds_substVars M ρ σ Q) (holds_substVars M ρ σ P)
    | .iffF P Q => by
        simp only [SynFormula.substVars, holds_iffF]
        exact iff_congr (holds_substVars M ρ σ P) (holds_substVars M ρ σ Q)
end

/-- Substitution evaluation lemma for terms: evaluating `t.apply θ` under `ρ` equals evaluating
`t` under `x ↦ M.eval ρ (θ x)`. -/
theorem eval_apply (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (t : SynTerm L V)
    (θ : TermSubst L V) :
    M.eval ρ (t.apply θ) = M.eval (fun x ↦ M.eval ρ (θ x)) t :=
  eval_substVars M ρ θ t

/-- Substitution evaluation lemma for formulas: `F.apply θ` holds under `ρ` iff `F` holds under
`x ↦ M.eval ρ (θ x)`. -/
theorem holds_apply (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (F : SynFormula L V)
    (θ : TermSubst L V) :
    M.Holds ρ (F.apply θ) ↔ M.Holds (fun x ↦ M.eval ρ (θ x)) F :=
  holds_substVars M ρ θ F

mutual
  /-- Term evaluation depends only on the values assigned to `t.freeVars`. -/
  theorem eval_congr_freeVars (M : Interp.{uC, uF, uR, uM} L) {ρ₁ ρ₂ : V → M.Carrier} :
      ∀ {t : SynTerm L V}, (∀ x ∈ t.freeVars, ρ₁ x = ρ₂ x) → M.eval ρ₁ t = M.eval ρ₂ t
    | .const _, _ => rfl
    | .var x, h => h x (Set.mem_singleton x)
    | .func f args, h => by
        simp only [eval_func]
        exact congrArg (M.interpFunc f) (funext fun i ↦ eval_congr_freeVars M fun x hx ↦
          h x (by rw [SynTerm.freeVars]; exact Set.mem_iUnion.mpr ⟨i, hx⟩))
    | .cond P t₁ t₂, h => by
        simp only [eval_cond]
        have hP := holds_congr_freeVars M (F := P) fun x hx ↦ h x (Or.inl (Or.inl hx))
        rw [eval_congr_freeVars M (t := t₁) fun x hx ↦ h x (Or.inl (Or.inr hx)),
          eval_congr_freeVars M (t := t₂) fun x hx ↦ h x (Or.inr hx), propext hP]

  /-- Formula truth depends only on the values assigned to `F.freeVars`. -/
  theorem holds_congr_freeVars (M : Interp.{uC, uF, uR, uM} L) {ρ₁ ρ₂ : V → M.Carrier} :
      ∀ {F : SynFormula L V}, (∀ x ∈ F.freeVars, ρ₁ x = ρ₂ x) → (M.Holds ρ₁ F ↔ M.Holds ρ₂ F)
    | .trueF, _ | .falseF, _ => Iff.rfl
    | .rel r args, h => by
        simp only [holds_rel]
        rw [show (fun i ↦ M.eval ρ₁ (args i)) = (fun i ↦ M.eval ρ₂ (args i)) from
          funext fun i ↦ eval_congr_freeVars M fun x hx ↦
            h x (by rw [SynFormula.freeVars]; exact Set.mem_iUnion.mpr ⟨i, hx⟩)]
    | .eqF t₁ t₂, h => by
        simp only [holds_eqF,
          eval_congr_freeVars M (t := t₁) fun x hx ↦ h x (Or.inl hx),
          eval_congr_freeVars M (t := t₂) fun x hx ↦ h x (Or.inr hx)]
    | .notF P, h => by
        simp only [holds_notF]
        exact not_congr (holds_congr_freeVars M h)
    | .andF P Q, h => by
        simp only [holds_andF]
        exact and_congr (holds_congr_freeVars M fun x hx ↦ h x (Or.inl hx))
          (holds_congr_freeVars M fun x hx ↦ h x (Or.inr hx))
    | .orF P Q, h => by
        simp only [holds_orF]
        exact or_congr (holds_congr_freeVars M fun x hx ↦ h x (Or.inl hx))
          (holds_congr_freeVars M fun x hx ↦ h x (Or.inr hx))
    | .impF P Q, h => by
        simp only [holds_impF]
        exact imp_congr (holds_congr_freeVars M fun x hx ↦ h x (Or.inl hx))
          (holds_congr_freeVars M fun x hx ↦ h x (Or.inr hx))
    | .impByF P Q, h => by
        simp only [holds_impByF]
        exact imp_congr (holds_congr_freeVars M fun x hx ↦ h x (Or.inr hx))
          (holds_congr_freeVars M fun x hx ↦ h x (Or.inl hx))
    | .iffF P Q, h => by
        simp only [holds_iffF]
        exact iff_congr (holds_congr_freeVars M fun x hx ↦ h x (Or.inl hx))
          (holds_congr_freeVars M fun x hx ↦ h x (Or.inr hx))
end

end Interp

section SemanticsAndContexts

variable {L : Signature.{uC, uF, uR}} {V : Type uV}

/-- Formula `F` is true in interpretation `M` if it holds under every variable valuation. -/
def ModelsFormula (M : Interp.{uC, uF, uR, uM} L) (F : SynFormula L V) : Prop :=
  ∀ ρ : V → M.Carrier, M.Holds ρ F

/-- Unfolding characterization of `ModelsFormula`. -/
@[simp, grind =]
theorem modelsFormula_iff (M : Interp.{uC, uF, uR, uM} L) (F : SynFormula L V) :
    ModelsFormula M F ↔ ∀ ρ : V → M.Carrier, M.Holds ρ F := Iff.rfl

/-- If `F` holds universally in `M`, then every proper substitution instance `F.apply θ` also
holds universally in `M`. -/
theorem ModelsFormula.apply {M : Interp.{uC, uF, uR, uM} L} {F : SynFormula L V}
    (hF : ModelsFormula M F) (θ : TermSubst L V) : ModelsFormula M (F.apply θ) :=
  fun ρ ↦ (M.holds_apply ρ F θ).mpr (hF _)

/-- Formula `F` is logically valid (in carrier universe `uM`) if it holds in every
interpretation. -/
def IsValid (F : SynFormula L V) : Prop :=
  ∀ M : Interp.{uC, uF, uR, uM} L, ModelsFormula M F

/-- Unfolding characterization of `IsValid`. -/
@[simp, grind =]
theorem isValid_iff (F : SynFormula L V) :
    IsValid.{uC, uF, uR, uV, uM} F ↔ ∀ M : Interp.{uC, uF, uR, uM} L, ModelsFormula M F := Iff.rfl

/-- Propositional double-negation equivalence `¬(¬P) ⇔ P`. -/
theorem holds_not_not_iff (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P : SynFormula L V) :
    M.Holds ρ (.notF (.notF P)) ↔ M.Holds ρ P := by
  classical simp only [Interp.holds_notF, not_not]

/-- Propositional implication equivalence `(P₁ ⇒ P₂) ⇔ (¬P₁ ∨ P₂)`. -/
theorem holds_impF_iff_not_or (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P₁ P₂ : SynFormula L V) :
    M.Holds ρ (.impF P₁ P₂) ↔ M.Holds ρ (.orF (.notF P₁) P₂) := by
  classical simp only [Interp.holds_impF, Interp.holds_orF, Interp.holds_notF, imp_iff_not_or]

/-- Equivalence sentence `(P₁ ⇔ P₂)` is equivalent to `(P₁ ⇒ P₂) ∧ (P₂ ⇒ P₁)`. -/
theorem holds_iffF_iff_imp_and_imp (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P₁ P₂ : SynFormula L V) :
    M.Holds ρ (.iffF P₁ P₂) ↔ M.Holds ρ (.andF (.impF P₁ P₂) (.impF P₂ P₁)) := by
  simp only [Interp.holds_iffF, Interp.holds_andF, Interp.holds_impF,
    iff_iff_implies_and_implies]

/-- Equivalence sentence `(P₁ ⇔ P₂)` is equivalent to `(¬P₁ ∨ P₂) ∧ (¬P₂ ∨ P₁)`. -/
theorem holds_iffF_iff_clausal (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P₁ P₂ : SynFormula L V) :
    M.Holds ρ (.iffF P₁ P₂) ↔
      M.Holds ρ (.andF (.orF (.notF P₁) P₂) (.orF (.notF P₂) P₁)) := by
  classical
  simp only [Interp.holds_iffF, Interp.holds_andF, Interp.holds_orF, Interp.holds_notF]
  tauto

/-- Equivalence sentence `(P₁ ⇔ P₂)` is equivalent to `(P₁ ∧ P₂) ∨ (¬P₁ ∧ ¬P₂)`. -/
theorem holds_iffF_iff_dnf (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (P₁ P₂ : SynFormula L V) :
    M.Holds ρ (.iffF P₁ P₂) ↔
      M.Holds ρ (.orF (.andF P₁ P₂) (.andF (.notF P₁) (.notF P₂))) := by
  classical
  simp only [Interp.holds_iffF, Interp.holds_orF, Interp.holds_andF, Interp.holds_notF]
  tauto

mutual
  /-- Term context containing zero, one, or more formula holes (via conditional tests). -/
  inductive FormulaHoleTermCtx (L : Signature.{uC, uF, uR}) (V : Type uV) :
      Type (max uC uF uR uV)
    /-- Constant symbol. -/
    | const (c : L.Const) : FormulaHoleTermCtx L V
    /-- Variable symbol. -/
    | var (x : V) : FormulaHoleTermCtx L V
    /-- Function application on term contexts. -/
    | func {n : ℕ} (f : L.Func n) (args : Fin n → FormulaHoleTermCtx L V) :
        FormulaHoleTermCtx L V
    /-- Conditional term context with formula-hole test and term-context branches. -/
    | cond (test : FormulaHoleCtx L V) (thenBr elseBr : FormulaHoleTermCtx L V) :
        FormulaHoleTermCtx L V

  /-- Formula context `S⟨·⟩` containing zero, one, or more formula holes `hole`. -/
  inductive FormulaHoleCtx (L : Signature.{uC, uF, uR}) (V : Type uV) :
      Type (max uC uF uR uV)
    /-- Placeholder hole to be filled with a formula. -/
    | hole : FormulaHoleCtx L V
    /-- Truth constant. -/
    | trueF : FormulaHoleCtx L V
    /-- Falsity constant. -/
    | falseF : FormulaHoleCtx L V
    /-- Relation symbol applied to term contexts. -/
    | rel {n : ℕ} (r : L.Rel n) (args : Fin n → FormulaHoleTermCtx L V) : FormulaHoleCtx L V
    /-- Equality of two term contexts. -/
    | eqF (lhs rhs : FormulaHoleTermCtx L V) : FormulaHoleCtx L V
    /-- Negation of a formula context. -/
    | notF (sub : FormulaHoleCtx L V) : FormulaHoleCtx L V
    /-- Conjunction of formula contexts. -/
    | andF (lhs rhs : FormulaHoleCtx L V) : FormulaHoleCtx L V
    /-- Disjunction of formula contexts. -/
    | orF (lhs rhs : FormulaHoleCtx L V) : FormulaHoleCtx L V
    /-- Implication of formula contexts. -/
    | impF (lhs rhs : FormulaHoleCtx L V) : FormulaHoleCtx L V
    /-- Reverse implication of formula contexts. -/
    | impByF (lhs rhs : FormulaHoleCtx L V) : FormulaHoleCtx L V
    /-- Equivalence of formula contexts. -/
    | iffF (lhs rhs : FormulaHoleCtx L V) : FormulaHoleCtx L V
end

mutual
  /-- Fill all formula holes in a term context with formula `P`. -/
  def FormulaHoleTermCtx.fill (P : SynFormula L V) : FormulaHoleTermCtx L V → SynTerm L V
    | .const c => .const c
    | .var x => .var x
    | .func f args => .func f fun i ↦ (args i).fill P
    | .cond test t₁ t₂ => .cond (test.fill P) (t₁.fill P) (t₂.fill P)

  /-- Fill all formula holes in `S⟨·⟩` with formula `P`. -/
  def FormulaHoleCtx.fill (P : SynFormula L V) : FormulaHoleCtx L V → SynFormula L V
    | .hole => P
    | .trueF => .trueF
    | .falseF => .falseF
    | .rel r args => .rel r fun i ↦ (args i).fill P
    | .eqF t₁ t₂ => .eqF (t₁.fill P) (t₂.fill P)
    | .notF Q => .notF (Q.fill P)
    | .andF Q₁ Q₂ => .andF (Q₁.fill P) (Q₂.fill P)
    | .orF Q₁ Q₂ => .orF (Q₁.fill P) (Q₂.fill P)
    | .impF Q₁ Q₂ => .impF (Q₁.fill P) (Q₂.fill P)
    | .impByF Q₁ Q₂ => .impByF (Q₁.fill P) (Q₂.fill P)
    | .iffF Q₁ Q₂ => .iffF (Q₁.fill P) (Q₂.fill P)
end

mutual
  /-- Embed an ordinary term into `FormulaHoleTermCtx` with zero holes. -/
  def FormulaHoleTermCtx.ofTerm : SynTerm L V → FormulaHoleTermCtx L V
    | .const c => .const c
    | .var x => .var x
    | .func f args => .func f fun i ↦ FormulaHoleTermCtx.ofTerm (args i)
    | .cond P t₁ t₂ =>
        .cond (FormulaHoleCtx.ofFormula P) (FormulaHoleTermCtx.ofTerm t₁)
          (FormulaHoleTermCtx.ofTerm t₂)

  /-- Embed an ordinary formula into `FormulaHoleCtx` with zero holes. -/
  def FormulaHoleCtx.ofFormula : SynFormula L V → FormulaHoleCtx L V
    | .trueF => .trueF
    | .falseF => .falseF
    | .rel r args => .rel r fun i ↦ FormulaHoleTermCtx.ofTerm (args i)
    | .eqF t₁ t₂ => .eqF (FormulaHoleTermCtx.ofTerm t₁) (FormulaHoleTermCtx.ofTerm t₂)
    | .notF Q => .notF (FormulaHoleCtx.ofFormula Q)
    | .andF Q₁ Q₂ => .andF (FormulaHoleCtx.ofFormula Q₁) (FormulaHoleCtx.ofFormula Q₂)
    | .orF Q₁ Q₂ => .orF (FormulaHoleCtx.ofFormula Q₁) (FormulaHoleCtx.ofFormula Q₂)
    | .impF Q₁ Q₂ => .impF (FormulaHoleCtx.ofFormula Q₁) (FormulaHoleCtx.ofFormula Q₂)
    | .impByF Q₁ Q₂ => .impByF (FormulaHoleCtx.ofFormula Q₁) (FormulaHoleCtx.ofFormula Q₂)
    | .iffF Q₁ Q₂ => .iffF (FormulaHoleCtx.ofFormula Q₁) (FormulaHoleCtx.ofFormula Q₂)
end

mutual
  /-- Filling `FormulaHoleTermCtx.ofTerm t` leaves `t` unchanged. -/
  @[simp]
  theorem FormulaHoleTermCtx.fill_ofTerm (P : SynFormula L V) :
      ∀ t : SynTerm L V, (FormulaHoleTermCtx.ofTerm t).fill P = t
    | .const _ | .var _ => rfl
    | .func _ args => congrArg _ (funext fun i ↦ FormulaHoleTermCtx.fill_ofTerm P (args i))
    | .cond Q t₁ t₂ =>
        congrArg3 SynTerm.cond (FormulaHoleCtx.fill_ofFormula P Q)
          (FormulaHoleTermCtx.fill_ofTerm P t₁) (FormulaHoleTermCtx.fill_ofTerm P t₂)

  /-- Filling `FormulaHoleCtx.ofFormula F` leaves `F` unchanged. -/
  @[simp]
  theorem FormulaHoleCtx.fill_ofFormula (P : SynFormula L V) :
      ∀ F : SynFormula L V, (FormulaHoleCtx.ofFormula F).fill P = F
    | .trueF | .falseF => rfl
    | .rel _ args => congrArg _ (funext fun i ↦ FormulaHoleTermCtx.fill_ofTerm P (args i))
    | .eqF t₁ t₂ =>
        congrArg₂ SynFormula.eqF (FormulaHoleTermCtx.fill_ofTerm P t₁)
          (FormulaHoleTermCtx.fill_ofTerm P t₂)
    | .notF Q => congrArg SynFormula.notF (FormulaHoleCtx.fill_ofFormula P Q)
    | .andF Q₁ Q₂ =>
        congrArg₂ SynFormula.andF (FormulaHoleCtx.fill_ofFormula P Q₁)
          (FormulaHoleCtx.fill_ofFormula P Q₂)
    | .orF Q₁ Q₂ =>
        congrArg₂ SynFormula.orF (FormulaHoleCtx.fill_ofFormula P Q₁)
          (FormulaHoleCtx.fill_ofFormula P Q₂)
    | .impF Q₁ Q₂ =>
        congrArg₂ SynFormula.impF (FormulaHoleCtx.fill_ofFormula P Q₁)
          (FormulaHoleCtx.fill_ofFormula P Q₂)
    | .impByF Q₁ Q₂ =>
        congrArg₂ SynFormula.impByF (FormulaHoleCtx.fill_ofFormula P Q₁)
          (FormulaHoleCtx.fill_ofFormula P Q₂)
    | .iffF Q₁ Q₂ =>
        congrArg₂ SynFormula.iffF (FormulaHoleCtx.fill_ofFormula P Q₁)
          (FormulaHoleCtx.fill_ofFormula P Q₂)
end

mutual
  /-- Apply a proper substitution `θ` to a `FormulaHoleTermCtx`, preserving holes. -/
  def FormulaHoleTermCtx.apply (θ : TermSubst L V) :
      FormulaHoleTermCtx L V → FormulaHoleTermCtx L V
    | .const c => .const c
    | .var x => FormulaHoleTermCtx.ofTerm (θ x)
    | .func f args => .func f fun i ↦ (args i).apply θ
    | .cond test t₁ t₂ => .cond (test.apply θ) (t₁.apply θ) (t₂.apply θ)

  /-- Apply a proper substitution `θ` to a `FormulaHoleCtx`, preserving holes. -/
  def FormulaHoleCtx.apply (θ : TermSubst L V) : FormulaHoleCtx L V → FormulaHoleCtx L V
    | .hole => .hole
    | .trueF => .trueF
    | .falseF => .falseF
    | .rel r args => .rel r fun i ↦ (args i).apply θ
    | .eqF t₁ t₂ => .eqF (t₁.apply θ) (t₂.apply θ)
    | .notF Q => .notF (Q.apply θ)
    | .andF Q₁ Q₂ => .andF (Q₁.apply θ) (Q₂.apply θ)
    | .orF Q₁ Q₂ => .orF (Q₁.apply θ) (Q₂.apply θ)
    | .impF Q₁ Q₂ => .impF (Q₁.apply θ) (Q₂.apply θ)
    | .impByF Q₁ Q₂ => .impByF (Q₁.apply θ) (Q₂.apply θ)
    | .iffF Q₁ Q₂ => .iffF (Q₁.apply θ) (Q₂.apply θ)
end

mutual
  /-- Substitution commutes with hole-filling on `FormulaHoleTermCtx`. -/
  theorem FormulaHoleTermCtx.apply_fill (P : SynFormula L V) (θ : TermSubst L V) :
      ∀ ctx : FormulaHoleTermCtx L V,
        (ctx.fill P).apply θ = (ctx.apply θ).fill (P.apply θ)
    | .const _ => rfl
    | .var x => (FormulaHoleTermCtx.fill_ofTerm (P.apply θ) (θ x)).symm
    | .func _ args => congrArg _ (funext fun i ↦ (args i).apply_fill P θ)
    | .cond test t₁ t₂ =>
        congrArg3 SynTerm.cond (test.apply_fill P θ)
          (t₁.apply_fill P θ) (t₂.apply_fill P θ)

  /-- Substitution commutes with hole-filling on `FormulaHoleCtx`. -/
  @[simp]
  theorem FormulaHoleCtx.apply_fill (ctx : FormulaHoleCtx L V) (P : SynFormula L V)
      (θ : TermSubst L V) :
      (ctx.fill P).apply θ = (ctx.apply θ).fill (P.apply θ) :=
    match ctx with
    | .hole | .trueF | .falseF => rfl
    | .rel _ args => congrArg _ (funext fun i ↦ FormulaHoleTermCtx.apply_fill P θ (args i))
    | .eqF t₁ t₂ =>
        congrArg₂ SynFormula.eqF (FormulaHoleTermCtx.apply_fill P θ t₁)
          (FormulaHoleTermCtx.apply_fill P θ t₂)
    | .notF Q => congrArg SynFormula.notF (Q.apply_fill P θ)
    | .andF Q₁ Q₂ => congrArg₂ SynFormula.andF (Q₁.apply_fill P θ) (Q₂.apply_fill P θ)
    | .orF Q₁ Q₂ => congrArg₂ SynFormula.orF (Q₁.apply_fill P θ) (Q₂.apply_fill P θ)
    | .impF Q₁ Q₂ => congrArg₂ SynFormula.impF (Q₁.apply_fill P θ) (Q₂.apply_fill P θ)
    | .impByF Q₁ Q₂ => congrArg₂ SynFormula.impByF (Q₁.apply_fill P θ) (Q₂.apply_fill P θ)
    | .iffF Q₁ Q₂ => congrArg₂ SynFormula.iffF (Q₁.apply_fill P θ) (Q₂.apply_fill P θ)
end

mutual
  /-- Substitutivity of equivalent formulas inside `FormulaHoleTermCtx`. -/
  theorem FormulaHoleTermCtx.eval_fill_congr (M : Interp.{uC, uF, uR, uM} L)
      (ρ : V → M.Carrier) {P₁ P₂ : SynFormula L V} (hP : M.Holds ρ P₁ ↔ M.Holds ρ P₂) :
      ∀ ctx : FormulaHoleTermCtx L V, M.eval ρ (ctx.fill P₁) = M.eval ρ (ctx.fill P₂)
    | .const _ | .var _ => by simp [FormulaHoleTermCtx.fill]
    | .func f args => by
        simp only [FormulaHoleTermCtx.fill, Interp.eval_func]
        exact congrArg (M.interpFunc f)
          (funext fun i ↦ (args i).eval_fill_congr M ρ hP)
    | .cond test t₁ t₂ => by
        simp only [FormulaHoleTermCtx.fill, Interp.eval_cond]
        rw [t₁.eval_fill_congr M ρ hP, t₂.eval_fill_congr M ρ hP,
          propext (test.holds_fill_congr M ρ hP)]

  /-- Substitutivity property of equivalence (`prop:equiv-subst`): replacing occurrences of `P₁`
  with an equivalent formula `P₂` inside any formula context preserves truth in `(M, ρ)`. -/
  theorem FormulaHoleCtx.holds_fill_congr (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
      {P₁ P₂ : SynFormula L V} (hP : M.Holds ρ P₁ ↔ M.Holds ρ P₂) :
      ∀ ctx : FormulaHoleCtx L V, M.Holds ρ (ctx.fill P₁) ↔ M.Holds ρ (ctx.fill P₂)
    | .hole => hP
    | .trueF | .falseF => Iff.rfl
    | .rel r args => by
        simp only [FormulaHoleCtx.fill, Interp.holds_rel]
        have hargs : (fun i ↦ M.eval ρ ((args i).fill P₁)) =
            (fun i ↦ M.eval ρ ((args i).fill P₂)) :=
          funext fun i ↦ (args i).eval_fill_congr M ρ hP
        rw [hargs]
    | .eqF t₁ t₂ => by
        simp only [FormulaHoleCtx.fill, Interp.holds_eqF,
          t₁.eval_fill_congr M ρ hP, t₂.eval_fill_congr M ρ hP]
    | .notF Q => by
        simp only [FormulaHoleCtx.fill, Interp.holds_notF]
        exact not_congr (Q.holds_fill_congr M ρ hP)
    | .andF Q₁ Q₂ => by
        simp only [FormulaHoleCtx.fill, Interp.holds_andF]
        exact and_congr (Q₁.holds_fill_congr M ρ hP) (Q₂.holds_fill_congr M ρ hP)
    | .orF Q₁ Q₂ => by
        simp only [FormulaHoleCtx.fill, Interp.holds_orF]
        exact or_congr (Q₁.holds_fill_congr M ρ hP) (Q₂.holds_fill_congr M ρ hP)
    | .impF Q₁ Q₂ => by
        simp only [FormulaHoleCtx.fill, Interp.holds_impF]
        exact imp_congr (Q₁.holds_fill_congr M ρ hP) (Q₂.holds_fill_congr M ρ hP)
    | .impByF Q₁ Q₂ => by
        simp only [FormulaHoleCtx.fill, Interp.holds_impByF]
        exact imp_congr (Q₂.holds_fill_congr M ρ hP) (Q₁.holds_fill_congr M ρ hP)
    | .iffF Q₁ Q₂ => by
        simp only [FormulaHoleCtx.fill, Interp.holds_iffF]
        exact iff_congr (Q₁.holds_fill_congr M ρ hP) (Q₂.holds_fill_congr M ρ hP)
end

/-- Term context with zero, one, or more term holes (represented by `none : Option V`). -/
structure TermHoleTermCtx (L : Signature.{uC, uF, uR}) (V : Type uV) where
  /-- Underlying term over `Option V`, where `none` marks the term hole. -/
  raw : SynTerm L (Option V)

/-- Formula context `P⟨·⟩` with zero, one, or more term holes (represented by
`none : Option V`). -/
structure TermHoleFormulaCtx (L : Signature.{uC, uF, uR}) (V : Type uV) where
  /-- Underlying formula over `Option V`, where `none` marks the term hole. -/
  raw : SynFormula L (Option V)

/-- Single term hole `□`. -/
def TermHoleTermCtx.hole : TermHoleTermCtx L V := ⟨.var none⟩

/-- Embed a hole-free term into `TermHoleTermCtx`. -/
def TermHoleTermCtx.ofTerm (t : SynTerm L V) : TermHoleTermCtx L V :=
  ⟨t.substVars fun x ↦ .var (some x)⟩

/-- Embed a hole-free formula into `TermHoleFormulaCtx`. -/
def TermHoleFormulaCtx.ofFormula (F : SynFormula L V) : TermHoleFormulaCtx L V :=
  ⟨F.substVars fun x ↦ .var (some x)⟩

/-- Fill all term holes in a `TermHoleTermCtx` with term `s`. -/
def TermHoleTermCtx.fill (ctx : TermHoleTermCtx L V) (s : SynTerm L V) : SynTerm L V :=
  ctx.raw.substVars (Option.elim · s SynTerm.var)

/-- Fill all term holes in a `TermHoleFormulaCtx` with term `s`. -/
def TermHoleFormulaCtx.fill (ctx : TermHoleFormulaCtx L V) (s : SynTerm L V) : SynFormula L V :=
  ctx.raw.substVars (Option.elim · s SynTerm.var)

/-- Apply a substitution `θ` to the non-hole variables of `TermHoleFormulaCtx`. -/
def TermHoleFormulaCtx.apply (ctx : TermHoleFormulaCtx L V) (θ : TermSubst L V) :
    TermHoleFormulaCtx L V :=
  ⟨ctx.raw.substVars (Option.elim · (.var none) fun x ↦ (θ x).substVars fun y ↦ .var (some y))⟩

/-- Substitution commutes with hole-filling on `TermHoleFormulaCtx`. -/
@[simp]
theorem TermHoleFormulaCtx.apply_fill (ctx : TermHoleFormulaCtx L V) (s : SynTerm L V)
    (θ : TermSubst L V) :
    (ctx.fill s).apply θ = (ctx.apply θ).fill (s.apply θ) := by
  change (ctx.raw.substVars _).substVars θ = (ctx.raw.substVars _).substVars _
  rw [SynFormula.substVars_substVars, SynFormula.substVars_substVars]
  refine congrArg ctx.raw.substVars (funext fun o ↦ ?_)
  cases o with
  | none => rfl
  | some x =>
      change θ x = ((θ x).substVars fun y ↦ .var (some y)).substVars (Option.elim · (s.apply θ) _)
      rw [SynTerm.substVars_substVars]
      exact (θ x).substVars_var.symm

/-- Substitutivity property of equality (`prop:eql-subst`): two terms evaluate equally in `(M, ρ)`
iff every formula context `P⟨·⟩` has identical truth values on `t₁` and `t₂`. -/
theorem holds_eqF_iff_forall_termHoleCtx (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (t₁ t₂ : SynTerm L V) :
    M.Holds ρ (.eqF t₁ t₂) ↔
      ∀ ctx : TermHoleFormulaCtx L V, M.Holds ρ (ctx.fill t₁) ↔ M.Holds ρ (ctx.fill t₂) := by
  constructor
  · intro heq ctx
    rw [Interp.holds_eqF] at heq
    change M.Holds ρ (ctx.raw.substVars _) ↔ M.Holds ρ (ctx.raw.substVars _)
    rw [M.holds_substVars, M.holds_substVars]
    have hval : (fun o : Option V ↦ M.eval ρ (Option.elim o t₁ SynTerm.var)) =
        (fun o : Option V ↦ M.eval ρ (Option.elim o t₂ SynTerm.var)) :=
      funext fun o ↦ by cases o; exacts [heq, rfl]
    rw [hval]
  · intro hctx
    let ctx : TermHoleFormulaCtx L V :=
      ⟨.eqF (.var none) (t₁.substVars fun x ↦ .var (some x))⟩
    have h := hctx ctx
    have hfill : ∀ s : SynTerm L V, ctx.fill s = .eqF s t₁ := fun s ↦ by
      change SynFormula.eqF s ((t₁.substVars _).substVars _) = .eqF s t₁
      rw [SynTerm.substVars_substVars]
      exact congrArg (SynFormula.eqF s) t₁.substVars_var
    rw [hfill t₁, hfill t₂, Interp.holds_eqF, Interp.holds_eqF] at h
    rw [Interp.holds_eqF]
    exact (h.mp rfl).symm

/-- Direct equality substitutivity in any `TermHoleFormulaCtx`. -/
theorem TermHoleFormulaCtx.holds_fill_congr (ctx : TermHoleFormulaCtx L V)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {t₁ t₂ : SynTerm L V}
    (heq : M.eval ρ t₁ = M.eval ρ t₂) :
    M.Holds ρ (ctx.fill t₁) ↔ M.Holds ρ (ctx.fill t₂) :=
  (holds_eqF_iff_forall_termHoleCtx M ρ t₁ t₂).mp
    ((Interp.holds_eqF M ρ t₁ t₂).mpr heq) ctx

/-- Reflexivity property of equality (`prop:eq-ref`): `t = t` is valid. -/
theorem isValid_eq_refl (t : SynTerm L V) :
    IsValid.{uC, uF, uR, uV, uM} (.eqF t t) := fun _ _ ↦ by simp

/-- Symmetry property of equality (`prop:eq-sym`): `(t₁ = t₂) ⇒ (t₂ = t₁)` is valid. -/
theorem isValid_eq_symm (t₁ t₂ : SynTerm L V) :
    IsValid.{uC, uF, uR, uV, uM} (.impF (.eqF t₁ t₂) (.eqF t₂ t₁)) :=
  fun _ _ ↦ by simp only [Interp.holds_impF, Interp.holds_eqF]; exact Eq.symm

/-- Transitivity property of equality (`prop:eq-trans`):
`((t₁ = t₂) ∧ (t₂ = t₃)) ⇒ (t₁ = t₃)` is valid. -/
theorem isValid_eq_trans (t₁ t₂ t₃ : SynTerm L V) :
    IsValid.{uC, uF, uR, uV, uM} (.impF (.andF (.eqF t₁ t₂) (.eqF t₂ t₃)) (.eqF t₁ t₃)) :=
  fun _ _ ↦ by
    simp only [Interp.holds_impF, Interp.holds_andF, Interp.holds_eqF]
    exact fun ⟨h₁₂, h₂₃⟩ ↦ h₁₂.trans h₂₃

/-- A first-order theory is a set of axiom formulas. -/
abbrev Theory (L : Signature.{uC, uF, uR}) (V : Type uV) : Type (max uC uF uR uV) :=
  Set (SynFormula L V)

/-- Interpretation `M` is a model of theory `T` if every axiom in `T` holds in `M`. -/
def ModelsTheory (M : Interp.{uC, uF, uR, uM} L) (T : Theory L V) : Prop :=
  ∀ A ∈ T, ModelsFormula M A

/-- Formula `F` is valid in theory `T` if `F` holds in every model of `T`. -/
def ValidInTheory (T : Theory L V) (F : SynFormula L V) : Prop :=
  ∀ M : Interp.{uC, uF, uR, uM} L, ModelsTheory M T → ModelsFormula M F

/-- Theory `T` is consistent if it possesses at least one model. -/
def IsConsistent (T : Theory L V) : Prop :=
  ∃ M : Interp.{uC, uF, uR, uM} L, ModelsTheory M T

/-- Every logically valid formula is valid in any theory `T`. -/
theorem IsValid.validInTheory {F : SynFormula L V}
    (h : IsValid.{uC, uF, uR, uV, uM} F) (T : Theory L V) :
    ValidInTheory.{uC, uF, uR, uV, uM} T F := fun M _ ↦ h M

/-- Every axiom of `T` is valid in `T`. -/
theorem validInTheory_of_mem {T : Theory L V} {A : SynFormula L V} (hA : A ∈ T) :
    ValidInTheory.{uC, uF, uR, uV, uM} T A := fun _ hM ↦ hM A hA

end SemanticsAndContexts

end Papers.arxiv_2508_11136
