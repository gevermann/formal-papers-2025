module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hojer Key, "A SAT-centered XAI method for
   Deep Learning based Video Understanding", arXiv:2503.23870, https://arxiv.org/abs/2503.23870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23870.Defs
public import Papers.arxiv_2503_23870.Encodings

import Mathlib.Data.Finset.BooleanAlgebra

/-!
# "Why?" (Abductive) Explanations: Literal Algorithm 1 Analysis & Entailment Repair

This module formalizes the "Why?" (abductive) explanation queries and Algorithm 1 of Hojer Key,
*A SAT-centered XAI method for Deep Learning based Video Understanding* (`arXiv:2503.23870`,
Sections 1.1.2, 2.1.1, 3.3.1–3.3.2, Algorithm 1 at `main.tex:340-360`, and Section 4.1.4 at
`main.tex:382-395`):

1. **Semantic & SAT Entailment Equivalence**:
   `EntailsOutput enc feats v c E` holds iff `enc.modelCNF ++ fixFeatureSet feats enc.featVar v E
   ++ enc.outputNeCNF c` is unsatisfiable, and under `IsFaithfulEncoding enc predict` this is
   equivalent to `IsSufficientExplanation predict v E`.
2. **Literal Algorithm 1 & §3.3.2 Satisfiability Formulation (Source Discrepancy)**:
   Section 3.3.2 (`main.tex:258`) and Algorithm 1 (`main.tex:347-356`) test *satisfiability* of
   `M ∧ F' ∧ (output = c)` rather than *unsatisfiability* of `M ∧ F' ∧ (output ≠ c)`. Because
   removing unit clauses from a satisfiable CNF preserves satisfiability, the literal Algorithm 1
   unconditionally deletes every feature and returns `∅` (`whyExplanationLiteral_eq_empty`). On
   the paper's own binary threshold neuron `(x₁ ∧ x₂) ↔ y` (`main.tex:210`) with input `(1, 1)`,
   this returns `∅`, which fails to guarantee `y = 1`
   (`whyExplanationLiteral_not_sound_on_thresholdNeuron`).
3. **Repaired Algorithm 1 (Entailment / UNSAT Check)**:
   Replacing the satisfiability check on `output = c` by the unsatisfiability check on
   `output ≠ c` (matching the entailment requirement stated in Section 2.1.1, `main.tex:68`)
   yields `whyExplanationRepaired`, which is proved **sound**, **subset-minimal**, and
   **complete** (including exact reachability of every minimal abductive explanation).

## Main definitions

- `Papers.arxiv_2503_23870.EntailsOutput`
- `Papers.arxiv_2503_23870.whyLiteralCNF`
- `Papers.arxiv_2503_23870.whyNegQueryCNF`
- `Papers.arxiv_2503_23870.whyExplanationLiteral`
- `Papers.arxiv_2503_23870.whyExplanationRepaired`

## Main results

- `Papers.arxiv_2503_23870.entailsOutput_iff_not_satisfiable_neg`
- `Papers.arxiv_2503_23870.entailsOutput_iff_isSufficientExplanation`
- `Papers.arxiv_2503_23870.whyExplanationLiteral_eq_empty`
- `Papers.arxiv_2503_23870.whyExplanationLiteral_not_sound_on_thresholdNeuron`
- `Papers.arxiv_2503_23870.whyExplanationRepaired_sound`
- `Papers.arxiv_2503_23870.whyExplanationRepaired_minimal`
- `Papers.arxiv_2503_23870.whyExplanationRepaired_complete`
- `Papers.arxiv_2503_23870.whyExplanationRepaired_eq_of_minimal`
- `Papers.arxiv_2503_23870.whyExplanationRepaired_thresholdNeuron`
-/

public section

namespace Papers.arxiv_2503_23870

open Cslib.Logic.PL

variable {V F O C : Type*}

/-! ### CNF-Level Entailment and SAT Reduction (§2.1.1, `main.tex:68`) -/

/-- Fixing the video features in `E` to their values in `v` logically **entails** class `c`
under `enc` when every assignment satisfying `enc.modelCNF` and `fixFeatureSet ... E` also
satisfies `enc.outputEqCNF c`. -/
def EntailsOutput [DecidableEq F] (enc : LogicalEncoding V F O C) (feats : List F)
    (v : F → Bool) (c : C) (E : Finset F) : Prop :=
  ∀ σ : V → Bool,
    (enc.modelCNF ++ fixFeatureSet feats enc.featVar v E).eval σ = true →
      (enc.outputEqCNF c).eval σ = true

/-- Literal "Why?" SAT query `M ∧ F ∧ (output = c)` from Section 3.3.2 (`main.tex:258`) and
Algorithm 1 (`main.tex:347-352`). -/
def whyLiteralCNF [DecidableEq F] (enc : LogicalEncoding V F O C) (feats : List F)
    (v : F → Bool) (c : C) (E : Finset F) : CNF V :=
  enc.modelCNF ++ fixFeatureSet feats enc.featVar v E ++ enc.outputEqCNF c

/-- Evaluation characterization of `whyLiteralCNF`. -/
theorem eval_whyLiteralCNF_eq_true_iff [DecidableEq F] (enc : LogicalEncoding V F O C)
    (feats : List F) (v : F → Bool) (c : C) (E : Finset F) (σ : V → Bool) :
    (whyLiteralCNF enc feats v c E).eval σ = true ↔
      enc.modelCNF.eval σ = true ∧
        (fixFeatureSet feats enc.featVar v E).eval σ = true ∧
        (enc.outputEqCNF c).eval σ = true := by
  unfold whyLiteralCNF
  simp [CNF.eval_append, Bool.and_eq_true]

/-- Repaired "Why?" UNSAT query `M ∧ F ∧ (output ≠ c)` testing entailment `M ∧ F ⊨ (output = c)`.
-/
def whyNegQueryCNF [DecidableEq F] (enc : LogicalEncoding V F O C) (feats : List F)
    (v : F → Bool) (c : C) (E : Finset F) : CNF V :=
  enc.modelCNF ++ fixFeatureSet feats enc.featVar v E ++ enc.outputNeCNF c

/-- Entailment `M ∧ fix(E) ⊨ (output = c)` holds if and only if `M ∧ fix(E) ∧ (output ≠ c)` is
unsatisfiable. -/
theorem entailsOutput_iff_not_satisfiable_neg [DecidableEq F] (enc : LogicalEncoding V F O C)
    (feats : List F) (v : F → Bool) (c : C) (E : Finset F) :
    EntailsOutput enc feats v c E ↔ ¬ (whyNegQueryCNF enc feats v c E).Satisfiable := by
  unfold EntailsOutput whyNegQueryCNF CNF.Satisfiable
  simp only [CNF.eval_append, Bool.and_eq_true, not_exists, not_and]
  constructor
  · intro h σ hmf hne
    have hEq := h σ (by simp [hmf.1, hmf.2])
    have hfalse := (enc.eval_outputNeCNF_iff_not_outputEqCNF c σ).mp hne
    rw [hEq] at hfalse
    exact Bool.noConfusion hfalse
  · intro h σ hmf
    by_contra hnot
    have hfalse : (enc.outputEqCNF c).eval σ = false := Bool.eq_false_iff.mpr hnot
    exact h σ hmf ((enc.eval_outputNeCNF_iff_not_outputEqCNF c σ).mpr hfalse)

/-- Entailment is monotone in the fixed feature set `E`. -/
theorem entailsOutput_mono [DecidableEq F] {enc : LogicalEncoding V F O C} {feats : List F}
    {v : F → Bool} {c : C} {E₁ E₂ : Finset F}
    (hE₁ : ∀ f ∈ E₁, f ∈ feats) (hE₂ : ∀ f ∈ E₂, f ∈ feats) (hsub : E₁ ⊆ E₂)
    (h₁ : EntailsOutput enc feats v c E₁) :
    EntailsOutput enc feats v c E₂ := by
  intro σ hσ
  rw [CNF.eval_append, Bool.and_eq_true] at hσ
  apply h₁ σ
  rw [CNF.eval_append, Bool.and_eq_true]
  exact ⟨hσ.1, eval_fixFeatureSet_of_subset hE₁ hE₂ hsub hσ.2⟩

/-- Under a faithful encoding of `predict`, CNF entailment for `c = predict v` is equivalent to
semantic abductive sufficiency `IsSufficientExplanation predict v E`. -/
theorem entailsOutput_iff_isSufficientExplanation [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) {feats : List F} {v : F → Bool} {E : Finset F}
    (hE : ∀ f ∈ E, f ∈ feats) :
    EntailsOutput enc feats v (predict v) E ↔ IsSufficientExplanation predict v E := by
  rw [isSufficientExplanation_iff]
  constructor
  · intro hent v' hv'
    obtain ⟨σ, hmodel, hσv⟩ := hf.complete v'
    have hfix : (fixFeatureSet feats enc.featVar v E).eval σ = true := by
      rw [eval_fixFeatureSet_eq_true_iff hE]
      intro f hfE
      rw [hσv f, hv' f hfE]
    have hout : (enc.outputEqCNF (predict v)).eval σ = true :=
      hent σ (by rw [CNF.eval_append, Bool.and_eq_true]; exact ⟨hmodel, hfix⟩)
    have hcomp : σ ∘ enc.featVar = v' := funext hσv
    simpa [hcomp] using hf.predict_eq_of_eval_outputEqCNF hmodel hout
  · intro hsuff σ hσ
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    have hfix := (eval_fixFeatureSet_eq_true_iff hE σ).mp hσ.2
    have hpred : predict (σ ∘ enc.featVar) = predict v := hsuff (σ ∘ enc.featVar) hfix
    exact (hf.eval_outputEqCNF_iff_predict_eq hσ.1 (predict v)).mpr hpred

/-! ### Literal Algorithm 1 (`main.tex:340-360`) & Collapse Counterexample -/

/-- Satisfiability of the literal "Why?" CNF `M ∧ fix(E) ∧ (output = c)` is downward-monotone:
removing features never breaks satisfiability. -/
theorem whyLiteralCNF_satisfiable_of_subset [DecidableEq F] {enc : LogicalEncoding V F O C}
    {feats : List F} {v : F → Bool} {c : C} {E₁ E₂ : Finset F}
    (hE₁ : ∀ f ∈ E₁, f ∈ feats) (hE₂ : ∀ f ∈ E₂, f ∈ feats) (hsub : E₁ ⊆ E₂)
    (hsat : (whyLiteralCNF enc feats v c E₂).Satisfiable) :
    (whyLiteralCNF enc feats v c E₁).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨σ, ?_⟩
  unfold whyLiteralCNF at hσ ⊢
  simp only [CNF.eval_append, Bool.and_eq_true] at hσ ⊢
  exact ⟨⟨hσ.1.1, eval_fixFeatureSet_of_subset hE₁ hE₂ hsub hσ.1.2⟩, hσ.2⟩

/-- In particular, whenever the original input satisfies `M ∧ fix(F) ∧ (output = c)`, the empty
feature set `∅` also satisfies `whyLiteralCNF` (and the existential condition in the literal
Soundness Sketch at `main.tex:388` holds vacuously for `E = ∅`). -/
theorem whyLiteralCNF_satisfiable_empty [DecidableEq F] {enc : LogicalEncoding V F O C}
    {feats : List F} {v : F → Bool} {c : C} {E : Finset F}
    (hE : ∀ f ∈ E, f ∈ feats) (hsat : (whyLiteralCNF enc feats v c E).Satisfiable) :
    (whyLiteralCNF enc feats v c ∅).Satisfiable :=
  whyLiteralCNF_satisfiable_of_subset (fun _ hf ↦ False.elim (Finset.notMem_empty _ hf)) hE
    (Finset.empty_subset E) hsat

/-- Single loop iteration of the literal Algorithm 1 (`main.tex:350-356`): drop `f` from `E` if
`M ∧ fix(E \ {f}) ∧ (output = c)` is satisfiable. -/
noncomputable def whyLiteralStep [DecidableEq F] (enc : LogicalEncoding V F O C) (feats : List F)
    (v : F → Bool) (c : C) (E : Finset F) (f : F) : Finset F := by
  classical
  exact if (whyLiteralCNF enc feats v c (E.erase f)).Satisfiable then E.erase f else E

/-- Literal Algorithm 1 (`main.tex:340-360`): initialize `E = init` and iteratively remove each
`f ∈ order` whenever `whyLiteralCNF enc feats v c (E.erase f)` is satisfiable. -/
noncomputable def whyExplanationLiteral [DecidableEq F] (enc : LogicalEncoding V F O C)
    (feats : List F) (v : F → Bool) (c : C) (init : Finset F) (order : List F) : Finset F :=
  order.foldl (whyLiteralStep enc feats v c) init

private theorem whyLiteralStep_eq_erase_of_sat [DecidableEq F] {enc : LogicalEncoding V F O C}
    {feats : List F} {v : F → Bool} {c : C} {E : Finset F} {f : F}
    (hsat : (whyLiteralCNF enc feats v c (E.erase f)).Satisfiable) :
    whyLiteralStep enc feats v c E f = E.erase f := by
  unfold whyLiteralStep
  classical
  simp [hsat]

/-- **Collapse theorem for literal Algorithm 1 (`main.tex:340-360`)**: whenever the initial query
`M ∧ fix(init) ∧ (output = c)` is satisfiable and `order` visits every feature in `init`, the
literal Algorithm 1 unconditionally erases every feature and returns `∅`. -/
theorem whyExplanationLiteral_eq_empty [DecidableEq F] {enc : LogicalEncoding V F O C}
    {feats : List F} {v : F → Bool} {c : C} {init : Finset F} {order : List F}
    (hinit : ∀ f ∈ init, f ∈ feats) (horder : ∀ f ∈ init, f ∈ order)
    (hsat : (whyLiteralCNF enc feats v c init).Satisfiable) :
    whyExplanationLiteral enc feats v c init order = ∅ := by
  have hfold : ∀ (l : List F) (E : Finset F),
      E ⊆ init →
      (whyLiteralCNF enc feats v c E).Satisfiable →
      whyExplanationLiteral enc feats v c E l = E \ l.toFinset := by
    intro l
    induction l with
    | nil =>
      intro E _ _
      simp [whyExplanationLiteral]
    | cons f rest ih =>
      intro E hsub hsatE
      have hE : ∀ x ∈ E, x ∈ feats := fun x hx ↦ hinit x (hsub hx)
      have hEf : ∀ x ∈ E.erase f, x ∈ feats := fun x hx ↦ hE x (Finset.mem_of_mem_erase hx)
      have hsat' : (whyLiteralCNF enc feats v c (E.erase f)).Satisfiable :=
        whyLiteralCNF_satisfiable_of_subset hEf hE (Finset.erase_subset f E) hsatE
      have hstep : whyLiteralStep enc feats v c E f = E.erase f :=
        whyLiteralStep_eq_erase_of_sat hsat'
      change whyExplanationLiteral enc feats v c (whyLiteralStep enc feats v c E f) rest = _
      rw [hstep, ih (E.erase f) (Finset.Subset.trans (Finset.erase_subset f E) hsub) hsat']
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        not_or]
      tauto
  rw [hfold order init (Finset.Subset.refl init) hsat]
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and,
    not_not]
  exact horder x

/-- **Concrete refutation of literal Algorithm 1 soundness on the paper's own binary threshold
neuron (`main.tex:210`, `main.tex:340-360`)**: for `(x₁ ∧ x₂) ↔ y` with input `v = (true, true)`
predicting `y = true`,
1. all standing assumptions hold (`thresholdNeuronEncoding` is faithful and the initial query is
   satisfiable),
2. literal Algorithm 1 returns `∅`,
3. `∅` is **not** a sufficient abductive explanation (it fails to guarantee `y = true` since
   `(false, false)` predicts `false`), and
4. `{0, 1}` is the unique minimal abductive explanation. -/
theorem whyExplanationLiteral_not_sound_on_thresholdNeuron :
    let v : Fin 2 → Bool := fun _ ↦ true
    let predict : (Fin 2 → Bool) → Bool := fun x ↦ thresholdNeuronEval (x 0) (x 1)
    let feats : List (Fin 2) := List.finRange 2
    let E_lit := whyExplanationLiteral thresholdNeuronEncoding feats v true Finset.univ feats
    IsFaithfulEncoding thresholdNeuronEncoding predict ∧
      (whyLiteralCNF thresholdNeuronEncoding feats v true Finset.univ).Satisfiable ∧
      E_lit = ∅ ∧
      ¬ IsSufficientExplanation predict v E_lit ∧
      IsMinimalAbductiveExplanation predict v Finset.univ := by
  intro v predict feats E_lit
  have hfaith : IsFaithfulEncoding thresholdNeuronEncoding predict :=
    isFaithfulEncoding_thresholdNeuron
  have hinit : ∀ f ∈ (Finset.univ : Finset (Fin 2)), f ∈ feats :=
    fun f _ ↦ List.mem_finRange f
  have hsat : (whyLiteralCNF thresholdNeuronEncoding feats v true Finset.univ).Satisfiable := by
    obtain ⟨σ, hm, hv, ho⟩ := hfaith.exists_assignment_for_input v
    refine ⟨σ, ?_⟩
    unfold whyLiteralCNF
    simp only [CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨hm, ?_⟩, ?_⟩
    · rw [eval_fixFeatureSet_eq_true_iff hinit]
      intro f _
      exact hv f
    · simpa [predict, v] using ho
  have hEempty : E_lit = ∅ :=
    whyExplanationLiteral_eq_empty hinit hinit hsat
  have hnotSuff : ¬ IsSufficientExplanation predict v E_lit := by
    rw [hEempty, isSufficientExplanation_iff]
    intro hsuff
    have hcontra := hsuff (fun _ ↦ false) (fun f hf ↦ False.elim (Finset.notMem_empty f hf))
    simp [predict, v] at hcontra
  have hmin : IsMinimalAbductiveExplanation predict v Finset.univ := by
    rw [isMinimalAbductiveExplanation_iff_erase]
    refine ⟨isSufficientExplanation_univ predict v, fun f _ hsuff ↦ ?_⟩
    let v' : Fin 2 → Bool := fun i ↦ if i = f then false else true
    have hagree : ∀ g ∈ (Finset.univ : Finset (Fin 2)).erase f, v' g = v g := by
      intro g hg
      have hne : g ≠ f := (Finset.mem_erase.mp hg).1
      simp [v', v, hne]
    have hpred := (isSufficientExplanation_iff predict v _).mp hsuff v' hagree
    fin_cases f <;> simp [predict, v', v] at hpred
  exact ⟨hfaith, hsat, hEempty, hnotSuff, hmin⟩

/-! ### Repaired Algorithm 1 (Entailment / UNSAT Check): Soundness, Minimality & Completeness -/

/-- Single loop iteration of the repaired Algorithm 1: drop `f` from `E` if and only if
`M ∧ fix(E \ {f}) ∧ (output ≠ c)` is **unsatisfiable** (i.e. `E \ {f}` still entails `c`). -/
noncomputable def whyRepairedStep [DecidableEq F] (enc : LogicalEncoding V F O C) (feats : List F)
    (v : F → Bool) (c : C) (E : Finset F) (f : F) : Finset F := by
  classical
  exact if ¬ (whyNegQueryCNF enc feats v c (E.erase f)).Satisfiable then E.erase f else E

/-- Repaired Algorithm 1 ("Why?" explanation): initialize `E = init` and iteratively remove each
`f ∈ order` whenever `whyNegQueryCNF enc feats v c (E.erase f)` is unsatisfiable. -/
noncomputable def whyExplanationRepaired [DecidableEq F] (enc : LogicalEncoding V F O C)
    (feats : List F) (v : F → Bool) (c : C) (init : Finset F) (order : List F) : Finset F :=
  order.foldl (whyRepairedStep enc feats v c) init

private theorem whyRepairedStep_subset [DecidableEq F] (enc : LogicalEncoding V F O C)
    (feats : List F) (v : F → Bool) (c : C) (E : Finset F) (f : F) :
    whyRepairedStep enc feats v c E f ⊆ E := by
  unfold whyRepairedStep
  classical
  split_ifs
  · exact Finset.Subset.refl E
  · exact Finset.erase_subset f E

private theorem whyExplanationRepaired_subset [DecidableEq F] (enc : LogicalEncoding V F O C)
    (feats : List F) (v : F → Bool) (c : C) (init : Finset F) (order : List F) :
    whyExplanationRepaired enc feats v c init order ⊆ init := by
  induction order generalizing init with
  | nil => exact Finset.Subset.refl init
  | cons f rest ih =>
    exact Finset.Subset.trans (ih (whyRepairedStep enc feats v c init f))
      (whyRepairedStep_subset enc feats v c init f)

private theorem whyRepairedStep_entails [DecidableEq F] {enc : LogicalEncoding V F O C}
    {feats : List F} {v : F → Bool} {c : C} {E : Finset F} (f : F)
    (hE : EntailsOutput enc feats v c E) :
    EntailsOutput enc feats v c (whyRepairedStep enc feats v c E f) := by
  unfold whyRepairedStep
  classical
  split_ifs with hsat
  · exact hE
  · exact (entailsOutput_iff_not_satisfiable_neg enc feats v c (E.erase f)).mpr hsat

/-- **Soundness of repaired Algorithm 1 (`main.tex:386-389`)**: whenever `init` entails `c`, the
returned explanation set `E` still entails `c`. -/
theorem whyExplanationRepaired_entails [DecidableEq F] {enc : LogicalEncoding V F O C}
    {feats : List F} {v : F → Bool} {c : C} {init : Finset F} (order : List F)
    (hinit : EntailsOutput enc feats v c init) :
    EntailsOutput enc feats v c (whyExplanationRepaired enc feats v c init order) := by
  induction order generalizing init with
  | nil => exact hinit
  | cons f rest ih =>
    exact ih (whyRepairedStep_entails f hinit)

/-- **Semantic soundness of repaired Algorithm 1**: under a faithful encoding of `predict`,
starting from `Finset.univ`, the returned explanation guarantees `predict v` on all agreeing
inputs (`IsSufficientExplanation`). -/
theorem whyExplanationRepaired_sound [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) {feats : List F} (hfeats : ∀ f : F, f ∈ feats)
    (v : F → Bool) (order : List F) :
    IsSufficientExplanation predict v
      (whyExplanationRepaired enc feats v (predict v) Finset.univ order) := by
  have huniv : EntailsOutput enc feats v (predict v) Finset.univ :=
    (entailsOutput_iff_isSufficientExplanation hf fun f _ ↦ hfeats f).mpr
      (isSufficientExplanation_univ predict v)
  have hent := whyExplanationRepaired_entails order huniv
  exact (entailsOutput_iff_isSufficientExplanation hf fun f _ ↦ hfeats f).mp hent

private theorem not_entails_erase_of_mem_repaired [DecidableEq F]
    {enc : LogicalEncoding V F O C} {feats : List F} {v : F → Bool} {c : C}
    {init : Finset F} (hinit : ∀ f ∈ init, f ∈ feats) :
    ∀ (order : List F) (E : Finset F), E ⊆ init →
      ∀ f ∈ order, f ∈ whyExplanationRepaired enc feats v c E order →
        ¬ EntailsOutput enc feats v c ((whyExplanationRepaired enc feats v c E order).erase f) := by
  intro order
  induction order with
  | nil =>
    intro E _ f hf
    exact False.elim (List.not_mem_nil hf)
  | cons g rest ih =>
    intro E hEsub f hfmem hfres
    have hstep_sub : whyRepairedStep enc feats v c E g ⊆ init :=
      Finset.Subset.trans (whyRepairedStep_subset enc feats v c E g) hEsub
    rcases List.mem_cons.mp hfmem with rfl | hfrest
    · have hres_sub_step :
          whyExplanationRepaired enc feats v c (whyRepairedStep enc feats v c E f) rest ⊆
            whyRepairedStep enc feats v c E f :=
        whyExplanationRepaired_subset enc feats v c _ rest
      have hf_in_step : f ∈ whyRepairedStep enc feats v c E f := hres_sub_step hfres
      have hnot_ent_E : ¬ EntailsOutput enc feats v c (E.erase f) := by
        intro hent
        have hunsat : ¬ (whyNegQueryCNF enc feats v c (E.erase f)).Satisfiable :=
          (entailsOutput_iff_not_satisfiable_neg enc feats v c (E.erase f)).mp hent
        have hEq : whyRepairedStep enc feats v c E f = E.erase f := by
          unfold whyRepairedStep
          classical
          simp [hunsat]
        rw [hEq] at hf_in_step
        exact (Finset.mem_erase.mp hf_in_step).1 rfl
      intro hent_res
      have hres_sub_E :
          whyExplanationRepaired enc feats v c E (f :: rest) ⊆ E :=
        whyExplanationRepaired_subset enc feats v c E (f :: rest)
      have herase_sub :
          (whyExplanationRepaired enc feats v c E (f :: rest)).erase f ⊆ E.erase f :=
        Finset.erase_subset_erase f hres_sub_E
      have hcov1 : ∀ x ∈ (whyExplanationRepaired enc feats v c E (f :: rest)).erase f,
          x ∈ feats :=
        fun x hx ↦ hinit x (hEsub (hres_sub_E (Finset.mem_of_mem_erase hx)))
      have hcov2 : ∀ x ∈ E.erase f, x ∈ feats :=
        fun x hx ↦ hinit x (hEsub (Finset.mem_of_mem_erase hx))
      exact hnot_ent_E (entailsOutput_mono hcov1 hcov2 herase_sub hent_res)
    · exact ih (whyRepairedStep enc feats v c E g) hstep_sub f hfrest hfres

/-- **Minimality of repaired Algorithm 1 (`main.tex:390-393`)**: under a faithful encoding, when
`order` visits every feature in `F`, repaired Algorithm 1 returns a subset-minimal abductive
explanation (`IsMinimalAbductiveExplanation`). -/
theorem whyExplanationRepaired_minimal [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) {feats : List F} (hfeats : ∀ f : F, f ∈ feats)
    (v : F → Bool) {order : List F} (horder : ∀ f : F, f ∈ order) :
    IsMinimalAbductiveExplanation predict v
      (whyExplanationRepaired enc feats v (predict v) Finset.univ order) := by
  rw [isMinimalAbductiveExplanation_iff_erase]
  refine ⟨whyExplanationRepaired_sound hf hfeats v order, fun f hfmem hsuff ↦ ?_⟩
  have hnot := not_entails_erase_of_mem_repaired (enc := enc) (feats := feats) (v := v)
    (c := predict v) (init := Finset.univ) (fun x _ ↦ hfeats x) order Finset.univ
    (Finset.Subset.refl _) f (horder f) hfmem
  exact hnot ((entailsOutput_iff_isSufficientExplanation hf fun x _ ↦ hfeats x).mpr hsuff)

/-- **Completeness of repaired Algorithm 1 (`main.tex:390-393`)**: for any faithful encoding and
any input `v`, a minimal abductive explanation exists and is returned by `whyExplanationRepaired`
on any full feature ordering `feats`. -/
theorem whyExplanationRepaired_complete [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) {feats : List F} (hfeats : ∀ f : F, f ∈ feats)
    (v : F → Bool) :
    ∃ E : Finset F,
      E = whyExplanationRepaired enc feats v (predict v) Finset.univ feats ∧
        IsMinimalAbductiveExplanation predict v E :=
  ⟨whyExplanationRepaired enc feats v (predict v) Finset.univ feats, rfl,
    whyExplanationRepaired_minimal hf hfeats v hfeats⟩

/-- **Exact reachability completeness**: every minimal abductive explanation `E*` is returned
verbatim by `whyExplanationRepaired` under the feature ordering that attempts to drop features
outside `E*` before features inside `E*`. -/
theorem whyExplanationRepaired_eq_of_minimal [Fintype F] [DecidableEq F]
    {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}
    (hf : IsFaithfulEncoding enc predict) {feats : List F} (hfeats : ∀ f : F, f ∈ feats)
    (v : F → Bool) {Estar : Finset F}
    (hmin : IsMinimalAbductiveExplanation predict v Estar) :
    let order := feats.filter (· ∉ Estar) ++ feats.filter (· ∈ Estar)
    whyExplanationRepaired enc feats v (predict v) Finset.univ order = Estar := by
  intro order
  have hentStar : EntailsOutput enc feats v (predict v) Estar :=
    (entailsOutput_iff_isSufficientExplanation hf fun x _ ↦ hfeats x).mpr
      ((isMinimalAbductiveExplanation_iff predict v Estar).mp hmin).1
  have hphase1 : ∀ (l : List F) (E : Finset F),
      (∀ f ∈ l, f ∉ Estar) → Estar ⊆ E →
      whyExplanationRepaired enc feats v (predict v) E l = E \ l.toFinset := by
    intro l
    induction l with
    | nil =>
      intro E _ _
      simp [whyExplanationRepaired]
    | cons f rest ih =>
      intro E hnot hsub
      have hfnot : f ∉ Estar := hnot f (List.mem_cons_self ..)
      have hsub' : Estar ⊆ E.erase f := Finset.subset_erase.mpr ⟨hsub, hfnot⟩
      have hent' : EntailsOutput enc feats v (predict v) (E.erase f) :=
        entailsOutput_mono (fun x _ ↦ hfeats x) (fun x _ ↦ hfeats x) hsub' hentStar
      have hunsat : ¬ (whyNegQueryCNF enc feats v (predict v) (E.erase f)).Satisfiable :=
        (entailsOutput_iff_not_satisfiable_neg enc feats v (predict v) (E.erase f)).mp hent'
      have hstep : whyRepairedStep enc feats v (predict v) E f = E.erase f := by
        unfold whyRepairedStep
        classical
        simp [hunsat]
      change whyExplanationRepaired enc feats v (predict v)
        (whyRepairedStep enc feats v (predict v) E f) rest = _
      rw [hstep, ih (E.erase f) (fun g hg ↦ hnot g (List.mem_cons_of_mem f hg)) hsub']
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        not_or]
      tauto
  have hphase2 : ∀ (l : List F),
      (∀ f ∈ l, f ∈ Estar) →
      whyExplanationRepaired enc feats v (predict v) Estar l = Estar := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons f rest ih =>
      intro hmem
      have hfmem : f ∈ Estar := hmem f (List.mem_cons_self ..)
      have hnotSuff : ¬ IsSufficientExplanation predict v (Estar.erase f) :=
        (isMinimalAbductiveExplanation_iff_erase predict v Estar).mp hmin |>.2 f hfmem
      have hnotEnt : ¬ EntailsOutput enc feats v (predict v) (Estar.erase f) := by
        intro hent
        exact hnotSuff ((entailsOutput_iff_isSufficientExplanation hf fun x _ ↦ hfeats x).mp hent)
      have hsat : (whyNegQueryCNF enc feats v (predict v) (Estar.erase f)).Satisfiable := by
        by_contra hunsat
        exact hnotEnt ((entailsOutput_iff_not_satisfiable_neg enc feats v (predict v)
          (Estar.erase f)).mpr hunsat)
      have hstep : whyRepairedStep enc feats v (predict v) Estar f = Estar := by
        unfold whyRepairedStep
        classical
        simp [hsat]
      change whyExplanationRepaired enc feats v (predict v)
        (whyRepairedStep enc feats v (predict v) Estar f) rest = Estar
      rw [hstep]
      exact ih fun g hg ↦ hmem g (List.mem_cons_of_mem f hg)
  have hsplit :
      whyExplanationRepaired enc feats v (predict v) Finset.univ order =
        whyExplanationRepaired enc feats v (predict v)
          (whyExplanationRepaired enc feats v (predict v) Finset.univ (feats.filter (· ∉ Estar)))
          (feats.filter (· ∈ Estar)) := by
    unfold whyExplanationRepaired order
    exact List.foldl_append
  rw [hsplit]
  have hp1 := hphase1 (feats.filter (· ∉ Estar)) Finset.univ
    (fun f hfmem ↦ of_decide_eq_true (List.mem_filter.mp hfmem).2)
    (Finset.subset_univ Estar)
  have hdiff : Finset.univ \ (feats.filter (· ∉ Estar)).toFinset = Estar := by
    ext x
    simp [hfeats x]
  rw [hp1, hdiff]
  exact hphase2 (feats.filter (· ∈ Estar))
    (fun f hfmem ↦ of_decide_eq_true (List.mem_filter.mp hfmem).2)

/-- Concrete verification: on the paper's binary threshold neuron (`main.tex:210`) with input
`(true, true)`, repaired Algorithm 1 returns `{0, 1}` (the unique minimal abductive explanation).
-/
theorem whyExplanationRepaired_thresholdNeuron :
    let v : Fin 2 → Bool := fun _ ↦ true
    let feats : List (Fin 2) := List.finRange 2
    whyExplanationRepaired thresholdNeuronEncoding feats v true Finset.univ feats =
      Finset.univ := by
  intro v feats
  have hmin := (isMinimalAbductiveExplanation_iff _ _ _).mp
    whyExplanationLiteral_not_sound_on_thresholdNeuron.2.2.2.2
  have hE := (isMinimalAbductiveExplanation_iff _ _ _).mp
    (whyExplanationRepaired_minimal isFaithfulEncoding_thresholdNeuron
      (fun f ↦ List.mem_finRange f) v (fun f ↦ List.mem_finRange f))
  set E := whyExplanationRepaired thresholdNeuronEncoding feats v true Finset.univ feats
  by_contra hne
  have hss : E ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ E, hne⟩
  exact hmin.2 E hss (by simpa [v] using hE.1)

end Papers.arxiv_2503_23870
