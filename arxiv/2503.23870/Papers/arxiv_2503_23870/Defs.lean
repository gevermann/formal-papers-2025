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

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for SAT-Centered Formal XAI in Video Understanding

This module formalizes the core concepts of Section 4.1.1 ("Formal Definitions of Key Concepts",
`main.tex:314-326`) and Section 3.3.2 (`main.tex:250-269`) of Hojer Key, *A SAT-centered XAI
method for Deep Learning based Video Understanding* (`arXiv:2503.23870`):

- Disjoint Boolean variable partition `ModelVar W B A F O` representing discretized weights
  (`B_W`), biases (`B_B`), internal activations (`B_A`), video features (`B_F`), and discretized
  outputs (`B_O`).
- Logical encodings `LogicalEncoding V F O C` mapping a discretized model to a `Cslib.Logic.PL.CNF`
  formula over `V` with input feature variables `featVar : F → V` and output class bit encodings.
- Feature-fixing clauses `fixFeatures`, output equality/inequality CNF constraints `outputEqCNF`
  and `outputNeCNF`, and SAT explanation problems `φ ++ Q`.
- Faithful encoding characterization `IsFaithfulEncoding` linking CNF satisfiability and
  entailment to deterministic classifier semantics `predict : (F → Bool) → C`.
- Input-flipping operation `flipFeatures` and its exact relation to `hammingDist`.

## Main definitions

- `Papers.arxiv_2503_23870.ModelVar`
- `Papers.arxiv_2503_23870.LogicalEncoding`
- `Papers.arxiv_2503_23870.IsFaithfulEncoding`
- `Papers.arxiv_2503_23870.fixFeatures`
- `Papers.arxiv_2503_23870.fixFeatureSet`
- `Papers.arxiv_2503_23870.flipFeatures`
- `Papers.arxiv_2503_23870.IsSufficientExplanation`
- `Papers.arxiv_2503_23870.IsMinimalAbductiveExplanation`
- `Papers.arxiv_2503_23870.IsContrastiveExplanation`
- `Papers.arxiv_2503_23870.IsMinCardContrastiveExplanation`

## Main results

- `Papers.arxiv_2503_23870.eval_fixFeatures_eq_true_iff`
- `Papers.arxiv_2503_23870.LogicalEncoding.eval_outputNeCNF_eq_true_iff`
- `Papers.arxiv_2503_23870.hammingDist_flipFeatures`
-/

public section

namespace Papers.arxiv_2503_23870

open Cslib.Logic.PL

/-- Disjoint union of Boolean variables for a discretized deep learning video model
(`main.tex:317-321`): weights `B_W`, biases `B_B`, internal activations `B_A`, video features
`B_F`, and discretized model outputs `B_O`. -/
inductive ModelVar (W B A F O : Type*) where
  /-- Boolean variable representing a discretized weight bit in `B_W`. -/
  | weight : W → ModelVar W B A F O
  /-- Boolean variable representing a discretized bias bit in `B_B`. -/
  | bias : B → ModelVar W B A F O
  /-- Boolean variable representing a discretized internal activation bit in `B_A`. -/
  | activation : A → ModelVar W B A F O
  /-- Boolean variable representing a discretized input video feature bit in `B_F`. -/
  | feature : F → ModelVar W B A F O
  /-- Boolean variable representing a discretized output bit in `B_O`. -/
  | output : O → ModelVar W B A F O
  deriving DecidableEq

/-- A unit clause fixing variable `v` to polarity `b`. -/
@[expose] def litClause {V : Type*} (v : V) (b : Bool) : Clause V :=
  [(v, b)]

/-- Evaluating a unit clause `litClause v b` checks `σ v = b`. -/
@[simp] theorem eval_litClause {V : Type*} (σ : V → Bool) (v : V) (b : Bool) :
    (litClause v b).eval σ = (σ v == b) := by
  simp [litClause]

/-- Unit clauses fixing every feature `f` in the list `E` to its value `v f` in the original
discretized video (`main.tex:254-260`, `main.tex:352`). -/
def fixFeatures {V F : Type*} (featVar : F → V) (v : F → Bool) (E : List F) : CNF V :=
  E.map fun f ↦ litClause (featVar f) (v f)

/-- `fixFeatures` on the empty list is the empty CNF. -/
@[simp] theorem fixFeatures_nil {V F : Type*} (featVar : F → V) (v : F → Bool) :
    fixFeatures featVar v [] = [] := by
  simp [fixFeatures]

/-- `fixFeatures` on a cons list prepends a unit clause. -/
@[simp] theorem fixFeatures_cons {V F : Type*} (featVar : F → V) (v : F → Bool)
    (f : F) (E : List F) :
    fixFeatures featVar v (f :: E) =
      litClause (featVar f) (v f) :: fixFeatures featVar v E := by
  simp [fixFeatures]

/-- `fixFeatures` distributes over list append. -/
@[simp] theorem fixFeatures_append {V F : Type*} (featVar : F → V) (v : F → Bool)
    (E₁ E₂ : List F) :
    fixFeatures featVar v (E₁ ++ E₂) =
      fixFeatures featVar v E₁ ++ fixFeatures featVar v E₂ :=
  List.map_append

/-- An assignment satisfies `fixFeatures featVar v E` iff it agrees with `v` on all `f ∈ E`. -/
theorem eval_fixFeatures_eq_true_iff {V F : Type*} (featVar : F → V) (v : F → Bool)
    (E : List F) (σ : V → Bool) :
    (fixFeatures featVar v E).eval σ = true ↔ ∀ f ∈ E, σ (featVar f) = v f := by
  simp [fixFeatures, CNF.eval_map_eq_true_iff]

/-- Unit clauses fixing every feature in a finite set `E ⊆ feats` to its value in `v`, ordered
canonically by filtering a reference enumeration `feats : List F`. -/
def fixFeatureSet {V F : Type*} [DecidableEq F] (feats : List F) (featVar : F → V)
    (v : F → Bool) (E : Finset F) : CNF V :=
  fixFeatures featVar v (feats.filter (· ∈ E))

/-- `fixFeatureSet` on the empty set is the empty CNF. -/
@[simp] theorem fixFeatureSet_empty {V F : Type*} [DecidableEq F] (feats : List F)
    (featVar : F → V) (v : F → Bool) :
    fixFeatureSet feats featVar v ∅ = [] := by
  simp [fixFeatureSet]

/-- When `feats` covers `E`, `fixFeatureSet` holds under `σ` iff `σ (featVar f) = v f` for all
`f ∈ E`. -/
theorem eval_fixFeatureSet_eq_true_iff {V F : Type*} [DecidableEq F] {feats : List F}
    {featVar : F → V} {v : F → Bool} {E : Finset F} (hE : ∀ f ∈ E, f ∈ feats) (σ : V → Bool) :
    (fixFeatureSet feats featVar v E).eval σ = true ↔ ∀ f ∈ E, σ (featVar f) = v f := by
  rw [fixFeatureSet, eval_fixFeatures_eq_true_iff]
  constructor
  · intro h f hf
    exact h f (List.mem_filter.mpr ⟨hE f hf, decide_eq_true hf⟩)
  · intro h f hf
    exact h f (of_decide_eq_true (List.mem_filter.mp hf).2)

/-- Monotonicity of `fixFeatureSet`: agreeing on a larger feature set implies agreeing on any
subset. -/
theorem eval_fixFeatureSet_of_subset {V F : Type*} [DecidableEq F] {feats : List F}
    {featVar : F → V} {v : F → Bool} {E₁ E₂ : Finset F}
    (hE₁ : ∀ f ∈ E₁, f ∈ feats) (hE₂ : ∀ f ∈ E₂, f ∈ feats)
    (hsub : E₁ ⊆ E₂) {σ : V → Bool}
    (hσ : (fixFeatureSet feats featVar v E₂).eval σ = true) :
    (fixFeatureSet feats featVar v E₁).eval σ = true := by
  rw [eval_fixFeatureSet_eq_true_iff hE₁]
  rw [eval_fixFeatureSet_eq_true_iff hE₂] at hσ
  exact fun f hf ↦ hσ f (hsub hf)

/-- Logical encoding of a discretized video understanding classifier (`main.tex:314-326`):
- `modelCNF`: CNF clauses encoding the discretized model's weights, biases, activations, and
  spatio-temporal transitions (`φ` / `M`),
- `featVar`: mapping from video feature indices `F` into Boolean variables `B_F ⊆ V`,
- `outVar`: mapping from output bit indices `O` into Boolean variables `B_O ⊆ V`,
- `outBits`: finite list of active output bit positions,
- `classBits`: Boolean code of each prediction class `c : C` on `O`. -/
@[ext] structure LogicalEncoding (V F O C : Type*) where
  /-- The CNF formula representing the discretized model. -/
  modelCNF : CNF V
  /-- Injection of input video feature indices into Boolean variables. -/
  featVar : F → V
  /-- Injection of output bit indices into Boolean variables. -/
  outVar : O → V
  /-- Active output bit positions representing the discretized output `B_O`. -/
  outBits : List O
  /-- Bitwise encoding of each output class `c : C`. -/
  classBits : C → O → Bool

namespace LogicalEncoding

variable {V F O C : Type*}

/-- Output constraint `C` asserting that the encoded model's discretized output equals class `c`
(`main.tex:258`, `main.tex:347`, `main.tex:371`). -/
def outputEqCNF (enc : LogicalEncoding V F O C) (c : C) : CNF V :=
  enc.outBits.map fun o ↦ litClause (enc.outVar o) (enc.classBits c o)

/-- Negated output constraint asserting that the encoded model's discretized output differs from
class `c` on at least one output bit (a single CNF clause). -/
def outputNeCNF (enc : LogicalEncoding V F O C) (c : C) : CNF V :=
  [enc.outBits.map fun o ↦ (enc.outVar o, !(enc.classBits c o))]

/-- Evaluation characterization of `outputEqCNF`: every active output bit matches `classBits c`. -/
theorem eval_outputEqCNF_eq_true_iff (enc : LogicalEncoding V F O C) (c : C) (σ : V → Bool) :
    (enc.outputEqCNF c).eval σ = true ↔
      ∀ o ∈ enc.outBits, σ (enc.outVar o) = enc.classBits c o := by
  simp [outputEqCNF, CNF.eval_map_eq_true_iff]

/-- Evaluation characterization of `outputNeCNF`: at least one active output bit differs from
`classBits c`. -/
theorem eval_outputNeCNF_eq_true_iff (enc : LogicalEncoding V F O C) (c : C) (σ : V → Bool) :
    (enc.outputNeCNF c).eval σ = true ↔
      ∃ o ∈ enc.outBits, σ (enc.outVar o) ≠ enc.classBits c o := by
  simp only [outputNeCNF, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff,
    List.mem_map]
  constructor
  · rintro ⟨l, ⟨o, ho, rfl⟩, hl⟩
    refine ⟨o, ho, ?_⟩
    simp only at hl
    cases h : enc.classBits c o <;> simp_all
  · rintro ⟨o, ho, hne⟩
    refine ⟨(enc.outVar o, !(enc.classBits c o)), ⟨o, ho, rfl⟩, ?_⟩
    cases h₁ : σ (enc.outVar o) <;> cases h₂ : enc.classBits c o <;> simp_all

/-- `outputNeCNF c` holds under `σ` if and only if `outputEqCNF c` fails under `σ`. -/
theorem eval_outputNeCNF_iff_not_outputEqCNF (enc : LogicalEncoding V F O C) (c : C)
    (σ : V → Bool) :
    (enc.outputNeCNF c).eval σ = true ↔ (enc.outputEqCNF c).eval σ = false := by
  rw [eval_outputNeCNF_eq_true_iff, Bool.eq_false_iff, ne_eq, eval_outputEqCNF_eq_true_iff]
  push Not
  rfl

/-- SAT explanation query `φ ∧ Q` (`main.tex:325`). -/
def satProblem (enc : LogicalEncoding V F O C) (Q : CNF V) : CNF V :=
  enc.modelCNF ++ Q

/-- Evaluation of `enc.satProblem Q` is the conjunction of `enc.modelCNF` and `Q`. -/
@[simp] theorem eval_satProblem (enc : LogicalEncoding V F O C) (Q : CNF V) (σ : V → Bool) :
    (enc.satProblem Q).eval σ = (enc.modelCNF.eval σ && Q.eval σ) :=
  CNF.eval_append σ enc.modelCNF Q

end LogicalEncoding

/-- A `LogicalEncoding` is **faithful** to a deterministic classifier `predict : (F → Bool) → C`
when:
1. Every satisfying assignment of `modelCNF` produces the class bits of `predict (σ ∘ featVar)`.
2. Every input video `v : F → Bool` extends to at least one satisfying assignment of `modelCNF`.
3. Distinct classes have distinct bit codes on `outBits`.

This formalizes the encoding accuracy requirement of Section 4.1.4 (`main.tex:384-394`). -/
structure IsFaithfulEncoding {V F O C : Type*} (enc : LogicalEncoding V F O C)
    (predict : (F → Bool) → C) : Prop where
  /-- Soundness of the logical encoding: every model-satisfying assignment has the predicted
  output bits. -/
  sound : ∀ σ : V → Bool, enc.modelCNF.eval σ = true →
    (enc.outputEqCNF (predict (σ ∘ enc.featVar))).eval σ = true
  /-- Completeness of the logical encoding: every input video extends to a model-satisfying
  assignment. -/
  complete : ∀ v : F → Bool, ∃ σ : V → Bool,
    enc.modelCNF.eval σ = true ∧ ∀ f : F, σ (enc.featVar f) = v f
  /-- Injectivity of class encodings on active output bits. -/
  classBits_inj : ∀ c₁ c₂ : C,
    (∀ o ∈ enc.outBits, enc.classBits c₁ o = enc.classBits c₂ o) → c₁ = c₂

namespace IsFaithfulEncoding

variable {V F O C : Type*} {enc : LogicalEncoding V F O C} {predict : (F → Bool) → C}

/-- Under a faithful encoding, any assignment satisfying `modelCNF` and `outputEqCNF c` has
`predict (σ ∘ featVar) = c`. -/
theorem predict_eq_of_eval_outputEqCNF (hf : IsFaithfulEncoding enc predict) {σ : V → Bool}
    {c : C} (hm : enc.modelCNF.eval σ = true) (ho : (enc.outputEqCNF c).eval σ = true) :
    predict (σ ∘ enc.featVar) = c := by
  have h1 := (enc.eval_outputEqCNF_eq_true_iff _ σ).mp (hf.sound σ hm)
  have h2 := (enc.eval_outputEqCNF_eq_true_iff c σ).mp ho
  exact hf.classBits_inj _ c fun o hmem ↦ (h1 o hmem).symm.trans (h2 o hmem)

/-- Under a faithful encoding, `(enc.outputEqCNF c).eval σ = true` iff
`predict (σ ∘ enc.featVar) = c`, for every satisfying assignment `σ` of `enc.modelCNF`. -/
theorem eval_outputEqCNF_iff_predict_eq (hf : IsFaithfulEncoding enc predict) {σ : V → Bool}
    (hm : enc.modelCNF.eval σ = true) (c : C) :
    (enc.outputEqCNF c).eval σ = true ↔ predict (σ ∘ enc.featVar) = c := by
  constructor
  · exact hf.predict_eq_of_eval_outputEqCNF hm
  · rintro rfl
    exact hf.sound σ hm

/-- Under a faithful encoding, `(enc.outputNeCNF c).eval σ = true` iff
`predict (σ ∘ enc.featVar) ≠ c`, for every satisfying assignment `σ` of `enc.modelCNF`. -/
theorem eval_outputNeCNF_iff_predict_ne (hf : IsFaithfulEncoding enc predict) {σ : V → Bool}
    (hm : enc.modelCNF.eval σ = true) (c : C) :
    (enc.outputNeCNF c).eval σ = true ↔ predict (σ ∘ enc.featVar) ≠ c := by
  rw [enc.eval_outputNeCNF_iff_not_outputEqCNF, Bool.eq_false_iff, ne_eq,
    hf.eval_outputEqCNF_iff_predict_eq hm]

/-- Under a faithful encoding, every input video `v` has a satisfying assignment matching `v` and
producing `predict v`. -/
theorem exists_assignment_for_input (hf : IsFaithfulEncoding enc predict) (v : F → Bool) :
    ∃ σ : V → Bool, enc.modelCNF.eval σ = true ∧
      (∀ f : F, σ (enc.featVar f) = v f) ∧
      (enc.outputEqCNF (predict v)).eval σ = true := by
  obtain ⟨σ, hm, hv⟩ := hf.complete v
  have hcomp : σ ∘ enc.featVar = v := funext hv
  refine ⟨σ, hm, hv, ?_⟩
  simpa [hcomp] using hf.sound σ hm

end IsFaithfulEncoding

/-! ### Semantic Formal XAI Definitions (§1.1.2, `main.tex:48-52`) -/

/-- Flip the Boolean features in `Δ` on input video `v`, leaving all features outside `Δ`
unchanged (`main.tex:266-268`, `main.tex:372-377`). -/
def flipFeatures {F : Type*} [DecidableEq F] (v : F → Bool) (Δ : Finset F) (f : F) : Bool :=
  if f ∈ Δ then !(v f) else v f

/-- Flipping the empty set of features leaves the input unchanged. -/
@[simp] theorem flipFeatures_empty {F : Type*} [DecidableEq F] (v : F → Bool) :
    flipFeatures v ∅ = v := by
  funext f
  simp [flipFeatures]

/-- Applying `flipFeatures` on `f ∈ Δ` negates `v f`. -/
@[simp] theorem flipFeatures_of_mem {F : Type*} [DecidableEq F] (v : F → Bool) {Δ : Finset F}
    {f : F} (hf : f ∈ Δ) :
    flipFeatures v Δ f = !(v f) := by
  simp [flipFeatures, hf]

/-- Applying `flipFeatures` on `f ∉ Δ` preserves `v f`. -/
@[simp] theorem flipFeatures_of_notMem {F : Type*} [DecidableEq F] (v : F → Bool) {Δ : Finset F}
    {f : F} (hf : f ∉ Δ) :
    flipFeatures v Δ f = v f := by
  simp [flipFeatures, hf]

/-- Flipping `Δ` twice recovers `v`. -/
@[simp] theorem flipFeatures_flipFeatures {F : Type*} [DecidableEq F] (v : F → Bool)
    (Δ : Finset F) :
    flipFeatures (flipFeatures v Δ) Δ = v := by
  funext f
  by_cases hf : f ∈ Δ <;> simp [flipFeatures, hf]

/-- The set of coordinates where two Boolean video feature vectors differ. -/
def diffFeatures {F : Type*} [Fintype F] (v v' : F → Bool) : Finset F :=
  Finset.univ.filter fun f ↦ v' f ≠ v f

/-- Membership in `diffFeatures v v'` characterizes coordinates where `v' f ≠ v f`. -/
@[simp] theorem mem_diffFeatures {F : Type*} [Fintype F] (v v' : F → Bool) (f : F) :
    f ∈ diffFeatures v v' ↔ v' f ≠ v f := by
  simp [diffFeatures]

/-- Flipping `v` on `diffFeatures v v'` yields `v'`. -/
@[simp] theorem flipFeatures_diffFeatures {F : Type*} [Fintype F] [DecidableEq F]
    (v v' : F → Bool) :
    flipFeatures v (diffFeatures v v') = v' := by
  funext f
  by_cases h : v' f = v f
  · simp [flipFeatures, h]
  · have hne : v' f ≠ v f := h
    cases hv : v f <;> cases hv' : v' f <;> simp_all [flipFeatures]

/-- The difference set between `v` and `flipFeatures v Δ` is `Δ`. -/
@[simp] theorem diffFeatures_flipFeatures {F : Type*} [Fintype F] [DecidableEq F]
    (v : F → Bool) (Δ : Finset F) :
    diffFeatures v (flipFeatures v Δ) = Δ := by
  ext f
  by_cases hf : f ∈ Δ
  · simp [hf]
  · simp [hf]

/-- The cardinality of `diffFeatures v v'` equals `hammingDist v' v`. -/
theorem card_diffFeatures_eq_hammingDist {F : Type*} [Fintype F] (v v' : F → Bool) :
    (diffFeatures v v').card = hammingDist v' v := by
  rfl

/-- Flipping the features in `Δ` moves `v` by Hamming distance exactly `Δ.card`. -/
theorem hammingDist_flipFeatures {F : Type*} [Fintype F] [DecidableEq F]
    (v : F → Bool) (Δ : Finset F) :
    hammingDist (flipFeatures v Δ) v = Δ.card := by
  rw [← card_diffFeatures_eq_hammingDist, diffFeatures_flipFeatures]

/-- A subset of features `E` is a **sufficient (abductive) explanation** for the prediction
`predict v` when fixing all features in `E` to their values in `v` guarantees the same prediction
(`main.tex:50`, `main.tex:68`). -/
def IsSufficientExplanation {F C : Type*} (predict : (F → Bool) → C) (v : F → Bool)
    (E : Finset F) : Prop :=
  ∀ v' : F → Bool, (∀ f ∈ E, v' f = v f) → predict v' = predict v

/-- Sufficiency characterization without unfolding. -/
theorem isSufficientExplanation_iff {F C : Type*} (predict : (F → Bool) → C) (v : F → Bool)
    (E : Finset F) :
    IsSufficientExplanation predict v E ↔
      ∀ v' : F → Bool, (∀ f ∈ E, v' f = v f) → predict v' = predict v :=
  Iff.rfl

/-- Sufficiency is upward-closed under subset inclusion. -/
theorem IsSufficientExplanation.mono {F C : Type*} {predict : (F → Bool) → C} {v : F → Bool}
    {E₁ E₂ : Finset F} (h₁ : IsSufficientExplanation predict v E₁) (hsub : E₁ ⊆ E₂) :
    IsSufficientExplanation predict v E₂ :=
  fun v' hv' ↦ h₁ v' fun f hf ↦ hv' f (hsub hf)

/-- Fixing all features `Finset.univ` is always a sufficient explanation. -/
theorem isSufficientExplanation_univ {F C : Type*} [Fintype F] (predict : (F → Bool) → C)
    (v : F → Bool) :
    IsSufficientExplanation predict v Finset.univ := by
  intro v' hv'
  have hEq : v' = v := funext fun f ↦ hv' f (Finset.mem_univ f)
  rw [hEq]

/-- A **minimal abductive explanation** ("Why?" explanation, `main.tex:50`, `main.tex:341-345`) is a
sufficient explanation `E` such that no strict subset of `E` is sufficient. -/
def IsMinimalAbductiveExplanation {F C : Type*} (predict : (F → Bool) → C) (v : F → Bool)
    (E : Finset F) : Prop :=
  IsSufficientExplanation predict v E ∧
    ∀ E' : Finset F, E' ⊂ E → ¬ IsSufficientExplanation predict v E'

/-- Characterization of `IsMinimalAbductiveExplanation`. -/
theorem isMinimalAbductiveExplanation_iff {F C : Type*} (predict : (F → Bool) → C) (v : F → Bool)
    (E : Finset F) :
    IsMinimalAbductiveExplanation predict v E ↔
      IsSufficientExplanation predict v E ∧
        ∀ E' : Finset F, E' ⊂ E → ¬ IsSufficientExplanation predict v E' :=
  Iff.rfl

/-- Equivalent one-element-erasure characterization of minimal abductive explanations. -/
theorem isMinimalAbductiveExplanation_iff_erase {F C : Type*} [DecidableEq F]
    (predict : (F → Bool) → C) (v : F → Bool) (E : Finset F) :
    IsMinimalAbductiveExplanation predict v E ↔
      IsSufficientExplanation predict v E ∧
        ∀ f ∈ E, ¬ IsSufficientExplanation predict v (E.erase f) := by
  constructor
  · rintro ⟨hsuff, hmin⟩
    exact ⟨hsuff, fun f hf ↦ hmin (E.erase f) (Finset.erase_ssubset hf)⟩
  · rintro ⟨hsuff, herase⟩
    refine ⟨hsuff, fun E' hss hsuff' ↦ ?_⟩
    obtain ⟨f, hfE, hfE'⟩ := Finset.exists_of_ssubset hss
    have hsub : E' ⊆ E.erase f := Finset.subset_erase.mpr ⟨hss.subset, hfE'⟩
    exact herase f hfE (hsuff'.mono hsub)

/-- A set of flipped features `Δ` is a **contrastive explanation** for alternative class `c₂`
("Why not?" explanation, `main.tex:52`, `main.tex:262-268`, `main.tex:363-378`) when flipping the
features in `Δ` changes the prediction to `c₂`. -/
def IsContrastiveExplanation {F C : Type*} [DecidableEq F] (predict : (F → Bool) → C)
    (v : F → Bool) (c₂ : C) (Δ : Finset F) : Prop :=
  predict (flipFeatures v Δ) = c₂

/-- Characterization of `IsContrastiveExplanation`. -/
theorem isContrastiveExplanation_iff {F C : Type*} [DecidableEq F] (predict : (F → Bool) → C)
    (v : F → Bool) (c₂ : C) (Δ : Finset F) :
    IsContrastiveExplanation predict v c₂ Δ ↔ predict (flipFeatures v Δ) = c₂ :=
  Iff.rfl

/-- A **minimum-cardinality contrastive explanation** minimizes the number of flipped bits
(`hammingDist`) among all contrastive explanations for `c₂` (`main.tex:266-268`,
`main.tex:374`). -/
def IsMinCardContrastiveExplanation {F C : Type*} [DecidableEq F] (predict : (F → Bool) → C)
    (v : F → Bool) (c₂ : C) (Δ : Finset F) : Prop :=
  IsContrastiveExplanation predict v c₂ Δ ∧
    ∀ Δ' : Finset F, IsContrastiveExplanation predict v c₂ Δ' → Δ.card ≤ Δ'.card

/-- Characterization of `IsMinCardContrastiveExplanation`. -/
theorem isMinCardContrastiveExplanation_iff {F C : Type*} [DecidableEq F]
    (predict : (F → Bool) → C) (v : F → Bool) (c₂ : C) (Δ : Finset F) :
    IsMinCardContrastiveExplanation predict v c₂ Δ ↔
      IsContrastiveExplanation predict v c₂ Δ ∧
        ∀ Δ' : Finset F, IsContrastiveExplanation predict v c₂ Δ' → Δ.card ≤ Δ'.card :=
  Iff.rfl

/-- A **subset-minimal contrastive explanation** admits no strict subset of flips still achieving
alternative prediction `c₂`. -/
def IsSubsetMinimalContrastiveExplanation {F C : Type*} [DecidableEq F] (predict : (F → Bool) → C)
    (v : F → Bool) (c₂ : C) (Δ : Finset F) : Prop :=
  IsContrastiveExplanation predict v c₂ Δ ∧
    ∀ Δ' : Finset F, Δ' ⊂ Δ → ¬ IsContrastiveExplanation predict v c₂ Δ'

/-- Characterization of `IsSubsetMinimalContrastiveExplanation`. -/
theorem isSubsetMinimalContrastiveExplanation_iff {F C : Type*} [DecidableEq F]
    (predict : (F → Bool) → C) (v : F → Bool) (c₂ : C) (Δ : Finset F) :
    IsSubsetMinimalContrastiveExplanation predict v c₂ Δ ↔
      IsContrastiveExplanation predict v c₂ Δ ∧
        ∀ Δ' : Finset F, Δ' ⊂ Δ → ¬ IsContrastiveExplanation predict v c₂ Δ' :=
  Iff.rfl

/-- Every minimum-cardinality contrastive explanation is also subset-minimal. -/
theorem IsMinCardContrastiveExplanation.subsetMinimal {F C : Type*} [DecidableEq F]
    {predict : (F → Bool) → C} {v : F → Bool} {c₂ : C} {Δ : Finset F}
    (h : IsMinCardContrastiveExplanation predict v c₂ Δ) :
    IsSubsetMinimalContrastiveExplanation predict v c₂ Δ := by
  refine ⟨h.1, fun Δ' hss hc' ↦ ?_⟩
  have hlt : Δ'.card < Δ.card := Finset.card_lt_card hss
  have hle : Δ.card ≤ Δ'.card := h.2 Δ' hc'
  omega

end Papers.arxiv_2503_23870
