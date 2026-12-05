module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Ceragioli, Giuseppe Primiero, "A
   Proof System with Causal Labels (Part I): checking Individual Fairness and
   Intersectionality", arXiv:2507.14650, https://arxiv.org/abs/2507.14650. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

/-!
# Probabilistic Classifiers, Individual Fairness, and Intersectionality

Formalization of Sections 1–2 and the Weakening / Conditional Independence bridge of Section 3 of
Leonardo Ceragioli and Giuseppe Primiero, *"A Proof System with Causal Labels (Part I): checking
Individual Fairness and Intersectionality"* (`arXiv:2507.14650`).

## Main definitions

* `DataPoint`: partial value assignments `σ = (σᴬ, σˣ) ∈ Σ` to protected attributes `A` and
  non-protected attributes `X` (`main.tex:193-204`), shown equivalent to pairs of functional
  judgment sets (`dataPointEquivJudgmentSets`).
* `Classifier` and `GroundSequent`: probabilistic classifiers `f : Σ → PMF Vt` (`main.tex:207`)
  and atomic **TNDPQ** ground sequents `σ |~ t : δ_p` (Equation 1, `main.tex:215-218`).
* `IndividuallyFair`: Definition 2.1 (`def:IF`, `main.tex:263-268`).
* `IntensionalClassifier`, `FairThroughUnawareness`, `FairThroughUnawarenessSet`: Definition 2.2
  (`main.tex:276-278`), capturing the intensional character of Fairness through Unawareness.
* `table1JointPMF` and `table1Classifier`: the exact 680-point empirical distribution from Table 1
  (`tab:IFInter`, `main.tex:232-258`) and its induced conditional classifier.
* `WeakeningValid` and `CondIndepEvent`: restricted Weakening (Rule 2, `main.tex:330-336`) and
  Conditional Independence (Definition 3.1, `main.tex:350-355`).

## Main results

* `individuallyFair_iff_groundSequent`: sequent characterization of Individual Fairness
  (`main.tex:271-272`).
* `ftu_intersectional` and `ftu_implies_individuallyFair`: intersectionality holds for Fairness
  through Unawareness, and FtU implies IF (`main.tex:281-285`).
* `table1_observation_intersectionality_fails` and `observation_intersectionality_fails_for_IF`:
  Observation 2.1 (`main.tex:289-319`, including the multi-attribute generalization of footnote 2,
  `main.tex:286`).
* `weakening_implies_individuallyFair_singleton`, `weakening_implies_intersectional_IF`, and
  `empiricalClassifier_weakening_iff_condIndep`: Weakening establishes both single-attribute and
  intersectional IF, and for probabilistically induced classifiers coincides with Conditional
  Independence (`main.tex:328-355`).
-/

public section

namespace Papers.arxiv_2507_14650

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section DataPoints

variable {A X : Type*} {ValA : A → Type*} {ValX : X → Type*}

/-- A functional set of judgments assigning at most one value to each variable (`main.tex:196-201`).
-/
@[ext]
structure FunctionalJudgmentSet (V : Type*) (Val : V → Type*) where
  /-- The set of variable-value judgments `(v, val)`. -/
  carrier : Set (Σ v : V, Val v)
  /-- Each variable receives at most one value. -/
  functional : ∀ v x y, (⟨v, x⟩ : Σ v, Val v) ∈ carrier → ⟨v, y⟩ ∈ carrier → x = y

/-- A Data Point `σ = (σᴬ, σˣ) ∈ Σ` (`main.tex:193-204`), represented canonically as a pair of
partial assignments to protected attributes `A` and non-protected attributes `X`. -/
@[ext]
structure DataPoint (A X : Type*) (ValA : A → Type*) (ValX : X → Type*) where
  /-- Partial assignment to protected attributes (`σᴬ ∈ Σᴬ`). -/
  prot : (a : A) → Option (ValA a)
  /-- Partial assignment to non-protected attributes (`σˣ ∈ Σˣ`). -/
  nonProt : (x : X) → Option (ValX x)

/-- Convert a partial assignment `(v : V) → Option (Val v)` to a `FunctionalJudgmentSet`. -/
def partialToJudgmentSet {V : Type*} {Val : V → Type*} (σ : (v : V) → Option (Val v)) :
    FunctionalJudgmentSet V Val where
  carrier := {p | σ p.1 = some p.2}
  functional v x y hx hy := by
    change σ v = some x at hx
    change σ v = some y at hy
    exact Option.some.inj (hx.symm.trans hy)

/-- Convert a `FunctionalJudgmentSet` to a partial assignment `(v : V) → Option (Val v)`. -/
noncomputable def judgmentSetToPartial {V : Type*} {Val : V → Type*}
    (s : FunctionalJudgmentSet V Val) (v : V) : Option (Val v) := by
  classical
  exact if h : ∃ val : Val v, (⟨v, val⟩ : Σ v, Val v) ∈ s.carrier then some h.choose else none

/-- Canonical equivalence between `DataPoint` and pairs of functional judgment sets
`Σᴬ × Σˣ` (`main.tex:196-204`). -/
noncomputable def dataPointEquivJudgmentSets :
    DataPoint A X ValA ValX ≃
      FunctionalJudgmentSet A ValA × FunctionalJudgmentSet X ValX where
  toFun σ := (partialToJudgmentSet σ.prot, partialToJudgmentSet σ.nonProt)
  invFun p := ⟨judgmentSetToPartial p.1, judgmentSetToPartial p.2⟩
  left_inv σ := by
    apply DataPoint.ext
    · funext a
      simp only [judgmentSetToPartial, partialToJudgmentSet, Set.mem_ofPred_eq]
      by_cases hex : ∃ val : ValA a, σ.prot a = some val
      · simp only [hex, ↓reduceDIte]
        exact hex.choose_spec.symm
      · simp only [hex, ↓reduceDIte]
        cases hσ : σ.prot a with
        | none => rfl
        | some val => exact absurd ⟨val, hσ⟩ hex
    · funext x
      simp only [judgmentSetToPartial, partialToJudgmentSet, Set.mem_ofPred_eq]
      by_cases hex : ∃ val : ValX x, σ.nonProt x = some val
      · simp only [hex, ↓reduceDIte]
        exact hex.choose_spec.symm
      · simp only [hex, ↓reduceDIte]
        cases hσ : σ.nonProt x with
        | none => rfl
        | some val => exact absurd ⟨val, hσ⟩ hex
  right_inv p := by
    rcases p with ⟨sA, sX⟩
    apply Prod.ext
    · apply FunctionalJudgmentSet.ext
      ext ⟨a, val⟩
      simp only [partialToJudgmentSet, judgmentSetToPartial, Set.mem_ofPred_eq]
      constructor
      · intro h
        split_ifs at h with hex
        · cases h
          exact hex.choose_spec
      · intro hmem
        have hex : ∃ v : ValA a, (⟨a, v⟩ : Σ a, ValA a) ∈ sA.carrier := ⟨val, hmem⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg some (sA.functional a hex.choose val hex.choose_spec hmem)
    · apply FunctionalJudgmentSet.ext
      ext ⟨x, val⟩
      simp only [partialToJudgmentSet, judgmentSetToPartial, Set.mem_ofPred_eq]
      constructor
      · intro h
        split_ifs at h with hex
        · cases h
          exact hex.choose_spec
      · intro hmem
        have hex : ∃ v : ValX x, (⟨x, v⟩ : Σ x, ValX x) ∈ sX.carrier := ⟨val, hmem⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg some (sX.functional x hex.choose val hex.choose_spec hmem)

/-- The set of variables occurring in a data point `σ` (`Var_σ`, `main.tex:463`). -/
def DataPoint.vars (σ : DataPoint A X ValA ValX) : Set (A ⊕ X) :=
  {v | match v with
    | Sum.inl a => (σ.prot a).isSome
    | Sum.inr x => (σ.nonProt x).isSome}

/-- The set of protected attributes assigned in a data point `σ`. -/
def DataPoint.protDomain (σ : DataPoint A X ValA ValX) : Set A :=
  {a | (σ.prot a).isSome}

/-- Data point with only non-protected attributes assigned (`σˣ ∈ Σˣ`). -/
@[expose, simps]
def DataPoint.ofNonProt (σX : (x : X) → Option (ValX x)) : DataPoint A X ValA ValX where
  prot _ := none
  nonProt := σX

/-- The empty data point assigning no attributes. -/
@[expose, simps]
def DataPoint.empty : DataPoint A X ValA ValX where
  prot _ := none
  nonProt _ := none

instance : Inhabited (DataPoint A X ValA ValX) := ⟨DataPoint.empty⟩

/-- Extend or update a data point `σ` with the protected judgment `a : α` (`σ, a : α`). -/
@[expose, simps]
def DataPoint.updateProt [DecidableEq A] (σ : DataPoint A X ValA ValX) (a : A) (α : ValA a) :
    DataPoint A X ValA ValX where
  prot := Function.update σ.prot a (some α)
  nonProt := σ.nonProt

/-- Erase a protected attribute `a` from a data point `σ`. -/
@[expose, simps]
def DataPoint.eraseProt [DecidableEq A] (σ : DataPoint A X ValA ValX) (a : A) :
    DataPoint A X ValA ValX where
  prot := Function.update σ.prot a none
  nonProt := σ.nonProt

lemma DataPoint.mem_vars_inl_iff (σ : DataPoint A X ValA ValX) (a : A) :
    Sum.inl a ∈ σ.vars ↔ (σ.prot a).isSome := Iff.rfl

lemma DataPoint.mem_vars_inr_iff (σ : DataPoint A X ValA ValX) (x : X) :
    Sum.inr x ∈ σ.vars ↔ (σ.nonProt x).isSome := Iff.rfl

lemma DataPoint.mem_protDomain_iff (σ : DataPoint A X ValA ValX) (a : A) :
    a ∈ σ.protDomain ↔ (σ.prot a).isSome := Iff.rfl

@[simp]
lemma DataPoint.protDomain_ofNonProt (σX : (x : X) → Option (ValX x)) :
    (DataPoint.ofNonProt (A := A) (ValA := ValA) σX).protDomain = ∅ := by
  ext a
  simp [DataPoint.protDomain]

@[simp]
lemma DataPoint.protDomain_updateProt [DecidableEq A] (σ : DataPoint A X ValA ValX)
    (a : A) (α : ValA a) :
    (σ.updateProt a α).protDomain = insert a σ.protDomain := by
  ext b
  by_cases h : b = a
  · subst h
    simp [DataPoint.protDomain, DataPoint.updateProt]
  · simp [DataPoint.protDomain, DataPoint.updateProt, h]

@[simp]
lemma DataPoint.vars_updateProt [DecidableEq A] (σ : DataPoint A X ValA ValX)
    (a : A) (α : ValA a) :
    (σ.updateProt a α).vars = insert (Sum.inl a) σ.vars := by
  ext v
  cases v with
  | inl b =>
    by_cases h : b = a
    · subst h
      simp [DataPoint.vars, DataPoint.updateProt]
    · simp [DataPoint.vars, DataPoint.updateProt, h]
  | inr x =>
    simp [DataPoint.vars, DataPoint.updateProt]

lemma DataPoint.updateProt_eraseProt_of_eq [DecidableEq A] (σ : DataPoint A X ValA ValX)
    {a : A} {α : ValA a} (h : σ.prot a = some α) :
    (σ.eraseProt a).updateProt a α = σ := by
  apply DataPoint.ext
  · funext b
    by_cases hba : b = a
    · subst hba
      simp [DataPoint.updateProt, DataPoint.eraseProt, h]
    · simp [DataPoint.updateProt, DataPoint.eraseProt, hba]
  · rfl

end DataPoints

section ClassifiersAndFairness

variable {A X Vt : Type*} {ValA : A → Type*} {ValX : X → Type*}

/-- A probabilistic classifier `f̂ : Σ → Jᴾ` (`main.tex:207`), mapping each data point `σ ∈ Σ`
to a probability mass function over the target values `Vt`. -/
abbrev Classifier (A X : Type*) (ValA : A → Type*) (ValX : X → Type*) (Vt : Type*) :=
  DataPoint A X ValA ValX → PMF Vt

/-- Ground sequent `σ |~ t : δ_p` of atomic **TNDPQ** (Equation 1, `main.tex:215-218`):
classifier `f` assigns probability `p` to target value `δ` on data point `σ`. -/
def GroundSequent (f : Classifier A X ValA ValX Vt) (σ : DataPoint A X ValA ValX)
    (δ : Vt) (p : ℝ≥0∞) : Prop :=
  f σ δ = p

/-- Individual Fairness (**IF**, Definition 2.1, `def:IF`, `main.tex:263-268`):
a classifier `f` is individually fair regarding a set `S ⊆ A` of protected attributes iff it
produces the same output distribution for any two data points that agree on all non-protected
attributes and assign values precisely to the protected attributes in `S`. -/
def IndividuallyFair (f : Classifier A X ValA ValX Vt) (S : Set A) : Prop :=
  ∀ σ₁ σ₂ : DataPoint A X ValA ValX,
    σ₁.nonProt = σ₂.nonProt →
    σ₁.protDomain = S →
    σ₂.protDomain = S →
    f σ₁ = f σ₂

/-- Sequent characterization of Individual Fairness (`main.tex:271-272`):
`f` is individually fair regarding `S` iff its ground sequents agree across all value assignments
to `S` for every fixed non-protected context `σˣ`. -/
theorem individuallyFair_iff_groundSequent (f : Classifier A X ValA ValX Vt) (S : Set A) :
    IndividuallyFair f S ↔
      ∀ σ₁ σ₂ : DataPoint A X ValA ValX,
        σ₁.nonProt = σ₂.nonProt →
        σ₁.protDomain = S →
        σ₂.protDomain = S →
        ∀ (δ : Vt) (p : ℝ≥0∞), GroundSequent f σ₁ δ p ↔ GroundSequent f σ₂ δ p := by
  constructor
  · intro hIF σ₁ σ₂ hX hS₁ hS₂ δ p
    rw [GroundSequent, GroundSequent, hIF σ₁ σ₂ hX hS₁ hS₂]
  · intro hSeq σ₁ σ₂ hX hS₁ hS₂
    ext δ
    exact ((hSeq σ₁ σ₂ hX hS₁ hS₂ δ (f σ₁ δ)).mp rfl).symm

/-- An intensional classifier (implemented decision program, `main.tex:276-282`): specifies which
protected attributes `usedProt ⊆ A` are explicitly accessed during decision making, together with
the resulting classifier whose outputs depend only on `nonProt` and `usedProt`. -/
@[ext]
structure IntensionalClassifier (A X : Type*) (ValA : A → Type*) (ValX : X → Type*) (Vt : Type*)
    where
  /-- Protected attributes explicitly inspected by the decision-making process. -/
  usedProt : Set A
  /-- The extensional classifier implemented by the program. -/
  eval : Classifier A X ValA ValX Vt
  /-- Attributes outside `usedProt` do not influence the output. -/
  depends_only_on_used : ∀ σ₁ σ₂ : DataPoint A X ValA ValX,
    σ₁.nonProt = σ₂.nonProt →
    (∀ a ∈ usedProt, σ₁.prot a = σ₂.prot a) →
    eval σ₁ = eval σ₂

/-- Fairness through Unawareness (**FtU**, Definition 2.2, `main.tex:276-278`) regarding a single
protected attribute `a`: `a` is not explicitly used in the decision-making process. -/
def FairThroughUnawareness (prog : IntensionalClassifier A X ValA ValX Vt) (a : A) : Prop :=
  a ∉ prog.usedProt

/-- Fairness through Unawareness (**FtU**) regarding a set `S` of protected attributes: no
attribute in `S` is explicitly used in the decision-making process. -/
def FairThroughUnawarenessSet (prog : IntensionalClassifier A X ValA ValX Vt) (S : Set A) : Prop :=
  Disjoint prog.usedProt S

/-- Intersectionality holds for Fairness through Unawareness (`main.tex:285`): being FtU with
respect to `a₁` and `a₂` separately is equivalent to being FtU with respect to `{a₁, a₂}`. -/
theorem ftu_intersectional (prog : IntensionalClassifier A X ValA ValX Vt) (a₁ a₂ : A) :
    FairThroughUnawareness prog a₁ ∧ FairThroughUnawareness prog a₂ ↔
      FairThroughUnawarenessSet prog {a₁, a₂} := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [FairThroughUnawarenessSet, Set.disjoint_left]
    rintro a ha (rfl | rfl)
    · exact h1 ha
    · exact h2 ha
  · intro h
    exact ⟨fun ha ↦ Set.disjoint_left.mp h ha (by simp),
      fun ha ↦ Set.disjoint_left.mp h ha (by simp)⟩

/-- General union closure (arbitrary intersectionality) for Fairness through Unawareness. -/
theorem ftu_union (prog : IntensionalClassifier A X ValA ValX Vt) {ι : Type*} (S : ι → Set A) :
    (∀ i, FairThroughUnawarenessSet prog (S i)) ↔
      FairThroughUnawarenessSet prog (⋃ i, S i) := by
  simp [FairThroughUnawarenessSet, Set.disjoint_iUnion_right]

/-- Fairness through Unawareness regarding `S` implies Individual Fairness regarding `S`
(`main.tex:281-285`). -/
theorem ftu_implies_individuallyFair (prog : IntensionalClassifier A X ValA ValX Vt) {S : Set A}
    (hFtU : FairThroughUnawarenessSet prog S) :
    IndividuallyFair prog.eval S := by
  intro σ₁ σ₂ hX hS₁ hS₂
  apply prog.depends_only_on_used σ₁ σ₂ hX
  intro a ha
  have haS : a ∉ S := Set.disjoint_left.mp hFtU ha
  have h1 : ¬ (σ₁.prot a).isSome := by
    rw [← DataPoint.mem_protDomain_iff, hS₁]
    exact haS
  have h2 : ¬ (σ₂.prot a).isSome := by
    rw [← DataPoint.mem_protDomain_iff, hS₂]
    exact haS
  rw [Option.not_isSome_iff_eq_none.mp h1, Option.not_isSome_iff_eq_none.mp h2]

/-- Witness to the intensionality of **FtU** (`main.tex:281`): two programs with the exact same
extensional input-output behavior can disagree on **FtU** (one reads the protected attribute and
ignores it; the other does not read it). -/
theorem ftu_is_intensional [Nonempty A] [Nonempty Vt] :
    ∃ (p₁ p₂ : IntensionalClassifier A X ValA ValX Vt) (a : A),
      p₁.eval = p₂.eval ∧
      FairThroughUnawareness p₁ a ∧
      ¬ FairThroughUnawareness p₂ a := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨δ₀⟩ := ‹Nonempty Vt›
  refine ⟨⟨∅, fun _ ↦ PMF.pure δ₀, fun _ _ _ _ ↦ rfl⟩,
    ⟨{a₀}, fun _ ↦ PMF.pure δ₀, fun _ _ _ _ ↦ rfl⟩, a₀, rfl, ?_, ?_⟩
  · simp [FairThroughUnawareness]
  · simp [FairThroughUnawareness]

end ClassifiersAndFairness

section WeakeningAndCondIndep

variable {A X Vt : Type*} {ValA : A → Type*} {ValX : X → Type*}

/-- Admissibility of restricted Weakening (Rule 2, `rule:Weak1`, `main.tex:330-336`) at context
`σ` for protected attribute `a`: adding any value judgment `a : α` preserves the target
distribution. -/
def WeakeningValid [DecidableEq A] (f : Classifier A X ValA ValX Vt)
    (σ : DataPoint A X ValA ValX) (a : A) : Prop :=
  ∀ α : ValA a, f (σ.updateProt a α) = f σ

lemma weakeningValid_iff [DecidableEq A] (f : Classifier A X ValA ValX Vt)
    (σ : DataPoint A X ValA ValX) (a : A) :
    WeakeningValid f σ a ↔ ∀ α : ValA a, f (σ.updateProt a α) = f σ := Iff.rfl

/-- Ground-sequent formulation of Rule (2) (`rule:Weak1`, `main.tex:330-336`). -/
theorem weakeningValid_iff_groundSequent [DecidableEq A] (f : Classifier A X ValA ValX Vt)
    (σ : DataPoint A X ValA ValX) (a : A) :
    WeakeningValid f σ a ↔
      ∀ (α : ValA a) (δ : Vt) (p : ℝ≥0∞),
        GroundSequent f σ δ p → GroundSequent f (σ.updateProt a α) δ p := by
  constructor
  · intro h α δ p hseq
    rw [GroundSequent, h α]
    exact hseq
  · intro h α
    ext δ
    exact h α δ (f σ δ) rfl

/-- Weakening on non-protected contexts `σˣ` establishes Individual Fairness regarding `{a}`
(`main.tex:328`). -/
theorem weakening_implies_individuallyFair_singleton [DecidableEq A]
    (f : Classifier A X ValA ValX Vt) (a : A)
    (hW : ∀ σX : (x : X) → Option (ValX x), WeakeningValid f (DataPoint.ofNonProt σX) a) :
    IndividuallyFair f {a} := by
  intro σ₁ σ₂ hX hS₁ hS₂
  have h1 : (σ₁.prot a).isSome := by
    rw [← DataPoint.mem_protDomain_iff, hS₁]
    exact Set.mem_singleton a
  have h2 : (σ₂.prot a).isSome := by
    rw [← DataPoint.mem_protDomain_iff, hS₂]
    exact Set.mem_singleton a
  obtain ⟨α₁, hα₁⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨α₂, hα₂⟩ := Option.isSome_iff_exists.mp h2
  have eq₁ : σ₁ = (DataPoint.ofNonProt σ₁.nonProt).updateProt a α₁ := by
    apply DataPoint.ext
    · funext b
      by_cases hba : b = a
      · subst hba
        simp [DataPoint.updateProt, hα₁]
      · have hb : ¬ (σ₁.prot b).isSome := by
          rw [← DataPoint.mem_protDomain_iff, hS₁]
          exact hba
        simp [DataPoint.updateProt, hba, Option.not_isSome_iff_eq_none.mp hb]
    · rfl
  have eq₂ : σ₂ = (DataPoint.ofNonProt σ₁.nonProt).updateProt a α₂ := by
    apply DataPoint.ext
    · funext b
      by_cases hba : b = a
      · subst hba
        simp [DataPoint.updateProt, hα₂]
      · have hb : ¬ (σ₂.prot b).isSome := by
          rw [← DataPoint.mem_protDomain_iff, hS₂]
          exact hba
        simp [DataPoint.updateProt, hba, Option.not_isSome_iff_eq_none.mp hb]
    · exact hX.symm
  rw [eq₁, eq₂, hW σ₁.nonProt α₁, hW σ₁.nonProt α₂]

/-- Weakening on general contexts `σ ∈ Σ` (including contexts already assigning other protected
attributes) establishes intersectional Individual Fairness for any finite set `S ⊆ A`
(`main.tex:328`, footnote 3). -/
theorem weakening_implies_intersectional_IF [DecidableEq A]
    (f : Classifier A X ValA ValX Vt) (S : Finset A)
    (hW : ∀ (σ : DataPoint A X ValA ValX) (a : A),
      a ∈ S → a ∉ σ.protDomain → σ.protDomain ⊆ (S : Set A) → WeakeningValid f σ a) :
    IndividuallyFair f (S : Set A) := by
  have hcollapse : ∀ (T : Finset A), (T : Set A) ⊆ (S : Set A) →
      ∀ σ : DataPoint A X ValA ValX, σ.protDomain = (T : Set A) →
        f σ = f (DataPoint.ofNonProt σ.nonProt) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ σ hdom
      congr 1
      apply DataPoint.ext
      · funext b
        have hb : ¬ (σ.prot b).isSome := by
          rw [← DataPoint.mem_protDomain_iff, hdom]
          simp
        exact Option.not_isSome_iff_eq_none.mp hb
      · rfl
    | @insert a T ha ih =>
      intro hsub σ hdom
      have haS : a ∈ S := hsub (by simp)
      have haσ : (σ.prot a).isSome := by
        rw [← DataPoint.mem_protDomain_iff, hdom]
        simp
      obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp haσ
      let σ' := σ.eraseProt a
      have hdom' : σ'.protDomain = (T : Set A) := by
        ext b
        by_cases hba : b = a
        · subst hba
          simp [σ', DataPoint.protDomain, DataPoint.eraseProt, ha]
        · have hb : b ∈ σ.protDomain ↔ b ∈ (insert a T : Finset A) := by
            rw [hdom]
            simp
          simp only [σ', DataPoint.protDomain, DataPoint.eraseProt, Set.mem_ofPred_eq,
            Function.update_of_ne hba, Finset.mem_coe]
          rw [← DataPoint.mem_protDomain_iff, hb]
          simp [hba]
      have hσ_eq : σ'.updateProt a α = σ := DataPoint.updateProt_eraseProt_of_eq σ hα
      have ha_not : a ∉ σ'.protDomain := by
        rw [hdom']
        exact ha
      have hsub' : (T : Set A) ⊆ (S : Set A) :=
        Set.Subset.trans (by intro x hx; simp [hx]) hsub
      have hstep : f σ = f σ' := by
        rw [← hσ_eq]
        exact hW σ' a haS ha_not (hdom' ▸ hsub') α
      rw [hstep, ih hsub' σ' hdom']
      rfl
  intro σ₁ σ₂ hX hS₁ hS₂
  rw [hcollapse S Set.Subset.rfl σ₁ hS₁, hcollapse S Set.Subset.rfl σ₂ hS₂, hX]

/-- Conditional Independence of events (Definition 3.1, `main.tex:350-355`) expressed via
Mathlib's conditional probability measure `ProbabilityTheory.cond`:
`P(E_t | E_a ∩ E_σ) = P(E_t | E_σ)`. -/
def CondIndepEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E_t E_a E_σ : Set Ω) : Prop :=
  μ[E_t | E_a ∩ E_σ] = μ[E_t | E_σ]

/-- A complete assignment of values to all protected attributes `A` and non-protected attributes
`X`. -/
@[ext]
structure FullAssignment (A X : Type*) (ValA : A → Type*) (ValX : X → Type*) where
  /-- Values of all protected attributes. -/
  prot : (a : A) → ValA a
  /-- Values of all non-protected attributes. -/
  nonProt : (x : X) → ValX x

/-- The event that a full assignment `(ω, δ)` agrees with every attribute judgment in data point
`σ`. -/
def matchesDataPoint (σ : DataPoint A X ValA ValX) :
    Set (FullAssignment A X ValA ValX × Vt) :=
  {p | (∀ a α, σ.prot a = some α → p.1.prot a = α) ∧
    (∀ x β, σ.nonProt x = some β → p.1.nonProt x = β)}

lemma mem_matchesDataPoint_iff {σ : DataPoint A X ValA ValX}
    {p : FullAssignment A X ValA ValX × Vt} :
    p ∈ matchesDataPoint (Vt := Vt) σ ↔
      (∀ a α, σ.prot a = some α → p.1.prot a = α) ∧
        (∀ x β, σ.nonProt x = some β → p.1.nonProt x = β) := Iff.rfl

/-- A data point `σ` has positive probability under joint distribution `P`. -/
abbrev HasPosProb (P : PMF (FullAssignment A X ValA ValX × Vt))
    (σ : DataPoint A X ValA ValX) : Prop :=
  ∃ p ∈ matchesDataPoint (Vt := Vt) σ, p ∈ P.support

/-- The empirical / conditional classifier induced by a joint probability distribution `P` over
complete assignments and target values: on every positive-probability data point `σ`, it outputs
the conditional target distribution `P(t = · | σ)` via `PMF.filter` and `PMF.map`. -/
noncomputable def empiricalClassifier (P : PMF (FullAssignment A X ValA ValX × Vt)) :
    Classifier A X ValA ValX Vt := fun σ ↦ by
  classical
  exact if h : HasPosProb P σ then (P.filter (matchesDataPoint σ) h).map Prod.snd
    else P.map Prod.snd

/-- Formula for `empiricalClassifier P σ δ` on positive-probability contexts `σ`. -/
theorem empiricalClassifier_apply_of_pos (P : PMF (FullAssignment A X ValA ValX × Vt))
    {σ : DataPoint A X ValA ValX} (hσ : HasPosProb P σ) (δ : Vt) :
    empiricalClassifier P σ δ =
      (P.toOuterMeasure (matchesDataPoint σ ∩ {p | p.2 = δ})) /
        (P.toOuterMeasure (matchesDataPoint σ)) := by
  classical
  have hfilter : empiricalClassifier P σ = (P.filter (matchesDataPoint σ) hσ).map Prod.snd := by
    unfold empiricalClassifier
    simp only [hσ, ↓reduceDIte]
  rw [hfilter, PMF.map_apply]
  have hrew : ∀ p : FullAssignment A X ValA ValX × Vt,
      (if δ = p.2 then (P.filter (matchesDataPoint σ) hσ) p else 0) =
      (matchesDataPoint σ ∩ {q | q.2 = δ}).indicator P p *
        (∑' q, (matchesDataPoint (Vt := Vt) σ).indicator P q)⁻¹ := by
    intro p
    rw [PMF.filter_apply]
    by_cases hδ : δ = p.2
    · subst hδ
      by_cases hp : p ∈ matchesDataPoint (Vt := Vt) σ <;> simp [hp]
    · have hne : p.2 ≠ δ := Ne.symm hδ
      simp [hδ, hne]
  simp_rw [hrew, ENNReal.tsum_mul_right, div_eq_mul_inv, PMF.toOuterMeasure_apply]

/-- Updating an unassigned protected attribute `a ∉ σ.protDomain` intersects the matching event
with `{p | p.1.prot a = α}`. -/
lemma matchesDataPoint_updateProt [DecidableEq A] {σ : DataPoint A X ValA ValX} {a : A}
    (ha : a ∉ σ.protDomain) (α : ValA a) :
    matchesDataPoint (Vt := Vt) (σ.updateProt a α) =
      {p | p.1.prot a = α} ∩ matchesDataPoint σ := by
  ext ⟨ω, δ⟩
  constructor
  · rintro ⟨hA, hX⟩
    refine ⟨hA a α (by simp [DataPoint.updateProt]), ?_, hX⟩
    intro b β hb
    by_cases hba : b = a
    · subst hba
      exfalso
      apply ha
      simp [DataPoint.protDomain, hb]
    · exact hA b β (by simp [DataPoint.updateProt, Function.update_of_ne hba, hb])
  · rintro ⟨hα, hA, hX⟩
    refine ⟨?_, hX⟩
    intro b β hb
    by_cases hba : b = a
    · subst hba
      simp only [DataPoint.updateProt, Function.update_self, Option.some.injEq] at hb
      exact hb ▸ hα
    · simp only [DataPoint.updateProt, Function.update_of_ne hba] at hb
      exact hA b β hb

/-- For a classifier induced by a joint probability distribution `P`, Weakening at `(σ, a)`
(with `a ∉ σ.protDomain`) coincides with Conditional Independence (Definition 3.1,
`main.tex:350-355`) measured by `P.toMeasure` whenever every extension `(σ, a : α)` has positive
probability. -/
theorem empiricalClassifier_weakening_iff_condIndep [DecidableEq A]
    (P : PMF (FullAssignment A X ValA ValX × Vt))
    [MeasurableSpace (FullAssignment A X ValA ValX × Vt)]
    [DiscreteMeasurableSpace (FullAssignment A X ValA ValX × Vt)]
    (σ : DataPoint A X ValA ValX) (a : A)
    (ha : a ∉ σ.protDomain)
    (hσ : HasPosProb P σ)
    (hσa : ∀ α : ValA a, HasPosProb P (σ.updateProt a α)) :
    WeakeningValid (empiricalClassifier P) σ a ↔
      ∀ (α : ValA a) (δ : Vt),
        CondIndepEvent P.toMeasure
          {p | p.2 = δ} {p | p.1.prot a = α} (matchesDataPoint σ) := by
  have hcond : ∀ (s : Set (FullAssignment A X ValA ValX × Vt)) (δ : Vt),
      P.toMeasure[{p | p.2 = δ} | s] =
        P.toOuterMeasure (s ∩ {p | p.2 = δ}) / P.toOuterMeasure s := by
    intro s δ
    rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) P.toMeasure,
      PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toMeasure_apply_eq_toOuterMeasure,
      div_eq_mul_inv, mul_comm]
  constructor
  · intro hW α δ
    rw [CondIndepEvent, hcond, hcond, ← matchesDataPoint_updateProt ha α,
      ← empiricalClassifier_apply_of_pos P (hσa α) δ,
      ← empiricalClassifier_apply_of_pos P hσ δ, hW α]
  · intro hCI α
    ext δ
    rw [empiricalClassifier_apply_of_pos P (hσa α) δ,
      empiricalClassifier_apply_of_pos P hσ δ,
      matchesDataPoint_updateProt ha α, ← hcond, ← hcond]
    exact hCI α δ

/-- Law of total probability converse (`main.tex:328`): for a classifier induced by a joint
distribution `P` over a finite attribute domain `ValA a`, Individual Fairness regarding `{a}`
implies Weakening validity on every positive-probability non-protected context `σˣ`. -/
theorem empiricalClassifier_if_singleton_implies_weakening [DecidableEq A]
    (P : PMF (FullAssignment A X ValA ValX × Vt)) (a : A) [Finite (ValA a)]
    (hIF : IndividuallyFair (empiricalClassifier P) {a})
    (σX : (x : X) → Option (ValX x))
    (hσ : HasPosProb P (DataPoint.ofNonProt σX))
    (hσa : ∀ α : ValA a, HasPosProb P ((DataPoint.ofNonProt σX).updateProt a α)) :
    WeakeningValid (empiricalClassifier P) (DataPoint.ofNonProt σX) a := by
  have := Fintype.ofFinite (ValA a)
  intro α₀
  ext δ
  let σ₀ := DataPoint.ofNonProt (A := A) (ValA := ValA) σX
  have ha0 : a ∉ σ₀.protDomain := by simp [σ₀]
  have hconst : ∀ α : ValA a,
      empiricalClassifier P (σ₀.updateProt a α) δ =
        empiricalClassifier P (σ₀.updateProt a α₀) δ := by
    intro α
    have hdom1 : (σ₀.updateProt a α).protDomain = {a} := by simp [σ₀]
    have hdom2 : (σ₀.updateProt a α₀).protDomain = {a} := by simp [σ₀]
    exact congrFun (congrArg DFunLike.coe
      (hIF (σ₀.updateProt a α) (σ₀.updateProt a α₀) rfl hdom1 hdom2)) δ
  let c : ℝ≥0∞ := empiricalClassifier P (σ₀.updateProt a α₀) δ
  have hterm : ∀ α : ValA a,
      P.toOuterMeasure (matchesDataPoint (σ₀.updateProt a α) ∩ {p | p.2 = δ}) =
        c * P.toOuterMeasure (matchesDataPoint (σ₀.updateProt a α)) := by
    intro α
    have hpos : P.toOuterMeasure (matchesDataPoint (Vt := Vt) (σ₀.updateProt a α)) ≠ 0 := by
      intro hzero
      rw [PMF.toOuterMeasure_apply_eq_zero_iff] at hzero
      obtain ⟨p, hp1, hp2⟩ := hσa α
      exact Set.disjoint_left.mp hzero hp2 hp1
    have htop : P.toOuterMeasure (matchesDataPoint (Vt := Vt) (σ₀.updateProt a α)) ≠ ∞ := by
      rw [PMF.toOuterMeasure_apply]
      exact P.tsum_coe_indicator_ne_top _
    have hEq := (empiricalClassifier_apply_of_pos P (hσa α) δ).symm.trans (hconst α)
    change P.toOuterMeasure (matchesDataPoint (σ₀.updateProt a α) ∩ {p | p.2 = δ}) /
        P.toOuterMeasure (matchesDataPoint (σ₀.updateProt a α)) = c at hEq
    rw [← hEq, ENNReal.div_mul_cancel hpos htop]
  have hsum_part : ∀ (E : Set (FullAssignment A X ValA ValX × Vt)),
      P.toOuterMeasure E =
        ∑ α : ValA a, P.toOuterMeasure ({p | p.1.prot a = α} ∩ E) := by
    intro E
    simp_rw [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    congr 1
    ext p
    have hfib : (∑ α : ValA a, ({q | q.1.prot a = α} ∩ E).indicator P p) =
        ({q | q.1.prot a = p.1.prot a} ∩ E).indicator P p := by
      rw [Finset.sum_eq_single (p.1.prot a)]
      · intro α _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hfib]
    by_cases hp : p ∈ E <;> simp [hp]
  have hnum : P.toOuterMeasure (matchesDataPoint σ₀ ∩ {p | p.2 = δ}) =
      c * P.toOuterMeasure (matchesDataPoint σ₀) := by
    rw [hsum_part (matchesDataPoint σ₀ ∩ {p | p.2 = δ}),
      hsum_part (matchesDataPoint σ₀), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have heq1 : {p : FullAssignment A X ValA ValX × Vt | p.1.prot a = α} ∩
        (matchesDataPoint σ₀ ∩ {p | p.2 = δ}) =
        matchesDataPoint (σ₀.updateProt a α) ∩ {p | p.2 = δ} := by
      rw [matchesDataPoint_updateProt ha0 α, Set.inter_assoc]
    rw [heq1, hterm α, matchesDataPoint_updateProt ha0 α]
  have hden_pos : P.toOuterMeasure (matchesDataPoint (Vt := Vt) σ₀) ≠ 0 := by
    intro hzero
    rw [PMF.toOuterMeasure_apply_eq_zero_iff] at hzero
    obtain ⟨p, hp1, hp2⟩ := hσ
    exact Set.disjoint_left.mp hzero hp2 hp1
  have hden_top : P.toOuterMeasure (matchesDataPoint (Vt := Vt) σ₀) ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact P.tsum_coe_indicator_ne_top _
  rw [empiricalClassifier_apply_of_pos P hσ δ, hnum, ENNReal.mul_div_cancel_right hden_pos hden_top]

end WeakeningAndCondIndep

section Table1AndObservation

/-- Raw integer counts of the 680 data points in Table 1 (`tab:IFInter`, `main.tex:232-258`),
indexed by `(a₁, a₂, t) : Bool × Bool × Bool`. -/
def table1Count (a₁ a₂ t : Bool) : ℕ :=
  match a₁, a₂, t with
  | false, false, true => 90
  | false, false, false => 10
  | false, true, true => 180
  | false, true, false => 60
  | true, false, true => 180
  | true, false, false => 60
  | true, true, true => 90
  | true, true, false => 10

/-- Empirical probabilities of the 680 data points in Table 1 (`tab:IFInter`, `main.tex:232-258`),
indexed by `(a₁, a₂, t) : Bool × Bool × Bool`, where `false` corresponds to `α^{i_1}` and `true`
to `α^{i_2}` for attributes `a₁, a₂`, and `t = true` corresponds to `t : δ`. -/
noncomputable def table1Weight (a₁ a₂ t : Bool) : ℝ≥0∞ :=
  (table1Count a₁ a₂ t : ℝ≥0∞) / 680

private lemma ennreal_nat_div_eq {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h1 : (a : ℝ≥0∞) * d = c * b := by exact_mod_cast h
  rw [← ENNReal.mul_div_mul_right (a : ℝ≥0∞) (b : ℝ≥0∞) hd0 (ENNReal.natCast_ne_top d),
    h1, mul_comm (b : ℝ≥0∞) (d : ℝ≥0∞),
    ENNReal.mul_div_mul_right (c : ℝ≥0∞) (d : ℝ≥0∞) hb0 (ENNReal.natCast_ne_top b)]

private lemma ennreal_div_cancel_denom {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    (a / c) / (b / c) = a / b := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c]
  exact ENNReal.mul_div_mul_right a b (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc0)

private lemma table1Weight_sum :
    ∑ p : (Bool → Bool) × Bool, table1Weight (p.1 false) (p.1 true) p.2 = 1 := by
  let e : (Bool × Bool × Bool) ≃ (Bool → Bool) × Bool :=
    { toFun := fun ⟨u, v, t⟩ ↦ (fun b ↦ bif b then v else u, t)
      invFun := fun ⟨f, t⟩ ↦ (f false, f true, t)
      left_inv := fun ⟨u, v, t⟩ ↦ rfl
      right_inv := fun ⟨f, t⟩ ↦ by
        apply Prod.ext
        · funext b; cases b <;> rfl
        · rfl }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_false,
    Bool.cond_true, table1Weight, table1Count]
  simp only [← ENNReal.add_div]
  have hnum : (((90 : ℕ) : ℝ≥0∞) + (10 : ℕ) + ((180 : ℕ) + (60 : ℕ)) +
      ((180 : ℕ) + (60 : ℕ) + ((90 : ℕ) + (10 : ℕ)))) = 680 := by
    norm_cast
  rw [hnum]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Exact 680-point empirical joint probability distribution of Table 1 (`tab:IFInter`,
`main.tex:232-258`) on protected attributes `A = Bool` (`false` = `a₁`, `true` = `a₂`),
no non-protected attributes (`X = Empty`), and binary target `Vt = Bool`. -/
noncomputable def table1JointPMF :
    PMF (FullAssignment Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) × Bool) :=
  let e : (FullAssignment Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) × Bool) ≃
      (Bool → Bool) × Bool :=
    { toFun := fun p ↦ (p.1.prot, p.2)
      invFun := fun q ↦ (⟨q.1, Empty.elim⟩, q.2)
      left_inv := fun ⟨⟨pA, pX⟩, t⟩ ↦ by
        apply Prod.ext
        · apply FullAssignment.ext
          · rfl
          · funext b; exact Empty.elim b
        · rfl
      right_inv := fun ⟨pA, t⟩ ↦ rfl }
  (PMF.ofFintype (fun p : (Bool → Bool) × Bool ↦ table1Weight (p.1 false) (p.1 true) p.2)
    table1Weight_sum).map e.symm

/-- Every complete assignment has strictly positive probability in `table1JointPMF`. -/
lemma table1JointPMF_apply (ω : FullAssignment Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty))
    (t : Bool) :
    table1JointPMF (ω, t) = table1Weight (ω.prot false) (ω.prot true) t := by
  classical
  unfold table1JointPMF
  rw [PMF.map_apply]
  have hω : ω = ⟨ω.prot, Empty.elim⟩ := by
    apply FullAssignment.ext
    · rfl
    · funext b; exact Empty.elim b
  have hsing : ∀ q : (Bool → Bool) × Bool,
      ((ω, t) = (⟨q.1, Empty.elim⟩, q.2)) ↔ q = (ω.prot, t) := by
    intro q
    constructor
    · intro h
      have h1 : ω.prot = q.1 := congrArg (fun x ↦ x.1.prot) h
      have h2 : t = q.2 := congrArg Prod.snd h
      exact Prod.ext h1.symm h2.symm
    · intro h
      subst h
      exact Prod.ext hω rfl
  simp only [Equiv.coe_fn_symm_mk]
  rw [tsum_eq_single (ω.prot, t)]
  · split_ifs with h
    · exact PMF.ofFintype_apply _ _
    · have hpair : (ω, t) = (⟨(ω.prot, t).1, Empty.elim⟩, (ω.prot, t).2) := Prod.ext hω rfl
      exact absurd hpair h
  · intro q hq
    split_ifs with h
    · exact absurd ((hsing q).mp h) hq
    · rfl

/-- The empirical conditional classifier induced by the 680-point dataset of Table 1
(`tab:IFInter`, `main.tex:232-258`). -/
noncomputable def table1Classifier :
    Classifier Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) Bool :=
  empiricalClassifier table1JointPMF

private lemma table1_hasPosProb
    (σ : DataPoint Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty)) :
    HasPosProb table1JointPMF σ := by
  let ω : FullAssignment Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) :=
    ⟨fun a ↦ (σ.prot a).getD false, Empty.elim⟩
  refine ⟨(ω, true), ⟨?_, ?_⟩, ?_⟩
  · intro a α h
    simp [ω, h]
  · intro x
    exact Empty.elim x
  · rw [PMF.mem_support_iff, table1JointPMF_apply]
    cases h0 : ω.prot false <;> cases h1 : ω.prot true <;>
      simp [table1Weight, table1Count]

private lemma table1_outerMeasure_eq_sum
    (s : Set (FullAssignment Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) × Bool))
    [DecidablePred (· ∈ s)] :
    table1JointPMF.toOuterMeasure s =
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ t : Bool,
        if (⟨fun b ↦ bif b then a₂ else a₁, Empty.elim⟩, t) ∈ s then
          table1Weight a₁ a₂ t
        else 0 := by
  let e : (Bool × Bool × Bool) ≃
      (FullAssignment Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) × Bool) :=
    { toFun := fun ⟨u, v, t⟩ ↦ (⟨fun b ↦ bif b then v else u, Empty.elim⟩, t)
      invFun := fun ⟨ω, t⟩ ↦ (ω.prot false, ω.prot true, t)
      left_inv := fun ⟨u, v, t⟩ ↦ rfl
      right_inv := fun ⟨ω, t⟩ ↦ by
        apply Prod.ext
        · apply FullAssignment.ext
          · funext b; cases b <;> rfl
          · funext b; exact Empty.elim b
        · rfl }
  rw [PMF.toOuterMeasure_apply, ← Equiv.tsum_eq e, tsum_fintype]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Set.indicator_apply, table1JointPMF_apply,
    Bool.cond_false, Bool.cond_true]

/-- Concrete helper data point assigning only `a₁ = v₁` in Table 1. -/
def table1OnlyA1 (v₁ : Bool) : DataPoint Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) where
  prot b := if b = false then some v₁ else none
  nonProt := Empty.elim

/-- Concrete helper data point assigning only `a₂ = v₂` in Table 1. -/
def table1OnlyA2 (v₂ : Bool) : DataPoint Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) where
  prot b := if b = true then some v₂ else none
  nonProt := Empty.elim

/-- Concrete helper data point assigning both `a₁ = v₁` and `a₂ = v₂` in Table 1. -/
def table1Both (v₁ v₂ : Bool) : DataPoint Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) where
  prot b := some (bif b then v₂ else v₁)
  nonProt := Empty.elim

private lemma empty_forall_true {P : Empty → Prop} : (∀ x : Empty, P x) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ x ↦ Empty.elim x⟩

/-- Exact marginal column probabilities in Table 1 (`main.tex:255`):
`P(t = δ | a₁ = v₁) = 270 / 340` for both values of `a₁`. -/
theorem table1Classifier_onlyA1 (v₁ : Bool) :
    table1Classifier (table1OnlyA1 v₁) true = 270 / 340 := by
  classical
  rw [table1Classifier, empiricalClassifier_apply_of_pos table1JointPMF (table1_hasPosProb _)]
  rw [table1_outerMeasure_eq_sum, table1_outerMeasure_eq_sum]
  cases v₁
  · simp only [Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq, matchesDataPoint,
      table1OnlyA1, table1Weight, table1Count, empty_forall_true, and_true, Bool.forall_bool,
      Bool.cond_false, reduceCtorEq, Option.some.injEq, forall_false, true_imp_iff,
      and_false, ↓reduceIte, add_zero, zero_add]
    simp only [← ENNReal.add_div]
    rw [ennreal_div_cancel_denom (by norm_num) (by norm_num)]
    exact_mod_cast ennreal_nat_div_eq (a := 180 + 90) (b := 180 + 60 + (90 + 10))
      (c := 270) (d := 340) (by decide) (by decide) (by decide)
  · simp only [Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq, matchesDataPoint,
      table1OnlyA1, table1Weight, table1Count, empty_forall_true, and_true, Bool.forall_bool,
      Bool.cond_false, reduceCtorEq, Option.some.injEq, forall_false, true_imp_iff,
      and_false, ↓reduceIte, add_zero]
    simp only [← ENNReal.add_div]
    rw [ennreal_div_cancel_denom (by norm_num) (by norm_num)]
    exact_mod_cast ennreal_nat_div_eq (a := 90 + 180) (b := 90 + 10 + (180 + 60))
      (c := 270) (d := 340) (by decide) (by decide) (by decide)

/-- Exact marginal row probabilities in Table 1 (`main.tex:250-252`):
`P(t = δ | a₂ = v₂) = 270 / 340` for both values of `a₂`. -/
theorem table1Classifier_onlyA2 (v₂ : Bool) :
    table1Classifier (table1OnlyA2 v₂) true = 270 / 340 := by
  classical
  rw [table1Classifier, empiricalClassifier_apply_of_pos table1JointPMF (table1_hasPosProb _)]
  rw [table1_outerMeasure_eq_sum, table1_outerMeasure_eq_sum]
  cases v₂
  · simp only [Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq, matchesDataPoint,
      table1OnlyA2, table1Weight, table1Count, empty_forall_true, and_true, Bool.forall_bool,
      Bool.cond_true, reduceCtorEq, Option.some.injEq, forall_false, true_imp_iff,
      and_false, ↓reduceIte, add_zero, zero_add]
    simp only [← ENNReal.add_div]
    rw [ennreal_div_cancel_denom (by norm_num) (by norm_num)]
    exact_mod_cast ennreal_nat_div_eq (a := 180 + 90) (b := 180 + 60 + (90 + 10))
      (c := 270) (d := 340) (by decide) (by decide) (by decide)
  · simp only [Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq, matchesDataPoint,
      table1OnlyA2, table1Weight, table1Count, empty_forall_true, and_true, Bool.forall_bool,
      Bool.cond_true, reduceCtorEq, Option.some.injEq, forall_false, true_imp_iff,
      and_false, ↓reduceIte, add_zero]
    simp only [← ENNReal.add_div]
    rw [ennreal_div_cancel_denom (by norm_num) (by norm_num)]
    exact_mod_cast ennreal_nat_div_eq (a := 90 + 180) (b := 90 + 10 + (180 + 60))
      (c := 270) (d := 340) (by decide) (by decide) (by decide)

/-- Exact joint cell probability for `(a₁ : α^{1_1}, a₂ : α^{2_1})` in Table 1 (`main.tex:250,316`):
`90 / 100 = 9 / 10`. -/
theorem table1Classifier_both_ff :
    table1Classifier (table1Both false false) true = 9 / 10 := by
  classical
  rw [table1Classifier, empiricalClassifier_apply_of_pos table1JointPMF (table1_hasPosProb _)]
  rw [table1_outerMeasure_eq_sum, table1_outerMeasure_eq_sum]
  simp only [Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq, matchesDataPoint,
    table1Both, table1Weight, table1Count, empty_forall_true, and_true, Bool.forall_bool,
    Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq, forall_false,
    true_imp_iff, and_false, ↓reduceIte, add_zero, zero_add]
  simp only [← ENNReal.add_div]
  rw [ennreal_div_cancel_denom (by norm_num) (by norm_num)]
  exact_mod_cast ennreal_nat_div_eq (a := 90) (b := 90 + 10) (c := 9) (d := 10)
    (by decide) (by decide) (by decide)

/-- Exact joint cell probability for `(a₁ : α^{1_1}, a₂ : α^{2_2})` in Table 1 (`main.tex:252,317`):
`180 / 240 = 3 / 4`. -/
theorem table1Classifier_both_ft :
    table1Classifier (table1Both false true) true = 3 / 4 := by
  classical
  rw [table1Classifier, empiricalClassifier_apply_of_pos table1JointPMF (table1_hasPosProb _)]
  rw [table1_outerMeasure_eq_sum, table1_outerMeasure_eq_sum]
  simp only [Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq, matchesDataPoint,
    table1Both, table1Weight, table1Count, empty_forall_true, and_true, Bool.forall_bool,
    Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq, forall_false,
    true_imp_iff, and_false, ↓reduceIte, add_zero, zero_add]
  simp only [← ENNReal.add_div]
  rw [ennreal_div_cancel_denom (by norm_num) (by norm_num)]
  exact_mod_cast ennreal_nat_div_eq (a := 180) (b := 180 + 60) (c := 3) (d := 4)
    (by decide) (by decide) (by decide)

private lemma pmf_bool_eq_of_true_eq {p q : PMF Bool} (h : p true = q true) : p = q := by
  ext b
  cases b with
  | true => exact h
  | false =>
    have hp : p true + p false = 1 := by
      have := p.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at this
      exact this
    have hq : q true + q false = 1 := by
      have := q.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at this
      exact this
    rw [h] at hp
    exact (ENNReal.add_right_inj (q.apply_ne_top true)).mp (hp.trans hq.symm)

private lemma nine_tenths_ne_three_fourths : (9 : ℝ≥0∞) / 10 ≠ 3 / 4 := by
  intro h
  have h1 := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at h1
  norm_num at h1

/-- Observation 2.1 (`main.tex:289-319`) witnessed directly by the 680-point empirical classifier of
Table 1 (`tab:IFInter`): `table1Classifier` is individually fair regarding `{a₁}` and regarding
`{a₂}` separately, yet is not individually fair regarding `{a₁, a₂}`. -/
theorem table1_observation_intersectionality_fails :
    IndividuallyFair table1Classifier {false} ∧
    IndividuallyFair table1Classifier {true} ∧
    ¬ IndividuallyFair table1Classifier {false, true} := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ₁ σ₂ _ hS₁ hS₂
    have h1f : (σ₁.prot false).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₁]; simp
    have h1t : ¬ (σ₁.prot true).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₁]; simp
    have h2f : (σ₂.prot false).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₂]; simp
    have h2t : ¬ (σ₂.prot true).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₂]; simp
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp h1f
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp h2f
    have e₁ : σ₁ = table1OnlyA1 v₁ := by
      apply DataPoint.ext
      · funext b
        cases b
        · simp [table1OnlyA1, hv₁]
        · simp [table1OnlyA1, Option.not_isSome_iff_eq_none.mp h1t]
      · funext x; exact Empty.elim x
    have e₂ : σ₂ = table1OnlyA1 v₂ := by
      apply DataPoint.ext
      · funext b
        cases b
        · simp [table1OnlyA1, hv₂]
        · simp [table1OnlyA1, Option.not_isSome_iff_eq_none.mp h2t]
      · funext x; exact Empty.elim x
    rw [e₁, e₂]
    exact pmf_bool_eq_of_true_eq
      ((table1Classifier_onlyA1 v₁).trans (table1Classifier_onlyA1 v₂).symm)
  · intro σ₁ σ₂ _ hS₁ hS₂
    have h1t : (σ₁.prot true).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₁]; simp
    have h1f : ¬ (σ₁.prot false).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₁]; simp
    have h2t : (σ₂.prot true).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₂]; simp
    have h2f : ¬ (σ₂.prot false).isSome := by
      rw [← DataPoint.mem_protDomain_iff, hS₂]; simp
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp h1t
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp h2t
    have e₁ : σ₁ = table1OnlyA2 v₁ := by
      apply DataPoint.ext
      · funext b
        cases b
        · simp [table1OnlyA2, Option.not_isSome_iff_eq_none.mp h1f]
        · simp [table1OnlyA2, hv₁]
      · funext x; exact Empty.elim x
    have e₂ : σ₂ = table1OnlyA2 v₂ := by
      apply DataPoint.ext
      · funext b
        cases b
        · simp [table1OnlyA2, Option.not_isSome_iff_eq_none.mp h2f]
        · simp [table1OnlyA2, hv₂]
      · funext x; exact Empty.elim x
    rw [e₁, e₂]
    exact pmf_bool_eq_of_true_eq
      ((table1Classifier_onlyA2 v₁).trans (table1Classifier_onlyA2 v₂).symm)
  · intro hIF
    have hdom1 : (table1Both false false).protDomain = {false, true} := by
      ext b; cases b <;> simp [DataPoint.protDomain, table1Both]
    have hdom2 : (table1Both false true).protDomain = {false, true} := by
      ext b; cases b <;> simp [DataPoint.protDomain, table1Both]
    have heq := congrFun (congrArg DFunLike.coe
      (hIF (table1Both false false) (table1Both false true) rfl hdom1 hdom2)) true
    rw [table1Classifier_both_ff, table1Classifier_both_ft] at heq
    exact nine_tenths_ne_three_fourths heq

/-- General form of Observation 2.1 (`main.tex:289-319` and footnote 2, `main.tex:286`):
for arbitrary attribute spaces `A, X` and value families `ValA, ValX, Vt`, whenever a set
`S ⊆ A` of protected attributes contains two distinct attributes `a₁ ≠ a₂` each admitting at least
two values, every attribute in `S` admits at least one value, and the target space `Vt` admits at
least two values, there exists a classifier `f` that is individually fair regarding every singleton
`{a}` (`a ∈ S`) yet fails to be individually fair regarding `S`. -/
theorem observation_intersectionality_fails_for_IF
    {A X Vt : Type*} {ValA : A → Type*} {ValX : X → Type*}
    {S : Set A} {a₁ a₂ : A} (hne : a₁ ≠ a₂) (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hValS : ∀ a ∈ S, Nonempty (ValA a))
    {α₁ α₁' : ValA a₁} (hα₁ : α₁ ≠ α₁')
    {α₂ α₂' : ValA a₂} (hα₂ : α₂ ≠ α₂')
    {δ₁ δ₂ : Vt} (hδ : δ₁ ≠ δ₂) :
    ∃ f : Classifier A X ValA ValX Vt,
      (∀ a ∈ S, IndividuallyFair f {a}) ∧ ¬ IndividuallyFair f S := by
  classical
  let proj : DataPoint A X ValA ValX → DataPoint Bool Empty (fun _ ↦ Bool) (fun _ ↦ Empty) :=
    fun σ ↦
      { prot := fun b ↦
          if b = false then
            (σ.prot a₁).map (fun v ↦ decide (v = α₁'))
          else
            (σ.prot a₂).map (fun v ↦ decide (v = α₂'))
        nonProt := Empty.elim }
  let embed : PMF Bool → PMF Vt := fun p ↦ p.map (fun b ↦ bif b then δ₁ else δ₂)
  let f : Classifier A X ValA ValX Vt := fun σ ↦
    if σ.protDomain = S then embed (table1Classifier (proj σ)) else PMF.pure δ₁
  refine ⟨f, ?_, ?_⟩
  · intro a _ σ₁ σ₂ _ hS₁ hS₂
    have hS_ne_singleton : S ≠ {a} := by
      intro hEq
      have h1 : a₁ = a := by simpa [hEq] using ha₁
      have h2 : a₂ = a := by simpa [hEq] using ha₂
      exact hne (h1.trans h2.symm)
    have h1 : σ₁.protDomain ≠ S := fun h ↦ hS_ne_singleton (h.symm.trans hS₁)
    have h2 : σ₂.protDomain ≠ S := fun h ↦ hS_ne_singleton (h.symm.trans hS₂)
    simp [f, h1, h2]
  · intro hIF
    let mkσ : Bool → Bool → DataPoint A X ValA ValX := fun b₁ b₂ ↦
      { prot := fun a ↦
          if h1 : a = a₁ then some (h1 ▸ (if b₁ then α₁' else α₁))
          else if h2 : a = a₂ then some (h2 ▸ (if b₂ then α₂' else α₂))
          else if hS : a ∈ S then some (hValS a hS).some
          else none
        nonProt := fun _ ↦ none }
    have hdom : ∀ b₁ b₂, (mkσ b₁ b₂).protDomain = S := by
      intro b₁ b₂
      ext a
      simp only [DataPoint.protDomain, Set.mem_ofPred_eq, mkσ]
      by_cases h1 : a = a₁
      · subst h1; simp [ha₁]
      · by_cases h2 : a = a₂
        · subst h2; simp [h1, ha₂]
        · by_cases hS : a ∈ S <;> simp [h1, h2, hS]
    have hproj_ff : proj (mkσ false false) = table1Both false false := by
      apply DataPoint.ext
      · funext b
        cases b
        · simp [proj, mkσ, table1Both, hα₁]
        · simp [proj, mkσ, table1Both, hne.symm, hα₂]
      · funext x; exact Empty.elim x
    have hproj_ft : proj (mkσ false true) = table1Both false true := by
      apply DataPoint.ext
      · funext b
        cases b
        · simp [proj, mkσ, table1Both, hα₁]
        · simp [proj, mkσ, table1Both, hne.symm]
      · funext x; exact Empty.elim x
    have heq := hIF (mkσ false false) (mkσ false true) rfl (hdom false false) (hdom false true)
    simp only [f, hdom, ↓reduceIte, hproj_ff, hproj_ft] at heq
    have heval := congrFun (congrArg DFunLike.coe heq) δ₁
    have hembed : ∀ p : PMF Bool, embed p δ₁ = p true := by
      intro p
      simp only [embed, PMF.map_apply]
      rw [tsum_fintype, Fintype.sum_bool]
      simp [hδ]
    rw [hembed, hembed, table1Classifier_both_ff, table1Classifier_both_ft] at heval
    exact nine_tenths_ne_three_fourths heval

end Table1AndObservation

end Papers.arxiv_2507_14650

