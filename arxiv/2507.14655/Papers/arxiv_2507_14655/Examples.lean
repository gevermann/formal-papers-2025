module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Ceragioli, Giuseppe Primiero, "A
   Proof System with Causal Labels (Part II): checking Counterfactual Fairness",
   arXiv:2507.14655, https://arxiv.org/abs/2507.14655. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14655.Calculus

import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Tactic.NormNum

/-!
# Concrete Examples, Figure 1, Counterexamples, and Non-Vacuity Witnesses

This module formalizes all concrete graphs, sequents, and derivations from Leonardo Ceragioli and
Giuseppe Primiero, *"A Proof System with Causal Labels (Part II): checking Counterfactual
Fairness"* (`arXiv:2507.14655`), together with compiling counterexamples to the literal converse
claim at `main.tex:476` and joint non-vacuity / fairness-separation witnesses:

- **Figure 1 (`fig:intervention`, `main.tex:257–325`) & Example 2 (`eq:ex1`–`eq:ex3`,
  `main.tex:480–514`)**: 7-variable loan causal graph, acyclicity via `Relation.acyclic_of_rank`,
  exact graph intervention (`fig1_interveneEdges_eq`), exact characterization of descendants and
  shaded boxes (`fig1a_strictDescendant_ms_iff`), endogenous non-descendant retention (`degree`),
  exact step-by-step Table 1 and exact-calculus derivations, and verification of **CF**.
- **Example 1 (`main.tex:398–406`)**: 4-variable age/income/loan causal graph, vacuous
  intervention on exogenous `Age`, failure of exact **CF** (`0.60 ≠ 0.50`), and `0.10`-threshold /
  `StatisticallyClose` **CF**.
- **Counterexamples to literal Table 1 converse (`main.tex:410, 476`)**: compiling standard-Lean-
  axioms witnesses on Figure 1 showing both subset-candidate over-derivability (including a
  strictly unfair classifier passing literal Table 1) and spurious-edge erasure under `▷-Cut*`,
  contrasted with exact rejection by `ExactCounterfactualDerives` and `GuardedDerives`.
- **Fairness separation & joint non-vacuity**: separating Counterfactual Fairness from Individual
  Fairness (`main.tex:239–249`) and witnessing all standing hypotheses jointly on Figure 1.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14655

/-! ## Shared Value Types and Binary Loan PMF -/

/-- Gender attribute values used in Figure 1 and Section 2 (`m`, `f`). -/
inductive GenderVal : Type
  /-- Male (`m`). -/
  | male
  /-- Female (`f`). -/
  | female
  deriving DecidableEq

/-- Marital status values used in Figure 1 and Examples 1–2 (`mar`, `div`, `single`). -/
inductive MaritalStatus : Type
  /-- Married (`mar`). -/
  | married
  /-- Divorced (`div`). -/
  | divorced
  /-- Single. -/
  | single
  deriving DecidableEq

/-- Educational degree values used in Figure 1 and Example 2. -/
inductive DegreeVal : Type
  /-- Doctoral degree (`PhD`). -/
  | phd
  /-- Master's degree. -/
  | masters
  /-- Bachelor's degree. -/
  | bachelors
  deriving DecidableEq

/-- Binary loan approval probability distribution with approval probability `p ∈ [0, 1]`
(`true` = `Loan : yes`, `false` = `Loan : no`). -/
noncomputable def loanPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal), by
    have hsum : (∑ b : Bool, if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- The probability assigned to `Loan : yes` (`true`) by `loanPMF p hp` is `p`. -/
@[simp]
theorem loanPMF_true (p : NNReal) (hp : p ≤ 1) : loanPMF p hp true = (p : ENNReal) := by
  rfl

/-- The probability assigned to `Loan : no` (`false`) by `loanPMF p hp` is `1 - p`. -/
@[simp]
theorem loanPMF_false (p : NNReal) (hp : p ≤ 1) :
    loanPMF p hp false = ((1 - p : NNReal) : ENNReal) := by
  rfl

private theorem nnreal_le_one_of_coe {p : NNReal} (h : (p : ℝ) ≤ 1) : p ≤ 1 := by
  exact_mod_cast h

private theorem le_one_three_fifths : (3 / 5 : NNReal) ≤ 1 :=
  nnreal_le_one_of_coe (by push_cast; norm_num)

private theorem le_one_one_half : (1 / 2 : NNReal) ≤ 1 :=
  nnreal_le_one_of_coe (by push_cast; norm_num)

private theorem le_one_one_fifth : (1 / 5 : NNReal) ≤ 1 :=
  nnreal_le_one_of_coe (by push_cast; norm_num)

/-! ## Figure 1 (`fig:intervention`, `main.tex:257–325`) and Example 2 (`main.tex:480–514`) -/

/-- The seven variables occurring in Figure 1 (`fig:intervention`, `main.tex:265–271`). -/
inductive LoanVar : Type
  /-- Protected attribute `Gender` (`G.`). -/
  | gender
  /-- Protected attribute `MS` (marital status). -/
  | ms
  /-- Unprotected attribute `Degree` (`Deg.`). -/
  | degree
  /-- Unprotected attribute `Experience` (`Exp`). -/
  | experience
  /-- Unprotected attribute `GAI` (gross annual income). -/
  | gai
  /-- Target variable `Loan` (`Ln`). -/
  | loan
  /-- Unprotected attribute `SAT score` (`SAT`). -/
  | sat
  deriving DecidableEq

/-- Value domain `V_v` of each variable in Figure 1 / Example 2 (`main.tex:485`). -/
abbrev LoanVal : LoanVar → Type
  | .gender => GenderVal
  | .ms => MaritalStatus
  | .degree => DegreeVal
  | .experience => ℕ
  | .gai => ℕ
  | .loan => Bool
  | .sat => ℕ

instance (v : LoanVar) : DecidableEq (LoanVal v) := by
  cases v <;> infer_instance

/-- Protected variables in Figure 1 (`Gender` and `MS`, Section 3, `main.tex:347`). -/
def loanProtected : Set LoanVar :=
  {LoanVar.gender, LoanVar.ms}

/-- Non-protected feature variables in Figure 1 (`Degree`, `Experience`, `GAI`, `SAT`). -/
def loanUnprotected : Set LoanVar :=
  {LoanVar.degree, LoanVar.experience, LoanVar.gai, LoanVar.sat}

/-- Protected and non-protected variables in Figure 1 are disjoint (Section 1, `main.tex:184`). -/
theorem loanProtected_disjoint_unprotected : Disjoint loanProtected loanUnprotected := by
  rw [Set.disjoint_left]
  intro v hvA hvX
  cases v <;> simp only [loanProtected, loanUnprotected, Set.mem_insert_iff,
    Set.mem_singleton_iff, reduceCtorEq, or_self] at hvA hvX

/-- `LoanVar.ms` is a protected variable in Figure 1. -/
theorem ms_mem_loanProtected : LoanVar.ms ∈ loanProtected := by
  simp only [loanProtected, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]

/-- The 10 directed edges of Figure 1(a) (Graph of Factual Data Point, `main.tex:274–283`). -/
def fig1aEdges : Finset (LoanVar × LoanVar) :=
  {(.gender, .ms), (.gender, .degree), (.gender, .experience),
   (.degree, .experience), (.degree, .gai), (.experience, .gai),
   (.ms, .loan), (.gai, .loan), (.sat, .degree), (.ms, .experience)}

/-- The 9 directed edges of Figure 1(b) (Graph after intervention assigning `divorced` to `MS`,
`main.tex:307–315`). -/
def fig1bEdges : Finset (LoanVar × LoanVar) :=
  {(.gender, .degree), (.gender, .experience),
   (.degree, .experience), (.degree, .gai), (.experience, .gai),
   (.ms, .loan), (.gai, .loan), (.sat, .degree), (.ms, .experience)}

/-- Topological rank witnessing acyclicity of Figure 1(a). -/
private def fig1Rank : LoanVar → ℕ
  | .gender => 0
  | .sat => 0
  | .ms => 1
  | .degree => 1
  | .experience => 2
  | .gai => 3
  | .loan => 4

/-- Figure 1(a) is acyclic (via `CslibFrontier.Foundations.Relation.Acyclic`'s
`Relation.acyclic_of_rank`). -/
theorem fig1a_acyclic : Relation.Acyclic (digraphOfEdges fig1aEdges).Adj := by
  refine Relation.acyclic_of_rank (f := fig1Rank) fun a b hab ↦ ?_
  rw [digraphOfEdges_adj] at hab
  simp only [fig1aEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Figure 1(a) as a certified `CausalGraph LoanVar` (Definition 3.1). -/
def fig1aCausalGraph : CausalGraph LoanVar where
  graph := digraphOfEdges fig1aEdges
  acyclic := fig1a_acyclic

/-- The underlying digraph of `fig1aCausalGraph` is `digraphOfEdges fig1aEdges`. -/
@[simp]
theorem fig1aCausalGraph_graph : fig1aCausalGraph.graph = digraphOfEdges fig1aEdges := by
  rfl

/-- Intervening on `MS` in Figure 1(a) yields the exact edge set of Figure 1(b)
(`main.tex:288–319`). -/
theorem fig1_interveneEdges_eq : interveneEdges fig1aEdges .ms = fig1bEdges := by
  ext ⟨u, v⟩
  rw [mem_interveneEdges]
  cases u <;> cases v <;> decide

/-- Helper: every step in `fig1aEdges` strictly increases `fig1Rank`. -/
private theorem fig1Rank_lt_of_adj {u v : LoanVar} (h : (digraphOfEdges fig1aEdges).Adj u v) :
    fig1Rank u < fig1Rank v := by
  rw [digraphOfEdges_adj] at h
  simp only [fig1aEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Helper: `Relation.TransGen` on `fig1aEdges` strictly increases `fig1Rank`. -/
private theorem fig1Rank_lt_of_transGen {u v : LoanVar}
    (h : Relation.TransGen (digraphOfEdges fig1aEdges).Adj u v) :
    fig1Rank u < fig1Rank v := by
  induction h with
  | single huv => exact fig1Rank_lt_of_adj huv
  | tail _ hbc ih => exact lt_trans ih (fig1Rank_lt_of_adj hbc)

/-- Exact characterization of strict descendants of `MS` in Figure 1(a): precisely the three
shaded nodes `{Experience, GAI, Loan}` in Figure 1(b) (`main.tex:303–305, 322`). -/
theorem fig1a_strictDescendant_ms_iff (v : LoanVar) :
    Relation.TransGen fig1aCausalGraph.graph.Adj .ms v ↔
      v = .experience ∨ v = .gai ∨ v = .loan := by
  rw [fig1aCausalGraph_graph]
  constructor
  · intro h
    have hlt := fig1Rank_lt_of_transGen h
    cases v
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hlt (by decide)
  · rintro (rfl | rfl | rfl)
    · exact Relation.TransGen.single ((digraphOfEdges_adj _ _ _).mpr (by decide))
    · exact Relation.TransGen.tail
        (Relation.TransGen.single (b := .experience)
          ((digraphOfEdges_adj _ _ _).mpr (by decide)))
        ((digraphOfEdges_adj _ _ _).mpr (by decide))
    · exact Relation.TransGen.single ((digraphOfEdges_adj _ _ _).mpr (by decide))

/-- Exact characterization of mediate effects of `MS` (`MS ▸ v`) in Figure 1(a):
`{MS, Experience, GAI, Loan}`. -/
theorem fig1a_mediateCause_ms_iff (v : LoanVar) :
    MediateCause fig1aCausalGraph.graph .ms v ↔
      v = .ms ∨ v = .experience ∨ v = .gai ∨ v = .loan := by
  rw [mediateCause_iff, Relation.reflTransGen_iff_eq_or_transGen, fig1a_strictDescendant_ms_iff,
    eq_comm]

/-- `Degree` is endogenous in Figure 1(a) (caused by `Gender` and `SAT`), yet NOT a consequence
of `MS`; thus the modified non-descendant approach (`main.tex:362–364`) strictly retains more
factual information than keeping only exogenous variables (`Gender`, `SAT`). -/
theorem fig1a_degree_endogenous_and_nonDescendant :
    IsEndogenous fig1aCausalGraph.graph .degree ∧
      ¬ MediateCause fig1aCausalGraph.graph .ms .degree := by
  refine ⟨?_, ?_⟩
  · rw [isEndogenous_iff, fig1aCausalGraph_graph]
    exact ⟨.gender, (digraphOfEdges_adj _ _ _).mpr (by decide)⟩
  · rw [fig1a_mediateCause_ms_iff]
    decide

/-- `MS` is endogenous in Figure 1(a) (`Gender ▷ MS`, `main.tex:347`). -/
theorem fig1a_ms_isEndogenous : IsEndogenous fig1aCausalGraph.graph .ms := by
  rw [isEndogenous_iff, fig1aCausalGraph_graph]
  exact ⟨.gender, (digraphOfEdges_adj _ _ _).mpr (by decide)⟩

/-- The factual judgment set of Example 2 (`eq:ex1`, `main.tex:485`):
`{G.: m, MS: mar, SAT: 1100, GAI: 65K, Deg.: PhD, Exp: 5y}`. -/
def ex2FactualJudgments : Finset (Judgment LoanVal) :=
  {⟨.gender, .male⟩, ⟨.ms, .married⟩, ⟨.sat, 1100⟩,
   ⟨.gai, 65⟩, ⟨.degree, .phd⟩, ⟨.experience, 5⟩}

/-- The factual Data Point of Example 2 (`eq:ex1`, `main.tex:485`). -/
def ex2Factual : DataPoint loanProtected loanUnprotected LoanVal where
  judgments := ex2FactualJudgments
  mem_vars := by
    intro j hj
    simp only [ex2FactualJudgments, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_union, loanProtected, loanUnprotected, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]
  functional := by
    rw [isFunctional_iff]
    intro v γ₁ γ₂ h₁ h₂
    simp only [Finset.mem_coe, ex2FactualJudgments, Finset.mem_insert, Finset.mem_singleton]
      at h₁ h₂
    rcases h₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;>
      cases h₁ <;> cases h₂ <;> rfl

/-- The counterfactual candidate judgment set of Example 2 (`eq:ex2`, `main.tex:489`):
`{G.: m, MS: div, SAT: 1100, Deg.: PhD}`. -/
def ex2CounterfactualJudgments : Finset (Judgment LoanVal) :=
  {⟨.gender, .male⟩, ⟨.ms, .divorced⟩, ⟨.sat, 1100⟩, ⟨.degree, .phd⟩}

/-- The counterfactual Data Point of Example 2 (`eq:ex2`, `main.tex:489`). -/
def ex2Counterfactual : DataPoint loanProtected loanUnprotected LoanVal where
  judgments := ex2CounterfactualJudgments
  mem_vars := by
    intro j hj
    simp only [ex2CounterfactualJudgments, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_union, loanProtected, loanUnprotected, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]
  functional := by
    rw [isFunctional_iff]
    intro v γ₁ γ₂ h₁ h₂
    simp only [Finset.mem_coe, ex2CounterfactualJudgments, Finset.mem_insert,
      Finset.mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ | h₂ | h₂ <;>
      cases h₁ <;> cases h₂ <;> rfl

/-- The intervention context `[▷_f, σ_ex1] I(MS : div)` of Example 2 (`eq:ex3`, `main.tex:494`). -/
def ex2Intervention : Intervention LoanVar LoanVal where
  edges := fig1aEdges
  dataPoint := ex2Factual.judgments
  var := .ms
  val := .divorced

/-- Computing the counterfactual Data Point of `eq:ex1` under `I(MS : div)` in Figure 1(a)
produces `eq:ex2` verbatim (`main.tex:485–490`). -/
theorem ex2_counterfactual_eq :
    ex2Factual.counterfactual fig1aCausalGraph.graph .ms ms_mem_loanProtected .divorced =
      ex2Counterfactual := by
  ext j
  simp only [← DataPoint.mem_iff]
  rw [DataPoint.mem_counterfactual]
  simp only [DataPoint.mem_iff, ex2Factual, ex2Counterfactual,
    ex2FactualJudgments, ex2CounterfactualJudgments, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨hmem, hnc⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd ((fig1a_mediateCause_ms_iff .ms).mpr (Or.inl rfl)) hnc
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd ((fig1a_mediateCause_ms_iff .gai).mpr (Or.inr (Or.inr (Or.inl rfl)))) hnc
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd ((fig1a_mediateCause_ms_iff .experience).mpr (Or.inr (Or.inl rfl))) hnc
  · rintro (rfl | rfl | rfl | rfl)
    · refine Or.inr ⟨Or.inl rfl, ?_⟩
      rw [fig1a_mediateCause_ms_iff]
      decide
    · exact Or.inl rfl
    · refine Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [fig1a_mediateCause_ms_iff]
      decide
    · refine Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rw [fig1a_mediateCause_ms_iff]
      decide

/-- `ex2Intervention.counterfactualJudgments` equals `ex2Counterfactual.judgments`. -/
private theorem ex2Intervention_counterfactualJudgments_eq :
    ex2Intervention.counterfactualJudgments = ex2Counterfactual.judgments := by
  ext j
  rw [Intervention.mem_counterfactualJudgments, Intervention.mem_retainedJudgments,
    ← DataPoint.mem_iff, ← ex2_counterfactual_eq, DataPoint.mem_counterfactual]
  rfl

/-- Concrete classifier for Example 2 (`main.tex:485–490`) assigning `Loan : yes` probability
`0.60 = 3/5` to both `eq:ex1` and `eq:ex2`, and `0.50 = 1/2` to other Data Points. -/
noncomputable def ex2Classifier : Classifier loanProtected loanUnprotected LoanVal .loan :=
  fun σ ↦
    let _ : Decidable (σ = ex2Factual ∨ σ = ex2Counterfactual) := Classical.propDecidable _
    if σ = ex2Factual ∨ σ = ex2Counterfactual then
      loanPMF (3 / 5 : NNReal) le_one_three_fifths
    else
      loanPMF (1 / 2 : NNReal) le_one_one_half

/-- `ex2Classifier` satisfies `eq:ex1` (`main.tex:485`): probability `0.60` for `Loan : yes`. -/
theorem ex2Classifier_factual :
    ex2Classifier ex2Factual true = ((3 / 5 : NNReal) : ENNReal) := by
  simp only [ex2Classifier, true_or, ↓reduceIte, loanPMF_true]

/-- `ex2Classifier` satisfies `eq:ex2` (`main.tex:489`): probability `0.60` for `Loan : yes`. -/
theorem ex2Classifier_counterfactual :
    ex2Classifier ex2Counterfactual true = ((3 / 5 : NNReal) : ENNReal) := by
  simp only [ex2Classifier, or_true, ↓reduceIte, loanPMF_true]

/-- `fig1bEdges` is acyclic (subgraph of `fig1aEdges`). -/
theorem fig1b_acyclic : Relation.Acyclic (digraphOfEdges fig1bEdges).Adj := by
  rw [← fig1_interveneEdges_eq, digraphOfEdges_interveneEdges, ← fig1aCausalGraph_graph,
    ← CausalGraph.intervene_graph]
  exact (fig1aCausalGraph.intervene .ms).acyclic

/-- Explicit step-by-step derivation of `eq:ex3` (`main.tex:497–510`) in the literal Table 1
calculus (`C-W` → `I-Cut` → 9 applications of `▷-Cut` → 3 applications of `v-Cut`). -/
theorem ex2_derives_literal_stepwise :
    LiteralDerives (AcyclicClassifierBase ex2Classifier) ex2Intervention
      ∅ ∅ true ((3 / 5 : NNReal) : ENNReal) := by
  have hnc_deg : ∀ M : Set LoanVar,
      ¬ MediateCauseVia (digraphOfEdges ex2Intervention.edges).Adj M .ms .degree := by
    intro M hM
    have hmc : MediateCause fig1aCausalGraph.graph .ms .degree :=
      exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩
    exact fig1a_degree_endogenous_and_nonDescendant.2 hmc
  have hnc_sat : ∀ M : Set LoanVar,
      ¬ MediateCauseVia (digraphOfEdges ex2Intervention.edges).Adj M .ms .sat := by
    intro M hM
    have hmc : MediateCause fig1aCausalGraph.graph .ms .sat :=
      exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩
    rw [fig1a_mediateCause_ms_iff] at hmc
    exact absurd hmc (by decide)
  have hnc_gen : ∀ M : Set LoanVar,
      ¬ MediateCauseVia (digraphOfEdges ex2Intervention.edges).Adj M .ms .gender := by
    intro M hM
    have hmc : MediateCause fig1aCausalGraph.graph .ms .gender :=
      exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩
    rw [fig1a_mediateCause_ms_iff] at hmc
    exact absurd hmc (by decide)
  -- Step 4 (bottom of proof tree): 3 applications of v-Cut erasing G:m, SAT:1100, Deg:PhD
  refine LiteralDerives.varCut (j := ⟨.degree, .phd⟩) (by decide) hnc_deg ?_
  refine LiteralDerives.varCut (j := ⟨.sat, 1100⟩) (by decide) hnc_sat ?_
  refine LiteralDerives.varCut (j := ⟨.gender, .male⟩) (by decide) hnc_gen ?_
  -- Step 3: 9 applications of ▷-Cut erasing the 9 edges of Figure 1(b)
  refine LiteralDerives.edgeCut (u := .ms) (v := .experience) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .sat) (v := .degree) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .gai) (v := .loan) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .ms) (v := .loan) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .experience) (v := .gai) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .degree) (v := .gai) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .degree) (v := .experience) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .gender) (v := .experience) (by decide) ?_
  refine LiteralDerives.edgeCut (u := .gender) (v := .degree) (by decide) ?_
  -- Step 2: I-Cut erasing MS:div
  refine LiteralDerives.iCut ?_
  -- Step 1 (top of proof tree): C-Weakening from ground sequent eq:ex2
  refine LiteralDerives.cWeakening ?_
  have hbase : AcyclicClassifierBase ex2Classifier fig1bEdges ex2Counterfactual.judgments
      true ((3 / 5 : NNReal) : ENNReal) := by
    rw [acyclicClassifierBase_iff, classifierBase_dataPoint_iff]
    exact ⟨fig1b_acyclic, ex2Classifier_counterfactual⟩
  convert hbase using 1
  · decide
  · decide

/-- Example 2 derivation in the exact obligation-tracked calculus (`ExactCounterfactualDerives`). -/
theorem ex2_derives_exact :
    ExactCounterfactualDerives (AcyclicClassifierBase ex2Classifier) ex2Intervention
      true ((3 / 5 : NNReal) : ENNReal) := by
  rw [ex2Intervention, exactCounterfactualDerives_acyclicClassifier_iff
    (G := fig1aCausalGraph) (ha := ms_mem_loanProtected) rfl,
    ex2_counterfactual_eq]
  exact ex2Classifier_counterfactual

/-- Example 2 conclusion (`main.tex:513`): `ex2Classifier` satisfies full distribution-level
Counterfactual Fairness (**CF**) at `eq:ex1` under intervention `I(MS : div)`. -/
theorem ex2_satisfies_cf :
    IsCounterfactuallyFairAt ex2Classifier fig1aCausalGraph ex2Factual
      .ms ms_mem_loanProtected .divorced := by
  have hval : IsCounterfactuallyFairAtVal ex2Classifier fig1aCausalGraph ex2Factual
      .ms ms_mem_loanProtected .divorced true := by
    rw [isCounterfactuallyFairAtVal_iff, ex2_counterfactual_eq,
      ex2Classifier_counterfactual, ex2Classifier_factual]
  exact isCounterfactuallyFairAt_of_binary_val Fintype.card_bool hval

/-! ## Example 1 (`main.tex:398–406`): Factual and Counterfactual Sequents -/

/-- The four variables occurring in Example 1 (`main.tex:401–404`). -/
inductive Ex1Var : Type
  /-- Protected attribute `Age`. -/
  | age
  /-- Unprotected attribute `MS`. -/
  | ms
  /-- Unprotected attribute `GAI`. -/
  | gai
  /-- Target variable `Loan`. -/
  | loan
  deriving DecidableEq

/-- Value domains for Example 1 (`Age : ℕ`, `MS : MaritalStatus`, `GAI : ℕ`, `Loan : Bool`). -/
abbrev Ex1Val : Ex1Var → Type
  | .age => ℕ
  | .ms => MaritalStatus
  | .gai => ℕ
  | .loan => Bool

instance (v : Ex1Var) : DecidableEq (Ex1Val v) := by
  cases v <;> infer_instance

/-- Protected variable set `{Age}` of Example 1. -/
def ex1Protected : Set Ex1Var := {Ex1Var.age}

/-- `Ex1Var.age` belongs to `ex1Protected`. -/
theorem age_mem_ex1Protected : Ex1Var.age ∈ ex1Protected := by
  simp only [ex1Protected, Set.mem_singleton_iff]

/-- Non-protected variable set `{MS, GAI}` of Example 1. -/
def ex1Unprotected : Set Ex1Var := {Ex1Var.ms, Ex1Var.gai}

/-- Protected and non-protected variables of Example 1 are disjoint. -/
theorem ex1Protected_disjoint_unprotected : Disjoint ex1Protected ex1Unprotected := by
  rw [Set.disjoint_left]
  intro v hvA hvX
  cases v <;> simp only [ex1Protected, ex1Unprotected, Set.mem_insert_iff,
    Set.mem_singleton_iff, reduceCtorEq, or_self] at hvA hvX

/-- The four immediate causal relations of Example 1 (`main.tex:401`):
`Age ▷ MS`, `Age ▷ GAI`, `Age ▷ Loan`, `GAI ▷ Loan`. -/
def ex1Edges : Finset (Ex1Var × Ex1Var) :=
  {(.age, .ms), (.age, .gai), (.age, .loan), (.gai, .loan)}

private def ex1Rank : Ex1Var → ℕ
  | .age => 0
  | .ms => 1
  | .gai => 1
  | .loan => 2

/-- Example 1's causal graph is acyclic. -/
theorem ex1_acyclic : Relation.Acyclic (digraphOfEdges ex1Edges).Adj := by
  refine Relation.acyclic_of_rank (f := ex1Rank) fun a b hab ↦ ?_
  rw [digraphOfEdges_adj] at hab
  simp only [ex1Edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Example 1's causal graph as a certified `CausalGraph Ex1Var`. -/
def ex1CausalGraph : CausalGraph Ex1Var where
  graph := digraphOfEdges ex1Edges
  acyclic := ex1_acyclic

/-- The underlying digraph of `ex1CausalGraph` is `digraphOfEdges ex1Edges`. -/
@[simp]
theorem ex1CausalGraph_graph : ex1CausalGraph.graph = digraphOfEdges ex1Edges := by
  rfl

/-- `Age` is exogenous in Example 1, so graph intervention on `Age` is vacuous
(`main.tex:356`). -/
theorem ex1_age_isExogenous : IsExogenous ex1CausalGraph.graph .age := by
  rw [isExogenous_iff, ex1CausalGraph_graph]
  intro u hu
  rw [digraphOfEdges_adj] at hu
  cases u <;> exact absurd hu (by decide)

/-- Every variable in Example 1 is a mediate effect of `Age`. -/
theorem ex1_mediateCause_age (v : Ex1Var) : MediateCause ex1CausalGraph.graph .age v := by
  rw [mediateCause_iff, ex1CausalGraph_graph]
  cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ((digraphOfEdges_adj _ _ _).mpr (by decide))
  · exact Relation.ReflTransGen.single ((digraphOfEdges_adj _ _ _).mpr (by decide))
  · exact Relation.ReflTransGen.single ((digraphOfEdges_adj _ _ _).mpr (by decide))

/-- Factual Data Point of Example 1 (`main.tex:401`): `{Age : 27, GAI : 40}`. -/
def ex1Factual : DataPoint ex1Protected ex1Unprotected Ex1Val where
  judgments := {⟨.age, 27⟩, ⟨.gai, 40⟩}
  mem_vars := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [Set.mem_union, ex1Protected, ex1Unprotected, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]
  functional := by
    rw [isFunctional_iff]
    intro v γ₁ γ₂ h₁ h₂
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> cases h₁ <;> cases h₂ <;> rfl

/-- Counterfactual Data Point of Example 1 under `I(Age : 35)`: `{Age : 35}` (`GAI` is dropped
as an effect of `Age`). -/
def ex1Counterfactual : DataPoint ex1Protected ex1Unprotected Ex1Val where
  judgments := {⟨.age, 35⟩}
  mem_vars := by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    rcases hj with rfl
    exact Or.inl age_mem_ex1Protected
  functional := by
    rw [isFunctional_iff]
    intro v γ₁ γ₂ h₁ h₂
    simp only [Finset.mem_coe, Finset.mem_singleton] at h₁ h₂
    cases h₁; cases h₂; rfl

/-- The counterfactual Data Point of Example 1 under `I(Age : 35)` is `{Age : 35}`. -/
theorem ex1_counterfactual_eq :
    ex1Factual.counterfactual ex1CausalGraph.graph .age age_mem_ex1Protected 35 =
      ex1Counterfactual := by
  ext j
  simp only [← DataPoint.mem_iff]
  rw [DataPoint.mem_counterfactual]
  simp only [DataPoint.mem_iff, ex1Factual, ex1Counterfactual,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨_, hnc⟩)
    · rfl
    · exact absurd (ex1_mediateCause_age j.1) hnc
  · rintro rfl
    exact Or.inl rfl

/-- Concrete classifier for Example 1 (`main.tex:401–404`): outputs `0.60` on `{Age: 27, GAI: 40}`
and `0.50` on `{Age: 35}`. -/
noncomputable def ex1Classifier : Classifier ex1Protected ex1Unprotected Ex1Val .loan :=
  fun σ ↦
    let _ : Decidable (σ = ex1Factual) := Classical.propDecidable _
    if σ = ex1Factual then
      loanPMF (3 / 5 : NNReal) le_one_three_fifths
    else
      loanPMF (1 / 2 : NNReal) le_one_one_half

/-- The counterfactual sequent of Example 1 (`main.tex:404`, probability `0.50 = 1/2`) is
derivable in `ExactCounterfactualDerives`. -/
theorem ex1_derives_exact :
    ExactCounterfactualDerives (AcyclicClassifierBase ex1Classifier)
      ⟨ex1Edges, ex1Factual.judgments, .age, 35⟩ true ((1 / 2 : NNReal) : ENNReal) := by
  rw [exactCounterfactualDerives_acyclicClassifier_iff (G := ex1CausalGraph)
    (ha := age_mem_ex1Protected) rfl, ex1_counterfactual_eq]
  have hne : ex1Counterfactual ≠ ex1Factual := by
    intro h
    have hmem : (⟨.age, 27⟩ : Judgment Ex1Val) ∈ ex1Counterfactual.judgments := by
      rw [h]
      exact Finset.mem_insert_self _ _
    exact absurd hmem (by decide)
  simp only [ex1Classifier, hne, ↓reduceIte, loanPMF_true]

/-- Example 1 does NOT satisfy exact Counterfactual Fairness (`0.60 ≠ 0.50`), while it DOES
satisfy `0.10`-threshold and `StatisticallyClose ... (1/10)` Counterfactual Fairness
(`main.tex:401–404, 478`). -/
theorem ex1_not_exact_cf_and_threshold_cf :
    ¬ IsCounterfactuallyFairAt ex1Classifier ex1CausalGraph ex1Factual
        .age age_mem_ex1Protected 35 ∧
      IsThresholdCounterfactuallyFairAtVal ex1Classifier ex1CausalGraph ex1Factual
        .age age_mem_ex1Protected 35 true (1 / 10) ∧
      IsStatisticallyCounterfactuallyFairAt ex1Classifier ex1CausalGraph ex1Factual
        .age age_mem_ex1Protected 35 (1 / 10 : NNReal) := by
  have hne : ex1Counterfactual ≠ ex1Factual := by
    intro h
    have hmem : (⟨.age, 27⟩ : Judgment Ex1Val) ∈ ex1Counterfactual.judgments := by
      rw [h]
      exact Finset.mem_insert_self _ _
    exact absurd hmem (by decide)
  have hf_fact : ex1Classifier ex1Factual = loanPMF (3 / 5 : NNReal) le_one_three_fifths := by
    simp only [ex1Classifier, ↓reduceIte]
  have hf_cf : ex1Classifier ex1Counterfactual = loanPMF (1 / 2 : NNReal) le_one_one_half := by
    simp only [ex1Classifier, hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [isCounterfactuallyFairAt_iff, ex1_counterfactual_eq, hf_cf, hf_fact]
    intro heq
    have htrue := congrArg (fun p : PMF Bool ↦ p true) heq
    simp only [loanPMF_true] at htrue
    have hreal := congrArg ENNReal.toReal htrue
    simp only [ENNReal.coe_toReal] at hreal
    push_cast at hreal
    norm_num at hreal
  · rw [isThresholdCounterfactuallyFairAtVal_iff, ex1_counterfactual_eq, hf_cf, hf_fact,
      loanPMF_true, loanPMF_true, ENNReal.coe_toReal, ENNReal.coe_toReal]
    push_cast
    norm_num
  · rw [isStatisticallyCounterfactuallyFairAt_iff_sum, ex1_counterfactual_eq, hf_cf, hf_fact]
    simp only [Fintype.sum_bool, loanPMF_true, loanPMF_false, ENNReal.coe_toReal]
    rw [NNReal.coe_sub le_one_one_half, NNReal.coe_sub le_one_three_fifths]
    push_cast
    norm_num

/-! ## Counterexamples to the Literal Table 1 Converse (`main.tex:410, 476`) -/

/-- Strict subset Data Point `{G.: m, MS: div}` of `ex2Counterfactual` (omitting `SAT: 1100` and
`Deg.: PhD`). -/
def ex2SubsetDataPoint : DataPoint loanProtected loanUnprotected LoanVal where
  judgments := {⟨.gender, .male⟩, ⟨.ms, .divorced⟩}
  mem_vars := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [Set.mem_union, loanProtected, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true]
  functional := by
    rw [isFunctional_iff]
    intro v γ₁ γ₂ h₁ h₂
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> cases h₁ <;> cases h₂ <;> rfl

/-- A strictly counterfactually UNFAIR classifier on Figure 1: assigns `0.60` to `ex2Factual`,
`0.20` to the true counterfactual `ex2Counterfactual`, and `0.60` to the strict subset
`ex2SubsetDataPoint`. -/
noncomputable def ex2UnfairClassifier : Classifier loanProtected loanUnprotected LoanVal .loan :=
  fun σ ↦
    let _ : Decidable (σ = ex2Counterfactual) := Classical.propDecidable _
    if σ = ex2Counterfactual then
      loanPMF (1 / 5 : NNReal) le_one_one_fifth
    else
      loanPMF (3 / 5 : NNReal) le_one_three_fifths

/-- **Counterexample 1 to `main.tex:476` (Subset Erasability in Literal Table 1)**:
On Figure 1 (under all standing assumptions: disjoint `A`/`X`, acyclic causal graphs,
`AcyclicClassifierBase`, genuine `PMF` classifier), `ex2UnfairClassifier` is strictly
counterfactually unfair (`0.20 ≠ 0.60`), yet the literal Table 1 calculus STILL derives the
factual probability `0.60` for `ex2Intervention` via the strict subset candidate
`ex2SubsetDataPoint ⊂ ex2Counterfactual`. By contrast, the repaired `ExactCounterfactualDerives`
rejects `0.60` and derives only the true counterfactual probability `0.20`. -/
theorem literalDerives_counterexample_subset_unfair :
    ¬ IsCounterfactuallyFairAtVal ex2UnfairClassifier fig1aCausalGraph ex2Factual
        .ms ms_mem_loanProtected .divorced true ∧
      LiteralDerives (AcyclicClassifierBase ex2UnfairClassifier) ex2Intervention
        ∅ ∅ true ((3 / 5 : NNReal) : ENNReal) ∧
      ¬ ExactCounterfactualDerives (AcyclicClassifierBase ex2UnfairClassifier) ex2Intervention
        true ((3 / 5 : NNReal) : ENNReal) ∧
      ExactCounterfactualDerives (AcyclicClassifierBase ex2UnfairClassifier) ex2Intervention
        true ((1 / 5 : NNReal) : ENNReal) := by
  have hfact_ne : ex2Factual ≠ ex2Counterfactual := by
    intro h
    have hmem : (⟨.gai, 65⟩ : Judgment LoanVal) ∈ ex2Counterfactual.judgments := by
      rw [← h]
      decide
    exact absurd hmem (by decide)
  have hsub_ne : ex2SubsetDataPoint ≠ ex2Counterfactual := by
    intro h
    have hmem : (⟨.sat, 1100⟩ : Judgment LoanVal) ∈ ex2SubsetDataPoint.judgments := by
      rw [h]
      decide
    exact absurd hmem (by decide)
  have hfact_val : ex2UnfairClassifier ex2Factual true = ((3 / 5 : NNReal) : ENNReal) := by
    simp only [ex2UnfairClassifier, hfact_ne, ↓reduceIte, loanPMF_true]
  have hcf_val : ex2UnfairClassifier ex2Counterfactual true = ((1 / 5 : NNReal) : ENNReal) := by
    simp only [ex2UnfairClassifier, ↓reduceIte, loanPMF_true]
  have hsub_val : ex2UnfairClassifier ex2SubsetDataPoint true = ((3 / 5 : NNReal) : ENNReal) := by
    simp only [ex2UnfairClassifier, hsub_ne, ↓reduceIte, loanPMF_true]
  have h15_ne_35 : ((1 / 5 : NNReal) : ENNReal) ≠ ((3 / 5 : NNReal) : ENNReal) := by
    intro h
    have hr := congrArg ENNReal.toReal h
    simp only [ENNReal.coe_toReal] at hr
    push_cast at hr
    norm_num at hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isCounterfactuallyFairAtVal_iff, ex2_counterfactual_eq, hcf_val, hfact_val]
    exact h15_ne_35
  · rw [literalDerives_empty_iff]
    refine ⟨fig1bEdges, ex2SubsetDataPoint.judgments, ?_, ?_, ?_⟩
    · rw [acyclicClassifierBase_iff, classifierBase_dataPoint_iff]
      exact ⟨fig1b_acyclic, hsub_val⟩
    · intro e he
      rw [← fig1_interveneEdges_eq] at he
      exact (mem_interveneEdges.mp he).2
    · intro j hj
      rw [ex2Intervention_counterfactualJudgments_eq]
      exact (by decide : ex2SubsetDataPoint.judgments ⊆ ex2Counterfactual.judgments) hj
  · rw [ex2Intervention, exactCounterfactualDerives_acyclicClassifier_iff
      (G := fig1aCausalGraph) (ha := ms_mem_loanProtected) rfl,
      ex2_counterfactual_eq, hcf_val]
    exact h15_ne_35
  · rw [ex2Intervention, exactCounterfactualDerives_acyclicClassifier_iff
      (G := fig1aCausalGraph) (ha := ms_mem_loanProtected) rfl,
      ex2_counterfactual_eq, hcf_val]

/-- Candidate edge set extending Figure 1(b) with the spurious edge `SAT ▷ Loan` (not in
Figure 1(a), yet still strictly acyclic). -/
def fig1SpuriousEdges : Finset (LoanVar × LoanVar) :=
  insert (.sat, .loan) fig1bEdges

/-- `fig1SpuriousEdges` is strictly acyclic (satisfies Definition 3.1). -/
theorem fig1SpuriousEdges_acyclic : Relation.Acyclic (digraphOfEdges fig1SpuriousEdges).Adj := by
  refine Relation.acyclic_of_rank (f := fig1Rank) fun a b hab ↦ ?_
  rw [digraphOfEdges_adj] at hab
  simp only [fig1SpuriousEdges, fig1bEdges, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **Counterexample 2 to `main.tex:410, 476` (Spurious Causal Edge Erasure under `▷-Cut*`)**:
Because side condition `(*)` in Table 1 (`main.tex:410`) requires only `v_k ≠ a` and omits
`(v_i, v_k) ∈ ▷_f'`, the literal Table 1 calculus completely erases the spurious-graph candidate
`(fig1SpuriousEdges, ex2Counterfactual)` containing edge `(SAT, Loan) ∉ fig1aEdges`, whereas
`GuardedDerives` (adding `(u, v) ∈ I.edges`) rejects it. -/
theorem literalDerives_counterexample_spurious_edge :
    Relation.Acyclic (digraphOfEdges fig1SpuriousEdges).Adj ∧
      (.sat, .loan) ∉ fig1aEdges ∧
      fig1SpuriousEdges ≠ ex2Intervention.intervenedEdges ∧
      LiteralDerives (t := .loan)
        (fun E σ _ _ ↦ E = fig1SpuriousEdges ∧ σ = ex2Counterfactual.judgments)
        ex2Intervention ∅ ∅ true ((3 / 5 : NNReal) : ENNReal) ∧
      ¬ GuardedDerives (t := .loan)
        (fun E σ _ _ ↦ E = fig1SpuriousEdges ∧ σ = ex2Counterfactual.judgments)
        ex2Intervention ∅ ∅ true ((3 / 5 : NNReal) : ENNReal) := by
  have hnotmem : (LoanVar.sat, LoanVar.loan) ∉ fig1aEdges := by decide
  have hne : fig1SpuriousEdges ≠ ex2Intervention.intervenedEdges := by
    intro heq
    have hmem : (LoanVar.sat, LoanVar.loan) ∈ ex2Intervention.intervenedEdges := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    exact hnotmem (Intervention.mem_intervenedEdges.mp hmem).1
  refine ⟨fig1SpuriousEdges_acyclic, hnotmem, hne, ?_, ?_⟩
  · rw [literalDerives_empty_iff]
    refine ⟨fig1SpuriousEdges, ex2Counterfactual.judgments, ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | hmem
      · decide
      · rw [← fig1_interveneEdges_eq] at hmem
        exact (mem_interveneEdges.mp hmem).2
    · rw [ex2Intervention_counterfactualJudgments_eq]
  · rw [guardedDerives_empty_iff]
    rintro ⟨E₀, σ₀, ⟨rfl, rfl⟩, hEsub, _⟩
    have hmem : (LoanVar.sat, LoanVar.loan) ∈ ex2Intervention.intervenedEdges :=
      hEsub (Finset.mem_insert_self _ _)
    exact hnotmem (Intervention.mem_intervenedEdges.mp hmem).1

/-! ## Separation of Counterfactual vs. Individual Fairness & Standing Non-Vacuity -/

/-- Concrete separation (Section 2, `main.tex:239–249`): on Figure 1, there exist classifiers
that are individually fair at `ex2Factual` under `I(MS : div)` yet NOT counterfactually fair,
and classifiers that are counterfactually fair yet NOT individually fair. -/
theorem fairness_separation_on_fig1 :
    (∃ f : Classifier loanProtected loanUnprotected LoanVal .loan,
      IsIndividuallyFairAt f ex2Factual .ms ms_mem_loanProtected .divorced ∧
      ¬ IsCounterfactuallyFairAt f fig1aCausalGraph ex2Factual
          .ms ms_mem_loanProtected .divorced) ∧
    (∃ f : Classifier loanProtected loanUnprotected LoanVal .loan,
      IsCounterfactuallyFairAt f fig1aCausalGraph ex2Factual
        .ms ms_mem_loanProtected .divorced ∧
      ¬ IsIndividuallyFairAt f ex2Factual .ms ms_mem_loanProtected .divorced) := by
  have hindiv_ne_cf :
      ex2Factual.individualCounterpart .ms ms_mem_loanProtected .divorced ≠ ex2Counterfactual := by
    intro h
    have hmem : (⟨.gai, 65⟩ : Judgment LoanVal) ∈ ex2Counterfactual := by
      rw [← h, DataPoint.mem_individualCounterpart, DataPoint.mem_iff]
      exact Or.inr ⟨by decide, by decide⟩
    rw [DataPoint.mem_iff] at hmem
    exact absurd hmem (by decide)
  have hfact_ne_cf : ex2Factual ≠ ex2Counterfactual := by
    intro h
    have hmem : (⟨.gai, 65⟩ : Judgment LoanVal) ∈ ex2Counterfactual.judgments := by
      rw [← h]
      decide
    exact absurd hmem (by decide)
  have hindiv_ne_fact :
      ex2Factual.individualCounterpart .ms ms_mem_loanProtected .divorced ≠ ex2Factual := by
    intro h
    have hmem : (⟨.ms, .divorced⟩ : Judgment LoanVal) ∈ ex2Factual := by
      rw [← h, DataPoint.mem_individualCounterpart]
      exact Or.inl rfl
    rw [DataPoint.mem_iff] at hmem
    exact absurd hmem (by decide)
  have h15_ne_35 : loanPMF (1 / 5 : NNReal) le_one_one_fifth ≠
      loanPMF (3 / 5 : NNReal) le_one_three_fifths := by
    intro h
    have hr := congrArg (fun p : PMF Bool ↦ (p true).toReal) h
    simp only [loanPMF_true, ENNReal.coe_toReal] at hr
    push_cast at hr
    norm_num at hr
  refine ⟨⟨ex2UnfairClassifier, ?_, ?_⟩, ⟨ex2Classifier, ex2_satisfies_cf, ?_⟩⟩
  · rw [isIndividuallyFairAt_iff]
    simp only [ex2UnfairClassifier, hindiv_ne_cf, hfact_ne_cf, ↓reduceIte]
  · rw [isCounterfactuallyFairAt_iff, ex2_counterfactual_eq]
    simp only [ex2UnfairClassifier, hfact_ne_cf, ↓reduceIte]
    exact h15_ne_35
  · rw [isIndividuallyFairAt_iff]
    have hnot : ¬ (ex2Factual.individualCounterpart .ms ms_mem_loanProtected .divorced =
        ex2Factual ∨
        ex2Factual.individualCounterpart .ms ms_mem_loanProtected .divorced =
        ex2Counterfactual) := by
      rintro (h | h)
      · exact hindiv_ne_fact h
      · exact hindiv_ne_cf h
    simp only [ex2Classifier, hnot, true_or, ↓reduceIte]
    intro h
    have hr := congrArg (fun p : PMF Bool ↦ (p true).toReal) h
    simp only [loanPMF_true, ENNReal.coe_toReal] at hr
    push_cast at hr
    norm_num at hr

/-- Unconditional joint non-vacuity witness on the intended 7-variable domain of Figure 1:
disjoint protected/unprotected sets, acyclic causal graph with an endogenous protected variable,
distinct factual and counterfactual Data Points, exact counterfactual derivation, and full
Counterfactual Fairness all hold simultaneously. -/
theorem standing_hypotheses_nonvacuity :
    Disjoint loanProtected loanUnprotected ∧
      Relation.Acyclic fig1aCausalGraph.graph.Adj ∧
      IsEndogenous fig1aCausalGraph.graph .ms ∧
      ex2Factual ≠ ex2Factual.counterfactual fig1aCausalGraph.graph
        .ms ms_mem_loanProtected .divorced ∧
      ExactCounterfactualDerives (AcyclicClassifierBase ex2Classifier) ex2Intervention
        true (ex2Classifier ex2Factual true) ∧
      IsCounterfactuallyFairAt ex2Classifier fig1aCausalGraph ex2Factual
        .ms ms_mem_loanProtected .divorced := by
  have hne : ex2Factual ≠ ex2Counterfactual := by
    intro h
    have hmem : (⟨.gai, 65⟩ : Judgment LoanVal) ∈ ex2Counterfactual.judgments := by
      rw [← h]
      decide
    exact absurd hmem (by decide)
  refine ⟨loanProtected_disjoint_unprotected, fig1aCausalGraph.acyclic,
    fig1a_ms_isEndogenous, ?_, ?_, ex2_satisfies_cf⟩
  · rw [ex2_counterfactual_eq]
    exact hne
  · rw [ex2Classifier_factual]
    exact ex2_derives_exact

end Papers.arxiv_2507_14655

end
