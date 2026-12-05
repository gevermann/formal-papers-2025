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

public import CslibFrontier.Foundations.Relation.FiniteClosure
public import Papers.arxiv_2507_14655.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# Causal Graphs, Mediate Causes, Interventions, and Counterfactual Fairness Semantics

This module proves the structural properties of Data Points, causal graphs, mediate causes,
graph interventions, and counterfactual fairness from Sections 1–3 of Leonardo Ceragioli and
Giuseppe Primiero, *"A Proof System with Causal Labels (Part II): checking Counterfactual
Fairness"* (`arXiv:2507.14655`):

- Decomposition of `DataPoints` ($\Sigma = \Sigma^{\mathscr{A}} \cup \Sigma^{\mathscr{X}}$) under
  disjoint protected/unprotected variable sets, and necessity of disjointness (§1).
- Exact equivalence between explicit intermediate-cause chains (`MediateCauseVia`, $u \btright^M v$)
  and reflexive-transitive closure (`MediateCause`, `Relation.ReflTransGen`), finite computable
  closure via `CslibFrontier.Foundations.Relation.FiniteClosure`, and endpoint exclusion under
  acyclicity (§3–§4).
- Structural properties of graph intervention (`interveneDigraph`, `CausalGraph.intervene`):
  vacuity on exogenous variables (`main.tex:356`), strictness on endogenous variables
  (`main.tex:348`), invariance of descendants of the intervened variable under acyclicity, and
  preservation of all other exogenous variables (`main.tex:344, 362`).
- Idempotence of counterfactual Data Point construction, collapse of Counterfactual Fairness to
  Individual Fairness when the protected variable has no causal effects (§2, footnote 3),
  threshold/statistical-distance monotonicity (`Cslib.Probability.PMF.StatisticallyClose`), and
  single-value sufficiency for binary targets.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14655

universe u v

/-! ## Section 1: Data Points and Disjointness of Protected/Unprotected Variables -/

/-- When `A` and `X` are disjoint, a set of judgments belongs to `DataPoints A X Val` ($\Sigma$)
iff every judgment's variable lies in `A ∪ X` and the set is functional
(Section 1, `main.tex:184, 197–204`). -/
theorem mem_dataPoints_iff {V : Type u} {A X : Set V} {Val : V → Type v}
    (hdisj : Disjoint A X) {σ : Set (Judgment Val)} :
    σ ∈ DataPoints A X Val ↔ (∀ j ∈ σ, j.1 ∈ A ∪ X) ∧ IsFunctional σ := by
  rw [mem_dataPoints_iff_exists]
  constructor
  · rintro ⟨σA, hA, σX, hX, rfl⟩
    rw [mem_protectedDataPoints_iff] at hA
    rw [mem_unprotectedDataPoints_iff] at hX
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases hj with hjA | hjX
      · exact Or.inl (hA.1 j hjA)
      · exact Or.inr (hX.1 j hjX)
    · rw [isFunctional_iff]
      intro w γ₁ γ₂ h₁ h₂
      rcases h₁ with h₁A | h₁X <;> rcases h₂ with h₂A | h₂X
      · exact isFunctional_iff.mp hA.2 h₁A h₂A
      · exact absurd (hX.1 ⟨w, γ₂⟩ h₂X)
          (Set.disjoint_left.mp hdisj (hA.1 ⟨w, γ₁⟩ h₁A))
      · exact absurd (hX.1 ⟨w, γ₁⟩ h₁X)
          (Set.disjoint_left.mp hdisj (hA.1 ⟨w, γ₂⟩ h₂A))
      · exact isFunctional_iff.mp hX.2 h₁X h₂X
  · rintro ⟨hvars, hfunc⟩
    refine ⟨{ j ∈ σ | j.1 ∈ A }, ?_, { j ∈ σ | j.1 ∈ X }, ?_, ?_⟩
    · rw [mem_protectedDataPoints_iff]
      refine ⟨fun j hj ↦ hj.2, ?_⟩
      rw [isFunctional_iff]
      intro w γ₁ γ₂ h₁ h₂
      exact isFunctional_iff.mp hfunc h₁.1 h₂.1
    · rw [mem_unprotectedDataPoints_iff]
      refine ⟨fun j hj ↦ hj.2, ?_⟩
      rw [isFunctional_iff]
      intro w γ₁ γ₂ h₁ h₂
      exact isFunctional_iff.mp hfunc h₁.1 h₂.1
    · ext j
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hj
        rcases hvars j hj with hjA | hjX
        · exact Or.inl ⟨hj, hjA⟩
        · exact Or.inr ⟨hj, hjX⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj

/-- Disjointness of `A` and `X` is necessary for every union in `DataPoints A X Val` to be
functional: if `w ∈ A ∩ X` admits two distinct values, then `DataPoints A X Val` contains a
non-functional set of judgments (Section 1, `main.tex:184`). -/
theorem exists_not_isFunctional_mem_dataPoints_of_not_disjoint {V : Type u}
    {A X : Set V} {Val : V → Type v} {w : V} (hwA : w ∈ A) (hwX : w ∈ X)
    [Nontrivial (Val w)] :
    ∃ σ ∈ DataPoints A X Val, ¬ IsFunctional σ := by
  obtain ⟨γ₁, γ₂, hne⟩ := exists_pair_ne (Val w)
  refine ⟨({⟨w, γ₁⟩} : Set (Judgment Val)) ∪ {⟨w, γ₂⟩}, ?_, ?_⟩
  · rw [mem_dataPoints_iff_exists]
    refine ⟨{⟨w, γ₁⟩}, ?_, {⟨w, γ₂⟩}, ?_, rfl⟩
    · rw [mem_protectedDataPoints_iff]
      refine ⟨by rintro j rfl; exact hwA, ?_⟩
      rw [isFunctional_iff]
      intro u a b ha hb
      simp only [Set.mem_singleton_iff] at ha hb
      cases ha
      cases hb
      rfl
    · rw [mem_unprotectedDataPoints_iff]
      refine ⟨by rintro j rfl; exact hwX, ?_⟩
      rw [isFunctional_iff]
      intro u a b ha hb
      simp only [Set.mem_singleton_iff] at ha hb
      cases ha
      cases hb
      rfl
  · intro hfunc
    rw [isFunctional_iff] at hfunc
    exact hne (hfunc (Or.inl rfl) (Or.inr rfl))

/-- Every finite `DataPoint A X Val` coerces into the set-theoretic space `DataPoints A X Val`
when `A` and `X` are disjoint. -/
theorem DataPoint.coe_mem_dataPoints {V : Type u} {A X : Set V} {Val : V → Type v}
    (hdisj : Disjoint A X) (σ : DataPoint A X Val) :
    (σ.judgments : Set (Judgment Val)) ∈ DataPoints A X Val := by
  rw [mem_dataPoints_iff hdisj]
  exact ⟨fun j hj ↦ σ.mem_vars j hj, σ.functional⟩

/-! ## Section 3–4: Intermediate-Cause Chains and Mediate Causal Relations -/

/-- Every nonempty path with intermediate causes `M` induces a `Relation.TransGen` witness. -/
theorem NonemptyPathVia.toTransGen {V : Type u} {r : V → V → Prop}
    {M : Set V} {u v : V} (p : NonemptyPathVia r M u v) :
    Relation.TransGen r u v := by
  induction p with
  | single h => exact Relation.TransGen.single h
  | cons h _ ih => exact Relation.TransGen.head h ih

/-- Concatenation of nonempty causal paths unions their intermediate causes and records the
joining vertex `w`. -/
theorem NonemptyPathVia.trans {V : Type u} {r : V → V → Prop}
    {M₁ M₂ : Set V} {u w v : V}
    (p₁ : NonemptyPathVia r M₁ u w) (p₂ : NonemptyPathVia r M₂ w v) :
    NonemptyPathVia r (M₁ ∪ insert w M₂) u v := by
  induction p₁ with
  | single h =>
    simpa only [Set.empty_union] using NonemptyPathVia.cons h p₂
  | cons h _ ih =>
    simpa only [Set.insert_union] using NonemptyPathVia.cons h (ih p₂)

/-- Existence of a nonempty intermediate-cause chain `NonemptyPathVia r M u v` is equivalent to
transitive reachability `Relation.TransGen r u v`. -/
theorem exists_nonemptyPathVia_iff {V : Type u} {r : V → V → Prop} {u v : V} :
    (∃ M : Set V, NonemptyPathVia r M u v) ↔ Relation.TransGen r u v := by
  constructor
  · rintro ⟨M, p⟩
    exact p.toTransGen
  · intro h
    induction h with
    | single huv => exact ⟨∅, NonemptyPathVia.single huv⟩
    | tail _ hbc ih =>
      rcases ih with ⟨M, p⟩
      exact ⟨_, p.trans (NonemptyPathVia.single hbc)⟩

/-- Every `MediateCauseVia r M u v` implies `Relation.ReflTransGen r u v`. -/
theorem MediateCauseVia.toReflTransGen {V : Type u} {r : V → V → Prop}
    {M : Set V} {u v : V} (h : MediateCauseVia r M u v) :
    Relation.ReflTransGen r u v := by
  cases h with
  | refl => exact Relation.ReflTransGen.refl
  | ofNonempty p => exact p.toTransGen.to_reflTransGen

/-- Existence of an intermediate-cause set `M` with `u ▸^M v` is equivalent to reflexive-transitive
closure `Relation.ReflTransGen r u v` (Section 3, `main.tex:334–335`; Section 4,
`main.tex:375, 392`). -/
theorem exists_mediateCauseVia_iff {V : Type u} {r : V → V → Prop} {u v : V} :
    (∃ M : Set V, MediateCauseVia r M u v) ↔ Relation.ReflTransGen r u v := by
  constructor
  · rintro ⟨M, h⟩
    exact h.toReflTransGen
  · intro h
    rw [Relation.reflTransGen_iff_eq_or_transGen] at h
    rcases h with rfl | htrans
    · exact ⟨∅, MediateCauseVia.refl _⟩
    · rcases exists_nonemptyPathVia_iff.mpr htrans with ⟨M, p⟩
      exact ⟨M, MediateCauseVia.ofNonempty p⟩

/-- Existence of `M` with `u ▸^M v` in `G.Adj` is equivalent to `MediateCause G u v`. -/
theorem exists_mediateCauseVia_iff_mediateCause {V : Type u} {G : Digraph V} {u v : V} :
    (∃ M : Set V, MediateCauseVia G.Adj M u v) ↔ MediateCause G u v := by
  rw [mediateCause_iff]
  exact exists_mediateCauseVia_iff

/-- Every intermediate cause `w ∈ M` along a nonempty causal path from `u` to `v` lies strictly
between `u` and `v` in the transitive closure. -/
theorem NonemptyPathVia.mem_between {V : Type u} {r : V → V → Prop}
    {M : Set V} {u v : V} (p : NonemptyPathVia r M u v) {w : V} (hw : w ∈ M) :
    Relation.TransGen r u w ∧ Relation.TransGen r w v := by
  induction p with
  | single => exact absurd hw (Set.notMem_empty w)
  | cons h p' ih =>
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact ⟨Relation.TransGen.single h, p'.toTransGen⟩
    · obtain ⟨h₁, h₂⟩ := ih hw'
      exact ⟨Relation.TransGen.head h h₁, h₂⟩

/-- Every intermediate cause `w ∈ M` in `MediateCauseVia r M u v` lies strictly between `u` and
`v`. -/
theorem MediateCauseVia.mem_between {V : Type u} {r : V → V → Prop}
    {M : Set V} {u v : V} (h : MediateCauseVia r M u v) {w : V} (hw : w ∈ M) :
    Relation.TransGen r u w ∧ Relation.TransGen r w v := by
  cases h with
  | refl => exact absurd hw (Set.notMem_empty w)
  | ofNonempty p => exact p.mem_between hw

/-- In an acyclic causal relation, neither endpoint `u` nor `v` can appear in the intermediate
causes `M` of `u ▸^M v`. -/
theorem MediateCauseVia.not_mem_endpoints_of_acyclic {V : Type u} {r : V → V → Prop}
    (hacyc : Relation.Acyclic r) {M : Set V} {u v : V} (h : MediateCauseVia r M u v) :
    u ∉ M ∧ v ∉ M := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · exact hacyc.irrefl u (h.mem_between hu).1
  · exact hacyc.irrefl v (h.mem_between hv).2

/-- On a finite decidable causal graph, `MediateCause G u v` coincides with membership in the
computable finite reflexive-transitive closure `Relation.reflTransGenFinset` from
`CslibFrontier.Foundations.Relation.FiniteClosure`. -/
theorem mem_reflTransGenFinset_iff_mediateCause {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {u v : V} :
    (u, v) ∈ Relation.reflTransGenFinset G.Adj ↔ MediateCause G u v := by
  rw [mediateCause_iff]
  exact Relation.mem_reflTransGenFinset G.Adj

/-! ## Section 3: Exogenous/Endogenous Variables and Graph Interventions -/

/-- A variable is exogenous iff it is not endogenous (Section 3, `main.tex:342`). -/
theorem isExogenous_iff_not_isEndogenous {V : Type u} {G : Digraph V} {v : V} :
    IsExogenous G v ↔ ¬ IsEndogenous G v := by
  rw [isExogenous_iff, isEndogenous_iff]
  push Not
  rfl

/-- Exogenous variables distinct from `a` cannot be (direct or indirect) consequences of `a`
(Section 3, `main.tex:343–344`). -/
theorem isExogenous_not_mediateCause {V : Type u} {G : Digraph V} {a v : V}
    (hexog : IsExogenous G v) (hne : v ≠ a) :
    ¬ MediateCause G a v := by
  rw [mediateCause_iff, isExogenous_iff] at *
  intro h
  cases h with
  | refl => exact hne rfl
  | tail _ hbv => exact hexog _ hbv

/-- Erasing incoming edges to `a` produces a subgraph of `G`. -/
theorem interveneDigraph_le {V : Type u} (G : Digraph V) (a : V) :
    interveneDigraph G a ≤ G :=
  fun _ _ h ↦ ((interveneDigraph_adj G a _ _).mp h).1

/-- Erasing edges entering an exogenous protected variable is vacuous: the intervened graph
equals the original graph (Section 3, `main.tex:356`). -/
theorem interveneDigraph_eq_self_of_isExogenous {V : Type u} {G : Digraph V} {a : V}
    (hexog : IsExogenous G a) :
    interveneDigraph G a = G := by
  rw [isExogenous_iff] at hexog
  ext u v
  simp only [interveneDigraph_adj, and_iff_left_iff_imp]
  intro huv hveq
  subst hveq
  exact hexog u huv

/-- Erasing edges entering an endogenous protected variable strictly reduces the causal graph
(Section 3, `main.tex:348, 356`). -/
theorem interveneDigraph_lt_of_isEndogenous {V : Type u} {G : Digraph V} {a : V}
    (hend : IsEndogenous G a) :
    interveneDigraph G a < G := by
  rw [isEndogenous_iff] at hend
  refine lt_of_le_of_ne (interveneDigraph_le G a) fun heq ↦ ?_
  obtain ⟨u, hua⟩ := hend
  have h : (interveneDigraph G a).Adj u a := by
    rw [heq]
    exact hua
  exact ((interveneDigraph_adj G a u a).mp h).2 rfl

/-- After intervening on `a`, the variable `a` becomes exogenous (has no incoming causal edges)
(Section 3, `main.tex:348, 353`). -/
theorem isExogenous_interveneDigraph_self {V : Type u} (G : Digraph V) (a : V) :
    IsExogenous (interveneDigraph G a) a := by
  rw [isExogenous_iff]
  intro u h
  exact ((interveneDigraph_adj G a u a).mp h).2 rfl

/-- **Key Invariance Theorem**: In an acyclic causal graph, erasing all incoming edges to `a`
leaves the set of mediate effects (descendants) of `a` invariant. Hence checking consequences of
`a` in the pre-intervention graph `G` agrees with checking them in `G.intervene a`. -/
theorem mediateCause_interveneDigraph_iff {V : Type u} (G : CausalGraph V) (a v : V) :
    MediateCause (G.intervene a).graph a v ↔ MediateCause G.graph a v := by
  rw [mediateCause_iff, mediateCause_iff, CausalGraph.intervene_graph]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ((interveneDigraph_adj G.graph a _ _).mp hbc).1
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      refine Relation.ReflTransGen.tail ih ((interveneDigraph_adj G.graph a b c).mpr ⟨hbc, ?_⟩)
      intro hca
      rw [hca] at hbc
      exact G.acyclic.irrefl a (Relation.TransGen.tail' hab hbc)

/-- In an acyclic causal graph, no immediate parent of `a` can be a mediate effect of `a`. -/
theorem not_mediateCause_of_acyclic_of_adj {V : Type u} (G : CausalGraph V) {u a : V}
    (h : G.graph.Adj u a) :
    ¬ MediateCause G.graph a u := by
  rw [mediateCause_iff]
  intro hau
  exact G.acyclic.irrefl a (Relation.TransGen.tail' hau h)

/-! ## Section 2 & Section 3: Counterfactual Data Points and Fairness Properties -/

/-- The counterfactual Data Point always contains the imposed judgment `a : α`. -/
theorem DataPoint.mem_counterfactual_self {V : Type u} {A X : Set V} {Val : V → Type v}
    (σ : DataPoint A X Val) (G : Digraph V) (a : V) (ha : a ∈ A) (α : Val a) :
    ⟨a, α⟩ ∈ σ.counterfactual G a ha α :=
  (DataPoint.mem_counterfactual).mpr (Or.inl rfl)

/-- Every factual judgment on an exogenous variable distinct from `a` is preserved in the
counterfactual Data Point (Section 3, `main.tex:343–344, 362`). -/
theorem DataPoint.mem_counterfactual_of_isExogenous {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : DataPoint A X Val} {G : Digraph V} {a : V} {ha : a ∈ A} {α : Val a}
    {j : Judgment Val} (hj : j ∈ σ) (hexog : IsExogenous G j.1) (hne : j.1 ≠ a) :
    j ∈ σ.counterfactual G a ha α :=
  (DataPoint.mem_counterfactual).mpr (Or.inr ⟨hj, isExogenous_not_mediateCause hexog hne⟩)

/-- Forming the counterfactual Data Point with the intervened graph `G.intervene a` yields the
exact same Data Point as using the original acyclic causal graph `G`. -/
theorem DataPoint.counterfactual_intervene_eq {V : Type u} {A X : Set V} {Val : V → Type v}
    (σ : DataPoint A X Val) (G : CausalGraph V) (a : V) (ha : a ∈ A) (α : Val a) :
    σ.counterfactual (G.intervene a).graph a ha α = σ.counterfactual G.graph a ha α := by
  ext j
  simp only [← DataPoint.mem_iff]
  rw [DataPoint.mem_counterfactual, DataPoint.mem_counterfactual,
    mediateCause_interveneDigraph_iff]

/-- Intervening twice on the same protected variable `a` (`α₁` followed by `α₂`) yields the same
counterfactual Data Point as intervening directly with `α₂`. -/
theorem DataPoint.counterfactual_idempotent {V : Type u} {A X : Set V} {Val : V → Type v}
    (σ : DataPoint A X Val) (G : Digraph V) (a : V) (ha : a ∈ A) (α₁ α₂ : Val a) :
    (σ.counterfactual G a ha α₁).counterfactual G a ha α₂ = σ.counterfactual G a ha α₂ := by
  ext j
  simp only [← DataPoint.mem_iff]
  rw [DataPoint.mem_counterfactual, DataPoint.mem_counterfactual, DataPoint.mem_counterfactual]
  constructor
  · rintro (rfl | ⟨(rfl | ⟨hmem, hnc⟩), hnc'⟩)
    · exact Or.inl rfl
    · exact absurd Relation.ReflTransGen.refl (by rwa [← mediateCause_iff])
    · exact Or.inr ⟨hmem, hnc⟩
  · rintro (rfl | ⟨hmem, hnc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hmem, hnc⟩, hnc⟩

/-- If protected variable `a` has no outgoing causal edges in `G` (for instance, when causal
relations are ignored, `G = ⊥`), then `σ.counterfactual` coincides with `σ.individualCounterpart`
(Section 2, `main.tex:240–244`, footnote 3). -/
theorem DataPoint.counterfactual_eq_individualCounterpart_of_no_outgoing
    {V : Type u} {A X : Set V} {Val : V → Type v}
    (σ : DataPoint A X Val) {G : Digraph V} {a : V} (ha : a ∈ A) (α : Val a)
    (hno : ∀ v : V, ¬ G.Adj a v) :
    σ.counterfactual G a ha α = σ.individualCounterpart a ha α := by
  ext j
  simp only [← DataPoint.mem_iff]
  rw [DataPoint.mem_counterfactual, DataPoint.mem_individualCounterpart]
  have hmc : MediateCause G a j.1 ↔ j.1 = a := by
    rw [mediateCause_iff]
    constructor
    · intro h
      cases Relation.ReflTransGen.cases_head h with
      | inl heq => exact heq.symm
      | inr hex =>
        rcases hex with ⟨w, haw, _⟩
        exact absurd haw (hno w)
    · rintro h
      rw [h]
  rw [hmc]

/-- When protected variable `a` has no outgoing causal edges in `G`, Counterfactual Fairness at
`σ` is indistinguishable from Individual Fairness (Section 2, footnote 3, `main.tex:241`). -/
theorem isCounterfactuallyFairAt_iff_isIndividuallyFairAt_of_no_outgoing
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} (hno : ∀ v : V, ¬ G.graph.Adj a v) :
    IsCounterfactuallyFairAt f G σ a ha α ↔ IsIndividuallyFairAt f σ a ha α := by
  rw [isCounterfactuallyFairAt_iff, isIndividuallyFairAt_iff,
    DataPoint.counterfactual_eq_individualCounterpart_of_no_outgoing σ ha α hno]

/-- Global version of Section 2 footnote 3 (`main.tex:241`): ignoring causal effects of `a` makes
Counterfactual Fairness and Individual Fairness coincide. -/
theorem isCounterfactuallyFair_iff_isIndividuallyFair_of_no_outgoing
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {a : V} {ha : a ∈ A}
    (hno : ∀ v : V, ¬ G.graph.Adj a v) :
    IsCounterfactuallyFair f G a ha ↔ IsIndividuallyFair f a ha := by
  rw [isCounterfactuallyFair_iff, isIndividuallyFair_iff]
  constructor
  · intro h σ α
    exact (isCounterfactuallyFairAt_iff_isIndividuallyFairAt_of_no_outgoing hno).mp (h σ α)
  · intro h σ α
    exact (isCounterfactuallyFairAt_iff_isIndividuallyFairAt_of_no_outgoing hno).mpr (h σ α)

/-- Exact Counterfactual Fairness at `σ` holds iff the factual and counterfactual probabilities
agree on every target value `δ : Val t`. -/
theorem isCounterfactuallyFairAt_iff_forall_val
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} :
    IsCounterfactuallyFairAt f G σ a ha α ↔
      ∀ δ : Val t, IsCounterfactuallyFairAtVal f G σ a ha α δ := by
  rw [isCounterfactuallyFairAt_iff]
  constructor
  · intro h δ
    rw [isCounterfactuallyFairAtVal_iff, h]
  · intro h
    ext δ
    exact isCounterfactuallyFairAtVal_iff.mp (h δ)

/-- Zero-tolerance distribution-level Counterfactual Fairness (`StatisticallyClose ... 0`) is
equivalent to exact Counterfactual Fairness (via
`Cslib.Probability.PMF.statisticallyClose_zero_iff`, Section 4, `main.tex:477–478`). -/
theorem isStatisticallyCounterfactuallyFairAt_zero_iff
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V} [Fintype (Val t)]
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} :
    IsStatisticallyCounterfactuallyFairAt f G σ a ha α 0 ↔
      IsCounterfactuallyFairAt f G σ a ha α := by
  rw [isStatisticallyCounterfactuallyFairAt_iff, isCounterfactuallyFairAt_iff]
  exact Cslib.Probability.PMF.statisticallyClose_zero_iff _ _

/-- Exact per-value Counterfactual Fairness implies `ε`-threshold fairness for every `0 ≤ ε`. -/
theorem isThresholdCounterfactuallyFairAtVal_of_eq
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t} {ε : ℝ}
    (hcf : IsCounterfactuallyFairAtVal f G σ a ha α δ) (hε : 0 ≤ ε) :
    IsThresholdCounterfactuallyFairAtVal f G σ a ha α δ ε := by
  rw [isThresholdCounterfactuallyFairAtVal_iff]
  rw [isCounterfactuallyFairAtVal_iff] at hcf
  simpa only [hcf, sub_self, abs_zero] using hε

/-- Monotonicity of per-value threshold Counterfactual Fairness in the tolerance `ε`. -/
theorem isThresholdCounterfactuallyFairAtVal_mono
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t} {ε₁ ε₂ : ℝ}
    (h : IsThresholdCounterfactuallyFairAtVal f G σ a ha α δ ε₁) (hle : ε₁ ≤ ε₂) :
    IsThresholdCounterfactuallyFairAtVal f G σ a ha α δ ε₂ := by
  rw [isThresholdCounterfactuallyFairAtVal_iff] at h ⊢
  exact le_trans h hle

/-- On a binary target domain (`Fintype.card (Val t) = 2`, such as `Loan ∈ {yes, no}` in
Examples 1–2), probability agreement on a single target value `δ` implies full distribution-level
Counterfactual Fairness (explaining Section 1 `main.tex:220` and Example 2 `main.tex:513`). -/
theorem isCounterfactuallyFairAt_of_binary_val
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V} [Fintype (Val t)]
    (hcard : Fintype.card (Val t) = 2)
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t}
    (hδ : IsCounterfactuallyFairAtVal f G σ a ha α δ) :
    IsCounterfactuallyFairAt f G σ a ha α := by
  classical
  rw [isCounterfactuallyFairAt_iff]
  rw [isCounterfactuallyFairAtVal_iff] at hδ
  set p := f (σ.counterfactual G.graph a ha α)
  set q := f σ
  have hp_sum : ∑ x : Val t, p x = 1 := by
    have htsum := p.tsum_coe
    rwa [tsum_fintype] at htsum
  have hq_sum : ∑ x : Val t, q x = 1 := by
    have htsum := q.tsum_coe
    rwa [tsum_fintype] at htsum
  obtain ⟨δ', hne, huniv⟩ : ∃ δ' : Val t, δ' ≠ δ ∧ ∀ x : Val t, x = δ ∨ x = δ' := by
    have hcard_erase : (Finset.univ.erase δ).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ δ), Finset.card_univ, hcard]
    obtain ⟨δ', hδ'⟩ := Finset.card_eq_one.mp hcard_erase
    have hne' : δ' ≠ δ := by
      have hmem : δ' ∈ Finset.univ.erase δ := by rw [hδ']; exact Finset.mem_singleton_self δ'
      exact (Finset.mem_erase.mp hmem).1
    refine ⟨δ', hne', fun x ↦ ?_⟩
    by_cases hx : x = δ
    · exact Or.inl hx
    · right
      have hmem : x ∈ Finset.univ.erase δ := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
      rw [hδ', Finset.mem_singleton] at hmem
      exact hmem
  have hp_pair : p δ + p δ' = 1 := by
    have huniv_eq : (Finset.univ : Finset (Val t)) = {δ, δ'} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact huniv x
    rw [huniv_eq, Finset.sum_pair hne.symm] at hp_sum
    exact hp_sum
  have hq_pair : q δ + q δ' = 1 := by
    have huniv_eq : (Finset.univ : Finset (Val t)) = {δ, δ'} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact huniv x
    rw [huniv_eq, Finset.sum_pair hne.symm] at hq_sum
    exact hq_sum
  have hδ'_eq : p δ' = q δ' := by
    have hp_ne_top : p δ ≠ ⊤ := p.apply_ne_top δ
    have hadd : p δ + p δ' = p δ + q δ' := by rw [hp_pair, ← hq_pair, hδ]
    exact (ENNReal.add_right_inj hp_ne_top).mp hadd
  ext x
  rcases huniv x with rfl | rfl
  · exact hδ
  · exact hδ'_eq

end Papers.arxiv_2507_14655

end
