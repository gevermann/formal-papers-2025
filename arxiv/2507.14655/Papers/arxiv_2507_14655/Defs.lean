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

public import Cslib.Foundations.Relation.Defs
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Cslib.Foundations.Relation.Basic

/-!
# Core Definitions for TNDPQ with Causal Labels and Counterfactual Fairness

This module formalizes the foundational objects from Sections 1–3 of Leonardo Ceragioli and
Giuseppe Primiero, *"A Proof System with Causal Labels (Part II): checking Counterfactual
Fairness"* (`arXiv:2507.14655`):

- Atomic variable-value judgments (`Judgment`), functional sets of judgments (`IsFunctional`),
  protected/unprotected judgment spaces $\Sigma^{\mathscr{A}}$ (`ProtectedDataPoints`),
  $\Sigma^{\mathscr{X}}$ (`UnprotectedDataPoints`), and $\Sigma$ (`DataPoints`), together with
  finite data points (`DataPoint`) and probabilistic classifiers (`Classifier`) outputting a
  `PMF` over target values (§1).
- Causal graphs (`CausalGraph`, Definition 3.1) built on Mathlib's `Digraph` and Cslib's
  `Relation.Acyclic`, immediate and mediate causal relations (`ImmediateCause`, `MediateCause`,
  `MediateCauseVia`), exogenous/endogenous variables (`IsExogenous`, `IsEndogenous`), and graph
  interventions (`interveneDigraph`, `CausalGraph.intervene`, `interveneEdges`) (§3).
- Counterfactual and individual-fairness data-point transformations (`DataPoint.counterfactual`,
  `DataPoint.individualCounterpart`), exact and threshold Counterfactual Fairness
  (`IsCounterfactuallyFairAt`, `IsCounterfactuallyFair`, `IsThresholdCounterfactuallyFairAtVal`,
  `IsStatisticallyCounterfactuallyFairAt`, Definition 2.1 & §4), and Individual Fairness
  (`IsIndividuallyFairAt`, `IsIndividuallyFair`, §2).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14655

universe u v

/-! ## Section 1: Variables, Judgments, Data Points, and Classifiers -/

/-- An atomic judgment `v : γ` assigning a value `γ : Val v` to a variable `v : V`
(Section 1, `main.tex:187`). -/
abbrev Judgment {V : Type u} (Val : V → Type v) : Type (max u v) :=
  Σ v : V, Val v

/-- A set of judgments `σ` is functional if every variable receives at most one value
(Section 1, `main.tex:193–201`). -/
def IsFunctional {V : Type u} {Val : V → Type v} (σ : Set (Judgment Val)) : Prop :=
  ∀ ⦃v : V⦄ ⦃γ₁ γ₂ : Val v⦄, ⟨v, γ₁⟩ ∈ σ → ⟨v, γ₂⟩ ∈ σ → γ₁ = γ₂

/-- Characterization of `IsFunctional`. -/
theorem isFunctional_iff {V : Type u} {Val : V → Type v} {σ : Set (Judgment Val)} :
    IsFunctional σ ↔ ∀ ⦃v : V⦄ ⦃γ₁ γ₂ : Val v⦄, ⟨v, γ₁⟩ ∈ σ → ⟨v, γ₂⟩ ∈ σ → γ₁ = γ₂ := by
  rfl

/-- The set `Σᴬ` of functional sets of judgments about protected variables `A`
(Section 1, `main.tex:197`). -/
def ProtectedDataPoints {V : Type u} (A : Set V) (Val : V → Type v) :
    Set (Set (Judgment Val)) :=
  { σ | (∀ j ∈ σ, j.1 ∈ A) ∧ IsFunctional σ }

/-- Membership characterization for `ProtectedDataPoints`. -/
theorem mem_protectedDataPoints_iff {V : Type u} {A : Set V} {Val : V → Type v}
    {σ : Set (Judgment Val)} :
    σ ∈ ProtectedDataPoints A Val ↔ (∀ j ∈ σ, j.1 ∈ A) ∧ IsFunctional σ := by
  rfl

/-- The set `Σˣ` of functional sets of judgments about non-protected variables `X`
(Section 1, `main.tex:200`). -/
def UnprotectedDataPoints {V : Type u} (X : Set V) (Val : V → Type v) :
    Set (Set (Judgment Val)) :=
  { σ | (∀ j ∈ σ, j.1 ∈ X) ∧ IsFunctional σ }

/-- Membership characterization for `UnprotectedDataPoints`. -/
theorem mem_unprotectedDataPoints_iff {V : Type u} {X : Set V} {Val : V → Type v}
    {σ : Set (Judgment Val)} :
    σ ∈ UnprotectedDataPoints X Val ↔ (∀ j ∈ σ, j.1 ∈ X) ∧ IsFunctional σ := by
  rfl

/-- The set `Σ` of unions `σᴬ ∪ σˣ` of protected and non-protected judgment sets
(Section 1, `main.tex:203`). -/
def DataPoints {V : Type u} (A X : Set V) (Val : V → Type v) :
    Set (Set (Judgment Val)) :=
  { σ | ∃ σA ∈ ProtectedDataPoints A Val,
        ∃ σX ∈ UnprotectedDataPoints X Val, σ = σA ∪ σX }

/-- Membership characterization for `DataPoints`. -/
theorem mem_dataPoints_iff_exists {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : Set (Judgment Val)} :
    σ ∈ DataPoints A X Val ↔
      ∃ σA ∈ ProtectedDataPoints A Val,
        ∃ σX ∈ UnprotectedDataPoints X Val, σ = σA ∪ σX := by
  rfl

/-- A finite Data Point `σ ∈ Σ` for protected variables `A` and non-protected variables `X`:
a finite set of atomic judgments on `A ∪ X` assigning at most one value to each variable
(Section 1, `main.tex:193–207`). -/
@[ext]
structure DataPoint {V : Type u} (A X : Set V) (Val : V → Type v) where
  /-- The underlying finite set of atomic judgments `v : γ`. -/
  judgments : Finset (Judgment Val)
  /-- Every judgment concerns a protected or non-protected feature variable. -/
  mem_vars : ∀ j ∈ judgments, j.1 ∈ A ∪ X
  /-- Each variable receives at most one value. -/
  functional : IsFunctional (judgments : Set (Judgment Val))

instance {V : Type u} {A X : Set V} {Val : V → Type v} :
    Membership (Judgment Val) (DataPoint A X Val) where
  mem σ j := j ∈ σ.judgments

/-- The empty Data Point containing no variable-value judgments. -/
def DataPoint.empty {V : Type u} {A X : Set V} {Val : V → Type v} : DataPoint A X Val where
  judgments := ∅
  mem_vars := by intro j hj; exact absurd hj (Finset.notMem_empty j)
  functional := by intro v γ₁ γ₂ h₁; exact absurd h₁ (by simp)

instance {V : Type u} {A X : Set V} {Val : V → Type v} :
    Inhabited (DataPoint A X Val) :=
  ⟨DataPoint.empty⟩

/-- The finite set `Var_σ` of variables occurring in a Data Point `σ`
(Section 4, `main.tex:390`). -/
def DataPoint.vars {V : Type u} {A X : Set V} {Val : V → Type v} [DecidableEq V]
    (σ : DataPoint A X Val) : Finset V :=
  σ.judgments.image Sigma.fst

/-- Membership in a `DataPoint` is membership in its underlying `Finset` of judgments. -/
@[simp]
theorem DataPoint.mem_iff {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : DataPoint A X Val} {j : Judgment Val} :
    j ∈ σ ↔ j ∈ σ.judgments := by
  rfl

/-- Empty Data Point has empty `judgments` set. -/
@[simp]
theorem DataPoint.empty_judgments {V : Type u} {A X : Set V} {Val : V → Type v} :
    (DataPoint.empty : DataPoint A X Val).judgments = ∅ := by
  rfl

/-- Characterization of `v ∈ σ.vars`. -/
theorem DataPoint.mem_vars_iff {V : Type u} {A X : Set V} {Val : V → Type v} [DecidableEq V]
    {σ : DataPoint A X Val} {v : V} :
    v ∈ σ.vars ↔ ∃ γ : Val v, ⟨v, γ⟩ ∈ σ := by
  simp only [DataPoint.vars, Finset.mem_image, DataPoint.mem_iff]
  constructor
  · rintro ⟨⟨w, γ⟩, hmem, rfl⟩
    exact ⟨γ, hmem⟩
  · rintro ⟨γ, hmem⟩
    exact ⟨⟨v, γ⟩, hmem, rfl⟩

/-- Functional uniqueness of values in a `DataPoint`. -/
theorem DataPoint.val_unique {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : DataPoint A X Val} {v : V} {γ₁ γ₂ : Val v}
    (h₁ : ⟨v, γ₁⟩ ∈ σ) (h₂ : ⟨v, γ₂⟩ ∈ σ) : γ₁ = γ₂ :=
  σ.functional h₁ h₂

/-- A probabilistic classifier `f̂ : Σ → Jᴾ` mapping each Data Point to a probability mass
function over the possible values `Val t` of the target variable `t`
(Section 1, `main.tex:187–207`; no assumption is made on whether `t ∈ A ∪ X`). -/
abbrev Classifier {V : Type u} (A X : Set V) (Val : V → Type v) (t : V) : Type (max u v) :=
  DataPoint A X Val → PMF (Val t)

/-- Ground TNDPQ sequent validity `σ |~ t : δ_p` for a classifier `f`
(Section 1, eq. `eq:sequents`, `main.tex:214–217`). -/
def GroundSequentHolds {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (σ : DataPoint A X Val) (δ : Val t) (p : ENNReal) : Prop :=
  f σ δ = p

/-- Ground sequent holds iff `f σ δ = p`. -/
theorem groundSequentHolds_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {σ : DataPoint A X Val} {δ : Val t} {p : ENNReal} :
    GroundSequentHolds f σ δ p ↔ f σ δ = p := by
  rfl

/-! ## Section 3: Causal Graphs, Mediate Causes, and Interventions -/

/-- A causal graph (Definition 3.1, `main.tex:330–332`): an acyclic directed graph whose vertices
represent variables/events and whose directed edges represent immediate causal relations. -/
@[ext]
structure CausalGraph (V : Type u) where
  /-- The underlying directed graph of immediate causal relations (`vᵢ ▷ vⱼ`). -/
  graph : Digraph V
  /-- Acyclicity: the transitive closure of `graph.Adj` is irreflexive (`Relation.Acyclic`). -/
  acyclic : Relation.Acyclic graph.Adj

/-- Immediate causal relation `u ▷ v` in a directed graph (Section 4, `main.tex:373`). -/
def ImmediateCause {V : Type u} (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v

/-- Characterization of `ImmediateCause`. -/
theorem immediateCause_iff {V : Type u} {G : Digraph V} {u v : V} :
    ImmediateCause G u v ↔ G.Adj u v := by
  rfl

/-- Mediate causal relation `u ▸ v`: the reflexive-transitive closure of immediate causal
relations (Section 3, `main.tex:334–335`; Section 4, `main.tex:392`). -/
def MediateCause {V : Type u} (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Characterization of `MediateCause`. -/
theorem mediateCause_iff {V : Type u} {G : Digraph V} {u v : V} :
    MediateCause G u v ↔ Relation.ReflTransGen G.Adj u v := by
  rfl

/-- A nonempty directed path from `u` to `v` with intermediate causes `M` (strictly between the
endpoints `u` and `v`). -/
inductive NonemptyPathVia {V : Type u} (r : V → V → Prop) : Set V → V → V → Prop
  /-- A single immediate step `u ▷ v` has no intermediate causes (`M = ∅`). -/
  | single {u v : V} (h : r u v) : NonemptyPathVia r ∅ u v
  /-- Prepending an immediate step `u ▷ w` to a nonempty path `w →⁺ v` records `w` among the
      intermediate causes. -/
  | cons {u w v : V} {M : Set V} (h : r u w) (p : NonemptyPathVia r M w v) :
      NonemptyPathVia r (insert w M) u v

/-- Mediate causal relation with explicit set of intermediate causes `u ▸^M v`
(Section 4, `main.tex:375` and Table 1 condition `(**)`, `main.tex:410`). -/
inductive MediateCauseVia {V : Type u} (r : V → V → Prop) : Set V → V → V → Prop
  /-- Reflexive closure: every variable is a mediate cause of itself with `M = ∅`. -/
  | refl (u : V) : MediateCauseVia r ∅ u u
  /-- Nonempty causal chain from `u` to `v` through intermediate causes `M`. -/
  | ofNonempty {M : Set V} {u v : V} (p : NonemptyPathVia r M u v) : MediateCauseVia r M u v

/-- A variable `v` is exogenous in `G` if it has no direct cause (no incoming edge)
(Section 3, `main.tex:342`). -/
def IsExogenous {V : Type u} (G : Digraph V) (v : V) : Prop :=
  ∀ u : V, ¬ G.Adj u v

/-- Characterization of `IsExogenous`. -/
theorem isExogenous_iff {V : Type u} {G : Digraph V} {v : V} :
    IsExogenous G v ↔ ∀ u : V, ¬ G.Adj u v := by
  rfl

/-- A variable `v` is endogenous in `G` if it has at least one direct cause (incoming edge)
(Section 3, `main.tex:342`). -/
def IsEndogenous {V : Type u} (G : Digraph V) (v : V) : Prop :=
  ∃ u : V, G.Adj u v

/-- Characterization of `IsEndogenous`. -/
theorem isEndogenous_iff {V : Type u} {G : Digraph V} {v : V} :
    IsEndogenous G v ↔ ∃ u : V, G.Adj u v := by
  rfl

/-- Graph intervention erasing all directed edges entering variable `a`
(Section 3, `main.tex:348, 353`; Figure 1(b), `main.tex:288–319`). -/
def interveneDigraph {V : Type u} (G : Digraph V) (a : V) : Digraph V where
  Adj u v := G.Adj u v ∧ v ≠ a

/-- Adjacency characterization for `interveneDigraph`. -/
@[simp]
theorem interveneDigraph_adj {V : Type u} (G : Digraph V) (a u v : V) :
    (interveneDigraph G a).Adj u v ↔ G.Adj u v ∧ v ≠ a := by
  rfl

/-- Graph intervention on a `CausalGraph`, preserving acyclicity via `Relation.acyclic_le`. -/
def CausalGraph.intervene {V : Type u} (G : CausalGraph V) (a : V) : CausalGraph V where
  graph := interveneDigraph G.graph a
  acyclic := Relation.acyclic_le (fun _ _ h ↦ h.1) G.acyclic

/-- The underlying digraph of `G.intervene a` is `interveneDigraph G.graph a`. -/
@[simp]
theorem CausalGraph.intervene_graph {V : Type u} (G : CausalGraph V) (a : V) :
    (G.intervene a).graph = interveneDigraph G.graph a := by
  rfl

/-- The directed graph induced by a finite set of causal edges `E : Finset (V × V)`. -/
def digraphOfEdges {V : Type u} (E : Finset (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ E

/-- Adjacency in `digraphOfEdges E` is edge membership in `E`. -/
@[simp]
theorem digraphOfEdges_adj {V : Type u} (E : Finset (V × V)) (u v : V) :
    (digraphOfEdges E).Adj u v ↔ (u, v) ∈ E := by
  rfl

/-- Finite edge-set intervention erasing all edges entering `a`. -/
def interveneEdges {V : Type u} [DecidableEq V] (E : Finset (V × V)) (a : V) : Finset (V × V) :=
  E.filter fun e ↦ e.2 ≠ a

/-- Edge membership characterization for `interveneEdges`. -/
@[simp]
theorem mem_interveneEdges {V : Type u} [DecidableEq V] {E : Finset (V × V)} {a : V} {e : V × V} :
    e ∈ interveneEdges E a ↔ e ∈ E ∧ e.2 ≠ a :=
  Finset.mem_filter

/-- `digraphOfEdges` commutes with graph intervention. -/
theorem digraphOfEdges_interveneEdges {V : Type u} [DecidableEq V]
    (E : Finset (V × V)) (a : V) :
    digraphOfEdges (interveneEdges E a) = interveneDigraph (digraphOfEdges E) a := by
  ext u v
  simp only [digraphOfEdges_adj, mem_interveneEdges, interveneDigraph_adj]

/-! ## Section 2 & Section 3: Counterfactual Data Points and Fairness Definitions -/

/-- The finite set of counterfactual judgments obtained from `σ` under causal graph `G` by
imposing `a : α` and retaining all and only the factual judgments whose variables are not
(direct or indirect) effects of `a` (Section 3, `main.tex:362–364`). -/
noncomputable def counterfactualJudgments {V : Type u} {Val : V → Type v}
    (G : Digraph V) (σ : Finset (Judgment Val)) (a : V) (α : Val a) : Finset (Judgment Val) :=
  let _ : DecidableEq (Judgment Val) := Classical.decEq _
  let _ : DecidablePred (fun j : Judgment Val ↦ ¬ MediateCause G a j.1) :=
    fun _ ↦ Classical.propDecidable _
  insert ⟨a, α⟩ (σ.filter fun j ↦ ¬ MediateCause G a j.1)

/-- Membership characterization for `counterfactualJudgments`. -/
theorem mem_counterfactualJudgments {V : Type u} {Val : V → Type v}
    {G : Digraph V} {σ : Finset (Judgment Val)} {a : V} {α : Val a} {j : Judgment Val} :
    j ∈ counterfactualJudgments G σ a α ↔
      j = ⟨a, α⟩ ∨ (j ∈ σ ∧ ¬ MediateCause G a j.1) := by
  classical
  simp only [counterfactualJudgments, Finset.mem_insert, Finset.mem_filter]

/-- The counterfactual Data Point `σ'` associated with factual Data Point `σ`, causal graph `G`,
protected variable `a ∈ A`, and counterfactual value `α : Val a`
(Section 3, `main.tex:359–364`). -/
noncomputable def DataPoint.counterfactual {V : Type u} {A X : Set V} {Val : V → Type v}
    (σ : DataPoint A X Val) (G : Digraph V) (a : V) (ha : a ∈ A) (α : Val a) :
    DataPoint A X Val where
  judgments := counterfactualJudgments G σ.judgments a α
  mem_vars := by
    intro j hj
    rw [mem_counterfactualJudgments] at hj
    rcases hj with rfl | ⟨hmem, _⟩
    · exact Or.inl ha
    · exact σ.mem_vars j hmem
  functional := by
    intro v γ₁ γ₂ h₁ h₂
    rw [Finset.mem_coe, mem_counterfactualJudgments] at h₁ h₂
    rcases h₁ with h₁eq | ⟨h₁mem, h₁nc⟩ <;> rcases h₂ with h₂eq | ⟨h₂mem, h₂nc⟩
    · cases h₁eq
      cases h₂eq
      rfl
    · cases h₁eq
      exact absurd Relation.ReflTransGen.refl h₂nc
    · cases h₂eq
      exact absurd Relation.ReflTransGen.refl h₁nc
    · exact σ.functional h₁mem h₂mem

/-- The underlying judgments of `σ.counterfactual G a ha α`. -/
@[simp]
theorem DataPoint.counterfactual_judgments {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : DataPoint A X Val} {G : Digraph V} {a : V} {ha : a ∈ A} {α : Val a} :
    (σ.counterfactual G a ha α).judgments = counterfactualJudgments G σ.judgments a α := by
  rfl

/-- Membership in `σ.counterfactual G a ha α`. -/
theorem DataPoint.mem_counterfactual {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : DataPoint A X Val} {G : Digraph V} {a : V} {ha : a ∈ A} {α : Val a}
    {j : Judgment Val} :
    j ∈ σ.counterfactual G a ha α ↔ j = ⟨a, α⟩ ∨ (j ∈ σ ∧ ¬ MediateCause G a j.1) :=
  mem_counterfactualJudgments

/-- The counterfactual counterpart used by individual fairness (Section 2, `main.tex:239–244`,
footnote 3): replaces only the value of protected variable `a` with `α` while keeping every
other variable in `σ` fixed. -/
noncomputable def DataPoint.individualCounterpart {V : Type u} {A X : Set V} {Val : V → Type v}
    (σ : DataPoint A X Val) (a : V) (ha : a ∈ A) (α : Val a) : DataPoint A X Val where
  judgments :=
    let _ : DecidableEq (Judgment Val) := Classical.decEq _
    let _ : DecidablePred (fun j : Judgment Val ↦ j.1 ≠ a) :=
      fun _ ↦ Classical.propDecidable _
    insert ⟨a, α⟩ (σ.judgments.filter fun j ↦ j.1 ≠ a)
  mem_vars := by
    intro j hj
    classical
    simp only [Finset.mem_insert, Finset.mem_filter] at hj
    rcases hj with rfl | ⟨hmem, _⟩
    · exact Or.inl ha
    · exact σ.mem_vars j hmem
  functional := by
    intro v γ₁ γ₂ h₁ h₂
    classical
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at h₁ h₂
    rcases h₁ with h₁eq | ⟨h₁mem, h₁ne⟩ <;> rcases h₂ with h₂eq | ⟨h₂mem, h₂ne⟩
    · cases h₁eq
      cases h₂eq
      rfl
    · cases h₁eq
      exact absurd rfl h₂ne
    · cases h₂eq
      exact absurd rfl h₁ne
    · exact σ.functional h₁mem h₂mem

/-- Membership in `σ.individualCounterpart a ha α`. -/
theorem DataPoint.mem_individualCounterpart {V : Type u} {A X : Set V} {Val : V → Type v}
    {σ : DataPoint A X Val} {a : V} {ha : a ∈ A} {α : Val a} {j : Judgment Val} :
    j ∈ σ.individualCounterpart a ha α ↔ j = ⟨a, α⟩ ∨ (j ∈ σ ∧ j.1 ≠ a) := by
  classical
  simp only [DataPoint.mem_iff, DataPoint.individualCounterpart, Finset.mem_insert,
    Finset.mem_filter]

/-- Counterfactual Fairness (**CF**) at a single Data Point `σ` and intervention `I(a : α)`
for a specific target value `δ` (Definition 2.1, `main.tex:235–237`; Section 4, `main.tex:477`). -/
def IsCounterfactuallyFairAtVal {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (G : CausalGraph V) (σ : DataPoint A X Val)
    (a : V) (ha : a ∈ A) (α : Val a) (δ : Val t) : Prop :=
  f (σ.counterfactual G.graph a ha α) δ = f σ δ

/-- Characterization of `IsCounterfactuallyFairAtVal`. -/
theorem isCounterfactuallyFairAtVal_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t} :
    IsCounterfactuallyFairAtVal f G σ a ha α δ ↔
      f (σ.counterfactual G.graph a ha α) δ = f σ δ := by
  rfl

/-- Exact Counterfactual Fairness (**CF**) at a Data Point `σ` and intervention `I(a : α)`:
the classifier produces the exact same target probability distribution on `σ` and its
counterfactual Data Point (Definition 2.1, `main.tex:235–237`). -/
def IsCounterfactuallyFairAt {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (G : CausalGraph V) (σ : DataPoint A X Val)
    (a : V) (ha : a ∈ A) (α : Val a) : Prop :=
  f (σ.counterfactual G.graph a ha α) = f σ

/-- Characterization of `IsCounterfactuallyFairAt`. -/
theorem isCounterfactuallyFairAt_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} :
    IsCounterfactuallyFairAt f G σ a ha α ↔
      f (σ.counterfactual G.graph a ha α) = f σ := by
  rfl

/-- Global Counterfactual Fairness (**CF**) of a classifier `f` regarding a protected variable
`a ∈ A` under causal graph `G` (Definition 2.1, `main.tex:235–237`). -/
def IsCounterfactuallyFair {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (G : CausalGraph V) (a : V) (ha : a ∈ A) : Prop :=
  ∀ (σ : DataPoint A X Val) (α : Val a), IsCounterfactuallyFairAt f G σ a ha α

/-- Characterization of `IsCounterfactuallyFair`. -/
theorem isCounterfactuallyFair_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {G : CausalGraph V} {a : V} {ha : a ∈ A} :
    IsCounterfactuallyFair f G a ha ↔
      ∀ (σ : DataPoint A X Val) (α : Val a), IsCounterfactuallyFairAt f G σ a ha α := by
  rfl

/-- Threshold Counterfactual Fairness for target value `δ` with tolerance `ε`
(Section 4, `main.tex:478`: "requiring a threshold on their difference"). -/
def IsThresholdCounterfactuallyFairAtVal {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (G : CausalGraph V) (σ : DataPoint A X Val)
    (a : V) (ha : a ∈ A) (α : Val a) (δ : Val t) (ε : ℝ) : Prop :=
  |(f (σ.counterfactual G.graph a ha α) δ).toReal - (f σ δ).toReal| ≤ ε

/-- Characterization of `IsThresholdCounterfactuallyFairAtVal`. -/
theorem isThresholdCounterfactuallyFairAtVal_iff {V : Type u} {A X : Set V} {Val : V → Type v}
    {t : V} {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t} {ε : ℝ} :
    IsThresholdCounterfactuallyFairAtVal f G σ a ha α δ ε ↔
      |(f (σ.counterfactual G.graph a ha α) δ).toReal - (f σ δ).toReal| ≤ ε := by
  rfl

/-- Distribution-level threshold Counterfactual Fairness via total variation distance
(`Cslib.Probability.PMF.StatisticallyClose`) on finite target domains
(Section 4, `main.tex:478`). -/
def IsStatisticallyCounterfactuallyFairAt {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    [Fintype (Val t)]
    (f : Classifier A X Val t) (G : CausalGraph V) (σ : DataPoint A X Val)
    (a : V) (ha : a ∈ A) (α : Val a) (ε : NNReal) : Prop :=
  Cslib.Probability.PMF.StatisticallyClose (f (σ.counterfactual G.graph a ha α)) (f σ) ε

/-- Characterization of `IsStatisticallyCounterfactuallyFairAt`. -/
theorem isStatisticallyCounterfactuallyFairAt_iff {V : Type u} {A X : Set V} {Val : V → Type v}
    {t : V} [Fintype (Val t)]
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {ε : NNReal} :
    IsStatisticallyCounterfactuallyFairAt f G σ a ha α ε ↔
      Cslib.Probability.PMF.StatisticallyClose (f (σ.counterfactual G.graph a ha α)) (f σ) ε := by
  rfl

/-- Total-variation sum characterization of `IsStatisticallyCounterfactuallyFairAt`. -/
theorem isStatisticallyCounterfactuallyFairAt_iff_sum {V : Type u} {A X : Set V}
    {Val : V → Type v} {t : V} [Fintype (Val t)]
    {f : Classifier A X Val t} {G : CausalGraph V} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} {ε : NNReal} :
    IsStatisticallyCounterfactuallyFairAt f G σ a ha α ε ↔
      (∑ δ : Val t, |(f (σ.counterfactual G.graph a ha α) δ).toReal - (f σ δ).toReal|) / 2 ≤
        (ε : ℝ) := by
  rfl

/-- Individual Fairness at a Data Point `σ` under changing `a` to `α` without causal
propagation (Section 2, `main.tex:239–244`, footnote 3). -/
def IsIndividuallyFairAt {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (σ : DataPoint A X Val)
    (a : V) (ha : a ∈ A) (α : Val a) : Prop :=
  f (σ.individualCounterpart a ha α) = f σ

/-- Characterization of `IsIndividuallyFairAt`. -/
theorem isIndividuallyFairAt_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {σ : DataPoint A X Val}
    {a : V} {ha : a ∈ A} {α : Val a} :
    IsIndividuallyFairAt f σ a ha α ↔ f (σ.individualCounterpart a ha α) = f σ := by
  rfl

/-- Global Individual Fairness regarding protected variable `a ∈ A`
(Section 2, `main.tex:239–244`, footnote 3). -/
def IsIndividuallyFair {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (a : V) (ha : a ∈ A) : Prop :=
  ∀ (σ : DataPoint A X Val) (α : Val a), IsIndividuallyFairAt f σ a ha α

/-- Characterization of `IsIndividuallyFair`. -/
theorem isIndividuallyFair_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {a : V} {ha : a ∈ A} :
    IsIndividuallyFair f a ha ↔
      ∀ (σ : DataPoint A X Val) (α : Val a), IsIndividuallyFairAt f σ a ha α := by
  rfl

end Papers.arxiv_2507_14655

end
