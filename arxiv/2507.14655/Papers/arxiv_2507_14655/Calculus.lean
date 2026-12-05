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

public import Papers.arxiv_2507_14655.CausalGraph

/-!
# Labeled Proof Calculus TNDPQ with Causal Labels and Counterfactual Rules

This module formalizes Section 4 (Table 1, `tab:counterfactual`, `main.tex:366–479`) of Leonardo
Ceragioli and Giuseppe Primiero, *"A Proof System with Causal Labels (Part II): checking
Counterfactual Fairness"* (`arXiv:2507.14655`):

1. **Intervention contexts (`Intervention`)** and classifier ground-sequent bases
   (`ClassifierBase`, `AcyclicClassifierBase`).
2. **Literal Table 1 Calculus (`LiteralDerives`)**: exact 1-to-1 encoding of `C-Weakening`,
   `I-Cut`, `▷-Cut*` (`v_k ≠ a`), and `v-Cut**` (`v_i : γ^i ∈ σ'` and `∀ M, ¬ (a ▸^M v_i)`),
   together with its exact derivability characterization (`literalDerives_empty_iff`) and the
   paper's completeness result (`literalDerives_of_counterfactual`, `main.tex:448–451`).
3. **Guarded Calculus (`GuardedDerives`)** and **Binary Cut Contraction (`BinaryCutDerives`)**:
   strengthening `▷-Cut*` with `(u, v) ∈ I.edges`, proving equivalence with the binary-Cut
   contraction reading (`main.tex:460–475`) and exact characterization of the counterfactual via
   maximal erasable candidates (`maximal_guarded_candidate_iff`).
4. **Exact Obligation-Tracked Calculus (`ExactDerives`, `ExactCounterfactualDerives`)**:
   sharp repair of the converse claim at `main.tex:476`, proving full soundness and completeness
   (`exactCounterfactualDerives_iff`) and exact equivalence with Counterfactual Fairness
   (`exactCounterfactualDerives_cf_iff`, `exactCounterfactualDerives_binary_cf_iff`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14655

universe u v

/-! ## Intervention Contexts and Ground-Sequent Bases -/

/-- An intervention context `[▷_f, σ] I(a : α)` bundling a finite factual causal edge set,
a factual finite set of judgments, an intervention variable `a`, and an imposed value `α : Val a`
(Section 4, `main.tex:377, 387`). -/
structure Intervention (V : Type u) (Val : V → Type v) where
  /-- Immediate causal relations `▷_f` of the factual causal graph. -/
  edges : Finset (V × V)
  /-- Factual Data Point `σ` (finite set of atomic judgments). -/
  dataPoint : Finset (Judgment Val)
  /-- Protected variable `a` on which the intervention acts. -/
  var : V
  /-- Value `α` assigned to `a` by the intervention `I(a : α)`. -/
  val : Val var

/-- The intervened causal edge set `▷_f'` obtained by erasing all edges entering `I.var`
(Section 3, `main.tex:348, 353`). -/
def Intervention.intervenedEdges {V : Type u} {Val : V → Type v} [DecidableEq V]
    (I : Intervention V Val) : Finset (V × V) :=
  interveneEdges I.edges I.var

/-- Membership characterization for `I.intervenedEdges`. -/
@[simp]
theorem Intervention.mem_intervenedEdges {V : Type u} {Val : V → Type v} [DecidableEq V]
    {I : Intervention V Val} {e : V × V} :
    e ∈ I.intervenedEdges ↔ e ∈ I.edges ∧ e.2 ≠ I.var := by
  exact mem_interveneEdges

/-- The retained factual judgments of `I`: those `j ∈ I.dataPoint` whose variable is not a
(direct or indirect) effect of `I.var` in `I.edges` (Section 3, `main.tex:362`). -/
noncomputable def Intervention.retainedJudgments {V : Type u} {Val : V → Type v}
    (I : Intervention V Val) : Finset (Judgment Val) :=
  let _ : DecidablePred (fun j : Judgment Val ↦
      ¬ MediateCause (digraphOfEdges I.edges) I.var j.1) :=
    fun _ ↦ Classical.propDecidable _
  I.dataPoint.filter fun j ↦ ¬ MediateCause (digraphOfEdges I.edges) I.var j.1

/-- Membership characterization for `I.retainedJudgments`. -/
theorem Intervention.mem_retainedJudgments {V : Type u} {Val : V → Type v}
    {I : Intervention V Val} {j : Judgment Val} :
    j ∈ I.retainedJudgments ↔
      j ∈ I.dataPoint ∧ ¬ MediateCause (digraphOfEdges I.edges) I.var j.1 := by
  classical
  simp only [Intervention.retainedJudgments, Finset.mem_filter]

/-- The imposed judgment `⟨I.var, I.val⟩` never belongs to `I.retainedJudgments` because
`MediateCause` is reflexive. -/
theorem Intervention.self_notMem_retainedJudgments {V : Type u} {Val : V → Type v}
    (I : Intervention V Val) :
    ⟨I.var, I.val⟩ ∉ I.retainedJudgments := by
  rw [Intervention.mem_retainedJudgments]
  intro h
  exact h.2 (mediateCause_iff.mpr Relation.ReflTransGen.refl)

/-- The counterfactual judgment set associated with an intervention `I`. -/
noncomputable def Intervention.counterfactualJudgments {V : Type u} {Val : V → Type v}
    (I : Intervention V Val) : Finset (Judgment Val) :=
  Papers.arxiv_2507_14655.counterfactualJudgments (digraphOfEdges I.edges)
    I.dataPoint I.var I.val

/-- Membership characterization for `I.counterfactualJudgments`. -/
theorem Intervention.mem_counterfactualJudgments {V : Type u} {Val : V → Type v}
    {I : Intervention V Val} {j : Judgment Val} :
    j ∈ I.counterfactualJudgments ↔ j = ⟨I.var, I.val⟩ ∨ j ∈ I.retainedJudgments := by
  rw [Intervention.counterfactualJudgments,
    Papers.arxiv_2507_14655.mem_counterfactualJudgments,
    Intervention.mem_retainedJudgments]

/-- `I.counterfactualJudgments` equals `insert ⟨I.var, I.val⟩ I.retainedJudgments`. -/
theorem Intervention.counterfactualJudgments_eq_insert_retained {V : Type u} {Val : V → Type v}
    [DecidableEq (Judgment Val)] (I : Intervention V Val) :
    I.counterfactualJudgments = insert ⟨I.var, I.val⟩ I.retainedJudgments := by
  ext j
  rw [Intervention.mem_counterfactualJudgments, Finset.mem_insert]

/-- Ground-sequent assumptions generated by a probabilistic classifier `f`
(Section 1, eq. `eq:sequents`; Section 4, `main.tex:396, 436`): a ground sequent
`E, σ |~ t : δ_p` is an assumption iff `σ` is the judgment set of a valid `DataPoint` on which
`f` assigns probability `p` to `δ`. -/
def ClassifierBase {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (_ : Finset (V × V)) (σ : Finset (Judgment Val))
    (δ : Val t) (p : ENNReal) : Prop :=
  ∃ σ_dp : DataPoint A X Val, σ_dp.judgments = σ ∧ f σ_dp δ = p

/-- Characterization of `ClassifierBase`. -/
theorem classifierBase_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    ClassifierBase f E σ δ p ↔
      ∃ σ_dp : DataPoint A X Val, σ_dp.judgments = σ ∧ f σ_dp δ = p := by
  rfl

/-- Acyclic ground-sequent assumptions generated by a classifier `f`, additionally requiring that
the causal edge label `E` forms an acyclic causal graph (Definition 3.1). -/
def AcyclicClassifierBase {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    (f : Classifier A X Val t) (E : Finset (V × V)) (σ : Finset (Judgment Val))
    (δ : Val t) (p : ENNReal) : Prop :=
  Relation.Acyclic (digraphOfEdges E).Adj ∧ ClassifierBase f E σ δ p

/-- Characterization of `AcyclicClassifierBase`. -/
theorem acyclicClassifierBase_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    AcyclicClassifierBase f E σ δ p ↔
      Relation.Acyclic (digraphOfEdges E).Adj ∧ ClassifierBase f E σ δ p := by
  rfl

/-- On a concrete `DataPoint` `σ`, `ClassifierBase f E σ.judgments δ p` holds iff
`f σ δ = p`. -/
theorem classifierBase_dataPoint_iff {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    {f : Classifier A X Val t} {E : Finset (V × V)} {σ : DataPoint A X Val}
    {δ : Val t} {p : ENNReal} :
    ClassifierBase f E σ.judgments δ p ↔ f σ δ = p := by
  rw [classifierBase_iff]
  constructor
  · rintro ⟨σ', hjudg, hval⟩
    have heq : σ' = σ := DataPoint.ext hjudg
    rwa [← heq]
  · intro hval
    exact ⟨σ, rfl, hval⟩

/-! ## Literal Table 1 Calculus (`tab:counterfactual`, `main.tex:408–434`) -/

/-- Exact 1-to-1 formalization of the four counterfactual rules in Table 1 (`tab:counterfactual`,
`main.tex:408–434`): `C-Weakening`, `I-Cut`, `▷-Cut*`, and `v-Cut**`.
`LiteralDerives Base I E σ δ p` represents derivability of the hypersequent
`[I.edges, I.dataPoint] I(I.var : I.val), E, σ |~ t : δ_p` from ground sequents in `Base`. -/
inductive LiteralDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop)
    (I : Intervention V Val) :
    Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop
  /-- Rule `C-Weakening` (Table 1, `main.tex:413–416`). -/
  | cWeakening {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      (hbase : Base E σ δ p) :
      LiteralDerives Base I E σ δ p
  /-- Rule `I-Cut` (Table 1, `main.tex:418–421`): erases `I.var : I.val` from the candidate. -/
  | iCut {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      (hprev : LiteralDerives Base I E (insert ⟨I.var, I.val⟩ σ) δ p) :
      LiteralDerives Base I E σ δ p
  /-- Rule `▷-Cut*` (Table 1, `main.tex:423–426, 410`): erases an immediate causal relation
      `u ▷ v` with literal side condition `(*)` `v ≠ I.var`. -/
  | edgeCut {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      {u v : V} (hne : v ≠ I.var)
      (hprev : LiteralDerives Base I (insert (u, v) E) σ δ p) :
      LiteralDerives Base I E σ δ p
  /-- Rule `v-Cut**` (Table 1, `main.tex:428–431, 410`): erases `j = vᵢ : γⁱ` with literal side
      condition `(**)` `j ∈ I.dataPoint` and `∀ M, ¬ (I.var ▸^M j.1)` in `I.edges`. -/
  | varCut {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      {j : Judgment Val}
      (hmem : j ∈ I.dataPoint)
      (hnotCause : ∀ M : Set V, ¬ MediateCauseVia (digraphOfEdges I.edges).Adj M I.var j.1)
      (hprev : LiteralDerives Base I E (insert j σ) δ p) :
      LiteralDerives Base I E σ δ p

/-- Soundness invariant for `LiteralDerives`: any derived hypersequent originates from some
ground sequent `Base E₀ σ₀ δ p` whose erased edges satisfy `e.2 ≠ I.var` and whose erased
judgments lie inside `I.counterfactualJudgments`. -/
theorem literalDerives_sound {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal}
    (h : LiteralDerives Base I E σ δ p) :
    ∃ E₀ σ₀, Base E₀ σ₀ δ p ∧ E ⊆ E₀ ∧ σ ⊆ σ₀ ∧
      (∀ e ∈ E₀, e ∉ E → e.2 ≠ I.var) ∧
      (∀ j ∈ σ₀, j ∉ σ → j ∈ I.counterfactualJudgments) := by
  induction h with
  | cWeakening hbase =>
    exact ⟨_, _, hbase, Finset.Subset.refl _, Finset.Subset.refl _,
      fun _ he hne ↦ absurd he hne, fun _ hj hnj ↦ absurd hj hnj⟩
  | @iCut E σ δ p _ ih =>
    obtain ⟨E₀, σ₀, hbase, hE, hσ, hEcond, hσcond⟩ := ih
    refine ⟨E₀, σ₀, hbase, hE,
      Finset.Subset.trans (Finset.subset_insert _ _) hσ, hEcond, ?_⟩
    intro j hj₀ hjnot
    by_cases hjeq : j = ⟨I.var, I.val⟩
    · exact Intervention.mem_counterfactualJudgments.mpr (Or.inl hjeq)
    · exact hσcond j hj₀ (by simp only [Finset.mem_insert, hjeq, false_or]; exact hjnot)
  | @edgeCut E σ δ p u v hne _ ih =>
    obtain ⟨E₀, σ₀, hbase, hE, hσ, hEcond, hσcond⟩ := ih
    refine ⟨E₀, σ₀, hbase,
      Finset.Subset.trans (Finset.subset_insert _ _) hE, hσ, ?_, hσcond⟩
    intro e he₀ henot
    by_cases heeq : e = (u, v)
    · rw [heeq]
      exact hne
    · exact hEcond e he₀ (by simp only [Finset.mem_insert, heeq, false_or]; exact henot)
  | @varCut E σ δ p j hmem hnotCause _ ih =>
    obtain ⟨E₀, σ₀, hbase, hE, hσ, hEcond, hσcond⟩ := ih
    refine ⟨E₀, σ₀, hbase, hE,
      Finset.Subset.trans (Finset.subset_insert _ _) hσ, hEcond, ?_⟩
    intro j' hj'₀ hj'not
    by_cases hjeq : j' = j
    · rw [hjeq, Intervention.mem_counterfactualJudgments, Intervention.mem_retainedJudgments]
      refine Or.inr ⟨hmem, ?_⟩
      rw [← exists_mediateCauseVia_iff_mediateCause]
      rintro ⟨M, hM⟩
      exact hnotCause M hM
    · exact hσcond j' hj'₀ (by simp only [Finset.mem_insert, hjeq, false_or]; exact hj'not)

/-- Helper: erasing a finite set of edges `ΔE` whose targets all differ from `I.var` in
`LiteralDerives`. -/
private theorem literalDerives_erase_edges {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    ∀ (ΔE : Finset (V × V)), (∀ e ∈ ΔE, e.2 ≠ I.var) →
      LiteralDerives Base I (ΔE ∪ E) σ δ p →
      LiteralDerives Base I E σ δ p := by
  intro ΔE
  induction ΔE using Finset.induction_on with
  | empty =>
    intro _ h
    simpa only [Finset.empty_union] using h
  | @insert e ΔE' hnotmem ih =>
    intro hcond hder
    have hprev : LiteralDerives Base I (ΔE' ∪ E) σ δ p := by
      rcases e with ⟨u, v⟩
      refine LiteralDerives.edgeCut (u := u) (v := v)
        (hcond (u, v) (Finset.mem_insert_self _ _)) ?_
      simpa only [Finset.insert_union] using hder
    exact ih (fun e' he' ↦ hcond e' (Finset.mem_insert_of_mem he')) hprev

/-- Helper: erasing a finite set of judgments `Δσ ⊆ I.counterfactualJudgments` in
`LiteralDerives`. -/
private theorem literalDerives_erase_judgments {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    ∀ (Δσ : Finset (Judgment Val)), Δσ ⊆ I.counterfactualJudgments →
      LiteralDerives Base I E (Δσ ∪ σ) δ p →
      LiteralDerives Base I E σ δ p := by
  intro Δσ
  induction Δσ using Finset.induction_on with
  | empty =>
    intro _ h
    simpa only [Finset.empty_union] using h
  | @insert j Δσ' hnotmem ih =>
    intro hsub hder
    have hj : j ∈ I.counterfactualJudgments := hsub (Finset.mem_insert_self _ _)
    have hprev : LiteralDerives Base I E (Δσ' ∪ σ) δ p := by
      rw [Intervention.mem_counterfactualJudgments] at hj
      rcases hj with rfl | hret
      · refine LiteralDerives.iCut ?_
        simpa only [Finset.insert_union] using hder
      · rw [Intervention.mem_retainedJudgments] at hret
        refine LiteralDerives.varCut hret.1 ?_ ?_
        · intro M hM
          exact hret.2 (exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩)
        · simpa only [Finset.insert_union] using hder
    exact ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hprev

/-- Exact characterization of deriving the pure counterfactual sequent
`[I.edges, I.dataPoint] I(I.var : I.val) |~ t : δ_p` (`E = ∅, σ = ∅`) in the literal Table 1
calculus (`tab:counterfactual`, `main.tex:408–434`). -/
theorem literalDerives_empty_iff {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {δ : Val t} {p : ENNReal} :
    LiteralDerives Base I ∅ ∅ δ p ↔
      ∃ E₀ σ₀, Base E₀ σ₀ δ p ∧
        (∀ e ∈ E₀, e.2 ≠ I.var) ∧
        σ₀ ⊆ I.counterfactualJudgments := by
  constructor
  · intro h
    obtain ⟨E₀, σ₀, hbase, _, _, hEcond, hσcond⟩ := literalDerives_sound h
    exact ⟨E₀, σ₀, hbase,
      fun e he ↦ hEcond e he (Finset.notMem_empty e),
      fun j hj ↦ hσcond j hj (Finset.notMem_empty j)⟩
  · rintro ⟨E₀, σ₀, hbase, hEcond, hσsub⟩
    have h0 : LiteralDerives Base I (E₀ ∪ ∅) (σ₀ ∪ ∅) δ p := by
      simpa only [Finset.union_empty] using LiteralDerives.cWeakening (I := I) hbase
    have h1 : LiteralDerives Base I ∅ (σ₀ ∪ ∅) δ p :=
      literalDerives_erase_edges E₀ hEcond h0
    exact literalDerives_erase_judgments σ₀ hσsub h1

/-- **Completeness of Table 1 (`main.tex:448–451`)**: if the true counterfactual pair
`(I.intervenedEdges, I.counterfactualJudgments)` satisfies `Base` with conclusion `t : δ_p`,
then the counterfactual sequent `[I.edges, I.dataPoint] I(I.var : I.val) |~ t : δ_p` is
derivable using only the rules of Table 1. -/
theorem literalDerives_of_counterfactual {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {δ : Val t} {p : ENNReal}
    (hbase : Base I.intervenedEdges I.counterfactualJudgments δ p) :
    LiteralDerives Base I ∅ ∅ δ p :=
  literalDerives_empty_iff.mpr
    ⟨I.intervenedEdges, I.counterfactualJudgments, hbase,
      fun _ he ↦ (Intervention.mem_intervenedEdges.mp he).2,
      Finset.Subset.refl _⟩

/-! ## Guarded Calculus (`▷-Cut` with factual-edge guard) and Binary-Cut Contraction -/

/-- Guarded version of Table 1 strengthening `▷-Cut*` with the factual-edge membership guard
`(u, v) ∈ I.edges` alongside `v ≠ I.var`. -/
inductive GuardedDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop)
    (I : Intervention V Val) :
    Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop
  /-- Rule `C-Weakening`. -/
  | cWeakening {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      (hbase : Base E σ δ p) :
      GuardedDerives Base I E σ δ p
  /-- Rule `I-Cut`. -/
  | iCut {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      (hprev : GuardedDerives Base I E (insert ⟨I.var, I.val⟩ σ) δ p) :
      GuardedDerives Base I E σ δ p
  /-- Guarded `▷-Cut`: erases `u ▷ v` when `(u, v) ∈ I.edges` and `v ≠ I.var`. -/
  | edgeCut {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      {u v : V} (hmem : (u, v) ∈ I.edges) (hne : v ≠ I.var)
      (hprev : GuardedDerives Base I (insert (u, v) E) σ δ p) :
      GuardedDerives Base I E σ δ p
  /-- Rule `v-Cut**`. -/
  | varCut {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      {j : Judgment Val}
      (hmem : j ∈ I.dataPoint)
      (hnotCause : ∀ M : Set V, ¬ MediateCauseVia (digraphOfEdges I.edges).Adj M I.var j.1)
      (hprev : GuardedDerives Base I E (insert j σ) δ p) :
      GuardedDerives Base I E σ δ p

/-- Every derivation in `GuardedDerives` is also a derivation in `LiteralDerives`. -/
theorem GuardedDerives.toLiteral {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal}
    (h : GuardedDerives Base I E σ δ p) :
    LiteralDerives Base I E σ δ p := by
  induction h with
  | cWeakening hbase => exact LiteralDerives.cWeakening hbase
  | iCut _ ih => exact LiteralDerives.iCut ih
  | edgeCut _ hne _ ih => exact LiteralDerives.edgeCut hne ih
  | varCut hmem hnc _ ih => exact LiteralDerives.varCut hmem hnc ih

/-- Soundness invariant for `GuardedDerives`. -/
theorem guardedDerives_sound {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal}
    (h : GuardedDerives Base I E σ δ p) :
    ∃ E₀ σ₀, Base E₀ σ₀ δ p ∧ E ⊆ E₀ ∧ σ ⊆ σ₀ ∧
      (∀ e ∈ E₀, e ∉ E → e ∈ I.intervenedEdges) ∧
      (∀ j ∈ σ₀, j ∉ σ → j ∈ I.counterfactualJudgments) := by
  induction h with
  | cWeakening hbase =>
    exact ⟨_, _, hbase, Finset.Subset.refl _, Finset.Subset.refl _,
      fun _ he hne ↦ absurd he hne, fun _ hj hnj ↦ absurd hj hnj⟩
  | @iCut E σ δ p _ ih =>
    obtain ⟨E₀, σ₀, hbase, hE, hσ, hEcond, hσcond⟩ := ih
    refine ⟨E₀, σ₀, hbase, hE,
      Finset.Subset.trans (Finset.subset_insert _ _) hσ, hEcond, ?_⟩
    intro j hj₀ hjnot
    by_cases hjeq : j = ⟨I.var, I.val⟩
    · exact Intervention.mem_counterfactualJudgments.mpr (Or.inl hjeq)
    · exact hσcond j hj₀ (by simp only [Finset.mem_insert, hjeq, false_or]; exact hjnot)
  | @edgeCut E σ δ p u v hmem hne _ ih =>
    obtain ⟨E₀, σ₀, hbase, hE, hσ, hEcond, hσcond⟩ := ih
    refine ⟨E₀, σ₀, hbase,
      Finset.Subset.trans (Finset.subset_insert _ _) hE, hσ, ?_, hσcond⟩
    intro e he₀ henot
    by_cases heeq : e = (u, v)
    · rw [heeq, Intervention.mem_intervenedEdges]
      exact ⟨hmem, hne⟩
    · exact hEcond e he₀ (by simp only [Finset.mem_insert, heeq, false_or]; exact henot)
  | @varCut E σ δ p j hmem hnotCause _ ih =>
    obtain ⟨E₀, σ₀, hbase, hE, hσ, hEcond, hσcond⟩ := ih
    refine ⟨E₀, σ₀, hbase, hE,
      Finset.Subset.trans (Finset.subset_insert _ _) hσ, hEcond, ?_⟩
    intro j' hj'₀ hj'not
    by_cases hjeq : j' = j
    · rw [hjeq, Intervention.mem_counterfactualJudgments, Intervention.mem_retainedJudgments]
      refine Or.inr ⟨hmem, ?_⟩
      rw [← exists_mediateCauseVia_iff_mediateCause]
      rintro ⟨M, hM⟩
      exact hnotCause M hM
    · exact hσcond j' hj'₀ (by simp only [Finset.mem_insert, hjeq, false_or]; exact hj'not)

private theorem guardedDerives_erase_edges {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    ∀ (ΔE : Finset (V × V)), ΔE ⊆ I.intervenedEdges →
      GuardedDerives Base I (ΔE ∪ E) σ δ p →
      GuardedDerives Base I E σ δ p := by
  intro ΔE
  induction ΔE using Finset.induction_on with
  | empty =>
    intro _ h
    simpa only [Finset.empty_union] using h
  | @insert e ΔE' _ ih =>
    intro hsub hder
    have he := Intervention.mem_intervenedEdges.mp (hsub (Finset.mem_insert_self _ _))
    have hprev : GuardedDerives Base I (ΔE' ∪ E) σ δ p := by
      rcases e with ⟨u, v⟩
      refine GuardedDerives.edgeCut he.1 he.2 ?_
      simpa only [Finset.insert_union] using hder
    exact ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hprev

private theorem guardedDerives_erase_judgments {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    ∀ (Δσ : Finset (Judgment Val)), Δσ ⊆ I.counterfactualJudgments →
      GuardedDerives Base I E (Δσ ∪ σ) δ p →
      GuardedDerives Base I E σ δ p := by
  intro Δσ
  induction Δσ using Finset.induction_on with
  | empty =>
    intro _ h
    simpa only [Finset.empty_union] using h
  | @insert j Δσ' _ ih =>
    intro hsub hder
    have hj := Intervention.mem_counterfactualJudgments.mp (hsub (Finset.mem_insert_self _ _))
    have hprev : GuardedDerives Base I E (Δσ' ∪ σ) δ p := by
      rcases hj with rfl | hret
      · refine GuardedDerives.iCut ?_
        simpa only [Finset.insert_union] using hder
      · rw [Intervention.mem_retainedJudgments] at hret
        refine GuardedDerives.varCut hret.1 ?_ ?_
        · intro M hM
          exact hret.2 (exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩)
        · simpa only [Finset.insert_union] using hder
    exact ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hprev

/-- Exact characterization of `GuardedDerives Base I ∅ ∅ δ p`: erasability holds iff some
ground sequent `(E₀, σ₀)` in `Base` satisfies `E₀ ⊆ I.intervenedEdges` and
`σ₀ ⊆ I.counterfactualJudgments`. -/
theorem guardedDerives_empty_iff {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {δ : Val t} {p : ENNReal} :
    GuardedDerives Base I ∅ ∅ δ p ↔
      ∃ E₀ σ₀, Base E₀ σ₀ δ p ∧
        E₀ ⊆ I.intervenedEdges ∧
        σ₀ ⊆ I.counterfactualJudgments := by
  constructor
  · intro h
    obtain ⟨E₀, σ₀, hbase, _, _, hEcond, hσcond⟩ := guardedDerives_sound h
    exact ⟨E₀, σ₀, hbase,
      fun e he ↦ hEcond e he (Finset.notMem_empty e),
      fun j hj ↦ hσcond j hj (Finset.notMem_empty j)⟩
  · rintro ⟨E₀, σ₀, hbase, hEsub, hσsub⟩
    have h0 : GuardedDerives Base I (E₀ ∪ ∅) (σ₀ ∪ ∅) δ p := by
      simpa only [Finset.union_empty] using GuardedDerives.cWeakening (I := I) hbase
    have h1 : GuardedDerives Base I ∅ (σ₀ ∪ ∅) δ p :=
      guardedDerives_erase_edges E₀ hEsub h0
    exact guardedDerives_erase_judgments σ₀ hσsub h1

/-- Candidate erasability predicate in `GuardedDerives`: `(E₀, σ₀)` can be completely erased to
`(∅, ∅)` starting from the singleton ground sequent `(E₀, σ₀)`. -/
def IsGuardedErasable {V : Type u} {Val : V → Type v}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (I : Intervention V Val) (E₀ : Finset (V × V)) (σ₀ : Finset (Judgment Val)) : Prop :=
  GuardedDerives (t := I.var) (fun E σ _ _ ↦ E = E₀ ∧ σ = σ₀) I ∅ ∅ I.val 1

/-- **Maximal-Candidate Exactness Theorem (Repair of `main.tex:476`)**: a candidate pair
`(E₀, σ₀)` equals the exact counterfactual `(I.intervenedEdges, I.counterfactualJudgments)` iff
it is erasable in `GuardedDerives` and maximal under componentwise inclusion among all
guarded-erasable candidate pairs. -/
theorem maximal_guarded_candidate_iff {V : Type u} {Val : V → Type v}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (I : Intervention V Val) (E₀ : Finset (V × V)) (σ₀ : Finset (Judgment Val)) :
    (IsGuardedErasable I E₀ σ₀ ∧
      ∀ E₁ σ₁, IsGuardedErasable I E₁ σ₁ → E₀ ⊆ E₁ → σ₀ ⊆ σ₁ → E₁ = E₀ ∧ σ₁ = σ₀) ↔
      E₀ = I.intervenedEdges ∧ σ₀ = I.counterfactualJudgments := by
  have herasable_iff : ∀ E σ, IsGuardedErasable I E σ ↔
      E ⊆ I.intervenedEdges ∧ σ ⊆ I.counterfactualJudgments := by
    intro E σ
    rw [IsGuardedErasable, guardedDerives_empty_iff]
    constructor
    · rintro ⟨E', σ', ⟨rfl, rfl⟩, hE, hσ⟩
      exact ⟨hE, hσ⟩
    · rintro ⟨hE, hσ⟩
      exact ⟨E, σ, ⟨rfl, rfl⟩, hE, hσ⟩
  constructor
  · rintro ⟨h0, hmax⟩
    obtain ⟨hEsub, hσsub⟩ := (herasable_iff E₀ σ₀).mp h0
    have hfull : IsGuardedErasable I I.intervenedEdges I.counterfactualJudgments :=
      (herasable_iff _ _).mpr ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    obtain ⟨hEeq, hσeq⟩ := hmax _ _ hfull hEsub hσsub
    exact ⟨hEeq.symm, hσeq.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨(herasable_iff _ _).mpr ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩, ?_⟩
    intro E₁ σ₁ h1 hEsub hσsub
    obtain ⟨hE1, hσ1⟩ := (herasable_iff E₁ σ₁).mp h1
    exact ⟨Finset.Subset.antisymm hE1 hEsub, Finset.Subset.antisymm hσ1 hσsub⟩

/-! ### Binary-Cut Contraction Semantics (`main.tex:460–475`) -/

/-- Certainty judgment premise `[I.edges, I.dataPoint] I(a : α) |~ v : γ_1` holding with
probability `1` in the counterfactual situation (Section 4, `main.tex:464–474`). -/
def CounterfactualCertaintyJudgment {V : Type u} {Val : V → Type v}
    (I : Intervention V Val) (j : Judgment Val) : Prop :=
  j = ⟨I.var, I.val⟩ ∨ (j ∈ I.dataPoint ∧ ¬ MediateCause (digraphOfEdges I.edges) I.var j.1)

/-- Certainty causal-edge premise holding in the intervened causal graph
(Section 4, `main.tex:474`). -/
def CounterfactualCertaintyEdge {V : Type u} {Val : V → Type v}
    (I : Intervention V Val) (e : V × V) : Prop :=
  e ∈ I.edges ∧ e.2 ≠ I.var

/-- Binary Cut formulation of Section 4 (`main.tex:464–475`), where each erasure step combines a
certainty premise for the counterfactual with a hypersequent premise. -/
inductive BinaryCutDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop)
    (I : Intervention V Val) :
    Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop
  /-- Initial weakening from a ground sequent. -/
  | cWeakening {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      (hbase : Base E σ δ p) :
      BinaryCutDerives Base I E σ δ p
  /-- Binary Cut on a counterfactual judgment holding with probability `1` (`main.tex:465–470`). -/
  | cutJudgment {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      {j : Judgment Val} (hcert : CounterfactualCertaintyJudgment I j)
      (hprev : BinaryCutDerives Base I E (insert j σ) δ p) :
      BinaryCutDerives Base I E σ δ p
  /-- Binary Cut on a causal relation holding in the intervened graph (`main.tex:474`). -/
  | cutEdge {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      {e : V × V} (hcert : CounterfactualCertaintyEdge I e)
      (hprev : BinaryCutDerives Base I (insert e E) σ δ p) :
      BinaryCutDerives Base I E σ δ p

/-- The three rules `I-Cut`, guarded `▷-Cut`, and `v-Cut` are exact contractions of the binary
`Cut` rules (Section 4, `main.tex:460–475`). -/
theorem binaryCutDerives_iff_guardedDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E : Finset (V × V)} {σ : Finset (Judgment Val)}
    {δ : Val t} {p : ENNReal} :
    BinaryCutDerives Base I E σ δ p ↔ GuardedDerives Base I E σ δ p := by
  constructor
  · intro h
    induction h with
    | cWeakening hbase => exact GuardedDerives.cWeakening hbase
    | cutJudgment hcert _ ih =>
      rcases hcert with rfl | ⟨hmem, hnc⟩
      · exact GuardedDerives.iCut ih
      · refine GuardedDerives.varCut hmem ?_ ih
        intro M hM
        exact hnc (exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩)
    | @cutEdge E σ δ p e hcert _ ih =>
      rcases e with ⟨u, v⟩
      exact GuardedDerives.edgeCut hcert.1 hcert.2 ih
  · intro h
    induction h with
    | cWeakening hbase => exact BinaryCutDerives.cWeakening hbase
    | iCut _ ih => exact BinaryCutDerives.cutJudgment (Or.inl rfl) ih
    | edgeCut hmem hne _ ih => exact BinaryCutDerives.cutEdge ⟨hmem, hne⟩ ih
    | varCut hmem hnc _ ih =>
      refine BinaryCutDerives.cutJudgment (Or.inr ⟨hmem, ?_⟩) ih
      rw [← exists_mediateCauseVia_iff_mediateCause]
      rintro ⟨M, hM⟩
      exact hnc M hM

/-! ## Exact Obligation-Tracked Counterfactual Calculus (Sharp Repair of `main.tex:476`) -/

/-- Exact obligation-tracked counterfactual calculus: extends the four rules of Table 1 by
recording the discharged intervened edges (`E_done`), discharged retained factual judgments
(`σ_done`), and whether the intervention assignment `I.var : I.val` has been discharged
(`i_done`), while requiring each Cut rule to consume a genuine element from the remaining
candidate. -/
inductive ExactDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop)
    (I : Intervention V Val) :
    Finset (V × V) → Finset (Judgment Val) →
    Finset (V × V) → Finset (Judgment Val) → Bool →
    Val t → ENNReal → Prop
  /-- Initial `C-Weakening`: pairs candidate `(E, σ)` with empty discharged obligations. -/
  | cWeakening {E : Finset (V × V)} {σ : Finset (Judgment Val)} {δ : Val t} {p : ENNReal}
      (hbase : Base E σ δ p) :
      ExactDerives Base I E σ ∅ ∅ false δ p
  /-- Exact `I-Cut`: consumes `I.var : I.val` from the candidate and marks `i_done := true`. -/
  | iCut {E : Finset (V × V)} {σ : Finset (Judgment Val)}
      {E_done : Finset (V × V)} {σ_done : Finset (Judgment Val)} {i_done : Bool}
      {δ : Val t} {p : ENNReal}
      (hnotmem : ⟨I.var, I.val⟩ ∉ σ)
      (hprev : ExactDerives Base I E (insert ⟨I.var, I.val⟩ σ) E_done σ_done i_done δ p) :
      ExactDerives Base I E σ E_done σ_done true δ p
  /-- Exact `▷-Cut`: consumes `(u, v) ∈ I.edges` with `v ≠ I.var` from the candidate and
      records it in `E_done`. -/
  | edgeCut {E : Finset (V × V)} {σ : Finset (Judgment Val)}
      {E_done : Finset (V × V)} {σ_done : Finset (Judgment Val)} {i_done : Bool}
      {δ : Val t} {p : ENNReal}
      {u v : V} (hmem : (u, v) ∈ I.edges) (hne : v ≠ I.var) (hnotmem : (u, v) ∉ E)
      (hprev : ExactDerives Base I (insert (u, v) E) σ E_done σ_done i_done δ p) :
      ExactDerives Base I E σ (insert (u, v) E_done) σ_done i_done δ p
  /-- Exact `v-Cut`: consumes a non-descendant factual judgment `j ∈ I.dataPoint` from the
      candidate and records it in `σ_done`. -/
  | varCut {E : Finset (V × V)} {σ : Finset (Judgment Val)}
      {E_done : Finset (V × V)} {σ_done : Finset (Judgment Val)} {i_done : Bool}
      {δ : Val t} {p : ENNReal}
      {j : Judgment Val} (hmem : j ∈ I.dataPoint)
      (hnotCause : ∀ M : Set V, ¬ MediateCauseVia (digraphOfEdges I.edges).Adj M I.var j.1)
      (hnotmem : j ∉ σ)
      (hprev : ExactDerives Base I E (insert j σ) E_done σ_done i_done δ p) :
      ExactDerives Base I E σ E_done (insert j σ_done) i_done δ p

/-- Exact counterfactual derivability: the candidate `(E, σ)` is completely erased to `(∅, ∅)`
AND every non-entering factual edge, every non-descendant factual judgment, and the imposed
intervention `I.var : I.val` have all been discharged. -/
def ExactCounterfactualDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    (Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop)
    (I : Intervention V Val) (δ : Val t) (p : ENNReal) : Prop :=
  ExactDerives Base I ∅ ∅ I.intervenedEdges I.retainedJudgments true δ p

/-- Characterization of `ExactCounterfactualDerives`. -/
theorem exactCounterfactualDerives_iff_exactDerives {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {δ : Val t} {p : ENNReal} :
    ExactCounterfactualDerives Base I δ p ↔
      ExactDerives Base I ∅ ∅ I.intervenedEdges I.retainedJudgments true δ p := by
  rfl

/-- Exact invariant of `ExactDerives`: the initial ground-sequent pair `(E₀, σ₀)` is always the
exact union of the remaining candidate and the discharged obligations. -/
theorem exactDerives_invariant {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val}
    {E E_done : Finset (V × V)} {σ σ_done : Finset (Judgment Val)}
    {i_done : Bool} {δ : Val t} {p : ENNReal}
    (h : ExactDerives Base I E σ E_done σ_done i_done δ p) :
    Base (E ∪ E_done)
      (if i_done then insert ⟨I.var, I.val⟩ (σ ∪ σ_done) else σ ∪ σ_done) δ p ∧
    E_done ⊆ I.intervenedEdges ∧
    σ_done ⊆ I.retainedJudgments := by
  induction h with
  | cWeakening hbase =>
    refine ⟨?_, Finset.empty_subset _, Finset.empty_subset _⟩
    simpa only [Finset.union_empty, Bool.false_eq_true, ↓reduceIte] using hbase
  | @iCut E σ E_done σ_done i_done δ p _ _ ih =>
    obtain ⟨hbase, hEsub, hσsub⟩ := ih
    refine ⟨?_, hEsub, hσsub⟩
    cases i_done
    · simpa only [Bool.false_eq_true, ↓reduceIte, Finset.insert_union] using hbase
    · simpa only [↓reduceIte, Finset.insert_union, Finset.insert_idem] using hbase
  | @edgeCut E σ E_done σ_done i_done δ p u v hmem hne _ _ ih =>
    obtain ⟨hbase, hEsub, hσsub⟩ := ih
    refine ⟨?_, ?_, hσsub⟩
    · simpa only [Finset.insert_union, Finset.union_insert] using hbase
    · exact Finset.insert_subset (Intervention.mem_intervenedEdges.mpr ⟨hmem, hne⟩) hEsub
  | @varCut E σ E_done σ_done i_done δ p j hmem hnotCause _ _ ih =>
    obtain ⟨hbase, hEsub, hσsub⟩ := ih
    refine ⟨?_, hEsub, ?_⟩
    · cases i_done
      · simpa only [Bool.false_eq_true, ↓reduceIte, Finset.insert_union,
          Finset.union_insert] using hbase
      · simpa only [↓reduceIte, Finset.insert_union, Finset.union_insert] using hbase
    · refine Finset.insert_subset ?_ hσsub
      rw [Intervention.mem_retainedJudgments]
      refine ⟨hmem, ?_⟩
      rw [← exists_mediateCauseVia_iff_mediateCause]
      rintro ⟨M, hM⟩
      exact hnotCause M hM

/-- Forgetting discharge bookkeeping projects every `ExactDerives` derivation onto
`GuardedDerives` (and hence onto `LiteralDerives`). -/
theorem ExactDerives.toGuarded {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val}
    {E E_done : Finset (V × V)} {σ σ_done : Finset (Judgment Val)}
    {i_done : Bool} {δ : Val t} {p : ENNReal}
    (h : ExactDerives Base I E σ E_done σ_done i_done δ p) :
    GuardedDerives Base I E σ δ p := by
  induction h with
  | cWeakening hbase => exact GuardedDerives.cWeakening hbase
  | iCut _ _ ih => exact GuardedDerives.iCut ih
  | edgeCut hmem hne _ _ ih => exact GuardedDerives.edgeCut hmem hne ih
  | varCut hmem hnc _ _ ih => exact GuardedDerives.varCut hmem hnc ih

private theorem exactDerives_discharge_edges {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {σ σ_done : Finset (Judgment Val)}
    {i_done : Bool} {δ : Val t} {p : ENNReal} :
    ∀ (ΔE E_done : Finset (V × V)), ΔE ⊆ I.intervenedEdges →
      ExactDerives Base I ΔE σ E_done σ_done i_done δ p →
      ExactDerives Base I ∅ σ (ΔE ∪ E_done) σ_done i_done δ p := by
  intro ΔE
  induction ΔE using Finset.induction_on with
  | empty =>
    intro E_done _ h
    simpa only [Finset.empty_union] using h
  | @insert e ΔE' hnotmem ih =>
    intro E_done hsub hder
    have he := Intervention.mem_intervenedEdges.mp (hsub (Finset.mem_insert_self _ _))
    have hstep : ExactDerives Base I ΔE' σ (insert e E_done) σ_done i_done δ p := by
      rcases e with ⟨u, v⟩
      exact ExactDerives.edgeCut he.1 he.2 hnotmem hder
    have hfin := ih (insert e E_done) (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hstep
    simpa only [Finset.insert_union, Finset.union_insert] using hfin

private theorem exactDerives_discharge_judgments {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {E E_done : Finset (V × V)}
    {i_done : Bool} {δ : Val t} {p : ENNReal} :
    ∀ (Δσ σ_done : Finset (Judgment Val)), Δσ ⊆ I.retainedJudgments →
      ExactDerives Base I E Δσ E_done σ_done i_done δ p →
      ExactDerives Base I E ∅ E_done (Δσ ∪ σ_done) i_done δ p := by
  intro Δσ
  induction Δσ using Finset.induction_on with
  | empty =>
    intro σ_done _ h
    simpa only [Finset.empty_union] using h
  | @insert j Δσ' hnotmem ih =>
    intro σ_done hsub hder
    have hj := Intervention.mem_retainedJudgments.mp (hsub (Finset.mem_insert_self _ _))
    have hstep : ExactDerives Base I E Δσ' E_done (insert j σ_done) i_done δ p := by
      refine ExactDerives.varCut hj.1 ?_ hnotmem hder
      intro M hM
      exact hj.2 (exists_mediateCauseVia_iff_mediateCause.mp ⟨M, hM⟩)
    have hfin := ih (insert j σ_done) (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hstep
    simpa only [Finset.insert_union, Finset.union_insert] using hfin

/-- **Exact Soundness and Completeness Theorem (Sharp Repair of `main.tex:448–476`)**:
`ExactCounterfactualDerives Base I δ p` holds **if and only if** the exact counterfactual pair
`(I.intervenedEdges, I.counterfactualJudgments)` satisfies `Base` with conclusion `t : δ_p`. -/
theorem exactCounterfactualDerives_iff {V : Type u} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {Base : Finset (V × V) → Finset (Judgment Val) → Val t → ENNReal → Prop}
    {I : Intervention V Val} {δ : Val t} {p : ENNReal} :
    ExactCounterfactualDerives Base I δ p ↔
      Base I.intervenedEdges I.counterfactualJudgments δ p := by
  constructor
  · intro h
    obtain ⟨hbase, _, _⟩ := exactDerives_invariant h
    simpa only [Finset.empty_union, ↓reduceIte,
      ← Intervention.counterfactualJudgments_eq_insert_retained] using hbase
  · intro hbase
    have h0 : ExactDerives Base I I.intervenedEdges
        (insert ⟨I.var, I.val⟩ I.retainedJudgments) ∅ ∅ false δ p := by
      rw [← Intervention.counterfactualJudgments_eq_insert_retained]
      exact ExactDerives.cWeakening hbase
    have h1 : ExactDerives Base I I.intervenedEdges I.retainedJudgments ∅ ∅ true δ p :=
      ExactDerives.iCut I.self_notMem_retainedJudgments h0
    have h2 : ExactDerives Base I ∅ I.retainedJudgments
        (I.intervenedEdges ∪ ∅) ∅ true δ p :=
      exactDerives_discharge_edges I.intervenedEdges ∅ (Finset.Subset.refl _) h1
    rw [Finset.union_empty] at h2
    have h3 : ExactDerives Base I ∅ ∅ I.intervenedEdges
        (I.retainedJudgments ∪ ∅) true δ p :=
      exactDerives_discharge_judgments I.retainedJudgments ∅ (Finset.Subset.refl _) h2
    rw [Finset.union_empty] at h3
    exact exactCounterfactualDerives_iff_exactDerives.mpr h3

/-- **Exact Classifier Evaluation Theorem**: for any classifier `f`, factual causal graph `G`
represented by finite edge set `E`, factual `DataPoint` `σ`, and protected intervention
`I := ⟨E, σ.judgments, a, α⟩`, `ExactCounterfactualDerives (ClassifierBase f) I δ p` holds iff
`f (σ.counterfactual G.graph a ha α) δ = p`. -/
theorem exactCounterfactualDerives_classifier_iff
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {f : Classifier A X Val t} {G : CausalGraph V} {E : Finset (V × V)}
    (hE : digraphOfEdges E = G.graph)
    {σ : DataPoint A X Val} {a : V} {ha : a ∈ A} {α : Val a}
    {δ : Val t} {p : ENNReal} :
    ExactCounterfactualDerives (ClassifierBase f) ⟨E, σ.judgments, a, α⟩ δ p ↔
      f (σ.counterfactual G.graph a ha α) δ = p := by
  rw [exactCounterfactualDerives_iff]
  have hjudg : (⟨E, σ.judgments, a, α⟩ : Intervention V Val).counterfactualJudgments =
      (σ.counterfactual G.graph a ha α).judgments := by
    rw [DataPoint.counterfactual_judgments, Intervention.counterfactualJudgments, hE]
  rw [hjudg, classifierBase_dataPoint_iff]

/-- Acyclic-base counterpart of `exactCounterfactualDerives_classifier_iff`: because `G` is
acyclic, the intervened edge set `interveneEdges E a` is automatically acyclic as well. -/
theorem exactCounterfactualDerives_acyclicClassifier_iff
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {f : Classifier A X Val t} {G : CausalGraph V} {E : Finset (V × V)}
    (hE : digraphOfEdges E = G.graph)
    {σ : DataPoint A X Val} {a : V} {ha : a ∈ A} {α : Val a}
    {δ : Val t} {p : ENNReal} :
    ExactCounterfactualDerives (AcyclicClassifierBase f) ⟨E, σ.judgments, a, α⟩ δ p ↔
      f (σ.counterfactual G.graph a ha α) δ = p := by
  rw [exactCounterfactualDerives_iff, acyclicClassifierBase_iff]
  have hacyc : Relation.Acyclic
      (digraphOfEdges (⟨E, σ.judgments, a, α⟩ : Intervention V Val).intervenedEdges).Adj := by
    change Relation.Acyclic (digraphOfEdges (interveneEdges E a)).Adj
    rw [digraphOfEdges_interveneEdges, hE, ← CausalGraph.intervene_graph]
    exact (G.intervene a).acyclic
  have hjudg : (⟨E, σ.judgments, a, α⟩ : Intervention V Val).counterfactualJudgments =
      (σ.counterfactual G.graph a ha α).judgments := by
    rw [DataPoint.counterfactual_judgments, Intervention.counterfactualJudgments, hE]
  rw [hjudg, classifierBase_dataPoint_iff]
  exact and_iff_right hacyc

/-- **Exact Counterfactual Fairness Decision Criterion (Section 4, `main.tex:476–478`)**:
comparing the derived counterfactual probability with the factual probability `f σ δ`
characterizes per-value Counterfactual Fairness `IsCounterfactuallyFairAtVal`. -/
theorem exactCounterfactualDerives_cf_iff
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)]
    {f : Classifier A X Val t} {G : CausalGraph V} {E : Finset (V × V)}
    (hE : digraphOfEdges E = G.graph)
    {σ : DataPoint A X Val} {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t} :
    ExactCounterfactualDerives (ClassifierBase f) ⟨E, σ.judgments, a, α⟩ δ (f σ δ) ↔
      IsCounterfactuallyFairAtVal f G σ a ha α δ := by
  rw [exactCounterfactualDerives_classifier_iff (ha := ha) hE, isCounterfactuallyFairAtVal_iff]

/-- **Binary-Target Full CF Decision Criterion**: when `Val t` has cardinality `2` (such as
`Loan ∈ {yes, no}`), deriving the counterfactual sequent for a single target value `δ` with the
factual probability `f σ δ` is equivalent to full distribution-level Counterfactual Fairness
`IsCounterfactuallyFairAt`. -/
theorem exactCounterfactualDerives_binary_cf_iff
    {V : Type u} {A X : Set V} {Val : V → Type v} {t : V}
    [DecidableEq V] [DecidableEq (Judgment Val)] [Fintype (Val t)]
    (hcard : Fintype.card (Val t) = 2)
    {f : Classifier A X Val t} {G : CausalGraph V} {E : Finset (V × V)}
    (hE : digraphOfEdges E = G.graph)
    {σ : DataPoint A X Val} {a : V} {ha : a ∈ A} {α : Val a} {δ : Val t} :
    ExactCounterfactualDerives (ClassifierBase f) ⟨E, σ.judgments, a, α⟩ δ (f σ δ) ↔
      IsCounterfactuallyFairAt f G σ a ha α := by
  rw [exactCounterfactualDerives_cf_iff (ha := ha) hE]
  constructor
  · exact isCounterfactuallyFairAt_of_binary_val hcard
  · intro h
    exact (isCounterfactuallyFairAt_iff_forall_val.mp h) δ

end Papers.arxiv_2507_14655

end
