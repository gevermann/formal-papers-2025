module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Probabilistic
   Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating Bayesian
   Inference, Causal Models, and Game-Theoretic Allocation", arXiv:2512.01723 (v1),
   https://arxiv.org/abs/2512.01723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Statistics.Causal.DSeparation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Causal Models and Counterfactual Identifiability

Formalization of Section 3.4 (Definition 3.5, the Colonial Power example, and Theorem 3.6) and
the corresponding Table 2 Germany/Britain naval-tonnage data from Kublashvili, *Probabilistic
Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating Bayesian Inference,
Causal Models, and Game-Theoretic Allocation*, arXiv:2512.01723 (v1).

## Main declarations

- `Papers.«arxiv-2512.01723».AdditiveNoiseSCM`: additive-noise structural causal model over a
  finite acyclic directed graph (`Digraph V`).
- `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.predict`,
  `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.existsUnique_solution`: unique endogenous solution
  constructed by strong recursion along a topological ordering of the DAG.
- `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.abduct`,
  `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.intervene`,
  `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.counterfactual`,
  `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.counterfactual_identifiable`,
  `Papers.«arxiv-2512.01723».AdditiveNoiseSCM.counterfactual_eq_of_not_mem_descendantSet`:
  Pearl's three-step counterfactual procedure (abduction, intervention, prediction), general
  identifiability, and invariance of non-descendants of the intervened set.
- `Papers.«arxiv-2512.01723».ColonialVar`, `Papers.«arxiv-2512.01723».colonialPowerGraph`,
  `Papers.«arxiv-2512.01723».colonialPowerSCM`, `Papers.«arxiv-2512.01723».germanyObserved`,
  `Papers.«arxiv-2512.01723».colonialPower_counterfactual_identifiability`,
  `Papers.«arxiv-2512.01723».germany_counterfactual_britain_navalTonnage`: the Colonial Power
  SCM and counterfactual identifiability for Germany's naval-tonnage intervention.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2512_01723

section AdditiveNoiseSCM

/-- An additive-noise structural causal model on a finite vertex set `V`: a directed acyclic graph
`graph`, a proof `acyclic` of acyclicity, and a family of structural mechanisms `mechanism` giving
each variable's deterministic dependence on its graph parents before adding exogenous noise. -/
structure AdditiveNoiseSCM (V : Type*) [Fintype V] where
  /-- The causal directed graph over the endogenous variables `V`. -/
  graph : Digraph V
  /-- Acyclicity of the causal graph. -/
  acyclic : graph.IsAcyclic
  /-- For each variable `v`, its structural mechanism as a function of its parents in `graph`. -/
  mechanism : ∀ v : V, (graph.inNeighborSet v → ℝ) → ℝ

variable {V : Type*} [Fintype V]

/-- An assignment `x : V → ℝ` is a solution of the additive-noise structural causal model `M`
under exogenous noise `u : V → ℝ` when every variable satisfies its structural equation
`x v = M.mechanism v (fun w ↦ x w.1) + u v`. -/
def AdditiveNoiseSCM.IsSolution (M : AdditiveNoiseSCM V) (u x : V → ℝ) : Prop :=
  ∀ v : V, x v = M.mechanism v (fun w ↦ x w.1) + u v

/-- Definitional equality for `AdditiveNoiseSCM.IsSolution`. -/
theorem AdditiveNoiseSCM.isSolution_def (M : AdditiveNoiseSCM V) (u x : V → ℝ) :
    M.IsSolution u x = ∀ v : V, x v = M.mechanism v (fun w ↦ x w.1) + u v := by
  rfl

/-- Characterization of `AdditiveNoiseSCM.IsSolution`. -/
@[simp, grind =]
theorem AdditiveNoiseSCM.isSolution_iff {M : AdditiveNoiseSCM V} {u x : V → ℝ} :
    M.IsSolution u x ↔ ∀ v : V, x v = M.mechanism v (fun w ↦ x w.1) + u v := .rfl

/-- Strong recursion along a topological ordering `σ` of `M.graph` evaluating the unique
endogenous solution at rank `k < Fintype.card V`. -/
private noncomputable def predictByOrder
    (M : AdditiveNoiseSCM V) (σ : Fin (Fintype.card V) ≃ V)
    (hσ : M.graph.IsTopologicalOrdering σ) (u : V → ℝ) :
    ∀ k : ℕ, k < Fintype.card V → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih hk ↦
    let v : V := σ ⟨k, hk⟩
    M.mechanism v (fun w ↦
      have hw_lt : (σ.symm w.1).val < k := by
        have hadj : M.graph.Adj w.1 v := Digraph.mem_inNeighborSet_iff.mp w.2
        have hlt : σ.symm w.1 < σ.symm v :=
          (M.acyclic.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hadj
        have hlt' : σ.symm w.1 < ⟨k, hk⟩ := by simpa [v] using hlt
        exact Fin.lt_def.mp hlt'
      ih (σ.symm w.1).val hw_lt (σ.symm w.1).isLt) + u v

private theorem predictByOrder_eq
    (M : AdditiveNoiseSCM V) (σ : Fin (Fintype.card V) ≃ V)
    (hσ : M.graph.IsTopologicalOrdering σ) (u : V → ℝ) (k : ℕ) (hk : k < Fintype.card V) :
    predictByOrder M σ hσ u k hk =
      M.mechanism (σ ⟨k, hk⟩)
        (fun w ↦ predictByOrder M σ hσ u (σ.symm w.1).val (σ.symm w.1).isLt) +
      u (σ ⟨k, hk⟩) := by
  rw [predictByOrder, WellFounded.fix_eq]

/-- Prediction map of an additive-noise structural causal model `M`: given exogenous noise
`u : V → ℝ`, computes the unique endogenous assignment `x : V → ℝ` solving `M` by recursion along
a topological ordering of `M.graph`. -/
noncomputable def AdditiveNoiseSCM.predict (M : AdditiveNoiseSCM V) (u : V → ℝ) (v : V) : ℝ :=
  let h := M.acyclic.exists_isTopologicalOrdering
  predictByOrder M h.choose h.choose_spec u (h.choose.symm v).val (h.choose.symm v).isLt

/-- The predicted assignment `M.predict u` satisfies every structural equation of `M`. -/
theorem AdditiveNoiseSCM.predict_isSolution (M : AdditiveNoiseSCM V) (u : V → ℝ) :
    M.IsSolution u (M.predict u) := by
  rw [AdditiveNoiseSCM.isSolution_iff]
  intro v
  set h := M.acyclic.exists_isTopologicalOrdering
  set σ := h.choose
  set hσ := h.choose_spec
  have hrec := predictByOrder_eq M σ hσ u (σ.symm v).val (σ.symm v).isLt
  have hσv : σ ⟨(σ.symm v).val, (σ.symm v).isLt⟩ = v := by
    change σ (σ.symm v) = v
    exact σ.apply_symm_apply v
  change predictByOrder M σ hσ u (σ.symm v).val (σ.symm v).isLt =
    M.mechanism v (fun w ↦ predictByOrder M σ hσ u (σ.symm w.1).val (σ.symm w.1).isLt) + u v
  rw [hrec, hσv]

/-- Pointwise structural-equation identity satisfied by `M.predict u`. -/
theorem AdditiveNoiseSCM.predict_apply (M : AdditiveNoiseSCM V) (u : V → ℝ) (v : V) :
    M.predict u v = M.mechanism v (fun w ↦ M.predict u w.1) + u v :=
  M.predict_isSolution u v

/-- Any two solutions of `M` under the same exogenous noise `u` are equal. -/
theorem AdditiveNoiseSCM.eq_of_isSolution (M : AdditiveNoiseSCM V) {u x₁ x₂ : V → ℝ}
    (h₁ : M.IsSolution u x₁) (h₂ : M.IsSolution u x₂) : x₁ = x₂ := by
  obtain ⟨σ, hσ⟩ := M.acyclic.exists_isTopologicalOrdering
  have hrank : ∀ k : ℕ, ∀ hk : k < Fintype.card V, x₁ (σ ⟨k, hk⟩) = x₂ (σ ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      set v := σ ⟨k, hk⟩
      rw [h₁ v, h₂ v]
      congr 1
      apply congrArg (M.mechanism v)
      funext w
      have hadj : M.graph.Adj w.1 v := Digraph.mem_inNeighborSet_iff.mp w.2
      have hlt : (σ.symm w.1).val < k := by
        have hlt0 : σ.symm w.1 < σ.symm v :=
          (M.acyclic.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hadj
        have hlt1 : σ.symm w.1 < ⟨k, hk⟩ := by simpa [v] using hlt0
        exact Fin.lt_def.mp hlt1
      have hstep := ih (σ.symm w.1).val hlt (σ.symm w.1).isLt
      have hσw : σ ⟨(σ.symm w.1).val, (σ.symm w.1).isLt⟩ = w.1 := by
        change σ (σ.symm w.1) = w.1
        exact σ.apply_symm_apply w.1
      simpa [hσw] using hstep
  funext v
  have hσv : σ ⟨(σ.symm v).val, (σ.symm v).isLt⟩ = v := by
    change σ (σ.symm v) = v
    exact σ.apply_symm_apply v
  simpa [hσv] using hrank (σ.symm v).val (σ.symm v).isLt

/-- Every solution of `M` under exogenous noise `u` coincides with `M.predict u`. -/
theorem AdditiveNoiseSCM.eq_predict_of_isSolution (M : AdditiveNoiseSCM V) {u x : V → ℝ}
    (hx : M.IsSolution u x) : x = M.predict u :=
  M.eq_of_isSolution hx (M.predict_isSolution u)

/-- `x` solves `M` under exogenous noise `u` if and only if `x = M.predict u`. -/
theorem AdditiveNoiseSCM.isSolution_iff_eq_predict (M : AdditiveNoiseSCM V) {u x : V → ℝ} :
    M.IsSolution u x ↔ x = M.predict u :=
  ⟨M.eq_predict_of_isSolution, fun h ↦ h ▸ M.predict_isSolution u⟩

/-- Every additive-noise structural causal model admits a unique endogenous solution for any
exogenous noise assignment `u`. -/
theorem AdditiveNoiseSCM.existsUnique_solution (M : AdditiveNoiseSCM V) (u : V → ℝ) :
    ∃! x : V → ℝ, M.IsSolution u x :=
  ⟨M.predict u, M.predict_isSolution u, fun _ hx ↦ M.eq_predict_of_isSolution hx⟩

/-! ### Pearl's Three-Step Counterfactual Procedure -/

/-- Step 1 (Abduction): infer the unique exogenous noise vector `u` consistent with an observed
endogenous assignment `xObs`. -/
def AdditiveNoiseSCM.abduct (M : AdditiveNoiseSCM V) (xObs : V → ℝ) (v : V) : ℝ :=
  xObs v - M.mechanism v (fun w ↦ xObs w.1)

/-- Definitional equality for `AdditiveNoiseSCM.abduct`. -/
theorem AdditiveNoiseSCM.abduct_def (M : AdditiveNoiseSCM V) (xObs : V → ℝ) :
    M.abduct xObs = fun v ↦ xObs v - M.mechanism v (fun w ↦ xObs w.1) := by
  rfl

/-- Pointwise evaluation of `AdditiveNoiseSCM.abduct`. -/
@[simp]
theorem AdditiveNoiseSCM.abduct_apply (M : AdditiveNoiseSCM V) (xObs : V → ℝ) (v : V) :
    M.abduct xObs v = xObs v - M.mechanism v (fun w ↦ xObs w.1) := by
  rfl

/-- The abducted exogenous noise `M.abduct xObs` reproduces `xObs` as a solution of `M`. -/
theorem AdditiveNoiseSCM.abduct_isSolution (M : AdditiveNoiseSCM V) (xObs : V → ℝ) :
    M.IsSolution (M.abduct xObs) xObs := by
  intro v
  rw [AdditiveNoiseSCM.abduct_apply]
  ring

/-- `xObs` solves `M` under noise `u` if and only if `u = M.abduct xObs`. -/
theorem AdditiveNoiseSCM.isSolution_iff_eq_abduct (M : AdditiveNoiseSCM V) {u xObs : V → ℝ} :
    M.IsSolution u xObs ↔ u = M.abduct xObs := by
  constructor
  · intro h
    funext v
    have hv := h v
    rw [AdditiveNoiseSCM.abduct_apply]
    linarith
  · rintro rfl
    exact M.abduct_isSolution xObs

/-- There is a unique exogenous noise vector `u` consistent with any observed endogenous
assignment `xObs`. -/
theorem AdditiveNoiseSCM.existsUnique_abduct (M : AdditiveNoiseSCM V) (xObs : V → ℝ) :
    ∃! u : V → ℝ, M.IsSolution u xObs :=
  ⟨M.abduct xObs, M.abduct_isSolution xObs, fun _ h ↦ M.isSolution_iff_eq_abduct.mp h⟩

/-- Predicting from abducted exogenous noise recovers the observed assignment. -/
@[simp]
theorem AdditiveNoiseSCM.predict_abduct (M : AdditiveNoiseSCM V) (xObs : V → ℝ) :
    M.predict (M.abduct xObs) = xObs :=
  (M.eq_predict_of_isSolution (M.abduct_isSolution xObs)).symm

/-- Abducting from the predicted assignment recovers the exogenous noise. -/
@[simp]
theorem AdditiveNoiseSCM.abduct_predict (M : AdditiveNoiseSCM V) (u : V → ℝ) :
    M.abduct (M.predict u) = u :=
  (M.isSolution_iff_eq_abduct.mp (M.predict_isSolution u)).symm

/-- Step 2 (Intervention `do(S = c)`): mutilate the causal graph by deleting all incoming edges to
vertices in `S` and replace the structural mechanisms on `S` with the constant assignments `c`. -/
def AdditiveNoiseSCM.intervene (M : AdditiveNoiseSCM V) (S : Set V) [DecidablePred (· ∈ S)]
    (c : V → ℝ) : AdditiveNoiseSCM V where
  graph := M.graph.deleteInEdges S
  acyclic := M.acyclic.deleteInEdges S
  mechanism v pa :=
    if hv : v ∈ S then c v
    else
      M.mechanism v (fun w ↦
        pa ⟨w.1, Digraph.mem_inNeighborSet_iff.mpr
          ((Digraph.deleteInEdges_adj M.graph S w.1 v).mpr
            ⟨hv, Digraph.mem_inNeighborSet_iff.mp w.2⟩)⟩)

/-- The causal graph of an intervened SCM is `M.graph.deleteInEdges S`. -/
@[simp]
theorem AdditiveNoiseSCM.intervene_graph (M : AdditiveNoiseSCM V) (S : Set V)
    [DecidablePred (· ∈ S)] (c : V → ℝ) :
    (M.intervene S c).graph = M.graph.deleteInEdges S := by
  rfl

/-- On an intervened vertex `v ∈ S`, the mutilated mechanism evaluates to the intervention value
`c v`. -/
theorem AdditiveNoiseSCM.intervene_mechanism_of_mem (M : AdditiveNoiseSCM V) (S : Set V)
    [DecidablePred (· ∈ S)] (c x : V → ℝ) {v : V} (hv : v ∈ S) :
    (M.intervene S c).mechanism v (fun w ↦ x w.1) = c v := by
  change (if h : v ∈ S then c v else _) = c v
  split_ifs
  rfl

/-- On a non-intervened vertex `v ∉ S`, the mutilated mechanism agrees with `M.mechanism v`. -/
theorem AdditiveNoiseSCM.intervene_mechanism_of_not_mem (M : AdditiveNoiseSCM V) (S : Set V)
    [DecidablePred (· ∈ S)] (c x : V → ℝ) {v : V} (hv : v ∉ S) :
    (M.intervene S c).mechanism v (fun w ↦ x w.1) = M.mechanism v (fun w ↦ x w.1) := by
  change (if h : v ∈ S then c v else M.mechanism v (fun w ↦ x w.1)) = _
  split_ifs
  rfl

/-- An assignment `x : V → ℝ` satisfies the intervened structural equations under `do(S = c)` and
exogenous noise `u` if `x v = c v` for every `v ∈ S` and `x v = M.mechanism v (fun w ↦ x w.1) + u v`
for every `v ∉ S`. -/
def AdditiveNoiseSCM.IsIntervenedSolution (M : AdditiveNoiseSCM V) (S : Set V)
    (c u x : V → ℝ) : Prop :=
  ∀ v : V, (v ∈ S → x v = c v) ∧ (v ∉ S → x v = M.mechanism v (fun w ↦ x w.1) + u v)

/-- Definitional equality for `AdditiveNoiseSCM.IsIntervenedSolution`. -/
theorem AdditiveNoiseSCM.isIntervenedSolution_def (M : AdditiveNoiseSCM V) (S : Set V)
    (c u x : V → ℝ) :
    M.IsIntervenedSolution S c u x =
      ∀ v : V, (v ∈ S → x v = c v) ∧ (v ∉ S → x v = M.mechanism v (fun w ↦ x w.1) + u v) := by
  rfl

/-- Characterization of `AdditiveNoiseSCM.IsIntervenedSolution`. -/
@[simp, grind =]
theorem AdditiveNoiseSCM.isIntervenedSolution_iff {M : AdditiveNoiseSCM V} {S : Set V}
    {c u x : V → ℝ} :
    M.IsIntervenedSolution S c u x ↔
      ∀ v : V, (v ∈ S → x v = c v) ∧ (v ∉ S → x v = M.mechanism v (fun w ↦ x w.1) + u v) := .rfl

/-- An assignment solves the intervened equations for `do(S = c)` under noise `u` if and only if
it solves the mutilated model `M.intervene S c` with noise zeroed on `S`. -/
theorem AdditiveNoiseSCM.isIntervenedSolution_iff_intervene_isSolution
    (M : AdditiveNoiseSCM V) (S : Set V) [DecidablePred (· ∈ S)] (c u x : V → ℝ) :
    M.IsIntervenedSolution S c u x ↔
      (M.intervene S c).IsSolution (fun v ↦ if v ∈ S then 0 else u v) x := by
  rw [AdditiveNoiseSCM.isIntervenedSolution_iff, AdditiveNoiseSCM.isSolution_iff]
  constructor
  · intro h v
    by_cases hv : v ∈ S
    · rw [M.intervene_mechanism_of_mem S c x hv, ite_eq_left_iff.mpr (fun h' ↦ absurd hv h'),
        add_zero]
      exact (h v).1 hv
    · rw [M.intervene_mechanism_of_not_mem S c x hv, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hv)]
      exact (h v).2 hv
  · intro h v
    constructor
    · intro hv
      have h' := h v
      rw [M.intervene_mechanism_of_mem S c x hv, ite_eq_left_iff.mpr (fun h'' ↦ absurd hv h''),
        add_zero] at h'
      exact h'
    · intro hv
      have h' := h v
      rw [M.intervene_mechanism_of_not_mem S c x hv,
        ite_eq_right_iff.mpr (fun h'' ↦ absurd h'' hv)] at h'
      exact h'

/-- Step 3 (Prediction): the counterfactual assignment obtained from observed data `xObs` under
intervention `do(S = c)` by abduction, graph mutilation, and prediction. -/
noncomputable def AdditiveNoiseSCM.counterfactual (M : AdditiveNoiseSCM V) (xObs : V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (c : V → ℝ) : V → ℝ :=
  (M.intervene S c).predict (fun v ↦ if v ∈ S then 0 else M.abduct xObs v)

/-- Definitional equality for `AdditiveNoiseSCM.counterfactual`. -/
theorem AdditiveNoiseSCM.counterfactual_def (M : AdditiveNoiseSCM V) (xObs : V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (c : V → ℝ) :
    M.counterfactual xObs S c =
      (M.intervene S c).predict (fun v ↦ if v ∈ S then 0 else M.abduct xObs v) := by
  rfl

/-- The counterfactual outcome `M.counterfactual xObs S c` solves the intervened equations under
the abducted exogenous noise `M.abduct xObs`. -/
theorem AdditiveNoiseSCM.counterfactual_isIntervenedSolution (M : AdditiveNoiseSCM V)
    (xObs : V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (c : V → ℝ) :
    M.IsIntervenedSolution S c (M.abduct xObs) (M.counterfactual xObs S c) := by
  rw [M.isIntervenedSolution_iff_intervene_isSolution]
  exact (M.intervene S c).predict_isSolution (fun v ↦ if v ∈ S then 0 else M.abduct xObs v)

/-- On every intervened vertex `v ∈ S`, the counterfactual equals the intervention value `c v`. -/
theorem AdditiveNoiseSCM.counterfactual_apply_of_mem (M : AdditiveNoiseSCM V) (xObs : V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (c : V → ℝ) {v : V} (hv : v ∈ S) :
    M.counterfactual xObs S c v = c v :=
  ((M.counterfactual_isIntervenedSolution xObs S c) v).1 hv

/-- On every non-intervened vertex `v ∉ S`, the counterfactual satisfies the original structural
equation with the abducted exogenous noise `M.abduct xObs v`. -/
theorem AdditiveNoiseSCM.counterfactual_apply_of_not_mem (M : AdditiveNoiseSCM V) (xObs : V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (c : V → ℝ) {v : V} (hv : v ∉ S) :
    M.counterfactual xObs S c v =
      M.mechanism v (fun w ↦ M.counterfactual xObs S c w.1) + M.abduct xObs v :=
  ((M.counterfactual_isIntervenedSolution xObs S c) v).2 hv

/-- Characterization of the unique counterfactual outcome consistent with observed data `xObs`
under intervention `do(S = c)`. -/
theorem AdditiveNoiseSCM.exists_isSolution_and_isIntervenedSolution_iff (M : AdditiveNoiseSCM V)
    (xObs : V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (c xCf : V → ℝ) :
    (∃ u : V → ℝ, M.IsSolution u xObs ∧ M.IsIntervenedSolution S c u xCf) ↔
      xCf = M.counterfactual xObs S c := by
  constructor
  · rintro ⟨u, hobs, hint⟩
    have hu : u = M.abduct xObs := M.isSolution_iff_eq_abduct.mp hobs
    subst hu
    rw [M.isIntervenedSolution_iff_intervene_isSolution] at hint
    exact (M.intervene S c).eq_predict_of_isSolution hint
  · rintro rfl
    exact ⟨M.abduct xObs, M.abduct_isSolution xObs,
      M.counterfactual_isIntervenedSolution xObs S c⟩

/-- General counterfactual identifiability for additive-noise structural causal models: for every
observation `xObs` and intervention `do(S = c)`, there is a unique counterfactual assignment
consistent with `xObs` and the intervened structural equations. -/
theorem AdditiveNoiseSCM.counterfactual_identifiable (M : AdditiveNoiseSCM V) (xObs : V → ℝ)
    (S : Set V) (c : V → ℝ) :
    ∃! xCf : V → ℝ, ∃ u : V → ℝ, M.IsSolution u xObs ∧ M.IsIntervenedSolution S c u xCf := by
  classical
  refine ⟨M.counterfactual xObs S c, ?_, ?_⟩
  · exact (M.exists_isSolution_and_isIntervenedSolution_iff xObs S c
      (M.counterfactual xObs S c)).mpr rfl
  · intro xCf hxCf
    exact (M.exists_isSolution_and_isIntervenedSolution_iff xObs S c xCf).mp hxCf

/-- Non-descendant invariance: intervening on `S` leaves every variable outside
`M.graph.descendantSet S` equal to its observed value. -/
theorem AdditiveNoiseSCM.counterfactual_eq_of_not_mem_descendantSet (M : AdditiveNoiseSCM V)
    (xObs : V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (c : V → ℝ) {v : V}
    (hv : v ∉ M.graph.descendantSet S) :
    M.counterfactual xObs S c v = xObs v := by
  obtain ⟨σ, hσ⟩ := M.acyclic.exists_isTopologicalOrdering
  have hrank : ∀ k : ℕ, ∀ hk : k < Fintype.card V,
      σ ⟨k, hk⟩ ∉ M.graph.descendantSet S →
        M.counterfactual xObs S c (σ ⟨k, hk⟩) = xObs (σ ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hnd
      set u := σ ⟨k, hk⟩
      have huS : u ∉ S := fun hu ↦ hnd (Digraph.subset_descendantSet M.graph S hu)
      rw [M.counterfactual_apply_of_not_mem xObs S c huS]
      have hpa : (fun w : M.graph.inNeighborSet u ↦ M.counterfactual xObs S c w.1) =
          (fun w : M.graph.inNeighborSet u ↦ xObs w.1) := by
        funext w
        have hadj : M.graph.Adj w.1 u := Digraph.mem_inNeighborSet_iff.mp w.2
        have hlt : (σ.symm w.1).val < k := by
          have hlt0 : σ.symm w.1 < σ.symm u :=
            (M.acyclic.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hadj
          have hlt1 : σ.symm w.1 < ⟨k, hk⟩ := by simpa [u] using hlt0
          exact Fin.lt_def.mp hlt1
        have hwnd : w.1 ∉ M.graph.descendantSet S := by
          intro hwmem
          rw [Digraph.mem_descendantSet_iff] at hwmem
          obtain ⟨s, hsS, hreach⟩ := hwmem
          exact hnd (Digraph.mem_descendantSet_iff.mpr ⟨s, hsS, hreach.tail hadj⟩)
        have hσw : σ ⟨(σ.symm w.1).val, (σ.symm w.1).isLt⟩ = w.1 := by
          change σ (σ.symm w.1) = w.1
          exact σ.apply_symm_apply w.1
        have hstep := ih (σ.symm w.1).val hlt (σ.symm w.1).isLt (by simpa [hσw] using hwnd)
        simpa [hσw] using hstep
      rw [hpa, AdditiveNoiseSCM.abduct_apply]
      ring
  have hσv : σ ⟨(σ.symm v).val, (σ.symm v).isLt⟩ = v := by
    change σ (σ.symm v) = v
    exact σ.apply_symm_apply v
  simpa [hσv] using hrank (σ.symm v).val (σ.symm v).isLt (by simpa [hσv] using hv)

/-- An empty intervention leaves the observed assignment completely unchanged. -/
theorem AdditiveNoiseSCM.counterfactual_empty (M : AdditiveNoiseSCM V) (xObs c : V → ℝ) :
    M.counterfactual xObs ∅ c = xObs := by
  funext v
  apply M.counterfactual_eq_of_not_mem_descendantSet xObs ∅ c
  rw [Digraph.descendantSet_empty]
  exact Set.notMem_empty v

end AdditiveNoiseSCM

/-! ### Colonial Power Structural Causal Model and Theorem 3.6 -/

section ColonialPower

/-- The eight variables of the Colonial Power structural causal model: the seven historical
indicators together with the aggregate power index. -/
inductive ColonialVar : Type
  | population
  | coalProduction
  | gdp
  | infrastructure
  | techLevel
  | industrialCapacity
  | navalTonnage
  | powerIndex
  deriving DecidableEq, Repr

/-- Explicit bijection between `ColonialVar` and `Fin 8` ordered topologically with respect to
`colonialPowerGraph`. -/
def colonialVarEquivFin : ColonialVar ≃ Fin 8 where
  toFun
    | .population => 0
    | .coalProduction => 1
    | .gdp => 2
    | .infrastructure => 3
    | .techLevel => 4
    | .industrialCapacity => 5
    | .navalTonnage => 6
    | .powerIndex => 7
  invFun
    | 0 => .population
    | 1 => .coalProduction
    | 2 => .gdp
    | 3 => .infrastructure
    | 4 => .techLevel
    | 5 => .industrialCapacity
    | 6 => .navalTonnage
    | 7 => .powerIndex
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `ColonialVar` transported from `Fin 8`. -/
instance instFintypeColonialVar : Fintype ColonialVar :=
  Fintype.ofEquiv (Fin 8) colonialVarEquivFin.symm

/-- Causal directed graph for the Colonial Power structural causal model:
`coalProduction`, `techLevel` → `industrialCapacity`;
`industrialCapacity`, `gdp` → `navalTonnage`;
and every indicator variable → `powerIndex`. -/
def colonialPowerGraph : Digraph ColonialVar where
  Adj u v :=
    (u = .coalProduction ∧ v = .industrialCapacity) ∨
    (u = .techLevel ∧ v = .industrialCapacity) ∨
    (u = .industrialCapacity ∧ v = .navalTonnage) ∨
    (u = .gdp ∧ v = .navalTonnage) ∨
    (u ≠ .powerIndex ∧ v = .powerIndex)

/-- Adjacency characterization for `colonialPowerGraph`. -/
@[simp]
theorem colonialPowerGraph_adj (u v : ColonialVar) :
    colonialPowerGraph.Adj u v ↔
      (u = .coalProduction ∧ v = .industrialCapacity) ∨
      (u = .techLevel ∧ v = .industrialCapacity) ∨
      (u = .industrialCapacity ∧ v = .navalTonnage) ∨
      (u = .gdp ∧ v = .navalTonnage) ∨
      (u ≠ .powerIndex ∧ v = .powerIndex) := .rfl

/-- `colonialPowerGraph` is a directed acyclic graph, witnessed by `colonialVarEquivFin`. -/
theorem isAcyclic_colonialPowerGraph : colonialPowerGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  have hcard : Fintype.card ColonialVar = 8 :=
    (Fintype.card_congr colonialVarEquivFin).trans (Fintype.card_fin 8)
  refine ⟨colonialVarEquivFin.trans (finCongr hcard.symm), ?_⟩
  intro u v huv
  cases u <;> cases v <;> simp [colonialPowerGraph_adj, colonialVarEquivFin] at huv ⊢

private theorem coalProduction_mem_inNeighbor_industrialCapacity :
    ColonialVar.coalProduction ∈ colonialPowerGraph.inNeighborSet .industrialCapacity := by
  rw [Digraph.mem_inNeighborSet_iff, colonialPowerGraph_adj]
  exact Or.inl ⟨rfl, rfl⟩

private theorem techLevel_mem_inNeighbor_industrialCapacity :
    ColonialVar.techLevel ∈ colonialPowerGraph.inNeighborSet .industrialCapacity := by
  rw [Digraph.mem_inNeighborSet_iff, colonialPowerGraph_adj]
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private theorem industrialCapacity_mem_inNeighbor_navalTonnage :
    ColonialVar.industrialCapacity ∈ colonialPowerGraph.inNeighborSet .navalTonnage := by
  rw [Digraph.mem_inNeighborSet_iff, colonialPowerGraph_adj]
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem gdp_mem_inNeighbor_navalTonnage :
    ColonialVar.gdp ∈ colonialPowerGraph.inNeighborSet .navalTonnage := by
  rw [Digraph.mem_inNeighborSet_iff, colonialPowerGraph_adj]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private theorem mem_inNeighbor_powerIndex_of_ne {v : ColonialVar} (hv : v ≠ .powerIndex) :
    v ∈ colonialPowerGraph.inNeighborSet .powerIndex := by
  rw [Digraph.mem_inNeighborSet_iff, colonialPowerGraph_adj]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, rfl⟩)))

/-- The Colonial Power additive-noise structural causal model parameterized by feature weights
`w : ColonialVar → ℝ`, implementing the structural equations
- `industrialCapacity = 0.5 * coalProduction + 0.3 * techLevel + U_ind`,
- `navalTonnage = 0.4 * industrialCapacity + 0.2 * gdp + U_naval`,
- `powerIndex = ∑_{v ≠ powerIndex} w v * x v + U_power`. -/
noncomputable def colonialPowerSCM (w : ColonialVar → ℝ) : AdditiveNoiseSCM ColonialVar where
  graph := colonialPowerGraph
  acyclic := isAcyclic_colonialPowerGraph
  mechanism
    | .population, _ => 0
    | .coalProduction, _ => 0
    | .gdp, _ => 0
    | .infrastructure, _ => 0
    | .techLevel, _ => 0
    | .industrialCapacity, pa =>
        (1 / 2 : ℝ) * pa ⟨.coalProduction, coalProduction_mem_inNeighbor_industrialCapacity⟩ +
        (3 / 10 : ℝ) * pa ⟨.techLevel, techLevel_mem_inNeighbor_industrialCapacity⟩
    | .navalTonnage, pa =>
        (2 / 5 : ℝ) * pa ⟨.industrialCapacity, industrialCapacity_mem_inNeighbor_navalTonnage⟩ +
        (1 / 5 : ℝ) * pa ⟨.gdp, gdp_mem_inNeighbor_navalTonnage⟩
    | .powerIndex, pa =>
        ∑ v : ColonialVar,
          if hv : v ≠ .powerIndex then w v * pa ⟨v, mem_inNeighbor_powerIndex_of_ne hv⟩ else 0

/-- The causal graph of `colonialPowerSCM w` is `colonialPowerGraph`. -/
@[simp]
theorem colonialPowerSCM_graph (w : ColonialVar → ℝ) :
    (colonialPowerSCM w).graph = colonialPowerGraph := by
  rfl

/-- Structural mechanism of `colonialPowerSCM w` at `industrialCapacity`. -/
theorem colonialPowerSCM_mechanism_industrialCapacity (w : ColonialVar → ℝ) (x : ColonialVar → ℝ) :
    (colonialPowerSCM w).mechanism .industrialCapacity (fun u ↦ x u.1) =
      0.5 * x .coalProduction + 0.3 * x .techLevel := by
  change (1 / 2 : ℝ) * x .coalProduction + (3 / 10 : ℝ) * x .techLevel = _
  norm_num

/-- Structural mechanism of `colonialPowerSCM w` at `navalTonnage`. -/
theorem colonialPowerSCM_mechanism_navalTonnage (w : ColonialVar → ℝ) (x : ColonialVar → ℝ) :
    (colonialPowerSCM w).mechanism .navalTonnage (fun u ↦ x u.1) =
      0.4 * x .industrialCapacity + 0.2 * x .gdp := by
  change (2 / 5 : ℝ) * x .industrialCapacity + (1 / 5 : ℝ) * x .gdp = _
  norm_num

/-- Structural mechanism of `colonialPowerSCM w` at `powerIndex`. -/
theorem colonialPowerSCM_mechanism_powerIndex (w : ColonialVar → ℝ) (x : ColonialVar → ℝ) :
    (colonialPowerSCM w).mechanism .powerIndex (fun u ↦ x u.1) =
      ∑ v : ColonialVar, if v ≠ .powerIndex then w v * x v else 0 := by
  change (∑ v : ColonialVar, if hv : v ≠ .powerIndex then w v * x v else 0) = _
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ≠ .powerIndex
  · simp [hv]
  · simp [hv]

/-- The only vertices reachable from `navalTonnage` in `colonialPowerGraph` are `navalTonnage`
and `powerIndex`. -/
theorem mem_descendantSet_navalTonnage_iff {v : ColonialVar} :
    v ∈ colonialPowerGraph.descendantSet {.navalTonnage} ↔
      v = .navalTonnage ∨ v = .powerIndex := by
  rw [Digraph.mem_descendantSet_iff]
  constructor
  · rintro ⟨s, hs, hreach⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    induction hreach with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      rw [colonialPowerGraph_adj] at hadj
      rcases ih with rfl | rfl
      · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inr h
      · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd rfl h
  · rintro (rfl | rfl)
    · exact ⟨.navalTonnage, Set.mem_singleton _, Relation.ReflTransGen.refl⟩
    · refine ⟨.navalTonnage, Set.mem_singleton _, Relation.ReflTransGen.single ?_⟩
      simp [colonialPowerGraph_adj]

/-- Every non-`navalTonnage`, non-`powerIndex` indicator is outside the descendant set of
`{.navalTonnage}`. -/
theorem not_mem_descendantSet_navalTonnage {v : ColonialVar} (hn : v ≠ .navalTonnage)
    (hp : v ≠ .powerIndex) :
    v ∉ colonialPowerGraph.descendantSet {.navalTonnage} := by
  rw [mem_descendantSet_navalTonnage_iff]
  exact not_or.mpr ⟨hn, hp⟩

/-- Germany's observed historical indicators (circa 1890) paired with an observed power
index `powerIdx`. -/
def germanyObserved (powerIdx : ℝ) : ColonialVar → ℝ
  | .population => 56.3
  | .coalProduction => 88
  | .gdp => 180
  | .infrastructure => 30
  | .techLevel => 90
  | .industrialCapacity => 85
  | .navalTonnage => 290
  | .powerIndex => powerIdx

/-- Britain's observed naval tonnage (980 kt). -/
def britainNavalTonnage : ℝ := 980

/-- Numerical value of `britainNavalTonnage`. -/
@[simp]
theorem britainNavalTonnage_eq : britainNavalTonnage = 980 := by
  rfl

/-- Germany's observed population indicator (56.3 million). -/
@[simp]
theorem germanyObserved_population (p₀ : ℝ) : germanyObserved p₀ .population = 56.3 := by
  rfl

/-- Germany's observed coal production indicator (88 Mt). -/
@[simp]
theorem germanyObserved_coalProduction (p₀ : ℝ) :
    germanyObserved p₀ .coalProduction = 88 := by
  rfl

/-- Germany's observed GDP indicator (180). -/
@[simp]
theorem germanyObserved_gdp (p₀ : ℝ) : germanyObserved p₀ .gdp = 180 := by
  rfl

/-- Germany's observed infrastructure indicator (30). -/
@[simp]
theorem germanyObserved_infrastructure (p₀ : ℝ) :
    germanyObserved p₀ .infrastructure = 30 := by
  rfl

/-- Germany's observed technology level indicator (90). -/
@[simp]
theorem germanyObserved_techLevel (p₀ : ℝ) : germanyObserved p₀ .techLevel = 90 := by
  rfl

/-- Germany's observed industrial capacity indicator (85). -/
@[simp]
theorem germanyObserved_industrialCapacity (p₀ : ℝ) :
    germanyObserved p₀ .industrialCapacity = 85 := by
  rfl

/-- Germany's observed naval tonnage indicator (290 kt). -/
@[simp]
theorem germanyObserved_navalTonnage (p₀ : ℝ) :
    germanyObserved p₀ .navalTonnage = 290 := by
  rfl

/-- Germany's observed power index indicator `p₀`. -/
@[simp]
theorem germanyObserved_powerIndex (p₀ : ℝ) : germanyObserved p₀ .powerIndex = p₀ := by
  rfl

/-- Closed-form counterfactual power index under the Colonial Power SCM after intervening
`do(navalTonnage = targetNaval)`. -/
theorem colonialPower_counterfactual_powerIndex (w xObs : ColonialVar → ℝ) (targetNaval : ℝ) :
    (colonialPowerSCM w).counterfactual xObs {.navalTonnage} (fun _ ↦ targetNaval) .powerIndex =
      xObs .powerIndex + w .navalTonnage * (targetNaval - xObs .navalTonnage) := by
  set M := colonialPowerSCM w
  set S : Set ColonialVar := {.navalTonnage}
  set c : ColonialVar → ℝ := fun _ ↦ targetNaval
  set xCf := M.counterfactual xObs S c
  have hpNotMem : ColonialVar.powerIndex ∉ S := by simp [S]
  have hEq := M.counterfactual_apply_of_not_mem xObs S c hpNotMem
  rw [AdditiveNoiseSCM.abduct_apply] at hEq
  change xCf .powerIndex =
    (colonialPowerSCM w).mechanism .powerIndex (fun u ↦ xCf u.1) +
      (xObs .powerIndex - (colonialPowerSCM w).mechanism .powerIndex (fun u ↦ xObs u.1)) at hEq
  rw [colonialPowerSCM_mechanism_powerIndex, colonialPowerSCM_mechanism_powerIndex] at hEq
  have hdiff :
      (∑ v : ColonialVar, if v ≠ .powerIndex then w v * xCf v else 0) -
        (∑ v : ColonialVar, if v ≠ .powerIndex then w v * xObs v else 0) =
        w .navalTonnage * (targetNaval - xObs .navalTonnage) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ColonialVar.navalTonnage]
    · have hnaval : xCf .navalTonnage = targetNaval :=
        M.counterfactual_apply_of_mem xObs S c (Set.mem_singleton _)
      simp [hnaval]
      ring
    · intro v _ hvn
      by_cases hvp : v = .powerIndex
      · simp [hvp]
      · have hinv : xCf v = xObs v :=
          M.counterfactual_eq_of_not_mem_descendantSet xObs S c
            (not_mem_descendantSet_navalTonnage hvn hvp)
        simp [hvp, hinv]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  linarith

/-- Counterfactual identifiability for the Colonial Power SCM: for any feature weights `w`,
observed assignment `xObs`, and target naval tonnage `targetNaval`, the counterfactual query under
`do(navalTonnage = targetNaval)` is uniquely identifiable, shifts `powerIndex` by
`w .navalTonnage * (targetNaval - xObs .navalTonnage)`, sets `navalTonnage` to `targetNaval`, and
leaves every non-descendant indicator invariant. -/
theorem colonialPower_counterfactual_identifiability (w xObs : ColonialVar → ℝ)
    (targetNaval : ℝ) :
    (∃! xCf : ColonialVar → ℝ, ∃ u : ColonialVar → ℝ,
        (colonialPowerSCM w).IsSolution u xObs ∧
        (colonialPowerSCM w).IsIntervenedSolution {.navalTonnage} (fun _ ↦ targetNaval) u xCf) ∧
      let xCf := (colonialPowerSCM w).counterfactual xObs {.navalTonnage} (fun _ ↦ targetNaval)
      xCf .powerIndex = xObs .powerIndex + w .navalTonnage * (targetNaval - xObs .navalTonnage) ∧
      xCf .navalTonnage = targetNaval ∧
      xCf .industrialCapacity = xObs .industrialCapacity ∧
      xCf .coalProduction = xObs .coalProduction ∧
      xCf .gdp = xObs .gdp ∧
      xCf .techLevel = xObs .techLevel ∧
      xCf .population = xObs .population ∧
      xCf .infrastructure = xObs .infrastructure := by
  set M := colonialPowerSCM w
  set S : Set ColonialVar := {.navalTonnage}
  set c : ColonialVar → ℝ := fun _ ↦ targetNaval
  refine ⟨M.counterfactual_identifiable xObs S c, ?_⟩
  refine ⟨colonialPower_counterfactual_powerIndex w xObs targetNaval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact M.counterfactual_apply_of_mem xObs S c (Set.mem_singleton _)
  · exact M.counterfactual_eq_of_not_mem_descendantSet xObs S c
      (not_mem_descendantSet_navalTonnage (by decide) (by decide))
  · exact M.counterfactual_eq_of_not_mem_descendantSet xObs S c
      (not_mem_descendantSet_navalTonnage (by decide) (by decide))
  · exact M.counterfactual_eq_of_not_mem_descendantSet xObs S c
      (not_mem_descendantSet_navalTonnage (by decide) (by decide))
  · exact M.counterfactual_eq_of_not_mem_descendantSet xObs S c
      (not_mem_descendantSet_navalTonnage (by decide) (by decide))
  · exact M.counterfactual_eq_of_not_mem_descendantSet xObs S c
      (not_mem_descendantSet_navalTonnage (by decide) (by decide))
  · exact M.counterfactual_eq_of_not_mem_descendantSet xObs S c
      (not_mem_descendantSet_navalTonnage (by decide) (by decide))

/-- Specialization of counterfactual identifiability to Germany's circa-1890 historical indicators
under the intervention `do(navalTonnage = 980)` (Britain's naval tonnage): the counterfactual power
index is identifiably `p₀ + 690 * w .navalTonnage`. -/
theorem germany_counterfactual_britain_navalTonnage (w : ColonialVar → ℝ) (p₀ : ℝ) :
    (colonialPowerSCM w).counterfactual (germanyObserved p₀) {.navalTonnage}
      (fun _ ↦ britainNavalTonnage) .powerIndex = p₀ + 690 * w .navalTonnage := by
  rw [colonialPower_counterfactual_powerIndex, germanyObserved_powerIndex,
    germanyObserved_navalTonnage, britainNavalTonnage_eq]
  ring

end ColonialPower

end Papers.arxiv_2512_01723
