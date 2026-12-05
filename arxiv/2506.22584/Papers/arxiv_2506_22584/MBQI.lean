module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Dančo, Petra Hozzová, Mikoláš Janota,
   "From MBQI to Enumerative Instantiation and Back", arXiv:2506.22584,
   https://arxiv.org/abs/2506.22584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22584.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries, Algorithm 1 (MBQI with Relevant Domain), and Motivating UFLIA Benchmark

Formalizes Sections 2 and 3 of *From MBQI to Enumerative Instantiation and Back*
(Dančo, Hozzová, Janota, `arXiv:2506.22584`, `main.tex:130-239`).

## Main definitions

* `Papers.arxiv_2506_22584.MBQIOutcome`: termination result (`sat` or `unsat`) of Algorithm 1.
* `Papers.arxiv_2506_22584.MBQITerminateUnsat`, `MBQITerminateSat`, `MBQIAdvanceStep`:
  one-iteration transition predicates for Algorithm 1 (`main.tex:191-218`, `228-229`).
* `Papers.arxiv_2506_22584.MBQITrace`, `MBQIRunResult`: multi-step traces and terminating runs
  of Algorithm 1.
* `Papers.arxiv_2506_22584.ufliaExampleProblem`: the motivating SMT-LIB UFLIA problem
  `∀ x. x > 0 → f(x) = -1000 * f(x - 1) ∧ f(0) = 1 ∧ f(20) < 0` (`main.tex:183-189`).

## Main results

* `satisfiable_of_no_counterexample`, `instantiation_preserves_models`,
  `counterexample_excludes_model`: Section 2 MBQI soundness and progress (`main.tex:154-165`).
* `mbqi_sound_sat`, `mbqi_sound_unsat`: soundness of Algorithm 1 (`main.tex:191-218`).
* `mbqiTrace_models_nodup`: no model is ever revisited across iterations.
* `mbqi_terminates_of_finite_models`: termination and completeness on finite model spaces
  when every domain element is denoted by a ground term (`main.tex:124-125`).
* `not_surjective_countable_to_real`: formalization of the uncountability remark for `ℝ`
  (`main.tex:233-238`).
* `ufliaExample_unsat`, `ufliaExample_partial_sat_of_missing`,
  `ufliaExample_partial_unsat_of_subset`, `ufliaExample_mbqi_unsat_trace`: unsatisfiability,
  exact minimality of the chain `1, …, 20`, and a 20-step Algorithm 1 UNSAT trace for the
  motivating UFLIA example (`main.tex:183-189`).
-/

public section

namespace Papers.arxiv_2506_22584

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Section 2: Preliminaries (MBQI Soundness & Progress) -/

/-- If `M ⊨ G` and `¬ φ_j^M` is unsatisfiable for every `φ_j`, then `M` is a model of the full
problem `G ∧ ⋀_j ∀ x̄^j. φ_j` (`main.tex:154-156`). -/
theorem satisfiable_of_no_counterexample {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (P : MBQIProblem L) (hG : M ⊨ P.ground)
    (hNoCex : ∀ q ∈ P.quants, ¬ ∃ v : Fin q.arity → M, q.IsCounterexample M v) :
    M ⊨ P.toSentence := by
  rw [P.realize_toSentence_iff]
  refine ⟨hG, fun q hq v ↦ ?_⟩
  by_contra hnot
  exact hNoCex q hq ⟨v, (q.isCounterexample_iff M v).mpr hnot⟩

/-- Adding any ground instantiation `φ_j[x̄^j ↦ t̄]` of a quantified subformula `q ∈ P.quants`
preserves the exact set of models of `P` (`main.tex:160-165`). -/
theorem instantiation_preserves_models {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (P : MBQIProblem L) {q : QuantifiedFormula L} (hq : q ∈ P.quants)
    (ts : Fin q.arity → L.Term Empty) :
    M ⊨ (P.addInstantiation q ts).toSentence ↔ M ⊨ P.toSentence := by
  simp only [MBQIProblem.realize_toSentence_iff, MBQIProblem.realize_addInstantiation_ground_iff,
    MBQIProblem.addInstantiation_quants]
  constructor
  · rintro ⟨⟨hG, _⟩, hQ⟩
    exact ⟨hG, hQ⟩
  · rintro ⟨hG, hQ⟩
    refine ⟨⟨hG, ?_⟩, hQ⟩
    rw [QuantifiedFormula.realize_instantiate_iff]
    exact hQ q hq (fun i ↦ (ts i).realize Empty.elim)

/-- Adding a batch of ground instantiations of quantified subformulas from `P.quants` preserves
the exact set of models of `P` (`main.tex:205-213`, `228-229`). -/
theorem extendGround_instantiations_preserves_models {L : Language.{u, v}} {M : Type*}
    [L.Structure M] (P : MBQIProblem L) (ψs : List L.Sentence)
    (hψs : ∀ ψ ∈ ψs, ψ.IsQF)
    (hInst : ∀ ψ ∈ ψs, ∃ q ∈ P.quants, ∃ ts : Fin q.arity → L.Term Empty,
      ψ = q.instantiate ts) :
    M ⊨ (P.extendGround ψs hψs).toSentence ↔ M ⊨ P.toSentence := by
  simp only [MBQIProblem.realize_toSentence_iff, MBQIProblem.realize_extendGround_iff,
    MBQIProblem.extendGround_quants]
  constructor
  · rintro ⟨⟨hG, _⟩, hQ⟩
    exact ⟨hG, hQ⟩
  · rintro ⟨hG, hQ⟩
    refine ⟨⟨hG, fun ψ hψ ↦ ?_⟩, hQ⟩
    rcases hInst ψ hψ with ⟨q, hq, ts, rfl⟩
    rw [QuantifiedFormula.realize_instantiate_iff]
    exact hQ q hq (fun i ↦ (ts i).realize Empty.elim)

/-- Instantiating with a ground counterexample `t̄` strictly excludes the current model `M`
from the models of the extended ground part (`main.tex:157-165`). -/
theorem counterexample_excludes_model {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (P : MBQIProblem L) (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty)
    (hCex : q.IsGroundCounterexample M ts) :
    ¬ (M ⊨ (P.addInstantiation q ts).ground) := by
  rw [MBQIProblem.realize_addInstantiation_ground_iff]
  rintro ⟨_, hInst⟩
  exact (q.isGroundCounterexample_iff_not_realize M ts).mp hCex hInst

/-! ### Section 3: Algorithm 1 (MBQI with Relevant Domain) -/

/-- Termination outcome of Algorithm 1 (`main.tex:194`, `202`, `215`). -/
inductive MBQIOutcome (L : Language.{u, v}) (D : Type*)
  /-- Terminates returning `satisfiable` together with a witness model `M`. -/
  | sat (M : L.Structure D)
  /-- Terminates returning `unsatisfiable`. -/
  | unsat

/-- Unsatisfiable termination condition of Algorithm 1 (lines 200–203): no admissible theory
model `M ∈ Valid` satisfies the current ground part `G`. -/
def MBQITerminateUnsat {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P : MBQIProblem L) : Prop :=
  ∀ M ∈ Valid, ¬ @Sentence.Realize L D M P.ground

/-- Satisfiable termination condition of Algorithm 1 (lines 200, 204–216): there is an admissible
theory model `M ∈ Valid` of `G` for which no `¬ φ_j^M` is satisfiable. -/
def MBQITerminateSat {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P : MBQIProblem L) (M : L.Structure D) : Prop :=
  M ∈ Valid ∧ @Sentence.Realize L D M P.ground ∧
    ∀ q ∈ P.quants, ¬ ∃ v : Fin q.arity → D, @QuantifiedFormula.IsCounterexample L D M q v

/-- One non-terminating iteration of Algorithm 1 (lines 200–213, 228–229): find a model
`M ∈ Valid` of `G`, collect ground counterexample instantiations for all quantified subformulas
that have a counterexample (at least one exists, so `is-sat` becomes `false`), and conjoin them
into the ground part `G`. -/
def MBQIAdvanceStep {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P : MBQIProblem L) (M : L.Structure D)
    (P' : MBQIProblem L) : Prop :=
  M ∈ Valid ∧ @Sentence.Realize L D M P.ground ∧
    ∃ (ψs : List L.Sentence) (hψs : ∀ ψ ∈ ψs, ψ.IsQF),
      ψs ≠ [] ∧
      (∀ ψ ∈ ψs, ∃ q ∈ P.quants, ∃ ts : Fin q.arity → L.Term Empty,
        ψ = q.instantiate ts ∧ @QuantifiedFormula.IsGroundCounterexample L D M q ts) ∧
      (∀ q ∈ P.quants, (∃ v : Fin q.arity → D, @QuantifiedFormula.IsCounterexample L D M q v) →
        ∃ ts : Fin q.arity → L.Term Empty,
          q.instantiate ts ∈ ψs ∧ @QuantifiedFormula.IsGroundCounterexample L D M q ts) ∧
      P' = P.extendGround ψs hψs

/-- Multi-step execution trace of Algorithm 1 from initial problem `P₀` to current state `P`,
recording the sequence `models` of intermediate models explored so far. -/
inductive MBQITrace {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P₀ : MBQIProblem L) :
    MBQIProblem L → List (L.Structure D) → Prop
  /-- Zero iterations performed. -/
  | nil : MBQITrace Valid P₀ P₀ []
  /-- One advancing iteration exploring model `M` and moving from `P` to `P'`. -/
  | step {P P' : MBQIProblem L} {models : List (L.Structure D)} {M : L.Structure D} :
      MBQITrace Valid P₀ P models →
      MBQIAdvanceStep Valid P M P' →
      MBQITrace Valid P₀ P' (models ++ [M])

/-- Terminating execution of Algorithm 1 on `P₀` producing `outcome`. -/
def MBQIRunResult {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P₀ : MBQIProblem L) :
    MBQIOutcome L D → Prop
  | .sat M => ∃ P models, MBQITrace Valid P₀ P models ∧ MBQITerminateSat Valid P M
  | .unsat => ∃ P models, MBQITrace Valid P₀ P models ∧ MBQITerminateUnsat Valid P

/-- One advancing step strengthens the ground part: any model of `P'.ground` satisfies
`P.ground`. -/
theorem MBQIAdvanceStep.ground_strengthens {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P P' : MBQIProblem L} {M : L.Structure D}
    (hStep : MBQIAdvanceStep Valid P M P') (N : L.Structure D)
    (hN : @Sentence.Realize L D N P'.ground) :
    @Sentence.Realize L D N P.ground := by
  rcases hStep with ⟨_, _, ψs, hψs, _, _, _, rfl⟩
  let _ : L.Structure D := N
  exact ((P.realize_extendGround_iff ψs hψs).mp hN).1

/-- One advancing step excludes the explored model `M` from the new ground part `P'.ground`. -/
theorem MBQIAdvanceStep.excludes_model {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P P' : MBQIProblem L} {M : L.Structure D}
    (hStep : MBQIAdvanceStep Valid P M P') :
    ¬ @Sentence.Realize L D M P'.ground := by
  rcases hStep with ⟨_, _, ψs, hψs, hne, hmem, _, rfl⟩
  let _ : L.Structure D := M
  rw [P.realize_extendGround_iff ψs hψs]
  rintro ⟨_, hall⟩
  obtain ⟨ψ, hψ⟩ := List.exists_mem_of_ne_nil ψs hne
  rcases hmem ψ hψ with ⟨q, _, ts, rfl, hcex⟩
  exact (q.isGroundCounterexample_iff_not_realize D ts).mp hcex (hall _ hψ)

/-- One advancing step preserves the exact set of models of the full problem. -/
theorem MBQIAdvanceStep.preserves_models {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P P' : MBQIProblem L} {M : L.Structure D}
    (hStep : MBQIAdvanceStep Valid P M P') (N : L.Structure D) :
    @Sentence.Realize L D N P'.toSentence ↔ @Sentence.Realize L D N P.toSentence := by
  rcases hStep with ⟨_, _, ψs, hψs, _, hmem, _, rfl⟩
  let _ : L.Structure D := N
  exact extendGround_instantiations_preserves_models P ψs hψs fun ψ hψ ↦ by
    rcases hmem ψ hψ with ⟨q, hq, ts, hEq, _⟩
    exact ⟨q, hq, ts, hEq⟩

/-- Along any Algorithm 1 trace, the current ground part implies the initial ground part `G₀`. -/
theorem mbqiTrace_ground_strengthens {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ P : MBQIProblem L} {models : List (L.Structure D)}
    (hTrace : MBQITrace Valid P₀ P models) (N : L.Structure D)
    (hN : @Sentence.Realize L D N P.ground) :
    @Sentence.Realize L D N P₀.ground := by
  induction hTrace with
  | nil => exact hN
  | step _ hStep ih => exact ih (hStep.ground_strengthens N hN)

/-- Along any Algorithm 1 trace, the full formula `P.toSentence` has the exact same models as
`P₀.toSentence` (`main.tex:160-165`, `210`). -/
theorem mbqiTrace_preserves_models {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ P : MBQIProblem L} {models : List (L.Structure D)}
    (hTrace : MBQITrace Valid P₀ P models) (N : L.Structure D) :
    @Sentence.Realize L D N P.toSentence ↔ @Sentence.Realize L D N P₀.toSentence := by
  induction hTrace with
  | nil => rfl
  | step _ hStep ih => exact (hStep.preserves_models N).trans ih

/-- Every previously explored model `M ∈ models` is excluded from the current ground part
`P.ground`. -/
theorem mbqiTrace_excludes_past_models {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ P : MBQIProblem L} {models : List (L.Structure D)}
    (hTrace : MBQITrace Valid P₀ P models) {M : L.Structure D} (hM : M ∈ models) :
    ¬ @Sentence.Realize L D M P.ground := by
  induction hTrace with
  | nil => cases hM
  | step _ hStep ih =>
    simp only [List.mem_append, List.mem_singleton] at hM
    rcases hM with hOld | rfl
    · exact fun hSat ↦ ih hOld (hStep.ground_strengthens M hSat)
    · exact hStep.excludes_model

/-- Every previously explored model `M ∈ models` belongs to `Valid` and satisfies the initial
ground formula `P₀.ground`. -/
theorem mbqiTrace_models_mem_initial {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ P : MBQIProblem L} {models : List (L.Structure D)}
    (hTrace : MBQITrace Valid P₀ P models) {M : L.Structure D} (hM : M ∈ models) :
    M ∈ Valid ∧ @Sentence.Realize L D M P₀.ground := by
  induction hTrace with
  | nil => cases hM
  | step hPrev hStep ih =>
    simp only [List.mem_append, List.mem_singleton] at hM
    rcases hM with hOld | rfl
    · exact ih hOld
    · exact ⟨hStep.1, mbqiTrace_ground_strengthens hPrev M hStep.2.1⟩

/-- Algorithm 1 never visits the same model twice across iterations: the list of explored models
has no duplicates. -/
theorem mbqiTrace_models_nodup {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ P : MBQIProblem L} {models : List (L.Structure D)}
    (hTrace : MBQITrace Valid P₀ P models) :
    models.Nodup := by
  induction hTrace with
  | nil => exact List.nodup_nil
  | step hPrev hStep ih =>
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun M hM M' hM' hEq ↦ ?_⟩
    simp only [List.mem_singleton] at hM'
    subst hM'
    subst hEq
    exact mbqiTrace_excludes_past_models hPrev hM hStep.2.1

/-- Soundness of Algorithm 1 for `satisfiable` (`main.tex:154-156`, `214-215`): if Algorithm 1
returns `sat M`, then `M ∈ Valid` is a genuine model of `P₀.toSentence`. -/
theorem mbqi_sound_sat {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ : MBQIProblem L} {M : L.Structure D}
    (hRun : MBQIRunResult Valid P₀ (.sat M)) :
    M ∈ Valid ∧ @Sentence.Realize L D M P₀.toSentence := by
  rcases hRun with ⟨P, models, hTrace, hValid, hG, hNoCex⟩
  refine ⟨hValid, (mbqiTrace_preserves_models hTrace M).mp ?_⟩
  let _ : L.Structure D := M
  exact satisfiable_of_no_counterexample P hG hNoCex

/-- Soundness of Algorithm 1 for `unsatisfiable` (`main.tex:201-202`): if Algorithm 1 returns
`unsat`, then no admissible model `M ∈ Valid` satisfies `P₀.toSentence`. -/
theorem mbqi_sound_unsat {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ : MBQIProblem L}
    (hRun : MBQIRunResult Valid P₀ .unsat) :
    ∀ M ∈ Valid, ¬ @Sentence.Realize L D M P₀.toSentence := by
  rcases hRun with ⟨P, models, hTrace, hUnsat⟩
  intro M hM hSat
  have hSatP : @Sentence.Realize L D M P.toSentence :=
    (mbqiTrace_preserves_models hTrace M).mpr hSat
  let _ : L.Structure D := M
  exact hUnsat M hM ((P.realize_toSentence_iff).mp hSatP).1

/-- Any trace of Algorithm 1 has length bounded by the number of admissible models of the
initial ground part `G₀`. -/
theorem mbqiTrace_length_le_ncard {L : Language.{u, v}} {D : Type*}
    {Valid : Set (L.Structure D)} {P₀ P : MBQIProblem L} {models : List (L.Structure D)}
    (hFin : { M ∈ Valid | @Sentence.Realize L D M P₀.ground }.Finite)
    (hTrace : MBQITrace Valid P₀ P models) :
    models.length ≤ { M ∈ Valid | @Sentence.Realize L D M P₀.ground }.ncard := by
  classical
  have hNodup := mbqiTrace_models_nodup hTrace
  have hSub : (models.toFinset : Set (L.Structure D)) ⊆
      { M ∈ Valid | @Sentence.Realize L D M P₀.ground } := by
    intro M hM
    rw [Finset.mem_coe, List.mem_toFinset] at hM
    exact mbqiTrace_models_mem_initial hTrace hM
  calc
    models.length = models.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
    _ = (models.toFinset : Set (L.Structure D)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ { M ∈ Valid | @Sentence.Realize L D M P₀.ground }.ncard :=
      Set.ncard_le_ncard hSub hFin

/-- Helper: given a trace from `P₀` to `P` when the ground-model set is finite and every
domain element has a ground term in every admissible model, either `P` terminates immediately
or can advance one step. -/
private theorem mbqi_step_or_terminate {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P : MBQIProblem L)
    (hDenote : ∀ M ∈ Valid, ∀ d : D, ∃ t : L.Term Empty,
      @Term.realize L D M Empty Empty.elim t = d) :
    MBQITerminateUnsat Valid P ∨
      (∃ M, MBQITerminateSat Valid P M) ∨
      (∃ M P', MBQIAdvanceStep Valid P M P') := by
  classical
  by_cases hHasModel : ∃ M ∈ Valid, @Sentence.Realize L D M P.ground
  · rcases hHasModel with ⟨M, hM, hG⟩
    by_cases hHasCex : ∃ q ∈ P.quants, ∃ v : Fin q.arity → D,
        @QuantifiedFormula.IsCounterexample L D M q v
    · right; right
      let _ : L.Structure D := M
      have hGroundCex : ∀ q : QuantifiedFormula L,
          (∃ v : Fin q.arity → D, q.IsCounterexample D v) →
          ∃ ts : Fin q.arity → L.Term Empty, q.IsGroundCounterexample D ts := by
        intro q ⟨v, hv⟩
        choose ts hts using fun i ↦ hDenote M hM (v i)
        refine ⟨ts, ?_⟩
        rw [q.isGroundCounterexample_iff D]
        have hfun : (fun i ↦ (ts i).realize (M := D) Empty.elim) = v := funext hts
        rwa [hfun]
      let buildInst : QuantifiedFormula L → Option L.Sentence := fun q ↦
        if h : ∃ v : Fin q.arity → D, q.IsCounterexample D v then
          some (q.instantiate (Classical.choose (hGroundCex q h)))
        else none
      let ψs : List L.Sentence := P.quants.filterMap buildInst
      have hψs_spec : ∀ ψ ∈ ψs, ∃ q ∈ P.quants, ∃ ts : Fin q.arity → L.Term Empty,
          ψ = q.instantiate ts ∧ q.IsGroundCounterexample D ts := by
        intro ψ hψ
        rw [List.mem_filterMap] at hψ
        rcases hψ with ⟨q, hq, hEq⟩
        dsimp only [buildInst] at hEq
        split_ifs at hEq with hex
        · cases hEq
          exact ⟨q, hq, _, rfl, Classical.choose_spec (hGroundCex q hex)⟩
      have hψs_qf : ∀ ψ ∈ ψs, ψ.IsQF := by
        intro ψ hψ
        rcases hψs_spec ψ hψ with ⟨q, _, ts, rfl, _⟩
        exact q.instantiate_isQF ts
      have hψs_cov : ∀ q ∈ P.quants,
          (∃ v : Fin q.arity → D, q.IsCounterexample D v) →
          ∃ ts : Fin q.arity → L.Term Empty,
            q.instantiate ts ∈ ψs ∧ q.IsGroundCounterexample D ts := by
        intro q hq hex
        refine ⟨Classical.choose (hGroundCex q hex), ?_, Classical.choose_spec (hGroundCex q hex)⟩
        rw [List.mem_filterMap]
        refine ⟨q, hq, ?_⟩
        simp [buildInst, hex]
      have hψs_ne : ψs ≠ [] := by
        rcases hHasCex with ⟨q, hq, v, hv⟩
        rcases hψs_cov q hq ⟨v, hv⟩ with ⟨ts, hmem, _⟩
        exact List.ne_nil_of_mem hmem
      exact ⟨M, P.extendGround ψs hψs_qf, hM, hG, ψs, hψs_qf, hψs_ne, hψs_spec, hψs_cov, rfl⟩
    · right; left
      push Not at hHasCex
      exact ⟨M, hM, hG, fun q hq ⟨v, hv⟩ ↦ hHasCex q hq v hv⟩
  · left
    push Not at hHasModel
    exact hHasModel

/-- Termination and completeness of Algorithm 1 on finite model spaces (`main.tex:124-125`):
whenever `{ M ∈ Valid | M ⊨ P₀.ground }` is finite and every domain element is denoted by a
ground term, Algorithm 1 terminates with a sound `sat` or `unsat` outcome. -/
theorem mbqi_terminates_of_finite_models {L : Language.{u, v}} {D : Type*}
    (Valid : Set (L.Structure D)) (P₀ : MBQIProblem L)
    (hFin : { M ∈ Valid | @Sentence.Realize L D M P₀.ground }.Finite)
    (hDenote : ∀ M ∈ Valid, ∀ d : D, ∃ t : L.Term Empty,
      @Term.realize L D M Empty Empty.elim t = d) :
    ∃ outcome, MBQIRunResult Valid P₀ outcome := by
  let N := { M ∈ Valid | @Sentence.Realize L D M P₀.ground }.ncard
  suffices h : ∀ k P models, MBQITrace Valid P₀ P models → models.length + k = N →
      ∃ outcome, MBQIRunResult Valid P₀ outcome from
    h N P₀ [] .nil (by simp)
  intro k
  induction k with
  | zero =>
    intro P models hTrace hlen
    rcases mbqi_step_or_terminate Valid P hDenote with hUnsat | ⟨M, hSat⟩ | ⟨M, P', hStep⟩
    · exact ⟨.unsat, P, models, hTrace, hUnsat⟩
    · exact ⟨.sat M, P, models, hTrace, hSat⟩
    · exfalso
      have hNext := MBQITrace.step hTrace hStep
      have hLe := mbqiTrace_length_le_ncard hFin hNext
      rw [List.length_append, List.length_singleton] at hLe
      omega
  | succ k ih =>
    intro P models hTrace hlen
    rcases mbqi_step_or_terminate Valid P hDenote with hUnsat | ⟨M, hSat⟩ | ⟨M, P', hStep⟩
    · exact ⟨.unsat, P, models, hTrace, hUnsat⟩
    · exact ⟨.sat M, P, models, hTrace, hSat⟩
    · exact ih P' (models ++ [M]) (.step hTrace hStep) (by simp; omega)

/-! ### Real Uncountability Remark (`main.tex:233-238`) -/

/-- No countable type of syntactic constant symbols can denote every real number
(`main.tex:236-238`). -/
theorem not_surjective_countable_to_real {C : Type*} [Countable C] (val : C → ℝ) :
    ¬ Function.Surjective val := by
  intro hSurj
  have hCount : (Set.univ : Set ℝ).Countable := by
    have hEq : Set.range val = Set.univ := Set.range_eq_univ.mpr hSurj
    rw [← hEq]
    exact Set.countable_range val
  exact Cardinal.not_countable_real hCount

/-- Over `ℤ`, integer numerals denote every element of the model (`main.tex:234-235`). -/
theorem int_numeral_denotes {UF : ℕ → Type v} {UP : ℕ → Type w}
    (M : ArithUFModel ℤ UF UP) (z : ℤ) :
    M.evalGround id (constTerm (UF := UF) (UP := UP) z) = z :=
  evalGround_const id M z

/-! ### Motivating UFLIA Benchmark Example (`main.tex:183-189`) -/

/-- Uninterpreted function signature for the motivating UFLIA example: a single unary
function symbol `f` (`main.tex:186`). -/
inductive UFLIAExampleFunc : ℕ → Type
  /-- The unary uninterpreted function symbol `f`. -/
  | f : UFLIAExampleFunc 1

/-- Language for the motivating UFLIA example: integer arithmetic plus unary `f`. -/
abbrev ufliaExampleLang : Language :=
  arithUFLanguage ℤ UFLIAExampleFunc (fun _ ↦ Empty)

/-- Ground or open term `f(t)`. -/
def ufliaFApp {α : Type*} (t : ufliaExampleLang.Term α) : ufliaExampleLang.Term α :=
  ufTerm UFLIAExampleFunc.f ![t]

/-- Ground part `f(0) = 1 ∧ f(20) < 0` of the motivating UFLIA example (`main.tex:186`). -/
def ufliaExampleGround : ufliaExampleLang.Sentence :=
  (ufliaFApp (constTerm (0 : ℤ))).equal (constTerm (1 : ℤ)) ⊓
    ltFormula (ufliaFApp (constTerm (20 : ℤ))) (constTerm (0 : ℤ))

/-- Quantifier-freeness of `ufliaExampleGround`. -/
theorem ufliaExampleGround_isQF : ufliaExampleGround.IsQF := by
  unfold ufliaExampleGround
  exact (BoundedFormula.IsQF.of_isAtomic (.equal _ _)).inf (ltFormula_isQF _ _)

/-- Quantified body `x > 0 → f(x) = -1000 * f(x - 1)` (`main.tex:186`). -/
def ufliaExampleBody : ufliaExampleLang.Formula (Fin 1) :=
  (gtFormula (.var 0) (constTerm (0 : ℤ))).imp
    ((ufliaFApp (.var 0)).equal
      (mulTerm₂ (constTerm (-1000 : ℤ)) (ufliaFApp (subTerm (.var 0) (constTerm (1 : ℤ))))))

/-- Quantifier-freeness of `ufliaExampleBody`. -/
theorem ufliaExampleBody_isQF : ufliaExampleBody.IsQF := by
  unfold ufliaExampleBody
  exact (gtFormula_isQF _ _).imp (BoundedFormula.IsQF.of_isAtomic (.equal _ _))

/-- Quantified formula `∀ x. x > 0 → f(x) = -1000 * f(x - 1)`. -/
@[expose]
def ufliaExampleQuant : QuantifiedFormula ufliaExampleLang where
  arity := 1
  body := ufliaExampleBody
  isQF := ufliaExampleBody_isQF

/-- Full motivating UFLIA problem (`main.tex:186`):
`f(0) = 1 ∧ f(20) < 0 ∧ ∀ x. x > 0 → f(x) = -1000 * f(x - 1)`. -/
@[expose]
def ufliaExampleProblem : MBQIProblem ufliaExampleLang where
  ground := ufliaExampleGround
  groundIsQF := ufliaExampleGround_isQF
  quants := [ufliaExampleQuant]

/-- Semantic characterization of `ufliaExampleGround` in an `ArithUFModel`. -/
theorem realize_ufliaExampleGround_iff (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty)) :
    M.RealizeSentence id ufliaExampleGround ↔
      M.funInterp .f ![0] = 1 ∧ M.funInterp .f ![20] < 0 := by
  rw [realizeSentence_iff_realizeFormula]
  unfold ufliaExampleGround ufliaFApp
  simp only [realizeFormula_inf, realizeFormula_equal, realizeFormula_lt, evalTerm_uf,
    evalTerm_const, id_eq]
  have h0 : (fun i : Fin 1 ↦ M.evalTerm id Empty.elim (![constTerm (0 : ℤ)] i)) = ![0] := by
    funext i; fin_cases i; simp
  have h20 : (fun i : Fin 1 ↦ M.evalTerm id Empty.elim (![constTerm (20 : ℤ)] i)) = ![20] := by
    funext i; fin_cases i; simp
  rw [h0, h20]

/-- Semantic characterization of `ufliaExampleBody` at integer `x`. -/
theorem realize_ufliaExampleBody_iff (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty))
    (x : ℤ) :
    M.RealizeFormula id ufliaExampleBody ![x] ↔
      (x > 0 → M.funInterp .f ![x] = -1000 * M.funInterp .f ![x - 1]) := by
  unfold ufliaExampleBody ufliaFApp
  simp only [realizeFormula_imp, realizeFormula_gt, realizeFormula_equal, evalTerm_var,
    evalTerm_const, evalTerm_uf, evalTerm_mul₂, id_eq, Matrix.cons_val_zero]
  have hx : (fun i : Fin 1 ↦ M.evalTerm id ![x] (![Term.var 0] i)) = ![x] := by
    funext i; fin_cases i; simp
  have hx1 : (fun i : Fin 1 ↦
      M.evalTerm id ![x] (![subTerm (Term.var 0) (constTerm (1 : ℤ))] i)) = ![x - 1] := by
    funext i; fin_cases i; simp
  rw [hx, hx1]

/-- Semantic characterization of instantiating `ufliaExampleQuant` at integer numeral `k`. -/
theorem realize_ufliaExampleQuant_instantiate_iff
    (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty)) (k : ℤ) :
    M.RealizeSentence id (ufliaExampleQuant.instantiate ![constTerm k]) ↔
      (k > 0 → M.funInterp .f ![k] = -1000 * M.funInterp .f ![k - 1]) := by
  rw [realizeSentence_iff]
  let _ : ufliaExampleLang.Structure ℤ := M.toStructure id
  have hInst := QuantifiedFormula.realize_instantiate_iff (M := ℤ) ufliaExampleQuant ![constTerm k]
  refine hInst.trans ?_
  have hk : (fun i : Fin 1 ↦
      (![constTerm (UF := UFLIAExampleFunc) (UP := fun _ ↦ Empty) k] i).realize
        (M := ℤ) Empty.elim) = ![k] := by
    funext i; fin_cases i
    change @Term.realize ufliaExampleLang ℤ (M.toStructure id) Empty Empty.elim (constTerm k) = k
    rw [← evalGround_eq]
    exact evalGround_const id M k
  change ufliaExampleBody.Realize
    (fun i : Fin 1 ↦
      (![constTerm (UF := UFLIAExampleFunc) (UP := fun _ ↦ Empty) k] i).realize
        (M := ℤ) Empty.elim) ↔ _
  rw [hk, ← realizeFormula_iff]
  exact realize_ufliaExampleBody_iff M k

/-- From `f(0) = 1` and the recurrence on `1, …, N`, we deduce `f(n) = (-1000)^n` for all
`n ≤ N`. -/
theorem ufliaExample_eval_nat_le (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty))
    (N : ℕ) (h0 : M.funInterp .f ![0] = 1)
    (hrec : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      M.funInterp .f ![(k : ℤ)] = -1000 * M.funInterp .f ![(k : ℤ) - 1]) :
    ∀ n : ℕ, n ≤ N → M.funInterp .f ![(n : ℤ)] = (-1000 : ℤ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa using h0
  | succ m ih =>
    intro hle
    have hstep := hrec (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hle
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [hsub] at hstep
    rw [hstep, ih (Nat.le_of_succ_le hle)]
    ring

/-- The motivating UFLIA example (`main.tex:186`) is unsatisfiable over `ℤ`. -/
theorem ufliaExample_unsat (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty)) :
    ¬ M.RealizeSentence id ufliaExampleProblem.toSentence := by
  rw [realizeProblem_iff]
  rintro ⟨hG, hQ⟩
  change M.RealizeSentence id ufliaExampleGround at hG
  rw [realize_ufliaExampleGround_iff] at hG
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ 20 →
      M.funInterp .f ![(k : ℤ)] = -1000 * M.funInterp .f ![(k : ℤ) - 1] := by
    intro k hk _
    have hinst := hQ ufliaExampleQuant (List.mem_singleton_self _) ![(k : ℤ)]
    change M.RealizeFormula id ufliaExampleBody ![(k : ℤ)] at hinst
    rw [realize_ufliaExampleBody_iff] at hinst
    exact hinst (by positivity)
  have h20 : M.funInterp .f ![20] = (-1000 : ℤ) ^ 20 :=
    ufliaExample_eval_nat_le M 20 hG.1 hrec 20 le_rfl
  have hpos : (0 : ℤ) < (-1000 : ℤ) ^ 20 := by decide
  linarith [hG.2]

/-- Model `g_k` agreeing with `(-1000)^n` up to threshold `k` and flipping sign above `k`. -/
def ufliaSplitModel (k : ℕ) : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty) where
  funInterp
    | .f, xs =>
      if xs 0 ≤ (k : ℤ) then (-1000 : ℤ) ^ (xs 0).toNat
      else -((-1000 : ℤ) ^ (xs 0).toNat)
  relInterp := fun p _ ↦ p.elim

/-- For `k < 20`, `ufliaSplitModel k` satisfies `f(0) = 1`, `f(20) < 0`, and every
instantiation `x > 0 → f(x) = -1000 * f(x - 1)` EXCEPT at `x = k + 1`. -/
theorem ufliaSplitModel_props {k : ℕ} (hk : k < 20) :
    (ufliaSplitModel k).RealizeSentence id ufliaExampleGround ∧
    (∀ x : ℤ, x ≠ (k : ℤ) + 1 →
      (ufliaSplitModel k).RealizeFormula id ufliaExampleBody ![x]) ∧
    ¬ (ufliaSplitModel k).RealizeFormula id ufliaExampleBody ![(k : ℤ) + 1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [realize_ufliaExampleGround_iff]
    refine ⟨?_, ?_⟩
    · simp [ufliaSplitModel]
    · have hnot : ¬ ((20 : ℤ) ≤ (k : ℤ)) := by omega
      simp only [ufliaSplitModel, Matrix.cons_val_zero, hnot, ↓reduceIte]
      have hpos : (0 : ℤ) < (-1000 : ℤ) ^ (20 : ℤ).toNat := by decide
      linarith
  · intro x hne
    rw [realize_ufliaExampleBody_iff]
    intro hxpos
    simp only [ufliaSplitModel, Matrix.cons_val_zero]
    have htoNat : x.toNat = (x - 1).toNat + 1 := by omega
    by_cases hle : x ≤ (k : ℤ)
    · have hle' : x - 1 ≤ (k : ℤ) := by omega
      simp only [hle, hle', ↓reduceIte, htoNat, pow_succ']
    · have hgt' : ¬ (x - 1 ≤ (k : ℤ)) := by omega
      simp only [hle, hgt', ↓reduceIte, htoNat, pow_succ']
      ring
  · rw [realize_ufliaExampleBody_iff]
    intro h
    have hstep := h (by positivity)
    simp only [ufliaSplitModel, Matrix.cons_val_zero] at hstep
    have hnot : ¬ ((k : ℤ) + 1 ≤ (k : ℤ)) := by omega
    have hle : (k : ℤ) + 1 - 1 ≤ (k : ℤ) := by omega
    simp only [hnot, hle, ↓reduceIte] at hstep
    have htoNat1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
    have htoNat0 : ((k : ℤ) + 1 - 1).toNat = k := by omega
    rw [htoNat1, htoNat0, pow_succ'] at hstep
    have hne0 : (-1000 : ℤ) * (-1000 : ℤ) ^ k ≠ 0 :=
      mul_ne_zero (by decide) (pow_ne_zero k (by decide))
    omega

/-- Necessity of every integer `1, …, 20` (`main.tex:188`): if any `j ∈ {1, …, 20}` is omitted
from the set `S` of instantiated values, the ground part plus all instantiations in `S` remains
satisfiable over `ℤ`. -/
theorem ufliaExample_partial_sat_of_missing (S : Set ℤ) {j : ℤ}
    (hj1 : 1 ≤ j) (hj20 : j ≤ 20) (hnot : j ∉ S) :
    ∃ M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty),
      M.RealizeSentence id ufliaExampleGround ∧
      ∀ x ∈ S, M.RealizeSentence id (ufliaExampleQuant.instantiate ![constTerm x]) := by
  let k : ℕ := (j - 1).toNat
  have hk20 : k < 20 := by omega
  have hkj : (k : ℤ) + 1 = j := by omega
  obtain ⟨hG, hAll, _⟩ := ufliaSplitModel_props hk20
  refine ⟨ufliaSplitModel k, hG, fun x hx ↦ ?_⟩
  rw [realize_ufliaExampleQuant_instantiate_iff]
  have hne : x ≠ (k : ℤ) + 1 := by
    intro hEq
    rw [hkj] at hEq
    exact hnot (hEq ▸ hx)
  exact (realize_ufliaExampleBody_iff (ufliaSplitModel k) x).mp (hAll x hne)

/-- Sufficiency of `{1, …, 20}` (`main.tex:188`): once all `j ∈ {1, …, 20}` are instantiated,
the ground part together with those instantiations is unsatisfiable over `ℤ`. -/
theorem ufliaExample_partial_unsat_of_subset (S : Set ℤ)
    (hSub : ∀ j : ℤ, 1 ≤ j → j ≤ 20 → j ∈ S)
    (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty))
    (hG : M.RealizeSentence id ufliaExampleGround)
    (hS : ∀ x ∈ S, M.RealizeSentence id (ufliaExampleQuant.instantiate ![constTerm x])) :
    False := by
  rw [realize_ufliaExampleGround_iff] at hG
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ 20 →
      M.funInterp .f ![(k : ℤ)] = -1000 * M.funInterp .f ![(k : ℤ) - 1] := by
    intro k hk1 hk20
    have hmem : (k : ℤ) ∈ S := hSub k (by exact_mod_cast hk1) (by exact_mod_cast hk20)
    have hinst := hS (k : ℤ) hmem
    rw [realize_ufliaExampleQuant_instantiate_iff] at hinst
    exact hinst (by positivity)
  have h20 : M.funInterp .f ![20] = (-1000 : ℤ) ^ 20 :=
    ufliaExample_eval_nat_le M 20 hG.1 hrec 20 le_rfl
  have hpos : (0 : ℤ) < (-1000 : ℤ) ^ 20 := by decide
  linarith [hG.2]

/-- Admissible UFLIA structures on `ℤ` for the motivating example. -/
def ufliaValidStructures : Set (ufliaExampleLang.Structure ℤ) :=
  Set.range (ArithUFModel.toStructure (K := ℤ) (C := ℤ) (UF := UFLIAExampleFunc)
    (UP := fun _ ↦ Empty) id)

/-- Helper: state after `n` instantiations `x = 1, …, n` on `ufliaExampleProblem`. -/
private def ufliaAfterSteps : ℕ → MBQIProblem ufliaExampleLang
  | 0 => ufliaExampleProblem
  | n + 1 =>
    (ufliaAfterSteps n).extendGround
      [ufliaExampleQuant.instantiate ![constTerm ((n : ℤ) + 1)] ]
      (fun _ h ↦ by
        simp only [List.mem_singleton] at h
        subst h
        exact ufliaExampleQuant.instantiate_isQF _)

private theorem ufliaAfterSteps_quants (n : ℕ) :
    (ufliaAfterSteps n).quants = [ufliaExampleQuant] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [ufliaAfterSteps, ih]

private theorem realize_ufliaAfterSteps_ground_iff
    (M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty)) (n : ℕ) :
    M.RealizeSentence id (ufliaAfterSteps n).ground ↔
      M.RealizeSentence id ufliaExampleGround ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ n →
          M.RealizeSentence id (ufliaExampleQuant.instantiate ![constTerm (m : ℤ)]) := by
  induction n with
  | zero =>
    constructor
    · intro hG
      exact ⟨hG, fun m hm1 hm0 ↦ by omega⟩
    · exact And.left
  | succ n ih =>
    rw [realizeSentence_iff]
    let _ : ufliaExampleLang.Structure ℤ := M.toStructure id
    change ℤ ⊨ ((ufliaAfterSteps n).extendGround _ _).ground ↔ _
    rw [MBQIProblem.realize_extendGround_iff, ← realizeSentence_iff, ih]
    simp only [List.mem_singleton, forall_eq, ← realizeSentence_iff]
    constructor
    · rintro ⟨⟨hG, hPrev⟩, hNew⟩
      refine ⟨hG, fun m hm1 hle ↦ ?_⟩
      by_cases hEq : m = n + 1
      · subst hEq
        simpa using hNew
      · exact hPrev m hm1 (by omega)
    · rintro ⟨hG, hAll⟩
      refine ⟨⟨hG, fun m hm1 hle ↦ hAll m hm1 (Nat.le_succ_of_le hle)⟩, ?_⟩
      simpa using hAll (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl

/-- Concrete 20-iteration Algorithm 1 run returning `unsat` on `ufliaExampleProblem`
(`main.tex:183-189`, `191-218`), also witnessing joint non-vacuity of `MBQIRunResult` and
`MBQIAdvanceStep` on an intended arithmetic+UF domain. -/
theorem ufliaExample_mbqi_unsat_trace :
    MBQIRunResult ufliaValidStructures ufliaExampleProblem .unsat := by
  have hBuild : ∀ n ≤ 20, ∃ models,
      MBQITrace ufliaValidStructures ufliaExampleProblem (ufliaAfterSteps n) models := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨[], .nil⟩
    | succ n ih =>
      intro hle
      obtain ⟨models, hTrace⟩ := ih (Nat.le_of_succ_le hle)
      have hn20 : n < 20 := by omega
      let M := ufliaSplitModel n
      let S := M.toStructure id
      obtain ⟨hG, hAll, hFail⟩ := ufliaSplitModel_props hn20
      have hStep : MBQIAdvanceStep ufliaValidStructures (ufliaAfterSteps n) S
          (ufliaAfterSteps (n + 1)) := by
        let _ : ufliaExampleLang.Structure ℤ := S
        refine ⟨⟨M, rfl⟩, ?_, [ufliaExampleQuant.instantiate ![constTerm ((n : ℤ) + 1)] ],
          ?_, List.cons_ne_nil _ _, ?_, ?_, rfl⟩
        · rw [← realizeSentence_iff, realize_ufliaAfterSteps_ground_iff]
          refine ⟨hG, fun m _ hmn ↦ ?_⟩
          rw [realize_ufliaExampleQuant_instantiate_iff]
          exact (realize_ufliaExampleBody_iff M (m : ℤ)).mp (hAll (m : ℤ) (by omega))
        · intro ψ hψ
          simp only [List.mem_singleton] at hψ
          subst hψ
          exact ufliaExampleQuant.instantiate_isQF _
        · intro ψ hψ
          simp only [List.mem_singleton] at hψ
          subst hψ
          refine ⟨ufliaExampleQuant, ?_, ![constTerm ((n : ℤ) + 1)], rfl, ?_⟩
          · rw [ufliaAfterSteps_quants]; exact List.mem_singleton_self _
          · refine (QuantifiedFormula.isGroundCounterexample_iff_not_realize ℤ
              ufliaExampleQuant ![constTerm ((n : ℤ) + 1)]).mpr ?_
            rw [← realizeSentence_iff, realize_ufliaExampleQuant_instantiate_iff]
            exact fun h ↦ hFail ((realize_ufliaExampleBody_iff M ((n : ℤ) + 1)).mpr h)
        · intro q hq _
          rw [ufliaAfterSteps_quants, List.mem_singleton] at hq
          subst hq
          refine ⟨![constTerm ((n : ℤ) + 1)], List.mem_singleton_self _, ?_⟩
          refine (QuantifiedFormula.isGroundCounterexample_iff_not_realize ℤ
            ufliaExampleQuant ![constTerm ((n : ℤ) + 1)]).mpr ?_
          rw [← realizeSentence_iff, realize_ufliaExampleQuant_instantiate_iff]
          exact fun h ↦ hFail ((realize_ufliaExampleBody_iff M ((n : ℤ) + 1)).mpr h)
      exact ⟨models ++ [S], .step hTrace hStep⟩
  obtain ⟨models, hTrace⟩ := hBuild 20 le_rfl
  refine ⟨ufliaAfterSteps 20, models, hTrace, ?_⟩
  rintro _ ⟨M, rfl⟩ hSat
  rw [← realizeSentence_iff, realize_ufliaAfterSteps_ground_iff] at hSat
  refine ufliaExample_partial_unsat_of_subset { j : ℤ | 1 ≤ j ∧ j ≤ 20 }
    (fun j h1 h20 ↦ ⟨h1, h20⟩) M hSat.1 fun x ⟨hx1, hx20⟩ ↦ ?_
  have hxEq : ((x.toNat : ℕ) : ℤ) = x := by omega
  rw [← hxEq]
  exact hSat.2 x.toNat (by omega) (by omega)

/-- Concrete non-degenerate `sat` run witness for Algorithm 1 on `ℤ` with unary `f`:
the problem `f(0) = 1 ∧ ∀ x. f(x) > 0` rejects the initial model `f(x) = if x = 0 then 1 else 0`
at `x = 1`, adds `f(1) > 0`, and terminates with `sat` on the model `f(x) = 1`. -/
theorem mbqi_sat_run_witness :
    let P₀ : MBQIProblem ufliaExampleLang :=
      { ground := (ufliaFApp (constTerm (0 : ℤ))).equal (constTerm (1 : ℤ))
        groundIsQF := BoundedFormula.IsQF.of_isAtomic (.equal _ _)
        quants :=
          [{ arity := 1
             body := gtFormula (ufliaFApp (.var 0)) (constTerm (0 : ℤ))
             isQF := gtFormula_isQF _ _ }] }
    ∃ M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty),
      MBQIRunResult ufliaValidStructures P₀ (.sat (M.toStructure id)) := by
  intro P₀
  let q₀ : QuantifiedFormula ufliaExampleLang :=
    { arity := 1
      body := gtFormula (ufliaFApp (.var 0)) (constTerm (0 : ℤ))
      isQF := gtFormula_isQF _ _ }
  let Mbad : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty) :=
    { funInterp := fun .f xs ↦ if xs 0 = 0 then 1 else 0
      relInterp := fun p _ ↦ p.elim }
  let Mgood : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty) :=
    { funInterp := fun .f _ ↦ 1
      relInterp := fun p _ ↦ p.elim }
  let ψ : ufliaExampleLang.Sentence := q₀.instantiate ![constTerm (1 : ℤ)]
  let P₁ : MBQIProblem ufliaExampleLang :=
    P₀.extendGround [ψ] (fun _ h ↦ by
      simp only [List.mem_singleton] at h; subst h; exact q₀.instantiate_isQF _)
  have hψ_eval : ∀ M : ArithUFModel ℤ UFLIAExampleFunc (fun _ ↦ Empty),
      M.RealizeSentence id ψ ↔ M.funInterp .f ![1] > 0 := by
    intro M
    rw [realizeSentence_iff]
    let _ : ufliaExampleLang.Structure ℤ := M.toStructure id
    change ℤ ⊨ q₀.instantiate ![constTerm (1 : ℤ)] ↔ _
    rw [QuantifiedFormula.realize_instantiate_iff]
    have h1 : (fun i : Fin 1 ↦
        (![constTerm (UF := UFLIAExampleFunc) (UP := fun _ ↦ Empty) (1 : ℤ)] i).realize
          (M := ℤ) Empty.elim) = ![1] := by
      funext i; fin_cases i
      change @Term.realize ufliaExampleLang ℤ (M.toStructure id) Empty Empty.elim (constTerm 1) = 1
      rw [← evalGround_eq]
      exact evalGround_const id M 1
    rw [h1, ← realizeFormula_iff]
    change M.RealizeFormula id (gtFormula (ufliaFApp (.var 0)) (constTerm (0 : ℤ))) ![1] ↔ _
    unfold ufliaFApp
    simp only [realizeFormula_gt, evalTerm_uf, evalTerm_const, id_eq]
    have h1' : (fun i : Fin 1 ↦ M.evalTerm id ![1] (![Term.var 0] i)) = ![1] := by
      funext i; fin_cases i; simp
    rw [h1']
  have hStep : MBQIAdvanceStep ufliaValidStructures P₀ (Mbad.toStructure id) P₁ := by
    let _ : ufliaExampleLang.Structure ℤ := Mbad.toStructure id
    refine ⟨⟨Mbad, rfl⟩, ?_, [ψ], ?_, List.cons_ne_nil _ _, ?_, ?_, rfl⟩
    · rw [← realizeSentence_iff, realizeSentence_iff_realizeFormula]
      unfold P₀ ufliaFApp
      simp only [realizeFormula_equal, evalTerm_uf, evalTerm_const, id_eq]
      have h0 : (fun i : Fin 1 ↦
          Mbad.evalTerm id Empty.elim (![constTerm (0 : ℤ)] i)) = ![0] := by
        funext i; fin_cases i; simp
      rw [h0]
      simp [Mbad]
    · intro s hs
      simp only [List.mem_singleton] at hs; subst hs; exact q₀.instantiate_isQF _
    · intro s hs
      simp only [List.mem_singleton] at hs; subst hs
      refine ⟨q₀, List.mem_singleton_self _, ![constTerm (1 : ℤ)], rfl, ?_⟩
      rw [QuantifiedFormula.isGroundCounterexample_iff_not_realize, ← realizeSentence_iff, hψ_eval]
      simp [Mbad]
    · intro q hq _
      simp only [P₀, List.mem_singleton] at hq; subst hq
      refine ⟨![constTerm (1 : ℤ)], List.mem_singleton_self _, ?_⟩
      rw [QuantifiedFormula.isGroundCounterexample_iff_not_realize, ← realizeSentence_iff, hψ_eval]
      simp [Mbad]
  refine ⟨Mgood, P₁, [Mbad.toStructure id], .step .nil hStep, ⟨Mgood, rfl⟩, ?_, ?_⟩
  · let _ : ufliaExampleLang.Structure ℤ := Mgood.toStructure id
    change ℤ ⊨ P₁.ground
    rw [MBQIProblem.realize_extendGround_iff]
    refine ⟨?_, ?_⟩
    · rw [← realizeSentence_iff, realizeSentence_iff_realizeFormula]
      unfold P₀ ufliaFApp
      simp [Mgood]
    · intro s hs
      simp only [List.mem_singleton] at hs; subst hs
      rw [← realizeSentence_iff, hψ_eval]
      simp [Mgood]
  · intro q hq ⟨v, hv⟩
    let _ : ufliaExampleLang.Structure ℤ := Mgood.toStructure id
    simp only [P₁, MBQIProblem.extendGround_quants, P₀, List.mem_singleton] at hq
    subst hq
    rw [QuantifiedFormula.isCounterexample_iff, ← realizeFormula_iff] at hv
    apply hv
    unfold ufliaFApp
    simp [Mgood]

end Papers.arxiv_2506_22584

end
