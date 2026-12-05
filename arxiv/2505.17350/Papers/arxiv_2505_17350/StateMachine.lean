module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Cristiá, Alfredo Capozucca,
   Gianfranco Rossi, "{log}: From a Constraint Logic Programming Language to a Formal
   Verification Tool", arXiv:2505.17350, https://arxiv.org/abs/2505.17350. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Logic.Function.Basic

/-!
# `{log}` State Machines, `Next` Execution, VCG, and Decidable Fragments

This module formalizes the general state-machine language (Section 3), `Next` trace execution and
invariant checking (Section 4.1), Verification Condition Generator (VCG) soundness and `findh`
hypothesis discovery (Section 5.1–5.2), and the decidable theory stack / restricted-quantifier (RQ)
fragment (Section 5.3) from Cristiá, Capozucca, and Rossi (`arXiv:2505.17350`, `main.tex:468-885`),
building directly on Cslib's `Cslib.LTS`.

## Main definitions

* `Papers.arxiv_2505_17350.SetlogMachine`: a `{log}` state machine with initial states, indexed
  invariants `{I_k}_{k ∈ A}`, and operations, together with its `Cslib.LTS` semantics (`toLTS`).
* `Papers.arxiv_2505_17350.NextDeterministic`, `TraceSatisfies`: deterministic `Next` execution
  and stepwise trace invariant checking (`main.tex:587-646`).
* `Papers.arxiv_2505_17350.SetlogMachine.vcInitSat`, `vcInitValid`, `vcOpSat`, `vcOpChanges`,
  `vcFullInv`, `vcWeakInv`, `vcSubsetInv`, `InvarianceCounterexample`: the three VCG verification
  condition families and counterexamples (`main.tex:714-806`).
* `Papers.arxiv_2505_17350.SetlogTheory`, `RQFormula`, `evalRQ`, `rqCond1`–`rqCond4`: the
  theory stack of Figure 1 and syntactic/semantic restricted-quantifier fragments
  (`main.tex:817-885`).

## Main results

* `SetlogMachine.toLTS_deterministic_of_nextDeterministic`: `Next`-deterministic state machines
  induce deterministic Cslib LTSs.
* `SetlogMachine.mtrInv_fullInv_of_vcSubsetInv`, `SetlogMachine.reachable_fullInv_of_vcg`,
  `SetlogMachine.traceSatisfies_of_vcg`: inductive invariance soundness of VCG verification
  conditions via `Cslib.LTS.mtrInv_of_trInv`.
* `SetlogMachine.findh_eliminates_counterexample`,
  `SetlogMachine.not_vcFullInv_of_fullInv_counterexample`: soundness of `findh` hypothesis
  discovery and the specification-error criterion (`main.tex:804-807`).
* `subset_unify_iff`, `un_fe_iff`, `strategy_ordered_neg_imp_iff`, `strategy_ordered_disj_iff`:
  logical equivalences justifying VCG execution options (`main.tex:764-778`).
* `rqDecidable_iff_rqCond4`, `evalRQ_negate`: unification of the four RQ decidability conditions
  of Section 5.3, De Morgan evaluation duality, verification of paper examples, and failure of
  empty-set substitution in `CARD` and `FII` (`main.tex:858-885`).
-/

public section

namespace Papers.arxiv_2505_17350

universe u v w₁ w₂ z

section StateMachineAndVCG

/-! ### `{log}` state machines and `Cslib.LTS` semantics (`main.tex:468-646`) -/

/-- Step label recording an invoked operation together with its input and output values. -/
abbrev StepLabel {OpId : Type v} (In : OpId → Type w₁) (Out : OpId → Type w₂) :
    Type (max v w₁ w₂) :=
  Σ o : OpId, In o × Out o

/-- A `{log}` state machine (`main.tex:484-567`) consisting of an initial-state predicate, an
indexed family of state invariants `{I_k}_{k ∈ A}`, and an indexed family of operations. -/
@[ext]
structure SetlogMachine (State : Type u) (OpId : Type v)
    (In : OpId → Type w₁) (Out : OpId → Type w₂) (InvId : Type z) where
  /-- Initial state predicate (`initial(...)`, `main.tex:509-513`). -/
  init : State → Prop
  /-- Family of declared invariants `{I_k}_{k ∈ A}` (`invariant(...)`, `main.tex:493-505`,
  `804`). -/
  inv : InvId → State → Prop
  /-- Operation transition relation `op o s i out s'` (`operation(...)`, `main.tex:515-555`). -/
  op : (o : OpId) → State → In o → Out o → State → Prop

namespace SetlogMachine

variable {State : Type u} {OpId : Type v} {In : OpId → Type w₁} {Out : OpId → Type w₂}
  {InvId : Type z}

/-- The underlying Cslib labelled transition system (`Cslib.LTS`) of a `{log}` state machine. -/
def toLTS (M : SetlogMachine State OpId In Out InvId) :
    Cslib.LTS State (StepLabel In Out) where
  Tr s lbl s' := M.op lbl.1 s lbl.2.1 lbl.2.2 s'

/-- Transition characterization for `M.toLTS`. -/
theorem toLTS_tr (M : SetlogMachine State OpId In Out InvId)
    (s s' : State) (lbl : StepLabel In Out) :
    M.toLTS.Tr s lbl s' ↔ M.op lbl.1 s lbl.2.1 lbl.2.2 s' :=
  Iff.rfl

/-- Conjunction `⋀_{k ∈ A} I_k` of all declared invariants (`main.tex:804`). -/
def fullInv (M : SetlogMachine State OpId In Out InvId) (s : State) : Prop :=
  ∀ k : InvId, M.inv k s

/-- Characterization of `M.fullInv`. -/
theorem fullInv_iff (M : SetlogMachine State OpId In Out InvId) (s : State) :
    M.fullInv s ↔ ∀ k : InvId, M.inv k s :=
  Iff.rfl

/-- Reachability from some initial state via a finite `Next` execution sequence. -/
def Reachable (M : SetlogMachine State OpId In Out InvId) (s : State) : Prop :=
  ∃ s₀ : State, M.init s₀ ∧ M.toLTS.CanReach s₀ s

/-- `Next` determinism (`main.tex:589`, `636-643`): given a before-state, operation, and fully
instantiated input, both the output and the after-state are uniquely determined. -/
def NextDeterministic (M : SetlogMachine State OpId In Out InvId) : Prop :=
  ∀ (o : OpId) (s : State) (i : In o) (out₁ : Out o) (s₁ : State) (out₂ : Out o) (s₂ : State),
    M.op o s i out₁ s₁ → M.op o s i out₂ s₂ → out₁ = out₂ ∧ s₁ = s₂

/-- Characterization of `NextDeterministic`. -/
theorem nextDeterministic_iff (M : SetlogMachine State OpId In Out InvId) :
    M.NextDeterministic ↔
      ∀ (o : OpId) (s : State) (i : In o) (out₁ : Out o) (s₁ : State) (out₂ : Out o) (s₂ : State),
        M.op o s i out₁ s₁ → M.op o s i out₂ s₂ → out₁ = out₂ ∧ s₁ = s₂ :=
  Iff.rfl

/-- Any `Next`-deterministic `{log}` state machine induces a deterministic `Cslib.LTS`. -/
theorem toLTS_deterministic_of_nextDeterministic
    {M : SetlogMachine State OpId In Out InvId} (hdet : M.NextDeterministic) :
    M.toLTS.Deterministic := by
  refine ⟨fun s lbl s₁ s₂ h₁ h₂ ↦ ?_⟩
  exact (hdet lbl.1 s lbl.2.1 lbl.2.2 s₁ lbl.2.2 s₂ h₁ h₂).2

/-- Stepwise execution trace checking invariants `ks` after every step (`[initial]:[ks]`,
`main.tex:645`). -/
inductive TraceSatisfies (M : SetlogMachine State OpId In Out InvId) (ks : Set InvId) :
    State → List (StepLabel In Out) → State → Prop where
  /-- Zero-step trace at a state satisfying all invariants in `ks`. -/
  | refl {s : State} (hs : ∀ k ∈ ks, M.inv k s) : TraceSatisfies M ks s [] s
  /-- Single transition from a valid state followed by a valid remainder trace. -/
  | step {s₁ s₂ s₃ : State} {lbl : StepLabel In Out} {rest : List (StepLabel In Out)}
      (hs₁ : ∀ k ∈ ks, M.inv k s₁)
      (htr : M.toLTS.Tr s₁ lbl s₂)
      (hrest : TraceSatisfies M ks s₂ rest s₃) :
      TraceSatisfies M ks s₁ (lbl :: rest) s₃

/-- Every invariant-checked trace is a valid `Cslib.LTS.MTr` execution. -/
theorem TraceSatisfies.toMTr {M : SetlogMachine State OpId In Out InvId} {ks : Set InvId}
    {s₀ sₙ : State} {trace : List (StepLabel In Out)}
    (h : M.TraceSatisfies ks s₀ trace sₙ) : M.toLTS.MTr s₀ trace sₙ := by
  induction h with
  | refl _ => exact .refl
  | step _ htr _ ih => exact .stepL htr ih

/-- The final state of an invariant-checked trace satisfies all invariants in `ks`. -/
theorem TraceSatisfies.final_inv {M : SetlogMachine State OpId In Out InvId} {ks : Set InvId}
    {s₀ sₙ : State} {trace : List (StepLabel In Out)}
    (h : M.TraceSatisfies ks s₀ trace sₙ) : ∀ k ∈ ks, M.inv k sₙ := by
  induction h with
  | refl hs => exact hs
  | step _ _ _ ih => exact ih

/-- Batching a list of invocations into sequential `>>` composition (`main.tex:599-611`):
splitting a trace `t₁ ++ t₂` chains intermediate after-states with before-states. -/
theorem next_batch_append_iff (M : SetlogMachine State OpId In Out InvId)
    (s₀ s₂ : State) (t₁ t₂ : List (StepLabel In Out)) :
    M.toLTS.MTr s₀ (t₁ ++ t₂) s₂ ↔ ∃ s₁, M.toLTS.MTr s₀ t₁ s₁ ∧ M.toLTS.MTr s₁ t₂ s₂ :=
  Cslib.LTS.MTr.append_iff M.toLTS

/-! ### Verification Condition Generator (VCG, `main.tex:705-815`) -/

/-- VCG Class 1 (satisfiability form, `main.tex:715-720`): there is an initial state satisfying
invariant `k`. -/
def vcInitSat (M : SetlogMachine State OpId In Out InvId) (k : InvId) : Prop :=
  ∃ s : State, M.init s ∧ M.inv k s

/-- VCG Class 1 (validity form, `main.tex:715`): every initial state satisfies invariant `k`. -/
def vcInitValid (M : SetlogMachine State OpId In Out InvId) (k : InvId) : Prop :=
  ∀ s : State, M.init s → M.inv k s

/-- VCG Class 2 (satisfiability, `main.tex:722-730`): operation `o` is satisfiable. -/
def vcOpSat (M : SetlogMachine State OpId In Out InvId) (o : OpId) : Prop :=
  ∃ (s : State) (i : In o) (out : Out o) (s' : State), M.op o s i out s'

/-- VCG Class 2 (state-changing satisfiability, `main.tex:722-728`): operation `o` is satisfiable
and can change the state (`s ≠ s'`). -/
def vcOpChanges (M : SetlogMachine State OpId In Out InvId) (o : OpId) : Prop :=
  ∃ (s : State) (i : In o) (out : Out o) (s' : State), M.op o s i out s' ∧ s ≠ s'

/-- Full invariance lemma (`(⋀_{k ∈ A} I_k) ∧ O → I'_{k₀}`, `main.tex:804`). -/
def vcFullInv (M : SetlogMachine State OpId In Out InvId) (o : OpId) (k₀ : InvId) : Prop :=
  ∀ (s : State) (i : In o) (out : Out o) (s' : State),
    M.fullInv s → M.op o s i out s' → M.inv k₀ s'

/-- VCG-generated weak invariance lemma (`I_{k₀} ∧ O → I'_{k₀}`, `main.tex:734-740`, `804`). -/
def vcWeakInv (M : SetlogMachine State OpId In Out InvId) (o : OpId) (k₀ : InvId) : Prop :=
  ∀ (s : State) (i : In o) (out : Out o) (s' : State),
    M.inv k₀ s → M.op o s i out s' → M.inv k₀ s'

/-- Strengthened invariance lemma with user- or `findh`-selected invariant hypotheses `H`
(`main.tex:801-805`). -/
def vcSubsetInv (M : SetlogMachine State OpId In Out InvId)
    (H : Set InvId) (o : OpId) (k₀ : InvId) : Prop :=
  ∀ (s : State) (i : In o) (out : Out o) (s' : State),
    (∀ k ∈ H, M.inv k s) → M.inv k₀ s → M.op o s i out s' → M.inv k₀ s'

/-- Characterization of `vcInitSat`. -/
theorem vcInitSat_iff (M : SetlogMachine State OpId In Out InvId) (k : InvId) :
    M.vcInitSat k ↔ ∃ s : State, M.init s ∧ M.inv k s :=
  Iff.rfl

/-- Characterization of `vcInitValid`. -/
theorem vcInitValid_iff (M : SetlogMachine State OpId In Out InvId) (k : InvId) :
    M.vcInitValid k ↔ ∀ s : State, M.init s → M.inv k s :=
  Iff.rfl

/-- Characterization of `vcOpSat`. -/
theorem vcOpSat_iff (M : SetlogMachine State OpId In Out InvId) (o : OpId) :
    M.vcOpSat o ↔ ∃ (s : State) (i : In o) (out : Out o) (s' : State), M.op o s i out s' :=
  Iff.rfl

/-- Characterization of `vcOpChanges`. -/
theorem vcOpChanges_iff (M : SetlogMachine State OpId In Out InvId) (o : OpId) :
    M.vcOpChanges o ↔
      ∃ (s : State) (i : In o) (out : Out o) (s' : State), M.op o s i out s' ∧ s ≠ s' :=
  Iff.rfl

/-- Characterization of `vcFullInv`. -/
theorem vcFullInv_iff (M : SetlogMachine State OpId In Out InvId) (o : OpId) (k₀ : InvId) :
    M.vcFullInv o k₀ ↔
      ∀ (s : State) (i : In o) (out : Out o) (s' : State),
        M.fullInv s → M.op o s i out s' → M.inv k₀ s' :=
  Iff.rfl

/-- Characterization of `vcWeakInv`. -/
theorem vcWeakInv_iff (M : SetlogMachine State OpId In Out InvId) (o : OpId) (k₀ : InvId) :
    M.vcWeakInv o k₀ ↔
      ∀ (s : State) (i : In o) (out : Out o) (s' : State),
        M.inv k₀ s → M.op o s i out s' → M.inv k₀ s' :=
  Iff.rfl

/-- Characterization of `vcSubsetInv`. -/
theorem vcSubsetInv_iff (M : SetlogMachine State OpId In Out InvId)
    (H : Set InvId) (o : OpId) (k₀ : InvId) :
    M.vcSubsetInv H o k₀ ↔
      ∀ (s : State) (i : In o) (out : Out o) (s' : State),
        (∀ k ∈ H, M.inv k s) → M.inv k₀ s → M.op o s i out s' → M.inv k₀ s' :=
  Iff.rfl

/-- Counterexample witnessing failure of `vcSubsetInv M H o k₀` (`main.tex:794-805`). -/
@[ext]
structure InvarianceCounterexample (M : SetlogMachine State OpId In Out InvId)
    (H : Set InvId) (o : OpId) (k₀ : InvId) where
  /-- Before-state. -/
  before : State
  /-- Input value. -/
  input : In o
  /-- Output value. -/
  output : Out o
  /-- After-state. -/
  after : State
  /-- Selected invariant hypotheses hold in the before-state. -/
  hyp_holds : ∀ k ∈ H, M.inv k before
  /-- Target invariant holds in the before-state. -/
  inv_before : M.inv k₀ before
  /-- Operation transition holds. -/
  op_holds : M.op o before input output after
  /-- Target invariant fails in the after-state. -/
  inv_after_fails : ¬ M.inv k₀ after

/-- When the specification defines a unique initial state (`main.tex:509`), the satisfiability VC
`vcInitSat` and validity VC `vcInitValid` are equivalent. -/
theorem vcInitSat_iff_vcInitValid_of_existsUnique
    {M : SetlogMachine State OpId In Out InvId} (huniq : ∃! s, M.init s) (k : InvId) :
    M.vcInitSat k ↔ M.vcInitValid k := by
  obtain ⟨s₀, hs₀, honly⟩ := huniq
  constructor
  · rintro ⟨s, hs, hinv⟩ s' hs'
    have h1 : s = s₀ := honly s hs
    have h2 : s' = s₀ := honly s' hs'
    rw [h2, ← h1]
    exact hinv
  · intro hvalid
    exact ⟨s₀, hs₀, hvalid s₀ hs₀⟩

/-- Every weak invariance lemma implies the corresponding full invariance lemma (`main.tex:804`). -/
theorem vcFullInv_of_vcWeakInv {M : SetlogMachine State OpId In Out InvId}
    {o : OpId} {k₀ : InvId} (h : M.vcWeakInv o k₀) : M.vcFullInv o k₀ :=
  fun s i out s' hfull hop ↦ h s i out s' (hfull k₀) hop

/-- Every strengthened subset invariance lemma implies the corresponding full invariance lemma
(`main.tex:804-805`). -/
theorem vcFullInv_of_vcSubsetInv {M : SetlogMachine State OpId In Out InvId}
    {H : Set InvId} {o : OpId} {k₀ : InvId} (h : M.vcSubsetInv H o k₀) :
    M.vcFullInv o k₀ :=
  fun s i out s' hfull hop ↦ h s i out s' (fun k _ ↦ hfull k) (hfull k₀) hop

/-- Weak invariance is the special case of subset invariance with `H = ∅`. -/
theorem vcWeakInv_iff_vcSubsetInv_empty (M : SetlogMachine State OpId In Out InvId)
    (o : OpId) (k₀ : InvId) : M.vcWeakInv o k₀ ↔ M.vcSubsetInv ∅ o k₀ := by
  constructor
  · intro h s i out s' _ hinv hop
    exact h s i out s' hinv hop
  · intro h s i out s' hinv hop
    exact h s i out s' (fun _ hk ↦ False.elim hk) hinv hop

/-- If every operation satisfies a subset invariance lemma for every invariant, then `fullInv` is a
single-step and multi-step invariant of `M.toLTS` (via `Cslib.LTS.mtrInv_of_trInv`). -/
theorem mtrInv_fullInv_of_vcSubsetInv {M : SetlogMachine State OpId In Out InvId}
    (hinv : ∀ o k, ∃ H, M.vcSubsetInv H o k) :
    M.toLTS.TrInv M.fullInv ∧ M.toLTS.MTrInv M.fullInv := by
  have htr : M.toLTS.TrInv M.fullInv := by
    intro s₁ lbl s₂ hop hfull k
    obtain ⟨H, hsub⟩ := hinv lbl.1 k
    exact M.vcFullInv_of_vcSubsetInv hsub s₁ lbl.2.1 lbl.2.2 s₂ hfull hop
  exact ⟨htr, Cslib.LTS.mtrInv_of_trInv htr⟩

/-- Inductive invariance soundness of the VCG: if initial states satisfy all invariants and every
operation-invariant pair has a discharged subset invariance lemma, then every reachable state
satisfies all invariants. -/
theorem reachable_fullInv_of_vcg {M : SetlogMachine State OpId In Out InvId}
    (hinit : ∀ k, M.vcInitValid k)
    (hinv : ∀ o k, ∃ H, M.vcSubsetInv H o k)
    {s : State} (hreach : M.Reachable s) : M.fullInv s := by
  obtain ⟨s₀, hs₀, trace, hmtr⟩ := hreach
  have hmtrInv := (M.mtrInv_fullInv_of_vcSubsetInv hinv).2
  exact hmtrInv s₀ trace s hmtr (fun k ↦ hinit k s₀ hs₀)

/-- Every execution trace from an initial state of a VCG-verified machine passes `[initial]:[ks]`
invariant checking at every intermediate step (`main.tex:645`, `708-746`). -/
theorem traceSatisfies_of_vcg {M : SetlogMachine State OpId In Out InvId}
    (hinit : ∀ k, M.vcInitValid k)
    (hinv : ∀ o k, ∃ H, M.vcSubsetInv H o k)
    (ks : Set InvId) {s₀ sₙ : State} {trace : List (StepLabel In Out)}
    (hs₀ : M.init s₀) (hmtr : M.toLTS.MTr s₀ trace sₙ) :
    M.TraceSatisfies ks s₀ trace sₙ := by
  have htrInv := (M.mtrInv_fullInv_of_vcSubsetInv hinv).1
  have hfull₀ : M.fullInv s₀ := fun k ↦ hinit k s₀ hs₀
  clear hs₀
  induction hmtr with
  | refl =>
    exact .refl (fun k _ ↦ hfull₀ k)
  | @stepL s₁ lbl s₂ rest s₃ htr _ ih =>
    exact .step (fun k _ ↦ hfull₀ k) htr (ih (htrInv s₁ lbl s₂ htr hfull₀))

/-- Failure of a subset invariance VC is equivalent to existence of a counterexample
(`main.tex:794`). -/
theorem not_vcSubsetInv_iff_nonempty_counterexample
    (M : SetlogMachine State OpId In Out InvId) (H : Set InvId) (o : OpId) (k₀ : InvId) :
    ¬ M.vcSubsetInv H o k₀ ↔ Nonempty (M.InvarianceCounterexample H o k₀) := by
  classical
  constructor
  · intro h
    unfold vcSubsetInv at h
    push Not at h
    obtain ⟨s, i, out, s', hH, hk₀, hop, hfail⟩ := h
    exact ⟨⟨s, i, out, s', hH, hk₀, hop, hfail⟩⟩
  · rintro ⟨c⟩ hvc
    exact c.inv_after_fails
      (hvc c.before c.input c.output c.after c.hyp_holds c.inv_before c.op_holds)

/-- Soundness of `findh` (`main.tex:805`): if invariant `j` contradicts a saved counterexample `c`
(`¬ M.inv j c.before`), then no counterexample to the strengthened VC `insert j H` can have the
same before-state as `c`. -/
theorem findh_eliminates_counterexample {M : SetlogMachine State OpId In Out InvId}
    {H : Set InvId} {o : OpId} {k₀ j : InvId}
    (c : M.InvarianceCounterexample H o k₀) (hcontra : ¬ M.inv j c.before)
    (c' : M.InvarianceCounterexample (insert j H) o k₀) :
    c'.before ≠ c.before := by
  intro heq
  have hj : M.inv j c'.before := c'.hyp_holds j (Set.mem_insert j H)
  rw [heq] at hj
  exact hcontra hj

/-- Specification-error criterion (`main.tex:788`, `802-805`): if a counterexample `c` satisfies all
declared invariants in its before-state, then no invariant contradicts `c` and the full invariance
lemma itself fails. -/
theorem not_vcFullInv_of_fullInv_counterexample {M : SetlogMachine State OpId In Out InvId}
    {H : Set InvId} {o : OpId} {k₀ : InvId}
    (c : M.InvarianceCounterexample H o k₀) (hfull : M.fullInv c.before) :
    (∀ j : InvId, M.inv j c.before) ∧ ¬ M.vcFullInv o k₀ :=
  ⟨hfull, fun hvc ↦ c.inv_after_fails (hvc c.before c.input c.output c.after hfull c.op_holds)⟩

end SetlogMachine

end StateMachineAndVCG

section ExecutionOptions

/-! ### Logical equivalences behind VCG execution options (`main.tex:763-778`) -/

/-- `subset_unify` equivalence (`main.tex:765-769`): set equality as double set inclusion. -/
theorem subset_unify_iff {α : Type*} (A B : Set α) :
    A = B ↔ A ⊆ B ∧ B ⊆ A :=
  Set.Subset.antisymm_iff

/-- `un_fe` equivalence (`main.tex:771`): set union `A ∪ B = C` expressed via restricted
universal quantifiers. -/
theorem un_fe_iff {α : Type*} (A B C : Set α) :
    A ∪ B = C ↔ (∀ x ∈ A, x ∈ C) ∧ (∀ x ∈ B, x ∈ C) ∧ (∀ x ∈ C, x ∈ A ∨ x ∈ B) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hx ↦ Or.inl hx, fun _ hx ↦ Or.inr hx, fun _ hx ↦ hx⟩
  · rintro ⟨hA, hB, hC⟩
    ext x
    exact ⟨fun hx ↦ hx.elim (hA x) (hB x), hC x⟩

/-- `strategy(ordered)` negation identity (`main.tex:775`):
`¬ (Inv ∧ Op → Inv') ↔ Inv ∧ Op ∧ ¬ Inv'`. -/
theorem strategy_ordered_neg_imp_iff (Inv Op Inv' : Prop) :
    ¬ ((Inv ∧ Op) → Inv') ↔ Inv ∧ Op ∧ ¬ Inv' := by
  classical
  tauto

/-- `strategy(ordered)` disjunctive operation splitting (`main.tex:775`):
negating an invariance lemma for a disjunctive operation `Op₁ ∨ Op₂` splits into two branches. -/
theorem strategy_ordered_disj_iff (Inv Op₁ Op₂ Inv' : Prop) :
    ¬ ((Inv ∧ (Op₁ ∨ Op₂)) → Inv') ↔
      (Inv ∧ Op₁ ∧ ¬ Inv') ∨ (Inv ∧ Op₂ ∧ ¬ Inv') := by
  classical
  tauto

end ExecutionOptions

section DecidableFragments

/-! ### Theory stack (Figure 1) and Restricted Quantifier decidability (`main.tex:817-885`) -/

/-- Theories in the `{log}` solver stack of Figure 1 (`main.tex:819-858`). -/
inductive SetlogTheory where
  /-- Linear integer arithmetic (`LIA`). -/
  | lia
  /-- Boolean algebra of hereditarily finite sets (`SET`). -/
  | set
  /-- `SET` extended with cardinality and combined with `LIA` (`CARD`). -/
  | card
  /-- `CARD` extended with finite integer intervals (`FII`). -/
  | fii
  /-- `SET` extended with restricted intensional sets (`RIS`). -/
  | ris
  /-- `SET` extended with relation algebra (`RA`). -/
  | ra
  /-- Restricted quantifiers (`RQ`), parametric over a base theory (`main.tex:858`). -/
  | rq
  deriving DecidableEq

/-- Signature inheritance relation of Figure 1 (`main.tex:818`, `833-856`):
`inherits t₁ t₂` means `t₁` is above `t₂` and inherits its signature. -/
def SetlogTheory.inherits : SetlogTheory → SetlogTheory → Prop
  | .card, .set => True
  | .card, .lia => True
  | .fii, .card => True
  | .fii, .set => True
  | .fii, .lia => True
  | .ris, .set => True
  | .ra, .set => True
  | t₁, t₂ => t₁ = t₂

/-- Whether combining two theories is guaranteed sound (`main.tex:884`):
combining `CARD` (or `FII`, which inherits `CARD`) with `RIS`, `RA`, or `RQ` can be unsound. -/
def SetlogTheory.isSoundCombination (t₁ t₂ : SetlogTheory) : Prop :=
  ¬ ((t₁.inherits .card ∧ (t₂ = .ris ∨ t₂ = .ra ∨ t₂ = .rq)) ∨
     (t₂.inherits .card ∧ (t₁ = .ris ∨ t₁ = .ra ∨ t₁ = .rq)))

/-- `FII` inherits `CARD`, `SET`, and `LIA` (`main.tex:824-826`, Figure 1). -/
theorem fii_inherits_card_set_lia :
    SetlogTheory.fii.inherits .card ∧
    SetlogTheory.fii.inherits .set ∧
    SetlogTheory.fii.inherits .lia :=
  ⟨trivial, trivial, trivial⟩

/-- Combining `CARD` with `RIS`, `RA`, or `RQ` is flagged unsafe (`main.tex:884`). -/
theorem card_unsafe_combinations :
    ¬ SetlogTheory.card.isSoundCombination .ris ∧
    ¬ SetlogTheory.card.isSoundCombination .ra ∧
    ¬ SetlogTheory.card.isSoundCombination .rq := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [SetlogTheory.isSoundCombination, SetlogTheory.inherits]

/-- Empty-set-substitution failure for `CARD` (`main.tex:858`): `|A| = 1` is satisfiable on finite
sets, yet substituting `A = ∅` falsifies it. -/
theorem card_fails_empty_subst :
    (∃ A : Finset ℕ, A.card = 1) ∧ ¬ ((∅ : Finset ℕ).card = 1) :=
  ⟨⟨{0}, rfl⟩, by decide⟩

/-- Empty-set-substitution failure for `FII` (`main.tex:858`): `A = [0, 0] ∩ ℤ` is satisfiable,
yet substituting `A = ∅` falsifies it. -/
theorem fii_fails_empty_subst :
    (∃ A : Set ℤ, A = Set.Icc (0 : ℤ) 0) ∧ ¬ ((∅ : Set ℤ) = Set.Icc (0 : ℤ) 0) := by
  refine ⟨⟨Set.Icc 0 0, rfl⟩, ?_⟩
  intro h
  have h0 : (0 : ℤ) ∈ (∅ : Set ℤ) := by
    rw [h]
    exact ⟨le_rfl, le_rfl⟩
  exact h0

/-- Kind of restricted quantifier: universal (`foreach`) or existential (`exists`). -/
inductive RQKind where
  /-- Restricted universal quantifier `foreach` (`RUQ`). -/
  | ruq
  /-- Restricted existential quantifier `exists` (`REQ`). -/
  | req
  deriving DecidableEq

/-- Flip `ruq ↔ req` under negation. -/
def RQKind.flip : RQKind → RQKind
  | .ruq => .req
  | .req => .ruq

/-- A restricted-quantifier binder recording quantifier kind, bound variable, and domain variable
(`main.tex:859`). -/
@[ext]
structure RQBinder (Var : Type u) where
  /-- Quantifier kind (`foreach` or `exists`). -/
  kind : RQKind
  /-- Bound variable introduced by this quantifier. -/
  boundVar : Var
  /-- Domain variable `A` of the quantification domain `{.../A}` (`main.tex:859`). -/
  domVar : Var

/-- Flip all quantifier kinds in a binder prefix under negation. -/
def negateBinders {Var : Type u} (bs : List (RQBinder Var)) : List (RQBinder Var) :=
  bs.map fun b ↦ { b with kind := b.kind.flip }

/-- Semantic evaluation of a restricted-quantifier prefix over a membership relation `mem`
and quantifier-free core predicate `qfEval`. -/
def evalRQ {Var : Type u} {Val : Type v} [DecidableEq Var]
    (mem : Val → Val → Prop) (qfEval : (Var → Val) → Prop) :
    List (RQBinder Var) → (Var → Val) → Prop
  | [], env => qfEval env
  | b :: rest, env =>
    match b.kind with
    | .ruq =>
      ∀ v : Val, mem v (env b.domVar) →
        evalRQ mem qfEval rest (Function.update env b.boundVar v)
    | .req =>
      ∃ v : Val, mem v (env b.domVar) ∧
        evalRQ mem qfEval rest (Function.update env b.boundVar v)

/-- De Morgan negation soundness for `evalRQ`: negating a restricted-quantifier formula flips every
`foreach` ↔ `exists` and negates the quantifier-free core (`main.tex:361`, `437`). -/
theorem evalRQ_negate {Var : Type u} {Val : Type v} [DecidableEq Var]
    (mem : Val → Val → Prop) (qfEval : (Var → Val) → Prop)
    (bs : List (RQBinder Var)) (env : Var → Val) :
    evalRQ mem (fun e ↦ ¬ qfEval e) (negateBinders bs) env ↔
      ¬ evalRQ mem qfEval bs env := by
  induction bs generalizing env with
  | nil =>
    rfl
  | cons b rest ih =>
    cases hk : b.kind <;> simp only [negateBinders, List.map_cons, RQKind.flip, evalRQ, hk]
    · push Not
      constructor
      · rintro ⟨v, hv, hrest⟩
        exact ⟨v, hv, (ih (Function.update env b.boundVar v)).mp hrest⟩
      · rintro ⟨v, hv, hrest⟩
        exact ⟨v, hv, (ih (Function.update env b.boundVar v)).mpr hrest⟩
    · push Not
      constructor
      · intro hall v hv
        exact (ih (Function.update env b.boundVar v)).mp (hall v hv)
      · intro hall v hv
        exact (ih (Function.update env b.boundVar v)).mpr (hall v hv)

/-- Syntactic representation of an `RQ` formula for Section 5.3 decidability checking
(`main.tex:859-882`). -/
@[ext]
structure RQFormula (Var : Type u) where
  /-- Outer-to-inner prefix of restricted quantifiers. -/
  prefixBinders : List (RQBinder Var)
  /-- Set of variables appearing in the innermost quantifier-free formula. -/
  qfVars : Set Var

/-- Condition (1) of Section 5.3 (`main.tex:863`): only `exists` quantifiers. -/
def rqCond1 {Var : Type u} (f : RQFormula Var) : Prop :=
  ∀ b ∈ f.prefixBinders, b.kind = .req

/-- Condition (2) of Section 5.3 (`main.tex:865`): only `foreach`, and no domain variable appears
in the quantifier-free formula. -/
def rqCond2 {Var : Type u} (f : RQFormula Var) : Prop :=
  (∀ b ∈ f.prefixBinders, b.kind = .ruq) ∧
  ∀ b ∈ f.prefixBinders, b.domVar ∉ f.qfVars

/-- Condition (3) of Section 5.3 (`main.tex:867-870`): `exists` block(s) followed by `foreach`
block(s) whose domain variables do not occur in the quantifier-free formula. -/
def rqCond3 {Var : Type u} (f : RQFormula Var) : Prop :=
  ∃ pre post : List (RQBinder Var),
    f.prefixBinders = pre ++ post ∧
    (∀ b ∈ pre, b.kind = .req) ∧
    (∀ b ∈ post, b.kind = .ruq ∧ b.domVar ∉ f.qfVars)

/-- Condition (4) of Section 5.3 (`main.tex:873-879`):
(i) no `foreach` domain variable occurs in the quantifier-free formula; and
(ii) no `exists` occurring after a `foreach` shares its domain variable. -/
def rqCond4 {Var : Type u} (f : RQFormula Var) : Prop :=
  (∀ b ∈ f.prefixBinders, b.kind = .ruq → b.domVar ∉ f.qfVars) ∧
  ∀ (i j : ℕ) (hi : i < f.prefixBinders.length) (hj : j < f.prefixBinders.length),
    i < j →
    f.prefixBinders[i].kind = .ruq →
    f.prefixBinders[j].kind = .req →
    f.prefixBinders[i].domVar ≠ f.prefixBinders[j].domVar

/-- The decidable `RQ` fragment of Section 5.3 (`main.tex:860-882`): union of Conditions (1)–(4). -/
def rqDecidable {Var : Type u} (f : RQFormula Var) : Prop :=
  rqCond1 f ∨ rqCond2 f ∨ rqCond3 f ∨ rqCond4 f

/-- Unification theorem for Section 5.3 (`main.tex:860-882`): Conditions (1), (2), and (3) are all
subsumed by Condition (4), so `rqDecidable f ↔ rqCond4 f`. -/
theorem rqDecidable_iff_rqCond4 {Var : Type u} (f : RQFormula Var) :
    rqDecidable f ↔ rqCond4 f := by
  constructor
  · rintro (h1 | h2 | h3 | h4)
    · refine ⟨fun b hb hruq ↦ ?_, fun i j hi _ _ hruq _ ↦ ?_⟩
      · have hreq := h1 b hb
        rw [hruq] at hreq
        cases hreq
      · have hreq := h1 f.prefixBinders[i] (List.getElem_mem hi)
        rw [hruq] at hreq
        cases hreq
    · refine ⟨fun b hb _ ↦ h2.2 b hb, fun i j _ hj _ _ hreq ↦ ?_⟩
      have hruq := h2.1 f.prefixBinders[j] (List.getElem_mem hj)
      rw [hreq] at hruq
      cases hruq
    · obtain ⟨pre, post, hsplit, hpre, hpost⟩ := h3
      refine ⟨?_, ?_⟩
      · intro b hb hruq
        rw [hsplit, List.mem_append] at hb
        rcases hb with hbp | hbq
        · have hreq := hpre b hbp
          rw [hruq] at hreq
          cases hreq
        · exact (hpost b hbq).2
      · intro i j hi hj hij hruq hreq
        have hi_ge : pre.length ≤ i := by
          by_contra hlt
          have hlt' : i < pre.length := Nat.lt_of_not_le hlt
          have hmem : f.prefixBinders[i] ∈ pre := by
            have heq : f.prefixBinders[i] = pre[i] := by
              simp [hsplit, List.getElem_append_left hlt']
            rw [heq]
            exact List.getElem_mem hlt'
          have h1 := hpre _ hmem
          rw [hruq] at h1
          cases h1
        have hj_lt : j < pre.length := by
          by_contra hge
          have hge' : pre.length ≤ j := Nat.le_of_not_lt hge
          have hj_sub : j - pre.length < post.length := by
            have hlen : f.prefixBinders.length = pre.length + post.length := by
              simp [hsplit]
            omega
          have hmem : f.prefixBinders[j] ∈ post := by
            have heq : f.prefixBinders[j] = post[j - pre.length] := by
              simp [hsplit, List.getElem_append_right hge']
            rw [heq]
            exact List.getElem_mem hj_sub
          have h2 := (hpost _ hmem).1
          rw [hreq] at h2
          cases h2
        omega
    · exact h4
  · exact fun h4 ↦ Or.inr (Or.inr (Or.inr h4))

/-- Paper formula `eq:rq` (`main.tex:423`): `foreach([X,Y] in R, exists(V in Y, X = V + 1))`
belongs to the decidable `RQ` fragment (Condition (4)). -/
theorem eq_rq_is_rqDecidable :
    rqDecidable (Var := String)
      ⟨[⟨.ruq, "XY", "R"⟩, ⟨.req, "V", "Y"⟩], {"X", "V"}⟩ := by
  rw [rqDecidable_iff_rqCond4]
  refine ⟨?_, ?_⟩
  · intro b hb hruq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · decide
    · cases hruq
  · intro i j hi hj hij hruq hreq
    match i, j with
    | 0, 1 =>
      change ("R" : String) ≠ "Y"
      decide
    | 0, 0 => omega
    | 1, _ => cases hruq
    | i + 2, _ =>
      simp only [List.length_cons, List.length_nil] at hi
      omega
    | 0, j + 2 =>
      simp only [List.length_cons, List.length_nil] at hj
      omega

/-- Concrete coupling of `RQFormula` and `evalRQ` on `smin` (`main.tex:245`, `365`, `863-865`):
the `foreach(X in S, M ≤ X)` prefix satisfies Condition (2), its negation `exists(X in S, X < M)`
satisfies Condition (1), and `evalRQ` recovers the exact bounded quantification over `S`. -/
theorem rq_smin_eval_and_decidable (S : Set ℤ) (m : ℤ) :
    rqCond2 (Var := String) ⟨[⟨.ruq, "X", "S"⟩], {"X", "M"}⟩ ∧
    rqCond1 (Var := String) ⟨negateBinders [⟨.ruq, "X", "S"⟩], {"X", "M"}⟩ ∧
    (evalRQ (Val := ℤ ⊕ Set ℤ)
      (fun v s ↦ ∃ z : ℤ, ∃ A : Set ℤ, v = Sum.inl z ∧ s = Sum.inr A ∧ z ∈ A)
      (fun env ↦ ∀ x : ℤ, env "X" = Sum.inl x → m ≤ x)
      [⟨.ruq, "X", "S"⟩]
      (fun var ↦ if var = "S" then Sum.inr S else Sum.inl m) ↔
      ∀ x ∈ S, m ≤ x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]
    decide
  · intro b hb
    simp only [negateBinders, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    rw [hb]
    rfl
  · simp only [evalRQ, ↓reduceIte]
    constructor
    · intro h x hx
      exact h (Sum.inl x) ⟨x, S, rfl, rfl, hx⟩ x (by simp)
    · rintro h v ⟨x, A, rfl, hSA, hxA⟩ y hy
      have hA : A = S := Sum.inr.inj hSA.symm
      have hyx : x = y := by
        simp only [Function.update_self] at hy
        exact Sum.inl.inj hy
      exact hyx ▸ h x (hA ▸ hxA)

/-- Paper counterexample (`main.tex:880-881`):
`foreach(X in {W / A}, exists(Y in {V / A}, φ))` violates Condition (4)(ii) and hence falls outside
the decidable `RQ` fragment. -/
theorem shared_domVar_not_rqDecidable (qfVars : Set String) :
    ¬ rqDecidable (Var := String)
      ⟨[⟨.ruq, "X", "A"⟩, ⟨.req, "Y", "A"⟩], qfVars⟩ := by
  rw [rqDecidable_iff_rqCond4]
  rintro ⟨_, h4ii⟩
  have hne := h4ii 0 1 (by simp) (by simp) (by omega) rfl rfl
  exact hne rfl

end DecidableFragments

end Papers.arxiv_2505_17350
