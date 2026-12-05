module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.Defs
public import Mathlib.Probability.ProductMeasure

/-!
# Ringleader ASGD Server and Worker Protocol

Formal discrete-event state machine for Ringleader ASGD (Algorithms 1 and 2) and its
harmonic-mean threshold extension (Appendix B.3), together with the canonical infinite-product
sample probability measure, iterate sequence, gradient estimator, batch-size table, harmonic
means, and iterate delays under standard Lean axioms.

## Main declarations

- **Control and server state machines**:
  `Papers.arxiv_2509_22860.RingleaderCtrl`,
  `Papers.arxiv_2509_22860.initCtrl`,
  `Papers.arxiv_2509_22860.phase1Ready`,
  `Papers.arxiv_2509_22860.ctrlStep`,
  `Papers.arxiv_2509_22860.ctrlTrace`,
  `Papers.arxiv_2509_22860.RingleaderServer`,
  `Papers.arxiv_2509_22860.initServer`,
  `Papers.arxiv_2509_22860.serverStep`,
  `Papers.arxiv_2509_22860.serverTrace`.
- **Sample measure, iterates, batch sizes, and delays**:
  `Papers.arxiv_2509_22860.sampleMeasure`,
  `Papers.arxiv_2509_22860.stepEvent`,
  `Papers.arxiv_2509_22860.batchSize`,
  `Papers.arxiv_2509_22860.stepTableEvents`,
  `Papers.arxiv_2509_22860.evalIterAt`,
  `Papers.arxiv_2509_22860.iterDelay`,
  `Papers.arxiv_2509_22860.harmonicBatch`,
  `Papers.arxiv_2509_22860.infHarmonicBatch`,
  `Papers.arxiv_2509_22860.ringleaderIter`,
  `Papers.arxiv_2509_22860.ringleaderGradEst`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Algorithm `algo:Ringleader` (server algorithm),
  Algorithm `algo:Ringleader_worker` (worker subroutine), Section 5 compact update equations,
  and Section B.3 modified Phase-1 stopping condition.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open MeasureTheory Set

/-- Deterministic server control state of Ringleader ASGD tracking the active phase, global
iteration `iter`, round index `round`, active worker set `activeSet` (`S`), main batch counts
`batch` (`b_i`), main arrival-event sets `tableEvents`, temporary buffer `(bufferSet, bufferBatch,
bufferEvents)` (`S^+, b_i^+`), each worker's currently held iterate `workerIter`, and each
worker's current-round table evaluation iterate `evalIter`. -/
structure RingleaderCtrl (n : ℕ) where
  /-- `true` in Phase 1 (gradient collection); `false` in Phase 2 (sequential updates). -/
  phase1 : Bool
  /-- Global model update counter `k`. -/
  iter : ℕ
  /-- Current round counter `r`. -/
  round : ℕ
  /-- Set `S` of workers contributing in Phase 1 or awaiting update in Phase 2. -/
  activeSet : Finset (Fin n)
  /-- Number `b_i` of gradients currently stored in the main table for worker `i`. -/
  batch : Fin n → ℕ
  /-- Arrival event indices `e` currently accumulated in the main table for worker `i`. -/
  tableEvents : Fin n → Finset ℕ
  /-- Temporary buffer worker set `S^+`. -/
  bufferSet : Finset (Fin n)
  /-- Temporary buffer counts `b_i^+`. -/
  bufferBatch : Fin n → ℕ
  /-- Temporary buffer arrival event indices for the next round. -/
  bufferEvents : Fin n → Finset ℕ
  /-- Model iterate index currently held by worker `i`. -/
  workerIter : Fin n → ℕ
  /-- Model iterate index at which all gradients in `tableEvents i` were evaluated. -/
  evalIter : Fin n → ℕ

/-- Initial deterministic control state of Ringleader ASGD (`k = 0`, `S = ∅`, `b_i = 0`). -/
def initCtrl (n : ℕ) : RingleaderCtrl n where
  phase1 := true
  iter := 0
  round := 0
  activeSet := ∅
  batch := fun _ ↦ 0
  tableEvents := fun _ ↦ ∅
  bufferSet := ∅
  bufferBatch := fun _ ↦ 0
  bufferEvents := fun _ ↦ ∅
  workerIter := fun _ ↦ 0
  evalIter := fun _ ↦ 0

@[simp] theorem initCtrl_phase1 (n : ℕ) : (initCtrl n).phase1 = true := by rfl
@[simp] theorem initCtrl_iter (n : ℕ) : (initCtrl n).iter = 0 := by rfl
@[simp] theorem initCtrl_round (n : ℕ) : (initCtrl n).round = 0 := by rfl
@[simp] theorem initCtrl_activeSet (n : ℕ) : (initCtrl n).activeSet = ∅ := by rfl
@[simp] theorem initCtrl_batch (n : ℕ) (i : Fin n) : (initCtrl n).batch i = 0 := by rfl
@[simp] theorem initCtrl_tableEvents (n : ℕ) (i : Fin n) : (initCtrl n).tableEvents i = ∅ := by rfl
@[simp] theorem initCtrl_bufferSet (n : ℕ) : (initCtrl n).bufferSet = ∅ := by rfl
@[simp] theorem initCtrl_bufferBatch (n : ℕ) (i : Fin n) : (initCtrl n).bufferBatch i = 0 := by rfl
@[simp] theorem initCtrl_bufferEvents (n : ℕ) (i : Fin n) :
    (initCtrl n).bufferEvents i = ∅ := by rfl
@[simp] theorem initCtrl_workerIter (n : ℕ) (i : Fin n) : (initCtrl n).workerIter i = 0 := by rfl
@[simp] theorem initCtrl_evalIter (n : ℕ) (i : Fin n) : (initCtrl n).evalIter i = 0 := by rfl

/-- Phase-1 stopping test with harmonic-mean threshold `sMin` (for `sMin = 1`, equivalent by
`one_le_harmonicMean_iff` to `S = [n]`; for `sMin = max 1 (σ^2 / (n * ε))`, gives the
universal-time variant of Appendix B.3). -/
def phase1Ready {n : ℕ} (sMin : ℝ) (b : Fin n → ℕ) : Bool :=
  decide (max 1 sMin ≤ harmonicMean b)

@[simp]
theorem phase1Ready_eq_true_iff {n : ℕ} {sMin : ℝ} {b : Fin n → ℕ} :
    phase1Ready sMin b = true ↔ max 1 sMin ≤ harmonicMean b := by
  rw [phase1Ready, decide_eq_true_iff]

@[simp]
theorem phase1Ready_eq_false_iff {n : ℕ} {sMin : ℝ} {b : Fin n → ℕ} :
    phase1Ready sMin b = false ↔ harmonicMean b < max 1 sMin := by
  rw [phase1Ready, decide_eq_false_iff_not, not_le]

/-- One-event deterministic control transition of Ringleader ASGD when arrival `e` arrives from
worker `j`. -/
def ctrlStep {n : ℕ} (sMin : ℝ) (st : RingleaderCtrl n) (e : ℕ) (j : Fin n) :
    RingleaderCtrl n :=
  if st.phase1 then
    let b' := Function.update st.batch j (st.batch j + 1)
    let ev' := Function.update st.tableEvents j (insert e (st.tableEvents j))
    let S' := insert j st.activeSet
    if phase1Ready sMin b' then
      let Srem := (Finset.univ : Finset (Fin n)).erase j
      let wIter' := Function.update st.workerIter j (st.iter + 1)
      if Srem = ∅ then
        { phase1 := true
          iter := st.iter + 1
          round := st.round + 1
          activeSet := ∅
          batch := fun _ ↦ 0
          tableEvents := fun _ ↦ ∅
          bufferSet := ∅
          bufferBatch := fun _ ↦ 0
          bufferEvents := fun _ ↦ ∅
          workerIter := wIter'
          evalIter := wIter' }
      else
        { phase1 := false
          iter := st.iter + 1
          round := st.round
          activeSet := Srem
          batch := b'
          tableEvents := ev'
          bufferSet := ∅
          bufferBatch := fun _ ↦ 0
          bufferEvents := fun _ ↦ ∅
          workerIter := wIter'
          evalIter := st.evalIter }
    else
      { st with
        activeSet := S'
        batch := b'
        tableEvents := ev' }
  else
    if j ∈ st.activeSet then
      let b' := Function.update st.batch j (st.batch j + 1)
      let ev' := Function.update st.tableEvents j (insert e (st.tableEvents j))
      let Srem := st.activeSet.erase j
      let wIter' := Function.update st.workerIter j (st.iter + 1)
      if Srem = ∅ then
        { phase1 := true
          iter := st.iter + 1
          round := st.round + 1
          activeSet := st.bufferSet
          batch := st.bufferBatch
          tableEvents := st.bufferEvents
          bufferSet := ∅
          bufferBatch := fun _ ↦ 0
          bufferEvents := fun _ ↦ ∅
          workerIter := wIter'
          evalIter := wIter' }
      else
        { st with
          iter := st.iter + 1
          activeSet := Srem
          batch := b'
          tableEvents := ev'
          workerIter := wIter' }
    else
      { st with
        bufferSet := insert j st.bufferSet
        bufferBatch := Function.update st.bufferBatch j (st.bufferBatch j + 1)
        bufferEvents := Function.update st.bufferEvents j (insert e (st.bufferEvents j)) }

theorem ctrlStep_def {n : ℕ} (sMin : ℝ) (st : RingleaderCtrl n) (e : ℕ) (j : Fin n) :
    ctrlStep sMin st e j =
      if st.phase1 then
        let b' := Function.update st.batch j (st.batch j + 1)
        let ev' := Function.update st.tableEvents j (insert e (st.tableEvents j))
        let S' := insert j st.activeSet
        if phase1Ready sMin b' then
          let Srem := (Finset.univ : Finset (Fin n)).erase j
          let wIter' := Function.update st.workerIter j (st.iter + 1)
          if Srem = ∅ then
            { phase1 := true
              iter := st.iter + 1
              round := st.round + 1
              activeSet := ∅
              batch := fun _ ↦ 0
              tableEvents := fun _ ↦ ∅
              bufferSet := ∅
              bufferBatch := fun _ ↦ 0
              bufferEvents := fun _ ↦ ∅
              workerIter := wIter'
              evalIter := wIter' }
          else
            { phase1 := false
              iter := st.iter + 1
              round := st.round
              activeSet := Srem
              batch := b'
              tableEvents := ev'
              bufferSet := ∅
              bufferBatch := fun _ ↦ 0
              bufferEvents := fun _ ↦ ∅
              workerIter := wIter'
              evalIter := st.evalIter }
        else
          { st with
            activeSet := S'
            batch := b'
            tableEvents := ev' }
      else
        if j ∈ st.activeSet then
          let b' := Function.update st.batch j (st.batch j + 1)
          let ev' := Function.update st.tableEvents j (insert e (st.tableEvents j))
          let Srem := st.activeSet.erase j
          let wIter' := Function.update st.workerIter j (st.iter + 1)
          if Srem = ∅ then
            { phase1 := true
              iter := st.iter + 1
              round := st.round + 1
              activeSet := st.bufferSet
              batch := st.bufferBatch
              tableEvents := st.bufferEvents
              bufferSet := ∅
              bufferBatch := fun _ ↦ 0
              bufferEvents := fun _ ↦ ∅
              workerIter := wIter'
              evalIter := wIter' }
          else
            { st with
              iter := st.iter + 1
              activeSet := Srem
              batch := b'
              tableEvents := ev'
              workerIter := wIter' }
        else
          { st with
            bufferSet := insert j st.bufferSet
            bufferBatch := Function.update st.bufferBatch j (st.bufferBatch j + 1)
            bufferEvents := Function.update st.bufferEvents j (insert e (st.bufferEvents j)) } := by
  rfl

/-- Deterministic control state after processing the first `e` arrival events `0, ..., e - 1`. -/
def ctrlTrace {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) : ℕ → RingleaderCtrl n
  | 0 => initCtrl n
  | e + 1 => ctrlStep sMin (ctrlTrace arrival sMin e) e (arrival e)

@[simp]
theorem ctrlTrace_zero {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) :
    ctrlTrace arrival sMin 0 = initCtrl n := by rfl

@[simp]
theorem ctrlTrace_succ {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (e : ℕ) :
    ctrlTrace arrival sMin (e + 1) = ctrlStep sMin (ctrlTrace arrival sMin e) e (arrival e) := by
  rfl

/-- Full stateful server configuration of Ringleader ASGD storing the model iterate `model`
(`x^k`), accumulated gradient sums `gradSum` (`G_i`), buffered gradient sums `bufferSum`
(`G_i^+`), and each worker's local model `workerModel` alongside the control state `ctrl`. -/
structure RingleaderServer (n d : ℕ) where
  /-- Underlying phase/counter/batch control state. -/
  ctrl : RingleaderCtrl n
  /-- Current server iterate `x^k ∈ ℝ^d`. -/
  model : EuclideanSpace ℝ (Fin d)
  /-- Accumulated stochastic gradient sum `G_i` in the main table. -/
  gradSum : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Buffered stochastic gradient sum `G_i^+` in the temporary table. -/
  bufferSum : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Model vector currently held by each worker `i`. -/
  workerModel : Fin n → EuclideanSpace ℝ (Fin d)

/-- Initial stateful server configuration at starting point `x₀ ∈ ℝ^d`. -/
def initServer {n d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) : RingleaderServer n d where
  ctrl := initCtrl n
  model := x₀
  gradSum := fun _ ↦ 0
  bufferSum := fun _ ↦ 0
  workerModel := fun _ ↦ x₀

@[simp] theorem initServer_ctrl {n d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    (initServer (n := n) x₀).ctrl = initCtrl n := by rfl
@[simp] theorem initServer_model {n d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    (initServer (n := n) x₀).model = x₀ := by rfl
@[simp] theorem initServer_gradSum {n d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (initServer (n := n) x₀).gradSum i = 0 := by rfl
@[simp] theorem initServer_bufferSum {n d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (initServer (n := n) x₀).bufferSum i = 0 := by rfl
@[simp] theorem initServer_workerModel {n d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (initServer (n := n) x₀).workerModel i = x₀ := by rfl

/-- One-arrival stateful server transition of Ringleader ASGD (Algorithms 1 and 2) with stepsize
`γ` and Phase-1 threshold `sMin` when worker `j` finishes computing on fresh sample `ξ`. -/
def serverStep {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (γ sMin : ℝ) (st : RingleaderServer n d) (e : ℕ) (j : Fin n) (ξ : Ξ) :
    RingleaderServer n d :=
  let g := sampleGrad loss j (st.workerModel j) ξ
  let ctrl' := ctrlStep sMin st.ctrl e j
  if st.ctrl.phase1 then
    let G' := Function.update st.gradSum j (st.gradSum j + g)
    let b' := Function.update st.ctrl.batch j (st.ctrl.batch j + 1)
    if phase1Ready sMin b' then
      let est := (n : ℝ)⁻¹ • ∑ i : Fin n, ((b' i : ℝ))⁻¹ • G' i
      let xNext := st.model - γ • est
      let wModel' := Function.update st.workerModel j xNext
      let Srem := (Finset.univ : Finset (Fin n)).erase j
      if Srem = ∅ then
        { ctrl := ctrl'
          model := xNext
          gradSum := fun _ ↦ 0
          bufferSum := fun _ ↦ 0
          workerModel := wModel' }
      else
        { ctrl := ctrl'
          model := xNext
          gradSum := G'
          bufferSum := fun _ ↦ 0
          workerModel := wModel' }
    else
      { st with ctrl := ctrl', gradSum := G' }
  else
    if j ∈ st.ctrl.activeSet then
      let G' := Function.update st.gradSum j (st.gradSum j + g)
      let b' := Function.update st.ctrl.batch j (st.ctrl.batch j + 1)
      let est := (n : ℝ)⁻¹ • ∑ i : Fin n, ((b' i : ℝ))⁻¹ • G' i
      let xNext := st.model - γ • est
      let wModel' := Function.update st.workerModel j xNext
      let Srem := st.ctrl.activeSet.erase j
      if Srem = ∅ then
        { ctrl := ctrl'
          model := xNext
          gradSum := st.bufferSum
          bufferSum := fun _ ↦ 0
          workerModel := wModel' }
      else
        { st with
          ctrl := ctrl'
          model := xNext
          gradSum := G'
          workerModel := wModel' }
    else
      { st with
        ctrl := ctrl'
        bufferSum := Function.update st.bufferSum j (st.bufferSum j + g) }

theorem serverStep_def {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (γ sMin : ℝ) (st : RingleaderServer n d) (e : ℕ) (j : Fin n) (ξ : Ξ) :
    serverStep loss γ sMin st e j ξ =
      let g := sampleGrad loss j (st.workerModel j) ξ
      let ctrl' := ctrlStep sMin st.ctrl e j
      if st.ctrl.phase1 then
        let G' := Function.update st.gradSum j (st.gradSum j + g)
        let b' := Function.update st.ctrl.batch j (st.ctrl.batch j + 1)
        if phase1Ready sMin b' then
          let est := (n : ℝ)⁻¹ • ∑ i : Fin n, ((b' i : ℝ))⁻¹ • G' i
          let xNext := st.model - γ • est
          let wModel' := Function.update st.workerModel j xNext
          let Srem := (Finset.univ : Finset (Fin n)).erase j
          if Srem = ∅ then
            { ctrl := ctrl'
              model := xNext
              gradSum := fun _ ↦ 0
              bufferSum := fun _ ↦ 0
              workerModel := wModel' }
          else
            { ctrl := ctrl'
              model := xNext
              gradSum := G'
              bufferSum := fun _ ↦ 0
              workerModel := wModel' }
        else
          { st with
            ctrl := ctrl'
            gradSum := G' }
      else
        if j ∈ st.ctrl.activeSet then
          let G' := Function.update st.gradSum j (st.gradSum j + g)
          let b' := Function.update st.ctrl.batch j (st.ctrl.batch j + 1)
          let est := (n : ℝ)⁻¹ • ∑ i : Fin n, ((b' i : ℝ))⁻¹ • G' i
          let xNext := st.model - γ • est
          let wModel' := Function.update st.workerModel j xNext
          let Srem := st.ctrl.activeSet.erase j
          if Srem = ∅ then
            { ctrl := ctrl'
              model := xNext
              gradSum := st.bufferSum
              bufferSum := fun _ ↦ 0
              workerModel := wModel' }
          else
            { st with
              ctrl := ctrl'
              model := xNext
              gradSum := G'
              workerModel := wModel' }
        else
          { st with
            ctrl := ctrl'
            bufferSum := Function.update st.bufferSum j (st.bufferSum j + g) } := by
  rfl

/-- Stateful server trajectory on sample path `ω : ℕ → Ξ`. -/
def serverTrace {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Ξ) : ℕ → RingleaderServer n d
  | 0 => initServer x₀
  | e + 1 => serverStep loss γ sMin (serverTrace loss arrival γ sMin x₀ ω e) e (arrival e) (ω e)

@[simp]
theorem serverTrace_zero {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Ξ) :
    serverTrace loss arrival γ sMin x₀ ω 0 = initServer x₀ := by rfl

@[simp]
theorem serverTrace_succ {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Ξ) (e : ℕ) :
    serverTrace loss arrival γ sMin x₀ ω (e + 1) =
      serverStep loss γ sMin (serverTrace loss arrival γ sMin x₀ ω e) e (arrival e) (ω e) := by
  rfl

@[simp]
theorem serverTrace_ctrl {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Ξ) (e : ℕ) :
    (serverTrace loss arrival γ sMin x₀ ω e).ctrl = ctrlTrace arrival sMin e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [serverTrace_succ, ctrlTrace_succ, serverStep_def]
    split_ifs <;> simp [ih]

/-- Canonical infinite-product probability measure `∏_{e : ℕ} μ (arrival e)` on sample paths
`ω : ℕ → Ξ` where arrival `e` draws an independent fresh sample from `μ (arrival e)`. -/
def sampleMeasure {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (arrival : ℕ → Fin n) (μ : Fin n → Measure Ξ) : Measure (ℕ → Ξ) :=
  Measure.infinitePi (fun e : ℕ ↦ μ (arrival e))

theorem sampleMeasure_def {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (arrival : ℕ → Fin n) (μ : Fin n → Measure Ξ) :
    sampleMeasure arrival μ = Measure.infinitePi (fun e : ℕ ↦ μ (arrival e)) := by rfl

instance instIsProbabilityMeasureSampleMeasure {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (arrival : ℕ → Fin n) (μ : Fin n → Measure Ξ) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (sampleMeasure arrival μ) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Arrival event index `e_k` at which global iteration `k` executes (`iter` advances from `k`
to `k + 1`). -/
def stepEvent {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : ℕ :=
  sInf {e : ℕ | k + 1 ≤ (ctrlTrace arrival sMin (e + 1)).iter}

theorem stepEvent_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    stepEvent arrival sMin k =
      sInf {e : ℕ | k + 1 ≤ (ctrlTrace arrival sMin (e + 1)).iter} := by rfl

/-- Batch size `b_i^k` of worker `i` in the main gradient table when iteration `k` executes. -/
def batchSize {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : Fin n → ℕ :=
  let ek := stepEvent arrival sMin k
  let st := ctrlTrace arrival sMin ek
  Function.update st.batch (arrival ek) (st.batch (arrival ek) + 1)

theorem batchSize_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    batchSize arrival sMin k =
      let ek := stepEvent arrival sMin k
      let st := ctrlTrace arrival sMin ek
      Function.update st.batch (arrival ek) (st.batch (arrival ek) + 1) := by rfl

/-- Set of arrival event indices stored in worker `i`'s main gradient table entry when iteration
`k` executes. -/
def stepTableEvents {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : Fin n → Finset ℕ :=
  let ek := stepEvent arrival sMin k
  let st := ctrlTrace arrival sMin ek
  Function.update st.tableEvents (arrival ek) (insert ek (st.tableEvents (arrival ek)))

theorem stepTableEvents_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    stepTableEvents arrival sMin k =
      let ek := stepEvent arrival sMin k
      let st := ctrlTrace arrival sMin ek
      Function.update st.tableEvents (arrival ek) (insert ek (st.tableEvents (arrival ek))) := by
  rfl

/-- Model iterate index `k - δ_i^k` at which worker `i`'s gradients in the table at iteration `k`
were computed. -/
def evalIterAt {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : Fin n → ℕ :=
  (ctrlTrace arrival sMin (stepEvent arrival sMin k)).evalIter

theorem evalIterAt_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    evalIterAt arrival sMin k =
      (ctrlTrace arrival sMin (stepEvent arrival sMin k)).evalIter := by rfl

/-- Gradient delay `δ_i^k = k - evalIterAt k i` experienced by worker `i` at iteration `k`. -/
def iterDelay {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) (i : Fin n) : ℕ :=
  k - evalIterAt arrival sMin k i

@[simp]
theorem iterDelay_apply {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) (i : Fin n) :
    iterDelay arrival sMin k i = k - evalIterAt arrival sMin k i := by rfl

/-- Harmonic mean `B^k = (n⁻¹ * ∑_i (b_i^k)⁻¹)⁻¹` of batch sizes at iteration `k`. -/
def harmonicBatch {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) : ℝ :=
  harmonicMean (batchSize arrival sMin k)

@[simp]
theorem harmonicBatch_apply {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    harmonicBatch arrival sMin k = harmonicMean (batchSize arrival sMin k) := by rfl

/-- Infimum harmonic-mean batch size `B = inf_{k ≥ 0} B^k` across all iterations. -/
def infHarmonicBatch {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) : ℝ :=
  sInf (Set.range (harmonicBatch arrival sMin))

theorem infHarmonicBatch_def {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) :
    infHarmonicBatch arrival sMin = sInf (Set.range (harmonicBatch arrival sMin)) := by rfl

theorem bddBelow_range_harmonicBatch {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) :
    BddBelow (Set.range (harmonicBatch arrival sMin)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact harmonicMean_nonneg _⟩

theorem infHarmonicBatch_le {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ) :
    infHarmonicBatch arrival sMin ≤ harmonicBatch arrival sMin k :=
  csInf_le (bddBelow_range_harmonicBatch arrival sMin) ⟨k, rfl⟩

theorem le_infHarmonicBatch {n : ℕ} {arrival : ℕ → Fin n} {sMin C : ℝ}
    (h : ∀ k : ℕ, C ≤ harmonicBatch arrival sMin k) :
    C ≤ infHarmonicBatch arrival sMin :=
  le_csInf ⟨harmonicBatch arrival sMin 0, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact h k)

theorem infHarmonicBatch_nonneg {n : ℕ} (arrival : ℕ → Fin n) (sMin : ℝ) :
    0 ≤ infHarmonicBatch arrival sMin :=
  le_infHarmonicBatch fun _ ↦ harmonicMean_nonneg _

/-- Iterate sequence `x^k` of Ringleader ASGD read off from the server state machine. -/
def ringleaderIter {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  if k = 0 then x₀
  else (serverTrace loss arrival γ sMin x₀ ω (stepEvent arrival sMin (k - 1) + 1)).model

theorem ringleaderIter_def {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → Ξ) :
    ringleaderIter loss arrival γ sMin x₀ k ω =
      if k = 0 then x₀
      else (serverTrace loss arrival γ sMin x₀ ω (stepEvent arrival sMin (k - 1) + 1)).model := by
  rfl

/-- Aggregated stochastic gradient estimator `ḡ^k` used by Ringleader ASGD at iteration `k`. -/
def ringleaderGradEst {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    ((batchSize arrival sMin k i : ℝ))⁻¹ •
      ∑ e ∈ stepTableEvents arrival sMin k i,
        sampleGrad loss i
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω) (ω e)

theorem ringleaderGradEst_def {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → Ξ) :
    ringleaderGradEst loss arrival γ sMin x₀ k ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((batchSize arrival sMin k i : ℝ))⁻¹ •
          ∑ e ∈ stepTableEvents arrival sMin k i,
            sampleGrad loss i
              (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω) (ω e) := by
  rfl

@[simp]
theorem ringleaderIter_zero {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Ξ) :
    ringleaderIter loss arrival γ sMin x₀ 0 ω = x₀ := by rfl

@[simp]
theorem ringleaderIter_succ_eq_model {n d : ℕ} {Ξ : Type*}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (arrival : ℕ → Fin n) (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → Ξ) :
    ringleaderIter loss arrival γ sMin x₀ (k + 1) ω =
      (serverTrace loss arrival γ sMin x₀ ω (stepEvent arrival sMin k + 1)).model := by
  rfl

end Papers.arxiv_2509_22860

end
