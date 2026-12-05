module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Novak, Andrzej Gnatowski, Premysl
   Sucha, "Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient
   Turnaround Time", arXiv:2512.06820 (v2), https://arxiv.org/abs/2512.06820, DOI:
   https://doi.org/10.1007/s10729-026-09756-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06820.Defs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete-Event Simulation, Priority-FIFO Batching, and Online Policies

Formalization of Sections 4.1–4.3 of `arXiv:2512.06820v2`: the discrete-event simulation state
machine (Figure 4.1), priority-FIFO sample selection, the threshold-based policy (`2` min vital /
`4` min non-vital timeout, Section 4.2), the look-ahead policy rules `(a)–(c)` with consideration
age filtering (`d`, Section 4.3), and exact counterexample witnesses from Figures 4.2 and 4.3
(including bimodal transport uncertainty).

## Main declarations

- `priorityFifoLe`, `selectPriorityFifoBatch`: priority-first (`vital > statim > routine`),
  arrival-time FIFO selection up to capacity `cap`, with size, subset, nodup, and no-inversion
  priority optimality guarantees.
- `isCentrifugeIdle`, `thresholdStep`: DES idle predicate and threshold-based centrifuge dispatch
  rule (Section 4.2).
- `isUnderConsideration`, `consideredVitals`, `lookAheadStep`: look-ahead consideration filter and
  dispatch rules `(a)–(c)` (Section 4.3).
- `thresholdEarlyLaunchWitness`: formal witness from Figure 4.2 showing zero-lookahead
  threshold dispatching triggers early and increases TAT vs. waiting for a transiting vital sample.
- `centrifugeLateBimodalWitness`: formal deterministic and bimodal stochastic witnesses from
  Figure 4.3 demonstrating why rule-based look-ahead without transport distributions is
  suboptimal across both regimes.

## Source correspondence

- Section 4.1, Figure 4.1 (`main_arxiv.tex` L457–556).
- Section 4.2, Figure 4.2 (`main_arxiv.tex` L557–621).
- Section 4.3, Figure 4.3 (`main_arxiv.tex` L622–724).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

/-! ### Priority-FIFO sample selection -/

section PriorityFifo

/-- Boolean comparison order for Priority-FIFO batch filling: higher clinical priority comes first,
with ties broken by earlier laboratory arrival time (`a_j ≤ a_{j'}`). -/
noncomputable def priorityFifoLe {J : Type*} (sample : J → LabSample) (a b : J) : Bool := by
  classical
  exact decide ((sample b).priority < (sample a).priority ∨
    ((sample a).priority = (sample b).priority ∧ (sample a).arrival ≤ (sample b).arrival))

lemma priorityFifoLe_iff {J : Type*} (sample : J → LabSample) (a b : J) :
    priorityFifoLe sample a b = true ↔
      (sample b).priority < (sample a).priority ∨
        ((sample a).priority = (sample b).priority ∧ (sample a).arrival ≤ (sample b).arrival) := by
  classical
  simp [priorityFifoLe]

lemma priorityFifoLe_total {J : Type*} (sample : J → LabSample) (a b : J) :
    (priorityFifoLe sample a b || priorityFifoLe sample b a) = true := by
  rw [Bool.or_eq_true, priorityFifoLe_iff, priorityFifoLe_iff]
  rcases lt_trichotomy (sample a).priority (sample b).priority with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total (sample a).arrival (sample b).arrival with ha | hb
    · exact Or.inl (Or.inr ⟨heq, ha⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hb⟩)
  · exact Or.inl (Or.inl hgt)

lemma priorityFifoLe_trans {J : Type*} (sample : J → LabSample) {a b c : J}
    (hab : priorityFifoLe sample a b = true) (hbc : priorityFifoLe sample b c = true) :
    priorityFifoLe sample a c = true := by
  rw [priorityFifoLe_iff] at hab hbc ⊢
  rcases hab with habP | ⟨habE, habA⟩ <;> rcases hbc with hbcP | ⟨hbcE, hbcA⟩
  · exact Or.inl (lt_trans hbcP habP)
  · exact Or.inl (hbcE ▸ habP)
  · exact Or.inl (habE ▸ hbcP)
  · exact Or.inr ⟨habE.trans hbcE, habA.trans hbcA⟩

/-- Priority-FIFO batch selector (`L568`, `L868`): sorts available samples by priority descending
(`vital`, then `statim`, then `routine`), breaking ties by arrival time ascending, and takes at
most `cap` samples. -/
noncomputable def selectPriorityFifoBatch {J : Type*} (sample : J → LabSample)
    (cap : ℕ) (avail : List J) : List J :=
  (avail.mergeSort (priorityFifoLe sample)).take cap

lemma selectPriorityFifoBatch_def {J : Type*} (sample : J → LabSample)
    (cap : ℕ) (avail : List J) :
    selectPriorityFifoBatch sample cap avail =
      (avail.mergeSort (priorityFifoLe sample)).take cap := rfl

/-- Selected batch size equals `min cap avail.length` (hence at most `cap`). -/
theorem selectPriorityFifoBatch_length {J : Type*} (sample : J → LabSample)
    (cap : ℕ) (avail : List J) :
    (selectPriorityFifoBatch sample cap avail).length = min cap avail.length := by
  rw [selectPriorityFifoBatch, List.length_take,
    (List.mergeSort_perm avail (priorityFifoLe sample)).length_eq]

/-- Selected batch size is bounded by `cap`. -/
theorem selectPriorityFifoBatch_length_le {J : Type*} (sample : J → LabSample)
    (cap : ℕ) (avail : List J) :
    (selectPriorityFifoBatch sample cap avail).length ≤ cap := by
  rw [selectPriorityFifoBatch_length]
  exact min_le_left _ _

/-- Every sample in `selectPriorityFifoBatch` belongs to `avail`. -/
theorem selectPriorityFifoBatch_subset {J : Type*} (sample : J → LabSample)
    (cap : ℕ) (avail : List J) :
    selectPriorityFifoBatch sample cap avail ⊆ avail := by
  intro x hx
  have hx' := List.mem_of_mem_take hx
  exact (List.mergeSort_perm avail (priorityFifoLe sample)).mem_iff.mp hx'

/-- Duplicate-freeness is preserved by `selectPriorityFifoBatch`. -/
theorem selectPriorityFifoBatch_nodup {J : Type*} (sample : J → LabSample)
    (cap : ℕ) {avail : List J} (hnd : avail.Nodup) :
    (selectPriorityFifoBatch sample cap avail).Nodup := by
  rw [selectPriorityFifoBatch]
  exact ((List.mergeSort_perm avail (priorityFifoLe sample)).nodup_iff.mpr hnd).take

/-- Priority-FIFO no-inversion theorem: every sample `x` selected into the batch dominates every
sample `y ∈ avail` outside the batch in `(priority descending, arrival ascending)` order. -/
theorem selectPriorityFifoBatch_no_inversion {J : Type*} (sample : J → LabSample)
    (cap : ℕ) {avail : List J}
    {x y : J} (hx : x ∈ selectPriorityFifoBatch sample cap avail)
    (hy : y ∈ avail) (hy_not : y ∉ selectPriorityFifoBatch sample cap avail) :
    (sample y).priority < (sample x).priority ∨
      ((sample x).priority = (sample y).priority ∧ (sample x).arrival ≤ (sample y).arrival) := by
  let L := avail.mergeSort (priorityFifoLe sample)
  have hperm : L.Perm avail := List.mergeSort_perm avail (priorityFifoLe sample)
  have hpw : L.Pairwise (fun a b ↦ priorityFifoLe sample a b = true) :=
    List.pairwise_mergeSort (le := priorityFifoLe sample)
      (fun _ _ _ h1 h2 ↦ priorityFifoLe_trans sample h1 h2)
      (priorityFifoLe_total sample) avail
  have hyL : y ∈ L := hperm.mem_iff.mpr hy
  have hx_take : x ∈ L.take cap := hx
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx_take
  obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hyL
  have hi_cap : i < cap := lt_of_lt_of_le hi (List.length_take_le cap L)
  have hiL : i < L.length := lt_of_lt_of_le hi (List.length_take_le' cap L)
  have hj_ge_cap : cap ≤ j := by
    by_contra hj_lt
    have hj_lt' : j < cap := not_le.mp hj_lt
    have hj_take : j < (L.take cap).length := by rw [List.length_take]; exact lt_min hj_lt' hj
    have hget : (L.take cap)[j]'hj_take = L[j]'hj := List.getElem_take
    rw [hyj] at hget
    exact hy_not (hget ▸ List.getElem_mem hj_take)
  have hij : i < j := lt_of_lt_of_le hi_cap hj_ge_cap
  have hle_rel : priorityFifoLe sample L[i] L[j] = true :=
    (List.pairwise_iff_getElem.mp hpw) i j hiL hj hij
  have hxi' : L[i] = x := by
    have hget : (L.take cap)[i]'hi = L[i]'hiL := List.getElem_take
    exact hget.symm.trans hxi
  rw [hxi', hyj, priorityFifoLe_iff] at hle_rel
  exact hle_rel

/-- Whenever `avail` is nonempty and `0 < cap`, `selectPriorityFifoBatch` picks a nonempty batch.
-/
theorem selectPriorityFifoBatch_ne_nil {J : Type*} (sample : J → LabSample)
    {cap : ℕ} (hcap : 0 < cap) {avail : List J} (hne : avail ≠ []) :
    selectPriorityFifoBatch sample cap avail ≠ [] := by
  intro hnil
  have hlen := selectPriorityFifoBatch_length sample cap avail
  rw [hnil, List.length_nil] at hlen
  have hpos : 0 < avail.length := List.length_pos_of_ne_nil hne
  omega

end PriorityFifo

/-! ### DES idle state, threshold-based policy, and look-ahead policy -/

section DispatchPolicies

/-- Centrifuge idle predicate at simulation clock `st.now` (Section 4.1). -/
noncomputable def isCentrifugeIdle {J : Type*}
    (spec : CentrifugeSpec) (st : DESState J) : Bool := by
  classical
  exact !st.hasStartedOnce || decide (st.lastBatchStart + spec.cycleTime ≤ st.now)

lemma isCentrifugeIdle_iff {J : Type*} (spec : CentrifugeSpec) (st : DESState J) :
    isCentrifugeIdle spec st = true ↔
      (st.hasStartedOnce = false ∨ st.lastBatchStart + spec.cycleTime ≤ st.now) := by
  classical
  simp [isCentrifugeIdle, Bool.or_eq_true]

/-- Active idle timeout for a threshold policy (Section 4.2): uses `vitalTimeout` whenever at
least one `vital` sample is available, otherwise `nonVitalTimeout`. -/
noncomputable def thresholdActiveTimeout {J : Type*} (sample : J → LabSample)
    (vitalTimeout nonVitalTimeout : ℝ) (avail : List J) : ℝ :=
  if avail.any fun j ↦ decide ((sample j).priority = .vital) then vitalTimeout
  else nonVitalTimeout

lemma thresholdActiveTimeout_def {J : Type*} (sample : J → LabSample)
    (vitalTimeout nonVitalTimeout : ℝ) (avail : List J) :
    thresholdActiveTimeout sample vitalTimeout nonVitalTimeout avail =
      if avail.any fun j ↦ decide ((sample j).priority = .vital) then vitalTimeout
      else nonVitalTimeout := rfl

/-- Threshold-based DES dispatching policy (Section 4.2, `L557–569`). -/
noncomputable def thresholdStep {J : Type*} (sample : J → LabSample) (spec : CentrifugeSpec)
    (vitalTimeout nonVitalTimeout lastArr : ℝ) (st : DESState J) : DispatchAction J := by
  classical
  let tout := thresholdActiveTimeout sample vitalTimeout nonVitalTimeout st.available
  exact if isCentrifugeIdle spec st && !st.available.isEmpty then
    if decide (spec.capacity ≤ st.available.length) || decide (lastArr + tout ≤ st.now) then
      .startBatch (selectPriorityFifoBatch sample spec.capacity st.available)
    else
      .scheduleWakeup (lastArr + tout)
  else
    .wait

lemma thresholdStep_def {J : Type*} (sample : J → LabSample) (spec : CentrifugeSpec)
    (vitalTimeout nonVitalTimeout lastArr : ℝ) (st : DESState J) :
    thresholdStep sample spec vitalTimeout nonVitalTimeout lastArr st =
      let tout := thresholdActiveTimeout sample vitalTimeout nonVitalTimeout st.available
      if isCentrifugeIdle spec st && !st.available.isEmpty then
        if decide (spec.capacity ≤ st.available.length) ||
            @decide (lastArr + tout ≤ st.now) (Classical.propDecidable _) then
          .startBatch (selectPriorityFifoBatch sample spec.capacity st.available)
        else
          .scheduleWakeup (lastArr + tout)
      else
        .wait := rfl

/-- Any batch started by `thresholdStep` respects centrifuge capacity `spec.capacity`. -/
theorem thresholdStep_batch_card_le {J : Type*} (sample : J → LabSample) (spec : CentrifugeSpec)
    (vitalTimeout nonVitalTimeout lastArr : ℝ) (st : DESState J) {batch : List J}
    (h : thresholdStep sample spec vitalTimeout nonVitalTimeout lastArr st = .startBatch batch) :
    batch.length ≤ spec.capacity := by
  classical
  dsimp only [thresholdStep] at h
  split_ifs at h; cases h
  exact selectPriorityFifoBatch_length_le sample spec.capacity st.available

/-- Consideration predicate for look-ahead dispatching (Section 4.3, `L626`): transiting `vital`
samples registered at least `minAge` seconds before `now` (`regTime + minAge ≤ now < arrival`). -/
def isUnderConsideration {J : Type*} (sample : J → LabSample)
    (minAge now : ℝ) (j : J) : Prop :=
  (sample j).priority = .vital ∧ (sample j).regTime + minAge ≤ now ∧ now < (sample j).arrival

lemma isUnderConsideration_def {J : Type*} (sample : J → LabSample) (minAge now : ℝ) (j : J) :
    isUnderConsideration sample minAge now j =
      ((sample j).priority = .vital ∧ (sample j).regTime + minAge ≤ now ∧
        now < (sample j).arrival) := rfl

@[simp, grind =]
lemma isUnderConsideration_iff {J : Type*} (sample : J → LabSample) (minAge now : ℝ) (j : J) :
    isUnderConsideration sample minAge now j ↔
      (sample j).priority = .vital ∧ (sample j).regTime + minAge ≤ now ∧
        now < (sample j).arrival := Iff.rfl

/-- List of in-transit samples in `st.inTransit` currently under consideration with age filter
`minAge`. -/
noncomputable def consideredVitals {J : Type*} (sample : J → LabSample)
    (minAge : ℝ) (st : DESState J) : List J := by
  classical
  exact st.inTransit.filter fun j ↦ decide (isUnderConsideration sample minAge st.now j)

lemma consideredVitals_def {J : Type*} (sample : J → LabSample) (minAge : ℝ) (st : DESState J) :
    consideredVitals sample minAge st =
      st.inTransit.filter fun j ↦
        @decide (isUnderConsideration sample minAge st.now j) (Classical.propDecidable _) := rfl

/-- When `minAge = 0` and all samples in `st.inTransit` have `regTime ≤ st.now < arrival`, every
transiting vital sample is under consideration (`L626`). -/
theorem mem_consideredVitals_zero_iff {J : Type*} (sample : J → LabSample) (st : DESState J)
    (hreg : ∀ j ∈ st.inTransit, (sample j).regTime ≤ st.now ∧ st.now < (sample j).arrival)
    {j : J} :
    j ∈ consideredVitals sample 0 st ↔ j ∈ st.inTransit ∧ (sample j).priority = .vital := by
  classical
  simp only [consideredVitals, List.mem_filter, decide_eq_true_eq, isUnderConsideration_iff,
    add_zero]
  constructor
  · rintro ⟨hj, hp, _⟩; exact ⟨hj, hp⟩
  · rintro ⟨hj, hp⟩
    exact ⟨hj, hp, (hreg j hj).1, (hreg j hj).2⟩

/-- Look-ahead DES dispatching policy (Section 4.3, `L631`): when idle with available
samples, launches if (a) a vital is available and `consideredVitals` is empty, (b) timeout elapsed
and `consideredVitals` is empty, (c) timeout elapsed and a vital is available, or capacity is full.
-/
noncomputable def lookAheadStep {J : Type*} (sample : J → LabSample) (spec : CentrifugeSpec)
    (vitalTimeout nonVitalTimeout minAge lastArr : ℝ) (st : DESState J) : DispatchAction J := by
  classical
  let availVital := st.available.any fun j ↦ decide ((sample j).priority = .vital)
  let noConsid := (consideredVitals sample minAge st).isEmpty
  let tout := thresholdActiveTimeout sample vitalTimeout nonVitalTimeout st.available
  let timedOut := decide (lastArr + tout ≤ st.now)
  let full := decide (spec.capacity ≤ st.available.length)
  exact if isCentrifugeIdle spec st && !st.available.isEmpty then
    if full || (availVital && noConsid) || (timedOut && noConsid) || (timedOut && availVital) then
      .startBatch (selectPriorityFifoBatch sample spec.capacity st.available)
    else if !timedOut then
      .scheduleWakeup (lastArr + tout)
    else
      .wait
  else
    .wait

lemma lookAheadStep_def {J : Type*} (sample : J → LabSample) (spec : CentrifugeSpec)
    (vitalTimeout nonVitalTimeout minAge lastArr : ℝ) (st : DESState J) :
    lookAheadStep sample spec vitalTimeout nonVitalTimeout minAge lastArr st =
      let availVital := st.available.any fun j ↦ decide ((sample j).priority = .vital)
      let noConsid := (consideredVitals sample minAge st).isEmpty
      let tout := thresholdActiveTimeout sample vitalTimeout nonVitalTimeout st.available
      let timedOut := @decide (lastArr + tout ≤ st.now) (Classical.propDecidable _)
      let full := decide (spec.capacity ≤ st.available.length)
      if isCentrifugeIdle spec st && !st.available.isEmpty then
        if full || (availVital && noConsid) || (timedOut && noConsid) ||
            (timedOut && availVital) then
          .startBatch (selectPriorityFifoBatch sample spec.capacity st.available)
        else if !timedOut then
          .scheduleWakeup (lastArr + tout)
        else
          .wait
      else
        .wait := rfl

/-- Any batch started by `lookAheadStep` respects centrifuge capacity `spec.capacity`. -/
theorem lookAheadStep_batch_card_le {J : Type*} (sample : J → LabSample) (spec : CentrifugeSpec)
    (vitalTimeout nonVitalTimeout minAge lastArr : ℝ) (st : DESState J) {batch : List J}
    (h : lookAheadStep sample spec vitalTimeout nonVitalTimeout minAge lastArr st =
      .startBatch batch) :
    batch.length ≤ spec.capacity := by
  classical
  dsimp only [lookAheadStep] at h
  split_ifs at h; cases h
  exact selectPriorityFifoBatch_length_le sample spec.capacity st.available

end DispatchPolicies

/-! ### Threshold and look-ahead suboptimality witnesses -/

section SuboptimalityWitnesses

/-- Early-launch inefficiency witness from Figure 4.2 (`main_arxiv.tex` L573–621):
sample `0` arrives at `8` min (`480` s) after draw at `1` min (`60` s), and sample `1` (`vital`) is
drawn at `3` min (`180` s) and arrives at `9.5` min (`570` s). A threshold policy with `60` s
timeout launches `{0}` at `t = 9` min (`540` s), forcing sample `1` to wait a full `15`-min cycle
(`TAT_0 + TAT_1 ≥ 4140` s), whereas look-ahead delays until `9.5` min (`570` s) and batches
`{0, 1}` together (`TAT_0 + TAT_1 = 3300` s, saving `840` s = `14` min). -/
theorem thresholdEarlyLaunchWitness :
    let sample : Fin 2 → LabSample := fun i ↦
      if i = 0 then
        { regTime := 60, transportTime := 420, procTime := 300, priority := .vital, ward := 0 }
      else
        { regTime := 180, transportTime := 390, procTime := 300, priority := .vital, ward := 0 }
    let st540 : DESState (Fin 2) :=
      { now := 540
        lastBatchStart := -900
        hasStartedOnce := false
        available := [0]
        inTransit := [1] }
    thresholdStep sample dxA5000Spec 60 240 480 st540 = .startBatch [0] ∧
      lookAheadStep sample dxA5000Spec 120 240 0 480 st540 = .scheduleWakeup 600 ∧
      (∀ t₁ ≥ (1440 : ℝ),
        (sample 0).patientTAT ((sample 0).completion 540 900) +
          (sample 1).patientTAT ((sample 1).completion t₁ 900) ≥ 4140) ∧
      ((sample 0).patientTAT ((sample 0).completion 570 900) +
        (sample 1).patientTAT ((sample 1).completion 570 900) = 3300) := by
  intro sample st540
  have hp0 : (sample 0).priority = .vital := by simp [sample]
  have htout : thresholdActiveTimeout sample 60 240 [0] = 60 := by
    simp [thresholdActiveTimeout, hp0]
  have htout2 : thresholdActiveTimeout sample 120 240 [0] = 120 := by
    simp [thresholdActiveTimeout, hp0]
  have hcons : consideredVitals sample 0 st540 = [1] := by
    classical
    simp [consideredVitals, isUnderConsideration, st540, sample, LabSample.arrival_apply]
    norm_num
  have hthresh : thresholdStep sample dxA5000Spec 60 240 480 st540 = .startBatch [0] := by
    classical
    simp only [thresholdStep, isCentrifugeIdle, st540, htout, Bool.not_false,
      List.isEmpty_cons, Bool.or_eq_true, decide_eq_true_eq, List.length_cons,
      List.length_nil, dxA5000Spec_capacity]
    have hle : (480 + 60 : ℝ) ≤ 540 := by norm_num
    simp [hle, selectPriorityFifoBatch]
  have hla : lookAheadStep sample dxA5000Spec 120 240 0 480 st540 = .scheduleWakeup 600 := by
    classical
    simp only [lookAheadStep, isCentrifugeIdle, st540, htout2, hcons, hp0,
      List.any_cons, List.any_nil, Bool.or_false, List.isEmpty_cons, Bool.not_false,
      decide_true, Bool.and_false, Bool.or_false]
    have hlt : ¬ ((56 : ℕ) ≤ 1) := by decide
    have hle : ¬ ((480 + 120 : ℝ) ≤ 540) := by norm_num
    simp [hlt, hle, dxA5000Spec_capacity]
    norm_num
  refine ⟨hthresh, hla, fun t₁ ht₁ ↦ ?_, ?_⟩
  · simp [sample, LabSample.patientTAT_apply, LabSample.completion_apply]
    linarith
  · simp [sample, LabSample.patientTAT_apply, LabSample.completion_apply]
    norm_num

/-- Late-launch vs. premature-launch bimodal witness from Figure 4.3 (`main_arxiv.tex`
L643–724): for arbitrary processing times `p₀, p₁ : ℝ`, sample `0` is drawn at `1` min (`60` s)
and arrives at `4.5` min (`270` s), while sample `1` is drawn at `3.5` min (`210` s) with
uncertain arrival time `a₁ ∈ {450, 1080}` (early mode `7.5` min vs. late mode `18` min,
`δ = 900` s):
1. When `a₁ = 1080` (late mode), immediate dispatch at `270` s followed by `1170` s strictly beats
   waiting until `1080` s (`2970 + p₀ + p₁ < 3690 + p₀ + p₁`, saving `720` s = `12` min).
2. When `a₁ = 450` (early mode), waiting until `450` s strictly beats immediate dispatch at
   `270` s (`2430 + p₀ + p₁ < 2970 + p₀ + p₁`, saving `540` s = `9` min).
3. Under the bimodal mixture assigning probability `q` to the late mode `1080` and `1 - q` to
   `450`, expected total TAT of waiting exceeds immediate dispatch if and only if `q > 3 / 7`. -/
theorem centrifugeLateBimodalWitness (p₀ p₁ q : ℝ) :
    let s0 : LabSample :=
      { regTime := 60, transportTime := 210, procTime := p₀, priority := .vital, ward := 0 }
    let s1Early : LabSample :=
      { regTime := 210, transportTime := 240, procTime := p₁, priority := .vital, ward := 0 }
    let s1Late : LabSample :=
      { regTime := 210, transportTime := 870, procTime := p₁, priority := .vital, ward := 0 }
    let tatImm : ℝ :=
      s0.patientTAT (s0.completion 270 900) + s1Late.patientTAT (s1Late.completion 1170 900)
    let tatWaitEarly : ℝ :=
      s0.patientTAT (s0.completion 450 900) + s1Early.patientTAT (s1Early.completion 450 900)
    let tatWaitLate : ℝ :=
      s0.patientTAT (s0.completion 1080 900) + s1Late.patientTAT (s1Late.completion 1080 900)
    tatImm = 2970 + p₀ + p₁ ∧
      tatWaitEarly = 2430 + p₀ + p₁ ∧
      tatWaitLate = 3690 + p₀ + p₁ ∧
      tatImm < tatWaitLate ∧ tatWaitEarly < tatImm ∧
      (tatImm < (1 - q) * tatWaitEarly + q * tatWaitLate ↔ 3 / 7 < q) := by
  intro s0 s1Early s1Late tatImm tatWaitEarly tatWaitLate
  have h1 : tatImm = 2970 + p₀ + p₁ := by
    simp only [tatImm, s0, s1Late, LabSample.patientTAT_apply, LabSample.completion_apply]
    ring
  have h2 : tatWaitEarly = 2430 + p₀ + p₁ := by
    simp only [tatWaitEarly, s0, s1Early, LabSample.patientTAT_apply, LabSample.completion_apply]
    ring
  have h3 : tatWaitLate = 3690 + p₀ + p₁ := by
    simp only [tatWaitLate, s0, s1Late, LabSample.patientTAT_apply, LabSample.completion_apply]
    ring
  refine ⟨h1, h2, h3, by linarith, by linarith, ?_⟩
  rw [h1, h2, h3]
  constructor <;> intro h <;> linarith

end SuboptimalityWitnesses

end Papers.arxiv_2512_06820
