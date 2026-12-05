module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svante Janson, "A note on Pólya urns: the
   winner may lead all the time", arXiv:2506.14859v1, https://arxiv.org/abs/2506.14859v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14859.Defs
public import Papers.arxiv_2506_14859.PureBirth

import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Embedded pure-birth clock race and exponential growth asymptotics

This file constructs the continuous-time pure-birth clock race for a finite-colour unfair Pólya
urn on the canonical product space `(ι → ℕ → ℝ, pbUrnMeasure ι)`, establishes measurability and
regularity of the clock-ring times `τ_n`, and transfers the single-colour pure-birth asymptotics
and limiting variable properties `(3)–(5)` to the embedded urn counts `pbUrnState`.

## Main declarations

* `Papers.«arxiv-2506.14859».pbUrnMeasure` — product probability measure giving each colour `i : ι`
  an independent `pbProb` sequence of `Exp(1)` clocks.
* `Papers.«arxiv-2506.14859».pbUrnCounts`, `Papers.«arxiv-2506.14859».pbUrnTime`,
  `Papers.«arxiv-2506.14859».pbUrnState`, `Papers.«arxiv-2506.14859».pbUrnWinner` — embedded jump
  counts, `n`-th clock-ring time `τ_n`, urn composition at step `n`, and winning colour at step `n`.
* `Papers.«arxiv-2506.14859».ae_tendsto_exp_mul_pbUrnState`,
  `Papers.«arxiv-2506.14859».ae_tendsto_ratio_pbUrnState_of_lt`,
  `Papers.«arxiv-2506.14859».ae_tendsto_ratio_pbUrnState_of_eq` — almost-sure exponential growth
  and colour-ratio convergence `(X_n j) / (X_n i) → 0` or `Y_j / Y_i`.
* `Papers.«arxiv-2506.14859».iIndepFun_pbLimit`,
  `Papers.«arxiv-2506.14859».hasLaw_pbLimit_eval` — mutual independence and marginal laws of the
  limiting random variables `Y_i`.

## Source correspondence

* Continuous-time branching construction and asymptotics `(3)–(5)` in the proof of the main
  theorem of `sjN17.tex`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_14859

/-! ### Canonical product probability space and clock-race simulator -/

/-- Canonical probability measure on `ι → ℕ → ℝ` giving each colour an independent `pbProb`
sequence of `Exp(1)` clocks. -/
@[expose] noncomputable def pbUrnMeasure (ι : Type*) : Measure (ι → ℕ → ℝ) :=
  Measure.infinitePi fun _ : ι ↦ pbProb

theorem pbUrnMeasure_def (ι : Type*) :
    pbUrnMeasure ι = Measure.infinitePi fun _ : ι ↦ pbProb := rfl

/-- `pbUrnMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasure_pbUrnMeasure (ι : Type*) :
    IsProbabilityMeasure (pbUrnMeasure ι) := by
  rw [pbUrnMeasure_def]
  infer_instance

private noncomputable def activeSet {ι : Type*} [Fintype ι] (x₀ : ι → ℕ) : Finset ι :=
  let _ := Classical.decEq ι
  Finset.univ.filter fun i ↦ 0 < x₀ i

private lemma mem_activeSet {ι : Type*} [Fintype ι] {x₀ : ι → ℕ} {i : ι} :
    i ∈ activeSet x₀ ↔ 0 < x₀ i := by
  classical
  simp [activeSet]

private lemma activeSet_nonempty_iff {ι : Type*} [Fintype ι] {x₀ : ι → ℕ} :
    (activeSet x₀).Nonempty ↔ ∃ i, 0 < x₀ i := by
  simp only [Finset.Nonempty, mem_activeSet]

private noncomputable def minActiveCandidates {ι : Type*} [Fintype ι] (x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (t : ι → ℝ≥0) : Finset (Fin (Fintype.card ι)) :=
  let e := Fintype.equivFin ι
  ((activeSet x₀).image e).filter fun p ↦ t (e.symm p) = (activeSet x₀).inf' hA t

private lemma minActiveCandidates_nonempty {ι : Type*} [Fintype ι] (x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (t : ι → ℝ≥0) :
    (minActiveCandidates x₀ hA t).Nonempty := by
  obtain ⟨i, hi, hit⟩ := Finset.exists_mem_eq_inf' hA t
  refine ⟨Fintype.equivFin ι i, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hi, ?_⟩⟩
  simpa [Equiv.symm_apply_apply] using hit.symm

private noncomputable def nextMinColour {ι : Type*} [Fintype ι] (x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (t : ι → ℝ≥0) : ι :=
  (Fintype.equivFin ι).symm
    ((minActiveCandidates x₀ hA t).min' (minActiveCandidates_nonempty x₀ hA t))

private lemma nextMinColour_mem {ι : Type*} [Fintype ι] (x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (t : ι → ℝ≥0) :
    nextMinColour x₀ hA t ∈ activeSet x₀ := by
  have hmem := (Finset.mem_filter.1
    (Finset.min'_mem _ (minActiveCandidates_nonempty x₀ hA t))).1
  obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.1 hmem
  dsimp only [nextMinColour]
  rwa [← hj_eq, Equiv.symm_apply_apply]

private lemma nextMinColour_le {ι : Type*} [Fintype ι] (x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (t : ι → ℝ≥0) {j : ι} (hj : j ∈ activeSet x₀) :
    t (nextMinColour x₀ hA t) ≤ t j := by
  have heq : t (nextMinColour x₀ hA t) = (activeSet x₀).inf' hA t :=
    (Finset.mem_filter.1 (Finset.min'_mem _ (minActiveCandidates_nonempty x₀ hA t))).2
  rw [heq]
  exact Finset.inf'_le t hj

private lemma eq_nextMinColour_of_strict {ι : Type*} [Fintype ι] (x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) {t : ι → ℝ≥0} {i : ι} (hi : i ∈ activeSet x₀)
    (hstrict : ∀ j ∈ activeSet x₀, j ≠ i → t i < t j) :
    nextMinColour x₀ hA t = i := by
  have hm := nextMinColour_mem x₀ hA t
  by_contra hne
  exact not_lt_of_ge (nextMinColour_le x₀ hA t hi) (hstrict _ hm hne)

private lemma measurableSet_nextMinColour_eq {ι : Type*} [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] (x₀ : ι → ℕ) (hA : (activeSet x₀).Nonempty) {f : ι → Ω → ℝ≥0}
    (hf : ∀ i, Measurable (f i)) (i : ι) :
    MeasurableSet {ω : Ω | nextMinColour x₀ hA (fun j ↦ f j ω) = i} := by
  classical
  by_cases hi : i ∈ activeSet x₀
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let AFin : Finset (Fin (Fintype.card ι)) := (activeSet x₀).image e
    let p : Fin (Fintype.card ι) := e i
    have hiff : ∀ t : ι → ℝ≥0, nextMinColour x₀ hA t = i ↔
        (∀ j ∈ activeSet x₀, t i ≤ t j) ∧
          (∀ q ∈ AFin, q < p → t i < t (e.symm q)) := fun t ↦ by
      set mval := (activeSet x₀).inf' hA t
      set S := minActiveCandidates x₀ hA t
      set hS := minActiveCandidates_nonempty x₀ hA t
      constructor
      · intro hmin
        have hp_min : S.min' hS = p := by simpa [nextMinColour, e] using congrArg e hmin
        have hp_mem := Finset.mem_filter.1 (hp_min ▸ Finset.min'_mem S hS)
        have hti : t i = mval := by
          simpa [p, e, Equiv.symm_apply_apply] using hp_mem.2
        refine ⟨fun j hj ↦ hti.symm ▸ Finset.inf'_le t hj, fun q hq hqp ↦ ?_⟩
        have hq_not : q ∉ S := fun hmem ↦
          not_le_of_gt hqp (hp_min ▸ Finset.min'_le S q hmem)
        have hne : t (e.symm q) ≠ mval := fun heq ↦
          hq_not (Finset.mem_filter.2 ⟨hq, heq⟩)
        have hmem_img : e.symm q ∈ activeSet x₀ := by
          obtain ⟨k, hk, hke⟩ := Finset.mem_image.1 hq
          rwa [← hke, Equiv.symm_apply_apply]
        exact lt_of_le_of_ne (hti.symm ▸ Finset.inf'_le t hmem_img)
          fun heq ↦ hne (heq.symm.trans hti)
      · rintro ⟨hle, hlt⟩
        have hti : t i = mval := le_antisymm (Finset.le_inf' hA t hle) (Finset.inf'_le t hi)
        have hp_mem : p ∈ S := Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem e hi, by simpa [p, e, Equiv.symm_apply_apply] using hti⟩
        have hp_min : S.min' hS = p := by
          refine (Finset.min'_eq_iff S hS p).2 ⟨hp_mem, fun q hq ↦ ?_⟩
          by_contra! hqp
          have hltq := hlt q (Finset.mem_filter.1 hq).1 hqp
          have hqq : t (e.symm q) = t i := (Finset.mem_filter.1 hq).2.trans hti.symm
          exact hltq.ne' hqq
        rw [nextMinColour, hp_min]
        exact Equiv.symm_apply_apply e i
    have hset : {ω : Ω | nextMinColour x₀ hA (fun j ↦ f j ω) = i} =
        (⋂ j ∈ activeSet x₀, {ω | f i ω ≤ f j ω}) ∩
          (⋂ q ∈ AFin.filter (· < p), {ω | f i ω < f (e.symm q) ω}) := by
      ext ω; simp [hiff (fun j ↦ f j ω)]
    rw [hset]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hf i) (hf j)).inter
      (Finset.measurableSet_biInter _ fun q _ ↦ measurableSet_lt (hf i) (hf (e.symm q)))
  · have hemp : {ω : Ω | nextMinColour x₀ hA (fun j ↦ f j ω) = i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hi (h ▸ nextMinColour_mem x₀ hA _)
    rw [hemp]; exact MeasurableSet.empty

private noncomputable def simStep {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (ω : ι → ℕ → ℝ) : ℕ → (ι → ℕ) × ℝ≥0
  | 0 => (0, 0)
  | n + 1 =>
    let _ := Classical.decEq ι
    let st := simStep m x₀ hA ω n
    let k := st.1
    let i₀ := nextMinColour x₀ hA (fun i ↦ pbArrival (x₀ i) (m i) (k i + 1) (ω i))
    (Function.update k i₀ (k i₀ + 1), pbArrival (x₀ i₀) (m i₀) (k i₀ + 1) (ω i₀))

/-- Cumulative per-colour jump counts after `n` clock rings in the embedded pure-birth urn. -/
noncomputable def pbUrnCounts {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ)
    (ω : ι → ℕ → ℝ) : ι → ℕ :=
  let _ := Classical.propDecidable
  if hA : (activeSet x₀).Nonempty then (simStep m x₀ hA ω n).1 else 0

/-- Time `τ_n` of the `n`-th clock ring in the embedded pure-birth urn (`τ_0 = 0`). -/
noncomputable def pbUrnTime {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ)
    (ω : ι → ℕ → ℝ) : ℝ≥0 :=
  let _ := Classical.propDecidable
  if hA : (activeSet x₀).Nonempty then (simStep m x₀ hA ω n).2 else 0

/-- Embedded Pólya urn composition after `n` clock rings (`x₀ i + k_n i * m i`). -/
@[expose] noncomputable def pbUrnState {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ)
    (ω : ι → ℕ → ℝ) (i : ι) : ℕ :=
  x₀ i + pbUrnCounts m x₀ n ω i * m i

/-- Winning colour of the `(n + 1)`-st clock race in the embedded pure-birth urn. -/
noncomputable def pbUrnWinner {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) : ι :=
  let hA := activeSet_nonempty_iff.2 hpos
  nextMinColour x₀ hA fun i ↦ pbArrival (x₀ i) (m i) (pbUrnCounts m x₀ n ω i + 1) (ω i)

@[simp]
theorem pbUrnCounts_zero {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnCounts m x₀ 0 ω = 0 := by
  classical
  by_cases hA : (activeSet x₀).Nonempty <;> simp [pbUrnCounts, hA, simStep]

@[simp]
theorem pbUrnTime_zero {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnTime m x₀ 0 ω = 0 := by
  classical
  by_cases hA : (activeSet x₀).Nonempty <;> simp [pbUrnTime, hA, simStep]

@[simp]
theorem pbUrnState_zero {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnState m x₀ 0 ω = x₀ := by
  funext i; simp [pbUrnState]

theorem pbUrnState_def {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ) (ω : ι → ℕ → ℝ) (i : ι) :
    pbUrnState m x₀ n ω i = x₀ i + pbUrnCounts m x₀ n ω i * m i := rfl

/-- The embedded urn state never falls below the initial count `x₀ i`. -/
theorem pbUrnState_le {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ) (ω : ι → ℕ → ℝ) (i : ι) :
    x₀ i ≤ pbUrnState m x₀ n ω i := by
  rw [pbUrnState_def]; exact Nat.le_add_right _ _

/-- When every colour initially has zero balls, all cumulative clock counts remain zero. -/
theorem pbUrnCounts_eq_zero_of_all_zero {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (hx₀ : ∀ i, x₀ i = 0) (n : ℕ) (ω : ι → ℕ → ℝ) : pbUrnCounts m x₀ n ω = 0 := by
  classical
  have hA : ¬ (activeSet x₀).Nonempty := fun h ↦ by
    obtain ⟨i, hi⟩ := activeSet_nonempty_iff.1 h
    exact (hx₀ i ▸ hi).false
  simp [pbUrnCounts, hA]

/-- The winning colour of each clock race has positive initial count. -/
theorem pbUrnWinner_pos {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) : 0 < x₀ (pbUrnWinner m x₀ hpos n ω) :=
  mem_activeSet.1 (nextMinColour_mem x₀ (activeSet_nonempty_iff.2 hpos) _)

/-- The next arrival time of `pbUrnWinner` minimizes the next arrival times over all active
colours. -/
theorem pbArrival_pbUrnWinner_le {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) {j : ι} (hj : 0 < x₀ j) :
    pbArrival (x₀ (pbUrnWinner m x₀ hpos n ω)) (m (pbUrnWinner m x₀ hpos n ω))
      (pbUrnCounts m x₀ n ω (pbUrnWinner m x₀ hpos n ω) + 1) (ω (pbUrnWinner m x₀ hpos n ω)) ≤
      pbArrival (x₀ j) (m j) (pbUrnCounts m x₀ n ω j + 1) (ω j) :=
  by
    simpa [pbUrnWinner] using
      nextMinColour_le x₀ (activeSet_nonempty_iff.2 hpos)
        (fun i ↦ pbArrival (x₀ i) (m i) (pbUrnCounts m x₀ n ω i + 1) (ω i))
        (mem_activeSet.2 hj)

/-- Characterizes `pbUrnWinner` when one active colour strictly precedes all other active colours'
next arrival times. -/
theorem eq_pbUrnWinner_of_strict {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) {i : ι} (hi : 0 < x₀ i)
    (hstrict : ∀ j, 0 < x₀ j → j ≠ i →
      pbArrival (x₀ i) (m i) (pbUrnCounts m x₀ n ω i + 1) (ω i) <
      pbArrival (x₀ j) (m j) (pbUrnCounts m x₀ n ω j + 1) (ω j)) :
    pbUrnWinner m x₀ hpos n ω = i :=
  eq_nextMinColour_of_strict x₀ (activeSet_nonempty_iff.2 hpos) (mem_activeSet.2 hi)
    fun j hj hne ↦ hstrict j (mem_activeSet.1 hj) hne

/-- Step recurrence for `pbUrnCounts`. -/
theorem pbUrnCounts_succ {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnCounts m x₀ (n + 1) ω =
      let _ := Classical.decEq ι
      Function.update (pbUrnCounts m x₀ n ω) (pbUrnWinner m x₀ hpos n ω)
        (pbUrnCounts m x₀ n ω (pbUrnWinner m x₀ hpos n ω) + 1) := by
  classical
  have hA : (activeSet x₀).Nonempty := activeSet_nonempty_iff.2 hpos
  ext j
  simp [pbUrnCounts, hA, simStep, pbUrnWinner]

/-- Step recurrence for `pbUrnTime` in terms of the winning colour's next arrival time. -/
theorem pbUrnTime_succ {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnTime m x₀ (n + 1) ω =
      pbArrival (x₀ (pbUrnWinner m x₀ hpos n ω)) (m (pbUrnWinner m x₀ hpos n ω))
        (pbUrnCounts m x₀ n ω (pbUrnWinner m x₀ hpos n ω) + 1)
        (ω (pbUrnWinner m x₀ hpos n ω)) := by
  classical
  have hA : (activeSet x₀).Nonempty := activeSet_nonempty_iff.2 hpos
  simp [pbUrnTime, hA, simStep, pbUrnWinner, pbUrnCounts]

/-- Step recurrence for `pbUrnState` in terms of `polyaAdd` and `pbUrnWinner`. -/
theorem pbUrnState_succ {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (n : ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnState m x₀ (n + 1) ω = polyaAdd m (pbUrnState m x₀ n ω) (pbUrnWinner m x₀ hpos n ω) := by
  classical
  funext k
  rw [pbUrnState_def, pbUrnCounts_succ m x₀ hpos n ω]
  by_cases hk : k = pbUrnWinner m x₀ hpos n ω
  · subst hk; rw [Function.update_self, polyaAdd_self, pbUrnState_def]; ring
  · rw [Function.update_of_ne hk, polyaAdd_of_ne _ _ hk, pbUrnState_def]

private lemma measurable_nextArrival_of_counts {ι : Type*} (x₀ m : ι → ℕ)
    {cnt : (ι → ℕ → ℝ) → ι → ℕ} (hcnt : Measurable cnt) (i : ι) :
    Measurable fun ω : ι → ℕ → ℝ ↦ pbArrival (x₀ i) (m i) (cnt ω i + 1) (ω i) := by
  intro s hs
  have hpre : (fun ω : ι → ℕ → ℝ ↦ pbArrival (x₀ i) (m i) (cnt ω i + 1) (ω i)) ⁻¹' s =
      ⋃ r : ℕ, ({ω | cnt ω i = r} ∩
        (fun ω ↦ pbArrival (x₀ i) (m i) (r + 1) (ω i)) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨r, hr, h⟩ ↦ hr ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun r ↦
    (((measurable_pi_apply i).comp hcnt) (measurableSet_singleton r)).inter
      (((measurable_pbArrival (x₀ i) (m i) (r + 1)).comp (measurable_pi_apply i)) hs)

private lemma measurable_simStep {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (hA : (activeSet x₀).Nonempty) (n : ℕ) :
    Measurable (fun ω ↦ (simStep m x₀ hA ω n).1) ∧
      Measurable (fun ω ↦ (simStep m x₀ hA ω n).2) := by
  classical
  induction n with
  | zero => simp [simStep, measurable_const]
  | succ n ih =>
    rcases ih with ⟨hk_m, _⟩
    have hki_m := measurable_nextArrival_of_counts x₀ m hk_m
    have hwin_m : ∀ i : ι, MeasurableSet
        {ω | nextMinColour x₀ hA
          (fun j ↦ pbArrival (x₀ j) (m j) ((simStep m x₀ hA ω n).1 j + 1) (ω j)) = i} :=
      measurableSet_nextMinColour_eq x₀ hA hki_m
    have hk_succ_m : Measurable fun ω ↦ (simStep m x₀ hA ω (n + 1)).1 := by
      rw [measurable_pi_iff]
      intro j
      refine measurable_to_countable' fun c ↦ ?_
      let win : (ι → ℕ → ℝ) → ι := fun ω ↦ nextMinColour x₀ hA
        (fun k ↦ pbArrival (x₀ k) (m k) ((simStep m x₀ hA ω n).1 k + 1) (ω k))
      have hpre : (fun ω : ι → ℕ → ℝ ↦ (simStep m x₀ hA ω (n + 1)).1 j) ⁻¹' {c} =
          ⋃ i : ι, ({ω | win ω = i} ∩
            {ω | (if j = i then (simStep m x₀ hA ω n).1 j + 1
              else (simStep m x₀ hA ω n).1 j) = c}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
          simStep, win]
        constructor
        · intro h
          refine ⟨win ω, rfl, ?_⟩
          by_cases hj : j = win ω
          · subst hj; simpa [win] using h
          · simpa [win, hj] using h
        · rintro ⟨i, hi, hc⟩
          rw [hi]
          by_cases hj : j = i
          · subst hj; simpa using hc
          · simpa [hj] using hc
      rw [hpre]
      refine MeasurableSet.iUnion fun i ↦ (hwin_m i).inter ?_
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte]
        exact (((measurable_pi_apply i).comp hk_m).add_const 1) (measurableSet_singleton c)
      · simp only [hj, ↓reduceIte]
        exact ((measurable_pi_apply j).comp hk_m) (measurableSet_singleton c)
    have htau_succ_m : Measurable fun ω ↦ (simStep m x₀ hA ω (n + 1)).2 := by
      intro s hs
      have hpre : (fun ω : ι → ℕ → ℝ ↦ (simStep m x₀ hA ω (n + 1)).2) ⁻¹' s =
          ⋃ i : ι, ({ω | nextMinColour x₀ hA
            (fun k ↦ pbArrival (x₀ k) (m k) ((simStep m x₀ hA ω n).1 k + 1) (ω k)) = i} ∩
            (fun ω ↦ pbArrival (x₀ i) (m i) ((simStep m x₀ hA ω n).1 i + 1) (ω i)) ⁻¹' s) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
          simStep]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨i, hi, hs_mem⟩ ↦ by simpa [hi] using hs_mem⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun i ↦ (hwin_m i).inter ((hki_m i) hs)
    exact ⟨hk_succ_m, htau_succ_m⟩

/-- `pbUrnCounts m x₀ n` is measurable. -/
@[fun_prop]
theorem measurable_pbUrnCounts {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ) :
    Measurable (pbUrnCounts m x₀ n) := by
  classical
  by_cases hA : (activeSet x₀).Nonempty
  · have h : pbUrnCounts m x₀ n = fun ω ↦ (simStep m x₀ hA ω n).1 := by
      ext ω i; simp [pbUrnCounts, hA]
    rw [h]; exact (measurable_simStep m x₀ hA n).1
  · have h : pbUrnCounts m x₀ n = fun _ ↦ 0 := by ext ω i; simp [pbUrnCounts, hA]
    rw [h]; exact measurable_const

/-- `pbUrnTime m x₀ n` is measurable. -/
@[fun_prop]
theorem measurable_pbUrnTime {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ) :
    Measurable (pbUrnTime m x₀ n) := by
  classical
  by_cases hA : (activeSet x₀).Nonempty
  · have h : pbUrnTime m x₀ n = fun ω ↦ (simStep m x₀ hA ω n).2 := by
      ext ω; simp [pbUrnTime, hA]
    rw [h]; exact (measurable_simStep m x₀ hA n).2
  · have h : pbUrnTime m x₀ n = fun _ ↦ 0 := by ext ω; simp [pbUrnTime, hA]
    rw [h]; exact measurable_const

/-- `pbUrnState m x₀ n` is measurable. -/
@[fun_prop]
theorem measurable_pbUrnState {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) (n : ℕ) :
    Measurable (pbUrnState m x₀ n) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have h : (fun ω ↦ pbUrnState m x₀ n ω i) =
      fun ω ↦ x₀ i + pbUrnCounts m x₀ n ω i * m i := funext fun ω ↦ pbUrnState_def m x₀ n ω i
  rw [h]
  exact measurable_const.add
    (((measurable_pi_apply i).comp (measurable_pbUrnCounts m x₀ n)).mul_const _)

/-- Each winner-event set `{ω | pbUrnWinner m x₀ hpos n ω = i}` is measurable. -/
theorem measurableSet_pbUrnWinner_eq {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (hpos : ∃ i, 0 < x₀ i) (n : ℕ) (i : ι) :
    MeasurableSet {ω | pbUrnWinner m x₀ hpos n ω = i} := by
  refine measurableSet_nextMinColour_eq x₀ (activeSet_nonempty_iff.2 hpos) ?_ i
  exact measurable_nextArrival_of_counts x₀ m (measurable_pbUrnCounts m x₀ n)

/-! ### Full-measure regularity, clock-ring invariants, and asymptotic transfer -/

/-- Almost surely under `pbUrnMeasure ι`, every active clock sequence is strictly positive, its
arrival times tend to `∞`, and arrival times of distinct active colours never collide. -/
theorem ae_regular_pbUrnClocks {ι : Type*} [Countable ι] {m : ι → ℕ} (hm : ∀ i, 0 < m i)
    (x₀ : ι → ℕ) :
    ∀ᵐ ω ∂(pbUrnMeasure ι),
      (∀ i, 0 < x₀ i → ∀ r : ℕ, 0 < ω i r) ∧
      (∀ i, 0 < x₀ i → Tendsto (fun k ↦ pbArrival (x₀ i) (m i) k (ω i)) atTop atTop) ∧
      (∀ i j, 0 < x₀ i → 0 < x₀ j → i ≠ j → ∀ p q : ℕ,
        pbArrival (x₀ i) (m i) (p + 1) (ω i) ≠ pbArrival (x₀ j) (m j) (q + 1) (ω j)) := by
  have heval_mp : ∀ i : ι, MeasurePreserving (fun ω : ι → ℕ → ℝ ↦ ω i) (pbUrnMeasure ι) pbProb :=
    fun i ↦ ⟨measurable_pi_apply i, by rw [pbUrnMeasure_def, Measure.infinitePi_map_eval]⟩
  have h1 : ∀ᵐ ω ∂(pbUrnMeasure ι), ∀ i, 0 < x₀ i → ∀ r : ℕ, 0 < ω i r := by
    rw [ae_all_iff]; intro i
    filter_upwards [(heval_mp i).quasiMeasurePreserving.ae ae_pos_eval_pbProb] with ω hω _
    exact hω
  have h2 : ∀ᵐ ω ∂(pbUrnMeasure ι),
      ∀ i, 0 < x₀ i → Tendsto (fun k ↦ pbArrival (x₀ i) (m i) k (ω i)) atTop atTop := by
    rw [ae_all_iff]; intro i
    by_cases hi : 0 < x₀ i
    · have hx0i : (0 : ℝ) < x₀ i := by exact_mod_cast hi
      have hmi : (0 : ℝ) < m i := by exact_mod_cast hm i
      filter_upwards [(heval_mp i).quasiMeasurePreserving.ae
        (ae_tendsto_pbArrival_and_pbWait hx0i hmi)] with ω hω _
      exact hω.2.1
    · exact ae_of_all _ fun _ hmem ↦ False.elim (hi hmem)
  have h3 : ∀ᵐ ω ∂(pbUrnMeasure ι),
      ∀ i j, 0 < x₀ i → 0 < x₀ j → i ≠ j → ∀ p q : ℕ,
        pbArrival (x₀ i) (m i) (p + 1) (ω i) ≠ pbArrival (x₀ j) (m j) (q + 1) (ω j) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hi : 0 < x₀ i
    · by_cases hj : 0 < x₀ j
      · by_cases hij : i = j
        · subst hij; exact ae_of_all _ fun _ _ _ hne ↦ False.elim (hne rfl)
        · have hx0j : (0 : ℝ) < x₀ j := by exact_mod_cast hj
          have hae_pq : ∀ᵐ ω ∂(pbUrnMeasure ι), ∀ p q : ℕ,
              pbArrival (x₀ i) (m i) (p + 1) (ω i) ≠
                pbArrival (x₀ j) (m j) (q + 1) (ω j) := by
            rw [ae_all_iff]; intro p
            rw [ae_all_iff]; intro q
            let f : (ι → ℕ → ℝ) → ℝ≥0 := fun ω ↦ pbArrival (x₀ i) (m i) (p + 1) (ω i)
            let g : (ι → ℕ → ℝ) → ℝ≥0 := fun ω ↦ pbArrival (x₀ j) (m j) (q + 1) (ω j)
            have hf_m : Measurable f :=
              (measurable_pbArrival (x₀ i) (m i) (p + 1)).comp (measurable_pi_apply i)
            have hg_m : Measurable g :=
              (measurable_pbArrival (x₀ j) (m j) (q + 1)).comp (measurable_pi_apply j)
            have hind_coord :
                IndepFun (fun ω : ι → ℕ → ℝ ↦ ω i) (fun ω ↦ ω j) (pbUrnMeasure ι) := by
              rw [pbUrnMeasure_def]
              exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij
            have hind_fg : IndepFun f g (pbUrnMeasure ι) :=
              hind_coord.comp (measurable_pbArrival (x₀ i) (m i) (p + 1))
                (measurable_pbArrival (x₀ j) (m j) (q + 1))
            have hmap_g : (pbUrnMeasure ι).map g =
                pbProb.map (pbArrival (x₀ j) (m j) (q + 1)) := by
              rw [← (heval_mp j).map_eq,
                Measure.map_map (measurable_pbArrival _ _ _) (measurable_pi_apply j)]
              rfl
            let _ : NullSingletonClass ((pbUrnMeasure ι).map g) := by
              rw [hmap_g]; exact nullSingletonClass_map_pbArrival_succ hx0j q
            have hnull : (pbUrnMeasure ι) {ω | f ω = g ω} = 0 := by
              have hdiag : MeasurableSet {z : ℝ≥0 × ℝ≥0 | z.2 = z.1} :=
                measurableSet_eq_fun measurable_snd measurable_fst
              have hpre : {ω : ι → ℕ → ℝ | f ω = g ω} =
                  (fun ω ↦ (f ω, g ω)) ⁻¹' {z | z.2 = z.1} := by ext ω; simp [eq_comm]
              rw [hpre, ← Measure.map_apply (hf_m.prodMk hg_m) hdiag,
                hind_fg.map_prod_eq_prod_map_map hf_m.aemeasurable hg_m.aemeasurable]
              exact Measure.prod_graph_eq_zero measurable_id
            exact ae_iff.2 (by simpa using hnull)
          exact hae_pq.mono fun _ h _ _ _ ↦ h
      · exact ae_of_all _ fun _ _ hj' ↦ False.elim (hj hj')
    · exact ae_of_all _ fun _ hi' ↦ False.elim (hi hi')
  filter_upwards [h1, h2, h3] with ω ha hb hc
  exact ⟨ha, hb, hc⟩

private lemma simStep_invariant {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hm : ∀ i, 0 < m i) (hpos : ∃ i, 0 < x₀ i) {ω : ι → ℕ → ℝ}
    (h1 : ∀ i, 0 < x₀ i → ∀ r : ℕ, 0 < ω i r)
    (h3 : ∀ i j, 0 < x₀ i → 0 < x₀ j → i ≠ j → ∀ p q : ℕ,
      pbArrival (x₀ i) (m i) (p + 1) (ω i) ≠ pbArrival (x₀ j) (m j) (q + 1) (ω j))
    (n : ℕ) :
    (∀ j, x₀ j = 0 → pbUrnCounts m x₀ n ω j = 0) ∧
    (∑ j ∈ activeSet x₀, pbUrnCounts m x₀ n ω j = n) ∧
    (∀ i, 0 < x₀ i →
      pbArrival (x₀ i) (m i) (pbUrnCounts m x₀ n ω i) (ω i) ≤ pbUrnTime m x₀ n ω ∧
      pbUrnTime m x₀ n ω < pbArrival (x₀ i) (m i) (pbUrnCounts m x₀ n ω i + 1) (ω i)) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun j _ ↦ by simp, by simp, fun i hi ↦ ⟨by simp, ?_⟩⟩
    rw [pbUrnCounts_zero, pbUrnTime_zero]
    have hx0i : (0 : ℝ) < x₀ i := by exact_mod_cast hi
    have hmi : (0 : ℝ) < m i := by exact_mod_cast hm i
    simpa [pbArrival_zero] using strictMono_pbArrival hx0i hmi (h1 i hi) Nat.zero_lt_one
  | succ n ih =>
    rcases ih with ⟨ih0, ihsum, iharr⟩
    have hcnt_succ := pbUrnCounts_succ m x₀ hpos n ω
    have htau_succ := pbUrnTime_succ m x₀ hpos n ω
    set i₀ := pbUrnWinner m x₀ hpos n ω
    have hi₀_pos : 0 < x₀ i₀ := pbUrnWinner_pos m x₀ hpos n ω
    have hi₀_mem : i₀ ∈ activeSet x₀ := mem_activeSet.2 hi₀_pos
    refine ⟨fun j hj ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · have hne : j ≠ i₀ := fun hji₀ ↦ by rw [hji₀] at hj; exact (hj ▸ hi₀_pos).false
      rw [hcnt_succ, Function.update_of_ne hne]
      exact ih0 j hj
    · rw [hcnt_succ, ← Finset.add_sum_erase _ _ hi₀_mem, Function.update_self]
      have hsum_er : ∑ j ∈ (activeSet x₀).erase i₀,
          Function.update (pbUrnCounts m x₀ n ω) i₀ (pbUrnCounts m x₀ n ω i₀ + 1) j =
          ∑ j ∈ (activeSet x₀).erase i₀, pbUrnCounts m x₀ n ω j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum_er, add_assoc, add_comm 1, ← add_assoc,
        Finset.add_sum_erase _ _ hi₀_mem, ihsum]
    · by_cases hii₀ : i = i₀
      · rw [hii₀, hcnt_succ, Function.update_self, htau_succ]
        refine ⟨le_rfl, ?_⟩
        have hx0i : (0 : ℝ) < x₀ i₀ := by exact_mod_cast hi₀_pos
        have hmi : (0 : ℝ) < m i₀ := by exact_mod_cast hm i₀
        exact strictMono_pbArrival hx0i hmi (h1 i₀ hi₀_pos) (Nat.lt_succ_self _)
      · rw [hcnt_succ, Function.update_of_ne hii₀, htau_succ]
        have hle_min := pbArrival_pbUrnWinner_le m x₀ hpos n ω hi
        have hne_min := h3 i₀ i hi₀_pos hi (Ne.symm hii₀)
          (pbUrnCounts m x₀ n ω i₀) (pbUrnCounts m x₀ n ω i)
        exact ⟨(iharr i hi).1.trans (iharr i₀ hi₀_pos).2.le, lt_of_le_of_ne hle_min hne_min⟩

private lemma pbCount_pbUrnTime_eq {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hm : ∀ i, 0 < m i) (hpos : ∃ i, 0 < x₀ i) {ω : ι → ℕ → ℝ}
    (h1 : ∀ i, 0 < x₀ i → ∀ r : ℕ, 0 < ω i r)
    (h2 : ∀ i, 0 < x₀ i → Tendsto (fun k ↦ pbArrival (x₀ i) (m i) k (ω i)) atTop atTop)
    (h3 : ∀ i j, 0 < x₀ i → 0 < x₀ j → i ≠ j → ∀ p q : ℕ,
      pbArrival (x₀ i) (m i) (p + 1) (ω i) ≠ pbArrival (x₀ j) (m j) (q + 1) (ω j))
    {i : ι} (hi : 0 < x₀ i) (n : ℕ) :
    pbCount (x₀ i) (m i) (pbUrnTime m x₀ n ω) (ω i) = pbUrnCounts m x₀ n ω i := by
  have hinv := (simStep_invariant hm hpos h1 h3 n).2.2 i hi
  rw [pbCount_def, TauCeti.Probability.renewalCountNat_eq_iff (h2 i hi)]
  simpa [pbArrival_def] using hinv

private lemma tendsto_pbUrnTime_atTop {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hm : ∀ i, 0 < m i) (hpos : ∃ i, 0 < x₀ i) {ω : ι → ℕ → ℝ}
    (h1 : ∀ i, 0 < x₀ i → ∀ r : ℕ, 0 < ω i r)
    (h2 : ∀ i, 0 < x₀ i → Tendsto (fun k ↦ pbArrival (x₀ i) (m i) k (ω i)) atTop atTop)
    (h3 : ∀ i j, 0 < x₀ i → 0 < x₀ j → i ≠ j → ∀ p q : ℕ,
      pbArrival (x₀ i) (m i) (p + 1) (ω i) ≠ pbArrival (x₀ j) (m j) (q + 1) (ω j)) :
    Tendsto (fun n ↦ pbUrnTime m x₀ n ω) atTop atTop := by
  have hA : (activeSet x₀).Nonempty := activeSet_nonempty_iff.2 hpos
  rw [tendsto_atTop]
  intro T
  have hM : ∀ i : {j : ι // j ∈ activeSet x₀},
      ∃ M : ℕ, T ≤ pbArrival (x₀ i.1) (m i.1) M (ω i.1) := fun i ↦
    (tendsto_atTop.1 (h2 i.1 (mem_activeSet.1 i.2)) T).exists
  choose M hM using hM
  rw [eventually_atTop]
  refine ⟨∑ i : {j : ι // j ∈ activeSet x₀}, M i, fun n hn ↦ ?_⟩
  have hsum : ∑ i : {j : ι // j ∈ activeSet x₀}, pbUrnCounts m x₀ n ω i.1 = n := by
    rw [Finset.sum_coe_sort (activeSet x₀)]
    exact (simStep_invariant hm hpos h1 h3 n).2.1
  have hex : ∃ i : {j : ι // j ∈ activeSet x₀}, M i ≤ pbUrnCounts m x₀ n ω i.1 := by
    by_contra! hlt
    have hsum_lt : ∑ i : {j : ι // j ∈ activeSet x₀}, pbUrnCounts m x₀ n ω i.1 <
        ∑ i : {j : ι // j ∈ activeSet x₀}, M i :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 (Finset.Nonempty.coe_sort hA))
        fun i _ ↦ hlt i
    omega
  obtain ⟨i, hi_ge⟩ := hex
  have hi_pos : 0 < x₀ i.1 := mem_activeSet.1 i.2
  have hx0i : (0 : ℝ) < x₀ i.1 := by exact_mod_cast hi_pos
  have hmi : (0 : ℝ) < m i.1 := by exact_mod_cast hm i.1
  have hmono := (strictMono_pbArrival hx0i hmi (h1 i.1 hi_pos)).monotone
  exact (hM i).trans ((hmono hi_ge).trans ((simStep_invariant hm hpos h1 h3 n).2.2 i.1 hi_pos).1)

/-- For any initially present colour `i` (`0 < x₀ i`),
`exp (-m i * τ_n) * X_n i → pbLimit (x₀ i) (m i) (ω i)` almost surely under `pbUrnMeasure ι`. -/
theorem ae_tendsto_exp_mul_pbUrnState {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hm : ∀ k, 0 < m k) {i : ι} (hx₀ : 0 < x₀ i) :
    ∀ᵐ ω ∂(pbUrnMeasure ι),
      Tendsto (fun n ↦ Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) *
        (pbUrnState m x₀ n ω i : ℝ)) atTop (𝓝 (pbLimit (x₀ i) (m i) (ω i))) := by
  have hpos : ∃ k, 0 < x₀ k := ⟨i, hx₀⟩
  have heval_mp : MeasurePreserving (fun ω : ι → ℕ → ℝ ↦ ω i) (pbUrnMeasure ι) pbProb :=
    ⟨measurable_pi_apply i, by rw [pbUrnMeasure_def, Measure.infinitePi_map_eval]⟩
  have hx0_pos : (0 : ℝ) < x₀ i := by exact_mod_cast hx₀
  have hm_pos : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hae_pb := heval_mp.quasiMeasurePreserving.ae (ae_tendsto_pbCount hx0_pos hm_pos)
  filter_upwards [ae_regular_pbUrnClocks hm x₀, hae_pb] with ω ⟨h1, h2, h3⟩ hcount
  have htau := tendsto_pbUrnTime_atTop hm hpos h1 h2 h3
  refine (hcount.comp htau).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [pbCount_pbUrnTime_eq hm hpos h1 h2 h3 hx₀ n, pbUrnState_def]
  push_cast; ring

/-- If `0 < x₀ i`, `0 < x₀ j`, and `m j < m i`, then `X_n j / X_n i → 0` almost surely under
`pbUrnMeasure ι`. -/
theorem ae_tendsto_ratio_pbUrnState_of_lt {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hm : ∀ k, 0 < m k) {i j : ι} (hx₀i : 0 < x₀ i) (hx₀j : 0 < x₀ j) (hlt : m j < m i) :
    ∀ᵐ ω ∂(pbUrnMeasure ι),
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω j : ℝ) / (pbUrnState m x₀ n ω i : ℝ))
        atTop (𝓝 0) := by
  have hpos : ∃ k, 0 < x₀ k := ⟨i, hx₀i⟩
  filter_upwards [ae_regular_pbUrnClocks hm x₀, ae_tendsto_exp_mul_pbUrnState hm hx₀i,
    ae_tendsto_exp_mul_pbUrnState hm hx₀j] with ω ⟨h1, h2, h3⟩ hi hj
  have hYi : pbLimit (x₀ i) (m i) (ω i) ≠ 0 := (pbLimit_pos (by exact_mod_cast hm i) (ω i)).ne'
  have hdiv : Tendsto (fun n ↦
      (Real.exp (-(m j : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω j : ℝ)) /
      (Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω i : ℝ)))
      atTop (𝓝 (pbLimit (x₀ j) (m j) (ω j) / pbLimit (x₀ i) (m i) (ω i))) :=
    hj.div hi hYi
  have hdiff_pos : (0 : ℝ) < (m i : ℝ) - (m j : ℝ) := by
    have : (m j : ℝ) < (m i : ℝ) := by exact_mod_cast hlt
    linarith
  have htau_top : Tendsto (fun n ↦ (pbUrnTime m x₀ n ω : ℝ)) atTop atTop :=
    tendsto_atTop.2 fun M ↦
      ((tendsto_atTop.1 (tendsto_pbUrnTime_atTop hm hpos h1 h2 h3) M.toNNReal).mono fun n hn ↦
        (Real.le_coe_toNNReal M).trans (NNReal.coe_le_coe.2 hn))
  have hexp_zero : Tendsto (fun n ↦
      Real.exp (-((m i : ℝ) - (m j : ℝ)) * (pbUrnTime m x₀ n ω : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n ↦ -((m i : ℝ) - (m j : ℝ)) * (pbUrnTime m x₀ n ω : ℝ))
        atTop atBot := by
      have hlin : Tendsto (fun t : ℝ ↦ -((m i : ℝ) - (m j : ℝ)) * t) atTop atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hdiff_pos)).congr
          fun t ↦ by dsimp; ring
      exact hlin.comp htau_top
    exact Real.tendsto_exp_atBot.comp hneg
  have hprod := hexp_zero.mul hdiv
  rw [zero_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  have hne_i : Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have hexp_id : Real.exp (-((m i : ℝ) - (m j : ℝ)) * (pbUrnTime m x₀ n ω : ℝ)) *
      Real.exp (-(m j : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) =
      Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-((m i : ℝ) - (m j : ℝ)) * (pbUrnTime m x₀ n ω : ℝ)) *
        ((Real.exp (-(m j : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω j : ℝ)) /
          (Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω i : ℝ)))
      = (Real.exp (-((m i : ℝ) - (m j : ℝ)) * (pbUrnTime m x₀ n ω : ℝ)) *
            Real.exp (-(m j : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω j : ℝ)) /
          (Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω i : ℝ)) := by
          ring
    _ = (Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω j : ℝ)) /
          (Real.exp (-(m i : ℝ) * (pbUrnTime m x₀ n ω : ℝ)) * (pbUrnState m x₀ n ω i : ℝ)) := by
          rw [hexp_id]
    _ = (pbUrnState m x₀ n ω j : ℝ) / (pbUrnState m x₀ n ω i : ℝ) :=
          mul_div_mul_left _ _ hne_i

/-- If `0 < x₀ i`, `0 < x₀ j`, and `m j = m i`, then
`X_n j / X_n i → pbLimit (x₀ j) (m j) (ω j) / pbLimit (x₀ i) (m i) (ω i)` almost surely under
`pbUrnMeasure ι`. -/
theorem ae_tendsto_ratio_pbUrnState_of_eq {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hm : ∀ k, 0 < m k) {i j : ι} (hx₀i : 0 < x₀ i) (hx₀j : 0 < x₀ j) (heq : m j = m i) :
    ∀ᵐ ω ∂(pbUrnMeasure ι),
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω j : ℝ) / (pbUrnState m x₀ n ω i : ℝ))
        atTop (𝓝 (pbLimit (x₀ j) (m j) (ω j) / pbLimit (x₀ i) (m i) (ω i))) := by
  filter_upwards [ae_tendsto_exp_mul_pbUrnState hm hx₀i,
    ae_tendsto_exp_mul_pbUrnState hm hx₀j] with ω hi hj
  have hYi : pbLimit (x₀ i) (m i) (ω i) ≠ 0 := (pbLimit_pos (by exact_mod_cast hm i) (ω i)).ne'
  refine (hj.div hi hYi).congr fun n ↦ ?_
  rw [heq]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- The limiting random variables `ω ↦ pbLimit (x₀ i) (m i) (ω i)` across colours `i : ι` are
mutually independent under `pbUrnMeasure ι`. -/
theorem iIndepFun_pbLimit {ι : Type*} (m x₀ : ι → ℕ) :
    iIndepFun (fun i (ω : ι → ℕ → ℝ) ↦ pbLimit (x₀ i) (m i) (ω i)) (pbUrnMeasure ι) := by
  rw [pbUrnMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ pbProb)).comp
    (fun i s ↦ pbLimit (x₀ i) (m i) s) (fun i ↦ measurable_pbLimit (x₀ i) (m i))

/-- Each coordinate's limiting random variable `ω ↦ pbLimit (x₀ i) (m i) (ω i)` has law
`pbProb.map (pbLimit (x₀ i) (m i))`. -/
theorem hasLaw_pbLimit_eval {ι : Type*} (m x₀ : ι → ℕ) (i : ι) :
    HasLaw (fun ω : ι → ℕ → ℝ ↦ pbLimit (x₀ i) (m i) (ω i))
      (pbProb.map (pbLimit (x₀ i) (m i))) (pbUrnMeasure ι) := by
  have hcoord : HasLaw (fun ω : ι → ℕ → ℝ ↦ ω i) pbProb (pbUrnMeasure ι) :=
    ⟨(measurable_pi_apply i).aemeasurable, by rw [pbUrnMeasure_def, Measure.infinitePi_map_eval]⟩
  exact (hasLaw_map (measurable_pbLimit (x₀ i) (m i)).aemeasurable).comp hcoord

end Papers.arxiv_2506_14859

end
