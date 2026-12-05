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

public import Papers.arxiv_2509_22860.BoundedDelay
public import Papers.arxiv_2509_22860.FixedTimeModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed-Time Round Duration Bounds and Sharp Harmonic-Batch Guarantee

Establishes the per-round and multi-round wall-clock duration bounds for Ringleader ASGD under
fixed per-gradient worker computation times (`≤ 2 * maxComputeTime` per round), proves the sharp
universal harmonic-mean batch lower bound
`infHarmonicBatch ≥ maxComputeTime / (3 * avgComputeTime)`, and constructs an explicit
twenty-worker fixed-time schedule showing that the constant `1 / 2` does not hold universally
under standard Lean axioms.

## Main declarations

- **Round and multi-round wall-clock bounds**:
  `Papers.arxiv_2509_22860.fixedTime_round_duration_le`,
  `Papers.arxiv_2509_22860.fixedTime_rounds_time_le`.
- **Sharp harmonic-mean batch lower bound**:
  `Papers.arxiv_2509_22860.fixedTime_batchSize_round_start_ge`,
  `Papers.arxiv_2509_22860.fixedTime_harmonicBatch_ge`,
  `Papers.arxiv_2509_22860.fixedTime_infHarmonicBatch_ge`.
- **Sharpness counterexample for constant `1 / 2`**:
  `Papers.arxiv_2509_22860.counterexampleTau`,
  `Papers.arxiv_2509_22860.counterexampleTau_pos`,
  `Papers.arxiv_2509_22860.not_fixedTime_infHarmonicBatch_ge_half`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 5.2, Lemma `lemma:time_for_n_iter` (round duration
  bound `2 * τ_max` and lower bound on the infimum harmonic-mean batch size `B`).

## Formalization Notes

In `paper.tex` (`arXiv:2509.22860`), Lemma `lemma:time_for_n_iter` states the harmonic-mean
batch lower bound with constant `1 / 2`, namely `B ≥ τ_n / (2 * τ_avg)`, by writing a ceiling
`⌈(τ_n - τ_i) / τ_i⌉` for the number of gradients completed by worker `i` in the remaining
Phase-1 window after finishing an ongoing Phase-2 computation. Because an interval of length at
least `τ_n - τ_i` starting at a completion timestamp of worker `i` is guaranteed to contain
`⌈τ_n / τ_i⌉ - 2` (rather than `⌈τ_n / τ_i⌉ - 1`) strictly prior completions of duration `τ_i`,
the sharp universal constant is `1 / 3` (`fixedTime_infHarmonicBatch_ge`), while
`not_fixedTime_infHarmonicBatch_ge_half` exhibits monotone positive computation times on `n = 20`
workers (`τ_i = 7 / 5` for `i < 19`, `τ_19 = 3`) for which
`B = 1 < 75 / 74 = τ_max / (2 * τ_avg)`. See `README.md#formalization-notes` for details.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

/-! ### Round Duration and Multi-Round Wall-Clock Bounds -/

section RoundDurationBounds

private theorem fixedCompTime_natFloor_bounds {n : ℕ} {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    t < fixedCompTime τ i ⌊t / τ i⌋₊ ∧ fixedCompTime τ i ⌊t / τ i⌋₊ ≤ t + τ i := by
  rw [fixedCompTime_apply]
  have h1 : t < ((⌊t / τ i⌋₊ : ℝ) + 1) * τ i :=
    (div_lt_iff₀ (hτ i)).1 (Nat.lt_floor_add_one (t / τ i))
  have h2 : (⌊t / τ i⌋₊ : ℝ) * τ i ≤ t :=
    (le_div_iff₀ (hτ i)).1 (Nat.floor_le (div_nonneg ht (hτ i).le))
  exact ⟨h1, by linarith⟩

private theorem lt_clockEventRank_of_time_lt {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {e m : ℕ} {i : Fin n}
    (hlt : clockEventTime hn compTime hclock e < compTime i m) :
    e < clockEventRank compTime hclock (m, i) :=
  lt_of_not_ge fun hge ↦ by
    have hmono := monotone_clockEventTime hn hclock hge
    rw [clockEventTime_rank] at hmono; linarith

private theorem exists_window_arrivals {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {t : ℝ} (ht : 0 ≤ t) :
    let hclock := isWorkerClock_fixedCompTime hτ
    ∃ eMax : ℕ, clockEventTime hn (fixedCompTime τ) hclock eMax ≤ t + maxComputeTime hn τ ∧
      ∀ i : Fin n, ∃ e ≤ eMax,
        clockArrival hn (fixedCompTime τ) hclock e = i ∧
        t < clockEventTime hn (fixedCompTime τ) hclock e := by
  intro hclock
  let ev : Fin n → ℕ := fun i ↦ clockEventRank (fixedCompTime τ) hclock (⌊t / τ i⌋₊, i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne ev
  refine ⟨Finset.univ.sup' hne ev, ?_, fun i ↦ ⟨ev i, Finset.le_sup' ev (Finset.mem_univ i),
    clockArrival_rank hn (fixedCompTime τ) hclock _ i, ?_⟩⟩
  · rw [hi₀, clockEventTime_rank]
    linarith [(fixedCompTime_natFloor_bounds hτ ht i₀).2, le_maxComputeTime hn τ i₀]
  · rw [clockEventTime_rank]; exact (fixedCompTime_natFloor_bounds hτ ht i).1

/-- Single-round wall-clock duration bound under fixed worker computation times: for `sMin ≤ 1`,
round `r` completes within at most `2 * maxComputeTime hn τ` time units after the end of the
preceding round (or time `0` when `r = 0`). -/
theorem fixedTime_round_duration_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {sMin : ℝ} (hs : sMin ≤ 1) (r : ℕ) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival sMin ((r + 1) * n - 1)) ≤
      (if r = 0 then 0 else
        clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival sMin (r * n - 1))) +
      2 * maxComputeTime hn τ := by
  intro hclock arrival
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  set tStart : ℝ := if r = 0 then 0 else
    clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival sMin (r * n - 1)) with htStart
  have htStart_nn : 0 ≤ tStart := by
    rw [htStart]; split_ifs
    · exact le_rfl
    · exact (clockEventTime_pos hn hclock _).le
  obtain ⟨eStar, heStar_t, heStar_arr⟩ := exists_window_arrivals hn hτ htStart_nn
  have hstep_mid : stepEvent arrival sMin (r * n) ≤ eStar := by
    refine stepEvent_round_start_le_of_count hn hfair sMin r eStar ?_
    rw [max_eq_left hs]
    refine (one_le_harmonicMean_iff hn).2 fun i ↦ ?_
    obtain ⟨ei, hei_le, hei_arr, hei_gt⟩ := heStar_arr i
    have hlo : (if r = 0 then 0 else stepEvent arrival sMin (r * n - 1) + 1) ≤ ei := by
      split_ifs with hr0
      · exact Nat.zero_le _
      · simp only [htStart, hr0, ↓reduceIte] at hei_gt
        exact Nat.succ_le_of_lt
          (lt_of_not_ge fun hge ↦ hei_gt.not_ge (monotone_clockEventTime hn hclock hge))
    exact Finset.card_pos.2 ⟨ei, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hlo, hei_le⟩, hei_arr⟩⟩
  set eMid := stepEvent arrival sMin (r * n)
  have htMid_le := (monotone_clockEventTime hn hclock hstep_mid).trans heStar_t
  obtain ⟨eEnd, heEnd_t, heEnd_arr⟩ :=
    exists_window_arrivals hn hτ (clockEventTime_pos hn hclock eMid).le
  have heMid_lt : ∀ i : Fin n, ∃ e, eMid < e ∧ e ≤ eEnd ∧ arrival e = i := fun i ↦ by
    obtain ⟨ei, hei_le, hei_arr, hei_gt⟩ := heEnd_arr i
    exact ⟨ei, lt_of_not_ge fun hge ↦ hei_gt.not_ge (monotone_clockEventTime hn hclock hge),
      hei_le, hei_arr⟩
  obtain ⟨_, h1, h2, _⟩ := heMid_lt ⟨0, hn⟩
  have hstep_end := stepEvent_round_end_le_of_arrivals hn hfair sMin r eEnd (h1.le.trans h2)
    fun i _ ↦ heMid_lt i
  linarith [monotone_clockEventTime hn hclock hstep_end]

/-- Multi-round wall-clock duration bound under fixed worker computation times: for `sMin ≤ 1`
and `1 ≤ R`, completing the first `R` rounds (`R * n` iterations, up to index `R * n - 1`) takes
at most `2 * R * maxComputeTime hn τ` time units. -/
theorem fixedTime_rounds_time_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {sMin : ℝ} (hs : sMin ≤ 1) {R : ℕ} (hR : 1 ≤ R) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival sMin (R * n - 1)) ≤
      2 * (R : ℝ) * maxComputeTime hn τ := by
  intro hclock arrival
  have hrec : ∀ m : ℕ,
      clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival sMin ((m + 1) * n - 1)) ≤
        2 * ((m + 1 : ℕ) : ℝ) * maxComputeTime hn τ := fun m ↦ by
    induction m with
    | zero =>
      have h0 := fixedTime_round_duration_le hn hτ hs 0
      dsimp only at h0; simpa using h0
    | succ m ih =>
      have hm := fixedTime_round_duration_le hn hτ hs (m + 1)
      dsimp only at hm; simp only [Nat.succ_ne_zero, ↓reduceIte] at hm
      push_cast at ih ⊢; linarith
  simpa [Nat.sub_add_cancel hR] using hrec (R - 1)

end RoundDurationBounds

/-! ### Sharp Universal Harmonic-Mean Batch Lower Bound -/

section HarmonicBatchLowerBound

private theorem strictMono_of_isWorkerClock {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) (i : Fin n) : StrictMono (compTime i) :=
  (isWorkerClock_iff.1 hclock).2.1 i

private theorem nthClockEvent_eq_of_arrival {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {e : ℕ} {i : Fin n}
    (harr : clockArrival hn compTime hclock e = i) :
    nthClockEvent hn compTime hclock e = ((nthClockEvent hn compTime hclock e).1, i) :=
  Prod.ext rfl (by rwa [← clockArrival_apply])

private theorem clockEventRank_fst_nthClockEvent {n : ℕ} (hn : 0 < n)
    {compTime : Fin n → ℕ → ℝ} (hclock : IsWorkerClock compTime) {e : ℕ} {i : Fin n}
    (harr : clockArrival hn compTime hclock e = i) :
    clockEventRank compTime hclock ((nthClockEvent hn compTime hclock e).1, i) = e := by
  rw [← nthClockEvent_eq_of_arrival hn hclock harr, clockEventRank_nthClockEvent]

private theorem clockEventTime_of_arrival {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {e : ℕ} {i : Fin n}
    (harr : clockArrival hn compTime hclock e = i) :
    clockEventTime hn compTime hclock e =
      compTime i (nthClockEvent hn compTime hclock e).1 := by
  rw [clockEventTime_apply, ← clockArrival_apply, harr]

private theorem fst_nthClockEvent_lt_of_lt_same_worker {n : ℕ} (hn : 0 < n)
    {compTime : Fin n → ℕ → ℝ} (hclock : IsWorkerClock compTime) {e₁ e₂ : ℕ} {i : Fin n}
    (hlt : e₁ < e₂) (h₁ : clockArrival hn compTime hclock e₁ = i)
    (h₂ : clockArrival hn compTime hclock e₂ = i) :
    (nthClockEvent hn compTime hclock e₁).1 < (nthClockEvent hn compTime hclock e₂).1 := by
  set q₁ := (nthClockEvent hn compTime hclock e₁).1
  set q₂ := (nthClockEvent hn compTime hclock e₂).1
  by_contra hge
  rcases (Nat.le_of_not_lt hge).eq_or_lt with heq | hlt_q
  · have hrank₁ := clockEventRank_fst_nthClockEvent hn hclock h₁
    have hrank₂ := clockEventRank_fst_nthClockEvent hn hclock h₂
    change clockEventRank compTime hclock (q₁, i) = e₁ at hrank₁
    change clockEventRank compTime hclock (q₂, i) = e₂ at hrank₂
    rw [heq] at hrank₂; omega
  · linarith [strictMono_of_isWorkerClock hclock i hlt_q,
      clockEventTime_of_arrival hn hclock h₁, clockEventTime_of_arrival hn hclock h₂,
      monotone_clockEventTime hn hclock hlt.le]

private theorem ceil_ge_four_of_three_lt {x : ℝ} (hx : 3 < x) : 4 ≤ ⌈x⌉₊ := by
  have hlt : 3 < ⌈x⌉₊ := by exact_mod_cast hx.trans_le (Nat.le_ceil x)
  omega

private theorem fixedTime_batchSize_zero_ge_of_gt_three {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {i : Fin n} (hx : 3 < maxComputeTime hn τ / τ i) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    ⌈maxComputeTime hn τ / τ i⌉₊ - 2 ≤ batchSize arrival 1 0 i := by
  intro hclock arrival
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  obtain ⟨jStar, hjStar⟩ := exists_eq_maxComputeTime hn τ
  have hpos := batchSize_pos hn hfair 1 0 jStar
  rw [batchSize_zero_eq_card_filter hn hfair 1 jStar] at hpos
  obtain ⟨e', he'⟩ := Finset.card_pos.1 hpos
  obtain ⟨he'_le, harr'⟩ := Finset.mem_filter.1 he'
  have hT₀ : maxComputeTime hn τ ≤
      clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 0) := by
    have ht_e' : maxComputeTime hn τ ≤ clockEventTime hn (fixedCompTime τ) hclock e' := by
      rw [clockEventTime_of_arrival hn hclock harr', fixedCompTime_apply, ← hjStar]
      have hm_nn : (0 : ℝ) ≤ ((nthClockEvent hn (fixedCompTime τ) hclock e').1 : ℝ) :=
        Nat.cast_nonneg _
      nlinarith [hτ jStar]
    exact ht_e'.trans (monotone_clockEventTime hn hclock (Finset.mem_Iic.1 he'_le))
  set x : ℝ := maxComputeTime hn τ / τ i
  have hceil4 : 4 ≤ ⌈x⌉₊ := ceil_ge_four_of_three_lt hx
  have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  let f : ℕ → ℕ := fun u ↦ clockEventRank (fixedCompTime τ) hclock (u, i)
  have hf_inj : Function.Injective f := fun _ _ h ↦
    congrArg Prod.fst (clockEventRank_injective hclock h)
  have hsub : (Finset.range (⌈x⌉₊ - 1)).image f ⊆
      (Finset.Iic (stepEvent arrival 1 0)).filter (fun e ↦ arrival e = i) := by
    intro e he
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.1 he
    have hu_lt : u < ⌈x⌉₊ - 1 := Finset.mem_range.1 hu_mem
    have hu1_le : (u : ℝ) + 1 ≤ (⌈x⌉₊ : ℝ) - 1 := by
      have hcast : ((u + 1 : ℕ) : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊), Nat.cast_one] at hcast
    have hmul : fixedCompTime τ i u < maxComputeTime hn τ := by
      rw [fixedCompTime_apply]
      exact (mul_lt_mul_of_pos_right (by linarith : (u : ℝ) + 1 < x) (hτ i)).trans_eq
        (div_mul_cancel₀ _ (hτ i).ne')
    have hrank_lt : f u < stepEvent arrival 1 0 :=
      lt_of_not_ge fun hge ↦ by
        have hmono := monotone_clockEventTime hn hclock hge
        rw [clockEventTime_rank] at hmono; linarith
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hrank_lt.le,
      clockArrival_rank hn (fixedCompTime τ) hclock u i⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range,
    ← batchSize_zero_eq_card_filter hn hfair 1 i] at hcard
  omega

private theorem fixedTime_round_prev_step_time_le {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {r m_j m_i : ℕ} (hr : 0 < r) {i : Fin n}
    (hlo_j : (r - 1) * n ≤ m_j) (hhi_i : m_i < r * n)
    (hm_i : clockArrival hn (fixedCompTime τ) (isWorkerClock_fixedCompTime hτ)
      (stepEvent (clockArrival hn (fixedCompTime τ) (isWorkerClock_fixedCompTime hτ)) 1 m_i) = i) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 m_i) ≤
      clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 m_j) + τ i := by
  intro hclock arrival
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  set e_j := stepEvent arrival 1 m_j
  set e_i := stepEvent arrival 1 m_i
  by_cases hle : e_i ≤ e_j
  · exact (monotone_clockEventTime hn hclock hle).trans (by linarith [hτ i])
  · have hlt_ji : e_j < e_i := Nat.lt_of_not_le hle
    obtain ⟨ht₁_lt, hq_le⟩ :=
      fixedCompTime_natFloor_bounds hτ (clockEventTime_pos hn hclock e_j).le i
    set q := ⌊clockEventTime hn (fixedCompTime τ) hclock e_j / τ i⌋₊
    set eStar := clockEventRank (fixedCompTime τ) hclock (q, i)
    have he_j_lt : e_j < eStar := lt_clockEventRank_of_time_lt hn hclock ht₁_lt
    have he_i_le : e_i ≤ eStar := by
      by_contra hgt
      have heStar_lt : eStar < e_i := Nat.lt_of_not_le hgt
      have hr_sub : ((r - 1) + 1) * n = r * n := by rw [Nat.sub_add_cancel hr]
      have hmod : ∀ e, e_j + 1 ≤ e → e ≤ e_i → (ctrlTrace arrival 1 e).iter % n ≠ 0 := by
        intro e h1 h2
        have hmon1 := monotone_ctrlTrace_iter arrival 1 h1; dsimp only at hmon1
        rw [ctrlTrace_iter_stepEvent_succ hn hfair 1 m_j] at hmon1
        have hmon2 := monotone_ctrlTrace_iter arrival 1 h2; dsimp only at hmon2
        rw [ctrlTrace_iter_stepEvent hn hfair 1 m_i] at hmon2
        exact mod_ne_zero_of_between_mul (r := r - 1) (by omega) (by omega)
      have hm_i_mod : m_i % n ≠ 0 := by
        have h := hmod e_i (Nat.succ_le_of_lt hlt_ji) le_rfl
        rwa [ctrlTrace_iter_stepEvent hn hfair 1 m_i] at h
      have hi_ei : i ∈ (ctrlTrace arrival 1 e_i).activeSet := by
        rw [← hm_i]; exact arrival_stepEvent_mem_activeSet hn hfair 1 hm_i_mod
      have hi_eStar : i ∈ (ctrlTrace arrival 1 eStar).activeSet :=
        (ctrlTrace_phase2_range hn heStar_lt.le
          (fun e h1 h2 ↦ hmod e ((Nat.succ_le_of_lt he_j_lt).trans h1) h2)).2.1 hi_ei
      have hi_succ : i ∈ (ctrlTrace arrival 1 (eStar + 1)).activeSet :=
        (ctrlTrace_phase2_range hn (Nat.succ_le_of_lt heStar_lt)
          (fun e h1 h2 ↦ hmod e ((Nat.succ_le_of_lt he_j_lt).trans
            ((Nat.le_succ eStar).trans h1)) h2)).2.1 hi_ei
      have hp2_eStar := (ctrlTrace_phase1_eq_false_iff hn arrival 1 eStar).2
        (hmod eStar (Nat.succ_le_of_lt he_j_lt) heStar_lt.le)
      have hp2_succ := (ctrlTrace_phase1_eq_false_iff hn arrival 1 (eStar + 1)).2
        (hmod (eStar + 1) ((Nat.succ_le_of_lt he_j_lt).trans (Nat.le_succ eStar))
          (Nat.succ_le_of_lt heStar_lt))
      have harr_eStar : arrival eStar = i := clockArrival_rank hn (fixedCompTime τ) hclock q i
      rw [ctrlTrace_succ, ctrlStep_def] at hp2_succ hi_succ; dsimp only at hp2_succ hi_succ
      simp only [hp2_eStar, Bool.false_eq_true, harr_eStar, hi_eStar, ↓reduceIte]
        at hp2_succ hi_succ
      by_cases hrem : (ctrlTrace arrival 1 eStar).activeSet.erase i = ∅
      · simp [hrem] at hp2_succ
      · simp only [hrem, ↓reduceIte] at hi_succ
        exact Finset.notMem_erase i _ hi_succ
    have hmono := monotone_clockEventTime hn hclock he_i_le
    rw [clockEventTime_rank] at hmono; exact hmono.trans hq_le

private theorem fixedTime_batchSize_pos_round_ge_of_gt_three {n : ℕ} (hn : 0 < n)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) {r : ℕ} (hr : 0 < r) {i : Fin n}
    (hx : 3 < maxComputeTime hn τ / τ i) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    ⌈maxComputeTime hn τ / τ i⌉₊ - 2 ≤ batchSize arrival 1 (r * n) i := by
  intro hclock arrival
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  obtain ⟨jStar, hjStar⟩ := exists_eq_maxComputeTime hn τ
  obtain ⟨m_j, ⟨hlo_j, hhi_j, hm_j⟩, _⟩ :=
    existsUnique_round_stepEvent_arrival hn hfair 1 hr jStar
  obtain ⟨m_i, ⟨hlo_i, hhi_i, hm_i⟩, _⟩ :=
    existsUnique_round_stepEvent_arrival hn hfair 1 hr i
  set e_j := stepEvent arrival 1 m_j
  set e_i := stepEvent arrival 1 m_i
  set e_r := stepEvent arrival 1 (r * n)
  have ht_r_ge : clockEventTime hn (fixedCompTime τ) hclock e_j + maxComputeTime hn τ ≤
      clockEventTime hn (fixedCompTime τ) hclock e_r := by
    have hpos := batchSize_pos hn hfair 1 (r * n) jStar
    rw [batchSize_round_start_eq_card_filter hn hfair 1 hr hlo_j hhi_j hm_j] at hpos
    obtain ⟨e', he'⟩ := Finset.card_pos.1 hpos
    obtain ⟨hIoc, harr'⟩ := Finset.mem_filter.1 he'
    obtain ⟨he_j_lt, he'_le⟩ := Finset.mem_Ioc.1 hIoc
    have hq_le : ((nthClockEvent hn (fixedCompTime τ) hclock e_j).1 : ℝ) + 1 ≤
        ((nthClockEvent hn (fixedCompTime τ) hclock e').1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt
        (fst_nthClockEvent_lt_of_lt_same_worker hn hclock he_j_lt hm_j harr')
    have ht_e' : clockEventTime hn (fixedCompTime τ) hclock e_j + maxComputeTime hn τ ≤
        clockEventTime hn (fixedCompTime τ) hclock e' := by
      rw [clockEventTime_of_arrival hn hclock hm_j, clockEventTime_of_arrival hn hclock harr',
        fixedCompTime_apply, fixedCompTime_apply, ← hjStar]
      nlinarith [hτ jStar]
    exact ht_e'.trans (monotone_clockEventTime hn hclock he'_le)
  have ht_i_le := fixedTime_round_prev_step_time_le hn hτ hr hlo_j hhi_i hm_i
  set q_i := (nthClockEvent hn (fixedCompTime τ) hclock e_i).1
  have hrank_qi : clockEventRank (fixedCompTime τ) hclock (q_i, i) = e_i :=
    clockEventRank_fst_nthClockEvent hn hclock hm_i
  have ht_i_eq : clockEventTime hn (fixedCompTime τ) hclock e_i = ((q_i : ℝ) + 1) * τ i := by
    rw [clockEventTime_of_arrival hn hclock hm_i, fixedCompTime_apply]
  set x : ℝ := maxComputeTime hn τ / τ i
  have hceil4 : 4 ≤ ⌈x⌉₊ := ceil_ge_four_of_three_lt hx
  have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  let g : ℕ → ℕ := fun u ↦ clockEventRank (fixedCompTime τ) hclock (q_i + 1 + u, i)
  have hg_inj : Function.Injective g := fun _ _ h ↦ by
    have heq := congrArg Prod.fst (clockEventRank_injective hclock h)
    dsimp only at heq; omega
  have hsub : (Finset.range (⌈x⌉₊ - 2)).image g ⊆
      (Finset.Ioc e_i e_r).filter (fun e ↦ arrival e = i) := by
    intro e he
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.1 he
    have hu_lt : u < ⌈x⌉₊ - 2 := Finset.mem_range.1 hu_mem
    have he_i_lt : e_i < g u := by
      rw [← hrank_qi]
      exact clockEventRank_lt_of_time_lt hclock
        (strictMono_of_isWorkerClock hclock i (by omega : q_i < q_i + 1 + u))
    have hu1_le : (u : ℝ) + 1 ≤ (⌈x⌉₊ : ℝ) - 2 := by
      have hcast : ((u + 1 : ℕ) : ℝ) ≤ ((⌈x⌉₊ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ ⌈x⌉₊), Nat.cast_ofNat] at hcast
    have htime_lt : fixedCompTime τ i (q_i + 1 + u) <
        clockEventTime hn (fixedCompTime τ) hclock e_r := by
      have hdecomp : fixedCompTime τ i (q_i + 1 + u) =
          clockEventTime hn (fixedCompTime τ) hclock e_i + ((u : ℝ) + 1) * τ i := by
        rw [fixedCompTime_apply, ht_i_eq]; push_cast; ring
      have hmul : ((u : ℝ) + 1) * τ i < maxComputeTime hn τ - τ i := by
        calc
          ((u : ℝ) + 1) * τ i < (x - 1) * τ i := mul_lt_mul_of_pos_right (by linarith) (hτ i)
          _ = x * τ i - τ i := by ring
          _ = maxComputeTime hn τ - τ i := by rw [div_mul_cancel₀ _ (hτ i).ne']
      dsimp only at ht_i_le; linarith
    have hg_lt_er : g u < e_r :=
      lt_of_not_ge fun hge ↦ by
        have hmono := monotone_clockEventTime hn hclock hge
        rw [clockEventTime_rank] at hmono; linarith
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨he_i_lt, hg_lt_er.le⟩,
      clockArrival_rank hn (fixedCompTime τ) hclock (q_i + 1 + u) i⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hg_inj, Finset.card_range,
    ← batchSize_round_start_eq_card_filter hn hfair 1 hr hlo_i hhi_i hm_i] at hcard

/-- Per-worker batch-size lower bound at the start of round `r` under fixed worker computation
times: at threshold `sMin = 1`, worker `i` accumulates at least `maxComputeTime hn τ / (3 * τ i)`
gradients in `batchSize arrival 1 (r * n) i`. -/
theorem fixedTime_batchSize_round_start_ge {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (r : ℕ) (i : Fin n) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    maxComputeTime hn τ / (3 * τ i) ≤ (batchSize arrival 1 (r * n) i : ℝ) := by
  intro hclock arrival
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  set x : ℝ := maxComputeTime hn τ / τ i
  have hx_div : maxComputeTime hn τ / (3 * τ i) = x / 3 := by simp only [x]; ring
  rw [hx_div]
  by_cases hx : x ≤ 3
  · have h1 : (1 : ℝ) ≤ (batchSize arrival 1 (r * n) i : ℝ) := by
      exact_mod_cast one_le_batchSize hn hfair 1 (r * n) i
    linarith
  · have hx_gt : 3 < x := lt_of_not_ge hx
    have hceil4 : 4 ≤ ⌈x⌉₊ := ceil_ge_four_of_three_lt hx_gt
    have hnat : ⌈x⌉₊ - 2 ≤ batchSize arrival 1 (r * n) i := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa using fixedTime_batchSize_zero_ge_of_gt_three hn hτ hx_gt
      · exact fixedTime_batchSize_pos_round_ge_of_gt_three hn hτ hr hx_gt
    have hcast : ((⌈x⌉₊ - 2 : ℕ) : ℝ) ≤ (batchSize arrival 1 (r * n) i : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 2 ≤ ⌈x⌉₊), Nat.cast_ofNat] at hcast
    linarith [Nat.le_ceil x]

/-- Per-iteration harmonic-mean batch lower bound under fixed worker computation times: at every
global iteration `k`, `harmonicBatch arrival 1 k ≥ maxComputeTime hn τ / (3 * avgComputeTime τ)`. -/
theorem fixedTime_harmonicBatch_ge {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (k : ℕ) :
    maxComputeTime hn τ / (3 * avgComputeTime τ) ≤
      harmonicBatch (clockArrival hn (fixedCompTime τ) (isWorkerClock_fixedCompTime hτ)) 1 k := by
  set hclock := isWorkerClock_fixedCompTime hτ
  set arrival := clockArrival hn (fixedCompTime τ) hclock
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  set r := k / n
  have hmono : harmonicMean (batchSize arrival 1 (r * n)) ≤ harmonicBatch arrival 1 k := by
    rw [harmonicBatch_apply]
    exact harmonicMean_mono hn (batchSize_round_start_le hn hfair 1 k)
  refine (le_harmonicMean_of_forall_inv_le hn (batchSize_pos hn hfair 1 (r * n)) ?_).trans hmono
  have hmax_pos : 0 < maxComputeTime hn τ := maxComputeTime_pos hn hτ
  have hinv_le : ∀ i : Fin n,
      ((batchSize arrival 1 (r * n) i : ℝ))⁻¹ ≤ 3 * τ i / maxComputeTime hn τ := fun i ↦ by
    have hpos_i : 0 < maxComputeTime hn τ / (3 * τ i) :=
      div_pos hmax_pos (mul_pos (by norm_num) (hτ i))
    have hinv := inv_anti₀ hpos_i (fixedTime_batchSize_round_start_ge hn hτ r i)
    rwa [inv_div] at hinv
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((batchSize arrival 1 (r * n) i : ℝ))⁻¹
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (3 * τ i / maxComputeTime hn τ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinv_le i)
          (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = (maxComputeTime hn τ / (3 * avgComputeTime τ))⁻¹ := by
        rw [inv_div, avgComputeTime_apply]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Sharp universal harmonic-mean batch lower bound under fixed worker computation times:
for any `n > 0` and any positive worker compute times `τ`, the infimum harmonic-mean batch size
satisfies `maxComputeTime hn τ / (3 * avgComputeTime τ) ≤ infHarmonicBatch arrival 1`. -/
theorem fixedTime_infHarmonicBatch_ge {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) :
    maxComputeTime hn τ / (3 * avgComputeTime τ) ≤
      infHarmonicBatch (clockArrival hn (fixedCompTime τ) (isWorkerClock_fixedCompTime hτ)) 1 :=
  le_infHarmonicBatch (fixedTime_harmonicBatch_ge hn hτ)

end HarmonicBatchLowerBound

/-! ### Sharpness Counterexample Refuting Constant `1 / 2` -/

section SharpnessCounterexample

/-- Twenty-worker fixed per-gradient computation times (`7 / 5` on the first `19` workers and `3`
on the last worker) demonstrating that `maxComputeTime / (2 * avgComputeTime)` exceeds
`infHarmonicBatch` at round `1`. -/
def counterexampleTau : Fin 20 → ℝ := fun i ↦ if i.val < 19 then 7 / 5 else 3

theorem counterexampleTau_def :
    counterexampleTau = fun i : Fin 20 ↦ if i.val < 19 then 7 / 5 else 3 := by rfl

@[simp, grind =]
theorem counterexampleTau_apply (i : Fin 20) :
    counterexampleTau i = if i.val < 19 then 7 / 5 else 3 := by rfl

/-- Every worker in `counterexampleTau` has strictly positive computation time. -/
theorem counterexampleTau_pos (i : Fin 20) : 0 < counterexampleTau i := by
  rw [counterexampleTau_apply]; split_ifs <;> norm_num

private theorem monotone_counterexampleTau : Monotone counterexampleTau := by
  intro i j hij
  have hval : i.val ≤ j.val := hij
  simp only [counterexampleTau_apply]
  split_ifs with hi hj hj
  · exact le_rfl
  · norm_num
  · omega
  · exact le_rfl

private theorem maxComputeTime_counterexampleTau :
    maxComputeTime (by decide : 0 < 20) counterexampleTau = 3 := by
  rw [maxComputeTime_eq_last_of_monotone (by decide : 0 < 20) monotone_counterexampleTau]
  simp [counterexampleTau_apply]

private theorem avgComputeTime_counterexampleTau :
    avgComputeTime counterexampleTau = 37 / 25 := by
  rw [avgComputeTime_apply, Fin.sum_univ_castSucc]
  have hfast : ∀ i : Fin 19, counterexampleTau i.castSucc = 7 / 5 := fun i ↦ by
    simp [counterexampleTau_apply, i.isLt]
  rw [Finset.sum_congr rfl fun i _ ↦ hfast i]
  simp [counterexampleTau_apply]; norm_num

private theorem rank_zero_le_of_arrival_eq {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {e : ℕ} {j : Fin n}
    (harr : clockArrival hn compTime hclock e = j) :
    clockEventRank compTime hclock (0, j) ≤ e := by
  obtain ⟨q, hq_eq⟩ : ∃ q, (nthClockEvent hn compTime hclock e).1 = q := ⟨_, rfl⟩
  have hrank := clockEventRank_fst_nthClockEvent hn hclock harr
  rw [hq_eq] at hrank; rw [← hrank]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact le_rfl
  · exact (clockEventRank_lt_of_time_lt hclock (strictMono_of_isWorkerClock hclock j hq)).le

private theorem counterexample_infHarmonicBatch_eq_one :
    let hn : 0 < 20 := by decide
    let hclock := isWorkerClock_fixedCompTime counterexampleTau_pos
    let arrival := clockArrival hn (fixedCompTime counterexampleTau) hclock
    infHarmonicBatch arrival 1 = 1 := by
  intro hn hclock arrival
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  let w18 : Fin 20 := ⟨18, by decide⟩
  let w19 : Fin 20 := ⟨19, by decide⟩
  set e19_0 := clockEventRank (fixedCompTime counterexampleTau) hclock (0, w19)
  set e18_2 := clockEventRank (fixedCompTime counterexampleTau) hclock (2, w18)
  set e19_1 := clockEventRank (fixedCompTime counterexampleTau) hclock (1, w19)
  have hlt19_of_ne : ∀ i : Fin 20, i ≠ w19 → i.val < 19 := fun i hi ↦ by
    have : i.val ≠ 19 := fun h ↦ hi (Fin.ext h); omega
  have htau_fast : ∀ {i : Fin 20}, i.val < 19 → counterexampleTau i = 7 / 5 := fun hi ↦ by
    rw [counterexampleTau_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  have he0 : stepEvent arrival 1 0 = e19_0 := by
    refine le_antisymm (stepEvent_round_start_le_of_count hn hfair 1 0 e19_0 ?_) ?_
    · rw [max_self]; refine (one_le_harmonicMean_iff hn).2 fun i ↦ ?_
      let ei := clockEventRank (fixedCompTime counterexampleTau) hclock (0, i)
      have hei_le : ei ≤ e19_0 := by
        by_cases hi19 : i = w19
        · subst hi19; exact le_rfl
        · exact (clockEventRank_lt_of_time_lt hclock (by
            simp [fixedCompTime_apply, hlt19_of_ne i hi19, w19]; norm_num)).le
      exact Finset.card_pos.2 ⟨ei, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, hei_le⟩,
        clockArrival_rank hn (fixedCompTime counterexampleTau) hclock 0 i⟩⟩
    · have hpos := batchSize_pos hn hfair 1 0 w19
      rw [batchSize_zero_eq_card_filter hn hfair 1 w19] at hpos
      obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
      obtain ⟨he_le, harr⟩ := Finset.mem_filter.1 he
      exact (rank_zero_le_of_arrival_eq hn hclock harr).trans (Finset.mem_Iic.1 he_le)
  have harr0 : arrival (stepEvent arrival 1 0) = w19 := by
    rw [he0]; exact clockArrival_rank hn (fixedCompTime counterexampleTau) hclock 0 w19
  have he19_le : stepEvent arrival 1 19 ≤ e18_2 := by
    have he0_lt : stepEvent arrival 1 0 < e18_2 := by
      rw [he0]; exact clockEventRank_lt_of_time_lt hclock (by
        simp [fixedCompTime_apply, w18, w19]; norm_num)
    refine stepEvent_round_end_le_of_arrivals hn hfair 1 0 e18_2 he0_lt.le fun i hi_ne ↦ ?_
    rw [harr0] at hi_ne; have hi_lt19 := hlt19_of_ne i hi_ne
    let ei := clockEventRank (fixedCompTime counterexampleTau) hclock (2, i)
    have he0_lt_ei : stepEvent arrival 1 0 < ei := by
      rw [he0]; exact clockEventRank_lt_of_time_lt hclock (by
        simp [fixedCompTime_apply, hi_lt19, w19]; norm_num)
    have hei_le : ei ≤ e18_2 := by
      by_cases hi18 : i = w18
      · subst hi18; exact le_rfl
      · have hi_lt18 : i.val < 18 := by have : i.val ≠ 18 := fun h ↦ hi18 (Fin.ext h); omega
        exact (clockEventRank_lt_of_prec hclock (clockPrec_def _ _ _ |>.2 (Or.inr
          ⟨by simp [fixedCompTime_apply, hi_lt19, w18], Or.inl hi_lt18⟩))).le
    exact ⟨ei, he0_lt_ei, hei_le,
      clockArrival_rank hn (fixedCompTime counterexampleTau) hclock 2 i⟩
  have he20_le : stepEvent arrival 1 20 ≤ e19_1 := by
    have hstep_le : stepEvent arrival 1 (1 * 20) ≤ e19_1 := by
      refine stepEvent_round_start_le_of_count hn hfair 1 1 e19_1 ?_
      rw [max_self]; refine (one_le_harmonicMean_iff hn).2 fun i ↦ ?_
      by_cases hi19 : i = w19
      · subst hi19
        have hlt : e18_2 < e19_1 := clockEventRank_lt_of_time_lt hclock (by
          simp [fixedCompTime_apply, w18, w19]; norm_num)
        exact Finset.card_pos.2 ⟨e19_1, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨by simpa using Nat.succ_le_of_lt (he19_le.trans_lt hlt), le_rfl⟩,
            clockArrival_rank hn (fixedCompTime counterexampleTau) hclock 1 w19⟩⟩
      · have hi_lt19 := hlt19_of_ne i hi19
        let ei := clockEventRank (fixedCompTime counterexampleTau) hclock (3, i)
        have h18_lt : e18_2 < ei := clockEventRank_lt_of_time_lt hclock (by
          simp [fixedCompTime_apply, hi_lt19, w18]; norm_num)
        have hei_lt : ei < e19_1 := clockEventRank_lt_of_time_lt hclock (by
          simp [fixedCompTime_apply, hi_lt19, w19]; norm_num)
        exact Finset.card_pos.2 ⟨ei, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨by simpa using Nat.succ_le_of_lt (he19_le.trans_lt h18_lt),
            hei_lt.le⟩, clockArrival_rank hn (fixedCompTime counterexampleTau) hclock 3 i⟩⟩
    simpa using hstep_le
  have ht20_le : clockEventTime hn (fixedCompTime counterexampleTau) hclock
      (stepEvent arrival 1 20) ≤ 6 := by
    have hmono := monotone_clockEventTime hn hclock he20_le
    rw [clockEventTime_rank, fixedCompTime_apply, counterexampleTau_apply] at hmono
    norm_num [w19] at hmono; exact hmono
  have hbatch_eq_one : ∀ i : Fin 20, batchSize arrival 1 20 i = 1 := fun i ↦ by
    refine le_antisymm ?_ (one_le_batchSize hn hfair 1 20 i)
    by_cases hi19 : i = w19
    · subst hi19
      have hcard := batchSize_round_start_eq_card_filter hn hfair 1 (r := 1) (m := 0)
        Nat.one_pos (Nat.zero_le 0) (by decide : 0 < 1 * 20) harr0
      simpa using hcard.trans_le (Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ ↦ by
        have h_eq : ∀ e ∈ (Finset.Ioc (stepEvent arrival 1 0) (stepEvent arrival 1 20)).filter
            (fun x ↦ arrival x = w19), e = e19_1 := fun e he ↦ by
          obtain ⟨hIoc, harr⟩ := Finset.mem_filter.1 he
          obtain ⟨hgt0, hle20⟩ := Finset.mem_Ioc.1 hIoc
          set q := (nthClockEvent hn (fixedCompTime counterexampleTau) hclock e).1
          have hrank := clockEventRank_fst_nthClockEvent hn hclock harr
          change clockEventRank (fixedCompTime counterexampleTau) hclock (q, w19) = e at hrank
          have hq_pos : 0 < q := by
            simpa [he0, e19_0] using
              fst_nthClockEvent_lt_of_lt_same_worker hn hclock hgt0 harr0 harr
          have hle_t := (monotone_clockEventTime hn hclock hle20).trans ht20_le
          rw [clockEventTime_of_arrival hn hclock harr, fixedCompTime_apply] at hle_t
          have ht_e : ((q : ℝ) + 1) * 3 ≤ 6 := by simpa [counterexampleTau_apply, w19] using hle_t
          have hq_le1 : q ≤ 1 := by exact_mod_cast (by linarith : (q : ℝ) ≤ 1)
          have hq1 : q = 1 := by omega
          rw [← hrank, hq1]
        exact (h_eq e₁ he₁).trans (h_eq e₂ he₂).symm)
    · have hi_lt19 := hlt19_of_ne i hi19
      obtain ⟨m, ⟨hlo_m, hhi_m, hm_arr⟩, _⟩ :=
        existsUnique_round_stepEvent_arrival hn hfair 1 (r := 1) Nat.one_pos i
      have hm_pos : 0 < m := by
        by_contra hm0; have hm_eq0 : m = 0 := by omega
        rw [hm_eq0, harr0] at hm_arr; exact hi19 hm_arr.symm
      have ht_m_ge3 : 3 ≤ clockEventTime hn (fixedCompTime counterexampleTau) hclock
          (stepEvent arrival 1 m) := by
        have hmono := monotone_clockEventTime hn hclock (strictMono_stepEvent hn hfair 1 hm_pos).le
        rw [he0, clockEventTime_rank, fixedCompTime_apply, counterexampleTau_apply] at hmono
        norm_num [w19] at hmono; exact hmono
      have ht_m_le : clockEventTime hn (fixedCompTime counterexampleTau) hclock
          (stepEvent arrival 1 m) ≤ 21 / 5 := by
        have hm_le19 : m ≤ 19 := by omega
        have hmono := monotone_clockEventTime hn hclock
          (((strictMono_stepEvent hn hfair 1).monotone hm_le19).trans he19_le)
        rw [clockEventTime_rank, fixedCompTime_apply, counterexampleTau_apply] at hmono
        norm_num [w18] at hmono; exact hmono
      set q_m := (nthClockEvent hn (fixedCompTime counterexampleTau) hclock
        (stepEvent arrival 1 m)).1
      have hqm_eq2 : q_m = 2 := by
        have ht_eq : clockEventTime hn (fixedCompTime counterexampleTau) hclock
            (stepEvent arrival 1 m) = ((q_m : ℝ) + 1) * (7 / 5) := by
          rw [clockEventTime_of_arrival hn hclock hm_arr, fixedCompTime_apply, htau_fast hi_lt19]
        rw [ht_eq] at ht_m_ge3 ht_m_le
        have h1 : 1 < q_m := by exact_mod_cast (by linarith : (1 : ℝ) < (q_m : ℝ))
        have h2 : q_m ≤ 2 := by exact_mod_cast (by linarith : (q_m : ℝ) ≤ 2)
        omega
      have hcard := batchSize_round_start_eq_card_filter hn hfair 1 (r := 1) (m := m)
        Nat.one_pos hlo_m hhi_m hm_arr
      simpa using hcard.trans_le (Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ ↦ by
        have h_eq : ∀ e ∈ (Finset.Ioc (stepEvent arrival 1 m) (stepEvent arrival 1 20)).filter
            (fun x ↦ arrival x = i),
            e = clockEventRank (fixedCompTime counterexampleTau) hclock (3, i) := fun e he ↦ by
          obtain ⟨hIoc, harr⟩ := Finset.mem_filter.1 he
          obtain ⟨hgtm, hle20⟩ := Finset.mem_Ioc.1 hIoc
          set q := (nthClockEvent hn (fixedCompTime counterexampleTau) hclock e).1
          have hrank := clockEventRank_fst_nthClockEvent hn hclock harr
          change clockEventRank (fixedCompTime counterexampleTau) hclock (q, i) = e at hrank
          have hlt : q_m < q := fst_nthClockEvent_lt_of_lt_same_worker hn hclock hgtm hm_arr harr
          have hle_t := (monotone_clockEventTime hn hclock hle20).trans ht20_le
          rw [clockEventTime_of_arrival hn hclock harr, fixedCompTime_apply,
            htau_fast hi_lt19] at hle_t
          have hq_lt4 : q < 4 := by exact_mod_cast (by linarith : (q : ℝ) < 4)
          have hq3 : q = 3 := by omega
          rw [← hrank, hq3]
        exact (h_eq e₁ he₁).trans (h_eq e₂ he₂).symm)
  have hhb20 : harmonicBatch arrival 1 20 = 1 := by
    rw [harmonicBatch_apply, funext hbatch_eq_one,
      harmonicMean_of_pos hn (fun _ ↦ Nat.one_pos)]
    norm_num
  exact le_antisymm ((infHarmonicBatch_le arrival 1 20).trans_eq hhb20)
    (one_le_infHarmonicBatch hn hfair 1)

/-- Explicit twenty-worker counterexample with positive nondecreasing worker compute times
(`counterexampleTau`) showing that `infHarmonicBatch arrival 1 = 1` whereas
`maxComputeTime / (2 * avgComputeTime) = 75 / 74 > 1`. -/
theorem not_fixedTime_infHarmonicBatch_ge_half :
    let hn : 0 < 20 := by decide
    let hτ : ∀ i : Fin 20, 0 < counterexampleTau i := counterexampleTau_pos
    (∀ i : Fin 20, 0 < counterexampleTau i) ∧
      Monotone counterexampleTau ∧
      infHarmonicBatch
        (clockArrival hn (fixedCompTime counterexampleTau)
          (isWorkerClock_fixedCompTime hτ)) 1 = 1 ∧
      maxComputeTime hn counterexampleTau / (2 * avgComputeTime counterexampleTau) = 75 / 74 ∧
      ¬ (maxComputeTime hn counterexampleTau / (2 * avgComputeTime counterexampleTau) ≤
          infHarmonicBatch
            (clockArrival hn (fixedCompTime counterexampleTau)
              (isWorkerClock_fixedCompTime hτ)) 1) := by
  intro hn hτ
  have hinf : infHarmonicBatch
      (clockArrival hn (fixedCompTime counterexampleTau)
        (isWorkerClock_fixedCompTime hτ)) 1 = 1 :=
    counterexample_infHarmonicBatch_eq_one
  have hratio :
      maxComputeTime hn counterexampleTau / (2 * avgComputeTime counterexampleTau) = 75 / 74 := by
    rw [maxComputeTime_counterexampleTau, avgComputeTime_counterexampleTau]
    norm_num
  refine ⟨counterexampleTau_pos, monotone_counterexampleTau, hinf, hratio, ?_⟩
  rw [hratio, hinf]; norm_num

end SharpnessCounterexample

end Papers.arxiv_2509_22860

end
