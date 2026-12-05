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

import Mathlib.Tactic.Linarith

/-!
# Chronological Event Schedule of Asynchronous Worker Clocks

Constructs the canonical chronological bijection `ℕ ≃ ℕ × Fin n` enumerating all worker
gradient completion events `(m, i)` of any positive, strictly increasing, unbounded worker
clock family, breaking simultaneous-arrival ties deterministically by worker index and proving
fairness (`IsFairArrival`) and timestamp monotonicity under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.IsWorkerClock`
- `Papers.arxiv_2509_22860.ClockPrec`
- `Papers.arxiv_2509_22860.clockPredecessors`
- `Papers.arxiv_2509_22860.clockEventRank`
- `Papers.arxiv_2509_22860.clockEventEquiv`
- `Papers.arxiv_2509_22860.nthClockEvent`
- `Papers.arxiv_2509_22860.clockArrival`
- `Papers.arxiv_2509_22860.clockEventTime`
- `Papers.arxiv_2509_22860.monotone_clockEventTime`
- `Papers.arxiv_2509_22860.isFairArrival_clockArrival`

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 2.1 (`sec:compute_times`), Section 5.2, and
  Appendix B (`sec:arbitrary_time`) continuous worker gradient-completion schedules.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

/-- `compTime : Fin n → ℕ → ℝ` is a valid asynchronous worker clock family if each worker's
gradient completion timestamps are positive, strictly increasing, and unbounded. -/
def IsWorkerClock {n : ℕ} (compTime : Fin n → ℕ → ℝ) : Prop :=
  (∀ i, 0 < compTime i 0) ∧ (∀ i, StrictMono (compTime i)) ∧
    ∀ (i : Fin n) (T : ℝ), ∃ m : ℕ, T < compTime i m

@[simp, grind =]
theorem isWorkerClock_iff {n : ℕ} {compTime : Fin n → ℕ → ℝ} :
    IsWorkerClock compTime ↔
      (∀ i, 0 < compTime i 0) ∧ (∀ i, StrictMono (compTime i)) ∧
        ∀ (i : Fin n) (T : ℝ), ∃ m : ℕ, T < compTime i m := by
  rfl

/-- Strict chronological precedence on completion pairs `(m, i) : ℕ × Fin n`, breaking exact
timestamp ties lexicographically by `(i.val, m)`. -/
def ClockPrec {n : ℕ} (compTime : Fin n → ℕ → ℝ) (q₁ q₂ : ℕ × Fin n) : Prop :=
  compTime q₁.2 q₁.1 < compTime q₂.2 q₂.1 ∨
    (compTime q₁.2 q₁.1 = compTime q₂.2 q₂.1 ∧
      (q₁.2.val < q₂.2.val ∨ (q₁.2.val = q₂.2.val ∧ q₁.1 < q₂.1)))

theorem clockPrec_def {n : ℕ} (compTime : Fin n → ℕ → ℝ) (q₁ q₂ : ℕ × Fin n) :
    ClockPrec compTime q₁ q₂ ↔
      compTime q₁.2 q₁.1 < compTime q₂.2 q₂.1 ∨
        (compTime q₁.2 q₁.1 = compTime q₂.2 q₂.1 ∧
          (q₁.2.val < q₂.2.val ∨ (q₁.2.val = q₂.2.val ∧ q₁.1 < q₂.1))) := by
  rfl

private instance instDecidableClockPrec {n : ℕ} (compTime : Fin n → ℕ → ℝ) (q₁ q₂ : ℕ × Fin n) :
    Decidable (ClockPrec compTime q₁ q₂) := by
  unfold ClockPrec
  infer_instance

private theorem clockPrec_irrefl {n : ℕ} (compTime : Fin n → ℕ → ℝ) (q : ℕ × Fin n) :
    ¬ ClockPrec compTime q q := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

private theorem clockPrec_trans {n : ℕ} (compTime : Fin n → ℕ → ℝ)
    {q₁ q₂ q₃ : ℕ × Fin n} (h₁₂ : ClockPrec compTime q₁ q₂) (h₂₃ : ClockPrec compTime q₂ q₃) :
    ClockPrec compTime q₁ q₃ := by
  rcases h₁₂ with ht₁₂ | ⟨he₁₂, hi₁₂ | ⟨hei₁₂, hm₁₂⟩⟩
  · rcases h₂₃ with ht₂₃ | ⟨he₂₃, _⟩
    · exact Or.inl (ht₁₂.trans ht₂₃)
    · exact Or.inl (ht₁₂.trans_eq he₂₃)
  · rcases h₂₃ with ht₂₃ | ⟨he₂₃, hi₂₃ | ⟨hei₂₃, _⟩⟩
    · exact Or.inl (he₁₂.trans_lt ht₂₃)
    · exact Or.inr ⟨he₁₂.trans he₂₃, Or.inl (hi₁₂.trans hi₂₃)⟩
    · exact Or.inr ⟨he₁₂.trans he₂₃, Or.inl (hi₁₂.trans_eq hei₂₃)⟩
  · rcases h₂₃ with ht₂₃ | ⟨he₂₃, hi₂₃ | ⟨hei₂₃, hm₂₃⟩⟩
    · exact Or.inl (he₁₂.trans_lt ht₂₃)
    · exact Or.inr ⟨he₁₂.trans he₂₃, Or.inl (hei₁₂.trans_lt hi₂₃)⟩
    · exact Or.inr ⟨he₁₂.trans he₂₃, Or.inr ⟨hei₁₂.trans hei₂₃, hm₁₂.trans hm₂₃⟩⟩

private theorem clockPrec_trichotomy {n : ℕ} (compTime : Fin n → ℕ → ℝ) (q₁ q₂ : ℕ × Fin n) :
    ClockPrec compTime q₁ q₂ ∨ q₁ = q₂ ∨ ClockPrec compTime q₂ q₁ := by
  rcases lt_trichotomy (compTime q₁.2 q₁.1) (compTime q₂.2 q₂.1) with ht | he | ht
  · exact Or.inl (Or.inl ht)
  · rcases lt_trichotomy q₁.2.val q₂.2.val with hi | hei | hi
    · exact Or.inl (Or.inr ⟨he, Or.inl hi⟩)
    · rcases lt_trichotomy q₁.1 q₂.1 with hm | hem | hm
      · exact Or.inl (Or.inr ⟨he, Or.inr ⟨hei, hm⟩⟩)
      · refine Or.inr (Or.inl ?_)
        ext
        · exact hem
        · exact hei
      · exact Or.inr (Or.inr (Or.inr ⟨he.symm, Or.inr ⟨hei.symm, hm⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨he.symm, Or.inl hi⟩))
  · exact Or.inr (Or.inr (Or.inl ht))

/-- Upper index bound for worker `i` completions up to timestamp `T` under a worker clock. -/
def clockIndexBound {n : ℕ} (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (i : Fin n) (T : ℝ) : ℕ :=
  Nat.find (hclock.2.2 i T)

theorem compTime_lt_of_lt_clockIndexBound {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {i : Fin n} {T : ℝ} {m : ℕ}
    (hle : compTime i m ≤ T) : m < clockIndexBound compTime hclock i T := by
  by_contra hge
  have hle_m : clockIndexBound compTime hclock i T ≤ m := le_of_not_gt hge
  have hspec : T < compTime i (clockIndexBound compTime hclock i T) :=
    Nat.find_spec (hclock.2.2 i T)
  have hmono : compTime i (clockIndexBound compTime hclock i T) ≤ compTime i m :=
    (hclock.2.1 i).monotone hle_m
  linarith

/-- Finite set of all completion events `(m', i')` strictly preceding `q` in `ClockPrec`. -/
def clockPredecessors {n : ℕ} (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (q : ℕ × Fin n) : Finset (ℕ × Fin n) :=
  let M := Finset.univ.sup fun i : Fin n ↦ clockIndexBound compTime hclock i (compTime q.2 q.1)
  (Finset.range M ×ˢ Finset.univ).filter fun q' ↦ ClockPrec compTime q' q

theorem mem_clockPredecessors_iff {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {q' q : ℕ × Fin n} :
    q' ∈ clockPredecessors compTime hclock q ↔ ClockPrec compTime q' q := by
  simp only [clockPredecessors, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro hprec
  have hle : compTime q'.2 q'.1 ≤ compTime q.2 q.1 := by
    rcases hprec with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hlt_b : q'.1 < clockIndexBound compTime hclock q'.2 (compTime q.2 q.1) :=
    compTime_lt_of_lt_clockIndexBound hclock hle
  exact hlt_b.trans_le (Finset.le_sup (f := fun i ↦
    clockIndexBound compTime hclock i (compTime q.2 q.1)) (Finset.mem_univ q'.2))

/-- Chronological arrival rank `# {q' | ClockPrec q' q}` of worker completion event `q = (m, i)`. -/
def clockEventRank {n : ℕ} (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (q : ℕ × Fin n) : ℕ :=
  (clockPredecessors compTime hclock q).card

theorem clockEventRank_lt_of_prec {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {q₁ q₂ : ℕ × Fin n}
    (h : ClockPrec compTime q₁ q₂) :
    clockEventRank compTime hclock q₁ < clockEventRank compTime hclock q₂ := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_clockPredecessors_iff] at hx ⊢
    exact clockPrec_trans compTime hx h
  · have hmem : q₁ ∈ clockPredecessors compTime hclock q₂ :=
      (mem_clockPredecessors_iff hclock).2 h
    exact clockPrec_irrefl compTime q₁ ((mem_clockPredecessors_iff hclock).1 (hsub hmem))

theorem clockEventRank_injective {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) :
    Function.Injective (clockEventRank compTime hclock) := by
  intro q₁ q₂ heq
  rcases clockPrec_trichotomy compTime q₁ q₂ with h | rfl | h
  · exact absurd heq (clockEventRank_lt_of_prec hclock h).ne
  · rfl
  · exact absurd heq (clockEventRank_lt_of_prec hclock h).ne'

theorem self_le_clockEventRank {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) (m : ℕ) (i : Fin n) :
    m ≤ clockEventRank compTime hclock (m, i) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hprec : ClockPrec compTime (m, i) (m + 1, i) :=
      Or.inl (hclock.2.1 i (Nat.lt_succ_self m))
    exact Nat.succ_le_of_lt (ih.trans_lt (clockEventRank_lt_of_prec hclock hprec))

theorem clockEventRank_surjective {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) :
    Function.Surjective (clockEventRank compTime hclock) := by
  intro e
  let i₀ : Fin n := ⟨0, hn⟩
  let q_top : ℕ × Fin n := (e, i₀)
  let cand : Finset (ℕ × Fin n) := insert q_top (clockPredecessors compTime hclock q_top)
  let filt := cand.filter fun q ↦ e ≤ clockEventRank compTime hclock q
  have hne : filt.Nonempty := ⟨q_top, Finset.mem_filter.2
    ⟨Finset.mem_insert_self _ _, self_le_clockEventRank hclock e i₀⟩⟩
  let rMin := filt.inf' hne (clockEventRank compTime hclock)
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_inf' hne (clockEventRank compTime hclock)
  refine ⟨q, ?_⟩
  have hle : e ≤ clockEventRank compTime hclock q := (Finset.mem_filter.1 hq_mem).2
  rcases hle.eq_or_lt with heq | hlt
  · exact heq.symm
  · exfalso
    have hcard_pos : 0 < (clockPredecessors compTime hclock q).card :=
      (Nat.zero_le e).trans_lt hlt
    have hpred_ne : (clockPredecessors compTime hclock q).Nonempty :=
      Finset.card_pos.1 hcard_pos
    obtain ⟨q', hq'_mem, hq'_max⟩ :
        ∃ q' ∈ clockPredecessors compTime hclock q,
          ∀ z ∈ clockPredecessors compTime hclock q,
            clockEventRank compTime hclock z ≤ clockEventRank compTime hclock q' :=
      Finset.exists_max_image (clockPredecessors compTime hclock q)
        (clockEventRank compTime hclock) hpred_ne
    have hq'_prec_q : ClockPrec compTime q' q :=
      (mem_clockPredecessors_iff hclock).1 hq'_mem
    have hsub_eq : clockPredecessors compTime hclock q =
        insert q' (clockPredecessors compTime hclock q') := by
      ext z
      simp only [Finset.mem_insert, mem_clockPredecessors_iff]
      constructor
      · intro hz
        rcases clockPrec_trichotomy compTime z q' with hzq' | rfl | hq'z
        · exact Or.inr hzq'
        · exact Or.inl rfl
        · have hz_mem : z ∈ clockPredecessors compTime hclock q :=
            (mem_clockPredecessors_iff hclock).2 hz
          exact absurd (hq'_max z hz_mem) (not_le_of_gt (clockEventRank_lt_of_prec hclock hq'z))
      · rintro (rfl | hzq')
        · exact hq'_prec_q
        · exact clockPrec_trans compTime hzq' hq'_prec_q
    have hnotin : q' ∉ clockPredecessors compTime hclock q' := fun h ↦
      clockPrec_irrefl compTime q' ((mem_clockPredecessors_iff hclock).1 h)
    have hrank_succ : clockEventRank compTime hclock q =
        clockEventRank compTime hclock q' + 1 := by
      rw [clockEventRank, hsub_eq, Finset.card_insert_of_notMem hnotin, clockEventRank]
    have he_le_q' : e ≤ clockEventRank compTime hclock q' := by omega
    have hq'_cand : q' ∈ cand := by
      rcases Finset.mem_insert.1 (Finset.mem_filter.1 hq_mem).1 with rfl | hq_pred
      · exact Finset.mem_insert_of_mem hq'_mem
      · exact Finset.mem_insert_of_mem ((mem_clockPredecessors_iff hclock).2
          (clockPrec_trans compTime hq'_prec_q ((mem_clockPredecessors_iff hclock).1 hq_pred)))
    have hq'_filt : q' ∈ filt := Finset.mem_filter.2 ⟨hq'_cand, he_le_q'⟩
    have hmin_le : rMin ≤ clockEventRank compTime hclock q' :=
      Finset.inf'_le (clockEventRank compTime hclock) hq'_filt
    omega

/-- Bijection `ℕ ≃ ℕ × Fin n` enumerating all worker gradient completions `(m, i)` in strict
chronological order `ClockPrec`. -/
def clockEventEquiv {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) : ℕ ≃ ℕ × Fin n :=
  (Equiv.ofBijective (clockEventRank compTime hclock)
    ⟨clockEventRank_injective hclock, clockEventRank_surjective hn hclock⟩).symm

/-- The `e`-th chronological completion event `(m, i)` of a worker clock family. -/
def nthClockEvent {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (e : ℕ) : ℕ × Fin n :=
  clockEventEquiv hn compTime hclock e

/-- Worker arrival sequence `e ↦ (nthClockEvent e).2` induced by a worker clock family. -/
def clockArrival {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (e : ℕ) : Fin n :=
  (nthClockEvent hn compTime hclock e).2

theorem clockArrival_apply {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (e : ℕ) :
    clockArrival hn compTime hclock e = (nthClockEvent hn compTime hclock e).2 := by rfl

/-- Wall-clock timestamp of the `e`-th arrival event induced by a worker clock family. -/
def clockEventTime {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (e : ℕ) : ℝ :=
  let q := nthClockEvent hn compTime hclock e
  compTime q.2 q.1

theorem clockEventTime_apply {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (e : ℕ) :
    clockEventTime hn compTime hclock e =
      compTime (nthClockEvent hn compTime hclock e).2
        (nthClockEvent hn compTime hclock e).1 := by rfl

@[simp]
theorem nthClockEvent_rank {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (q : ℕ × Fin n) :
    nthClockEvent hn compTime hclock (clockEventRank compTime hclock q) = q :=
  (clockEventEquiv hn compTime hclock).apply_symm_apply q

@[simp]
theorem clockEventRank_nthClockEvent {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (e : ℕ) :
    clockEventRank compTime hclock (nthClockEvent hn compTime hclock e) = e :=
  (clockEventEquiv hn compTime hclock).symm_apply_apply e

@[simp]
theorem clockEventTime_rank {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (m : ℕ) (i : Fin n) :
    clockEventTime hn compTime hclock (clockEventRank compTime hclock (m, i)) =
      compTime i m := by
  rw [clockEventTime_apply, nthClockEvent_rank]

theorem clockPrec_nthClockEvent_iff {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {e₁ e₂ : ℕ} :
    ClockPrec compTime (nthClockEvent hn compTime hclock e₁)
      (nthClockEvent hn compTime hclock e₂) ↔ e₁ < e₂ := by
  constructor
  · intro h
    simpa using clockEventRank_lt_of_prec hclock h
  · intro hlt
    rcases clockPrec_trichotomy compTime (nthClockEvent hn compTime hclock e₁)
        (nthClockEvent hn compTime hclock e₂) with h | heq | h
    · exact h
    · exfalso
      have := congrArg (clockEventRank compTime hclock) heq
      simp at this
      omega
    · exfalso
      have := clockEventRank_lt_of_prec hclock h
      simp at this
      omega

theorem monotone_clockEventTime {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) :
    Monotone (clockEventTime hn compTime hclock) := by
  intro e₁ e₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hprec := (clockPrec_nthClockEvent_iff hn hclock).2 hlt
    rcases hprec with hlt_t | ⟨heq_t, _⟩
    · exact hlt_t.le
    · exact heq_t.le

theorem clockEventRank_lt_of_time_lt {n : ℕ} {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {q₁ q₂ : ℕ × Fin n}
    (hlt : compTime q₁.2 q₁.1 < compTime q₂.2 q₂.1) :
    clockEventRank compTime hclock q₁ < clockEventRank compTime hclock q₂ :=
  clockEventRank_lt_of_prec hclock (Or.inl hlt)

theorem clockEventTime_pos {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) (e : ℕ) :
    0 < clockEventTime hn compTime hclock e := by
  rw [clockEventTime_apply]
  set q := nthClockEvent hn compTime hclock e
  exact (hclock.1 q.2).trans_le ((hclock.2.1 q.2).monotone (Nat.zero_le q.1))

@[simp]
theorem clockArrival_rank {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (m : ℕ) (i : Fin n) :
    clockArrival hn compTime hclock (clockEventRank compTime hclock (m, i)) = i := by
  rw [clockArrival_apply, nthClockEvent_rank]

theorem isFairArrival_clockArrival {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) :
    IsFairArrival (clockArrival hn compTime hclock) := by
  rw [isFairArrival_iff]
  intro e₀ i
  exact ⟨clockEventRank compTime hclock (e₀, i), self_le_clockEventRank hclock e₀ i, by simp⟩

end Papers.arxiv_2509_22860

end
