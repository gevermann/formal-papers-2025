module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.LyapunovTailBound

/-!
# Heterogeneous Many-Server Queueing Model under Join-the-Fastest-Shortest-Queue (JFSQ)

State space, arrival/departure transitions, JFSQ routing policies (both uniform tie-breaking and
lowest-index priority tie-breaking), the continuous-time Markov chain jump rate kernel,
irreducibility, unique stationary probability measure, and permutation equivariance under uniform
tie-breaking (`arXiv:2509.23918v1`, Section 2).
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

/-! ### 1. Finite-buffer many-server state space and single-step transitions -/

section StateSpace

/-- Queue-length vector `(q_0, ..., q_{N-1}) ∈ {0, ..., b}^N` across `N` heterogeneous servers
with buffer size `b - 1` (maximum capacity `b` per server, including the job in service). -/
abbrev QueueState (N b : ℕ) : Type := Fin N → Fin (b + 1)

/-- Route one arriving job to server `n`, capping at buffer capacity `b`. -/
@[expose] def addJob {N b : ℕ} (q : QueueState N b) (n : Fin N) : QueueState N b :=
  Function.update q n ⟨min ((q n : ℕ) + 1) b, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Complete one service at server `n`, floor-clamping at `0`. -/
@[expose] def subJob {N b : ℕ} (q : QueueState N b) (n : Fin N) : QueueState N b :=
  Function.update q n ⟨(q n : ℕ) - 1,
    Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp (q n).isLt))⟩

@[simp] theorem addJob_apply_self {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    (addJob q n n : ℕ) = min ((q n : ℕ) + 1) b := by
  simp [addJob]

@[simp] theorem addJob_apply_ne {N b : ℕ} (q : QueueState N b) {n m : Fin N} (hnm : m ≠ n) :
    addJob q n m = q m := by
  simp [addJob, hnm]

@[simp] theorem subJob_apply_self {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    (subJob q n n : ℕ) = (q n : ℕ) - 1 := by
  simp [subJob]

@[simp] theorem subJob_apply_ne {N b : ℕ} (q : QueueState N b) {n m : Fin N} (hnm : m ≠ n) :
    subJob q n m = q m := by
  simp [subJob, hnm]

theorem addJob_eq_self_iff {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    addJob q n = q ↔ (q n : ℕ) = b := by
  have hle : (q n : ℕ) ≤ b := Nat.lt_succ_iff.mp (q n).isLt
  constructor
  · intro h
    have h1 := congrArg (fun r : QueueState N b ↦ (r n : ℕ)) h
    simp only [addJob_apply_self] at h1
    omega
  · intro hb
    ext m
    by_cases hmn : m = n
    · subst hmn; simp [hb]
    · simp [hmn]

theorem subJob_eq_self_iff {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    subJob q n = q ↔ (q n : ℕ) = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun r : QueueState N b ↦ (r n : ℕ)) h
    simp only [subJob_apply_self] at h1
    omega
  · intro h0
    ext m
    by_cases hmn : m = n
    · subst hmn; simp [h0]
    · simp [hmn]

theorem addJob_ne_subJob {N b : ℕ} (q : QueueState N b) (n m : Fin N)
    (hn : (q n : ℕ) < b) : addJob q n ≠ subJob q m := by
  intro h
  have h1 := congrArg (fun r : QueueState N b ↦ (r n : ℕ)) h
  by_cases hnm : n = m
  · subst hnm; simp only [addJob_apply_self, subJob_apply_self] at h1; omega
  · simp only [addJob_apply_self, subJob_apply_ne q hnm] at h1; omega

/-- The empty queue state where every server is idle. -/
@[expose] def emptyQueueState (N b : ℕ) : QueueState N b := fun _ ↦ 0

/-- The full queue state where every server has `b` jobs. -/
@[expose] def fullQueueState (N b : ℕ) : QueueState N b := fun _ ↦ ⟨b, Nat.lt_succ_self b⟩

@[simp] theorem emptyQueueState_apply {N b : ℕ} (n : Fin N) :
    (emptyQueueState N b n : ℕ) = 0 := rfl

@[simp] theorem fullQueueState_apply {N b : ℕ} (n : Fin N) :
    (fullQueueState N b n : ℕ) = b := rfl

end StateSpace

/-! ### 2. Join-the-Fastest-Shortest-Queue (JFSQ) routing policies -/

section Routing

/-- Shortest queue length across all `N` servers in state `q`. -/
def minQueueLen {N b : ℕ} (q : QueueState N b) : ℕ :=
  Finset.univ.fold min b (fun n ↦ (q n : ℕ))

theorem minQueueLen_le {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    minQueueLen q ≤ (q n : ℕ) := by
  have hmem : n ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ n
  have hfold := Finset.fold_op_rel_iff_and (r := (· ≤ ·)) (op := min) (b := b)
    (f := fun k : Fin N ↦ (q k : ℕ)) (s := Finset.univ) (c := minQueueLen q)
    (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans h (Nat.min_le_left _ _), le_trans h (Nat.min_le_right _ _)⟩,
      fun ⟨h1, h2⟩ ↦ le_min h1 h2⟩)
  exact (hfold.mp le_rfl).2 n hmem

theorem exists_eq_minQueueLen {N b : ℕ} (hN : 0 < N) (q : QueueState N b) :
    ∃ n : Fin N, (q n : ℕ) = minQueueLen q := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' hne (fun n : Fin N ↦ (q n : ℕ))
  refine ⟨m, ?_⟩
  have hle1 : minQueueLen q ≤ (q m : ℕ) := minQueueLen_le q m
  have hle2 : (q m : ℕ) ≤ minQueueLen q := by
    have hfold := Finset.fold_op_rel_iff_and (r := (· ≤ ·)) (op := min) (b := b)
      (f := fun k : Fin N ↦ (q k : ℕ)) (s := Finset.univ) (c := (q m : ℕ))
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans h (Nat.min_le_left _ _), le_trans h (Nat.min_le_right _ _)⟩,
        fun ⟨h1, h2⟩ ↦ le_min h1 h2⟩)
    refine hfold.mpr ⟨?_, fun k _ ↦ ?_⟩
    · exact Nat.lt_succ_iff.mp (q m).isLt
    · rw [← hm]; exact Finset.inf'_le (fun k : Fin N ↦ (q k : ℕ)) (Finset.mem_univ k)
  exact le_antisymm hle2 hle1

theorem minQueueLen_le_b {N b : ℕ} (q : QueueState N b) : minQueueLen q ≤ b := by
  by_cases hN : 0 < N
  · obtain ⟨n, hn⟩ := exists_eq_minQueueLen hN q
    rw [← hn]
    have hlt := (q n).isLt
    omega
  · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    simp [minQueueLen]

theorem minQueueLen_eq_zero_iff {N b : ℕ} (hN : 0 < N) (q : QueueState N b) :
    minQueueLen q = 0 ↔ ∃ n : Fin N, (q n : ℕ) = 0 := by
  constructor
  · intro h0
    obtain ⟨n, hn⟩ := exists_eq_minQueueLen hN q
    exact ⟨n, hn.trans h0⟩
  · rintro ⟨n, hn⟩
    exact Nat.eq_zero_of_le_zero (hn ▸ minQueueLen_le q n)

theorem minQueueLen_eq_b_iff {N b : ℕ} (hN : 0 < N) (q : QueueState N b) :
    minQueueLen q = b ↔ ∀ n : Fin N, (q n : ℕ) = b := by
  constructor
  · intro hb n
    have h1 := minQueueLen_le q n
    have h2 : (q n : ℕ) ≤ b := Nat.lt_succ_iff.mp (q n).isLt
    omega
  · intro hall
    obtain ⟨n, hn⟩ := exists_eq_minQueueLen hN q
    exact hn.symm.trans (hall n)

/-- Maximum service rate among all servers achieving `minQueueLen q`. -/
def maxShortestRate {N b : ℕ} (μ : Fin N → ℝ) (q : QueueState N b) : ℝ :=
  Finset.univ.fold max 0 (fun n ↦ if (q n : ℕ) = minQueueLen q then μ n else 0)

theorem le_maxShortestRate {N b : ℕ} {μ : Fin N → ℝ}
    (q : QueueState N b) {n : Fin N} (hn : (q n : ℕ) = minQueueLen q) :
    μ n ≤ maxShortestRate μ q := by
  have hfold := Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (op := max) (b := 0)
    (f := fun k : Fin N ↦ if (q k : ℕ) = minQueueLen q then μ k else 0)
    (s := Finset.univ) (c := maxShortestRate μ q)
    (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩,
      fun ⟨h1, h2⟩ ↦ max_le h1 h2⟩)
  have h1 := (hfold.mp le_rfl).2 n (Finset.mem_univ n)
  simpa [hn] using h1

theorem exists_eq_maxShortestRate {N b : ℕ} (hN : 0 < N) {μ : Fin N → ℝ}
    (hμ : ∀ n, 0 < μ n) (q : QueueState N b) :
    ∃ n : Fin N, (q n : ℕ) = minQueueLen q ∧ μ n = maxShortestRate μ q := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ (q n : ℕ) = minQueueLen q)
  obtain ⟨n₀, hn₀⟩ := exists_eq_minQueueLen hN q
  have hS : S.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_univ n₀, hn₀⟩⟩
  obtain ⟨m, hmS, hmmax⟩ := Finset.exists_mem_eq_sup' hS μ
  have hm_min : (q m : ℕ) = minQueueLen q := (Finset.mem_filter.mp hmS).2
  refine ⟨m, hm_min, le_antisymm (le_maxShortestRate q hm_min) ?_⟩
  have hfold := Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (op := max) (b := 0)
    (f := fun k : Fin N ↦ if (q k : ℕ) = minQueueLen q then μ k else 0)
    (s := Finset.univ) (c := μ m)
    (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩,
      fun ⟨h1, h2⟩ ↦ max_le h1 h2⟩)
  refine hfold.mpr ⟨(hμ m).le, fun k _ ↦ ?_⟩
  split_ifs with hk
  · rw [← hmmax]
    exact Finset.le_sup' μ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  · exact (hμ m).le

/-- Set of JFSQ-optimal servers in state `q`: servers with shortest queue length and fastest
service rate among shortest-queue servers. -/
def jfsqOptimalSet {N b : ℕ} (μ : Fin N → ℝ) (q : QueueState N b) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun n : Fin N ↦
    (q n : ℕ) = minQueueLen q ∧ μ n = maxShortestRate μ q)

theorem mem_jfsqOptimalSet_iff {N b : ℕ} (μ : Fin N → ℝ) (q : QueueState N b) (n : Fin N) :
    n ∈ jfsqOptimalSet μ q ↔ (q n : ℕ) = minQueueLen q ∧ μ n = maxShortestRate μ q := by
  classical simp [jfsqOptimalSet]

theorem jfsqOptimalSet_nonempty {N b : ℕ} (hN : 0 < N) {μ : Fin N → ℝ}
    (hμ : ∀ n, 0 < μ n) (q : QueueState N b) : (jfsqOptimalSet μ q).Nonempty := by
  obtain ⟨n, hn1, hn2⟩ := exists_eq_maxShortestRate hN hμ q
  exact ⟨n, (mem_jfsqOptimalSet_iff μ q n).mpr ⟨hn1, hn2⟩⟩

/-- JFSQ routing probabilities with uniform tie-breaking over `jfsqOptimalSet μ q`. -/
def jfsqUniformProb {N b : ℕ} (μ : Fin N → ℝ) (q : QueueState N b) (n : Fin N) : ℝ :=
  if n ∈ jfsqOptimalSet μ q then 1 / ((jfsqOptimalSet μ q).card : ℝ) else 0

/-- JFSQ routing probabilities with deterministic lowest-index tie-breaking over
`jfsqOptimalSet μ q` (selecting the fastest server of smallest index among shortest queues). -/
def jfsqPriorityProb {N b : ℕ} (μ : Fin N → ℝ) (q : QueueState N b) (n : Fin N) : ℝ :=
  if h : (jfsqOptimalSet μ q).Nonempty then
    if n = (jfsqOptimalSet μ q).min' h then 1 else 0
  else 0

/-- Abstract characterization of any valid Join-the-Fastest-Shortest-Queue tie-breaking rule:
every incoming job is routed with probability `1` solely to servers minimizing queue length and,
among those, maximizing service rate. -/
structure IsJFSQRouting {N b : ℕ} (μ : Fin N → ℝ) (prob : QueueState N b → Fin N → ℝ) : Prop where
  nonneg : ∀ q n, 0 ≤ prob q n
  sum_eq_one : ∀ q, ∑ n : Fin N, prob q n = 1
  shortest : ∀ q n m, 0 < prob q n → (q n : ℕ) ≤ (q m : ℕ)
  fastest : ∀ q n m, 0 < prob q n → (q m : ℕ) = (q n : ℕ) → μ m ≤ μ n

theorem isJFSQRouting_jfsqUniformProb {N b : ℕ} (hN : 0 < N) {μ : Fin N → ℝ}
    (hμ : ∀ n, 0 < μ n) : IsJFSQRouting (b := b) μ (jfsqUniformProb μ) where
  nonneg q n := by
    dsimp only [jfsqUniformProb]; split_ifs <;> positivity
  sum_eq_one q := by
    dsimp only [jfsqUniformProb]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (jfsqOptimalSet μ q).card :=
      Nat.cast_pos.mpr (jfsqOptimalSet_nonempty hN hμ q).card_pos
    exact mul_one_div_cancel hpos.ne'
  shortest q n m hpos := by
    dsimp only [jfsqUniformProb] at hpos
    by_cases hn : n ∈ jfsqOptimalSet μ q
    · have hmin := ((mem_jfsqOptimalSet_iff μ q n).mp hn).1
      exact hmin ▸ minQueueLen_le q m
    · simp [hn] at hpos
  fastest q n m hpos hlen := by
    dsimp only [jfsqUniformProb] at hpos
    by_cases hn : n ∈ jfsqOptimalSet μ q
    · obtain ⟨hn_min, hn_max⟩ := (mem_jfsqOptimalSet_iff μ q n).mp hn
      rw [hn_max]
      exact le_maxShortestRate q (hlen.trans hn_min)
    · simp [hn] at hpos

theorem isJFSQRouting_jfsqPriorityProb {N b : ℕ} (hN : 0 < N) {μ : Fin N → ℝ}
    (hμ : ∀ n, 0 < μ n) : IsJFSQRouting (b := b) μ (jfsqPriorityProb μ) where
  nonneg q n := by
    dsimp only [jfsqPriorityProb]; split_ifs <;> norm_num
  sum_eq_one q := by
    have hne := jfsqOptimalSet_nonempty hN hμ q
    simp [jfsqPriorityProb, hne]
  shortest q n m hpos := by
    have hne := jfsqOptimalSet_nonempty hN hμ q
    by_cases hn : n = (jfsqOptimalSet μ q).min' hne
    · subst hn
      have hmin := ((mem_jfsqOptimalSet_iff μ q _).mp (Finset.min'_mem _ hne)).1
      exact hmin ▸ minQueueLen_le q m
    · simp [jfsqPriorityProb, hne, hn] at hpos
  fastest q n m hpos hlen := by
    have hne := jfsqOptimalSet_nonempty hN hμ q
    by_cases hn : n = (jfsqOptimalSet μ q).min' hne
    · subst hn
      obtain ⟨hn_min, hn_max⟩ := (mem_jfsqOptimalSet_iff μ q _).mp (Finset.min'_mem _ hne)
      rw [hn_max]
      exact le_maxShortestRate q (hlen.trans hn_min)
    · simp [jfsqPriorityProb, hne, hn] at hpos

theorem IsJFSQRouting.prob_eq_zero_of_busy_of_exists_idle {N b : ℕ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hprob : IsJFSQRouting μ prob)
    {q : QueueState N b} (hidle : ∃ m : Fin N, (q m : ℕ) = 0)
    {n : Fin N} (hbusy : 1 ≤ (q n : ℕ)) : prob q n = 0 := by
  by_cases hpos : 0 < prob q n
  · obtain ⟨m, hm⟩ := hidle
    have hle := hprob.shortest q n m hpos
    omega
  · linarith [hprob.nonneg q n]

theorem IsJFSQRouting.sum_prob_idle_eq_one {N b : ℕ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hprob : IsJFSQRouting μ prob)
    {q : QueueState N b} (hidle : ∃ m : Fin N, (q m : ℕ) = 0) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ (q n : ℕ) = 0), prob q n = 1 := by
  rw [Finset.sum_filter, ← hprob.sum_eq_one q]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : (q n : ℕ) = 0
  · simp [hn]
  · simp [hn, hprob.prob_eq_zero_of_busy_of_exists_idle hidle (Nat.one_le_iff_ne_zero.mpr hn)]

/-- Under deterministic lowest-index priority JFSQ (`jfsqPriorityProb`) and non-increasing rates,
whenever at least one of the first `K` servers is idle, the incoming job is routed to one of the
first `K` idle servers with probability `1` (even when `μ_{K-1} = μ_K`). -/
theorem jfsqPriorityProb_prefix_idle_eq_one {N b : ℕ} (hN : 0 < N) {μ : Fin N → ℝ}
    (hμ : ∀ n, 0 < μ n) (hanti : Antitone μ) {q : QueueState N b} {K : ℕ}
    (hidle : ∃ m : Fin N, m.val < K ∧ (q m : ℕ) = 0) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K ∧ (q n : ℕ) = 0),
      jfsqPriorityProb μ q n = 1 := by
  have hne := jfsqOptimalSet_nonempty hN hμ q
  let nstar : Fin N := (jfsqOptimalSet μ q).min' hne
  obtain ⟨m, hmK, hm0⟩ := hidle
  obtain ⟨hn_len, hn_rate⟩ := (mem_jfsqOptimalSet_iff μ q nstar).mp (Finset.min'_mem _ hne)
  have hmin0 : minQueueLen q = 0 := (minQueueLen_eq_zero_iff hN q).mpr ⟨m, hm0⟩
  have hn0 : (q nstar : ℕ) = 0 := hn_len.trans hmin0
  have hnK : nstar.val < K := by
    by_cases hle : m ≤ nstar
    · have hm_opt : m ∈ jfsqOptimalSet μ q := by
        rw [mem_jfsqOptimalSet_iff]
        exact ⟨hm0.trans hmin0.symm, le_antisymm
          (le_maxShortestRate q (hm0.trans hmin0.symm))
          (hn_rate ▸ hanti hle)⟩
      exact lt_of_le_of_lt (Finset.min'_le _ m hm_opt) hmK
    · exact lt_trans (lt_of_not_ge hle) hmK
  have hmem : nstar ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K ∧ (q n : ℕ) = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnK, hn0⟩
  rw [Finset.sum_eq_single nstar]
  · simp [jfsqPriorityProb, hne, nstar]
  · intro n _ hne'
    simp [jfsqPriorityProb, hne, nstar, hne']
  · intro hnot; exact False.elim (hnot hmem)

/-- Under general JFSQ routing with a strict rate gap `μ_K < μ_{K-1}` (or `K = N`), whenever one of
the first `K` servers is idle, the incoming job is routed to one of the first `K` idle servers
with probability `1`. -/
theorem IsJFSQRouting.prefix_idle_eq_one_of_strict_gap {N b : ℕ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hprob : IsJFSQRouting μ prob)
    {q : QueueState N b} {K : ℕ} (hidle : ∃ m : Fin N, m.val < K ∧ (q m : ℕ) = 0)
    (hgap : ∀ n : Fin N, K ≤ n.val → ∀ m : Fin N, m.val < K → μ n < μ m) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K ∧ (q n : ℕ) = 0), prob q n = 1 := by
  obtain ⟨m₀, hm₀K, hm₀0⟩ := hidle
  rw [Finset.sum_filter, ← hprob.sum_eq_one q]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n.val < K ∧ (q n : ℕ) = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    by_cases hpos : 0 < prob q n
    · have hlen : (q n : ℕ) ≤ (q m₀ : ℕ) := hprob.shortest q n m₀ hpos
      have hn0 : (q n : ℕ) = 0 := by omega
      have hnK : K ≤ n.val := Nat.not_lt.mp fun hlt ↦ hn ⟨hlt, hn0⟩
      have hrate := hprob.fastest q n m₀ hpos (hm₀0.trans hn0.symm)
      linarith [hgap n hnK m₀ hm₀K]
    · linarith [hprob.nonneg q n]

theorem IsJFSQRouting.prob_eq_zero_of_full_of_exists_nonfull {N b : ℕ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hprob : IsJFSQRouting μ prob)
    {q : QueueState N b} (hnonfull : ∃ m : Fin N, (q m : ℕ) < b)
    {n : Fin N} (hfull : (q n : ℕ) = b) : prob q n = 0 := by
  by_cases hpos : 0 < prob q n
  · obtain ⟨m, hm⟩ := hnonfull
    have hle := hprob.shortest q n m hpos
    omega
  · linarith [hprob.nonneg q n]

end Routing

/-! ### 3. Continuous-time Markov chain jump kernel, stationary measure, and symmetry -/

section CTMC

/-- Continuous-time Markov chain off-diagonal jump rate kernel for the `N`-server JFSQ system
with total arrival rate `lam * N`, service rates `μ`, and routing probabilities `prob`. -/
def jfsqRateKernel {N b : ℕ} (lam : ℝ) (μ : Fin N → ℝ)
    (prob : QueueState N b → Fin N → ℝ) (q q' : QueueState N b) : ℝ := by
  classical
  exact if q = q' then 0
    else (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) +
         (∑ n : Fin N, if q' = subJob q n then μ n else 0)

theorem jfsqRateKernel_apply_of_ne {N b : ℕ} (lam : ℝ) (μ : Fin N → ℝ)
    (prob : QueueState N b → Fin N → ℝ) {q q' : QueueState N b} (hqq' : q ≠ q') :
    jfsqRateKernel lam μ prob q q' =
      (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) +
      (∑ n : Fin N, if q' = subJob q n then μ n else 0) := by
  classical simp [jfsqRateKernel, hqq']

theorem hasNonnegOffDiag_jfsqRateKernel {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ n, 0 ≤ μ n)
    (hprob : ∀ q n, 0 ≤ prob q n) :
    ProbabilityTheory.HasNonnegOffDiag (jfsqRateKernel lam μ prob) := by
  classical
  intro q q' hqq'
  simp only [jfsqRateKernel, hqq', ↓reduceIte]
  refine add_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Finset.sum_nonneg fun n _ ↦ ?_)
  · split_ifs
    · exact mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg N)) (hprob q n)
    · exact le_rfl
  · split_ifs
    · exact hμ n
    · exact le_rfl

/-- Exact generator expansion
`(L g)(q) = ∑_n λ N P_n(q) (g(q + e_n) - g(q)) + ∑_n μ_n (g(q - e_n) - g(q))`. -/
theorem jumpGenerator_jfsqRateKernel_eq {N b : ℕ} (lam : ℝ) (μ : Fin N → ℝ)
    (prob : QueueState N b → Fin N → ℝ) (g : QueueState N b → ℝ) (q : QueueState N b) :
    ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob) g q =
      (∑ n : Fin N, lam * N * prob q n * (g (addJob q n) - g q)) +
      (∑ n : Fin N, μ n * (g (subJob q n) - g q)) := by
  classical
  rw [ProbabilityTheory.jumpGenerator_apply]
  have hterm : ∀ q' : QueueState N b,
      jfsqRateKernel lam μ prob q q' * (g q' - g q) =
        (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n * (g (addJob q n) - g q) else 0) +
        (∑ n : Fin N, if q' = subJob q n then μ n * (g (subJob q n) - g q) else 0) := by
    intro q'
    dsimp only [jfsqRateKernel]
    by_cases hqq' : q = q'
    · subst hqq'
      simp only [↓reduceIte, zero_mul]
      have h1 : (∑ n : Fin N, if q = addJob q n then
          lam * N * prob q n * (g (addJob q n) - g q) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        split_ifs with h
        · rw [← h]; simp
        · rfl
      have h2 : (∑ n : Fin N, if q = subJob q n then
          μ n * (g (subJob q n) - g q) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        split_ifs with h
        · rw [← h]; simp
        · rfl
      rw [h1, h2, add_zero]
    · simp only [hqq', ↓reduceIte, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with h
        · subst h; rfl
        · ring
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with h
        · subst h; rfl
        · ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> simp

private lemma jfsqRateKernel_addJob_pos {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 ≤ μ n)
    (hprob_nonneg : ∀ q n, 0 ≤ prob q n) {q : QueueState N b} {n : Fin N}
    (hn_lt : (q n : ℕ) < b) (hn_prob : 0 < prob q n) :
    q ≠ addJob q n ∧ 0 < jfsqRateKernel lam μ prob q (addJob q n) := by
  classical
  have hne : q ≠ addJob q n := fun h ↦ by
    have := (addJob_eq_self_iff q n).mp h.symm
    omega
  refine ⟨hne, ?_⟩
  simp only [jfsqRateKernel, hne, ↓reduceIte]
  have harr : 0 < ∑ m : Fin N, if addJob q n = addJob q m then lam * N * prob q m else 0 := by
    refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨n, Finset.mem_univ n, ?_⟩
    · split_ifs
      · exact mul_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg N)) (hprob_nonneg q m)
      · exact le_rfl
    · simp only [↓reduceIte]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos n)
      exact mul_pos (mul_pos hlam hN_pos) hn_prob
  have hdep : 0 ≤ ∑ m : Fin N, if addJob q n = subJob q m then μ m else 0 :=
    Finset.sum_nonneg fun m _ ↦ by
      split_ifs
      · exact hμ m
      · exact le_rfl
  linarith

private lemma jfsqRateKernel_subJob_pos {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ n, 0 < μ n)
    (hprob_nonneg : ∀ q n, 0 ≤ prob q n) {q : QueueState N b} {n : Fin N}
    (hn_pos : 0 < (q n : ℕ)) :
    q ≠ subJob q n ∧ 0 < jfsqRateKernel lam μ prob q (subJob q n) := by
  classical
  have hne : q ≠ subJob q n := fun h ↦ by
    have := (subJob_eq_self_iff q n).mp h.symm
    omega
  refine ⟨hne, ?_⟩
  simp only [jfsqRateKernel, hne, ↓reduceIte]
  have harr : 0 ≤ ∑ m : Fin N, if subJob q n = addJob q m then lam * N * prob q m else 0 :=
    Finset.sum_nonneg fun m _ ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg N)) (hprob_nonneg q m)
      · exact le_rfl
  have hdep : 0 < ∑ m : Fin N, if subJob q n = subJob q m then μ m else 0 := by
    refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨n, Finset.mem_univ n, ?_⟩
    · split_ifs
      · exact (hμ m).le
      · exact le_rfl
    · simp only [↓reduceIte]
      exact hμ n
  linarith

private lemma reflTransGen_to_full {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    ∀ (k : ℕ) (q : QueueState N b),
      N * b - (∑ n : Fin N, (q n : ℕ)) = k →
      Relation.ReflTransGen
        (fun a c : QueueState N b ↦ a ≠ c ∧ 0 < jfsqRateKernel lam μ prob a c)
        q (fullQueueState N b)
  | 0, q, hk => by
    have hsum_le : ∑ n : Fin N, (q n : ℕ) ≤ N * b := by
      calc ∑ n : Fin N, (q n : ℕ) ≤ ∑ _n : Fin N, b :=
            Finset.sum_le_sum fun n _ ↦ Nat.lt_succ_iff.mp (q n).isLt
        _ = N * b := by simp
    have hsum_eq : ∑ n : Fin N, (q n : ℕ) = N * b := by omega
    have hall : ∀ n : Fin N, (q n : ℕ) = b := by
      by_contra hnot
      push Not at hnot
      obtain ⟨m, hm⟩ := hnot
      have hm_lt : (q m : ℕ) < b :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (q m).isLt) hm
      have hlt : ∑ n : Fin N, (q n : ℕ) < ∑ _n : Fin N, b :=
        Finset.sum_lt_sum (fun n _ ↦ Nat.lt_succ_iff.mp (q n).isLt) ⟨m, Finset.mem_univ m, hm_lt⟩
      simp at hlt
      omega
    have hq_eq : q = fullQueueState N b := by
      ext n; exact hall n
    subst hq_eq
    exact Relation.ReflTransGen.refl
  | k + 1, q, hk => by
    have hnot_all : ¬ ∀ n : Fin N, (q n : ℕ) = b := by
      intro hall
      have hsum : ∑ n : Fin N, (q n : ℕ) = N * b := by simp [hall]
      omega
    push Not at hnot_all
    obtain ⟨m, hm_ne⟩ := hnot_all
    have hm_lt : (q m : ℕ) < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp (q m).isLt) hm_ne
    have hex_prob : ∃ n : Fin N, 0 < prob q n := by
      by_contra hno
      push Not at hno
      have hsum0 : ∑ n : Fin N, prob q n ≤ 0 := Finset.sum_nonpos fun n _ ↦ hno n
      linarith [hprob.sum_eq_one q]
    obtain ⟨n, hn_prob⟩ := hex_prob
    have hn_le : (q n : ℕ) ≤ (q m : ℕ) := hprob.shortest q n m hn_prob
    have hn_lt : (q n : ℕ) < b := lt_of_le_of_lt hn_le hm_lt
    have hstep := jfsqRateKernel_addJob_pos hlam (fun i ↦ (hμ i).le) hprob.nonneg hn_lt hn_prob
    have hsum_step : ∑ i : Fin N, (addJob q n i : ℕ) = (∑ i : Fin N, (q i : ℕ)) + 1 := by
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
      have hself : (addJob q n n : ℕ) = (q n : ℕ) + 1 := by
        simp only [addJob_apply_self]; omega
      have hrest : ∑ i ∈ Finset.univ.erase n, (addJob q n i : ℕ) =
          ∑ i ∈ Finset.univ.erase n, (q i : ℕ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [addJob_apply_ne q (Finset.ne_of_mem_erase hi)]
      rw [hself, hrest]; omega
    have hk' : N * b - (∑ i : Fin N, (addJob q n i : ℕ)) = k := by omega
    exact Relation.ReflTransGen.head hstep (reflTransGen_to_full hlam hμ hprob k (addJob q n) hk')

private lemma reflTransGen_from_le {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ n, 0 < μ n)
    (hprob_nonneg : ∀ q n, 0 ≤ prob q n) :
    ∀ (k : ℕ) (q v : QueueState N b),
      (∀ n : Fin N, (v n : ℕ) ≤ (q n : ℕ)) →
      (∑ n : Fin N, ((q n : ℕ) - (v n : ℕ))) = k →
      Relation.ReflTransGen
        (fun a c : QueueState N b ↦ a ≠ c ∧ 0 < jfsqRateKernel lam μ prob a c)
        q v
  | 0, q, v, hle, hk => by
    have hall : ∀ n : Fin N, (q n : ℕ) - (v n : ℕ) = 0 := by
      intro n
      have h1 : (q n : ℕ) - (v n : ℕ) ≤ ∑ i : Fin N, ((q i : ℕ) - (v i : ℕ)) :=
        Finset.single_le_sum (f := fun i : Fin N ↦ (q i : ℕ) - (v i : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ n)
      omega
    have hqv : q = v := by
      ext n
      have h1 := hle n
      have h2 := hall n
      omega
    subst hqv
    exact Relation.ReflTransGen.refl
  | k + 1, q, v, hle, hk => by
    have hex : ∃ n : Fin N, 0 < (q n : ℕ) - (v n : ℕ) := by
      by_contra hno
      push Not at hno
      have hsum0 : ∑ n : Fin N, ((q n : ℕ) - (v n : ℕ)) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ Nat.eq_zero_of_le_zero (hno n)
      omega
    obtain ⟨n, hn_diff⟩ := hex
    have hn_lt : (v n : ℕ) < (q n : ℕ) := by omega
    have hstep :=
      jfsqRateKernel_subJob_pos hlam hμ hprob_nonneg (lt_of_le_of_lt (Nat.zero_le _) hn_lt)
    have hle' : ∀ i : Fin N, (v i : ℕ) ≤ (subJob q n i : ℕ) := by
      intro i
      by_cases hin : i = n
      · subst hin; simp only [subJob_apply_self]; omega
      · rw [subJob_apply_ne q hin]; exact hle i
    have hk' : ∑ i : Fin N, ((subJob q n i : ℕ) - (v i : ℕ)) = k := by
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at hk ⊢
      have hself : (subJob q n n : ℕ) - (v n : ℕ) + 1 = (q n : ℕ) - (v n : ℕ) := by
        simp only [subJob_apply_self]; omega
      have hrest : ∑ i ∈ Finset.univ.erase n, ((subJob q n i : ℕ) - (v i : ℕ)) =
          ∑ i ∈ Finset.univ.erase n, ((q i : ℕ) - (v i : ℕ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [subJob_apply_ne q (Finset.ne_of_mem_erase hi)]
      rw [hrest] at ⊢
      omega
    exact Relation.ReflTransGen.head hstep
      (reflTransGen_from_le hlam hμ hprob_nonneg k (subJob q n) v hle' hk')

/-- Under positive arrival rate, positive service rates, and any valid JFSQ routing rule, the CTMC
jump kernel is irreducible on `QueueState N b`. -/
theorem isIrreducibleGenerator_jfsqRateKernel {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    (ProbabilityTheory.jumpRateMatrix (jfsqRateKernel lam μ prob)).IsIrreducibleGenerator := by
  rw [ProbabilityTheory.isIrreducibleGenerator_jumpRateMatrix_iff]
  refine ⟨hasNonnegOffDiag_jfsqRateKernel hlam.le (fun n ↦ (hμ n).le) hprob.nonneg, fun u v ↦ ?_⟩
  have h1 := reflTransGen_to_full hlam hμ hprob (N * b - ∑ n : Fin N, (u n : ℕ)) u rfl
  have h2 := reflTransGen_from_le hlam.le hμ hprob.nonneg
    (∑ n : Fin N, ((fullQueueState N b n : ℕ) - (v n : ℕ)))
    (fullQueueState N b) v (fun n ↦ Nat.lt_succ_iff.mp (v n).isLt) rfl
  exact h1.trans h2

/-- Unique stationary probability measure of the JFSQ continuous-time Markov chain. -/
def jfsqStationary {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) : Measure (QueueState N b) :=
  Classical.choose
    (ProbabilityTheory.existsUnique_isJumpInvariant_of_irreducible (jfsqRateKernel lam μ prob)
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ hprob))

theorem isProbabilityMeasure_jfsqStationary {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    IsProbabilityMeasure (jfsqStationary hlam hμ hprob) :=
  (Classical.choose_spec
    (ProbabilityTheory.existsUnique_isJumpInvariant_of_irreducible (jfsqRateKernel lam μ prob)
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ hprob))).1.1

theorem isJumpInvariant_jfsqStationary {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    ProbabilityTheory.IsJumpInvariant (jfsqStationary hlam hμ hprob)
      (jfsqRateKernel lam μ prob) :=
  (Classical.choose_spec
    (ProbabilityTheory.existsUnique_isJumpInvariant_of_irreducible (jfsqRateKernel lam μ prob)
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ hprob))).1.2

theorem eq_jfsqStationary {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) {π : Measure (QueueState N b)}
    [IsProbabilityMeasure π]
    (hinv : ProbabilityTheory.IsJumpInvariant π (jfsqRateKernel lam μ prob)) :
    π = jfsqStationary hlam hμ hprob :=
  (Classical.choose_spec
    (ProbabilityTheory.existsUnique_isJumpInvariant_of_irreducible (jfsqRateKernel lam μ prob)
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ hprob))).2 π ⟨inferInstance, hinv⟩

private lemma minQueueLen_comp_perm {N b : ℕ} (σ : Equiv.Perm (Fin N)) (q : QueueState N b) :
    minQueueLen (q ∘ σ) = minQueueLen q := by
  refine le_antisymm ?_ ?_
  · have hfold := Finset.fold_op_rel_iff_and (r := (· ≤ ·)) (op := min) (b := b)
      (f := fun k : Fin N ↦ (q k : ℕ)) (s := Finset.univ) (c := minQueueLen (q ∘ σ))
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans h (Nat.min_le_left _ _), le_trans h (Nat.min_le_right _ _)⟩,
        fun ⟨h1, h2⟩ ↦ le_min h1 h2⟩)
    refine hfold.mpr ⟨?_, fun k _ ↦ ?_⟩
    · by_cases hN : 0 < N
      · obtain ⟨m, _⟩ := exists_eq_minQueueLen hN (q ∘ σ)
        exact le_trans (minQueueLen_le (q ∘ σ) m) (Nat.lt_succ_iff.mp (q (σ m)).isLt)
      · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
        subst hN0; rfl
    · have h1 := minQueueLen_le (q ∘ σ) (σ.symm k)
      simpa using h1
  · have hfold := Finset.fold_op_rel_iff_and (r := (· ≤ ·)) (op := min) (b := b)
      (f := fun k : Fin N ↦ ((q ∘ σ) k : ℕ)) (s := Finset.univ) (c := minQueueLen q)
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans h (Nat.min_le_left _ _), le_trans h (Nat.min_le_right _ _)⟩,
        fun ⟨h1, h2⟩ ↦ le_min h1 h2⟩)
    refine hfold.mpr ⟨?_, fun k _ ↦ minQueueLen_le q (σ k)⟩
    by_cases hN : 0 < N
    · obtain ⟨m, _⟩ := exists_eq_minQueueLen hN q
      exact le_trans (minQueueLen_le q m) (Nat.lt_succ_iff.mp (q m).isLt)
    · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
      subst hN0; rfl

private lemma maxShortestRate_comp_perm {N b : ℕ} {μ : Fin N → ℝ} (σ : Equiv.Perm (Fin N))
    (hμσ : ∀ n : Fin N, μ (σ n) = μ n) (q : QueueState N b) :
    maxShortestRate μ (q ∘ σ) = maxShortestRate μ q := by
  have hmin := minQueueLen_comp_perm σ q
  refine le_antisymm ?_ ?_
  · have hfold := Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (op := max) (b := 0)
      (f := fun k : Fin N ↦ if ((q ∘ σ) k : ℕ) = minQueueLen (q ∘ σ) then μ k else 0)
      (s := Finset.univ) (c := maxShortestRate μ q)
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ max_le h1 h2⟩)
    have hfold0 := Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (op := max) (b := 0)
      (f := fun j : Fin N ↦ if (q j : ℕ) = minQueueLen q then μ j else 0)
      (s := Finset.univ) (c := maxShortestRate μ q)
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ max_le h1 h2⟩)
    refine hfold.mpr ⟨(hfold0.mp le_rfl).1, fun k _ ↦ ?_⟩
    split_ifs with hk
    · rw [← hμσ k]
      exact le_maxShortestRate q (by simpa [hmin] using hk)
    · exact (hfold0.mp le_rfl).1
  · have hfold := Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (op := max) (b := 0)
      (f := fun k : Fin N ↦ if (q k : ℕ) = minQueueLen q then μ k else 0)
      (s := Finset.univ) (c := maxShortestRate μ (q ∘ σ))
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ max_le h1 h2⟩)
    have hfoldσ := Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (op := max) (b := 0)
      (f := fun k : Fin N ↦ if ((q ∘ σ) k : ℕ) = minQueueLen (q ∘ σ) then μ k else 0)
      (s := Finset.univ) (c := maxShortestRate μ (q ∘ σ))
      (fun {x y z} ↦ ⟨fun h ↦ ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ max_le h1 h2⟩)
    refine hfold.mpr ⟨(hfoldσ.mp le_rfl).1, fun k _ ↦ ?_⟩
    split_ifs with hk
    · have hle := (hfoldσ.mp le_rfl).2 (σ.symm k) (Finset.mem_univ _)
      have hk' : ((q ∘ σ) (σ.symm k) : ℕ) = minQueueLen (q ∘ σ) := by simpa [hmin] using hk
      simp only [hk', ↓reduceIte] at hle
      have hμk : μ (σ.symm k) = μ k := Eq.symm (by simpa using hμσ (σ.symm k))
      rwa [hμk] at hle
    · exact (hfoldσ.mp le_rfl).1

/-- Permutation equivariance of uniform JFSQ tie-breaking when service rates are invariant under
`σ : Equiv.Perm (Fin N)`. -/
theorem jfsqUniformProb_perm_eq {N b : ℕ} {μ : Fin N → ℝ} (σ : Equiv.Perm (Fin N))
    (hμσ : ∀ n : Fin N, μ (σ n) = μ n) (q : QueueState N b) (n : Fin N) :
    jfsqUniformProb μ (q ∘ σ) n = jfsqUniformProb μ q (σ n) := by
  classical
  have hmin := minQueueLen_comp_perm σ q
  have hmax := maxShortestRate_comp_perm σ hμσ q
  have hmem : ∀ m : Fin N, m ∈ jfsqOptimalSet μ (q ∘ σ) ↔ σ m ∈ jfsqOptimalSet μ q := by
    intro m
    simp only [mem_jfsqOptimalSet_iff, Function.comp_apply, hmin, hmax, hμσ]
  have hcard : (jfsqOptimalSet μ (q ∘ σ)).card = (jfsqOptimalSet μ q).card :=
    Finset.card_bij (fun m _ ↦ σ m) (fun m hm ↦ (hmem m).mp hm)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun m hm ↦ ⟨σ.symm m, (hmem (σ.symm m)).mpr (by simpa using hm), σ.apply_symm_apply m⟩)
  dsimp only [jfsqUniformProb]
  by_cases hn : n ∈ jfsqOptimalSet μ (q ∘ σ)
  · simp only [hn, (hmem n).mp hn, ↓reduceIte, hcard]
  · have hn' : σ n ∉ jfsqOptimalSet μ q := mt (hmem n).mpr hn
    simp only [hn, hn', ↓reduceIte]

/-- Equal single-server queue-length marginals under uniform JFSQ tie-breaking when service rates
are invariant under `σ`. -/
theorem jfsqStationary_uniform_perm_eq {N b : ℕ} (hN : 0 < N) {lam : ℝ} {μ : Fin N → ℝ}
    (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n) (σ : Equiv.Perm (Fin N))
    (hμσ : ∀ n : Fin N, μ (σ n) = μ n) (n : Fin N) (k : ℕ) :
    (jfsqStationary hlam hμ (isJFSQRouting_jfsqUniformProb (b := b) hN hμ)).real
        {q : QueueState N b | (q (σ n) : ℕ) = k} =
      (jfsqStationary hlam hμ (isJFSQRouting_jfsqUniformProb (b := b) hN hμ)).real
        {q : QueueState N b | (q n : ℕ) = k} := by
  let e : QueueState N b ≃ QueueState N b :=
    Equiv.piCongrLeft' (fun _ : Fin N ↦ Fin (b + 1)) σ
  have he_apply : ∀ (q : QueueState N b) (m : Fin N), e q m = q (σ.symm m) := fun q m ↦ by
    simp [e]
  have he_eq : ∀ q : QueueState N b, e q = q ∘ σ.symm := fun q ↦ funext (he_apply q)
  have he_add : ∀ (q : QueueState N b) (m : Fin N), e (addJob q (σ.symm m)) = addJob (e q) m := by
    intro q m
    ext i
    by_cases him : i = m
    · subst him; simp [he_apply, addJob]
    · have hne : σ.symm i ≠ σ.symm m := fun h' ↦ him (σ.symm.injective h')
      simp [he_apply, addJob, him, hne]
  have he_sub : ∀ (q : QueueState N b) (m : Fin N), e (subJob q (σ.symm m)) = subJob (e q) m := by
    intro q m
    ext i
    by_cases him : i = m
    · subst him; simp [he_apply, subJob]
    · have hne : σ.symm i ≠ σ.symm m := fun h' ↦ him (σ.symm.injective h')
      simp [he_apply, subJob, him, hne]
  have hker : ∀ q q' : QueueState N b,
      jfsqRateKernel lam μ (jfsqUniformProb μ) (e q) (e q') =
        jfsqRateKernel lam μ (jfsqUniformProb μ) q q' := by
    intro q q'
    classical
    dsimp only [jfsqRateKernel]
    by_cases hqq' : q = q'
    · subst hqq'; simp
    · have heqq' : e q ≠ e q' := fun h ↦ hqq' (e.injective h)
      simp only [heqq', hqq', ↓reduceIte]
      congr 1
      · refine Fintype.sum_equiv σ.symm _ _ fun m ↦ ?_
        have hperm : jfsqUniformProb μ (e q) m = jfsqUniformProb μ q (σ.symm m) := by
          rw [he_eq]
          exact jfsqUniformProb_perm_eq σ.symm (fun i ↦ by
            have := hμσ (σ.symm i); simpa using this.symm) q m
        have hadd : e q' = addJob (e q) m ↔ q' = addJob q (σ.symm m) := by
          rw [← he_add q m]
          exact e.injective.eq_iff
        by_cases hcond : q' = addJob q (σ.symm m)
        · rw [hadd.mpr hcond]
          simp only [hcond, ↓reduceIte, hperm]
        · have hcond' : ¬ e q' = addJob (e q) m := mt hadd.mp hcond
          simp only [hcond', hcond, ↓reduceIte]
      · refine Fintype.sum_equiv σ.symm _ _ fun m ↦ ?_
        have hsub : e q' = subJob (e q) m ↔ q' = subJob q (σ.symm m) := by
          rw [← he_sub q m]
          exact e.injective.eq_iff
        have hμm : μ m = μ (σ.symm m) := by
          have := hμσ (σ.symm m); simpa using this
        by_cases hcond : q' = subJob q (σ.symm m)
        · rw [hsub.mpr hcond]
          simp only [hcond, ↓reduceIte, hμm]
        · have hcond' : ¬ e q' = subJob (e q) m := mt hsub.mp hcond
          simp only [hcond', hcond, ↓reduceIte]
  let π := jfsqStationary hlam hμ (isJFSQRouting_jfsqUniformProb (b := b) hN hμ)
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam hμ (isJFSQRouting_jfsqUniformProb (b := b) hN hμ)
  have hinv := isJumpInvariant_jfsqStationary hlam hμ (isJFSQRouting_jfsqUniformProb (b := b) hN hμ)
  have hmeas_e : Measurable e := Measurable.of_discrete
  have : IsProbabilityMeasure (π.map e) :=
    ⟨by rw [Measure.map_apply hmeas_e MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_eq : π.map e = π :=
    (hinv.measure_map_equiv e (fun _ _ _ ↦ hker _ _)).eq_of_irreducible
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ (isJFSQRouting_jfsqUniformProb (b := b) hN hμ))
      hinv
  have hset : e ⁻¹' {q : QueueState N b | (q (σ n) : ℕ) = k} =
      {q : QueueState N b | (q n : ℕ) = k} := by
    ext q
    simp [Set.mem_ofPred_eq, he_apply]
  calc π.real {q : QueueState N b | (q (σ n) : ℕ) = k}
      = (π.map e).real {q : QueueState N b | (q (σ n) : ℕ) = k} := by rw [hmap_eq]
    _ = π.real (e ⁻¹' {q : QueueState N b | (q (σ n) : ℕ) = k}) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply hmeas_e MeasurableSet.of_discrete]
    _ = π.real {q : QueueState N b | (q n : ℕ) = k} := by rw [hset]

end CTMC

end Papers.arxiv_2509_23918
