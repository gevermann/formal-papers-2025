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

public import «Papers».arxiv_2509_23918.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Steady-State Performance Metrics, Little's Law, and Heavy-Traffic Regimes

Steady-state average queue length, waiting jobs, busy/idle server counts, blocking and waiting
probabilities, Little's law identities for `𝔼[W]`, `𝔼[S]`, and `𝔼[T_Q]`, the unconditional
service-rate lower bound `1 / μ_1 ≤ 𝔼[T_Q]`, and the Sub-Halfin–Whitt and Super-Halfin–Whitt
regime assumptions (`arXiv:2509.23918v1`, Section 2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

/-! ### 1. Steady-state performance metrics and Little's law identities -/

section Metrics

/-- Total number of jobs in the system in state `q`. -/
def totalQueueLen {N b : ℕ} (q : QueueState N b) : ℝ :=
  ∑ n : Fin N, (q n : ℝ)

theorem totalQueueLen_def {N b : ℕ} (q : QueueState N b) :
    totalQueueLen q = ∑ n : Fin N, (q n : ℝ) := by
  dsimp only [totalQueueLen]

/-- Total number of waiting jobs (excluding jobs in service) in state `q`. -/
@[expose] def totalWaitingJobs {N b : ℕ} (q : QueueState N b) : ℝ :=
  ∑ n : Fin N, (((q n : ℕ) - 1 : ℕ) : ℝ)

theorem totalWaitingJobs_eq {N b : ℕ} (q : QueueState N b) :
    totalWaitingJobs q = ∑ n : Fin N, (((q n : ℕ) - 1 : ℕ) : ℝ) := rfl

/-- Number of busy servers (`q_n ≥ 1`) in state `q`. -/
@[expose] def totalBusyServers {N b : ℕ} (q : QueueState N b) : ℝ :=
  ∑ n : Fin N, if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0

theorem totalBusyServers_eq {N b : ℕ} (q : QueueState N b) :
    totalBusyServers q = ∑ n : Fin N, if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0 := rfl

/-- Number of idle servers (`q_n = 0`) in state `q`. -/
@[expose] def totalIdleServers {N b : ℕ} (q : QueueState N b) : ℝ :=
  ∑ n : Fin N, if (q n : ℕ) = 0 then (1 : ℝ) else 0

theorem totalQueueLen_eq_busy_add_waiting {N b : ℕ} (q : QueueState N b) :
    totalQueueLen q = totalBusyServers q + totalWaitingJobs q := by
  dsimp only [totalQueueLen, totalBusyServers, totalWaitingJobs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : (q n : ℕ) = 0
  · simp [hn]
  · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr hn
    simp only [h1, ↓reduceIte, Nat.cast_sub h1, Nat.cast_one]
    ring

theorem totalBusyServers_add_idle {N b : ℕ} (q : QueueState N b) :
    totalBusyServers q + totalIdleServers q = (N : ℝ) := by
  dsimp only [totalBusyServers, totalIdleServers]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ n : Fin N,
      (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) + (if (q n : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
    intro n
    by_cases hn : (q n : ℕ) = 0
    · simp [hn]
    · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr hn
      simp [hn, h1]
  simp_rw [hterm]
  simp

theorem totalQueueLen_nonneg {N b : ℕ} (q : QueueState N b) :
    0 ≤ totalQueueLen q :=
  Finset.sum_nonneg fun _n _ ↦ Nat.cast_nonneg _

theorem totalQueueLen_le {N b : ℕ} (q : QueueState N b) :
    totalQueueLen q ≤ (N : ℝ) * (b : ℝ) := by
  calc totalQueueLen q ≤ ∑ _n : Fin N, (b : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (q n).isLt
    _ = (N : ℝ) * (b : ℝ) := by simp

theorem totalQueueLen_addJob_of_lt {N b : ℕ} (q : QueueState N b) {n : Fin N}
    (hn : (q n : ℕ) < b) :
    totalQueueLen (addJob q n) = totalQueueLen q + 1 := by
  classical
  dsimp only [totalQueueLen]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hself : ((addJob q n n : ℕ) : ℝ) = ((q n : ℕ) : ℝ) + 1 := by
    simp only [addJob_apply_self]
    exact_mod_cast Nat.min_eq_left (Nat.succ_le_of_lt hn)
  have hrest : ∑ i ∈ Finset.univ.erase n, ((addJob q n i : ℕ) : ℝ) =
      ∑ i ∈ Finset.univ.erase n, ((q i : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [addJob_apply_ne q (Finset.ne_of_mem_erase hi)]
  rw [hself, hrest]; ring

theorem totalQueueLen_subJob_of_pos {N b : ℕ} (q : QueueState N b) {n : Fin N}
    (hn : 1 ≤ (q n : ℕ)) :
    totalQueueLen (subJob q n) = totalQueueLen q - 1 := by
  classical
  dsimp only [totalQueueLen]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hself : ((subJob q n n : ℕ) : ℝ) = ((q n : ℕ) : ℝ) - 1 := by
    simp only [subJob_apply_self, Nat.cast_sub hn, Nat.cast_one]
  have hrest : ∑ i ∈ Finset.univ.erase n, ((subJob q n i : ℕ) : ℝ) =
      ∑ i ∈ Finset.univ.erase n, ((q i : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [subJob_apply_ne q (Finset.ne_of_mem_erase hi)]
  rw [hself, hrest]; ring

theorem totalWaitingJobs_nonneg {N b : ℕ} (q : QueueState N b) :
    0 ≤ totalWaitingJobs q :=
  Finset.sum_nonneg fun _n _ ↦ Nat.cast_nonneg _

theorem totalBusyServers_nonneg {N b : ℕ} (q : QueueState N b) :
    0 ≤ totalBusyServers q :=
  Finset.sum_nonneg fun n _ ↦ by split_ifs <;> norm_num

/-- Steady-state average queue length per server `𝔼[Q̄]`. -/
def avgQueueLen {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  (1 / (N : ℝ)) * ∑ q : QueueState N b, π.real {q} * totalQueueLen q

theorem avgQueueLen_eq {N b : ℕ} (π : Measure (QueueState N b)) :
    avgQueueLen π = ∑ q : QueueState N b, π.real {q} * (totalQueueLen q / (N : ℝ)) := by
  dsimp only [avgQueueLen]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Steady-state expected total number of waiting jobs `𝔼[Q_W]`. -/
def waitingJobs {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  ∑ q : QueueState N b, π.real {q} * totalWaitingJobs q

theorem waitingJobs_def {N b : ℕ} (π : Measure (QueueState N b)) :
    waitingJobs π = ∑ q : QueueState N b, π.real {q} * totalWaitingJobs q := by
  dsimp only [waitingJobs]

/-- Steady-state expected number of busy servers. -/
def busyServers {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  ∑ q : QueueState N b, π.real {q} * totalBusyServers q

theorem busyServers_def {N b : ℕ} (π : Measure (QueueState N b)) :
    busyServers π = ∑ q : QueueState N b, π.real {q} * totalBusyServers q := by
  dsimp only [busyServers]

/-- Steady-state expected number of idle servers. -/
def idleServers {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  ∑ q : QueueState N b, π.real {q} * totalIdleServers q

theorem idleServers_def {N b : ℕ} (π : Measure (QueueState N b)) :
    idleServers π = ∑ q : QueueState N b, π.real {q} * totalIdleServers q := by
  dsimp only [idleServers]

/-- Steady-state blocking probability `p_B = ℙ(min_n Q_n = b)`. -/
def blockingProb {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  π.real {q : QueueState N b | minQueueLen q = b}

theorem blockingProb_def {N b : ℕ} (π : Measure (QueueState N b)) :
    blockingProb π = π.real {q : QueueState N b | minQueueLen q = b} := by
  dsimp only [blockingProb]

/-- Steady-state non-blocked waiting probability `ℙ(1 ≤ min_n Q_n < b)`. -/
def nonBlockedWaitProb {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  π.real {q : QueueState N b | 1 ≤ minQueueLen q ∧ minQueueLen q < b}

theorem nonBlockedWaitProb_def {N b : ℕ} (π : Measure (QueueState N b)) :
    nonBlockedWaitProb π =
      π.real {q : QueueState N b | 1 ≤ minQueueLen q ∧ minQueueLen q < b} := by
  dsimp only [nonBlockedWaitProb]

/-- Steady-state waiting probability `p_W = ℙ(min_n Q_n ≥ 1)`. -/
def waitingProb {N b : ℕ} (π : Measure (QueueState N b)) : ℝ :=
  π.real {q : QueueState N b | 1 ≤ minQueueLen q}

theorem waitingProb_def {N b : ℕ} (π : Measure (QueueState N b)) :
    waitingProb π = π.real {q : QueueState N b | 1 ≤ minQueueLen q} := by
  dsimp only [waitingProb]

/-- Steady-state expected waiting time `𝔼[W]` of admitted jobs via Little's law. -/
def expectedWaitingTime {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) : ℝ :=
  waitingJobs π / (lam * (N : ℝ) * (1 - blockingProb π))

theorem expectedWaitingTime_def {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) :
    expectedWaitingTime lam π = waitingJobs π / (lam * (N : ℝ) * (1 - blockingProb π)) := by
  dsimp only [expectedWaitingTime]

/-- Steady-state expected service time `𝔼[S]` of admitted jobs via Little's law. -/
def expectedServiceTime {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) : ℝ :=
  busyServers π / (lam * (N : ℝ) * (1 - blockingProb π))

theorem expectedServiceTime_def {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) :
    expectedServiceTime lam π = busyServers π / (lam * (N : ℝ) * (1 - blockingProb π)) := by
  dsimp only [expectedServiceTime]

/-- Steady-state expected total sojourn time `𝔼[W] + 𝔼[S]` of admitted jobs via Little's law. -/
def expectedQueueingTime {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) : ℝ :=
  ((N : ℝ) * avgQueueLen π) / (lam * (N : ℝ) * (1 - blockingProb π))

theorem expectedQueueingTime_def {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) :
    expectedQueueingTime lam π =
      ((N : ℝ) * avgQueueLen π) / (lam * (N : ℝ) * (1 - blockingProb π)) := by
  dsimp only [expectedQueueingTime]

/-- Conditional steady-state expected waiting time `𝔼[T_Q]` of delayed non-blocked jobs via
Little's law `λ N p_{\overline{W}} 𝔼[T_Q] = 𝔼[Q_W]` (`arXiv:2509.23918v1`, Section 3.4). -/
def expectedCondWaitTime {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) : ℝ :=
  waitingJobs π / (lam * (N : ℝ) * nonBlockedWaitProb π)

theorem expectedCondWaitTime_def {N b : ℕ} (lam : ℝ) (π : Measure (QueueState N b)) :
    expectedCondWaitTime lam π = waitingJobs π / (lam * (N : ℝ) * nonBlockedWaitProb π) := by
  dsimp only [expectedCondWaitTime]

theorem waitingProb_eq_blockingProb_add_nonBlockedWaitProb {N b : ℕ} (hb : 1 ≤ b)
    (π : Measure (QueueState N b)) [IsFiniteMeasure π] :
    waitingProb π = blockingProb π + nonBlockedWaitProb π := by
  have hunion : {q : QueueState N b | 1 ≤ minQueueLen q} =
      {q : QueueState N b | minQueueLen q = b} ∪
      {q : QueueState N b | 1 ≤ minQueueLen q ∧ minQueueLen q < b} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have hle : minQueueLen q ≤ b := minQueueLen_le_b q
    omega
  have hdisj : Disjoint {q : QueueState N b | minQueueLen q = b}
      {q : QueueState N b | 1 ≤ minQueueLen q ∧ minQueueLen q < b} :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  dsimp only [waitingProb, blockingProb, nonBlockedWaitProb]
  rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete]

theorem blockingProb_lt_one {N b : ℕ} (hN : 0 < N) (hb : 1 ≤ b) {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    blockingProb (jfsqStationary hlam hμ hprob) < 1 := by
  let π := jfsqStationary hlam hμ hprob
  have : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ hprob
  have hinv := isJumpInvariant_jfsqStationary hlam hμ hprob
  have hpos : 0 < π.real {emptyQueueState N b} :=
    hinv.measureReal_singleton_pos_of_irreducible
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ hprob) (emptyQueueState N b)
  have hsub : {q : QueueState N b | minQueueLen q = b} ⊆
      ({emptyQueueState N b} : Set (QueueState N b))ᶜ := by
    intro q hq hmem
    simp only [Set.mem_singleton_iff] at hmem
    subst hmem
    have h0 : minQueueLen (emptyQueueState N b) = 0 :=
      (minQueueLen_eq_zero_iff hN (emptyQueueState N b)).mpr ⟨⟨0, hN⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at hq
    omega
  have hle : blockingProb π ≤ π.real ({emptyQueueState N b} : Set (QueueState N b))ᶜ :=
    measureReal_mono hsub
  have hcompl : π.real ({emptyQueueState N b} : Set (QueueState N b))ᶜ =
      1 - π.real {emptyQueueState N b} := by
    rw [Measure.real_def, measure_compl (measurableSet_singleton _) (measure_ne_top π _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]; rfl
  linarith

theorem expectedQueueingTime_eq_add {N b : ℕ} (hN : 0 < N) (lam : ℝ)
    (π : Measure (QueueState N b)) :
    expectedQueueingTime lam π = expectedWaitingTime lam π + expectedServiceTime lam π := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : (N : ℝ) * avgQueueLen π = waitingJobs π + busyServers π := by
    dsimp only [avgQueueLen, waitingJobs, busyServers]
    rw [← mul_assoc, mul_one_div_cancel hN_ne, one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [totalQueueLen_eq_busy_add_waiting]
    ring
  dsimp only [expectedQueueingTime, expectedWaitingTime, expectedServiceTime]
  rw [hsum, add_div, add_comm]

/-- Service-rate flow balance from stationarity of the total number of jobs in the system:
`λ N (1 - p_B) = ∑_q π(q) ∑_n μ_n 𝟙(q_n ≥ 1)`. -/
theorem arrival_eq_expected_serviceRate {N b : ℕ} (hN : 0 < N) {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    lam * (N : ℝ) * (1 - blockingProb (jfsqStationary hlam hμ hprob)) =
      ∑ q : QueueState N b, (jfsqStationary hlam hμ hprob).real {q} *
        (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) := by
  classical
  let π := jfsqStationary hlam hμ hprob
  have : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ hprob
  have hinv := isJumpInvariant_jfsqStationary hlam hμ hprob
  have h0 := isJumpInvariant_iff_sum.mp hinv totalQueueLen
  have hgen : ∀ q : QueueState N b,
      jumpGenerator (jfsqRateKernel lam μ prob) totalQueueLen q =
        lam * (N : ℝ) * (if minQueueLen q = b then 0 else 1) -
          (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) := by
    intro q
    rw [jumpGenerator_jfsqRateKernel_eq]
    have harr : ∑ n : Fin N, lam * (N : ℝ) * prob q n *
          (totalQueueLen (addJob q n) - totalQueueLen q) =
        lam * (N : ℝ) * (if minQueueLen q = b then 0 else 1) := by
      by_cases hfull : minQueueLen q = b
      · simp only [hfull, ↓reduceIte, mul_zero]
        have hall : ∀ n : Fin N, (q n : ℕ) = b := (minQueueLen_eq_b_iff hN q).mp hfull
        have hzero : ∀ n : Fin N, addJob q n = q := fun n ↦ (addJob_eq_self_iff q n).mpr (hall n)
        simp [hzero]
      · simp only [hfull, ↓reduceIte, mul_one]
        have hex_lt : ∃ m : Fin N, (q m : ℕ) < b := by
          by_contra hno; push Not at hno
          have hall : ∀ n : Fin N, (q n : ℕ) = b := fun n ↦
            le_antisymm (Nat.lt_succ_iff.mp (q n).isLt) (hno n)
          exact hfull ((minQueueLen_eq_b_iff hN q).mpr hall)
        obtain ⟨m, hm_lt⟩ := hex_lt
        have hterm : ∀ n : Fin N,
            lam * (N : ℝ) * prob q n * (totalQueueLen (addJob q n) - totalQueueLen q) =
              (lam * (N : ℝ)) * prob q n := by
          intro n
          by_cases hp : prob q n = 0
          · simp [hp]
          · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
            have hn_lt : (q n : ℕ) < b := lt_of_le_of_lt (hprob.shortest q n m hp_pos) hm_lt
            have hdiff : totalQueueLen (addJob q n) - totalQueueLen q = 1 := by
              dsimp only [totalQueueLen]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
              have hself : ((addJob q n n : ℕ) : ℝ) = ((q n : ℕ) : ℝ) + 1 := by
                simp only [addJob_apply_self]
                exact_mod_cast Nat.min_eq_left (Nat.succ_le_of_lt hn_lt)
              have hrest : ∑ i ∈ Finset.univ.erase n, ((addJob q n i : ℕ) : ℝ) =
                  ∑ i ∈ Finset.univ.erase n, ((q i : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [addJob_apply_ne q (Finset.ne_of_mem_erase hi)]
              rw [hself, hrest]; ring
            rw [hdiff]; ring
        simp_rw [hterm, ← Finset.mul_sum, hprob.sum_eq_one q, mul_one]
    have hdep : ∑ n : Fin N, μ n * (totalQueueLen (subJob q n) - totalQueueLen q) =
        -(∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn0 : (q n : ℕ) = 0
      · have hsub : subJob q n = q := (subJob_eq_self_iff q n).mpr hn0
        simp [hn0, hsub]
      · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr hn0
        have hdiff : totalQueueLen (subJob q n) - totalQueueLen q = -1 := by
          dsimp only [totalQueueLen]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
          have hself : ((subJob q n n : ℕ) : ℝ) = ((q n : ℕ) : ℝ) - 1 := by
            simp only [subJob_apply_self, Nat.cast_sub h1, Nat.cast_one]
          have hrest : ∑ i ∈ Finset.univ.erase n, ((subJob q n i : ℕ) : ℝ) =
              ∑ i ∈ Finset.univ.erase n, ((q i : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [subJob_apply_ne q (Finset.ne_of_mem_erase hi)]
          rw [hself, hrest]; ring
        simp only [h1, ↓reduceIte, hdiff]
        ring
    rw [harr, hdep]; ring
  simp_rw [hgen, mul_sub, Finset.sum_sub_distrib] at h0
  have h1 : ∑ q : QueueState N b, π.real {q} *
      (lam * (N : ℝ) * (if minQueueLen q = b then 0 else 1)) =
      lam * (N : ℝ) * (1 - blockingProb π) := by
    have hfactor : ∀ q : QueueState N b,
        π.real {q} * (lam * (N : ℝ) * (if minQueueLen q = b then 0 else 1)) =
          (lam * (N : ℝ)) * (if minQueueLen q = b then 0 else π.real {q}) := by
      intro q; split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    have hsum_compl : ∑ q : QueueState N b, (if minQueueLen q = b then 0 else π.real {q}) =
        π.real {q : QueueState N b | minQueueLen q ≠ b} := by
      have hset : {q : QueueState N b | minQueueLen q ≠ b} =
          ⋃ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ minQueueLen q ≠ b),
            ({q} : Set (QueueState N b)) := by
        ext q; simp
      rw [hset, Measure.real_def,
        measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with h1 h2
      · exact False.elim (h2 h1)
      · rfl
      · rfl
    rw [hsum_compl]
    have hcompl : {q : QueueState N b | minQueueLen q ≠ b} =
        ({q : QueueState N b | minQueueLen q = b})ᶜ := by
      ext q; simp
    rw [hcompl, Measure.real_def, measure_compl MeasurableSet.of_discrete (measure_ne_top π _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    rfl
  linarith

/-- Unconditional lower bound `1 / μ_1 ≤ 𝔼[T_Q]` under non-increasing service rates `Antitone μ`. -/
theorem inv_mu_zero_le_expectedQueueingTime {N b : ℕ} (hN : 0 < N) (hb : 1 ≤ b) {lam : ℝ}
    {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam)
    (hμ : ∀ n, 0 < μ n) (hanti : Antitone μ) (hprob : IsJFSQRouting μ prob) :
    1 / μ ⟨0, hN⟩ ≤ expectedQueueingTime lam (jfsqStationary hlam hμ hprob) := by
  let π := jfsqStationary hlam hμ hprob
  have h1 : lam * (N : ℝ) * (1 - blockingProb π) ≤ μ ⟨0, hN⟩ * busyServers π := by
    rw [arrival_eq_expected_serviceRate hN hlam hμ hprob]
    dsimp only [busyServers, totalBusyServers]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hq_nonneg : 0 ≤ π.real {q} := measureReal_nonneg
    have hinner : ∑ n : Fin N, (if 1 ≤ (q n : ℕ) then μ n else 0) ≤
        μ ⟨0, hN⟩ * ∑ n : Fin N, (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs
      · rw [mul_one]; exact hanti (show (⟨0, hN⟩ : Fin N) ≤ n from Nat.zero_le n.val)
      · simp
    calc π.real {q} * ∑ n : Fin N, (if 1 ≤ (q n : ℕ) then μ n else 0) ≤
          π.real {q} * (μ ⟨0, hN⟩ * ∑ n : Fin N, (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left hinner hq_nonneg
      _ = μ ⟨0, hN⟩ * (π.real {q} * ∑ n : Fin N, (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0)) := by
        ring
  have hden_pos : 0 < lam * (N : ℝ) * (1 - blockingProb π) :=
    mul_pos (mul_pos hlam (Nat.cast_pos.mpr hN))
      (sub_pos.mpr (blockingProb_lt_one hN hb hlam hμ hprob))
  have hserv : 1 / μ ⟨0, hN⟩ ≤ expectedServiceTime lam π := by
    dsimp only [expectedServiceTime]
    rw [div_le_div_iff₀ (hμ ⟨0, hN⟩) hden_pos, one_mul]
    linarith
  have hwait_nonneg : 0 ≤ expectedWaitingTime lam π := by
    dsimp only [expectedWaitingTime, waitingJobs, totalWaitingJobs]
    refine div_nonneg (Finset.sum_nonneg fun q _ ↦
      mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun n _ ↦ Nat.cast_nonneg _)) hden_pos.le
  rw [expectedQueueingTime_eq_add hN]
  linarith

/-- Waiting-jobs flow balance from stationarity of `totalWaitingJobs`:
`λ N p_{\overline{W}} = ∑_q π(q) ∑_n μ_n 𝟙(q_n ≥ 2)`. -/
theorem waitingJobs_flow_balance {N b : ℕ} (hN : 0 < N) (hb : 1 ≤ b) {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n)
    (hprob : IsJFSQRouting μ prob) :
    lam * (N : ℝ) * nonBlockedWaitProb (jfsqStationary hlam hμ hprob) =
      ∑ q : QueueState N b, (jfsqStationary hlam hμ hprob).real {q} *
        (∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) := by
  classical
  let π := jfsqStationary hlam hμ hprob
  have : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ hprob
  have hinv := isJumpInvariant_jfsqStationary hlam hμ hprob
  have h0 := isJumpInvariant_iff_sum.mp hinv totalWaitingJobs
  have hgen : ∀ q : QueueState N b,
      jumpGenerator (jfsqRateKernel lam μ prob) totalWaitingJobs q =
        lam * (N : ℝ) * (if 1 ≤ minQueueLen q ∧ minQueueLen q < b then 1 else 0) -
          (∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) := by
    intro q
    rw [jumpGenerator_jfsqRateKernel_eq]
    have harr : ∑ n : Fin N, lam * (N : ℝ) * prob q n *
          (totalWaitingJobs (addJob q n) - totalWaitingJobs q) =
        lam * (N : ℝ) * (if 1 ≤ minQueueLen q ∧ minQueueLen q < b then 1 else 0) := by
      by_cases hmid : 1 ≤ minQueueLen q ∧ minQueueLen q < b
      · simp only [hmid.1, hmid.2, and_self, ↓reduceIte, mul_one]
        obtain ⟨m, hm⟩ := exists_eq_minQueueLen hN q
        have hterm : ∀ n : Fin N,
            lam * (N : ℝ) * prob q n *
                (totalWaitingJobs (addJob q n) - totalWaitingJobs q) =
              (lam * (N : ℝ)) * prob q n := by
          intro n
          by_cases hp : prob q n = 0
          · simp [hp]
          · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
            have hn_le : (q n : ℕ) ≤ (q m : ℕ) := hprob.shortest q n m hp_pos
            have hm_le : (q m : ℕ) ≤ (q n : ℕ) := hm.symm ▸ minQueueLen_le q n
            have hn_ge1 : 1 ≤ (q n : ℕ) := by omega
            have hn_ltb : (q n : ℕ) < b := by omega
            have hdiff : totalWaitingJobs (addJob q n) - totalWaitingJobs q = 1 := by
              simp only [totalWaitingJobs_eq]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
              have hself : (((addJob q n n : ℕ) - 1 : ℕ) : ℝ) =
                  (((q n : ℕ) - 1 : ℕ) : ℝ) + 1 := by
                simp only [addJob_apply_self]
                have hmin : min ((q n : ℕ) + 1) b = (q n : ℕ) + 1 :=
                  Nat.min_eq_left (Nat.succ_le_of_lt hn_ltb)
                rw [hmin]
                have hsub : (q n : ℕ) + 1 - 1 = ((q n : ℕ) - 1) + 1 := by omega
                rw [hsub, Nat.cast_add, Nat.cast_one]
              have hrest : ∑ i ∈ Finset.univ.erase n, (((addJob q n i : ℕ) - 1 : ℕ) : ℝ) =
                  ∑ i ∈ Finset.univ.erase n, (((q i : ℕ) - 1 : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [addJob_apply_ne q (Finset.ne_of_mem_erase hi)]
              rw [hself, hrest]; ring
            rw [hdiff]; ring
        simp_rw [hterm, ← Finset.mul_sum, hprob.sum_eq_one q, mul_one]
      · simp only [hmid, ↓reduceIte, mul_zero]
        have hle_b : minQueueLen q ≤ b := minQueueLen_le_b q
        by_cases h0q : minQueueLen q = 0
        · obtain ⟨m, hm⟩ := (minQueueLen_eq_zero_iff hN q).mp h0q
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          by_cases hp : prob q n = 0
          · simp [hp]
          · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
            have hn_le := hprob.shortest q n m hp_pos
            have hn0 : (q n : ℕ) = 0 := by omega
            have hdiff : totalWaitingJobs (addJob q n) - totalWaitingJobs q = 0 := by
              simp only [totalWaitingJobs_eq, sub_eq_zero]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hin : i = n
              · subst hin
                simp only [addJob_apply_self, hn0]
                have hmin : min 1 b - 1 = 0 := by omega
                simp [hmin]
              · simp [addJob_apply_ne q hin]
            simp [hdiff]
        · have hfull : minQueueLen q = b := by omega
          have hall : ∀ n : Fin N, (q n : ℕ) = b := (minQueueLen_eq_b_iff hN q).mp hfull
          have hzero : ∀ n : Fin N, addJob q n = q := fun n ↦ (addJob_eq_self_iff q n).mpr (hall n)
          simp [hzero]
    have hdep : ∑ n : Fin N, μ n * (totalWaitingJobs (subJob q n) - totalWaitingJobs q) =
        -(∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hdiff : totalWaitingJobs (subJob q n) - totalWaitingJobs q =
          if 2 ≤ (q n : ℕ) then (-1 : ℝ) else 0 := by
        simp only [totalWaitingJobs_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
        have hrest : ∑ i ∈ Finset.univ.erase n, (((subJob q n i : ℕ) - 1 : ℕ) : ℝ) =
            ∑ i ∈ Finset.univ.erase n, (((q i : ℕ) - 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [subJob_apply_ne q (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        simp only [subJob_apply_self]
        by_cases h2 : 2 ≤ (q n : ℕ)
        · simp only [h2, ↓reduceIte]
          have hsub1 : (q n : ℕ) - 1 - 1 + 1 = (q n : ℕ) - 1 := by omega
          have hcast : (((q n : ℕ) - 1 - 1 + 1 : ℕ) : ℝ) = (((q n : ℕ) - 1 : ℕ) : ℝ) := by
            rw [hsub1]
          rw [Nat.cast_add, Nat.cast_one] at hcast
          linarith
        · simp only [h2, ↓reduceIte]
          have hsub0 : (q n : ℕ) - 1 = 0 := by omega
          simp [hsub0]
      rw [hdiff]
      split_ifs <;> ring
    rw [harr, hdep]; ring
  simp_rw [hgen, mul_sub, Finset.sum_sub_distrib] at h0
  have h1 : ∑ q : QueueState N b, π.real {q} *
      (lam * (N : ℝ) * (if 1 ≤ minQueueLen q ∧ minQueueLen q < b then 1 else 0)) =
      lam * (N : ℝ) * nonBlockedWaitProb π := by
    have hfactor : ∀ q : QueueState N b,
        π.real {q} * (lam * (N : ℝ) * (if 1 ≤ minQueueLen q ∧ minQueueLen q < b then 1 else 0)) =
          (lam * (N : ℝ)) * (if 1 ≤ minQueueLen q ∧ minQueueLen q < b then π.real {q} else 0) := by
      intro q; split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    dsimp only [nonBlockedWaitProb]
    have hset : {q : QueueState N b | 1 ≤ minQueueLen q ∧ minQueueLen q < b} =
        ⋃ q ∈ Finset.univ.filter (fun q : QueueState N b ↦
          1 ≤ minQueueLen q ∧ minQueueLen q < b), ({q} : Set (QueueState N b)) := by
      ext q; simp
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _), Finset.sum_filter]
    rfl
  linarith

/-- Unconditional flow-balance inequality `λ N p_{\overline{W}} ≤ μ_1 𝔼[Q_W]` under non-increasing
service rates `Antitone μ`. -/
theorem lam_mul_nonBlockedWaitProb_le_mu_zero_mul_waitingJobs {N b : ℕ} (hN : 0 < N)
    (hb : 1 ≤ b) {lam : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n) (hanti : Antitone μ) (hprob : IsJFSQRouting μ prob) :
    lam * (N : ℝ) * nonBlockedWaitProb (jfsqStationary hlam hμ hprob) ≤
      μ ⟨0, hN⟩ * waitingJobs (jfsqStationary hlam hμ hprob) := by
  rw [waitingJobs_flow_balance hN hb hlam hμ hprob]
  dsimp only [waitingJobs, totalWaitingJobs]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hinner : ∑ n : Fin N, (if 2 ≤ (q n : ℕ) then μ n else 0) ≤
      μ ⟨0, hN⟩ * ∑ n : Fin N, (((q n : ℕ) - 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    split_ifs with h2
    · have h1 : (1 : ℝ) ≤ (((q n : ℕ) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ (q n : ℕ) - 1 by omega)
      calc μ n ≤ μ ⟨0, hN⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le n.val))
        _ = μ ⟨0, hN⟩ * 1 := (mul_one _).symm
        _ ≤ μ ⟨0, hN⟩ * (((q n : ℕ) - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (hμ ⟨0, hN⟩).le
    · exact mul_nonneg (hμ ⟨0, hN⟩).le (Nat.cast_nonneg _)
  calc (jfsqStationary hlam hμ hprob).real {q} * ∑ n : Fin N, (if 2 ≤ (q n : ℕ) then μ n else 0)
      ≤ (jfsqStationary hlam hμ hprob).real {q} *
          (μ ⟨0, hN⟩ * ∑ n : Fin N, (((q n : ℕ) - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner measureReal_nonneg
    _ = μ ⟨0, hN⟩ * ((jfsqStationary hlam hμ hprob).real {q} *
          ∑ n : Fin N, (((q n : ℕ) - 1 : ℕ) : ℝ)) := by ring

/-- Strict positivity of `p_{\overline{W}}` whenever `N > 0` and buffer capacity `b ≥ 2`. -/
theorem nonBlockedWaitProb_pos {N b : ℕ} (hN : 0 < N) (hb : 2 ≤ b) {lam : ℝ}
    {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam)
    (hμ : ∀ n, 0 < μ n) (hprob : IsJFSQRouting μ prob) :
    0 < nonBlockedWaitProb (jfsqStationary hlam hμ hprob) := by
  let π := jfsqStationary hlam hμ hprob
  have : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ hprob
  have hinv := isJumpInvariant_jfsqStationary hlam hμ hprob
  let q₁ : QueueState N b := fun _ ↦ ⟨1, by omega⟩
  have hpos : 0 < π.real {q₁} :=
    hinv.measureReal_singleton_pos_of_irreducible
      (isIrreducibleGenerator_jfsqRateKernel hlam hμ hprob) q₁
  have hmin : minQueueLen q₁ = 1 := by
    obtain ⟨m, hm⟩ := exists_eq_minQueueLen hN q₁
    exact hm.symm
  have hmem : q₁ ∈ {q : QueueState N b | 1 ≤ minQueueLen q ∧ minQueueLen q < b} := by
    simp only [Set.mem_ofPred_eq, hmin]
    exact ⟨le_rfl, hb⟩
  exact hpos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem))

/-- Unconditional lower bound `1 / μ_1 ≤ 𝔼[T_Q]` on the conditional waiting time of delayed
non-blocked jobs (`arXiv:2509.23918v1`, Section 3.4 repair). -/
theorem inv_mu_zero_le_expectedCondWaitTime {N b : ℕ} (hN : 0 < N) (hb : 2 ≤ b)
    {lam : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ} (hlam : 0 < lam)
    (hμ : ∀ n, 0 < μ n) (hanti : Antitone μ) (hprob : IsJFSQRouting μ prob) :
    1 / μ ⟨0, hN⟩ ≤ expectedCondWaitTime lam (jfsqStationary hlam hμ hprob) := by
  let π := jfsqStationary hlam hμ hprob
  have h1 := lam_mul_nonBlockedWaitProb_le_mu_zero_mul_waitingJobs hN (by omega) hlam hμ hanti hprob
  have hden_pos : 0 < lam * (N : ℝ) * nonBlockedWaitProb π :=
    mul_pos (mul_pos hlam (Nat.cast_pos.mpr hN)) (nonBlockedWaitProb_pos hN hb hlam hμ hprob)
  dsimp only [expectedCondWaitTime]
  rw [div_le_div_iff₀ (hμ ⟨0, hN⟩) hden_pos, one_mul]
  linarith

end Metrics

/-! ### 2. Heavy-traffic regime parameters and assumptions -/

section Regimes

/-- Heterogeneity parameter `k_sub = 16 (b - 1) μ_{N_2} / ε^2` in the Sub-Halfin–Whitt regime
(instantiated with `rateAt _ μ N₂`, i.e., 1-based `μ_{N₂ + 1} ≤ μ_{N₂}`). -/
@[expose] def kSub (b : ℕ) (μ_N2 ε : ℝ) : ℝ :=
  16 * ((b : ℝ) - 1) * μ_N2 / ε ^ 2

/-- Heterogeneity parameter `k_super = 24 r (b - 1) μ_1 / ε` in the Super-Halfin–Whitt regime. -/
@[expose] def kSuper (r b : ℕ) (μ_1 ε : ℝ) : ℝ :=
  24 * (r : ℝ) * ((b : ℝ) - 1) * μ_1 / ε

/-- 1-indexed `k`-th service rate (`μ_{k+1}` in 1-based indexing), clamped at `μ_N` if `k = N`. -/
@[expose] def rateAt {N : ℕ} (hN : 1 ≤ N) (μ : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then μ ⟨k, h⟩ else μ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

@[simp] theorem rateAt_of_lt {N : ℕ} (hN : 1 ≤ N) (μ : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    rateAt hN μ k = μ ⟨k, hk⟩ := by
  simp [rateAt, hk]

/-- Standing and Sub-Halfin–Whitt assumptions (`Assumption \ref{assumption: sub}`) as stated in
`arXiv:2509.23918v1`. -/
structure SubHWAssumptions (N b r N₁ N₂ : ℕ) (lam α ε δ : ℝ) (μ : Fin N → ℝ) : Prop where
  hN : 1 < N
  hb : 5 ≤ b
  hr : 1 ≤ r
  hα_pos : 0 < α
  hα_lt : α < 1 / 2
  hε_pos : 0 < ε
  hε_le : ε ≤ 1 / 2
  hanti : Antitone μ
  hμ_pos : ∀ n, 0 < μ n
  hμ_lower : ∀ n, ε ≤ μ n
  hμ_sum : ∑ n : Fin N, μ n = (N : ℝ)
  hlam : lam = 1 - (N : ℝ) ^ (-α)
  hN₁_le : N₁ ≤ N₂
  hN₂_le : N₂ ≤ N
  hδ_pos : 0 < δ
  hδ_le : δ ≤ 1 / 2
  hN₁_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁), μ n = (1 - δ) * (N : ℝ)
  hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ)
  hε_log : 2 * ((r : ℝ) + 1) / Real.log (N : ℝ) ≤ ε
  hε_pow : 27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ) /
    (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) ≤ ε
  hμ₁_bound : μ ⟨0, Nat.lt_trans zero_lt_one hN⟩ / ε ^ 2 ≤
    (N : ℝ) ^ (1 - α) / (64 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3))

theorem SubHWAssumptions.hμ_one {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    1 ≤ μ ⟨0, Nat.lt_trans zero_lt_one hsub.hN⟩ := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hsum : (N : ℝ) ≤ (N : ℝ) * μ ⟨0, hN0⟩ := by
    calc (N : ℝ) = ∑ n : Fin N, μ n := hsub.hμ_sum.symm
      _ ≤ ∑ _n : Fin N, μ ⟨0, hN0⟩ :=
          Finset.sum_le_sum fun n _ ↦ hsub.hanti (Fin.mk_le_mk.mpr (Nat.zero_le n.val))
      _ = (N : ℝ) * μ ⟨0, hN0⟩ := by simp
  nlinarith

theorem SubHWAssumptions.hlam_pos {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) : 0 < lam := by
  have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hsub.hN) (neg_lt_zero.mpr hsub.hα_pos)
  linarith [hsub.hlam]

theorem SubHWAssumptions.hN₂_lt {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) : N₂ < N := by
  by_contra hge
  have hge' : N ≤ N₂ := Nat.not_lt.mp hge
  have hsum_eq : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n =
      ∑ n : Fin N, μ n := by
    congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_of_lt_of_le n.isLt hge'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hsub.hN)
  have hNpow_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  have hlamN_lt : lam * (N : ℝ) < (N : ℝ) := by
    rw [hsub.hlam, sub_mul, one_mul]
    linarith [mul_pos hNpow_pos hN_pos]
  linarith [hsub.hN₂_sum, hsub.hμ_sum, hsum_eq]

theorem SubHWAssumptions.hlog_ge_eight {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) : 8 ≤ Real.log (N : ℝ) := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
  have hmul := (div_le_iff₀ hlog_pos).mp hsub.hε_log
  nlinarith [hsub.hε_le]

theorem SubHWAssumptions.hN_ge_three {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) : 3 ≤ N := by
  by_contra hlt3
  have hN2 : N = 2 := by have := hsub.hN; omega
  have hlog_ge8 : 8 ≤ Real.log 2 := by simpa [hN2] using hsub.hlog_ge_eight
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog2_lt : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2_lt_e
      _ = 1 := Real.log_exp 1
  linarith

theorem SubHWAssumptions.hb_pow {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    (b : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α) ≤ 2 := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsub.hN.le
  have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) := Real.rpow_pos_of_pos hN_pos _
  have hlog8 := hsub.hlog_ge_eight
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
  have hmul := (div_le_iff₀ hpow_pos).mp hsub.hε_pow
  have hprod : (b : ℝ) ≤ 27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ) := by
    have h1 : 1 ≤ 27 * ((r : ℝ) + 1) * Real.log (N : ℝ) := by nlinarith
    calc (b : ℝ) = (b : ℝ) * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) * (27 * ((r : ℝ) + 1) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ) := by ring
  have hε_mul : ε * (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) :=
    (mul_le_of_le_one_left hpow_pos.le (by linarith [hsub.hε_le]))
  have hb_le_pow : (b : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) :=
    hprod.trans (hmul.trans hε_mul)
  have hb_le_N1a : (b : ℝ) ≤ (N : ℝ) ^ (1 - α) :=
    hb_le_pow.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hsub.hα_lt]))
  have hrpow_pos : 0 < (N : ℝ) ^ ((r : ℝ) - α) := Real.rpow_pos_of_pos hN_pos _
  have hr_pow : (b : ℝ) ^ r ≤ (N : ℝ) ^ ((r : ℝ) - α) := by
    calc (b : ℝ) ^ r ≤ ((N : ℝ) ^ (1 - α)) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le_N1a r
      _ = (N : ℝ) ^ ((1 - α) * (r : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - α)) r, ← Real.rpow_mul hN_pos.le]
      _ ≤ (N : ℝ) ^ ((r : ℝ) - α) := by
          refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
          nlinarith [hsub.hα_pos]
  exact (div_le_iff₀ hrpow_pos).mpr (by linarith)

theorem SubHWAssumptions.hw_bound {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε * (r : ℝ) ≤
      (1 / 4) * (N : ℝ) ^ (1 - α) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog8 := hsub.hlog_ge_eight
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hr_lt_log : 4 * ((r : ℝ) + 1) ≤ Real.log (N : ℝ) := by
    have hmul := (div_le_iff₀ hlog_pos).mp hsub.hε_log
    nlinarith [hsub.hε_le]
  have hμ_N2_le : rateAt (Nat.le_of_lt hsub.hN) μ N₂ ≤ μ ⟨0, hN0⟩ := by
    rw [rateAt_of_lt _ μ hsub.hN₂_lt]
    exact hsub.hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hden_pos : 0 < 64 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3) := by positivity
  have hdiv_le : μ ⟨0, hN0⟩ / ε ^ 2 ≤
      (N : ℝ) ^ (1 - α) / (64 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3)) :=
    hsub.hμ₁_bound
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hratio : 16 * ((b : ℝ) - 1) * (r : ℝ) ≤
      16 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3) := by
    have h1 : 4 * (r : ℝ) ≤ Real.log (N : ℝ) := by linarith
    have h2 : (r : ℝ) ≤ 2 * Real.log (N : ℝ) ^ 2 + 3 := by
      have hsq : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
        rw [sq]; nlinarith
      linarith
    have hb_le : (b : ℝ) - 1 ≤ (b : ℝ) := by linarith
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hnonneg_pre : 0 ≤ 16 * ((b : ℝ) - 1) * (r : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg r)
  dsimp only [kSub]
  calc 16 * ((b : ℝ) - 1) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε ^ 2 * (r : ℝ)
      = 16 * ((b : ℝ) - 1) * (r : ℝ) * (rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε ^ 2) := by ring
    _ ≤ 16 * ((b : ℝ) - 1) * (r : ℝ) * (μ ⟨0, hN0⟩ / ε ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hnonneg_pre
        exact div_le_div_of_nonneg_right hμ_N2_le (sq_nonneg ε)
    _ ≤ (16 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3)) *
          ((N : ℝ) ^ (1 - α) / (64 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3))) := by
        refine mul_le_mul hratio hdiv_le (div_nonneg (hsub.hμ_pos ⟨0, hN0⟩).le (sq_nonneg ε))
          (by positivity)
    _ = (1 / 4) * (N : ℝ) ^ (1 - α) := by
        field_simp [hb_pos.ne', hden_pos.ne']
        ring

theorem SubHWAssumptions.hN_ssc_of_eps_lower {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) (hε_lower : 2 / (N : ℝ) ^ α ≤ ε) :
    128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * rateAt (Nat.le_of_lt hsub.hN) μ N₂ *
        Real.log (N : ℝ) / ε ^ 2 ≤
      (N : ℝ) ^ (1 - 2 * α) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsub.hN.le
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hN₂_lt := hsub.hN₂_lt
  have hμ_N2_eq : rateAt (Nat.le_of_lt hsub.hN) μ N₂ = μ ⟨N₂, hN₂_lt⟩ := rateAt_of_lt _ μ hN₂_lt
  have hμ_N2_pos : 0 < rateAt (Nat.le_of_lt hsub.hN) μ N₂ := by
    rw [hμ_N2_eq]; exact hsub.hμ_pos _
  have htail_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val), μ n =
      (N : ℝ) ^ (1 - α) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun n : Fin N ↦ n.val < N₂) μ
    have hcong : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂), μ n =
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val), μ n := by
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsub.hN₂_sum, hcong, hsub.hμ_sum] at hsplit
    have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
      rw [hsub.hlam, sub_mul, one_mul, sub_eq_add_neg (1 : ℝ), Real.rpow_add hN_pos, Real.rpow_one]
      ring
    linarith
  have hpref_card : (Finset.univ.filter (fun n : Fin N ↦ n.val < N₂)).card = N₂ := by
    conv_rhs => rw [← Finset.card_range N₂]
    refine Finset.card_bij (fun a _ ↦ a.val)
      (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hN₂_lt⟩,
        by simp [Finset.mem_range.mp hm], rfl⟩)
  have htail_card : (Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val)).card = N - N₂ := by
    have hsum1 : (∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), (1 : ℕ)) +
        (∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂), (1 : ℕ)) =
        ∑ _n ∈ Finset.univ, (1 : ℕ) :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ n.val < N₂) (fun _ ↦ 1)
    have hcong : Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂) =
        Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum1
    rw [hpref_card, hcong] at hsum1
    omega
  have htail_ge : ((N - N₂ : ℕ) : ℝ) * ε ≤ (N : ℝ) ^ (1 - α) := by
    calc ((N - N₂ : ℕ) : ℝ) * ε
        = ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val), ε := by
          rw [Finset.sum_const, htail_card, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val), μ n :=
          Finset.sum_le_sum fun n _ ↦ hsub.hμ_lower n
      _ = (N : ℝ) ^ (1 - α) := htail_sum
  have hN₂_ge : (N : ℝ) / 2 ≤ (N₂ : ℝ) := by
    have hsub_le : ((N - N₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - α) / ε :=
      (le_div_iff₀ hsub.hε_pos).mpr htail_ge
    have hdiv_le : (N : ℝ) ^ (1 - α) / ε ≤ (N : ℝ) / 2 := by
      have h1 : 2 * (N : ℝ) ^ (1 - α) ≤ (N : ℝ) * ε := by
        calc 2 * (N : ℝ) ^ (1 - α)
            = (2 / (N : ℝ) ^ α) * ((N : ℝ) ^ α * (N : ℝ) ^ (1 - α)) := by
              field_simp [hNa_pos.ne']
          _ = (2 / (N : ℝ) ^ α) * (N : ℝ) := by
              rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
          _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_right hε_lower hN_pos.le
          _ = (N : ℝ) * ε := mul_comm _ _
      rw [div_le_div_iff₀ hsub.hε_pos (by norm_num)]
      linarith
    have hcast : ((N - N₂ : ℕ) : ℝ) = (N : ℝ) - (N₂ : ℝ) := Nat.cast_sub hsub.hN₂_le
    linarith
  have hμ_N2_le_two : rateAt (Nat.le_of_lt hsub.hN) μ N₂ ≤ 2 := by
    have hsum_ge : (N₂ : ℝ) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ ≤ (N : ℝ) := by
      calc (N₂ : ℝ) * rateAt (Nat.le_of_lt hsub.hN) μ N₂
          = ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
              rateAt (Nat.le_of_lt hsub.hN) μ N₂ := by
            rw [Finset.sum_const, hpref_card, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [hμ_N2_eq]
            exact hsub.hanti (Fin.mk_le_mk.mpr (Nat.le_of_lt (Finset.mem_filter.mp hn).2))
        _ = lam * (N : ℝ) := hsub.hN₂_sum
        _ ≤ 1 * (N : ℝ) := by
            have : lam ≤ 1 := by
              have : 0 ≤ (N : ℝ) ^ (-α) := (Real.rpow_pos_of_pos hN_pos _).le
              linarith [hsub.hlam]
            exact mul_le_mul_of_nonneg_right this hN_pos.le
        _ = (N : ℝ) := one_mul _
    nlinarith
  have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) := Real.rpow_pos_of_pos hN_pos _
  have hlog8 := hsub.hlog_ge_eight
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
  have hinv_eps : 1 / ε ≤ (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) /
      (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) := by
    have hmul := (div_le_iff₀ hpow_pos).mp hsub.hε_pow
    rw [div_le_div_iff₀ hsub.hε_pos (by positivity), one_mul]
    exact hmul.trans_eq (mul_comm _ _)
  have hinv_eps_sq : 1 / ε ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 4 - α / 2)) ^ 2 /
      (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) ^ 2 := by
    have heq : (1 / ε) ^ 2 = 1 / ε ^ 2 := by ring
    rw [← heq, ← div_pow]
    exact pow_le_pow_left₀ (one_div_nonneg.mpr hsub.hε_pos.le) hinv_eps 2
  have hsq_pow : ((N : ℝ) ^ ((1 : ℝ) / 4 - α / 2)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2 - α) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4 - α / 2)) 2, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hpow_le_ssc : (N : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (N : ℝ) ^ (1 - 2 * α) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hsub.hα_lt])
  have hden_pos : 0 < (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) ^ 2 := by positivity
  have hcoeff_le : 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * 2 * Real.log (N : ℝ) ≤
      (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) ^ 2 := by
    have hb_sub : ((b : ℝ) - 1) ^ 2 ≤ (b : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hr_log : 256 ≤ 729 * ((r : ℝ) + 1) * Real.log (N : ℝ) := by nlinarith
    calc 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * 2 * Real.log (N : ℝ)
        ≤ 256 * ((r : ℝ) + 1) * (b : ℝ) ^ 2 * Real.log (N : ℝ) := by nlinarith
      _ ≤ (729 * ((r : ℝ) + 1) * Real.log (N : ℝ)) *
            ((r : ℝ) + 1) * (b : ℝ) ^ 2 * Real.log (N : ℝ) := by
          have : 0 ≤ ((r : ℝ) + 1) * (b : ℝ) ^ 2 * Real.log (N : ℝ) := by positivity
          nlinarith
      _ = (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) ^ 2 := by ring
  have hnum_le : 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * rateAt (Nat.le_of_lt hsub.hN) μ N₂ *
      Real.log (N : ℝ) ≤ 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * 2 * Real.log (N : ℝ) := by
    have hnonneg_fac : 0 ≤ 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 := by positivity
    calc 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * rateAt (Nat.le_of_lt hsub.hN) μ N₂ *
          Real.log (N : ℝ)
        = (128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * Real.log (N : ℝ)) *
            rateAt (Nat.le_of_lt hsub.hN) μ N₂ := by ring
      _ ≤ (128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * Real.log (N : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hμ_N2_le_two (by positivity)
      _ = 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * 2 * Real.log (N : ℝ) := by ring
  calc 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * rateAt (Nat.le_of_lt hsub.hN) μ N₂ *
        Real.log (N : ℝ) / ε ^ 2
      = (128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * rateAt (Nat.le_of_lt hsub.hN) μ N₂ *
          Real.log (N : ℝ)) * (1 / ε ^ 2) := by ring
    _ ≤ (128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * 2 * Real.log (N : ℝ)) *
          ((N : ℝ) ^ ((1 : ℝ) / 2 - α) /
            (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) ^ 2) := by
        rw [← hsq_pow]
        exact mul_le_mul hnum_le hinv_eps_sq (one_div_nonneg.mpr (sq_nonneg ε)) (by positivity)
    _ = ((128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * 2 * Real.log (N : ℝ)) /
          (27 * ((r : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ)) ^ 2) *
          (N : ℝ) ^ ((1 : ℝ) / 2 - α) := by ring
    _ ≤ 1 * (N : ℝ) ^ ((1 : ℝ) / 2 - α) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hN_pos _).le
        exact (div_le_one hden_pos).mpr hcoeff_le
    _ = (N : ℝ) ^ ((1 : ℝ) / 2 - α) := one_mul _
    _ ≤ (N : ℝ) ^ (1 - 2 * α) := hpow_le_ssc

theorem SubHWAssumptions.toOrderOne {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    SubHWAssumptions N b 1 N₁ N₂ lam α ε δ μ where
  hN := hsub.hN
  hb := hsub.hb
  hr := le_rfl
  hα_pos := hsub.hα_pos
  hα_lt := hsub.hα_lt
  hε_pos := hsub.hε_pos
  hε_le := hsub.hε_le
  hanti := hsub.hanti
  hμ_pos := hsub.hμ_pos
  hμ_lower := hsub.hμ_lower
  hμ_sum := hsub.hμ_sum
  hlam := hsub.hlam
  hN₁_le := hsub.hN₁_le
  hN₂_le := hsub.hN₂_le
  hδ_pos := hsub.hδ_pos
  hδ_le := hsub.hδ_le
  hN₁_sum := hsub.hN₁_sum
  hN₂_sum := hsub.hN₂_sum
  hε_log := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
    refine le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hlog_pos.le) hsub.hε_log
  hε_pow := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hsub.hN)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
    have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) := Real.rpow_pos_of_pos hN_pos _
    refine le_trans (div_le_div_of_nonneg_right ?_ hpow_pos.le) hsub.hε_pow
    push_cast
    nlinarith [show (0 : ℝ) ≤ (b : ℝ) * Real.log (N : ℝ) by positivity]
  hμ₁_bound := hsub.hμ₁_bound

/-- Repaired Sub-Halfin–Whitt assumptions supplementing `SubHWAssumptions` with the missing
scale/heterogeneity domination bounds needed in `Lemma \ref{lem:most n1}`,
`Lemma \ref{lem:SSC-sup}`, `Theorem \ref{thm:main}` (1), and `Theorem \ref{thm:zerodelay}` (1). -/
structure SubHWAssumptionsRepaired (N b r N₁ N₂ : ℕ) (lam α ε δ : ℝ) (μ : Fin N → ℝ) : Prop
    extends SubHWAssumptions N b r N₁ N₂ lam α ε δ μ where
  hδ_lower : 2 / (N : ℝ) ^ α ≤ δ
  hδ_log_rep : 2 * ((r : ℝ) + 1) / Real.log (N : ℝ) ≤ δ
  hε_lower : 2 / (N : ℝ) ^ α ≤ ε
  hdrift_rep : kSub b (rateAt (Nat.le_of_lt hN) μ N₂) ε *
    (rateAt (Nat.le_of_lt hN) μ N₂ +
      μ ⟨0, Nat.lt_trans zero_lt_one hN⟩ * (1 + 8 * Real.log (N : ℝ) ^ 2) +
      rateAt (Nat.le_of_lt hN) μ N₁ * 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
    (1 / 2) * (N : ℝ) ^ (1 - α)

theorem SubHWAssumptionsRepaired.hN_ssc {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ) :
    128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * rateAt (Nat.le_of_lt hsub.hN) μ N₂ *
        Real.log (N : ℝ) / ε ^ 2 ≤
      (N : ℝ) ^ (1 - 2 * α) :=
  hsub.toSubHWAssumptions.hN_ssc_of_eps_lower hsub.hε_lower

theorem SubHWAssumptionsRepaired.toOrderOne {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ) :
    SubHWAssumptionsRepaired N b 1 N₁ N₂ lam α ε δ μ where
  toSubHWAssumptions := hsub.toSubHWAssumptions.toOrderOne
  hδ_lower := hsub.hδ_lower
  hδ_log_rep := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
    refine le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hlog_pos.le)
      hsub.hδ_log_rep
  hε_lower := hsub.hε_lower
  hdrift_rep := hsub.hdrift_rep

/-- Standing and Super-Halfin–Whitt assumptions (`Assumption \ref{assumption: super}`) as stated in
`arXiv:2509.23918v1`. -/
structure SuperHWAssumptions (N b r N₂ : ℕ) (lam α ε : ℝ) (μ : Fin N → ℝ) : Prop where
  hN : 1 < N
  hb : 5 ≤ b
  hr : 1 ≤ r
  hα_ge : 1 / 2 ≤ α
  hα_lt : α < 1
  hε_pos : 0 < ε
  hanti : Antitone μ
  hμ_pos : ∀ n, 0 < μ n
  hμ_lower : ∀ n, ε ≤ μ n
  hμ_sum : ∑ n : Fin N, μ n = (N : ℝ)
  hlam : lam = 1 - (N : ℝ) ^ (-α)
  hN₂_le : N₂ ≤ N
  hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ)
  hμ₁_bound : μ ⟨0, Nat.lt_trans zero_lt_one hN⟩ / ε ≤
    (N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)

theorem SuperHWAssumptions.hμ_one {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    1 ≤ μ ⟨0, Nat.lt_trans zero_lt_one hsup.hN⟩ := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hsum : (N : ℝ) ≤ (N : ℝ) * μ ⟨0, hN0⟩ := by
    calc (N : ℝ) = ∑ n : Fin N, μ n := hsup.hμ_sum.symm
      _ ≤ ∑ _n : Fin N, μ ⟨0, hN0⟩ :=
          Finset.sum_le_sum fun n _ ↦ hsup.hanti (Fin.mk_le_mk.mpr (Nat.zero_le n.val))
      _ = (N : ℝ) * μ ⟨0, hN0⟩ := by simp
  nlinarith

theorem SuperHWAssumptions.hlam_pos {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) : 0 < lam := by
  have hα_pos : 0 < α := by linarith [hsup.hα_ge]
  have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hsup.hN) (neg_lt_zero.mpr hα_pos)
  linarith [hsup.hlam]

theorem SuperHWAssumptions.hN₂_lt {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) : N₂ < N := by
  by_contra hge
  have hge' : N ≤ N₂ := Nat.not_lt.mp hge
  have hsum_eq : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n =
      ∑ n : Fin N, μ n := by
    congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_of_lt_of_le n.isLt hge'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hsup.hN)
  have hNpow_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  have hlamN_lt : lam * (N : ℝ) < (N : ℝ) := by
    rw [hsup.hlam, sub_mul, one_mul]
    linarith [mul_pos hNpow_pos hN_pos]
  linarith [hsup.hN₂_sum, hsup.hμ_sum, hsum_eq]

theorem SuperHWAssumptions.hε_le_one {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) : ε ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hsup.hN)
  have hsum : (N : ℝ) * ε ≤ (N : ℝ) := by
    calc (N : ℝ) * ε = ∑ _n : Fin N, ε := by simp
      _ ≤ ∑ n : Fin N, μ n := Finset.sum_le_sum fun n _ ↦ hsup.hμ_lower n
      _ = (N : ℝ) := hsup.hμ_sum
  nlinarith

theorem SuperHWAssumptions.hlog_gt_one {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) : 1 < Real.log (N : ℝ) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsup.hN)
  by_contra hle1
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    have h : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg, inv_eq_one_div] at h
    have hmul := (le_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))).mp h
    linarith
  have hN_le4 : (N : ℝ) ≤ 4 := by
    have h1 : Real.log (N : ℝ) ≤ 1 := not_lt.mp hle1
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hN_pos] at h2
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hN1a_le4 : (N : ℝ) ^ (1 - α) ≤ 4 := by
    calc (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsup.hN.le) (by linarith [hsup.hα_ge])
      _ = (N : ℝ) := Real.rpow_one _
      _ ≤ 4 := hN_le4
  have hhalf_le_log2 : (1 : ℝ) / 2 ≤ Real.log 2 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr hhalf
  have hlog_ge_half : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) :=
    hhalf_le_log2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hsup.hN))
  have hlog_sq : (1 : ℝ) / 4 ≤ Real.log (N : ℝ) ^ 2 := by
    calc (1 : ℝ) / 4 = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul hlog_ge_half hlog_ge_half (by norm_num) hlog_pos.le
      _ = Real.log (N : ℝ) ^ 2 := (sq _).symm
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
  have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hprod_ge : 30 ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
    calc (30 : ℝ) = 24 * 5 * (1 / 4) := by norm_num
      _ ≤ 24 * (r : ℝ) * (b : ℝ) * (1 / 4) := by nlinarith
      _ ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  have hdiv_le : (N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) ≤ 4 / 30 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have h1_le_ratio : 1 ≤ μ ⟨0, hN0⟩ / ε := by
    rw [le_div_iff₀ hsup.hε_pos]
    linarith [hsup.hμ_one, hsup.hε_le_one]
  linarith [h1_le_ratio.trans (hsup.hμ₁_bound.trans hdiv_le)]

theorem SuperHWAssumptions.hlog_ge_two {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) : 2 ≤ Real.log (N : ℝ) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog1 := hsup.hlog_gt_one
  by_contra hlt2
  have hlog_lt2 : Real.log (N : ℝ) < 2 := not_le.mp hlt2
  have he_lt3 : Real.exp 1 ≤ 3 := by
    have ha : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    rw [Real.exp_neg, inv_eq_one_div] at ha
    have hsixth : Real.exp (1 / 6) ≤ 6 / 5 := by
      have hmul := (le_div_iff₀ (Real.exp_pos (1 / 6 : ℝ))).mp ha
      linarith
    have hpow6 : Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow_le : (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hsixth 6
    have hnum : ((6 / 5 : ℝ) ^ 6) ≤ 3 := by norm_num
    linarith
  have hN_lt9 : (N : ℝ) ≤ 9 := by
    have hexp := Real.exp_le_exp.mpr hlog_lt2.le
    rw [Real.exp_log hN_pos] at hexp
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hN1a_le9 : (N : ℝ) ^ (1 - α) ≤ 9 := by
    calc (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsup.hN.le) (by linarith [hsup.hα_ge])
      _ = (N : ℝ) := Real.rpow_one _
      _ ≤ 9 := hN_lt9
  have hlog_sq : 1 ≤ Real.log (N : ℝ) ^ 2 := by
    rw [sq]; nlinarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
  have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hprod_ge : 120 ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
    calc (120 : ℝ) = 24 * 5 * 1 := by norm_num
      _ ≤ 24 * (r : ℝ) * (b : ℝ) * 1 := by nlinarith
      _ ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  have hdiv_le : (N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) ≤ 9 / 120 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have h1_le_ratio : 1 ≤ μ ⟨0, hN0⟩ / ε := by
    rw [le_div_iff₀ hsup.hε_pos]
    linarith [hsup.hμ_one, hsup.hε_le_one]
  linarith [h1_le_ratio.trans (hsup.hμ₁_bound.trans hdiv_le)]

theorem SuperHWAssumptions.hb_pow {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    (b : ℝ) ^ r / (N : ℝ) ^ ((r : ℝ) - α) ≤ 2 := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsup.hN.le
  have h1_le_ratio : 1 ≤ μ ⟨0, hN0⟩ / ε := by
    rw [le_div_iff₀ hsup.hε_pos]
    linarith [hsup.hμ_one, hsup.hε_le_one]
  have hlog2 := hsup.hlog_ge_two
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
  have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hdiv : 1 ≤ (N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) :=
    h1_le_ratio.trans hsup.hμ₁_bound
  have hbound : 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - α) := by
    rw [le_div_iff₀ hden_pos] at hdiv
    linarith
  have hb_le_N1a : (b : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
    have h1 : (b : ℝ) ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have hsq : 1 ≤ Real.log (N : ℝ) ^ 2 := by rw [sq]; nlinarith
      have hrl : 1 ≤ 24 * (r : ℝ) * Real.log (N : ℝ) ^ 2 := by nlinarith
      calc (b : ℝ) = (b : ℝ) * 1 := (mul_one _).symm
        _ ≤ (b : ℝ) * (24 * (r : ℝ) * Real.log (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hrl (by positivity)
        _ = 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
    exact h1.trans hbound
  have hrpow_pos : 0 < (N : ℝ) ^ ((r : ℝ) - α) := Real.rpow_pos_of_pos hN_pos _
  have hr_pow : (b : ℝ) ^ r ≤ (N : ℝ) ^ ((r : ℝ) - α) := by
    calc (b : ℝ) ^ r ≤ ((N : ℝ) ^ (1 - α)) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le_N1a r
      _ = (N : ℝ) ^ ((1 - α) * (r : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - α)) r, ← Real.rpow_mul hN_pos.le]
      _ ≤ (N : ℝ) ^ ((r : ℝ) - α) := by
          refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
          have hα_pos : 0 < α := by linarith [hsup.hα_ge]
          nlinarith
  exact (div_le_iff₀ hrpow_pos).mpr (by linarith)

theorem SuperHWAssumptions.toOrderOne {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    SuperHWAssumptions N b 1 N₂ lam α ε μ where
  hN := hsup.hN
  hb := hsup.hb
  hr := le_rfl
  hα_ge := hsup.hα_ge
  hα_lt := hsup.hα_lt
  hε_pos := hsup.hε_pos
  hanti := hsup.hanti
  hμ_pos := hsup.hμ_pos
  hμ_lower := hsup.hμ_lower
  hμ_sum := hsup.hμ_sum
  hlam := hsup.hlam
  hN₂_le := hsup.hN₂_le
  hN₂_sum := hsup.hN₂_sum
  hμ₁_bound := by
    have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
    have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsup.hN)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
      linarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    refine hsup.hμ₁_bound.trans ?_
    refine div_le_div_of_nonneg_left hN1a_pos.le (by positivity) ?_
    have hbl : 0 ≤ (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
    push_cast
    nlinarith

end Regimes

end Papers.arxiv_2509_23918
