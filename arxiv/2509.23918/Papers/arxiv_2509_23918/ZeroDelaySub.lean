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

public import «Papers».arxiv_2509_23918.MainTheorems
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sub-Halfin–Whitt Zero-Waiting Bounds (`arXiv:2509.23918v1`, Theorem `\ref{thm:zerodelay}`)

Shared Markov/Little's-law reduction helpers and non-asymptotic / asymptotic (`IsBigO` and
`Filter.Tendsto`) zero-waiting bounds on blocking probability `p_B`, expected waiting jobs `𝔼[Q_W]`,
expected waiting time `𝔼[W]`, and waiting probability `p_W` in the Sub-Halfin–Whitt heavy-traffic
regime (`SubHWAssumptionsRepaired` under any valid `IsJFSQRouting` prioritizing idle servers in the
fastest `N₁` and `N₂` prefixes, including `jfsqPriorityProb` and strict-gap `jfsqUniformProb`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23918

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Asymptotics

section ZeroDelayHelpers

/-- Total probability mass equals `1` expressed as a sum over finite singleton measures. -/
theorem sum_measureReal_singleton_eq_one {N b : ℕ}
    (π : Measure (QueueState N b)) [IsProbabilityMeasure π] :
    ∑ q : QueueState N b, π.real {q} = 1 := by
  simp only [Measure.real_def, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _),
    ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  simp [Set.iUnion_of_singleton]

/-- Markov-type blocking probability bound from a clipped `r`-th moment bound on `Q̄`. -/
theorem blockingProb_le_of_moment_bound {N b r : ℕ} (hN : 0 < N)
    {η B : ℝ} (hη : η < (b : ℝ))
    (π : Measure (QueueState N b)) [IsProbabilityMeasure π]
    (hm : ∑ q : QueueState N b,
      π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) ≤ B) :
    blockingProb π ≤ B / ((b : ℝ) - η) ^ r := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub_pos : 0 < (b : ℝ) - η := sub_pos.mpr hη
  have hpow_pos : 0 < ((b : ℝ) - η) ^ r := pow_pos hsub_pos r
  let F : Finset (QueueState N b) :=
    Finset.univ.filter (fun q : QueueState N b ↦ minQueueLen q = b)
  have hbp : blockingProb π = ∑ q ∈ F, π.real {q} := by
    rw [blockingProb_def]
    have hset : {q : QueueState N b | minQueueLen q = b} =
        ⋃ q ∈ F, ({q} : Set (QueueState N b)) := by
      ext q; simp [F]
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _)]
    rfl
  have hle : ((b : ℝ) - η) ^ r * blockingProb π ≤ B := by
    rw [hbp, Finset.mul_sum]
    calc ∑ q ∈ F, ((b : ℝ) - η) ^ r * π.real {q}
        = ∑ q ∈ F, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hmin : minQueueLen q = b := (Finset.mem_filter.mp hq).2
          have hall : ∀ n : Fin N, (q n : ℕ) = b := (minQueueLen_eq_b_iff hN q).mp hmin
          have htot : totalQueueLen q = (N : ℝ) * (b : ℝ) := by
            rw [totalQueueLen_def]
            have hterm : ∀ n : Fin N, (q n : ℝ) = (b : ℝ) := fun n ↦ by exact_mod_cast hall n
            simp [hterm]
          have hdiv : totalQueueLen q / (N : ℝ) = (b : ℝ) := by
            rw [htot, mul_div_cancel_left₀ _ hN_pos.ne']
          rw [hdiv, steinTestFun_eq_pow_of_ge r hη.le, mul_comm]
      _ ≤ ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun q ↦
            mul_nonneg measureReal_nonneg (steinTestFun_nonneg _ _ _)
      _ ≤ B := hm
  exact (le_div_iff₀ hpow_pos).mpr (by linarith only [hle])

/-- Little's-law reduction bounding `p_{\overline{W}}` by `𝔼[Q_W] / (c · 𝔼[busy])` whenever
`c · 𝔼[S] ≤ 𝔼[T_Q]`. -/
theorem nonBlockedWaitProb_le_of_condWaitTime {N b : ℕ} (hN : 0 < N) (hb : 2 ≤ b)
    {lam c : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hlam : 0 < lam) (hμ : ∀ n, 0 < μ n) (hprob : IsJFSQRouting μ prob) (hc : 0 < c)
    (hbusy : 0 < busyServers (jfsqStationary hlam hμ hprob))
    (hcond : c * expectedServiceTime lam (jfsqStationary hlam hμ hprob) ≤
      expectedCondWaitTime lam (jfsqStationary hlam hμ hprob)) :
    nonBlockedWaitProb (jfsqStationary hlam hμ hprob) ≤
      waitingJobs (jfsqStationary hlam hμ hprob) /
        (c * busyServers (jfsqStationary hlam hμ hprob)) := by
  let π := jfsqStationary hlam hμ hprob
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ hprob
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbp_lt : blockingProb π < 1 := blockingProb_lt_one hN (by omega) hlam hμ hprob
  have hbp_nn : 0 ≤ blockingProb π := by rw [blockingProb_def]; exact measureReal_nonneg
  have h1bp_pos : 0 < 1 - blockingProb π := sub_pos.mpr hbp_lt
  have hnbp_pos : 0 < nonBlockedWaitProb π := nonBlockedWaitProb_pos hN hb hlam hμ hprob
  have hlamN_pos : 0 < lam * (N : ℝ) := mul_pos hlam hN_pos
  have hden1_pos : 0 < lam * (N : ℝ) * (1 - blockingProb π) := mul_pos hlamN_pos h1bp_pos
  have hden2_pos : 0 < lam * (N : ℝ) * nonBlockedWaitProb π := mul_pos hlamN_pos hnbp_pos
  have hw_nn : 0 ≤ waitingJobs π := by
    rw [waitingJobs_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg measureReal_nonneg (totalWaitingJobs_nonneg q)
  rw [expectedServiceTime_def, expectedCondWaitTime_def] at hcond
  have h1 : c * busyServers π / (lam * (N : ℝ) * (1 - blockingProb π)) ≤
      waitingJobs π / (lam * (N : ℝ) * nonBlockedWaitProb π) := by
    simpa only [mul_div_assoc'] using hcond
  have h2 : c * busyServers π * (lam * (N : ℝ) * nonBlockedWaitProb π) ≤
      waitingJobs π * (lam * (N : ℝ) * (1 - blockingProb π)) :=
    (div_le_div_iff₀ hden1_pos hden2_pos).mp h1
  have h3 : (lam * (N : ℝ)) * (c * busyServers π * nonBlockedWaitProb π) ≤
      (lam * (N : ℝ)) * (waitingJobs π * (1 - blockingProb π)) := by
    linarith only [h2]
  have h4 : c * busyServers π * nonBlockedWaitProb π ≤ waitingJobs π * (1 - blockingProb π) :=
    (mul_le_mul_iff_right₀ hlamN_pos).mp h3
  have h5 : waitingJobs π * (1 - blockingProb π) ≤ waitingJobs π := by
    nlinarith only [hw_nn, hbp_nn]
  have hcb_pos : 0 < c * busyServers π := mul_pos hc hbusy
  rw [le_div_iff₀ hcb_pos]
  linarith only [h4, h5]

private lemma prefix_busy_add_idle {N b N₂ : ℕ} (hN₂ : N₂ ≤ N) (q : QueueState N b) :
    (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
      if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) + idlePrefixCount N₂ q = (N₂ : ℝ) := by
  rw [idlePrefixCount_def, ← Finset.sum_add_distrib]
  have hterm : ∀ n : Fin N,
      (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) + (if (q n : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
    intro n
    by_cases h0 : (q n : ℕ) = 0
    · simp [h0]
    · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr h0
      simp [h0, h1]
  calc ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
        ((if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) + (if (q n : ℕ) = 0 then (1 : ℝ) else 0))
      = ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), (1 : ℝ) :=
        Finset.sum_congr rfl fun n _ ↦ hterm n
    _ = ((Finset.univ.filter (fun n : Fin N ↦ n.val < N₂)).card : ℝ) := by simp
    _ = (N₂ : ℝ) := by
        have hbi : (Finset.univ.filter (fun a : Fin N ↦ a.val < N₂)).card = N₂ := by
          conv_rhs => rw [← Finset.card_range N₂]
          refine Finset.card_bij (fun a _ ↦ a.val)
            (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hN₂⟩,
              by simp [Finset.mem_range.mp hm], rfl⟩)
        exact_mod_cast hbi

private lemma prefix_busy_le_totalBusyServers {N b N₂ : ℕ} (q : QueueState N b) :
    (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
      if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) ≤ totalBusyServers q := by
  rw [totalBusyServers_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦ ?_
  split_ifs <;> norm_num

private lemma N_sub_N2_le_half_N {N N₂ : ℕ} (hN : 0 < N) {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hlam : lam = 1 - (N : ℝ) ^ (-α)) (hε_pos : 0 < ε)
    (hμ_lower : ∀ n : Fin N, ε ≤ μ n) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hN₂_le : N₂ ≤ N)
    (hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ))
    (hε_lower : 2 / (N : ℝ) ^ α ≤ ε) :
    (N : ℝ) / 2 ≤ (N₂ : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  have htail_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val), μ n =
      (N : ℝ) ^ (1 - α) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun n : Fin N ↦ n.val < N₂) μ
    have hcong : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂), μ n =
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val), μ n := by
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hN₂_sum, hcong, hμ_sum] at hsplit
    have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
      rw [hlam, sub_mul, one_mul, sub_eq_add_neg (1 : ℝ), Real.rpow_add hN_pos, Real.rpow_one]
      ring
    linarith only [hsplit, hlamN]
  have hpref_card : (Finset.univ.filter (fun n : Fin N ↦ n.val < N₂)).card = N₂ := by
    conv_rhs => rw [← Finset.card_range N₂]
    refine Finset.card_bij (fun a _ ↦ a.val)
      (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hN₂_le⟩,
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
          Finset.sum_le_sum fun n _ ↦ hμ_lower n
      _ = (N : ℝ) ^ (1 - α) := htail_sum
  have hsub_le : ((N - N₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - α) / ε :=
    (le_div_iff₀ hε_pos).mpr htail_ge
  have hdiv_le : (N : ℝ) ^ (1 - α) / ε ≤ (N : ℝ) / 2 := by
    have h1 : 2 * (N : ℝ) ^ (1 - α) ≤ (N : ℝ) * ε := by
      calc 2 * (N : ℝ) ^ (1 - α)
          = (2 / (N : ℝ) ^ α) * ((N : ℝ) ^ α * (N : ℝ) ^ (1 - α)) := by
            field_simp [hNa_pos.ne']
        _ = (2 / (N : ℝ) ^ α) * (N : ℝ) := by
            rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
        _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_right hε_lower hN_pos.le
        _ = (N : ℝ) * ε := mul_comm _ _
    rw [div_le_div_iff₀ hε_pos (by norm_num)]
    linarith only [h1]
  have hcast : ((N - N₂ : ℕ) : ℝ) = (N : ℝ) - (N₂ : ℝ) := Nat.cast_sub hN₂_le
  linarith only [hsub_le, hdiv_le, hcast]

/-- Linear lower bound `N / 8 ≤ 𝔼[busy]` from high-probability utilization of the fastest
`N₂` servers (`lem:most n2`). -/
theorem busyServers_ge_eighth_N {N b N₂ : ℕ} (hN : 0 < N) {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hlam : lam = 1 - (N : ℝ) ^ (-α)) (hε_pos : 0 < ε)
    (hμ_lower : ∀ n : Fin N, ε ≤ μ n) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hN₂_le : N₂ ≤ N)
    (hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ))
    (hε_lower : 2 / (N : ℝ) ^ α ≤ ε)
    (h5sqrt : 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 4)
    (π : Measure (QueueState N b)) [IsProbabilityMeasure π]
    (hprob_tail : π.real ({q : QueueState N b |
      idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ≤ 1 / 2) :
    (N : ℝ) / 8 ≤ busyServers π := by
  classical
  have hN₂_ge : (N : ℝ) / 2 ≤ (N₂ : ℝ) :=
    N_sub_N2_le_half_N hN hlam hε_pos hμ_lower hμ_sum hN₂_le hN₂_sum hε_lower
  let S : Set (QueueState N b) :=
    {q : QueueState N b | idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)}
  have hS_ge : 1 / 2 ≤ π.real S := by
    have hcompl : π.real Sᶜ = 1 - π.real S := by
      conv_lhs => rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← Measure.real_def]
    linarith only [hprob_tail, hcompl]
  let F : Finset (QueueState N b) := Finset.univ.filter (fun q : QueueState N b ↦ q ∈ S)
  have hsum_F : ∑ q ∈ F, π.real {q} = π.real S := by
    have hset : S = ⋃ q ∈ F, ({q} : Set (QueueState N b)) := by
      ext q; simp [F]
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _)]
    rfl
  have hpt : ∀ q ∈ F, (N : ℝ) / 4 ≤ totalBusyServers q := by
    intro q hq
    have hqS : idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      simpa [F, S] using hq
    have hadd := prefix_busy_add_idle hN₂_le q
    have hle := prefix_busy_le_totalBusyServers q (N₂ := N₂)
    linarith only [hqS, hadd, hle, hN₂_ge, h5sqrt]
  rw [busyServers_def]
  calc (N : ℝ) / 8 = (1 / 2) * ((N : ℝ) / 4) := by ring
    _ ≤ π.real S * ((N : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hS_ge (by positivity)
    _ = ∑ q ∈ F, π.real {q} * ((N : ℝ) / 4) := by rw [← hsum_F, Finset.sum_mul]
    _ ≤ ∑ q ∈ F, π.real {q} * totalBusyServers q :=
        Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hpt q hq) measureReal_nonneg
    _ ≤ ∑ q : QueueState N b, π.real {q} * totalBusyServers q :=
        Finset.sum_le_univ_sum_of_nonneg fun q ↦
          mul_nonneg measureReal_nonneg (totalBusyServers_nonneg q)

end ZeroDelayHelpers

/-! ### 1. Sub-Halfin–Whitt Zero-Waiting Bounds (`Theorem \ref{thm:zerodelay}`, part 1) -/

section SubHalfinWhittZeroDelay

private lemma rpow_one_sub_div_self {N : ℝ} (hN : 0 < N) (α : ℝ) :
    N ^ (1 - α) / N = 1 / N ^ α := by
  rw [div_eq_div_iff hN.ne' (Real.rpow_pos_of_pos hN α).ne', one_mul,
    ← Real.rpow_add hN, sub_add_cancel, Real.rpow_one]

private lemma rpow_div_self {N : ℝ} (hN : 0 < N) (α : ℝ) :
    N ^ α / N = 1 / N ^ (1 - α) := by
  rw [div_eq_div_iff hN.ne' (Real.rpow_pos_of_pos hN (1 - α)).ne', one_mul,
    ← Real.rpow_add hN, add_sub_cancel, Real.rpow_one]

private lemma kSub_pos {b : ℕ} (hb : 5 ≤ b) {μ_N2 ε : ℝ} (hμ : 0 < μ_N2) (hε : 0 < ε) :
    0 < kSub b μ_N2 ε := by
  dsimp only [kSub]
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hb5])) hμ)
    (sq_pos_of_ne_zero hε.ne')

private lemma rateAt_lt_pos {N : ℕ} (hN : 1 ≤ N) {μ : Fin N → ℝ} (hμ : ∀ n, 0 < μ n)
    {k : ℕ} (hk : k < N) : 0 < rateAt hN μ k := by
  rw [rateAt_of_lt hN μ hk]
  exact hμ _

private lemma subHW_lam_ge_three_fourths {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ) :
    (3 : ℝ) / 4 ≤ lam := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have h1 : 2 / (N : ℝ) ^ α ≤ 1 / 2 := hsub.hε_lower.trans hsub.hε_le
  have h2 : (N : ℝ) ^ (-α) ≤ 1 / 4 := by
    rw [Real.rpow_neg hN_pos.le, inv_eq_one_div]
    have hdiv : 1 / (N : ℝ) ^ α = (2 / (N : ℝ) ^ α) / 2 := by ring
    linarith only [h1, hdiv]
  linarith only [h2, hsub.hlam]

private lemma subHW_k_div_le {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε / (N : ℝ) ^ (1 - α) ≤
      1 / (4 * (2 * Real.log (N : ℝ) ^ 2 + 3)) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
    linarith only [this]
  have hμ_N2_le : rateAt (Nat.le_of_lt hsub.hN) μ N₂ ≤ μ ⟨0, hN0⟩ := by
    rw [rateAt_of_lt _ μ hsub.hN₂_lt]
    exact hsub.hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hden_pos : 0 < 2 * Real.log (N : ℝ) ^ 2 + 3 := by positivity
  have h1 : kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε ≤
      16 * (b : ℝ) * (μ ⟨0, hN0⟩ / ε ^ 2) := by
    dsimp only [kSub]
    have hb_le : (b : ℝ) - 1 ≤ (b : ℝ) := by linarith
    have hε2_pos : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hnonneg : 0 ≤ rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε ^ 2 := by
      rw [rateAt_of_lt _ μ hsub.hN₂_lt]
      exact div_nonneg (hsub.hμ_pos _).le hε2_pos
    calc 16 * ((b : ℝ) - 1) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε ^ 2
        = 16 * ((b : ℝ) - 1) * (rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε ^ 2) := by ring
      _ ≤ 16 * (b : ℝ) * (rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hb_le]) hnonneg
      _ ≤ 16 * (b : ℝ) * (μ ⟨0, hN0⟩ / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ_N2_le hε2_pos) (by positivity)
  have h2 : 16 * (b : ℝ) * (μ ⟨0, hN0⟩ / ε ^ 2) ≤
      (N : ℝ) ^ (1 - α) / (4 * (2 * Real.log (N : ℝ) ^ 2 + 3)) := by
    calc 16 * (b : ℝ) * (μ ⟨0, hN0⟩ / ε ^ 2)
        ≤ 16 * (b : ℝ) *
            ((N : ℝ) ^ (1 - α) / (64 * (b : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3))) :=
          mul_le_mul_of_nonneg_left hsub.hμ₁_bound (by positivity)
      _ = (N : ℝ) ^ (1 - α) / (4 * (2 * Real.log (N : ℝ) ^ 2 + 3)) := by
          field_simp [hb_pos.ne', hden_pos.ne']; ring
  exact (div_le_iff₀ hN1a_pos).mpr (by
    calc kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε
        ≤ (N : ℝ) ^ (1 - α) / (4 * (2 * Real.log (N : ℝ) ^ 2 + 3)) := h1.trans h2
      _ = 1 / (4 * (2 * Real.log (N : ℝ) ^ 2 + 3)) * (N : ℝ) ^ (1 - α) := by ring)

private lemma subHW_k_div_le_const {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε / (N : ℝ) ^ (1 - α) ≤ 1 / 524 := by
  have h1 := subHW_k_div_le hsub
  have hlog8 := hsub.hlog_ge_eight
  have hden : 524 ≤ 4 * (2 * Real.log (N : ℝ) ^ 2 + 3) := by
    have hsq : 64 ≤ Real.log (N : ℝ) ^ 2 := by rw [sq]; nlinarith only [hlog8]
    linarith only [hsq]
  exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hden)

private lemma subHW_eta_le_two {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    (N₂ : ℝ) / (N : ℝ) +
      (1 - 4 / (kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε * ε)) * (N : ℝ) ^ (-α) ≤ 2 := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsub.hN.le
  have hN₂_le : (N₂ : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr (by exact_mod_cast hsub.hN₂_le)
  have hNa_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  have hNa_le : (N : ℝ) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hsub.hα_pos])
  have hμ_N2_pos : 0 < rateAt (Nat.le_of_lt hsub.hN) μ N₂ :=
    rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_pos : 0 < kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε :=
    kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos
  have hcoeff : 1 - 4 / (kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε * ε) ≤ 1 := by
    have : 0 ≤ 4 / (kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε * ε) := by
      have hε : 0 < ε := hsub.hε_pos
      positivity
    linarith only [this]
  have hterm : (1 - 4 / (kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε * ε)) * (N : ℝ) ^ (-α) ≤
      1 :=
    (mul_le_of_le_one_left hNa_pos.le hcoeff).trans hNa_le
  linarith only [hN₂_le, hterm]

private lemma subHW_six_sqrt_log_le {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ) :
    6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsub.hN.le
  have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) := Real.rpow_pos_of_pos hN_pos _
  have h1 := hsub.toOrderOne.hε_pow
  have hmul : 27 * ((1 : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ) ≤
      ε * (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) := by
    have hmul0 := (div_le_iff₀ hpow_pos).mp h1
    push_cast at hmul0
    exact hmul0
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
  have h540 : 540 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) := by
    have h2 : 270 * Real.log (N : ℝ) ≤ 27 * ((1 : ℝ) + 1) * (b : ℝ) * Real.log (N : ℝ) := by
      nlinarith only [hb5, hlog_pos]
    have h3 : ε * (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) ≤
        (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) :=
      mul_le_mul_of_nonneg_right hsub.hε_le hpow_pos.le
    linarith only [hmul, h2, h3]
  have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - α) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hsub.hα_lt])
  have hsplit : (N : ℝ) ^ (1 - α) = Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 - α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]
    congr 1; ring
  rw [hsplit]
  have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hlog_le : 6 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - α) := by
    linarith only [h540, hpow_le, hlog_pos]
  calc 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
      = Real.sqrt (N : ℝ) * (6 * Real.log (N : ℝ)) := by ring
    _ ≤ Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 - α) :=
        mul_le_mul_of_nonneg_left hlog_le hsqrt_nn

private lemma exp_neg_mul_log_sq_le_inv_pow4 {N : ℕ} (hN : 1 < N) {c : ℝ}
    (hc : 4 / Real.log (N : ℝ) ≤ c) :
    Real.exp (-c * Real.log (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hN)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have h1 : 4 * Real.log (N : ℝ) ≤ c * Real.log (N : ℝ) ^ 2 := by
    have hmul := (div_le_iff₀ hlog_pos).mp hc
    rw [sq]
    nlinarith only [hmul, hlog_pos]
  calc Real.exp (-c * Real.log (N : ℝ) ^ 2)
      ≤ Real.exp (-(4 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith only [h1])
    _ = 1 / (N : ℝ) ^ 4 := by
        rw [Real.exp_neg, show (4 : ℝ) * Real.log (N : ℝ) = ((4 : ℕ) : ℝ) * Real.log (N : ℝ)
          by norm_num, Real.exp_nat_mul, Real.exp_log hN_pos, one_div]

/-- Theorem `\ref{thm:zerodelay}` (1a), blocking probability (`arXiv:2509.23918v1`, Section 2):
in the Sub-Halfin–Whitt regime under any valid JFSQ routing rule `prob` prioritizing idle servers
in the fastest `N₁` and `N₂` prefixes,
`p_B ≤ 17 (2 k_{sub} r / ((b - η) N^{1 - α}))^r ≤ 17 (2 k_{sub} r / N^{1 - α})^r`. -/
theorem thm_zerodelay_sub_blockingProb {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let η := (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α)
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    blockingProb π ≤ 17 * (2 * k * (r : ℝ) / ((b - η) * (N : ℝ) ^ (1 - α))) ^ r ∧
      blockingProb π ≤ 17 * (2 * k * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  intro μ_N2 k η π
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
  have hη_le : η ≤ 2 := subHW_eta_le_two hsub.toSubHWAssumptions
  have hbη_ge3 : 3 ≤ (b : ℝ) - η := by linarith only [hb5, hη_le]
  have hη_lt : η < (b : ℝ) := by linarith only [hbη_ge3]
  have hbη_ge1 : 1 ≤ (b : ℝ) - η := by linarith only [hbη_ge3]
  have hm := blockingProb_le_of_moment_bound hN0 hη_lt π (thm_main_sub hsub hprob hroute₁ hroute₂)
  have hμ_N2_pos : 0 < μ_N2 := rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_nn : 0 ≤ k := (kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos).le
  have hfirst : blockingProb π ≤ 17 * (2 * k * (r : ℝ) / ((b - η) * (N : ℝ) ^ (1 - α))) ^ r := by
    calc blockingProb π
        ≤ 17 * (2 * k * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r / ((b : ℝ) - η) ^ r := hm
      _ = 17 * ((2 * k * (r : ℝ) / (N : ℝ) ^ (1 - α)) / ((b : ℝ) - η)) ^ r := by
          rw [mul_div_assoc, ← div_pow]
      _ = 17 * (2 * k * (r : ℝ) / ((b - η) * (N : ℝ) ^ (1 - α))) ^ r := by
          rw [div_div, mul_comm ((N : ℝ) ^ (1 - α)) ((b : ℝ) - η)]
  refine ⟨hfirst, hfirst.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ r) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) hN1a_pos
    (le_mul_of_one_le_left hN1a_pos.le hbη_ge1)

private lemma subHW_blockingProb_le {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    blockingProb π ≤ (34 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α)) := by
  intro μ_N2 k π
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hbp := (thm_zerodelay_sub_blockingProb hsub.toOrderOne hprob hroute₁ hroute₂).1
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
  have hη_le := subHW_eta_le_two hsub.toSubHWAssumptions
  let η := (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α)
  have hbη : 3 ≤ (b : ℝ) - η := by dsimp only [η]; linarith only [hb5, hη_le]
  have hμ_N2_pos : 0 < μ_N2 := rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_nn : 0 ≤ k := (kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos).le
  have h1 : 17 * (2 * k * ((1 : ℕ) : ℝ) / (((b : ℝ) - η) * (N : ℝ) ^ (1 - α))) ^ 1 ≤
      17 * (2 * k / (3 * (N : ℝ) ^ (1 - α))) := by
    simp only [pow_one, Nat.cast_one, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hbη hN1a_pos.le)
  calc blockingProb π
      ≤ 17 * (2 * k / (3 * (N : ℝ) ^ (1 - α))) := hbp.trans h1
    _ = (34 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α)) := by ring

private lemma subHW_one_sub_blockingProb_ge_half {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ}
    {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    (1 : ℝ) / 2 ≤ 1 - blockingProb π := by
  intro π
  have hbp := (thm_zerodelay_sub_blockingProb hsub.toOrderOne hprob hroute₁ hroute₂).2
  have hk := subHW_k_div_le_const hsub.toSubHWAssumptions
  have h1 : 17 * (2 * kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε * ((1 : ℕ) : ℝ) /
      (N : ℝ) ^ (1 - α)) ^ 1 ≤ 17 * (2 * (1 / 524 : ℝ)) := by
    simp only [pow_one, Nat.cast_one, mul_one]
    have hdiv : kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε / (N : ℝ) ^ (1 - α) ≤ 1 / 524 := hk
    calc 17 * (2 * kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε / (N : ℝ) ^ (1 - α))
        = 34 * (kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε / (N : ℝ) ^ (1 - α)) := by ring
      _ ≤ 34 * (1 / 524) := by linarith only [hdiv]
      _ = 17 * (2 * (1 / 524)) := by ring
  linarith only [hbp, h1]

/-- Expected waiting-jobs bound in the Sub-Halfin–Whitt regime (`arXiv:2509.23918v1`, Section 3.4)
under any valid JFSQ routing rule `prob` prioritizing idle servers in the fastest `N₁` and `N₂`
prefixes: `𝔼[Q_W] ≤ 2 N^{1 - α} + 34 k_{sub} N^α`. -/
theorem thm_zerodelay_sub_waitingJobs {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    waitingJobs π ≤ 2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α := by
  intro μ_N2 k π
  classical
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  have hsub1 := hsub.toOrderOne
  have havg := thm_main_sub_first_moment hsub1 hprob hroute₁ hroute₂
  have hμ_N2_pos : 0 < μ_N2 := rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_pos : 0 < k := kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos
  have hcoeff_le : 1 - 4 / (k * ε) ≤ 1 := by
    have : 0 ≤ 4 / (k * ε) := by have hε := hsub.hε_pos; positivity
    linarith only [this]
  have havg' : avgQueueLen π ≤
      (N₂ : ℝ) / (N : ℝ) + (N : ℝ) ^ (-α) + 34 * k / (N : ℝ) ^ (1 - α) := by
    have h1 : (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α) ≤ 1 * (N : ℝ) ^ (-α) :=
      mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_pos_of_pos hN_pos _).le
    linarith only [havg, h1]
  have hN_mul_Na : (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 - α) := by
    rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hN_pos, Real.rpow_one]
  have hN_div_N1a : (N : ℝ) / (N : ℝ) ^ (1 - α) = (N : ℝ) ^ α := by
    have h1 : (N : ℝ) ^ (1 - α) * (N : ℝ) ^ α = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', mul_comm]
    exact h1.symm
  have htot_exp : (N : ℝ) * avgQueueLen π ≤
      (N₂ : ℝ) + (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α := by
    have hmul := mul_le_mul_of_nonneg_left havg' hN_pos.le
    calc (N : ℝ) * avgQueueLen π
        ≤ (N : ℝ) * ((N₂ : ℝ) / (N : ℝ) + (N : ℝ) ^ (-α) + 34 * k / (N : ℝ) ^ (1 - α)) := hmul
      _ = (N : ℝ) * ((N₂ : ℝ) / (N : ℝ)) + (N : ℝ) * (N : ℝ) ^ (-α) +
            34 * k * ((N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring
      _ = (N₂ : ℝ) + (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α := by
          rw [mul_div_cancel₀ _ hN_pos.ne', hN_mul_Na, hN_div_N1a]
  have htot_eq_sum : (N : ℝ) * avgQueueLen π =
      ∑ q : QueueState N b, π.real {q} * totalQueueLen q := by
    rw [avgQueueLen_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    field_simp [hN_pos.ne']
  have huniv : ∑ q : QueueState N b, π.real {q} = 1 := sum_measureReal_singleton_eq_one π
  have hpt : ∀ q : QueueState N b,
      totalWaitingJobs q ≤ totalQueueLen q - (N₂ : ℝ) + idlePrefixCount N₂ q := by
    intro q
    have h1 := totalQueueLen_eq_busy_add_waiting q
    have h2 := prefix_busy_add_idle hsub.hN₂_le q
    have h3 := prefix_busy_le_totalBusyServers q (N₂ := N₂)
    linarith only [h1, h2, h3]
  have hwait_le : waitingJobs π ≤
      ((N : ℝ) * avgQueueLen π - (N₂ : ℝ)) +
        ∑ q : QueueState N b, π.real {q} * idlePrefixCount N₂ q := by
    rw [waitingJobs_def, htot_eq_sum]
    calc ∑ q : QueueState N b, π.real {q} * totalWaitingJobs q
        ≤ ∑ q : QueueState N b,
            π.real {q} * (totalQueueLen q - (N₂ : ℝ) + idlePrefixCount N₂ q) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hpt q) measureReal_nonneg
      _ = (∑ q : QueueState N b, π.real {q} * totalQueueLen q -
            (N₂ : ℝ) * ∑ q : QueueState N b, π.real {q}) +
            ∑ q : QueueState N b, π.real {q} * idlePrefixCount N₂ q := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            mul_comm (π.real _) (N₂ : ℝ), ← Finset.mul_sum]
      _ = ((∑ q : QueueState N b, π.real {q} * totalQueueLen q) - (N₂ : ℝ)) +
            ∑ q : QueueState N b, π.real {q} * idlePrefixCount N₂ q := by
          rw [huniv, mul_one]
  have hidle_exp : ∑ q : QueueState N b, π.real {q} * idlePrefixCount N₂ q ≤
      (N : ℝ) ^ (1 - α) := by
    have hmb : π.real (mostBusyEvent N b N₁ N₂)ᶜ ≤
        Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2) :=
      prob_mostBusyEvent_compl_le_of_subHW hsub1 hprob hroute₁ hroute₂
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
    have hδ_exp : Real.exp (-δ * Real.log (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 4 :=
      exp_neg_mul_log_sq_le_inv_pow4 hsub.hN (by
        have h := hsub1.hδ_log_rep; norm_num at h; exact h)
    have hε_exp : Real.exp (-ε * Real.log (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 4 :=
      exp_neg_mul_log_sq_le_inv_pow4 hsub.hN (by
        have h := hsub1.hε_log; norm_num at h; exact h)
    have hcompl_le : π.real (mostBusyEvent N b N₁ N₂)ᶜ ≤ 4 / (N : ℝ) ^ 4 := by
      calc π.real (mostBusyEvent N b N₁ N₂)ᶜ
          ≤ Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2) := hmb
        _ ≤ 1 / (N : ℝ) ^ 4 + 1 / (N : ℝ) ^ 4 := add_le_add hδ_exp hε_exp
        _ = 2 / (N : ℝ) ^ 4 := by ring
        _ ≤ 4 / (N : ℝ) ^ 4 := by gcongr; norm_num
    let E₀ : Set (QueueState N b) := mostBusyEvent N b N₁ N₂
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : QueueState N b ↦ q ∈ E₀) (fun q ↦ π.real {q} * idlePrefixCount N₂ q)
    have h1 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E₀),
        π.real {q} * idlePrefixCount N₂ q ≤
        5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E₀),
            π.real {q} * idlePrefixCount N₂ q
          ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E₀),
              π.real {q} * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
            refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            exact ((mem_mostBusyEvent_iff N b N₁ N₂ q).mp (Finset.mem_filter.mp hq).2).2
        _ ≤ ∑ q : QueueState N b,
              π.real {q} * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun q ↦
              mul_nonneg measureReal_nonneg (by positivity)
        _ = (∑ q : QueueState N b, π.real {q}) * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ = 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by rw [huniv, one_mul]
    have h2 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E₀),
        π.real {q} * idlePrefixCount N₂ q ≤ (N : ℝ) * (4 / (N : ℝ) ^ 4) := by
      have hidle_le : ∀ q : QueueState N b, idlePrefixCount N₂ q ≤ (N : ℝ) := fun q ↦ by
        exact (idlePrefixCount_le_min N₂ q).trans (by exact_mod_cast Nat.min_le_right N₂ N)
      calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E₀),
            π.real {q} * idlePrefixCount N₂ q
          ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E₀),
              π.real {q} * (N : ℝ) :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hidle_le q) measureReal_nonneg
        _ = (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E₀), π.real {q}) *
              (N : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = π.real E₀ᶜ * (N : ℝ) := by
            congr 1
            rw [← measureReal_biUnion_finset
              (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
              (fun _ _ ↦ measurableSet_singleton _)]
            congr 1; ext q; simp
        _ ≤ (4 / (N : ℝ) ^ 4) * (N : ℝ) := mul_le_mul_of_nonneg_right hcompl_le hN_pos.le
        _ = (N : ℝ) * (4 / (N : ℝ) ^ 4) := by ring
    have htail_small : (N : ℝ) * (4 / (N : ℝ) ^ 4) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsub.hN_ge_three
      have hN_pow3 : (27 : ℝ) ≤ (N : ℝ) ^ 3 := by
        calc (27 : ℝ) = 3 ^ 3 := by norm_num
          _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hN3 3
      have h1' : (N : ℝ) * (4 / (N : ℝ) ^ 4) = 4 / (N : ℝ) ^ 3 := by field_simp [hN_pos.ne']
      have h2' : 4 / (N : ℝ) ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hN_pow3]
      have h3' : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.one_le_sqrt]; linarith only [hN3]
      have hlog8 := hsub.hlog_ge_eight
      nlinarith only [h1', h2', h3', hlog8]
    have h6 := subHW_six_sqrt_log_le hsub.toSubHWAssumptions
    linarith only [hsplit, h1, h2, htail_small, h6]
  linarith only [htot_exp, hwait_le, hidle_exp]

/-- Theorem `\ref{thm:zerodelay}` (1b), expected waiting time (`arXiv:2509.23918v1`, Section 2):
in the Sub-Halfin–Whitt regime under any valid JFSQ routing rule `prob` prioritizing idle servers
in the fastest `N₁` and `N₂` prefixes,
`𝔼[W] ≤ 91 (1 / N^α + k_{sub} / N^{1 - α})`. -/
theorem thm_zerodelay_sub_expectedWaitingTime {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    expectedWaitingTime lam π ≤ 91 * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
  intro μ_N2 k π
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hlam_ge := subHW_lam_ge_three_fourths hsub
  have hbp_ge := subHW_one_sub_blockingProb_ge_half hsub hprob hroute₁ hroute₂
  have hw := thm_zerodelay_sub_waitingJobs hsub hprob hroute₁ hroute₂
  have hden_ge : (3 / 8 : ℝ) * (N : ℝ) ≤ lam * (N : ℝ) * (1 - blockingProb π) := by
    have h1 : (3 / 4 : ℝ) * (N : ℝ) ≤ lam * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hlam_ge hN_pos.le
    calc (3 / 8 : ℝ) * (N : ℝ)
        = (3 / 4 : ℝ) * (N : ℝ) * (1 / 2) := by ring
      _ ≤ lam * (N : ℝ) * (1 - blockingProb π) :=
          mul_le_mul h1 hbp_ge (by norm_num) (by positivity)
  have hden_pos : 0 < (3 / 8 : ℝ) * (N : ℝ) := by positivity
  have hμ_N2_pos : 0 < μ_N2 := rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_nn : 0 ≤ k := (kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos).le
  have hdiv : waitingJobs π / (lam * (N : ℝ) * (1 - blockingProb π)) ≤
      (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / ((3 / 8 : ℝ) * (N : ℝ)) :=
    div_le_div₀ (by positivity) hw hden_pos hden_ge
  have hN1a_div := rpow_one_sub_div_self hN_pos α
  have hNa_div := rpow_div_self hN_pos α
  have heq : (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / ((3 / 8 : ℝ) * (N : ℝ)) =
      (16 / 3 : ℝ) * (1 / (N : ℝ) ^ α) + (272 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α)) := by
    calc (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / ((3 / 8 : ℝ) * (N : ℝ))
        = (16 / 3 : ℝ) * ((N : ℝ) ^ (1 - α) / (N : ℝ)) +
            (272 / 3 : ℝ) * (k * ((N : ℝ) ^ α / (N : ℝ))) := by ring
      _ = (16 / 3 : ℝ) * (1 / (N : ℝ) ^ α) + (272 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α)) := by
          rw [hN1a_div, hNa_div]; ring
  have h1 : 0 ≤ 1 / (N : ℝ) ^ α := by positivity
  have h2 : 0 ≤ k / (N : ℝ) ^ (1 - α) := by positivity
  rw [expectedWaitingTime_def]
  calc waitingJobs π / (lam * (N : ℝ) * (1 - blockingProb π))
      ≤ (16 / 3 : ℝ) * (1 / (N : ℝ) ^ α) + (272 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α)) :=
        hdiv.trans_eq heq
    _ ≤ 91 * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
        nlinarith only [h1, h2]

/-- Unconditional repaired waiting probability bound (`Theorem \ref{thm:zerodelay}`, part 1c)
in the Sub-Halfin–Whitt regime under any valid JFSQ routing rule `prob` prioritizing idle servers
in the fastest `N₁` and `N₂` prefixes:
`p_W ≤ 57 μ_1 (1 / N^α + k_{sub} / N^{1 - α})`. -/
theorem thm_zerodelay_sub_waitingProb {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ₁ := μ ⟨0, Nat.zero_lt_of_lt hsub.hN⟩
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    waitingProb π ≤ 57 * μ₁ * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
  intro μ₁ μ_N2 k π
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  have hsplit := waitingProb_eq_blockingProb_add_nonBlockedWaitProb (by have := hsub.hb; omega) π
  have hbp_le := subHW_blockingProb_le hsub hprob hroute₁ hroute₂
  have hμ_N2_pos : 0 < μ_N2 := rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_nn : 0 ≤ k := (kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos).le
  have hμ₁_ge1 : 1 ≤ μ₁ := hsub.hμ_one
  have hbp_mu : blockingProb π ≤ (34 / 3 : ℝ) * μ₁ * (k / (N : ℝ) ^ (1 - α)) :=
    hbp_le.trans (by
      have h1 : 0 ≤ k / (N : ℝ) ^ (1 - α) := by positivity
      calc (34 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α))
          = (34 / 3 : ℝ) * 1 * (k / (N : ℝ) ^ (1 - α)) := by ring
        _ ≤ (34 / 3 : ℝ) * μ₁ * (k / (N : ℝ) ^ (1 - α)) := by
            gcongr)
  have hfb := lam_mul_nonBlockedWaitProb_le_mu_zero_mul_waitingJobs hN0 (by have := hsub.hb; omega)
    hsub.hlam_pos hsub.hμ_pos hsub.hanti hprob
  have hlam_ge := subHW_lam_ge_three_fourths hsub
  have hw := thm_zerodelay_sub_waitingJobs hsub hprob hroute₁ hroute₂
  have hnbp_le : nonBlockedWaitProb π ≤
      μ₁ * ((8 / 3 : ℝ) * (1 / (N : ℝ) ^ α) + (136 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α))) := by
    have hlamN : (3 / 4 : ℝ) * (N : ℝ) ≤ lam * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hlam_ge hN_pos.le
    have hnbp_nn : 0 ≤ nonBlockedWaitProb π := by
      rw [nonBlockedWaitProb_def]; exact measureReal_nonneg
    have h1 : (3 / 4 : ℝ) * (N : ℝ) * nonBlockedWaitProb π ≤
        μ₁ * (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) := by
      calc (3 / 4 : ℝ) * (N : ℝ) * nonBlockedWaitProb π
          ≤ lam * (N : ℝ) * nonBlockedWaitProb π := mul_le_mul_of_nonneg_right hlamN hnbp_nn
        _ ≤ μ₁ * waitingJobs π := hfb
        _ ≤ μ₁ * (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hw (by linarith only [hμ₁_ge1])
    have hdiv : nonBlockedWaitProb π ≤
        μ₁ * (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / ((3 / 4 : ℝ) * (N : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [h1])
    have hN1a_div := rpow_one_sub_div_self hN_pos α
    have hNa_div := rpow_div_self hN_pos α
    refine hdiv.trans_eq ?_
    calc μ₁ * (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / ((3 / 4 : ℝ) * (N : ℝ))
        = μ₁ * ((8 / 3 : ℝ) * ((N : ℝ) ^ (1 - α) / (N : ℝ)) +
            (136 / 3 : ℝ) * (k * ((N : ℝ) ^ α / (N : ℝ)))) := by ring
      _ = μ₁ * ((8 / 3 : ℝ) * (1 / (N : ℝ) ^ α) + (136 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α))) := by
          rw [hN1a_div, hNa_div]; ring
  have h1 : 0 ≤ μ₁ * (1 / (N : ℝ) ^ α) := by positivity
  have h2 : 0 ≤ μ₁ * (k / (N : ℝ) ^ (1 - α)) := by positivity
  rw [hsplit]
  calc blockingProb π + nonBlockedWaitProb π
      ≤ (34 / 3 : ℝ) * μ₁ * (k / (N : ℝ) ^ (1 - α)) +
          μ₁ * ((8 / 3 : ℝ) * (1 / (N : ℝ) ^ α) + (136 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α))) :=
        add_le_add hbp_mu hnbp_le
    _ = (8 / 3 : ℝ) * (μ₁ * (1 / (N : ℝ) ^ α)) +
          (170 / 3 : ℝ) * (μ₁ * (k / (N : ℝ) ^ (1 - α))) := by ring
    _ ≤ 57 * (μ₁ * (1 / (N : ℝ) ^ α)) + 57 * (μ₁ * (k / (N : ℝ) ^ (1 - α))) := by
        nlinarith only [h1, h2]
    _ = 57 * μ₁ * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by ring

/-- Conditional `μ_1`-free waiting probability bound (`Theorem \ref{thm:zerodelay}`, part 1c)
in the Sub-Halfin–Whitt regime when `c * 𝔼[S] ≤ 𝔼[T_Q]`:
`p_W ≤ (12 + 272 / c) (1 / N^α + k_{sub} / N^{1 - α})`. -/
theorem thm_zerodelay_sub_waitingProb_of_condWaitTime_ge {N b r N₁ N₂ : ℕ} {lam α ε δ c : ℝ}
    {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hc : 0 < c)
    (hcond : c * expectedServiceTime lam (jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob) ≤
      expectedCondWaitTime lam (jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob)) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    waitingProb π ≤ (12 + 272 / c) * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
  intro μ_N2 k π
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  have hsub1 := hsub.toOrderOne
  have hε_exp : Real.exp (-ε * Real.log (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 4 :=
    exp_neg_mul_log_sq_le_inv_pow4 hsub.hN (by
      have h := hsub1.hε_log; norm_num at h; exact h)
  have h5sqrt : 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 4 := by
    have h6 := subHW_six_sqrt_log_le hsub.toSubHWAssumptions
    have hlam_ge := subHW_lam_ge_three_fourths hsub
    have hNa_neg : (N : ℝ) ^ (-α) ≤ 1 / 4 := by linarith only [hlam_ge, hsub.hlam]
    have hN1a_le : (N : ℝ) ^ (1 - α) ≤ (N : ℝ) / 4 := by
      rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one]
      nlinarith only [hNa_neg, hN_pos]
    have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by positivity
    linarith only [h6, hN1a_le, hsqrt_nn]
  have htail_compl : π.real ({q : QueueState N b |
      idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ≤ 1 / 2 := by
    have hmb : π.real (mostBusyEvent N b N₁ N₂)ᶜ ≤
        Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2) :=
      prob_mostBusyEvent_compl_le_of_subHW hsub1 hprob hroute₁ hroute₂
    have hδ_exp : Real.exp (-δ * Real.log (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 4 :=
      exp_neg_mul_log_sq_le_inv_pow4 hsub.hN (by
        have h := hsub1.hδ_log_rep; norm_num at h; exact h)
    have hsub_set : ({q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ⊆
        (mostBusyEvent N b N₁ N₂)ᶜ := by
      intro q hq hmem
      exact hq ((mem_mostBusyEvent_iff N b N₁ N₂ q).mp hmem).2
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsub.hN_ge_three
    have hN4 : (81 : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN3 4
    calc π.real ({q : QueueState N b |
          idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ
        ≤ π.real (mostBusyEvent N b N₁ N₂)ᶜ := measureReal_mono hsub_set
      _ ≤ Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2) := hmb
      _ ≤ 1 / (N : ℝ) ^ 4 + 1 / (N : ℝ) ^ 4 := by linarith only [hδ_exp, hε_exp]
      _ = 2 / (N : ℝ) ^ 4 := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hN4]
  have hbusy_ge : (N : ℝ) / 8 ≤ busyServers π :=
    busyServers_ge_eighth_N hN0 hsub.hlam hsub.hε_pos hsub.hμ_lower hsub.hμ_sum hsub.hN₂_le
      hsub.hN₂_sum hsub.hε_lower h5sqrt π htail_compl
  have hbusy_pos : 0 < busyServers π := lt_of_lt_of_le (by positivity) hbusy_ge
  have hnbp := nonBlockedWaitProb_le_of_condWaitTime hN0 (by have := hsub.hb; omega) hsub.hlam_pos
    hsub.hμ_pos hprob hc hbusy_pos hcond
  have hw := thm_zerodelay_sub_waitingJobs hsub hprob hroute₁ hroute₂
  have hN1a_div := rpow_one_sub_div_self hN_pos α
  have hNa_div := rpow_div_self hN_pos α
  have hμ_N2_pos : 0 < μ_N2 := rateAt_lt_pos _ hsub.hμ_pos hsub.hN₂_lt
  have hk_nn : 0 ≤ k := (kSub_pos hsub.hb hμ_N2_pos hsub.hε_pos).le
  have hnbp_le : nonBlockedWaitProb π ≤
      (272 / c) * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
    have h1 : waitingJobs π / (c * busyServers π) ≤
        (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / (c * ((N : ℝ) / 8)) :=
      div_le_div₀ (by positivity) hw (by positivity) (mul_le_mul_of_nonneg_left hbusy_ge hc.le)
    have h2 : (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / (c * ((N : ℝ) / 8)) =
        (16 / c) * (1 / (N : ℝ) ^ α) + (272 / c) * (k / (N : ℝ) ^ (1 - α)) := by
      calc (2 * (N : ℝ) ^ (1 - α) + 34 * k * (N : ℝ) ^ α) / (c * ((N : ℝ) / 8))
          = (16 / c) * ((N : ℝ) ^ (1 - α) / (N : ℝ)) +
              (272 / c) * (k * ((N : ℝ) ^ α / (N : ℝ))) := by ring
        _ = (16 / c) * (1 / (N : ℝ) ^ α) + (272 / c) * (k / (N : ℝ) ^ (1 - α)) := by
            rw [hN1a_div, hNa_div]; ring
    have h3 : (16 / c) ≤ (272 / c) := div_le_div_of_nonneg_right (by norm_num) hc.le
    calc nonBlockedWaitProb π
        ≤ (16 / c) * (1 / (N : ℝ) ^ α) + (272 / c) * (k / (N : ℝ) ^ (1 - α)) :=
          (hnbp.trans h1).trans_eq h2
      _ ≤ (272 / c) * (1 / (N : ℝ) ^ α) + (272 / c) * (k / (N : ℝ) ^ (1 - α)) := by
          gcongr
      _ = (272 / c) * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by ring
  have hbp_le : blockingProb π ≤ 12 * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
    calc blockingProb π
        ≤ (34 / 3 : ℝ) * (k / (N : ℝ) ^ (1 - α)) :=
          subHW_blockingProb_le hsub hprob hroute₁ hroute₂
      _ ≤ 12 * (1 / (N : ℝ) ^ α + k / (N : ℝ) ^ (1 - α)) := by
          have h1' : 0 ≤ 1 / (N : ℝ) ^ α := by positivity
          have h2' : 0 ≤ k / (N : ℝ) ^ (1 - α) := by positivity
          nlinarith only [h1', h2']
  rw [waitingProb_eq_blockingProb_add_nonBlockedWaitProb (by have := hsub.hb; omega) π]
  linarith only [hbp_le, hnbp_le]

/-- Asymptotic `IsBigO` formulation of Theorem `\ref{thm:zerodelay}` (1)
(`arXiv:2509.23918v1`, Section 2) for sequences of Sub-Halfin–Whitt systems. -/
theorem thm_zerodelay_sub_isBigO {N b r N₁ N₂ : ℕ → ℕ} {lam α ε δ : ℕ → ℝ}
    {μ : (m : ℕ) → Fin (N m) → ℝ}
    {prob : (m : ℕ) → QueueState (N m) (b m) → Fin (N m) → ℝ}
    (hsub : ∀ m : ℕ, SubHWAssumptionsRepaired (N m) (b m) (r m) (N₁ m) (N₂ m)
      (lam m) (α m) (ε m) (δ m) (μ m))
    (hprob : ∀ m : ℕ, IsJFSQRouting (μ m) (prob m))
    (hroute₁ : ∀ m : ℕ, ∀ q : QueueState (N m) (b m),
      (∃ i : Fin (N m), i.val < N₁ m ∧ (q i : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin (N m) ↦ n.val < N₁ m ∧ (q n : ℕ) = 0),
        prob m q n = 1)
    (hroute₂ : ∀ m : ℕ, ∀ q : QueueState (N m) (b m),
      (∃ i : Fin (N m), i.val < N₂ m ∧ (q i : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin (N m) ↦ n.val < N₂ m ∧ (q n : ℕ) = 0),
        prob m q n = 1) :
    let k := fun m ↦ kSub (b m) (rateAt (Nat.le_of_lt (hsub m).hN) (μ m) (N₂ m)) (ε m)
    let π := fun m ↦ jfsqStationary (hsub m).hlam_pos (hsub m).hμ_pos (hprob m)
    let rate := fun m ↦ 1 / (N m : ℝ) ^ (α m) + k m / (N m : ℝ) ^ (1 - α m)
    (fun m ↦ expectedWaitingTime (lam m) (π m)) =O[atTop] rate ∧
      (∀ M : ℝ, (∀ᶠ m in atTop, μ m ⟨0, Nat.zero_lt_of_lt (hsub m).hN⟩ ≤ M) →
        (fun m ↦ waitingProb (π m)) =O[atTop] rate) ∧
      (∀ c : ℝ, 0 < c → (∀ᶠ m in atTop,
        c * expectedServiceTime (lam m) (π m) ≤ expectedCondWaitTime (lam m) (π m)) →
        (fun m ↦ waitingProb (π m)) =O[atTop] rate) := by
  intro k π rate
  have hrate_nn : ∀ m : ℕ, 0 ≤ rate m := fun m ↦ by
    have hN0 : 0 < N m := Nat.zero_lt_of_lt (hsub m).hN
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hN0
    have hμ_pos : 0 < rateAt (Nat.le_of_lt (hsub m).hN) (μ m) (N₂ m) :=
      rateAt_lt_pos _ (hsub m).hμ_pos (hsub m).hN₂_lt
    have hk_nn : 0 ≤ k m := (kSub_pos (hsub m).hb hμ_pos (hsub m).hε_pos).le
    dsimp only [rate]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨91, Eventually.of_forall fun m ↦ ?_⟩
    have hw_nn : 0 ≤ expectedWaitingTime (lam m) (π m) := by
      have hN0 : 0 < N m := Nat.zero_lt_of_lt (hsub m).hN
      have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hN0
      have hprob_π : IsProbabilityMeasure (π m) :=
        isProbabilityMeasure_jfsqStationary (hsub m).hlam_pos (hsub m).hμ_pos (hprob m)
      have hbp_lt : blockingProb (π m) < 1 :=
        blockingProb_lt_one hN0 (by have := (hsub m).hb; omega) (hsub m).hlam_pos
          (hsub m).hμ_pos (hprob m)
      have hw_sum : 0 ≤ waitingJobs (π m) := by
        rw [waitingJobs_def]
        exact Finset.sum_nonneg fun q _ ↦ mul_nonneg measureReal_nonneg (totalWaitingJobs_nonneg q)
      rw [expectedWaitingTime_def]
      exact div_nonneg hw_sum
        (mul_nonneg (mul_nonneg (hsub m).hlam_pos.le hN_pos.le) (sub_nonneg.mpr hbp_lt.le))
    rw [Real.norm_of_nonneg hw_nn, Real.norm_of_nonneg (hrate_nn m)]
    exact thm_zerodelay_sub_expectedWaitingTime (hsub m) (hprob m) (hroute₁ m) (hroute₂ m)
  · intro M hM
    rw [Asymptotics.isBigO_iff]
    refine ⟨57 * max M 1, ?_⟩
    filter_upwards [hM] with m hmM
    have hwp_nn : 0 ≤ waitingProb (π m) := by rw [waitingProb_def]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hwp_nn, Real.norm_of_nonneg (hrate_nn m)]
    have h1 := thm_zerodelay_sub_waitingProb (hsub m) (hprob m) (hroute₁ m) (hroute₂ m)
    have hM1 : μ m ⟨0, Nat.zero_lt_of_lt (hsub m).hN⟩ ≤ max M 1 :=
      hmM.trans (le_max_left _ _)
    have h2 : 57 * μ m ⟨0, Nat.zero_lt_of_lt (hsub m).hN⟩ * rate m ≤ 57 * max M 1 * rate m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 (by norm_num)) (hrate_nn m)
    exact h1.trans h2
  · intro c hc hcond
    rw [Asymptotics.isBigO_iff]
    refine ⟨12 + 272 / c, ?_⟩
    filter_upwards [hcond] with m hm_cond
    have hwp_nn : 0 ≤ waitingProb (π m) := by rw [waitingProb_def]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hwp_nn, Real.norm_of_nonneg (hrate_nn m)]
    exact thm_zerodelay_sub_waitingProb_of_condWaitTime_ge (hsub m) (hprob m)
      (hroute₁ m) (hroute₂ m) hc hm_cond

/-- Asymptotic zero-waiting convergence (`Tendsto ... (𝓝 0)`) in the Sub-Halfin–Whitt regime for
constant `α ∈ (0, 1/2)` and growing `N m → ∞`. -/
theorem thm_zerodelay_sub_tendsto {N b r N₁ N₂ : ℕ → ℕ} {lam ε δ : ℕ → ℝ} {α : ℝ}
    {μ : (m : ℕ) → Fin (N m) → ℝ}
    {prob : (m : ℕ) → QueueState (N m) (b m) → Fin (N m) → ℝ}
    (hsub : ∀ m : ℕ, SubHWAssumptionsRepaired (N m) (b m) (r m) (N₁ m) (N₂ m)
      (lam m) α (ε m) (δ m) (μ m))
    (hprob : ∀ m : ℕ, IsJFSQRouting (μ m) (prob m))
    (hroute₁ : ∀ m : ℕ, ∀ q : QueueState (N m) (b m),
      (∃ i : Fin (N m), i.val < N₁ m ∧ (q i : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin (N m) ↦ n.val < N₁ m ∧ (q n : ℕ) = 0),
        prob m q n = 1)
    (hroute₂ : ∀ m : ℕ, ∀ q : QueueState (N m) (b m),
      (∃ i : Fin (N m), i.val < N₂ m ∧ (q i : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin (N m) ↦ n.val < N₂ m ∧ (q n : ℕ) = 0),
        prob m q n = 1)
    (hN_tendsto : Tendsto N atTop atTop) :
    let π := fun m ↦ jfsqStationary (hsub m).hlam_pos (hsub m).hμ_pos (hprob m)
    Tendsto (fun m ↦ expectedWaitingTime (lam m) (π m)) atTop (nhds 0) ∧
      (∀ M : ℝ, (∀ᶠ m in atTop, μ m ⟨0, Nat.zero_lt_of_lt (hsub m).hN⟩ ≤ M) →
        Tendsto (fun m ↦ waitingProb (π m)) atTop (nhds 0)) ∧
      (∀ c : ℝ, 0 < c → (∀ᶠ m in atTop,
        c * expectedServiceTime (lam m) (π m) ≤ expectedCondWaitTime (lam m) (π m)) →
        Tendsto (fun m ↦ waitingProb (π m)) atTop (nhds 0)) := by
  intro π
  let k := fun m ↦ kSub (b m) (rateAt (Nat.le_of_lt (hsub m).hN) (μ m) (N₂ m)) (ε m)
  let rate := fun m ↦ 1 / (N m : ℝ) ^ α + k m / (N m : ℝ) ^ (1 - α)
  have hα_pos : 0 < α := (hsub 0).hα_pos
  have hN_real : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN_tendsto
  have hterm1 : Tendsto (fun m ↦ 1 / (N m : ℝ) ^ α) atTop (nhds 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-α)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hα_pos
    have hcomp := hpow.comp hN_real
    refine hcomp.congr fun m ↦ ?_
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hsub m).hN)
    simp only [Function.comp_apply, Real.rpow_neg hN_pos.le, one_div]
  have hterm2 : Tendsto (fun m ↦ k m / (N m : ℝ) ^ (1 - α)) atTop (nhds 0) := by
    have hlog_inf : Tendsto (fun x : ℝ ↦ Real.log x) atTop atTop := Real.tendsto_log_atTop
    have hlog_comp : Tendsto (fun m ↦ Real.log (N m : ℝ)) atTop atTop := hlog_inf.comp hN_real
    have hden_inf : Tendsto (fun m ↦ 4 * (2 * Real.log (N m : ℝ) ^ 2 + 3)) atTop atTop := by
      have hpoly : Tendsto (fun y : ℝ ↦ 4 * (2 * y ^ 2 + 3)) atTop atTop := by
        have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact Tendsto.const_mul_atTop (by norm_num)
          ((Tendsto.const_mul_atTop (by norm_num) hsq).atTop_add tendsto_const_nhds)
      exact hpoly.comp hlog_comp
    have hzero : Tendsto (fun m ↦ 1 / (4 * (2 * Real.log (N m : ℝ) ^ 2 + 3))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_inf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun m ↦ ?_)
      (fun m ↦ subHW_k_div_le (hsub m).toSubHWAssumptions)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hsub m).hN)
    have hμ_pos : 0 < rateAt (Nat.le_of_lt (hsub m).hN) (μ m) (N₂ m) :=
      rateAt_lt_pos _ (hsub m).hμ_pos (hsub m).hN₂_lt
    have hk_nn : 0 ≤ k m := (kSub_pos (hsub m).hb hμ_pos (hsub m).hε_pos).le
    positivity
  have hrate_zero : Tendsto rate atTop (nhds 0) := by
    simpa only [rate, add_zero] using hterm1.add hterm2
  obtain ⟨hO_w, hO_p1, hO_p2⟩ := thm_zerodelay_sub_isBigO hsub hprob hroute₁ hroute₂
  exact ⟨hO_w.trans_tendsto hrate_zero,
    fun M hM ↦ (hO_p1 M hM).trans_tendsto hrate_zero,
    fun c hc hcond ↦ (hO_p2 c hc hcond).trans_tendsto hrate_zero⟩

end SubHalfinWhittZeroDelay

end Papers.arxiv_2509_23918

end
