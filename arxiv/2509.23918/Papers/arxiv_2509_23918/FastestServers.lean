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

public import «Papers».arxiv_2509_23918.Metrics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-Probability Utilization of the Fastest Servers

Lyapunov drift tail bounds showing that under any Join-the-Fastest-Shortest-Queue (JFSQ) policy
routing arrivals to idle servers within the fastest prefixes `N₁(δ)` and `N₂` (including
deterministic lowest-index tie-breaking `jfsqPriorityProb` and strict-gap `jfsqUniformProb`),
almost all of the fastest `N₁(δ)` and `N₂` servers are busy at steady state (`arXiv:2509.23918v1`,
Section 3.1, Lemmas `\ref{lem:most n1}` and `\ref{lem:most n2}`, and `\eqref{eq: most}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

section FastestServers

/-- Number of idle servers (`q_n = 0`) among the first `K` servers (`n.val < K`). -/
def idlePrefixCount {N b : ℕ} (K : ℕ) (q : QueueState N b) : ℝ :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K),
    if (q n : ℕ) = 0 then (1 : ℝ) else 0

theorem idlePrefixCount_def {N b : ℕ} (K : ℕ) (q : QueueState N b) :
    idlePrefixCount K q =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K),
        if (q n : ℕ) = 0 then (1 : ℝ) else 0 := by
  dsimp only [idlePrefixCount]

theorem idlePrefixCount_nonneg {N b : ℕ} (K : ℕ) (q : QueueState N b) :
    0 ≤ idlePrefixCount K q := by
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs <;> norm_num

theorem idlePrefixCount_le_min {N b : ℕ} (K : ℕ) (q : QueueState N b) :
    idlePrefixCount K q ≤ (min K N : ℝ) := by
  dsimp only [idlePrefixCount]
  calc ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K),
        (if (q n : ℕ) = 0 then (1 : ℝ) else 0)
      ≤ ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K), (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        split_ifs <;> norm_num
    _ = ((Finset.univ.filter (fun n : Fin N ↦ n.val < K)).card : ℝ) := by simp
    _ = (min K N : ℝ) := by
        rw [Finset.card_filter]
        have hbi : (Finset.univ.filter (fun a : Fin N ↦ a.val < K)).card = min K N := by
          rw [← Finset.card_range (min K N)]
          refine Finset.card_bij (fun a _ ↦ a.val) (fun a ha ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr (Nat.lt_min.mpr ⟨ha, a.isLt⟩)
          · rw [Finset.mem_range, Nat.lt_min] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [Finset.card_filter] at hbi
        exact_mod_cast hbi

theorem idlePrefixCount_le_totalIdleServers {N b : ℕ} (K : ℕ) (q : QueueState N b) :
    idlePrefixCount K q ≤ totalIdleServers q := by
  dsimp only [idlePrefixCount, totalIdleServers]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ ?_
  split_ifs <;> norm_num

private lemma idlePrefixCount_addJob_le {N b : ℕ} (K : ℕ) (q : QueueState N b) (n : Fin N) :
    idlePrefixCount K (addJob q n) ≤ idlePrefixCount K q := by
  dsimp only [idlePrefixCount]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [addJob_apply_self]
    split_ifs with h1 h2
    · rw [Nat.min_eq_zero_iff] at h1
    · rw [Nat.min_eq_zero_iff] at h1; omega
    · norm_num
    · exact le_rfl
  · simp [addJob_apply_ne q hmn]

private lemma idlePrefixCount_addJob_of_zero {N b : ℕ} (hb : 1 ≤ b) (K : ℕ)
    (q : QueueState N b) {n : Fin N} (hnK : n.val < K) (hn0 : (q n : ℕ) = 0) :
    idlePrefixCount K (addJob q n) = idlePrefixCount K q - 1 := by
  classical
  dsimp only [idlePrefixCount]
  let S : Finset (Fin N) := Finset.univ.filter (fun m : Fin N ↦ m.val < K)
  have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hnK⟩
  rw [← Finset.add_sum_erase _ _ hnS, ← Finset.add_sum_erase _ _ hnS]
  have hself1 : (if ((addJob q n n : ℕ)) = 0 then (1 : ℝ) else 0) = 0 := by
    simp only [addJob_apply_self, hn0]
    split_ifs with h
    · omega
    · rfl
  have hself2 : (if (q n : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by simp [hn0]
  have hrest : ∑ m ∈ S.erase n, (if ((addJob q n m : ℕ)) = 0 then (1 : ℝ) else 0) =
      ∑ m ∈ S.erase n, (if (q m : ℕ) = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [addJob_apply_ne q (Finset.ne_of_mem_erase hm)]
  rw [hself1, hself2, hrest]
  ring

private lemma idlePrefixCount_subJob_diff {N b : ℕ} (K : ℕ) (q : QueueState N b) (n : Fin N) :
    idlePrefixCount K (subJob q n) - idlePrefixCount K q =
      if n.val < K ∧ (q n : ℕ) = 1 then (1 : ℝ) else 0 := by
  classical
  by_cases hnK : n.val < K
  · dsimp only [idlePrefixCount]
    let S : Finset (Fin N) := Finset.univ.filter (fun m : Fin N ↦ m.val < K)
    have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hnK⟩
    rw [← Finset.add_sum_erase _ _ hnS, ← Finset.add_sum_erase _ _ hnS]
    have hrest : ∑ m ∈ S.erase n, (if ((subJob q n m : ℕ)) = 0 then (1 : ℝ) else 0) =
        ∑ m ∈ S.erase n, (if (q m : ℕ) = 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [subJob_apply_ne q (Finset.ne_of_mem_erase hm)]
    rw [hrest]
    simp only [subJob_apply_self, hnK, true_and]
    by_cases hq1 : (q n : ℕ) = 1
    · simp [hq1]
    · by_cases hq0 : (q n : ℕ) = 0
      · simp [hq0]
      · have hge2 : 2 ≤ (q n : ℕ) := by omega
        have hsub0 : ¬ (q n : ℕ) - 1 = 0 := by omega
        simp [hq1, hq0, hsub0]
  · have hno : ¬ (n.val < K ∧ (q n : ℕ) = 1) := fun h ↦ hnK h.1
    simp only [hno, ↓reduceIte, sub_eq_zero]
    dsimp only [idlePrefixCount]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmK : m.val < K := (Finset.mem_filter.mp hm).2
    have hmn : m ≠ n := fun h ↦ hnK (h ▸ hmK)
    rw [subJob_apply_ne q hmn]

private lemma idlePrefixCount_step_le_one {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (K : ℕ) {q q' : QueueState N b} (hqq' : q ≠ q')
    (hpos : 0 < jfsqRateKernel lam μ prob q q') :
    |idlePrefixCount K q' - idlePrefixCount K q| ≤ 1 := by
  classical
  rw [jfsqRateKernel_apply_of_ne lam μ prob hqq'] at hpos
  by_cases hex_add : ∃ n : Fin N, q' = addJob q n
  · obtain ⟨n, rfl⟩ := hex_add
    have hle : idlePrefixCount K (addJob q n) ≤ idlePrefixCount K q :=
      idlePrefixCount_addJob_le K q n
    have hge : idlePrefixCount K q - 1 ≤ idlePrefixCount K (addJob q n) := by
      by_cases hnK : n.val < K
      · by_cases hn0 : (q n : ℕ) = 0
        · by_cases hb1 : 1 ≤ b
          · rw [idlePrefixCount_addJob_of_zero hb1 K q hnK hn0]
          · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb1
            have heq : addJob q n = q := (addJob_eq_self_iff q n).mpr (by omega)
            rw [heq]; linarith
        · dsimp only [idlePrefixCount]
          have hterm : ∀ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < K),
              (if (q m : ℕ) = 0 then (1 : ℝ) else 0) ≤
                if ((addJob q n m : ℕ)) = 0 then (1 : ℝ) else 0 := fun m _ ↦ by
            by_cases hmn : m = n
            · subst hmn
              simp only [addJob_apply_self]
              split_ifs with h
              · rw [Nat.min_eq_zero_iff] at h; omega
              · simp
            · simp [addJob_apply_ne q hmn]
          linarith [Finset.sum_le_sum hterm]
      · have heq : idlePrefixCount K (addJob q n) = idlePrefixCount K q := by
          dsimp only [idlePrefixCount]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmK : m.val < K := (Finset.mem_filter.mp hm).2
          have hmn : m ≠ n := fun h ↦ hnK (h ▸ hmK)
          rw [addJob_apply_ne q hmn]
        linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at hex_add
    have harr0 : (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by simp [hex_add n]
    rw [harr0, zero_add] at hpos
    have hex_sub : ∃ n : Fin N, q' = subJob q n := by
      by_contra hno; push Not at hno
      have hsub0 : (∑ n : Fin N, if q' = subJob q n then μ n else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by simp [hno n]
      linarith
    obtain ⟨n, rfl⟩ := hex_sub
    rw [idlePrefixCount_subJob_diff]
    split_ifs <;> norm_num

private lemma idlePrefixCount_upward_rate_le {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (hμ : ∀ n, 0 ≤ μ n) (hsum : ∑ n : Fin N, μ n ≤ (N : ℝ))
    (K : ℕ) (q : QueueState N b) (A : Finset (QueueState N b))
    (hA : ∀ q' ∈ A, idlePrefixCount K q < idlePrefixCount K q') :
    ∑ q' ∈ A, jfsqRateKernel lam μ prob q q' ≤ (N : ℝ) := by
  classical
  have hterm : ∀ q' ∈ A, jfsqRateKernel lam μ prob q q' ≤
      ∑ n : Fin N, if q' = subJob q n then μ n else 0 := fun q' hq' ↦ by
    have hlt := hA q' hq'
    have hne : q ≠ q' := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rw [jfsqRateKernel_apply_of_ne lam μ prob hne]
    have harr0 : (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with heq
      · subst heq
        linarith [idlePrefixCount_addJob_le K q n]
      · rfl
    rw [harr0, zero_add]
  calc ∑ q' ∈ A, jfsqRateKernel lam μ prob q q'
      ≤ ∑ q' ∈ A, ∑ n : Fin N, if q' = subJob q n then μ n else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ q' : QueueState N b, ∑ n : Fin N, if q' = subJob q n then μ n else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun q' ↦
          Finset.sum_nonneg fun n _ ↦ by split_ifs <;> [exact hμ n; exact le_rfl]
    _ = ∑ n : Fin N, ∑ q' : QueueState N b, if q' = subJob q n then μ n else 0 :=
        Finset.sum_comm
    _ = ∑ n : Fin N, μ n := by simp
    _ ≤ (N : ℝ) := hsum

private lemma jumpGenerator_idlePrefixCount_eq {N b : ℕ} (hb : 1 ≤ b) (lam : ℝ) (μ : Fin N → ℝ)
    (prob : QueueState N b → Fin N → ℝ) (K : ℕ) (q : QueueState N b) :
    ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob) (idlePrefixCount K) q =
      -(lam * (N : ℝ) * ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K ∧ (q n : ℕ) = 0),
          prob q n) +
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K ∧ (q n : ℕ) = 1), μ n := by
  classical
  rw [jumpGenerator_jfsqRateKernel_eq]
  congr 1
  · have harr : ∀ n : Fin N,
        lam * (N : ℝ) * prob q n *
            (idlePrefixCount K (addJob q n) - idlePrefixCount K q) =
          if n.val < K ∧ (q n : ℕ) = 0 then -(lam * (N : ℝ) * prob q n) else 0 := by
      intro n
      by_cases hnK : n.val < K
      · by_cases hn0 : (q n : ℕ) = 0
        · rw [idlePrefixCount_addJob_of_zero hb K q hnK hn0]
          simp [hnK, hn0]
        · have heq : idlePrefixCount K (addJob q n) = idlePrefixCount K q := by
            dsimp only [idlePrefixCount]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hmn : m = n
            · subst hmn
              simp only [addJob_apply_self]
              split_ifs with h
              · omega
              · rfl
            · simp [addJob_apply_ne q hmn]
          simp [heq, hn0]
      · have heq : idlePrefixCount K (addJob q n) = idlePrefixCount K q := by
          dsimp only [idlePrefixCount]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmK : m.val < K := (Finset.mem_filter.mp hm).2
          have hmn : m ≠ n := fun h ↦ hnK (h ▸ hmK)
          rw [addJob_apply_ne q hmn]
        simp [heq, hnK]
    simp_rw [harr, ← Finset.sum_filter, Finset.sum_neg_distrib, ← Finset.mul_sum]
  · simp_rw [idlePrefixCount_subJob_diff]
    have hdep : ∀ n : Fin N,
        μ n * (if n.val < K ∧ (q n : ℕ) = 1 then (1 : ℝ) else 0) =
          if n.val < K ∧ (q n : ℕ) = 1 then μ n else 0 := fun n ↦ by
      split_ifs <;> ring
    simp_rw [hdep, ← Finset.sum_filter]

private lemma one_div_one_add_le_exp_neg_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / (1 + x) ≤ Real.exp (-x / 2) := by
  have h1 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 1 + (-x / 2) ≤ Real.exp (-x / 2) := by
    linarith [Real.add_one_le_exp (-x / 2)]
  linarith

private lemma one_div_one_add_le_exp_neg_four_fifths_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    1 / (1 + x) ≤ Real.exp (-(4 / 5) * x) := by
  have hexp_le : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have h1 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (3 : ℝ) < (5 / 4 : ℝ) ^ 5 := by norm_num
    have hpow : (Real.exp (1 / 5 : ℝ)) ^ 5 = Real.exp (1 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hle : (Real.exp (1 / 5 : ℝ)) ^ 5 ≤ (5 / 4 : ℝ) ^ 5 := by
      rw [hpow]; exact (h1.trans h2).le
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hle
  have hconv : Real.exp ((4 / 5 : ℝ) * x) ≤ 1 + x := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 5 : ℝ))
      (show 0 ≤ 1 - 4 * x by linarith) (show 0 ≤ 4 * x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    calc Real.exp ((4 / 5 : ℝ) * x)
        = Real.exp (4 * x * (1 / 5 : ℝ)) := by ring_nf
      _ ≤ (1 - 4 * x) + 4 * x * Real.exp (1 / 5 : ℝ) := h
      _ ≤ (1 - 4 * x) + 4 * x * (5 / 4 : ℝ) := by gcongr
      _ = 1 + x := by ring
  rw [div_le_iff₀ (by linarith), show -(4 / 5 : ℝ) * x = -((4 / 5 : ℝ) * x) by ring, Real.exp_neg]
  calc (1 : ℝ) = (Real.exp ((4 / 5 : ℝ) * x))⁻¹ * Real.exp ((4 / 5 : ℝ) * x) := by
        rw [inv_mul_cancel₀ (Real.exp_ne_zero _)]
    _ ≤ (Real.exp ((4 / 5 : ℝ) * x))⁻¹ * (1 + x) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)

private lemma one_div_one_add_le_exp_neg_log_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / (1 + x) ≤ Real.exp (-Real.log 2 * x) := by
  have hconv : Real.exp (Real.log 2 * x) ≤ 1 + x := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (show 0 ≤ 1 - x by linarith) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    calc Real.exp (Real.log 2 * x)
        = Real.exp (x * Real.log 2) := by ring_nf
      _ ≤ (1 - x) + x * 2 := h
      _ = 1 + x := by ring
  rw [div_le_iff₀ (by linarith), show -Real.log 2 * x = -(Real.log 2 * x) by ring, Real.exp_neg]
  calc (1 : ℝ) = (Real.exp (Real.log 2 * x))⁻¹ * Real.exp (Real.log 2 * x) := by
        rw [inv_mul_cancel₀ (Real.exp_ne_zero _)]
    _ ≤ (Real.exp (Real.log 2 * x))⁻¹ * (1 + x) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)

/-! ### 1. Lemma `lem:most n1` (fastest `N₁(δ)` servers) -/

/-- Discretized (`⌈4 log² N⌉`) version of Lemma `\ref{lem:most n1}` (`arXiv:2509.23918v1`,
Section 3.1): under any JFSQ routing policy that routes to an idle server among the first `N₁`
whenever one is idle, the stationary probability that
`idlePrefixCount N₁ Q ≥ 1 + 2 ⌈4 log² N⌉` is at most `exp(-δ log² N)`. -/
theorem lem_most_n1_ceil {N b N₁ : ℕ} (hN : 1 < N) (hb : 1 ≤ b)
    {lam α δ : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hlam : 0 < lam) (hlam_eq : lam = 1 - (N : ℝ) ^ (-α))
    (hμ_pos : ∀ n, 0 < μ n) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hδ_lower : 2 / (N : ℝ) ^ α ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (hN₁_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁), μ n = (1 - δ) * (N : ℝ))
    (hprob : IsJFSQRouting μ prob)
    (hroute : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1) :
    (jfsqStationary hlam hμ_pos hprob).real
        {q : QueueState N b | 1 + 2 * (⌈4 * Real.log (N : ℝ) ^ 2⌉₊ : ℝ) ≤ idlePrefixCount N₁ q} ≤
      Real.exp (-δ * Real.log (N : ℝ) ^ 2) := by
  let π := jfsqStationary hlam hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ_pos hprob
  have hinv := isJumpInvariant_jfsqStationary hlam hμ_pos hprob
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hN)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos (by norm_num) hNpow_pos) hδ_lower
  have hγ_pos : 0 < δ * (N : ℝ) / 2 := by positivity
  have hdrift : ∀ q : QueueState N b, 1 ≤ idlePrefixCount N₁ q →
      ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob) (idlePrefixCount N₁) q ≤
        -(δ * (N : ℝ) / 2) := by
    intro q hq1
    have hex_idle : ∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0 := by
      by_contra hno; push Not at hno
      have h0 : idlePrefixCount N₁ q = 0 := Finset.sum_eq_zero fun m hm ↦ by
        have hmK : m.val < N₁ := (Finset.mem_filter.mp hm).2
        simp [hno m hmK]
      linarith
    rw [jumpGenerator_idlePrefixCount_eq hb, hroute q hex_idle, mul_one]
    have hdep_le : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 1), μ n ≤
        (1 - δ) * (N : ℝ) := by
      rw [← hN₁_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ (hμ_pos m).le)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hm.1
    have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
      rw [hlam_eq, sub_mul, one_mul]
      congr 1
      calc (N : ℝ) ^ (-α) * (N : ℝ) = (N : ℝ) ^ (-α) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (-α + 1) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (1 - α) := by ring_nf
    have hNpow_le : (N : ℝ) ^ (1 - α) ≤ (δ / 2) * (N : ℝ) := by
      have h1 : (N : ℝ) ^ (-α) ≤ δ / 2 := by
        rw [Real.rpow_neg hN_pos.le, inv_eq_one_div]
        calc 1 / (N : ℝ) ^ α = (2 / (N : ℝ) ^ α) / 2 := by ring
          _ ≤ δ / 2 := by linarith
      calc (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (-α + 1) := by ring_nf
        _ = (N : ℝ) ^ (-α) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hN_pos _ _
        _ = (N : ℝ) ^ (-α) * (N : ℝ) := by rw [Real.rpow_one]
        _ ≤ (δ / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hN_pos.le
    linarith
  let k : ℕ := ⌈4 * Real.log (N : ℝ) ^ 2⌉₊
  have htail := lyapunovDriftTailBound_univ
    (hasNonnegOffDiag_jfsqRateKernel hlam.le (fun n ↦ (hμ_pos n).le) hprob.nonneg)
    hinv hγ_pos zero_le_one hN_pos.le
    (fun _ _ hxy hpos ↦ idlePrefixCount_step_le_one N₁ hxy hpos)
    (fun q A _ hA ↦ idlePrefixCount_upward_rate_le (fun n ↦ (hμ_pos n).le) hμ_sum.le N₁ q A hA)
    hdrift k
  have hset_eq : {s : QueueState N b | 1 + 2 * (k : ℝ) ≤ idlePrefixCount N₁ s} =
      {s : QueueState N b | 1 + 2 * 1 * (k : ℝ) ≤ idlePrefixCount N₁ s} := by
    ext s; simp [k]
  rw [hset_eq]
  refine htail.trans ?_
  have hratio : (N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2) ≤ Real.exp (-(δ / 4)) := by
    have heq : (N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2) = 1 / (1 + δ / 2) := by
      field_simp [hN_pos.ne']
    rw [heq]
    have h1 := one_div_one_add_le_exp_neg_half (x := δ / 2) (by linarith) (by linarith)
    have h2 : -(δ / 2) / 2 = -(δ / 4) := by ring
    rwa [h2] at h1
  calc ((N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2)) ^ k
      ≤ (Real.exp (-(δ / 4))) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ = Real.exp (-(δ / 4) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-δ * Real.log (N : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hk_ge : 4 * Real.log (N : ℝ) ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
        nlinarith

/-- Real-threshold form of Lemma `\ref{lem:most n1}` (`arXiv:2509.23918v1`, Section 3.1):
`ℙ(idlePrefixCount N₁ Q ≤ 1 + 8 log² N) ≥ 1 - exp(-δ log² N)`. -/
theorem lem_most_n1 {N b N₁ : ℕ} (hN : 1 < N) (hb : 1 ≤ b)
    {lam α δ : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hlam : 0 < lam) (hlam_eq : lam = 1 - (N : ℝ) ^ (-α))
    (hμ_pos : ∀ n, 0 < μ n) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hδ_lower : 2 / (N : ℝ) ^ α ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (hN₁_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁), μ n = (1 - δ) * (N : ℝ))
    (hprob : IsJFSQRouting μ prob)
    (hroute : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1) :
    1 - Real.exp (-δ * Real.log (N : ℝ) ^ 2) ≤
      (jfsqStationary hlam hμ_pos hprob).real
        {q : QueueState N b | idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2} := by
  let π := jfsqStationary hlam hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ_pos hprob
  by_cases hN3 : 3 ≤ N
  · have hinv := isJumpInvariant_jfsqStationary hlam hμ_pos hprob
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hN)
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
    have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos (by norm_num) hNpow_pos) hδ_lower
    have hγ_pos : 0 < δ * (N : ℝ) / 2 := by positivity
    have hdrift : ∀ q : QueueState N b, 1 ≤ idlePrefixCount N₁ q →
        ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob) (idlePrefixCount N₁) q ≤
          -(δ * (N : ℝ) / 2) := by
      intro q hq1
      have hex_idle : ∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0 := by
        by_contra hno; push Not at hno
        have h0 : idlePrefixCount N₁ q = 0 := Finset.sum_eq_zero fun m hm ↦ by
          have hmK : m.val < N₁ := (Finset.mem_filter.mp hm).2
          simp [hno m hmK]
        linarith
      rw [jumpGenerator_idlePrefixCount_eq hb, hroute q hex_idle, mul_one]
      have hdep_le : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 1), μ n ≤
          (1 - δ) * (N : ℝ) := by
        rw [← hN₁_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ (hμ_pos m).le)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.1
      have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
        rw [hlam_eq, sub_mul, one_mul]
        congr 1
        calc (N : ℝ) ^ (-α) * (N : ℝ) = (N : ℝ) ^ (-α) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (-α + 1) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (1 - α) := by ring_nf
      have hNpow_le : (N : ℝ) ^ (1 - α) ≤ (δ / 2) * (N : ℝ) := by
        have h1 : (N : ℝ) ^ (-α) ≤ δ / 2 := by
          rw [Real.rpow_neg hN_pos.le, inv_eq_one_div]
          calc 1 / (N : ℝ) ^ α = (2 / (N : ℝ) ^ α) / 2 := by ring
            _ ≤ δ / 2 := by linarith
        calc (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (-α + 1) := by ring_nf
          _ = (N : ℝ) ^ (-α) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hN_pos _ _
          _ = (N : ℝ) ^ (-α) * (N : ℝ) := by rw [Real.rpow_one]
          _ ≤ (δ / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hN_pos.le
      linarith
    have htail := lyapunovDriftTailBound_real
      (hasNonnegOffDiag_jfsqRateKernel hlam.le (fun n ↦ (hμ_pos n).le) hprob.nonneg)
      hinv hγ_pos le_rfl zero_le_one hN_pos.le
      (fun _ _ hxy hpos ↦ idlePrefixCount_step_le_one N₁ hxy hpos)
      (fun q A _ hA ↦ idlePrefixCount_upward_rate_le (fun n ↦ (hμ_pos n).le) hμ_sum.le N₁ q A hA)
      (fun q _ hq1 ↦ hdrift q hq1)
      (fun q hq _ ↦ False.elim (hq (Set.mem_univ q)))
      (r := 4 * Real.log (N : ℝ) ^ 2) (by positivity)
    simp only [Set.compl_univ, measureReal_empty, mul_zero, add_zero] at htail
    have hcompl_eq : ({q : QueueState N b | idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ =
        {q : QueueState N b | 1 + 2 * 1 * (4 * Real.log (N : ℝ) ^ 2) < idlePrefixCount N₁ q} := by
      ext q; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      constructor <;> intro h <;> linarith
    have hsub : ({q : QueueState N b | idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ ⊆
        {q : QueueState N b | 1 + 2 * 1 * (4 * Real.log (N : ℝ) ^ 2) ≤ idlePrefixCount N₁ q} := by
      rw [hcompl_eq]
      intro q hq
      simp only [Set.mem_ofPred_eq] at hq ⊢
      exact le_of_lt hq
    have hratio : (N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2) ≤ Real.exp (-(2 / 5 : ℝ) * δ) := by
      have heq : (N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2) = 1 / (1 + δ / 2) := by
        field_simp [hN_pos.ne']
      rw [heq]
      have h1 := one_div_one_add_le_exp_neg_four_fifths_mul (x := δ / 2)
        (by linarith) (by linarith)
      have h2 : -(4 / 5 : ℝ) * (δ / 2) = -(2 / 5 : ℝ) * δ := by ring
      rwa [h2] at h1
    have hexp1 : Real.exp (1 : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (3 : ℝ)))
        (by exact_mod_cast hN3)
    have hlog_gt1 : 1 < Real.log (N : ℝ) := (Real.lt_log_iff_exp_lt hN_pos).mpr hexp1
    let k : ℕ := ⌊4 * Real.log (N : ℝ) ^ 2⌋₊
    have hk_gt : 4 * Real.log (N : ℝ) ^ 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hpow_le : ((N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2)) ^ k ≤
        Real.exp (-δ * Real.log (N : ℝ) ^ 2) := by
      have hlog_sq : 1 < Real.log (N : ℝ) ^ 2 := by nlinarith
      have hk_exp : Real.log (N : ℝ) ^ 2 ≤ (2 / 5 : ℝ) * (k : ℝ) := by nlinarith
      calc ((N : ℝ) * 1 / ((N : ℝ) * 1 + δ * (N : ℝ) / 2)) ^ k
          ≤ (Real.exp (-(2 / 5 : ℝ) * δ)) ^ k := pow_le_pow_left₀ (by positivity) hratio k
        _ = Real.exp (-(2 / 5 : ℝ) * δ * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-δ * Real.log (N : ℝ) ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hk_exp hδ_pos.le
            linarith
    have hcompl_le : π.real ({q : QueueState N b |
        idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ ≤
        Real.exp (-δ * Real.log (N : ℝ) ^ 2) :=
      (measureReal_mono hsub).trans (htail.trans hpow_le)
    have hcompl_eq_sub : π.real ({q : QueueState N b |
        idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ =
        1 - π.real {q : QueueState N b |
          idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2} := by
      conv_lhs => rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
        ← Measure.real_def]
    rw [hcompl_eq_sub] at hcompl_le
    linarith
  · have hN2 : N = 2 := by omega
    subst hN2
    have hlog2 : (69 / 100 : ℝ) < Real.log (2 : ℝ) := lt_trans (by norm_num) Real.log_two_gt_d9
    have huniv : {q : QueueState 2 b |
        idlePrefixCount N₁ q ≤ 1 + 8 * Real.log ((2 : ℕ) : ℝ) ^ 2} = Set.univ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmin : (min N₁ 2 : ℝ) ≤ 2 := by exact_mod_cast Nat.min_le_right N₁ 2
      have hle : idlePrefixCount N₁ q ≤ 2 := (idlePrefixCount_le_min N₁ q).trans hmin
      push_cast
      nlinarith
    rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    linarith [Real.exp_pos (-δ * Real.log ((2 : ℕ) : ℝ) ^ 2)]

/-! ### 2. Lemma `lem:most n2` (fastest `N₂` servers) and event `ℰ₀` -/

/-- Discretized (`⌈2 √N log N⌉`) version of Lemma `\ref{lem:most n2}` (`arXiv:2509.23918v1`,
Section 3.1): under any JFSQ routing policy that routes to an idle server among the first `N₂`
whenever one is idle, the stationary probability that
`idlePrefixCount N₂ Q ≥ √N log N + 2 ⌈2 √N log N⌉` is at most `exp(-ε log² N)`. -/
theorem lem_most_n2_ceil {N b N₂ : ℕ} (hN : 1 < N) (hb : 1 ≤ b)
    {lam ε μ_N2 : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hlam : 0 < lam)
    (hμ_pos : ∀ n, 0 < μ n)
    (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ))
    (hμ_N2_lower : ∀ n : Fin N, n.val < N₂ → μ_N2 ≤ μ n)
    (hμ_N2_pos : 0 < μ_N2) (hε_le_N2 : ε ≤ μ_N2)
    (hμ_N2_upper : μ_N2 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ))
    (hprob : IsJFSQRouting μ prob)
    (hroute : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    (jfsqStationary hlam hμ_pos hprob).real
        {q : QueueState N b |
          Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
            2 * (⌈2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)⌉₊ : ℝ) ≤
          idlePrefixCount N₂ q} ≤
      Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
  let π := jfsqStationary hlam hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ_pos hprob
  have hinv := isJumpInvariant_jfsqStationary hlam hμ_pos hprob
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hN)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hB_pos : 0 < Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_pos hsqrt_pos hlog_pos
  have hγ_pos : 0 < μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by positivity
  have hdrift : ∀ q : QueueState N b,
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ idlePrefixCount N₂ q →
      ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob) (idlePrefixCount N₂) q ≤
        -(μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
    intro q hqB
    have hq_pos : 0 < idlePrefixCount N₂ q := lt_of_lt_of_le hB_pos hqB
    have hex_idle : ∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0 := by
      by_contra hno; push Not at hno
      have h0 : idlePrefixCount N₂ q = 0 := Finset.sum_eq_zero fun m hm ↦ by
        have hmK : m.val < N₂ := (Finset.mem_filter.mp hm).2
        simp [hno m hmK]
      linarith
    rw [jumpGenerator_idlePrefixCount_eq hb, hroute q hex_idle, mul_one]
    have hdep_le : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 1), μ n ≤
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ 1 ≤ (q n : ℕ)), μ n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ (hμ_pos m).le)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact ⟨hm.1, by omega⟩
    have hsplit : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ 1 ≤ (q n : ℕ)), μ n) +
        (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), μ n) =
        lam * (N : ℝ) := by
      rw [← hN₂_sum]
      have hpart : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
          (if 1 ≤ (q n : ℕ) then μ n else 0) + (if (q n : ℕ) = 0 then μ n else 0) = μ n := by
        intro n _
        by_cases h0 : (q n : ℕ) = 0
        · simp [h0]
        · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr h0
          simp [h0, h1]
      have hs1 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ 1 ≤ (q n : ℕ)), μ n =
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if 1 ≤ (q n : ℕ) then μ n else 0 := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      have hs0 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), μ n =
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if (q n : ℕ) = 0 then μ n else 0 := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      rw [hs1, hs0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n hn ↦ hpart n hn
    have hlow_idle : μ_N2 * idlePrefixCount N₂ q ≤
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), μ n := by
      dsimp only [idlePrefixCount]
      rw [Finset.mul_sum]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      by_cases hnK : n.val < N₂
      · by_cases hn0 : (q n : ℕ) = 0
        · simp [hnK, hn0, hμ_N2_lower n hnK]
        · simp [hnK, hn0]
      · simp [hnK]
    have hmul_B : μ_N2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ μ_N2 * idlePrefixCount N₂ q :=
      mul_le_mul_of_nonneg_left hqB hμ_N2_pos.le
    linarith
  let k : ℕ := ⌈2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)⌉₊
  have htail := lyapunovDriftTailBound_univ
    (hasNonnegOffDiag_jfsqRateKernel hlam.le (fun n ↦ (hμ_pos n).le) hprob.nonneg)
    hinv hγ_pos zero_le_one hN_pos.le
    (fun _ _ hxy hpos ↦ idlePrefixCount_step_le_one N₂ hxy hpos)
    (fun q A _ hA ↦ idlePrefixCount_upward_rate_le (fun n ↦ (hμ_pos n).le) hμ_sum.le N₂ q A hA)
    hdrift k
  have hset_eq : {s : QueueState N b |
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 2 * (k : ℝ) ≤ idlePrefixCount N₂ s} =
      {s : QueueState N b |
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 2 * 1 * (k : ℝ) ≤ idlePrefixCount N₂ s} := by
    ext s; simp [k]
  rw [hset_eq]
  refine htail.trans ?_
  let x : ℝ := μ_N2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one hsqrt_pos]
    have h1 := (le_div_iff₀ hlog_pos).mp hμ_N2_upper
    linarith
  have hratio : (N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
      Real.exp (-(x / 2)) := by
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have heq : (N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) =
        1 / (1 + x) := by
      dsimp only [x]
      calc (N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
          = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) /
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) +
                μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
            rw [hsq, mul_one]
        _ = 1 / (1 + μ_N2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
            field_simp [hsqrt_pos.ne']
    rw [heq]
    have h1 := one_div_one_add_le_exp_neg_half hx0 hx1
    have h2 : -x / 2 = -(x / 2) := by ring
    rwa [h2] at h1
  calc ((N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) ^ k
      ≤ (Real.exp (-(x / 2))) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ = Real.exp (-(x / 2) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hk_ge : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have h1 : μ_N2 * Real.log (N : ℝ) ^ 2 ≤ (x / 2) * (k : ℝ) := by
          have hmul : (x / 2) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ (x / 2) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_ge (by positivity)
          have hid : (x / 2) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) =
              μ_N2 * Real.log (N : ℝ) ^ 2 := by
            dsimp only [x]
            field_simp [hsqrt_pos.ne']
          linarith
        have h2 : ε * Real.log (N : ℝ) ^ 2 ≤ μ_N2 * Real.log (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hε_le_N2 (sq_nonneg _)
        linarith

/-- Real-threshold form of Lemma `\ref{lem:most n2}` (`arXiv:2509.23918v1`, Section 3.1):
`ℙ(idlePrefixCount N₂ Q ≤ 5 √N log N) ≥ 1 - exp(-ε log² N)`. -/
theorem lem_most_n2 {N b N₂ : ℕ} (hN : 1 < N) (hb : 1 ≤ b)
    {lam ε μ_N2 : ℝ} {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hlam : 0 < lam)
    (hμ_pos : ∀ n, 0 < μ n)
    (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ))
    (hμ_N2_lower : ∀ n : Fin N, n.val < N₂ → μ_N2 ≤ μ n)
    (hμ_N2_pos : 0 < μ_N2) (hε_le_N2 : ε ≤ μ_N2)
    (hμ_N2_upper : μ_N2 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ))
    (hprob : IsJFSQRouting μ prob)
    (hroute : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    1 - Real.exp (-ε * Real.log (N : ℝ) ^ 2) ≤
      (jfsqStationary hlam hμ_pos hprob).real
        {q : QueueState N b | idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)} := by
  let π := jfsqStationary hlam hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_jfsqStationary hlam hμ_pos hprob
  by_cases hN4 : 4 ≤ N
  · have hinv := isJumpInvariant_jfsqStationary hlam hμ_pos hprob
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hN)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hB_pos : 0 < Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_pos hsqrt_pos hlog_pos
    have hγ_pos : 0 < μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by positivity
    have hdrift : ∀ q : QueueState N b,
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ idlePrefixCount N₂ q →
        ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob) (idlePrefixCount N₂) q ≤
          -(μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
      intro q hqB
      have hq_pos : 0 < idlePrefixCount N₂ q := lt_of_lt_of_le hB_pos hqB
      have hex_idle : ∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0 := by
        by_contra hno; push Not at hno
        have h0 : idlePrefixCount N₂ q = 0 := Finset.sum_eq_zero fun m hm ↦ by
          have hmK : m.val < N₂ := (Finset.mem_filter.mp hm).2
          simp [hno m hmK]
        linarith
      rw [jumpGenerator_idlePrefixCount_eq hb, hroute q hex_idle, mul_one]
      have hdep_le : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 1), μ n ≤
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ 1 ≤ (q n : ℕ)), μ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ (hμ_pos m).le)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact ⟨hm.1, by omega⟩
      have hsplit : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ 1 ≤ (q n : ℕ)), μ n) +
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), μ n) =
          lam * (N : ℝ) := by
        rw [← hN₂_sum]
        have hpart : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            (if 1 ≤ (q n : ℕ) then μ n else 0) + (if (q n : ℕ) = 0 then μ n else 0) = μ n := by
          intro n _
          by_cases h0 : (q n : ℕ) = 0
          · simp [h0]
          · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr h0
            simp [h0, h1]
        have hs1 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ 1 ≤ (q n : ℕ)), μ n =
            ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
              if 1 ≤ (q n : ℕ) then μ n else 0 := by
          rw [← Finset.sum_filter, Finset.filter_filter]
        have hs0 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), μ n =
            ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
              if (q n : ℕ) = 0 then μ n else 0 := by
          rw [← Finset.sum_filter, Finset.filter_filter]
        rw [hs1, hs0, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n hn ↦ hpart n hn
      have hlow_idle : μ_N2 * idlePrefixCount N₂ q ≤
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), μ n := by
        dsimp only [idlePrefixCount]
        rw [Finset.mul_sum]
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases hnK : n.val < N₂
        · by_cases hn0 : (q n : ℕ) = 0
          · simp [hnK, hn0, hμ_N2_lower n hnK]
          · simp [hnK, hn0]
        · simp [hnK]
      have hmul_B : μ_N2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ μ_N2 * idlePrefixCount N₂ q :=
        mul_le_mul_of_nonneg_left hqB hμ_N2_pos.le
      linarith
    have htail := lyapunovDriftTailBound_real
      (hasNonnegOffDiag_jfsqRateKernel hlam.le (fun n ↦ (hμ_pos n).le) hprob.nonneg)
      hinv hγ_pos le_rfl zero_le_one hN_pos.le
      (fun _ _ hxy hpos ↦ idlePrefixCount_step_le_one N₂ hxy hpos)
      (fun q A _ hA ↦ idlePrefixCount_upward_rate_le (fun n ↦ (hμ_pos n).le) hμ_sum.le N₂ q A hA)
      (fun q _ hqB ↦ hdrift q hqB)
      (fun q hq _ ↦ False.elim (hq (Set.mem_univ q)))
      (r := 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) (by positivity)
    simp only [Set.compl_univ, measureReal_empty, mul_zero, add_zero] at htail
    have hsub : ({q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ⊆
        {q : QueueState N b |
          Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
            2 * 1 * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ idlePrefixCount N₂ q} := by
      intro q hq
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hq ⊢
      linarith
    let x : ℝ := μ_N2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      dsimp only [x]
      rw [div_le_one hsqrt_pos]
      have h1 := (le_div_iff₀ hlog_pos).mp hμ_N2_upper
      linarith
    have hratio : (N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
        Real.exp (-Real.log 2 * x) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have heq : (N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) =
          1 / (1 + x) := by
        dsimp only [x]
        calc (N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
            = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) /
                (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) +
                  μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
              rw [hsq, mul_one]
          _ = 1 / (1 + μ_N2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
              field_simp [hsqrt_pos.ne']
      rw [heq]
      exact one_div_one_add_le_exp_neg_log_two_mul hx0 hx1
    let k : ℕ := ⌊2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)⌋₊
    have hk_gt : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hsqrt_ge2 : 2 ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 2 ^ 2 ≤ N by omega))
    have hlog_ge2 : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h4le : ((2 : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hN4
      have hlog4 := Real.log_le_log (by norm_num) h4le
      rw [Real.log_pow] at hlog4
      simpa using hlog4
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hprod_ge : 4 * Real.log 2 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    have hkey : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.log 2 * (k : ℝ) := by
      have h1 : Real.log 2 < (2 * Real.log 2 - 1) * (4 * Real.log 2) := by nlinarith
      have h2 : (2 * Real.log 2 - 1) * (4 * Real.log 2) ≤
          (2 * Real.log 2 - 1) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge (by linarith)
      have h3 :
          Real.log 2 * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) - 1) ≤ Real.log 2 * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_gt.le hlog2_pos.le
      linarith
    have hpow_le : ((N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) ^ k ≤
        Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
      have hmul_x : x * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ x * (Real.log 2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey hx0
      have hid : x * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) = μ_N2 * Real.log (N : ℝ) ^ 2 := by
        dsimp only [x]
        field_simp [hsqrt_pos.ne']
      have hε_mul : ε * Real.log (N : ℝ) ^ 2 ≤ μ_N2 * Real.log (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hε_le_N2 (sq_nonneg _)
      calc ((N : ℝ) * 1 / ((N : ℝ) * 1 + μ_N2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) ^ k
          ≤ (Real.exp (-Real.log 2 * x)) ^ k := pow_le_pow_left₀ (by positivity) hratio k
        _ = Real.exp (-(x * (Real.log 2 * (k : ℝ)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-ε * Real.log (N : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by linarith)
    have hcompl_le : π.real ({q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ≤
        Real.exp (-ε * Real.log (N : ℝ) ^ 2) :=
      (measureReal_mono hsub).trans (htail.trans hpow_le)
    have hcompl_eq_sub : π.real ({q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ =
        1 - π.real {q : QueueState N b |
          idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)} := by
      conv_lhs => rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
        ← Measure.real_def]
    rw [hcompl_eq_sub] at hcompl_le
    linarith
  · have hN_small : (N : ℝ) ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hN23 : N = 2 ∨ N = 3 := by omega
      rcases hN23 with rfl | rfl
      · have hsqrt : 1 < Real.sqrt (2 : ℝ) :=
          Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
        have hlog2 : (69 / 100 : ℝ) < Real.log (2 : ℝ) :=
          lt_trans (by norm_num) Real.log_two_gt_d9
        push_cast
        nlinarith
      · have hsqrt : 1 < Real.sqrt (3 : ℝ) :=
          Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)
        have hexp1 : Real.exp (1 : ℝ) < (3 : ℝ) :=
          lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlog3 : 1 < Real.log (3 : ℝ) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
        push_cast
        nlinarith
    have huniv : {q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)} = Set.univ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmin : (min N₂ N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.min_le_right N₂ N
      exact ((idlePrefixCount_le_min N₂ q).trans hmin).trans hN_small
    rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    linarith [Real.exp_pos (-ε * Real.log (N : ℝ) ^ 2)]

/-- High-probability event `ℰ₀` (`\eqref{eq: most}` in `arXiv:2509.23918v1`): at most
`1 + 8 log² N` of the fastest `N₁` servers and at most `5 √N log N` of the fastest `N₂` servers
are idle. -/
def mostBusyEvent (N b N₁ N₂ : ℕ) : Set (QueueState N b) :=
  {q : QueueState N b |
    idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2 ∧
      idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)}

theorem mem_mostBusyEvent_iff (N b N₁ N₂ : ℕ) (q : QueueState N b) :
    q ∈ mostBusyEvent N b N₁ N₂ ↔
      idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2 ∧
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  simp only [mostBusyEvent, Set.mem_ofPred_eq]

/-- Under `SubHWAssumptionsRepaired` and any valid JFSQ routing `prob` satisfying prefix-idle
routing at `N₁` and `N₂`, `ℙ(ℰ₀ᶜ) ≤ exp(-δ log² N) + exp(-ε log² N)`. -/
theorem prob_mostBusyEvent_compl_le_of_subHW {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    (jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob).real (mostBusyEvent N b N₁ N₂)ᶜ ≤
      Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlam_pos : 0 < lam := hsub.hlam_pos
  let π := jfsqStationary hlam_pos hsub.hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam_pos hsub.hμ_pos hprob
  have h1 := lem_most_n1 hsub.hN (by have := hsub.hb; omega) hlam_pos hsub.hlam
    hsub.hμ_pos hsub.hμ_sum hsub.hδ_lower hsub.hδ_le hsub.hN₁_sum hprob hroute₁
  have hN₂_lt : N₂ < N := hsub.hN₂_lt
  let μ_N2 : ℝ := rateAt (Nat.le_of_lt hsub.hN) μ N₂
  have hμ_N2_eq : μ_N2 = μ ⟨N₂, hN₂_lt⟩ := rateAt_of_lt _ μ hN₂_lt
  have hcompl1 : π.real ({q : QueueState N b |
      idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ ≤
      Real.exp (-δ * Real.log (N : ℝ) ^ 2) := by
    conv_lhs => rw [Measure.real_def]
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
      ← Measure.real_def]
    linarith
  have hcompl2 : π.real ({q : QueueState N b |
      idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ≤
      Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
    by_cases hN₂_small : (N₂ : ℝ) ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
    · have huniv : {q : QueueState N b |
          idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)} = Set.univ := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hmin_le : (min N₂ N : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast Nat.min_le_left N₂ N
        exact ((idlePrefixCount_le_min N₂ q).trans hmin_le).trans hN₂_small
      rw [huniv, Set.compl_univ, measureReal_empty]
      positivity
    · push Not at hN₂_small
      have hlam_le_one : lam ≤ 1 := by
        have hpos : (0 : ℝ) < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
        linarith [hsub.hlam]
      have hcard_N₂ : (Finset.univ.filter (fun n : Fin N ↦ n.val < N₂)).card = N₂ := by
        have hbij : Finset.univ.filter (fun n : Fin N ↦ n.val < N₂) =
            (Finset.range N₂).attachFin (fun m hm ↦ lt_trans (Finset.mem_range.mp hm) hN₂_lt) := by
          ext n; simp
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      have hN₂_prod_le : (N₂ : ℝ) * μ_N2 ≤ (N : ℝ) := by
        calc (N₂ : ℝ) * μ_N2
            = ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ_N2 := by
              rw [Finset.sum_const, hcard_N₂, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [hμ_N2_eq]
              exact hsub.hanti (show (⟨n.val, n.isLt⟩ : Fin N) ≤ ⟨N₂, hN₂_lt⟩ by
                change n.val ≤ N₂; exact Nat.le_of_lt (Finset.mem_filter.mp hn).2)
          _ = lam * (N : ℝ) := hsub.hN₂_sum
          _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hlam_le_one hN_pos.le
          _ = (N : ℝ) := one_mul _
      have hμ_N2_upper : μ_N2 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
        have hμ_N2_pos : 0 < μ_N2 := by rw [hμ_N2_eq]; exact hsub.hμ_pos _
        rw [le_div_iff₀ hlog_pos]
        have h1 : 5 * (Real.sqrt (N : ℝ) * (μ_N2 * Real.log (N : ℝ))) ≤
            Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
          calc 5 * (Real.sqrt (N : ℝ) * (μ_N2 * Real.log (N : ℝ)))
              = (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * μ_N2 := by ring
            _ ≤ (N₂ : ℝ) * μ_N2 := mul_le_mul_of_nonneg_right hN₂_small.le hμ_N2_pos.le
            _ ≤ (N : ℝ) := hN₂_prod_le
            _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hN_pos.le).symm
        nlinarith [mul_pos hsqrt_pos (mul_pos hμ_N2_pos hlog_pos)]
      have h2 := lem_most_n2 hsub.hN (by have := hsub.hb; omega) hlam_pos hsub.hμ_pos hsub.hμ_sum
        hsub.hN₂_sum
        (fun n hn ↦ by
          rw [hμ_N2_eq]
          exact hsub.hanti (Fin.mk_le_mk.mpr (Nat.le_of_lt hn)))
        (by rw [hμ_N2_eq]; exact hsub.hμ_pos _)
        (hμ_N2_eq ▸ hsub.hμ_lower ⟨N₂, hN₂_lt⟩)
        hμ_N2_upper hprob hroute₂
      have hexp_le : Real.exp (-μ ⟨N₂, hN₂_lt⟩ * Real.log (N : ℝ) ^ 2) ≤
          Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hsub.hμ_lower ⟨N₂, hN₂_lt⟩, sq_nonneg (Real.log (N : ℝ))]
      conv_lhs => rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
        ← Measure.real_def]
      linarith
  have hunion : (mostBusyEvent N b N₁ N₂)ᶜ ⊆
      ({q : QueueState N b |
        idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ ∪
      ({q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ := by
    intro q hq
    simp only [mostBusyEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or,
      Set.mem_union] at hq ⊢
    exact hq
  calc π.real (mostBusyEvent N b N₁ N₂)ᶜ
      ≤ π.real (({q : QueueState N b | idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ ∪
          ({q : QueueState N b |
            idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ) :=
        measureReal_mono hunion
    _ ≤ π.real ({q : QueueState N b | idlePrefixCount N₁ q ≤ 1 + 8 * Real.log (N : ℝ) ^ 2})ᶜ +
        π.real ({q : QueueState N b |
          idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2) :=
        add_le_add hcompl1 hcompl2

end FastestServers

end Papers.arxiv_2509_23918
