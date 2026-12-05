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

public import «Papers».arxiv_2509_23918.RegimeWitnesses

/-!
# Errata Counterexamples: Uniform Tie-Breaking and Missing Sub-HW Side Conditions

Explicit standard-Lean-axiom counterexamples refuting the first two nontrivial source errors in
`arXiv:2509.23918v1`:

1. **Uniform tie-breaking (`lb_heter_arxiv226.tex:107, 229-242, 705, 723`)**: when identical
   service rates exist (`μ ≡ 1`, satisfying all of `SubHWAssumptionsRepaired`), uniform JFSQ
   tie-breaking (`jfsqUniformProb`) fails the prefix-routing claims at lines 705 and 723 and
   violates both Lemma `\ref{lem:most n1}` and Lemma `\ref{lem:most n2}`.
2. **Missing Sub-Halfin–Whitt side conditions (`lb_heter_arxiv226.tex:119-131, 230, 409-412,
   576`)**: `Assumption \ref{assumption: sub}` (`SubHWAssumptions`) neither implies `2 / N^α ≤ ε` /
   existence of `δ ∈ [2 / N^α, 1/2]` nor implies the residual-drift domination condition at
   `lb_heter_arxiv226.tex:412` (nor `hdrift_rep`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

section RpowLogAux

private lemma e_rpow_two_pow_pos_rat (m a b : ℕ) (hb : 0 < b) (hdiv : b ∣ m) :
    (((2 ^ m : ℕ) : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = ((2 ^ (m / b * a) : ℕ) : ℝ) := by
  have hmul : m = (m / b) * b := (Nat.div_mul_cancel hdiv).symm
  have heq : ((2 ^ m : ℕ) : ℝ) = (((2 ^ (m / b) : ℕ) : ℝ)) ^ b := by
    conv_lhs => rw [hmul, pow_mul]
    push_cast
    rfl
  rw [heq, ← Real.rpow_natCast (((2 ^ (m / b) : ℕ) : ℝ)) b,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'),
    Real.rpow_natCast]
  push_cast
  rw [← pow_mul]

private lemma e_rpow_two_pow_neg_inv (m b : ℕ) (hb : 0 < b) (hdiv : b ∣ m) :
    (((2 ^ m : ℕ) : ℝ)) ^ (-((1 : ℝ) / (b : ℝ))) = 1 / ((2 ^ (m / b) : ℕ) : ℝ) := by
  have h := e_rpow_two_pow_pos_rat m 1 b hb hdiv
  simp only [Nat.cast_one, Nat.mul_one] at h
  rw [Real.rpow_neg (Nat.cast_nonneg _), h, one_div]

private lemma e_log_two_pow_bounds {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * (69 / 100 : ℝ) < Real.log ((2 ^ m : ℕ) : ℝ) ∧
      Real.log ((2 ^ m : ℕ) : ℝ) < (m : ℝ) * (7 / 10 : ℝ) := by
  have h1 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog]
  exact ⟨mul_lt_mul_of_pos_left h1 hm_pos, mul_lt_mul_of_pos_left h2 hm_pos⟩

private lemma e_card_fin_lt {N K : ℕ} (hK : K ≤ N) :
    (Finset.univ.filter (fun n : Fin N ↦ n.val < K)).card = K := by
  refine Eq.trans ?_ (Finset.card_range K)
  exact Finset.card_bij (fun a _ ↦ a.val)
    (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

end RpowLogAux

/-! ### 1. Erratum 1: Uniform tie-breaking violates Lemmas `lem:most n1` & `lem:most n2` -/

section Erratum1UniformTieBreaking

private lemma e_mk_subHW_r1_b5 {N N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hN : 1 < N) (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hanti : Antitone μ) (hμ_pos : ∀ n, 0 < μ n) (hμ_lower : ∀ n, ε ≤ μ n)
    (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ)) (hlam : lam = 1 - (N : ℝ) ^ (-α))
    (hN₁_le : N₁ ≤ N₂) (hN₂_le : N₂ ≤ N) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hN₁_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁), μ n = (1 - δ) * (N : ℝ))
    (hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ))
    (hε_log : 2 * (((1 : ℕ) : ℝ) + 1) / Real.log (N : ℝ) ≤ ε)
    (hε_pow : 27 * (((1 : ℕ) : ℝ) + 1) * ((5 : ℕ) : ℝ) * Real.log (N : ℝ) /
      (N : ℝ) ^ ((1 : ℝ) / 4 - α / 2) ≤ ε)
    (hμ₁_bound : μ ⟨0, Nat.lt_trans zero_lt_one hN⟩ / ε ^ 2 ≤
      (N : ℝ) ^ (1 - α) / (64 * ((5 : ℕ) : ℝ) * (2 * Real.log (N : ℝ) ^ 2 + 3))) :
    SubHWAssumptions N 5 1 N₁ N₂ lam α ε δ μ :=
  ⟨hN, le_rfl, le_rfl, hα_pos, hα_lt, hε_pos, hε_le, hanti, hμ_pos, hμ_lower, hμ_sum, hlam,
    hN₁_le, hN₂_le, hδ_pos, hδ_le, hN₁_sum, hN₂_sum, hε_log, hε_pow, hμ₁_bound⟩

/-- Joint non-vacuous Sub-Halfin–Whitt witness (`N = 2^160`, `b = 5`, `r = 1`, `α = 1/4`,
`ε = δ = 1/2`, `μ ≡ 1`) satisfying all fields of `SubHWAssumptionsRepaired`. -/
theorem erratum_uniform_subHW_assumptions :
    SubHWAssumptionsRepaired (2 ^ 160) 5 1 (2 ^ 159) (2 ^ 160 - 2 ^ 120)
      (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) (1 / 4) (1 / 2) (1 / 2) (fun _ ↦ 1) := by
  have hlog := e_log_two_pow_bounds (by norm_num : 0 < 160)
  have hlog_lo : (110 : ℝ) < Real.log ((2 ^ 160 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 160 : ℕ) : ℝ) < 112 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hlog_pos : 0 < Real.log ((2 ^ 160 : ℕ) : ℝ) := by linarith
  have hrpow14 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_pos_rat 160 1 4 (by norm_num) (by norm_num)
  have hrpow34 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 - (1 / 4 : ℝ)) = ((2 ^ 120 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) - 1 / 4 = (3 : ℝ) / 4 by norm_num]
    simpa using e_rpow_two_pow_pos_rat 160 3 4 (by norm_num) (by norm_num)
  have hrpow18 : (((2 ^ 160 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4 - (1 / 4 : ℝ) / 2) =
      ((2 ^ 20 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) / 4 - (1 / 4 : ℝ) / 2 = (1 : ℝ) / 8 by norm_num]
    simpa using e_rpow_two_pow_pos_rat 160 1 8 (by norm_num) (by norm_num)
  have hrpow_neg : (((2 ^ 160 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) = 1 / ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_neg_inv 160 4 (by norm_num) (by norm_num)
  have hbase : SubHWAssumptions (2 ^ 160) 5 1 (2 ^ 159) (2 ^ 160 - 2 ^ 120)
      (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) (1 / 4) (1 / 2) (1 / 2) (fun _ ↦ 1) := by
    refine e_mk_subHW_r1_b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun _ _ _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by simp)
      (by rw [hrpow_neg]) (by norm_num) (Nat.sub_le _ _) (by norm_num) le_rfl ?_ ?_ ?_ ?_ ?_
    · rw [Finset.sum_const, e_card_fin_lt (by norm_num), nsmul_eq_mul, mul_one]; norm_num
    · rw [Finset.sum_const, e_card_fin_lt (Nat.sub_le _ _), nsmul_eq_mul, mul_one,
        Nat.cast_sub (by norm_num : 2 ^ 120 ≤ 2 ^ 160)]
      ring
    · rw [div_le_iff₀ hlog_pos]; norm_num; linarith
    · rw [hrpow18, div_le_iff₀ (by positivity)]; push_cast; nlinarith [hlog_hi]
    · rw [hrpow34]
      have hsq : Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ 112 ^ 2 := by nlinarith [hlog_pos, hlog_hi]
      have hden : 64 * ((5 : ℕ) : ℝ) * (2 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 + 3) ≤
          64 * 5 * (2 * 112 ^ 2 + 3) := by
        norm_num at hsq ⊢; linarith
      have hnum : (1 / (1 / 2 : ℝ) ^ 2) * (64 * 5 * (2 * 112 ^ 2 + 3)) ≤ ((2 ^ 120 : ℕ) : ℝ) := by
        norm_num
      rw [le_div_iff₀ (by positivity)]
      push_cast at hden ⊢
      nlinarith
  refine
    { toSubHWAssumptions := hbase
      hδ_lower := by rw [hrpow14, div_le_iff₀ (by positivity)]; norm_num
      hδ_log_rep := by rw [div_le_iff₀ hlog_pos]; norm_num; linarith
      hε_lower := by rw [hrpow14, div_le_iff₀ (by positivity)]; norm_num
      hdrift_rep := ?_ }
  · have hsqrt : Real.sqrt ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) := by
      have hsq : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) : ℝ) := by
        push_cast; norm_num
      rw [hsq, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    rw [rateAt_of_lt _ _ (by norm_num : 2 ^ 160 - 2 ^ 120 < 2 ^ 160),
      rateAt_of_lt _ _ (by norm_num : 2 ^ 159 < 2 ^ 160)]
    have hk2 : kSub 5 (1 : ℝ) (1 / 2 : ℝ) = 256 := by dsimp only [kSub]; norm_num
    rw [hk2, hsqrt, hrpow34]
    have hlog_sq : Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ 112 ^ 2 := by
      nlinarith [hlog_pos, hlog_hi]
    have h1 : 1 * ((5 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ≤
        5 * ((2 ^ 80 : ℕ) : ℝ) * 112 := by
      push_cast; nlinarith [hlog_hi]
    have h2 : 256 * (1 + 1 * (1 + 8 * 112 ^ 2) + 5 * ((2 ^ 80 : ℕ) : ℝ) * 112) ≤
        (1 / 2 : ℝ) * ((2 ^ 120 : ℕ) : ℝ) := by
      norm_num
    norm_num at hlog_sq ⊢
    linarith

/-- On `q = emptyQueueState (2^160) 5` with `μ ≡ 1`, `jfsqUniformProb` puts total probability
`1/2 < 1` on the fastest `N₁ = 2^159` idle servers and `1 - 2^(-40) < 1` on the fastest
`N₂ = 2^160 - 2^120` idle servers, directly refuting `lb_heter_arxiv226.tex:705, 723`. -/
theorem erratum_uniform_routing_refutation :
    let q : QueueState (2 ^ 160) 5 := emptyQueueState (2 ^ 160) 5
    let μ : Fin (2 ^ 160) → ℝ := fun _ ↦ 1
    (∃ m : Fin (2 ^ 160), m.val < 2 ^ 159 ∧ (q m : ℕ) = 0) ∧
      ∑ n ∈ Finset.univ.filter (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 159 ∧ (q n : ℕ) = 0),
        jfsqUniformProb μ q n = 1 / 2 ∧
      (∃ m : Fin (2 ^ 160), m.val < 2 ^ 160 - 2 ^ 120 ∧ (q m : ℕ) = 0) ∧
      ∑ n ∈ Finset.univ.filter
        (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 160 - 2 ^ 120 ∧ (q n : ℕ) = 0),
        jfsqUniformProb μ q n = 1 - 1 / ((2 ^ 40 : ℕ) : ℝ) := by
  intro q μ
  have hq0 : ∀ n : Fin (2 ^ 160), (q n : ℕ) = 0 := fun _ ↦ rfl
  let z : Fin (2 ^ 160) := ⟨0, by norm_num⟩
  have hprob_const : ∀ n : Fin (2 ^ 160), jfsqUniformProb μ q n = jfsqUniformProb μ q z :=
    fun n ↦ by
      have hperm := jfsqUniformProb_perm_eq (μ := μ) (Equiv.swap z n) (fun _ ↦ rfl) q z
      have hq_perm : q ∘ Equiv.swap z n = q := by ext i; rfl
      rw [hq_perm, Equiv.swap_apply_left] at hperm
      exact hperm.symm
  have hprob_sum : ∑ n : Fin (2 ^ 160), jfsqUniformProb μ q n = 1 :=
    (isJFSQRouting_jfsqUniformProb (b := 5) (by norm_num) (fun _ ↦ zero_lt_one)).sum_eq_one q
  have hprob_val : ∀ n : Fin (2 ^ 160),
      jfsqUniformProb μ q n = 1 / ((2 ^ 160 : ℕ) : ℝ) := fun n ↦ by
    have hsum' : jfsqUniformProb μ q z * ((2 ^ 160 : ℕ) : ℝ) = 1 := by
      calc jfsqUniformProb μ q z * ((2 ^ 160 : ℕ) : ℝ)
          = ((2 ^ 160 : ℕ) : ℝ) * jfsqUniformProb μ q z := by ring
        _ = ∑ _m : Fin (2 ^ 160), jfsqUniformProb μ q z := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ m : Fin (2 ^ 160), jfsqUniformProb μ q m :=
            Finset.sum_congr rfl fun m _ ↦ (hprob_const m).symm
        _ = 1 := hprob_sum
    have hN_ne : ((2 ^ 160 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hprob_const n, (eq_div_iff hN_ne).mpr hsum']
  have hf1 : Finset.univ.filter (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 159 ∧ (q n : ℕ) = 0) =
      Finset.univ.filter (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 159) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq0, and_true]
  have hf2 : Finset.univ.filter
        (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 160 - 2 ^ 120 ∧ (q n : ℕ) = 0) =
      Finset.univ.filter (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 160 - 2 ^ 120) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq0, and_true]
  refine ⟨⟨z, by norm_num, rfl⟩, ?_, ⟨z, by norm_num, rfl⟩, ?_⟩
  · rw [hf1]
    simp_rw [hprob_val]
    rw [Finset.sum_const, e_card_fin_lt (by norm_num), nsmul_eq_mul]
    norm_num
  · rw [hf2]
    simp_rw [hprob_val]
    rw [Finset.sum_const, e_card_fin_lt (Nat.sub_le _ _), nsmul_eq_mul,
      Nat.cast_sub (by norm_num : 2 ^ 120 ≤ 2 ^ 160)]
    have hpow : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 120 : ℕ) : ℝ) * ((2 ^ 40 : ℕ) : ℝ) := by
      push_cast; norm_num
    rw [hpow]
    field_simp

/-- Under `SubHWAssumptionsRepaired` with `μ ≡ 1` and uniform tie-breaking `jfsqUniformProb`,
BOTH Lemma `\ref{lem:most n1}` (`lb_heter_arxiv226.tex:232`) and Lemma `\ref{lem:most n2}`
(`lb_heter_arxiv226.tex:240`) fail (even with `exp(δ/4)` or `exp(1/2)` relaxation factors). -/
theorem erratum_uniform_violates_lem_most_n1_and_n2 :
    let hsub := erratum_uniform_subHW_assumptions
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos
      (isJFSQRouting_jfsqUniformProb (b := 5) (Nat.zero_lt_of_lt hsub.hN) hsub.hμ_pos)
    π.real {q : QueueState (2 ^ 160) 5 |
        idlePrefixCount (2 ^ 159) q ≤ 1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2} <
      1 - Real.exp ((1 / 2 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ∧
    π.real {q : QueueState (2 ^ 160) 5 |
        idlePrefixCount (2 ^ 159) q ≤ 1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2} <
      1 - Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ∧
    π.real {q : QueueState (2 ^ 160) 5 |
        idlePrefixCount (2 ^ 160 - 2 ^ 120) q ≤
          5 * Real.sqrt ((2 ^ 160 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)} <
      1 - Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ∧
    π.real {q : QueueState (2 ^ 160) 5 |
        idlePrefixCount (2 ^ 160 - 2 ^ 120) q ≤
          5 * Real.sqrt ((2 ^ 160 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)} <
      1 - Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) := by
  intro hsub π
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsub.hlam_pos hsub.hμ_pos _
  have hflow := arrival_eq_expected_serviceRate (by norm_num : 0 < 2 ^ 160)
    hsub.hlam_pos hsub.hμ_pos
    (isJFSQRouting_jfsqUniformProb (b := 5) (Nat.zero_lt_of_lt hsub.hN) hsub.hμ_pos)
  have hbusy_eq : busyServers π = (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) * ((2 ^ 160 : ℕ) : ℝ) *
      (1 - blockingProb π) := by
    rw [busyServers_def]
    simp_rw [totalBusyServers_eq]
    exact hflow.symm
  have hbp_nn : 0 ≤ blockingProb π := by rw [blockingProb_def]; exact measureReal_nonneg
  have hbusy_le : busyServers π ≤ ((2 ^ 160 : ℕ) : ℝ) - ((2 ^ 120 : ℕ) : ℝ) := by
    have hmul : 1 - blockingProb π ≤ 1 := by linarith
    have hlamN_pos : 0 ≤ (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) * ((2 ^ 160 : ℕ) : ℝ) := by positivity
    calc busyServers π
        = (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) * ((2 ^ 160 : ℕ) : ℝ) * (1 - blockingProb π) := hbusy_eq
      _ ≤ (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) * ((2 ^ 160 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hmul hlamN_pos
      _ = ((2 ^ 160 : ℕ) : ℝ) - ((2 ^ 120 : ℕ) : ℝ) := by
          have hpow : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 120 : ℕ) : ℝ) * ((2 ^ 40 : ℕ) : ℝ) := by
            push_cast; norm_num
          rw [hpow]; field_simp
  have huniv : ∑ q : QueueState (2 ^ 160) 5, π.real {q} = 1 := by
    have hset : (Set.univ : Set (QueueState (2 ^ 160) 5)) =
        ⋃ q ∈ (Finset.univ : Finset (QueueState (2 ^ 160) 5)), ({q} : Set _) := by
      ext q; simp
    have huniv1 : π.real Set.univ = 1 := by simp [Measure.real_def]
    rw [← huniv1, hset, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _)]
    rfl
  have hidle_ge : ((2 ^ 120 : ℕ) : ℝ) ≤ idleServers π := by
    have hsum : busyServers π + idleServers π = ((2 ^ 160 : ℕ) : ℝ) := by
      rw [busyServers_def, idleServers_def, ← Finset.sum_add_distrib]
      have hpt : ∀ q : QueueState (2 ^ 160) 5,
          π.real {q} * totalBusyServers q + π.real {q} * totalIdleServers q =
            π.real {q} * ((2 ^ 160 : ℕ) : ℝ) := fun q ↦ by
        rw [← mul_add, totalBusyServers_add_idle]
      simp_rw [hpt, ← Finset.sum_mul, huniv, one_mul]
    linarith
  let z : Fin (2 ^ 160) := ⟨0, by norm_num⟩
  let p0 : ℝ := π.real {q : QueueState (2 ^ 160) 5 | (q z : ℕ) = 0}
  have hmarg : ∀ n : Fin (2 ^ 160),
      π.real {q : QueueState (2 ^ 160) 5 | (q n : ℕ) = 0} = p0 := fun n ↦ by
    have hperm := jfsqStationary_uniform_perm_eq (b := 5) (by norm_num) hsub.hlam_pos
      hsub.hμ_pos (Equiv.swap z n) (fun _ ↦ rfl) z 0
    dsimp only [π, p0]
    simpa [Equiv.swap_apply_left] using hperm
  have hmarg_eq : ∀ n : Fin (2 ^ 160),
      ∑ q : QueueState (2 ^ 160) 5,
        π.real {q} * (if (q n : ℕ) = 0 then (1 : ℝ) else 0) = p0 := fun n ↦ by
    rw [← hmarg n]
    have hset : {q : QueueState (2 ^ 160) 5 | (q n : ℕ) = 0} =
        ⋃ q ∈ Finset.univ.filter (fun q : QueueState (2 ^ 160) 5 ↦ (q n : ℕ) = 0),
          ({q} : Set _) := by
      ext q; simp
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp [Measure.real_def]
  have hidle_eq : idleServers π = ((2 ^ 160 : ℕ) : ℝ) * p0 := by
    rw [idleServers_def]
    simp_rw [totalIdleServers, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hmarg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0_ge : 1 / ((2 ^ 40 : ℕ) : ℝ) ≤ p0 := by
    have hpow : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 120 : ℕ) : ℝ) * ((2 ^ 40 : ℕ) : ℝ) := by
      push_cast; norm_num
    rw [hidle_eq, hpow] at hidle_ge
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < ((2 ^ 120 : ℕ) : ℝ) by positivity]
  have hexp_prefix : ∀ K : ℕ, K ≤ 2 ^ 160 →
      (K : ℝ) * (1 / ((2 ^ 40 : ℕ) : ℝ)) ≤
        ∑ q : QueueState (2 ^ 160) 5, π.real {q} * idlePrefixCount K q := fun K hK ↦ by
    have hsum_eq : ∑ q : QueueState (2 ^ 160) 5, π.real {q} * idlePrefixCount K q =
        (K : ℝ) * p0 := by
      simp_rw [idlePrefixCount_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ n ∈ Finset.univ.filter (fun n : Fin (2 ^ 160) ↦ n.val < K),
          ∑ q : QueueState (2 ^ 160) 5,
            π.real {q} * (if (q n : ℕ) = 0 then (1 : ℝ) else 0) = p0 :=
        fun n _ ↦ hmarg_eq n
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, e_card_fin_lt hK, nsmul_eq_mul]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hp0_ge (Nat.cast_nonneg K)
  have hlog := e_log_two_pow_bounds (by norm_num : 0 < 160)
  have hlog_lo : (110 : ℝ) < Real.log ((2 ^ 160 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 160 : ℕ) : ℝ) < 112 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hlog_pos : 0 < Real.log ((2 ^ 160 : ℕ) : ℝ) := by linarith
  have hexp_neg_small : Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ≤
      (1 / 2 : ℝ) ^ 200 := by
    have hexp_m1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he2
    have hexp_200 : Real.exp (-(200 : ℝ)) ≤ (1 / 2 : ℝ) ^ 200 := by
      have hmul : (-(200 : ℝ)) = (200 : ℕ) * (-1 : ℝ) := by norm_num
      rw [hmul, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_m1 200
    have hle200 : -(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ -(200 : ℝ) := by
      nlinarith [hlog_lo]
    exact (Real.exp_le_exp.mpr hle200).trans hexp_200
  have hexp1_le : Real.exp ((1 / 2 : ℝ) / 4) ≤ 2 := by
    have h := Real.add_one_le_exp (-((1 / 2 : ℝ) / 4))
    rw [Real.exp_neg, inv_eq_one_div] at h
    have hmul := (le_div_iff₀ (Real.exp_pos ((1 / 2 : ℝ) / 4))).mp h
    linarith
  have hexp2_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg, inv_eq_one_div] at h
    have hmul := (le_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))).mp h
    linarith
  have hexp1_ge : 1 ≤ Real.exp ((1 / 2 : ℝ) / 4) := Real.one_le_exp (by norm_num)
  have hexp2_ge : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
  have hupper_markov : ∀ (K : ℕ) (T B : ℝ), 0 ≤ T →
      1 - B ≤ π.real {q : QueueState (2 ^ 160) 5 | idlePrefixCount K q ≤ T} →
      ∑ q : QueueState (2 ^ 160) 5, π.real {q} * idlePrefixCount K q ≤ T + (K : ℝ) * B := by
    intro K T B hT hprob_lo
    let S_good : Set (QueueState (2 ^ 160) 5) := {q | idlePrefixCount K q ≤ T}
    have hcompl : π.real S_goodᶜ ≤ B := by
      conv_lhs => rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← Measure.real_def]
      linarith
    have hsum_compl : ∑ q ∈ Finset.univ.filter
        (fun q : QueueState (2 ^ 160) 5 ↦ T < idlePrefixCount K q), π.real {q} =
        π.real S_goodᶜ := by
      have hset : S_goodᶜ =
          ⋃ q ∈ Finset.univ.filter
            (fun q : QueueState (2 ^ 160) 5 ↦ T < idlePrefixCount K q), ({q} : Set _) := by
        ext q
        simp only [S_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion,
          exists_prop, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
          exists_eq_right']
      rw [hset, Measure.real_def,
        measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _)]
      rfl
    have hle_pt : ∀ q : QueueState (2 ^ 160) 5,
        π.real {q} * idlePrefixCount K q ≤
          π.real {q} * T + (if T < idlePrefixCount K q then π.real {q} * (K : ℝ) else 0) := by
      intro q
      by_cases hq : T < idlePrefixCount K q
      · simp only [hq, ↓reduceIte]
        have hK_le : idlePrefixCount K q ≤ (K : ℝ) :=
          (idlePrefixCount_le_min K q).trans (by exact_mod_cast Nat.min_le_left K (2 ^ 160))
        have h1 : π.real {q} * idlePrefixCount K q ≤ π.real {q} * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hK_le measureReal_nonneg
        have h2 : 0 ≤ π.real {q} * T := mul_nonneg measureReal_nonneg hT
        linarith
      · simp only [hq, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left (not_lt.mp hq) measureReal_nonneg
    calc ∑ q : QueueState (2 ^ 160) 5, π.real {q} * idlePrefixCount K q
        ≤ ∑ q : QueueState (2 ^ 160) 5,
            (π.real {q} * T + (if T < idlePrefixCount K q then π.real {q} * (K : ℝ) else 0)) :=
          Finset.sum_le_sum fun q _ ↦ hle_pt q
      _ = (∑ q : QueueState (2 ^ 160) 5, π.real {q}) * T +
            (∑ q ∈ Finset.univ.filter (fun q : QueueState (2 ^ 160) 5 ↦ T < idlePrefixCount K q),
              π.real {q}) * (K : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.sum_mul]
      _ = T + π.real S_goodᶜ * (K : ℝ) := by rw [huniv, one_mul, hsum_compl]
      _ ≤ T + B * (K : ℝ) := by gcongr
      _ = T + (K : ℝ) * B := by ring
  have hfail1 :
      π.real {q : QueueState (2 ^ 160) 5 |
          idlePrefixCount (2 ^ 159) q ≤ 1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2} <
        1 - Real.exp ((1 / 2 : ℝ) / 4) *
          Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) := by
    by_contra hle
    push Not at hle
    have hup := hupper_markov (2 ^ 159) (1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2)
      (Real.exp ((1 / 2 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2))
      (by positivity) hle
    have hlow := hexp_prefix (2 ^ 159) (by norm_num)
    have hT_le : 1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ (1 + 8 * 112 ^ 2 : ℝ) := by
      have hsq : Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ 112 ^ 2 := by nlinarith [hlog_pos, hlog_hi]
      linarith
    have hB_le : ((2 ^ 159 : ℕ) : ℝ) * (Real.exp ((1 / 2 : ℝ) / 4) *
        Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
      have hprod : Real.exp ((1 / 2 : ℝ) / 4) *
          Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ≤ 2 * (1 / 2 : ℝ) ^ 200 :=
        mul_le_mul hexp1_le hexp_neg_small (Real.exp_pos _).le (by norm_num)
      calc ((2 ^ 159 : ℕ) : ℝ) * _ ≤ ((2 ^ 159 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ 200) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ ≤ 1 := by norm_num
    have hbig : (1 + 8 * 112 ^ 2 : ℝ) + 1 < ((2 ^ 159 : ℕ) : ℝ) * (1 / ((2 ^ 40 : ℕ) : ℝ)) := by
      norm_num
    exact absurd (hlow.trans (hup.trans (add_le_add hT_le hB_le))) (not_le_of_gt hbig)
  have hfail2 :
      π.real {q : QueueState (2 ^ 160) 5 |
          idlePrefixCount (2 ^ 160 - 2 ^ 120) q ≤
            5 * Real.sqrt ((2 ^ 160 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)} <
        1 - Real.exp (1 / 2 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) := by
    by_contra hle
    push Not at hle
    have hup := hupper_markov (2 ^ 160 - 2 ^ 120)
      (5 * Real.sqrt ((2 ^ 160 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ))
      (Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2))
      (by positivity) hle
    have hlow := hexp_prefix (2 ^ 160 - 2 ^ 120) (Nat.sub_le _ _)
    have hsqrt : Real.sqrt ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) := by
      have hsq : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) : ℝ) := by
        push_cast; norm_num
      rw [hsq, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    rw [hsqrt] at hup
    have hT_le : 5 * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ≤
        5 * ((2 ^ 80 : ℕ) : ℝ) * 112 := by
      nlinarith [hlog_hi]
    have hB_le : ((2 ^ 160 - 2 ^ 120 : ℕ) : ℝ) * (Real.exp (1 / 2 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
      have hprod : Real.exp (1 / 2 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ≤ 2 * (1 / 2 : ℝ) ^ 200 :=
        mul_le_mul hexp2_le hexp_neg_small (Real.exp_pos _).le (by norm_num)
      calc ((2 ^ 160 - 2 ^ 120 : ℕ) : ℝ) * _ ≤
            ((2 ^ 160 - 2 ^ 120 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ 200) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ ≤ 1 := by norm_num
    have hbig : 5 * ((2 ^ 80 : ℕ) : ℝ) * 112 + 1 <
        ((2 ^ 160 - 2 ^ 120 : ℕ) : ℝ) * (1 / ((2 ^ 40 : ℕ) : ℝ)) := by
      norm_num
    exact absurd (hlow.trans (hup.trans (add_le_add hT_le hB_le))) (not_le_of_gt hbig)
  have hcmp1 : Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ≤
      Real.exp ((1 / 2 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) :=
    le_mul_of_one_le_left (Real.exp_pos _).le hexp1_ge
  have hcmp2 : Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) :=
    le_mul_of_one_le_left (Real.exp_pos _).le hexp2_ge
  exact ⟨hfail1, lt_of_lt_of_le hfail1 (by linarith), hfail2, lt_of_lt_of_le hfail2 (by linarith)⟩

end Erratum1UniformTieBreaking

/-! ### 2. Erratum 2: Missing side conditions in `Assumption \ref{assumption: sub}` -/

section Erratum2MissingSideConditions

/-- Counterexample showing `SubHWAssumptions` (`lb_heter_arxiv226.tex:119-131`) does NOT imply
`2 / N^α ≤ ε` (used at `:576`), nor even existence of `δ ∈ [2 / N^α, 1/2]` (`:230`). -/
theorem erratum_subHW_missing_lower_bounds :
    SubHWAssumptions (2 ^ 80) 5 1 (2 ^ 79) (2 ^ 79)
      (1 / 2) (1 / 80) (1 / 2) (1 / 2) (fun _ ↦ 1) ∧
    ¬ (2 / ((2 ^ 80 : ℕ) : ℝ) ^ (1 / 80 : ℝ) ≤ (1 / 2 : ℝ)) ∧
    ¬ ∃ δ : ℝ, 2 / ((2 ^ 80 : ℕ) : ℝ) ^ (1 / 80 : ℝ) ≤ δ ∧ δ ≤ (1 / 2 : ℝ) := by
  have hlog := e_log_two_pow_bounds (by norm_num : 0 < 80)
  have hlog_lo : (55 : ℝ) < Real.log ((2 ^ 80 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 80 : ℕ) : ℝ) < 57 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hlog_pos : 0 < Real.log ((2 ^ 80 : ℕ) : ℝ) := by linarith
  have hrpow1 : (((2 ^ 80 : ℕ) : ℝ)) ^ (1 / 80 : ℝ) = ((2 ^ 1 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_pos_rat 80 1 80 (by norm_num) (by norm_num)
  have hrpow_neg : (((2 ^ 80 : ℕ) : ℝ)) ^ (-(1 / 80 : ℝ)) = 1 / ((2 ^ 1 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_neg_inv 80 80 (by norm_num) (by norm_num)
  have hrpow15 : (((2 ^ 80 : ℕ) : ℝ)) ^ (1 / 5 : ℝ) = ((2 ^ 16 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_pos_rat 80 1 5 (by norm_num) (by norm_num)
  have hrpow12 : (((2 ^ 80 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) = ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_pos_rat 80 1 2 (by norm_num) (by norm_num)
  have hN1 : (1 : ℝ) ≤ ((2 ^ 80 : ℕ) : ℝ) := by norm_num
  have hsub : SubHWAssumptions (2 ^ 80) 5 1 (2 ^ 79) (2 ^ 79)
      (1 / 2) (1 / 80) (1 / 2) (1 / 2) (fun _ ↦ 1) := by
    refine e_mk_subHW_r1_b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun _ _ _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
      (by rw [hrpow_neg]; norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl ?_ ?_ ?_ ?_ ?_
    · rw [Finset.sum_const, e_card_fin_lt (by norm_num), nsmul_eq_mul, mul_one]; norm_num
    · rw [Finset.sum_const, e_card_fin_lt (by norm_num), nsmul_eq_mul, mul_one]; norm_num
    · rw [div_le_iff₀ hlog_pos]; norm_num; linarith
    · have hpow_ge : ((2 ^ 16 : ℕ) : ℝ) ≤
          ((2 ^ 80 : ℕ) : ℝ) ^ ((1 : ℝ) / 4 - (1 / 80 : ℝ) / 2) := by
        rw [← hrpow15]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hpos_pow : 0 < ((2 ^ 80 : ℕ) : ℝ) ^ ((1 : ℝ) / 4 - (1 / 80 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [div_le_iff₀ hpos_pow]
      calc 27 * (((1 : ℕ) : ℝ) + 1) * ((5 : ℕ) : ℝ) * Real.log ((2 ^ 80 : ℕ) : ℝ)
          ≤ 27 * (((1 : ℕ) : ℝ) + 1) * ((5 : ℕ) : ℝ) * 57 := by
            push_cast; nlinarith [hlog_hi]
        _ ≤ (1 / 2 : ℝ) * ((2 ^ 16 : ℕ) : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) ^ ((1 : ℝ) / 4 - (1 / 80 : ℝ) / 2) := by
            nlinarith [hpow_ge]
    · have hpow_ge : ((2 ^ 40 : ℕ) : ℝ) ≤ ((2 ^ 80 : ℕ) : ℝ) ^ (1 - (1 / 80 : ℝ)) := by
        rw [← hrpow12]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hsq : Real.log ((2 ^ 80 : ℕ) : ℝ) ^ 2 ≤ 57 ^ 2 := by
        nlinarith [hlog_pos, hlog_hi]
      have hden : 64 * ((5 : ℕ) : ℝ) * (2 * Real.log ((2 ^ 80 : ℕ) : ℝ) ^ 2 + 3) ≤
          64 * 5 * (2 * 57 ^ 2 + 3) := by
        push_cast; nlinarith
      rw [le_div_iff₀ (by positivity)]
      calc 1 / (1 / 2 : ℝ) ^ 2 *
            (64 * ((5 : ℕ) : ℝ) * (2 * Real.log ((2 ^ 80 : ℕ) : ℝ) ^ 2 + 3))
          ≤ (1 / (1 / 2 : ℝ) ^ 2) * (64 * 5 * (2 * 57 ^ 2 + 3)) := by
            push_cast at hden ⊢; nlinarith [hden]
        _ ≤ ((2 ^ 40 : ℕ) : ℝ) := by norm_num
        _ ≤ ((2 ^ 80 : ℕ) : ℝ) ^ (1 - (1 / 80 : ℝ)) := hpow_ge
  refine ⟨hsub, ?_, ?_⟩
  · rw [hrpow1]; norm_num
  · rintro ⟨δ, h1, h2⟩
    rw [hrpow1] at h1
    norm_num at h1
    linarith

/-- Intermediate rate for `erratumDriftRates` refuting `lb_heter_arxiv226.tex:412` and
`hdrift_rep`. -/
def erratumDriftMid : ℝ :=
  ((2 ^ 159 : ℝ) - (2 ^ 120 : ℝ) - (2 ^ 93 : ℝ)) /
    ((2 ^ 160 : ℝ) - (2 ^ 122 : ℝ) - (2 ^ 66 : ℝ) - 1)

theorem erratumDriftMid_def :
    erratumDriftMid =
      ((2 ^ 159 : ℝ) - (2 ^ 120 : ℝ) - (2 ^ 93 : ℝ)) /
        ((2 ^ 160 : ℝ) - (2 ^ 122 : ℝ) - (2 ^ 66 : ℝ) - 1) := by
  dsimp only [erratumDriftMid]

/-- Three-tier service-rate profile on `N = 2^160` servers with `μ_n = 2^93` for `n ≤ 2^66` (`N₁ =
2^66`), satisfying `SubHWAssumptions` and the lower-bound conditions `2 / N^α ≤ ε, δ` and
`2 (r + 1) / log N ≤ δ`, yet violating `lb_heter_arxiv226.tex:412` and `hdrift_rep`. -/
def erratumDriftRates : Fin (2 ^ 160) → ℝ :=
  threeStepRate (2 ^ 66 + 1) (2 ^ 160 - 2 ^ 122) (2 ^ 93) erratumDriftMid (1 / 4)

theorem erratumDriftRates_def (n : Fin (2 ^ 160)) :
    erratumDriftRates n =
      threeStepRate (2 ^ 66 + 1) (2 ^ 160 - 2 ^ 122) (2 ^ 93) erratumDriftMid (1 / 4) n := by
  dsimp only [erratumDriftRates]

/-- Counterexample showing `SubHWAssumptions` (even with `2 / N^α ≤ ε, δ` and `2 (r + 1) / log N ≤
δ`) does NOT imply `lb_heter_arxiv226.tex:412` or `hdrift_rep` (`N = 2^160`, `α = 1/4`, `ε = 1/4`,
`δ = 1/2`, `N₁ = 2^66`, `N₂ = 2^160 - 2^122`). -/
theorem erratum_subHW_missing_drift_bound :
    let N := 2 ^ 160
    let N₁ := 2 ^ 66
    let N₂ := 2 ^ 160 - 2 ^ 122
    let lam : ℝ := 1 - 1 / ((2 ^ 40 : ℕ) : ℝ)
    let μ := erratumDriftRates
    SubHWAssumptions N 5 1 N₁ N₂ lam (1 / 4) (1 / 4) (1 / 2) μ ∧
      2 / (N : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ∧
      2 / (N : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ∧
      2 * ((1 : ℝ) + 1) / Real.log (N : ℝ) ≤ (1 / 2 : ℝ) ∧
      (let μ₁ := μ ⟨0, by norm_num⟩
       let μ_N1 := rateAt (by norm_num : 1 ≤ N) μ N₁
       let μ_N1_one := μ ⟨N₁ - 1, by norm_num⟩
       let μ_N2 := rateAt (by norm_num : 1 ≤ N) μ N₂
       let ν := ((5 : ℝ) - 1) * μ_N2 / (1 / 4)
       (N : ℝ) ^ (1 - (1 / 4 : ℝ)) <
         (16 * ν / (1 / 4)) * (μ_N2 + μ₁ * (2 * Real.log (N : ℝ) ^ 2 + 1) +
           3 * μ_N1 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ∧
       (N : ℝ) ^ (1 - (1 / 4 : ℝ)) <
         (16 * ν / (1 / 4)) * (μ_N2 + μ₁ * (2 * Real.log (N : ℝ) ^ 2 + 1) +
           3 * μ_N1_one * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ∧
       (1 / 2 : ℝ) * (N : ℝ) ^ (1 - (1 / 4 : ℝ)) <
         kSub 5 μ_N2 (1 / 4) * (μ_N2 + μ₁ * (1 + 8 * Real.log (N : ℝ) ^ 2) +
           μ_N1 * 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) := by
  intro N N₁ N₂ lam μ
  have hK12 : 2 ^ 66 + 1 ≤ 2 ^ 160 - 2 ^ 122 := by norm_num
  have hK2N : 2 ^ 160 - 2 ^ 122 ≤ 2 ^ 160 := Nat.sub_le _ _
  have hlog := e_log_two_pow_bounds (by norm_num : 0 < 160)
  have hlog_lo : (110 : ℝ) < Real.log ((2 ^ 160 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 160 : ℕ) : ℝ) < 112 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hlog_pos : 0 < Real.log ((2 ^ 160 : ℕ) : ℝ) := by linarith
  have hrpow14 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_pos_rat 160 1 4 (by norm_num) (by norm_num)
  have hrpow34 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 - (1 / 4 : ℝ)) = ((2 ^ 120 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) - 1 / 4 = (3 : ℝ) / 4 by norm_num]
    simpa using e_rpow_two_pow_pos_rat 160 3 4 (by norm_num) (by norm_num)
  have hrpow18 : (((2 ^ 160 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4 - (1 / 4 : ℝ) / 2) =
      ((2 ^ 20 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) / 4 - (1 / 4 : ℝ) / 2 = (1 : ℝ) / 8 by norm_num]
    simpa using e_rpow_two_pow_pos_rat 160 1 8 (by norm_num) (by norm_num)
  have hrpow_neg : (((2 ^ 160 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) = 1 / ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using e_rpow_two_pow_neg_inv 160 4 (by norm_num) (by norm_num)
  have hmid : (1 / 4 : ℝ) ≤ erratumDriftMid ∧ erratumDriftMid ≤ 2 ^ 93 := by
    rw [erratumDriftMid_def]
    constructor <;> norm_num
  have hsub : SubHWAssumptions N 5 1 N₁ N₂ lam (1 / 4) (1 / 4) (1 / 2) μ := by
    refine e_mk_subHW_r1_b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_ ?_ ?_ (by rw [hrpow_neg]) (by norm_num) (Nat.sub_le _ _) (by norm_num)
      le_rfl ?_ ?_ ?_ ?_ ?_
    · intro i j hij
      dsimp only [μ]; rw [erratumDriftRates_def, erratumDriftRates_def]
      exact threeStepRate_antitone hmid.2 hmid.1 hij
    · intro n
      dsimp only [μ]; rw [erratumDriftRates_def]
      exact threeStepRate_pos (by norm_num) (by linarith [hmid.1]) (by norm_num) n
    · intro n
      dsimp only [μ]; rw [erratumDriftRates_def]
      exact threeStepRate_lower (by norm_num) hmid.1 le_rfl n
    · dsimp only [μ, N]; simp_rw [erratumDriftRates_def]
      rw [sum_threeStepRate_univ hK12 hK2N, erratumDriftMid_def]
      norm_num
    · dsimp only [μ, N, N₁]; simp_rw [erratumDriftRates_def]
      rw [sum_threeStepRate_lt_le (by norm_num) (by norm_num)]
      norm_num
    · dsimp only [μ, N, N₂, lam]; simp_rw [erratumDriftRates_def]
      rw [sum_threeStepRate_lt_snd hK12 hK2N, erratumDriftMid_def]
      norm_num
    · rw [div_le_iff₀ hlog_pos]; norm_num; linarith
    · rw [hrpow18, div_le_iff₀ (by positivity)]; push_cast; nlinarith [hlog_hi]
    · have hμ0 : μ ⟨0, by norm_num⟩ = 2 ^ 93 := by
        dsimp only [μ]; rw [erratumDriftRates_def, threeStepRate_of_lt (by norm_num)]
      rw [hμ0, hrpow34]
      have hsq : Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ 112 ^ 2 := by nlinarith [hlog_pos, hlog_hi]
      have hden : 64 * ((5 : ℕ) : ℝ) * (2 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 + 3) ≤
          64 * 5 * (2 * 112 ^ 2 + 3) := by
        norm_num at hsq ⊢; linarith
      have hnum : ((2 ^ 93 : ℝ) / (1 / 4 : ℝ) ^ 2) * (64 * 5 * (2 * 112 ^ 2 + 3)) ≤
          ((2 ^ 120 : ℕ) : ℝ) := by
        norm_num
      rw [le_div_iff₀ (by positivity)]
      push_cast at hden ⊢
      nlinarith
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · rw [hrpow14, div_le_iff₀ (by positivity)]; norm_num
  · rw [hrpow14, div_le_iff₀ (by positivity)]; norm_num
  · rw [div_le_iff₀ hlog_pos]; norm_num; linarith
  · intro μ₁ μ_N1 μ_N1_one μ_N2 ν
    have hμ1_val : μ₁ = 2 ^ 93 := by
      dsimp only [μ₁, μ]; rw [erratumDriftRates_def, threeStepRate_of_lt (by norm_num)]
    have hμN1_val : μ_N1 = 2 ^ 93 := by
      dsimp only [μ_N1, μ, N₁]
      rw [rateAt_of_lt _ _ (by norm_num : 2 ^ 66 < 2 ^ 160), erratumDriftRates_def,
        threeStepRate_of_lt (by norm_num)]
    have hμN1_one_val : μ_N1_one = 2 ^ 93 := by
      dsimp only [μ_N1_one, μ, N₁]
      rw [erratumDriftRates_def, threeStepRate_of_lt (by norm_num)]
    have hμN2_val : μ_N2 = 1 / 4 := by
      dsimp only [μ_N2, μ, N₂]
      rw [rateAt_of_lt _ _ (by norm_num : 2 ^ 160 - 2 ^ 122 < 2 ^ 160), erratumDriftRates_def]
      exact threeStepRate_of_ge (by norm_num) (by norm_num)
    have hk_eq : kSub 5 μ_N2 (1 / 4) = 256 := by
      rw [hμN2_val]; dsimp only [kSub]; norm_num
    have hnu_eq : 16 * ν / (1 / 4 : ℝ) = 256 := by
      dsimp only [ν]; rw [hμN2_val]; norm_num
    have hsqrt : Real.sqrt ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) := by
      have hsq : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) : ℝ) := by
        push_cast; norm_num
      rw [hsq, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have hpos1 : 0 < μ_N2 + μ₁ * (2 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 + 1) := by
      rw [hμN2_val, hμ1_val]; positivity
    have hpos2 : 0 < μ_N2 + μ₁ * (1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) := by
      rw [hμN2_val, hμ1_val]; positivity
    have hbig : ((2 ^ 120 : ℕ) : ℝ) <
        256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * 110) := by
      norm_num
    have hlog_cmp : (110 : ℝ) < Real.log ((2 ^ 160 : ℕ) : ℝ) := hlog_lo
    have hline412 : (N : ℝ) ^ (1 - (1 / 4 : ℝ)) <
        (16 * ν / (1 / 4)) * (μ_N2 + μ₁ * (2 * Real.log (N : ℝ) ^ 2 + 1) +
          3 * μ_N1 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
      dsimp only [N] at *
      rw [hrpow34, hnu_eq, hμN1_val, hsqrt]
      have hmul : 256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * 110) ≤
          256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)) := by
        have hnonneg : 0 ≤ 256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ)) := by positivity
        nlinarith [hlog_cmp]
      linarith
    refine ⟨hline412, ?_, ?_⟩
    · dsimp only [N] at *
      rw [hrpow34, hnu_eq, hμN1_one_val, hsqrt]
      have hmul : 256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * 110) ≤
          256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)) := by
        have hnonneg : 0 ≤ 256 * (3 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ)) := by positivity
        nlinarith [hlog_cmp]
      linarith
    · dsimp only [N] at *
      rw [hrpow34, hk_eq, hμN1_val, hsqrt]
      have hmul : 256 * (5 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * 110) ≤
          256 * ((2 ^ 93 : ℝ) * 5 * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)) := by
        have hnonneg : 0 ≤ 256 * (5 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ)) := by positivity
        nlinarith [hlog_cmp]
      have hbig2 : (1 / 2 : ℝ) * ((2 ^ 120 : ℕ) : ℝ) <
          256 * (5 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * 110) := by
        norm_num
      calc (1 / 2 : ℝ) * ((2 ^ 120 : ℕ) : ℝ)
          < 256 * (5 * (2 ^ 93 : ℝ) * ((2 ^ 80 : ℕ) : ℝ) * 110) := hbig2
        _ ≤ 256 * ((2 ^ 93 : ℝ) * 5 * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)) := hmul
        _ < 256 * (μ_N2 + μ₁ * (1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) +
              (2 ^ 93 : ℝ) * 5 * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ)) := by
            nlinarith [hpos2]

end Erratum2MissingSideConditions

end Papers.arxiv_2509_23918

end
