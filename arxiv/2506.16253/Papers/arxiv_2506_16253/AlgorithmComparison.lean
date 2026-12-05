module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16253.OptimalLoss

/-!
# PESP Complexity, Prior Binary Comparison, and Approximate Root Oracle Errata

This module formalizes the complexity analysis, binary comparison, and approximate-oracle model of
Tal and Sabag (`arXiv:2506.16253v1`) under standard Lean axioms:

1. **Remark 4, Remark 44, and
   Lemma 45**: polynomial generating-function representation of elementary
   symmetric polynomials, exact reconstruction of $\mathcal{D}_{H-1,K-1}(v^{\setminus k})$ and
   optimal odds from the partial ESP matrix `partialEspMatrix`, and quadratic-in-$K$ per-round
   arithmetic work bounds independent of the horizon $T$.
2. **Remark 5**: verification that `algoOddsSeq` matches
   Bhatt et al.'s `ODG` strategy on decisive binary plays (`T = 4, K = 2`), while their
   Bernoulli-mixture strategy $\bar{r}_2$ differs from Algorithm 1 at $q_1 = (2/5, 3/5)$ and incurs
   strictly higher worst-case continuation loss.
3. **Approximate maximal real root oracle and printed Algorithm 3 counterexamples**:
   formalization of `ApproxRootOracle ε` ($\mathbf{O}_\varepsilon$) and compiling counterexamples
   proving that the in-place shift $s \gets s + \varepsilon\mathbf{1}_K$ in printed Algorithm 3
   (`main.tex:3233, 3245`) violates both the $2T\varepsilon$ loss bound and simplex validity.

## Main declarations

- `Papers.arxiv_2506_16253.esp_eq_coeff_prod_one_add_mul_X`,
  `Papers.arxiv_2506_16253.pespDenomVal`, `Papers.arxiv_2506_16253.pespDenomVal_eq_denomVal`,
  `Papers.arxiv_2506_16253.normalizedOdds_eq_pesp`,
  `Papers.arxiv_2506_16253.perStepPolyOps_le_three_mul_sq`.
- `Papers.arxiv_2506_16253.bhattMixtureOdds`,
  `Papers.arxiv_2506_16253.algoOddsSeq_four_two_decisive`,
  `Papers.arxiv_2506_16253.bhattMixtureOdds_suboptimal_example`.
- `Papers.arxiv_2506_16253.ApproxRootOracle`, `Papers.arxiv_2506_16253.oracleReal`,
  `Papers.arxiv_2506_16253.oracleReal_biasedDenomPoly_bounds`,
  `Papers.arxiv_2506_16253.printedOracleStep`,
  `Papers.arxiv_2506_16253.printedOracleOddsSeq`,
  `Papers.arxiv_2506_16253.printedOracleBookmaking_exceeds_bound`,
  `Papers.arxiv_2506_16253.printedOracleBookmaking_leaves_simplex`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)

- Section 3.2.
- Appendix D.4, Appendix D.5, Appendix D.6.

## Formalization Notes

In Appendix D.6 (`main.tex`, lines 3233 and 3245), the
printed pseudocode mutates the state vector in-place by adding $\varepsilon\mathbf{1}_K$
($s \gets \varepsilon\mathbf{1}_K$ at initialization and $s \gets s + \varepsilon\mathbf{1}_K$ on
non-decisive rounds) and then computes $v \gets L\mathbf{1}_K - s$, shifting $v$ downward by
$\varepsilon\mathbf{1}_K$. With valid $\varepsilon$-approximate oracle responses, this allows excess
payout above $L^\star_{2,2} + 4\varepsilon$ (`printedOracleBookmaking_exceeds_bound`) and invalid
odds outside $\Delta^1$ (`printedOracleBookmaking_leaves_simplex`) even with zero non-decisive
rounds; the repaired algorithm in `ApproximateBookmaking.lean` passes $s + \varepsilon\mathbf{1}_K$
only to the oracle query without mutating $s$.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Polynomial

/-! ### 1. PESP Reconstruction and Quadratic Per-Round Complexity (Remarks 4, 44, Lemma 45) -/

/-- Generating-function polynomial coefficient identity: for $m \le K$, $\sigma_m(v)$ equals the
degree-$m$ coefficient of $\prod_{k=1}^K (1 + v(k) X)$. -/
theorem esp_eq_coeff_prod_one_add_mul_X {K m : ℕ} (v : Fin K → ℝ) (hm : m ≤ K) :
    esp m v = (∏ k : Fin K, (1 + C (v k) * X)).coeff m := by
  have hpoly : ∑ i ∈ range (K + 1), C (esp i v) * X ^ i = ∏ k : Fin K, (1 + C (v k) * X) := by
    apply Polynomial.funext
    intro t
    rw [eval_finsetSum, eval_prod]
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    exact esp_generating_function v t
  rw [← hpoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_eq_single m]
  · simp
  · intro i _ hne; simp [hne.symm]
  · intro hnot; exact False.elim (hnot (mem_range.mpr (Nat.lt_succ_of_le hm)))

/-- Reconstruction of $\mathcal{D}_{H-1,K-1}(v^{\setminus k})$ directly from row $k$ of the PESP
matrix `partialEspMatrix v`. -/
noncomputable def pespDenomVal (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ m : Fin K, risingFactorial (-((H - 1 : ℕ) : ℝ)) (K - 1 - m.1) * partialEspMatrix v k m

theorem pespDenomVal_def (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    pespDenomVal H v k =
      ∑ m : Fin K, risingFactorial (-((H - 1 : ℕ) : ℝ)) (K - 1 - m.1) *
        partialEspMatrix v k m := by rfl

/-- Exact equality `pespDenomVal H v k = denomVal (H - 1) (K - 1) (deleteAt v k)` for
$1 \le K$. -/
theorem pespDenomVal_eq_denomVal {H K : ℕ} (hK : 1 ≤ K) (v : Fin K → ℝ) (k : Fin K) :
    pespDenomVal H v k = denomVal (H - 1) (K - 1) (deleteAt v k) := by
  rw [pespDenomVal_def, denomVal_def, Nat.sub_add_cancel hK]
  simp_rw [partialEspMatrix_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ risingFactorial (-((H - 1 : ℕ) : ℝ)) (K - 1 - m) * partialEspCol v m k) K]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [partialEspCol_eq_esp_deleteAt]

/-- Reconstruction of the normalized optimal odds directly from `pespDenomVal`. -/
theorem normalizedOdds_eq_pesp {H K : ℕ} (hK : 1 ≤ K) (v : Fin K → ℝ) (k : Fin K) :
    normalizedOdds H v k = pespDenomVal H v k / ∑ j : Fin K, pespDenomVal H v j := by
  simp_rw [normalizedOdds_apply, pespDenomVal_eq_denomVal hK]

/-- Triangular term count $\sum_{m=0}^K (m + 1)$ for computing $\mathcal{F}_{H,s}$ coefficients
and quadratic-in-$K$ per-round arithmetic bounds independent of $T$. -/
theorem perStepPolyOps_le_three_mul_sq {K : ℕ} (hK : 1 ≤ K) :
    (∑ m ∈ range (K + 1), (m + 1)) ≤ 3 * K ^ 2 ∧
      (K - 1) * K + K * K ≤ 2 * K ^ 2 := by
  have h2sum : ∀ n : ℕ, 2 * ∑ m ∈ range (n + 1), (m + 1) = (n + 1) * (n + 2) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
  refine ⟨?_, by nlinarith [Nat.sub_le K 1]⟩
  have hk2 := h2sum K
  nlinarith

/-! ### 2. Comparison with Bhatt et al. (2025) for $K = 2$ (Remark 5) -/

private lemma deleteAt_fin2_zero (v : Fin 2 → ℝ) : deleteAt v 0 = ![v 1] := by
  ext i; fin_cases i; simp [deleteAt_succ]

private lemma deleteAt_fin2_one (v : Fin 2 → ℝ) : deleteAt v 1 = ![v 0] := by
  ext i; fin_cases i; simp [deleteAt_succ]

private lemma denomVal_zero_one_fin1 (a : ℝ) : denomVal 0 1 ![a] = a := by
  rw [denomVal_zero_left, esp_self, Fin.prod_univ_one]; rfl

private lemma denomVal_two_one_fin1 (a : ℝ) : denomVal 2 1 ![a] = a - 2 := by
  rw [denomVal_eq_sum_fallingFactorial, sum_range_succ, sum_range_one]
  have h1 : esp 1 ![a] = a := by rw [esp_self, Fin.prod_univ_one]; rfl
  simp [h1]; ring

private lemma normalizedOdds_fin2 (H : ℕ) (a b : ℝ) :
    normalizedOdds H ![a, b] =
      ![denomVal (H - 1) 1 ![b] / (denomVal (H - 1) 1 ![b] + denomVal (H - 1) 1 ![a]),
        denomVal (H - 1) 1 ![a] / (denomVal (H - 1) 1 ![b] + denomVal (H - 1) 1 ![a])] := by
  ext k; fin_cases k <;>
    simp [normalizedOdds_apply, Fin.sum_univ_two, deleteAt_fin2_zero, deleteAt_fin2_one]

/-- The round-2 mixture odds $\bar{r}_2(q_1) = \mathbb{E}_{X_1 \sim \mathrm{Ber}(q_1(0))}
[r_2^{\mathrm{ODG}}(X_1)]$ of Bhatt et al. (2025) at $T = 4, K = 2$. -/
noncomputable def bhattMixtureOdds (q₁ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  q₁ 0 • ![2 / 3, 1 / 3] + q₁ 1 • ![1 / 3, 2 / 3]

theorem bhattMixtureOdds_apply (q₁ : Fin 2 → ℝ) :
    bhattMixtureOdds q₁ =
      ![(1 / 3 : ℝ) * (2 * q₁ 0 + q₁ 1), (1 / 3 : ℝ) * (q₁ 0 + 2 * q₁ 1)] := by
  ext k; fin_cases k <;> simp [bhattMixtureOdds] <;> ring

private lemma nashOptimalAction_three_two_eq_normalizedOdds (s : Fin 2 → ℝ) :
    nashOptimalAction 3 (by omega) (by omega) s =
      normalizedOdds 3 (constVec 2 (largestRealRoot (biasedDenomPoly 3 s)) - s) := by
  have halg := optimal_bookmaking_algorithm (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) s
  rw [halg.2.1, ← halg.1]
  have hv := constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier
    (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) s
  exact (normalizedOdds_eq_optimalOdds (by omega)
    (denomVal_eq_zero_of_mem_bellmanParetoFrontier (by omega) hv)).symm

private lemma algoOddsSeq_four_two_step (q : Fin 4 → Fin 2 → ℝ) :
    algoOddsSeq 4 (by omega) 2 q 0 = constVec 2 (2 : ℝ)⁻¹ ∧
      algoOddsSeq 4 (by omega) 2 q 1 =
        nashOptimalAction 3 (by omega) (by omega) (vecDiv (q 0) (constVec 2 (2 : ℝ)⁻¹)) := by
  have hL4 : optimalBookmakingLoss 4 2 = 6 := by
    rw [optimalBookmakingLoss_two, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hr0 : nashOptimalAction 4 (by omega) (by omega) 0 = constVec 2 (2 : ℝ)⁻¹ := by
    have halg := optimal_bookmaking_algorithm (by omega : 1 ≤ 4) (by omega : 1 ≤ 2) (0 : Fin 2 → ℝ)
    have hv := constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier
      (by omega : 1 ≤ 4) (by omega : 1 ≤ 2) (0 : Fin 2 → ℝ)
    have hD_pos := denomVal_sub_one_deleteAt_pos_of_mem_bellmanParetoFrontier
      (by omega : 1 ≤ 4) hv (0 : Fin 2)
    rw [← optimalBookmakingLoss_def, hL4, sub_zero] at hv hD_pos
    rw [halg.2.1, ← optimalBookmakingLoss_def, hL4, sub_zero,
      ← normalizedOdds_eq_optimalOdds (by omega)
        (denomVal_eq_zero_of_mem_bellmanParetoFrontier (by omega) hv)]
    refine normalizedOdds_constVec (by omega) ?_
    simpa [deleteAt_constVec] using hD_pos.ne'
  have hseq := oddsSeq_algoBookmakerStrategy_eq_algoOddsSeq 4 (by omega) (by omega) q
  rw [algoBookmakerStrategy_eq_nashOptimalStrategy 4 (by omega) (by omega),
    nashOptimalStrategy_succ] at hseq
  refine ⟨?_, ?_⟩
  · have h0 := congrFun hseq 0
    rw [oddsSeq_cons_zero] at h0
    rw [← h0, hr0]
  · have h1 := congrFun hseq (Fin.succ 0)
    rw [oddsSeq_cons_succ, nashOptimalStrategy_succ, oddsSeq_cons_zero, hr0, zero_add] at h1
    exact h1.symm

private lemma denomVal_three_two_eval_eq (s : Fin 2 → ℝ) (x : ℝ) :
    (biasedDenomPoly 3 s).eval x =
      x ^ 2 - (6 + s 0 + s 1) * x + (6 + 3 * s 0 + 3 * s 1 + s 0 * s 1) := by
  rw [eval_biasedDenomPoly_eq_denomVal, denomVal_eq_sum_fallingFactorial]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  have h0 : esp 0 (constVec 2 x - s) = 1 := esp_zero _
  have h1 : esp 1 (constVec 2 x - s) = (x - s 0) + (x - s 1) := by
    simp [esp_def, powersetCard_one, Fin.sum_univ_two, constVec_apply]; ring
  have h2 : esp 2 (constVec 2 x - s) = (x - s 0) * (x - s 1) := by
    rw [esp_self, Fin.prod_univ_two]; simp [constVec_apply]
  have hff2 : fallingFactorial ((3 : ℕ) : ℝ) 2 = 6 := by
    rw [fallingFactorial_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, fallingFactorial_zero,
    fallingFactorial_one, hff2, h0, h1, h2]
  ring

private lemma largestRealRoot_biasedDenomPoly_three_decisive {s : Fin 2 → ℝ}
    (hs : s 0 + s 1 = 2 ∧ s 0 * s 1 = 0) :
    largestRealRoot (biasedDenomPoly 3 s) = 6 := by
  refine IsLargestRealRoot.largestRealRoot_eq ?_
  rw [isLargestRealRoot_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [denomVal_three_two_eval_eq]
    linear_combination -3 * hs.1 + hs.2
  · rw [denomVal_three_two_eval_eq] at hx
    have hfac : (x - 6) * (x - 2) = 0 := by
      linear_combination hx + (x - 3) * hs.1 - hs.2
    rcases mul_eq_zero.mp hfac with h | h <;> linarith

/-- On decisive first-round bets $q_1 \in \{\mathbf{e}_0, \mathbf{e}_1\}$ at $T = 4, K = 2$,
`algoOddsSeq` yields $r_2^{\mathrm{ODG}}((0)) = (2/3, 1/3)$ and
$r_2^{\mathrm{ODG}}((1)) = (1/3, 2/3)$, so `bhattMixtureOdds q₁` equals
$q_1(0) \cdot r_2^{\mathrm{ODG}}((0)) + q_1(1) \cdot r_2^{\mathrm{ODG}}((1))$. -/
theorem algoOddsSeq_four_two_decisive (q₁ : Fin 2 → ℝ) (q_tail : Fin 3 → Fin 2 → ℝ) :
    algoOddsSeq 4 (by omega) 2 (Fin.cons (basisVec 2 0) q_tail) 1 = ![2 / 3, 1 / 3] ∧
      algoOddsSeq 4 (by omega) 2 (Fin.cons (basisVec 2 1) q_tail) 1 = ![1 / 3, 2 / 3] ∧
      bhattMixtureOdds q₁ =
        q₁ 0 • algoOddsSeq 4 (by omega) 2 (Fin.cons (basisVec 2 0) q_tail) 1 +
          q₁ 1 • algoOddsSeq 4 (by omega) 2 (Fin.cons (basisVec 2 1) q_tail) 1 := by
  have hr0 : algoOddsSeq 4 (by omega) 2 (Fin.cons (basisVec 2 0) q_tail) 1 = ![2 / 3, 1 / 3] := by
    rw [(algoOddsSeq_four_two_step _).2, Fin.cons_zero,
      nashOptimalAction_three_two_eq_normalizedOdds]
    have hs0 : vecDiv (basisVec 2 0) (constVec 2 (2 : ℝ)⁻¹) = ![2, 0] := by
      ext i; fin_cases i <;> simp [basisVec_apply]
    rw [hs0, largestRealRoot_biasedDenomPoly_three_decisive (by simp)]
    have hv0 : constVec 2 (6 : ℝ) - ![2, 0] = ![4, 6] := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hv0, normalizedOdds_fin2, show (3 : ℕ) - 1 = 2 by rfl,
      denomVal_two_one_fin1, denomVal_two_one_fin1]
    ext k; fin_cases k <;> simp <;> norm_num
  have hr1 : algoOddsSeq 4 (by omega) 2 (Fin.cons (basisVec 2 1) q_tail) 1 = ![1 / 3, 2 / 3] := by
    rw [(algoOddsSeq_four_two_step _).2, Fin.cons_zero,
      nashOptimalAction_three_two_eq_normalizedOdds]
    have hs1 : vecDiv (basisVec 2 1) (constVec 2 (2 : ℝ)⁻¹) = ![0, 2] := by
      ext i; fin_cases i <;> simp [basisVec_apply]
    rw [hs1, largestRealRoot_biasedDenomPoly_three_decisive (by simp)]
    have hv1 : constVec 2 (6 : ℝ) - ![0, 2] = ![6, 4] := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hv1, normalizedOdds_fin2, show (3 : ℕ) - 1 = 2 by rfl,
      denomVal_two_one_fin1, denomVal_two_one_fin1]
    ext k; fin_cases k <;> simp <;> norm_num
  exact ⟨hr0, hr1, by rw [hr0, hr1]; rfl⟩

/-- Suboptimality of Bhatt et al.'s mixture strategy: at $T = 4, K = 2$ and $q_1 = (2/5, 3/5)$, the
round-2 state is $s = (4/5, 6/5)$, $\mathcal{F}_{3,s}(x) = x^2 - 8x + 324/25$ has largest root
$4 + \sqrt{76}/5$, Bhatt et al.'s mixture $\bar{r}_2(q_1) = (7/15, 8/15)$ differs from
`algoOddsSeq`, and $\bar{r}_2(q_1)$ incurs strictly higher worst-case continuation loss than
$\mathcal{V}_{3,2}(s)$. -/
theorem bhattMixtureOdds_suboptimal_example (q_tail : Fin 3 → Fin 2 → ℝ) :
    let q₁ : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let q : Fin 4 → Fin 2 → ℝ := Fin.cons q₁ q_tail
    let s : Fin 2 → ℝ := ![4 / 5, 6 / 5]
    q₁ ∈ simplex 2 ∧
      bhattMixtureOdds q₁ = ![7 / 15, 8 / 15] ∧
      (∀ x : ℝ, (biasedDenomPoly 3 s).eval x = x ^ 2 - 8 * x + 324 / 25) ∧
      opportunisticOptimalLoss 3 2 s = 4 + Real.sqrt 76 / 5 ∧
      algoOddsSeq 4 (by omega) 2 q 1 ≠ bhattMixtureOdds q₁ ∧
      bhattMixtureOdds q₁ ∈ openSimplex 2 ∧
      valueFunc 3 2 s < stepWorstCaseLoss (valueFunc 2 2) s (bhattMixtureOdds q₁) := by
  intro q₁ q s
  have hq₁_simp : q₁ ∈ simplex 2 := mem_simplex_iff.mpr ⟨fun k ↦ by
    fin_cases k <;> dsimp [q₁] <;> norm_num, by simp [q₁, Fin.sum_univ_two]; norm_num⟩
  have hbhatt_val : bhattMixtureOdds q₁ = ![7 / 15, 8 / 15] := by
    rw [bhattMixtureOdds_apply]; ext k; fin_cases k <;> simp [q₁] <;> norm_num
  have hpoly : ∀ x : ℝ, (biasedDenomPoly 3 s).eval x = x ^ 2 - 8 * x + 324 / 25 := fun x ↦ by
    rw [denomVal_three_two_eval_eq]; simp [s]; ring
  have hroot : largestRealRoot (biasedDenomPoly 3 s) = 4 + Real.sqrt 76 / 5 := by
    refine IsLargestRealRoot.largestRealRoot_eq ?_
    rw [isLargestRealRoot_iff]
    simp_rw [hpoly]
    refine ⟨by linear_combination (1 / 25 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 76),
      fun x hx ↦ ?_⟩
    have hsq25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have habs : |x - 4| = Real.sqrt 76 / 5 := by
      rw [← Real.sqrt_sq_eq_abs, show (x - 4) ^ 2 = 76 / 25 by linarith,
        Real.sqrt_div (by norm_num), hsq25]
    linarith [le_abs_self (x - 4)]
  have hloss : opportunisticOptimalLoss 3 2 s = 4 + Real.sqrt 76 / 5 := by
    rw [opportunisticOptimalLoss_eq_largestRealRoot 3 (by omega), hroot]
  have hs_eq : vecDiv q₁ (constVec 2 (2 : ℝ)⁻¹) = s := by
    ext k; fin_cases k <;> simp [q₁, s] <;> norm_num
  have hsqrt76_pos : 0 < Real.sqrt 76 := Real.sqrt_pos.mpr (by norm_num)
  have halgo_eq : algoOddsSeq 4 (by omega) 2 q 1 =
      normalizedOdds 3 (constVec 2 (4 + Real.sqrt 76 / 5) - s) := by
    rw [(algoOddsSeq_four_two_step q).2, show q 0 = q₁ from rfl, hs_eq,
      nashOptimalAction_three_two_eq_normalizedOdds, hroot]
  have hnash_eq : nashOptimalAction 3 (by omega) (by omega) s =
      algoOddsSeq 4 (by omega) 2 q 1 := by
    rw [(algoOddsSeq_four_two_step q).2, show q 0 = q₁ from rfl, hs_eq]
  have hne : algoOddsSeq 4 (by omega) 2 q 1 ≠ bhattMixtureOdds q₁ := by
    rw [halgo_eq, hbhatt_val]
    intro heq
    have h0 := congrFun heq 0
    have hv : constVec 2 (4 + Real.sqrt 76 / 5) - s =
        ![16 / 5 + Real.sqrt 76 / 5, 14 / 5 + Real.sqrt 76 / 5] := by
      ext k; fin_cases k <;> simp [s] <;> ring
    rw [hv, normalizedOdds_fin2, show (3 : ℕ) - 1 = 2 by rfl,
      denomVal_two_one_fin1, denomVal_two_one_fin1] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hden : (14 / 5 + Real.sqrt 76 / 5 - 2) + (16 / 5 + Real.sqrt 76 / 5 - 2) ≠ 0 := by
      linarith
    rw [div_eq_div_iff hden (by norm_num)] at h0
    have hsqrt10 : Real.sqrt 76 = 10 := by linarith
    have hsq : (Real.sqrt 76) ^ 2 = 10 ^ 2 := congrArg (· ^ 2) hsqrt10
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hbhatt_open : bhattMixtureOdds q₁ ∈ openSimplex 2 := by
    rw [hbhatt_val]
    exact mem_openSimplex_iff.mpr ⟨fun k ↦ by fin_cases k <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  have hneq_val : stepWorstCaseLoss (valueFunc 2 2) s (bhattMixtureOdds q₁) ≠ valueFunc 3 2 s := by
    intro heq
    apply hne
    rw [← hnash_eq]
    exact (eq_nashOptimalAction_of_stepWorstCaseLoss_eq (H := 3) (K := 2) (by omega) (by omega)
      hbhatt_open heq).symm
  exact ⟨hq₁_simp, hbhatt_val, hpoly, hloss, hne, hbhatt_open,
    lt_of_le_of_ne' (valueFunc_succ_le_stepWorstCaseLoss (by omega) 2 s hbhatt_open) hneq_val⟩

/-! ### 3. Approximate Root Oracle and Printed Algorithm 3 Erratum Counterexamples -/

/-- An $\varepsilon$-approximate maximal real root oracle $\mathbf{O}_\varepsilon$: returns `⊤`
if `realRoots P` is empty, and otherwise returns a real number within open tolerance $\varepsilon$
of `largestRealRoot P`. -/
structure ApproxRootOracle (ε : ℝ) where
  /-- Oracle query returning an extended real root approximation or `⊤`. -/
  call : ℝ[X] → EReal
  /-- Returns `⊤` when the input polynomial has no real roots. -/
  call_eq_top_of_empty : ∀ P : ℝ[X], ¬ (realRoots P).Nonempty → call P = ⊤
  /-- When `P` has a real root, returns `x : ℝ` with `|x - largestRealRoot P| < ε`. -/
  call_approx_of_nonempty : ∀ P : ℝ[X], (realRoots P).Nonempty →
    ∃ x : ℝ, call P = (x : EReal) ∧ |x - largestRealRoot P| < ε

/-- Real extraction of an `ApproxRootOracle` query (`(O.call P).toReal`). -/
noncomputable def oracleReal {ε : ℝ} (O : ApproxRootOracle ε) (P : ℝ[X]) : ℝ :=
  (O.call P).toReal

theorem oracleReal_biasedDenomPoly_bounds {H K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (O : ApproxRootOracle ε) (s : Fin K → ℝ) :
    opportunisticOptimalLoss H K s <
        oracleReal O (biasedDenomPoly H (s + constVec K ε)) ∧
      oracleReal O (biasedDenomPoly H (s + constVec K ε)) <
        opportunisticOptimalLoss H K s + 2 * ε := by
  have hroot := isLargestRealRoot_biasedDenomPoly_opportunisticOptimalLoss (H := H) hK
    (s + constVec K ε)
  have hne : (realRoots (biasedDenomPoly H (s + constVec K ε))).Nonempty :=
    ⟨opportunisticOptimalLoss H K (s + constVec K ε),
      mem_realRoots_iff.mpr (isLargestRealRoot_iff.mp hroot).1⟩
  obtain ⟨x, hx_call, hx_abs⟩ := O.call_approx_of_nonempty _ hne
  have hx_eq : oracleReal O (biasedDenomPoly H (s + constVec K ε)) = x := by
    rw [oracleReal, hx_call, EReal.toReal_coe]
  rw [hx_eq]
  rw [← opportunisticOptimalLoss_eq_largestRealRoot H hK (s + constVec K ε),
    opportunisticOptimalLoss_add_constVec hK H s ε] at hx_abs
  rw [abs_lt] at hx_abs
  exact ⟨by linarith, by linarith⟩

/-- Single step of the printed oracle bookmaking pseudocode, which shifts
$s \gets s + \varepsilon\mathbf{1}_K$ in-place on non-decisive rounds before
$v \gets L\mathbf{1}_K - s$. -/
noncomputable def printedOracleStep (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) : (Fin K → ℝ) × ℝ :=
  let s₁ := s + vecDiv q r
  @ite _ (q ∈ stdBasis K) (Classical.propDecidable _)
    (s₁, L)
    (let s₂ := s₁ + constVec K ε
     (s₂, oracleReal O (biasedDenomPoly H s₂)))

theorem printedOracleStep_of_mem (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) (hq : q ∈ stdBasis K) :
    printedOracleStep H O s L r q = (s + vecDiv q r, L) := by
  dsimp only [printedOracleStep]; split_ifs; rfl

theorem printedOracleStep_of_not_mem (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) (hq : q ∉ stdBasis K) :
    printedOracleStep H O s L r q =
      (s + vecDiv q r + constVec K ε,
        oracleReal O (biasedDenomPoly H (s + vecDiv q r + constVec K ε))) := by
  dsimp only [printedOracleStep]; split_ifs; rfl

/-- Explicit forward trace of the printed oracle bookmaking pseudocode starting from state $s$ and
loss estimate $L$, normalizing output odds by $\|r\|_1 = \sum_{j=1}^K |r(j)|$. -/
noncomputable def printedOracleOddsSeqFrom {ε : ℝ} (O : ApproxRootOracle ε) :
    (H : ℕ) → {K : ℕ} → (Fin K → ℝ) → ℝ → (Fin K → ℝ) → (Fin (H + 1) → Fin K → ℝ) →
      Fin (H + 1) → Fin K → ℝ
  | 0, _, _, _, r, _ => fun _ ↦ r
  | H + 1, K, s, L, r, q =>
      let st := printedOracleStep (H + 1) O s L r (q 0)
      let v' := constVec K st.2 - st.1
      let r' : Fin K → ℝ := fun k ↦
        denomVal H (K - 1) (deleteAt v' k) / ∑ j : Fin K, |denomVal H (K - 1) (deleteAt v' j)|
      Fin.cons r (printedOracleOddsSeqFrom O H st.1 st.2 r' (Fin.tail q))

private lemma l1NormalizedOdds_fin2 (H : ℕ) (a b : ℝ) :
    (fun k : Fin 2 ↦ denomVal H 1 (deleteAt ![a, b] k) /
        ∑ j : Fin 2, |denomVal H 1 (deleteAt ![a, b] j)|) =
      ![denomVal H 1 ![b] / (|denomVal H 1 ![b]| + |denomVal H 1 ![a]|),
        denomVal H 1 ![a] / (|denomVal H 1 ![b]| + |denomVal H 1 ![a]|)] := by
  ext k; fin_cases k <;>
    simp [Fin.sum_univ_two, deleteAt_fin2_zero, deleteAt_fin2_one]

/-- Forward odds sequence of the printed oracle bookmaking pseudocode initializing
$s \gets \varepsilon\mathbf{1}_K$ and $L \gets \mathbf{O}_\varepsilon(\mathcal{F}_{T,s})$. -/
noncomputable def printedOracleOddsSeq {ε : ℝ} (O : ApproxRootOracle ε) (T : ℕ) (hT : 1 ≤ T)
    (K : ℕ) (q : Fin T → Fin K → ℝ) (t : Fin T) : Fin K → ℝ :=
  let s₀ := constVec K ε
  let L₀ := oracleReal O (biasedDenomPoly T s₀)
  printedOracleOddsSeqFrom O (T - 1) s₀ L₀ (constVec K (K : ℝ)⁻¹)
    (fun i ↦ q (i.cast (Nat.sub_add_cancel hT))) (t.cast (Nat.sub_add_cancel hT).symm)

private noncomputable def mkFixedOracle (ε : ℝ) (hε : 0 < ε) (P₀ : ℝ[X]) (x₀ : ℝ)
    (hx₀ : (realRoots P₀).Nonempty → |x₀ - largestRealRoot P₀| < ε) :
    ApproxRootOracle ε where
  call P := by
    classical
    exact if (realRoots P).Nonempty then
      if P = P₀ then (x₀ : EReal) else (largestRealRoot P : EReal) else ⊤
  call_eq_top_of_empty P h := by simp [h]
  call_approx_of_nonempty P h := by
    by_cases hP : P = P₀
    · subst hP; exact ⟨x₀, by simp [h], hx₀ h⟩
    · exact ⟨largestRealRoot P, by simp [h, hP], by simpa using hε⟩

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_⟩
  · simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
  · rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Erratum counterexample for the printed oracle bookmaking pseudocode: at $T = 2, K = 2$ against
decisive bets $q = (\mathbf{e}_0, \mathbf{e}_1)$ (zero non-decisive rounds), valid
$\varepsilon$-approximate oracles exist for both $\varepsilon = 1/10$ and $\varepsilon = 5/2$ whose
odds stay inside `openSimplex 2` while actual worst-case payout exceeds
$L^\star_{2,2} + 2\cdot 0\cdot \varepsilon$ (at $\varepsilon = 1/10$) and even exceeds
$L^\star_{2,2} + 2 T \varepsilon$ (at $\varepsilon = 5/2$, with payout $22 > 12 + \sqrt{2}$). -/
theorem printedOracleBookmaking_exceeds_bound :
    let q : Fin 2 → Fin 2 → ℝ := ![basisVec 2 0, basisVec 2 1]
    (∃ (O : ApproxRootOracle (1 / 10 : ℝ)),
      (∀ t, printedOracleOddsSeq O 2 (by omega) 2 q t ∈ openSimplex 2) ∧
      optimalBookmakingLoss 2 2 + 2 * (0 : ℝ) * (1 / 10 : ℝ) <
        ∑ t : Fin 2, q t 1 / printedOracleOddsSeq O 2 (by omega) 2 q t 1) ∧
    (∃ (O : ApproxRootOracle (5 / 2 : ℝ)),
      (∀ t, printedOracleOddsSeq O 2 (by omega) 2 q t ∈ openSimplex 2) ∧
      optimalBookmakingLoss 2 2 + 2 * (2 : ℝ) * (5 / 2 : ℝ) <
        ∑ t : Fin 2, q t 1 / printedOracleOddsSeq O 2 (by omega) 2 q t 1) := by
  intro q
  have hloss22 : optimalBookmakingLoss 2 2 = 2 + Real.sqrt 2 := by
    rw [optimalBookmakingLoss_two]; norm_num
  have h1_lt_s2 : (1 : ℝ) < Real.sqrt 2 := sqrt_two_bounds.1
  have hs2_lt_2 : Real.sqrt 2 < 2 := sqrt_two_bounds.2
  have hdec0 : q 0 ∈ stdBasis 2 := basisVec_mem_stdBasis 2 0
  have hroot_shift : ∀ ε : ℝ,
      largestRealRoot (biasedDenomPoly 2 (constVec 2 ε)) = 2 + Real.sqrt 2 + ε := fun ε ↦ by
    rw [← opportunisticOptimalLoss_eq_largestRealRoot 2 (by omega),
      show constVec 2 ε = (0 : Fin 2 → ℝ) + constVec 2 ε by ext; simp,
      opportunisticOptimalLoss_add_constVec (by omega) 2 0 ε, ← optimalBookmakingLoss_def,
      hloss22]
  constructor
  · let P₀ := biasedDenomPoly 2 (constVec 2 (1 / 10 : ℝ))
    let O := mkFixedOracle (1 / 10 : ℝ) (by norm_num) P₀ (2 + Real.sqrt 2 + 1 / 20) fun _ ↦ by
      rw [show P₀ = biasedDenomPoly 2 (constVec 2 (1 / 10 : ℝ)) by rfl, hroot_shift, abs_lt]
      constructor <;> linarith
    have hO : oracleReal O P₀ = 2 + Real.sqrt 2 + 1 / 20 := by
      have hne : (realRoots P₀).Nonempty := ⟨opportunisticOptimalLoss 2 2 _,
        mem_realRoots_iff.mpr (isLargestRealRoot_iff.mp
          (isLargestRealRoot_biasedDenomPoly_opportunisticOptimalLoss (H := 2) (K := 2)
            (by omega) _)).1⟩
      dsimp only [oracleReal, O, mkFixedOracle]
      simp only [hne, ↓reduceIte, EReal.toReal_coe]
    have hv : constVec 2 (2 + Real.sqrt 2 + 1 / 20) -
        (constVec 2 (1 / 10 : ℝ) + vecDiv (q 0) (constVec 2 (2 : ℝ)⁻¹)) =
        ![Real.sqrt 2 - 1 / 20, 2 + Real.sqrt 2 - 1 / 20] := by
      ext k; fin_cases k <;> dsimp [q] <;> simp [basisVec_apply] <;> ring
    have hr1_eq : printedOracleOddsSeq O 2 (by omega) 2 q 1 =
        ![(2 + Real.sqrt 2 - 1 / 20) / (2 + 2 * Real.sqrt 2 - 1 / 10),
          (Real.sqrt 2 - 1 / 20) / (2 + 2 * Real.sqrt 2 - 1 / 10)] := by
      change printedOracleOddsSeqFrom O 1 (constVec 2 (1 / 10 : ℝ)) (oracleReal O P₀)
        (constVec 2 (2 : ℝ)⁻¹) q 1 = _
      rw [hO]
      dsimp only [printedOracleOddsSeqFrom]
      rw [printedOracleStep_of_mem _ _ _ _ _ _ hdec0]
      dsimp only
      rw [hv, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ, l1NormalizedOdds_fin2,
        denomVal_zero_one_fin1, denomVal_zero_one_fin1,
        abs_of_pos (by linarith), abs_of_pos (by linarith)]
      ext k; fin_cases k <;> dsimp <;> ring_nf
    have hr1_open : printedOracleOddsSeq O 2 (by omega) 2 q 1 ∈ openSimplex 2 := by
      rw [hr1_eq]
      refine mem_openSimplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩
      · fin_cases k <;> dsimp <;> exact div_pos (by linarith) (by linarith)
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
    refine ⟨O, fun t ↦ Fin.cases (constVec_inv_mem_openSimplex (by omega)) (fun i ↦ by
        rw [Fin.eq_zero i]; exact (show (Fin.succ 0 : Fin 2) = 1 from rfl) ▸ hr1_open) t, ?_⟩
    rw [Fin.sum_univ_two, hr1_eq, hloss22]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one,
      basisVec_ne 2 (by decide : (1 : Fin 2) ≠ 0), basisVec_self, zero_div, zero_add, one_div,
      inv_div]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · let P₀ := biasedDenomPoly 2 (constVec 2 (5 / 2 : ℝ))
    let O := mkFixedOracle (5 / 2 : ℝ) (by norm_num) P₀ (23 / 5) fun _ ↦ by
      rw [show P₀ = biasedDenomPoly 2 (constVec 2 (5 / 2 : ℝ)) by rfl, hroot_shift, abs_lt]
      constructor <;> linarith
    have hO : oracleReal O P₀ = 23 / 5 := by
      have hne : (realRoots P₀).Nonempty := ⟨opportunisticOptimalLoss 2 2 _,
        mem_realRoots_iff.mpr (isLargestRealRoot_iff.mp
          (isLargestRealRoot_biasedDenomPoly_opportunisticOptimalLoss (H := 2) (K := 2)
            (by omega) _)).1⟩
      dsimp only [oracleReal, O, mkFixedOracle]
      simp only [hne, ↓reduceIte, EReal.toReal_coe]
    have hv : constVec 2 (23 / 5 : ℝ) -
        (constVec 2 (5 / 2 : ℝ) + vecDiv (q 0) (constVec 2 (2 : ℝ)⁻¹)) = ![1 / 10, 21 / 10] := by
      ext k; fin_cases k <;> dsimp [q] <;> simp [basisVec_apply] <;> norm_num
    have hr1_eq : printedOracleOddsSeq O 2 (by omega) 2 q 1 = ![21 / 22, 1 / 22] := by
      change printedOracleOddsSeqFrom O 1 (constVec 2 (5 / 2 : ℝ)) (oracleReal O P₀)
        (constVec 2 (2 : ℝ)⁻¹) q 1 = _
      rw [hO]
      dsimp only [printedOracleOddsSeqFrom]
      rw [printedOracleStep_of_mem _ _ _ _ _ _ hdec0]
      dsimp only
      rw [hv, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ, l1NormalizedOdds_fin2,
        denomVal_zero_one_fin1, denomVal_zero_one_fin1]
      ext k; fin_cases k <;> simp <;> norm_num
    refine ⟨O, fun t ↦ Fin.cases (constVec_inv_mem_openSimplex (by omega)) (fun i ↦ by
        rw [Fin.eq_zero i, show (Fin.succ 0 : Fin 2) = 1 from rfl, hr1_eq]
        exact mem_openSimplex_iff.mpr ⟨fun k ↦ by fin_cases k <;> norm_num,
          by simp [Fin.sum_univ_two]; norm_num⟩) t, ?_⟩
    rw [Fin.sum_univ_two, hr1_eq, hloss22]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one,
      basisVec_ne 2 (by decide : (1 : Fin 2) ≠ 0), basisVec_self, zero_div, zero_add]
    linarith

/-- Erratum counterexample showing `printedOracleOddsSeq` can leave `simplex 2`: at
$T = 2, K = 2, \varepsilon = 3$ with decisive bets $q = (\mathbf{e}_0, \mathbf{e}_1)$, a valid
oracle response $L_1 = 4$ yields $v(0) = -1, v(1) = 1$, raw weights $(1, -1)$ with $\|r\|_1 = 2$,
and $\ell_1$-normalized output $r_2 = r / \|r\|_1 = (1/2, -1/2) \notin \Delta^1$ (`-1/2 < 0`). -/
theorem printedOracleBookmaking_leaves_simplex :
    ∃ (O : ApproxRootOracle (3 : ℝ)),
      let q : Fin 2 → Fin 2 → ℝ := ![basisVec 2 0, basisVec 2 1]
      printedOracleOddsSeq O 2 (by omega) 2 q 1 = ![1 / 2, -1 / 2] ∧
        printedOracleOddsSeq O 2 (by omega) 2 q 1 ∉ simplex 2 := by
  have hs2_lt_2 : Real.sqrt 2 < 2 := sqrt_two_bounds.2
  let P₀ := biasedDenomPoly 2 (constVec 2 (3 : ℝ))
  let O := mkFixedOracle (3 : ℝ) (by norm_num) P₀ 4 fun _ ↦ by
    have hroot : largestRealRoot P₀ = 2 + Real.sqrt 2 + 3 := by
      rw [← opportunisticOptimalLoss_eq_largestRealRoot 2 (by omega),
        show constVec 2 (3 : ℝ) = (0 : Fin 2 → ℝ) + constVec 2 (3 : ℝ) by ext; simp,
        opportunisticOptimalLoss_add_constVec (by omega) 2 0 3, ← optimalBookmakingLoss_def,
        optimalBookmakingLoss_two]
      norm_num
    rw [hroot, abs_lt]; constructor <;> linarith [Real.sqrt_nonneg 2]
  have hO : oracleReal O P₀ = 4 := by
    have hne : (realRoots P₀).Nonempty := ⟨opportunisticOptimalLoss 2 2 _,
      mem_realRoots_iff.mpr (isLargestRealRoot_iff.mp
        (isLargestRealRoot_biasedDenomPoly_opportunisticOptimalLoss (H := 2) (K := 2)
          (by omega) _)).1⟩
    dsimp only [oracleReal, O, mkFixedOracle]
    simp only [hne, ↓reduceIte, EReal.toReal_coe]
  let q : Fin 2 → Fin 2 → ℝ := ![basisVec 2 0, basisVec 2 1]
  have hdec0 : q 0 ∈ stdBasis 2 := basisVec_mem_stdBasis 2 0
  have hv : constVec 2 (4 : ℝ) -
      (constVec 2 (3 : ℝ) + vecDiv (q 0) (constVec 2 (2 : ℝ)⁻¹)) = ![-1, 1] := by
    ext k; fin_cases k <;> dsimp [q] <;> simp [basisVec_apply] <;> norm_num
  have hr1 : printedOracleOddsSeq O 2 (by omega) 2 q 1 = ![1 / 2, -1 / 2] := by
    change printedOracleOddsSeqFrom O 1 (constVec 2 (3 : ℝ)) (oracleReal O P₀)
      (constVec 2 (2 : ℝ)⁻¹) q 1 = _
    rw [hO]
    dsimp only [printedOracleOddsSeqFrom]
    rw [printedOracleStep_of_mem _ _ _ _ _ _ hdec0]
    dsimp only
    rw [hv, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ, l1NormalizedOdds_fin2,
      denomVal_zero_one_fin1, denomVal_zero_one_fin1]
    ext k; fin_cases k <;> simp <;> norm_num
  refine ⟨O, hr1, fun hmem ↦ ?_⟩
  have hnonneg := (mem_simplex_iff.mp hmem).1 1
  rw [hr1] at hnonneg
  norm_num at hnonneg

end Papers.arxiv_2506_16253
