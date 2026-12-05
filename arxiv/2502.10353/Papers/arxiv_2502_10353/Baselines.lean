module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10353.Defs
public import Papers.arxiv_2502_10353.AssignmentLP
public import PaperLib.Probability.Combinatorics.BipartiteRandomMatching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Baseline Analyses: Offer-One Robustness and Offer-All Contention

This module formalizes Proposition 2 (`prop:robustness_main`) and Proposition 3
(`prop:offer_all_poor`) from `arXiv:2502.10353v3` (`sections/complexity.tex` and
`appendix/baseline_proofs.tex`); Example 1 (`ex:value-of-choice`) is formalized in
`Papers.«arxiv-2502.10353».Examples`:

1. **Proposition 2 (`prop:robustness_main`) — Offer-One upper bound** (`prop_robustness_upper`):
   under any mean-zero perturbation supported on the $\varepsilon$-ball around
   $\hat{\boldsymbol{\theta}}$, the expected regret of Offer-One against the omniscient
   benchmark is at most $2 \varepsilon \min(C, N)$.
2. **Proposition 2 (`prop:robustness_main`) — Offer-One lower bound**
   (`prop_robustness_lower_explicit`, `prop_robustness_lower`): when $\varepsilon < 1/2$ and
   $N > C \ge 1$, a uniform random bipartite perturbation instance forces regret
   $(\varepsilon - \gamma - 2 \varepsilon \cdot 138 C^3 2^{-C}) C$, yielding
   $(\varepsilon - o(1)) C$ as $C \to \infty$.
3. **Proposition 3 (`prop:offer_all_poor`) — Failure of Offer-All** (`prop_offer_all_poor`): for
   any $\alpha \in (0, 1)$, capacity contention drives the Offer-All to $\mathrm{OPT}$ ratio
   below $\alpha$.
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix ENNReal

public noncomputable section

private lemma pmf_fintype_sum_toReal {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    ∑ ω : Ω, (P ω).toReal = 1 := by
  have h := congrArg ENNReal.toReal ((tsum_fintype (fun ω ↦ P ω)).symm.trans P.tsum_coe)
  rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun ω _ ↦ P.apply_ne_top ω)] at h

private lemma pmf_summable_toReal {Ω : Type*} (P : PMF Ω) :
    Summable (fun ω ↦ (P ω).toReal) :=
  ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)

private lemma pmf_tsum_toReal {Ω : Type*} (P : PMF Ω) : ∑' ω, (P ω).toReal = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun ω ↦ P.apply_ne_top ω)
  rw [P.tsum_coe, ENNReal.toReal_one] at h; exact h.symm

private lemma pmf_summable_of_bound {Ω : Type*} (P : PMF Ω) (f : Ω → ℝ) {B : ℝ}
    (hf : ∀ ω, P ω ≠ 0 → |f ω| ≤ B) : Summable (fun ω ↦ (P ω).toReal * f ω) := by
  refine Summable.of_norm_bounded ((pmf_summable_toReal P).mul_right B) fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases h0 : P ω = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (hf ω h0) ENNReal.toReal_nonneg

/-! ## Section 1: Matching Welfare Decomposition and Offer-One Upper Bound -/

/-- For any integral capacitated matching `X`, relative realized welfare decomposes as the sum of
positive parts of utility advantages over matched pairs. -/
theorem relRealizedWelfare_eq_sum_max_of_matching {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ =
      ∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j := by
  rw [relRealizedWelfare_eq_menuLPVal_of_matching tie θ hX σ]
  have hXf := hX.isCapLPFeasible; have hXb := hX.isBinaryMenu
  refine le_antisymm ?_ ?_
  · obtain ⟨y', hy', hy'eq⟩ := exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar X
    have hy'f := hy'.isCapLPFeasible; rw [← hy'eq, lpPrimalObj_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [utilityAdvMat_apply]
    by_cases hXij : X i j = 1
    · rw [hXij, mul_one]
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) (hy'f.nonneg i j)).trans
        (mul_le_of_le_one_right (le_max_left 0 _) (hy'f.le_one i j))
    · rw [hy'f.eq_zero_of_ne_one hXij, mul_zero,
        (isBinaryMenu_iff.mp hXb i j).resolve_right hXij, mul_zero]
  · let Y : Matrix (Fin N) (Fin M) ℝ :=
      Matrix.of fun i j ↦ if X i j = 1 ∧ 0 ≤ utilityAdv θ i j then 1 else 0
    have hY_bin : IsBinaryMenu Y :=
      isBinaryMenu_iff.mpr fun i j ↦ by simp only [Y, Matrix.of_apply]; split_ifs <;> simp
    have hY_le : ∀ i j, Y i j ≤ X i j := fun i j ↦ by
      simp only [Y, Matrix.of_apply]; split_ifs with h <;> [exact h.1.ge; exact hXf.nonneg i j]
    have hY_zero : ∀ i j, X i j ≠ 1 → Y i j = 0 := fun i j hne ↦ by
      simp only [Y, Matrix.of_apply]; split_ifs with h <;> [exact absurd h.1 hne; rfl]
    have hY_feas : IsIntegralCapMatching cBar X Y :=
      isIntegralCapMatching_iff.mpr ⟨isCapLPFeasible_iff.mpr ⟨fun i j ↦ hY_bin.entry_nonneg i j,
        hY_zero, fun i ↦ (Finset.sum_le_sum fun j _ ↦ hY_le i j).trans (hXf.row_sum_le i),
        fun j ↦ (Finset.sum_le_sum fun i _ ↦ hY_le i j).trans (hXf.col_sum_le j)⟩, hY_bin⟩
    have hobj : (∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j) =
        lpPrimalObj (utilityAdvMat θ) Y := by
      rw [lpPrimalObj_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [utilityAdvMat_apply, Y, Matrix.of_apply]
      rcases isBinaryMenu_iff.mp hXb i j with h0 | h1
      · simp [h0]
      · by_cases ha : 0 ≤ utilityAdv θ i j
        · simp [h1, ha]
        · simp [h1, ha, max_eq_left (lt_of_not_ge ha).le]
    rw [hobj]; exact lpPrimalObj_le_menuLPVal_of_integral hY_feas

/-- Expected welfare of an integral capacitated matching `X` decomposes into total exit utility plus
the sum of positive utility-advantage parts over offered edges. -/
theorem expectedWelfareOrder_eq_exit_add_sum_max_of_matching {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θ X cBar D =
      ∑ i : Fin N, θ i (exitOpt M) +
        ∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j := by
  have h := expectedWelfareOrder_sub_exit_eq tie θ X cBar D
  simp_rw [relRealizedWelfare_eq_sum_max_of_matching tie θ hX, ← Finset.sum_mul,
    pmf_fintype_sum_toReal, one_mul] at h
  linarith

private lemma omniscientOpt_eq_of_optMatching {N M k : ℕ} (hk : 1 ≤ k) (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (D : PMF (Equiv.Perm (Fin N)))
    {X : Matrix (Fin N) (Fin M) ℝ} (hX : IsIntegralCapMatching cBar (allMenu N M) X)
    (hXopt : lpPrimalObj (utilityAdvMat θ) X = menuLPVal (utilityAdvMat θ) cBar (allMenu N M)) :
    omniscientOpt tie θ cBar k D = expectedWelfareOrder tie θ X cBar D := by
  have hXf := hX.isCapLPFeasible; have hXb := hX.isBinaryMenu
  have hfeas : IsFeasibleMenu k X := isFeasibleMenu_iff.mpr ⟨hXb, fun i ↦ by
    rw [menuSize_def]; exact (hXf.row_sum_le i).trans (by exact_mod_cast hk)⟩
  have h1 := expectedWelfareOrder_le_omniscientOpt tie θ hfeas (cBar := cBar) D
  have h2 := omniscientOpt_eq_menuLPVal_allMenu_add_exit tie θ cBar hk D
  have h3 := expectedWelfareOrder_sub_exit_eq tie θ X cBar D
  simp_rw [relRealizedWelfare_eq_menuLPVal_of_matching tie θ hX, ← Finset.sum_mul,
    pmf_fintype_sum_toReal, one_mul] at h3
  have hX_self : IsIntegralCapMatching cBar X X :=
    isIntegralCapMatching_iff.mpr ⟨isCapLPFeasible_iff.mpr
      ⟨hXf.nonneg, fun _ _ h ↦ (isBinaryMenu_iff.mp hXb _ _).resolve_right h,
        hXf.row_sum_le, hXf.col_sum_le⟩, hXb⟩
  have h4 := lpPrimalObj_le_menuLPVal_of_integral (w := utilityAdvMat θ) hX_self
  linarith

private lemma matching_card_le_min {N M : ℕ} {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) :
    (∑ i : Fin N, ∑ j : Fin M, X i j) ≤ min (totalCap cBar : ℝ) (N : ℝ) := by
  have hXf := hX.isCapLPFeasible
  refine le_min ?_ ?_
  · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ X i j),
      totalCap_def, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ ↦ hXf.col_sum_le j
  · exact (Finset.sum_le_sum fun i _ ↦ hXf.row_sum_le i).trans (by simp)

private lemma expectedWelfareOrder_matching_bound {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) (D : PMF (Equiv.Perm (Fin N)))
    {K : ℝ} (hK : 0 ≤ K) (hθ : ∀ i j, |θ i j| ≤ K) :
    |expectedWelfareOrder tie θ X cBar D| ≤ (N : ℝ) * K + (N : ℝ) * (M : ℝ) * (2 * K) := by
  have hXf := hX.isCapLPFeasible
  rw [expectedWelfareOrder_eq_exit_add_sum_max_of_matching tie θ hX D]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hθ i (exitOpt M)).trans (by simp))
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
    calc ∑ i : Fin N, ∑ j : Fin M, |max 0 (utilityAdv θ i j) * X i j|
        ≤ ∑ _i : Fin N, ∑ _j : Fin M, 2 * K := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hXf.nonneg i j), abs_of_nonneg (le_max_left 0 _)]
          have h1 := hθ i (providerOpt j); have h2 := hθ i (exitOpt M)
          have hadv : |utilityAdv θ i j| ≤ 2 * K := by
            rw [utilityAdv_def]; exact (abs_sub _ _).trans (by linarith)
          exact (mul_le_mul_of_nonneg_right
            (max_le (by positivity) ((le_abs_self _).trans hadv)) (hXf.nonneg i j)).trans
            (mul_le_of_le_one_right (by positivity) (hXf.le_one i j))
      _ = (N : ℝ) * (M : ℝ) * (2 * K) := by simp [mul_assoc]

private lemma tsum_exit_diff_eq_zero {N M : ℕ} {Ω : Type*} (P : PMF Ω)
    (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
    {K : ℝ} (hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K)
    (h_mean : ∀ i j, (∑' ω, (P ω).toReal * θ_ω ω i j) = θHat i j) :
    (∑' ω, (P ω).toReal * (∑ i : Fin N, θ_ω ω i (exitOpt M) - ∑ i : Fin N, θHat i (exitOpt M))) =
      0 := by
  have hs : ∀ i, Summable (fun ω ↦ (P ω).toReal * θ_ω ω i (exitOpt M)) := fun i ↦
    pmf_summable_of_bound P _ fun ω hω ↦ hK_ω ω hω i (exitOpt M)
  have hsub : ∀ ω, (P ω).toReal *
      (∑ i : Fin N, θ_ω ω i (exitOpt M) - ∑ i : Fin N, θHat i (exitOpt M)) =
      ∑ i : Fin N, ((P ω).toReal * θ_ω ω i (exitOpt M) - (P ω).toReal * θHat i (exitOpt M)) :=
    fun ω ↦ by rw [← Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; ext i; ring
  simp_rw [hsub]
  rw [Summable.tsum_finsetSum fun i _ ↦ (hs i).sub ((pmf_summable_toReal P).mul_right _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hs i).tsum_sub ((pmf_summable_toReal P).mul_right _), h_mean i (exitOpt M),
    tsum_mul_right, pmf_tsum_toReal P, one_mul, sub_self]

private lemma summable_exit_diff {N M : ℕ} {Ω : Type*} (P : PMF Ω)
    (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
    {K : ℝ} (hK_hat : ∀ i j, |θHat i j| ≤ K)
    (hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K) :
    Summable (fun ω ↦ (P ω).toReal *
      (∑ i : Fin N, θ_ω ω i (exitOpt M) - ∑ i : Fin N, θHat i (exitOpt M))) := by
  refine pmf_summable_of_bound P _ (B := (N : ℝ) * K + (N : ℝ) * K) fun ω hω ↦ ?_
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hK_ω ω hω i (exitOpt M)
  · simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hK_hat i (exitOpt M)

private lemma robustness_upper_term1 {N M : ℕ} {Ω : Type*} (tie : TieRule N M)
    (cBar : Fin M → ℕ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) {ε K : ℝ} (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (P : PMF Ω) (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ)
    (h_supp : ∀ ω, P ω ≠ 0 → θ_ω ω ∈ uncertBall θHat ε)
    (hK_hat : ∀ i j, |θHat i j| ≤ K) (hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K)
    (h_mean : ∀ i j, (∑' ω, (P ω).toReal * θ_ω ω i j) = θHat i j)
    (D : PMF (Equiv.Perm (Fin N))) (XStar : Ω → Matrix (Fin N) (Fin M) ℝ)
    (hXStar : ∀ ω, IsIntegralCapMatching cBar (allMenu N M) (XStar ω)) :
    (∑' ω, (P ω).toReal * (expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D -
      expectedWelfareOrder tie θHat (XStar ω) cBar D)) ≤
      2 * ε * min (totalCap cBar : ℝ) (N : ℝ) := by
  let p : Ω → ℝ := fun ω ↦ (P ω).toReal
  let advDiff : Ω → ℝ := fun ω ↦ ∑ i : Fin N, ∑ j : Fin M,
    (max 0 (utilityAdv (θ_ω ω) i j) - max 0 (utilityAdv θHat i j)) * XStar ω i j
  have hs_advDiff : Summable (fun ω ↦ p ω * advDiff ω) := by
    refine pmf_summable_of_bound P advDiff (B := (N : ℝ) * (M : ℝ) * (4 * K)) fun ω hω ↦ ?_
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
    calc ∑ i : Fin N, ∑ j : Fin M,
          |(max 0 (utilityAdv (θ_ω ω) i j) - max 0 (utilityAdv θHat i j)) * XStar ω i j|
        ≤ ∑ _i : Fin N, ∑ _j : Fin M, 4 * K := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hXf := (hXStar ω).isCapLPFeasible
          rw [abs_mul, abs_of_nonneg (hXf.nonneg i j)]
          have h1 := hK_ω ω hω i (providerOpt j); have h2 := hK_ω ω hω i (exitOpt M)
          have h3 := hK_hat i (providerOpt j); have h4 := hK_hat i (exitOpt M)
          have ha1 : |utilityAdv (θ_ω ω) i j| ≤ 2 * K := by
            rw [utilityAdv_def]; exact (abs_sub _ _).trans (by linarith)
          have ha2 : |utilityAdv θHat i j| ≤ 2 * K := by
            rw [utilityAdv_def]; exact (abs_sub _ _).trans (by linarith)
          have hsub : |max 0 (utilityAdv (θ_ω ω) i j) - max 0 (utilityAdv θHat i j)| ≤ 4 * K := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (le_max_left 0 _), abs_of_nonneg (le_max_left 0 _)]
            linarith [max_le (by positivity) ((le_abs_self _).trans ha1),
              max_le (by positivity) ((le_abs_self _).trans ha2)]
          exact (mul_le_mul_of_nonneg_right hsub (hXf.nonneg i j)).trans
            (mul_le_of_le_one_right (by positivity) (hXf.le_one i j))
      _ = (N : ℝ) * (M : ℝ) * (4 * K) := by simp [mul_assoc]
  have hrew : ∀ ω, p ω * (expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D -
      expectedWelfareOrder tie θHat (XStar ω) cBar D) =
      p ω * (∑ i : Fin N, θ_ω ω i (exitOpt M) - ∑ i : Fin N, θHat i (exitOpt M)) +
        p ω * advDiff ω := fun ω ↦ by
    rw [expectedWelfareOrder_eq_exit_add_sum_max_of_matching tie (θ_ω ω) (hXStar ω) D,
      expectedWelfareOrder_eq_exit_add_sum_max_of_matching tie θHat (hXStar ω) D]
    have hdiff : (∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv (θ_ω ω) i j) * XStar ω i j) -
        (∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θHat i j) * XStar ω i j) = advDiff ω := by
      simp only [advDiff, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [← hdiff]; ring
  rw [show (∑' ω, p ω * (expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D -
      expectedWelfareOrder tie θHat (XStar ω) cBar D)) =
      (∑' ω, (p ω * (∑ i : Fin N, θ_ω ω i (exitOpt M) - ∑ i : Fin N, θHat i (exitOpt M)) +
        p ω * advDiff ω)) from tsum_congr hrew,
    (summable_exit_diff P θ_ω θHat hK_hat hK_ω).tsum_add hs_advDiff,
    tsum_exit_diff_eq_zero P θ_ω θHat hK_ω h_mean, zero_add]
  have hpt : ∀ ω, p ω * advDiff ω ≤ p ω * (2 * ε * min (totalCap cBar : ℝ) (N : ℝ)) := by
    intro ω; by_cases hω : P ω = 0
    · simp [p, hω]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hball := (mem_uncertBall_iff.mp (h_supp ω hω)).2
      calc advDiff ω
          ≤ ∑ i : Fin N, ∑ j : Fin M, (2 * ε) * XStar ω i j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ ((hXStar ω).isCapLPFeasible.nonneg i j)
            have h1 := hball i (providerOpt j); have h2 := hball i (exitOpt M)
            have hdiff : |utilityAdv (θ_ω ω) i j - utilityAdv θHat i j| ≤ 2 * ε := by
              rw [utilityAdv_def, utilityAdv_def, show (θ_ω ω i (providerOpt j) -
                θ_ω ω i (exitOpt M)) - (θHat i (providerOpt j) - θHat i (exitOpt M)) =
                (θ_ω ω i (providerOpt j) - θHat i (providerOpt j)) -
                  (θ_ω ω i (exitOpt M) - θHat i (exitOpt M)) by ring]
              exact (abs_sub _ _).trans (by linarith)
            have hadv := (le_abs_self _).trans hdiff
            rcases le_total 0 (utilityAdv (θ_ω ω) i j) with ha | ha <;>
              rcases le_total 0 (utilityAdv θHat i j) with hb | hb <;>
              simp [ha, hb] <;> linarith
        _ = 2 * ε * ∑ i : Fin N, ∑ j : Fin M, XStar ω i j := by simp_rw [← Finset.mul_sum]
        _ ≤ 2 * ε * min (totalCap cBar : ℝ) (N : ℝ) :=
            mul_le_mul_of_nonneg_left (matching_card_le_min (hXStar ω)) (by positivity)
  calc (∑' ω, p ω * advDiff ω)
      ≤ ∑' ω, p ω * (2 * ε * min (totalCap cBar : ℝ) (N : ℝ)) :=
        hs_advDiff.tsum_le_tsum hpt ((pmf_summable_toReal P).mul_right _)
    _ = 2 * ε * min (totalCap cBar : ℝ) (N : ℝ) := by
      rw [tsum_mul_right, pmf_tsum_toReal P, one_mul]

private lemma tsum_fin_sum_matrix {N M : ℕ} {Ω : Type*} (f : Fin N → Fin M → Ω → ℝ)
    (hf : ∀ i j, Summable (f i j)) :
    (∑' ω, ∑ i : Fin N, ∑ j : Fin M, f i j ω) = ∑ i : Fin N, ∑ j : Fin M, ∑' ω, f i j ω := by
  rw [Summable.tsum_finsetSum (f := fun i ω ↦ ∑ j : Fin M, f i j ω)
    fun i _ ↦ summable_sum (f := fun j ω ↦ f i j ω) fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦
    Summable.tsum_finsetSum (f := fun j ω ↦ f i j ω) fun j _ ↦ hf i j

private lemma summable_max_adv_entry {N M : ℕ} {Ω : Type*} (P : PMF Ω)
    (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K) (i : Fin N) (j : Fin M) :
    Summable (fun ω ↦ (P ω).toReal * max 0 (utilityAdv (θ_ω ω) i j)) :=
  pmf_summable_of_bound P _ (B := 2 * K) fun ω hω ↦ by
    rw [abs_of_nonneg (le_max_left 0 _)]
    have h1 := hK_ω ω hω i (providerOpt j); have h2 := hK_ω ω hω i (exitOpt M)
    exact max_le (by positivity) ((le_abs_self _).trans
      (by rw [utilityAdv_def]; exact (abs_sub _ _).trans (by linarith)))

private lemma tsum_max_adv_entry_le {N M : ℕ} {Ω : Type*} (P : PMF Ω)
    (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K)
    (h_mean : ∀ i j, (∑' ω, (P ω).toReal * θ_ω ω i j) = θHat i j)
    (i : Fin N) (j : Fin M) (x : ℝ) (hx : 0 ≤ x) :
    (∑' ω, (P ω).toReal * (max 0 (utilityAdv θHat i j) * x)) -
      (∑' ω, (P ω).toReal * (max 0 (utilityAdv (θ_ω ω) i j) * x)) ≤ 0 := by
  have hs_max := summable_max_adv_entry P θ_ω hK hK_ω i j
  have hs_p := pmf_summable_of_bound P _ fun ω hω ↦ hK_ω ω hω i (providerOpt j)
  have hs_e := pmf_summable_of_bound P _ fun ω hω ↦ hK_ω ω hω i (exitOpt M)
  have hmean_adv : (∑' ω, (P ω).toReal * utilityAdv (θ_ω ω) i j) = utilityAdv θHat i j := by
    rw [tsum_congr (fun ω ↦ by rw [utilityAdv_def, mul_sub]), hs_p.tsum_sub hs_e,
      h_mean i (providerOpt j), h_mean i (exitOpt M), utilityAdv_def]
  have hs_adv : Summable (fun ω ↦ (P ω).toReal * utilityAdv (θ_ω ω) i j) := by
    simpa only [utilityAdv_def, mul_sub] using hs_p.sub hs_e
  have hjensen : max 0 (utilityAdv θHat i j) ≤
      ∑' ω, (P ω).toReal * max 0 (utilityAdv (θ_ω ω) i j) := by
    rw [← hmean_adv]
    exact max_le (tsum_nonneg fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_left 0 _))
      (hs_adv.tsum_le_tsum
        (fun ω ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) ENNReal.toReal_nonneg) hs_max)
  have hleft : (∑' ω, (P ω).toReal * (max 0 (utilityAdv θHat i j) * x)) =
      max 0 (utilityAdv θHat i j) * x := by rw [tsum_mul_right, pmf_tsum_toReal P, one_mul]
  have hright : (∑' ω, (P ω).toReal * (max 0 (utilityAdv (θ_ω ω) i j) * x)) =
      (∑' ω, (P ω).toReal * max 0 (utilityAdv (θ_ω ω) i j)) * x := by
    rw [← hs_max.tsum_mul_right]
    exact tsum_congr fun ω ↦ by ring
  rw [hleft, hright, sub_nonpos]; exact mul_le_mul_of_nonneg_right hjensen hx

private lemma robustness_upper_term3 {N M : ℕ} {Ω : Type*} (tie : TieRule N M)
    (cBar : Fin M → ℕ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (P : PMF Ω) (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ)
    (hK_hat : ∀ i j, |θHat i j| ≤ K) (hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K)
    (h_mean : ∀ i j, (∑' ω, (P ω).toReal * θ_ω ω i j) = θHat i j)
    (D : PMF (Equiv.Perm (Fin N))) (XOne : Matrix (Fin N) (Fin M) ℝ)
    (hXOne : IsIntegralCapMatching cBar (allMenu N M) XOne) :
    (∑' ω, (P ω).toReal * (expectedWelfareOrder tie θHat XOne cBar D -
      expectedWelfareOrder tie (θ_ω ω) XOne cBar D)) ≤ 0 := by
  let g : Fin N → Fin M → Ω → ℝ := fun i j ω ↦
    (P ω).toReal * (max 0 (utilityAdv θHat i j) * XOne i j) -
      (P ω).toReal * (max 0 (utilityAdv (θ_ω ω) i j) * XOne i j)
  have hs1 : ∀ i j, Summable (fun ω ↦ (P ω).toReal * (max 0 (utilityAdv θHat i j) * XOne i j)) :=
    fun i j ↦ (pmf_summable_toReal P).mul_right (max 0 (utilityAdv θHat i j) * XOne i j)
  have hs2 : ∀ i j,
      Summable (fun ω ↦ (P ω).toReal * (max 0 (utilityAdv (θ_ω ω) i j) * XOne i j)) :=
    fun i j ↦ by
      simpa only [mul_assoc] using (summable_max_adv_entry P θ_ω hK hK_ω i j).mul_right (XOne i j)
  have hg_sum : ∀ i j, Summable (g i j) := fun i j ↦ (hs1 i j).sub (hs2 i j)
  have hs_double : Summable (fun ω ↦ ∑ i : Fin N, ∑ j : Fin M, g i j ω) :=
    summable_sum (f := fun i ω ↦ ∑ j : Fin M, g i j ω) fun i _ ↦
      summable_sum (f := fun j ω ↦ g i j ω) fun j _ ↦ hg_sum i j
  have hrew : ∀ ω, (P ω).toReal * (expectedWelfareOrder tie θHat XOne cBar D -
      expectedWelfareOrder tie (θ_ω ω) XOne cBar D) =
      (- ((P ω).toReal * (∑ i : Fin N, θ_ω ω i (exitOpt M) - ∑ i : Fin N, θHat i (exitOpt M)))) +
        ∑ i : Fin N, ∑ j : Fin M, g i j ω := fun ω ↦ by
    rw [expectedWelfareOrder_eq_exit_add_sum_max_of_matching tie θHat hXOne D,
      expectedWelfareOrder_eq_exit_add_sum_max_of_matching tie (θ_ω ω) hXOne D]
    have hsum_g : ∑ i : Fin N, ∑ j : Fin M, g i j ω =
        (P ω).toReal * ∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θHat i j) * XOne i j -
        (P ω).toReal * ∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv (θ_ω ω) i j) * XOne i j := by
      simp_rw [g, Finset.sum_sub_distrib]; congr 1
      · rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _).symm
      · rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _).symm
    rw [hsum_g]; ring
  rw [show (∑' ω, (P ω).toReal * (expectedWelfareOrder tie θHat XOne cBar D -
      expectedWelfareOrder tie (θ_ω ω) XOne cBar D)) =
      ∑' ω, ((- ((P ω).toReal * (∑ i : Fin N, θ_ω ω i (exitOpt M) -
        ∑ i : Fin N, θHat i (exitOpt M)))) + ∑ i : Fin N, ∑ j : Fin M, g i j ω)
      from tsum_congr hrew,
    (summable_exit_diff P θ_ω θHat hK_hat hK_ω).neg.tsum_add hs_double,
    tsum_neg, tsum_exit_diff_eq_zero P θ_ω θHat hK_ω h_mean, neg_zero, zero_add,
    tsum_fin_sum_matrix g hg_sum]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  rw [(hs1 i j).tsum_sub (hs2 i j)]
  exact tsum_max_adv_entry_le P θ_ω θHat hK hK_ω h_mean i j (XOne i j)
    (hXOne.isCapLPFeasible.nonneg i j)

/-- Upper bound for Offer-One: under any mean-zero perturbation supported on the
`ε`-uncertainty ball around `θHat`, the expected regret of Offer-One against the omniscient
benchmark is at most `2 * ε * min (totalCap cBar) N`. -/
theorem prop_robustness_upper {N M k : ℕ} (hk : 1 ≤ k) (tie : TieRule N M)
    (cBar : Fin M → ℕ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {Ω : Type*} (P : PMF Ω) (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ)
    (h_supp : ∀ ω, P ω ≠ 0 → θ_ω ω ∈ uncertBall θHat ε)
    (h_mean : ∀ i j, (∑' ω, (P ω).toReal * θ_ω ω i j) = θHat i j)
    (D : PMF (Equiv.Perm (Fin N))) :
    (∑' ω, (P ω).toReal *
        (omniscientOpt tie (θ_ω ω) cBar k D -
          expectedWelfareOrder tie (θ_ω ω) (offerOneMenu θHat cBar) cBar D)) ≤
      2 * ε * min (totalCap cBar : ℝ) (N : ℝ) := by
  let p : Ω → ℝ := fun ω ↦ (P ω).toReal
  let XOne := offerOneMenu θHat cBar
  have hXOne := isIntegralCapMatching_offerOneMenu θHat cBar
  let XStar : Ω → Matrix (Fin N) (Fin M) ℝ := fun ω ↦
    Classical.choose (exists_integralCapMatching_eq_menuLPVal (utilityAdvMat (θ_ω ω)) cBar
      (allMenu N M))
  have hXStar_spec : ∀ ω, IsIntegralCapMatching cBar (allMenu N M) (XStar ω) ∧
      lpPrimalObj (utilityAdvMat (θ_ω ω)) (XStar ω) =
        menuLPVal (utilityAdvMat (θ_ω ω)) cBar (allMenu N M) := fun ω ↦
    Classical.choose_spec (exists_integralCapMatching_eq_menuLPVal (utilityAdvMat (θ_ω ω)) cBar
      (allMenu N M))
  have hOPT_eq : ∀ ω, omniscientOpt tie (θ_ω ω) cBar k D =
      expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D := fun ω ↦
    omniscientOpt_eq_of_optMatching hk tie (θ_ω ω) cBar D (hXStar_spec ω).1 (hXStar_spec ω).2
  let K : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin (M + 1), |θHat i j|
  have hK : 0 ≤ K := by positivity
  have hK_hat : ∀ i j, |θHat i j| ≤ K := fun i j ↦ by
    have hle : |θHat i j| ≤ ∑ i' : Fin N, ∑ j' : Fin (M + 1), |θHat i' j'| :=
      (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (θHat i j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (θHat i' j'))
          (Finset.mem_univ i))
    linarith
  have hK_ω : ∀ ω, P ω ≠ 0 → ∀ i j, |θ_ω ω i j| ≤ K := fun ω hω i j ↦ by
    have h01 := (isUtilityMatrix_iff.mp (mem_uncertBall_iff.mp (h_supp ω hω)).1) i j
    rw [abs_of_nonneg h01.1]
    have hsum : (0 : ℝ) ≤ ∑ i' : Fin N, ∑ j' : Fin (M + 1), |θHat i' j'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [h01.2]
  have hs_opt : Summable (fun ω ↦ p ω * expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D) :=
    pmf_summable_of_bound P _ fun ω hω ↦
      expectedWelfareOrder_matching_bound tie (θ_ω ω) (hXStar_spec ω).1 D hK (hK_ω ω hω)
  have hs_hat_star : Summable (fun ω ↦ p ω * expectedWelfareOrder tie θHat (XStar ω) cBar D) :=
    pmf_summable_of_bound P _ fun ω _ ↦
      expectedWelfareOrder_matching_bound tie θHat (hXStar_spec ω).1 D hK hK_hat
  have hs_hat_one : Summable (fun ω ↦ p ω * expectedWelfareOrder tie θHat XOne cBar D) :=
    (pmf_summable_toReal P).mul_right _
  have hs_one : Summable (fun ω ↦ p ω * expectedWelfareOrder tie (θ_ω ω) XOne cBar D) :=
    pmf_summable_of_bound P _ fun ω hω ↦
      expectedWelfareOrder_matching_bound tie (θ_ω ω) hXOne D hK (hK_ω ω hω)
  have hs1 : Summable (fun ω ↦ p ω * (expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D -
      expectedWelfareOrder tie θHat (XStar ω) cBar D)) := by
        simpa [mul_sub] using hs_opt.sub hs_hat_star
  have hs2 : Summable (fun ω ↦ p ω * (expectedWelfareOrder tie θHat (XStar ω) cBar D -
      expectedWelfareOrder tie θHat XOne cBar D)) := by
        simpa [mul_sub] using hs_hat_star.sub hs_hat_one
  have hs3 : Summable (fun ω ↦ p ω * (expectedWelfareOrder tie θHat XOne cBar D -
      expectedWelfareOrder tie (θ_ω ω) XOne cBar D)) := by
        simpa [mul_sub] using hs_hat_one.sub hs_one
  have hsplit : (∑' ω, p ω * (omniscientOpt tie (θ_ω ω) cBar k D -
      expectedWelfareOrder tie (θ_ω ω) XOne cBar D)) =
      (∑' ω, p ω * (expectedWelfareOrder tie (θ_ω ω) (XStar ω) cBar D -
        expectedWelfareOrder tie θHat (XStar ω) cBar D)) +
      (∑' ω, p ω * (expectedWelfareOrder tie θHat (XStar ω) cBar D -
        expectedWelfareOrder tie θHat XOne cBar D)) +
      (∑' ω, p ω * (expectedWelfareOrder tie θHat XOne cBar D -
        expectedWelfareOrder tie (θ_ω ω) XOne cBar D)) := by
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
    exact tsum_congr fun ω ↦ by rw [hOPT_eq]; ring
  have ht1 := robustness_upper_term1 tie cBar θHat hε hK P θ_ω h_supp hK_hat hK_ω h_mean D XStar
    fun ω ↦ (hXStar_spec ω).1
  have ht2 : (∑' ω, p ω * (expectedWelfareOrder tie θHat (XStar ω) cBar D -
      expectedWelfareOrder tie θHat XOne cBar D)) ≤ 0 := by
    refine tsum_nonpos fun ω ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
    have hfeas : IsFeasibleMenu k (XStar ω) := isFeasibleMenu_iff.mpr
      ⟨(hXStar_spec ω).1.isBinaryMenu, fun i ↦ by
        rw [menuSize_def]
        exact ((hXStar_spec ω).1.isCapLPFeasible.row_sum_le i).trans (by exact_mod_cast hk)⟩
    have hle := expectedWelfareOrder_le_omniscientOpt tie θHat hfeas (cBar := cBar) D
    rw [← expectedWelfareOrder_offerOneMenu_self tie θHat cBar hk D] at hle
    exact sub_nonpos.mpr hle
  have ht3 := robustness_upper_term3 tie cBar θHat hK P θ_ω hK_hat hK_ω h_mean D XOne hXOne
  linarith

/-! ## Section 2: Offer-One Information-Theoretic Lower Bound -/

/-- Estimated utility matrix for the Offer-One lower bound: `1/2 + γ` on the `[C] × [C]`
diagonal, `1/2` off-diagonal in `[C] × [C]`, and `0` on `i ≥ C` except exit utility `1/2`. -/
def robustnessLowerThetaHat (C N : ℕ) (γ : ℝ) : Matrix (Fin N) (Fin (C + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < C then
      match optToOption j with
      | some j' => if i.1 = j'.1 then 1 / 2 + γ else 1 / 2
      | none => 0
    else
      match optToOption j with | some _ => 0 | none => 1 / 2

/-- Perturbed utility matrix indexed by a Boolean biadjacency matrix `ω : Fin C → Fin C → Bool`. -/
def robustnessLowerTheta (C N : ℕ) (ε γ : ℝ) (ω : Fin C → Fin C → Bool) :
    Matrix (Fin N) (Fin (C + 1)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < C then
      match optToOption j with
      | some j' =>
          (if i.1 = j'.1 then 1 / 2 + γ else 1 / 2) + (if ω ⟨i.1, hi⟩ j' then ε else -ε)
      | none => 0
    else
      match optToOption j with | some _ => 0 | none => 1 / 2

private lemma robustnessLowerThetaHat_isUtilityMatrix {C N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 2) : IsUtilityMatrix (robustnessLowerThetaHat C N γ) := by
  rw [isUtilityMatrix_iff]; intro i j
  unfold robustnessLowerThetaHat; simp only [Matrix.of_apply]
  rcases eq_exitOpt_or_exists_providerOpt j with rfl | ⟨j', rfl⟩
  · by_cases hi : i.1 < C <;> simp [hi]; norm_num
  · by_cases hi : i.1 < C <;> simp only [hi, optToOption_providerOpt, ↓reduceIte]
    · split_ifs <;> constructor <;> linarith
    · norm_num

private lemma robustnessLowerTheta_mem_uncertBall {C N : ℕ} {ε γ : ℝ} (hε0 : 0 ≤ ε)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2 - ε) (ω : Fin C → Fin C → Bool) :
    robustnessLowerTheta C N ε γ ω ∈ uncertBall (robustnessLowerThetaHat C N γ) ε := by
  rw [mem_uncertBall_iff, isUtilityMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · unfold robustnessLowerTheta; simp only [Matrix.of_apply]
    rcases eq_exitOpt_or_exists_providerOpt j with rfl | ⟨j', rfl⟩
    · by_cases hi : i.1 < C <;> simp [hi]; norm_num
    · by_cases hi : i.1 < C <;> simp only [hi, optToOption_providerOpt, ↓reduceDIte]
      · split_ifs <;> constructor <;> linarith
      · norm_num
  · unfold robustnessLowerTheta robustnessLowerThetaHat; simp only [Matrix.of_apply]
    rcases eq_exitOpt_or_exists_providerOpt j with rfl | ⟨j', rfl⟩
    · by_cases hi : i.1 < C <;> simp [hi, hε0]
    · by_cases hi : i.1 < C <;> simp only [hi, optToOption_providerOpt, ↓reduceDIte, ↓reduceIte]
      · simp only [add_sub_cancel_left]; split_ifs <;> simp [abs_of_nonneg hε0]
      · simp [hε0]

private lemma bipartiteUniformPMF_sum_flip {C : ℕ} (u v : Fin C) (ε : ℝ) :
    (∑ ω : Fin C → Fin C → Bool,
      (SimpleGraph.bipartiteUniformPMF C ω).toReal * (if ω u v then ε else -ε)) = 0 := by
  let flip : (Fin C → Fin C → Bool) → (Fin C → Fin C → Bool) := fun ω a b ↦
    if a = u ∧ b = v then !ω a b else ω a b
  have hinv : Function.Involutive flip := fun ω ↦ by
    funext a b; by_cases h : a = u ∧ b = v <;> simp [flip, h]
  have hsum := Equiv.sum_comp hinv.toPerm
    (fun ω ↦ (SimpleGraph.bipartiteUniformPMF C ω).toReal * (if ω u v then ε else -ε))
  have hneg : (∑ ω : Fin C → Fin C → Bool,
      (SimpleGraph.bipartiteUniformPMF C (flip ω)).toReal * (if flip ω u v then ε else -ε)) =
      -∑ ω : Fin C → Fin C → Bool,
        (SimpleGraph.bipartiteUniformPMF C ω).toReal * (if ω u v then ε else -ε) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [SimpleGraph.bipartiteUniformPMF_apply_toReal, flip]
    cases ω u v <;> simp [mul_neg]
  change (∑ ω, (SimpleGraph.bipartiteUniformPMF C (flip ω)).toReal *
      (if flip ω u v then ε else -ε)) = _ at hsum
  linarith

private lemma robustnessLowerTheta_mean_eq {C N : ℕ} (ε γ : ℝ) (i : Fin N) (j : Fin (C + 1)) :
    (∑ ω : Fin C → Fin C → Bool,
      (SimpleGraph.bipartiteUniformPMF C ω).toReal * robustnessLowerTheta C N ε γ ω i j) =
      robustnessLowerThetaHat C N γ i j := by
  have htot := pmf_fintype_sum_toReal (SimpleGraph.bipartiteUniformPMF C)
  rcases eq_exitOpt_or_exists_providerOpt j with rfl | ⟨j', rfl⟩
  · unfold robustnessLowerTheta robustnessLowerThetaHat
    simp only [Matrix.of_apply, optToOption_exitOpt]
    by_cases hi : i.1 < C
    · simp [hi]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, ← Finset.sum_mul, htot, one_mul]
  · unfold robustnessLowerTheta robustnessLowerThetaHat
    simp only [Matrix.of_apply, optToOption_providerOpt]
    by_cases hi : i.1 < C
    · simp only [hi, ↓reduceDIte, ↓reduceIte, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [htot, one_mul, bipartiteUniformPMF_sum_flip ⟨i.1, hi⟩ j' ε, add_zero]
    · simp [hi]

private lemma card_fin_lt_eq {C N : ℕ} (hCN : C ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < C).card = C := by
  have heq : Finset.univ.filter (fun i : Fin N ↦ i.1 < C) = (Finset.univ : Finset (Fin C)).map
      ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hCN⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_fin_lt_eq {C N : ℕ} (hCN : C ≤ N) (f : Fin C → ℝ) :
    (∑ i : Fin N, if hi : i.1 < C then f ⟨i.1, hi⟩ else 0) = ∑ a : Fin C, f a := by
  have h0 : (∑ i : Fin N, if hi : i.1 < C then f ⟨i.1, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < C),
        if hi : i.1 < C then f ⟨i.1, hi⟩ else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < C <;> simp [hi]
  rw [h0]
  exact Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun a _ ↦ ⟨⟨a.1, lt_of_lt_of_le a.2 hCN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
    (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])

private lemma sum_exit_robustnessLowerTheta {C N : ℕ} (hCN : C ≤ N) (ε γ : ℝ)
    (ω : Fin C → Fin C → Bool) :
    ∑ i : Fin N, robustnessLowerTheta C N ε γ ω i (exitOpt C) = (N - C : ℝ) * (1 / 2) := by
  have h1 : ∀ i : Fin N, robustnessLowerTheta C N ε γ ω i (exitOpt C) =
      if i.1 < C then 0 else 1 / 2 := fun i ↦ by
    by_cases hi : i.1 < C <;> simp [robustnessLowerTheta, hi]
  simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < C).card = N - C := by
    have hsum := Finset.card_filter_add_card_filter_not (p := fun i : Fin N ↦ i.1 < C)
      (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin, card_fin_lt_eq hCN] at hsum; omega
  rw [hc, Nat.cast_sub hCN]

private def diagMatch (C N : ℕ) : Matrix (Fin N) (Fin C) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private lemma isIntegralCapMatching_diagMatch (C N : ℕ) :
    IsIntegralCapMatching (fun _ : Fin C ↦ 1) (allMenu N C) (diagMatch C N) := by
  rw [isIntegralCapMatching_iff, isCapLPFeasible_iff, isBinaryMenu_iff]
  refine ⟨⟨fun i j ↦ by simp only [diagMatch, Matrix.of_apply]; split_ifs <;> norm_num,
    fun i j h ↦ absurd (allMenu_apply N C i j) h, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun i j ↦ by simp only [diagMatch, Matrix.of_apply]; split_ifs <;> simp⟩
  · by_cases hi : i.1 < C
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [diagMatch]
      · intro j _ hj; simp [diagMatch, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero fun j _ ↦ by
        simp [diagMatch, Nat.ne_of_gt (lt_of_lt_of_le j.2 (not_lt.mp hi))]]
      exact (zero_le_one : (0 : ℝ) ≤ 1)
  · by_cases hj : j.1 < N
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [diagMatch]
      · intro i _ hi; simp [diagMatch, show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        simp [diagMatch, Nat.ne_of_lt (lt_of_lt_of_le i.2 (not_lt.mp hj))]]
      exact Nat.cast_nonneg 1

private lemma offerOne_row_decomp {C N : ℕ} {θHat : Matrix (Fin N) (Fin (C + 1)) ℝ}
    {X : Matrix (Fin N) (Fin C) ℝ} {γ : ℝ}
    (hadv : ∀ {i : Fin N} (_hi : i.1 < C) (j : Fin C),
      utilityAdv θHat i j = if i.1 = j.1 then 1 / 2 + γ else 1 / 2)
    {i : Fin N} (hi : i.1 < C) :
    (∑ j : Fin C, utilityAdvMat θHat i j * X i j) =
      γ * X i ⟨i.1, hi⟩ + (1 / 2) * ∑ j : Fin C, X i j := by
  let j₀ : Fin C := ⟨i.1, hi⟩
  have h1 : ∀ j : Fin C, utilityAdvMat θHat i j * X i j =
      (if j = j₀ then γ * X i j else 0) + (1 / 2) * X i j := fun j ↦ by
    rw [utilityAdvMat_apply, hadv hi]
    by_cases hjj : j = j₀
    · have hv : i.1 = j.1 := by subst hjj; rfl
      simp [hjj, hv]; ring
    · simp [hjj, show i.1 ≠ j.1 from fun h ↦ hjj (Fin.ext h.symm)]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ]
  simp [j₀]

private lemma offerOneMenu_robustnessLowerThetaHat_eq {C N : ℕ} (hCN : C ≤ N) {γ : ℝ}
    (hγ : 0 < γ) :
    offerOneMenu (robustnessLowerThetaHat C N γ) (fun _ : Fin C ↦ 1) = diagMatch C N := by
  let θHat := robustnessLowerThetaHat C N γ
  let cBar : Fin C → ℕ := fun _ ↦ 1
  let XOne := offerOneMenu θHat cBar
  have hadv_lt : ∀ {i : Fin N} (hi : i.1 < C) (j : Fin C),
      utilityAdv θHat i j = if i.1 = j.1 then 1 / 2 + γ else 1 / 2 := fun hi j ↦ by
    simp [utilityAdv_def, θHat, robustnessLowerThetaHat, hi]
  have hadv_ge : ∀ {i : Fin N} (hi : ¬ i.1 < C) (j : Fin C),
      utilityAdv θHat i j = - (1 / 2) := fun hi j ↦ by
    simp [utilityAdv_def, θHat, robustnessLowerThetaHat, hi]
  have hdiag_obj : lpPrimalObj (utilityAdvMat θHat) (diagMatch C N) = (C : ℝ) * (1 / 2 + γ) := by
    rw [lpPrimalObj_def]
    have hrow : ∀ i : Fin N, (∑ j : Fin C, utilityAdvMat θHat i j * diagMatch C N i j) =
        if i.1 < C then 1 / 2 + γ else 0 := fun i ↦ by
      by_cases hi : i.1 < C
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [utilityAdvMat_apply, hadv_lt hi, diagMatch]
        · intro j _ hj; simp [diagMatch, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [diagMatch, show i.1 ≠ j.1 by omega]
    simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_fin_lt_eq hCN]
  have hopt := isCapLPOptimal_iff.mp (isCapLPOptimal_offerOneMenu θHat cBar)
  have hobj_ge : (C : ℝ) * (1 / 2 + γ) ≤ lpPrimalObj (utilityAdvMat θHat) XOne :=
    hdiag_obj ▸ hopt.2 (diagMatch C N) (isIntegralCapMatching_diagMatch C N).isCapLPFeasible
  have hrow_le : ∀ i : Fin N, (∑ j : Fin C, utilityAdvMat θHat i j * XOne i j) ≤
      if i.1 < C then 1 / 2 + γ else 0 := fun i ↦ by
    by_cases hi : i.1 < C
    · simp only [hi, ↓reduceIte]; rw [offerOne_row_decomp hadv_lt hi]
      have h1 := hopt.1.le_one i ⟨i.1, hi⟩; have h2 := hopt.1.row_sum_le i; nlinarith
    · simp only [hi, ↓reduceIte]; refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [utilityAdvMat_apply, hadv_ge hi]; linarith [hopt.1.nonneg i j]
  have hrow_eq : ∀ i : Fin N, (∑ j : Fin C, utilityAdvMat θHat i j * XOne i j) =
      if i.1 < C then 1 / 2 + γ else 0 := fun i ↦ by
    by_contra hne
    have hsum_lt : lpPrimalObj (utilityAdvMat θHat) XOne <
        ∑ i' : Fin N, (if i'.1 < C then 1 / 2 + γ else 0) := by
      rw [lpPrimalObj_def]
      exact Finset.sum_lt_sum (fun i' _ ↦ hrow_le i')
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hrow_le i) hne⟩
    have hsum_rhs : (∑ i' : Fin N, (if i'.1 < C then 1 / 2 + γ else 0)) =
        (C : ℝ) * (1 / 2 + γ) := by simp [Finset.sum_ite, card_fin_lt_eq hCN]; ring
    linarith
  ext i j; change XOne i j = diagMatch C N i j
  by_cases hi : i.1 < C
  · have hri := hrow_eq i; simp only [hi, ↓reduceIte] at hri
    rw [offerOne_row_decomp hadv_lt hi] at hri
    let j₀ : Fin C := ⟨i.1, hi⟩
    have hj0_eq : XOne i j₀ = 1 := by
      have h1 := hopt.1.le_one i j₀; have h2 := hopt.1.row_sum_le i
      change γ * XOne i j₀ + 1 / 2 * ∑ j', XOne i j' = 1 / 2 + γ at hri; nlinarith
    have hsum1 : ∑ j' : Fin C, XOne i j' = 1 := by
      change γ * XOne i j₀ + 1 / 2 * ∑ j', XOne i j' = 1 / 2 + γ at hri
      rw [hj0_eq] at hri; linarith
    by_cases hij : i.1 = j.1
    · have hj_eq : j = j₀ := Fin.ext (by simpa [j₀] using hij.symm)
      rw [hj_eq, hj0_eq]; simp [diagMatch, j₀]
    · have hj_ne : j ≠ j₀ := fun h ↦ hij (by subst h; rfl)
      have hrest : XOne i j + XOne i j₀ ≤ ∑ j' : Fin C, XOne i j' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm (XOne i j₀),
          add_le_add_iff_right]
        exact Finset.single_le_sum (fun j' _ ↦ hopt.1.nonneg i j')
          (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
      rw [show XOne i j = 0 from le_antisymm (by linarith) (hopt.1.nonneg i j)]
      simp [diagMatch, hij]
  · have hri := hrow_eq i; simp only [hi, ↓reduceIte] at hri
    have hall0 : ∀ j' ∈ (Finset.univ : Finset (Fin C)),
        utilityAdvMat θHat i j' * XOne i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun j' _ ↦ by
        rw [utilityAdvMat_apply, hadv_ge hi]; linarith [hopt.1.nonneg i j']).mp hri
    have hj0 := hall0 j (Finset.mem_univ j); rw [utilityAdvMat_apply, hadv_ge hi] at hj0
    rw [show XOne i j = 0 by linarith]; simp [diagMatch, show i.1 ≠ j.1 by omega]

private lemma expectedWelfareOrder_offerOne_robustnessLower {C N : ℕ} (hCN : C ≤ N)
    {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (tie : TieRule N C)
    (D : PMF (Equiv.Perm (Fin N))) :
    (∑ ω : Fin C → Fin C → Bool, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
      expectedWelfareOrder tie (robustnessLowerTheta C N ε γ ω)
        (offerOneMenu (robustnessLowerThetaHat C N γ) (fun _ ↦ 1)) (fun _ ↦ 1) D) =
      (N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + γ) := by
  have hOne := offerOneMenu_robustnessLowerThetaHat_eq hCN hγ0
  have hdiag : ∀ ω, expectedWelfareOrder tie (robustnessLowerTheta C N ε γ ω)
      (diagMatch C N) (fun _ ↦ 1) D =
      ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + γ)) +
        ∑ a : Fin C, (if ω a a then ε else -ε) := fun ω ↦ by
    rw [expectedWelfareOrder_eq_exit_add_sum_max_of_matching tie _
      (isIntegralCapMatching_diagMatch C N) D, sum_exit_robustnessLowerTheta hCN]
    have hrow : ∀ i : Fin N, (∑ j : Fin C,
        max 0 (utilityAdv (robustnessLowerTheta C N ε γ ω) i j) * diagMatch C N i j) =
        if hi : i.1 < C then (1 / 2 + γ) + (if ω ⟨i.1, hi⟩ ⟨i.1, hi⟩ then ε else -ε)
        else 0 := fun i ↦ by
      by_cases hi : i.1 < C
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · have hnn : 0 ≤ utilityAdv (robustnessLowerTheta C N ε γ ω) i ⟨i.1, hi⟩ := by
            simp only [utilityAdv_def, robustnessLowerTheta, Matrix.of_apply, hi, ↓reduceDIte,
              optToOption_providerOpt, optToOption_exitOpt, ↓reduceIte, sub_zero]
            split_ifs <;> linarith
          rw [max_eq_right hnn]; simp [utilityAdv_def, robustnessLowerTheta, hi, diagMatch]
        · intro j _ hj; simp [diagMatch, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [hi, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [diagMatch, show i.1 ≠ j.1 by omega]
    simp_rw [hrow, sum_fin_lt_eq hCN (fun a ↦ (1 / 2 + γ) + (if ω a a then ε else -ε)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hOne, hdiag, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hnoise : (∑ ω : Fin C → Fin C → Bool, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
      ∑ a : Fin C, (if ω a a then ε else -ε)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ ↦ bipartiteUniformPMF_sum_flip a a ε
  rw [pmf_fintype_sum_toReal, one_mul, hnoise, add_zero]; ring

private lemma omniscientOpt_robustnessLower_of_matching {C N k : ℕ} (hk : 1 ≤ k) (hCN : C ≤ N)
    {ε γ v : ℝ} (tie : TieRule N C) (D : PMF (Equiv.Perm (Fin N))) (ω : Fin C → Fin C → Bool)
    {Y : Matrix (Fin N) (Fin C) ℝ} (hY : IsIntegralCapMatching (fun _ ↦ 1) (allMenu N C) Y)
    (hv : ∀ i : Fin N, i.1 < C →
      v ≤ ∑ j : Fin C, utilityAdvMat (robustnessLowerTheta C N ε γ ω) i j * Y i j)
    (hnv : ∀ i : Fin N, ¬ i.1 < C →
      0 ≤ ∑ j : Fin C, utilityAdvMat (robustnessLowerTheta C N ε γ ω) i j * Y i j) :
    (N - C : ℝ) * (1 / 2) + (C : ℝ) * v ≤
      omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D := by
  rw [omniscientOpt_eq_menuLPVal_allMenu_add_exit tie _ _ hk D, sum_exit_robustnessLowerTheta hCN]
  have hlp : (C : ℝ) * v ≤
      menuLPVal (utilityAdvMat (robustnessLowerTheta C N ε γ ω)) (fun _ ↦ 1) (allMenu N C) := by
    refine le_trans ?_ (lpPrimalObj_le_menuLPVal_of_integral hY)
    rw [lpPrimalObj_def]
    calc (C : ℝ) * v
        = ∑ i : Fin N, if i.1 < C then v else 0 := by simp [Finset.sum_ite, card_fin_lt_eq hCN]
      _ ≤ ∑ i : Fin N, ∑ j : Fin C,
            utilityAdvMat (robustnessLowerTheta C N ε γ ω) i j * Y i j :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs with hi <;> [exact hv i hi; exact hnv i hi]
  linarith

private lemma omniscientOpt_robustnessLower_always {C N k : ℕ} (hk : 1 ≤ k) (hCN : C ≤ N)
    {ε γ : ℝ} (hε0 : 0 ≤ ε) (hγ0 : 0 < γ) (tie : TieRule N C) (D : PMF (Equiv.Perm (Fin N)))
    (ω : Fin C → Fin C → Bool) :
    (N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 - ε) ≤
      omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D := by
  refine omniscientOpt_robustnessLower_of_matching hk hCN tie D ω
    (isIntegralCapMatching_diagMatch C N) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp only [utilityAdvMat_apply, utilityAdv_def, robustnessLowerTheta, Matrix.of_apply,
        hi, ↓reduceDIte, optToOption_providerOpt, optToOption_exitOpt, ↓reduceIte, sub_zero,
        diagMatch, mul_one]
      split_ifs <;> linarith
    · intro j _ hj; simp [diagMatch, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ by
      simp [diagMatch, show i.1 ≠ j.1 by omega]).symm

private lemma omniscientOpt_robustnessLower_of_perfectMatching {C N k : ℕ} (hk : 1 ≤ k)
    (hCN : C ≤ N) {ε γ : ℝ} (hγ0 : 0 < γ) (tie : TieRule N C) (D : PMF (Equiv.Perm (Fin N)))
    (ω : Fin C → Fin C → Bool)
    (hPM : ∃ M : (SimpleGraph.bipartiteAdjGraph ω).Subgraph, M.IsPerfectMatching) :
    (N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + ε) ≤
      omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D := by
  have hL := (SimpleGraph.hasLeftPerfectMatching_iff_exists_isPerfectMatching
    (SimpleGraph.bipartiteAdjGraph_isBipartiteWith ω)).mpr hPM
  rw [SimpleGraph.hasLeftPerfectMatching_iff_exists_injective _
    (SimpleGraph.bipartiteAdjGraph_isBipartiteWith ω)] at hL
  rcases hL with ⟨f, hf_inj, hf_adj⟩
  let Y : Matrix (Fin N) (Fin C) ℝ :=
    Matrix.of fun i j ↦ if hi : i.1 < C then (if j = f ⟨i.1, hi⟩ then 1 else 0) else 0
  have hY_int : IsIntegralCapMatching (fun _ : Fin C ↦ 1) (allMenu N C) Y := by
    rw [isIntegralCapMatching_iff, isCapLPFeasible_iff, isBinaryMenu_iff]
    refine ⟨⟨fun i j ↦ by simp only [Y, Matrix.of_apply]; split_ifs <;> norm_num,
      fun i j h ↦ absurd (allMenu_apply N C i j) h, fun i ↦ ?_, fun j ↦ ?_⟩,
      fun i j ↦ by simp only [Y, Matrix.of_apply]; split_ifs <;> simp⟩
    · by_cases hi : i.1 < C
      · rw [Finset.sum_eq_single (f ⟨i.1, hi⟩)]
        · simp [Y, hi]
        · intro j' _ hj'; simp [Y, hi, hj']
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp [Y, hi]
    · by_cases hex : ∃ a : Fin C, f a = j
      · rcases hex with ⟨a, ha⟩
        rw [Finset.sum_eq_single ⟨a.1, lt_of_lt_of_le a.2 hCN⟩]
        · simp [Y, a.2, ha]
        · intro i _ hi; by_cases hic : i.1 < C
          · have hne : f ⟨i.1, hic⟩ ≠ j := fun h ↦ hi (Fin.ext (by
              simpa using congrArg Fin.val (hf_inj (h.trans ha.symm))))
            simp [Y, hic, hne.symm]
          · simp [Y, hic]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦ ?_]
        · exact Nat.cast_nonneg 1
        · by_cases hic : i.1 < C
          · simp [Y, hic, (hex ⟨i.1, hic⟩).symm]
          · simp [Y, hic]
  refine omniscientOpt_robustnessLower_of_matching hk hCN tie D ω hY_int (fun i hi ↦ ?_)
    (fun i hi ↦ by simp [Y, hi])
  rw [Finset.sum_eq_single (f ⟨i.1, hi⟩)]
  · have hadj : ω ⟨i.1, hi⟩ (f ⟨i.1, hi⟩) = true :=
      (SimpleGraph.bipartiteAdjGraph_adj_inl_inr ω ⟨i.1, hi⟩ (f ⟨i.1, hi⟩)).mp (hf_adj ⟨i.1, hi⟩)
    simp only [utilityAdvMat_apply, utilityAdv_def, robustnessLowerTheta, Matrix.of_apply,
      hi, ↓reduceDIte, optToOption_providerOpt, optToOption_exitOpt, sub_zero, Y,
      ↓reduceIte, mul_one, hadj]
    split_ifs <;> linarith
  · intro j _ hj; simp [Y, hi, hj]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma bipartiteUniformPMF_bad_sum_le (C : ℕ)
    [DecidablePred fun ω : Fin C → Fin C → Bool ↦
      ¬ ∃ M : (SimpleGraph.bipartiteAdjGraph ω).Subgraph, M.IsPerfectMatching] :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin C → Bool ↦
        ¬ ∃ M : (SimpleGraph.bipartiteAdjGraph ω).Subgraph, M.IsPerfectMatching),
      (SimpleGraph.bipartiteUniformPMF C ω).toReal ≤
      138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C := by
  classical
  simp_rw [SimpleGraph.bipartiteUniformPMF_apply_toReal]
  rw [Finset.sum_const, nsmul_eq_mul,
    show ((1 / 2 : ℝ) ^ (C * C)) = ((2 : ℝ) ^ (C * C))⁻¹ by rw [one_div, inv_pow],
    ← div_eq_mul_inv]
  convert SimpleGraph.bipartiteUniformPMF_no_perfectMatching_le C

private lemma omniscientOpt_robustnessLower_avg {C N k : ℕ} (hk : 1 ≤ k) (hCN : C < N)
    {ε γ : ℝ} (hε0 : 0 ≤ ε) (hγ0 : 0 < γ) (tie : TieRule N C)
    (D : PMF (Equiv.Perm (Fin N))) :
    ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + ε)) -
      2 * ε * (C : ℝ) * (138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C) ≤
      ∑ ω : Fin C → Fin C → Bool, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
        omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D := by
  classical
  let p : (Fin C → Fin C → Bool) → Prop := fun ω ↦
    ∃ M : (SimpleGraph.bipartiteAdjGraph ω).Subgraph, M.IsPerfectMatching
  let S := Finset.univ.filter p
  let S_bad := Finset.univ.filter (fun ω : Fin C → Fin C → Bool ↦ ¬ p ω)
  have hp_tot : (∑ ω ∈ S, (SimpleGraph.bipartiteUniformPMF C ω).toReal) +
      (∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, pmf_fintype_sum_toReal]
  have hgood_lb : (∑ ω ∈ S, (SimpleGraph.bipartiteUniformPMF C ω).toReal) *
      ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + ε)) ≤
      ∑ ω ∈ S, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
        omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left
      (omniscientOpt_robustnessLower_of_perfectMatching hk hCN.le hγ0 tie D ω
        (Finset.mem_filter.mp hω).2) ENNReal.toReal_nonneg
  have hbad_lb : (∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal) *
      ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 - ε)) ≤
      ∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
        omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (omniscientOpt_robustnessLower_always hk hCN.le hε0 hγ0 tie D ω) ENNReal.toReal_nonneg
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ p
    (fun ω ↦ (SimpleGraph.bipartiteUniformPMF C ω).toReal *
      omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D)).symm
  have htail : 2 * ε * (C : ℝ) * (∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal) ≤
      2 * ε * (C : ℝ) * (138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C) :=
    mul_le_mul_of_nonneg_left (bipartiteUniformPMF_bad_sum_le C) (by positivity)
  have hgood_eq : (∑ ω ∈ S, (SimpleGraph.bipartiteUniformPMF C ω).toReal) =
      1 - ∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal := by linarith
  calc ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + ε)) -
        2 * ε * (C : ℝ) * (138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C)
      ≤ ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + ε)) -
          2 * ε * (C : ℝ) * (∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal) := by
        linarith
    _ = (∑ ω ∈ S, (SimpleGraph.bipartiteUniformPMF C ω).toReal) *
          ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 + ε)) +
        (∑ ω ∈ S_bad, (SimpleGraph.bipartiteUniformPMF C ω).toReal) *
          ((N - C : ℝ) * (1 / 2) + (C : ℝ) * (1 / 2 - ε)) := by rw [hgood_eq]; ring
    _ ≤ _ := by rw [hsplit]; exact add_le_add hgood_lb hbad_lb

/-- Explicit non-asymptotic Offer-One lower bound on the `C`-provider, `N`-patient uniform
random bipartite instance with margin parameter `γ`. -/
theorem prop_robustness_lower_explicit {C N k : ℕ} (hCN : C < N) (hk : 1 ≤ k)
    {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2 - ε)
    (tie : TieRule N C) (D : PMF (Equiv.Perm (Fin N))) :
    totalCap (fun _ : Fin C ↦ 1) = C ∧
      IsUtilityMatrix (robustnessLowerThetaHat C N γ) ∧
      (∀ ω, SimpleGraph.bipartiteUniformPMF C ω ≠ 0 →
        robustnessLowerTheta C N ε γ ω ∈ uncertBall (robustnessLowerThetaHat C N γ) ε) ∧
      (∀ i j, (∑ ω, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
        robustnessLowerTheta C N ε γ ω i j) = robustnessLowerThetaHat C N γ i j) ∧
      (ε - γ - 2 * ε * 138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C) * (C : ℝ) ≤
        ∑ ω : Fin C → Fin C → Bool,
          (SimpleGraph.bipartiteUniformPMF C ω).toReal *
            (omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D -
              expectedWelfareOrder tie (robustnessLowerTheta C N ε γ ω)
                (offerOneMenu (robustnessLowerThetaHat C N γ) (fun _ ↦ 1)) (fun _ ↦ 1) D) := by
  classical
  refine ⟨by simp [totalCap_def], robustnessLowerThetaHat_isUtilityMatrix hγ0.le (by linarith),
    fun ω _ ↦ robustnessLowerTheta_mem_uncertBall hε0 hγ0 hγ1 ω,
    fun i j ↦ robustnessLowerTheta_mean_eq ε γ i j, ?_⟩
  have hOPT := omniscientOpt_robustnessLower_avg hk hCN hε0 hγ0 tie D
  have hOne := expectedWelfareOrder_offerOne_robustnessLower hCN.le hε0 hε1 hγ0 tie D
  have hdiff : (∑ ω : Fin C → Fin C → Bool, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
      (omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D -
        expectedWelfareOrder tie (robustnessLowerTheta C N ε γ ω)
          (offerOneMenu (robustnessLowerThetaHat C N γ) (fun _ ↦ 1)) (fun _ ↦ 1) D)) =
      (∑ ω : Fin C → Fin C → Bool, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
        omniscientOpt tie (robustnessLowerTheta C N ε γ ω) (fun _ ↦ 1) k D) -
      (∑ ω : Fin C → Fin C → Bool, (SimpleGraph.bipartiteUniformPMF C ω).toReal *
        expectedWelfareOrder tie (robustnessLowerTheta C N ε γ ω)
          (offerOneMenu (robustnessLowerThetaHat C N γ) (fun _ ↦ 1)) (fun _ ↦ 1) D) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Asymptotic Offer-One lower bound: for any `ε < 1/2`, there exists `err : ℕ → ℝ` with
`err C → 0` as `C → ∞` and instances with total capacity `C < N` where Offer-One incurs
regret at least `(ε - err C) * C`. -/
theorem prop_robustness_lower {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ {C N k : ℕ}, 1 ≤ C → C < N → 1 ≤ k →
        ∃ (M : ℕ) (cBar : Fin M → ℕ) (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
          (Ω : Type) (_ : Fintype Ω) (P : PMF Ω)
          (θ_ω : Ω → Matrix (Fin N) (Fin (M + 1)) ℝ),
          totalCap cBar = C ∧ IsUtilityMatrix θHat ∧
            (∀ ω, P ω ≠ 0 → θ_ω ω ∈ uncertBall θHat ε) ∧
            (∀ i j, (∑ ω, (P ω).toReal * θ_ω ω i j) = θHat i j) ∧
            ∀ (tie : TieRule N M) (D : PMF (Equiv.Perm (Fin N))),
              (ε - err C) * (C : ℝ) ≤
                ∑ ω, (P ω).toReal *
                  (omniscientOpt tie (θ_ω ω) cBar k D -
                    expectedWelfareOrder tie (θ_ω ω) (offerOneMenu θHat cBar) cBar D) := by
  let err : ℕ → ℝ :=
    fun C ↦ (1 / 2 - ε) / ((C : ℝ) + 1) + 2 * ε * 138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C
  refine ⟨err, ?_, fun {C N k} _ hCN hk ↦ ?_⟩
  · have ht1 : Filter.Tendsto (fun C : ℕ ↦ (1 / 2 - ε) / ((C : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hpow : Filter.Tendsto (fun C : ℕ ↦ (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num) (by norm_num)
    simpa [err, mul_assoc, add_zero] using ht1.add (hpow.const_mul (2 * ε * 138))
  · let γ : ℝ := (1 / 2 - ε) / ((C : ℝ) + 1)
    have hγ0 : 0 < γ := div_pos (by linarith) (by positivity)
    have hγ1 : γ ≤ 1 / 2 - ε :=
      div_le_self (by linarith) (by linarith [show (0 : ℝ) ≤ C by positivity])
    refine ⟨C, fun _ ↦ 1, robustnessLowerThetaHat C N γ, Fin C → Fin C → Bool, inferInstance,
      SimpleGraph.bipartiteUniformPMF C, robustnessLowerTheta C N ε γ, ?_⟩
    have hspec := fun tie D ↦ prop_robustness_lower_explicit hCN hk hε0 hε1 hγ0 hγ1 tie D
    have h0 := hspec (defaultTieRule N C) (PMF.pure 1)
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun tie D ↦ ?_⟩
    rw [show (ε - err C) * (C : ℝ) =
        (ε - γ - 2 * ε * 138 * (C : ℝ) ^ 3 * (1 / 2 : ℝ) ^ C) * (C : ℝ) by
      dsimp [err, γ]; ring]
    exact (hspec tie D).2.2.2.2

/-! ## Section 3: Failure of Offer-All under Capacity Contention -/

/-- Uniform probability mass function on permutations of `Fin N`. -/
def uniformPermPMF (N : ℕ) : PMF (Equiv.Perm (Fin N)) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_pos
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

@[simp]
theorem uniformPermPMF_apply_toReal (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (uniformPermPMF N σ).toReal = (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ := by
  unfold uniformPermPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma uniformPermPMF_eval_zero (N : ℕ) [NeZero N] :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ 0 = 0),
      (uniformPermPMF N σ).toReal) = (N : ℝ)⁻¹ := by
  let S (i : Fin N) : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun σ ↦ σ 0 = i
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin N))) = Finset.univ.biUnion S := by
    ext σ; simp [S]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) S :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun σ hi hj ↦ hij (by
      simp only [S, Finset.mem_filter] at hi hj; exact hi.2.symm.trans hj.2)
  have hcard_eq : ∀ i : Fin N, (S i).card = (S 0).card := fun i ↦
    (Finset.card_bij (fun σ _ ↦ Equiv.swap 0 i * σ)
      (fun σ hσ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
        simp [hσ])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨Equiv.swap 0 i * σ, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
        simp [hσ], by simp [← mul_assoc]⟩)).symm
  have hcard_tot : Fintype.card (Equiv.Perm (Fin N)) = N * (S 0).card := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)]
    simp [hcard_eq]
  have hS0 : ((S 0).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, by simp [S]⟩).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos N).ne'
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ 0 = 0) = S 0 := rfl
  simp_rw [uniformPermPMF_apply_toReal]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, hcard_tot, Nat.cast_mul]; field_simp

/-- Contention utility matrix for Proposition 3: patient `0` values provider `0` at `1`, other
patients value provider `0` at `2 * γ`, all other pairs have utility `γ`, and exit is `0`. -/
def offerAllPoorTheta (N : ℕ) (γ : ℝ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i o ↦
    match optToOption o with
    | none => 0
    | some j => if j.1 = 0 then (if i.1 = 0 then 1 else 2 * γ) else γ

private lemma offerAllPoorTheta_isUtilityMatrix {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : 2 * γ ≤ 1) :
    IsUtilityMatrix (offerAllPoorTheta N γ) := by
  rw [isUtilityMatrix_iff]; intro i o
  rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
  · simp [offerAllPoorTheta]
  · simp only [offerAllPoorTheta, Matrix.of_apply, optToOption_providerOpt]
    split_ifs <;> constructor <;> linarith

private lemma offerAllPoor_omniscientOpt_ge {N : ℕ} [NeZero N] {γ : ℝ} (_hγ0 : 0 ≤ γ)
    (tie : TieRule N N) (D : PMF (Equiv.Perm (Fin N))) :
    1 + ((N : ℝ) - 1) * γ ≤ omniscientOpt tie (offerAllPoorTheta N γ) (fun _ ↦ 1) N D := by
  have hNpos : 0 < N := NeZero.pos N
  rw [omniscientOpt_eq_menuLPVal_allMenu_add_exit tie _ _ hNpos D]
  have hexit : ∑ i : Fin N, offerAllPoorTheta N γ i (exitOpt N) = 0 := by simp [offerAllPoorTheta]
  have hlp : 1 + ((N : ℝ) - 1) * γ ≤
      menuLPVal (utilityAdvMat (offerAllPoorTheta N γ)) (fun _ ↦ 1) (allMenu N N) := by
    refine le_trans ?_ (lpPrimalObj_le_menuLPVal_of_integral (isIntegralCapMatching_diagMatch N N))
    rw [lpPrimalObj_def]
    have hrow : ∀ i : Fin N, (∑ j : Fin N,
        utilityAdvMat (offerAllPoorTheta N γ) i j * diagMatch N N i j) =
        if i = 0 then 1 else γ := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [utilityAdvMat_apply, utilityAdv_def, offerAllPoorTheta, Matrix.of_apply,
          optToOption_providerOpt, optToOption_exitOpt, sub_zero, diagMatch, ↓reduceIte, mul_one]
        by_cases hi : i = 0
        · subst hi; simp
        · have hv : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi, hv]
      · intro j _ hj; simp [diagMatch, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp_rw [hrow, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin N), (if i = 0 then (1 : ℝ) else γ) =
        ((N : ℝ) - 1) * γ := by
      have hcon : ∑ i ∈ Finset.univ.erase (0 : Fin N), (if i = 0 then (1 : ℝ) else γ) =
          ∑ _i ∈ Finset.univ.erase (0 : Fin N), γ :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hNpos, Nat.cast_one]
    simp [hrest]
  linarith

private lemma offerAllPoor_realizedWelfare_le {N : ℕ} [NeZero N] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : 2 * γ < 1) (tie : TieRule N N) (σ : Equiv.Perm (Fin N)) :
    realizedWelfare tie (offerAllPoorTheta N γ) (allMenu N N) (fun _ ↦ 1) σ ≤
      (if σ 0 = 0 then 1 else 0) + ((N : ℝ) + 1) * γ := by
  let θ := offerAllPoorTheta N γ; let X := allMenu N N
  have hNpos : 0 < N := NeZero.pos N
  obtain ⟨a, rest, hL⟩ := List.exists_cons_of_ne_nil
    (by simp [List.eq_nil_iff_length_eq_zero, hNpos.ne'] : permList σ ≠ [])
  have ha : a = σ 0 := by
    have h0 := permList_getElem σ 0 hNpos
    simp only [hL, List.getElem_cons_zero] at h0
    exact h0.trans (congrArg σ (Fin.ext (Fin.val_zero N).symm))
  subst ha
  let st₀ : SimState N N := ⟨fun _ ↦ 1, fun _ ↦ exitOpt N⟩
  have hsel : selectOption tie θ X st₀.cap (σ 0) = providerOpt 0 := by
    refine selectOption_eq_of_strict_max tie θ X st₀.cap (σ 0)
      ((providerOpt_mem_availOptions X st₀.cap (σ 0) 0).mpr ⟨allMenu_apply N N (σ 0) 0,
        Nat.zero_lt_one⟩) fun o' _ ho' ↦ ?_
    rcases eq_exitOpt_or_exists_providerOpt o' with rfl | ⟨j', rfl⟩
    · simp only [θ, offerAllPoorTheta, Matrix.of_apply, optToOption_exitOpt,
        optToOption_providerOpt, Fin.val_zero, ↓reduceIte]
      split_ifs <;> linarith
    · have hjne : j'.1 ≠ 0 := fun h ↦ ho' (congrArg providerOpt (Fin.ext h))
      simp only [θ, offerAllPoorTheta, Matrix.of_apply, optToOption_providerOpt, Fin.val_zero,
        ↓reduceIte, hjne]
      split_ifs <;> linarith
  let st₁ := stepSeq tie θ X st₀ (σ 0)
  have hst₁_cap : st₁.cap 0 = 0 := by
    dsimp [st₁]; rw [stepSeq_cap, hsel]; simp [st₀]
  have hnot : σ 0 ∉ rest := (List.nodup_cons.mp (hL ▸ nodup_permList σ)).1
  have hfirst : finalChoice tie θ X (fun _ ↦ 1) σ (σ 0) = providerOpt 0 := by
    rw [finalChoice_def, hL, runList_def, List.foldl_cons]
    change (rest.foldl (stepSeq tie θ X) st₁).choice (σ 0) = providerOpt 0
    rw [foldl_stepSeq_choice_of_notMem tie θ X rest st₁ hnot]
    dsimp [st₁]; rw [stepSeq_choice, hsel]; simp
  have hother : ∀ i : Fin N, i ≠ σ 0 → finalChoice tie θ X (fun _ ↦ 1) σ i ≠ providerOpt 0 := by
    intro i hi
    have himem : i ∈ rest := by
      have hm := mem_permList σ i; rw [hL, List.mem_cons] at hm; exact hm.resolve_left hi
    obtain ⟨pre', post', hrest⟩ := List.append_of_mem himem
    rw [finalChoice_eq_selectOption_of_split tie θ X (fun _ ↦ 1) σ
      (by rw [hL, hrest, List.cons_append])]
    have hcap0 : (runList tie θ X (fun _ ↦ 1) (σ 0 :: pre')).cap 0 = 0 := by
      rw [runList_def, List.foldl_cons]
      have hle := foldl_stepSeq_cap_le tie θ X pre' st₁ 0
      exact Nat.eq_zero_of_le_zero (hle.trans_eq hst₁_cap)
    intro heq
    have hav := selectOption_mem_availOptions tie θ X
      (runList tie θ X (fun _ ↦ 1) (σ 0 :: pre')).cap i
    rw [heq, providerOpt_mem_availOptions] at hav; omega
  have hle_γ : ∀ i : Fin N, i ≠ σ 0 → θ i (finalChoice tie θ X (fun _ ↦ 1) σ i) ≤ γ := by
    intro i hi
    rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X (fun _ ↦ 1) σ i) with h | ⟨j, hj⟩
    · rw [h]; simp [θ, offerAllPoorTheta, hγ0.le]
    · have hjne : j ≠ 0 := fun h0 ↦ hother i hi (hj.trans (congrArg providerOpt h0))
      rw [hj]; simp [θ, offerAllPoorTheta, hjne]
  rw [realizedWelfare_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ 0)), hfirst]
  have hsum_rest : ∑ i ∈ Finset.univ.erase (σ 0), offerAllPoorTheta N γ i
      (finalChoice tie (offerAllPoorTheta N γ) (allMenu N N) (fun _ ↦ 1) σ i) ≤
      ((N : ℝ) - 1) * γ := by
    calc ∑ i ∈ Finset.univ.erase (σ 0), offerAllPoorTheta N γ i
          (finalChoice tie (offerAllPoorTheta N γ) (allMenu N N) (fun _ ↦ 1) σ i)
        ≤ ∑ _i ∈ Finset.univ.erase (σ 0), γ :=
          Finset.sum_le_sum fun i hi ↦ hle_γ i (Finset.mem_erase.mp hi).1
      _ = ((N : ℝ) - 1) * γ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hNpos, Nat.cast_one]
  by_cases hs : σ 0 = 0
  · have hval : offerAllPoorTheta N γ (σ 0) (providerOpt 0) = 1 := by
      simp [offerAllPoorTheta, hs]
    rw [hval]; simp only [hs, ↓reduceIte]; rw [hs] at hsum_rest; linarith [hsum_rest]
  · have hval : offerAllPoorTheta N γ (σ 0) (providerOpt 0) = 2 * γ := by
      simp [offerAllPoorTheta, hs]
    rw [hval]; simp only [hs, ↓reduceIte]; linarith [hsum_rest]

/-- Proposition 3: For any `α ∈ (0, 1)`, there exists a menu-design instance with uniform
arrival order where `0 < omniscientOpt` and Offer-All achieves at most an `α`-fraction of
`omniscientOpt`. -/
theorem prop_offer_all_poor {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (N M k : ℕ) (cBar : Fin M → ℕ) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
      (D : PMF (Equiv.Perm (Fin N))),
      IsUtilityMatrix θ ∧
        ∀ (tie : TieRule N M),
          0 < omniscientOpt tie θ cBar k D ∧
            expectedWelfareOrder tie θ (allMenu N M) cBar D ≤
              α * omniscientOpt tie θ cBar k D := by
  let N : ℕ := Nat.ceil (2 / α) + 2
  have : NeZero N := ⟨by omega⟩
  let γ : ℝ := (α / 2) / ((N : ℝ) + 1)
  have hN_ge : (2 / α) ≤ (N : ℝ) :=
    (Nat.le_ceil (2 / α)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / α) ≤ N))
  have hN_pos : (0 : ℝ) < N := by positivity
  have hγ0 : 0 < γ := div_pos (by linarith) (by positivity)
  have hγ1 : 2 * γ < 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    rw [show 2 * γ = α / ((N : ℝ) + 1) by dsimp [γ]; ring, div_lt_one (by positivity)]; linarith
  refine ⟨N, N, N, fun _ ↦ 1, offerAllPoorTheta N γ, uniformPermPMF N,
    offerAllPoorTheta_isUtilityMatrix hγ0.le hγ1.le, fun tie ↦ ?_⟩
  have hopt := offerAllPoor_omniscientOpt_ge hγ0.le tie (uniformPermPMF N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hopt_ge1 : 1 ≤ omniscientOpt tie (offerAllPoorTheta N γ) (fun _ ↦ 1) N (uniformPermPMF N) :=
    by nlinarith
  refine ⟨lt_of_lt_of_le zero_lt_one hopt_ge1, ?_⟩
  have h_all : expectedWelfareOrder tie (offerAllPoorTheta N γ) (allMenu N N) (fun _ ↦ 1)
      (uniformPermPMF N) ≤ α := by
    rw [expectedWelfareOrder_def]
    calc ∑ σ : Equiv.Perm (Fin N), (uniformPermPMF N σ).toReal *
          realizedWelfare tie (offerAllPoorTheta N γ) (allMenu N N) (fun _ ↦ 1) σ
        ≤ ∑ σ : Equiv.Perm (Fin N), (uniformPermPMF N σ).toReal *
            ((if σ 0 = 0 then 1 else 0) + ((N : ℝ) + 1) * γ) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
            (offerAllPoor_realizedWelfare_le hγ0 hγ1 tie σ) ENNReal.toReal_nonneg
      _ = (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ 0 = 0),
            (uniformPermPMF N σ).toReal) + ((N : ℝ) + 1) * γ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            pmf_fintype_sum_toReal, one_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      _ = (N : ℝ)⁻¹ + α / 2 := by
          rw [uniformPermPMF_eval_zero N, show ((N : ℝ) + 1) * γ = α / 2 by dsimp [γ]; field_simp]
      _ ≤ α / 2 + α / 2 := by
          gcongr
          rw [inv_eq_one_div, div_le_div_iff₀ hN_pos zero_lt_two]
          have : 2 ≤ (N : ℝ) * α :=
            (show (2 : ℝ) = (2 / α) * α by field_simp).le.trans
              (mul_le_mul_of_nonneg_right hN_ge hα0.le)
          linarith
      _ = α := by ring
  exact h_all.trans (le_mul_of_one_le_right hα0.le hopt_ge1)

end
end Papers.arxiv_2502_10353
