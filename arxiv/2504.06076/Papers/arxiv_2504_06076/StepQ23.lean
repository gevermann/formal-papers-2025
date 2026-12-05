module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.StepNP

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Direct Sample Concentration ($X_3$), Heavy Pairs, and $X_2$ Decomposition for Event $\mathcal{Q}$

This module formalizes, in Lean with standard axioms, the quantitative large-$N$ threshold bundle,
the Section 7.7.3 upper-tail bound on $X_3 = |O_i(A, B, x) \cap \Gamma_{i+1}|$, the Section 7.7.2
heavy-pair degree threshold and intersecting-sets bound, the four-piece decomposition of
$X_2 = |O_i(A, B, x) \cap C_{i+1}^2|$, and the deterministic bounds on the heavy-pair pieces
$X_2^{AB}$ and $X_2^{\mathrm{nr}}$ for Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Asymptotic threshold bundle and Bernoulli subset tail**: `StepQ23Ready`,
  `exists_stepQ23Ready`, `gammaSubMeasure_card_inter_ge_le`.
- **Direct sample count $X_3$**: `x3Count`, `x3Count_def`, `x3Count_apply`,
  `stepCoin_x3Count_gt_one_le_exp_div`, `stepCoin_x3Count_gt_one_le`,
  `stepCoin_x3Count_gt_sq_le`, `stepCoin_x3Count_gt_le_exp_div`, `stepCoin_x3Count_gt_le`.
- **Heavy pairs and intersecting-sets bound**: `zThr`, `zThr_def`, `heavyPairsGamma`,
  `heavyPairsGamma_def`, `mem_heavyPairsGamma_iff`, `heavyPairsGamma_card_and_sum_le`.
- **Two-step closure count $X_2$ and decomposition**: `x2Count`, `x2Count_def`, `x2HatCount`,
  `x2ABCount`, `x2B2Count`, `x2SubCount`, `x2Count_le_sum_pieces`, `x2ABCount_le`, `x2B2Count_le`.

## Source correspondence

- Section 7.6, Lemma 12 (`\label{Q event lemma}`, `main.tex` lines 1151–1160):
  `x2Count`, `x3Count`.
- Section 7.7.2 (`main.tex` lines 1232–1260, 1363–1435): `zThr`, `heavyPairsGamma`,
  `heavyPairsGamma_card_and_sum_le` (Lemma 13 application), `x2Count_le_sum_pieces`,
  `x2ABCount_le` ($X_2^{AB}$ bound), `x2B2Count_le` (heavy non-root pair bound).
- Section 7.7.3 (`main.tex` lines 1459–1471): `stepCoin_x3Count_gt_le_exp_div`,
  `stepCoin_x3Count_gt_le`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Asymptotic Threshold Bundle and Direct Sample Bound on $X_3$ -/

section AsymptoticsAndX3

/-- Quantitative large-`N` inequalities used across the `X_2` and `X_3` concentration proofs. -/
structure StepQ23Ready (N n i : ℕ) : Prop where
  /-- Base vertex count threshold `33 ≤ N`. -/
  hN33 : 33 ≤ N
  /-- Positivity `1 ≤ n` of the bipartite block size. -/
  hn_pos : 1 ≤ n
  /-- Logarithmic threshold `650 ≤ log N`. -/
  hL_ge : 650 ≤ Real.log (N : ℝ)
  /-- Dominated sampling probability `p ≤ (1 / 2) * σ^2 * q_i`. -/
  hp_half_le : probParam N ≤ (1 / 2 : ℝ) * (sigmaParam N) ^ 2 * qTraj N i
  /-- Dominated sampling probability `p ≤ σ^2 * q_i`. -/
  hp_le : probParam N ≤ (sigmaParam N) ^ 2 * qTraj N i
  /-- Exponent bound for the `X_3` Chernoff tail. -/
  hx3_exp : 16 * ((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2) ≤
    (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2
  /-- Quadratic threshold hypothesis `4 * (2 n) * ((i + 1) (log N)^9) ≤ z^2` for intersecting
  sets. -/
  hlem13_sq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤
    ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) ^ 2
  /-- Lower bound `24 ≤ z_{A,B}(i)` for the bounded-overlap constant `C_ov = 80 z`. -/
  hz_ge_24 : 24 ≤ (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)
  /-- Exponent bound for the `\hat{X}_2` bounded-overlap tail. -/
  hx2hat_exp : (n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2 ≤
    (3 / 640 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 4
  /-- Domination `z_{A,B}(i) ≤ q_i^2 * σ * √N` in the `X_2^{AB}` padding bound. -/
  hz_le_q2 : (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ≤
    (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)
  /-- Lower bound `16 ≤ σ * q_i^2 * √N` absorbing `8 n` into `σ * q_i^2 * √N * n`. -/
  h16_le_q2 : 16 ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)
  /-- Expectation upper bound `4 p n^2 ≤ (5 / 2) * σ * q_i^2 * √N * n` for `X_2^A, X_2^B`. -/
  hcand_mean : 4 * probParam N * (n : ℝ) ^ 2 ≤
    (5 / 2 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ)
  /-- Exponent bound for the conditioned Chernoff tail on `X_2^A` and `X_2^B`. -/
  hsub_exp : (n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2 ≤
    (5 / 8 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ)

/-- Eventual validity of `StepQ23Ready` for `N ≥ N₀`, `n ∈ [C_min √(N log N), C_max √(N log N)]`,
and `i < stepCount β N`. -/
theorem exists_stepQ23Ready {β C_min C_max : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      StepQ23Ready N n i := by
  obtain ⟨N₁, hq_pow⟩ := qTraj_pow_mul_sqrt_ge
  set C_hi : ℝ := max C_max 1
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (((isLittleO_log_rpow_rpow_atTop 20 (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero
      ).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min C_min 1 / (64 * C_hi + 64))))
  set L_req : ℝ := max 650 (max (1 / C_min ^ 2) C_hi)
  refine ⟨max (max N₁ 33) (Nat.ceil (max X₀ (Real.exp L_req)) + 1),
    fun N hN n i hn_lo hn_hi hi ↦ ?_⟩
  have hN33 : 33 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hmax_N : max X₀ (Real.exp L_req) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN))
  set L : ℝ := Real.log (N : ℝ)
  have hL_req : L_req ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hmax_N)
  have hL48 : 650 ≤ L := (le_max_left _ _).trans hL_req
  have hL_Cmin : 1 / C_min ^ 2 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_req
  have hL_Chi : C_hi ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_req
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hNL : (1 / C_min) ^ 2 ≤ (N : ℝ) * L := by rw [one_div_pow]; nlinarith
    have hsq := Real.le_sqrt_of_sq_le hNL
    have hm := mul_le_mul_of_nonneg_left hsq hC_min.le
    rw [mul_one_div_cancel hC_min.ne'] at hm
    exact hm.trans hn_lo
  have hn_pos : 1 ≤ n := by exact_mod_cast hn_ge1
  have hi_le : i ≤ stepCount β N := hi.le
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hq1 : (N : ℝ) ^ (3 / 20 : ℝ) ≤ qTraj N i * Real.sqrt (N : ℝ) := by
    simpa using (hq_pow hN₁ ⟨hβ0, hβ1⟩ hi_le (j := 1) (by decide)).1.trans
      (hq_pow hN₁ ⟨hβ0, hβ1⟩ hi_le (j := 1) (by decide)).2
  have hq2 : (N : ℝ) ^ (3 / 20 : ℝ) ≤ (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) :=
    (hq_pow hN₁ ⟨hβ0, hβ1⟩ hi_le (j := 2) (by decide)).1.trans
      (hq_pow hN₁ ⟨hβ0, hβ1⟩ hi_le (j := 2) (by decide)).2
  have hq4 : (N : ℝ) ^ (3 / 20 : ℝ) ≤ (qTraj N i) ^ 4 * Real.sqrt (N : ℝ) :=
    (hq_pow hN₁ ⟨hβ0, hβ1⟩ hi_le (j := 4) (by decide)).1.trans
      (hq_pow hN₁ ⟨hβ0, hβ1⟩ hi_le (j := 4) (by decide)).2
  have hpoly_div : L ^ 20 / (N : ℝ) ^ (1 / 20 : ℝ) < min C_min 1 / (64 * C_hi + 64) := by
    have h := hX₀ (N : ℝ) ((le_max_left _ _).trans hmax_N)
    rwa [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  set κ : ℝ := min C_min 1 / (64 * C_hi + 64)
  have hL20_lt : L ^ 20 < κ * (N : ℝ) ^ (1 / 20 : ℝ) :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mp hpoly_div
  have hκ_le1 : κ ≤ 1 / 64 := by
    dsimp [κ]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hκ_Cmin : κ ≤ C_min / 64 := by
    dsimp [κ]
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (div_le_div_of_nonneg_left hC_min.le (by norm_num) (by linarith))
  have hκ_Chi : κ * C_hi ≤ 1 / 64 := by
    dsimp [κ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmin1 : min C_min 1 ≤ 1 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right hmin1 hC_hi_pos.le]
  have hN3_20_eq : (N : ℝ) ^ (3 / 20 : ℝ) =
      (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
  have hN3_20_ge_single : (N : ℝ) ^ (1 / 20 : ℝ) ≤ (N : ℝ) ^ (3 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  have hL20_le_1 : L ^ 20 ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) :=
    (hL20_lt.le.trans (mul_le_mul_of_nonneg_right hκ_le1 (by positivity))).trans
      (mul_le_mul_of_nonneg_left hN3_20_ge_single (by norm_num))
  have hL20_le_Cmin : L ^ 20 ≤ (C_min / 64) * (N : ℝ) ^ (3 / 20 : ℝ) :=
    (hL20_lt.le.trans (mul_le_mul_of_nonneg_right hκ_Cmin (by positivity))).trans
      (mul_le_mul_of_nonneg_left hN3_20_ge_single (by positivity))
  have hLpow_le : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := fun k hk ↦
    pow_le_pow_right₀ hL_ge1 hk
  have hL3_ge68 : (68 : ℝ) ≤ L ^ 3 :=
    (by norm_num : (68 : ℝ) ≤ 650 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hL48 3)
  have hnL3_ge68 : (68 : ℝ) ≤ (n : ℝ) * L ^ 3 := by
    calc (68 : ℝ) = 1 * 68 := by ring
      _ ≤ (n : ℝ) * L ^ 3 := mul_le_mul hn_ge1 hL3_ge68 (by norm_num) (Nat.cast_nonneg n)
  have hσ_eq : sigmaParam N = 1 / L ^ 2 := sigmaParam_def N
  have hσ0 : 0 ≤ sigmaParam N := sigmaParam_nonneg N
  have hq0 : 0 ≤ qTraj N i := qTraj_nonneg N i
  have hp_half_le : probParam N ≤ (1 / 2 : ℝ) * (sigmaParam N) ^ 2 * qTraj N i := by
    rw [probParam_def, div_le_iff₀ (Real.sqrt_pos.mpr hN_pos), hσ_eq]
    have h2L2 : 2 * L ^ 2 ≤ (N : ℝ) ^ (3 / 20 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((hLpow_le 2 (by decide)).trans hL20_le_1)
        (by norm_num : (0 : ℝ) ≤ 2)
      linarith [Real.rpow_nonneg hN_pos.le (3 / 20 : ℝ)]
    calc 1 / L ^ 2 = (1 / 2 : ℝ) * (1 / L ^ 2) ^ 2 * (2 * L ^ 2) := by field_simp
      _ ≤ (1 / 2 : ℝ) * (1 / L ^ 2) ^ 2 * (qTraj N i * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (h2L2.trans hq1) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / L ^ 2) ^ 2 * qTraj N i * Real.sqrt (N : ℝ) := by ring
  have hp_le : probParam N ≤ (sigmaParam N) ^ 2 * qTraj N i :=
    hp_half_le.trans (by
      have : 0 ≤ (sigmaParam N) ^ 2 * qTraj N i := mul_nonneg (sq_nonneg _) hq0
      linarith)
  have hx3_exp : 16 * ((n : ℝ) * L ^ 3 + 2) ≤
      (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
    have hn_sqrt : C_min * Real.sqrt (N : ℝ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hL_ge1)) hC_min.le).trans hn_lo
    have hprod_n : C_min * (N : ℝ) ^ (3 / 20 : ℝ) ≤ (qTraj N i) ^ 2 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hq2 hC_min.le).trans
        ((by ring : C_min * ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) =
          (qTraj N i) ^ 2 * (C_min * Real.sqrt (N : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left hn_sqrt (sq_nonneg (qTraj N i))))
    have hL7 : 32 * L ^ 7 ≤ C_min * (N : ℝ) ^ (3 / 20 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((hLpow_le 7 (by decide)).trans hL20_le_Cmin)
        (by norm_num : (0 : ℝ) ≤ 32)
      linarith [mul_nonneg hC_min.le (Real.rpow_nonneg hN_pos.le (3 / 20 : ℝ))]
    have hmain : 32 * L ^ 3 * (n : ℝ) ≤ (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
      rw [hσ_eq, show (1 / L ^ 2) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 =
        ((qTraj N i) ^ 2 * (n : ℝ)) * (n : ℝ) / L ^ 4 by ring, le_div_iff₀ (by positivity)]
      calc 32 * L ^ 3 * (n : ℝ) * L ^ 4 = (32 * L ^ 7) * (n : ℝ) := by ring
        _ ≤ ((qTraj N i) ^ 2 * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (hL7.trans hprod_n) (Nat.cast_nonneg n)
    linarith [show 32 * L ^ 3 * (n : ℝ) = 32 * ((n : ℝ) * L ^ 3) by ring]
  have hlem13_sq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * L ^ 9) ≤
      ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) ^ 2 := by
    have hi1_le : ((i + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ β :=
      (Nat.cast_le.mpr (Nat.succ_le_of_lt hi)).trans (stepCount_le_two_mul_rpow hβ0 (by omega))
    have hβ_rpow : (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (betaZero_def ▸ hβ1)
    have hq4_n : C_min * (N : ℝ) ^ (3 / 20 : ℝ) ≤ (qTraj N i) ^ 4 * (n : ℝ) := by
      have hn_sqrt : C_min * Real.sqrt (N : ℝ) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hL_ge1)) hC_min.le).trans hn_lo
      exact (mul_le_mul_of_nonneg_left hq4 hC_min.le).trans
        ((by ring : C_min * ((qTraj N i) ^ 4 * Real.sqrt (N : ℝ)) =
          (qTraj N i) ^ 4 * (C_min * Real.sqrt (N : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left hn_sqrt (pow_nonneg (qTraj_nonneg N i) 4)))
    have h16L25 : 16 * L ^ 25 * (N : ℝ) ^ (1 / 100 : ℝ) ≤
        C_min * (N : ℝ) ^ (3 / 20 : ℝ) := by
      have hL25 : L ^ 25 ≤ L ^ 20 * L ^ 20 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hL_ge1 (by decide)
      have hprod_L : L ^ 20 * L ^ 20 ≤ (C_min / 64) * (1 / 64) *
          ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) := by
        have h1 : L ^ 20 ≤ (C_min / 64) * (N : ℝ) ^ (1 / 20 : ℝ) :=
          hL20_lt.le.trans (mul_le_mul_of_nonneg_right hκ_Cmin (by positivity))
        have h2 : L ^ 20 ≤ (1 / 64) * (N : ℝ) ^ (1 / 20 : ℝ) :=
          hL20_lt.le.trans (mul_le_mul_of_nonneg_right hκ_le1 (by positivity))
        exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
      have hr100 : (N : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      have h3_eq : (C_min / 64) * (1 / 64) *
          ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) * (N : ℝ) ^ (1 / 20 : ℝ) =
          (C_min / 64) * (1 / 64) * (N : ℝ) ^ (3 / 20 : ℝ) := by
        rw [hN3_20_eq]; ring
      have hm := (mul_le_mul (hL25.trans hprod_L) hr100 (by positivity) (by positivity)).trans_eq
        h3_eq
      have hm16 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 16)
      linarith [mul_nonneg hC_min.le (Real.rpow_nonneg hN_pos.le (3 / 20 : ℝ)),
        show 16 * (L ^ 25 * (N : ℝ) ^ (1 / 100 : ℝ)) =
          16 * L ^ 25 * (N : ℝ) ^ (1 / 100 : ℝ) by ring,
        show 16 * ((C_min / 64) * (1 / 64) * (N : ℝ) ^ (3 / 20 : ℝ)) =
          (1 / 256 : ℝ) * (C_min * (N : ℝ) ^ (3 / 20 : ℝ)) by ring]
    have hstep : 16 * (n : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) * L ^ 9) ≤
        ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) ^ 2 := by
      rw [hσ_eq, show ((1 / L ^ 2) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) ^ 2 =
        ((qTraj N i) ^ 4 * (n : ℝ)) * (n : ℝ) / L ^ 16 by ring, le_div_iff₀ (by positivity)]
      calc 16 * (n : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) * L ^ 9) * L ^ 16
          = (16 * L ^ 25 * (N : ℝ) ^ (1 / 100 : ℝ)) * (n : ℝ) := by ring
        _ ≤ ((qTraj N i) ^ 4 * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (h16L25.trans hq4_n) (Nat.cast_nonneg n)
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 100 : ℝ) :=
      hi1_le.trans (mul_le_mul_of_nonneg_left hβ_rpow zero_le_two)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 8 * (n : ℝ) * L ^ 9)
    exact (by linarith : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * L ^ 9) ≤
      16 * (n : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) * L ^ 9)).trans hstep
  have hz_ge_24 : 24 ≤ (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) := by
    have hi1_ge1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    have hlhs : 8 * L ^ 9 ≤ 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * L ^ 9) := by
      have hp1 : 1 * L ^ 9 ≤ ((i + 1 : ℕ) : ℝ) * L ^ 9 :=
        mul_le_mul_of_nonneg_right hi1_ge1 (by positivity)
      have hp2 : 8 * (1 * L ^ 9) ≤ (8 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * L ^ 9) :=
        mul_le_mul (by linarith) hp1 (by positivity) (by positivity)
      linarith
    have h24_sq : (24 : ℝ) ^ 2 ≤ 8 * L ^ 9 := by
      have h48_9 : (650 : ℝ) ^ 2 ≤ L ^ 9 :=
        (pow_le_pow_left₀ (by norm_num) hL48 2).trans (pow_le_pow_right₀ hL_ge1 (by decide))
      linarith
    have hsq := Real.le_sqrt_of_sq_le (h24_sq.trans (hlhs.trans hlem13_sq))
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have hx2hat_exp : (n : ℝ) * L ^ 3 + 2 ≤ (3 / 640 : ℝ) * (n : ℝ) * L ^ 4 := by
    have h1 : (650 : ℝ) * ((n : ℝ) * L ^ 3) ≤ L * ((n : ℝ) * L ^ 3) :=
      mul_le_mul_of_nonneg_right hL48 (by positivity)
    linarith [show L * ((n : ℝ) * L ^ 3) = (n : ℝ) * L ^ 4 by ring]
  have hn_le_hi : (n : ℝ) ≤ C_hi * (Real.sqrt (N : ℝ) * Real.sqrt L) := by
    rw [← Real.sqrt_mul hN_pos.le]
    exact hn_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hsqrtL_le : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨hL_pos.le, by
    calc L = L * 1 := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_left hL_ge1 hL_pos.le
      _ = L ^ 2 := by ring⟩
  have hz_le_q2 : (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ≤
      (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) := by
    have hσ3_Chi : (sigmaParam N) ^ 3 * C_hi * Real.sqrt L ≤ 1 := by
      rw [hσ_eq, show (1 / L ^ 2) ^ 3 * C_hi * Real.sqrt L =
        C_hi * Real.sqrt L / L ^ 6 by ring, div_le_one (by positivity)]
      calc C_hi * Real.sqrt L ≤ L * L :=
            mul_le_mul hL_Chi hsqrtL_le (Real.sqrt_nonneg _) hL_pos.le
        _ = L ^ 2 := by ring
        _ ≤ L ^ 6 := pow_le_pow_right₀ hL_ge1 (by decide)
    calc (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)
        ≤ (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (C_hi * (Real.sqrt (N : ℝ) * Real.sqrt L)) :=
          mul_le_mul_of_nonneg_left hn_le_hi (by positivity)
      _ = ((qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) *
            ((sigmaParam N) ^ 3 * C_hi * Real.sqrt L) := by ring
      _ ≤ (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) :=
          mul_le_of_le_one_right (by positivity) hσ3_Chi
  have h16_le_q2 : 16 ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
    rw [hσ_eq, one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h16L2 : 16 * L ^ 2 ≤ (N : ℝ) ^ (3 / 20 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((hLpow_le 2 (by decide)).trans hL20_le_1)
        (by norm_num : (0 : ℝ) ≤ 16)
      linarith [Real.rpow_nonneg hN_pos.le (3 / 20 : ℝ)]
    exact h16L2.trans hq2
  have hcand_mean : 4 * probParam N * (n : ℝ) ^ 2 ≤
      (5 / 2 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
    have h4p_n : 4 * probParam N * (n : ℝ) ≤ 4 * C_hi * Real.sqrt L * sigmaParam N := by
      rw [probParam_def]
      calc 4 * (sigmaParam N / Real.sqrt (N : ℝ)) * (n : ℝ)
          ≤ 4 * (sigmaParam N / Real.sqrt (N : ℝ)) *
              (C_hi * (Real.sqrt (N : ℝ) * Real.sqrt L)) :=
            mul_le_mul_of_nonneg_left hn_le_hi (by positivity)
        _ = 4 * C_hi * Real.sqrt L * sigmaParam N := by
            field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
    have hChi_q2 : 4 * C_hi * Real.sqrt L ≤
        (5 / 2 : ℝ) * ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by
      have hL1 : L ≤ L ^ 20 := by simpa using hLpow_le 1 (by decide)
      have h1 : C_hi * L ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left (hL1.trans hL20_lt.le) hC_hi_pos.le
        have hm2 : C_hi * (κ * (N : ℝ) ^ (1 / 20 : ℝ)) ≤
            (1 / 64 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) := by
          rw [show C_hi * (κ * (N : ℝ) ^ (1 / 20 : ℝ)) =
            (κ * C_hi) * (N : ℝ) ^ (1 / 20 : ℝ) by ring]
          exact mul_le_mul hκ_Chi hN3_20_ge_single (by positivity) (by norm_num)
        exact hm.trans hm2
      have h2 : C_hi * Real.sqrt L ≤ C_hi * L :=
        mul_le_mul_of_nonneg_left hsqrtL_le hC_hi_pos.le
      linarith [hq2]
    calc 4 * probParam N * (n : ℝ) ^ 2 = (4 * probParam N * (n : ℝ)) * (n : ℝ) := by ring
      _ ≤ (4 * C_hi * Real.sqrt L * sigmaParam N) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h4p_n (Nat.cast_nonneg n)
      _ ≤ ((5 / 2 : ℝ) * ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) * sigmaParam N) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hChi_q2 (sigmaParam_nonneg N)) (Nat.cast_nonneg n)
      _ = (5 / 2 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by ring
  have hsub_exp : (n : ℝ) * L ^ 3 + 2 ≤
      (5 / 8 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
    have hL5 : 4 * L ^ 5 ≤ (N : ℝ) ^ (3 / 20 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((hLpow_le 5 (by decide)).trans hL20_le_1)
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith [Real.rpow_nonneg hN_pos.le (3 / 20 : ℝ)]
    have hmain : 2 * L ^ 3 ≤
        (5 / 8 : ℝ) * (sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by
      rw [hσ_eq, show (5 / 8 : ℝ) * (1 / L ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) =
        (5 / 8 : ℝ) * ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) / L ^ 2 by ring,
        le_div_iff₀ (by positivity)]
      have h5 := hL5.trans hq2
      linarith [show 2 * L ^ 3 * L ^ 2 = 2 * L ^ 5 by ring, pow_nonneg hL_pos.le 5]
    have hm := mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg n)
    linarith [show 2 * L ^ 3 * (n : ℝ) = 2 * ((n : ℝ) * L ^ 3) by ring]
  exact ⟨hN33, hn_pos, hL48, hp_half_le, hp_le, hx3_exp, hlem13_sq, hz_ge_24, hx2hat_exp,
    hz_le_q2, h16_le_q2, hcand_mean, hsub_exp⟩

/-- Direct sample count `X_3 = |O_i(A, B, x) ∩ Γ_{i+1}|` in a single nibble step. -/
noncomputable def x3Count {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) : ℝ :=
  (#(linkEdgesBetween st.openEdges A B x ∩ gammaFromCoin st z) : ℝ)

/-- Definitional unfolding of `x3Count`. -/
theorem x3Count_def {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) :
    x3Count st A B x z = (#(linkEdgesBetween st.openEdges A B x ∩ gammaFromCoin st z) : ℝ) := rfl

/-- Evaluation of `x3Count` at coin configuration `z`. -/
@[simp, grind =]
theorem x3Count_apply {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) :
    x3Count st A B x z = (#(linkEdgesBetween st.openEdges A B x ∩ gammaFromCoin st z) : ℝ) := rfl

/-- Helper expressing `#(F ∩ subsetFromBool S u)` for `F ⊆ S` as a sum of `bernoulliCoord`s. -/
private theorem card_inter_subsetFromBool_eq_sum {α : Type*} [DecidableEq α]
    {S F : Finset α} (hFS : F ⊆ S) (u : ↥S → Bool) :
    (#(F ∩ subsetFromBool S u) : ℝ) =
      ∑ e ∈ S.attach.filter (fun e ↦ e.1 ∈ F), bernoulliCoord e u := by
  have hbij : #(F ∩ subsetFromBool S u) =
      #((S.attach.filter (fun e ↦ e.1 ∈ F)).filter (fun e ↦ u e = true)) := by
    rw [filter_filter]
    refine card_bij (fun x hx ↦ ⟨x, hFS (mem_inter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      rcases mem_inter.mp hx with ⟨hxF, hxB⟩
      rcases mem_subsetFromBool_iff.mp hxB with ⟨_, hu⟩
      exact mem_filter.mpr ⟨mem_attach _ _, hxF, hu⟩
    · intro _ _ _ _ h; exact Subtype.mk.inj h
    · intro e he
      rcases mem_filter.mp he with ⟨_, heF, hu⟩
      exact ⟨e.1, mem_inter.mpr ⟨heF, mem_subsetFromBool_iff.mpr ⟨e.2, hu⟩⟩, rfl⟩
  rw [hbij, card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [bernoulliCoord_apply]; cases u e <;> simp

/-- Generic upper-tail Chernoff bound `≤ exp(-μ_up / 4)` for `#(F ∩ subsetFromBool S u) ≥ 2 * μ_up`
under `gammaSubMeasure N S` whenever `F ⊆ S` and `probParam N * #F ≤ μ_up`. -/
theorem gammaSubMeasure_card_inter_ge_le {N : ℕ} (hN : 3 ≤ N)
    {S F : Finset (Finset (Fin N))} (hFS : F ⊆ S) {μ_up : ℝ}
    (hμ : probParam N * (#F : ℝ) ≤ μ_up) (hμ0 : 0 ≤ μ_up) :
    (gammaSubMeasure N S).real {u | 2 * μ_up ≤ (#(F ∩ subsetFromBool S u) : ℝ)} ≤
      Real.exp (-μ_up / 4) := by
  classical
  set s : Finset ↥S := S.attach.filter (fun e ↦ e.1 ∈ F)
  have hs_card : #s = #F := by
    refine card_bij (fun e _ ↦ e.1) (fun e he ↦ (mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
      ⟨⟨x, hFS hx⟩, mem_filter.mpr ⟨mem_attach _ _, hx⟩, rfl⟩
  have hmean : ∑ e ∈ s, (gammaSubMeasure N S)[bernoulliCoord e] = probParam N * (#F : ℝ) := by
    have hterm : ∀ e ∈ s, (gammaSubMeasure N S)[bernoulliCoord e] = probParam N := fun e _ ↦ by
      rw [gammaSubMeasure_def, integral_bernoulliCoord, coe_constProbParam hN]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hs_card, nsmul_eq_mul, mul_comm]
  have hindep : iIndepFun (bernoulliCoord (J := ↥S)) (gammaSubMeasure N S) := by
    rw [gammaSubMeasure_def]; exact iIndepFun_bernoulliCoord _
  have hch := (chernoff_bernoulli_upper_of_mean_le hindep (s := s)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun e _ ↦ Filter.Eventually.of_forall (bernoulliCoord_eq_zero_or_one e))
    (hmean.trans_le hμ) hμ0).2
  have hset : ({u : ↥S → Bool | 2 * μ_up ≤ (#(F ∩ subsetFromBool S u) : ℝ)} : Set _) =
      {u | μ_up + μ_up ≤ ∑ e ∈ s, bernoulliCoord e u} := by
    ext u
    simp only [Set.mem_ofPred_eq, card_inter_subsetFromBool_eq_sum hFS u, s]
    rw [two_mul]
  rw [hset]
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  rcases hμ0.eq_or_lt with rfl | hpos
  · simp
  · exact le_of_eq (by field_simp [hpos.ne']; ring)

/-- Quantitative sharpened upper-tail Chernoff bound on `x3Count` at threshold
`σ^2 * q_i * |O_i(A, B, x)|` with exponent `-σ^2 * q_i^2 * n^2 / 16`. -/
theorem stepCoin_x3Count_gt_one_le_exp_div {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) < x3Count st A B x z} ≤
          Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 / 16) := by
  obtain ⟨N₀, hReady⟩ := exists_stepQ23Ready (C_max := C_max) hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hR := hReady hN hn_lo hn_hi hi
  have hN3 : 3 ≤ N := by have := hR.hN33; omega
  set F := linkEdgesBetween st.openEdges A B x
  have hFS : F ⊆ st.openEdges := fun e he ↦ (mem_linkEdgesBetween_iff.mp he).1
  set μ_up : ℝ := (1 / 2 : ℝ) * (sigmaParam N) ^ 2 * qTraj N i * (#F : ℝ)
  have hμ0 : 0 ≤ μ_up := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (qTraj_nonneg N i)) (Nat.cast_nonneg _)
  have hμ_le : probParam N * (#F : ℝ) ≤ μ_up :=
    mul_le_mul_of_nonneg_right hR.hp_half_le (Nat.cast_nonneg _)
  have hQ_lo : (1 / 2 : ℝ) * qTraj N i * (n : ℝ) ^ 2 ≤ (#F : ℝ) := by
    have htau := half_le_tauTraj hδ0 hδ1 (by omega : 2 ≤ N) hi.le
    have hQ := ((eventG_def δ β n N i st ▸ hG).2.2.2.2.2.2 A B x hAB hA hB hx).1
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htau (qTraj_nonneg N i)) (sq_nonneg _)).trans hQ
  have hμ_lo : (1 / 4 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤ μ_up := by
    dsimp [μ_up]
    calc (1 / 4 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2
        = (1 / 2 : ℝ) * (sigmaParam N) ^ 2 * qTraj N i *
            ((1 / 2 : ℝ) * qTraj N i * (n : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (sigmaParam N) ^ 2 * qTraj N i * (#F : ℝ) :=
          mul_le_mul_of_nonneg_left hQ_lo
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (qTraj_nonneg N i))
  have hmono : (stepCoinMeasure N i st).real
        {z | (sigmaParam N) ^ 2 * qTraj N i * (#F : ℝ) < x3Count st A B x z} ≤
      (stepCoinMeasure N i st).real {z | 2 * μ_up ≤ (#(F ∩ gammaFromCoin st z) : ℝ)} := by
    refine measureReal_mono fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq, x3Count_def, μ_up, F] at hz ⊢
    linarith
  refine hmono.trans ?_
  rw [measureReal_gammaFromCoin_eq_gammaSubMeasure N i st (fun Γ ↦ 2 * μ_up ≤ (#(F ∩ Γ) : ℝ))]
  exact (gammaSubMeasure_card_inter_ge_le hN3 hFS hμ_le hμ0).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- Sharpened super-polynomial upper-tail bound `≤ exp(-n * (log N)^3 - 2)` on `x3Count` at
threshold `σ^2 * q_i * |O_i(A, B, x)|`. -/
theorem stepCoin_x3Count_gt_one_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) < x3Count st A B x z} ≤
          Real.exp (-(n : ℝ) * (Real.log (N : ℝ)) ^ 3 - 2) := by
  obtain ⟨N₁, hx3⟩ := stepCoin_x3Count_gt_one_le_exp_div (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  obtain ⟨N₂, hReady⟩ := exists_stepQ23Ready (C_max := C_max) hβ0 hβ1 hC_min
  refine ⟨max N₁ N₂, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hR := hReady ((le_max_right _ _).trans hN) hn_lo hn_hi hi
  exact (hx3 ((le_max_left _ _).trans hN) hn_lo hn_hi hi hG hAB hA hB hx).trans
    (Real.exp_le_exp.mpr (by linarith [hR.hx3_exp]))

/-- Super-polynomial upper-tail bound `≤ exp(-n * (log N)^3 - 2)` on `x3Count` at threshold
`σ^2 * q_i^2 * n^2`. -/
theorem stepCoin_x3Count_gt_sq_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 < x3Count st A B x z} ≤
          Real.exp (-(n : ℝ) * (Real.log (N : ℝ)) ^ 3 - 2) := by
  obtain ⟨N₀, hx3⟩ := stepCoin_x3Count_gt_one_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hQ_hi := ((eventG_def δ β n N i st ▸ hG).2.2.2.2.2.2 A B x hAB hA hB hx).2
  have hle : (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤
      (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
    calc (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ)
        ≤ (sigmaParam N) ^ 2 * qTraj N i * (qTraj N i * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hQ_hi (mul_nonneg (sq_nonneg _) (qTraj_nonneg N i))
      _ = (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by ring
  exact (measureReal_mono fun z hz ↦ lt_of_le_of_lt hle hz).trans
    (hx3 hN hn_lo hn_hi hi hG hAB hA hB hx)

/-- Quantitative upper-tail Chernoff bound on `x3Count` above `2 * σ^2 * q_i * |O_i(A, B, x)|`
with exponent `-σ^2 * q_i^2 * n^2 / 16`. -/
theorem stepCoin_x3Count_gt_le_exp_div {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | 2 * (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) < x3Count st A B x z} ≤
          Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 / 16) := by
  obtain ⟨N₀, hx3⟩ := stepCoin_x3Count_gt_one_le_exp_div (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hnn : 0 ≤ (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (qTraj_nonneg N i)) (Nat.cast_nonneg _)
  exact (measureReal_mono fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢; linarith).trans
    (hx3 hN hn_lo hn_hi hi hG hAB hA hB hx)

/-- Super-polynomial upper-tail bound `≤ exp(-n * (log N)^3 - 2)` on `x3Count` at threshold
`2 * σ^2 * q_i * |O_i(A, B, x)|`. -/
theorem stepCoin_x3Count_gt_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | 2 * (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) < x3Count st A B x z} ≤
          Real.exp (-(n : ℝ) * (Real.log (N : ℝ)) ^ 3 - 2) := by
  obtain ⟨N₀, hx3⟩ := stepCoin_x3Count_gt_one_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hnn : 0 ≤ (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (qTraj_nonneg N i)) (Nat.cast_nonneg _)
  exact (measureReal_mono fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢; linarith).trans
    (hx3 hN hn_lo hn_hi hi hG hAB hA hB hx)

end AsymptoticsAndX3

/-! ### 2. Heavy Pairs, Intersecting-Sets Bound, and $X_2$ Four-Piece Decomposition -/

section HeavyPairsAndDecomp

/-- Heavy-pair degree threshold `z_{A,B}(i) = σ^4 * q_i^2 * n`. -/
noncomputable def zThr (N i n : ℕ) : ℝ :=
  (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)

/-- Definitional unfolding of `zThr`. -/
theorem zThr_def (N i n : ℕ) : zThr N i n = (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) := rfl

/-- Positivity of `zThr N i n` when `2 ≤ N` and `1 ≤ n`. -/
theorem zThr_pos {N i n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) : 0 < zThr N i n := by
  rw [zThr_def]
  have hσ := sigmaParam_pos hN
  have hq := qTraj_pos N i
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- Lower bound `sParamBeta β n N ≤ zThr N i n` for `i ≤ stepCount β N`. -/
theorem sParamBeta_le_zThr (β : ℝ) {N i n : ℕ} (hi : i ≤ stepCount β N) :
    sParamBeta β (n : ℝ) N ≤ zThr N i n := by
  rw [sParamBeta_def, sParam_def, zThr_def]
  have hq : (qTraj N (stepCount β N)) ^ 2 ≤ (qTraj N i) ^ 2 :=
    pow_le_pow_left₀ (qTraj_nonneg N _) (antitone_qTraj N hi) 2
  have hnn : 0 ≤ (n : ℝ) * (sigmaParam N) ^ 4 := by positivity
  linarith [mul_le_mul_of_nonneg_left hq hnn,
    show (n : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 =
      (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) by ring]

/-- Family of `2`-element vertex subsets `P` whose `Γ`-neighborhood in `A ∪ B` has size at least
`zThr N i n`. -/
noncomputable def heavyPairsGamma (N i : ℕ) (Γ : Finset (Finset (Fin N)))
    (A B : Finset (Fin N)) (n : ℕ) : Finset (Finset (Fin N)) := by
  classical
  exact (Finset.univ.powersetCard 2).filter
    (fun P ↦ zThr N i n ≤ (#(pairSetNeighbors Γ P ∩ (A ∪ B)) : ℝ))

/-- Definitional unfolding of `heavyPairsGamma`. -/
theorem heavyPairsGamma_def (N i : ℕ) (Γ : Finset (Finset (Fin N)))
    (A B : Finset (Fin N)) (n : ℕ) :
    heavyPairsGamma N i Γ A B n = by
      classical
      exact (Finset.univ.powersetCard 2).filter
        (fun P ↦ zThr N i n ≤ (#(pairSetNeighbors Γ P ∩ (A ∪ B)) : ℝ)) := rfl

/-- Membership characterization for `heavyPairsGamma`. -/
@[simp, grind =]
theorem mem_heavyPairsGamma_iff {N i : ℕ} {Γ : Finset (Finset (Fin N))}
    {A B : Finset (Fin N)} {n : ℕ} {P : Finset (Fin N)} :
    P ∈ heavyPairsGamma N i Γ A B n ↔
      #P = 2 ∧ zThr N i n ≤ (#(pairSetNeighbors Γ P ∩ (A ∪ B)) : ℝ) := by
  classical simp [heavyPairsGamma_def, mem_powersetCard]

/-- Symmetry of `heavyPairsGamma` in `(A, B)`. -/
theorem heavyPairsGamma_comm (N i : ℕ) (Γ : Finset (Finset (Fin N)))
    (A B : Finset (Fin N)) (n : ℕ) :
    heavyPairsGamma N i Γ A B n = heavyPairsGamma N i Γ B A n := by
  ext P; simp [union_comm]

/-- Deterministic cardinality and degree-sum bounds on `heavyPairsGamma` on any state `st'`
satisfying `Γ ⊆ st'.picked` and `eventPPair N (i + 1) st'`. -/
theorem heavyPairsGamma_card_and_sum_le {N i n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {Γ : Finset (Finset (Fin N))} {st' : NibbleState N}
    (hΓ : Γ ⊆ st'.picked) (hPP : eventPPair N (i + 1) st')
    {A B : Finset (Fin N)} (hA : #A = n) (hB : #B = n)
    (hsq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤ (zThr N i n) ^ 2) :
    (#(heavyPairsGamma N i Γ A B n) : ℝ) ≤ 4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) ∧
    (∑ P ∈ heavyPairsGamma N i Γ A B n, (#(pairSetNeighbors Γ P ∩ (A ∪ B)) : ℝ)) ≤
      4 * (n : ℝ) ∧
    (∑ P ∈ heavyPairsGamma N i Γ A B n, (#(pairSetNeighbors st'.picked P ∩ (A ∪ B)) : ℝ)) ≤
      4 * (n : ℝ) := by
  classical
  set I_set := heavyPairsGamma N i Γ A B n
  set U := A ∪ B
  let U_fam : Finset (Fin N) → Finset (Fin N) := fun P ↦ pairSetNeighbors st'.picked P ∩ U
  have hU_le : (#U : ℝ) ≤ 2 * (n : ℝ) := by
    have hnat : #U ≤ n + n := (card_union_le A B).trans (by rw [hA, hB])
    have hcast : (#U : ℝ) ≤ ((n + n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast; linarith
  set y : ℝ := ((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9
  have hy_nn : 0 ≤ y := by
    have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  have hzy : 4 * (#U : ℝ) * y ≤ (zThr N i n) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le (by norm_num)) hy_nn).trans hsq
  have hz_pos : 0 < zThr N i n := zThr_pos hN hn
  have hsub : ∀ P ∈ I_set, U_fam P ⊆ U := fun _ _ ↦ inter_subset_right
  have hcard : ∀ P ∈ I_set, zThr N i n ≤ (#(U_fam P) : ℝ) := fun P hP ↦
    (mem_heavyPairsGamma_iff.mp hP).2.trans
      (Nat.cast_le.mpr (card_le_card (inter_subset_inter (pairSetNeighbors_mono hΓ P) Subset.rfl)))
  have hinter : ∀ P₁ ∈ I_set, ∀ P₂ ∈ I_set, P₁ ≠ P₂ → (#(U_fam P₁ ∩ U_fam P₂) : ℝ) ≤ y := by
    intro P₁ hP₁ P₂ hP₂ hne
    obtain ⟨u₁, v₁, huv₁, rfl⟩ := card_eq_two.mp (mem_heavyPairsGamma_iff.mp hP₁).1
    obtain ⟨u₂, v₂, huv₂, rfl⟩ := card_eq_two.mp (mem_heavyPairsGamma_iff.mp hP₂).1
    have hinc : U_fam {u₁, v₁} ∩ U_fam {u₂, v₂} ⊆
        pairNeighbors st'.picked u₁ v₁ ∩ pairNeighbors st'.picked u₂ v₂ := by
      intro w hw
      rcases mem_inter.mp hw with ⟨hw1, hw2⟩
      exact mem_inter.mpr
        ⟨pairSetNeighbors_pair_eq_pairNeighbors st'.picked huv₁ ▸ (mem_inter.mp hw1).1,
         pairSetNeighbors_pair_eq_pairNeighbors st'.picked huv₂ ▸ (mem_inter.mp hw2).1⟩
    exact (Nat.cast_le.mpr (card_le_card hinc)).trans
      ((eventPPair_def N (i + 1) st' ▸ hPP) u₁ v₁ u₂ v₂ huv₁ huv₂ hne)
  obtain ⟨hI_card, hI_sum⟩ :=
    intersecting_sets_card_and_sum_le_of_sq I_set U U_fam hsub hz_pos hzy hcard hinter
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_rhs : 2 * (#U : ℝ) / zThr N i n ≤ 4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hU_le zero_le_two) hz_pos.le).trans_eq ?_
    rw [zThr_def]; field_simp [hn_ne]; norm_num
  have hsum_picked : (∑ P ∈ I_set, (#(U_fam P) : ℝ)) ≤ 4 * (n : ℝ) := by linarith
  have hsum_gamma :
      (∑ P ∈ I_set, (#(pairSetNeighbors Γ P ∩ U) : ℝ)) ≤ 4 * (n : ℝ) :=
    (Finset.sum_le_sum fun P _ ↦ Nat.cast_le.mpr
      (card_le_card (inter_subset_inter (pairSetNeighbors_mono hΓ P) Subset.rfl))).trans hsum_picked
  exact ⟨hI_card.trans hcard_rhs, hsum_gamma, hsum_picked⟩

attribute [irreducible] heavyPairsGamma

/-- Two-step closure count `X_2 = |O_i(A, B, x) ∩ C^2_{i+1}|` in a single nibble step. -/
noncomputable def x2Count {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) : ℝ :=
  (#(linkEdgesBetween st.openEdges A B x ∩ closedTwo st.openEdges (gammaFromCoin st z)) : ℝ)

/-- Definitional unfolding of `x2Count`. -/
theorem x2Count_def {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) :
    x2Count st A B x z =
      (#(linkEdgesBetween st.openEdges A B x ∩ closedTwo st.openEdges (gammaFromCoin st z)) : ℝ) :=
  rfl

/-- Evaluation of `x2Count` at coin configuration `z`. -/
@[simp, grind =]
theorem x2Count_apply {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) :
    x2Count st A B x z =
      (#(linkEdgesBetween st.openEdges A B x ∩ closedTwo st.openEdges (gammaFromCoin st z)) : ℝ) :=
  rfl

/-- Underlying edge set for `x2HatCount`. -/
noncomputable def x2HatSet {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  let H := heavyPairsGamma N i Γ A B n
  exact (linkEdgesBetween st.openEdges A B x).filter fun f ↦
    ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
      ((tripleEdge x w a ∈ Γ ∧ tripleEdge x w b ∈ Γ ∧ ({x, w} : Finset (Fin N)) ∉ H) ∨
       (tripleEdge x w a ∈ Γ ∧ tripleEdge w a b ∈ Γ ∧
         ({x, w} : Finset (Fin N)) ∉ H ∧ ({w, a} : Finset (Fin N)) ∉ H) ∨
       (tripleEdge x w b ∈ Γ ∧ tripleEdge w a b ∈ Γ ∧
         ({x, w} : Finset (Fin N)) ∉ H ∧ ({w, b} : Finset (Fin N)) ∉ H))

/-- Definitional unfolding of `x2HatSet`. -/
theorem x2HatSet_def {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2HatSet i st A B n x Γ = by
      classical
      let H := heavyPairsGamma N i Γ A B n
      exact (linkEdgesBetween st.openEdges A B x).filter fun f ↦
        ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
          ((tripleEdge x w a ∈ Γ ∧ tripleEdge x w b ∈ Γ ∧ ({x, w} : Finset (Fin N)) ∉ H) ∨
           (tripleEdge x w a ∈ Γ ∧ tripleEdge w a b ∈ Γ ∧
             ({x, w} : Finset (Fin N)) ∉ H ∧ ({w, a} : Finset (Fin N)) ∉ H) ∨
           (tripleEdge x w b ∈ Γ ∧ tripleEdge w a b ∈ Γ ∧
             ({x, w} : Finset (Fin N)) ∉ H ∧ ({w, b} : Finset (Fin N)) ∉ H)) := rfl

/-- Membership characterization for `x2HatSet`. -/
@[simp, grind =]
theorem mem_x2HatSet_iff {N : ℕ} {i : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {n : ℕ} {x : Fin N} {Γ : Finset (Finset (Fin N))} {f : Finset (Fin N)} :
    f ∈ x2HatSet i st A B n x Γ ↔
      f ∈ linkEdgesBetween st.openEdges A B x ∧
      ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
        ((tripleEdge x w a ∈ Γ ∧ tripleEdge x w b ∈ Γ ∧
            ({x, w} : Finset (Fin N)) ∉ heavyPairsGamma N i Γ A B n) ∨
         (tripleEdge x w a ∈ Γ ∧ tripleEdge w a b ∈ Γ ∧
            ({x, w} : Finset (Fin N)) ∉ heavyPairsGamma N i Γ A B n ∧
            ({w, a} : Finset (Fin N)) ∉ heavyPairsGamma N i Γ A B n) ∨
         (tripleEdge x w b ∈ Γ ∧ tripleEdge w a b ∈ Γ ∧
            ({x, w} : Finset (Fin N)) ∉ heavyPairsGamma N i Γ A B n ∧
            ({w, b} : Finset (Fin N)) ∉ heavyPairsGamma N i Γ A B n)) := by
  classical simp [x2HatSet_def]

/-- Underlying edge set for `x2ABCount`. -/
noncomputable def x2ABSet {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact (linkEdgesBetween st.openEdges A B x).filter fun f ↦
    ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
      tripleEdge x w a ∈ Γ ∧ tripleEdge x w b ∈ Γ ∧
      ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n

/-- Definitional unfolding of `x2ABSet`. -/
theorem x2ABSet_def {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2ABSet i st A B n x Γ = by
      classical
      exact (linkEdgesBetween st.openEdges A B x).filter fun f ↦
        ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
          tripleEdge x w a ∈ Γ ∧ tripleEdge x w b ∈ Γ ∧
          ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n := rfl

/-- Membership characterization for `x2ABSet`. -/
@[simp, grind =]
theorem mem_x2ABSet_iff {N : ℕ} {i : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {n : ℕ} {x : Fin N} {Γ : Finset (Finset (Fin N))} {f : Finset (Fin N)} :
    f ∈ x2ABSet i st A B n x Γ ↔
      f ∈ linkEdgesBetween st.openEdges A B x ∧
      ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
        tripleEdge x w a ∈ Γ ∧ tripleEdge x w b ∈ Γ ∧
        ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n := by
  classical simp [x2ABSet_def]

/-- Underlying edge set for `x2B2Count`. -/
noncomputable def x2B2Set {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact (linkEdgesBetween st.openEdges A B x).filter fun f ↦
    ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
      tripleEdge w a b ∈ Γ ∧
      (({w, a} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n ∨
       ({w, b} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n)

/-- Definitional unfolding of `x2B2Set`. -/
theorem x2B2Set_def {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2B2Set i st A B n x Γ = by
      classical
      exact (linkEdgesBetween st.openEdges A B x).filter fun f ↦
        ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
          tripleEdge w a b ∈ Γ ∧
          (({w, a} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n ∨
           ({w, b} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n) := rfl

/-- Membership characterization for `x2B2Set`. -/
@[simp, grind =]
theorem mem_x2B2Set_iff {N : ℕ} {i : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {n : ℕ} {x : Fin N} {Γ : Finset (Finset (Fin N))} {f : Finset (Fin N)} :
    f ∈ x2B2Set i st A B n x Γ ↔
      f ∈ linkEdgesBetween st.openEdges A B x ∧
      ∃ a ∈ A, ∃ b ∈ B, f = tripleEdge x a b ∧ ∃ w : Fin N, w ∉ ({x, a, b} : Finset (Fin N)) ∧
        tripleEdge w a b ∈ Γ ∧
        (({w, a} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n ∨
         ({w, b} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n) := by
  classical simp [x2B2Set_def]

/-- Underlying edge set for `x2SubCount`. -/
noncomputable def x2SubSet {N : ℕ} (i : ℕ) (st : NibbleState N) (U V : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact (linkEdgesBetween st.openEdges U V x).filter fun f ↦
    ∃ u ∈ U, ∃ v ∈ V, f = tripleEdge x u v ∧ ∃ w : Fin N, w ∉ ({x, u, v} : Finset (Fin N)) ∧
      tripleEdge x w u ∈ Γ ∧ tripleEdge w u v ∈ Γ ∧
      ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ U V n

/-- Definitional unfolding of `x2SubSet`. -/
theorem x2SubSet_def {N : ℕ} (i : ℕ) (st : NibbleState N) (U V : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2SubSet i st U V n x Γ = by
      classical
      exact (linkEdgesBetween st.openEdges U V x).filter fun f ↦
        ∃ u ∈ U, ∃ v ∈ V, f = tripleEdge x u v ∧ ∃ w : Fin N, w ∉ ({x, u, v} : Finset (Fin N)) ∧
          tripleEdge x w u ∈ Γ ∧ tripleEdge w u v ∈ Γ ∧
          ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ U V n := rfl

/-- Membership characterization for `x2SubSet`. -/
@[simp, grind =]
theorem mem_x2SubSet_iff {N : ℕ} {i : ℕ} {st : NibbleState N} {U V : Finset (Fin N)}
    {n : ℕ} {x : Fin N} {Γ : Finset (Finset (Fin N))} {f : Finset (Fin N)} :
    f ∈ x2SubSet i st U V n x Γ ↔
      f ∈ linkEdgesBetween st.openEdges U V x ∧
      ∃ u ∈ U, ∃ v ∈ V, f = tripleEdge x u v ∧ ∃ w : Fin N, w ∉ ({x, u, v} : Finset (Fin N)) ∧
        tripleEdge x w u ∈ Γ ∧ tripleEdge w u v ∈ Γ ∧
        ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ U V n := by
  classical simp [x2SubSet_def]

/-- Light-witness closure count `\hat{X}_2`: open link edges `xab` closed by a witness `w ∉ {x,a,b}`
whose active pairs (`{x, w}` and, for types `1` and `2`, `{w, a}` or `{w, b}`) are not in
`heavyPairsGamma`. -/
noncomputable def x2HatCount {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : ℝ :=
  (#(x2HatSet i st A B n x Γ) : ℝ)

/-- Definitional unfolding of `x2HatCount`. -/
theorem x2HatCount_def {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2HatCount i st A B n x Γ = (#(x2HatSet i st A B n x Γ) : ℝ) := rfl

/-- Heavy-root `AB` closure count `X_2^{AB}`: open link edges `xab` closed via `xwa, xwb ∈ Γ` with
`{x, w} ∈ heavyPairsGamma`. -/
noncomputable def x2ABCount {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : ℝ :=
  (#(x2ABSet i st A B n x Γ) : ℝ)

/-- Definitional unfolding of `x2ABCount`. -/
theorem x2ABCount_def {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2ABCount i st A B n x Γ = (#(x2ABSet i st A B n x Γ) : ℝ) := rfl

/-- Heavy non-root closure count `X_2^{\mathrm{nr}}`: open link edges `xab` closed via `wab ∈ Γ`
with `{w, a} ∈ heavyPairsGamma` or `{w, b} ∈ heavyPairsGamma`. -/
noncomputable def x2B2Count {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : ℝ :=
  (#(x2B2Set i st A B n x Γ) : ℝ)

/-- Definitional unfolding of `x2B2Count`. -/
theorem x2B2Count_def {N : ℕ} (i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2B2Count i st A B n x Γ = (#(x2B2Set i st A B n x Γ) : ℝ) := rfl

/-- Heavy-root mixed closure count `X_2^{U,\mathrm{sub}}`: open link edges `xuv` (`u ∈ U, v ∈ V`)
closed via `xwu ∈ Γ` and `wuv ∈ Γ` with `{x, w} ∈ heavyPairsGamma`. -/
noncomputable def x2SubCount {N : ℕ} (i : ℕ) (st : NibbleState N) (U V : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) : ℝ :=
  (#(x2SubSet i st U V n x Γ) : ℝ)

/-- Definitional unfolding of `x2SubCount`. -/
theorem x2SubCount_def {N : ℕ} (i : ℕ) (st : NibbleState N) (U V : Finset (Fin N))
    (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    x2SubCount i st U V n x Γ = (#(x2SubSet i st U V n x Γ) : ℝ) := rfl

attribute [irreducible] x2HatSet x2ABSet x2B2Set x2SubSet

/-- Characterization of any `K_4^-`-triple `(tripleEdge x a b, e₁, e₂)`: there exists a fourth
vertex `w ∉ {x, a, b}` such that `{e₁, e₂}` contains one of `{xwa, xwb}`, `{xwa, wab}`, or
`{xwb, wab}`. -/
private theorem exists_witness_of_isK4MinusTriple_tripleEdge {V : Type*} [DecidableEq V]
    {x a b : V} {e₁ e₂ : Finset V} (htr : IsK4MinusTriple (tripleEdge x a b) e₁ e₂) :
    ∃ w : V, w ∉ ({x, a, b} : Finset V) ∧
      ((e₁ = tripleEdge x w a ∧ e₂ = tripleEdge x w b) ∨
       (e₁ = tripleEdge x w b ∧ e₂ = tripleEdge x w a) ∨
       (e₁ = tripleEdge x w a ∧ e₂ = tripleEdge w a b) ∨
       (e₁ = tripleEdge w a b ∧ e₂ = tripleEdge x w a) ∨
       (e₁ = tripleEdge x w b ∧ e₂ = tripleEdge w a b) ∨
       (e₁ = tripleEdge w a b ∧ e₂ = tripleEdge x w b)) := by
  rcases isK4MinusTriple_iff.mp htr with ⟨hf3, he1_3, he2_3, hfe1, hfe2, he12, hS4⟩
  set f := tripleEdge x a b
  set S := f ∪ e₁ ∪ e₂
  have hfS : f ⊆ S := subset_union_left.trans subset_union_left
  obtain ⟨w, hw⟩ := (card_eq_one (s := S \ f)).mp (by rw [card_sdiff_of_subset hfS, hS4, hf3])
  rcases mem_sdiff.mp (hw ▸ mem_singleton_self w) with ⟨hwS, hwf⟩
  have hwf' : w ∉ ({x, a, b} : Finset V) := by simpa [f, tripleEdge_def] using hwf
  have hS_eq : S = insert w f := by
    refine (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hwS, hfS⟩) ?_).symm
    rw [hS4, card_insert_of_notMem hwf, hf3]
  have hedge_form : ∀ e : Finset V, e ⊆ S → #e = 3 → e ≠ f →
      e = tripleEdge x w a ∨ e = tripleEdge x w b ∨ e = tripleEdge w a b := by
    intro e heS he3 hef
    have hwe : w ∈ e := by
      by_contra hnot
      have he_sub : e ⊆ f := fun z hz ↦ by
        rcases mem_insert.mp (hS_eq ▸ heS hz) with rfl | hzf
        · exact absurd hz hnot
        · exact hzf
      exact hef (eq_of_subset_of_card_le he_sub (by omega))
    have her_sub : e.erase w ⊆ {x, a, b} := fun z hz ↦ by
      rcases mem_erase.mp hz with ⟨hzw, hze⟩
      have := hS_eq ▸ heS hze
      simpa [f, tripleEdge_def, hzw] using this
    obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hwe, he3])
    have hu_mem := her_sub (huv_eq ▸ mem_insert_self u {v})
    have hv_mem := her_sub (huv_eq ▸ mem_insert_of_mem (mem_singleton_self v))
    have he_ins : e = tripleEdge w u v := by rw [tripleEdge_def, ← huv_eq, insert_erase hwe]
    simp only [mem_insert, mem_singleton] at hu_mem hv_mem
    rcases hu_mem with hu | hu | hu <;> rcases hv_mem with hv | hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · exact Or.inl (by rw [he_ins, hu, hv, tripleEdge_comm12])
    · exact Or.inr (Or.inl (by rw [he_ins, hu, hv, tripleEdge_comm12]))
    · exact Or.inl (by rw [he_ins, hu, hv, tripleEdge_comm23, tripleEdge_comm12])
    · exact absurd (hu.trans hv.symm) huv
    · exact Or.inr (Or.inr (by rw [he_ins, hu, hv]))
    · exact Or.inr (Or.inl (by rw [he_ins, hu, hv, tripleEdge_comm23, tripleEdge_comm12]))
    · exact Or.inr (Or.inr (by rw [he_ins, hu, hv, tripleEdge_comm23]))
    · exact absurd (hu.trans hv.symm) huv
  have h1 := hedge_form e₁ (subset_union_right.trans subset_union_left) he1_3 hfe1.symm
  have h2 := hedge_form e₂ subset_union_right he2_3 hfe2.symm
  refine ⟨w, hwf', ?_⟩
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) he12
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact absurd (h1.trans h2.symm) he12
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
  · exact absurd (h1.trans h2.symm) he12

/-- Deterministic decomposition bound `x2Count ≤ x2HatCount + x2ABCount + x2B2Count +
x2SubCount A B + x2SubCount B A` for every coin configuration `z`. -/
theorem x2Count_le_sum_pieces {N : ℕ} (i : ℕ) (st : NibbleState N)
    (A B : Finset (Fin N)) (n : ℕ) (x : Fin N) (z : StepCoin st) :
    x2Count st A B x z ≤
      x2HatCount i st A B n x (gammaFromCoin st z) +
      x2ABCount i st A B n x (gammaFromCoin st z) +
      x2B2Count i st A B n x (gammaFromCoin st z) +
      x2SubCount i st A B n x (gammaFromCoin st z) +
      x2SubCount i st B A n x (gammaFromCoin st z) := by
  classical
  set Γ := gammaFromCoin st z
  have hH_symm : heavyPairsGamma N i Γ B A n = heavyPairsGamma N i Γ A B n :=
    heavyPairsGamma_comm N i Γ B A n
  have hcov : linkEdgesBetween st.openEdges A B x ∩ closedTwo st.openEdges Γ ⊆
      x2HatSet i st A B n x Γ ∪ x2ABSet i st A B n x Γ ∪ x2B2Set i st A B n x Γ ∪
      x2SubSet i st A B n x Γ ∪ x2SubSet i st B A n x Γ := by
    intro f hf
    rcases mem_inter.mp hf with ⟨hf_link, hf_c2⟩
    rcases mem_linkEdgesBetween_iff.mp hf_link with ⟨_, _, a, ha, b, hb, rfl⟩
    rcases (mem_closedTwo_iff.mp hf_c2).2 with ⟨e₁, he₁, e₂, he₂, htr⟩
    obtain ⟨w, hw_not, hcases⟩ :=
      exists_witness_of_isK4MinusTriple_tripleEdge (by simpa [tripleEdge_def] using htr)
    have h_ab : tripleEdge x w a ∈ Γ → tripleEdge x w b ∈ Γ →
        ({x, a, b} : Finset (Fin N)) ∈ x2HatSet i st A B n x Γ ∨
          ({x, a, b} : Finset (Fin N)) ∈ x2ABSet i st A B n x Γ := fun h1 h2 ↦ by
      by_cases hxw : ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n
      · exact Or.inr (mem_x2ABSet_iff.mpr ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, h1, h2, hxw⟩)
      · exact Or.inl (mem_x2HatSet_iff.mpr
          ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, Or.inl ⟨h1, h2, hxw⟩⟩)
    have h_a : tripleEdge x w a ∈ Γ → tripleEdge w a b ∈ Γ →
        ({x, a, b} : Finset (Fin N)) ∈ x2HatSet i st A B n x Γ ∨
          ({x, a, b} : Finset (Fin N)) ∈ x2B2Set i st A B n x Γ ∨
          ({x, a, b} : Finset (Fin N)) ∈ x2SubSet i st A B n x Γ := fun h1 h2 ↦ by
      by_cases hwa : ({w, a} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n
      · exact Or.inr (Or.inl (mem_x2B2Set_iff.mpr
          ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, h2, Or.inl hwa⟩))
      · by_cases hxw : ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n
        · exact Or.inr (Or.inr (mem_x2SubSet_iff.mpr
            ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, h1, h2, hxw⟩))
        · exact Or.inl (mem_x2HatSet_iff.mpr
            ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, Or.inr (Or.inl ⟨h1, h2, hxw, hwa⟩)⟩)
    have h_b : tripleEdge x w b ∈ Γ → tripleEdge w a b ∈ Γ →
        ({x, a, b} : Finset (Fin N)) ∈ x2HatSet i st A B n x Γ ∨
          ({x, a, b} : Finset (Fin N)) ∈ x2B2Set i st A B n x Γ ∨
          ({x, a, b} : Finset (Fin N)) ∈ x2SubSet i st B A n x Γ := fun h1 h2 ↦ by
      by_cases hwb : ({w, b} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n
      · exact Or.inr (Or.inl (mem_x2B2Set_iff.mpr
          ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, h2, Or.inr hwb⟩))
      · by_cases hxw : ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ A B n
        · have hf_link' : ({x, a, b} : Finset (Fin N)) ∈ linkEdgesBetween st.openEdges B A x := by
            rwa [linkEdgesBetween_comm]
          have hw_not' : w ∉ ({x, b, a} : Finset (Fin N)) := by
            rw [← tripleEdge_def, tripleEdge_comm23, tripleEdge_def]; exact hw_not
          have h2' : tripleEdge w b a ∈ Γ := by rwa [tripleEdge_comm23]
          have hxw' : ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ B A n := by rwa [hH_symm]
          exact Or.inr (Or.inr (mem_x2SubSet_iff.mpr ⟨hf_link', b, hb, a, ha,
            tripleEdge_comm23 x a b, w, hw_not', h1, h2', hxw'⟩))
        · exact Or.inl (mem_x2HatSet_iff.mpr
            ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, Or.inr (Or.inr ⟨h1, h2, hxw, hwb⟩)⟩)
    simp only [mem_union]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h_ab he₁ he₂ with h | h <;> [exact Or.inl (Or.inl (Or.inl (Or.inl h)));
        exact Or.inl (Or.inl (Or.inl (Or.inr h)))]
    · rcases h_ab he₂ he₁ with h | h <;> [exact Or.inl (Or.inl (Or.inl (Or.inl h)));
        exact Or.inl (Or.inl (Or.inl (Or.inr h)))]
    · rcases h_a he₁ he₂ with h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · rcases h_a he₂ he₁ with h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · rcases h_b he₁ he₂ with h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · rcases h_b he₂ he₁ with h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
  have hcard_nat : #(linkEdgesBetween st.openEdges A B x ∩ closedTwo st.openEdges Γ) ≤
      #(x2HatSet i st A B n x Γ) + #(x2ABSet i st A B n x Γ) + #(x2B2Set i st A B n x Γ) +
      #(x2SubSet i st A B n x Γ) + #(x2SubSet i st B A n x Γ) :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  rw [x2Count_def, x2HatCount_def, x2ABCount_def, x2B2Count_def, x2SubCount_def, x2SubCount_def]
  exact_mod_cast hcard_nat

/-! ### 3. Deterministic Bounds on Heavy-Pair Pieces $X_2^{AB}$ and $X_2^{\mathrm{nr}}$ -/

/-- Padding helper: any subset `S ⊆ U` with `0 ≤ z ≤ #U` extends to `S' ⊆ U` satisfying `S ⊆ S'`,
`z ≤ #S'`, and `#S' ≤ max #S (z + 1)`. -/
private theorem exists_superset_card_ge_le {α : Type*} {S U : Finset α}
    (hSU : S ⊆ U) {z : ℝ} (hz0 : 0 ≤ z) (hzU : z ≤ (#U : ℝ)) :
    ∃ S' : Finset α, S' ⊆ U ∧ S ⊆ S' ∧ z ≤ (#S' : ℝ) ∧ (#S' : ℝ) ≤ max (#S : ℝ) (z + 1) := by
  classical
  let m : ℕ := Nat.ceil z
  have hmU : m ≤ #U := Nat.ceil_le.mpr hzU
  by_cases hSm : m ≤ #S
  · exact ⟨S, hSU, Subset.rfl, (Nat.le_ceil z).trans (Nat.cast_le.mpr hSm), le_max_left _ _⟩
  · push Not at hSm
    have hdiff : m - #S ≤ #(U \ S) := by rw [card_sdiff_of_subset hSU]; omega
    obtain ⟨E, hEU, hEcard⟩ := exists_subset_card_eq hdiff
    have hdisj : Disjoint S E := disjoint_left.mpr fun a haS haE ↦ (mem_sdiff.mp (hEU haE)).2 haS
    refine ⟨S ∪ E, union_subset hSU (hEU.trans sdiff_subset), subset_union_left, ?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, hEcard, Nat.add_sub_of_le hSm.le]
      exact Nat.le_ceil z
    · rw [card_union_of_disjoint hdisj, hEcard, Nat.add_sub_of_le hSm.le]
      refine le_trans ?_ (le_max_right _ _)
      rcases hz0.eq_or_lt with rfl | hz_pos
      · simp [m]
      · exact (Nat.ceil_lt_add_one hz_pos.le).le

/-- Deterministic bound `x2ABCount ≤ 12 * σ * q_i^2 * √N * n` under `eventQPlus` at step `i` and
`eventN`, `eventPPair` at step `i + 1`. -/
theorem x2ABCount_le {β : ℝ} {N i n : ℕ} (hN : 3 ≤ N) (hn : 1 ≤ n) (hi : i ≤ stepCount β N)
    {st : NibbleState N} {z : StepCoin st}
    (hQP : eventQPlus β n N i st)
    (hN_next : eventN N (i + 1) (coinToNextState st z))
    (hPP_next : eventPPair N (i + 1) (coinToNextState st z))
    {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hA : #A = n) (hB : #B = n) (hx : x ∉ A ∪ B)
    (hsq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤ (zThr N i n) ^ 2)
    (hz24 : 24 ≤ zThr N i n)
    (hz_q2 : zThr N i n ≤ (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) :
    x2ABCount i st A B n x (gammaFromCoin st z) ≤
      12 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
  classical
  set Γ := gammaFromCoin st z
  set H := heavyPairsGamma N i Γ A B n
  have hΓ_picked : Γ ⊆ (coinToNextState st z).picked := by
    rw [coinToNextState_picked]; exact subset_union_right
  have hsum_H := (heavyPairsGamma_card_and_sum_le (by omega) hn hΓ_picked hPP_next hA hB hsq).2.1
  set W : Finset (Fin N) := Finset.univ.filter (fun w ↦ w ≠ x ∧ ({x, w} : Finset (Fin N)) ∈ H)
  have hz0 : 0 ≤ zThr N i n := by linarith
  have hz_le_n : zThr N i n ≤ (n : ℝ) := by
    rw [zThr_def]
    have hσ4 : (sigmaParam N) ^ 4 ≤ 1 := pow_le_one₀ (sigmaParam_nonneg N) (sigmaParam_lt_one
      (by omega)).le
    have hq2 : (qTraj N i) ^ 2 ≤ 1 := pow_le_one₀ (qTraj_nonneg N i) (qTraj_le_one N i)
    calc (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)
        ≤ 1 * 1 * (n : ℝ) := mul_le_mul_of_nonneg_right
          (mul_le_mul hσ4 hq2 (sq_nonneg _) zero_le_one) (Nat.cast_nonneg n)
      _ = (n : ℝ) := by ring
  have hw_bound : ∀ w ∈ W,
      (#(linkEdgesBetween st.openEdges (pairNeighbors Γ x w ∩ A) (pairNeighbors Γ x w ∩ B) x) : ℝ) ≤
        3 * ((qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) *
          (#(pairSetNeighbors Γ {x, w} ∩ (A ∪ B)) : ℝ) := by
    intro w hwW
    rcases mem_filter.mp hwW with ⟨_, hwx, hxwH⟩
    set Aw := pairNeighbors Γ x w ∩ A
    set Bw := pairNeighbors Γ x w ∩ B
    obtain ⟨A₀, hA₀A, hAwA₀, hzA₀, hA₀_hi⟩ := exists_superset_card_ge_le (S := Aw) (U := A)
      inter_subset_right hz0 (by rw [hA]; exact hz_le_n)
    obtain ⟨B₀, hB₀B, hBwB₀, hzB₀, hB₀_hi⟩ := exists_superset_card_ge_le (S := Bw) (U := B)
      inter_subset_right hz0 (by rw [hB]; exact hz_le_n)
    have hdisj0 : Disjoint A₀ B₀ := hAB.mono hA₀A hB₀B
    have hx0 : x ∉ A₀ ∪ B₀ := fun h ↦ hx (mem_union.mpr
      ((mem_union.mp h).imp (fun ha ↦ hA₀A ha) (fun hb ↦ hB₀B hb)))
    have hs_le : sParamBeta β (n : ℝ) N ≤ zThr N i n := sParamBeta_le_zThr β hi
    have hlink_sub : linkEdgesBetween st.openEdges Aw Bw x ⊆
        linkEdgesBetween st.openEdges A₀ B₀ x := fun e he ↦ by
      rcases mem_linkEdgesBetween_iff.mp he with ⟨heO, he3, a, ha, b, hb, rfl⟩
      exact mem_linkEdgesBetween_iff.mpr ⟨heO, he3, a, hAwA₀ ha, b, hBwB₀ hb, rfl⟩
    have hqp := (eventQPlus_def β n N i st ▸ hQP) A₀ B₀ x hdisj0
      (hs_le.trans hzA₀) (hs_le.trans hzB₀) hx0
    have hN_deg : (#(pairNeighbors Γ x w) : ℝ) ≤
        2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) := by
      have h := ((eventN_def N (i + 1) (coinToNextState st z) ▸ hN_next) x w).2
      simpa [coinToNextState_lastGamma, Γ] using h
    have hAw_le : (#Aw : ℝ) ≤ 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) :=
      (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hN_deg
    have hz1_le_deg : zThr N i n + 1 ≤ 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) := by
      have h1 : (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) ≤
          qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) := by
        have hnn : 0 ≤ qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) :=
          mul_nonneg (mul_nonneg (qTraj_nonneg N i) (sigmaParam_nonneg N)) (Real.sqrt_nonneg _)
        calc (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)
            = qTraj N i * (qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) := by ring
          _ ≤ 1 * (qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (qTraj_le_one N i) hnn
          _ = qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) := one_mul _
      linarith [hz_q2]
    have hA₀_bound : (#A₀ : ℝ) ≤ 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) :=
      hA₀_hi.trans (max_le hAw_le hz1_le_deg)
    set dw : ℝ := (#(pairSetNeighbors Γ {x, w} ∩ (A ∪ B)) : ℝ)
    have hzdw : zThr N i n ≤ dw := (mem_heavyPairsGamma_iff.mp hxwH).2
    have hBw_le_dw : (#Bw : ℝ) ≤ dw := by
      refine Nat.cast_le.mpr (card_le_card ?_)
      rw [pairSetNeighbors_pair_eq_pairNeighbors Γ (Ne.symm hwx)]
      exact inter_subset_inter Subset.rfl subset_union_right
    have hB₀_bound : (#B₀ : ℝ) ≤ (3 / 2 : ℝ) * dw :=
      hB₀_hi.trans (max_le (by linarith) (by linarith))
    calc (#(linkEdgesBetween st.openEdges Aw Bw x) : ℝ)
        ≤ (#(linkEdgesBetween st.openEdges A₀ B₀ x) : ℝ) :=
          Nat.cast_le.mpr (card_le_card hlink_sub)
      _ ≤ qTraj N i * (#A₀ : ℝ) * (#B₀ : ℝ) := hqp
      _ ≤ qTraj N i * (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) * ((3 / 2 : ℝ) * dw) := by
          have h1 := mul_le_mul hA₀_bound hB₀_bound (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (qTraj_nonneg N i))
              (sigmaParam_nonneg N)) (Real.sqrt_nonneg _))
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (qTraj_nonneg N i)
      _ = 3 * ((qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) * dw := by ring
  have hcov : x2ABSet i st A B n x Γ ⊆ W.biUnion (fun w ↦
      linkEdgesBetween st.openEdges (pairNeighbors Γ x w ∩ A) (pairNeighbors Γ x w ∩ B) x) := by
    intro f hf
    rcases mem_x2ABSet_iff.mp hf with ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, hxwa, hxwb, hxwH⟩
    rcases mem_linkEdgesBetween_iff.mp hf_link with ⟨heO, he3, _⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    rcases hw_not with ⟨hwx, hwa, hwb⟩
    rcases card_tripleEdge_eq_three_iff.mp he3 with ⟨hxa, hxb, _⟩
    refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hwx, hxwH⟩,
      mem_linkEdgesBetween_iff.mpr ⟨heO, he3, a, mem_inter.mpr
        ⟨mem_pairNeighbors_iff.mpr ⟨Ne.symm hwx, Ne.symm hxa, Ne.symm hwa, hxwa⟩, ha⟩,
        b, mem_inter.mpr
        ⟨mem_pairNeighbors_iff.mpr ⟨Ne.symm hwx, Ne.symm hxb, Ne.symm hwb, hxwb⟩, hb⟩, rfl⟩⟩
  have hcard_le : (x2ABCount i st A B n x Γ) ≤
      ∑ w ∈ W,
        (#(linkEdgesBetween st.openEdges (pairNeighbors Γ x w ∩ A)
          (pairNeighbors Γ x w ∩ B) x) : ℝ) := by
    rw [x2ABCount_def]
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have hsum_W : (∑ w ∈ W, (#(pairSetNeighbors Γ {x, w} ∩ (A ∪ B)) : ℝ)) ≤ 4 * (n : ℝ) := by
    have hinj : Set.InjOn (fun w : Fin N ↦ ({x, w} : Finset (Fin N))) W := by
      intro w₁ hw₁ w₂ hw₂ hEq
      change ({x, w₁} : Finset (Fin N)) = {x, w₂} at hEq
      have hw₁x : w₁ ≠ x := (mem_filter.mp hw₁).2.1
      have hmem : w₁ ∈ ({x, w₂} : Finset (Fin N)) := by
        rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hmem with rfl | h
      · exact absurd rfl hw₁x
      · exact mem_singleton.mp h
    have himg_sub : W.image (fun w ↦ ({x, w} : Finset (Fin N))) ⊆ H := by
      intro P hP
      rcases mem_image.mp hP with ⟨w, hw, rfl⟩
      exact (mem_filter.mp hw).2.2
    rw [← Finset.sum_image (f := fun P ↦ (#(pairSetNeighbors Γ P ∩ (A ∪ B)) : ℝ)) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      hsum_H
  calc x2ABCount i st A B n x Γ
      ≤ ∑ w ∈ W, 3 * ((qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) *
          (#(pairSetNeighbors Γ {x, w} ∩ (A ∪ B)) : ℝ) :=
        hcard_le.trans (Finset.sum_le_sum hw_bound)
    _ = 3 * ((qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) *
          ∑ w ∈ W, (#(pairSetNeighbors Γ {x, w} ∩ (A ∪ B)) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 3 * ((qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ)) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_W
          (mul_nonneg zero_le_three (mul_nonneg (mul_nonneg (sq_nonneg (qTraj N i))
            (sigmaParam_nonneg N)) (Real.sqrt_nonneg _)))
    _ = 12 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by ring

/-- Deterministic bound `x2B2Count ≤ 8 * n` (and hence `≤ σ * q_i^2 * √N * n` for large `N`) under
`eventPPair` at step `i + 1`. -/
theorem x2B2Count_le {N i n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {st : NibbleState N} {z : StepCoin st}
    (hPP_next : eventPPair N (i + 1) (coinToNextState st z))
    {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hA : #A = n) (hB : #B = n)
    (hsq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤ (zThr N i n) ^ 2) :
    x2B2Count i st A B n x (gammaFromCoin st z) ≤ 8 * (n : ℝ) := by
  classical
  set Γ := gammaFromCoin st z
  set H := heavyPairsGamma N i Γ A B n
  have hΓ_picked : Γ ⊆ (coinToNextState st z).picked := by
    rw [coinToNextState_picked]; exact subset_union_right
  have hsum_H := (heavyPairsGamma_card_and_sum_le hN hn hΓ_picked hPP_next hA hB hsq).2.1
  have hcov : x2B2Set i st A B n x Γ ⊆
      H.biUnion (fun P ↦ (pairSetNeighbors Γ P ∩ (A ∪ B)).biUnion
        (fun u ↦ P.image (fun v ↦ tripleEdge x v u))) := by
    intro f hf
    rcases mem_x2B2Set_iff.mp hf with ⟨_, a, ha, b, hb, rfl, w, hw_not, hwab, hH_or⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    rcases hw_not with ⟨_, hwa, hwb⟩
    have hab : a ≠ b := fun h ↦ disjoint_left.mp hAB ha (h ▸ hb)
    rcases hH_or with hwaH | hwbH
    · have hb_mem : b ∈ pairSetNeighbors Γ {w, a} ∩ (A ∪ B) := by
        refine mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨?_, ?_⟩, mem_union_right A hb⟩
        · simp [Ne.symm hwb, Ne.symm hab]
        · convert hwab using 1; rw [tripleEdge_def]
          ext; simp only [mem_insert, mem_singleton]; tauto
      exact mem_biUnion.mpr ⟨{w, a}, hwaH, mem_biUnion.mpr ⟨b, hb_mem,
        mem_image.mpr ⟨a, mem_insert_of_mem (mem_singleton_self a), rfl⟩⟩⟩
    · have ha_mem : a ∈ pairSetNeighbors Γ {w, b} ∩ (A ∪ B) := by
        refine mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨?_, ?_⟩, mem_union_left B ha⟩
        · simp [Ne.symm hwa, hab]
        · convert hwab using 1; rw [tripleEdge_def]
          ext; simp only [mem_insert, mem_singleton]; tauto
      exact mem_biUnion.mpr ⟨{w, b}, hwbH, mem_biUnion.mpr ⟨a, ha_mem,
        mem_image.mpr ⟨b, mem_insert_of_mem (mem_singleton_self b), tripleEdge_comm23 x b a⟩⟩⟩
  have hnat : #(x2B2Set i st A B n x Γ) ≤
      ∑ P ∈ H, 2 * #(pairSetNeighbors Γ P ∩ (A ∪ B)) := by
    refine (card_le_card hcov).trans (card_biUnion_le.trans (Finset.sum_le_sum fun P hP ↦ ?_))
    have hP2 : #P = 2 := (mem_heavyPairsGamma_iff.mp hP).1
    refine card_biUnion_le.trans ?_
    calc ∑ u ∈ pairSetNeighbors Γ P ∩ (A ∪ B), #(P.image (fun v ↦ tripleEdge x v u))
        ≤ ∑ _u ∈ pairSetNeighbors Γ P ∩ (A ∪ B), 2 :=
          Finset.sum_le_sum fun _ _ ↦ card_image_le.trans_eq hP2
      _ = 2 * #(pairSetNeighbors Γ P ∩ (A ∪ B)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [x2B2Count_def]
  have hcast : (#(x2B2Set i st A B n x Γ) : ℝ) ≤
      2 * ∑ P ∈ H, (#(pairSetNeighbors Γ P ∩ (A ∪ B)) : ℝ) := by
    rw [Finset.mul_sum]; exact_mod_cast hnat
  linarith

end HeavyPairsAndDecomp

end Papers.arxiv_2504_06076
