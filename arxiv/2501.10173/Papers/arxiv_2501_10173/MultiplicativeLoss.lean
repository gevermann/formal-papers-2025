module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Schönenberger and Hans-Georg Beyer,
   "Optimal Restart Strategies for Parameter-dependent Optimization Algorithms",
   arXiv:2501.10173 (v1), https://arxiv.org/abs/2501.10173v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_10173.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Positivity

/-!
# Loss Bounds for the Multiplicative Restart Strategies ($\mathcal{R}^\times$ and $\mathcal{R}^*$)

Explicit closed-form upper and lower bounds on the reduced loss functions of the directly rounded
multiplicative restart strategy $\mathcal{R}^\times$ ($\lambda_k = \lceil \lambda_0 \rho^k \rceil$)
and the iteratively rounded multiplicative restart strategy $\mathcal{R}^*$
($\lambda_{k+1} = \lceil \lambda_k \rho \rceil$), following Subsections 3.2 and 3.3 of Lisa
Schönenberger and Hans-Georg Beyer, *Optimal Restart Strategies for Parameter-dependent
Optimization Algorithms* (`arXiv:2501.10173v1`).

For $\mathcal{R}^\times$, we establish the strict and non-strict global upper bound
$\mathcal{L}^\times_{\mathrm{up}}$ and lower bound $\mathcal{L}^\times_{\mathrm{low}}$ for all
$\rho > 1$, $\lambda_0 > 0$, and $\hat{\lambda} \ge \lambda_0$.

For $\mathcal{R}^*$, we introduce the discrete auxiliary envelopes $\mathcal{F}_{\mathrm{up}}(k)$
and $\mathcal{F}_{\mathrm{low}}(k)$ bounding the post-restart peak loss at $\lambda_k + 1$ and the
pre-restart trough loss at $\lambda_k$, derive the closed-form upper and lower bounds
$\mathcal{L}^*_{\mathrm{up}}$ and $\mathcal{L}^*_{\mathrm{low}}$ for all $\hat{\lambda} \ge
\lambda_0$, prove the algebraic identity $\mathcal{L}^*_{\mathrm{up}} =
\mathcal{L}^\times_{\mathrm{up}}$, and compare the lower bounds via
$\mathcal{L}^*_{\mathrm{low}} \le \mathcal{L}^\times_{\mathrm{low}} < \mathcal{L}^\times$.

## Main declarations

- `Papers.arxiv_2501_10173.lossTimesUp`, `Papers.arxiv_2501_10173.lossTimes_lt_lossTimesUp`,
  `Papers.arxiv_2501_10173.lossTimes_le_lossTimesUp`: closed-form upper bound
  $\mathcal{L}^\times_{\mathrm{up}}$ on the reduced loss of $\mathcal{R}^\times$.
- `Papers.arxiv_2501_10173.lossTimesLow`, `Papers.arxiv_2501_10173.lossTimesLow_lt_lossTimes`,
  `Papers.arxiv_2501_10173.lossTimesLow_le_lossTimes`: closed-form lower bound
  $\mathcal{L}^\times_{\mathrm{low}}$ on the reduced loss of $\mathcal{R}^\times$.
- `Papers.arxiv_2501_10173.starAuxUp`, `Papers.arxiv_2501_10173.starPeakLoss`,
  `Papers.arxiv_2501_10173.lossStar_add_one_eq_starPeakLoss`,
  `Papers.arxiv_2501_10173.starPeakLoss_lt_starAuxUp`: discrete auxiliary upper envelope
  $\mathcal{F}_{\mathrm{up}}(k)$ strictly bounding the jump-point loss
  $\mathcal{L}^*(\lambda_k + 1, \rho)$ of $\mathcal{R}^*$.
- `Papers.arxiv_2501_10173.lossStarUp`, `Papers.arxiv_2501_10173.lossStarUp_eq_lossTimesUp`,
  `Papers.arxiv_2501_10173.lossStar_lt_lossStarUp`,
  `Papers.arxiv_2501_10173.lossStar_le_lossStarUp`: closed-form upper bound
  $\mathcal{L}^*_{\mathrm{up}}$ on the reduced loss of $\mathcal{R}^*$ and its exact coincidence
  with $\mathcal{L}^\times_{\mathrm{up}}$.
- `Papers.arxiv_2501_10173.starAuxLow`, `Papers.arxiv_2501_10173.starTroughLoss`,
  `Papers.arxiv_2501_10173.lossStar_apply_eq_starTroughLoss`,
  `Papers.arxiv_2501_10173.starTroughLoss_le_div_sub`,
  `Papers.arxiv_2501_10173.starAuxLow_lt_starTroughLoss`: discrete auxiliary lower envelope
  $\mathcal{F}_{\mathrm{low}}(k)$ and upper geometric ratio bound for the grid-point loss
  $\mathcal{L}^*(\lambda_k, \rho)$ of $\mathcal{R}^*$.
- `Papers.arxiv_2501_10173.lossStarLow`, `Papers.arxiv_2501_10173.lossStarLow_lt_lossStar`,
  `Papers.arxiv_2501_10173.lossStarLow_le_lossStar`,
  `Papers.arxiv_2501_10173.lossStarLow_le_lossTimesLow`,
  `Papers.arxiv_2501_10173.lossStarLow_lt_lossTimes`: closed-form lower bound
  $\mathcal{L}^*_{\mathrm{low}}$ on $\mathcal{L}^*$, comparison with
  $\mathcal{L}^\times_{\mathrm{low}}$, and simultaneous validity as a strict lower bound on
  $\mathcal{L}^\times$.

## Source correspondence

- Direct multiplicative upper bound (`\label{eq:lossModUp}`, Subsection 3.2):
  `Papers.arxiv_2501_10173.lossTimesUp`,
  `Papers.arxiv_2501_10173.lossTimes_lt_lossTimesUp`,
  `Papers.arxiv_2501_10173.lossTimes_le_lossTimesUp`.
- Direct multiplicative lower bound (`\label{eq:lossModLow}`, Subsection 3.2):
  `Papers.arxiv_2501_10173.lossTimesLow`,
  `Papers.arxiv_2501_10173.lossTimesLow_lt_lossTimes`,
  `Papers.arxiv_2501_10173.lossTimesLow_le_lossTimes`.
- Iteratively rounded multiplicative peak auxiliary bound (`\label{th:m1}`,
  Subsection 3.3): `Papers.arxiv_2501_10173.starAuxUp`, `Papers.arxiv_2501_10173.starPeakLoss`,
  `Papers.arxiv_2501_10173.lossStar_add_one_eq_starPeakLoss`,
  `Papers.arxiv_2501_10173.starPeakLoss_lt_starAuxUp`.
- Iteratively rounded multiplicative upper bound and equality with
  $\mathcal{L}^\times_{\mathrm{up}}$ (`\label{eq:lossUp}`,
  Subsection 3.3): `Papers.arxiv_2501_10173.lossStarUp`,
  `Papers.arxiv_2501_10173.lossStarUp_eq_lossTimesUp`,
  `Papers.arxiv_2501_10173.lossStar_lt_lossStarUp`,
  `Papers.arxiv_2501_10173.lossStar_le_lossStarUp`.
- Iteratively rounded multiplicative trough auxiliary bound (`\label{th:m2}`,
  Subsection 3.3): `Papers.arxiv_2501_10173.starAuxLow`,
  `Papers.arxiv_2501_10173.starTroughLoss`,
  `Papers.arxiv_2501_10173.lossStar_apply_eq_starTroughLoss`,
  `Papers.arxiv_2501_10173.starTroughLoss_le_div_sub`,
  `Papers.arxiv_2501_10173.starAuxLow_lt_starTroughLoss`.
- Iteratively rounded multiplicative lower bound and comparison with $\mathcal{R}^\times$
  (`\label{eq:lLow}`, Subsection 3.3): `Papers.arxiv_2501_10173.lossStarLow`,
  `Papers.arxiv_2501_10173.lossStarLow_lt_lossStar`,
  `Papers.arxiv_2501_10173.lossStarLow_le_lossStar`,
  `Papers.arxiv_2501_10173.lossStarLow_le_lossTimesLow`,
  `Papers.arxiv_2501_10173.lossStarLow_lt_lossTimes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10173

/-! ### Direct multiplicative restart strategy $\mathcal{R}^\times$: upper and lower loss bounds -/

/-- Closed-form upper bound
$\mathcal{L}^\times_{\mathrm{up}}(\hat{\lambda}, \rho) = \hat{\lambda}\left(\rho +
\frac{1}{\rho - 1}\right) - \frac{\lambda_0}{\rho - 1} + \frac{\ln(\hat{\lambda} /
\lambda_0)}{\ln(\rho)}$ for the reduced loss of the direct multiplicative restart strategy
$\mathcal{R}^\times$. -/
noncomputable def lossTimesUp (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  (lopt : ℝ) * (rho + 1 / (rho - 1)) - (lam0 : ℝ) / (rho - 1) +
    Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho

theorem lossTimesUp_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossTimesUp lam0 rho lopt =
      (lopt : ℝ) * (rho + 1 / (rho - 1)) - (lam0 : ℝ) / (rho - 1) +
        Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho := by
  rfl

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, the reduced loss `lossTimes lam0 rho lopt` of
$\mathcal{R}^\times$ is strictly bounded above by `lossTimesUp lam0 rho lopt`. -/
theorem lossTimes_lt_lossTimesUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossTimes lam0 rho lopt < lossTimesUp lam0 rho lopt := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hlam0_ne : (lam0 : ℝ) ≠ 0 := hlam0_pos.ne'
  have hrho_pos : 0 < rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  obtain rfl | hlt := hlopt.eq_or_lt
  · have hzero : lossTimes lam0 rho lam0 = 0 := by
      rw [lossTimes_def, loss_eq_zero_of_eq_zero (seqTimes_zero lam0 rho).symm]
    rw [hzero, lossTimesUp_def, div_self hlam0_ne, Real.log_one, zero_div]
    have hsimp :
        (lam0 : ℝ) * (rho + 1 / (rho - 1)) - (lam0 : ℝ) / (rho - 1) + 0 = (lam0 : ℝ) * rho := by
      ring
    rw [hsimp]
    positivity
  · have hEx := exists_le_seqTimes hlam0 hrho lopt
    have hm_pos : 0 < minRestarts (seqTimes lam0 rho) lopt :=
      minRestarts_pos_of_gt hEx (by rwa [seqTimes_zero])
    set k := minRestarts (seqTimes lam0 rho) lopt - 1 with hk_def
    have hmk : minRestarts (seqTimes lam0 rho) lopt = k + 1 := by omega
    have hRk_lt_nat : seqTimes lam0 rho k < lopt :=
      apply_lt_of_lt_minRestarts (by omega : k < minRestarts (seqTimes lam0 rho) lopt)
    have hRk_le_sub : (seqTimes lam0 rho k : ℝ) ≤ (lopt : ℝ) - 1 := by
      have hsucc : seqTimes lam0 rho k + 1 ≤ lopt := hRk_lt_nat
      have hcast : (seqTimes lam0 rho k : ℝ) + 1 ≤ (lopt : ℝ) := by exact_mod_cast hsucc
      linarith
    have hRk_lt : (seqTimes lam0 rho k : ℝ) < (lopt : ℝ) := by exact_mod_cast hRk_lt_nat
    have hsum_le :
        (∑ j ∈ Finset.range k, (seqTimes lam0 rho j : ℝ)) ≤
          (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ) := by
      calc
        (∑ j ∈ Finset.range k, (seqTimes lam0 rho j : ℝ))
          ≤ ∑ j ∈ Finset.range k, ((lam0 : ℝ) * rho ^ j + 1) :=
            Finset.sum_le_sum fun j _hj ↦ (seqTimes_lt_geom_add_one lam0 hrho_pos.le j).le
        _ = (lam0 : ℝ) * (∑ j ∈ Finset.range k, rho ^ j) + (k : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
            ring
        _ = (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ) := by
            rw [geom_sum_eq hrho.ne' k]
    have hRk1_lt : (seqTimes lam0 rho (k + 1) : ℝ) < (lam0 : ℝ) * rho ^ (k + 1) + 1 :=
      seqTimes_lt_geom_add_one lam0 hrho_pos.le (k + 1)
    have hloss_lt_geom :
        lossTimes lam0 rho lopt <
          (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ) + (lam0 : ℝ) * rho ^ (k + 1) := by
      rw [lossTimes_def, loss_def, hmk, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
    have hpow_lt : rho ^ k < (lopt : ℝ) / (lam0 : ℝ) :=
      (lt_div_iff₀' hlam0_pos).mpr ((geom_le_seqTimes lam0 rho k).trans_lt hRk_lt)
    have hk_lt_log : (k : ℝ) < Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho := by
      rw [lt_div_iff₀ (Real.log_pos hrho), ← Real.log_pow]
      exact Real.log_lt_log (pow_pos hrho_pos k) hpow_lt
    have hterm1_lt :
        (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) < ((lopt : ℝ) - (lam0 : ℝ)) / (rho - 1) := by
      have hdiv_lt : (rho ^ k - 1) / (rho - 1) < ((lopt : ℝ) / (lam0 : ℝ) - 1) / (rho - 1) :=
        div_lt_div_of_pos_right (sub_lt_sub_right hpow_lt 1) hsub_pos
      have hmul := mul_lt_mul_of_pos_left hdiv_lt hlam0_pos
      have hrew :
          (lam0 : ℝ) * (((lopt : ℝ) / (lam0 : ℝ) - 1) / (rho - 1)) =
            ((lopt : ℝ) - (lam0 : ℝ)) / (rho - 1) := by
        field_simp
      rwa [hrew] at hmul
    have hterm3_lt : (lam0 : ℝ) * rho ^ (k + 1) < (lopt : ℝ) * rho := by
      rw [pow_succ, ← mul_assoc]
      have hlt_lopt : (lam0 : ℝ) * rho ^ k < (lopt : ℝ) :=
        (lt_div_iff₀' hlam0_pos).mp hpow_lt
      exact mul_lt_mul_of_pos_right hlt_lopt hrho_pos
    rw [lossTimesUp_def]
    have hup_rew :
        (lopt : ℝ) * (rho + 1 / (rho - 1)) - (lam0 : ℝ) / (rho - 1) +
            Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho =
          ((lopt : ℝ) - (lam0 : ℝ)) / (rho - 1) +
            Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho + (lopt : ℝ) * rho := by
      ring
    rw [hup_rew]
    linarith

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossTimesUp lam0 rho lopt` bounds the reduced
loss `lossTimes lam0 rho lopt` of $\mathcal{R}^\times$ from above. -/
theorem lossTimes_le_lossTimesUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossTimes lam0 rho lopt ≤ lossTimesUp lam0 rho lopt :=
  (lossTimes_lt_lossTimesUp hlam0 hrho hlopt).le

/-- Closed-form lower bound
$\mathcal{L}^\times_{\mathrm{low}}(\hat{\lambda}, \rho) = \frac{\hat{\lambda} - 1 -
\lambda_0}{\rho - 1}$ for the reduced loss of the direct multiplicative restart strategy
$\mathcal{R}^\times$. -/
noncomputable def lossTimesLow (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  ((lopt : ℝ) - 1 - (lam0 : ℝ)) / (rho - 1)

theorem lossTimesLow_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossTimesLow lam0 rho lopt = ((lopt : ℝ) - 1 - (lam0 : ℝ)) / (rho - 1) := by
  rfl

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossTimesLow lam0 rho lopt` is strictly smaller
than the reduced loss `lossTimes lam0 rho lopt` of $\mathcal{R}^\times$. -/
theorem lossTimesLow_lt_lossTimes {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossTimesLow lam0 rho lopt < lossTimes lam0 rho lopt := by
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hrho_nn : 0 ≤ rho := by linarith
  obtain rfl | hlt := hlopt.eq_or_lt
  · have hzero : lossTimes lam0 rho lam0 = 0 := by
      rw [lossTimes_def, loss_eq_zero_of_eq_zero (seqTimes_zero lam0 rho).symm]
    rw [hzero, lossTimesLow_def]
    have hneg : ((lam0 : ℝ) - 1 - (lam0 : ℝ)) / (rho - 1) = -1 / (rho - 1) := by ring
    rw [hneg]
    exact div_neg_of_neg_of_pos (by norm_num) hsub_pos
  · have hMono := monotone_seqTimes lam0 hrho.le
    have hEx := exists_le_seqTimes hlam0 hrho lopt
    set k := minRestarts (seqTimes lam0 rho) lopt with hk_def
    have hk : 1 ≤ k := minRestarts_pos_of_gt hEx (by rwa [seqTimes_zero])
    have hlo : seqTimes lam0 rho (k - 1) + 1 ≤ lopt :=
      apply_lt_of_lt_minRestarts (by omega : k - 1 < minRestarts (seqTimes lam0 rho) lopt)
    have hhi : lopt ≤ seqTimes lam0 rho k := le_apply_minRestarts hEx
    have hloss_Rk_eq :
        loss (seqTimes lam0 rho) (seqTimes lam0 rho k) =
          ∑ j ∈ Finset.range k, (seqTimes lam0 rho j : ℝ) := by
      rw [loss_eq_of_mem_Ioc hMono hk (hlo.trans hhi) le_rfl, Finset.sum_range_succ,
        add_sub_cancel_right]
    have hgeom_le :
        (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) ≤
          loss (seqTimes lam0 rho) (seqTimes lam0 rho k) := by
      rw [hloss_Rk_eq, ← geom_sum_eq hrho.ne' k, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _hj ↦ geom_le_seqTimes lam0 rho j
    have hlow_Rk_lt :
        lossTimesLow lam0 rho (seqTimes lam0 rho k) <
          loss (seqTimes lam0 rho) (seqTimes lam0 rho k) := by
      refine lt_of_lt_of_le ?_ hgeom_le
      rw [lossTimesLow_def]
      have hceil_lt : (seqTimes lam0 rho k : ℝ) - 1 < (lam0 : ℝ) * rho ^ k := by
        linarith [seqTimes_lt_geom_add_one lam0 hrho_nn k]
      have hdiv_lt :
          ((seqTimes lam0 rho k : ℝ) - 1 - (lam0 : ℝ)) / (rho - 1) <
            ((lam0 : ℝ) * rho ^ k - (lam0 : ℝ)) / (rho - 1) :=
        div_lt_div_of_pos_right (sub_lt_sub_right hceil_lt (lam0 : ℝ)) hsub_pos
      have hrew :
          ((lam0 : ℝ) * rho ^ k - (lam0 : ℝ)) / (rho - 1) =
            (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) := by
        ring
      rwa [hrew] at hdiv_lt
    obtain heq | hstrict := hhi.eq_or_lt
    · rw [heq, lossTimes_def]
      exact hlow_Rk_lt
    · have hlow_mono :
          lossTimesLow lam0 rho lopt < lossTimesLow lam0 rho (seqTimes lam0 rho k) := by
        rw [lossTimesLow_def, lossTimesLow_def]
        have hcast : (lopt : ℝ) < (seqTimes lam0 rho k : ℝ) := by exact_mod_cast hstrict
        exact div_lt_div_of_pos_right (by linarith) hsub_pos
      calc
        lossTimesLow lam0 rho lopt
          < lossTimesLow lam0 rho (seqTimes lam0 rho k) := hlow_mono
        _ < loss (seqTimes lam0 rho) (seqTimes lam0 rho k) := hlow_Rk_lt
        _ < lossTimes lam0 rho lopt := by
            rw [lossTimes_def]
            exact loss_gt_loss_apply hMono hk hlo hstrict

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossTimesLow lam0 rho lopt` bounds the reduced
loss `lossTimes lam0 rho lopt` of $\mathcal{R}^\times$ from below. -/
theorem lossTimesLow_le_lossTimes {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossTimesLow lam0 rho lopt ≤ lossTimes lam0 rho lopt :=
  (lossTimesLow_lt_lossTimes hlam0 hrho hlopt).le

/-! ### Iteratively rounded multiplicative strategy $\mathcal{R}^*$: upper loss bound -/

/-- Discrete auxiliary upper envelope
$\mathcal{F}_{\mathrm{up}}(k) = \lambda_0 \rho + k + (\lambda_k - \lambda_0)\left(\rho +
\frac{1}{\rho - 1}\right)$ associated with the iteratively rounded multiplicative sequence
`seqStar lam0 rho`. -/
noncomputable def starAuxUp (lam0 : ℕ) (rho : ℝ) (k : ℕ) : ℝ :=
  (lam0 : ℝ) * rho + (k : ℝ) + ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) * (rho + 1 / (rho - 1))

theorem starAuxUp_def (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    starAuxUp lam0 rho k =
      (lam0 : ℝ) * rho + (k : ℝ) +
        ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) * (rho + 1 / (rho - 1)) := by
  rfl

/-- Discrete post-restart peak expression
$\mathcal{F}(k) = \sum_{j=0}^{k+1} \lambda_j - \lambda_k - 1$ for `seqStar lam0 rho`. -/
noncomputable def starPeakLoss (lam0 : ℕ) (rho : ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 2), (seqStar lam0 rho j : ℝ)) - (seqStar lam0 rho k : ℝ) - 1

theorem starPeakLoss_def (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    starPeakLoss lam0 rho k =
      (∑ j ∈ Finset.range (k + 2), (seqStar lam0 rho j : ℝ)) - (seqStar lam0 rho k : ℝ) - 1 := by
  rfl

/-- For `0 < lam0` and `1 < rho`, the reduced loss `lossStar` at the post-restart jump point
`seqStar lam0 rho k + 1` equals `starPeakLoss lam0 rho k`. -/
theorem lossStar_add_one_eq_starPeakLoss {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (k : ℕ) :
    lossStar lam0 rho (seqStar lam0 rho k + 1) = starPeakLoss lam0 rho k := by
  rw [lossStar_def, loss_add_one_of_strictMono (strictMono_seqStar hlam0 hrho) k, starPeakLoss_def]

/-- For `1 < rho` and every restart index `k`, `starPeakLoss lam0 rho k` is strictly bounded above
by `starAuxUp lam0 rho k`. -/
theorem starPeakLoss_lt_starAuxUp (lam0 : ℕ) {rho : ℝ} (hrho : 1 < rho) (k : ℕ) :
    starPeakLoss lam0 rho k < starAuxUp lam0 rho k := by
  have hrho_pos : 0 < rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  induction k with
  | zero =>
    rw [starPeakLoss_def, starAuxUp_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      seqStar_zero, Nat.cast_zero, add_zero, sub_self, zero_mul]
    have h1 := seqStar_succ_lt_mul_add_one lam0 hrho_pos.le 0
    rw [seqStar_zero] at h1
    linarith
  | succ k ih =>
    have hpeak_step :
        starPeakLoss lam0 rho (k + 1) =
          starPeakLoss lam0 rho k + (seqStar lam0 rho (k + 2) : ℝ) -
            (seqStar lam0 rho (k + 1) : ℝ) + (seqStar lam0 rho k : ℝ) := by
      rw [starPeakLoss_def, starPeakLoss_def, Finset.sum_range_succ (n := k + 2)]
      ring
    have haux_step :
        starAuxUp lam0 rho (k + 1) =
          starAuxUp lam0 rho k +
            ((seqStar lam0 rho (k + 1) : ℝ) - (seqStar lam0 rho k : ℝ)) *
              (rho + 1 / (rho - 1)) + 1 := by
      rw [starAuxUp_def, starAuxUp_def]
      push_cast
      ring
    have hc_lt :
        (seqStar lam0 rho (k + 2) : ℝ) < (seqStar lam0 rho (k + 1) : ℝ) * rho + 1 :=
      seqStar_succ_lt_mul_add_one lam0 hrho_pos.le (k + 1)
    have hb_ge : (seqStar lam0 rho k : ℝ) * rho ≤ (seqStar lam0 rho (k + 1) : ℝ) :=
      mul_le_seqStar_succ lam0 rho k
    have hgap_nn :
        0 ≤
          (((seqStar lam0 rho (k + 1) : ℝ) - (seqStar lam0 rho k : ℝ)) *
              (rho + 1 / (rho - 1)) + 1) -
            ((seqStar lam0 rho (k + 1) : ℝ) * rho + 1 -
              (seqStar lam0 rho (k + 1) : ℝ) + (seqStar lam0 rho k : ℝ)) := by
      have hident :
          (((seqStar lam0 rho (k + 1) : ℝ) - (seqStar lam0 rho k : ℝ)) *
              (rho + 1 / (rho - 1)) + 1) -
            ((seqStar lam0 rho (k + 1) : ℝ) * rho + 1 -
              (seqStar lam0 rho (k + 1) : ℝ) + (seqStar lam0 rho k : ℝ)) =
          rho * ((seqStar lam0 rho (k + 1) : ℝ) - (seqStar lam0 rho k : ℝ) * rho) /
            (rho - 1) := by
        field_simp
        ring
      rw [hident]
      have hdiff_nn : 0 ≤ (seqStar lam0 rho (k + 1) : ℝ) - (seqStar lam0 rho k : ℝ) * rho :=
        sub_nonneg.mpr hb_ge
      positivity
    rw [hpeak_step, haux_step]
    linarith

/-- Closed-form upper bound
$\mathcal{L}^*_{\mathrm{up}}(\hat{\lambda}, \rho) = \lambda_0 \rho +
\frac{\ln(\hat{\lambda} / \lambda_0)}{\ln(\rho)} + (\hat{\lambda} - \lambda_0)\left(\rho +
\frac{1}{\rho - 1}\right)$ for the reduced loss of the iteratively rounded multiplicative restart
strategy $\mathcal{R}^*$. -/
noncomputable def lossStarUp (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  (lam0 : ℝ) * rho + Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho +
    ((lopt : ℝ) - (lam0 : ℝ)) * (rho + 1 / (rho - 1))

theorem lossStarUp_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossStarUp lam0 rho lopt =
      (lam0 : ℝ) * rho + Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho +
        ((lopt : ℝ) - (lam0 : ℝ)) * (rho + 1 / (rho - 1)) := by
  rfl

/-- Algebraic coincidence $\mathcal{L}^*_{\mathrm{up}}(\hat{\lambda}, \rho) =
\mathcal{L}^\times_{\mathrm{up}}(\hat{\lambda}, \rho)$ between the closed-form upper bounds for
$\mathcal{R}^*$ and $\mathcal{R}^\times$. -/
theorem lossStarUp_eq_lossTimesUp (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossStarUp lam0 rho lopt = lossTimesUp lam0 rho lopt := by
  rw [lossStarUp_def, lossTimesUp_def]
  ring

private lemma natCast_le_log_seqStar_div {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (k : ℕ) :
    (k : ℝ) ≤ Real.log ((seqStar lam0 rho k : ℝ) / (lam0 : ℝ)) / Real.log rho := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hrho_pos : 0 < rho := by linarith
  have hpow_le : rho ^ k ≤ (seqStar lam0 rho k : ℝ) / (lam0 : ℝ) :=
    (le_div_iff₀' hlam0_pos).mpr (geom_le_seqStar lam0 hrho_pos.le k)
  rw [le_div_iff₀ (Real.log_pos hrho), ← Real.log_pow]
  exact Real.log_le_log (pow_pos hrho_pos k) hpow_le

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, the reduced loss `lossStar lam0 rho lopt` of
$\mathcal{R}^*$ is strictly bounded above by `lossStarUp lam0 rho lopt`. -/
theorem lossStar_lt_lossStarUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossStar lam0 rho lopt < lossStarUp lam0 rho lopt := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hrho_pos : 0 < rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  obtain rfl | hlt := hlopt.eq_or_lt
  · have hzero : lossStar lam0 rho lam0 = 0 := by
      rw [lossStar_def, loss_eq_zero_of_eq_zero (seqStar_zero lam0 rho).symm]
    rw [hzero, lossStarUp_def, div_self hlam0_pos.ne', Real.log_one, zero_div, sub_self, zero_mul,
      add_zero, add_zero]
    positivity
  · have hStrict := strictMono_seqStar hlam0 hrho
    have hEx := exists_le_seqStar hlam0 hrho lopt
    have hm_pos : 0 < minRestarts (seqStar lam0 rho) lopt :=
      minRestarts_pos_of_gt hEx (by rwa [seqStar_zero])
    set k := minRestarts (seqStar lam0 rho) lopt - 1 with hk_def
    have hmk : minRestarts (seqStar lam0 rho) lopt = k + 1 := by omega
    have hlo : seqStar lam0 rho k + 1 ≤ lopt :=
      apply_lt_of_lt_minRestarts (by omega : k < minRestarts (seqStar lam0 rho) lopt)
    have hhi : lopt ≤ seqStar lam0 rho (k + 1) := by
      rw [← hmk]
      exact le_apply_minRestarts hEx
    have hRk_pos : (0 : ℝ) < (seqStar lam0 rho k : ℝ) :=
      Nat.cast_pos.mpr (seqStar_pos hlam0 hrho k)
    have hRk_lt : (seqStar lam0 rho k : ℝ) < (lopt : ℝ) := by
      exact_mod_cast Nat.lt_of_succ_le hlo
    have hlog_lt :
        Real.log ((seqStar lam0 rho k : ℝ) / (lam0 : ℝ)) / Real.log rho <
          Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho := by
      refine div_lt_div_of_pos_right ?_ (Real.log_pos hrho)
      exact Real.log_lt_log (div_pos hRk_pos hlam0_pos)
        (div_lt_div_of_pos_right hRk_lt hlam0_pos)
    have hlin_lt :
        ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) * (rho + 1 / (rho - 1)) <
          ((lopt : ℝ) - (lam0 : ℝ)) * (rho + 1 / (rho - 1)) :=
      mul_lt_mul_of_pos_right (sub_lt_sub_right hRk_lt (lam0 : ℝ)) (by positivity)
    have hk_le_log := natCast_le_log_seqStar_div hlam0 hrho k
    calc
      lossStar lam0 rho lopt
        ≤ lossStar lam0 rho (seqStar lam0 rho k + 1) := by
            rw [lossStar_def, lossStar_def]
            exact loss_le_loss_add_one hStrict.monotone hlo hhi
      _ = starPeakLoss lam0 rho k := lossStar_add_one_eq_starPeakLoss hlam0 hrho k
      _ < starAuxUp lam0 rho k := starPeakLoss_lt_starAuxUp lam0 hrho k
      _ ≤ lossStarUp lam0 rho (seqStar lam0 rho k) := by
            rw [starAuxUp_def, lossStarUp_def]
            linarith
      _ < lossStarUp lam0 rho lopt := by
            rw [lossStarUp_def, lossStarUp_def]
            linarith

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossStarUp lam0 rho lopt` bounds the reduced
loss `lossStar lam0 rho lopt` of $\mathcal{R}^*$ from above. -/
theorem lossStar_le_lossStarUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossStar lam0 rho lopt ≤ lossStarUp lam0 rho lopt :=
  (lossStar_lt_lossStarUp hlam0 hrho hlopt).le

/-! ### Iteratively rounded multiplicative strategy $\mathcal{R}^*$: lower loss bound -/

/-- Discrete auxiliary lower envelope
$\mathcal{F}_{\mathrm{low}}(k) = \frac{1}{\rho - 1}(\lambda_k - \lambda_0 - k)$ associated with
`seqStar lam0 rho`. -/
noncomputable def starAuxLow (lam0 : ℕ) (rho : ℝ) (k : ℕ) : ℝ :=
  1 / (rho - 1) * ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ) - (k : ℝ))

theorem starAuxLow_def (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    starAuxLow lam0 rho k =
      1 / (rho - 1) * ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ) - (k : ℝ)) := by
  rfl

/-- Discrete pre-restart trough expression
$\mathcal{F}(k) = \sum_{j=0}^k \lambda_j - \lambda_k$ for `seqStar lam0 rho`. -/
noncomputable def starTroughLoss (lam0 : ℕ) (rho : ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (seqStar lam0 rho j : ℝ)) - (seqStar lam0 rho k : ℝ)

theorem starTroughLoss_def (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    starTroughLoss lam0 rho k =
      (∑ j ∈ Finset.range (k + 1), (seqStar lam0 rho j : ℝ)) - (seqStar lam0 rho k : ℝ) := by
  rfl

private lemma starTroughLoss_eq_sum_range (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    starTroughLoss lam0 rho k = ∑ j ∈ Finset.range k, (seqStar lam0 rho j : ℝ) := by
  rw [starTroughLoss_def, Finset.sum_range_succ, add_sub_cancel_right]

/-- For `0 < lam0` and `1 < rho`, the reduced loss `lossStar` at the strategy point
`seqStar lam0 rho k` equals `starTroughLoss lam0 rho k`. -/
theorem lossStar_apply_eq_starTroughLoss {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (k : ℕ) :
    lossStar lam0 rho (seqStar lam0 rho k) = starTroughLoss lam0 rho k := by
  rw [lossStar_def, loss_apply_of_strictMono (strictMono_seqStar hlam0 hrho) k,
    starTroughLoss_eq_sum_range]

/-- For `1 < rho`, the trough loss `starTroughLoss lam0 rho k` is bounded above by
$\frac{\lambda_k - \lambda_0}{\rho - 1}$. -/
theorem starTroughLoss_le_div_sub {lam0 : ℕ} {rho : ℝ} {k : ℕ} (hrho : 1 < rho) :
    starTroughLoss lam0 rho k ≤ ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) / (rho - 1) := by
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  induction k with
  | zero =>
    rw [starTroughLoss_eq_sum_range, Finset.range_zero, Finset.sum_empty, seqStar_zero, sub_self,
      zero_div]
  | succ k ih =>
    rw [starTroughLoss_eq_sum_range, Finset.sum_range_succ, ← starTroughLoss_eq_sum_range]
    have hstep1 :
        starTroughLoss lam0 rho k + (seqStar lam0 rho k : ℝ) ≤
          ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) / (rho - 1) + (seqStar lam0 rho k : ℝ) :=
      add_le_add_left ih _
    have hrew :
        ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) / (rho - 1) + (seqStar lam0 rho k : ℝ) =
          ((seqStar lam0 rho k : ℝ) * rho - (lam0 : ℝ)) / (rho - 1) := by
      field_simp
      ring
    have hstep2 :
        ((seqStar lam0 rho k : ℝ) * rho - (lam0 : ℝ)) / (rho - 1) ≤
          ((seqStar lam0 rho (k + 1) : ℝ) - (lam0 : ℝ)) / (rho - 1) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (mul_le_seqStar_succ lam0 rho k) _) hsub_pos.le
    exact hstep1.trans (hrew ▸ hstep2)

/-- For `1 < rho` and `0 < k`, the auxiliary lower envelope `starAuxLow lam0 rho k` is strictly
smaller than `starTroughLoss lam0 rho k`. -/
theorem starAuxLow_lt_starTroughLoss (lam0 : ℕ) {rho : ℝ} (hrho : 1 < rho) {k : ℕ} (hk : 0 < k) :
    starAuxLow lam0 rho k < starTroughLoss lam0 rho k := by
  have hrho_nn : 0 ≤ rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  have hinv_pos : 0 < 1 / (rho - 1) := one_div_pos.mpr hsub_pos
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n with
  | zero =>
    rw [zero_add, starAuxLow_def, starTroughLoss_eq_sum_range, Finset.sum_range_one, seqStar_zero,
      Nat.cast_one]
    have h1 := seqStar_succ_lt_mul_add_one lam0 hrho_nn 0
    rw [seqStar_zero] at h1
    have hlt :
        (seqStar lam0 rho 1 : ℝ) - (lam0 : ℝ) - 1 < (lam0 : ℝ) * (rho - 1) := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt hinv_pos
    have hcancel : 1 / (rho - 1) * ((lam0 : ℝ) * (rho - 1)) = (lam0 : ℝ) := by
      field_simp
    rwa [hcancel] at hmul
  | succ n ih =>
    set m := n + 1
    have haux_step :
        starAuxLow lam0 rho (m + 1) =
          starAuxLow lam0 rho m +
            1 / (rho - 1) * ((seqStar lam0 rho (m + 1) : ℝ) - (seqStar lam0 rho m : ℝ) - 1) := by
      rw [starAuxLow_def, starAuxLow_def]
      push_cast
      ring
    have htrough_step :
        starTroughLoss lam0 rho (m + 1) =
          starTroughLoss lam0 rho m + (seqStar lam0 rho m : ℝ) := by
      rw [starTroughLoss_eq_sum_range, Finset.sum_range_succ, ← starTroughLoss_eq_sum_range]
    have hm_ceil := seqStar_succ_lt_mul_add_one lam0 hrho_nn m
    have hm_sub :
        (seqStar lam0 rho (m + 1) : ℝ) - (seqStar lam0 rho m : ℝ) - 1 <
          (seqStar lam0 rho m : ℝ) * (rho - 1) := by
      linarith
    have hm_mul := mul_lt_mul_of_pos_left hm_sub hinv_pos
    have hm_cancel :
        1 / (rho - 1) * ((seqStar lam0 rho m : ℝ) * (rho - 1)) = (seqStar lam0 rho m : ℝ) := by
      field_simp
    rw [hm_cancel] at hm_mul
    rw [haux_step, htrough_step]
    linarith

/-- Closed-form lower bound
$\mathcal{L}^*_{\mathrm{low}}(\hat{\lambda}, \rho) = \frac{1}{\rho - 1}\left(\hat{\lambda} -
\lambda_0 - \frac{\ln(\hat{\lambda} / \lambda_0)}{\ln(\rho)} - 1\right)$ for the reduced loss of
the iteratively rounded multiplicative restart strategy $\mathcal{R}^*$. -/
noncomputable def lossStarLow (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  1 / (rho - 1) *
    ((lopt : ℝ) - (lam0 : ℝ) - Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho - 1)

theorem lossStarLow_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossStarLow lam0 rho lopt =
      1 / (rho - 1) *
        ((lopt : ℝ) - (lam0 : ℝ) - Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho - 1) := by
  rfl

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossStarLow lam0 rho lopt` is strictly smaller
than the reduced loss `lossStar lam0 rho lopt` of $\mathcal{R}^*$. -/
theorem lossStarLow_lt_lossStar {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossStarLow lam0 rho lopt < lossStar lam0 rho lopt := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hinv_pos : 0 < 1 / (rho - 1) := one_div_pos.mpr hsub_pos
  obtain rfl | hlt := hlopt.eq_or_lt
  · have hzero : lossStar lam0 rho lam0 = 0 := by
      rw [lossStar_def, loss_eq_zero_of_eq_zero (seqStar_zero lam0 rho).symm]
    rw [hzero, lossStarLow_def, div_self hlam0_pos.ne', Real.log_one, zero_div, sub_self, sub_zero,
      zero_sub, mul_neg_one]
    exact neg_neg_of_pos hinv_pos
  · have hStrict := strictMono_seqStar hlam0 hrho
    have hEx := exists_le_seqStar hlam0 hrho lopt
    set k := minRestarts (seqStar lam0 rho) lopt with hk_def
    have hk : 1 ≤ k := minRestarts_pos_of_gt hEx (by rwa [seqStar_zero])
    have hlo : seqStar lam0 rho (k - 1) + 1 ≤ lopt :=
      apply_lt_of_lt_minRestarts (by omega : k - 1 < minRestarts (seqStar lam0 rho) lopt)
    have hhi : lopt ≤ seqStar lam0 rho k := le_apply_minRestarts hEx
    have hhi_cast : (lopt : ℝ) ≤ (seqStar lam0 rho k : ℝ) := by exact_mod_cast hhi
    have hprev_pos : (0 : ℝ) < (seqStar lam0 rho (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (seqStar_pos hlam0 hrho (k - 1))
    have hprev_lt : (seqStar lam0 rho (k - 1) : ℝ) < (lopt : ℝ) := by
      exact_mod_cast Nat.lt_of_succ_le hlo
    have hlog_gt :
        Real.log ((seqStar lam0 rho (k - 1) : ℝ) / (lam0 : ℝ)) / Real.log rho <
          Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho := by
      refine div_lt_div_of_pos_right ?_ (Real.log_pos hrho)
      exact Real.log_lt_log (div_pos hprev_pos hlam0_pos)
        (div_lt_div_of_pos_right hprev_lt hlam0_pos)
    have hk_prev_le := natCast_le_log_seqStar_div hlam0 hrho (k - 1)
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hk_cast] at hk_prev_le
    have hlow_lt_aux : lossStarLow lam0 rho lopt < starAuxLow lam0 rho k := by
      rw [lossStarLow_def, starAuxLow_def]
      exact mul_lt_mul_of_pos_left (by linarith) hinv_pos
    have hloss_ge_Rk : lossStar lam0 rho (seqStar lam0 rho k) ≤ lossStar lam0 rho lopt := by
      obtain heq | hstrict := hhi.eq_or_lt
      · rw [heq]
      · rw [lossStar_def, lossStar_def]
        exact (loss_gt_loss_apply hStrict.monotone hk hlo hstrict).le
    calc
      lossStarLow lam0 rho lopt
        < starAuxLow lam0 rho k := hlow_lt_aux
      _ < starTroughLoss lam0 rho k := starAuxLow_lt_starTroughLoss lam0 hrho hk
      _ = lossStar lam0 rho (seqStar lam0 rho k) :=
            (lossStar_apply_eq_starTroughLoss hlam0 hrho k).symm
      _ ≤ lossStar lam0 rho lopt := hloss_ge_Rk

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossStarLow lam0 rho lopt` bounds the reduced
loss `lossStar lam0 rho lopt` of $\mathcal{R}^*$ from below. -/
theorem lossStarLow_le_lossStar {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossStarLow lam0 rho lopt ≤ lossStar lam0 rho lopt :=
  (lossStarLow_lt_lossStar hlam0 hrho hlopt).le

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, the $\mathcal{R}^*$ lower bound
`lossStarLow lam0 rho lopt` does not exceed the $\mathcal{R}^\times$ lower bound
`lossTimesLow lam0 rho lopt`. -/
theorem lossStarLow_le_lossTimesLow {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossStarLow lam0 rho lopt ≤ lossTimesLow lam0 rho lopt := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hlopt_ge : (lam0 : ℝ) ≤ (lopt : ℝ) := by exact_mod_cast hlopt
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hone_le : 1 ≤ (lopt : ℝ) / (lam0 : ℝ) := (one_le_div hlam0_pos).mpr hlopt_ge
  have hlog_nn : 0 ≤ Real.log ((lopt : ℝ) / (lam0 : ℝ)) / Real.log rho :=
    div_nonneg (Real.log_nonneg hone_le) (Real.log_pos hrho).le
  rw [lossStarLow_def, lossTimesLow_def]
  have hrew :
      ((lopt : ℝ) - 1 - (lam0 : ℝ)) / (rho - 1) =
        1 / (rho - 1) * ((lopt : ℝ) - (lam0 : ℝ) - 1) := by
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr hsub_pos).le

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `lossStarLow lam0 rho lopt` is also a strict
lower bound on the direct multiplicative reduced loss `lossTimes lam0 rho lopt`. -/
theorem lossStarLow_lt_lossTimes {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    lossStarLow lam0 rho lopt < lossTimes lam0 rho lopt :=
  (lossStarLow_le_lossTimesLow hlam0 hrho hlopt).trans_lt
    (lossTimesLow_lt_lossTimes hlam0 hrho hlopt)

end Papers.arxiv_2501_10173

end
