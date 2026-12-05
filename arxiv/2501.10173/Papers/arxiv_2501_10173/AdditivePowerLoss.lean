module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Schönenberger and Hans-Georg Beyer,
   "Optimal Restart Strategies for Parameter-dependent Optimization Algorithms",
   arXiv:2501.10173 (v1), https://arxiv.org/abs/2501.10173v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_10173.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Loss Bounds for the Additive ($\mathcal{R}^+$) and Power-Law ($\mathcal{R}^\#$) Restart Strategies

Explicit closed-form upper and lower bounds on the reduced loss function for the additive restart
strategy $\mathcal{R}^+$ and the power-law restart strategy $\mathcal{R}^\#$, following Subsections
3.1 and 3.4 of Lisa Schönenberger and Hans-Georg Beyer, *Optimal Restart Strategies for
Parameter-dependent Optimization Algorithms* (`arXiv:2501.10173v1`).

For the additive strategy $\mathcal{R}^+$ ($\lambda_k = \lambda_0 + k\nu$), we establish exact
coincidence of the closed-form upper bound $\mathcal{L}^+_{\mathrm{up}}$ at the post-restart jump
points $\lambda_k + 1$, exact coincidence of the closed-form lower bound
$\mathcal{L}^+_{\mathrm{low}}$ at the strategy points $\lambda_k$, strict inequality on the open
saw-tooth interiors $[\lambda_{k-1} + 1, \lambda_k)$, and global validity of both bounds for all
$\hat{\lambda} \ge \lambda_0$.

For the power-law strategy $\mathcal{R}^\#$ ($\lambda_k = \lceil \lambda_0 (k + 1)^\alpha \rceil$),
we establish the integral power-sum identities and strict inequalities comparing
$\sum_{j=1}^k j^\alpha$ against $\int_0^k (x + 1)^\alpha \, \mathrm{d}x$ and
$\int_0^k x^\alpha \, \mathrm{d}x$, and derive the closed-form upper and lower bounds
$\mathcal{L}^\#_{\mathrm{up}}$ and $\mathcal{L}^\#_{\mathrm{low}}$ for all $\hat{\lambda} \ge
\lambda_0$.

## Main declarations

- `Papers.arxiv_2501_10173.lossPlusUp`,
  `Papers.arxiv_2501_10173.lossPlus_add_one_eq_lossPlusUp`,
  `Papers.arxiv_2501_10173.lossPlus_le_lossPlusUp`: upper bound $\mathcal{L}^+_{\mathrm{up}}$ on
  the additive reduced loss and its sharpness at $\lambda_k + 1$.
- `Papers.arxiv_2501_10173.lossPlusLow`,
  `Papers.arxiv_2501_10173.lossPlus_apply_eq_lossPlusLow`,
  `Papers.arxiv_2501_10173.lossPlusLow_lt_lossPlus_of_mem_Ico`,
  `Papers.arxiv_2501_10173.lossPlusLow_le_lossPlus`: lower bound $\mathcal{L}^+_{\mathrm{low}}$ on
  the additive reduced loss, its sharpness at $\lambda_k$, and strict inequality on
  $[\lambda_{k-1} + 1, \lambda_k)$.
- `Papers.arxiv_2501_10173.integral_add_one_rpow`,
  `Papers.arxiv_2501_10173.sum_Icc_rpow_lt_integral_add_one`,
  `Papers.arxiv_2501_10173.sum_Icc_rpow_lt_sub_div`,
  `Papers.arxiv_2501_10173.integral_rpow_nat`,
  `Papers.arxiv_2501_10173.integral_rpow_lt_sum_Icc_rpow`,
  `Papers.arxiv_2501_10173.rpow_div_lt_sum_Icc_rpow`: integral evaluations and strict upper/lower
  integral bounds for finite real-power sums $\sum_{j=1}^k j^\alpha$.
- `Papers.arxiv_2501_10173.lossPowUp`, `Papers.arxiv_2501_10173.lossPow_lt_lossPowUp`,
  `Papers.arxiv_2501_10173.lossPow_le_lossPowUp`: strict and non-strict upper bounds
  $\mathcal{L}^\#_{\mathrm{up}}$ on the power-law reduced loss.
- `Papers.arxiv_2501_10173.lossPowLow`, `Papers.arxiv_2501_10173.lossPowLow_of_lt`,
  `Papers.arxiv_2501_10173.lossPowLow_of_le`, `Papers.arxiv_2501_10173.lossPowLow_self`,
  `Papers.arxiv_2501_10173.lossPowLow_lt_lossPow_of_lt`,
  `Papers.arxiv_2501_10173.lossPowLow_le_lossPow`: piecewise closed-form lower bound
  $\mathcal{L}^\#_{\mathrm{low}}$ on the power-law reduced loss, strict for
  $\hat{\lambda} > \lambda_0$ and exact at $\hat{\lambda} = \lambda_0$.

## Source correspondence

- Additive upper bound and jump-point sharpness (`\label{eq:lossPUp}`,
  Subsection 3.1): `Papers.arxiv_2501_10173.lossPlusUp`,
  `Papers.arxiv_2501_10173.lossPlus_add_one_eq_lossPlusUp`,
  `Papers.arxiv_2501_10173.lossPlus_le_lossPlusUp`.
- Additive lower bound, grid-point sharpness, and interior strict inequality (`\label{th:pLow}`,
  Subsection 3.1):
  `Papers.arxiv_2501_10173.lossPlusLow`,
  `Papers.arxiv_2501_10173.lossPlus_apply_eq_lossPlusLow`,
  `Papers.arxiv_2501_10173.lossPlusLow_lt_lossPlus_of_mem_Ico`,
  `Papers.arxiv_2501_10173.lossPlusLow_le_lossPlus`.
- Integral power-sum identities and strict inequalities (`\label{eq:intUp}`,
  Subsection 3.4): `Papers.arxiv_2501_10173.integral_add_one_rpow`,
  `Papers.arxiv_2501_10173.sum_Icc_rpow_lt_integral_add_one`,
  `Papers.arxiv_2501_10173.sum_Icc_rpow_lt_sub_div`,
  `Papers.arxiv_2501_10173.integral_rpow_nat`,
  `Papers.arxiv_2501_10173.integral_rpow_lt_sum_Icc_rpow`,
  `Papers.arxiv_2501_10173.rpow_div_lt_sum_Icc_rpow`.
- Power-law upper bound (`\label{eq:lossPowUp}`, Subsection 3.4):
  `Papers.arxiv_2501_10173.lossPowUp`,
  `Papers.arxiv_2501_10173.lossPow_lt_lossPowUp`,
  `Papers.arxiv_2501_10173.lossPow_le_lossPowUp`.
- Power-law lower bound (`\label{eq:lossPowLow}`, Subsection 3.4):
  `Papers.arxiv_2501_10173.lossPowLow`, `Papers.arxiv_2501_10173.lossPowLow_of_lt`,
  `Papers.arxiv_2501_10173.lossPowLow_of_le`, `Papers.arxiv_2501_10173.lossPowLow_self`,
  `Papers.arxiv_2501_10173.lossPowLow_lt_lossPow_of_lt`,
  `Papers.arxiv_2501_10173.lossPowLow_le_lossPow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10173

/-! ### Additive restart strategy $\mathcal{R}^+$: upper and lower loss bounds -/

/-- Closed-form upper bound
$\mathcal{L}^+_{\mathrm{up}}(\hat{\lambda}, \nu) = \frac{1}{2}(\hat{\lambda} - \lambda_0 - 1)
\left(\frac{\hat{\lambda} + \lambda_0 - 1}{\nu} + 1\right) + \lambda_0 + \nu - 1$
for the reduced loss of the additive restart strategy $\mathcal{R}^+$. -/
noncomputable def lossPlusUp (lam0 nu lopt : ℕ) : ℝ :=
  1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1) +
    (lam0 : ℝ) + (nu : ℝ) - 1

theorem lossPlusUp_def (lam0 nu lopt : ℕ) :
    lossPlusUp lam0 nu lopt =
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1) +
        (lam0 : ℝ) + (nu : ℝ) - 1 := by
  rfl

private lemma sum_range_seqPlus (lam0 nu m : ℕ) :
    ∑ j ∈ Finset.range m, (seqPlus lam0 nu j : ℝ) =
      (m : ℝ) * (lam0 : ℝ) + (nu : ℝ) * (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, seqPlus_def]
    push_cast
    ring

/-- At every post-restart jump point $\hat{\lambda} = \lambda_k + 1$ of $\mathcal{R}^+$ with
`0 < nu`, the reduced loss `lossPlus` coincides with the upper bound `lossPlusUp`. -/
theorem lossPlus_add_one_eq_lossPlusUp {lam0 nu : ℕ} (hnu : 0 < nu) (k : ℕ) :
    lossPlus lam0 nu (seqPlus lam0 nu k + 1) = lossPlusUp lam0 nu (seqPlus lam0 nu k + 1) := by
  have hnu0 : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu.ne'
  rw [lossPlus_def, loss_add_one_of_strictMono (strictMono_seqPlus hnu) k,
    sum_range_seqPlus, lossPlusUp_def, seqPlus_def]
  push_cast
  field_simp
  ring

private lemma lossPlusUp_mono {lam0 nu a b : ℕ} (hnu : 0 < nu) (ha : lam0 + 1 ≤ a) (hab : a ≤ b) :
    lossPlusUp lam0 nu a ≤ lossPlusUp lam0 nu b := by
  have hnu_pos : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr hnu
  have ha_cast : (lam0 : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_cast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rw [lossPlusUp_def, lossPlusUp_def]
  have hf1_nn : 0 ≤ 1 / 2 * ((a : ℝ) - (lam0 : ℝ) - 1) := by linarith
  have hf1_le : 1 / 2 * ((a : ℝ) - (lam0 : ℝ) - 1) ≤ 1 / 2 * ((b : ℝ) - (lam0 : ℝ) - 1) := by
    linarith
  have hdiv_nn : 0 ≤ ((a : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1 := by
    have hnum : 0 ≤ (a : ℝ) + (lam0 : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) lam0]
    positivity
  have hf2_le :
      ((a : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1 ≤
        ((b : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1 := by
    gcongr
  have hmul :
      1 / 2 * ((a : ℝ) - (lam0 : ℝ) - 1) * (((a : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1) ≤
        1 / 2 * ((b : ℝ) - (lam0 : ℝ) - 1) * (((b : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1) :=
    mul_le_mul hf1_le hf2_le hdiv_nn (hf1_nn.trans hf1_le)
  linarith

/-- For `0 < nu` and `lam0 ≤ lopt`, `lossPlusUp lam0 nu lopt` bounds the additive reduced loss
`lossPlus lam0 nu lopt` from above. -/
theorem lossPlus_le_lossPlusUp {lam0 nu lopt : ℕ} (hnu : 0 < nu) (hlopt : lam0 ≤ lopt) :
    lossPlus lam0 nu lopt ≤ lossPlusUp lam0 nu lopt := by
  obtain rfl | hlt := hlopt.eq_or_lt
  · have hzero : lossPlus lam0 nu lam0 = 0 := by
      rw [lossPlus_def, loss_eq_zero_of_eq_zero (seqPlus_zero lam0 nu).symm]
    rw [hzero, lossPlusUp_def]
    have hnu_pos : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr hnu
    have hnu_one : (1 : ℝ) ≤ (nu : ℝ) := by exact_mod_cast hnu
    have hlam0_nn : (0 : ℝ) ≤ (lam0 : ℝ) := Nat.cast_nonneg lam0
    rw [← mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * (nu : ℝ))]
    have hident :
        2 * (nu : ℝ) *
          (1 / 2 * ((lam0 : ℝ) - (lam0 : ℝ) - 1) *
              (((lam0 : ℝ) + (lam0 : ℝ) - 1) / (nu : ℝ) + 1) +
            (lam0 : ℝ) + (nu : ℝ) - 1) =
          2 * (lam0 : ℝ) * ((nu : ℝ) - 1) + ((nu : ℝ) - 1) * (2 * (nu : ℝ) - 1) := by
      have hnu0 : (nu : ℝ) ≠ 0 := hnu_pos.ne'
      field_simp
      ring
    rw [hident]
    nlinarith
  · have hStrict := strictMono_seqPlus (lam0 := lam0) hnu
    have hEx := exists_le_seqPlus (lam0 := lam0) hnu lopt
    have hm_pos : 0 < minRestarts (seqPlus lam0 nu) lopt :=
      minRestarts_pos_of_gt hEx (by rwa [seqPlus_zero])
    set k := minRestarts (seqPlus lam0 nu) lopt - 1 with hk_def
    have hmk : minRestarts (seqPlus lam0 nu) lopt = k + 1 := by omega
    have hlo : seqPlus lam0 nu k + 1 ≤ lopt := by
      have hlt_k : k < minRestarts (seqPlus lam0 nu) lopt := by omega
      exact apply_lt_of_lt_minRestarts hlt_k
    have hhi : lopt ≤ seqPlus lam0 nu (k + 1) := by
      rw [← hmk]
      exact le_apply_minRestarts hEx
    have hk_ge_lam0 : lam0 + 1 ≤ seqPlus lam0 nu k + 1 := by
      rw [seqPlus_def]
      omega
    calc
      lossPlus lam0 nu lopt
        ≤ lossPlus lam0 nu (seqPlus lam0 nu k + 1) := by
          rw [lossPlus_def, lossPlus_def]
          exact loss_le_loss_add_one hStrict.monotone hlo hhi
      _ = lossPlusUp lam0 nu (seqPlus lam0 nu k + 1) :=
          lossPlus_add_one_eq_lossPlusUp hnu k
      _ ≤ lossPlusUp lam0 nu lopt :=
          lossPlusUp_mono hnu hk_ge_lam0 hlo

/-- Closed-form lower bound
$\mathcal{L}^+_{\mathrm{low}}(\hat{\lambda}, \nu) = \frac{1}{2}(\hat{\lambda} - \lambda_0)
\left(\frac{\hat{\lambda} + \lambda_0}{\nu} - 1\right)$
for the reduced loss of the additive restart strategy $\mathcal{R}^+$. -/
noncomputable def lossPlusLow (lam0 nu lopt : ℕ) : ℝ :=
  1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) / (nu : ℝ) - 1)

theorem lossPlusLow_def (lam0 nu lopt : ℕ) :
    lossPlusLow lam0 nu lopt =
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) / (nu : ℝ) - 1) := by
  rfl

/-- At every strategy point $\hat{\lambda} = \lambda_k$ of $\mathcal{R}^+$ with `0 < nu`, the
reduced loss `lossPlus` coincides with the lower bound `lossPlusLow`. -/
theorem lossPlus_apply_eq_lossPlusLow {lam0 nu : ℕ} (hnu : 0 < nu) (k : ℕ) :
    lossPlus lam0 nu (seqPlus lam0 nu k) = lossPlusLow lam0 nu (seqPlus lam0 nu k) := by
  have hnu0 : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu.ne'
  rw [lossPlus_def, loss_apply_of_strictMono (strictMono_seqPlus hnu) k,
    sum_range_seqPlus, lossPlusLow_def, seqPlus_def]
  push_cast
  field_simp
  ring

/-- On every interior saw-tooth interval $\lambda_{k-1} + 1 \le \hat{\lambda} < \lambda_k$ with
`0 < nu` and `1 ≤ k`, the lower bound `lossPlusLow` is strictly smaller than `lossPlus`. -/
theorem lossPlusLow_lt_lossPlus_of_mem_Ico {lam0 nu k lopt : ℕ} (hnu : 0 < nu) (hk : 1 ≤ k)
    (hlo : seqPlus lam0 nu (k - 1) + 1 ≤ lopt) (hhi : lopt < seqPlus lam0 nu k) :
    lossPlusLow lam0 nu lopt < lossPlus lam0 nu lopt := by
  have hnu_pos : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr hnu
  have hnu0 : (nu : ℝ) ≠ 0 := hnu_pos.ne'
  have hlopt_pos : (1 : ℝ) ≤ (lopt : ℝ) := by
    have : 1 ≤ lopt := le_trans (Nat.le_add_left 1 _) hlo
    exact_mod_cast this
  have hseq_ge_nu : (nu : ℝ) ≤ (seqPlus lam0 nu k : ℝ) := by
    have : nu ≤ seqPlus lam0 nu k := by
      rw [seqPlus_def]
      calc
        nu = 1 * nu := (one_mul nu).symm
        _ ≤ k * nu := Nat.mul_le_mul_right nu hk
        _ ≤ lam0 + k * nu := Nat.le_add_left _ _
    exact_mod_cast this
  have hhi_cast : (lopt : ℝ) < (seqPlus lam0 nu k : ℝ) := by exact_mod_cast hhi
  have hlow_lt : lossPlusLow lam0 nu lopt < lossPlusLow lam0 nu (seqPlus lam0 nu k) := by
    rw [← sub_pos, lossPlusLow_def, lossPlusLow_def]
    have hdiff :
        1 / 2 * ((seqPlus lam0 nu k : ℝ) - (lam0 : ℝ)) *
            (((seqPlus lam0 nu k : ℝ) + (lam0 : ℝ)) / (nu : ℝ) - 1) -
          1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) / (nu : ℝ) - 1) =
        ((seqPlus lam0 nu k : ℝ) - (lopt : ℝ)) *
          ((seqPlus lam0 nu k : ℝ) + (lopt : ℝ) - (nu : ℝ)) / (2 * (nu : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    have hpos1 : 0 < (seqPlus lam0 nu k : ℝ) - (lopt : ℝ) := by linarith
    have hpos2 : 0 < (seqPlus lam0 nu k : ℝ) + (lopt : ℝ) - (nu : ℝ) := by linarith
    positivity
  calc
    lossPlusLow lam0 nu lopt
      < lossPlusLow lam0 nu (seqPlus lam0 nu k) := hlow_lt
    _ = lossPlus lam0 nu (seqPlus lam0 nu k) := (lossPlus_apply_eq_lossPlusLow hnu k).symm
    _ < lossPlus lam0 nu lopt := by
        rw [lossPlus_def, lossPlus_def]
        exact loss_gt_loss_apply (strictMono_seqPlus hnu).monotone hk hlo hhi

/-- For `0 < nu` and `lam0 ≤ lopt`, `lossPlusLow lam0 nu lopt` bounds the additive reduced loss
`lossPlus lam0 nu lopt` from below. -/
theorem lossPlusLow_le_lossPlus {lam0 nu lopt : ℕ} (hnu : 0 < nu) (hlopt : lam0 ≤ lopt) :
    lossPlusLow lam0 nu lopt ≤ lossPlus lam0 nu lopt := by
  have hEx := exists_le_seqPlus (lam0 := lam0) hnu lopt
  set k := minRestarts (seqPlus lam0 nu) lopt with hk_def
  have hhi : lopt ≤ seqPlus lam0 nu k := le_apply_minRestarts hEx
  obtain heq | hlt := hhi.eq_or_lt
  · rw [heq, lossPlus_apply_eq_lossPlusLow hnu k]
  · have hk : 1 ≤ k := by
      by_contra! hk0
      have hkz : k = 0 := Nat.lt_one_iff.mp hk0
      rw [hkz, seqPlus_zero] at hlt
      exact hlt.not_ge hlopt
    have hlo : seqPlus lam0 nu (k - 1) + 1 ≤ lopt := by
      have hlt_prev : k - 1 < minRestarts (seqPlus lam0 nu) lopt := by omega
      exact apply_lt_of_lt_minRestarts hlt_prev
    exact (lossPlusLow_lt_lossPlus_of_mem_Ico hnu hk hlo hlt).le

/-! ### Power-law restart strategy $\mathcal{R}^\#$: integral power-sum bounds -/

private lemma rpow_step_bounds {alpha a : ℝ} (halpha : 0 < alpha) (ha : 0 ≤ a) :
    a ^ alpha < (a + 1) ^ (alpha + 1) / (alpha + 1) - a ^ (alpha + 1) / (alpha + 1) ∧
      (a + 1) ^ (alpha + 1) / (alpha + 1) - a ^ (alpha + 1) / (alpha + 1) <
        (a + 1) ^ alpha := by
  have ha1 : 1 ≤ alpha + 1 := by linarith
  have ha_pos : 0 < alpha + 1 := by positivity
  let g : ℝ → ℝ := fun x ↦ x ^ (alpha + 1) / (alpha + 1)
  have hg_cont : ContinuousOn g (Set.Icc a (a + 1)) :=
    ((Real.differentiable_rpow_const ha1).continuous.div_const (alpha + 1)).continuousOn
  have hg_deriv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt g (x ^ alpha) x := by
    intro x _hx
    have hd :=
      (Real.hasDerivAt_rpow_const (x := x) (p := alpha + 1) (Or.inr ha1)).div_const (alpha + 1)
    convert hd using 1
    have hne : alpha + 1 ≠ 0 := ha_pos.ne'
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hne]
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope g (fun x ↦ x ^ alpha) (lt_add_one a) hg_cont hg_deriv
  have hslope : (g (a + 1) - g a) / (a + 1 - a) = g (a + 1) - g a := by ring
  rw [hslope] at hc_eq
  have hc_nn : 0 ≤ c := ha.trans hc_mem.1.le
  exact ⟨hc_eq ▸ Real.rpow_lt_rpow ha hc_mem.1 halpha,
    hc_eq ▸ Real.rpow_lt_rpow hc_nn hc_mem.2 halpha⟩

/-- Closed-form evaluation of $\int_0^k (x + 1)^\alpha \, \mathrm{d}x$ for `0 ≤ alpha` and
`k : ℕ`. -/
theorem integral_add_one_rpow {alpha : ℝ} (halpha : 0 ≤ alpha) (k : ℕ) :
    (∫ x in (0 : ℝ)..(k : ℝ), (x + 1) ^ alpha) =
      ((k : ℝ) + 1) ^ (alpha + 1) / (alpha + 1) - 1 / (alpha + 1) := by
  rw [intervalIntegral.integral_comp_add_right (fun x ↦ x ^ alpha) 1, zero_add,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, sub_div]

/-- Strict upper bound $\sum_{j=1}^k j^\alpha < \frac{(k + 1)^{\alpha + 1}}{\alpha + 1} -
\frac{1}{\alpha + 1}$ for `0 < alpha` and `1 ≤ k`. -/
theorem sum_Icc_rpow_lt_sub_div {alpha : ℝ} (halpha : 0 < alpha) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ alpha) <
      ((k : ℝ) + 1) ^ (alpha + 1) / (alpha + 1) - 1 / (alpha + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    simpa only [Real.one_rpow] using (rpow_step_bounds halpha zero_le_one).1
  | succ n ih =>
    have hle : 1 ≤ n + 1 + 1 := by omega
    rw [Finset.sum_Icc_succ_top hle]
    have hstep := (rpow_step_bounds halpha (Nat.cast_nonneg (n + 1 + 1))).1
    have hcast1 : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1] at ih
    linarith

/-- Strict upper integral comparison $\sum_{j=1}^k j^\alpha < \int_0^k (x + 1)^\alpha \,
\mathrm{d}x$ for `0 < alpha` and `1 ≤ k`. -/
theorem sum_Icc_rpow_lt_integral_add_one {alpha : ℝ} (halpha : 0 < alpha) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ alpha) < ∫ x in (0 : ℝ)..(k : ℝ), (x + 1) ^ alpha := by
  rw [integral_add_one_rpow halpha.le k]
  exact sum_Icc_rpow_lt_sub_div halpha hk

/-- Closed-form evaluation of $\int_0^k x^\alpha \, \mathrm{d}x$ for `0 ≤ alpha` and `k : ℕ`. -/
theorem integral_rpow_nat {alpha : ℝ} (halpha : 0 ≤ alpha) (k : ℕ) :
    (∫ x in (0 : ℝ)..(k : ℝ), x ^ alpha) = (k : ℝ) ^ (alpha + 1) / (alpha + 1) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by positivity), sub_zero]

/-- Strict lower bound $\frac{k^{\alpha + 1}}{\alpha + 1} < \sum_{j=1}^k j^\alpha$ for `0 < alpha`
and `1 ≤ k`. -/
theorem rpow_div_lt_sum_Icc_rpow {alpha : ℝ} (halpha : 0 < alpha) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (alpha + 1) / (alpha + 1) < ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ alpha := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    have h0 := (rpow_step_bounds halpha le_rfl).2
    rw [zero_add, Real.zero_rpow (by positivity), zero_div, sub_zero] at h0
    exact h0
  | succ n ih =>
    have hle : 1 ≤ n + 1 + 1 := by omega
    rw [Finset.sum_Icc_succ_top hle]
    have hstep := (rpow_step_bounds halpha (Nat.cast_nonneg (n + 1))).2
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    linarith

/-- Strict lower integral comparison $\int_0^k x^\alpha \, \mathrm{d}x < \sum_{j=1}^k j^\alpha$
for `0 < alpha` and `1 ≤ k`. -/
theorem integral_rpow_lt_sum_Icc_rpow {alpha : ℝ} (halpha : 0 < alpha) {k : ℕ} (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..(k : ℝ), x ^ alpha) < ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ alpha := by
  rw [integral_rpow_nat halpha.le k]
  exact rpow_div_lt_sum_Icc_rpow halpha hk

/-! ### Power-law restart strategy $\mathcal{R}^\#$: upper and lower loss bounds -/

private lemma sum_range_add_one_rpow (alpha : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ alpha = ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ alpha := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    push_cast
    ring_nf

/-- Closed-form upper bound
$\mathcal{L}^\#_{\mathrm{up}}(\hat{\lambda}, \alpha) = \frac{\lambda_0}{\alpha + 1}
\left(\sqrt[\alpha]{\frac{\hat{\lambda} - 1}{\lambda_0}} + 2\right)^{\alpha + 1} +
\sqrt[\alpha]{\frac{\hat{\lambda} - 1}{\lambda_0}} - \frac{\lambda_0}{\alpha + 1}$
for the reduced loss of the power-law restart strategy $\mathcal{R}^\#$. -/
noncomputable def lossPowUp (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) : ℝ :=
  (lam0 : ℝ) / (alpha + 1) * ((((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) +
    (((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - (lam0 : ℝ) / (alpha + 1)

theorem lossPowUp_def (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) :
    lossPowUp lam0 alpha lopt =
      (lam0 : ℝ) / (alpha + 1) *
          ((((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) +
        (((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - (lam0 : ℝ) / (alpha + 1) := by
  rfl

private lemma lossPowUp_mono {lam0 a b : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    lossPowUp lam0 alpha a ≤ lossPowUp lam0 alpha b := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have ha_cast : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_cast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have halpha_pos : 0 < alpha := by linarith
  have hinv_nn : 0 ≤ 1 / alpha := by positivity
  have ha1_nn : 0 ≤ alpha + 1 := by positivity
  have hcoef_nn : 0 ≤ (lam0 : ℝ) / (alpha + 1) := by positivity
  have hbase_nn : 0 ≤ ((a : ℝ) - 1) / (lam0 : ℝ) := div_nonneg (by linarith) hlam0_pos.le
  have hbase_le : ((a : ℝ) - 1) / (lam0 : ℝ) ≤ ((b : ℝ) - 1) / (lam0 : ℝ) := by gcongr
  have hrpow1 :
      (((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) ≤
        (((b : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) :=
    Real.rpow_le_rpow hbase_nn hbase_le hinv_nn
  have hadd2_nn : 0 ≤ (((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2 :=
    add_nonneg (Real.rpow_nonneg hbase_nn _) (by norm_num)
  have hrpow2 :
      ((((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) ≤
        ((((b : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) :=
    Real.rpow_le_rpow hadd2_nn (by linarith) ha1_nn
  rw [lossPowUp_def, lossPowUp_def]
  have hmul :
      (lam0 : ℝ) / (alpha + 1) *
          ((((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) ≤
        (lam0 : ℝ) / (alpha + 1) *
          ((((b : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) :=
    mul_le_mul_of_nonneg_left hrpow2 hcoef_nn
  linarith

private lemma lossPow_add_one_lt_lossPowUp {lam0 : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0)
    (halpha : 1 ≤ alpha) (k : ℕ) :
    lossPow lam0 alpha (seqPow lam0 alpha k + 1) <
      lossPowUp lam0 alpha (seqPow lam0 alpha k + 1) := by
  have hStrict := strictMono_seqPow hlam0 halpha
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have halpha_pos : 0 < alpha := by linarith
  have ha1_pos : 0 < alpha + 1 := by positivity
  rw [lossPow_def, loss_add_one_of_strictMono hStrict k]
  have hsum_lt :
      (∑ j ∈ Finset.range (k + 2), (seqPow lam0 alpha j : ℝ)) <
        (lam0 : ℝ) * (∑ i ∈ Finset.Icc 1 (k + 2), (i : ℝ) ^ alpha) + ((k : ℝ) + 2) := by
    calc
      (∑ j ∈ Finset.range (k + 2), (seqPow lam0 alpha j : ℝ))
        < ∑ j ∈ Finset.range (k + 2), ((lam0 : ℝ) * ((j : ℝ) + 1) ^ alpha + 1) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
          intro j _hj
          exact seqPow_lt_rpow_add_one lam0 alpha j
      _ = (lam0 : ℝ) * (∑ j ∈ Finset.range (k + 2), ((j : ℝ) + 1) ^ alpha) + ((k : ℝ) + 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
          ring
      _ = (lam0 : ℝ) * (∑ i ∈ Finset.Icc 1 (k + 2), (i : ℝ) ^ alpha) + ((k : ℝ) + 2) := by
          rw [sum_range_add_one_rpow]
  have hint_lt :
      (lam0 : ℝ) * (∑ i ∈ Finset.Icc 1 (k + 2), (i : ℝ) ^ alpha) <
        (lam0 : ℝ) * ((((k + 2 : ℕ) : ℝ) + 1) ^ (alpha + 1) / (alpha + 1) - 1 / (alpha + 1)) :=
    mul_lt_mul_of_pos_left (sum_Icc_rpow_lt_sub_div halpha_pos (by omega : 1 ≤ k + 2)) hlam0_pos
  have hk_rpow_le :
      (k : ℝ) + 1 ≤ ((seqPow lam0 alpha k : ℝ) / (lam0 : ℝ)) ^ (1 / alpha) := by
    have hle_div : ((k : ℝ) + 1) ^ alpha ≤ (seqPow lam0 alpha k : ℝ) / (lam0 : ℝ) :=
      (le_div_iff₀' hlam0_pos).mpr (rpow_le_seqPow lam0 alpha k)
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hpow_nn : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ alpha := Real.rpow_nonneg hk1_nn alpha
    have hr := Real.rpow_le_rpow hpow_nn hle_div (by positivity : 0 ≤ 1 / alpha)
    rwa [← Real.rpow_mul hk1_nn, mul_one_div_cancel halpha_pos.ne', Real.rpow_one] at hr
  have hk3_rpow_le :
      (((k + 2 : ℕ) : ℝ) + 1) ^ (alpha + 1) ≤
        (((seqPow lam0 alpha k : ℝ) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) := by
    have hk3_eq : ((k + 2 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 2 := by push_cast; ring
    rw [hk3_eq]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ha1_pos.le
  have hseq_ge_one : (1 : ℝ) ≤ (seqPow lam0 alpha k : ℝ) := by
    have hge : lam0 ≤ seqPow lam0 alpha k := by
      simpa only [seqPow_zero] using hStrict.monotone (Nat.zero_le k)
    exact_mod_cast le_trans hlam0 hge
  have hlow_seq := rpow_le_seqPow lam0 alpha k
  rw [lossPowUp_def]
  have hcast_sub : ((seqPow lam0 alpha k + 1 : ℕ) : ℝ) - 1 = (seqPow lam0 alpha k : ℝ) := by
    push_cast
    ring
  rw [hcast_sub]
  have hmul_le :
      (lam0 : ℝ) / (alpha + 1) * (((k + 2 : ℕ) : ℝ) + 1) ^ (alpha + 1) ≤
        (lam0 : ℝ) / (alpha + 1) *
          (((seqPow lam0 alpha k : ℝ) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) :=
    mul_le_mul_of_nonneg_left hk3_rpow_le (by positivity)
  have hrew :
      (lam0 : ℝ) * ((((k + 2 : ℕ) : ℝ) + 1) ^ (alpha + 1) / (alpha + 1) - 1 / (alpha + 1)) =
        (lam0 : ℝ) / (alpha + 1) * (((k + 2 : ℕ) : ℝ) + 1) ^ (alpha + 1) -
          (lam0 : ℝ) / (alpha + 1) := by
    ring
  linarith

/-- For `0 < lam0`, `1 ≤ alpha`, and `lam0 ≤ lopt`, the power-law reduced loss
`lossPow lam0 alpha lopt` is strictly bounded above by `lossPowUp lam0 alpha lopt`. -/
theorem lossPow_lt_lossPowUp {lam0 lopt : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha)
    (hlopt : lam0 ≤ lopt) :
    lossPow lam0 alpha lopt < lossPowUp lam0 alpha lopt := by
  obtain rfl | hlt := hlopt.eq_or_lt
  · have hzero : lossPow lam0 alpha lam0 = 0 := by
      rw [lossPow_def, loss_eq_zero_of_eq_zero (seqPow_zero lam0 alpha).symm]
    rw [hzero, lossPowUp_def]
    have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
    have hlam0_one : (1 : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hlam0
    have ha1_pos : 0 < alpha + 1 := by linarith
    have ht_nn : 0 ≤ (((lam0 : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) :=
      Real.rpow_nonneg (div_nonneg (by linarith) hlam0_pos.le) _
    have h2_lt : (1 : ℝ) < (2 : ℝ) ^ (alpha + 1) :=
      Real.one_lt_rpow (by norm_num) ha1_pos
    have h2_le :
        (2 : ℝ) ^ (alpha + 1) ≤
          ((((lam0 : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) ha1_pos.le
    have hcoef_pos : 0 < (lam0 : ℝ) / (alpha + 1) := div_pos hlam0_pos ha1_pos
    have hmul_gt :
        (lam0 : ℝ) / (alpha + 1) <
          (lam0 : ℝ) / (alpha + 1) *
            ((((lam0 : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) + 2) ^ (alpha + 1) :=
      lt_mul_of_one_lt_right hcoef_pos (h2_lt.trans_le h2_le)
    linarith
  · have hStrict := strictMono_seqPow hlam0 halpha
    have hEx := exists_le_seqPow hlam0 halpha lopt
    have hm_pos : 0 < minRestarts (seqPow lam0 alpha) lopt :=
      minRestarts_pos_of_gt hEx (by rwa [seqPow_zero])
    set k := minRestarts (seqPow lam0 alpha) lopt - 1 with hk_def
    have hmk : minRestarts (seqPow lam0 alpha) lopt = k + 1 := by omega
    have hlo : seqPow lam0 alpha k + 1 ≤ lopt := by
      have hlt_k : k < minRestarts (seqPow lam0 alpha) lopt := by omega
      exact apply_lt_of_lt_minRestarts hlt_k
    have hhi : lopt ≤ seqPow lam0 alpha (k + 1) := by
      rw [← hmk]
      exact le_apply_minRestarts hEx
    calc
      lossPow lam0 alpha lopt
        ≤ lossPow lam0 alpha (seqPow lam0 alpha k + 1) := by
          rw [lossPow_def, lossPow_def]
          exact loss_le_loss_add_one hStrict.monotone hlo hhi
      _ < lossPowUp lam0 alpha (seqPow lam0 alpha k + 1) :=
          lossPow_add_one_lt_lossPowUp hlam0 halpha k
      _ ≤ lossPowUp lam0 alpha lopt :=
          lossPowUp_mono hlam0 halpha (Nat.le_add_left 1 _) hlo

/-- For `0 < lam0`, `1 ≤ alpha`, and `lam0 ≤ lopt`, `lossPowUp lam0 alpha lopt` bounds the
power-law reduced loss `lossPow lam0 alpha lopt` from above. -/
theorem lossPow_le_lossPowUp {lam0 lopt : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha)
    (hlopt : lam0 ≤ lopt) :
    lossPow lam0 alpha lopt ≤ lossPowUp lam0 alpha lopt :=
  (lossPow_lt_lossPowUp hlam0 halpha hlopt).le

/-- Piecewise closed-form lower bound
$\mathcal{L}^\#_{\mathrm{low}}(\hat{\lambda}, \alpha) = \frac{\lambda_0}{\alpha + 1}
\left(\sqrt[\alpha]{\frac{\hat{\lambda} - 1}{\lambda_0}} - 1\right)^{\alpha + 1}$ for
$\hat{\lambda} > \lambda_0$ and $0$ otherwise, bounding the reduced loss of $\mathcal{R}^\#$ from
below. -/
noncomputable def lossPowLow (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) : ℝ :=
  if lam0 < lopt then
    (lam0 : ℝ) / (alpha + 1) * ((((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1)
  else
    0

theorem lossPowLow_def (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) :
    lossPowLow lam0 alpha lopt =
      if lam0 < lopt then
        (lam0 : ℝ) / (alpha + 1) *
          ((((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1)
      else
        0 := by
  rfl

/-- Evaluation of `lossPowLow` in the active regime `lam0 < lopt`. -/
theorem lossPowLow_of_lt {lam0 lopt : ℕ} {alpha : ℝ} (hlopt : lam0 < lopt) :
    lossPowLow lam0 alpha lopt =
      (lam0 : ℝ) / (alpha + 1) *
        ((((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1) := by
  rw [lossPowLow_def, ite_eq_left hlopt]

/-- Evaluation of `lossPowLow` to `0` when `lopt ≤ lam0`. -/
theorem lossPowLow_of_le {lam0 lopt : ℕ} {alpha : ℝ} (hlopt : lopt ≤ lam0) :
    lossPowLow lam0 alpha lopt = 0 := by
  rw [lossPowLow_def, ite_eq_right (not_lt_of_ge hlopt)]

@[simp, grind =]
theorem lossPowLow_self (lam0 : ℕ) (alpha : ℝ) :
    lossPowLow lam0 alpha lam0 = 0 := by
  rw [lossPowLow_def, ite_eq_right (lt_irrefl lam0)]

private lemma lossPowLow_mono {lam0 a b : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha)
    (ha : lam0 < a) (hab : a ≤ b) :
    lossPowLow lam0 alpha a ≤ lossPowLow lam0 alpha b := by
  have hb : lam0 < b := lt_of_lt_of_le ha hab
  rw [lossPowLow_of_lt ha, lossPowLow_of_lt hb]
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have ha_ge : (lam0 : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_cast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hinv_nn : 0 ≤ 1 / alpha := by positivity
  have ha1_nn : 0 ≤ alpha + 1 := by positivity
  have hone_le_a : 1 ≤ ((a : ℝ) - 1) / (lam0 : ℝ) := by
    rw [one_le_div hlam0_pos]
    linarith
  have hbase_le : ((a : ℝ) - 1) / (lam0 : ℝ) ≤ ((b : ℝ) - 1) / (lam0 : ℝ) := by gcongr
  have hrpow1 :
      (((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) ≤
        (((b : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) :=
    Real.rpow_le_rpow (by linarith) hbase_le hinv_nn
  have hsub_nn : 0 ≤ (((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow hone_le_a hinv_nn)
  have hrpow2 :
      ((((a : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1) ≤
        ((((b : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1) :=
    Real.rpow_le_rpow hsub_nn (by linarith) ha1_nn
  exact mul_le_mul_of_nonneg_left hrpow2 (by positivity)

private lemma lossPowLow_apply_lt_lossPow {lam0 k : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0)
    (halpha : 1 ≤ alpha) (hk : 1 ≤ k) :
    lossPowLow lam0 alpha (seqPow lam0 alpha k) < lossPow lam0 alpha (seqPow lam0 alpha k) := by
  have hStrict := strictMono_seqPow hlam0 halpha
  have hlam0_lt_seq : lam0 < seqPow lam0 alpha k := by
    simpa only [seqPow_zero] using hStrict (show 0 < k from hk)
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have halpha_pos : 0 < alpha := by linarith
  have ha1_pos : 0 < alpha + 1 := by positivity
  have hinv_pos : 0 < 1 / alpha := by positivity
  rw [lossPowLow_of_lt hlam0_lt_seq, lossPow_def, loss_apply_of_strictMono hStrict k]
  have hsum_ge :
      (lam0 : ℝ) * (∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ alpha) ≤
        ∑ j ∈ Finset.range k, (seqPow lam0 alpha j : ℝ) := by
    rw [← sum_range_add_one_rpow, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _hj ↦ rpow_le_seqPow lam0 alpha j
  have hint_lt :
      (lam0 : ℝ) / (alpha + 1) * (k : ℝ) ^ (alpha + 1) <
        (lam0 : ℝ) * (∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ alpha) := by
    have hmul := mul_lt_mul_of_pos_left (rpow_div_lt_sum_Icc_rpow halpha_pos hk) hlam0_pos
    linarith [show (lam0 : ℝ) * ((k : ℝ) ^ (alpha + 1) / (alpha + 1)) =
      (lam0 : ℝ) / (alpha + 1) * (k : ℝ) ^ (alpha + 1) by ring]
  have hseq_ge : (lam0 : ℝ) + 1 ≤ (seqPow lam0 alpha k : ℝ) := by exact_mod_cast hlam0_lt_seq
  have hone_le : 1 ≤ ((seqPow lam0 alpha k : ℝ) - 1) / (lam0 : ℝ) := by
    rw [one_le_div hlam0_pos]
    linarith
  have hdiv_lt :
      ((seqPow lam0 alpha k : ℝ) - 1) / (lam0 : ℝ) < ((k : ℝ) + 1) ^ alpha := by
    rw [div_lt_iff₀' hlam0_pos]
    linarith [seqPow_lt_rpow_add_one lam0 alpha k]
  have hrpow_lt :
      (((seqPow lam0 alpha k : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) < (k : ℝ) + 1 := by
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hr := Real.rpow_lt_rpow (by linarith) hdiv_lt hinv_pos
    rwa [← Real.rpow_mul hk1_nn, mul_one_div_cancel halpha_pos.ne', Real.rpow_one] at hr
  have hsub_nn : 0 ≤ (((seqPow lam0 alpha k : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow hone_le hinv_pos.le)
  have hpow_lt :
      ((((seqPow lam0 alpha k : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1) <
        (k : ℝ) ^ (alpha + 1) :=
    Real.rpow_lt_rpow hsub_nn (by linarith) ha1_pos
  have hlow_lt_k :
      (lam0 : ℝ) / (alpha + 1) *
          ((((seqPow lam0 alpha k : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha) - 1) ^ (alpha + 1) <
        (lam0 : ℝ) / (alpha + 1) * (k : ℝ) ^ (alpha + 1) :=
    mul_lt_mul_of_pos_left hpow_lt (div_pos hlam0_pos ha1_pos)
  linarith

/-- For `0 < lam0`, `1 ≤ alpha`, and `lam0 < lopt`, the lower bound `lossPowLow lam0 alpha lopt` is
strictly smaller than the power-law reduced loss `lossPow lam0 alpha lopt`. -/
theorem lossPowLow_lt_lossPow_of_lt {lam0 lopt : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0)
    (halpha : 1 ≤ alpha) (hlopt : lam0 < lopt) :
    lossPowLow lam0 alpha lopt < lossPow lam0 alpha lopt := by
  have hStrict := strictMono_seqPow hlam0 halpha
  have hEx := exists_le_seqPow hlam0 halpha lopt
  set k := minRestarts (seqPow lam0 alpha) lopt with hk_def
  have hk_pos : 0 < k := minRestarts_pos_of_gt hEx (by rwa [seqPow_zero])
  have hk : 1 ≤ k := hk_pos
  have hhi : lopt ≤ seqPow lam0 alpha k := le_apply_minRestarts hEx
  obtain heq | hlt := hhi.eq_or_lt
  · rw [heq]
    exact lossPowLow_apply_lt_lossPow hlam0 halpha hk
  · have hlo : seqPow lam0 alpha (k - 1) + 1 ≤ lopt := by
      have hlt_prev : k - 1 < minRestarts (seqPow lam0 alpha) lopt := by omega
      exact apply_lt_of_lt_minRestarts hlt_prev
    calc
      lossPowLow lam0 alpha lopt
        ≤ lossPowLow lam0 alpha (seqPow lam0 alpha k) :=
          lossPowLow_mono hlam0 halpha hlopt hhi
      _ < lossPow lam0 alpha (seqPow lam0 alpha k) :=
          lossPowLow_apply_lt_lossPow hlam0 halpha hk
      _ < lossPow lam0 alpha lopt := by
          rw [lossPow_def, lossPow_def]
          exact loss_gt_loss_apply hStrict.monotone hk hlo hlt

/-- For `0 < lam0`, `1 ≤ alpha`, and `lam0 ≤ lopt`, `lossPowLow lam0 alpha lopt` bounds the
power-law reduced loss `lossPow lam0 alpha lopt` from below. -/
theorem lossPowLow_le_lossPow {lam0 lopt : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0)
    (halpha : 1 ≤ alpha) (hlopt : lam0 ≤ lopt) :
    lossPowLow lam0 alpha lopt ≤ lossPow lam0 alpha lopt := by
  obtain rfl | hlt := hlopt.eq_or_lt
  · rw [lossPowLow_self, lossPow_def, loss_eq_zero_of_eq_zero (seqPow_zero lam0 alpha).symm]
  · exact (lossPowLow_lt_lossPow_of_lt hlam0 halpha hlt).le

end Papers.arxiv_2501_10173

end
