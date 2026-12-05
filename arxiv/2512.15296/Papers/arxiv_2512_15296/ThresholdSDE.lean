module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.Model
public import Papers.arxiv_2512_15296.LinearODE
public import Papers.arxiv_2512_15296.ItoRepresentation
public import Papers.arxiv_2512_15296.ThresholdScale
public import Papers.arxiv_2512_15296.ThresholdOccupation
public import PaperLib.Probability.StochasticCalculus.ControlledSDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LipschitzSDE
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.TimeMeasure

/-!
# Strong Existence of the Threshold Feedback SDE for Subcritical Fiscal Control

This module proves strong existence of an admissible threshold feedback policy `u_opt` satisfying
`u_opt_t = -U₁` when `X_t^{u_opt, x} ≤ b` and `u_opt_t = U₂` when `X_t^{u_opt, x} > b` in the
subcritical regime `0 < α < 1` of Ceci and Semerari (`arXiv:2512.15296v1`, Section 3.2):

1. **Regularized inverse approximation (`zvonkinInvReg`, `zvonkinInvRegDrift`)**:
   decomposing `S⁻¹(z) = H(z) - (K/2) z |z|` and replacing `z |z|` by `ρ_ε(z) = z √(z² + ε²)`.
2. **Zvonkin inversion (`zvonkinInv_strongBrownianSDESolution_ae_eq`)**:
   applying Itô's formula to `F_ε(Z_t)` and passing `ε_n = 2^{-(n+1)} → 0` in `L¹(P)` using
   `ae_ne_zero_of_zvonkinSDE` and dominated convergence, then extending from `ℚ≥0` to `ℝ≥0` by
   path continuity.
3. **Threshold feedback existence (`exists_admissible_threshold_feedback`)**:
   transforming the log-debt-to-GDP equation `Y_t = (1/σ) log(X_t / b)` via `Z_t = S_K(Y_t)` and
   recovering `X_t^{u_opt, x} = b exp(σ Y_t)` and `X_t^{u_opt, x} ≤ b ↔ Z_t ≤ 0`.

## Main declarations

* `Papers.arxiv_2512_15296.zvonkinInv_strongBrownianSDESolution_ae_eq`
* `Papers.arxiv_2512_15296.exists_admissible_threshold_feedback`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Section 3.2, Proposition 3.6 / threshold feedback admissibility
    (`exists_admissible_threshold_feedback`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Regularized Zvonkin inverse `F_ε(z) = H_K(z) - (K / 2) ρ_ε(z)` -/

private def zvonkinInvReg (K ε z : ℝ) : ℝ :=
  zvonkinH K z - (K / 2) * rhoReg ε z

private def zvonkinInvRegDeriv (K ε z : ℝ) : ℝ :=
  zvonkinHDeriv K z - (K / 2) * rhoRegDeriv ε z

private def zvonkinInvRegDeriv2 (K ε z : ℝ) : ℝ :=
  zvonkinHDeriv2 K z - (K / 2) * rhoRegDeriv2 ε z

private def zvonkinInvRegDrift (a₁ a₂ ε z : ℝ) : ℝ :=
  zvonkinInvRegDeriv (a₁ - a₂) ε z * zvonkinTildeDrift a₁ a₂ z +
    (1 / 2) * zvonkinInvRegDeriv2 (a₁ - a₂) ε z * (zvonkinTildeDiff a₁ a₂ z) ^ 2

private lemma hasDerivAt_zvonkinInvReg {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (zvonkinInvReg K ε) (zvonkinInvRegDeriv K ε z) z :=
  (hasDerivAt_zvonkinH hK z).fun_sub ((hasDerivAt_rhoReg hε z).const_mul (K / 2))

private lemma hasDerivAt_zvonkinInvRegDeriv {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (zvonkinInvRegDeriv K ε) (zvonkinInvRegDeriv2 K ε z) z :=
  (hasDerivAt_zvonkinHDeriv hK z).fun_sub ((hasDerivAt_rhoRegDeriv hε z).const_mul (K / 2))

private lemma contDiff_zvonkinInvReg {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ContDiff ℝ 2 (zvonkinInvReg K ε) :=
  ContDiff.sub (contDiff_zvonkinH hK) (ContDiff.const_smul (K / 2) (contDiff_rhoReg hε))

private lemma continuous_second_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hf
  have hf1 := hf.2.2
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hf1
  exact contDiff_zero.mp hf1.2.2

private lemma continuous_zvonkinInvRegDrift {a₁ a₂ ε : ℝ} (ha : a₂ < a₁) (hε : 0 < ε) :
    Continuous (zvonkinInvRegDrift a₁ a₂ ε) := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  have hc1 : Continuous (zvonkinInvRegDeriv (a₁ - a₂) ε) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_zvonkinInvRegDeriv hK hε z).continuousAt
  have h2H : deriv (deriv (zvonkinH (a₁ - a₂))) = zvonkinHDeriv2 (a₁ - a₂) := by
    have h1 : deriv (zvonkinH (a₁ - a₂)) = zvonkinHDeriv (a₁ - a₂) := by
      ext z; exact (hasDerivAt_zvonkinH hK z).deriv
    rw [h1]; ext z; exact (hasDerivAt_zvonkinHDeriv hK z).deriv
  have h2R : deriv (deriv (rhoReg ε)) = rhoRegDeriv2 ε := by
    have h1 : deriv (rhoReg ε) = rhoRegDeriv ε := by
      ext z; exact (hasDerivAt_rhoReg hε z).deriv
    rw [h1]; ext z; exact (hasDerivAt_rhoRegDeriv hε z).deriv
  have hcH2 : Continuous (zvonkinHDeriv2 (a₁ - a₂)) := by
    rw [← h2H]; exact continuous_second_deriv_of_contDiff2 (contDiff_zvonkinH hK)
  have hcR2 : Continuous (rhoRegDeriv2 ε) := by
    rw [← h2R]; exact continuous_second_deriv_of_contDiff2 (contDiff_rhoReg hε)
  have hc2 : Continuous (zvonkinInvRegDeriv2 (a₁ - a₂) ε) :=
    hcH2.sub (continuous_const.mul hcR2)
  exact (hc1.mul (continuous_zvonkinTildeDrift ha)).add
    ((continuous_const.mul hc2).mul ((continuous_zvonkinTildeDiff ha).pow 2))

private lemma abs_zvonkinInvReg_sub_le {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (z : ℝ) :
    |zvonkinInvReg K ε z - zvonkinInv K z| ≤ (K / 2) * (ε ^ 2 / 2) := by
  have heq : zvonkinInvReg K ε z - zvonkinInv K z = -(K / 2) * (rhoReg ε z - z * |z|) := by
    rw [zvonkinInvReg, zvonkinH_def]
    ring
  rw [heq, abs_mul, abs_neg, abs_of_pos (half_pos hK)]
  exact mul_le_mul_of_nonneg_left (abs_rhoReg_sub_le hε z) (half_pos hK).le

private lemma zvonkinInvRegDeriv_mul_diff_sub_one {a₁ a₂ : ℝ} (ha : a₂ < a₁) (ε z : ℝ) :
    zvonkinInvRegDeriv (a₁ - a₂) ε z * zvonkinTildeDiff a₁ a₂ z - 1 =
      (a₁ - a₂) / 2 * (2 * |z| - rhoRegDeriv ε z) * zvonkinTildeDiff a₁ a₂ z := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  have hS_ne : zvonkinTildeDiff a₁ a₂ z ≠ 0 := by
    rw [zvonkinTildeDiff_def]
    exact (zvonkinScaleDeriv_pos hK _).ne'
  rw [zvonkinInvRegDeriv, zvonkinHDeriv_def, ← zvonkinTildeDiff_def]
  field_simp [hS_ne]
  ring

private lemma abs_zvonkinInvRegDeriv_mul_diff_sub_one_le {a₁ a₂ ε : ℝ} (ha : a₂ < a₁)
    (hε : 0 < ε) (z : ℝ) :
    |zvonkinInvRegDeriv (a₁ - a₂) ε z * zvonkinTildeDiff a₁ a₂ z - 1| ≤
      (a₁ - a₂) / 2 * ε * (1 + (a₁ - a₂)) := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  rw [zvonkinInvRegDeriv_mul_diff_sub_one ha ε z, abs_mul, abs_mul,
    abs_of_pos (half_pos hK), abs_sub_comm (2 * |z|)]
  have hσ_le : |zvonkinTildeDiff a₁ a₂ z| ≤ 1 + (a₁ - a₂) := by
    rw [zvonkinTildeDiff_def, abs_of_pos (zvonkinScaleDeriv_pos hK _)]
    exact zvonkinScaleDeriv_le hK _
  calc (a₁ - a₂) / 2 * |rhoRegDeriv ε z - 2 * (|z|)| * |zvonkinTildeDiff a₁ a₂ z|
      ≤ (a₁ - a₂) / 2 * ε * |zvonkinTildeDiff a₁ a₂ z| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_rhoRegDeriv_sub_le hε z) (half_pos hK).le)
          (abs_nonneg _)
    _ ≤ (a₁ - a₂) / 2 * ε * (1 + (a₁ - a₂)) :=
        mul_le_mul_of_nonneg_left hσ_le (by positivity)

private def zvonkinDriftBound (a₁ a₂ : ℝ) : ℝ :=
  (1 + (a₁ - a₂) / 2) *
    (|(a₁ + a₂) / 2| +
      max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)|) +
  (1 / 2) * ((a₁ - a₂) + ((a₁ - a₂) / 2) * 3) * (1 + (a₁ - a₂)) ^ 2

private lemma abs_zvonkinInvRegDrift_le {a₁ a₂ ε : ℝ} (ha : a₂ < a₁) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (z : ℝ) :
    |zvonkinInvRegDrift a₁ a₂ ε z| ≤ zvonkinDriftBound a₁ a₂ := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  set K := a₁ - a₂
  set B_b := |(a₁ + a₂) / 2| +
    max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)|
  have hd1 : |zvonkinInvRegDeriv K ε z| ≤ 1 + K / 2 := by
    have heq : zvonkinInvRegDeriv K ε z =
        1 / zvonkinScaleDeriv K (zvonkinInv K z) - (K / 2) * (rhoRegDeriv ε z - 2 * |z|) := by
      rw [zvonkinInvRegDeriv, zvonkinHDeriv_def]
      ring
    have hinv_le : |1 / zvonkinScaleDeriv K (zvonkinInv K z)| ≤ 1 := by
      rw [abs_of_pos (one_div_pos.mpr (zvonkinScaleDeriv_pos hK _))]
      exact div_le_one_of_le₀ (one_le_zvonkinScaleDeriv hK _) (zvonkinScaleDeriv_pos hK _).le
    have herr_le : |(K / 2) * (rhoRegDeriv ε z - 2 * |z|)| ≤ K / 2 := by
      rw [abs_mul, abs_of_pos (half_pos hK)]
      calc (K / 2) * |rhoRegDeriv ε z - 2 * (|z|)| ≤ (K / 2) * ε :=
            mul_le_mul_of_nonneg_left (abs_rhoRegDeriv_sub_le hε z) (half_pos hK).le
        _ ≤ (K / 2) * 1 := mul_le_mul_of_nonneg_left hε1 (half_pos hK).le
        _ = K / 2 := mul_one _
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hinv_le herr_le)
  have hd2 : |zvonkinInvRegDeriv2 K ε z| ≤ K + (K / 2) * 3 := by
    rw [zvonkinInvRegDeriv2]
    refine (abs_sub _ _).trans (add_le_add (abs_zvonkinHDeriv2_le hK z) ?_)
    rw [abs_mul, abs_of_pos (half_pos hK)]
    exact mul_le_mul_of_nonneg_left (abs_rhoRegDeriv2_le hε z) (half_pos hK).le
  have hdrift_le : |zvonkinTildeDrift a₁ a₂ z| ≤ B_b := by
    rw [zvonkinTildeDrift_def]
    exact abs_zvonkinBaseDrift_le a₁ a₂ _
  have hdiff_sq_le : (zvonkinTildeDiff a₁ a₂ z) ^ 2 ≤ (1 + K) ^ 2 := by
    rw [zvonkinTildeDiff_def]
    exact pow_le_pow_left₀ (zvonkinScaleDeriv_pos hK _).le (zvonkinScaleDeriv_le hK _) 2
  have ht1 : |zvonkinInvRegDeriv K ε z * zvonkinTildeDrift a₁ a₂ z| ≤ (1 + K / 2) * B_b := by
    rw [abs_mul]
    exact mul_le_mul hd1 hdrift_le (abs_nonneg _) (by positivity)
  have ht2 : |(1 / 2) * zvonkinInvRegDeriv2 K ε z * (zvonkinTildeDiff a₁ a₂ z) ^ 2| ≤
      (1 / 2) * (K + (K / 2) * 3) * (1 + K) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by positivity)) hdiff_sq_le
      (sq_nonneg _) (by positivity)
  rw [zvonkinInvRegDrift, zvonkinDriftBound]
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma tendsto_zvonkinInvRegDrift_of_ne_zero {a₁ a₂ z : ℝ} (ha : a₂ < a₁) (hz : z ≠ 0) :
    Tendsto (fun ε ↦ zvonkinInvRegDrift a₁ a₂ ε z) (𝓝[>] 0)
      (𝓝 (if z ≤ 0 then a₁ else a₂)) := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  set K := a₁ - a₂
  set y := zvonkinInv K z
  set S' := zvonkinScaleDeriv K y
  have hS_ne : S' ≠ 0 := (zvonkinScaleDeriv_pos hK y).ne'
  have hrho1 : Tendsto (fun ε ↦ rhoRegDeriv ε z - 2 * |z|) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (continuousWithinAt_id.tendsto) (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abs_rhoRegDeriv_sub_le hε z
  have hd1_lim : Tendsto (fun ε ↦ zvonkinInvRegDeriv K ε z) (𝓝[>] 0) (𝓝 (1 / S')) := by
    have heq : (fun ε ↦ zvonkinInvRegDeriv K ε z) =
        fun ε ↦ 1 / S' - (K / 2) * (rhoRegDeriv ε z - 2 * |z|) := by
      ext ε
      rw [zvonkinInvRegDeriv, zvonkinHDeriv_def]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub (hrho1.const_mul (K / 2))
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hy : y < 0 := (zvonkinInv_neg_iff hK z).mpr hz_neg
    have hd2_lim : Tendsto (fun ε ↦ zvonkinInvRegDeriv2 K ε z) (𝓝[>] 0)
        (𝓝 (zvonkinHDeriv2 K z - (K / 2) * (-2))) :=
      tendsto_const_nhds.sub ((tendsto_rhoRegDeriv2_neg hz_neg).const_mul (K / 2))
    have hlim : Tendsto (fun ε ↦ zvonkinInvRegDrift a₁ a₂ ε z) (𝓝[>] 0)
        (𝓝 ((1 / S') * zvonkinTildeDrift a₁ a₂ z +
          (1 / 2) * (zvonkinHDeriv2 K z - (K / 2) * (-2)) * (zvonkinTildeDiff a₁ a₂ z) ^ 2)) :=
      (hd1_lim.mul_const _).add ((hd2_lim.const_mul (1 / 2)).mul_const _)
    have hval : (1 / S') * zvonkinTildeDrift a₁ a₂ z +
        (1 / 2) * (zvonkinHDeriv2 K z - (K / 2) * (-2)) * (zvonkinTildeDiff a₁ a₂ z) ^ 2 = a₁ := by
      have hdrift_eq : zvonkinTildeDrift a₁ a₂ z = a₁ * S' + (1 / 2) * (-K * Real.exp y) := by
        rw [zvonkinTildeDrift_def]
        exact zvonkinBaseDrift_eq_neg a₁ a₂ hy
      have hH2_eq : zvonkinHDeriv2 K z = K * (Real.exp y / S' ^ 3 - 1) := by
        simp [zvonkinHDeriv2_def, hz_neg.ne, hz_neg.not_gt, y, S', K]
      have hdiff_eq : zvonkinTildeDiff a₁ a₂ z = S' := by
        rw [zvonkinTildeDiff_def]
      rw [hdrift_eq, hH2_eq, hdiff_eq]
      field_simp [hS_ne]
      ring
    rw [hval] at hlim
    simpa [hz_neg.le] using hlim
  · have hy : 0 < y := (zvonkinInv_pos_iff hK z).mpr hz_pos
    have hd2_lim : Tendsto (fun ε ↦ zvonkinInvRegDeriv2 K ε z) (𝓝[>] 0)
        (𝓝 (zvonkinHDeriv2 K z - (K / 2) * 2)) :=
      tendsto_const_nhds.sub ((tendsto_rhoRegDeriv2_pos hz_pos).const_mul (K / 2))
    have hlim : Tendsto (fun ε ↦ zvonkinInvRegDrift a₁ a₂ ε z) (𝓝[>] 0)
        (𝓝 ((1 / S') * zvonkinTildeDrift a₁ a₂ z +
          (1 / 2) * (zvonkinHDeriv2 K z - (K / 2) * 2) * (zvonkinTildeDiff a₁ a₂ z) ^ 2)) :=
      (hd1_lim.mul_const _).add ((hd2_lim.const_mul (1 / 2)).mul_const _)
    have hval : (1 / S') * zvonkinTildeDrift a₁ a₂ z +
        (1 / 2) * (zvonkinHDeriv2 K z - (K / 2) * 2) * (zvonkinTildeDiff a₁ a₂ z) ^ 2 = a₂ := by
      have hdrift_eq : zvonkinTildeDrift a₁ a₂ z = a₂ * S' + (1 / 2) * (K * Real.exp (-y)) := by
        rw [zvonkinTildeDrift_def]
        exact zvonkinBaseDrift_eq_pos a₁ a₂ hy
      have hH2_eq : zvonkinHDeriv2 K z = K * (1 - Real.exp (-y) / S' ^ 3) := by
        simp [zvonkinHDeriv2_def, hz_pos.ne', hz_pos, y, S', K]
      have hdiff_eq : zvonkinTildeDiff a₁ a₂ z = S' := by
        rw [zvonkinTildeDiff_def]
      rw [hdrift_eq, hH2_eq, hdiff_eq]
      field_simp [hS_ne]
      ring
    rw [hval] at hlim
    simpa [hz_pos.not_ge] using hlim

/-! ### 2. Zvonkin inversion via `L¹(P)` passage to the limit -/

private def epsSeq (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

private lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  dsimp [epsSeq]
  positivity

private lemma epsSeq_le_one (n : ℕ) : epsSeq n ≤ 1 := by
  dsimp [epsSeq]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma tendsto_epsSeq_nhds : Tendsto epsSeq atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private lemma tendsto_epsSeq : Tendsto epsSeq atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_epsSeq_nhds
    (.of_forall epsSeq_pos)

private lemma stronglyMeasurable_integral_Ioc_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (T : ℝ≥0) :
    StronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 T, f (Z s ω) ∂nnvolume) := by
  have hZ_meas_prod : Measurable (Function.uncurry Z) :=
    (hZ_pred.mono ℱ.predictable_le_prod).measurable
  have heq : (fun ω ↦ ∫ s in Ioc 0 T, f (Z s ω) ∂nnvolume) =
      fun ω ↦ ∫ s in Ioc (0 : ℝ) (T : ℝ), f (Z s.toNNReal ω) := by
    ext ω; exact integral_Ioc_nnvolume_eq_real (fun s ↦ f (Z s ω)) T
  rw [heq]
  exact StronglyMeasurable.integral_prod_left
    (hf_meas.comp (hZ_meas_prod.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable

private lemma abs_integral_Ioc_comp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M)
    (T : ℝ≥0) (ω : Ω) :
    |∫ s in Ioc 0 T, f (Z s ω) ∂nnvolume| ≤ M * (T : ℝ) := by
  have hm_Z : Measurable (fun s : ℝ≥0 ↦ Z s ω) :=
    (hZ_pred.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
  have hint : IntegrableOn (fun s : ℝ≥0 ↦ f (Z s ω)) (Ioc 0 T) nnvolume := by
    refine (integrableOn_const (C := M)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono' ?_ (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd (Z s ω))
    exact (hf_meas.comp hm_Z).aestronglyMeasurable
  calc |∫ s in Ioc 0 T, f (Z s ω) ∂nnvolume|
      ≤ ∫ s in Ioc 0 T, |f (Z s ω)| ∂nnvolume := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc 0 T, M ∂nnvolume :=
        setIntegral_mono_on hint.abs
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun s _ ↦ hf_bdd (Z s ω)
    _ = M * (T : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, mul_comm]

private lemma integrable_integral_Ioc_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M)
    (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioc 0 T, f (Z s ω) ∂nnvolume) P := by
  refine (integrable_const (M * (T : ℝ))).mono'
    (stronglyMeasurable_integral_Ioc_comp hZ_pred hf_meas T).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_integral_Ioc_comp_le hZ_pred hf_meas hf_bdd T ω

private lemma tendsto_itoIntegral_zvonkinInvReg_L1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a₁ a₂ : ℝ} (ha : a₂ < a₁) {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    (T : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |hW.itoIntegral
      (fun t ω' ↦ deriv (zvonkinInvReg (a₁ - a₂) (epsSeq n)) (Z t ω') *
        zvonkinTildeDiff a₁ a₂ (Z t ω')) T ω - W T ω| ∂P) atTop (𝓝 0) := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  set K := a₁ - a₂
  set C_d : ℝ := (K / 2) * (1 + K)
  set M_p : ℝ := ((timeMeasure T).prod P).real univ
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hWT_lp : MemLp (W T) 2 P :=
    (hW.memLp_itoIntegral hcW h1_bi T).ae_eq
      ((hW.itoIntegral_one_indist hcW).mono fun ω hω ↦ hω T)
  have hbound (n : ℕ) :
      ∫ ω, |hW.itoIntegral
        (fun t ω' ↦ deriv (zvonkinInvReg K (epsSeq n)) (Z t ω') *
          zvonkinTildeDiff a₁ a₂ (Z t ω')) T ω - W T ω| ∂P ≤
        ((1 + C_d ^ 2 * M_p) / 2) * epsSeq n := by
    set ε := epsSeq n
    have hε : 0 < ε := epsSeq_pos n
    have hderiv1 : deriv (zvonkinInvReg K ε) = zvonkinInvRegDeriv K ε := by
      ext z; exact (hasDerivAt_zvonkinInvReg hK hε z).deriv
    let H : ℝ≥0 → Ω → ℝ := fun t ω' ↦
      deriv (zvonkinInvReg K ε) (Z t ω') * zvonkinTildeDiff a₁ a₂ (Z t ω')
    have hH_pred : IsStronglyPredictable ℱ H := by
      have hc : Continuous (fun z ↦ deriv (zvonkinInvReg K ε) z * zvonkinTildeDiff a₁ a₂ z) := by
        rw [hderiv1]
        exact (continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_zvonkinInvRegDeriv hK hε z).continuousAt).mul
          (continuous_zvonkinTildeDiff ha)
      exact hc.stronglyMeasurable.comp_measurable hZ_pred.measurable
    have hH_sub_bdd : ∀ t ω', |(H - 1) t ω'| ≤ C_d * ε := by
      intro t ω'
      change |deriv (zvonkinInvReg K ε) (Z t ω') * zvonkinTildeDiff a₁ a₂ (Z t ω') - 1| ≤ C_d * ε
      rw [hderiv1]
      exact (abs_zvonkinInvRegDeriv_mul_diff_sub_one_le ha hε (Z t ω')).trans_eq (by
        dsimp [C_d]; ring)
    have hH_bdd : ∀ t ω', |H t ω'| ≤ 1 + C_d * ε := fun t ω' ↦ by
      have h1 : |H t ω' - 1| ≤ C_d * ε := hH_sub_bdd t ω'
      have h2 : |(1 : ℝ)| = 1 := abs_one
      linarith [abs_sub_abs_le_abs_sub (H t ω') (1 : ℝ)]
    have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_of_bdd hH_pred hH_bdd
    have hsub_bi : BrownianIntegrable ℱ P (H - 1) :=
      brownianIntegrable_of_bdd (hH_pred.sub stronglyMeasurable_const) hH_sub_bdd
    let f : Ω → ℝ := fun ω ↦ hW.itoIntegral H T ω - W T ω
    have hf_lp : MemLp f 2 P := (hW.memLp_itoIntegral hcW hH_bi T).sub hWT_lp
    have hf_int : Integrable f P := hf_lp.integrable one_le_two
    have hf_sq_int : Integrable (fun ω ↦ (f ω) ^ 2) P := hf_lp.integrable_sq
    have hsq_eq : ∫ ω, (f ω) ^ 2 ∂P = ∫ p, ((H - 1) p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
      have hae : (fun ω ↦ (f ω) ^ 2) =ᵐ[P] fun ω ↦ (hW.itoIntegral (H - 1) T ω) ^ 2 := by
        filter_upwards [hW.itoIntegral_sub_indist hcW hH_bi h1_bi,
          hW.itoIntegral_one_indist hcW] with ω hsub h1
        dsimp [f]
        rw [hsub T, Pi.sub_apply, Pi.sub_apply, h1 T]
      rw [integral_congr_ae hae, hW.integral_sq_itoIntegral hcW hsub_bi T]
    have hsq_le : ∫ ω, (f ω) ^ 2 ∂P ≤ (C_d ^ 2 * M_p) * ε ^ 2 := by
      have h_uncurry : (fun p : ℝ≥0 × Ω ↦ ((H - 1) p.1 p.2) ^ 2) =
          fun p ↦ Function.uncurry (H - 1) p ^ 2 := rfl
      have hsub_sq : Integrable (fun p : ℝ≥0 × Ω ↦ Function.uncurry (H - 1) p ^ 2)
          ((timeMeasure T).prod P) :=
        (hsub_bi.memLp_timeMeasure T).integrable_sq
      rw [hsq_eq, h_uncurry]
      calc ∫ p, Function.uncurry (H - 1) p ^ 2 ∂((timeMeasure T).prod P)
          ≤ ∫ _ : ℝ≥0 × Ω, (C_d * ε) ^ 2 ∂((timeMeasure T).prod P) := by
            refine integral_mono hsub_sq (integrable_const _) fun p ↦ ?_
            rw [Function.uncurry_apply_pair, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hH_sub_bdd p.1 p.2) 2
        _ = (C_d ^ 2 * M_p) * ε ^ 2 := by
            rw [integral_const, smul_eq_mul]
            dsimp [M_p]
            ring
    have hpt_le : ∀ ω, 2 * ε * |f ω| ≤ ε ^ 2 + (f ω) ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (ε - |f ω|), sq_abs (f ω)]
    have hint_le : 2 * ε * ∫ ω, |f ω| ∂P ≤ (1 + C_d ^ 2 * M_p) * ε ^ 2 := by
      calc 2 * ε * ∫ ω, |f ω| ∂P
          = ∫ ω, 2 * ε * |f ω| ∂P := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (ε ^ 2 + (f ω) ^ 2) ∂P :=
            integral_mono (hf_int.abs.const_mul _) ((integrable_const _).add hf_sq_int) hpt_le
        _ = ε ^ 2 + ∫ ω, (f ω) ^ 2 ∂P := by
            have hadd : ∫ ω, (ε ^ 2 + (f ω) ^ 2) ∂P =
                (∫ _ : Ω, ε ^ 2 ∂P) + ∫ ω, (f ω) ^ 2 ∂P :=
              integral_add (integrable_const _) hf_sq_int
            rw [hadd, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
        _ ≤ (1 + C_d ^ 2 * M_p) * ε ^ 2 := by linarith
    calc ∫ ω, |f ω| ∂P
        = (2 * ε * ∫ ω, |f ω| ∂P) / (2 * ε) := by field_simp [hε.ne']
      _ ≤ ((1 + C_d ^ 2 * M_p) * ε ^ 2) / (2 * ε) :=
          div_le_div_of_nonneg_right hint_le (by positivity)
      _ = ((1 + C_d ^ 2 * M_p) / 2) * ε := by field_simp [hε.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_epsSeq_nhds.const_mul ((1 + C_d ^ 2 * M_p) / 2))
    (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound

private lemma tendsto_driftIntegral_zvonkinInvReg_L1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a₁ a₂ z₀ : ℝ} (ha : a₂ < a₁)
    (hZ_sol : IsStrongBrownianSDESolution hW (fun _ ↦ z₀)
      (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
      (strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
        (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)))
    (T : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |(∫ s in Ioc 0 T,
      zvonkinInvRegDrift a₁ a₂ (epsSeq n)
        (strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
          (fun _ _ ↦ zvonkinTildeDiff a₁ a₂) s ω) ∂nnvolume) -
      (∫ s in Ioc 0 T,
        (if strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
          (fun _ _ ↦ zvonkinTildeDiff a₁ a₂) s ω ≤ 0 then a₁ else a₂) ∂nnvolume)| ∂P)
      atTop (𝓝 0) := by
  let Z := strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
    (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_strongBrownianSDESolution hW _ _ _
  have hZ_meas_prod : Measurable (Function.uncurry Z) :=
    (hZ_pred.mono ℱ.predictable_le_prod).measurable
  obtain ⟨N, hTN⟩ := exists_nat_ge T
  have hω_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ |(∫ s in Ioc 0 T,
      zvonkinInvRegDrift a₁ a₂ (epsSeq n) (Z s ω) ∂nnvolume) -
      (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)|) atTop (𝓝 0) := by
    filter_upwards [ae_ne_zero_of_zvonkinSDE hW hcW ha hZ_sol] with ω hω
    have hs_ne : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), Z s ω ≠ 0 :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hTN) le_rfl) (hω N)
    have hm_Z : Measurable (fun s ↦ Z s ω) :=
      hZ_meas_prod.comp (measurable_id.prodMk measurable_const)
    have hint_lim : Tendsto (fun n ↦ ∫ s in Ioc 0 T,
        zvonkinInvRegDrift a₁ a₂ (epsSeq n) (Z s ω) ∂nnvolume) atTop
        (𝓝 (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ zvonkinDriftBound a₁ a₂)
        (fun n ↦ ((continuous_zvonkinInvRegDrift ha (epsSeq_pos n)).measurable.comp
          hm_Z).aestronglyMeasurable)
        (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        (fun n ↦ .of_forall fun s ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        exact abs_zvonkinInvRegDrift_le ha (epsSeq_pos n) (epsSeq_le_one n) (Z s ω)
      · filter_upwards [hs_ne] with s hs
        exact (tendsto_zvonkinInvRegDrift_of_ne_zero ha hs).comp tendsto_epsSeq
    simpa [sub_self] using
      (hint_lim.sub_const (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)).abs
  have hf_lim_meas : Measurable (fun z : ℝ ↦ if z ≤ 0 then a₁ else a₂) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hf_lim_bdd : ∀ z : ℝ, |if z ≤ 0 then a₁ else a₂| ≤ max |a₁| |a₂| := fun z ↦ by
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have houter_lim : Tendsto (fun n ↦ ∫ ω, |(∫ s in Ioc 0 T,
      zvonkinInvRegDrift a₁ a₂ (epsSeq n) (Z s ω) ∂nnvolume) -
      (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)| ∂P) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (zvonkinDriftBound a₁ a₂ + max |a₁| |a₂|) * (T : ℝ))
      (fun n ↦ ((stronglyMeasurable_integral_Ioc_comp hZ_pred
        (continuous_zvonkinInvRegDrift ha (epsSeq_pos n)).measurable T).sub
        (stronglyMeasurable_integral_Ioc_comp hZ_pred hf_lim_meas T)).norm.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) hω_lim
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_integral_Ioc_comp_le hZ_pred
      (continuous_zvonkinInvRegDrift ha (epsSeq_pos n)).measurable
      (abs_zvonkinInvRegDrift_le ha (epsSeq_pos n) (epsSeq_le_one n)) T ω
    have h2 := abs_integral_Ioc_comp_le hZ_pred hf_lim_meas hf_lim_bdd T ω
    calc |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ (epsSeq n) (Z s ω) ∂nnvolume) -
          (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)|
        ≤ |∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ (epsSeq n) (Z s ω) ∂nnvolume| +
          |∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume| := abs_sub _ _
      _ ≤ zvonkinDriftBound a₁ a₂ * (T : ℝ) + max |a₁| |a₂| * (T : ℝ) := add_le_add h1 h2
      _ = (zvonkinDriftBound a₁ a₂ + max |a₁| |a₂|) * (T : ℝ) := by ring
  simpa using houter_lim

private lemma zvonkinInv_strongBrownianSDESolution_ae_eq_at {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a₁ a₂ y₀ : ℝ) (ha : a₂ < a₁) (T : ℝ≥0) :
    let K := a₁ - a₂
    let z₀ := zvonkinScale K y₀
    let Z := strongBrownianSDESolution hW (fun _ ↦ z₀)
      (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
    ∀ᵐ ω ∂P, zvonkinInv K (Z T ω) =
      y₀ + (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) + W T ω := by
  intro K z₀ Z
  have hK : 0 < K := sub_pos.mpr ha
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_strongBrownianSDESolution hW _ _ _
  have hZ_sol : IsStrongBrownianSDESolution hW (fun _ ↦ z₀)
      (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂) Z :=
    isStrongBrownianSDESolution_strongBrownianSDESolution hW hcW stronglyMeasurable_const
      (memLp_const z₀) (isLipschitzBrownianSDECoeff_zvonkin ℱ ha)
  have hZ_ito : IsItoProcess ℱ W P Z (fun t ω ↦ zvonkinTildeDrift a₁ a₂ (Z t ω))
      (fun t ω ↦ zvonkinTildeDiff a₁ a₂ (Z t ω)) :=
    hZ_sol.isBrownianItoProcess.isItoProcess hcW hZ_pred
  let L : Ω → ℝ := fun ω ↦ zvonkinInv K (Z T ω)
  let R : Ω → ℝ := fun ω ↦
    y₀ + (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) + W T ω
  have hZ_meas_prod : Measurable (Function.uncurry Z) :=
    (hZ_pred.mono ℱ.predictable_le_prod).measurable
  have hf_lim_meas : Measurable (fun z : ℝ ↦ if z ≤ 0 then a₁ else a₂) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hf_lim_bdd : ∀ z : ℝ, |if z ≤ 0 then a₁ else a₂| ≤ max |a₁| |a₂| := fun z ↦ by
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hlim_int : Integrable
      (fun ω ↦ ∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) P :=
    integrable_integral_Ioc_comp hZ_pred hf_lim_meas hf_lim_bdd T
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hWT_int : Integrable (W T) P :=
    ((hW.memLp_itoIntegral hcW h1_bi T).ae_eq
      ((hW.itoIntegral_one_indist hcW).mono fun ω hω ↦ hω T)).integrable one_le_two
  have hL_int : Integrable L P := by
    have hZT_int : Integrable (fun ω ↦ |Z T ω|) P :=
      ((hZ_sol.memLp hcW T).integrable one_le_two).abs
    refine hZT_int.mono' ?_ (.of_forall fun ω ↦ ?_)
    · exact ((continuous_zvonkinInv hK).measurable.comp
        (hZ_meas_prod.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      simpa [zvonkinInv_zero hK] using abs_zvonkinInv_sub_le hK (Z T ω) 0
  have hR_int : Integrable R P := ((integrable_const y₀).add hlim_int).add hWT_int
  have hdiff_int : Integrable (fun ω ↦ |L ω - R ω|) P := (hL_int.sub hR_int).abs
  let err_drift : ℕ → ℝ := fun n ↦ ∫ ω, |(∫ s in Ioc 0 T,
    zvonkinInvRegDrift a₁ a₂ (epsSeq n) (Z s ω) ∂nnvolume) -
    (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)| ∂P
  let err_ito : ℕ → ℝ := fun n ↦ ∫ ω, |hW.itoIntegral
    (fun t ω' ↦ deriv (zvonkinInvReg K (epsSeq n)) (Z t ω') *
      zvonkinTildeDiff a₁ a₂ (Z t ω')) T ω - W T ω| ∂P
  have hbound (n : ℕ) :
      ∫ ω, |L ω - R ω| ∂P ≤ (K / 2) * epsSeq n ^ 2 + err_drift n + err_ito n := by
    set ε := epsSeq n
    have hε : 0 < ε := epsSeq_pos n
    have hcomp := hZ_ito.comp_contDiff (contDiff_zvonkinInvReg hK hε)
    have hderiv1 : deriv (zvonkinInvReg K ε) = zvonkinInvRegDeriv K ε := by
      ext z; exact (hasDerivAt_zvonkinInvReg hK hε z).deriv
    have hderiv2 : deriv (deriv (zvonkinInvReg K ε)) = zvonkinInvRegDeriv2 K ε := by
      rw [hderiv1]; ext z; exact (hasDerivAt_zvonkinInvRegDeriv hK hε z).deriv
    let diff_F : ℝ≥0 → Ω → ℝ := fun t ω ↦
      deriv (zvonkinInvReg K ε) (Z t ω) * zvonkinTildeDiff a₁ a₂ (Z t ω)
    have hdiff_bi : BrownianIntegrable ℱ P diff_F := by
      refine brownianIntegrable_of_bdd hcomp.locallyBrownianIntegrable_diff.isStronglyPredictable
        (C := 1 + (K / 2) * ε * (1 + K)) fun t ω ↦ ?_
      dsimp [diff_F]
      rw [hderiv1]
      have h1 : |zvonkinInvRegDeriv K ε (Z t ω) * zvonkinTildeDiff a₁ a₂ (Z t ω) - 1| ≤
          (K / 2) * ε * (1 + K) :=
        abs_zvonkinInvRegDeriv_mul_diff_sub_one_le ha hε (Z t ω)
      have h2 : |(1 : ℝ)| = 1 := abs_one
      linarith [abs_sub_abs_le_abs_sub
        (zvonkinInvRegDeriv K ε (Z t ω) * zvonkinTildeDiff a₁ a₂ (Z t ω)) (1 : ℝ)]
    have h_ae_bound : ∀ᵐ ω ∂P,
        |L ω - R ω| ≤
          (K / 2) * ε ^ 2 +
            |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
              (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)| +
            |hW.itoIntegral diff_F T ω - W T ω| := by
      filter_upwards [hcomp.eq_indist, hZ_sol.zero_ae_eq hcW,
        hW.localItoIntegral_eq_itoIntegral_indist hcW hdiff_bi] with ω hcompω hZ0 hloc
      have hcompT := hcompω T
      have hlocT : hW.localItoIntegral diff_F T ω = hW.itoIntegral diff_F T ω := hloc T
      have hZ0' : Z 0 ω = z₀ := hZ0
      have hdrift_eq : (fun s : ℝ≥0 ↦
          deriv (zvonkinInvReg K ε) (Z s ω) * zvonkinTildeDrift a₁ a₂ (Z s ω) +
          (1 / 2 : ℝ) * deriv (deriv (zvonkinInvReg K ε)) (Z s ω) *
            (zvonkinTildeDiff a₁ a₂ (Z s ω)) ^ 2) =
          fun s : ℝ≥0 ↦ zvonkinInvRegDrift a₁ a₂ ε (Z s ω) := by
        ext s; rw [hderiv2, hderiv1]; rfl
      rw [hlocT, hZ0', hdrift_eq] at hcompT
      have hy0_eq : zvonkinInv K z₀ = y₀ := zvonkinInv_zvonkinScale hK y₀
      set u₁ := zvonkinInv K (Z T ω) - zvonkinInvReg K ε (Z T ω)
      set u₂ := zvonkinInvReg K ε z₀ - y₀
      set u₃ := (∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
        (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)
      set u₄ := hW.itoIntegral diff_F T ω - W T ω
      have hsplit : L ω - R ω = u₁ + u₂ + u₃ + u₄ := by
        dsimp [L, R, u₁, u₂, u₃, u₄]; rw [hcompT]; ring
      have h1 : |u₁| ≤ (K / 2) * (ε ^ 2 / 2) := by
        rw [abs_sub_comm]; exact abs_zvonkinInvReg_sub_le hK hε (Z T ω)
      have h2 : |u₂| ≤ (K / 2) * (ε ^ 2 / 2) := by
        dsimp [u₂]; rw [← hy0_eq]; exact abs_zvonkinInvReg_sub_le hK hε z₀
      rw [hsplit]
      calc |u₁ + u₂ + u₃ + u₄|
          ≤ |u₁ + u₂ + u₃| + |u₄| := abs_add_le _ _
        _ ≤ (|u₁ + u₂| + |u₃|) + |u₄| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|u₁| + |u₂|) + |u₃|) + |u₄| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ ((K / 2) * (ε ^ 2 / 2) + (K / 2) * (ε ^ 2 / 2) + |u₃|) + |u₄| := by linarith
        _ = (K / 2) * ε ^ 2 + |u₃| + |u₄| := by ring
    have hint_drift : Integrable (fun ω ↦
        |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
          (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)|) P :=
      ((integrable_integral_Ioc_comp hZ_pred
        (continuous_zvonkinInvRegDrift ha hε).measurable
        (abs_zvonkinInvRegDrift_le ha hε (epsSeq_le_one n)) T).sub hlim_int).abs
    have hint_ito : Integrable (fun ω ↦ |hW.itoIntegral diff_F T ω - W T ω|) P :=
      ((hW.memLp_itoIntegral hcW hdiff_bi T).integrable one_le_two |>.sub hWT_int).abs
    have hrhs_int : Integrable (fun ω ↦
        (K / 2) * ε ^ 2 +
          |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
            (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)| +
          |hW.itoIntegral diff_F T ω - W T ω|) P :=
      ((integrable_const _).add hint_drift).add hint_ito
    have hint_mono := integral_mono_ae hdiff_int hrhs_int h_ae_bound
    have hi_c : ∫ _ : Ω, (K / 2) * ε ^ 2 ∂P = (K / 2) * ε ^ 2 := by
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hi_add1 : ∫ ω, ((K / 2) * ε ^ 2 +
          |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
            (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)| +
          |hW.itoIntegral diff_F T ω - W T ω|) ∂P =
        (∫ ω, ((K / 2) * ε ^ 2 +
          |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
            (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)|) ∂P) +
        err_ito n :=
      integral_add ((integrable_const _).add hint_drift) hint_ito
    have hi_add2 : ∫ ω, ((K / 2) * ε ^ 2 +
          |(∫ s in Ioc 0 T, zvonkinInvRegDrift a₁ a₂ ε (Z s ω) ∂nnvolume) -
            (∫ s in Ioc 0 T, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume)|) ∂P =
        (∫ _ : Ω, (K / 2) * ε ^ 2 ∂P) + err_drift n :=
      integral_add (integrable_const _) hint_drift
    rw [hi_add1, hi_add2, hi_c] at hint_mono
    exact hint_mono
  have hlim_rhs : Tendsto (fun n ↦ (K / 2) * epsSeq n ^ 2 + err_drift n + err_ito n)
      atTop (𝓝 0) := by
    have hq : Tendsto (fun n ↦ (K / 2) * epsSeq n ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_epsSeq_nhds.pow 2).const_mul (K / 2)
    simpa using (hq.add (tendsto_driftIntegral_zvonkinInvReg_L1 hW hcW ha hZ_sol T)).add
      (tendsto_itoIntegral_zvonkinInvReg_L1 hW hcW ha hZ_pred T)
  have hint_zero : ∫ ω, |L ω - R ω| ∂P = 0 :=
    le_antisymm (ge_of_tendsto hlim_rhs (.of_forall hbound)) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 : ∀ᵐ ω ∂P, |L ω - R ω| = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _) hdiff_int).mp hint_zero
  filter_upwards [hae0] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp hω)

/-- **Zvonkin inversion theorem**: for `a₂ < a₁`, `K = a₁ - a₂`, and `z₀ = S_K(y₀)`, the strong
solution `Z` of the Zvonkin-transformed Lipschitz SDE satisfies
`S_K⁻¹(Z_t) = y₀ + ∫_0^t (a₁ 1_{Z_s ≤ 0} + a₂ 1_{Z_s > 0}) ds + W_t` for all `t : ℝ≥0`
almost surely. -/
theorem zvonkinInv_strongBrownianSDESolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a₁ a₂ y₀ : ℝ) (ha : a₂ < a₁) :
    let K := a₁ - a₂
    let z₀ := zvonkinScale K y₀
    let Z := strongBrownianSDESolution hW (fun _ ↦ z₀)
      (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, zvonkinInv K (Z t ω) =
      y₀ + (∫ s in Ioc 0 t, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) + W t ω := by
  intro K z₀ Z
  have hK : 0 < K := sub_pos.mpr ha
  have hZ_sol : IsStrongBrownianSDESolution hW (fun _ ↦ z₀)
      (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂) Z :=
    isStrongBrownianSDESolution_strongBrownianSDESolution hW hcW stronglyMeasurable_const
      (memLp_const z₀) (isLipschitzBrownianSDECoeff_zvonkin ℱ ha)
  have hq : ∀ᵐ ω ∂P, ∀ n m : ℕ,
      zvonkinInv K (Z ((n : ℝ≥0) / ((m : ℝ≥0) + 1)) ω) =
        y₀ + (∫ s in Ioc 0 ((n : ℝ≥0) / ((m : ℝ≥0) + 1)),
          (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) +
          W ((n : ℝ≥0) / ((m : ℝ≥0) + 1)) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      zvonkinInv_strongBrownianSDESolution_ae_eq_at hW hcW a₁ a₂ y₀ ha
        ((n : ℝ≥0) / ((m : ℝ≥0) + 1))
  filter_upwards [hq, hZ_sol.ae_continuous, hcW] with ω hωq hcZ hcWω
  have hcL : Continuous (fun t : ℝ≥0 ↦ zvonkinInv K (Z t ω)) :=
    (continuous_zvonkinInv hK).comp hcZ
  have hint_forall : ∀ T : ℝ≥0,
      IntegrableOn (fun s : ℝ≥0 ↦ if Z s ω ≤ 0 then a₁ else a₂) (Ioc 0 T) nnvolume := by
    intro T
    have hpt : ∀ s, |if Z s ω ≤ 0 then a₁ else a₂| ≤ max |a₁| |a₂| := fun s ↦ by
      split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    refine (integrableOn_const (C := max |a₁| |a₂|)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono' ?_ (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]; exact hpt s)
    exact ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
      hcZ.measurable).aestronglyMeasurable
  have hcR : Continuous (fun t : ℝ≥0 ↦
      y₀ + (∫ s in Ioc 0 t, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) + W t ω) :=
    (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hint_forall)).add hcWω
  intro t
  by_contra ht
  have hs_closed : IsClosed {s : ℝ≥0 | zvonkinInv K (Z s ω) =
      y₀ + (∫ u in Ioc 0 s, (if Z u ω ≤ 0 then a₁ else a₂) ∂nnvolume) + W s ω} :=
    isClosed_eq hcL hcR
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs_closed.isOpen_compl t ht
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set x : ℝ := (t : ℝ) * ((m : ℝ) + 1)
  set n : ℕ := Nat.floor x + 1
  have hn1 : x < (n : ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one x
  have hn2 : (n : ℝ) ≤ x + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le (mul_nonneg t.coe_nonneg hm_pos.le)]
  let r : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
  have hr_coe : (r : ℝ) = (n : ℝ) / ((m : ℝ) + 1) := by simp [r]
  have htr : (t : ℝ) < (r : ℝ) := by rw [hr_coe, lt_div_iff₀ hm_pos]; exact hn1
  have hrt : (r : ℝ) - (t : ℝ) < δ := by
    rw [hr_coe]
    have hle : (n : ℝ) / ((m : ℝ) + 1) ≤ (t : ℝ) + 1 / ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hm_pos]
      calc (n : ℝ) ≤ x + 1 := hn2
        _ = ((t : ℝ) + 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) := by
            dsimp [x]; field_simp [hm_pos.ne']
    linarith
  have hdist : dist r t < δ := by
    change |(r : ℝ) - (t : ℝ)| < δ; rw [abs_of_pos (sub_pos.mpr htr)]; exact hrt
  exact hball hdist (hωq n m)

/-- **Strong existence of the threshold feedback policy**: in the subcritical regime `α < 1` with
`σ > 0`, `-U₁ < U₂`, `b > 0`, and `x > 0`, there exists an admissible fiscal policy
`u_opt ∈ 𝒰` satisfying `u_opt_t = -U₁` when `X_t^{u_opt, x} ≤ b` and `u_opt_t = U₂` when
`X_t^{u_opt, x} > b` for all `t ≥ 0` almost surely. -/
theorem exists_admissible_threshold_feedback {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (r g₀ σ U₁ U₂ α b x : ℝ) (hσ : 0 < σ) (hU : -U₁ < U₂) (hα : α < 1)
    (hb : 0 < b) (hx : 0 < x) :
    ∃ u_opt : ℝ≥0 → Ω → ℝ, IsAdmissiblePolicy ℱ U₁ U₂ u_opt ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        u_opt t ω =
          if debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω ≤ b then -U₁ else U₂ := by
  have _ := hWp
  let a₁ : ℝ := (r - g₀ + (1 - α) * U₁ - (1 / 2) * σ ^ 2) / σ
  let a₂ : ℝ := (r - g₀ - (1 - α) * U₂ - (1 / 2) * σ ^ 2) / σ
  have ha : a₂ < a₁ := by
    rw [← sub_pos, show a₁ - a₂ = (1 - α) * (U₁ + U₂) / σ by dsimp [a₁, a₂]; ring]
    exact div_pos (mul_pos (sub_pos.mpr hα) (by linarith)) hσ
  let K : ℝ := a₁ - a₂
  have hK : 0 < K := sub_pos.mpr ha
  let y₀ : ℝ := (1 / σ) * Real.log (x / b)
  let z₀ : ℝ := zvonkinScale K y₀
  let Z : ℝ≥0 → Ω → ℝ := strongBrownianSDESolution hW (fun _ ↦ z₀)
    (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
  let u_opt : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Z t ω ≤ 0 then -U₁ else U₂
  refine ⟨u_opt, ⟨?_, ?_⟩, ?_⟩
  · exact (Measurable.ite measurableSet_Iic measurable_const
      measurable_const).stronglyMeasurable.comp_measurable
      (isStronglyPredictable_strongBrownianSDESolution hW _ _ _).measurable
  · intro t ω; dsimp [u_opt]; split_ifs; exacts [⟨le_rfl, hU.le⟩, ⟨hU.le, le_rfl⟩]
  · have hZ_pred : IsStronglyPredictable ℱ Z :=
      isStronglyPredictable_strongBrownianSDESolution hW _ _ _
    have hZ_meas_prod : Measurable (Function.uncurry Z) :=
      (hZ_pred.mono ℱ.predictable_le_prod).measurable
    filter_upwards [zvonkinInv_strongBrownianSDESolution_ae_eq hW hcW a₁ a₂ y₀ ha] with ω hω t
    have hm_Z : Measurable (fun s : ℝ≥0 ↦ Z s ω) :=
      hZ_meas_prod.comp (measurable_id.prodMk measurable_const)
    have h_drift_eq : ∀ s : ℝ≥0,
        r - linearGdpGrowth g₀ α (u_opt s ω) - u_opt s ω =
          σ * (if Z s ω ≤ 0 then a₁ else a₂) + (1 / 2) * σ ^ 2 := by
      intro s; dsimp [u_opt]; split_ifs
      · dsimp [a₁]; field_simp [hσ.ne']; ring
      · dsimp [a₂]; field_simp [hσ.ne']; ring
    have hint_if : IntegrableOn (fun s : ℝ ↦ if Z s.toNNReal ω ≤ 0 then a₁ else a₂)
        (Ioc (0 : ℝ) (t : ℝ)) volume := by
      have hpt : ∀ s : ℝ, |if Z s.toNNReal ω ≤ 0 then a₁ else a₂| ≤ max |a₁| |a₂| := fun s ↦ by
        split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      refine (integrableOn_const (C := max |a₁| |a₂|) (by simp)).mono' ?_ (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact hpt s)
      exact ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
        (hm_Z.comp measurable_real_toNNReal)).aestronglyMeasurable
    have hint_real :
        (∫ s in Ioc (0 : ℝ) (t : ℝ),
          (r - linearGdpGrowth g₀ α (u_opt s.toNNReal ω) - u_opt s.toNNReal ω)) =
        σ * (∫ s in Ioc 0 t, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) +
          (1 / 2) * σ ^ 2 * (t : ℝ) := by
      have hcongr :
          (∫ s in Ioc (0 : ℝ) (t : ℝ),
            (r - linearGdpGrowth g₀ α (u_opt s.toNNReal ω) - u_opt s.toNNReal ω)) =
          ∫ s in Ioc (0 : ℝ) (t : ℝ),
            (σ * (if Z s.toNNReal ω ≤ 0 then a₁ else a₂) + (1 / 2) * σ ^ 2) :=
        integral_congr_ae (.of_forall fun s ↦ h_drift_eq s.toNNReal)
      have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2) * σ ^ 2) (Ioc (0 : ℝ) (t : ℝ)) volume :=
        integrableOn_const (by simp)
      have hadd :
          (∫ s in Ioc (0 : ℝ) (t : ℝ),
            (σ * (if Z s.toNNReal ω ≤ 0 then a₁ else a₂) + (1 / 2) * σ ^ 2)) =
          (∫ s in Ioc (0 : ℝ) (t : ℝ), σ * (if Z s.toNNReal ω ≤ 0 then a₁ else a₂)) +
            ∫ _ in Ioc (0 : ℝ) (t : ℝ), (1 / 2) * σ ^ 2 :=
        integral_add (hint_if.const_mul σ) hc_int
      rw [hcongr, hadd, integral_const_mul,
        ← integral_Ioc_nnvolume_eq_real (fun s ↦ if Z s ω ≤ 0 then a₁ else a₂) t,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg]
      ring
    have hdebt_eq :
        debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω =
          b * Real.exp (σ * zvonkinInv K (Z t ω)) := by
      rw [debtRatio_apply, hint_real]
      have hexp_arg :
          σ * (∫ s in Ioc 0 t, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) +
            (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) + σ * W t ω =
          σ * zvonkinInv K (Z t ω) - Real.log (x / b) := by
        have hy0 : σ * y₀ = Real.log (x / b) := by dsimp [y₀]; field_simp [hσ.ne']
        calc σ * (∫ s in Ioc 0 t, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) +
              (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) + σ * W t ω
            = σ * ((∫ s in Ioc 0 t, (if Z s ω ≤ 0 then a₁ else a₂) ∂nnvolume) + W t ω) := by
              ring
          _ = σ * (zvonkinInv K (Z t ω) - y₀) := by rw [hω t]; ring
          _ = σ * zvonkinInv K (Z t ω) - Real.log (x / b) := by rw [← hy0]; ring
      rw [hexp_arg, Real.exp_sub, Real.exp_log (div_pos hx hb)]
      field_simp [hx.ne', hb.ne']
    have hle_iff :
        debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω ≤ b ↔ Z t ω ≤ 0 := by
      rw [hdebt_eq, mul_le_iff_le_one_right hb, Real.exp_le_one_iff,
        ← zvonkinInv_nonpos_iff hK (Z t ω)]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hσ,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos hσ.le h⟩
    by_cases h1 : debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω ≤ b
    · have hZ : Z t ω ≤ 0 := hle_iff.mp h1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hZ h)
    · have hZ : ¬(Z t ω ≤ 0) := mt hle_iff.mpr h1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hZ)

end Papers.arxiv_2512_15296
