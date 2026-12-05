module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Bhattacharya, Pinki Pradhan, "Improved
   Sublinear-time Moment Estimation using Weighted Sampling", arXiv:2502.15333,
   https://arxiv.org/abs/2502.15333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15333.Prelims

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment Estimation Upper Bounds using Proportional Sampling

Formalizes Algorithm 1 and all upper-bound theorems of `arXiv:2502.15333`:

* **Claim 3.1 (`claim:prob`, `main.tex:242`)**: probability approximation bounds conditioned on `E`.
* **Equation (1) (`eqn:upper-sample`, `main.tex:247-253`)**: second moment bound for `X_j`.
* **Claim 3.2 (`main.tex:260`)**: normalized variance bound for `t > 1`.
* **Algorithm 1 (`alg:estmoments`, `main.tex:221-238`)**, **Theorem 1.1 / Theorem 3.1**
  (`main.tex:148, 219`), and the `t ≥ 2` corollary (`main.tex:150`).
* **Theorem 1.5 / Theorem 6.1 (`thm:char-upper`, `main.tex:187, 358`)**: moment-density upper
  bound `O((√n / ε + ρ / ε²) · ln (1 / δ))`.
* **Theorem 1.3 / Theorem 7.1 (`main.tex:156, 425, 427`)**: sublinear `(ε, 1/3)` and `(ε, δ)`
  upper bounds for `1/2 < t < 1`.

## Main definitions

* `Papers.arxiv_2502_15333.sampleEstVal`: single-sample statistic `w(a)^t / p̃` (`main.tex:231`).
* `Papers.arxiv_2502_15333.momentBatch`: average of `l` proportional-sample statistics.
* `Papers.arxiv_2502_15333.momentEstimatorAlg`: Algorithm 1 (`MomentEstimator`, `main.tex:221`).

## Main results

* `Papers.arxiv_2502_15333.claim_prob`: Claim 3.1 (`main.tex:242`).
* `Papers.arxiv_2502_15333.eqn_upper_sample`: Equation (1) (`main.tex:247-253`).
* `Papers.arxiv_2502_15333.claim_variance_bound`: Claim 3.2 (`main.tex:260`).
* `Papers.arxiv_2502_15333.theorem_upper_t_gt_one`, `theorem_upper_t_gt_one_log_inv`,
  `theorem_upper_t_ge_two`: Theorems 1.1 & 3.1 (`main.tex:148, 150, 219`).
* `Papers.arxiv_2502_15333.theorem_char_upper`, `theorem_char_upper_log_inv`:
  Theorems 1.5 & 6.1 (`main.tex:187, 358`).
* `Papers.arxiv_2502_15333.theorem_upper_half_to_one_const`, `theorem_upper_half_to_one`,
  `theorem_upper_half_to_one_log_inv`: Theorems 1.3 & 7.1 (`main.tex:156, 425, 427`).
-/

public section

namespace Papers.arxiv_2502_15333

open Cslib Finset
open scoped ENNReal

/-! ### Claim 3.1, Equation (1), and Claim 3.2 (`main.tex:242-273`) -/

/-- **Claim 3.1 (`claim:prob`, `main.tex:242`)**: conditioned on the event
`E : (1 - ε₁) * W ≤ W̃ ≤ (1 + ε₁) * W`, the estimated probability `p̃_j = w_j / W̃` satisfies
`p_j / (1 + ε₁) ≤ p̃_j ≤ p_j / (1 - ε₁)` for every `j : Fin n`. -/
theorem claim_prob {n : ℕ} {w : Fin n → ℝ} {ε₁ wTilde : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1)
    (hE : wTilde ∈ approxEvent (totalWeight w) ε₁) (j : Fin n) :
    let p_j : ℝ := w j / totalWeight w
    let p_tilde_j : ℝ := w j / wTilde
    p_j / (1 + ε₁) ≤ p_tilde_j ∧ p_tilde_j ≤ p_j / (1 - ε₁) := by
  intro p_j p_tilde_j
  have hE' : (1 - ε₁) * totalWeight w ≤ wTilde ∧ wTilde ≤ (1 + ε₁) * totalWeight w := by
    have h := mem_approxEvent_iff_abs_sub_le.mp hE
    rw [abs_le] at h
    constructor <;> linarith
  have hwT_pos : 0 < wTilde := by nlinarith
  have h1m : 0 < 1 - ε₁ := by linarith
  have h1p : 0 < 1 + ε₁ := by linarith
  constructor
  · dsimp only [p_j, p_tilde_j]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hw j) hwT_pos (by linarith)
  · dsimp only [p_j, p_tilde_j]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hw j) (by positivity) (by linarith)

/-- Single-sample moment statistic `X_j = w(a_j)^t / p̃_j` where `p̃_j = w(a_j) / W̃`
(`Algorithm 1`, `main.tex:230-231`), guarded to `0` on zero weights. -/
noncomputable def sampleEstVal {n : ℕ} (t wTilde : ℝ) (sample : Fin n × ℝ) : ℝ :=
  if 0 < sample.2 then (sample.2) ^ t / (sample.2 / wTilde) else 0

/-- Zero-weight guard: `sampleEstVal t wTilde (a, 0) = 0`. -/
theorem sampleEstVal_zero {n : ℕ} (t wTilde : ℝ) (a : Fin n) :
    sampleEstVal t wTilde (a, 0) = 0 := by
  rw [sampleEstVal]
  simp

/-- Simplification `w^t / (w / W̃) = W̃ * w^(t - 1)` for positive weights. -/
theorem sampleEstVal_eq_mul {n : ℕ} {t wTilde : ℝ} {sample : Fin n × ℝ}
    (hpos : 0 < sample.2) :
    sampleEstVal t wTilde sample = wTilde * (sample.2) ^ (t - 1) := by
  rw [sampleEstVal]
  simp only [hpos, ↓reduceIte]
  rw [div_div_eq_mul_div, mul_comm, Real.rpow_sub hpos, Real.rpow_one]
  ring

/-- Expectation identity for a single proportional sample:
`E[X_j] = (W̃ / W) * S_t` (`main.tex:245`). -/
theorem sampleEstVal_expect {n : ℕ} {w : Fin n → ℝ} {t wTilde : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 0 < t) :
    ∑ a : Fin n, (propSamplePMF w hw hW a).toReal * sampleEstVal t wTilde (a, w a) =
      (wTilde / totalWeight w) * moment w t := by
  rw [moment_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [propSamplePMF_apply_toReal]
  rcases (hw a).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow ht.ne', sampleEstVal]
    simp
  · rw [sampleEstVal_eq_mul hpos]
    have hpow : w a * (w a) ^ (t - 1) = (w a) ^ t := by
      rw [mul_comm, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
    calc w a / totalWeight w * (wTilde * (w a) ^ (t - 1))
        = (wTilde / totalWeight w) * (w a * (w a) ^ (t - 1)) := by ring
      _ = wTilde / totalWeight w * (w a) ^ t := by rw [hpow]

/-- Second moment identity for a single proportional sample:
`E[X_j^2] = (W̃^2 / W) * S_{2t - 1}` for `t > 1/2`. -/
theorem sampleEstVal_second_moment {n : ℕ} {w : Fin n → ℝ} {t wTilde : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 / 2 < t) :
    ∑ a : Fin n, (propSamplePMF w hw hW a).toReal * (sampleEstVal t wTilde (a, w a)) ^ 2 =
      (wTilde ^ 2 / totalWeight w) * moment w (2 * t - 1) := by
  have h2t : 0 < 2 * t - 1 := by linarith
  rw [moment_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [propSamplePMF_apply_toReal]
  rcases (hw a).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow h2t.ne', sampleEstVal]
    simp
  · rw [sampleEstVal_eq_mul hpos]
    have hpow : w a * ((w a) ^ (t - 1)) ^ 2 = (w a) ^ (2 * t - 1) := by
      rw [← Real.rpow_natCast ((w a) ^ (t - 1)) 2, ← Real.rpow_mul hpos.le, Nat.cast_ofNat,
        mul_comm, ← Real.rpow_add_one hpos.ne']
      congr 1
      ring
    calc w a / totalWeight w * (wTilde * (w a) ^ (t - 1)) ^ 2
        = (wTilde ^ 2 / totalWeight w) * (w a * ((w a) ^ (t - 1)) ^ 2) := by ring
      _ = wTilde ^ 2 / totalWeight w * (w a) ^ (2 * t - 1) := by rw [hpow]

/-- **Equation (1) (`eqn:upper-sample`, `main.tex:247-253`)**: conditioned on `E`,
`E[X_j^2] ≤ (1 + ε₁)^2 * W * ∑ a, w(a)^(2t - 1)`. -/
theorem eqn_upper_sample {n : ℕ} {w : Fin n → ℝ} {t ε₁ wTilde : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 / 2 < t)
    (hε1 : ε₁ < 1) (hE : wTilde ∈ approxEvent (totalWeight w) ε₁) :
    ∑ a : Fin n, (propSamplePMF w hw hW a).toReal * (sampleEstVal t wTilde (a, w a)) ^ 2 ≤
      (1 + ε₁) ^ 2 * totalWeight w * moment w (2 * t - 1) := by
  rw [sampleEstVal_second_moment hw hW ht]
  have hE' : (1 - ε₁) * totalWeight w ≤ wTilde ∧ wTilde ≤ (1 + ε₁) * totalWeight w := by
    have h := mem_approxEvent_iff_abs_sub_le.mp hE
    rw [abs_le] at h
    constructor <;> linarith
  have hwT0 : 0 ≤ wTilde := by nlinarith
  have hsq : wTilde ^ 2 ≤ ((1 + ε₁) * totalWeight w) ^ 2 :=
    sq_le_sq' (by linarith) hE'.2
  have hdiv : wTilde ^ 2 / totalWeight w ≤ (1 + ε₁) ^ 2 * totalWeight w := by
    rw [div_le_iff₀ hW]
    calc wTilde ^ 2 ≤ ((1 + ε₁) * totalWeight w) ^ 2 := hsq
      _ = (1 + ε₁) ^ 2 * totalWeight w * totalWeight w := by ring
  exact mul_le_mul_of_nonneg_right hdiv (moment_nonneg hw _)

/-- **Claim 3.2 (`main.tex:260`)**: for `t > 1`, `l ≥ 1`, `0 < ε₁ < ε`, `ε₁ < 1`, and `W̃ ∈ E`,
the normalized variance of the batch mean `X = (1 / l) * ∑_{j=1}^l X_j` satisfies
`Var[X] / ((ε - ε₁)^2 * S_t^2) ≤ ((1 + ε₁)^2 / (l * (ε - ε₁)^2)) * n^(1 - 1/t)`. -/
theorem claim_variance_bound {n l : ℕ} {w : Fin n → ℝ} {t ε ε₁ wTilde : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t) (hl : 0 < l)
    (hε1 : ε₁ < 1) (hεlt : ε₁ < ε)
    (hE : wTilde ∈ approxEvent (totalWeight w) ε₁) :
    let μ := propSamplePMF w hw hW
    let f : Fin n → ℝ := fun a => sampleEstVal t wTilde (a, w a)
    let m : ℝ := ∑ a : Fin n, (μ a).toReal * f a
    let varX : ℝ := ∑ x : Fin l → Fin n,
      (Probability.PMF.iid μ l x).toReal * ((∑ i : Fin l, f (x i)) / (l : ℝ) - m) ^ 2
    varX / ((ε - ε₁) ^ 2 * (moment w t) ^ 2) ≤
      (1 + ε₁) ^ 2 / ((l : ℝ) * (ε - ε₁) ^ 2) * (n : ℝ) ^ (1 - 1 / t) := by
  intro μ f m varX
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hdiff_pos : 0 < ε - ε₁ := by linarith
  have hvar_eq : varX =
      ((∑ a : Fin n, (μ a).toReal * (f a) ^ 2) - m ^ 2) / (l : ℝ) :=
    iid_mean_variance μ f hl
  have hvar_le : varX ≤ (∑ a : Fin n, (μ a).toReal * (f a) ^ 2) / (l : ℝ) := by
    rw [hvar_eq]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg m]) hlR.le
  have hsec := eqn_upper_sample hw hW (by linarith : 1 / 2 < t) hε1 hE
  have hrat := moment_ratio_le_t_gt_one hw hW ht
  calc varX / ((ε - ε₁) ^ 2 * (moment w t) ^ 2)
      ≤ ((∑ a : Fin n, (μ a).toReal * (f a) ^ 2) / (l : ℝ)) /
          ((ε - ε₁) ^ 2 * (moment w t) ^ 2) :=
        div_le_div_of_nonneg_right hvar_le (by positivity)
    _ ≤ (((1 + ε₁) ^ 2 * totalWeight w * moment w (2 * t - 1)) / (l : ℝ)) /
          ((ε - ε₁) ^ 2 * (moment w t) ^ 2) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsec hlR.le) (by positivity)
    _ = (1 + ε₁) ^ 2 / ((l : ℝ) * (ε - ε₁) ^ 2) *
          (totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2) := by
        field_simp [hlR.ne', hdiff_pos.ne', hS.ne']
    _ ≤ (1 + ε₁) ^ 2 / ((l : ℝ) * (ε - ε₁) ^ 2) * (n : ℝ) ^ (1 - 1 / t) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)

/-! ### Algorithm 1 (`MomentEstimator`, `main.tex:221-238`) and Unified Analysis -/

/-- Inner batch of Algorithm 1 (`main.tex:228-233`): draws `l` proportional samples and outputs
the empirical average `(1 / l) * ∑_{j=1}^l w(a_j)^t / p̃_j`. -/
noncomputable def momentBatch {n : ℕ} (l : ℕ) (t wTilde : ℝ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  (fun (x : Fin l → Fin n × ℝ) =>
    (∑ j : Fin l, sampleEstVal t wTilde (x j)) / (l : ℝ)) <$>
    OracleComp.replicateFin l (ProbOracleComp.query (spec := PropSampleSpec n) ())

/-- Query budget of `momentBatch l t wTilde`: `l` proportional samples. -/
theorem momentBatch_isQueryBounded {n l : ℕ} {t wTilde : ℝ} :
    ProbOracleComp.IsQueryBounded (momentBatch (n := n) l t wTilde) l := by
  rw [momentBatch]
  have h := isQueryBounded_replicateFin
    (ProbOracleComp.IsQueryBounded.query (spec := PropSampleSpec n) ()) l
  rw [mul_one] at h
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr h

/-- Single-batch failure probability conditioned on `W̃ ∈ E(W, ε / 2)`: if
`W * S_{2t - 1} / S_t^2 ≤ B` and `48 * B / ε^2 ≤ l` (`l ≥ 1`), then `momentBatch l t W̃`
deviates from `S_t` by more than `ε * S_t` with probability at most `1 / 3`. -/
theorem momentBatch_fail_le {n l : ℕ} {w : Fin n → ℝ} {t ε wTilde B : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 / 2 < t)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hl : 0 < l)
    (hE : wTilde ∈ approxEvent (totalWeight w) (ε / 2))
    (hB : totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2 ≤ B)
    (hlB : 48 * B / ε ^ 2 ≤ (l : ℝ)) :
    ((evalProp (momentBatch l t wTilde) w hw hW).toOuterMeasure
      {y : ℝ | ¬(|y - moment w t| ≤ ε * moment w t)}).toReal ≤ 1 / 3 := by
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  set μ := propSamplePMF w hw hW
  let f : Fin n → ℝ := fun a => sampleEstVal t wTilde (a, w a)
  set m : ℝ := ∑ a : Fin n, (μ a).toReal * f a
  have hm_eq : m = (wTilde / totalWeight w) * moment w t :=
    sampleEstVal_expect hw hW ht0
  have hE' : (1 - ε / 2) * totalWeight w ≤ wTilde ∧ wTilde ≤ (1 + ε / 2) * totalWeight w := by
    have h := mem_approxEvent_iff_abs_sub_le.mp hE
    rw [abs_le] at h
    constructor <;> linarith
  have hm_bias : |m - moment w t| ≤ (ε / 2) * moment w t := by
    rw [hm_eq, abs_le]
    have hlo : 1 - ε / 2 ≤ wTilde / totalWeight w := (le_div_iff₀ hW).mpr hE'.1
    have hhi : wTilde / totalWeight w ≤ 1 + ε / 2 := (div_le_iff₀ hW).mpr hE'.2
    constructor <;> nlinarith
  have heval : evalProp (momentBatch l t wTilde) w hw hW =
      (Probability.PMF.iid μ l).map (fun x => (∑ j : Fin l, f (x j)) / (l : ℝ)) := by
    rw [momentBatch, evalProp_map, evalProp_replicateFin, evalProp_query,
      Probability.PMF.iid_map, PMF.map_comp]
    rfl
  rw [heval, toOuterMeasure_map_toReal]
  have hsub : ((fun x : Fin l → Fin n => (∑ j : Fin l, f (x j)) / (l : ℝ)) ⁻¹'
        {y : ℝ | ¬(|y - moment w t| ≤ ε * moment w t)}) ⊆
      {x : Fin l → Fin n |
        (ε / 2) * moment w t < |(∑ j : Fin l, f (x j)) / (l : ℝ) - m|} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hgt : ε * moment w t < |(∑ j : Fin l, f (x j)) / (l : ℝ) - moment w t| := lt_of_not_ge hx
    have htri : |(∑ j : Fin l, f (x j)) / (l : ℝ) - moment w t| ≤
        |(∑ j : Fin l, f (x j)) / (l : ℝ) - m| + |m - moment w t| :=
      abs_sub_le _ m _
    linarith
  have hcheb := chebyshev_iid_mean_fail_le μ f hl (by positivity : 0 < (ε / 2) * moment w t)
  have hsec := eqn_upper_sample hw hW ht (by linarith : ε / 2 < 1) hE
  have h1p : (1 + ε / 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
  calc ((Probability.PMF.iid μ l).toOuterMeasure
        ((fun x : Fin l → Fin n => (∑ j : Fin l, f (x j)) / (l : ℝ)) ⁻¹'
          {y : ℝ | ¬(|y - moment w t| ≤ ε * moment w t)})).toReal
      ≤ ((Probability.PMF.iid μ l).toOuterMeasure
          {x : Fin l → Fin n |
            (ε / 2) * moment w t < |(∑ j : Fin l, f (x j)) / (l : ℝ) - m|}).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ ≤ ((∑ a : Fin n, (μ a).toReal * (f a) ^ 2) - m ^ 2) /
          ((l : ℝ) * ((ε / 2) * moment w t) ^ 2) := hcheb
    _ ≤ (∑ a : Fin n, (μ a).toReal * (f a) ^ 2) /
          ((l : ℝ) * ((ε / 2) * moment w t) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg m]) (by positivity)
    _ ≤ ((1 + ε / 2) ^ 2 * totalWeight w * moment w (2 * t - 1)) /
          ((l : ℝ) * ((ε / 2) * moment w t) ^ 2) :=
        div_le_div_of_nonneg_right hsec (by positivity)
    _ = (4 * (1 + ε / 2) ^ 2 / ((l : ℝ) * ε ^ 2)) *
          (totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2) := by
        field_simp [hlR.ne', hε0.ne', hS.ne']
        ring
    _ ≤ (9 / ((l : ℝ) * ε ^ 2)) * B := by
        have h9 : 4 * (1 + ε / 2) ^ 2 / ((l : ℝ) * ε ^ 2) ≤ 9 / ((l : ℝ) * ε ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have hrat0 : 0 ≤ totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2 :=
          div_nonneg (mul_nonneg hW.le (moment_nonneg hw _)) (sq_nonneg _)
        exact mul_le_mul h9 hB hrat0 (by positivity)
    _ ≤ 1 / 3 := by
        have hlB' : 48 * B ≤ (l : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hlB
        have hB0 : 0 ≤ B := le_trans
          (div_nonneg (mul_nonneg hW.le (moment_nonneg hw _)) (sq_nonneg _)) hB
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        linarith

/-- **Algorithm 1 (`alg:estmoments`, `main.tex:221-238`)**: estimates `W` to `(ε/2, δ/2)` using
the Beretta–Tětek sum estimator, then computes the median of `v` independent `l`-sample batch
means of `w(a_j)^t / p̃_j`. -/
noncomputable def momentEstimatorAlg (n : ℕ) (t ε δ : ℝ) (l : ℕ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  sumEstimator n (ε / 2) (δ / 2) >>= fun wTilde =>
    medianAmplify (medianRepCount (δ / 2)) (momentBatch l t wTilde)

/-- Query budget of Algorithm 1. -/
theorem momentEstimatorAlg_isQueryBounded (n : ℕ) (t ε δ : ℝ) (l : ℕ) :
    ProbOracleComp.IsQueryBounded (momentEstimatorAlg n t ε δ l)
      (medianRepCount (δ / 2) * sumBatchSize n (ε / 2) + medianRepCount (δ / 2) * l) := by
  rw [momentEstimatorAlg]
  exact OracleComp.IsCostBounded.bind (sumEstimator_isQueryBounded n (ε / 2) (δ / 2))
    fun _ => medianAmplify_isQueryBounded momentBatch_isQueryBounded

/-- Unified correctness theorem for Algorithm 1 (`main.tex:278-282`): whenever `t > 1/2`,
`ε, δ ∈ (0, 1)`, `W * S_{2t - 1} / S_t^2 ≤ B`, and `l ≥ max(1, 48 * B / ε^2)`, Algorithm 1
fails `(1 - ε) * S_t ≤ ALG ≤ (1 + ε) * S_t` with probability at most `δ`. -/
theorem momentEstimatorAlg_fail_le {n l : ℕ} {w : Fin n → ℝ} {t ε δ B : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 / 2 < t)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hl : 0 < l)
    (hB : totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2 ≤ B)
    (hlB : 48 * B / ε ^ 2 ≤ (l : ℝ)) :
    ((evalProp (momentEstimatorAlg n t ε δ l) w hw hW).toOuterMeasure
      (approxEvent (moment w t) ε)ᶜ).toReal ≤ δ := by
  rw [momentEstimatorAlg, evalProp_bind]
  have h1 := sumEstimator_fail_le w hw hW (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
    (by linarith : 0 < δ / 2)
  have hbound := toOuterMeasure_bind_fail_le
    (evalProp (sumEstimator n (ε / 2) (δ / 2)) w hw hW)
    (fun wTilde => evalProp (medianAmplify (medianRepCount (δ / 2)) (momentBatch l t wTilde))
      w hw hW)
    (approxEvent (totalWeight w) (ε / 2))
    (approxEvent (moment w t) ε)ᶜ
    (by linarith : 0 ≤ δ / 2) h1 (fun wTilde hE => by
      have hev : (approxEvent (moment w t) ε)ᶜ =
          {y : ℝ | ¬(|y - moment w t| ≤ ε * moment w t)} := by
        ext y; simp [mem_approxEvent_iff_abs_sub_le]
      rw [hev]
      exact medianAmplify_fail_le (momentBatch l t wTilde) w hw hW (by linarith : 0 < δ / 2)
        (le_medianRepCount (δ / 2)) (momentBatch_fail_le hw hW ht hε0 hε1 hl hE hB hlB))
  linarith

private lemma momentEstimatorAlg_query_bound {n : ℕ} {ε δ B : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB1 : 1 ≤ B) :
    let l : ℕ := Nat.ceil (48 * B / ε ^ 2)
    ((medianRepCount (δ / 2) * sumBatchSize n (ε / 2) + medianRepCount (δ / 2) * l : ℕ) : ℝ) ≤
      3100 * (Real.sqrt (n : ℝ) / ε + B / ε ^ 2) * Real.log (2 / δ) := by
  intro l
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_le : δ / 2 ≤ 1 / 2 := by linarith
  have h1div : 1 / (δ / 2) = 2 / δ := by field_simp [hδ0.ne']
  have hsum_q := sumEstimator_query_le hn (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
    hδ2_pos hδ2_le
  rw [h1div] at hsum_q
  have hsum_q' : ((medianRepCount (δ / 2) * sumBatchSize n (ε / 2) : ℕ) : ℝ) ≤
      700 * (Real.sqrt (n : ℝ) / ε) * Real.log (2 / δ) := by
    calc ((medianRepCount (δ / 2) * sumBatchSize n (ε / 2) : ℕ) : ℝ)
        ≤ 350 * (Real.sqrt (n : ℝ) / (ε / 2)) * Real.log (2 / δ) := hsum_q
      _ = 700 * (Real.sqrt (n : ℝ) / ε) * Real.log (2 / δ) := by ring
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h2 : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    linarith [Real.log_le_log (by norm_num) h2]
  have hv_le : (medianRepCount (δ / 2) : ℝ) ≤ 50 * Real.log (2 / δ) := by
    have hlt := medianRepCount_lt (δ' := δ / 2) (by rw [h1div]; linarith)
    rw [h1div] at hlt
    linarith
  have hBdiv : 1 ≤ B / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε0)]
    nlinarith
  have hl_le : (l : ℝ) ≤ 49 * (B / ε ^ 2) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 48 * B / ε ^ 2)
    dsimp only [l]
    have : 48 * B / ε ^ 2 = 48 * (B / ε ^ 2) := by ring
    linarith
  have hterm2 : ((medianRepCount (δ / 2) * l : ℕ) : ℝ) ≤
      2450 * (B / ε ^ 2) * Real.log (2 / δ) := by
    rw [Nat.cast_mul]
    calc (medianRepCount (δ / 2) : ℝ) * (l : ℝ)
        ≤ (50 * Real.log (2 / δ)) * (49 * (B / ε ^ 2)) :=
          mul_le_mul hv_le hl_le (Nat.cast_nonneg _) (by linarith)
      _ = 2450 * (B / ε ^ 2) * Real.log (2 / δ) := by ring
  rw [Nat.cast_add]
  have hsqrt0 : 0 ≤ Real.sqrt (n : ℝ) / ε := by positivity
  nlinarith

private lemma log_two_div_le_two_mul_log_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hsplit : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring,
      Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
  linarith [Real.log_le_log (by norm_num) h2]

/-! ### Theorem 1.1 & Theorem 3.1: Upper Bound for `t > 1` (`main.tex:148, 150, 219`) -/

/-- **Theorem 1.1 / Theorem 3.1 (`main.tex:148, 219`)**: for all `n ≥ 1`, `t > 1`, `ε, δ ∈ (0, 1)`,
Algorithm 1 provides an `(ε, δ)`-estimate of `S_t` using
`O((√n / ε + n^(1 - 1/t) / ε²) · ln (2 / δ))` proportional samples. -/
theorem theorem_upper_t_gt_one {n : ℕ} {t ε δ : ℝ}
    (hn : 1 ≤ n) (ht : 1 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimator n t ε δ alg ∧
      (q : ℝ) ≤ 3100 * (Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 - 1 / t) / ε ^ 2) *
        Real.log (2 / δ) := by
  set B : ℝ := (n : ℝ) ^ (1 - 1 / t)
  set l : ℕ := Nat.ceil (48 * B / ε ^ 2)
  have ht0 : 0 < t := by linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp0 : 0 ≤ 1 - 1 / t := by
    have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht.le
    linarith
  have hB1 : 1 ≤ B := Real.one_le_rpow hnR hexp0
  have hl_pos : 0 < l := Nat.ceil_pos.mpr (by positivity)
  refine ⟨momentEstimatorAlg n t ε δ l,
    medianRepCount (δ / 2) * sumBatchSize n (ε / 2) + medianRepCount (δ / 2) * l,
    momentEstimatorAlg_isQueryBounded n t ε δ l, ?_, ?_⟩
  · rw [isMomentEstimator_iff_fail_le]
    intro w hw hW
    exact momentEstimatorAlg_fail_le hw hW (by linarith) hε0 hε1 hδ0 hl_pos
      (moment_ratio_le_t_gt_one hw hW ht) (Nat.le_ceil _)
  · exact momentEstimatorAlg_query_bound hn hε0 hε1 hδ0 hδ1 hB1

/-- Theorem 1.1 / Theorem 3.1 stated with `ln (1 / δ)` for `δ ∈ (0, 1/2]` (`main.tex:148, 219`). -/
theorem theorem_upper_t_gt_one_log_inv {n : ℕ} {t ε δ : ℝ}
    (hn : 1 ≤ n) (ht : 1 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimator n t ε δ alg ∧
      (q : ℝ) ≤ 6200 * (Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 - 1 / t) / ε ^ 2) *
        Real.log (1 / δ) := by
  obtain ⟨alg, q, hq, hest, hle⟩ := theorem_upper_t_gt_one hn ht hε0 hε1 hδ0 (by linarith)
  refine ⟨alg, q, hq, hest, ?_⟩
  have hlog := log_two_div_le_two_mul_log_inv hδ0 hδ2
  have hfac : 0 ≤ Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 - 1 / t) / ε ^ 2 := by positivity
  nlinarith

/-- Corollary for `t ≥ 2` (`main.tex:150`): for `n ≥ 1`, `t ≥ 2`, `ε ∈ (0, 1)`, `δ ∈ (0, 1/2]`,
Algorithm 1 uses `O(n^(1 - 1/t) · ln (1 / δ) / ε²)` proportional samples. -/
theorem theorem_upper_t_ge_two {n : ℕ} {t ε δ : ℝ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimator n t ε δ alg ∧
      (q : ℝ) ≤ 12400 * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) := by
  obtain ⟨alg, q, hq, hest, hle⟩ :=
    theorem_upper_t_gt_one_log_inv hn (by linarith : 1 < t) hε0 hε1 hδ0 hδ2
  refine ⟨alg, q, hq, hest, ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 - 1 / t) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hnR ?_
    have : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht
    linarith
  have hterm : Real.sqrt (n : ℝ) / ε ≤ (n : ℝ) ^ (1 - 1 / t) / ε ^ 2 := by
    calc Real.sqrt (n : ℝ) / ε
        ≤ (n : ℝ) ^ (1 - 1 / t) / ε := div_le_div_of_nonneg_right hsqrt_le hε0.le
      _ ≤ (n : ℝ) ^ (1 - 1 / t) / ε ^ 2 := by
          rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
          have hpow0 : 0 ≤ (n : ℝ) ^ (1 - 1 / t) := Real.rpow_nonneg (by linarith) _
          exact mul_le_mul_of_nonneg_left (by nlinarith : ε ^ 2 ≤ ε) hpow0
  have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  calc (q : ℝ)
      ≤ 6200 * (Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 - 1 / t) / ε ^ 2) * Real.log (1 / δ) := hle
    _ ≤ 6200 * (2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ 2)) * Real.log (1 / δ) := by nlinarith
    _ = 12400 * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) := by ring

/-! ### Theorem 1.5 & Theorem 6.1: Moment-Density Upper Bound (`main.tex:187, 358`) -/

/-- **Theorem 1.5 / Theorem 6.1 (`thm:char-upper`, `main.tex:187, 358`)**: for all `n ≥ 1`,
`t > 1`, `ρ ≥ 1`, `ε, δ ∈ (0, 1)`, Algorithm 1 provides an `(ε, δ)`-estimate of `S_t` on all
instances with moment-density at most `ρ` using `O((√n / ε + ρ / ε²) · ln (2 / δ))` samples. -/
theorem theorem_char_upper {n : ℕ} {t ρ ε δ : ℝ}
    (hn : 1 ≤ n) (ht : 1 < t) (hρ : 1 ≤ ρ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimatorOn n (fun w => momentDensity w t ≤ ρ) t ε δ alg ∧
      (q : ℝ) ≤ 3100 * (Real.sqrt (n : ℝ) / ε + ρ / ε ^ 2) * Real.log (2 / δ) := by
  set l : ℕ := Nat.ceil (48 * ρ / ε ^ 2)
  have hl_pos : 0 < l := Nat.ceil_pos.mpr (by positivity)
  refine ⟨momentEstimatorAlg n t ε δ l,
    medianRepCount (δ / 2) * sumBatchSize n (ε / 2) + medianRepCount (δ / 2) * l,
    momentEstimatorAlg_isQueryBounded n t ε δ l, ?_, ?_⟩
  · rw [isMomentEstimatorOn_iff_fail_le]
    intro w hw hW hρw
    have hB : totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2 ≤ ρ := by
      have h1 := weighted_two_t_sub_one_div_sq_le_momentDensity hw hW ht
      rw [← moment_eq_sum] at h1
      exact h1.trans hρw
    exact momentEstimatorAlg_fail_le hw hW (by linarith) hε0 hε1 hδ0 hl_pos hB (Nat.le_ceil _)
  · exact momentEstimatorAlg_query_bound hn hε0 hε1 hδ0 hδ1 hρ

/-- Theorem 1.5 / Theorem 6.1 stated with `ln (1 / δ)` for `δ ∈ (0, 1/2]` (`main.tex:187, 358`). -/
theorem theorem_char_upper_log_inv {n : ℕ} {t ρ ε δ : ℝ}
    (hn : 1 ≤ n) (ht : 1 < t) (hρ : 1 ≤ ρ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimatorOn n (fun w => momentDensity w t ≤ ρ) t ε δ alg ∧
      (q : ℝ) ≤ 6200 * (Real.sqrt (n : ℝ) / ε + ρ / ε ^ 2) * Real.log (1 / δ) := by
  obtain ⟨alg, q, hq, hest, hle⟩ := theorem_char_upper hn ht hρ hε0 hε1 hδ0 (by linarith)
  refine ⟨alg, q, hq, hest, ?_⟩
  have hlog := log_two_div_le_two_mul_log_inv hδ0 hδ2
  have hfac : 0 ≤ Real.sqrt (n : ℝ) / ε + ρ / ε ^ 2 := by positivity
  nlinarith

/-! ### Theorem 1.3 & Theorem 7.1: Upper Bounds for `1/2 < t < 1` (`main.tex:156, 425, 427`) -/

/-- **Theorem 1.3 / Theorem 7.1 (`main.tex:156, 427`)**: for all `n ≥ 1`, `1/2 < t < 1`,
`ε, δ ∈ (0, 1)`, Algorithm 1 provides an `(ε, δ)`-estimate of `S_t` using
`O((√n / ε + n^(1/t - 1) / ε²) · ln (2 / δ))` proportional samples. -/
theorem theorem_upper_half_to_one {n : ℕ} {t ε δ : ℝ}
    (hn : 1 ≤ n) (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimator n t ε δ alg ∧
      (q : ℝ) ≤ 3100 * (Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 / t - 1) / ε ^ 2) *
        Real.log (2 / δ) := by
  set B : ℝ := (n : ℝ) ^ (1 / t - 1)
  set l : ℕ := Nat.ceil (48 * B / ε ^ 2)
  have ht0 : 0 < t := by linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp0 : 0 ≤ 1 / t - 1 := by
    have : 1 ≤ 1 / t := (one_le_div ht0).mpr ht2.le
    linarith
  have hB1 : 1 ≤ B := Real.one_le_rpow hnR hexp0
  have hl_pos : 0 < l := Nat.ceil_pos.mpr (by positivity)
  refine ⟨momentEstimatorAlg n t ε δ l,
    medianRepCount (δ / 2) * sumBatchSize n (ε / 2) + medianRepCount (δ / 2) * l,
    momentEstimatorAlg_isQueryBounded n t ε δ l, ?_, ?_⟩
  · rw [isMomentEstimator_iff_fail_le]
    intro w hw hW
    exact momentEstimatorAlg_fail_le hw hW ht1 hε0 hε1 hδ0 hl_pos
      (moment_ratio_le_half_to_one hw hW ht1 ht2) (Nat.le_ceil _)
  · exact momentEstimatorAlg_query_bound hn hε0 hε1 hδ0 hδ1 hB1

/-- Theorem 1.3 stated with `ln (1 / δ)` for `δ ∈ (0, 1/2]` (`main.tex:156, 427`). -/
theorem theorem_upper_half_to_one_log_inv {n : ℕ} {t ε δ : ℝ}
    (hn : 1 ≤ n) (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimator n t ε δ alg ∧
      (q : ℝ) ≤ 6200 * (Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 / t - 1) / ε ^ 2) *
        Real.log (1 / δ) := by
  obtain ⟨alg, q, hq, hest, hle⟩ := theorem_upper_half_to_one hn ht1 ht2 hε0 hε1 hδ0 (by linarith)
  refine ⟨alg, q, hq, hest, ?_⟩
  have hlog := log_two_div_le_two_mul_log_inv hδ0 hδ2
  have hfac : 0 ≤ Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 / t - 1) / ε ^ 2 := by positivity
  nlinarith

/-- **Theorem 7.1 (`main.tex:425`)**: `(ε, 1/3)`-estimate of `S_t` for `1/2 < t < 1` using
`O(√n / ε + n^(1/t - 1) / ε²)` proportional samples. -/
theorem theorem_upper_half_to_one_const {n : ℕ} {t ε : ℝ}
    (hn : 1 ≤ n) (ht1 : 1 / 2 < t) (ht2 : t < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
      ProbOracleComp.IsQueryBounded alg q ∧
      IsMomentEstimator n t ε (1 / 3) alg ∧
      (q : ℝ) ≤ 15500 * (Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 / t - 1) / ε ^ 2) := by
  obtain ⟨alg, q, hq, hest, hle⟩ := theorem_upper_half_to_one hn ht1 ht2 hε0 hε1
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨alg, q, hq, hest, ?_⟩
  have hlog6 : Real.log (2 / (1 / 3 : ℝ)) ≤ 5 := by
    have h6 : (2 / (1 / 3 : ℝ) : ℝ) = 6 := by norm_num
    rw [h6]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hfac : 0 ≤ Real.sqrt (n : ℝ) / ε + (n : ℝ) ^ (1 / t - 1) / ε ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2502_15333
