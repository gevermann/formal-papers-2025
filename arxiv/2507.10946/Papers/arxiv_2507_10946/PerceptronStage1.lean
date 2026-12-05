module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PerceptronSafe

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stage 1 Adaptive Gaussian Chain and Parameter Bounds for Theorem 1.1

This module defines the concrete parameters of the end-to-end Theorem 1.1 differentially private
rescaled Perceptron solver (`percT`, `percP`, `percS`, `percTau`, `percSigma`, `percTheta`,
`percNu`, `percSAT`, `percTAT`), proves their algebraic and zCDP budget inequalities, establishes
joint measurability of iterated rescaling statistics, constructs the adaptive `τ`-epoch Gaussian
transcript measure `stage1Measure`, proves its exact `(ε / 2, δ)`-differential privacy via Gaussian
zCDP composition (`stage1Measure_dp`), and proves its single-epoch pushforward identity
(`stage1Measure_succ_eq_map`) used for the Markov failure-budget analysis in `PerceptronMain`.

## Main definitions

* `EpochOut`, `EpochNoise`, `epochNoiseMeasure`, `xCur`, `ocsOfHist`, `histLP`: transcript and
  noise spaces for the `τ`-epoch rescaled Perceptron chain.
* `stage1Measure`: adaptive `k`-epoch Gaussian transcript measure.
* `epochDet`: deterministic single-epoch transition map from `(A, ν)` and epoch noise.

## Main results

* `percNu_add_three_sAT_le`: explicit `O((d² / ε) √(log(2 / ρ₀)) log²(2 d / (β δ)))` bound on
  the halting threshold `percNu + 3 * percSAT`.
* `stage1Measure_dp`: `(ε / 2, δ)`-differential privacy of Stage 1 via exact Gaussian zCDP.
* `stage1Measure_succ_eq_map`: single-epoch pushforward identity for `stage1Measure`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Parameters and Algebraic Bounds for Theorem 1.1 -/

/-- Number of Perceptron iterations per epoch: `T = 125000 d²`. -/
@[expose] def percT (d : ℕ) : ℕ := 125000 * d ^ 2

/-- Per-epoch target failure rate `p = β / (2000 d)` (so `4 p = β / (500 d)`). -/
@[expose] noncomputable def percP (d : ℕ) (β : ℝ) : ℝ := β / (2000 * (d : ℝ))

/-- Number of rescaling trials per epoch: `S = ⌈200 log(2 / p)⌉ + 1`. -/
@[expose] noncomputable def percS (d : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (200 * Real.log (2 / percP d β)) + 1

/-- Number of epochs: `τ = ⌈120 d log(2 / ρ₀)⌉ + 1`. -/
@[expose] noncomputable def percTau (d : ℕ) (ρ₀ : ℝ) : ℕ :=
  Nat.ceil (120 * (d : ℝ) * Real.log (2 / ρ₀)) + 1

/-- Gaussian noise scale `σ` for Perceptron updates. -/
@[expose] noncomputable def percSigma (d : ℕ) (β : ℝ) : ℝ :=
  1 / (Real.sqrt (8 * (d : ℝ)) * Real.log (4 * (percT d : ℝ) / percP d β))

/-- Gaussian noise scale `θ` for rescaling probes. -/
@[expose] noncomputable def percTheta (d : ℕ) (β : ℝ) : ℝ :=
  (16 * Real.sqrt Real.pi * (d : ℝ))⁻¹ /
    Real.sqrt (5 * (d : ℝ) * max 1 (Real.log (2 * (percS d β : ℝ) / percP d β)))

/-- Safe-denominator threshold `ν ≥ 1` calibrated so Stage 1 zCDP gives `(ε / 2, δ)`-DP. -/
@[expose] noncomputable def percNu (d : ℕ) (ρ₀ ε δ β : ℝ) : ℝ :=
  max 1 ((16 / ε) * Real.sqrt ((percTau d ρ₀ : ℝ) *
    (2 * (percT d : ℝ) / percSigma d β ^ 2 + 2 * (percS d β : ℝ) / percTheta d β ^ 2) *
    Real.log (2 / δ)))

/-- AboveThreshold uniform noise margin `s_AT = (8 / ε) log (8 τ T / β)`. -/
@[expose] noncomputable def percSAT (d : ℕ) (ρ₀ ε β : ℝ) : ℝ :=
  (8 / ε) * Real.log (8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β)

/-- AboveThreshold threshold `T_AT = -(ν + (3 / 2) s_AT)` for queries `-m(A_k, x)`. -/
@[expose] noncomputable def percTAT (d : ℕ) (ρ₀ ε δ β : ℝ) : ℝ :=
  -(percNu d ρ₀ ε δ β + (3 / 2 : ℝ) * percSAT d ρ₀ ε β)

theorem percP_eq_div (d : ℕ) (β : ℝ) : percP d β = β / (2000 * (d : ℝ)) := by rfl

theorem percSAT_eq_mul_log (d : ℕ) (ρ₀ ε β : ℝ) :
    percSAT d ρ₀ ε β = (8 / ε) * Real.log (8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β) := by rfl

/-- Basic positivity and threshold bounds for the Theorem 1.1 parameters. -/
theorem percParams_pos {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (_hρ0 : 0 < ρ₀) (_hρ1 : ρ₀ ≤ 1) (_hε0 : 0 < ε) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    0 < percT d ∧ 0 < percP d β ∧ percP d β ≤ 1 ∧ 0 < percS d β ∧ 0 < percTau d ρ₀ ∧
    0 < percSigma d β ∧ 0 < percTheta d β ∧ 1 ≤ percNu d ρ₀ ε δ β ∧
    200 * Real.log (2 / percP d β) ≤ percS d β ∧
    120 * (d : ℝ) * Real.log (2 / ρ₀) ≤ percTau d ρ₀ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hTpos : 0 < percT d := by simp only [percT]; positivity
  have hp0 : 0 < percP d β := by simp only [percP]; positivity
  have hp1 : percP d β ≤ 1 := by
    simp only [percP]; rw [div_le_one (by positivity)]; linarith
  have hSpos : 0 < percS d β := Nat.succ_pos _
  have hTaupos : 0 < percTau d ρ₀ := Nat.succ_pos _
  have hlogTp : 1 < Real.log (4 * (percT d : ℝ) / percP d β) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hT1 : (1 : ℝ) ≤ percT d := Nat.one_le_cast.mpr hTpos
    have hdiv : (4 : ℝ) ≤ 4 * (percT d : ℝ) / percP d β := by
      rw [le_div_iff₀ hp0]; nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (4 * (percT d : ℝ) / percP d β) :=
          Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hσ0 : 0 < percSigma d β := by simp only [percSigma]; positivity
  have hθ0 : 0 < percTheta d β := by
    simp only [percTheta]
    have hmax : (0 : ℝ) < max 1 (Real.log (2 * (percS d β : ℝ) / percP d β)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hSge : 200 * Real.log (2 / percP d β) ≤ percS d β := by
    simp only [percS, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (200 * Real.log (2 / percP d β))]
  have hTauge : 120 * (d : ℝ) * Real.log (2 / ρ₀) ≤ percTau d ρ₀ := by
    simp only [percTau, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (120 * (d : ℝ) * Real.log (2 / ρ₀))]
  exact ⟨hTpos, hp0, hp1, hSpos, hTaupos, hσ0, hθ0, le_max_left _ _, hSge, hTauge⟩

/-- Noise-scale conditions required by `avg_update_length_bound` and `rescaling_good_slice_prob`. -/
theorem percParams_noise_conds {d : ℕ} (hd : 0 < d) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let Lp := Real.log (4 * (percT d : ℝ) / percP d β)
    percSigma d β * Real.sqrt (2 * Lp) ≤ 1 / 2 ∧
    5 * percSigma d β ^ 2 * (d : ℝ) * Lp ≤ 1 / Lp ∧
    5 * percTheta d β ^ 2 * (d : ℝ) * max 1 (Real.log (2 * (percS d β : ℝ) / percP d β)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2 := by
  intro Lp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hTpos : 0 < percT d := by simp only [percT]; positivity
  have hp0 : 0 < percP d β := by simp only [percP]; positivity
  have hp1 : percP d β ≤ 1 := by
    simp only [percP]; rw [div_le_one (by positivity)]; linarith
  have hLp1 : 1 < Lp := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hT1 : (1 : ℝ) ≤ percT d := Nat.one_le_cast.mpr hTpos
    have hdiv : (4 : ℝ) ≤ 4 * (percT d : ℝ) / percP d β := by rw [le_div_iff₀ hp0]; nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Lp := Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hLp0 : 0 < Lp := by linarith
  have h1 : percSigma d β * Real.sqrt (2 * Lp) ≤ 1 / 2 := by
    simp only [percSigma]
    change 1 / (Real.sqrt (8 * (d : ℝ)) * Lp) * Real.sqrt (2 * Lp) ≤ 1 / 2
    have hsq8 : Real.sqrt (8 * (d : ℝ)) = 2 * Real.sqrt (2 * (d : ℝ)) := by
      rw [show (8 * (d : ℝ)) = 2 ^ 2 * (2 * (d : ℝ)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hsq8, one_div, inv_mul_le_iff₀ (by positivity)]
    have hsq_le : Real.sqrt (2 * Lp) ≤ Real.sqrt (2 * (d : ℝ)) * Lp := by
      have hsq_sq : (Real.sqrt (2 * Lp)) ^ 2 ≤ (Real.sqrt (2 * (d : ℝ)) * Lp) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        have : Lp ≤ Lp ^ 2 := by nlinarith
        nlinarith
      nlinarith [Real.sqrt_nonneg (2 * Lp),
        mul_nonneg (Real.sqrt_nonneg (2 * (d : ℝ))) hLp0.le]
    linarith
  have h2 : 5 * percSigma d β ^ 2 * (d : ℝ) * Lp ≤ 1 / Lp := by
    simp only [percSigma]
    change 5 * (1 / (Real.sqrt (8 * (d : ℝ)) * Lp)) ^ 2 * (d : ℝ) * Lp ≤ 1 / Lp
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have heq : 5 * (1 / (8 * (d : ℝ) * Lp ^ 2)) * (d : ℝ) * Lp = 5 / (8 * Lp) := by field_simp
    rw [heq]
    exact (by gcongr; norm_num : 5 / (8 * Lp) ≤ 8 / (8 * Lp)).trans_eq (by field_simp)
  have h3 : 5 * percTheta d β ^ 2 * (d : ℝ) *
      max 1 (Real.log (2 * (percS d β : ℝ) / percP d β)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2 := by
    set aS := max 1 (Real.log (2 * (percS d β : ℝ) / percP d β))
    have haS : 0 < aS := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    simp only [percTheta]
    change 5 * ((16 * Real.sqrt Real.pi * (d : ℝ))⁻¹ / Real.sqrt (5 * (d : ℝ) * aS)) ^ 2 *
      (d : ℝ) * aS ≤ _
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  exact ⟨h1, h2, h3⟩

/-- zCDP-to-`(ε / 2, δ)`-DP budget inequality for `percNu`. -/
private theorem percNu_zcdp_budget {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let ρz := (percTau d ρ₀ : ℝ) *
      (2 * (percT d : ℝ) / percSigma d β ^ 2 + 2 * (percS d β : ℝ) / percTheta d β ^ 2) /
      percNu d ρ₀ ε δ β ^ 2
    0 < ρz ∧ ρz + Real.sqrt (4 * ρz * Real.log (1 / δ)) ≤ ε / 2 := by
  intro ρz
  obtain ⟨hTpos, _, _, hSpos, hTaupos, hσ0, hθ0, hν1, _, _⟩ :=
    percParams_pos hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1
  set M := (percTau d ρ₀ : ℝ) *
    (2 * (percT d : ℝ) / percSigma d β ^ 2 + 2 * (percS d β : ℝ) / percTheta d β ^ 2)
  have hM : 0 < M := by positivity
  have hν_pos : 0 < percNu d ρ₀ ε δ β := lt_of_lt_of_le zero_lt_one hν1
  have hρz_pos : 0 < ρz := by change 0 < M / percNu d ρ₀ ε δ β ^ 2; positivity
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2δ_ge : (1 / 2 : ℝ) < Real.log (2 / δ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith))
  have hlog2δ_pos : 0 < Real.log (2 / δ) := by linarith
  have hlog1δ_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog1δ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1)
  have hν_sq : (256 / ε ^ 2) * (M * Real.log (2 / δ)) ≤ percNu d ρ₀ ε δ β ^ 2 := by
    have hν_ge : (16 / ε) * Real.sqrt (M * Real.log (2 / δ)) ≤ percNu d ρ₀ ε δ β :=
      le_max_right _ _
    have hsq := pow_le_pow_left₀ (by positivity) hν_ge 2
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)] at hsq
    norm_num at hsq
    exact hsq
  have hρz_le : ρz ≤ ε ^ 2 / (256 * Real.log (2 / δ)) := by
    change M / percNu d ρ₀ ε δ β ^ 2 ≤ ε ^ 2 / (256 * Real.log (2 / δ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hν_sq (sq_nonneg ε)
    have heq : ε ^ 2 * (256 / ε ^ 2 * (M * Real.log (2 / δ))) =
        M * (256 * Real.log (2 / δ)) := by field_simp
    linarith
  have hρz_le_eps : ρz ≤ ε / 128 := by
    have h1 : ε ^ 2 / (256 * Real.log (2 / δ)) ≤ ε ^ 2 / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (hρz_le.trans h1).trans (by nlinarith)
  have hsqrt_le : Real.sqrt (4 * ρz * Real.log (1 / δ)) ≤ ε / 8 := by
    have hprod : 4 * ρz * Real.log (1 / δ) ≤ (ε / 8) ^ 2 := by
      calc 4 * ρz * Real.log (1 / δ)
          ≤ 4 * (ε ^ 2 / (256 * Real.log (2 / δ))) * Real.log (2 / δ) := by gcongr
        _ = (ε / 8) ^ 2 := by field_simp; ring
    calc Real.sqrt (4 * ρz * Real.log (1 / δ))
        ≤ Real.sqrt ((ε / 8) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = ε / 8 := Real.sqrt_sq (by positivity)
  exact ⟨hρz_pos, by linarith⟩

/-- Explicit upper bound on `percNu`: `≤ 9 * 10^7 * (d² / ε) * √(log(2/ρ₀)) * (log(2d/(βδ)))²`. -/
private theorem percNu_le_bound {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    percNu d ρ₀ ε δ β ≤
      (9 * 10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (2 / ρ₀)) *
        (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set R : ℝ := Real.log (2 / ρ₀)
  set L : ℝ := Real.log (2 * (d : ℝ) / (β * δ))
  set U : ℝ := 2 * (d : ℝ) / (β * δ)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hR_ge : (1 / 2 : ℝ) < R :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (by rw [le_div_iff₀ hρ0]; linarith))
  have hU_ge2 : (2 : ℝ) ≤ U := by
    dsimp only [U]; rw [le_div_iff₀ (by positivity)]
    have : β * δ ≤ 1 := by nlinarith
    nlinarith
  have hL_ge : (1 / 2 : ℝ) < L := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hU_ge2)
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := by linarith
  have hsqrtR_ge : (1 / 2 : ℝ) ≤ Real.sqrt R := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt R := Real.sqrt_le_sqrt (by linarith)
  have hTau_le : (percTau d ρ₀ : ℝ) ≤ 125 * (d : ℝ) * R := by
    simp only [percTau, Nat.cast_add, Nat.cast_one]
    have hc := Nat.ceil_lt_add_one (a := 120 * (d : ℝ) * R) (by positivity)
    nlinarith
  have h2db_le_U : 2 * (d : ℝ) / β ≤ U := by
    dsimp only [U]; rw [div_le_div_iff₀ hβ0 (by positivity)]
    have : 2 * (d : ℝ) * β * δ ≤ 2 * (d : ℝ) * β := by nlinarith [mul_pos hd_pos hβ0]
    linarith
  have h2d_le_U : 2 / δ ≤ U := by
    dsimp only [U]; rw [div_le_div_iff₀ hδ0 (by positivity)]
    have : 2 * β * δ ≤ 2 * (d : ℝ) * δ := by nlinarith [mul_pos hδ0 hβ0]
    linarith
  have hlog2δ_le : Real.log (2 / δ) ≤ L := Real.log_le_log (by positivity) h2d_le_U
  have hlog_pow_le : ∀ {x : ℝ} {k : ℕ}, 0 < x → x ≤ U ^ k → Real.log x ≤ (k : ℝ) * L :=
    fun {x k} hx hxk ↦ (Real.log_le_log hx hxk).trans_eq (Real.log_pow U k)
  have hd3b_le : (d : ℝ) ^ 3 / β ≤ U ^ 3 := by
    have hdU : (d : ℝ) ≤ U := (by rw [le_div_iff₀ hβ0]; nlinarith :
      (d : ℝ) ≤ 2 * (d : ℝ) / β).trans h2db_le_U
    have hdbU : (d : ℝ) / β ≤ U :=
      (div_le_div_of_nonneg_right (by linarith : (d : ℝ) ≤ 2 * (d : ℝ)) hβ0.le).trans h2db_le_U
    calc (d : ℝ) ^ 3 / β = (d : ℝ) * (d : ℝ) * ((d : ℝ) / β) := by ring
      _ ≤ U * U * U := by gcongr
      _ = U ^ 3 := by ring
  have hlog2p_le : Real.log (2 / percP d β) ≤ 12 * L := by
    refine hlog_pow_le (by simp only [percP]; positivity) ?_
    rw [show 2 / percP d β = 2000 * (2 * (d : ℝ) / β) by simp only [percP]; field_simp]
    have h2 : (2000 : ℝ) ≤ U ^ 11 :=
      (by norm_num : (2000 : ℝ) ≤ (2 : ℝ) ^ 11).trans (pow_le_pow_left₀ two_pos.le hU_ge2 11)
    calc 2000 * (2 * (d : ℝ) / β) ≤ U ^ 11 * U := by gcongr
      _ = U ^ 12 := by ring
  have hS_le : (percS d β : ℝ) ≤ 3000 * L := by
    simp only [percS, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ Real.log (2 / percP d β) := Real.log_nonneg (by
      simp only [percP]; rw [one_le_div (by positivity), div_le_iff₀ (by positivity)]; nlinarith)
    have hc := Nat.ceil_lt_add_one (a := 200 * Real.log (2 / percP d β)) (by positivity)
    linarith
  set Lp : ℝ := Real.log (4 * (percT d : ℝ) / percP d β)
  have hLp_le : Lp ≤ 33 * L := by
    refine hlog_pow_le (by simp only [percT, percP]; positivity) ?_
    rw [show 4 * (percT d : ℝ) / percP d β = 10 ^ 9 * ((d : ℝ) ^ 3 / β) by
      simp only [percT, percP, Nat.cast_mul, Nat.cast_pow]; field_simp; ring]
    have h2 : (10 ^ 9 : ℝ) ≤ U ^ 30 :=
      (by norm_num : (10 ^ 9 : ℝ) ≤ (2 : ℝ) ^ 30).trans (pow_le_pow_left₀ two_pos.le hU_ge2 30)
    calc (10 ^ 9 : ℝ) * ((d : ℝ) ^ 3 / β) ≤ U ^ 30 * U ^ 3 := by gcongr
      _ = U ^ 33 := by ring
  set aS : ℝ := max 1 (Real.log (2 * (percS d β : ℝ) / percP d β))
  have haS_le : aS ≤ 28 * L := by
    refine max_le (by linarith) (hlog_pow_le (by simp only [percS, percP]; positivity) ?_)
    have hL_le_U : L ≤ U := (Real.log_le_sub_one_of_pos hU0).trans (by linarith)
    rw [show 2 * (percS d β : ℝ) / percP d β =
        (percS d β : ℝ) * (2000 * (2 * (d : ℝ) / β)) by simp only [percP]; field_simp]
    have h6e6 : (6 * 10 ^ 6 : ℝ) ≤ U ^ 26 :=
      (by norm_num : (6 * 10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 26).trans (pow_le_pow_left₀ two_pos.le hU_ge2 26)
    calc (percS d β : ℝ) * (2000 * (2 * (d : ℝ) / β))
        ≤ (3000 * U) * (2000 * U) := by gcongr; exact hS_le.trans (by nlinarith)
      _ = (6 * 10 ^ 6 : ℝ) * U ^ 2 := by ring
      _ ≤ U ^ 26 * U ^ 2 := by gcongr
      _ = U ^ 28 := by ring
  have hTterm : 2 * (percT d : ℝ) / percSigma d β ^ 2 ≤ 2.2 * 10 ^ 9 * (d : ℝ) ^ 3 * L ^ 2 := by
    have hLp0 : 0 < Lp := by
      have hp0 : 0 < percP d β := by simp only [percP]; positivity
      have hp1 : percP d β ≤ 1 := by simp only [percP]; rw [div_le_one (by positivity)]; linarith
      have hT1 : (1 : ℝ) ≤ percT d := by simp only [percT]; norm_cast; nlinarith
      exact Real.log_pos (by rw [one_lt_div hp0]; nlinarith)
    have heq : 2 * (percT d : ℝ) / percSigma d β ^ 2 = 2 * 10 ^ 6 * (d : ℝ) ^ 3 * Lp ^ 2 := by
      have hTcast : (percT d : ℝ) = 125000 * (d : ℝ) ^ 2 := by simp [percT]
      have hsig : percSigma d β = 1 / (Real.sqrt (8 * (d : ℝ)) * Lp) := rfl
      rw [hTcast, hsig, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp; ring
    rw [heq]
    have hLp_sq : Lp ^ 2 ≤ (33 * L) ^ 2 := pow_le_pow_left₀ hLp0.le hLp_le 2
    nlinarith [pow_nonneg hd_pos.le 3]
  have hSterm : 2 * (percS d β : ℝ) / percTheta d β ^ 2 ≤ 8.7 * 10 ^ 8 * (d : ℝ) ^ 3 * L ^ 2 := by
    have haS0 : 0 < aS := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have heq : 2 * (percS d β : ℝ) / percTheta d β ^ 2 =
        2560 * Real.pi * (d : ℝ) ^ 3 * (percS d β : ℝ) * aS := by
      have hth : percTheta d β =
          (16 * Real.sqrt Real.pi * (d : ℝ))⁻¹ / Real.sqrt (5 * (d : ℝ) * aS) := rfl
      rw [hth, div_pow, inv_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
          Real.sq_sqrt (by positivity)]
      field_simp; ring
    rw [heq]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hprod : 2560 * Real.pi * (d : ℝ) ^ 3 * (percS d β : ℝ) * aS ≤
        2560 * 4 * (d : ℝ) ^ 3 * (3000 * L) * (28 * L) := by gcongr
    have hnum : 2560 * 4 * (d : ℝ) ^ 3 * (3000 * L) * (28 * L) =
        860160000 * (d : ℝ) ^ 3 * L ^ 2 := by ring
    linarith [hprod, hnum, mul_nonneg (pow_nonneg hd_pos.le 3) (sq_nonneg L)]
  have hNu_le : percNu d ρ₀ ε δ β ≤
      (9 * 10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt R * L ^ 2 := by
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 / ε := by
        rw [one_le_div hε0]
        calc ε ≤ 1 := hε1
          _ = 1 ^ 2 := by norm_num
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_one hd1 2
      have hL2 : (1 / 4 : ℝ) ≤ L ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
          _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge.le 2
      have h2 : (1 / 8 : ℝ) ≤ Real.sqrt R * L ^ 2 := by
        calc (1 / 8 : ℝ) = (1 / 2) * (1 / 4) := by norm_num
          _ ≤ Real.sqrt R * L ^ 2 := by gcongr
      calc (1 : ℝ) ≤ (9 * 10 ^ 7 : ℝ) * 1 * (1 / 8) := by norm_num
        _ ≤ (9 * 10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * (Real.sqrt R * L ^ 2) := by gcongr
        _ = (9 * 10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt R * L ^ 2 := by ring
    · set Bsum := 2 * (percT d : ℝ) / percSigma d β ^ 2 +
        2 * (percS d β : ℝ) / percTheta d β ^ 2
      have hrad : (percTau d ρ₀ : ℝ) * Bsum * Real.log (2 / δ) ≤
          (10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 * R * L ^ 4) := by
        have hsum : Bsum ≤ 3.1 * 10 ^ 9 * (d : ℝ) ^ 3 * L ^ 2 := by
          have hd3L2 : 0 ≤ (d : ℝ) ^ 3 * L ^ 2 := by positivity
          calc Bsum ≤ 2.2 * 10 ^ 9 * (d : ℝ) ^ 3 * L ^ 2 + 8.7 * 10 ^ 8 * (d : ℝ) ^ 3 * L ^ 2 :=
                add_le_add hTterm hSterm
            _ = 3.07 * 10 ^ 9 * ((d : ℝ) ^ 3 * L ^ 2) := by ring
            _ ≤ 3.1 * 10 ^ 9 * ((d : ℝ) ^ 3 * L ^ 2) := by gcongr; norm_num
            _ = 3.1 * 10 ^ 9 * (d : ℝ) ^ 3 * L ^ 2 := by ring
        have hL3 : L ^ 3 ≤ 2 * L ^ 4 := by
          calc L ^ 3 = 1 * L ^ 3 := by ring
            _ ≤ (2 * L) * L ^ 3 := by gcongr; linarith
            _ = 2 * L ^ 4 := by ring
        have hlog2δ_nn : 0 ≤ Real.log (2 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
        have hBnn : 0 ≤ Bsum := by dsimp only [Bsum]; positivity
        have hstep1 : (percTau d ρ₀ : ℝ) * Bsum * Real.log (2 / δ) ≤
            (125 * (d : ℝ) * R) * (3.1 * 10 ^ 9 * (d : ℝ) ^ 3 * L ^ 2) * L := by gcongr
        calc (percTau d ρ₀ : ℝ) * Bsum * Real.log (2 / δ)
            ≤ (125 * (d : ℝ) * R) * (3.1 * 10 ^ 9 * (d : ℝ) ^ 3 * L ^ 2) * L := hstep1
          _ = 3.875 * 10 ^ 11 * ((d : ℝ) ^ 4 * R) * L ^ 3 := by ring
          _ ≤ 3.875 * 10 ^ 11 * ((d : ℝ) ^ 4 * R) * (2 * L ^ 4) := by gcongr
          _ = 7.75 * 10 ^ 11 * ((d : ℝ) ^ 4 * R * L ^ 4) := by ring
          _ ≤ (10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 * R * L ^ 4) := by gcongr; norm_num
      have hsqrt_rad : Real.sqrt ((percTau d ρ₀ : ℝ) * Bsum * Real.log (2 / δ)) ≤
          10 ^ 6 * (d : ℝ) ^ 2 * Real.sqrt R * L ^ 2 := by
        calc Real.sqrt _
            ≤ Real.sqrt ((10 ^ 6 * (d : ℝ) ^ 2 * L ^ 2) ^ 2 * R) :=
              Real.sqrt_le_sqrt (hrad.trans_eq (by ring))
          _ = 10 ^ 6 * (d : ℝ) ^ 2 * L ^ 2 * Real.sqrt R := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          _ = 10 ^ 6 * (d : ℝ) ^ 2 * Real.sqrt R * L ^ 2 := by ring
      calc (16 / ε) * Real.sqrt ((percTau d ρ₀ : ℝ) * Bsum * Real.log (2 / δ))
          ≤ (16 / ε) * (10 ^ 6 * (d : ℝ) ^ 2 * Real.sqrt R * L ^ 2) := by gcongr
        _ = (1.6 * 10 ^ 7 : ℝ) * (((d : ℝ) ^ 2 / ε) * Real.sqrt R * L ^ 2) := by ring
        _ ≤ (9 * 10 ^ 7 : ℝ) * (((d : ℝ) ^ 2 / ε) * Real.sqrt R * L ^ 2) := by gcongr; norm_num
        _ = (9 * 10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt R * L ^ 2 := by ring
  exact hNu_le

/-- Explicit upper bound on `3 * percSAT`:
`≤ 10^7 * (d² / ε) * √(log(2/ρ₀)) * (log(2d/(βδ)))²`. -/
private theorem three_percSAT_le_bound {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    3 * percSAT d ρ₀ ε β ≤
      (10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (2 / ρ₀)) *
        (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set R : ℝ := Real.log (2 / ρ₀)
  set L : ℝ := Real.log (2 * (d : ℝ) / (β * δ))
  set U : ℝ := 2 * (d : ℝ) / (β * δ)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hR_ge : (1 / 2 : ℝ) < R :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (by rw [le_div_iff₀ hρ0]; linarith))
  have hU_ge2 : (2 : ℝ) ≤ U := by
    dsimp only [U]; rw [le_div_iff₀ (by positivity)]
    have : β * δ ≤ 1 := by nlinarith
    nlinarith
  have hL_ge : (1 / 2 : ℝ) < L := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hU_ge2)
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := by linarith
  have hsqrtR_ge : (1 / 2 : ℝ) ≤ Real.sqrt R := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt R := Real.sqrt_le_sqrt (by linarith)
  have hTau_le : (percTau d ρ₀ : ℝ) ≤ 125 * (d : ℝ) * R := by
    simp only [percTau, Nat.cast_add, Nat.cast_one]
    have hc := Nat.ceil_lt_add_one (a := 120 * (d : ℝ) * R) (by positivity)
    nlinarith
  have h2db_le_U : 2 * (d : ℝ) / β ≤ U := by
    dsimp only [U]; rw [div_le_div_iff₀ hβ0 (by positivity)]
    have : 2 * (d : ℝ) * β * δ ≤ 2 * (d : ℝ) * β := by nlinarith [mul_pos hd_pos hβ0]
    linarith
  have hd3b_le : (d : ℝ) ^ 3 / β ≤ U ^ 3 := by
    have hdU : (d : ℝ) ≤ U := (by rw [le_div_iff₀ hβ0]; nlinarith :
      (d : ℝ) ≤ 2 * (d : ℝ) / β).trans h2db_le_U
    have hdbU : (d : ℝ) / β ≤ U :=
      (div_le_div_of_nonneg_right (by linarith : (d : ℝ) ≤ 2 * (d : ℝ)) hβ0.le).trans h2db_le_U
    calc (d : ℝ) ^ 3 / β = (d : ℝ) * (d : ℝ) * ((d : ℝ) / β) := by ring
      _ ≤ U * U * U := by gcongr
      _ = U ^ 3 := by ring
  simp only [percSAT]
  have hlogR_le : Real.log R ≤ 2 * Real.sqrt R := by
    have hsq : Real.log R = 2 * Real.log (Real.sqrt R) := by
      conv_lhs => rw [← Real.sq_sqrt hR0.le, Real.log_pow]
      norm_num
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR0)]
  have harg_le : 8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β ≤ (U ^ 30) * R := by
    have hTcast : (percT d : ℝ) = 125000 * (d : ℝ) ^ 2 := by simp [percT]
    have h1 : 8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β ≤
        8 * (125 * (d : ℝ) * R) * (125000 * (d : ℝ) ^ 2) / β := by
      rw [Nat.cast_mul, hTcast, ← mul_assoc]; gcongr
    have h2 : 8 * (125 * (d : ℝ) * R) * (125000 * (d : ℝ) ^ 2) / β =
        (1.25 * 10 ^ 8 * ((d : ℝ) ^ 3 / β)) * R := by ring
    have h3 : (1.25 * 10 ^ 8 : ℝ) ≤ U ^ 27 :=
      (by norm_num : (1.25 * 10 ^ 8 : ℝ) ≤ (2 : ℝ) ^ 27).trans
        (pow_le_pow_left₀ two_pos.le hU_ge2 27)
    calc 8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β
        ≤ (1.25 * 10 ^ 8 * ((d : ℝ) ^ 3 / β)) * R := h2 ▸ h1
      _ ≤ (U ^ 27 * U ^ 3) * R := by gcongr
      _ = U ^ 30 * R := by ring
  have hlog_at : Real.log (8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β) ≤
      130 * Real.sqrt R * L ^ 2 := by
    have hTaupos : 0 < percTau d ρ₀ := Nat.succ_pos _
    have hTpos : 0 < percT d := by simp only [percT]; positivity
    have hL_le_2L2 : L ≤ 2 * L ^ 2 := by
      calc L = 1 * L := by ring
        _ ≤ (2 * L) * L := by gcongr; linarith
        _ = 2 * L ^ 2 := by ring
    have h1_le_4L2 : (1 : ℝ) ≤ 4 * L ^ 2 := by
      calc (1 : ℝ) = 4 * (1 / 2) ^ 2 := by norm_num
        _ ≤ 4 * L ^ 2 := by gcongr
    have h1_le_2sR : (1 : ℝ) ≤ 2 * Real.sqrt R := by linarith
    calc Real.log (8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β)
        ≤ Real.log (U ^ 30 * R) := Real.log_le_log (by positivity) harg_le
      _ = 30 * L + Real.log R := by
          rw [Real.log_mul (pow_ne_zero 30 hU0.ne') hR0.ne', Real.log_pow]
          change ((30 : ℕ) : ℝ) * L + Real.log R = 30 * L + Real.log R
          norm_num
      _ ≤ 30 * L + 2 * Real.sqrt R := by linarith
      _ ≤ 30 * (2 * Real.sqrt R) * (2 * L ^ 2) + 2 * Real.sqrt R * (4 * L ^ 2) := by
          refine add_le_add ?_ ?_
          · calc 30 * L = 30 * 1 * L := by ring
              _ ≤ 30 * (2 * Real.sqrt R) * (2 * L ^ 2) := by gcongr
          · calc 2 * Real.sqrt R = 2 * Real.sqrt R * 1 := by ring
              _ ≤ 2 * Real.sqrt R * (4 * L ^ 2) := by gcongr
      _ = 128 * (Real.sqrt R * L ^ 2) := by ring
      _ ≤ 130 * (Real.sqrt R * L ^ 2) := by gcongr; norm_num
      _ = 130 * Real.sqrt R * L ^ 2 := by ring
  have hcoef : (24 * 130 : ℝ) / ε ≤ (10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hε0.le
    calc (24 * 130 : ℝ) ≤ (10 ^ 7 : ℝ) * (1 : ℝ) ^ 2 := by norm_num
      _ ≤ (10 ^ 7 : ℝ) * (d : ℝ) ^ 2 := by gcongr
  have h1 := mul_le_mul_of_nonneg_left hlog_at (by positivity : (0 : ℝ) ≤ 24 / ε)
  have h2 := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ Real.sqrt R * L ^ 2)
  have he1 : 3 * ((8 / ε) * Real.log (8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β)) =
      (24 / ε) * Real.log (8 * ((percTau d ρ₀ * percT d : ℕ) : ℝ) / β) := by ring
  have he2 : (24 / ε) * (130 * Real.sqrt R * L ^ 2) =
      ((24 * 130 : ℝ) / ε) * (Real.sqrt R * L ^ 2) := by ring
  have he3 : ((10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε)) * (Real.sqrt R * L ^ 2) =
      (10 ^ 7 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt R * L ^ 2 := by ring
  rw [he1]
  exact (h1.trans_eq he2).trans (h2.trans_eq he3)

/-- Explicit Theorem 1.1 asymptotic bound: for `d ≥ 1`, `0 < ρ₀, ε, δ, β ≤ 1`,
`percNu + 3 * percSAT ≤ 10^8 * (d² / ε) * √(log(2 / ρ₀)) * (log(2 d / (β δ)))²`. -/
theorem percNu_add_three_sAT_le {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    percNu d ρ₀ ε δ β + 3 * percSAT d ρ₀ ε β ≤
      (10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (2 / ρ₀)) *
        (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2 := by
  have h1 := percNu_le_bound hd hρ0 hρ1 hε0 hε1 hδ0 hδ1 hβ0 hβ1
  have h2 := three_percSAT_le_bound hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1
  linarith

/-! ### Abstract-Space Measurability for Iterated Rescalings and Safe Statistics -/

/-- Epoch transcript type: `T` next iterates, `S` Gaussian probe vectors, and `S` noisy rescaling
vectors. -/
abbrev EpochOut (d T S : ℕ) :=
  (Fin T → EuclideanSpace ℝ (Fin d)) ×
    ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d)))

/-- Epoch noise space `(η, (gs, γs))`. -/
abbrev EpochNoise (d T S : ℕ) :=
  (Fin T → EuclideanSpace ℝ (Fin d)) ×
    ((Fin S → EuclideanSpace ℝ (Fin d)) × (Fin S → EuclideanSpace ℝ (Fin d)))

/-- Epoch noise product measure `(N(0, σ² I))^T × ((N(0, I))^S × (N(0, θ² I))^S)`. -/
@[expose] noncomputable def epochNoiseMeasure (d T S : ℕ) (σ θ : ℝ) :
    Measure (EpochNoise d T S) :=
  (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).prod
    ((Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
      (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ))

instance instIsProbabilityMeasureEpochNoise (d T S : ℕ) (σ θ : ℝ) :
    IsProbabilityMeasure (epochNoiseMeasure d T S σ θ) := by
  unfold epochNoiseMeasure; infer_instance

theorem epochNoiseMeasure_eq_prod (d T S : ℕ) (σ θ : ℝ) :
    epochNoiseMeasure d T S σ θ =
      (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).prod
        ((Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
          (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ)) := by rfl

/-- Current iterate `x⁽ᵗ⁾` recovered from the next-iterate sequence `xNext : Fin T → ℝᵈ`:
`x⁽⁰⁾ = 0` and `x⁽ᵗ⁾ = xNext (t - 1)` for `t > 0`. -/
@[expose] def xCur {d T : ℕ} (xNext : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    EuclideanSpace ℝ (Fin d) :=
  if h : 0 < t.1 then xNext ⟨t.1 - 1, by omega⟩ else 0

/-- Measurability of `xCur` at a fixed index `t`. -/
theorem measurable_xCur {d T : ℕ} (t : Fin T) :
    Measurable (fun xNext : Fin T → EuclideanSpace ℝ (Fin d) ↦ xCur xNext t) := by
  unfold xCur
  split_ifs with h
  · exact measurable_pi_apply (⟨t.1 - 1, by omega⟩ : Fin T)
  · exact measurable_const

/-- Apply a list of optional rescalings (oldest-first) to a single LP row `a`. -/
@[expose] noncomputable def applyRescalingsRow {d : ℕ} :
    List (Option (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)
  | [], a => a
  | oc :: ocs, a => applyRescalingsRow ocs (applyOptRescaleVec oc a)

theorem applyOptRescaleLP_eq_map {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    (A : HomogeneousLP d) :
    applyOptRescaleLP oc A = A.map (applyOptRescaleVec oc) := by
  classical
  cases oc with
  | none =>
    have hfun : applyOptRescaleVec (none : Option (EuclideanSpace ℝ (Fin d))) = id := by
      funext a; rfl
    rw [hfun, List.map_id]; rfl
  | some c =>
    change (if c ≠ 0 then rescaleLP c A else A) =
      A.map (fun a ↦ if c ≠ 0 then rescaleMap c a else a)
    split_ifs with hc
    · rw [rescaleLP_eq_map]
    · simp

theorem applyRescalingsLP_eq_map {d : ℕ}
    (ocs : List (Option (EuclideanSpace ℝ (Fin d)))) (A : HomogeneousLP d) :
    applyRescalingsLP ocs A = A.map (applyRescalingsRow ocs) := by
  induction ocs generalizing A with
  | nil => simp [applyRescalingsLP_nil, applyRescalingsRow]
  | cons oc tl ih =>
    simp only [applyRescalingsLP_cons, applyRescalingsRow, applyOptRescaleLP_eq_map, ih,
      List.map_map]
    rfl

theorem applyRescalingsLP_append {d : ℕ}
    (ocs₁ ocs₂ : List (Option (EuclideanSpace ℝ (Fin d)))) (A : HomogeneousLP d) :
    applyRescalingsLP (ocs₁ ++ ocs₂) A = applyRescalingsLP ocs₂ (applyRescalingsLP ocs₁ A) := by
  induction ocs₁ generalizing A with
  | nil => rfl
  | cons oc tl ih => exact ih (applyOptRescaleLP oc A)

/-- Joint measurability of `normalizeVec`. -/
theorem measurable_normalizeVec (d : ℕ) : Measurable (normalizeVec (d := d)) := by
  have heq : normalizeVec (d := d) = fun v ↦ (‖v‖)⁻¹ • v := by
    funext v
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_normalizeVec, real_inner_smul_left]
  rw [heq]
  exact (continuous_norm.measurable.inv).smul measurable_id

/-- Joint measurability of `(oc, v) ↦ applyOptRescaleVec oc v`. -/
theorem measurable_applyOptRescaleVec (d : ℕ) :
    Measurable (fun p : Option (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      applyOptRescaleVec p.1 p.2) := by
  classical
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.1 ≠ 0} := (measurable_fst (measurableSet_singleton 0)).compl
  have hres : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rescaleMap q.1 q.2) := by
    have hrew : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        rescaleMap q.1 q.2) =
        fun q ↦ q.2 - ((2 : ℝ)⁻¹ * ⟪normalizeVec q.1, q.2⟫) • normalizeVec q.1 := by
      funext q; exact rescaleMap_apply q.1 q.2
    rw [hrew]
    have hnorm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        normalizeVec q.1) := (measurable_normalizeVec d).comp measurable_fst
    have hinn : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪normalizeVec q.1, q.2⟫) :=
      continuous_inner.measurable.comp (hnorm1.prodMk measurable_snd)
    exact measurable_snd.sub ((measurable_const.mul hinn).smul hnorm1)
  have hsome : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if q.1 ≠ 0 then rescaleMap q.1 q.2 else q.2) := Measurable.ite hset hres measurable_snd
  intro s hs
  have hpre : (fun p : Option (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        applyOptRescaleVec p.1 p.2) ⁻¹' s =
      ({none} ×ˢ s) ∪ (Prod.map Option.some id) ''
        ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          if q.1 ≠ 0 then rescaleMap q.1 q.2 else q.2) ⁻¹' s) := by
    ext ⟨oc, v⟩
    cases oc with
    | none => simp [applyOptRescaleVec_none]
    | some c =>
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, reduceCtorEq,
        false_and, Set.mem_image, Prod.map_apply, id_eq, Prod.mk.injEq, Option.some.injEq,
        false_or, Prod.exists, exists_eq_right_right, exists_eq_right]
      rfl
  rw [hpre]
  have hemb : MeasurableEmbedding (Prod.map (Option.some : EuclideanSpace ℝ (Fin d) → _)
      (id : EuclideanSpace ℝ (Fin d) → _)) :=
    Option.measurableEmbedding_some.prodMap MeasurableEmbedding.id
  exact (Option.measurableSet_none.prod hs).union (hemb.measurableSet_image.mpr (hsome hs))

/-- Selected rescaling vectors from the first `k` epochs of a history `hist : Fin k → EpochOut`. -/
@[expose] noncomputable def ocsOfHist {d T S k : ℕ} (hist : Fin k → EpochOut d T S) :
    List (Option (EuclideanSpace ℝ (Fin d))) :=
  List.ofFn fun j : Fin k ↦ selectRescalingVector (hist j).2.2

/-- Current LP `A_k = applyRescalingsLP (ocsOfHist hist) A` after `k` epochs. -/
@[expose] noncomputable def histLP {d T S k : ℕ} (A : HomogeneousLP d)
    (hist : Fin k → EpochOut d T S) : HomogeneousLP d :=
  applyRescalingsLP (ocsOfHist hist) A

theorem ocsOfHist_eq_ofFn {d T S k : ℕ} (hist : Fin k → EpochOut d T S) :
    ocsOfHist hist = List.ofFn fun j : Fin k ↦ selectRescalingVector (hist j).2.2 := by rfl

theorem histLP_eq_applyRescalingsLP {d T S k : ℕ} (A : HomogeneousLP d)
    (hist : Fin k → EpochOut d T S) :
    histLP A hist = applyRescalingsLP (ocsOfHist hist) A := by rfl

/-- Measurability of `hist ↦ applyRescalingsRow (ocsOfHist hist) a`. -/
theorem measurable_applyRescalingsRow_hist {d T S : ℕ} (k : ℕ)
    (a : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun hist : Fin k → EpochOut d T S ↦
      applyRescalingsRow (ocsOfHist hist) a) := by
  have hgen : ∀ (m : ℕ) (f : Fin m → (Fin k → EpochOut d T S) →
        Option (EuclideanSpace ℝ (Fin d))) (hf : ∀ j, Measurable (f j))
      (g : (Fin k → EpochOut d T S) → EuclideanSpace ℝ (Fin d)) (hg : Measurable g),
      Measurable (fun hist ↦ applyRescalingsRow (List.ofFn fun j ↦ f j hist) (g hist)) := by
    intro m; induction m with
    | zero => intro f _ g hg; simpa [List.ofFn_zero, applyRescalingsRow] using hg
    | succ m ih =>
      intro f hf g hg
      have heq : (fun hist ↦ applyRescalingsRow (List.ofFn fun j : Fin (m + 1) ↦ f j hist)
          (g hist)) =
          fun hist ↦ applyRescalingsRow (List.ofFn fun j : Fin m ↦ f j.succ hist)
            (applyOptRescaleVec (f 0 hist) (g hist)) := by
        funext hist; rw [List.ofFn_succ, applyRescalingsRow]
      rw [heq]
      exact ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
        (fun hist ↦ applyOptRescaleVec (f 0 hist) (g hist))
        ((measurable_applyOptRescaleVec d).comp ((hf 0).prodMk hg))
  exact hgen k (fun j hist ↦ selectRescalingVector (hist j).2.2)
    (fun j ↦ measurable_selectRescalingVector.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j))))
    (fun _ ↦ a) measurable_const

/-- Abstract-`Ω` measurability of `mCount` on a finite list of measurable row functions. -/
theorem measurable_mCount_of_rows {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (rows : List (Ω → EuclideanSpace ℝ (Fin d))) (hrows : ∀ r ∈ rows, Measurable r)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable (fun ω ↦ (mCount (rows.map (· ω)) (x ω) : ℝ)) := by
  classical
  have hL : ∀ L : List (Ω → EuclideanSpace ℝ (Fin d)), (∀ r ∈ L, Measurable r) →
      Measurable (fun ω ↦
        ((L.map (· ω)).filter fun a ↦ decide (⟪normalizeVec a, x ω⟫ ≤ 0)).length) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons r tl ih =>
      intro hr
      have hr0 : Measurable r := hr r List.mem_cons_self
      have htl := ih fun s hs ↦ hr s (List.mem_cons_of_mem r hs)
      have hst : (fun ω ↦
          (((r :: tl).map (· ω)).filter fun a ↦ decide (⟪normalizeVec a, x ω⟫ ≤ 0)).length) =
          fun ω ↦ (if ⟪normalizeVec (r ω), x ω⟫ ≤ 0 then 1 else 0) +
            ((tl.map (· ω)).filter fun a ↦ decide (⟪normalizeVec a, x ω⟫ ≤ 0)).length := by
        funext ω; simp only [List.map_cons, List.filter_cons]
        by_cases h : ⟪normalizeVec (r ω), x ω⟫ ≤ 0
        · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hst]
      have hset : MeasurableSet {ω | ⟪normalizeVec (r ω), x ω⟫ ≤ 0} :=
        measurableSet_le (continuous_inner.measurable.comp
          (((measurable_normalizeVec d).comp hr0).prodMk hx)) measurable_const
      exact (Measurable.ite hset measurable_const measurable_const).add htl
  exact measurable_from_top.comp (hL rows hrows)

/-- Abstract-`Ω` measurability of `uAvgSafe` on a finite list of measurable row functions. -/
theorem measurable_uAvgSafe_of_rows {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (rows : List (Ω → EuclideanSpace ℝ (Fin d))) (hrows : ∀ r ∈ rows, Measurable r)
    (ν : ℝ) {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable (fun ω ↦ uAvgSafe (rows.map (· ω)) ν (x ω)) := by
  classical
  have hsum : ∀ L : List (Ω → EuclideanSpace ℝ (Fin d)), (∀ r ∈ L, Measurable r) →
      Measurable (fun ω ↦
        (((L.map (· ω)).filter fun a ↦ decide (⟪normalizeVec a, x ω⟫ ≤ 0)).map
          normalizeVec).sum) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons r tl ih =>
      intro hr
      have hr0 : Measurable r := hr r List.mem_cons_self
      have htl := ih fun s hs ↦ hr s (List.mem_cons_of_mem r hs)
      have hrn : Measurable (fun ω ↦ normalizeVec (r ω)) := (measurable_normalizeVec d).comp hr0
      have hst : (fun ω ↦
          ((((r :: tl).map (· ω)).filter fun a ↦ decide (⟪normalizeVec a, x ω⟫ ≤ 0)).map
            normalizeVec).sum) =
          fun ω ↦ (if ⟪normalizeVec (r ω), x ω⟫ ≤ 0 then normalizeVec (r ω) else 0) +
            (((tl.map (· ω)).filter fun a ↦ decide (⟪normalizeVec a, x ω⟫ ≤ 0)).map
              normalizeVec).sum := by
        funext ω; simp only [List.map_cons, List.filter_cons]
        by_cases h : ⟪normalizeVec (r ω), x ω⟫ ≤ 0 <;> simp [h]
      rw [hst]
      have hset : MeasurableSet {ω | ⟪normalizeVec (r ω), x ω⟫ ≤ 0} :=
        measurableSet_le (continuous_inner.measurable.comp (hrn.prodMk hx)) measurable_const
      exact (Measurable.ite hset hrn measurable_const).add htl
  exact (measurable_const.max (measurable_mCount_of_rows rows hrows hx)).inv.smul (hsum rows hrows)

/-- Abstract-`Ω` measurability of `rescalingDirectionSafe` on measurable row functions. -/
theorem measurable_rescalingDirectionSafe_of_rows {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (rows : List (Ω → EuclideanSpace ℝ (Fin d))) (hrows : ∀ r ∈ rows, Measurable r) (ν : ℝ)
    {xs : Ω → Fin T → EuclideanSpace ℝ (Fin d)} (hxs : ∀ t : Fin T, Measurable fun ω ↦ xs ω t)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    Measurable (fun ω ↦ rescalingDirectionSafe (rows.map (· ω)) ν (xs ω) (g ω)) := by
  classical
  have hwt : ∀ (r : Ω → EuclideanSpace ℝ (Fin d)), Measurable r →
      Measurable (fun ω ↦ rowWeightSafe (rows.map (· ω)) ν (xs ω) (r ω)) := by
    intro r hr
    have hrn : Measurable (fun ω ↦ normalizeVec (r ω)) := (measurable_normalizeVec d).comp hr
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
    have hset : MeasurableSet {ω | ⟪normalizeVec (r ω), xs ω t⟫ ≤ 0} :=
      measurableSet_le (continuous_inner.measurable.comp (hrn.prodMk (hxs t))) measurable_const
    have hmc := measurable_mCount_of_rows rows hrows (hxs t)
    exact Measurable.ite hset (measurable_const.max hmc).inv measurable_const
  have hL : ∀ L : List (Ω → EuclideanSpace ℝ (Fin d)), (∀ r ∈ L, Measurable r) →
      Measurable (fun ω ↦
        (((L.map (· ω)).filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g ω⟫)).map
          fun a ↦ rowWeightSafe (rows.map (· ω)) ν (xs ω) a • normalizeVec a).sum) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons r tl ih =>
      intro hr
      have hr0 : Measurable r := hr r List.mem_cons_self
      have htl := ih fun s hs ↦ hr s (List.mem_cons_of_mem r hs)
      have hrn : Measurable (fun ω ↦ normalizeVec (r ω)) := (measurable_normalizeVec d).comp hr0
      have hst : (fun ω ↦
          ((((r :: tl).map (· ω)).filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g ω⟫)).map
            fun a ↦ rowWeightSafe (rows.map (· ω)) ν (xs ω) a • normalizeVec a).sum) =
          fun ω ↦ (if 0 ≤ ⟪normalizeVec (r ω), g ω⟫ then
              rowWeightSafe (rows.map (· ω)) ν (xs ω) (r ω) • normalizeVec (r ω) else 0) +
            (((tl.map (· ω)).filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g ω⟫)).map
              fun a ↦ rowWeightSafe (rows.map (· ω)) ν (xs ω) a • normalizeVec a).sum := by
        funext ω; simp only [List.map_cons, List.filter_cons]
        by_cases h : 0 ≤ ⟪normalizeVec (r ω), g ω⟫ <;> simp [h]
      rw [hst]
      have hset : MeasurableSet {ω | 0 ≤ ⟪normalizeVec (r ω), g ω⟫} :=
        measurableSet_le measurable_const (continuous_inner.measurable.comp (hrn.prodMk hg))
      exact (Measurable.ite hset ((hwt r hr0).smul hrn) measurable_const).add htl
  exact hL rows hrows

/-- Helper: express `histLP A (h ω)` as `rows.map (· ω)` for measurable row functions. -/
theorem histLP_eq_rows_map {Ω : Type*} {d T S k : ℕ} (A : HomogeneousLP d)
    (h : Ω → Fin k → EpochOut d T S) (ω : Ω) :
    histLP A (h ω) =
      (A.map fun a (ω' : Ω) ↦ applyRescalingsRow (ocsOfHist (h ω')) a).map (· ω) := by
  simp only [histLP, applyRescalingsLP_eq_map, List.map_map]; rfl

theorem measurable_mCount_hist {Ω : Type*} [MeasurableSpace Ω] {d T S k : ℕ}
    (A : HomogeneousLP d) {h : Ω → Fin k → EpochOut d T S} (hh : Measurable h)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable (fun ω ↦ (mCount (histLP A (h ω)) (x ω) : ℝ)) := by
  simp_rw [histLP_eq_rows_map A h]
  refine measurable_mCount_of_rows _ (fun r hr ↦ ?_) hx
  rcases List.mem_map.mp hr with ⟨a, _, rfl⟩
  exact (measurable_applyRescalingsRow_hist k a).comp hh

theorem measurable_uAvgSafe_hist {Ω : Type*} [MeasurableSpace Ω] {d T S k : ℕ}
    (A : HomogeneousLP d) (ν : ℝ) {h : Ω → Fin k → EpochOut d T S} (hh : Measurable h)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable (fun ω ↦ uAvgSafe (histLP A (h ω)) ν (x ω)) := by
  simp_rw [histLP_eq_rows_map A h]
  refine measurable_uAvgSafe_of_rows _ (fun r hr ↦ ?_) ν hx
  rcases List.mem_map.mp hr with ⟨a, _, rfl⟩
  exact (measurable_applyRescalingsRow_hist k a).comp hh

theorem measurable_rescalingDirectionSafe_hist {Ω : Type*} [MeasurableSpace Ω] {d T S k : ℕ}
    (A : HomogeneousLP d) (ν : ℝ) {h : Ω → Fin k → EpochOut d T S} (hh : Measurable h)
    {xs : Ω → Fin T → EuclideanSpace ℝ (Fin d)} (hxs : ∀ t : Fin T, Measurable fun ω ↦ xs ω t)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    Measurable (fun ω ↦ rescalingDirectionSafe (histLP A (h ω)) ν (xs ω) (g ω)) := by
  simp_rw [histLP_eq_rows_map A h]
  refine measurable_rescalingDirectionSafe_of_rows _ (fun r hr ↦ ?_) ν hxs hg
  rcases List.mem_map.mp hr with ⟨a, _, rfl⟩
  exact (measurable_applyRescalingsRow_hist k a).comp hh

/-! ### Generic Adaptive Gaussian Chain: zCDP Privacy & Pushforward Identity -/

/-- Transparent measurable equivalence `((Fin j → E) × E) ≃ᵐ (Fin (j + 1) → E)` via `Fin.snoc`. -/
private def localSnocEquiv (E : Type*) [MeasurableSpace E] (j : ℕ) :
    ((Fin j → E) × E) ≃ᵐ (Fin (j + 1) → E) where
  toFun p := Fin.snoc (α := fun _ ↦ E) p.1 p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last j))
  left_inv p := by
    apply Prod.ext
    · funext i; simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · change Measurable (fun p : (Fin j → E) × E ↦
        Fin.snoc (α := fun _ ↦ E) p.1 p.2 (Fin.last j))
      simp only [Fin.snoc_last]
      exact measurable_snd
    · change Measurable (fun p : (Fin j → E) × E ↦
        Fin.snoc (α := fun _ ↦ E) p.1 p.2 r.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply r).comp measurable_fst
  measurable_invFun := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
    (measurable_pi_apply (Fin.last j))

/-- Measurable equivalence `(H × (Fin j → E)) × E ≃ᵐ H × (Fin (j + 1) → E)` appending `e` at
`Fin.last j`. -/
private def prodFinSnocEquiv (H E : Type*) [MeasurableSpace H] [MeasurableSpace E] (j : ℕ) :
    (H × (Fin j → E)) × E ≃ᵐ H × (Fin (j + 1) → E) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl H).prodCongr (localSnocEquiv E j))

/-- Single Gaussian transition kernel adding `N(0, σ² I_d)` noise to a measurable mean `f`. -/
private noncomputable def gaussStepKernel {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (σ : ℝ) :
    Kernel α (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.deterministic f hf |>.compProd (Kernel.const _ (gaussianNoise d σ))).map
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)

private theorem gaussStepKernel_apply {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (σ : ℝ) (a : α) :
    gaussStepKernel f hf σ a = (gaussianNoise d σ).map (f a + ·) := by
  ext s hs
  have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + p.2) := continuous_add.measurable
  rw [gaussStepKernel, Kernel.map_apply' _ hadd a hs, Kernel.compProd_apply (hadd hs),
      Kernel.deterministic_apply]
  simp only [Kernel.const_apply]
  rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hadd hs)),
      Measure.map_apply (measurable_const_add (f a)) hs]
  rfl

private instance instIsMarkovKernelGaussStep {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (σ : ℝ) :
    IsMarkovKernel (gaussStepKernel f hf σ) :=
  ⟨fun a ↦ by
    rw [gaussStepKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_add (f a)).aemeasurable).mpr
      inferInstance⟩

/-- Adaptive `m`-step Gaussian chain starting from a base measure `μ` on `H`. -/
private noncomputable def gaussChainMeasure {H : Type*} [MeasurableSpace H] {d : ℕ}
    (μ : Measure H) (f : (j : ℕ) → (H × (Fin j → EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d))
    (hf : ∀ j, Measurable (f j)) (σ : ℝ) :
    (m : ℕ) → Measure (H × (Fin m → EuclideanSpace ℝ (Fin d)))
  | 0 => μ.map (fun h ↦ (h, Fin.elim0))
  | j + 1 =>
      ((gaussChainMeasure μ f hf σ j).compProd (gaussStepKernel (f j) (hf j) σ)).map
        (prodFinSnocEquiv H (EuclideanSpace ℝ (Fin d)) j)

private theorem isProbabilityMeasure_gaussChainMeasure {H : Type*} [MeasurableSpace H] {d : ℕ}
    (μ : Measure H) [IsProbabilityMeasure μ]
    (f : (j : ℕ) → (H × (Fin j → EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ j, Measurable (f j)) (σ : ℝ) (m : ℕ) :
    IsProbabilityMeasure (gaussChainMeasure μ f hf σ m) := by
  induction m with
  | zero =>
    have hm : Measurable (fun h : H ↦ (h, (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d)))) :=
      measurable_id.prodMk measurable_const
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  | succ j ih =>
    exact (Measure.isProbabilityMeasure_map_iff
      (prodFinSnocEquiv H (EuclideanSpace ℝ (Fin d)) j).measurable.aemeasurable).mpr inferInstance

/-- Deterministic trajectory generated by `gaussChainMeasure` from noise `η : Fin m → ℝᵈ`. -/
private def gaussChainDet {H : Type*} {d : ℕ}
    (f : (j : ℕ) → (H × (Fin j → EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)) :
    (m : ℕ) → H → (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d))
  | 0, _, _ => Fin.elim0
  | j + 1, h, η =>
      let prev := gaussChainDet f j h (fun i ↦ η i.castSucc)
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) prev (f j (h, prev) + η (Fin.last j))

private theorem measurable_gaussChainDet {H : Type*} [MeasurableSpace H] {d : ℕ}
    (f : (j : ℕ) → (H × (Fin j → EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ j, Measurable (f j)) (m : ℕ) :
    Measurable (fun p : H × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      gaussChainDet f m p.1 p.2) := by
  induction m with
  | zero => exact measurable_const
  | succ j ih =>
    have hcast : Measurable (fun p : H × (Fin (j + 1) → EuclideanSpace ℝ (Fin d)) ↦
        (p.1, fun i : Fin j ↦ p.2 i.castSucc)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hprev : Measurable (fun p : H × (Fin (j + 1) → EuclideanSpace ℝ (Fin d)) ↦
        gaussChainDet f j p.1 (fun i ↦ p.2 i.castSucc)) := ih.comp hcast
    have hlast : Measurable (fun p : H × (Fin (j + 1) → EuclideanSpace ℝ (Fin d)) ↦
        f j (p.1, gaussChainDet f j p.1 (fun i ↦ p.2 i.castSucc)) + p.2 (Fin.last j)) :=
      ((hf j).comp (measurable_fst.prodMk hprev)).add
        ((measurable_pi_apply (Fin.last j)).comp measurable_snd)
    exact (localSnocEquiv (EuclideanSpace ℝ (Fin d)) j).measurable.comp
      (hprev.prodMk hlast)

/-- Pushforward identity for `gaussChainMeasure`: the `m`-step Gaussian chain equals the
pushforward of `μ × (N(0, σ² I_d))^m` under `(h, η) ↦ (h, gaussChainDet f m h η)`. -/
private theorem gaussChainMeasure_eq_map_prod {H : Type*} [MeasurableSpace H] {d : ℕ}
    (μ : Measure H) [IsProbabilityMeasure μ]
    (f : (j : ℕ) → (H × (Fin j → EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ j, Measurable (f j)) (σ : ℝ) (m : ℕ) :
    gaussChainMeasure μ f hf σ m =
      (μ.prod (Measure.pi fun _ : Fin m ↦ gaussianNoise d σ)).map
        (fun p ↦ (p.1, gaussChainDet f m p.1 p.2)) := by
  induction m with
  | zero =>
    ext s hs
    have hm1 : Measurable (fun h : H ↦ (h, (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d)))) :=
      measurable_id.prodMk measurable_const
    have hm2 : Measurable (fun p : H × (Fin 0 → EuclideanSpace ℝ (Fin d)) ↦
        (p.1, gaussChainDet f 0 p.1 p.2)) := measurable_fst.prodMk measurable_const
    rw [gaussChainMeasure, Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
    have hpre : (fun p : H × (Fin 0 → EuclideanSpace ℝ (Fin d)) ↦
        (p.1, gaussChainDet f 0 p.1 p.2)) ⁻¹' s =
        ((fun h : H ↦ (h, (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d)))) ⁻¹' s) ×ˢ Set.univ := by
      ext ⟨h, η⟩; simp [gaussChainDet]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  | succ j ih =>
    let E := EuclideanSpace ℝ (Fin d)
    have hpi_eq : (Measure.pi fun _ : Fin (j + 1) ↦ gaussianNoise d σ) =
        ((Measure.pi fun _ : Fin j ↦ gaussianNoise d σ).prod (gaussianNoise d σ)).map
          (localSnocEquiv E j) := by
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (j + 1) ↦ gaussianNoise d σ) (Fin.last j)
      have hcomp : (localSnocEquiv E j : (Fin j → E) × E → _) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ E) (Fin.last j)).symm ∘
            Prod.swap := by
        funext ⟨prev, z⟩; funext i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simp [localSnocEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [localSnocEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) measurable_swap,
          Measure.prod_swap, hmp.symm.map_eq]
    have hdet_j : Measurable (fun p : H × (Fin j → E) ↦ (p.1, gaussChainDet f j p.1 p.2)) :=
      measurable_fst.prodMk (measurable_gaussChainDet f hf j)
    have hdet_succ : Measurable (fun p : H × (Fin (j + 1) → E) ↦
        (p.1, gaussChainDet f (j + 1) p.1 p.2)) :=
      measurable_fst.prodMk (measurable_gaussChainDet f hf (j + 1))
    ext s hs
    have hpe := (prodFinSnocEquiv H E j).measurable
    rw [gaussChainMeasure, ih, Measure.map_apply hpe hs, Measure.compProd_apply (hpe hs),
        lintegral_map (Kernel.measurable_kernel_prodMk_left (hpe hs)) hdet_j]
    set S' : Set ((H × (Fin j → E)) × E) :=
      {q | (q.1.1, Fin.snoc (α := fun _ ↦ E) (gaussChainDet f j q.1.1 q.1.2)
        (f j (q.1.1, gaussChainDet f j q.1.1 q.1.2) + q.2)) ∈ s}
    have hS'_meas : MeasurableSet S' := by
      have hm : Measurable (fun q : (H × (Fin j → E)) × E ↦
          (q.1.1, Fin.snoc (α := fun _ ↦ E) (gaussChainDet f j q.1.1 q.1.2)
            (f j (q.1.1, gaussChainDet f j q.1.1 q.1.2) + q.2))) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((localSnocEquiv E j).measurable.comp
            (((measurable_gaussChainDet f hf j).comp measurable_fst).prodMk
              (((hf j).comp (hdet_j.comp measurable_fst)).add measurable_snd)))
      exact hm hs
    have hstep_eval : ∀ p : H × (Fin j → E),
        gaussStepKernel (f j) (hf j) σ (p.1, gaussChainDet f j p.1 p.2)
          (Prod.mk (p.1, gaussChainDet f j p.1 p.2) ⁻¹' (prodFinSnocEquiv H E j ⁻¹' s)) =
        (gaussianNoise d σ) (Prod.mk p ⁻¹' S') := by
      intro p
      rw [gaussStepKernel_apply,
          Measure.map_apply (measurable_const_add _) (measurable_prodMk_left (hpe hs))]
      rfl
    simp_rw [hstep_eval]
    rw [← Measure.prod_apply hS'_meas, Measure.map_apply hdet_succ hs, hpi_eq]
    have hprod_map : μ.prod (((Measure.pi fun _ : Fin j ↦ gaussianNoise d σ).prod
          (gaussianNoise d σ)).map (localSnocEquiv E j)) =
        ((μ.prod (Measure.pi fun _ : Fin j ↦ gaussianNoise d σ)).prod
          (gaussianNoise d σ)).map (prodFinSnocEquiv H E j) := by
      rw [← Measure.map_id (μ := μ),
          Measure.map_prod_map μ _ measurable_id (localSnocEquiv E j).measurable,
          Measure.map_id]
      have hassoc := (measurePreserving_prodAssoc μ
        (Measure.pi fun _ : Fin j ↦ gaussianNoise d σ) (gaussianNoise d σ)).map_eq
      rw [← hassoc, Measure.map_map
        (measurable_id.prodMap (localSnocEquiv E j).measurable)
        MeasurableEquiv.prodAssoc.measurable]
      rfl
    rw [hprod_map, Measure.map_apply hpe (hdet_succ hs)]
    congr 1; ext ⟨⟨h, η⟩, z⟩
    change (h, Fin.snoc (α := fun _ ↦ E) (gaussChainDet f j h η)
        (f j (h, gaussChainDet f j h η) + z)) ∈ s ↔
      (h, gaussChainDet f (j + 1) h (Fin.snoc (α := fun _ ↦ E) η z)) ∈ s
    have hcast : (fun i : Fin j ↦ Fin.snoc (α := fun _ ↦ E) η z i.castSucc) = η := by
      funext i; simp [Fin.snoc_castSucc]
    simp only [gaussChainDet, hcast, Fin.snoc_last]

/-- zCDP Rényi moment composition for `gaussChainMeasure`. -/
private theorem gaussChainMeasure_approxRenyiBound {H : Type*} [MeasurableSpace H] {d : ℕ}
    {μ ν : Measure H} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f₁ f₂ : (j : ℕ) → (H × (Fin j → EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)}
    (hf₁ : ∀ j, Measurable (f₁ j)) (hf₂ : ∀ j, Measurable (f₂ j))
    {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : ∀ j p, ‖f₁ j p - f₂ j p‖ ≤ Δ)
    {B : ℝ → ℝ≥0∞} (hinit : ApproxRenyiBound μ ν 0 B) (m : ℕ) :
    ApproxRenyiBound (gaussChainMeasure μ f₁ hf₁ σ m) (gaussChainMeasure ν f₂ hf₂ σ m) 0
      (fun t ↦ B t * ENNReal.ofReal (Real.exp (t * (t - 1) * (m : ℝ) * Δ ^ 2 / (2 * σ ^ 2)))) := by
  induction m with
  | zero =>
    let e0 : H ≃ᵐ H × (Fin 0 → EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun h ↦ (h, Fin.elim0)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨h, z⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
        measurable_toFun := measurable_id.prodMk measurable_const
        measurable_invFun := measurable_fst }
    simpa [gaussChainMeasure, e0] using hinit.map_equiv e0
  | succ j ih =>
    have := isProbabilityMeasure_gaussChainMeasure μ f₁ hf₁ σ j
    have := isProbabilityMeasure_gaussChainMeasure ν f₂ hf₂ σ j
    have hstep : KernelApproxRenyiBound (gaussStepKernel (f₁ j) (hf₁ j) σ)
        (gaussStepKernel (f₂ j) (hf₂ j) σ) 0
        (fun t ↦ ENNReal.ofReal (Real.exp (t * (t - 1) * Δ ^ 2 / (2 * σ ^ 2)))) :=
      kernelApproxRenyiBound_gaussian (hf₁ j) (hf₂ j) hσ (hΔ j)
    have hmap := (ih.compProd hstep).map_equiv (prodFinSnocEquiv H (EuclideanSpace ℝ (Fin d)) j)
    refine hmap.mono (by simp) fun t _ ↦ le_of_eq ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; push_cast; ring

/-- Product with an identical probability measure preserves `ApproxRenyiBound`. -/
private theorem approxRenyiBound_prod_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Measure β) [IsProbabilityMeasure π]
    {δ : ℝ≥0∞} {B : ℝ → ℝ≥0∞} (h : ApproxRenyiBound μ ν δ B) :
    ApproxRenyiBound (μ.prod π) (ν.prod π) δ B := by
  rw [← Measure.compProd_const, ← Measure.compProd_const]
  have hk := kernelApproxRenyiBound_of_dp (κ := Kernel.const α π) (η := Kernel.const α π)
    (ε := 0) (δ := 0) le_rfl le_rfl (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  simpa using h.compProd hk

/-! ### Stage 1: Adaptive `τ`-Epoch Safe-Denominator Gaussian Chain -/

/-- Phase 1 (`T` Perceptron steps) mean function on `(hist, xs_partial)`. -/
private noncomputable def percStepMean {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ) (j : ℕ)
    (p : (Fin k → EpochOut d T S) × (Fin j → EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  let x : EuclideanSpace ℝ (Fin d) :=
    if h : 0 < j then p.2 ⟨j - 1, by omega⟩ else 0
  x + uAvgSafe (histLP A p.1) ν x

private theorem measurable_percStepMean {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ) (j : ℕ) :
    Measurable (percStepMean (T := T) (S := S) (k := k) A ν j) := by
  unfold percStepMean
  split_ifs with h
  · have hx : Measurable (fun p : (Fin k → EpochOut d T S) ×
        (Fin j → EuclideanSpace ℝ (Fin d)) ↦ p.2 (⟨j - 1, by omega⟩ : Fin j)) :=
      (measurable_pi_apply (⟨j - 1, by omega⟩ : Fin j)).comp measurable_snd
    exact hx.add (measurable_uAvgSafe_hist A ν measurable_fst hx)
  · exact measurable_const.add (measurable_uAvgSafe_hist A ν measurable_fst measurable_const)

/-- Phase 3 (`S` rescaling probe steps) mean function on `(((hist, xNext), gs), cHat_partial)`. -/
private noncomputable def resStepMean {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ) (j : ℕ)
    (p : (((Fin k → EpochOut d T S) × (Fin T → EuclideanSpace ℝ (Fin d))) ×
        (Fin S → EuclideanSpace ℝ (Fin d))) × (Fin j → EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  if h : j < S then
    rescalingDirectionSafe (histLP A p.1.1.1) ν (xCur p.1.1.2) (p.1.2 ⟨j, h⟩)
  else 0

private theorem measurable_resStepMean {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ) (j : ℕ) :
    Measurable (resStepMean (T := T) (S := S) (k := k) A ν j) := by
  unfold resStepMean
  split_ifs with h
  · exact measurable_rescalingDirectionSafe_hist A ν
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (fun t ↦ (measurable_xCur t).comp
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      ((measurable_pi_apply (⟨j, h⟩ : Fin S)).comp (measurable_snd.comp measurable_fst))
  · exact measurable_const

/-- Measurable equivalence packing one completed epoch into `Fin (k + 1) → EpochOut d T S`. -/
private def packEpochEquiv (d T S k : ℕ) :
    ((((Fin k → EpochOut d T S) × (Fin T → EuclideanSpace ℝ (Fin d))) ×
        (Fin S → EuclideanSpace ℝ (Fin d))) ×
        (Fin S → EuclideanSpace ℝ (Fin d))) ≃ᵐ
      (Fin (k + 1) → EpochOut d T S) :=
  (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodAssoc).trans
    (localSnocEquiv (EpochOut d T S) k)

/-- Stage 1 adaptive `k`-epoch Gaussian transcript measure `stage1Measure T S σ θ ν A k`. -/
noncomputable def stage1Measure {d : ℕ} (T S : ℕ) (σ θ ν : ℝ) (A : HomogeneousLP d) :
    (k : ℕ) → Measure (Fin k → EpochOut d T S)
  | 0 => Measure.dirac Fin.elim0
  | k + 1 =>
      let μ1 := gaussChainMeasure (stage1Measure T S σ θ ν A k)
        (percStepMean A ν) (measurable_percStepMean A ν) σ T
      let μ2 := μ1.prod (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1)
      let μ3 := gaussChainMeasure μ2 (resStepMean A ν) (measurable_resStepMean A ν) θ S
      μ3.map (packEpochEquiv d T S k)

theorem isProbabilityMeasure_stage1Measure {d : ℕ} (T S : ℕ) (σ θ ν : ℝ)
    (A : HomogeneousLP d) (k : ℕ) :
    IsProbabilityMeasure (stage1Measure T S σ θ ν A k) := by
  induction k with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k ih =>
    have := isProbabilityMeasure_gaussChainMeasure (stage1Measure T S σ θ ν A k)
      (percStepMean A ν) (measurable_percStepMean A ν) σ T
    have := isProbabilityMeasure_gaussChainMeasure
      ((gaussChainMeasure (stage1Measure T S σ θ ν A k)
          (percStepMean A ν) (measurable_percStepMean A ν) σ T).prod
        (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1))
      (resStepMean A ν) (measurable_resStepMean A ν) θ S
    exact (Measure.isProbabilityMeasure_map_iff
      (packEpochEquiv d T S k).measurable.aemeasurable).mpr inferInstance

/-- Exact zCDP Rényi moment bound for `stage1Measure` over `k` epochs. -/
private theorem stage1Measure_approxRenyiBound {d : ℕ} {T S : ℕ} (hT : 0 < T)
    {σ θ ν : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hν : 0 < ν)
    {A A' : HomogeneousLP d} (hnb : ListNeighbor A A') (k : ℕ) :
    ApproxRenyiBound (stage1Measure T S σ θ ν A k) (stage1Measure T S σ θ ν A' k) 0
      (fun t ↦ ENNReal.ofReal (Real.exp (t * (t - 1) * (k : ℝ) *
        (2 * (T : ℝ) / σ ^ 2 + 2 * (S : ℝ) / θ ^ 2) / ν ^ 2))) := by
  induction k with
  | zero =>
    simpa [stage1Measure] using ApproxRenyiBound.refl (Measure.dirac (Fin.elim0 :
      Fin 0 → EpochOut d T S))
  | succ k ih =>
    have := isProbabilityMeasure_stage1Measure T S σ θ ν A k
    have := isProbabilityMeasure_stage1Measure T S σ θ ν A' k
    have hΔ1 : ∀ j p, ‖percStepMean (T := T) (S := S) (k := k) A ν j p -
        percStepMean A' ν j p‖ ≤ 2 / ν := by
      intro j p; unfold percStepMean
      split_ifs with hj <;>
        · rw [add_sub_add_left_eq_sub]
          exact uAvgSafe_sensitivity (listNeighbor_applyRescalingsLP _ hnb) hν _
    have h1 := gaussChainMeasure_approxRenyiBound (measurable_percStepMean A ν)
      (measurable_percStepMean A' ν) hσ hΔ1 ih T
    have := isProbabilityMeasure_gaussChainMeasure (stage1Measure T S σ θ ν A k)
      (percStepMean A ν) (measurable_percStepMean A ν) σ T
    have := isProbabilityMeasure_gaussChainMeasure (stage1Measure T S σ θ ν A' k)
      (percStepMean A' ν) (measurable_percStepMean A' ν) σ T
    have h2 := approxRenyiBound_prod_const
      (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1) h1
    have hΔ3 : ∀ j p, ‖resStepMean (T := T) (S := S) (k := k) A ν j p -
        resStepMean A' ν j p‖ ≤ 2 / ν := by
      intro j p; unfold resStepMean
      split_ifs with hj
      · exact rescalingDirectionSafe_sensitivity hT
          (listNeighbor_applyRescalingsLP _ hnb) hν _ _
      · rw [sub_self, norm_zero]; positivity
    have h3 := gaussChainMeasure_approxRenyiBound (measurable_resStepMean A ν)
      (measurable_resStepMean A' ν) hθ hΔ3 h2 S
    have := isProbabilityMeasure_gaussChainMeasure
      ((gaussChainMeasure (stage1Measure T S σ θ ν A k) (percStepMean A ν)
          (measurable_percStepMean A ν) σ T).prod (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1))
      (resStepMean (T := T) (S := S) (k := k) A ν) (measurable_resStepMean A ν) θ S
    have := isProbabilityMeasure_gaussChainMeasure
      ((gaussChainMeasure (stage1Measure T S σ θ ν A' k) (percStepMean A' ν)
          (measurable_percStepMean A' ν) σ T).prod (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1))
      (resStepMean (T := T) (S := S) (k := k) A' ν) (measurable_resStepMean A' ν) θ S
    refine (h3.map_equiv (packEpochEquiv d T S k)).mono le_rfl fun t _ ↦ le_of_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast
    have hσne : σ ≠ 0 := hσ.ne'
    have hθne : θ ≠ 0 := hθ.ne'
    have hνne : ν ≠ 0 := hν.ne'
    field_simp; ring

/-- Stage 1 `(ε / 2, δ)`-differential privacy for the Theorem 1.1 parameters. -/
theorem stage1Measure_dp {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    MeasDifferentiallyPrivate ListNeighbor
      (fun A : HomogeneousLP d ↦ stage1Measure (percT d) (percS d β)
        (percSigma d β) (percTheta d β) (percNu d ρ₀ ε δ β) A (percTau d ρ₀))
      (ε / 2) δ := by
  obtain ⟨hTpos, _, _, _, _, hσ0, hθ0, hν1, _, _⟩ :=
    percParams_pos hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1
  obtain ⟨hρz_pos, hbudget⟩ := percNu_zcdp_budget hd hρ0 hρ1 hε0 hε1 hδ0 hδ1 hβ0 hβ1
  set ρz : ℝ := (percTau d ρ₀ : ℝ) *
    (2 * (percT d : ℝ) / percSigma d β ^ 2 + 2 * (percS d β : ℝ) / percTheta d β ^ 2) /
    percNu d ρ₀ ε δ β ^ 2
  rw [measDifferentiallyPrivate_iff]
  intro A A' hnb S hS
  have := isProbabilityMeasure_stage1Measure (percT d) (percS d β)
    (percSigma d β) (percTheta d β) (percNu d ρ₀ ε δ β) A (percTau d ρ₀)
  have := isProbabilityMeasure_stage1Measure (percT d) (percS d β)
    (percSigma d β) (percTheta d β) (percNu d ρ₀ ε δ β) A' (percTau d ρ₀)
  have harb := stage1Measure_approxRenyiBound (S := percS d β) hTpos hσ0 hθ0
    (lt_of_lt_of_le zero_lt_one hν1) hnb (percTau d ρ₀)
  have hquad : ∀ t : ℝ, 1 < t →
      ENNReal.ofReal (Real.exp (t * (t - 1) * (percTau d ρ₀ : ℝ) *
        (2 * (percT d : ℝ) / percSigma d β ^ 2 + 2 * (percS d β : ℝ) / percTheta d β ^ 2) /
        percNu d ρ₀ ε δ β ^ 2)) ≤
      ENNReal.ofReal (Real.exp (ρz * (t - 1) + (2 * ρz) * (t - 1) ^ 2 / 2)) := by
    intro t _
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_))
    dsimp only [ρz]; ring
  have hdp := harb.to_dp_of_exp_quad (C₁ := ρz) (C₂ := 2 * ρz) (δ' := δ)
    (by positivity) hδ0 hδ1 hquad hS
  rw [add_zero] at hdp
  refine hdp.trans ?_
  rw [show 2 * (2 * ρz) * Real.log (1 / δ) = 4 * ρz * Real.log (1 / δ) by ring]
  gcongr

/-! ### Single-Epoch Deterministic Transition & Pushforward Identity -/

/-- Deterministic epoch output from current LP `A` and epoch noise `(η, (gs, γs))`. -/
@[expose] noncomputable def epochDet {d T S : ℕ} (A : HomogeneousLP d) (ν : ℝ)
    (ω : EpochNoise d T S) : EpochOut d T S :=
  let xNext : Fin T → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 (t.1 + 1)
  let cHat : Fin S → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ rescalingDirectionSafe A ν (xCur xNext) (ω.2.1 s) + ω.2.2 s
  (xNext, (ω.2.1, cHat))

theorem epochDet_fst {d T S : ℕ} (A : HomogeneousLP d) (ν : ℝ) (ω : EpochNoise d T S) :
    (epochDet A ν ω).1 = fun t ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 (t.1 + 1) := by rfl

theorem epochDet_snd_fst {d T S : ℕ} (A : HomogeneousLP d) (ν : ℝ) (ω : EpochNoise d T S) :
    (epochDet A ν ω).2.1 = ω.2.1 := by rfl

theorem epochDet_snd_snd {d T S : ℕ} (A : HomogeneousLP d) (ν : ℝ) (ω : EpochNoise d T S) :
    (epochDet A ν ω).2.2 =
      fun s ↦ rescalingDirectionSafe A ν (xCur (epochDet A ν ω).1) (ω.2.1 s) + ω.2.2 s := by rfl

/-- Restriction of `perceptronIterateGen` to a prefix `Fin m` agrees up to step `m`. -/
private theorem perceptronIterateGen_castSucc {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ k ≤ m, perceptronIterateGen f (fun i : Fin m ↦ η i.castSucc) k =
      perceptronIterateGen f η k
  | 0, _ => by rw [perceptronIterateGen_zero, perceptronIterateGen_zero]
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    rw [perceptronIterateGen_succ_of_lt _ _ hk_lt,
        perceptronIterateGen_succ_of_lt _ _ (Nat.lt_succ_of_lt hk_lt),
        perceptronIterateGen_castSucc f η k (Nat.le_of_lt hk_lt)]
    rfl

/-- Helper: `gaussChainDet (percStepMean A ν)` matches
`perceptronIterateGen (uAvgSafe (histLP A hist) ν)`. -/
private theorem gaussChainDet_percStepMean {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ)
    (hist : Fin k → EpochOut d T S) (m : ℕ) (η : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∀ t : Fin m, gaussChainDet (percStepMean (T := T) (S := S) (k := k) A ν) m hist η t =
      perceptronIterateGen (uAvgSafe (histLP A hist) ν) η (t.1 + 1) := by
  induction m with
  | zero => intro t; exact Fin.elim0 t
  | succ m ih =>
    intro t
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp only [gaussChainDet, Fin.snoc_last, Fin.val_last]
      have hprev : (if h : 0 < m then
            gaussChainDet (percStepMean (T := T) (S := S) (k := k) A ν) m hist
              (fun i ↦ η i.castSucc) ⟨m - 1, by omega⟩
          else 0) =
          perceptronIterateGen (uAvgSafe (histLP A hist) ν) η m := by
        split_ifs with hm
        · rw [ih (fun i ↦ η i.castSucc) ⟨m - 1, by omega⟩,
              show m - 1 + 1 = m by omega]
          exact perceptronIterateGen_castSucc _ η m le_rfl
        · have hm0 : m = 0 := by omega
          subst hm0; exact (perceptronIterateGen_zero _ _).symm
      rw [percStepMean]
      dsimp only
      rw [hprev, perceptronIterateGen_succ_of_lt _ _ (Nat.lt_succ_self m)]
      rfl
    · simp only [gaussChainDet, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [ih (fun r ↦ η r.castSucc) i]
      exact perceptronIterateGen_castSucc _ η (i.1 + 1) i.2

/-- `xCur` of `fun t ↦ perceptronIterateGen f η (t.1 + 1)` equals `perceptronIterateGen f η t.1`. -/
theorem xCur_perceptronIterateGen {d T : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    xCur (fun r : Fin T ↦ perceptronIterateGen f η (r.1 + 1)) t =
      perceptronIterateGen f η t.1 := by
  unfold xCur
  split_ifs with h
  · dsimp only; rw [show t.1 - 1 + 1 = t.1 by omega]
  · have ht0 : t.1 = 0 := by omega
    rw [ht0, perceptronIterateGen_zero]

/-- Helper: `gaussChainDet (resStepMean A ν)` matches `rescalingDirectionSafe + γs`. -/
private theorem gaussChainDet_resStepMean {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ)
    (q : ((Fin k → EpochOut d T S) × (Fin T → EuclideanSpace ℝ (Fin d))) ×
      (Fin S → EuclideanSpace ℝ (Fin d))) :
    ∀ m (hm : m ≤ S) (γs : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin m),
      gaussChainDet (resStepMean (T := T) (S := S) (k := k) A ν) m q γs s =
        rescalingDirectionSafe (histLP A q.1.1) ν (xCur q.1.2)
          (q.2 ⟨s.1, lt_of_lt_of_le s.2 hm⟩) + γs s := by
  intro m; induction m with
  | zero => intro _ _ s; exact Fin.elim0 s
  | succ m ih =>
    intro hm γs s
    refine Fin.lastCases ?_ (fun i ↦ ?_) s
    · simp only [gaussChainDet, Fin.snoc_last, Fin.val_last, resStepMean,
        show m < S by omega, ↓reduceDIte]
    · simp only [gaussChainDet, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih (by omega) (fun r ↦ γs r.castSucc) i

/-- Measurability of the single-epoch deterministic transition
`(hist, ω) ↦ Fin.snoc hist (epochDet ...)`. -/
theorem measurable_epochStepFn {d T S k : ℕ} (A : HomogeneousLP d) (ν : ℝ) :
    Measurable (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦
      Fin.snoc (α := fun _ ↦ EpochOut d T S) p.1 (epochDet (histLP A p.1) ν p.2)) := by
  have hxNext : Measurable (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦
      fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2.1 (t.1 + 1)) := by
    have heq : (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦
        fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2.1 (t.1 + 1)) =
        fun p ↦ gaussChainDet (percStepMean (T := T) (S := S) (k := k) A ν) T p.1 p.2.1 := by
      funext p; funext t; exact (gaussChainDet_percStepMean A ν p.1 T p.2.1 t).symm
    rw [heq]
    exact (measurable_gaussChainDet _ (measurable_percStepMean A ν) T).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hgs : Measurable (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦ p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hcHat : Measurable (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦
      fun s : Fin S ↦
        rescalingDirectionSafe (histLP A p.1) ν (xCur (fun t : Fin T ↦
          perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2.1 (t.1 + 1))) (p.2.2.1 s) +
        p.2.2.2 s) :=
    measurable_pi_iff.mpr fun s ↦
      (measurable_rescalingDirectionSafe_hist A ν measurable_fst
        (fun t ↦ (measurable_xCur t).comp hxNext)
        ((measurable_pi_apply s).comp hgs)).add
      ((measurable_pi_apply s).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (localSnocEquiv (EpochOut d T S) k).measurable.comp
    (measurable_fst.prodMk (hxNext.prodMk (hgs.prodMk hcHat)))

/-- Single-epoch pushforward identity for `stage1Measure`. -/
theorem stage1Measure_succ_eq_map {d : ℕ} (T S : ℕ) (σ θ ν : ℝ)
    (A : HomogeneousLP d) (k : ℕ) :
    stage1Measure T S σ θ ν A (k + 1) =
      ((stage1Measure T S σ θ ν A k).prod (epochNoiseMeasure d T S σ θ)).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ EpochOut d T S) p.1 (epochDet (histLP A p.1) ν p.2)) := by
  have := isProbabilityMeasure_stage1Measure T S σ θ ν A k
  set μk := stage1Measure T S σ θ ν A k
  set μη := Measure.pi fun _ : Fin T ↦ gaussianNoise d σ
  set μg := Measure.pi fun _ : Fin S ↦ gaussianNoise d 1
  set μγ := Measure.pi fun _ : Fin S ↦ gaussianNoise d θ
  have := isProbabilityMeasure_gaussChainMeasure μk (percStepMean A ν)
    (measurable_percStepMean A ν) σ T
  have h1 : gaussChainMeasure μk (percStepMean A ν) (measurable_percStepMean A ν) σ T =
      (μk.prod μη).map (fun p ↦
        (p.1, fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1))) := by
    rw [gaussChainMeasure_eq_map_prod]
    congr 1; funext ⟨hist, η⟩; refine Prod.ext rfl ?_
    funext t; exact gaussChainDet_percStepMean A ν hist T η t
  have hm1 : Measurable (fun p : (Fin k → EpochOut d T S) × (Fin T → EuclideanSpace ℝ (Fin d)) ↦
      (p.1, fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1))) := by
    have heq : (fun p : (Fin k → EpochOut d T S) × (Fin T → EuclideanSpace ℝ (Fin d)) ↦
        (p.1, fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1))) =
        fun p ↦ (p.1, gaussChainDet (percStepMean (T := T) (S := S) (k := k) A ν) T p.1 p.2) := by
      funext ⟨hist, η⟩; refine Prod.ext rfl ?_
      funext t; exact (gaussChainDet_percStepMean A ν hist T η t).symm
    rw [heq]
    exact measurable_fst.prodMk (measurable_gaussChainDet _ (measurable_percStepMean A ν) T)
  have hm3 : Measurable (fun q : (((Fin k → EpochOut d T S) ×
        (Fin T → EuclideanSpace ℝ (Fin d))) × (Fin S → EuclideanSpace ℝ (Fin d))) ×
        (Fin S → EuclideanSpace ℝ (Fin d)) ↦
      (q.1, gaussChainDet (resStepMean (T := T) (S := S) (k := k) A ν) S q.1 q.2)) :=
    measurable_fst.prodMk (measurable_gaussChainDet _ (measurable_resStepMean A ν) S)
  dsimp only [stage1Measure]
  rw [gaussChainMeasure_eq_map_prod, Measure.map_map (packEpochEquiv d T S k).measurable hm3, h1]
  have hprod2 : ((μk.prod μη).map (fun p ↦
        (p.1, fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1)))).prod
      μg = ((μk.prod μη).prod μg).map (Prod.map
        (fun p ↦ (p.1, fun t : Fin T ↦
          perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1))) id) := by
    rw [← Measure.map_id (μ := μg), Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id]
  have hprod3 : (((μk.prod μη).prod μg).map (Prod.map
        (fun p ↦ (p.1, fun t : Fin T ↦
          perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1))) id)).prod μγ =
      (((μk.prod μη).prod μg).prod μγ).map (Prod.map (Prod.map
        (fun p ↦ (p.1, fun t : Fin T ↦
          perceptronIterateGen (uAvgSafe (histLP A p.1) ν) p.2 (t.1 + 1))) id) id) := by
    rw [← Measure.map_id (μ := μγ),
        Measure.map_prod_map _ _ (hm1.prodMap measurable_id) measurable_id, Measure.map_id]
  rw [hprod2, hprod3,
      Measure.map_map ((packEpochEquiv d T S k).measurable.comp hm3)
        ((hm1.prodMap measurable_id).prodMap measurable_id)]
  let reassoc : (((Fin k → EpochOut d T S) × (Fin T → EuclideanSpace ℝ (Fin d))) ×
        (Fin S → EuclideanSpace ℝ (Fin d))) × (Fin S → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (Fin k → EpochOut d T S) × EpochNoise d T S :=
    MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving reassoc (((μk.prod μη).prod μg).prod μγ)
      (μk.prod (epochNoiseMeasure d T S σ θ)) := by
    unfold epochNoiseMeasure reassoc
    exact (measurePreserving_prodAssoc μk μη (μg.prod μγ)).comp
      (measurePreserving_prodAssoc (μk.prod μη) μg μγ)
  rw [← hmp.map_eq, Measure.map_map (measurable_epochStepFn A ν) reassoc.measurable]
  congr 1
  funext ⟨⟨⟨hist, η⟩, gs⟩, γs⟩
  change Fin.snoc (α := fun _ ↦ EpochOut d T S) hist
      ((fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A hist) ν) η (t.1 + 1)),
        (gs, gaussChainDet (resStepMean (T := T) (S := S) (k := k) A ν) S
          ((hist, fun t : Fin T ↦ perceptronIterateGen (uAvgSafe (histLP A hist) ν) η (t.1 + 1)),
            gs) γs)) =
    Fin.snoc (α := fun _ ↦ EpochOut d T S) hist (epochDet (histLP A hist) ν (η, (gs, γs)))
  congr 1
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext s
  exact gaussChainDet_resStepMean A ν _ S le_rfl γs s

end Papers.arxiv_2507_10946
