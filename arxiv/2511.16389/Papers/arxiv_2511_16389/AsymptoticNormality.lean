module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.AsymptoticNormalityHelpers
public import Papers.arxiv_2511_16389.BiasReducedBias
public import Papers.arxiv_2511_16389.SingleBandwidthCorollaries
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration

/-!
# Pointwise Asymptotic Normality of Bias-Reduced Functional Estimators

This module formalizes the pointwise asymptotic normality theorem (compiled Theorem 3.9 /
Appendix Theorem 3.8, `TheoAsymNorm`) for OLS bias-reduced functional kernel estimators
from Birke and Greger (`arXiv:2511.16389v1`) under standard Lean axioms.

## Main declarations & source correspondence

- `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedEst`: pointwise asymptotic normality
  (`biasreduct_check.2_eingereicht.tex`, Section 3.3, lines
  473--487, and Appendix A.3, lines 857--870) via deterministic-denominator Slutsky replacement
  and Lyapunov's central limit theorem with $\delta = 2$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Deterministic-Denominator Slutsky Replacement -/

section SlutskyReplacement

private lemma tendsto_sum_finset' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma local_kernel_centered_second_moment_le {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φn : ℝ → ℝ} {mΦ R_n D_n : E → ℝ}
    (hcv : IsCondVarVersion P X₀ (fun ω ↦ Φn (Y₀ ω)) (fun x ↦ mΦ x + R_n x) D_n)
    {χ : E} {r : ℝ} (hr : 0 < r) {γ₀ : ℝ} (_hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1)
    (hD_pos : 0 < D_n χ)
    (hmdiff_x : ∀ x : E, ‖x - χ‖ ≤ r → ((mΦ x + R_n x) - mΦ χ) ^ 2 ≤ (3 * γ₀) * D_n χ)
    (hD_loc : ∀ x : E, ‖x - χ‖ ≤ r → |D_n x - D_n χ| ≤ 1 * D_n χ) :
    ∫ ω, ((Φn (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / r)) ^ 2 ∂P ≤
      K 0 ^ 2 * (5 * D_n χ) * smallBallProb P X₀ χ r := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / r)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let U₀ : Ω → ℝ := fun ω ↦ (Φn (Y₀ ω) - mΦ χ) * gX (X₀ ω)
  have hU₀_L2 : MemLp U₀ 2 P := (hcv.2.1.sub (memLp_const _)).of_le_mul
    (((hcv.2.1.sub (memLp_const _)).aestronglyMeasurable).mul
      (hgX_meas.comp hX₀).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm, abs_of_nonneg (hK.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hK.le_zero _) (abs_nonneg _))
  let ball : Set Ω := {ω | ‖X₀ ω - χ‖ ≤ r}
  have hball_meas : MeasurableSet ball :=
    measurableSet_le ((continuous_sub_right χ).norm.measurable.comp hX₀) measurable_const
  let m_n : E → ℝ := fun x ↦ mΦ x + R_n x
  have hZ_split : (fun ω ↦ (Φn (Y₀ ω) - mΦ χ) ^ 2 * ball.indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun ω ↦ ((Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2 + 2 * (Φn (Y₀ ω) - m_n (X₀ ω)) * (m_n (X₀ ω) - mΦ χ) +
        (m_n (X₀ ω) - mΦ χ) ^ 2) * ball.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; dsimp [m_n]; ring
  have hw_meas : Measurable (fun x : E ↦ if ‖x - χ‖ ≤ r then (m_n x - mΦ χ) else 0) :=
    Measurable.ite (measurableSet_le ((continuous_sub_right χ).norm.measurable) measurable_const)
      (hcv.1.2.1.sub measurable_const) measurable_const
  have hw_bdd : ∀ x, |if ‖x - χ‖ ≤ r then (m_n x - mΦ χ) else 0| ≤
      Real.sqrt (3 * γ₀ * D_n χ) := fun x ↦ by
    split_ifs with hx
    · rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt (hmdiff_x x hx)
    · rw [abs_zero]; exact Real.sqrt_nonneg _
  have hcross_zero : ∫ ω, (Φn (Y₀ ω) - m_n (X₀ ω)) *
      (if ‖X₀ ω - χ‖ ≤ r then (m_n (X₀ ω) - mΦ χ) else 0) ∂P = 0 := by
    have hc : (fun ω ↦ (Φn (Y₀ ω) - m_n (X₀ ω)) *
          (if ‖X₀ ω - χ‖ ≤ r then (m_n (X₀ ω) - mΦ χ) else 0)) =
        fun ω ↦ Φn (Y₀ ω) * (if ‖X₀ ω - χ‖ ≤ r then (m_n (X₀ ω) - mΦ χ) else 0) -
          m_n (X₀ ω) * (if ‖X₀ ω - χ‖ ≤ r then (m_n (X₀ ω) - mΦ χ) else 0) := by
      ext ω; ring
    obtain ⟨hi1, hi2⟩ := hcv.1.integrable_mul_comp hX₀ hw_meas ⟨_, hw_bdd⟩
    rw [hc, integral_sub hi1 hi2, hcv.1.integral_mul_comp hX₀ hw_meas ⟨_, hw_bdd⟩, sub_self]
  have hD_pull : ∫ ω, (Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2 *
      ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ (2 * D_n χ) * smallBallProb P X₀ χ r := by
    let wD : E → ℝ := fun x ↦ if ‖x - χ‖ ≤ r then 1 else 0
    have hwD_meas : Measurable wD :=
      Measurable.ite (measurableSet_le ((continuous_sub_right χ).norm.measurable)
        measurable_const) measurable_const measurable_const
    have heq_ind : ∀ ω, ball.indicator (fun _ ↦ (1 : ℝ)) ω = wD (X₀ ω) := by
      intro ω; dsimp [ball, wD]; by_cases hω : ‖X₀ ω - χ‖ ≤ r <;> simp [hω]
    simp_rw [heq_ind]
    rw [hcv.integral_sub_sq_mul_comp hX₀ hwD_meas ⟨1, fun x ↦ by
      dsimp [wD]; split_ifs <;> norm_num⟩]
    have hconst_int : ∫ ω, (2 * D_n χ) * wD (X₀ ω) ∂P =
        (2 * D_n χ) * smallBallProb P X₀ χ r := by
      rw [integral_const_mul]
      simp_rw [← heq_ind]
      rw [integral_indicator hball_meas, setIntegral_const, smul_eq_mul, mul_one,
        smallBallProb_apply]
    rw [← hconst_int]
    refine integral_mono
      (hcv.2.2.integrable_mul_comp hX₀ hwD_meas ⟨1, fun x ↦ by
        dsimp [wD]; split_ifs <;> norm_num⟩).2
      ((integrable_const (2 * D_n χ)).indicator hball_meas |>.congr
        (.of_forall fun ω ↦ by
          dsimp [wD]; by_cases hω : ‖X₀ ω - χ‖ ≤ r <;> simp [ball, hω])) fun ω ↦ ?_
    dsimp [wD]
    by_cases hω : ‖X₀ ω - χ‖ ≤ r
    · simp only [hω, ↓reduceIte, mul_one]
      have hd := hD_loc (X₀ ω) hω
      linarith [abs_sub_le_iff.mp hd]
    · simp [hω]
  have hZ_L2 : MemLp (fun ω ↦ Φn (Y₀ ω) - m_n (X₀ ω)) 2 P :=
    hcv.2.1.sub ((hcv.2.1.condExp one_le_two).ae_eq hcv.1.2.2)
  have hterm1_int : Integrable (fun ω ↦ (Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2 *
      ball.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    have hc : (fun ω ↦ (Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2 * ball.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ball.indicator (fun ω ↦ (Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2) := by
      ext ω; by_cases hω : ω ∈ ball <;> simp [hω]
    rw [hc]; exact hZ_L2.integrable_sq.indicator hball_meas
  have hterm2_int : Integrable (fun ω ↦ 2 * (Φn (Y₀ ω) - m_n (X₀ ω)) *
      (m_n (X₀ ω) - mΦ χ) * ball.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    have hc : (fun ω ↦ 2 * (Φn (Y₀ ω) - m_n (X₀ ω)) * (m_n (X₀ ω) - mΦ χ) *
          ball.indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun ω ↦ 2 * ((Φn (Y₀ ω) - m_n (X₀ ω)) *
          (if ‖X₀ ω - χ‖ ≤ r then (m_n (X₀ ω) - mΦ χ) else 0)) := by
      ext ω; by_cases hω : ω ∈ ball
      · have hx : ‖X₀ ω - χ‖ ≤ r := hω
        simp [hω, hx]; ring
      · have hx : ¬ ‖X₀ ω - χ‖ ≤ r := hω
        simp [hω, hx]
    rw [hc]
    obtain ⟨hi1, hi2⟩ := hcv.1.integrable_mul_comp hX₀ hw_meas ⟨_, hw_bdd⟩
    exact ((hi1.sub hi2).congr (.of_forall fun ω ↦ by dsimp [m_n]; ring)).const_mul 2
  have hterm3_int : Integrable (fun ω ↦ (m_n (X₀ ω) - mΦ χ) ^ 2 *
      ball.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    have hm_L2 : MemLp (fun ω ↦ m_n (X₀ ω)) 2 P :=
      (hcv.2.1.condExp one_le_two).ae_eq hcv.1.2.2
    have hc : (fun ω ↦ (m_n (X₀ ω) - mΦ χ) ^ 2 * ball.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ball.indicator (fun ω ↦ (m_n (X₀ ω) - mΦ χ) ^ 2) := by
      ext ω; by_cases hω : ω ∈ ball <;> simp [hω]
    rw [hc]; exact (hm_L2.sub (memLp_const _)).integrable_sq.indicator hball_meas
  have hterm2_val : ∫ ω, 2 * (Φn (Y₀ ω) - m_n (X₀ ω)) *
      (m_n (X₀ ω) - mΦ χ) * ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 0 := by
    have hc : (fun ω ↦ 2 * (Φn (Y₀ ω) - m_n (X₀ ω)) * (m_n (X₀ ω) - mΦ χ) *
          ball.indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun ω ↦ 2 * ((Φn (Y₀ ω) - m_n (X₀ ω)) *
          (if ‖X₀ ω - χ‖ ≤ r then (m_n (X₀ ω) - mΦ χ) else 0)) := by
      ext ω; by_cases hω : ω ∈ ball
      · have hx : ‖X₀ ω - χ‖ ≤ r := hω
        simp [hω, hx]; ring
      · have hx : ¬ ‖X₀ ω - χ‖ ≤ r := hω
        simp [hω, hx]
    rw [hc, integral_const_mul, hcross_zero, mul_zero]
  have hterm3_le : ∫ ω, (m_n (X₀ ω) - mΦ χ) ^ 2 *
      ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
      (3 * γ₀ * D_n χ) * smallBallProb P X₀ χ r := by
    have hconst : ∫ ω, (3 * γ₀ * D_n χ) * ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        (3 * γ₀ * D_n χ) * smallBallProb P X₀ χ r := by
      rw [integral_const_mul, integral_indicator hball_meas, setIntegral_const, smul_eq_mul,
        mul_one, smallBallProb_apply]
    rw [← hconst]
    refine integral_mono hterm3_int
      ((integrable_const (3 * γ₀ * D_n χ)).indicator hball_meas |>.congr
        (.of_forall fun ω ↦ by by_cases hω : ω ∈ ball <;> simp [hω])) fun ω ↦ ?_
    by_cases hω : ω ∈ ball
    · simp only [Set.indicator_of_mem hω, mul_one]
      exact hmdiff_x (X₀ ω) hω
    · simp [hω]
  have hZ_ball_le : ∫ ω, (Φn (Y₀ ω) - mΦ χ) ^ 2 *
      ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
      (5 * D_n χ) * smallBallProb P X₀ χ r := by
    rw [hZ_split]
    have hsplit_int : ∫ ω, ((Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2 +
          2 * (Φn (Y₀ ω) - m_n (X₀ ω)) * (m_n (X₀ ω) - mΦ χ) +
          (m_n (X₀ ω) - mΦ χ) ^ 2) * ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        (∫ ω, (Φn (Y₀ ω) - m_n (X₀ ω)) ^ 2 * ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) +
          (∫ ω, 2 * (Φn (Y₀ ω) - m_n (X₀ ω)) * (m_n (X₀ ω) - mΦ χ) *
            ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) +
          (∫ ω, (m_n (X₀ ω) - mΦ χ) ^ 2 * ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) := by
      have h12 := integral_add hterm1_int hterm2_int
      have h123 := integral_add (hterm1_int.add hterm2_int) hterm3_int
      dsimp only [Pi.add_apply] at h12 h123
      rw [← h12, ← h123]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      ring
    rw [hsplit_int, hterm2_val, add_zero]
    have hL_nn : 0 ≤ smallBallProb P X₀ χ r := smallBallProb_nonneg P X₀ χ r
    have h3 : (3 * γ₀ * D_n χ) * smallBallProb P X₀ χ r ≤ (3 * D_n χ) * smallBallProb P X₀ χ r :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL_nn
    linarith [hD_pull, hterm3_le, h3]
  have hZ_ball_int : Integrable (fun ω ↦ (Φn (Y₀ ω) - mΦ χ) ^ 2 *
      ball.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    have hc : (fun ω ↦ (Φn (Y₀ ω) - mΦ χ) ^ 2 * ball.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ball.indicator (fun ω ↦ (Φn (Y₀ ω) - mΦ χ) ^ 2) := by
      ext ω; by_cases hω : ω ∈ ball <;> simp [hω]
    rw [hc]; exact (hcv.2.1.sub (memLp_const _)).integrable_sq.indicator hball_meas
  calc ∫ ω, U₀ ω ^ 2 ∂P
      ≤ ∫ ω, K 0 ^ 2 * ((Φn (Y₀ ω) - mΦ χ) ^ 2 *
          ball.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P := by
        refine integral_mono hU₀_L2.integrable_sq (hZ_ball_int.const_mul _) fun ω ↦ ?_
        dsimp only [U₀, gX]
        by_cases hω : ω ∈ ball
        · rw [Set.indicator_of_mem hω, mul_one, mul_pow, mul_comm (K 0 ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2) (sq_nonneg _)
        · have hx : 1 < ‖X₀ ω - χ‖ / r := by
            rw [one_lt_div hr]; exact not_le.mp hω
          rw [Set.indicator_of_notMem hω, hK.1 _ fun hm ↦ hx.not_ge hm.2]; simp
    _ = K 0 ^ 2 * ∫ ω, (Φn (Y₀ ω) - mΦ χ) ^ 2 *
          ball.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := integral_const_mul _ _
    _ ≤ K 0 ^ 2 * ((5 * D_n χ) * smallBallProb P X₀ χ r) :=
        mul_le_mul_of_nonneg_left hZ_ball_le (sq_nonneg _)
    _ = K 0 ^ 2 * (5 * D_n χ) * smallBallProb P X₀ χ r := by ring

private lemma fHat_chebyshev_le {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {c : ℝ} (hc : 1 ≤ c)
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) :
    ∀ᶠ n : ℕ in atTop, ∀ η > 0,
      P.real {ω | η ≤
        |(((n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / (c * h₀ n)) ∂P)⁻¹ *
          ∑ l : Fin n, K (‖X l ω - χ‖ / (c * h₀ n))) - 1|} ≤
        η⁻¹ ^ 2 * (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hX_id : ∀ k, IdentDistrib (X k) X₀ P P := fun k ↦ (hid k).comp measurable_fst
  filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, hL⟩ η hη
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < c * h₀ n := mul_pos hc_pos (hb.1 n)
  have hLi : smallBallProb P X₀ χ (h₀ n) ≤ smallBallProb P X₀ χ (c * h₀ n) :=
    smallBallProb_mono P X₀ χ (by nlinarith only [hc, hb.1 n])
  have hLi_pos : 0 < smallBallProb P X₀ χ (c * h₀ n) := hL.trans_le hLi
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / (c * h₀ n))
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let μK : ℝ := ∫ ω', gX (X₀ ω') ∂P
  let fH : Ω → ℝ := fun ω ↦ ((n : ℝ) * μK)⁻¹ * ∑ l : Fin n, gX (X l ω)
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh_pos
  have hμ_pos : 0 < μK := (mul_pos hK.2.2.1 hLi_pos).trans_le hμ_bds.1
  let V : Fin n → Ω → ℝ := fun k ω ↦ gX (X k ω) - μK
  have hV_indep : iIndepFun V P :=
    ((hindep.precomp Fin.val_injective).comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst).comp
      (fun _ x ↦ gX x - μK) fun _ ↦ hgX_meas.sub measurable_const
  have hV_L2 : ∀ k : Fin n, MemLp (V k) 2 P := fun k ↦
    MemLp.of_bound ((hgX_meas.comp (hX_meas k)).sub measurable_const).aestronglyMeasurable
      (K 0 + μK) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith only [hK.nonneg (‖X k ω - χ‖ / (c * h₀ n)), hK.pos_zero],
           by linarith only [hK.le_zero (‖X k ω - χ‖ / (c * h₀ n)), hμ_pos]⟩)
  have hV_mean : ∀ k : Fin n, ∫ ω, V k ω ∂P = 0 := fun k ↦ by
    have hgi : Integrable (fun ω ↦ gX (X k ω)) P :=
      Integrable.of_bound (hgX_meas.comp (hX_meas k)).aestronglyMeasurable (K 0)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hgi_eq : ∫ ω, gX (X k ω) ∂P = μK := ((hX_id k).comp hgX_meas).integral_eq
    rw [show V k = fun ω ↦ gX (X k ω) - μK from rfl,
      integral_sub hgi (integrable_const _), hgi_eq,
      integral_const, probReal_univ, one_smul, sub_self]
  have hf_sub : (fun ω ↦ fH ω - 1) = fun ω ↦ ((n : ℝ) * μK)⁻¹ * ∑ k : Fin n, V k ω := by
    ext ω; dsimp [fH, V]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hμ_ne : μK ≠ 0 := hμ_pos.ne'
    field_simp
  have hf_L2 : MemLp (fun ω ↦ fH ω - 1) 2 P :=
    hf_sub ▸ (memLp_finsetSum Finset.univ fun k _ ↦ hV_L2 k).const_mul _
  have hf_sq_le : ∫ ω, (fH ω - 1) ^ 2 ∂P ≤
      K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
    have hpair : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ∫ ω, V k₁ ω * V k₂ ω ∂P = 0 := fun k₁ k₂ hne ↦ by
      rw [(hV_indep.indepFun hne).integral_fun_mul_eq_mul_integral
        (hV_L2 k₁).aestronglyMeasurable (hV_L2 k₂).aestronglyMeasurable, hV_mean k₁, zero_mul]
    have hexp : (fun ω ↦ (∑ k : Fin n, V k ω) ^ 2) =
        fun ω ↦ ∑ k₁ : Fin n, ∑ k₂ : Fin n, V k₁ ω * V k₂ ω := by
      ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hint_kk : ∀ k₁ k₂ : Fin n, Integrable (fun ω ↦ V k₁ ω * V k₂ ω) P :=
      fun k₁ k₂ ↦ (hV_L2 k₁).integrable_mul (hV_L2 k₂)
    have hsum_sq : ∫ ω, (∑ k : Fin n, V k ω) ^ 2 ∂P ≤
        (n : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ (c * h₀ n) := by
      rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_kk k₁ k₂]
      have hdiag : ∑ k₁ : Fin n, ∫ ω, ∑ k₂ : Fin n, V k₁ ω * V k₂ ω ∂P =
          ∑ k : Fin n, ∫ ω, V k ω ^ 2 ∂P := Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_finsetSum _ fun k₂ _ ↦ hint_kk k k₂,
          Finset.sum_eq_single k (fun k₂ _ hne ↦ hpair k k₂ hne.symm) (by simp)]
        exact integral_congr_ae (.of_forall fun ω ↦ (sq (V k ω)).symm)
      rw [hdiag]
      have hk_le : ∀ k : Fin n, ∫ ω, V k ω ^ 2 ∂P ≤
          K 0 ^ 2 * smallBallProb P X₀ χ (c * h₀ n) := fun k ↦ by
        have hgi : Integrable (fun ω ↦ gX (X k ω)) P :=
          Integrable.of_bound (hgX_meas.comp (hX_meas k)).aestronglyMeasurable (K 0)
            (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
        have hgi2 : Integrable (fun ω ↦ gX (X k ω) ^ 2) P :=
          Integrable.of_bound ((hgX_meas.pow_const 2).comp (hX_meas k)).aestronglyMeasurable
            (K 0 ^ 2) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
        have hlin : Integrable (fun ω ↦ 2 * μK * gX (X k ω) - μK ^ 2) P :=
          (hgi.const_mul _).sub (integrable_const _)
        have hlin_val : ∫ ω, (2 * μK * gX (X k ω) - μK ^ 2) ∂P = μK ^ 2 := by
          have hgi_eq : ∫ ω, gX (X k ω) ∂P = μK := ((hX_id k).comp hgX_meas).integral_eq
          rw [integral_sub (hgi.const_mul _) (integrable_const _), integral_const_mul,
            hgi_eq, integral_const, probReal_univ, one_smul]; ring
        have hveq : (fun ω ↦ V k ω ^ 2) =
            fun ω ↦ gX (X k ω) ^ 2 - (2 * μK * gX (X k ω) - μK ^ 2) := by ext ω; dsimp [V]; ring
        have hgi2_eq : ∫ ω, gX (X k ω) ^ 2 ∂P = ∫ ω, gX (X₀ ω) ^ 2 ∂P :=
          ((hX_id k).comp (hgX_meas.pow_const 2)).integral_eq
        rw [hveq, integral_sub hgi2 hlin, hlin_val, hgi2_eq]
        linarith only [sq_nonneg μK, hμ_bds.2.2]
      exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
    have hf_sub_sq : (fun ω ↦ (fH ω - 1) ^ 2) =
        fun ω ↦ (((n : ℝ) * μK)⁻¹) ^ 2 * (∑ k : Fin n, V k ω) ^ 2 := by
      ext ω; rw [congrFun hf_sub ω, mul_pow]
    rw [hf_sub_sq, integral_const_mul]
    calc (((n : ℝ) * μK)⁻¹) ^ 2 * ∫ ω, (∑ k : Fin n, V k ω) ^ 2 ∂P
        ≤ (((n : ℝ) * μK)⁻¹) ^ 2 *
            ((n : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ (c * h₀ n)) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ ≤ (((n : ℝ) * (K 1 * smallBallProb P X₀ χ (c * h₀ n)))⁻¹) ^ 2 *
            ((n : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ (c * h₀ n)) := by
          refine mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hn_pos hμ_pos).le) ?_ 2)
            (mul_nonneg (mul_nonneg hn_pos.le (sq_nonneg _)) hLi_pos.le)
          exact inv_anti₀ (mul_pos hn_pos (mul_pos hK.2.2.1 hLi_pos))
            (mul_le_mul_of_nonneg_left hμ_bds.1 hn_pos.le)
      _ = K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (c * h₀ n))) := by
          have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
          have hLi_ne : smallBallProb P X₀ χ (c * h₀ n) ≠ 0 := hLi_pos.ne'
          field_simp
      _ ≤ K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) :=
          div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (sq_pos_of_pos hK.2.2.1) (mul_pos hn_pos hL))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLi hn_pos.le) (sq_nonneg _))
  exact (measureReal_abs_ge_le hf_L2 hη).trans (mul_le_mul_of_nonneg_left hf_sq_le (sq_nonneg _))

private lemma eCent_var_and_mean_bounds {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {c : ℝ} (hc : 1 ≤ c)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) (hmΦ_cont : ContinuousAt mΦ χ)
    {cD : ℝ} (hcD_pos : 0 < cD) (hD_ev : ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : Tendsto (fun n ↦ R n χ ^ 2 / D n χ) atTop (𝓝 0))
    {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1) :
    ∃ Ce ≥ 0, ∀ᶠ n : ℕ in atTop,
      (∫ ω, (Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((((n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / (c * h₀ n)) ∂P)⁻¹ *
            ∑ k : Fin n, (Φ n (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / (c * h₀ n))) -
            ∫ u, ((n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / (c * h₀ n)) ∂P)⁻¹ *
              ∑ k : Fin n, (Φ n (Y k u) - mΦ χ) * K (‖X k u - χ‖ / (c * h₀ n)) ∂P)) ^ 2 ∂P ≤ Ce) ∧
        (Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
            |∫ u, ((n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / (c * h₀ n)) ∂P)⁻¹ *
              ∑ k : Fin n, (Φ n (Y k u) - mΦ χ) * K (‖X k u - χ‖ / (c * h₀ n)) ∂P|) ^ 2 *
          (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) ≤
          3 * γ₀ * (K 0 ^ 2 / K 1 ^ 2) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hγ3_pos : 0 < γ₀ / 3 := div_pos hγ₀_pos (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hm_loc⟩ := Metric.continuousAt_iff.mp hmΦ_cont
    (Real.sqrt (cD * (γ₀ / 3))) (Real.sqrt_pos.mpr (mul_pos hcD_pos hγ3_pos))
  obtain ⟨δ₂, hδ₂_pos, hR_loc⟩ := hR_var (γ₀ / 3) hγ3_pos
  obtain ⟨δ₃, hδ₃_pos, hD_loc⟩ := hD_cont 1 zero_lt_one
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  let Ce : ℝ := (K 0 ^ 2 / K 1 ^ 2) * 9
  refine ⟨Ce, mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num), ?_⟩
  filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hR_loc, hD_loc,
    hR_chi.eventually (gt_mem_nhds hγ3_pos),
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 (δ / c) (div_pos hδ_pos hc_pos))]
    with n ⟨hn1, hL⟩ hDn_pos hRn_loc hDn_loc hRχ_lt hh_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
  have hh₀ : 0 < h₀ n := hb.1 n
  have hh_pos : 0 < c * h₀ n := mul_pos hc_pos hh₀
  have hCih_lt : c * h₀ n < δ := by
    have hd : dist (h₀ n) 0 < δ / c := hh_lt
    rwa [Real.dist_eq, sub_zero, abs_of_pos hh₀, lt_div_iff₀' hc_pos] at hd
  have hLi : smallBallProb P X₀ χ (h₀ n) ≤ smallBallProb P X₀ χ (c * h₀ n) :=
    smallBallProb_mono P X₀ χ (by nlinarith only [hc, hh₀])
  have hLi_pos : 0 < smallBallProb P X₀ χ (c * h₀ n) := hL.trans_le hLi
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / (c * h₀ n))
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let α : ℝ := Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)
  let μK : ℝ := ∫ ω', gX (X₀ ω') ∂P
  let eC : Ω → ℝ := fun ω ↦ ((n : ℝ) * μK)⁻¹ * ∑ k : Fin n, (Φ n (Y k ω) - mΦ χ) * gX (X k ω)
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh_pos
  have hμ_pos : 0 < μK := (mul_pos hK.2.2.1 hLi_pos).trans_le hμ_bds.1
  let U : ℕ → Ω → ℝ := fun k ω ↦ (Φ n (Y k ω) - mΦ χ) * gX (X k ω)
  let U₀ : Ω → ℝ := fun ω ↦ (Φ n (Y₀ ω) - mΦ χ) * gX (X₀ ω)
  have hU₀_L2 : MemLp U₀ 2 P :=
    ((hcv n).2.1.sub (memLp_const _)).of_le_mul
      ((((hΦ_meas n).comp hY₀).sub measurable_const).aestronglyMeasurable.mul
        (hgX_meas.comp hX₀).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm, abs_of_nonneg (hK.nonneg _)]
        exact mul_le_mul_of_nonneg_right (hK.le_zero _) (abs_nonneg _))
  have hU_id : ∀ k : Fin n, IdentDistrib (U k) U₀ P P := fun k ↦
    (hid k).comp (((hΦ_meas n |>.comp measurable_snd).sub measurable_const).mul
      (hgX_meas.comp measurable_fst))
  have hUk_L2 : ∀ k : Fin n, MemLp (U k) 2 P := fun k ↦ (hU_id k).symm.memLp_snd hU₀_L2
  have hmean_e : ∫ ω', eC ω' ∂P = μK⁻¹ * ∫ ω', U₀ ω' ∂P := by
    have hsum_int : ∫ ω', ∑ k : Fin n, U k ω' ∂P = (n : ℝ) * ∫ ω', U₀ ω' ∂P := by
      rw [integral_finsetSum _ fun k _ ↦ (hUk_L2 k).integrable one_le_two]
      simp only [Finset.sum_congr rfl fun k _ ↦ (hU_id k).integral_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [eC, U] at hsum_int ⊢
    rw [integral_const_mul, hsum_int]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hμ_ne : μK ≠ 0 := hμ_pos.ne'
    field_simp
  let ball : Set Ω := {ω | ‖X₀ ω - χ‖ ≤ c * h₀ n}
  let m_n : E → ℝ := fun x ↦ mΦ x + R n x
  have hmdiff_x : ∀ x : E, ‖x - χ‖ ≤ c * h₀ n → (m_n x - mΦ χ) ^ 2 ≤ (3 * γ₀) * D n χ := by
    intro x hx
    have hdist1 : dist x χ < δ₁ := by
      rw [dist_eq_norm]; exact (hx.trans_lt hCih_lt).trans_le (min_le_left _ _)
    have hm1 : |mΦ x - mΦ χ| < Real.sqrt (cD * (γ₀ / 3)) := by
      simpa [Real.dist_eq] using hm_loc hdist1
    have hm1_sq : (mΦ x - mΦ χ) ^ 2 ≤ (γ₀ / 3) * D n χ := by
      have hsq : (mΦ x - mΦ χ) ^ 2 ≤ cD * (γ₀ / 3) := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hm1.le 2).trans_eq
          (Real.sq_sqrt (mul_nonneg hcD_pos.le hγ3_pos.le))
      nlinarith only [hsq, hDn_pos, hγ3_pos]
    have hR1_sq : (R n x - R n χ) ^ 2 ≤ (γ₀ / 3) * D n χ :=
      hRn_loc x ((hx.trans hCih_lt.le).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hRχ_sq : R n χ ^ 2 ≤ (γ₀ / 3) * D n χ := ((div_lt_iff₀ hD_pos).mp hRχ_lt).le
    have heq : m_n x - mΦ χ = (mΦ x - mΦ χ) + (R n x - R n χ) + R n χ := by dsimp [m_n]; ring
    rw [heq]
    nlinarith only [hm1_sq, hR1_sq, hRχ_sq, sq_nonneg ((mΦ x - mΦ χ) - (R n x - R n χ)),
      sq_nonneg ((mΦ x - mΦ χ) - R n χ), sq_nonneg ((R n x - R n χ) - R n χ), hD_pos]
  have hU₀_sq_le : ∫ ω, U₀ ω ^ 2 ∂P ≤
      K 0 ^ 2 * (5 * D n χ) * smallBallProb P X₀ χ (c * h₀ n) :=
    local_kernel_centered_second_moment_le hX₀ hK (hcv n) hh_pos hγ₀_pos hγ₀_le1 hD_pos
      hmdiff_x (fun x hx ↦ hDn_loc x
        ((hx.trans hCih_lt.le).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hα_sq : α ^ 2 = (n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hn_pos.le hL.le) hD_pos.le)
  change (∫ ω, (α * (eC ω - ∫ u, eC u ∂P)) ^ 2 ∂P ≤ Ce) ∧
    (α * |∫ u, eC u ∂P|) ^ 2 *
      (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) ≤
      3 * γ₀ * (K 0 ^ 2 / K 1 ^ 2)
  refine ⟨?_, ?_⟩
  · have hV : ∀ k : Fin n, MemLp (fun ω ↦ U k ω - ∫ ω', U₀ ω' ∂P) 2 P :=
      fun k ↦ (hUk_L2 k).sub (memLp_const _)
    have he_sub_sq : (fun ω ↦ (α * (eC ω - ∫ ω', eC ω' ∂P)) ^ 2) =
        fun ω ↦ (α * ((n : ℝ) * μK)⁻¹) ^ 2 * (∑ k : Fin n, (U k ω - ∫ ω', U₀ ω' ∂P)) ^ 2 := by
      ext ω
      have he_sub : α * (eC ω - ∫ ω', eC ω' ∂P) =
          (α * ((n : ℝ) * μK)⁻¹) * ∑ k : Fin n, (U k ω - ∫ ω', U₀ ω' ∂P) := by
        rw [hmean_e]; dsimp [eC, U]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hμ_ne : μK ≠ 0 := hμ_pos.ne'
        field_simp
      rw [he_sub, mul_pow]
    rw [he_sub_sq, integral_const_mul]
    have hsum_orth : ∫ ω, (∑ k : Fin n, (U k ω - ∫ ω', U₀ ω' ∂P)) ^ 2 ∂P =
        ∑ k : Fin n, ∫ ω, (U k ω - ∫ ω', U₀ ω' ∂P) ^ 2 ∂P := by
      have hindV : iIndepFun (fun k : Fin n ↦ fun ω ↦ U k ω - ∫ ω', U₀ ω' ∂P) P :=
        (hindep.precomp Fin.val_injective).comp
          (fun (_ : Fin n) (p : E × ℝ) ↦ (Φ n p.2 - mΦ χ) * gX p.1 - ∫ ω', U₀ ω' ∂P)
          (fun _ ↦ (((hΦ_meas n |>.comp measurable_snd).sub measurable_const).mul
            (hgX_meas.comp measurable_fst)).sub measurable_const)
      have hmeanV : ∀ k : Fin n, ∫ ω, (U k ω - ∫ ω', U₀ ω' ∂P) ∂P = 0 := fun k ↦ by
        rw [integral_sub ((hUk_L2 k).integrable one_le_two) (integrable_const _),
          (hU_id k).integral_eq, integral_const, probReal_univ, one_smul, sub_self]
      have hexp : (fun ω ↦ (∑ k : Fin n, (U k ω - ∫ ω', U₀ ω' ∂P)) ^ 2) =
          fun ω ↦ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
            (U k₁ ω - ∫ ω', U₀ ω' ∂P) * (U k₂ ω - ∫ ω', U₀ ω' ∂P) := by
        ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hint_kk : ∀ k₁ k₂ : Fin n, Integrable (fun ω ↦
          (U k₁ ω - ∫ ω', U₀ ω' ∂P) * (U k₂ ω - ∫ ω', U₀ ω' ∂P)) P :=
        fun k₁ k₂ ↦ (hV k₁).integrable_mul (hV k₂)
      rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_kk k₁ k₂]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun k₂ _ ↦ hint_kk k k₂,
        Finset.sum_eq_single k (fun k₂ _ hne ↦ by
          rw [(hindV.indepFun hne.symm).integral_fun_mul_eq_mul_integral
            (hV k).aestronglyMeasurable (hV k₂).aestronglyMeasurable, hmeanV k, zero_mul])
          (by simp)]
      exact integral_congr_ae (.of_forall fun ω ↦ (sq _).symm)
    have hvar_le : ∀ k : Fin n, ∫ ω, (U k ω - ∫ ω', U₀ ω' ∂P) ^ 2 ∂P ≤ ∫ ω, U₀ ω ^ 2 ∂P := by
      intro k
      have heq_id : ∫ ω, (U k ω - ∫ ω', U₀ ω' ∂P) ^ 2 ∂P = ∫ ω, (U₀ ω - ∫ ω', U₀ ω' ∂P) ^ 2 ∂P :=
        ((hU_id k).comp ((measurable_id.sub measurable_const).pow_const 2)).integral_eq
      rw [heq_id]
      have hexp : (fun ω ↦ (U₀ ω - ∫ ω', U₀ ω' ∂P) ^ 2) =
          fun ω ↦ U₀ ω ^ 2 - (2 * (∫ ω', U₀ ω' ∂P) * U₀ ω - (∫ ω', U₀ ω' ∂P) ^ 2) := by
        ext ω; ring
      have hlin : Integrable (fun ω ↦ 2 * (∫ ω', U₀ ω' ∂P) * U₀ ω - (∫ ω', U₀ ω' ∂P) ^ 2) P :=
        ((hU₀_L2.integrable one_le_two).const_mul _).sub (integrable_const _)
      have hlin_val : ∫ ω, (2 * (∫ ω', U₀ ω' ∂P) * U₀ ω - (∫ ω', U₀ ω' ∂P) ^ 2) ∂P =
          (∫ ω', U₀ ω' ∂P) ^ 2 := by
        rw [integral_sub ((hU₀_L2.integrable one_le_two).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]; ring
      rw [hexp, integral_sub hU₀_L2.integrable_sq hlin, hlin_val]
      linarith only [sq_nonneg (∫ ω', U₀ ω' ∂P)]
    have hsum_le : ∫ ω, (∑ k : Fin n, (U k ω - ∫ ω', U₀ ω' ∂P)) ^ 2 ∂P ≤
        (n : ℝ) * (K 0 ^ 2 * (5 * D n χ) * smallBallProb P X₀ χ (c * h₀ n)) := by
      rw [hsum_orth]
      exact (Finset.sum_le_sum fun k _ ↦ (hvar_le k).trans hU₀_sq_le).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (α * ((n : ℝ) * μK)⁻¹) ^ 2 * ∫ ω, (∑ k : Fin n, (U k ω - ∫ ω', U₀ ω' ∂P)) ^ 2 ∂P
        ≤ (α * ((n : ℝ) * μK)⁻¹) ^ 2 *
            ((n : ℝ) * (K 0 ^ 2 * (5 * D n χ) * smallBallProb P X₀ χ (c * h₀ n))) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ ≤ (α * ((n : ℝ) * (K 1 * smallBallProb P X₀ χ (c * h₀ n)))⁻¹) ^ 2 *
            ((n : ℝ) * (K 0 ^ 2 * (5 * D n χ) * smallBallProb P X₀ χ (c * h₀ n))) := by
          refine mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀
              (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (mul_pos hn_pos hμ_pos).le)) ?_ 2)
            (mul_nonneg hn_pos.le
              (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hD_pos.le))
                hLi_pos.le))
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (mul_pos hn_pos (mul_pos hK.2.2.1 hLi_pos))
              (mul_le_mul_of_nonneg_left hμ_bds.1 hn_pos.le))
            (Real.sqrt_nonneg _)
      _ = (K 0 ^ 2 / K 1 ^ 2) * 5 *
            (smallBallProb P X₀ χ (h₀ n) / smallBallProb P X₀ χ (c * h₀ n)) := by
          rw [mul_pow, hα_sq]
          have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
          have hLi_ne : smallBallProb P X₀ χ (c * h₀ n) ≠ 0 := hLi_pos.ne'
          have hD_ne : D n χ ≠ 0 := hD_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
      _ ≤ (K 0 ^ 2 / K 1 ^ 2) * 5 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hLi_pos).mpr hLi)
            (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
      _ ≤ Ce := by dsimp [Ce]; nlinarith only [div_nonneg (sq_nonneg (K 0)) (sq_nonneg (K 1))]
  · have hU₀_mean : ∫ ω', U₀ ω' ∂P = ∫ ω', (m_n (X₀ ω') - mΦ χ) * gX (X₀ ω') ∂P := by
      have hc1 : U₀ = fun ω' ↦ Φ n (Y₀ ω') * gX (X₀ ω') - mΦ χ * gX (X₀ ω') := by
        ext ω'; dsimp [U₀]; ring
      have hgX_bdd : ∃ M, ∀ x, |gX x| ≤ M := ⟨K 0, fun x ↦ by
        rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
      obtain ⟨hi1, hi3⟩ := (hcv n).1.integrable_mul_comp hX₀ hgX_meas hgX_bdd
      have hi2 : Integrable (fun ω' ↦ mΦ χ * gX (X₀ ω')) P :=
        (Integrable.of_bound (hgX_meas.comp hX₀).aestronglyMeasurable (K 0)
          (.of_forall fun ω' ↦ by
            dsimp only [Function.comp_apply, gX]
            rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)).const_mul _
      have hc2 : (fun ω' ↦ (m_n (X₀ ω') - mΦ χ) * gX (X₀ ω')) =
          fun ω' ↦ m_n (X₀ ω') * gX (X₀ ω') - mΦ χ * gX (X₀ ω') := by ext ω'; ring
      rw [hc1, integral_sub hi1 hi2, (hcv n).1.integral_mul_comp hX₀ hgX_meas hgX_bdd,
        hc2, integral_sub hi3 hi2]
    have hU₀_abs : |∫ ω', U₀ ω' ∂P| ≤ Real.sqrt (3 * γ₀ * D n χ) * μK := by
      rw [hU₀_mean]
      calc |∫ ω', (m_n (X₀ ω') - mΦ χ) * gX (X₀ ω') ∂P|
          ≤ ∫ ω', |(m_n (X₀ ω') - mΦ χ) * gX (X₀ ω')| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω' ↦ (m_n (X₀ ω') - mΦ χ) * gX (X₀ ω'))
        _ ≤ ∫ ω', Real.sqrt (3 * γ₀ * D n χ) * gX (X₀ ω') ∂P := by
            have hm_L2 : MemLp (fun ω' ↦ m_n (X₀ ω')) 2 P :=
              ((hcv n).2.1.condExp one_le_two).ae_eq (hcv n).1.2.2
            have hint_lhs : Integrable (fun ω' ↦ |(m_n (X₀ ω') - mΦ χ) * gX (X₀ ω')|) P :=
              (((hm_L2.sub (memLp_const _)).integrable one_le_two |>.bdd_mul
                (hgX_meas.comp hX₀).aestronglyMeasurable
                (.of_forall fun ω' ↦ by
                  dsimp only [Function.comp_apply, gX]
                  rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)).congr
                (.of_forall fun _ ↦ mul_comm _ _)).norm
            have hint_rhs : Integrable (fun ω' ↦ Real.sqrt (3 * γ₀ * D n χ) * gX (X₀ ω')) P :=
              (Integrable.of_bound (hgX_meas.comp hX₀).aestronglyMeasurable (K 0)
                (.of_forall fun ω' ↦ by
                  dsimp only [Function.comp_apply, gX]
                  rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)).const_mul _
            refine integral_mono hint_lhs hint_rhs fun ω' ↦ ?_
            rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
            by_cases hω' : ω' ∈ ball
            · refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg _)
              rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
              exact Real.sqrt_le_sqrt (hmdiff_x (X₀ ω') hω')
            · have hx : 1 < ‖X₀ ω' - χ‖ / (c * h₀ n) := by
                rw [one_lt_div hh_pos]; exact not_le.mp hω'
              have hg0 : K (‖X₀ ω' - χ‖ / (c * h₀ n)) = 0 := hK.1 _ fun hm ↦ hx.not_ge hm.2
              dsimp only [gX]; rw [hg0, mul_zero, mul_zero]
        _ = Real.sqrt (3 * γ₀ * D n χ) * μK := integral_const_mul _ _
    have he_abs : |∫ ω', eC ω' ∂P| ≤ Real.sqrt (3 * γ₀ * D n χ) := by
      rw [hmean_e, abs_mul, abs_of_pos (inv_pos.mpr hμ_pos), inv_mul_le_iff₀ hμ_pos, mul_comm]
      exact hU₀_abs
    have h3γD_sq : Real.sqrt (3 * γ₀ * D n χ) ^ 2 = 3 * γ₀ * D n χ :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hγ₀_pos.le) hD_pos.le)
    calc (α * |∫ ω', eC ω' ∂P|) ^ 2 *
          (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))))
        ≤ (α * Real.sqrt (3 * γ₀ * D n χ)) ^ 2 *
            (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left he_abs (Real.sqrt_nonneg _)) 2)
            (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hn_pos.le hL.le)))
      _ = (3 * γ₀) * (K 0 ^ 2 / K 1 ^ 2) := by
          rw [mul_pow, hα_sq, h3γD_sq]
          have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
          have hL_ne : smallBallProb P X₀ χ (h₀ n) ≠ 0 := hL.ne'
          have hD_ne : D n χ ≠ 0 := hD_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp

private lemma denom_replacement_tendsto_measure_zero {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (_hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R : ℕ → E → ℝ} {D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hmΦ_cont : ContinuousAt mΦ χ)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : Tendsto (fun n ↦ R n χ ^ 2 / D n χ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) - mΦ χ -
          ∑ i : Fin B, g i *
            (((n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)⁻¹ *
              ∑ k : Fin n, (Φ n (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / (C i * h₀ n))))|})
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp at hg_sum
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  let Mg : ℝ := ∑ i : Fin B, |g i|
  have hMg_pos : 0 < Mg := by
    by_contra! hle
    have hg0 : ∀ i : Fin B, g i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans hle) (abs_nonneg _))
    simp [hg0] at hg_sum
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  let α : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)
  let μK : ℕ → Fin B → ℝ := fun n i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  let fHat : ℕ → Fin B → Ω → ℝ := fun n i ω ↦
    ((n : ℝ) * μK n i)⁻¹ * ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))
  let eCent : ℕ → Fin B → Ω → ℝ := fun n i ω ↦
    ((n : ℝ) * μK n i)⁻¹ * ∑ k : Fin n, (Φ n (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / (C i * h₀ n))
  suffices h_each : ∀ i : Fin B, Tendsto (fun n ↦
      P.real {ω | ε / Mg ≤ |α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω -
        mΦ χ - eCent n i ω)|}) atTop (𝓝 0) by
    have hsum_lim : Tendsto (fun n ↦
        ∑ i : Fin B, P.real {ω | ε / Mg ≤ |α n *
          (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ - eCent n i ω)|})
        atTop (𝓝 0) := by
      simpa using tendsto_sum_finset' Finset.univ fun i _ ↦ h_each i
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_lim
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hω ⊢
    by_contra! hlt
    have hsplit : (∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
        mΦ χ - ∑ i : Fin B, g i * eCent n i ω =
        ∑ i : Fin B, g i *
          (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ - eCent n i ω) := by
      have hm_eq : mΦ χ = ∑ i : Fin B, g i * mΦ χ := by rw [← Finset.sum_mul, hg_sum, one_mul]
      nth_rw 1 [hm_eq]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hbound : |α n * ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
        mΦ χ - ∑ i : Fin B, g i * eCent n i ω)| < ε := by
      rw [hsplit, Finset.mul_sum]
      calc |∑ i : Fin B, α n * (g i *
              (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ - eCent n i ω))|
          ≤ ∑ i : Fin B, |α n * (g i *
              (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ - eCent n i ω))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin B, |g i| *
              |α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ - eCent n i ω)| :=
            Finset.sum_congr rfl fun i _ ↦ by
              set d := functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ - eCent n i ω
              rw [show α n * (g i * d) = g i * (α n * d) by ring, abs_mul]
        _ < ∑ i : Fin B, |g i| * (ε / Mg) := by
            obtain ⟨i₀, _, hg_i₀⟩ : ∃ i ∈ (Finset.univ : Finset (Fin B)), g i ≠ 0 :=
              Finset.exists_ne_zero_of_sum_ne_zero (by rw [hg_sum]; exact one_ne_zero)
            exact Finset.sum_lt_sum
              (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (abs_nonneg _))
              ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt i₀) (abs_pos.mpr hg_i₀)⟩
        _ = ε := by
            have hMg_ne : Mg ≠ 0 := hMg_pos.ne'
            rw [← Finset.sum_mul]; dsimp [Mg] at hMg_ne ⊢; field_simp
    linarith only [hω, hbound]
  intro i
  let ε₁ : ℝ := ε / Mg
  have hε₁ : 0 < ε₁ := div_pos hε hMg_pos
  have hf_cheb : ∀ᶠ n in atTop, ∀ η > 0,
      P.real {ω | η ≤ |fHat n i ω - 1|} ≤
        η⁻¹ ^ 2 * (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) :=
    fHat_chebyshev_le hX_meas hindep hX₀ hid hK (hC i) hb
  rw [Metric.tendsto_nhds]
  intro δ_prob hδ_prob
  let γ₀ : ℝ := min 1 ((δ_prob / 4) * (ε₁ ^ 2 / 48) * (K 1 ^ 2 / K 0 ^ 2))
  have hγ₀_pos : 0 < γ₀ := lt_min zero_lt_one
    (mul_pos (mul_pos (div_pos hδ_prob (by norm_num))
      (div_pos (sq_pos_of_pos hε₁) (by norm_num)))
      (div_pos (sq_pos_of_pos hK.2.2.1) (sq_pos_of_pos hK.pos_zero)))
  obtain ⟨Ce, hCe_nn, he_ev⟩ := eCent_var_and_mean_bounds hindep hX₀ hY₀ hid hK (hC i)
    hΦ_meas hcv hb hmΦ_cont hcD_pos hD_ev hD_cont hR_var hR_chi hγ₀_pos (min_le_left _ _)
  let η : ℝ := min (1 / 4) (ε₁ * Real.sqrt (δ_prob / (64 * (Ce + 1))))
  have hη_pos : 0 < η := lt_min (by norm_num)
    (mul_pos hε₁ (Real.sqrt_pos.mpr (div_pos hδ_prob (by linarith only [hCe_nn]))))
  have hη_lt_half : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hterm_cheb : Tendsto (fun n : ℕ ↦
      η⁻¹ ^ 2 * (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hb.2.2.2
    have h2 := h1.const_mul (η⁻¹ ^ 2 * (K 0 ^ 2 / K 1 ^ 2))
    rw [mul_zero] at h2
    exact h2.congr fun _ ↦ by ring
  filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hf_cheb, he_ev,
    (tendsto_order.mp hterm_cheb).2 (δ_prob / 4) (div_pos hδ_prob (by norm_num))]
    with n ⟨hn1, hL⟩ hDn_pos hcheb_n ⟨he_var_le, he_mean_le⟩ hcheb_small
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < C i * h₀ n := mul_pos (hC_pos i) (hb.1 n)
  have hLi : smallBallProb P X₀ χ (h₀ n) ≤ smallBallProb P X₀ χ (C i * h₀ n) :=
    smallBallProb_mono P X₀ χ (by nlinarith only [hC i, hb.1 n])
  have hLi_pos : 0 < smallBallProb P X₀ χ (C i * h₀ n) := hL.trans_le hLi
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh_pos
  have hμ_pos : 0 < μK n i := (mul_pos hK.2.2.1 hLi_pos).trans_le hμ_bds.1
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / (C i * h₀ n))
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  let U : ℕ → Ω → ℝ := fun k ω ↦ (Φ n (Y k ω) - mΦ χ) * gX (X k ω)
  let U₀ : Ω → ℝ := fun ω ↦ (Φ n (Y₀ ω) - mΦ χ) * gX (X₀ ω)
  have hU₀_L2 : MemLp U₀ 2 P :=
    ((hcv n).2.1.sub (memLp_const _)).of_le_mul
      ((((hΦ_meas n).comp hY₀).sub measurable_const).aestronglyMeasurable.mul
        (hgX_meas.comp hX₀).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm, abs_of_nonneg (hK.nonneg _)]
        exact mul_le_mul_of_nonneg_right (hK.le_zero _) (abs_nonneg _))
  have hUk_L2 : ∀ k : Fin n, MemLp (U k) 2 P := fun k ↦
    ((hid k).comp (((hΦ_meas n |>.comp measurable_snd).sub measurable_const).mul
      (hgX_meas.comp measurable_fst))).symm.memLp_snd hU₀_L2
  have he_L2 : MemLp (fun ω ↦ α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)) 2 P := by
    have he_eq : (fun ω ↦ α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)) =
        fun ω ↦ (α n * ((n : ℝ) * μK n i)⁻¹) *
          ∑ k : Fin n, (U k ω - (∫ ω', eCent n i ω' ∂P) * μK n i) := by
      ext ω; dsimp [eCent, U, gX]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp
    rw [he_eq]
    exact (memLp_finsetSum Finset.univ fun k _ ↦ (hUk_L2 k).sub (memLp_const _)).const_mul _
  let θ₁ : ℝ := ε₁ / (4 * η)
  have hθ₁_pos : 0 < θ₁ := div_pos hε₁ (mul_pos (by norm_num) hη_pos)
  have hE1 : P.real {ω | η ≤ |fHat n i ω - 1|} < δ_prob / 4 :=
    (hcheb_n η hη_pos).trans_lt hcheb_small
  have hE2 : P.real {ω | θ₁ ≤ |α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)|} ≤ δ_prob / 4 := by
    refine (measureReal_abs_ge_le he_L2 hθ₁_pos).trans ?_
    refine (mul_le_mul_of_nonneg_left he_var_le (sq_nonneg _)).trans ?_
    have hη_sq : η ^ 2 ≤ ε₁ ^ 2 * (δ_prob / (64 * (Ce + 1))) := by
      calc η ^ 2 ≤ (ε₁ * Real.sqrt (δ_prob / (64 * (Ce + 1)))) ^ 2 :=
            pow_le_pow_left₀ hη_pos.le (min_le_right _ _) 2
        _ = ε₁ ^ 2 * (δ_prob / (64 * (Ce + 1))) := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hδ_prob.le (by linarith only [hCe_nn]))]
    dsimp [θ₁]
    rw [inv_div, div_pow, mul_pow]
    calc ((4 ^ 2 * η ^ 2) / ε₁ ^ 2) * Ce
        ≤ ((4 ^ 2 * (ε₁ ^ 2 * (δ_prob / (64 * (Ce + 1))))) / ε₁ ^ 2) * Ce :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hη_sq (by norm_num)) (sq_nonneg _)) hCe_nn
      _ = (δ_prob / 4) * (Ce / (Ce + 1)) := by
          have hε₁_ne : ε₁ ≠ 0 := hε₁.ne'
          have hCe_ne : Ce + 1 ≠ 0 := by linarith only [hCe_nn]
          field_simp; ring
      _ ≤ (δ_prob / 4) * 1 :=
          mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith only [hCe_nn])).mpr (by linarith only [hCe_nn]))
            (div_nonneg hδ_prob.le (by norm_num))
      _ = δ_prob / 4 := mul_one _
  let mAbs : ℝ := α n * |∫ ω', eCent n i ω' ∂P|
  have hmAbs_nn : 0 ≤ mAbs := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hE3 : P.real {ω | ε₁ / 4 ≤ mAbs * |1 - fHat n i ω|} ≤
      (16 / ε₁ ^ 2) * (mAbs ^ 2 *
        (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))))) := by
    by_cases hm0 : mAbs = 0
    · have hemp : {ω | ε₁ / 4 ≤ mAbs * |1 - fHat n i ω|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, hm0, zero_mul] at hω
          linarith only [hε₁, hω]
      rw [hemp, measureReal_empty]
      exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _)
          (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hn_pos.le hL.le))))
    · have hm_pos : 0 < mAbs := lt_of_le_of_ne hmAbs_nn (Ne.symm hm0)
      let η₂ : ℝ := (ε₁ / 4) / mAbs
      have hη₂_pos : 0 < η₂ := div_pos (div_pos hε₁ (by norm_num)) hm_pos
      have hsub : {ω | ε₁ / 4 ≤ mAbs * |1 - fHat n i ω|} ⊆ {ω | η₂ ≤ |fHat n i ω - 1|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [abs_sub_comm] at hω
        dsimp [η₂]; rw [div_le_iff₀ hm_pos, mul_comm]; exact hω
      refine (measureReal_mono hsub).trans ((hcheb_n η₂ hη₂_pos).trans_eq ?_)
      dsimp [η₂]; rw [inv_div, div_pow, div_pow]
      have hε₁_ne : ε₁ ≠ 0 := hε₁.ne'
      field_simp; ring
  have hE3_le : P.real {ω | ε₁ / 4 ≤ mAbs * |1 - fHat n i ω|} ≤ δ_prob / 4 := by
    refine hE3.trans ?_
    calc (16 / ε₁ ^ 2) * (mAbs ^ 2 *
          (K 0 ^ 2 / (K 1 ^ 2 * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))))
        ≤ (16 / ε₁ ^ 2) * (3 * γ₀ * (K 0 ^ 2 / K 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left he_mean_le (div_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ (16 / ε₁ ^ 2) *
            (3 * ((δ_prob / 4) * (ε₁ ^ 2 / 48) * (K 1 ^ 2 / K 0 ^ 2)) * (K 0 ^ 2 / K 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              (div_nonneg (sq_nonneg _) (sq_nonneg _)))
            (div_nonneg (by norm_num) (sq_nonneg _))
      _ = δ_prob / 4 := by
          have hε₁_ne : ε₁ ≠ 0 := hε₁.ne'
          have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
          have hK0_ne : K 0 ≠ 0 := hK.pos_zero.ne'
          field_simp; ring
  have hset_sub : {ω | ε₁ ≤ |α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω -
      mΦ χ - eCent n i ω)|} ⊆
      {ω | η ≤ |fHat n i ω - 1|} ∪
        ({ω | θ₁ ≤ |α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)|} ∪
          {ω | ε₁ / 4 ≤ mAbs * |1 - fHat n i ω|}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot
    obtain ⟨hf_lt, he_lt, hm_lt⟩ := hnot
    have hf_gt_half : 1 / 2 < fHat n i ω := by
      have habs := abs_lt.mp (hf_lt.trans hη_lt_half)
      linarith only [habs.1]
    have hf_pos : 0 < fHat n i ω := by linarith only [hf_gt_half]
    have hf_ne : fHat n i ω ≠ 0 := hf_pos.ne'
    have hsumK_ne : ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) ≠ 0 := by
      intro h0; dsimp [fHat] at hf_ne; simp [h0] at hf_ne
    have hkern_eq : functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ =
        eCent n i ω / fHat n i ω := by
      rw [functionalKernelEst_eq_div_of_ne_zero (Φ n) Y hsumK_ne]
      have h1 : (∑ k : Fin n, Φ n (Y k ω) * K (‖X k ω - χ‖ / (C i * h₀ n))) /
            (∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))) - mΦ χ =
          (∑ k : Fin n, (Φ n (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / (C i * h₀ n))) /
            (∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))) := by
        field_simp [hsumK_ne]; simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, mul_comm _ (mΦ χ), Finset.mul_sum]
      rw [h1]; dsimp [eCent, fHat]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hμ_ne : μK n i ≠ 0 := hμ_pos.ne'
      field_simp
    have hdiff_eq : α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω -
        mΦ χ - eCent n i ω) =
        ((α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)) * (1 - fHat n i ω) +
          (α n * ∫ ω', eCent n i ω' ∂P) * (1 - fHat n i ω)) / fHat n i ω := by
      rw [hkern_eq]; field_simp; ring
    have habs_diff : |α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω -
        mΦ χ - eCent n i ω)| < ε₁ := by
      rw [hdiff_eq, abs_div, abs_of_pos hf_pos]
      have hnum : |(α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)) * (1 - fHat n i ω) +
          (α n * ∫ ω', eCent n i ω' ∂P) * (1 - fHat n i ω)| < ε₁ / 2 := by
        have h1 : |(α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)) * (1 - fHat n i ω)| ≤
            θ₁ * η := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul he_lt.le hf_lt.le (abs_nonneg _) hθ₁_pos.le
        have h1_eq : θ₁ * η = ε₁ / 4 := by
          dsimp [θ₁]; have hη_ne : η ≠ 0 := hη_pos.ne'; field_simp
        have h2 : |(α n * ∫ ω', eCent n i ω' ∂P) * (1 - fHat n i ω)| < ε₁ / 4 := by
          simpa only [mAbs, α, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hm_lt
        exact (abs_add_le _ _).trans_lt (by linarith only [h1, h1_eq, h2])
      rw [div_lt_iff₀ hf_pos]
      nlinarith only [hε₁, hf_gt_half, hnum]
    linarith only [hω, habs_diff]
  have hprob_nn : 0 ≤ P.real {ω | ε₁ ≤ |α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω -
      mΦ χ - eCent n i ω)|} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn]
  have hunion_le : P.real {ω | ε₁ ≤ |α n * (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω -
      mΦ χ - eCent n i ω)|} ≤
      P.real {ω | η ≤ |fHat n i ω - 1|} +
        (P.real {ω | θ₁ ≤ |α n * (eCent n i ω - ∫ ω', eCent n i ω' ∂P)|} +
          P.real {ω | ε₁ / 4 ≤ mAbs * |1 - fHat n i ω|}) :=
    (measureReal_mono hset_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith only [hunion_le, hE1, hE2, hE3_le, hδ_prob]

end SlutskyReplacement

/-! ### 2. Deterministic Oracle Bias Expansion and Theorem 3.8 -/

section Theorem38

private lemma oracle_bias_sub_asymNormBiasCoeff_isLittleO {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {mΦ : E → ℝ} {R : ℕ → E → ℝ} {Φ : ℕ → ℝ → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ φ''₀ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * h₀ n ^ 2) :
    (fun n ↦ (∑ i : Fin B, g i *
        ((∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)⁻¹ *
          ∫ ω', (Φ n (Y₀ ω') - mΦ χ) * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)) -
      asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - R n χ) =o[atTop] (fun n ↦ h₀ n ^ 2) := by
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  have hterm_o : ∀ i : Fin B, (fun n ↦
        (∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)⁻¹ *
          (∫ ω', (Φ n (Y₀ ω') - mΦ χ) * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P) -
        (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) *
            (C i * h₀ n) ^ 2 + R n χ)) =o[atTop] (fun n ↦ h₀ n ^ 2) := fun i ↦ by
    let hbi : BandwidthSmallBallCond P X₀ χ (fun n ↦ C i * h₀ n) :=
      bandwidthSmallBallCond_mul_const hb (hC i)
    obtain ⟨hR_int, horacle⟩ := oracle_kernel_decomp (P := P) (X₀ := X₀) (Y₀ := Y₀) hX₀ hK
      hcm hrad hbi.1
    have hrad_o := oracle_radial_bias_secondOrder_isLittleO (P := P) (χ := χ) hX₀ hK hbi (hτ i)
      hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 ((hτ_rate i).trans_isBigO
        (Asymptotics.IsBigO.of_bound ((C i)⁻¹) (.of_forall fun n ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hb.1 n),
            abs_of_pos (mul_pos (hC_pos i) (hb.1 n)), inv_mul_cancel_left₀ (hC_pos i).ne'])))
    have hrem_o := oracle_rem_div_ball_isLittleO (P := P) (χ := χ) hX₀ hK hbi
      (fun n ↦ sq_nonneg (h₀ n)) hR_int (fun ε hε ↦ let ⟨δ, hδ, hev⟩ := hR_local ε hε
        ⟨δ, hδ, hev.mono fun _ hn x hx ↦ hn x (hx.trans (min_le_left _ _))⟩)
    have hsq_O : (fun n ↦ (C i * h₀ n) ^ 2) =O[atTop] (fun n ↦ h₀ n ^ 2) :=
      Asymptotics.IsBigO.of_bound (C i ^ 2) (.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (sq_nonneg _), mul_pow])
    refine ((hrad_o.trans_isBigO hsq_O).add hrem_o).congr'
      (.of_forall fun n ↦ ?_) (.of_forall fun _ ↦ rfl)
    dsimp only; rw [mul_comm (∫ ω', K _ ∂P)⁻¹, ← div_eq_mul_inv, horacle n]; ring
  have hweighted_o : (fun n ↦ ∑ i : Fin B, g i *
      ((∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)⁻¹ *
        (∫ ω', (Φ n (Y₀ ω') - mΦ χ) * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P) -
      (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) +
        (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) *
          (C i * h₀ n) ^ 2 + R n χ))) =o[atTop] (fun n ↦ h₀ n ^ 2) := by
    induction (Finset.univ : Finset (Fin B)) using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]; exact ((hterm_o i).const_mul_left (g i)).add ih
  refine hweighted_o.congr' (.of_forall fun n ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hR_sum : ∑ i : Fin B, g i * R n χ = R n χ := by rw [← Finset.sum_mul, hg_sum, one_mul]
  have h1_sum : ∑ i : Fin B, g i *
      (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n)) = 0 := by
    have hc : ∀ i : Fin B, g i *
        (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n)) =
        (g i * C i) * (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h₀ n) :=
      fun i ↦ by ring
    simp_rw [hc, ← Finset.sum_mul, hg_orth, zero_mul]
  have h2_sum : ∑ i : Fin B, g i *
      ((1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) ^ 2) =
      asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 := by
    rw [asymNormBiasCoeff_apply]
    have hc : ∀ i : Fin B, g i *
        ((1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) ^ 2) =
        (g i * C i ^ 2) * ((1 / 2) * φ''₀ *
          (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h₀ n ^ 2) := fun i ↦ by ring
    simp_rw [hc, ← Finset.sum_mul]; ring
  rw [hR_sum, h1_sum, h2_sum]; ring

/-- **Theorem 3.9 (`TheoAsymNorm`, labeled Theorem 3.8 in Appendix A.3)**: Pointwise asymptotic
normality of the OLS
bias-reduced functional kernel estimator $\widehat{m}_{\Phi_n, B}(\chi) =
\sum_{i=1}^B g_i \widehat{m}_{\Phi_n, C_i h_0(n)}(\chi)$:
$$\frac{\sqrt{n L_\chi(h_0(n))}}{\sqrt{D_{\Phi, n}(\chi)}}
  \Bigl(\widehat{m}_{\Phi_n, B}(\chi) - m_\Phi(\chi) - S(\chi, \Phi) h_0(n)^2 - R_n(\chi)\Bigr)
  \xrightarrow{\mathcal{D}} \mathcal{N}(0, \Gamma).$$ -/
theorem tendstoInDistribution_biasReducedEst {B : ℕ} {E Ω Ω' : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {Cmax : ℝ} (hCmax_pos : 0 < Cmax) (hCmax : ∀ i, C i ≤ Cmax)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    (hΦ_L4 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 4 P) {mΦ : E → ℝ} {R D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hmΦ_cont : ContinuousAt mΦ χ) {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ)
    {φ'₀ φ''₀ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * h₀ n ^ 2)
    (hh₀_rate : (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * h₀ n ^ 4)
      =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hR_rate : (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * R n χ ^ 2)
      =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hlyap_loc : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D n χ ^ 2)⁻¹ *
        ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ n (Y₀ ω)| ^ 4 ∂P) atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨asymNormVarFactor K τ₀ C g,
      (oracle_kernel_second_moment_tendsto (Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum))
        hX₀ hK hC g hb hτ).2⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
          mΦ χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - R n χ))
      atTop Z (fun _ ↦ P) P' := by
  have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum)
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  have ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  obtain ⟨hW2_lim, hΓ_nn⟩ := oracle_kernel_second_moment_tendsto hB hX₀ hK hC g hb hτ
  let vΓ : ℝ≥0 := ⟨asymNormVarFactor K τ₀ C g, hΓ_nn⟩
  let α : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)
  let μK : ℕ → Fin B → ℝ := fun n i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  let W : ℕ → E → ℝ := fun n x ↦ oracleRowWeight K C g (μK n) (h₀ n) χ x
  let Φc : ℕ → ℝ → ℝ := fun n y ↦ Φ n y - mΦ χ
  let mΦc : E → ℝ := fun x ↦ mΦ x - mΦ χ
  have hΦc_meas : ∀ n, Measurable (Φc n) := fun n ↦ (hΦ_meas n).sub measurable_const
  have hΦc_L4 : ∀ n, MemLp (fun ω ↦ Φc n (Y₀ ω)) 4 P := fun n ↦ (hΦ_L4 n).sub (memLp_const _)
  have hcvc : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φc n (Y₀ ω)) (fun x ↦ mΦc x + R n x) (D n) :=
    fun n ↦ by
      have hm_eq : (fun x ↦ mΦc x + R n x) = fun x ↦ (mΦ x + R n x) - mΦ χ := by
        ext x; dsimp [mΦc]; ring
      refine ⟨⟨(hcv n).1.1.sub (integrable_const _), hm_eq ▸ (hcv n).1.2.1.sub measurable_const,
        ?_⟩, (hcv n).2.1.sub (memLp_const _), ?_⟩
      · filter_upwards [condExp_sub (hcv n).1.1 (integrable_const (mΦ χ))
          (MeasurableSpace.comap X₀ inferInstance), (hcv n).1.2.2] with ω hsub hge
        change P[((fun ω' ↦ Φ n (Y₀ ω')) - (fun _ ↦ mΦ χ)) |
          MeasurableSpace.comap X₀ inferInstance] ω = mΦc (X₀ ω) + R n (X₀ ω)
        rw [hsub]
        simp only [Pi.sub_apply, Function.comp_apply, condExp_const hX₀.comap_le] at hge ⊢
        rw [hge]; dsimp only [mΦc]; ring
      · have hsq_eq : (fun ω ↦ (Φc n (Y₀ ω) - (mΦc (X₀ ω) + R n (X₀ ω))) ^ 2) =
            fun ω ↦ (Φ n (Y₀ ω) - (mΦ (X₀ ω) + R n (X₀ ω))) ^ 2 := by ext ω; dsimp [Φc, mΦc]; ring
        exact ⟨hsq_eq ▸ (hcv n).2.2.1, (hcv n).2.2.2.1, hsq_eq ▸ (hcv n).2.2.2.2⟩
  let U₀ : ℕ → Ω → ℝ := fun n ω ↦ W n (X₀ ω) * Φc n (Y₀ ω)
  let Z_arr : ℕ → ℕ → Ω → ℝ := fun n k ω ↦
    (α n / (n : ℝ)) * (W n (X k ω) * Φc n (Y k ω) - ∫ ω', U₀ n ω' ∂P)
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦
    measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ
  have hZ_meas : ∀ n k, Measurable (Z_arr n k) := fun n k ↦
    measurable_const.mul ((((hW_meas n).comp (hX_meas k)).mul
      ((hΦc_meas n).comp (hY_meas k))).sub measurable_const)
  have hW_all_bdd : ∀ n, ∃ MW ≥ 0, ∀ x, |W n x| ≤ MW := fun n ↦ by
    refine ⟨∑ i : Fin B, |g i| * (K 0 / |μK n i|), Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (div_nonneg hK.pos_zero.le (abs_nonneg _)), fun x ↦ ?_⟩
    dsimp only [W]; rw [oracleRowWeight_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_div, abs_of_nonneg (hK.nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hK.le_zero _) (abs_nonneg _)) (abs_nonneg _)
  have hU₀_L4 : ∀ n, MemLp (U₀ n) 4 P := fun n ↦ by
    obtain ⟨MW, _, hMW⟩ := hW_all_bdd n
    exact (hΦc_L4 n).of_le_mul
      (((hW_meas n).comp hX₀).aestronglyMeasurable.mul (hΦc_L4 n).aestronglyMeasurable)
      (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hMW _) (abs_nonneg _))
  have hZ_L4 : ∀ n k, MemLp (Z_arr n k) 4 P := fun n k ↦ by
    have hk_id : IdentDistrib (fun ω ↦ W n (X k ω) * Φc n (Y k ω)) (U₀ n) P P :=
      (hid k).comp (((hW_meas n).comp measurable_fst).mul ((hΦc_meas n).comp measurable_snd))
    exact ((hk_id.symm.memLp_snd (hU₀_L4 n)).sub (memLp_const _)).const_mul _
  have hZ_int : ∀ n, ∀ j < n, Integrable (fun ω ↦ |Z_arr n j ω| ^ (2 + (2 : ℝ))) P :=
    fun n j _ ↦ by
      rw [show (2 : ℝ) + 2 = 4 by norm_num]
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
        (hZ_L4 n j).integrable_norm_rpow (by norm_num) (by norm_num)
  have hZ_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Z_arr n)) P := fun n ↦
    (hindep.precomp Subtype.val_injective).comp
      (fun (_ : Finset.range n) (p : E × ℝ) ↦
        (α n / (n : ℝ)) * (W n p.1 * Φc n p.2 - ∫ ω', U₀ n ω' ∂P))
      (fun _ ↦ measurable_const.mul
        ((((hW_meas n).comp measurable_fst).mul ((hΦc_meas n).comp measurable_snd)).sub
          measurable_const))
  have hZ_mean : ∀ n, ∀ j < n, ∫ ω, Z_arr n j ω ∂P = 0 := fun n j _ ↦ by
    have hk_id : IdentDistrib (fun ω ↦ W n (X j ω) * Φc n (Y j ω)) (U₀ n) P P :=
      (hid j).comp (((hW_meas n).comp measurable_fst).mul ((hΦc_meas n).comp measurable_snd))
    have hk_int : Integrable (fun ω ↦ W n (X j ω) * Φc n (Y j ω)) P :=
      (hk_id.symm.memLp_snd (hU₀_L4 n)).integrable (by norm_num)
    dsimp only [Z_arr]
    rw [integral_const_mul, integral_sub hk_int (integrable_const _), hk_id.integral_eq,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hR_chi : Tendsto (fun n ↦ R n χ ^ 2 / D n χ) atTop (𝓝 0) := by
    have h1 := hR_rate.mul_isLittleO ((Asymptotics.isLittleO_const_iff (c := (1 : ℝ))
      one_ne_zero).mpr (tendsto_inv_atTop_zero.comp hb.2.2.2))
    simp only [mul_one] at h1
    rw [Asymptotics.isLittleO_const_iff (c := (1 : ℝ)) one_ne_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hb.eventually_smallBallProb_pos, hD_ev] with n ⟨hn1, hL⟩ hDn_pos
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hL_ne : smallBallProb P X₀ χ (h₀ n) ≠ 0 := hL.ne'
    have hD_ne : D n χ ≠ 0 := (hcD_pos.trans_le hDn_pos).ne'
    dsimp only [Function.comp_apply]; field_simp
  have hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ := fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hloc⟩ := hR_local 1 zero_lt_one
    refine ⟨δ, hδ_pos, ?_⟩
    have hh4_zero : Tendsto (fun n ↦ h₀ n ^ 4) atTop (𝓝 0) := by simpa using hb.2.1.pow 4
    filter_upwards [hloc, hD_ev,
      (tendsto_order.mp hh4_zero).2 (ε * cD) (mul_pos hε hcD_pos)] with n hn_loc hDn hh4 x hx
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hn_loc x hx) 2; rw [sq_abs] at h1
    exact h1.trans ((by ring : (1 * h₀ n ^ 2) ^ 2 = h₀ n ^ 4) ▸
      hh4.le.trans (mul_le_mul_of_nonneg_left hDn hε.le))
  have hZ_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, Z_arr n j ω ^ 2 ∂P)
      atTop (𝓝 (vΓ : ℝ)) := by
    have hvar0 := oracle_row_variance_tendsto (g := g) hB hX₀ hK hC hCmax_pos hCmax hcvc hb hτ
      (sub_self (mΦ χ)) (hmΦ_cont.sub continuousAt_const) hD_lower hD_cont
      hR_var hR_chi
    refine hvar0.congr' ?_
    filter_upwards [hb.eventually_smallBallProb_pos, hD_ev] with n ⟨hn1, hL⟩ hDn_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
    have hterm_j : ∀ j : ℕ, ∫ ω, Z_arr n j ω ^ 2 ∂P =
        (α n / (n : ℝ)) ^ 2 * ∫ ω, (U₀ n ω - ∫ ω', U₀ n ω' ∂P) ^ 2 ∂P := fun j ↦ by
      have hk_id : IdentDistrib (fun ω ↦ (W n (X j ω) * Φc n (Y j ω) - ∫ ω', U₀ n ω' ∂P) ^ 2)
          (fun ω ↦ (U₀ n ω - ∫ ω', U₀ n ω' ∂P) ^ 2) P P :=
        (hid j).comp (((((hW_meas n).comp measurable_fst).mul
          ((hΦc_meas n).comp measurable_snd)).sub measurable_const).pow_const 2)
      have hsq : (fun ω ↦ Z_arr n j ω ^ 2) =
          fun ω ↦ (α n / (n : ℝ)) ^ 2 * (W n (X j ω) * Φc n (Y j ω) - ∫ ω', U₀ n ω' ∂P) ^ 2 := by
        ext ω; dsimp [Z_arr]; ring
      rw [hsq, integral_const_mul, hk_id.integral_eq]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hα_sq : α n ^ 2 = (n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hn_pos.le hL.le) hD_pos.le)
    have hsc : smallBallProb P X₀ χ (h₀ n) / D n χ = (n : ℝ) * (α n / (n : ℝ)) ^ 2 := by
      rw [div_pow, hα_sq]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hD_ne : D n χ ≠ 0 := hD_pos.ne'
      field_simp
    dsimp only [U₀, W, μK]
    rw [← mul_assoc (n : ℝ), ← hsc]
  have hZ_lyap : Tendsto (fun n ↦
      ∑ j ∈ Finset.range n, ∫ ω, |Z_arr n j ω| ^ (2 + (2 : ℝ)) ∂P) atTop (𝓝 0) := by
    let U₁ : ℕ → Ω → ℝ := fun n ω ↦ W n (X₀ ω) * Φ n (Y₀ ω)
    let Z₁ : ℕ → ℕ → Ω → ℝ := fun n k ω ↦
      (α n / (n : ℝ)) * (W n (X k ω) * Φ n (Y k ω) - ∫ ω', U₁ n ω' ∂P)
    let Z₂ : ℕ → ℕ → Ω → ℝ := fun n k ω ↦
      (α n / (n : ℝ)) * (W n (X k ω) - ∫ ω', W n (X₀ ω') ∂P)
    have hlyap1 : Tendsto (fun n ↦
        ∑ j ∈ Finset.range n, ∫ ω, |Z₁ n j ω| ^ (2 + (2 : ℝ)) ∂P) atTop (𝓝 0) :=
      oracle_row_lyapunov_tendsto (g := g) hX₀ hid hK hC hCmax hΦ_meas hΦ_L4
        hD_lower hb hlyap_loc
    have hlyap2 : Tendsto (fun n ↦
        ∑ j ∈ Finset.range n, ∫ ω, |Z₂ n j ω| ^ (2 + (2 : ℝ)) ∂P) atTop (𝓝 0) := by
      let Mg : ℝ := ∑ i : Fin B, |g i|
      let C₂ : ℝ := 16 * (Mg * (K 0 / K 1)) ^ 2
      have haux : Tendsto (fun n : ℕ ↦
          C₂ * ((smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) *
            ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹ * (cD ^ 2)⁻¹)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hb.2.2.2
        have h2 := ((hW2_lim.mul h1).mul (tendsto_const_nhds (x := (cD ^ 2)⁻¹))).const_mul C₂
        simp only [mul_zero, zero_mul] at h2
        exact h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haux
        (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) ?_
      filter_upwards [hb.eventually_smallBallProb_pos, hD_ev] with n ⟨hn1, hL⟩ hDn_pos
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
      have hh₀ : 0 < h₀ n := hb.1 n
      have hμi : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
        (mul_le_mul_of_nonneg_left (smallBallProb_mono P X₀ χ (by nlinarith [hC i]))
          hK.2.2.1.le).trans
          (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK (mul_pos (hC_pos i) hh₀)).1
      let MW : ℝ := Mg * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n)))
      have hMW_nn : 0 ≤ MW :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (div_nonneg hK.pos_zero.le (mul_pos hK.2.2.1 hL).le)
      have hW_bdd : ∀ x, |W n x| ≤ MW := abs_oracleRowWeight_le hK g hL hμi (h₀ n) χ
      have hW_L4 : MemLp (fun ω ↦ W n (X₀ ω)) 4 P :=
        MemLp.of_bound ((hW_meas n).comp hX₀).aestronglyMeasurable MW (.of_forall fun ω ↦ hW_bdd _)
      have hW4_int : Integrable (fun ω ↦ |W n (X₀ ω)| ^ 4) P := by
        simpa [Real.rpow_natCast] using hW_L4.integrable_norm_rpow (by norm_num) (by norm_num)
      have hW2_int : Integrable (fun ω ↦ W n (X₀ ω) ^ 2) P :=
        (hW_L4.mono_exponent (by norm_num)).integrable_sq
      have hW_sub4 : ∫ ω, |W n (X₀ ω) - ∫ ω', W n (X₀ ω') ∂P| ^ 4 ∂P ≤
          16 * MW ^ 2 * ∫ ω, W n (X₀ ω) ^ 2 ∂P := by
        refine (integral_sub_mean_pow_four_le hW_L4).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← integral_const_mul]
        refine integral_mono hW4_int (hW2_int.const_mul (MW ^ 2)) fun ω ↦ ?_
        have hpow4 : |W n (X₀ ω)| ^ 4 = |W n (X₀ ω)| ^ 2 * W n (X₀ ω) ^ 2 := by
          rw [← sq_abs (W n (X₀ ω))]; ring
        rw [hpow4]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hW_bdd _) 2)
          (sq_nonneg _)
      have hterm2 : ∀ j : ℕ, ∫ ω, |Z₂ n j ω| ^ (2 + (2 : ℝ)) ∂P =
          (α n / (n : ℝ)) ^ 4 * ∫ ω, |W n (X₀ ω) - ∫ ω', W n (X₀ ω') ∂P| ^ 4 ∂P := fun j ↦ by
        have hk_id : IdentDistrib (fun ω ↦ |W n (X j ω) - ∫ ω', W n (X₀ ω') ∂P| ^ 4)
            (fun ω ↦ |W n (X₀ ω) - ∫ ω', W n (X₀ ω') ∂P| ^ 4) P P :=
          (hid j).comp ((((hW_meas n).comp measurable_fst).sub measurable_const).norm.pow_const 4)
        have hpow : (fun ω ↦ |Z₂ n j ω| ^ (2 + (2 : ℝ))) =
            fun ω ↦ (α n / (n : ℝ)) ^ 4 * |W n (X j ω) - ∫ ω', W n (X₀ ω') ∂P| ^ 4 := by
          ext ω; dsimp [Z₂]
          rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, abs_mul,
            abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)), mul_pow]
        rw [hpow, integral_const_mul, hk_id.integral_eq]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm2 j, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have hα_pow4 : (α n / (n : ℝ)) ^ 4 =
          smallBallProb P X₀ χ (h₀ n) ^ 2 / ((n : ℝ) ^ 2 * D n χ ^ 2) := by
        dsimp only [α]
        rw [div_pow, show (Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)) ^ 4 =
            ((Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]
        field_simp
      calc (n : ℝ) * ((α n / (n : ℝ)) ^ 4 * ∫ ω, |W n (X₀ ω) - ∫ ω', W n (X₀ ω') ∂P| ^ 4 ∂P)
          ≤ (n : ℝ) * ((α n / (n : ℝ)) ^ 4 * (16 * MW ^ 2 * ∫ ω, W n (X₀ ω) ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_sub4 (by positivity)) hn_pos.le
        _ ≤ (n : ℝ) * ((smallBallProb P X₀ χ (h₀ n) ^ 2 / ((n : ℝ) ^ 2 * cD ^ 2)) *
              (16 * MW ^ 2 * ∫ ω, W n (X₀ ω) ^ 2 ∂P)) := by
            rw [hα_pow4]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) hn_pos.le
            refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcD_pos.le hDn_pos 2) (sq_nonneg _)
        _ = C₂ * ((smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) *
              ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹ * (cD ^ 2)⁻¹) := by
            dsimp [C₂, MW]
            have hL_ne : smallBallProb P X₀ χ (h₀ n) ≠ 0 := hL.ne'
            have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hcD_ne : cD ≠ 0 := hcD_pos.ne'
            field_simp
    have hcomb := (hlyap1.const_mul 8).add (hlyap2.const_mul (8 * |mΦ χ| ^ 4))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomb
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) (.of_forall fun n ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨MW, _, hMW⟩ := hW_all_bdd n
    have hW_int : Integrable (fun ω ↦ W n (X₀ ω)) P :=
      Integrable.of_bound ((hW_meas n).comp hX₀).aestronglyMeasurable MW (.of_forall fun _ ↦ hMW _)
    have hU₁_int : Integrable (U₁ n) P :=
      ((hΦ_L4 n).integrable (by norm_num)).bdd_mul ((hW_meas n).comp hX₀).aestronglyMeasurable
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hMW _)
    have hsplit_ω : ∀ ω, Z_arr n j ω = Z₁ n j ω - mΦ χ * Z₂ n j ω := fun ω ↦ by
      have hmean_split : ∫ ω', U₀ n ω' ∂P = (∫ ω', U₁ n ω' ∂P) - mΦ χ * ∫ ω', W n (X₀ ω') ∂P := by
        have hc : U₀ n = fun ω' ↦ U₁ n ω' - mΦ χ * W n (X₀ ω') := by
          ext ω'; dsimp [U₀, U₁, Φc]; ring
        rw [hc, integral_sub hU₁_int (hW_int.const_mul _), integral_const_mul]
      dsimp only [Z_arr, Z₁, Z₂, Φc]
      rw [hmean_split]; ring
    have hint_lhs : Integrable (fun ω ↦ |Z_arr n j ω| ^ (2 + (2 : ℝ))) P :=
      hZ_int n j (Finset.mem_range.mp hj)
    have hZ₁_L4 : MemLp (Z₁ n j) 4 P :=
      (((hid j).comp (((hW_meas n).comp measurable_fst).mul
        ((hΦ_meas n).comp measurable_snd))).symm.memLp_snd
        ((hΦ_L4 n).of_le_mul (((hW_meas n).comp hX₀).aestronglyMeasurable.mul
          (hΦ_L4 n).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            dsimp only [Function.comp_apply, Pi.mul_apply]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hMW _) (abs_nonneg _)))
        |>.sub (memLp_const _)).const_mul _
    have hZ₂_L4 : MemLp (Z₂ n j) 4 P :=
      (((hid j).comp (((hW_meas n).comp measurable_fst).sub measurable_const)).symm.memLp_snd
        ((MemLp.of_bound ((hW_meas n).comp hX₀).aestronglyMeasurable MW
          (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hMW _)).sub
          (memLp_const _))).const_mul _
    have hi1 : Integrable (fun ω ↦ |Z₁ n j ω| ^ (2 + (2 : ℝ))) P := by
      rw [show (2 : ℝ) + 2 = 4 by norm_num]
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
        hZ₁_L4.integrable_norm_rpow (by norm_num) (by norm_num)
    have hi2 : Integrable (fun ω ↦ |Z₂ n j ω| ^ (2 + (2 : ℝ))) P := by
      rw [show (2 : ℝ) + 2 = 4 by norm_num]
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
        hZ₂_L4.integrable_norm_rpow (by norm_num) (by norm_num)
    have hi_sum : Integrable (fun ω ↦ 8 * |Z₁ n j ω| ^ (2 + (2 : ℝ)) +
        (8 * |mΦ χ| ^ 4) * |Z₂ n j ω| ^ (2 + (2 : ℝ))) P :=
      (hi1.const_mul 8).add (hi2.const_mul (8 * |mΦ χ| ^ 4))
    calc ∫ ω, |Z_arr n j ω| ^ (2 + (2 : ℝ)) ∂P
        ≤ ∫ ω, (8 * |Z₁ n j ω| ^ (2 + (2 : ℝ)) +
            (8 * |mΦ χ| ^ 4) * |Z₂ n j ω| ^ (2 + (2 : ℝ))) ∂P := by
          refine integral_mono hint_lhs hi_sum fun ω ↦ ?_
          dsimp only
          have h22 : (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) := by norm_num
          rw [h22, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, hsplit_ω ω]
          have hsq : |Z₁ n j ω - mΦ χ * Z₂ n j ω| ^ 2 ≤
              2 * (|Z₁ n j ω| ^ 2 + (|mΦ χ| * |Z₂ n j ω|) ^ 2) := by
            have htri : |Z₁ n j ω - mΦ χ * Z₂ n j ω| ≤ |Z₁ n j ω| + |mΦ χ| * |Z₂ n j ω| := by
              rw [← abs_mul]; exact abs_sub _ _
            nlinarith only [htri, abs_nonneg (Z₁ n j ω - mΦ χ * Z₂ n j ω), abs_nonneg (Z₁ n j ω),
              abs_nonneg (mΦ χ), abs_nonneg (Z₂ n j ω),
              sq_nonneg (|Z₁ n j ω| - |mΦ χ| * |Z₂ n j ω|)]
          have h1 : |Z₁ n j ω - mΦ χ * Z₂ n j ω| ^ 4 ≤
              2 * (|Z₁ n j ω| ^ 4 + (|mΦ χ| * |Z₂ n j ω|) ^ 4) * 4 := by
            nlinarith only [hsq, sq_nonneg (|Z₁ n j ω - mΦ χ * Z₂ n j ω| ^ 2),
              sq_nonneg (|Z₁ n j ω| ^ 2 - (|mΦ χ| * |Z₂ n j ω|) ^ 2)]
          linarith only [h1, show (|mΦ χ| * |Z₂ n j ω|) ^ 4 = |mΦ χ| ^ 4 * |Z₂ n j ω| ^ 4 by ring]
      _ = 8 * (∫ ω, |Z₁ n j ω| ^ (2 + (2 : ℝ)) ∂P) +
            (8 * |mΦ χ| ^ 4) * ∫ ω, |Z₂ n j ω| ^ (2 + (2 : ℝ)) ∂P := by
          rw [integral_add (hi1.const_mul 8) (hi2.const_mul (8 * |mΦ χ| ^ 4)),
            integral_const_mul, integral_const_mul]
  have hCLT : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range n, Z_arr n j ω)
      atTop Z (fun _ ↦ P) P' :=
    ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov two_pos
      (fun n j _ ↦ (hZ_meas n j).aestronglyMeasurable) hZ_int hZ_lyap hZ_indep hZ_mean hZ_var hZ
  have hbias_det : Tendsto (fun n ↦
      α n * ((∑ i : Fin B, g i *
          ((μK n i)⁻¹ * ∫ ω', Φc n (Y₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)) -
        asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - R n χ)) atTop (𝓝 0) := by
    have hbias_o := oracle_bias_sub_asymNormBiasCoeff_isLittleO hX₀ hK hC hg_sum hg_orth
      (fun n ↦ (hcv n).1) hb hτ hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 hτ_rate hR_local
    have hαh2_O : (fun n ↦ α n * h₀ n ^ 2) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
      obtain ⟨C₀, hC₀⟩ := hh₀_rate.bound
      refine Asymptotics.IsBigO.of_bound (Real.sqrt |C₀|) ?_
      filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hC₀] with n ⟨hn1, hL⟩ hDn_pos hn_bd
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
      rw [Real.norm_eq_abs, norm_one, mul_one, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have hsq_eq : (Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * h₀ n ^ 2) ^ 2 =
          ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * h₀ n ^ 4 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hbd1 : ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * h₀ n ^ 4 ≤ |C₀| := by
        rw [Real.norm_eq_abs, norm_one, mul_one,
          abs_of_nonneg (by positivity)] at hn_bd
        exact hn_bd.trans (le_abs_self C₀)
      have hle_sqrt : Real.sqrt (((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * h₀ n ^ 4) ≤
          Real.sqrt |C₀| := Real.sqrt_le_sqrt hbd1
      rwa [← hsq_eq, Real.sqrt_sq (by positivity)] at hle_sqrt
    have hprod_o := hαh2_O.mul_isLittleO
      ((Asymptotics.isLittleO_const_iff (c := (1 : ℝ)) one_ne_zero).mpr
        hbias_o.tendsto_div_nhds_zero)
    simp only [mul_one] at hprod_o
    rw [Asymptotics.isLittleO_const_iff (c := (1 : ℝ)) one_ne_zero] at hprod_o
    refine hprod_o.congr' (.of_forall fun n ↦ ?_)
    have hh2_ne : h₀ n ^ 2 ≠ 0 := pow_ne_zero 2 (hb.1 n).ne'
    dsimp only [Pi.mul_apply, μK, Φc]
    rw [mul_assoc, mul_div_cancel₀ _ hh2_ne]
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hCLT (fun n ↦ ?_) ?_
  · refine (measurable_const.mul (((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_functionalKernelEst hK.measurable (hΦ_meas n)
        (C i * h₀ n) n (fun k _ ↦ hX_meas k) (fun k _ ↦ hY_meas k) χ)).sub
      measurable_const).sub measurable_const |>.sub measurable_const)).aemeasurable
  · intro ε hε
    let eCent : ℕ → Fin B → Ω → ℝ := fun n i ω ↦
      ((n : ℝ) * μK n i)⁻¹ * ∑ k : Fin n, Φc n (Y k ω) * K (‖X k ω - χ‖ / (C i * h₀ n))
    let detRem : ℕ → ℝ := fun n ↦
      α n * ((∑ i : Fin B, g i *
          ((μK n i)⁻¹ * ∫ ω', Φc n (Y₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)) -
        asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - R n χ)
    have hstoch := denom_replacement_tendsto_measure_zero hX_meas hY_meas hindep hX₀ hY₀ hid hK
      hC hg_sum hΦ_meas hcv hb hmΦ_cont hD_lower hD_cont hR_var hR_chi
      (show 0 < ε / 2 by positivity)
    have hlim : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤
        |α n * ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
          mΦ χ - ∑ i : Fin B, g i * eCent n i ω)|} +
        P.real {ω : Ω | ε / 2 ≤ |detRem n|}) atTop (𝓝 0) := by
      have hdet0 : Tendsto (fun n ↦ P.real {ω : Ω | ε / 2 ≤ |detRem n|}) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds] at hbias_det ⊢
        intro δ hδ
        filter_upwards [hbias_det (ε / 2) (by positivity)] with n hn
        rw [Real.dist_eq, sub_zero] at hn
        have hemp : {ω : Ω | ε / 2 ≤ |detRem n|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hω ↦ not_lt_of_ge hω hn
        rw [hemp, measureReal_empty, dist_self]
        exact hδ
      have h := hstoch.add hdet0; rw [add_zero] at h; exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiff_id : ∀ ω,
        Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
            mΦ χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - R n χ) -
        ∑ j ∈ Finset.range n, Z_arr n j ω =
        α n * ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
          mΦ χ - ∑ i : Fin B, g i * eCent n i ω) + detRem n := by
      intro ω
      have hZ_sum : ∑ j ∈ Finset.range n, Z_arr n j ω =
          α n * ((∑ i : Fin B, g i * eCent n i ω) -
            ∑ i : Fin B, g i *
              ((μK n i)⁻¹ * ∫ ω', Φc n (Y₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P)) := by
        dsimp only [Z_arr]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Fin.sum_univ_eq_sum_range]
        have h1 : (n : ℝ)⁻¹ * ∑ k : Fin n, W n (X k ω) * Φc n (Y k ω) =
            ∑ i : Fin B, g i * eCent n i ω := by
          dsimp only [W, eCent]
          simp_rw [oracleRowWeight_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_inv]; ring
        have h2 : ∫ ω', U₀ n ω' ∂P =
            ∑ i : Fin B, g i *
              ((μK n i)⁻¹ * ∫ ω', Φc n (Y₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P) := by
          dsimp only [U₀, W]
          simp only [oracleRowWeight_apply]
          have hrew_u : (fun ω' ↦ (∑ i : Fin B, g i * (K (‖X₀ ω' - χ‖ / (C i * h₀ n)) / μK n i)) *
              Φc n (Y₀ ω')) =
              fun ω' ↦ ∑ i : Fin B, (g i * (μK n i)⁻¹) *
                (Φc n (Y₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n))) := by
            ext ω'; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          have hint_i : ∀ i : Fin B,
              Integrable (fun ω' ↦ Φc n (Y₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n))) P := fun i ↦ by
            have hKm : Measurable (fun ω' ↦ K (‖X₀ ω' - χ‖ / (C i * h₀ n))) :=
              hK.measurable.comp
                ((((continuous_sub_right χ).norm.measurable).comp hX₀).div_const _)
            exact (((hΦc_L4 n).integrable (by norm_num)).norm.mul_const (K 0)).mono'
              (((hΦc_meas n).comp hY₀).aestronglyMeasurable.mul hKm.aestronglyMeasurable)
              (.of_forall fun ω' ↦ by
                simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
                exact mul_le_mul_of_nonneg_left (hK.le_zero _) (abs_nonneg _))
          rw [hrew_u, integral_finsetSum _ fun i _ ↦ (hint_i i).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul]; ring
        rw [mul_sub, show (α n / (n : ℝ)) * ∑ k : Fin n, W n (X k ω) * Φc n (Y k ω) =
            α n * ((n : ℝ)⁻¹ * ∑ k : Fin n, W n (X k ω) * Φc n (Y k ω)) by ring, h1,
          show (α n / (n : ℝ)) * ((n : ℝ) * ∫ ω', U₀ n ω' ∂P) =
            α n * ∫ ω', U₀ n ω' ∂P by field_simp [hn_pos.ne'], h2, ← mul_sub]
      rw [hZ_sum]; dsimp only [α, detRem]; ring
    refine (measureReal_mono (s₂ := {ω | ε / 2 ≤
      |α n * ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
        mΦ χ - ∑ i : Fin B, g i * eCent n i ω)|} ∪ {ω : Ω | ε / 2 ≤ |detRem n|})
      fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
    rw [hdiff_id ω] at hω
    by_contra! hboth
    have htri := abs_add_le
      (α n * ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
        mΦ χ - ∑ i : Fin B, g i * eCent n i ω)) (detRem n)
    linarith

end Theorem38

end Papers.arxiv_2511_16389
