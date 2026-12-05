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

public import Papers.arxiv_2511_16389.FunctionalKernelDefs
public import Papers.arxiv_2511_16389.SmallBallMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Independence.Integration

/-!
# Master Finite-Sample Ratio-Remainder Bias Bound

This module proves the master finite-sample ratio-remainder bound (`abs_bias_sub_oracle_le`)
comparing the expectation of the functional Nadaraya--Watson estimator against the
deterministic-denominator oracle expectation, used throughout the bias expansions of Birke and
Greger (`arXiv:2511.16389v1`) in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».abs_bias_sub_oracle_le`: master finite-sample $O((n L_\chi(h))^{-1})$
  ratio-remainder bound against the deterministic-denominator oracle expectation.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):

- Theorem 3.1 (`\label{Ferraty07T1}`, lines 339--344) and Theorem 3.3 (`\label{TheoBias}`,
  lines 399--408): finite-sample stochastic-denominator remainder $O((n L_\chi(h))^{-1})$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Master Ratio Bias Decomposition and Single-Bandwidth Bias -/

section RatioBias

private lemma norm_exp_neg_le_div {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x * Real.exp (-(c * x)) ≤ 1 / c := by
  have h1 : c * x + 1 ≤ Real.exp (c * x) := Real.add_one_le_exp (c * x)
  have hpos : 0 < Real.exp (c * x) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos hc]
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx
  linarith

private lemma sq_exp_neg_le_div {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(c * x)) ≤ 4 / c ^ 2 := by
  have h1 := norm_exp_neg_le_div (c := c / 2) (x := x) (by positivity) hx
  have hnonneg : 0 ≤ x * Real.exp (-(c / 2 * x)) :=
    mul_nonneg hx (Real.exp_pos _).le
  have hsq : (x * Real.exp (-(c / 2 * x))) ^ 2 ≤ (1 / (c / 2)) ^ 2 :=
    pow_le_pow_left₀ hnonneg h1 2
  have hexp : (x * Real.exp (-(c / 2 * x))) ^ 2 = x ^ 2 * Real.exp (-(c * x)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hrhs : (1 / (c / 2)) ^ 2 = 4 / c ^ 2 := by field_simp; ring
  linarith

private lemma integral_mul_norm_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω| * |g ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hfg := integral_mul_norm_le_Lp_mul_Lq hpq (h2 ▸ hf) (h2 ▸ hg)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] at hfg ⊢
  exact hfg

private lemma oracle_num_moments {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    {K Φ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hΦ_meas : Measurable Φ)
    (hΦ_L2 : MemLp (fun ω ↦ Φ (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {χ : E} {h M₂ : ℝ} (hh : 0 < h) (hL : 0 < smallBallProb P X₀ χ h)
    (hM₂_nonneg : 0 ≤ M₂)
    (hloc_L2 : ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h}, (Φ (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
      M₂ * smallBallProb P X₀ χ h) :
    MemLp (fun ω ↦ (Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h)) 2 P ∧
      ∫ ω, ((Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h)) ^ 2 ∂P ≤
        K 0 ^ 2 * M₂ * smallBallProb P X₀ χ h ∧
      |∫ ω, (Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h) ∂P| ≤
        K 0 * Real.sqrt M₂ * smallBallProb P X₀ χ h := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const h)
  let Z₀ : Ω → ℝ := fun ω ↦ Φ (Y₀ ω) - mΦ χ
  have hZ₀_L2 : MemLp Z₀ 2 P := hΦ_L2.sub (memLp_const (mΦ χ))
  let U₀ : Ω → ℝ := fun ω ↦ Z₀ ω * gX (X₀ ω)
  let L : ℝ := smallBallProb P X₀ χ h
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hU₀_L2 : MemLp U₀ 2 P := by
    refine MemLp.mono' (hZ₀_L2.norm.const_mul (K 0))
      (((hΦ_meas.comp hY₀).sub measurable_const).mul (hgX_meas.comp hX₀)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    dsimp [U₀, gX]
    rw [abs_mul, abs_of_nonneg (hK.nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK.le_zero _) (abs_nonneg _)
  let ball : Set Ω := {ω | ‖X₀ ω - χ‖ ≤ h}
  have hball_meas : MeasurableSet ball :=
    measurableSet_le ((continuous_sub_right χ).norm.measurable.comp hX₀) measurable_const
  have hU₀_sq_le : ∫ ω, U₀ ω ^ 2 ∂P ≤ K 0 ^ 2 * M₂ * L := by
    have hZ0_ball_int : Integrable (ball.indicator fun ω ↦ Z₀ ω ^ 2) P :=
      hZ₀_L2.integrable_sq.indicator hball_meas
    have hle : ∫ ω, U₀ ω ^ 2 ∂P ≤ ∫ ω, K 0 ^ 2 * ball.indicator (fun ω ↦ Z₀ ω ^ 2) ω ∂P := by
      refine integral_mono hU₀_L2.integrable_sq (hZ0_ball_int.const_mul (K 0 ^ 2)) fun ω ↦ ?_
      dsimp [U₀, gX]
      by_cases hω : ω ∈ ball
      · rw [Set.indicator_of_mem hω, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2) (sq_nonneg _)
      · have hgt : ‖X₀ ω - χ‖ / h ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
          hω ((div_le_one hh).mp hm.2)
        simp [Set.indicator_of_notMem hω, hK.1 _ hgt]
    calc ∫ ω, U₀ ω ^ 2 ∂P
        ≤ K 0 ^ 2 * ∫ ω, ball.indicator (fun ω ↦ Z₀ ω ^ 2) ω ∂P :=
          hle.trans_eq (integral_const_mul _ _)
      _ = K 0 ^ 2 * ∫ ω in ball, Z₀ ω ^ 2 ∂P := by rw [integral_indicator hball_meas]
      _ ≤ K 0 ^ 2 * (M₂ * L) := mul_le_mul_of_nonneg_left hloc_L2 (sq_nonneg _)
      _ = K 0 ^ 2 * M₂ * L := by ring
  have hμU_abs_le : |∫ ω, U₀ ω ∂P| ≤ K 0 * Real.sqrt M₂ * L := by
    have h1 : MemLp (ball.indicator Z₀) 2 P := MemLp.indicator hball_meas.nullMeasurableSet hZ₀_L2
    have h2 : MemLp (ball.indicator fun _ ↦ (K 0 : ℝ)) 2 P :=
      MemLp.indicator hball_meas.nullMeasurableSet (memLp_const (K 0))
    have hcs := integral_mul_norm_le_sqrt_mul_sqrt h1 h2
    have hind1 : ∫ ω, (ball.indicator Z₀ ω) ^ 2 ∂P = ∫ ω in ball, Z₀ ω ^ 2 ∂P := by
      rw [← integral_indicator hball_meas]
      exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ ball <;> simp [hω])
    have hind2 : ∫ ω, (ball.indicator (fun _ ↦ (K 0 : ℝ)) ω) ^ 2 ∂P = K 0 ^ 2 * L := by
      have heq : (fun ω ↦ (ball.indicator (fun _ ↦ (K 0 : ℝ)) ω) ^ 2) =
          ball.indicator (fun _ ↦ K 0 ^ 2) := by
        ext ω; by_cases hω : ω ∈ ball <;> simp [hω]
      rw [heq, integral_indicator hball_meas, setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    have hdom_prod : Integrable (fun ω ↦ |ball.indicator Z₀ ω| *
        |ball.indicator (fun _ ↦ (K 0 : ℝ)) ω|) P :=
      h1.norm.integrable_mul h2.norm
    calc |∫ ω, U₀ ω ∂P| ≤ ∫ ω, |U₀ ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm U₀
      _ ≤ ∫ ω, |ball.indicator Z₀ ω| * |ball.indicator (fun _ ↦ (K 0 : ℝ)) ω| ∂P := by
          refine integral_mono (hU₀_L2.integrable one_le_two).norm hdom_prod fun ω ↦ ?_
          dsimp [U₀, gX]
          by_cases hω : ω ∈ ball
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, abs_mul,
              abs_of_nonneg (hK.nonneg _), abs_of_pos hK0_pos]
            exact mul_le_mul_of_nonneg_left (hK.le_zero _) (abs_nonneg _)
          · have hgt : ‖X₀ ω - χ‖ / h ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
              hω ((div_le_one hh).mp hm.2)
            simp [Set.indicator_of_notMem hω, hK.1 _ hgt]
      _ ≤ Real.sqrt (∫ ω in ball, Z₀ ω ^ 2 ∂P) * Real.sqrt (K 0 ^ 2 * L) := by
          simpa [hind1, hind2] using hcs
      _ ≤ Real.sqrt (M₂ * L) * (K 0 * Real.sqrt L) := by
          refine mul_le_mul (Real.sqrt_le_sqrt hloc_L2) ?_ (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0_pos.le]
      _ = K 0 * Real.sqrt M₂ * L := by
          rw [Real.sqrt_mul hM₂_nonneg,
            show Real.sqrt M₂ * Real.sqrt L * (K 0 * Real.sqrt L) =
              K 0 * Real.sqrt M₂ * (Real.sqrt L * Real.sqrt L) by ring,
            Real.mul_self_sqrt hL.le]
  exact ⟨hU₀_L2, hU₀_sq_le, hμU_abs_le⟩

private lemma ratio_l2_bound {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K Φ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hΦ_meas : Measurable Φ)
    (hΦ_L2 : MemLp (fun ω ↦ Φ (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {χ : E} {h M₂ : ℝ} (hh : 0 < h)
    (hloc_L2 : ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h}, (Φ (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
      M₂ * smallBallProb P X₀ χ h) :
    MemLp (fun ω ↦ (∑ k : Fin n, (Φ (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / h)) /
        ∑ k : Fin n, K (‖X k ω - χ‖ / h)) 2 P ∧
      ∫ ω, ((∑ k : Fin n, (Φ (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / h)) /
          ∑ k : Fin n, K (‖X k ω - χ‖ / h)) ^ 2 ∂P ≤
        (n : ℝ) * M₂ * smallBallProb P X₀ χ h := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const h)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Φ (Y k ω) - mΦ χ
  let Z₀ : Ω → ℝ := fun ω ↦ Φ (Y₀ ω) - mΦ χ
  have hZ₀_L2 : MemLp Z₀ 2 P := hΦ_L2.sub (memLp_const (mΦ χ))
  let W : Fin n → Ω → ℝ := fun k ω ↦ gX (X k ω)
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, W k ω
  let N : Ω → ℝ := fun ω ↦ ∑ k : Fin n, Z k ω * W k ω
  let L : ℝ := smallBallProb P X₀ χ h
  let ball_k : Fin n → Set Ω := fun k ↦ {ω | ‖X k ω - χ‖ ≤ h}
  have hbk_meas : ∀ k, MeasurableSet (ball_k k) := fun k ↦
    measurableSet_le ((continuous_sub_right χ).norm.measurable.comp (hX_meas k)) measurable_const
  let dom : Ω → ℝ := fun ω ↦ ∑ k : Fin n, (ball_k k).indicator (fun ω ↦ Z k ω ^ 2) ω
  have hZk_L2 : ∀ k : Fin n, MemLp (Z k) 2 P := fun k ↦
    ((hid k).comp ((hΦ_meas.comp measurable_snd).sub measurable_const)).symm.memLp_snd hZ₀_L2
  have hdom_int : Integrable dom P :=
    integrable_finsetSum _ fun k _ ↦ ((hZk_L2 k).integrable_sq).indicator (hbk_meas k)
  have hdom_mean : ∫ ω, dom ω ∂P ≤ (n : ℝ) * M₂ * L := by
    dsimp [dom]
    rw [integral_finsetSum _ fun k _ ↦ ((hZk_L2 k).integrable_sq).indicator (hbk_meas k)]
    have hk : ∀ k : Fin n, ∫ ω, (ball_k k).indicator (fun ω ↦ Z k ω ^ 2) ω ∂P ≤ M₂ * L := by
      intro k
      let ψ : E × ℝ → ℝ := fun p ↦ if ‖p.1 - χ‖ ≤ h then (Φ p.2 - mΦ χ) ^ 2 else 0
      have hψ : Measurable ψ :=
        Measurable.ite
          (measurableSet_le ((continuous_sub_right χ).norm.measurable.comp measurable_fst)
            measurable_const)
          (((hΦ_meas.comp measurable_snd).sub measurable_const).pow_const 2) measurable_const
      have hid_k : ∫ ω, ψ (X k ω, Y k ω) ∂P = ∫ ω, ψ (X₀ ω, Y₀ ω) ∂P :=
        ((hid k).comp hψ).integral_eq
      have heq1 : (ball_k k).indicator (fun ω ↦ Z k ω ^ 2) = fun ω ↦ ψ (X k ω, Y k ω) := by
        ext ω; by_cases hω : ‖X k ω - χ‖ ≤ h <;> simp [ball_k, ψ, Z, hω]
      have hball0 : MeasurableSet {ω | ‖X₀ ω - χ‖ ≤ h} :=
        measurableSet_le ((continuous_sub_right χ).norm.measurable.comp hX₀) measurable_const
      have heq0 : ({ω | ‖X₀ ω - χ‖ ≤ h} : Set Ω).indicator (fun ω ↦ Z₀ ω ^ 2) =
          fun ω ↦ ψ (X₀ ω, Y₀ ω) := by
        ext ω; by_cases hω : ‖X₀ ω - χ‖ ≤ h <;> simp [ψ, Z₀, hω]
      rw [heq1, hid_k, ← heq0, integral_indicator hball0]
      exact hloc_L2
    exact (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq (by simp [mul_assoc])
  have hpw : ∀ ω, (N ω / S ω) ^ 2 ≤ dom ω := by
    intro ω
    have hWk_nn : ∀ j : Fin n, 0 ≤ W j ω := fun j ↦ hK.nonneg _
    have hS_nonneg : 0 ≤ S ω := Finset.sum_nonneg fun k _ ↦ hWk_nn k
    rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
    · rw [← hS0, div_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    · have hcs : N ω ^ 2 ≤ (∑ k : Fin n, Z k ω ^ 2 * W k ω) * S ω := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun k ↦ Z k ω * Real.sqrt (W k ω)) (fun k ↦ Real.sqrt (W k ω))
        have h2 : ∑ k : Fin n, (Z k ω * Real.sqrt (W k ω)) * Real.sqrt (W k ω) = N ω :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_assoc, Real.mul_self_sqrt (hWk_nn k)]
        have h3 : ∑ k : Fin n, (Z k ω * Real.sqrt (W k ω)) ^ 2 =
            ∑ k : Fin n, Z k ω ^ 2 * W k ω :=
          Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hWk_nn k)]
        have h4 : ∑ k : Fin n, Real.sqrt (W k ω) ^ 2 = S ω :=
          Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hWk_nn k)
        rwa [h2, h3, h4] at h1
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS_pos)]
      calc N ω ^ 2 ≤ (∑ k : Fin n, Z k ω ^ 2 * W k ω) * S ω := hcs
        _ ≤ (dom ω * S ω) * S ω := by
            refine mul_le_mul_of_nonneg_right ?_ hS_pos.le
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hk : ω ∈ ball_k k
            · rw [Set.indicator_of_mem hk]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun j ↦ W j ω) (fun j _ ↦ hWk_nn j)
                  (Finset.mem_univ k)) (sq_nonneg _)
            · have hgt : ‖X k ω - χ‖ / h ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
                hk ((div_le_one hh).mp hm.2)
              simp [Set.indicator_of_notMem hk, W, gX, hK.1 _ hgt]
        _ = dom ω * S ω ^ 2 := by ring
  have hN_meas : Measurable N :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (((hΦ_meas.comp (hY_meas k)).sub measurable_const).mul (hgX_meas.comp (hX_meas k)))
  have hS_meas0 : Measurable S :=
    Finset.measurable_sum Finset.univ fun k _ ↦ hgX_meas.comp (hX_meas k)
  have hNS_meas : AEStronglyMeasurable (fun ω ↦ N ω / S ω) P :=
    (hN_meas.div hS_meas0).aestronglyMeasurable
  have hNS_L2 : MemLp (fun ω ↦ N ω / S ω) 2 P :=
    memLp_two_iff_integrable_sq hNS_meas |>.mpr
      (hdom_int.mono' (hNS_meas.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω))
  exact ⟨hNS_L2, (integral_mono hNS_L2.integrable_sq hdom_int hpw).trans hdom_mean⟩

private lemma sum_kernel_l2_bound {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {X : ℕ → Ω → E} (hX_meas : ∀ k, Measurable (X k))
    (hX_fin_indep : iIndepFun (fun k : Fin n ↦ X k) P)
    {X₀ : Ω → E} (hX₀ : Measurable X₀) (hX_id : ∀ k, IdentDistrib (X k) X₀ P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} {h : ℝ} (hh : 0 < h) :
    MemLp (fun ω ↦ (∑ k : Fin n, K (‖X k ω - χ‖ / h)) -
        (n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / h) ∂P) 2 P ∧
      ∫ ω, ((∑ k : Fin n, K (‖X k ω - χ‖ / h)) -
          (n : ℝ) * ∫ ω', K (‖X₀ ω' - χ‖ / h) ∂P) ^ 2 ∂P ≤
        (n : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ h := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const h)
  let W : Fin n → Ω → ℝ := fun k ω ↦ gX (X k ω)
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, W k ω
  let μK : ℝ := ∫ ω, gX (X₀ ω) ∂P
  let μS : ℝ := (n : ℝ) * μK
  let L : ℝ := smallBallProb P X₀ χ h
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hμ_pos : 0 ≤ μK := (mul_nonneg hK.2.2.1.le (smallBallProb_nonneg P X₀ χ h)).trans hμ_bds.1
  have hL_le1 : L ≤ 1 := smallBallProb_le_one P X₀ χ h
  let V : Fin n → Ω → ℝ := fun k ω ↦ W k ω - μK
  have hV_indep : iIndepFun V P :=
    hX_fin_indep.comp (fun _ x ↦ gX x - μK) fun _ ↦ hgX_meas.sub measurable_const
  have hV_L2 : ∀ k : Fin n, MemLp (V k) 2 P := fun k ↦
    MemLp.of_bound ((hgX_meas.comp (hX_meas k)).sub measurable_const).aestronglyMeasurable (K 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith [hK.nonneg (‖X k ω - χ‖ / h),
              hμ_bds.2.1.trans (mul_le_of_le_one_right hK0_pos.le hL_le1)],
           by linarith [hK.le_zero (‖X k ω - χ‖ / h), hμ_pos]⟩)
  have hS_eq : (fun ω ↦ S ω - μS) = fun ω ↦ ∑ k : Fin n, V k ω := by
    ext ω; simp [S, V, μS, Finset.sum_sub_distrib]
  refine ⟨hS_eq ▸ memLp_finsetSum Finset.univ fun k _ ↦ hV_L2 k, ?_⟩
  have hWk_mean : ∀ k : Fin n, ∫ ω, W k ω ∂P = μK := fun k ↦
    ((hX_id k).comp hgX_meas).integral_eq
  have hV_mean : ∀ k : Fin n, ∫ ω, V k ω ∂P = 0 := fun k ↦ by
    have hgi : Integrable (W k) P :=
      Integrable.of_bound (hgX_meas.comp (hX_meas k)).aestronglyMeasurable (K 0)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    rw [show V k = fun ω ↦ W k ω - μK from rfl, integral_sub hgi (integrable_const μK),
      hWk_mean k, integral_const, probReal_univ, one_smul, sub_self]
  have hpair : ∀ i j : Fin n, i ≠ j → ∫ ω, V i ω * V j ω ∂P = 0 := fun i j hij ↦ by
    rw [(hV_indep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hV_L2 i).aestronglyMeasurable (hV_L2 j).aestronglyMeasurable, hV_mean i, zero_mul]
  have hexp_sum : (fun ω ↦ (S ω - μS) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, V i ω * V j ω := by
    ext ω; rw [congrFun hS_eq ω, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ V i ω * V j ω) P :=
    fun i j ↦ (hV_L2 i).integrable_mul (hV_L2 j)
  rw [hexp_sum, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hdiag : ∑ i : Fin n, ∫ ω, ∑ j : Fin n, V i ω * V j ω ∂P =
      ∑ i : Fin n, ∫ ω, V i ω ^ 2 ∂P := Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j,
      Finset.sum_eq_single i (fun j _ hji ↦ hpair i j hji.symm) (by simp)]
    exact integral_congr_ae (.of_forall fun ω ↦ (sq (V i ω)).symm)
  rw [hdiag]
  have hk_le : ∀ k : Fin n, ∫ ω, V k ω ^ 2 ∂P ≤ K 0 ^ 2 * L := fun k ↦ by
    have hgi : Integrable (W k) P :=
      Integrable.of_bound (hgX_meas.comp (hX_meas k)).aestronglyMeasurable (K 0)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hgi2 : Integrable (fun ω ↦ W k ω ^ 2) P :=
      Integrable.of_bound ((hgX_meas.pow_const 2).comp (hX_meas k)).aestronglyMeasurable
        (K 0 ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
    have hWk2_mean : ∫ ω, W k ω ^ 2 ∂P = ∫ ω, gX (X₀ ω) ^ 2 ∂P :=
      ((hX_id k).comp (hgX_meas.pow_const 2)).integral_eq
    have hlin : Integrable (fun ω ↦ 2 * μK * W k ω - μK ^ 2) P :=
      (hgi.const_mul (2 * μK)).sub (integrable_const (μK ^ 2))
    have hlin_val : ∫ ω, (2 * μK * W k ω - μK ^ 2) ∂P = μK ^ 2 := by
      rw [integral_sub (hgi.const_mul _) (integrable_const _), integral_const_mul,
        hWk_mean k, integral_const, probReal_univ, one_smul]; ring
    have hexp : (fun ω ↦ V k ω ^ 2) = fun ω ↦ W k ω ^ 2 - (2 * μK * W k ω - μK ^ 2) := by
      ext ω; dsimp [V]; ring
    rw [hexp, integral_sub hgi2 hlin, hlin_val, hWk2_mean]
    linarith [sq_nonneg μK, hμ_bds.2.2]
  exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq (by
    simp only [L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

private lemma sum_centered_num_l2_bound {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ}
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K Φ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hΦ_meas : Measurable Φ)
    {mΦ : E → ℝ} {χ : E} {h M₂ : ℝ}
    (hU₀_L2 : MemLp (fun ω ↦ (Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h)) 2 P)
    (hU₀_sq_le : ∫ ω, ((Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h)) ^ 2 ∂P ≤
      K 0 ^ 2 * M₂ * smallBallProb P X₀ χ h) :
    MemLp (fun ω ↦ ∑ k : Fin n, (Φ (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / h)) 2 P ∧
      ∫ ω, (∑ k : Fin n, (Φ (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / h)) ∂P =
        (n : ℝ) * ∫ ω, (Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h) ∂P ∧
      ∫ ω, ((∑ k : Fin n, (Φ (Y k ω) - mΦ χ) * K (‖X k ω - χ‖ / h)) -
          (n : ℝ) * ∫ ω', (Φ (Y₀ ω') - mΦ χ) * K (‖X₀ ω' - χ‖ / h) ∂P) ^ 2 ∂P ≤
        (n : ℝ) * K 0 ^ 2 * M₂ * smallBallProb P X₀ χ h := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const h)
  let U : Fin n → Ω → ℝ := fun k ω ↦ (Φ (Y k ω) - mΦ χ) * gX (X k ω)
  let U₀ : Ω → ℝ := fun ω ↦ (Φ (Y₀ ω) - mΦ χ) * gX (X₀ ω)
  let N : Ω → ℝ := fun ω ↦ ∑ k : Fin n, U k ω
  let μU : ℝ := ∫ ω, U₀ ω ∂P
  let L : ℝ := smallBallProb P X₀ χ h
  let V : Fin n → Ω → ℝ := fun k ω ↦ U k ω - μU
  have hU_id : ∀ k : Fin n, IdentDistrib (U k) U₀ P P := fun k ↦
    (hid k).comp (((hΦ_meas.comp measurable_snd).sub measurable_const).mul
      (hgX_meas.comp measurable_fst))
  have hV_indep : iIndepFun V P :=
    (hindep.precomp Fin.val_injective).comp (fun _ p ↦ (Φ p.2 - mΦ χ) * gX p.1 - μU) fun _ ↦
      (((hΦ_meas.comp measurable_snd).sub measurable_const).mul
        (hgX_meas.comp measurable_fst)).sub measurable_const
  have hUk_L2 : ∀ k : Fin n, MemLp (U k) 2 P := fun k ↦ (hU_id k).symm.memLp_snd hU₀_L2
  have hV_L2 : ∀ k : Fin n, MemLp (V k) 2 P := fun k ↦ (hUk_L2 k).sub (memLp_const μU)
  have hUk_mean : ∀ k : Fin n, ∫ ω, U k ω ∂P = μU := fun k ↦ (hU_id k).integral_eq
  have hN_mean : ∫ ω, N ω ∂P = (n : ℝ) * μU := by
    dsimp [N]; rw [integral_finsetSum _ fun k _ ↦ (hUk_L2 k).integrable one_le_two]; simp [hUk_mean]
  refine ⟨memLp_finsetSum Finset.univ fun k _ ↦ hUk_L2 k, hN_mean, ?_⟩
  have hV_mean : ∀ k : Fin n, ∫ ω, V k ω ∂P = 0 := fun k ↦ by
    rw [show V k = fun ω ↦ U k ω - μU from rfl,
      integral_sub ((hUk_L2 k).integrable one_le_two) (integrable_const μU),
      hUk_mean k, integral_const, probReal_univ, one_smul, sub_self]
  have hpair : ∀ i j : Fin n, i ≠ j → ∫ ω, V i ω * V j ω ∂P = 0 := fun i j hij ↦ by
    rw [(hV_indep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hV_L2 i).aestronglyMeasurable (hV_L2 j).aestronglyMeasurable, hV_mean i, zero_mul]
  have hexp_sum : (fun ω ↦ (N ω - (n : ℝ) * μU) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, V i ω * V j ω := by
    ext ω
    have hsub : N ω - (n : ℝ) * μU = ∑ k : Fin n, V k ω := by
      simp [N, V, Finset.sum_sub_distrib]
    rw [hsub, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ V i ω * V j ω) P :=
    fun i j ↦ (hV_L2 i).integrable_mul (hV_L2 j)
  rw [hexp_sum, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hdiag : ∑ i : Fin n, ∫ ω, ∑ j : Fin n, V i ω * V j ω ∂P =
      ∑ i : Fin n, ∫ ω, V i ω ^ 2 ∂P := Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j,
      Finset.sum_eq_single i (fun j _ hji ↦ hpair i j hji.symm) (by simp)]
    exact integral_congr_ae (.of_forall fun ω ↦ (sq (V i ω)).symm)
  rw [hdiag]
  have hk_le : ∀ k : Fin n, ∫ ω, V k ω ^ 2 ∂P ≤ K 0 ^ 2 * M₂ * L := fun k ↦ by
    have hUk2_mean : ∫ ω, U k ω ^ 2 ∂P = ∫ ω, U₀ ω ^ 2 ∂P :=
      ((hU_id k).comp (measurable_id.pow_const 2)).integral_eq
    have hlin : Integrable (fun ω ↦ 2 * μU * U k ω - μU ^ 2) P :=
      (((hUk_L2 k).integrable one_le_two).const_mul (2 * μU)).sub (integrable_const (μU ^ 2))
    have hlin_val : ∫ ω, (2 * μU * U k ω - μU ^ 2) ∂P = μU ^ 2 := by
      rw [integral_sub (((hUk_L2 k).integrable one_le_two).const_mul _) (integrable_const _),
        integral_const_mul, hUk_mean k, integral_const, probReal_univ, one_smul]; ring
    have hexp : (fun ω ↦ V k ω ^ 2) = fun ω ↦ U k ω ^ 2 - (2 * μU * U k ω - μU ^ 2) := by
      ext ω; dsimp [V]; ring
    rw [hexp, integral_sub (hUk_L2 k).integrable_sq hlin, hlin_val, hUk2_mean]
    linarith [sq_nonneg μU, hU₀_sq_le]
  exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq (by
    simp only [L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

/-- Master finite-sample ratio-remainder bound between the expected functional kernel estimator
$\mathbb{E}[\widehat{m}_{\Phi_n}(\chi)]$ and the deterministic-denominator oracle expectation
$\mathbb{E}[(\Phi_n(Y_0) - m_{\Phi}(\chi)) K(\|X_0 - \chi\| / h)] /
\mathbb{E}[K(\|X_0 - \chi\| / h)] + m_{\Phi}(\chi)$: when $\Phi_n(Y_0)$ has a conditional second
moment bounded by $M_2$ on the small ball $\|X_0 - \chi\| \le h$ (i.e.
$\mathbb{E}[(\Phi_n(Y_0) - m_\Phi(\chi))^2 \mathbf{1}_{\{\|X_0 - \chi\| \le h\}}] \le M_2
L_\chi(h)$), the difference is bounded by $C / (n L_\chi(h))$ with an explicit constant depending
only on $K$, $|m_\Phi(\chi)|$, and $M_2$. -/
theorem abs_bias_sub_oracle_le {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K Φ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hΦ_meas : Measurable Φ)
    (hΦ_L2 : MemLp (fun ω ↦ Φ (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {χ : E} {h M₂ : ℝ} (hh : 0 < h) (hL : 0 < smallBallProb P X₀ χ h)
    (hM₂_nonneg : 0 ≤ M₂)
    (hloc_L2 : ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h}, (Φ (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
      M₂ * smallBallProb P X₀ χ h) :
    |(∫ ω, (functionalKernelEst K h Φ n X Y χ ω - mΦ χ) ∂P) -
        (∫ ω, (Φ (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P)| ≤
      (|mΦ χ| * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) +
        ((2 * K 0 ^ 2 / K 1 ^ 2 + 2 * K 0 ^ 3 / K 1 ^ 3 +
            3 * (K 0 / K 1) * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) +
            6 * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) ^ (3 : ℕ)) *
          Real.sqrt M₂)) /
        ((n : ℝ) * smallBallProb P X₀ χ h) := by
  let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h)
  have hgX_meas : Measurable gX :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const h)
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, gX (X k ω)
  let N : Ω → ℝ := fun ω ↦ ∑ k : Fin n, (Φ (Y k ω) - mΦ χ) * gX (X k ω)
  let μK : ℝ := ∫ ω, gX (X₀ ω) ∂P
  let μU : ℝ := ∫ ω, (Φ (Y₀ ω) - mΦ χ) * gX (X₀ ω) ∂P
  let L : ℝ := smallBallProb P X₀ χ h
  let μS : ℝ := (n : ℝ) * μK
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  have hμ_pos : 0 < μK := (mul_pos hK1_pos hL).trans_le hμ_bds.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμS_pos : 0 < μS := mul_pos hn_pos hμ_pos
  have hnL_pos : 0 < (n : ℝ) * L := mul_pos hn_pos hL
  have hμS_ge : K 1 * ((n : ℝ) * L) ≤ μS := by
    dsimp [μS]; linarith [mul_le_mul_of_nonneg_left hμ_bds.1 hn_pos.le]
  have hX_id : ∀ k, IdentDistrib (X k) X₀ P P := fun k ↦ (hid k).comp measurable_fst
  have hX_fin_indep : iIndepFun (fun k : Fin n ↦ X k) P :=
    (hindep.precomp Fin.val_injective).comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  obtain ⟨hU₀_L2, hU₀_sq_le, hμU_abs_le⟩ :=
    oracle_num_moments hX₀ hY₀ hK hΦ_meas hΦ_L2 hh hL hM₂_nonneg hloc_L2
  have hS_var_L2 : MemLp (fun ω ↦ S ω - μS) 2 P ∧
      ∫ ω, (S ω - μS) ^ 2 ∂P ≤ (n : ℝ) * K 0 ^ 2 * L :=
    sum_kernel_l2_bound n hX_meas hX_fin_indep hX₀ hX_id hK hh
  have hN_L2 : MemLp N 2 P ∧ ∫ ω, N ω ∂P = (n : ℝ) * μU ∧
      ∫ ω, (N ω - (n : ℝ) * μU) ^ 2 ∂P ≤ (n : ℝ) * K 0 ^ 2 * M₂ * L :=
    sum_centered_num_l2_bound n hindep hid hK hΦ_meas hU₀_L2 hU₀_sq_le
  have h_ratio_L2 : MemLp (fun ω ↦ N ω / S ω) 2 P ∧
      ∫ ω, (N ω / S ω) ^ 2 ∂P ≤ (n : ℝ) * M₂ * L :=
    ratio_l2_bound n hX_meas hY_meas hX₀ hid hK hΦ_meas hΦ_L2 hh hloc_L2
  let D0 : Set Ω := {ω | S ω = 0}
  let Bset : Set Ω := {ω | S ω ≤ μS / 2}
  let Gset : Set Ω := Bsetᶜ
  have hS_meas : Measurable S :=
    Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun k _ ↦ hgX_meas.comp (hX_meas k)
  have hN_meas_top : Measurable N :=
    Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun k _ ↦
      (((hΦ_meas.comp (hY_meas k)).sub measurable_const).mul (hgX_meas.comp (hX_meas k)))
  have hD0_meas : MeasurableSet D0 := measurableSet_eq_fun hS_meas measurable_const
  have hB_meas : MeasurableSet Bset := measurableSet_le hS_meas measurable_const
  have hG_meas : MeasurableSet Gset := hB_meas.compl
  let cB : ℝ := K 1 ^ 2 / (8 * (K 0 ^ 2 + K 0 * K 1 / 6))
  have hcB_pos : 0 < cB := by dsimp [cB]; positivity
  have hcB_le1 : cB ≤ 1 := by
    dsimp only [cB]
    rw [div_le_one (by positivity)]
    have hK1_le_K0 : K 1 ≤ K 0 := (hK.bounds_on_Icc ⟨zero_le_one, le_rfl⟩).2
    have hsqK : K 1 ^ 2 ≤ K 0 ^ 2 := pow_le_pow_left₀ hK1_pos.le hK1_le_K0 2
    have hprodK : 0 < K 0 * K 1 := mul_pos hK0_pos hK1_pos
    have hK0_sq_pos : 0 < K 0 ^ 2 := sq_pos_of_pos hK0_pos
    linarith
  have h1cB_ge1 : 1 ≤ 1 / cB := (one_le_div hcB_pos).mpr hcB_le1
  have hB_exp : P.real Bset ≤ Real.exp (-cB * ((n : ℝ) * L)) :=
    prob_sum_kernel_le_half_mean_le (fun k ↦ hX_meas k) hX_fin_indep hX₀
      (fun k ↦ hX_id k) hK hh
  have hB_lin : P.real Bset ≤ (1 / cB) / ((n : ℝ) * L) := by
    rw [le_div_iff₀ hnL_pos]
    calc P.real Bset * ((n : ℝ) * L)
        ≤ ((n : ℝ) * L) * Real.exp (-(cB * ((n : ℝ) * L))) := by
          rw [mul_comm, ← neg_mul]; exact mul_le_mul_of_nonneg_left hB_exp hnL_pos.le
      _ ≤ 1 / cB := norm_exp_neg_le_div hcB_pos hnL_pos.le
  have hB_cube : P.real Bset ≤ (6 / cB ^ 3) ^ 2 / ((n : ℝ) * L) ^ 3 := by
    have h1 := norm_exp_neg_le_div (c := cB / 3) (x := (n : ℝ) * L) (by positivity) hnL_pos.le
    have hnonneg : 0 ≤ ((n : ℝ) * L) * Real.exp (-(cB / 3 * ((n : ℝ) * L))) :=
      mul_nonneg hnL_pos.le (Real.exp_pos _).le
    have hpow := pow_le_pow_left₀ hnonneg h1 3
    have hexp3 : (((n : ℝ) * L) * Real.exp (-(cB / 3 * ((n : ℝ) * L)))) ^ 3 =
        ((n : ℝ) * L) ^ 3 * Real.exp (-cB * ((n : ℝ) * L)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hrhs3 : (1 / (cB / 3)) ^ 3 ≤ (6 / cB ^ 3) ^ 2 := by
      have h27 : (1 / (cB / 3)) ^ 3 = 27 / cB ^ 3 := by field_simp; ring
      have h36 : (6 / cB ^ 3) ^ 2 = 36 / cB ^ 6 := by field_simp; ring
      rw [h27, h36, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcB3 : cB ^ 3 ≤ 1 := pow_le_one₀ hcB_pos.le hcB_le1
      nlinarith [pow_pos hcB_pos 3]
    rw [le_div_iff₀ (by positivity)]
    calc P.real Bset * ((n : ℝ) * L) ^ 3
        ≤ Real.exp (-cB * ((n : ℝ) * L)) * ((n : ℝ) * L) ^ 3 :=
          mul_le_mul_of_nonneg_right hB_exp (by positivity)
      _ = ((n : ℝ) * L) ^ 3 * Real.exp (-cB * ((n : ℝ) * L)) := mul_comm _ _
      _ ≤ (1 / (cB / 3)) ^ 3 := hexp3 ▸ hpow
      _ ≤ (6 / cB ^ 3) ^ 2 := hrhs3
  let R_D0 : Ω → ℝ := fun ω ↦ -D0.indicator (fun _ ↦ mΦ χ) ω
  let R_B1 : Ω → ℝ := Bset.indicator fun ω ↦ N ω / S ω
  let R_B2 : Ω → ℝ := Bset.indicator fun ω ↦ -((N ω - (n : ℝ) * μU) / μS)
  let R_B3 : Ω → ℝ := Bset.indicator fun _ ↦ -((n : ℝ) * μU / μS)
  let R_B4 : Ω → ℝ := Bset.indicator fun ω ↦ (n : ℝ) * μU / μS ^ 2 * (S ω - μS)
  let R_G1 : Ω → ℝ := Gset.indicator fun ω ↦ -((N ω - (n : ℝ) * μU) * (S ω - μS) / (μS * S ω))
  let R_G2 : Ω → ℝ := Gset.indicator fun ω ↦ (n : ℝ) * μU * (S ω - μS) ^ 2 / (μS ^ 2 * S ω)
  let R_lin : Ω → ℝ := fun ω ↦ -((n : ℝ) * μU / μS ^ 2 * (S ω - μS))
  have h_ident : ∀ ω, functionalKernelEst K h Φ n X Y χ ω - mΦ χ =
      N ω / μS + R_D0 ω + R_B1 ω + R_B2 ω + R_B3 ω + R_B4 ω + R_G1 ω + R_G2 ω + R_lin ω := by
    intro ω
    have h_est : functionalKernelEst K h Φ n X Y χ ω - mΦ χ = R_D0 ω + N ω / S ω := by
      by_cases hS0 : S ω = 0
      · have hm : ω ∈ D0 := hS0
        have he0 : functionalKernelEst K h Φ n X Y χ ω = 0 :=
          functionalKernelEst_of_denom_eq_zero Φ Y hS0
        rw [he0]; simp [R_D0, hm, hS0]
      · have hnm : ω ∉ D0 := hS0
        rw [functionalKernelEst_eq_div_of_ne_zero Φ Y hS0]
        simp only [R_D0, Set.indicator_of_notMem hnm, neg_zero, zero_add]
        have hN : N ω = ∑ k : Fin n, Φ (Y k ω) * gX (X k ω) - mΦ χ * S ω := by
          simp only [N, S, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hN, sub_div, mul_div_assoc, div_self hS0, mul_one]
    rw [h_est]
    by_cases hω : ω ∈ Bset
    · have hnG : ω ∉ Gset := fun hG ↦ hG hω
      have hμS_ne : μS ≠ 0 := hμS_pos.ne'
      simp only [R_B1, R_B2, R_B3, R_B4, R_G1, R_G2, R_lin, Set.indicator_of_mem hω,
        Set.indicator_of_notMem hnG]
      by_cases hS0 : S ω = 0
      · have hW0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), gX (X k ω) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hK.nonneg _).mp hS0
        have hN0 : N ω = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [hW0 k hk]
        simp only [hS0, hN0, div_zero]
        field_simp; ring
      · field_simp; ring
    · have hG : ω ∈ Gset := hω
      have hS_gt : μS / 2 < S ω := lt_of_not_ge hω
      have hS_pos : 0 < S ω := (half_pos hμS_pos).trans hS_gt
      have hS_ne : S ω ≠ 0 := hS_pos.ne'
      have hμS_ne : μS ≠ 0 := hμS_pos.ne'
      simp only [R_B1, R_B2, R_B3, R_B4, R_G1, R_G2, R_lin, Set.indicator_of_notMem hω,
        Set.indicator_of_mem hG]
      field_simp; ring
  have hS_mean : ∫ ω, (S ω - μS) ∂P = 0 := by
    have hWk_int : ∀ k : Fin n, Integrable (fun ω ↦ gX (X k ω)) P := fun k ↦
      Integrable.of_bound (hgX_meas.comp (hX_meas k)).aestronglyMeasurable (K 0)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
    have hWk_mean : ∀ k : Fin n, ∫ ω, gX (X k ω) ∂P = μK := fun k ↦
      ((hX_id k).comp hgX_meas).integral_eq
    have hSi : Integrable S P := integrable_finsetSum _ fun k _ ↦ hWk_int k
    rw [integral_sub hSi (integrable_const μS),
      show ∫ ω, S ω ∂P = ∑ k : Fin n, ∫ ω, gX (X k ω) ∂P from
        integral_finsetSum _ fun k _ ↦ hWk_int k]
    simp [hWk_mean, μS]
  have hN_div_mean : ∫ ω, N ω / μS ∂P = μU / μK := by
    rw [integral_div, hN_L2.2.1]; dsimp [μS]; field_simp
  have hR_lin_mean : ∫ ω, R_lin ω ∂P = 0 := by
    dsimp [R_lin]; rw [integral_neg, integral_const_mul, hS_mean, mul_zero, neg_zero]
  have hR_D0_int : Integrable R_D0 P := ((integrable_const (mΦ χ)).indicator hD0_meas).neg
  have hR_B1_int : Integrable R_B1 P := (h_ratio_L2.1.integrable one_le_two).indicator hB_meas
  have hR_B2_int : Integrable R_B2 P :=
    ((((hN_L2.1.sub (memLp_const _)).integrable one_le_two).div_const μS).neg).indicator hB_meas
  have hR_B3_int : Integrable R_B3 P := (integrable_const _).indicator hB_meas
  have hR_B4_int : Integrable R_B4 P :=
    (((hS_var_L2.1.integrable one_le_two).const_mul _)).indicator hB_meas
  have hR_lin_int : Integrable R_lin P :=
    ((hS_var_L2.1.integrable one_le_two).const_mul _).neg
  have hprod_NS_int : Integrable (fun ω ↦ (N ω - (n : ℝ) * μU) * (S ω - μS)) P :=
    (hN_L2.1.sub (memLp_const _)).integrable_mul hS_var_L2.1
  have hR_G1_pw : ∀ ω, |R_G1 ω| ≤ (2 / μS ^ 2) * (|N ω - (n : ℝ) * μU| * |S ω - μS|) := by
    intro ω; dsimp [R_G1]
    by_cases hω : ω ∈ Gset
    · have hS_gt : μS / 2 < S ω := lt_of_not_ge hω
      rw [Set.indicator_of_mem hω, abs_neg, abs_div, abs_mul,
        abs_of_pos (mul_pos hμS_pos (by linarith)), div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← one_div]
      exact (one_div_le_one_div (mul_pos hμS_pos (by linarith))
        (mul_pos hμS_pos (half_pos hμS_pos))).mpr
        (mul_le_mul_of_nonneg_left hS_gt.le hμS_pos.le) |>.trans_eq (by field_simp)
    · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  have hR_G1_int : Integrable R_G1 P := by
    have hR_G1_meas : Measurable R_G1 :=
      ((((hN_meas_top.sub measurable_const).mul (hS_meas.sub measurable_const)).div
        (measurable_const.mul hS_meas)).neg).indicator hG_meas
    exact (hprod_NS_int.norm.const_mul (2 / μS ^ 2)).mono' hR_G1_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact hR_G1_pw ω)
  have hR_G2_pw : ∀ ω, |R_G2 ω| ≤ (2 * (n : ℝ) * |μU| / μS ^ 3) * (S ω - μS) ^ 2 := by
    intro ω; dsimp [R_G2]
    by_cases hω : ω ∈ Gset
    · have hS_gt : μS / 2 < S ω := lt_of_not_ge hω
      have hS_pos : 0 < S ω := (half_pos hμS_pos).trans hS_gt
      rw [Set.indicator_of_mem hω, abs_div, abs_mul, abs_mul, abs_of_pos hn_pos,
        abs_of_nonneg (sq_nonneg (S ω - μS)), abs_of_pos (mul_pos (sq_pos_of_pos hμS_pos) hS_pos)]
      have hdiv : 1 / (μS ^ 2 * S ω) ≤ 2 / μS ^ 3 :=
        (one_div_le_one_div (mul_pos (sq_pos_of_pos hμS_pos) hS_pos)
          (mul_pos (sq_pos_of_pos hμS_pos) (half_pos hμS_pos))).mpr
          (mul_le_mul_of_nonneg_left hS_gt.le (sq_nonneg _)) |>.trans_eq (by field_simp)
      calc (n : ℝ) * |μU| * (S ω - μS) ^ 2 / (μS ^ 2 * S ω)
          = (n : ℝ) * |μU| * (S ω - μS) ^ 2 * (1 / (μS ^ 2 * S ω)) := by ring
        _ ≤ (n : ℝ) * |μU| * (S ω - μS) ^ 2 * (2 / μS ^ 3) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * (n : ℝ) * |μU| / μS ^ 3 * (S ω - μS) ^ 2 := by ring
    · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  have hR_G2_int : Integrable R_G2 P := by
    have hR_G2_meas : Measurable R_G2 :=
      ((measurable_const.mul ((hS_meas.sub measurable_const).pow_const 2)).div
        (measurable_const.mul hS_meas)).indicator hG_meas
    exact (hS_var_L2.1.integrable_sq.const_mul (2 * (n : ℝ) * |μU| / μS ^ 3)).mono'
      hR_G2_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_G2_pw ω)
  have hint_sum : ∫ ω, (functionalKernelEst K h Φ n X Y χ ω - mΦ χ) ∂P =
      μU / μK + ∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
        ∫ ω, R_B4 ω ∂P + ∫ ω, R_G1 ω ∂P + ∫ ω, R_G2 ω ∂P := by
    let F : Fin 9 → Ω → ℝ := ![fun ω ↦ N ω / μS, R_D0, R_B1, R_B2, R_B3, R_B4, R_G1, R_G2, R_lin]
    have hF_int : ∀ i : Fin 9, Integrable (F i) P := fun i ↦ by
      fin_cases i
      · exact (hN_L2.1.integrable one_le_two).div_const μS
      · exact hR_D0_int
      · exact hR_B1_int
      · exact hR_B2_int
      · exact hR_B3_int
      · exact hR_B4_int
      · exact hR_G1_int
      · exact hR_G2_int
      · exact hR_lin_int
    have hcongr : (fun ω ↦ functionalKernelEst K h Φ n X Y χ ω - mΦ χ) =
        fun ω ↦ ∑ i : Fin 9, F i ω := by
      ext ω
      rw [h_ident ω]
      simp [Fin.sum_univ_succ, F]
      ring
    rw [hcongr, integral_finsetSum _ fun i _ ↦ hF_int i]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, F, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, hN_div_mean, hR_lin_mean]
    ring
  have h_ind_B_L2 : MemLp (Bset.indicator fun _ ↦ (1 : ℝ)) 2 P ∧
      ∫ ω, (Bset.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real Bset := by
    refine ⟨MemLp.of_bound (measurable_const.indicator hB_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by by_cases hω : ω ∈ Bset <;> simp [hω]), ?_⟩
    have heq : (fun ω ↦ (Bset.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
        Bset.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; by_cases hω : ω ∈ Bset <;> simp [hω]
    rw [heq, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hsqrt_B_cube : Real.sqrt (P.real Bset) ≤
      (6 / cB ^ 3) / (((n : ℝ) * L) * Real.sqrt ((n : ℝ) * L)) := by
    calc Real.sqrt (P.real Bset)
        ≤ Real.sqrt ((6 / cB ^ 3) ^ 2 / ((n : ℝ) * L) ^ 3) := Real.sqrt_le_sqrt hB_cube
      _ = (6 / cB ^ 3) / Real.sqrt (((n : ℝ) * L) ^ 2 * ((n : ℝ) * L)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring_nf
      _ = (6 / cB ^ 3) / (((n : ℝ) * L) * Real.sqrt ((n : ℝ) * L)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnL_pos.le]
  have hsqrt_B_lin : Real.sqrt (P.real Bset) ≤ (1 / cB) / Real.sqrt ((n : ℝ) * L) := by
    have hsq1 : 1 / cB ≤ (1 / cB) ^ 2 := by
      have h0 : 0 ≤ (1 / cB) * (1 / cB - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr h1cB_ge1)
      linarith [show (1 / cB) * (1 / cB - 1) = (1 / cB) ^ 2 - 1 / cB by ring]
    calc Real.sqrt (P.real Bset)
        ≤ Real.sqrt ((1 / cB) / ((n : ℝ) * L)) := Real.sqrt_le_sqrt hB_lin
      _ ≤ Real.sqrt ((1 / cB) ^ 2 / ((n : ℝ) * L)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsq1 hnL_pos.le)
      _ = (1 / cB) / Real.sqrt ((n : ℝ) * L) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hb_D0 : |∫ ω, R_D0 ω ∂P| ≤ |mΦ χ| * (1 / cB) / ((n : ℝ) * L) := by
    have hsub : D0 ⊆ Bset := fun ω hω ↦ by
      have h0 : S ω = 0 := hω; rw [Set.mem_ofPred_eq, h0]; positivity
    dsimp [R_D0]
    rw [integral_neg, abs_neg, integral_indicator hD0_meas, setIntegral_const, smul_eq_mul,
      abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
    calc |mΦ χ| * P.real D0 ≤ |mΦ χ| * P.real Bset :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (abs_nonneg _)
      _ ≤ |mΦ χ| * ((1 / cB) / ((n : ℝ) * L)) :=
          mul_le_mul_of_nonneg_left hB_lin (abs_nonneg _)
      _ = |mΦ χ| * (1 / cB) / ((n : ℝ) * L) := by ring
  have hb_B1 : |∫ ω, R_B1 ω ∂P| ≤ (6 / cB ^ 3) * Real.sqrt M₂ / ((n : ℝ) * L) := by
    have hcs := integral_mul_norm_le_sqrt_mul_sqrt h_ratio_L2.1 h_ind_B_L2.1
    have heq_abs : (fun ω ↦ |R_B1 ω|) =
        fun ω ↦ |N ω / S ω| * |Bset.indicator (fun _ ↦ (1 : ℝ)) ω| := by
      ext ω; by_cases hω : ω ∈ Bset <;> simp [R_B1, hω]
    calc |∫ ω, R_B1 ω ∂P| ≤ ∫ ω, |R_B1 ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R_B1
      _ ≤ Real.sqrt ((n : ℝ) * M₂ * L) *
          ((6 / cB ^ 3) / (((n : ℝ) * L) * Real.sqrt ((n : ℝ) * L))) := by
          rw [heq_abs]
          exact (hcs.trans_eq (by rw [h_ind_B_L2.2])).trans
            (mul_le_mul (Real.sqrt_le_sqrt h_ratio_L2.2) hsqrt_B_cube
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (6 / cB ^ 3) * Real.sqrt M₂ / ((n : ℝ) * L) := by
          have hrw : (n : ℝ) * M₂ * L = M₂ * ((n : ℝ) * L) := by ring
          rw [hrw, Real.sqrt_mul hM₂_nonneg]
          have hsqrt_ne : Real.sqrt ((n : ℝ) * L) ≠ 0 := (Real.sqrt_pos.mpr hnL_pos).ne'
          field_simp
  have hb_B2 : |∫ ω, R_B2 ω ∂P| ≤ (K 0 / K 1) * (1 / cB) * Real.sqrt M₂ / ((n : ℝ) * L) := by
    have hcs := integral_mul_norm_le_sqrt_mul_sqrt
      (hN_L2.1.sub (memLp_const ((n : ℝ) * μU))) h_ind_B_L2.1
    dsimp only [Pi.sub_apply] at hcs
    have heq : (fun ω ↦ |R_B2 ω|) =
        fun ω ↦ (1 / μS) * (|N ω - (n : ℝ) * μU| * |Bset.indicator (fun _ ↦ (1 : ℝ)) ω|) := by
      ext ω; by_cases hω : ω ∈ Bset <;> simp [R_B2, hω, abs_div, abs_of_pos hμS_pos]; ring
    calc |∫ ω, R_B2 ω ∂P| ≤ ∫ ω, |R_B2 ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R_B2
      _ = (1 / μS) * ∫ ω, |N ω - (n : ℝ) * μU| * |Bset.indicator (fun _ ↦ (1 : ℝ)) ω| ∂P := by
          rw [heq, integral_const_mul]
      _ ≤ (1 / (K 1 * ((n : ℝ) * L))) *
          (Real.sqrt ((n : ℝ) * K 0 ^ 2 * M₂ * L) * ((1 / cB) / Real.sqrt ((n : ℝ) * L))) := by
          refine mul_le_mul ((one_div_le_one_div hμS_pos (by positivity)).mpr hμS_ge) ?_
            (integral_nonneg fun _ ↦ by positivity) (by positivity)
          exact (hcs.trans_eq (by rw [h_ind_B_L2.2])).trans
            (mul_le_mul (Real.sqrt_le_sqrt hN_L2.2.2) hsqrt_B_lin
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (K 0 / K 1) * (1 / cB) * Real.sqrt M₂ / ((n : ℝ) * L) := by
          have hrw : (n : ℝ) * K 0 ^ 2 * M₂ * L = K 0 ^ 2 * (M₂ * ((n : ℝ) * L)) := by ring
          rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0_pos.le,
            Real.sqrt_mul hM₂_nonneg]
          have hsqrt_ne : Real.sqrt ((n : ℝ) * L) ≠ 0 := (Real.sqrt_pos.mpr hnL_pos).ne'
          field_simp
  have hnμU_div_μS : (n : ℝ) * |μU| / μS ≤ (K 0 / K 1) * Real.sqrt M₂ := by
    rw [div_le_iff₀ hμS_pos]
    calc (n : ℝ) * |μU| ≤ (n : ℝ) * (K 0 * Real.sqrt M₂ * L) :=
          mul_le_mul_of_nonneg_left hμU_abs_le hn_pos.le
      _ = (K 0 / K 1) * Real.sqrt M₂ * (K 1 * ((n : ℝ) * L)) := by field_simp
      _ ≤ (K 0 / K 1) * Real.sqrt M₂ * μS :=
          mul_le_mul_of_nonneg_left hμS_ge (by positivity)
  have hb_B3 : |∫ ω, R_B3 ω ∂P| ≤ (K 0 / K 1) * (1 / cB) * Real.sqrt M₂ / ((n : ℝ) * L) := by
    dsimp [R_B3]
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg measureReal_nonneg, abs_neg, abs_div, abs_mul, abs_of_pos hn_pos,
      abs_of_pos hμS_pos, mul_comm (P.real Bset)]
    calc ((n : ℝ) * |μU| / μS) * P.real Bset
        ≤ ((K 0 / K 1) * Real.sqrt M₂) * ((1 / cB) / ((n : ℝ) * L)) :=
          mul_le_mul hnμU_div_μS hB_lin measureReal_nonneg (by positivity)
      _ = (K 0 / K 1) * (1 / cB) * Real.sqrt M₂ / ((n : ℝ) * L) := by ring
  have hb_B4 : |∫ ω, R_B4 ω ∂P| ≤ (K 0 / K 1) * (1 / cB) * Real.sqrt M₂ / ((n : ℝ) * L) := by
    have hpw_B4 : ∀ ω, |R_B4 ω| ≤ Bset.indicator (fun _ ↦ (n : ℝ) * |μU| / μS) ω := by
      intro ω; dsimp [R_B4]
      by_cases hω : ω ∈ Bset
      · have hS_nonneg : 0 ≤ S ω := Finset.sum_nonneg fun k _ ↦ hK.nonneg _
        have hS_le : S ω ≤ μS / 2 := hω
        have habs_S : |S ω - μS| ≤ μS := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, abs_mul, abs_div, abs_mul,
          abs_of_pos hn_pos, abs_of_pos (sq_pos_of_pos hμS_pos)]
        calc (n : ℝ) * |μU| / μS ^ 2 * |S ω - μS|
            ≤ (n : ℝ) * |μU| / μS ^ 2 * μS := mul_le_mul_of_nonneg_left habs_S (by positivity)
          _ = (n : ℝ) * |μU| / μS := by field_simp
      · simp [Set.indicator_of_notMem hω]
    calc |∫ ω, R_B4 ω ∂P| ≤ ∫ ω, |R_B4 ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R_B4
      _ ≤ ∫ ω, Bset.indicator (fun _ ↦ (n : ℝ) * |μU| / μS) ω ∂P :=
          integral_mono hR_B4_int.norm ((integrable_const _).indicator hB_meas) hpw_B4
      _ = ((n : ℝ) * |μU| / μS) * P.real Bset := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ((K 0 / K 1) * Real.sqrt M₂) * ((1 / cB) / ((n : ℝ) * L)) :=
          mul_le_mul hnμU_div_μS hB_lin measureReal_nonneg (by positivity)
      _ = (K 0 / K 1) * (1 / cB) * Real.sqrt M₂ / ((n : ℝ) * L) := by ring
  have hb_G1 : |∫ ω, R_G1 ω ∂P| ≤ (2 * K 0 ^ 2 / K 1 ^ 2) * Real.sqrt M₂ / ((n : ℝ) * L) := by
    have hcs := integral_mul_norm_le_sqrt_mul_sqrt
      (hN_L2.1.sub (memLp_const ((n : ℝ) * μU))) hS_var_L2.1
    dsimp only [Pi.sub_apply] at hcs
    calc |∫ ω, R_G1 ω ∂P| ≤ ∫ ω, |R_G1 ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R_G1
      _ ≤ ∫ ω, (2 / μS ^ 2) * (|N ω - (n : ℝ) * μU| * |S ω - μS|) ∂P :=
          integral_mono hR_G1_int.norm
            ((hprod_NS_int.norm.congr (.of_forall fun ω ↦ by simp)).const_mul _)
            hR_G1_pw
      _ = (2 / μS ^ 2) * ∫ ω, |N ω - (n : ℝ) * μU| * |S ω - μS| ∂P := integral_const_mul _ _
      _ ≤ (2 / (K 1 * ((n : ℝ) * L)) ^ 2) *
          (Real.sqrt ((n : ℝ) * K 0 ^ 2 * M₂ * L) * Real.sqrt ((n : ℝ) * K 0 ^ 2 * L)) := by
          refine mul_le_mul ?_ (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hN_L2.2.2)
            (Real.sqrt_le_sqrt hS_var_L2.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
            (integral_nonneg fun _ ↦ by positivity) (by positivity)
          exact div_le_div_of_nonneg_left two_pos.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hμS_ge 2)
      _ = (2 * K 0 ^ 2 / K 1 ^ 2) * Real.sqrt M₂ / ((n : ℝ) * L) := by
          have hrw1 : (n : ℝ) * K 0 ^ 2 * M₂ * L = M₂ * (K 0 ^ 2 * ((n : ℝ) * L)) := by ring
          have hrw2 : (n : ℝ) * K 0 ^ 2 * L = K 0 ^ 2 * ((n : ℝ) * L) := by ring
          rw [hrw1, hrw2, Real.sqrt_mul hM₂_nonneg, mul_assoc (Real.sqrt M₂),
            Real.mul_self_sqrt (by positivity)]
          field_simp
  have hb_G2 : |∫ ω, R_G2 ω ∂P| ≤ (2 * K 0 ^ 3 / K 1 ^ 3) * Real.sqrt M₂ / ((n : ℝ) * L) := by
    calc |∫ ω, R_G2 ω ∂P| ≤ ∫ ω, |R_G2 ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R_G2
      _ ≤ ∫ ω, (2 * (n : ℝ) * |μU| / μS ^ 3) * (S ω - μS) ^ 2 ∂P :=
          integral_mono hR_G2_int.norm (hS_var_L2.1.integrable_sq.const_mul _) hR_G2_pw
      _ = (2 * ((n : ℝ) * |μU| / μS) * (1 / μS ^ 2)) * ∫ ω, (S ω - μS) ^ 2 ∂P := by
          rw [integral_const_mul]; congr 1; ring
      _ ≤ (2 * ((K 0 / K 1) * Real.sqrt M₂) * (1 / (K 1 * ((n : ℝ) * L)) ^ 2)) *
          ((n : ℝ) * K 0 ^ 2 * L) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnμU_div_μS two_pos.le)
            ((one_div_le_one_div (sq_pos_of_pos hμS_pos) (by positivity)).mpr
              (pow_le_pow_left₀ (by positivity) hμS_ge 2))
            (by positivity) (by positivity))
            hS_var_L2.2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * K 0 ^ 3 / K 1 ^ 3) * Real.sqrt M₂ / ((n : ℝ) * L) := by field_simp
  rw [hint_sum]
  have hdiff : (μU / μK + ∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
      ∫ ω, R_B4 ω ∂P + ∫ ω, R_G1 ω ∂P + ∫ ω, R_G2 ω ∂P) - μU / μK =
      ∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
        ∫ ω, R_B4 ω ∂P + ∫ ω, R_G1 ω ∂P + ∫ ω, R_G2 ω ∂P := by ring
  change |(μU / μK + ∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
      ∫ ω, R_B4 ω ∂P + ∫ ω, R_G1 ω ∂P + ∫ ω, R_G2 ω ∂P) - μU / μK| ≤ _
  rw [hdiff]
  have htri : |∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
      ∫ ω, R_B4 ω ∂P + ∫ ω, R_G1 ω ∂P + ∫ ω, R_G2 ω ∂P| ≤
      |∫ ω, R_D0 ω ∂P| + |∫ ω, R_B1 ω ∂P| + |∫ ω, R_B2 ω ∂P| + |∫ ω, R_B3 ω ∂P| +
        |∫ ω, R_B4 ω ∂P| + |∫ ω, R_G1 ω ∂P| + |∫ ω, R_G2 ω ∂P| := by
    linarith [abs_add_le (∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
        ∫ ω, R_B4 ω ∂P + ∫ ω, R_G1 ω ∂P) (∫ ω, R_G2 ω ∂P),
      abs_add_le (∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P +
        ∫ ω, R_B4 ω ∂P) (∫ ω, R_G1 ω ∂P),
      abs_add_le (∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P + ∫ ω, R_B3 ω ∂P)
        (∫ ω, R_B4 ω ∂P),
      abs_add_le (∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P + ∫ ω, R_B2 ω ∂P) (∫ ω, R_B3 ω ∂P),
      abs_add_le (∫ ω, R_D0 ω ∂P + ∫ ω, R_B1 ω ∂P) (∫ ω, R_B2 ω ∂P),
      abs_add_le (∫ ω, R_D0 ω ∂P) (∫ ω, R_B1 ω ∂P)]
  set A : ℝ := 8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2
  have hcB_inv : 1 / cB = A := by dsimp [cB, A]; field_simp
  have hcB_inv3 : 6 / cB ^ 3 = 6 * A ^ (3 : ℕ) := by rw [← hcB_inv]; ring
  set mAbs : ℝ := |mΦ χ|
  set rK : ℝ := K 0 / K 1
  set rK2 : ℝ := 2 * K 0 ^ 2 / K 1 ^ 2
  set rK3 : ℝ := 2 * K 0 ^ 3 / K 1 ^ 3
  set sM : ℝ := Real.sqrt M₂
  set nL : ℝ := (n : ℝ) * L
  have hsum_eq : mAbs * (1 / cB) / nL + (6 / cB ^ 3) * sM / nL + rK * (1 / cB) * sM / nL +
      rK * (1 / cB) * sM / nL + rK * (1 / cB) * sM / nL + rK2 * sM / nL + rK3 * sM / nL =
      (mAbs * A + ((rK2 + rK3 + 3 * rK * A + 6 * A ^ (3 : ℕ)) * sM)) / nL := by
    rw [hcB_inv3, hcB_inv]; ring
  linarith

end RatioBias

end Papers.arxiv_2511_16389
