module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10495.Defs
public import Papers.arxiv_2507_10495.CutoffAndApriori
public import Papers.arxiv_2507_10495.SlowVariation
public import Papers.arxiv_2507_10495.AsymptoticDecay

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Vanishing of Normalized Nonlinearity Integrals and Dyadic Small-Scale Step Bounds

This module establishes the asymptotic vanishing of normalized nonlinearity ball integrals
(`(3.31)` / `PL3.7.12`) and the two-step small-scale radial increment inequality (`(3.29)` /
`PL3.7.8`) from A. A. Kon'kov and A. E. Shishkov (`arXiv:2507.10495`, Section 3).

## Main declarations

- **Monotonicity of nonlinearity ball integrals**:
  `Papers.arxiv_2507_10495.ballNonlinIntegral_monotoneOn`,
  `Papers.arxiv_2507_10495.ballNonlinIntegral_le_of_le`.
- **Vanishing of normalized nonlinearity ball integrals (`(3.31)` / `PL3.7.12`)**:
  `Papers.arxiv_2507_10495.tendsto_J2_div_rpow`,
  `Papers.arxiv_2507_10495.tendsto_J1_div_rpow`.
- **Two-step small-scale radial increment bound (`(3.29)` / `PL3.7.8`)**:
  `Papers.arxiv_2507_10495.dyadic_step_small_scale_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section VanishingAndHelpers

/-- Monotonicity of `r ↦ ballNonlinIntegral n f u r` on `[0, ∞)` when `0 ≤ f`. -/
theorem ballNonlinIntegral_monotoneOn {n : ℕ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexNonlinearity f) (hfu_loc : LocallyIntegrable (fun x ↦ f |u x|) volume) :
    MonotoneOn (ballNonlinIntegral n f u) (Set.Ici 0) := by
  intro r₁ _ r₂ _ hr₁₂
  rw [ballNonlinIntegral_def, ballNonlinIntegral_def]
  have hint_r₂ : IntegrableOn (fun x ↦ f |u x|)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂) volume :=
    (hfu_loc.integrableOn_isCompact (isCompact_closedBall 0 r₂)).mono_set
      Metric.ball_subset_closedBall
  exact setIntegral_mono_set hint_r₂ (ae_of_all _ fun _ ↦ hf.nonneg (abs_nonneg _))
    (ae_of_all _ fun _ hx ↦ Metric.ball_subset_ball hr₁₂ hx)

/-- Pointwise monotonicity `ballNonlinIntegral n f u r₁ ≤ ballNonlinIntegral n f u r₂`
for `0 ≤ r₁ ≤ r₂`. -/
theorem ballNonlinIntegral_le_of_le {n : ℕ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexNonlinearity f) (hfu_loc : LocallyIntegrable (fun x ↦ f |u x|) volume)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    ballNonlinIntegral n f u r₁ ≤ ballNonlinIntegral n f u r₂ :=
  ballNonlinIntegral_monotoneOn hf hfu_loc
    (mem_Ici.mpr hr₁) (mem_Ici.mpr (hr₁.trans hr₁₂)) hr₁₂

/-- Scaling `R ↦ c * (f (2 * R) / R ^ α)` tends to `0` if `f R / R ^ α → 0`. -/
lemma tendsto_const_mul_div_rpow_two_mul {f : ℝ → ℝ} {α : ℝ} (c : ℝ)
    (hf : Tendsto (fun R : ℝ ↦ f R / R ^ α) atTop (nhds 0)) :
    Tendsto (fun R : ℝ ↦ c * (f (2 * R) / R ^ α)) atTop (nhds 0) := by
  have hcomp := hf.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hmul := hcomp.const_mul (c * (2 : ℝ) ^ α)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp [Function.comp_def]
  rw [Real.mul_rpow zero_le_two hR.le]
  have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [h2ne]

/-- Power identity `((2 : ℝ) ^ i) ^ a ^ b = ((2 : ℝ) ^ (a * b)) ^ i`. -/
lemma two_rpow_rpow_nat_mul (a b : ℝ) (i : ℕ) :
    (((2 : ℝ) ^ i) ^ a) ^ b = ((2 : ℝ) ^ (a * b)) ^ i := by
  rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (a * b)) i,
    ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- Under `(2.1)` (`T2.1.1`), `J₂(R) / R^{n - m₁} → 0` as `R → ∞`. -/
theorem tendsto_J2_div_rpow {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    Tendsto (fun R : ℝ ↦ ballNonlinIntegral n f₁ u₂ R / R ^ ((n : ℝ) - (m₁ : ℝ)))
      atTop (nhds 0) := by
  obtain ⟨C₁, hC₁_pos, h31⟩ := lemma_3_1_left hm₁ hab hf₁ hsol
  have ⟨hu₁_loc, _, hf₁u₂_loc, _, _, _⟩ := hsol
  have h34 := lemma_3_4 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint
  let K : ℝ := (C₁ * (2 : ℝ) ^ m₁)⁻¹ * (4 : ℝ) ^ n
  have hcomp : Tendsto
      (fun R : ℝ ↦ ((4 * R) ^ n)⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), |u₁ x|)
      atTop (nhds 0) :=
    h34.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hupper : Tendsto
      (fun R : ℝ ↦ K * (((4 * R) ^ n)⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), |u₁ x|))
      atTop (nhds 0) := by
    simpa only [mul_zero] using hcomp.const_mul K
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_nonneg (ballNonlinIntegral_nonneg hf₁ u₂ R) (Real.rpow_nonneg hR.le _)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hstep := h31 (2 * R) (4 * R) (by linarith) (by linarith) (by linarith)
    rw [show 4 * R - 2 * R = 2 * R by ring, mul_pow] at hstep
    have hJ₂_mono := ballNonlinIntegral_le_of_le hf₁ hf₁u₂_loc hR.le (by linarith : R ≤ 2 * R)
    have hann_le :
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), |u₁ x|) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), |u₁ x| := by
      have hint4R : IntegrableOn (fun x ↦ |u₁ x|)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R)) volume :=
        ((hu₁_loc.integrableOn_isCompact (isCompact_closedBall 0 (4 * R))).mono_set
          Metric.ball_subset_closedBall).norm
      exact setIntegral_mono_set hint4R (ae_of_all _ fun _ ↦ abs_nonneg _)
        (ae_of_all _ fun _ hx ↦ hx.1)
    have hJ₂_bound : C₁ * (2 : ℝ) ^ m₁ * (R ^ m₁ * ballNonlinIntegral n f₁ u₂ R) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), |u₁ x| := by
      have h1 : C₁ * (2 : ℝ) ^ m₁ * (R ^ m₁ * ballNonlinIntegral n f₁ u₂ R) ≤
          C₁ * ((2 : ℝ) ^ m₁ * R ^ m₁) * ballNonlinIntegral n f₁ u₂ (2 * R) := by
        rw [show C₁ * (2 : ℝ) ^ m₁ * (R ^ m₁ * ballNonlinIntegral n f₁ u₂ R) =
            C₁ * ((2 : ℝ) ^ m₁ * R ^ m₁) * ballNonlinIntegral n f₁ u₂ R by ring]
        exact mul_le_mul_of_nonneg_left hJ₂_mono (by positivity)
      exact h1.trans (hstep.trans hann_le)
    have hdiv_eq : ballNonlinIntegral n f₁ u₂ R / R ^ ((n : ℝ) - (m₁ : ℝ)) =
        (R ^ n)⁻¹ * (R ^ m₁ * ballNonlinIntegral n f₁ u₂ R) := by
      rw [Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_natCast, div_div_eq_mul_div,
        div_eq_mul_inv]; ring
    have h4R_pow : ((4 * R) ^ n)⁻¹ * (4 : ℝ) ^ n = (R ^ n)⁻¹ := by
      rw [mul_pow, mul_inv]
      have h4ne : ((4 : ℝ) ^ n) ≠ 0 := by positivity
      calc
        ((4 : ℝ) ^ n)⁻¹ * (R ^ n)⁻¹ * (4 : ℝ) ^ n
          = (((4 : ℝ) ^ n)⁻¹ * (4 : ℝ) ^ n) * (R ^ n)⁻¹ := by ring
        _ = (R ^ n)⁻¹ := by rw [inv_mul_cancel₀ h4ne, one_mul]
    rw [hdiv_eq]
    calc
      (R ^ n)⁻¹ * (R ^ m₁ * ballNonlinIntegral n f₁ u₂ R)
        ≤ (R ^ n)⁻¹ * ((C₁ * (2 : ℝ) ^ m₁)⁻¹ *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), |u₁ x|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
          exact hJ₂_bound
      _ = K * (((4 * R) ^ n)⁻¹ *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), |u₁ x|) := by
          dsimp [K]; rw [← h4R_pow]; ring

/-- Under `(2.1)` (`T2.1.1`), `J₁(R) / R^{n - m₂} → 0` as `R → ∞` (`(3.31)` / `PL3.7.12`). -/
theorem tendsto_J1_div_rpow {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    Tendsto (fun R : ℝ ↦ ballNonlinIntegral n f₂ u₁ R / R ^ ((n : ℝ) - (m₂ : ℝ)))
      atTop (nhds 0) := by
  have ⟨_, _, _, _, hg₁_pos, _, _, _, _, _, hh₁_pos, _, _, _, _, _,
    hf₁_large, _, hf₁_small, _, _, _, _, _⟩ := hb
  have hf₁_pos : ∀ ζ : ℝ, 0 < ζ → 0 < f₁ ζ :=
    f_pos_of_asymptotic hg₁_pos hh₁_pos hf₁_large hf₁_small
  obtain ⟨C, hC_pos, σ, hσ_pos, h36⟩ := lemma_3_6_right hn hm₂ hab hf₁ hf₂ hsol
  have h2n_sub_pos : 0 < (2 : ℝ) ^ n - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  let c₀ : ℝ := σ / ((2 : ℝ) ^ n - 1)
  have hc₀_pos : 0 < c₀ := div_pos hσ_pos h2n_sub_pos
  let K : ℝ := (C * ((2 : ℝ) ^ n - 1))⁻¹ * (2 : ℝ) ^ ((n : ℝ) - (m₁ : ℝ))
  have hJ₂_2R_tendsto :
      Tendsto (fun R : ℝ ↦
        K * (ballNonlinIntegral n f₁ u₂ (2 * R) / (2 * R) ^ ((n : ℝ) - (m₁ : ℝ))))
        atTop (nhds 0) := by
    have hcomp := (tendsto_J2_div_rpow hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint).comp
      (tendsto_id.const_mul_atTop zero_lt_two)
    simpa only [Function.comp_def, id_eq, mul_zero] using hcomp.const_mul K
  let X : ℝ → ℝ := fun R ↦ c₀ * (ballNonlinIntegral n f₂ u₁ R / R ^ ((n : ℝ) - (m₂ : ℝ)))
  have hf₁X_tendsto : Tendsto (fun R : ℝ ↦ f₁ (X R)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hJ₂_2R_tendsto
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR
      exact hf₁.nonneg (mul_nonneg hc₀_pos.le
        (div_nonneg (ballNonlinIntegral_nonneg hf₂ u₁ R) (Real.rpow_nonneg hR_pos.le _)))
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR
      have hstep := h36 R (2 * R) hR_pos (by linarith)
      have hpow_diff : (2 * R) ^ n - R ^ n = ((2 : ℝ) ^ n - 1) * R ^ n := by rw [mul_pow]; ring
      have harg_eq : σ * (2 * R - R) ^ m₂ / ((2 * R) ^ n - R ^ n) *
          ballNonlinIntegral n f₂ u₁ R = X R := by
        dsimp [X, c₀]
        rw [show 2 * R - R = R by ring, hpow_diff, Real.rpow_sub hR_pos,
          Real.rpow_natCast, Real.rpow_natCast]
        field_simp [h2n_sub_pos.ne', hR_pos.ne']
      rw [harg_eq, hpow_diff] at hstep
      have hJ₂_R_nn : 0 ≤ ballNonlinIntegral n f₁ u₂ R := ballNonlinIntegral_nonneg hf₁ u₂ R
      have hJ₂_2R_nn : 0 ≤ ballNonlinIntegral n f₁ u₂ (2 * R) :=
        ballNonlinIntegral_nonneg hf₁ u₂ (2 * R)
      have hle_J₂ : C * (((2 : ℝ) ^ n - 1) * R ^ n) * f₁ (X R) ≤
          ballNonlinIntegral n f₁ u₂ (2 * R) := by linarith
      have hinv_ge : 1 ≤ (R ^ (-(m₁ : ℝ)))⁻¹ :=
        (one_le_inv₀ (Real.rpow_pos_of_pos hR_pos _)).mpr
          (Real.rpow_le_one_of_one_le_of_nonpos hR (by simp))
      have h2R_rpow : (2 * R) ^ ((n : ℝ) - (m₁ : ℝ)) =
          (2 : ℝ) ^ ((n : ℝ) - (m₁ : ℝ)) * R ^ n * R ^ (-(m₁ : ℝ)) := by
        rw [Real.mul_rpow zero_le_two hR_pos.le, Real.rpow_sub hR_pos,
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_neg hR_pos.le,
          Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
      have hbase_nn : 0 ≤ (C * ((2 : ℝ) ^ n - 1) * R ^ n)⁻¹ * ballNonlinIntegral n f₁ u₂ (2 * R) :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) hJ₂_2R_nn
      calc
        f₁ (X R) ≤ (C * ((2 : ℝ) ^ n - 1) * R ^ n)⁻¹ * ballNonlinIntegral n f₁ u₂ (2 * R) := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
          linarith
        _ ≤ ((C * ((2 : ℝ) ^ n - 1) * R ^ n)⁻¹ * ballNonlinIntegral n f₁ u₂ (2 * R)) *
              (R ^ (-(m₁ : ℝ)))⁻¹ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv_ge hbase_nn
        _ = K * (ballNonlinIntegral n f₁ u₂ (2 * R) / (2 * R) ^ ((n : ℝ) - (m₁ : ℝ))) := by
          rw [h2R_rpow]; dsimp [K]; field_simp [hC_pos.ne', h2n_sub_pos.ne', hR_pos.ne']
  have hX_tendsto : Tendsto X atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hf₁X_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf₁X_tendsto (f₁ ε) (hf₁_pos ε hε)
    refine ⟨max 1 N, fun R hR ↦ ?_⟩
    have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left 1 N).trans hR)
    have hX_nn : 0 ≤ X R := mul_nonneg hc₀_pos.le
      (div_nonneg (ballNonlinIntegral_nonneg hf₂ u₁ R) (Real.rpow_nonneg hR_pos.le _))
    have hdist_f : dist (f₁ (X R)) 0 < f₁ ε := hN R ((le_max_right 1 N).trans hR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf₁.nonneg hX_nn)] at hdist_f
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hX_nn]
    by_contra hnot
    push Not at hnot
    linarith [hf₁.monotoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr hX_nn) hnot]
  have hdiv := hX_tendsto.const_mul c₀⁻¹
  rw [mul_zero] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R _
  dsimp [X]
  rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]

/-- Lower and upper bounds on `b^n - a^n` for `0 < R ≤ a < b ≤ 2 * R` when `1 ≤ n`. -/
private lemma rpow_nat_sub_bounds {n : ℕ} (hn : 1 ≤ n) {R a b : ℝ}
    (hR : 0 < R) (hRa : R ≤ a) (hab : a < b) (hbR : b ≤ 2 * R) :
    (b - a) * R ^ (n - 1) ≤ b ^ n - a ^ n ∧
    b ^ n - a ^ n ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) * (b - a) * R ^ (n - 1) := by
  have hgeom : (∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k)) * (b - a) = b ^ n - a ^ n :=
    geom_sum₂_mul b a n
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have ha_pos : 0 < a := lt_of_lt_of_le hR hRa
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hterm_low : ∀ k ∈ Finset.range n, R ^ (n - 1) ≤ b ^ k * a ^ (n - 1 - k) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    calc
      R ^ (n - 1) = R ^ (k + (n - 1 - k)) := by congr 1; omega
      _ = R ^ k * R ^ (n - 1 - k) := pow_add R k (n - 1 - k)
      _ ≤ b ^ k * a ^ (n - 1 - k) := mul_le_mul (pow_le_pow_left₀ hR.le (hRa.trans hab.le) k)
          (pow_le_pow_left₀ hR.le hRa (n - 1 - k)) (by positivity) (by positivity)
  have hterm_high : ∀ k ∈ Finset.range n,
      b ^ k * a ^ (n - 1 - k) ≤ (2 : ℝ) ^ (n - 1) * R ^ (n - 1) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    calc
      b ^ k * a ^ (n - 1 - k) ≤ (2 * R) ^ k * (2 * R) ^ (n - 1 - k) :=
        mul_le_mul (pow_le_pow_left₀ hb_pos.le hbR k)
          (pow_le_pow_left₀ ha_pos.le (hab.le.trans hbR) (n - 1 - k))
          (by positivity) (by positivity)
      _ = (2 * R) ^ (k + (n - 1 - k)) := (pow_add (2 * R) k (n - 1 - k)).symm
      _ = (2 * R) ^ (n - 1) := by congr 1; omega
      _ = (2 : ℝ) ^ (n - 1) * R ^ (n - 1) := mul_pow 2 R (n - 1)
  refine ⟨?_, ?_⟩
  · have hsum_low : R ^ (n - 1) ≤ ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) := by
      calc
        R ^ (n - 1) = (1 : ℝ) * R ^ (n - 1) := (one_mul _).symm
        _ ≤ (n : ℝ) * R ^ (n - 1) :=
          mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hn) (by positivity)
        _ = ∑ _ ∈ Finset.range n, R ^ (n - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) := Finset.sum_le_sum hterm_low
    rw [← hgeom, mul_comm (b - a)]
    exact mul_le_mul_of_nonneg_right hsum_low hba_pos.le
  · have hsum_high : ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) ≤
        (n : ℝ) * ((2 : ℝ) ^ (n - 1) * R ^ (n - 1)) := by
      calc
        ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k)
          ≤ ∑ _ ∈ Finset.range n, (2 : ℝ) ^ (n - 1) * R ^ (n - 1) := Finset.sum_le_sum hterm_high
        _ = (n : ℝ) * ((2 : ℝ) ^ (n - 1) * R ^ (n - 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hgeom]
    calc
      (∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k)) * (b - a)
        ≤ ((n : ℝ) * ((2 : ℝ) ^ (n - 1) * R ^ (n - 1))) * (b - a) :=
          mul_le_mul_of_nonneg_right hsum_high hba_pos.le
      _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) * (b - a) * R ^ (n - 1) := by ring

/-- Upper bound `(Δ / 2)^m / low ≤ (R^(n - m))⁻¹` when `low ≥ (Δ / 2) * R^(n - 1)`. -/
private lemma rpow_sub_div_rpow_nat_sub_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R Δ low : ℝ} (hR : 0 < R) (hΔ0 : 0 < Δ) (hΔ2R : Δ / 2 ≤ R)
    (hlow : (Δ / 2) * R ^ (n - 1) ≤ low) :
    (Δ / 2) ^ m / low ≤ (R ^ ((n : ℝ) - (m : ℝ)))⁻¹ := by
  have hpow_m : (Δ / 2) ^ m = (Δ / 2) * (Δ / 2) ^ (m - 1) := by
    have hm_eq : m = 1 + (m - 1) := by omega
    conv_lhs => rw [hm_eq, pow_add, pow_one]
  rw [hpow_m]
  have h1 : (Δ / 2) * (Δ / 2) ^ (m - 1) / low ≤
      (Δ / 2) * (Δ / 2) ^ (m - 1) / ((Δ / 2) * R ^ (n - 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
  have h2 : (Δ / 2) * (Δ / 2) ^ (m - 1) / ((Δ / 2) * R ^ (n - 1)) =
      (Δ / 2) ^ (m - 1) / R ^ (n - 1) := mul_div_mul_left _ _ (by positivity)
  have h3 : (Δ / 2) ^ (m - 1) / R ^ (n - 1) ≤ R ^ (m - 1) / R ^ (n - 1) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hΔ2R _) (by positivity)
  have h4 : R ^ (m - 1) / R ^ (n - 1) = (R ^ ((n : ℝ) - (m : ℝ)))⁻¹ := by
    rw [Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_natCast, inv_div]
    conv_rhs =>
      rw [show m = (m - 1) + 1 by omega, show n = (n - 1) + 1 by omega, pow_succ, pow_succ]
    field_simp [hR.ne']
  exact h1.trans (le_of_eq_of_le h2 (h3.trans h4.le))

/-- Lower bound on `(Δ / 2)^m / high` when `high ≤ K_n * (Δ / 2) * R^(n - 1)`. -/
private lemma rpow_sub_div_rpow_nat_sub_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R Δ high : ℝ} (hR : 0 < R) (hΔ0 : 0 < Δ) (hhigh_pos : 0 < high)
    (hhigh : high ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) * (Δ / 2) * R ^ (n - 1)) :
    (1 / ((n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1))) *
      Δ ^ ((m : ℝ) - 1) / R ^ ((n : ℝ) - 1) ≤ (Δ / 2) ^ m / high := by
  have hpow_m : (Δ / 2) ^ m = (Δ / 2) * ((1 / 2 : ℝ) ^ (m - 1) * Δ ^ (m - 1)) := by
    have hm_eq : m = 1 + (m - 1) := by omega
    conv_lhs => rw [hm_eq, pow_add, pow_one, div_eq_mul_inv, mul_pow]
    ring
  have h1 : ((Δ / 2) * ((1 / 2 : ℝ) ^ (m - 1) * Δ ^ (m - 1))) /
      ((n : ℝ) * (2 : ℝ) ^ (n - 1) * (Δ / 2) * R ^ (n - 1)) ≤ (Δ / 2) ^ m / high := by
    rw [hpow_m]
    exact div_le_div_of_nonneg_left (by positivity) hhigh_pos hhigh
  have h2 : (1 / ((n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1))) *
      Δ ^ ((m : ℝ) - 1) / R ^ ((n : ℝ) - 1) =
      ((Δ / 2) * ((1 / 2 : ℝ) ^ (m - 1) * Δ ^ (m - 1))) /
        ((n : ℝ) * (2 : ℝ) ^ (n - 1) * (Δ / 2) * R ^ (n - 1)) := by
    have hm_sub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hn_sub : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hm_sub, hn_sub, Real.rpow_natCast, Real.rpow_natCast]
    have hKn_ne : (n : ℝ) * (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hKn_ne, hΔ0.ne', hR.ne']
    rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
  rwa [h2]

/-- Slow-variation lower bound at `0` for `h` satisfying `(1.7)`:
for any `A > 0` and `α : ℝ`, `c * h (1 / R) ≤ h (min 1 (A * R ^ (-α)))` for large `R`. -/
private lemma exists_const_mul_h_le_of_rpow {h : ℝ → ℝ}
    (hh_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h ζ)
    (hh_mono : MonotoneOn h (Set.Ioc 0 1))
    (hh_lim : ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
      0 < Filter.liminf (fun ζ ↦ ((h ζ / h (ζ ^ κ) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)))
    {A : ℝ} (hA : 0 < A) (α : ℝ) :
    ∃ c > 0, ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁,
      c * h (1 / R) ≤ h (min 1 (A * R ^ (-α))) := by
  let γ : ℝ := max 2 (|α| + 2)
  have hγ_pos : 0 < γ := by linarith [le_max_left 2 (|α| + 2)]
  have hα_lt_γ : α < γ := by linarith [le_max_right 2 (|α| + 2), le_abs_self α]
  let κ : ℝ := 1 / γ
  have hL_pos := hh_lim κ ⟨one_div_pos.mpr hγ_pos,
    (div_lt_one hγ_pos).mpr (by linarith [le_max_left 2 (|α| + 2)])⟩
  have hex_c : ∃ c : ℝ, 0 < c ∧ (c : EReal) < Filter.liminf
      (fun ζ ↦ ((h ζ / h (ζ ^ κ) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
    cases hlim : Filter.liminf (fun ζ ↦ ((h ζ / h (ζ ^ κ) : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) with
    | bot => rw [hlim] at hL_pos; exact False.elim (not_lt_bot hL_pos)
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    | coe r =>
      rw [hlim] at hL_pos
      have hr : 0 < r := EReal.coe_pos.mp hL_pos
      exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩
  obtain ⟨c, hc_pos, hc_lt⟩ := hex_c
  have hev : ∀ᶠ ζ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (c : EReal) < ((h ζ / h (ζ ^ κ) : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hc_lt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  have hev1 := (tendsto_order.mp (tendsto_rpow_neg_atTop hγ_pos)).2
    (min 1 (δ₀ / 2)) (lt_min zero_lt_one (half_pos hδ₀_pos))
  have hev2 := (tendsto_order.mp (tendsto_rpow_neg_atTop (sub_pos.mpr hα_lt_γ))).2 A hA
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨M₁, hM₁⟩ := hev1
  obtain ⟨M₂, hM₂⟩ := hev2
  refine ⟨c, hc_pos, max 1 (max M₁ M₂), le_max_left _ _, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let ζ : ℝ := R ^ (-γ)
  have hζ_pos : 0 < ζ := Real.rpow_pos_of_pos hR_pos (-γ)
  have hζ_lt_min : ζ < min 1 (δ₀ / 2) :=
    hM₁ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  have hζ_le_one : ζ ≤ 1 := (lt_of_lt_of_le hζ_lt_min (min_le_left _ _)).le
  have hζ_le_Arpow : ζ ≤ A * R ^ (-α) := by
    have hpow_le : R ^ (-(γ - α)) ≤ A :=
      (hM₂ R (((le_max_right _ _).trans (le_max_right _ _)).trans hR)).le
    have hζ_eq : ζ = R ^ (-(γ - α)) * R ^ (-α) := by
      dsimp [ζ]; rw [← Real.rpow_add hR_pos]; congr 1; ring
    rw [hζ_eq]
    exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hR_pos.le _)
  have hζ_pow_κ : ζ ^ κ = 1 / R := by
    dsimp [ζ, κ]
    rw [← Real.rpow_mul hR_pos.le, neg_mul, mul_one_div_cancel hγ_pos.ne',
      Real.rpow_neg_one, one_div]
  have hdist_ζ : dist ζ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hζ_pos]
    exact lt_of_lt_of_le hζ_lt_min ((min_le_right _ _).trans (half_le_self hδ₀_pos.le))
  have hratio : c ≤ h ζ / h (ζ ^ κ) :=
    (EReal.coe_lt_coe_iff.mp (hδ₀ hdist_ζ (mem_Ioi.mpr hζ_pos))).le
  have hmul : c * h (1 / R) ≤ h ζ := by
    rw [← hζ_pow_κ]
    exact (le_div_iff₀ (hh_pos (ζ ^ κ)
      (by rw [hζ_pow_κ]; exact ⟨one_div_pos.mpr hR_pos, (div_le_one hR_pos).mpr hR1⟩))).mp hratio
  exact hmul.trans (hh_mono ⟨hζ_pos, hζ_le_one⟩
    ⟨lt_of_lt_of_le hζ_pos (le_min hζ_le_one hζ_le_Arpow), min_le_left _ _⟩
    (le_min hζ_le_one hζ_le_Arpow))

end VanishingAndHelpers

section DyadicSmallScaleStep

/-- Small-interval sum bound (`Ξ₁` total length `< R / 2`). -/
private lemma dyadic_small_intervals_sum_lt {J₁ : ℝ → ℝ} {ε R₁ R : ℝ}
    (hε_pos : 0 < ε) (hR_pos : 0 < R)
    (hJ₁_R₁_pos : 0 < J₁ R₁) (hJ₁_R_ge : J₁ R₁ ≤ J₁ R)
    (hM_Ξ₁ : (J₁ R₁) ^ (-ε) * R ^ (-(1 - ε)) < (1 - (2 : ℝ) ^ (-ε)) / 4)
    (l : ℕ) (r : ℕ → ℝ) (hJ₁_pow : ∀ i ≤ l - 1, J₁ (r i) = (2 : ℝ) ^ i * J₁ R) :
    ∑ i ∈ (Finset.range l).filter (fun i ↦ r (i + 1) - r i < R ^ ε * (J₁ (r i)) ^ (-ε)),
      (r (i + 1) - r i) < R / 2 := by
  have hJ₁_R_pos : 0 < J₁ R := lt_of_lt_of_le hJ₁_R₁_pos hJ₁_R_ge
  have hq_lt_one : (2 : ℝ) ^ (-ε) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hε_pos)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr hq_lt_one
  let Ξ₁ : Finset ℕ :=
    (Finset.range l).filter (fun i ↦ r (i + 1) - r i < R ^ ε * (J₁ (r i)) ^ (-ε))
  have hcoeff_le : R ^ ε * (J₁ R) ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) ≤ R / 4 := by
    have hJ₁_neg_le : (J₁ R) ^ (-ε) ≤ (J₁ R₁) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hJ₁_R₁_pos hJ₁_R_ge (neg_nonpos.mpr hε_pos.le)
    have h2 : R ^ ε * (J₁ R₁) ^ (-ε) ≤ ((1 - (2 : ℝ) ^ (-ε)) / 4) * R := by
      have heq : R ^ ε * (J₁ R₁) ^ (-ε) = ((J₁ R₁) ^ (-ε) * R ^ (-(1 - ε))) * R := by
        rw [neg_sub, Real.rpow_sub hR_pos, Real.rpow_one]; field_simp [hR_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hM_Ξ₁.le hR_pos.le
    rw [div_le_iff₀ hden_pos]
    calc
      R ^ ε * (J₁ R) ^ (-ε) ≤ R ^ ε * (J₁ R₁) ^ (-ε) :=
          mul_le_mul_of_nonneg_left hJ₁_neg_le (Real.rpow_nonneg hR_pos.le _)
      _ ≤ ((1 - (2 : ℝ) ^ (-ε)) / 4) * R := h2
      _ = (R / 4) * (1 - (2 : ℝ) ^ (-ε)) := by ring
  by_cases hΞ₁_empty : Ξ₁ = ∅
  · dsimp [Ξ₁] at hΞ₁_empty; rw [hΞ₁_empty, Finset.sum_empty]; exact half_pos hR_pos
  · have hne : Ξ₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΞ₁_empty
    have hlt : ∑ i ∈ Ξ₁, (r (i + 1) - r i) <
        ∑ i ∈ Ξ₁, ((2 : ℝ) ^ (-ε)) ^ i * (R ^ ε * (J₁ R) ^ (-ε)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
      have hi_mem := Finset.mem_filter.mp hi
      have hi_le : i ≤ l - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi_mem.1)
      have hpow_eq : R ^ ε * (J₁ (r i)) ^ (-ε) =
          ((2 : ℝ) ^ (-ε)) ^ i * (R ^ ε * (J₁ R) ^ (-ε)) := by
        rw [hJ₁_pow i hi_le, Real.mul_rpow (pow_nonneg zero_le_two i) hJ₁_R_pos.le]
        have h2eq : ((2 : ℝ) ^ i) ^ (-ε) = ((2 : ℝ) ^ (-ε)) ^ i := by
          rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul zero_le_two,
            mul_comm (i : ℝ) (-ε), Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rw [h2eq]; ring
      rw [← hpow_eq]
      exact hi_mem.2
    have hgeom : ∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
      rw [geom_sum_eq hq_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (Real.rpow_nonneg zero_le_two (-ε)) l]) hden_pos.le
    calc
      ∑ i ∈ Ξ₁, (r (i + 1) - r i)
        < ∑ i ∈ Ξ₁, ((2 : ℝ) ^ (-ε)) ^ i * (R ^ ε * (J₁ R) ^ (-ε)) := hlt
      _ ≤ ∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i * (R ^ ε * (J₁ R) ^ (-ε)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (∑ i ∈ Finset.range l, ((2 : ℝ) ^ (-ε)) ^ i) * (R ^ ε * (J₁ R) ^ (-ε)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * (R ^ ε * (J₁ R) ^ (-ε)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = R ^ ε * (J₁ R) ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ R / 4 := hcoeff_le
      _ < R / 2 := by linarith

/-- Two-step small-scale lower bound parameterized by abstract radial functionals `J₁, J₂`. -/
private lemma dyadic_two_step_core {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {f₁ f₂ : ℝ → ℝ}
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {J₁ J₂ : ℝ → ℝ}
    (hJ₁_mono_fn : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → J₁ s₁ ≤ J₁ s₂)
    (hJ₂_mono_fn : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → J₂ s₁ ≤ J₂ s₂)
    (hJ₂_nonneg_fn : ∀ s : ℝ, 0 ≤ J₂ s)
    (hJ₁_tendsto : Tendsto (fun R : ℝ ↦ J₁ R / R ^ ((n : ℝ) - (m₂ : ℝ))) atTop (nhds 0))
    (hJ₂_tendsto : Tendsto (fun R : ℝ ↦ J₂ R / R ^ ((n : ℝ) - (m₁ : ℝ))) atTop (nhds 0))
    {R_pos₀ : ℝ} (hpos_nontriv : ∀ R ≥ R_pos₀, 0 < J₁ R ∧ 0 < J₂ R)
    {C_L σ_L : ℝ} (hC_L_pos : 0 < C_L) (hσ_L_pos : 0 < σ_L)
    (h36_left : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      C_L * (r₂ ^ n - r₁ ^ n) * f₂ (σ_L * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * J₂ r₁) ≤
        J₁ r₂ - J₁ r₁)
    {C_R σ_R : ℝ} (hC_R_pos : 0 < C_R) (hσ_R_pos : 0 < σ_R)
    (h36_right : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      C_R * (r₂ ^ n - r₁ ^ n) * f₁ (σ_R * (r₂ - r₁) ^ m₂ / (r₂ ^ n - r₁ ^ n) * J₁ r₁) ≤
        J₂ r₂ - J₂ r₁)
    {C_h σ_h : ℝ} (hC_h_pos : 0 < C_h) (hσ_h_pos : 0 < σ_h)
    (h33_h : ∀ ζ ≥ Real.exp 1, C_h * (Real.log ζ) ^ (-σ_h) ≤ h₁ (1 / ζ)) :
    let ε : ℝ := 1 / (2 * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1))
    0 < ε ∧ ε < 1 ∧
    ∃ C_step > 0, ∃ R_base : ℝ, Real.exp 1 ≤ R_base ∧ ∀ R ≥ R_base,
      0 < J₁ R ∧
      (∀ r₁ r₂ : ℝ, R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R → R ^ ε * (J₁ r₁) ^ (-ε) ≤ r₂ - r₁ →
        C_step * (r₂ - r₁) ^ (1 + (m₁ : ℝ) * mu₂ + ((m₂ : ℝ) - 1) * (mu₁ * mu₂)) *
          R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
          (J₁ r₁) ^ (mu₁ * mu₂) ≤ J₁ r₂ - J₁ r₁) ∧
      (∀ (l : ℕ) (r : ℕ → ℝ),
        1 ≤ l → r 0 = R → r l = 2 * R →
        (∀ i ≤ l - 1, J₁ (r i) = (2 : ℝ) ^ i * J₁ R) →
        ∑ i ∈ (Finset.range l).filter (fun i ↦ r (i + 1) - r i < R ^ ε * (J₁ (r i)) ^ (-ε)),
          (r (i + 1) - r i) < R / 2) := by
  dsimp only
  have ⟨_, _, hmu₁, hmu₂, _, _, _, _, _, _,
    hh₁_pos, hh₂_pos, hh₁_mono, hh₂_mono, _, _, _, _, hf₁_small, hf₂_small,
    _, _, hh₁_lim, hh₂_lim⟩ := hb
  let ε : ℝ := 1 / (2 * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1))
  have hm₁_ge_one : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
  have hm₂_ge_one : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
  have hden_ge_one : 1 ≤ (m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1 := by
    nlinarith only [hm₁_ge_one, hm₂_ge_one, hmu₁]
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_one : ε < 1 := by
    have h1 : ε ≤ 1 / 2 := by
      dsimp [ε]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hε_prod : ε * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1) = 1 / 2 := by
    dsimp [ε]; field_simp [(by linarith : (m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1 ≠ 0)]
  let R₁ : ℝ := max R_pos₀ (Real.exp 1)
  have hR₁_ge_e : Real.exp 1 ≤ R₁ := le_max_right _ _
  have hR₁_ge_one : 1 ≤ R₁ := (Real.one_le_exp zero_le_one).trans hR₁_ge_e
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le hR₁_ge_one
  have hJ₁_R₁_pos : 0 < J₁ R₁ := (hpos_nontriv R₁ (le_max_left _ _)).1
  have hJ₂_R₁_pos : 0 < J₂ R₁ := (hpos_nontriv R₁ (le_max_left _ _)).2
  let K_n : ℝ := (n : ℝ) * (2 : ℝ) ^ (n - 1)
  have hK_n_pos : 0 < K_n := by positivity
  have hev_arg₁ := (tendsto_order.mp (tendsto_const_mul_div_rpow_two_mul σ_R hJ₁_tendsto)).2
    1 zero_lt_one
  have hev_arg₂ := (tendsto_order.mp (tendsto_const_mul_div_rpow_two_mul σ_L hJ₂_tendsto)).2
    1 zero_lt_one
  rw [Filter.eventually_atTop] at hev_arg₁ hev_arg₂
  obtain ⟨M_arg₁, hM_arg₁⟩ := hev_arg₁
  obtain ⟨M_arg₂, hM_arg₂⟩ := hev_arg₂
  let c_arg₁ : ℝ := σ_R / (K_n * (2 : ℝ) ^ (m₂ - 1))
  have hc_arg₁_pos : 0 < c_arg₁ := by positivity
  let A₁ : ℝ := c_arg₁ * (J₁ R₁) ^ (1 - ε * ((m₂ : ℝ) - 1))
  have hA₁_pos : 0 < A₁ := mul_pos hc_arg₁_pos (Real.rpow_pos_of_pos hJ₁_R₁_pos _)
  let α₁ : ℝ := ((n : ℝ) - 1) - ε * ((m₂ : ℝ) - 1)
  obtain ⟨c_h₁, hc_h₁_pos, M_h₁, _, hM_h₁⟩ :=
    exists_const_mul_h_le_of_rpow hh₁_pos hh₁_mono hh₁_lim hA₁_pos α₁
  let c_J₂ : ℝ := (C_R / 2) * c_arg₁ ^ mu₁ * c_h₁
  have hc_J₂_pos : 0 < c_J₂ := by positivity
  let c_arg₂ : ℝ := (σ_L / (K_n * (2 : ℝ) ^ (m₁ - 1))) * c_J₂
  have hc_arg₂_pos : 0 < c_arg₂ := by positivity
  let p_Δ : ℝ := (m₁ : ℝ) + ((m₂ : ℝ) - 1) * mu₁
  have hp_Δ_ge_one : 1 ≤ p_Δ := by dsimp [p_Δ]; nlinarith only [hm₁_ge_one, hm₂_ge_one, hmu₁]
  have hmu₁_sub_pos : 0 < mu₁ - ε * p_Δ := by
    have hp_Δ_le : p_Δ ≤ (m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1 := by
      dsimp [p_Δ]; nlinarith only [hm₁_ge_one, hm₂_ge_one, hmu₁]
    have h1 : ε * p_Δ ≤ ε * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1) :=
      mul_le_mul_of_nonneg_left hp_Δ_le hε_pos.le
    linarith
  let A₂ : ℝ := c_arg₂ * (J₁ R₁) ^ (mu₁ - ε * p_Δ) * C_h
  have hA₂_pos : 0 < A₂ :=
    mul_pos (mul_pos hc_arg₂_pos (Real.rpow_pos_of_pos hJ₁_R₁_pos _)) hC_h_pos
  let α₂ : ℝ := mu₁ * ((n : ℝ) - 1) - ε * p_Δ + σ_h
  obtain ⟨c_h₂, hc_h₂_pos, M_h₂, _, hM_h₂⟩ :=
    exists_const_mul_h_le_of_rpow hh₂_pos hh₂_mono hh₂_lim hA₂_pos α₂
  let C_step : ℝ := (C_L / 2) * c_arg₂ ^ mu₂ * c_h₂
  have hC_step_pos : 0 < C_step := by positivity
  have hq_lt_one : (2 : ℝ) ^ (-ε) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hε_pos)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr hq_lt_one
  have htend_Ξ₁ : Tendsto (fun R : ℝ ↦ (J₁ R₁) ^ (-ε) * R ^ (-(1 - ε))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hε_lt_one)).const_mul ((J₁ R₁) ^ (-ε))
  have hev_Ξ₁ := (tendsto_order.mp htend_Ξ₁).2 ((1 - (2 : ℝ) ^ (-ε)) / 4) (by positivity)
  rw [Filter.eventually_atTop] at hev_Ξ₁
  obtain ⟨M_Ξ₁, hM_Ξ₁⟩ := hev_Ξ₁
  let R_base : ℝ := max (max R₁ (max M_arg₁ M_arg₂)) (max (max M_h₁ M_h₂) M_Ξ₁)
  have hR_base_ge_R₁ : R₁ ≤ R_base := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨hε_pos, hε_lt_one, C_step, hC_step_pos, R_base, hR₁_ge_e.trans hR_base_ge_R₁, ?_⟩
  intro R hR
  have hR_ge_R₁ : R₁ ≤ R := hR_base_ge_R₁.trans hR
  have hR_ge_e : Real.exp 1 ≤ R := hR₁_ge_e.trans hR_ge_R₁
  have hR_ge_one : 1 ≤ R := hR₁_ge_one.trans hR_ge_R₁
  have hR_pos : 0 < R := hR₁_pos.trans_le hR_ge_R₁
  have hR_ge_Marg₁ : M_arg₁ ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR
  have hR_ge_Marg₂ : M_arg₂ ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR
  have hR_ge_Mh₁ : M_h₁ ≤ R :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hR
  have hR_ge_Mh₂ : M_h₂ ≤ R :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hR
  have hR_ge_MΞ₁ : M_Ξ₁ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hJ₁_R_ge : J₁ R₁ ≤ J₁ R := hJ₁_mono_fn hR₁_pos.le hR_ge_R₁
  have hJ₁_R_pos : 0 < J₁ R := lt_of_lt_of_le hJ₁_R₁_pos hJ₁_R_ge
  refine ⟨hJ₁_R_pos, ?_, fun l r _ _ _ hJ₁_pow ↦
    dyadic_small_intervals_sum_lt hε_pos hR_pos hJ₁_R₁_pos hJ₁_R_ge
      (hM_Ξ₁ R hR_ge_MΞ₁) l r hJ₁_pow⟩
  intro r₁ r₂ hRr₁ hr₁₂ hr₂R hΔ_ge
  have hr₁_pos : 0 < r₁ := hR_pos.trans_le hRr₁
  let ρ : ℝ := (r₂ + r₁) / 2
  have hr₁_lt_ρ : r₁ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_r₂ : ρ < r₂ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hr₁_pos.trans hr₁_lt_ρ
  let Δ : ℝ := r₂ - r₁
  have hΔ_pos : 0 < Δ := sub_pos.mpr hr₁₂
  have hdiff₁ : ρ - r₁ = Δ / 2 := by dsimp [ρ, Δ]; ring
  have hdiff₂ : r₂ - ρ = Δ / 2 := by dsimp [ρ, Δ]; ring
  obtain ⟨hpow₁_low, hpow₁_high⟩ :=
    rpow_nat_sub_bounds hn hR_pos hRr₁ hr₁_lt_ρ (hρ_lt_r₂.le.trans hr₂R)
  obtain ⟨hpow₂_low, hpow₂_high⟩ :=
    rpow_nat_sub_bounds hn hR_pos (hRr₁.trans hr₁_lt_ρ.le) hρ_lt_r₂ hr₂R
  rw [hdiff₁] at hpow₁_low hpow₁_high
  rw [hdiff₂] at hpow₂_low hpow₂_high
  have hJ₁_r₁_ge : J₁ R ≤ J₁ r₁ := hJ₁_mono_fn hR_pos.le hRr₁
  have hJ₁_r₁_pos : 0 < J₁ r₁ := lt_of_lt_of_le hJ₁_R_pos hJ₁_r₁_ge
  have hJ₂_ρ_pos : 0 < J₂ ρ := lt_of_lt_of_le hJ₂_R₁_pos
    (hJ₂_mono_fn hR₁_pos.le (hR_ge_R₁.trans (hRr₁.trans hr₁_lt_ρ.le)))
  have hρn_sub_pos : 0 < ρ ^ n - r₁ ^ n :=
    sub_pos.mpr (pow_lt_pow_left₀ hr₁_lt_ρ hr₁_pos.le (by omega))
  have hr₂n_sub_pos : 0 < r₂ ^ n - ρ ^ n :=
    sub_pos.mpr (pow_lt_pow_left₀ hρ_lt_r₂ hρ_pos.le (by omega))
  let arg₁ : ℝ := σ_R * (ρ - r₁) ^ m₂ / (ρ ^ n - r₁ ^ n) * J₁ r₁
  have harg₁_pos : 0 < arg₁ :=
    mul_pos (div_pos (mul_pos hσ_R_pos (pow_pos (sub_pos.mpr hr₁_lt_ρ) m₂)) hρn_sub_pos)
      hJ₁_r₁_pos
  have harg₁_le_one : arg₁ ≤ 1 := by
    have hquot_le := rpow_sub_div_rpow_nat_sub_le hn hm₂ hR_pos hΔ_pos
      (by dsimp [Δ]; linarith) hpow₁_low
    rw [← hdiff₁] at hquot_le
    calc
      arg₁ = σ_R * ((ρ - r₁) ^ m₂ / (ρ ^ n - r₁ ^ n)) * J₁ r₁ := by dsimp [arg₁]; ring
      _ ≤ σ_R * (R ^ ((n : ℝ) - (m₂ : ℝ)))⁻¹ * J₁ (2 * R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hquot_le hσ_R_pos.le)
            (hJ₁_mono_fn hr₁_pos.le (hr₁₂.le.trans hr₂R)) hJ₁_r₁_pos.le (by positivity)
      _ = σ_R * (J₁ (2 * R) / R ^ ((n : ℝ) - (m₂ : ℝ))) := by ring
      _ ≤ 1 := (hM_arg₁ R hR_ge_Marg₁).le
  have harg₁_ge : c_arg₁ * Δ ^ ((m₂ : ℝ) - 1) * J₁ r₁ / R ^ ((n : ℝ) - 1) ≤ arg₁ := by
    have hq := rpow_sub_div_rpow_nat_sub_ge hn hm₂ hR_pos hΔ_pos hρn_sub_pos hpow₁_high
    rw [← hdiff₁] at hq
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hσ_R_pos.le)
      hJ₁_r₁_pos.le
    have hlhs : c_arg₁ * Δ ^ ((m₂ : ℝ) - 1) * J₁ r₁ / R ^ ((n : ℝ) - 1) =
        σ_R * (1 / (K_n * (2 : ℝ) ^ (m₂ - 1)) * Δ ^ ((m₂ : ℝ) - 1) / R ^ ((n : ℝ) - 1)) *
          J₁ r₁ := by dsimp [c_arg₁, K_n]; ring
    have hrhs : σ_R * ((ρ - r₁) ^ m₂ / (ρ ^ n - r₁ ^ n)) * J₁ r₁ = arg₁ := by
      dsimp [arg₁]; ring
    rwa [← hlhs, hrhs] at hmul
  have harg₁_ge_A₁ : A₁ * R ^ (-α₁) ≤ arg₁ := by
    have hΔ_pow : R ^ (ε * ((m₂ : ℝ) - 1)) * (J₁ r₁) ^ (-ε * ((m₂ : ℝ) - 1)) ≤
        Δ ^ ((m₂ : ℝ) - 1) := by
      have h1 := Real.rpow_le_rpow (by positivity) hΔ_ge (sub_nonneg.mpr hm₂_ge_one)
      rwa [Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) (Real.rpow_nonneg hJ₁_r₁_pos.le _),
        ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hJ₁_r₁_pos.le] at h1
    have hJ₁_exp_pos : 0 < 1 - ε * ((m₂ : ℝ) - 1) := by
      have h1 : ε * ((m₂ : ℝ) - 1) ≤ ε * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hm₁_ge_one, hm₂_ge_one, hmu₁]) hε_pos.le
      linarith
    have hJ₁_pow : (J₁ R₁) ^ (1 - ε * ((m₂ : ℝ) - 1)) ≤
        (J₁ r₁) ^ (-ε * ((m₂ : ℝ) - 1)) * J₁ r₁ := by
      have h1 : (J₁ r₁) ^ (-ε * ((m₂ : ℝ) - 1)) * J₁ r₁ =
          (J₁ r₁) ^ (1 - ε * ((m₂ : ℝ) - 1)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (J₁ r₁)]
        rw [← Real.rpow_add hJ₁_r₁_pos]; congr 1; ring
      rw [h1]
      exact Real.rpow_le_rpow hJ₁_R₁_pos.le (hJ₁_R_ge.trans hJ₁_r₁_ge) hJ₁_exp_pos.le
    have hR_pow : R ^ (ε * ((m₂ : ℝ) - 1)) / R ^ ((n : ℝ) - 1) = R ^ (-α₁) := by
      rw [← Real.rpow_sub hR_pos]; congr 1; dsimp [α₁]; ring
    calc
      A₁ * R ^ (-α₁)
        = c_arg₁ * (R ^ (ε * ((m₂ : ℝ) - 1)) / R ^ ((n : ℝ) - 1)) *
            (J₁ R₁) ^ (1 - ε * ((m₂ : ℝ) - 1)) := by dsimp [A₁]; rw [hR_pow]; ring
      _ ≤ c_arg₁ * (R ^ (ε * ((m₂ : ℝ) - 1)) / R ^ ((n : ℝ) - 1)) *
            ((J₁ r₁) ^ (-ε * ((m₂ : ℝ) - 1)) * J₁ r₁) :=
          mul_le_mul_of_nonneg_left hJ₁_pow (by positivity)
      _ = c_arg₁ * (R ^ (ε * ((m₂ : ℝ) - 1)) * (J₁ r₁) ^ (-ε * ((m₂ : ℝ) - 1))) *
            J₁ r₁ / R ^ ((n : ℝ) - 1) := by ring
      _ ≤ c_arg₁ * Δ ^ ((m₂ : ℝ) - 1) * J₁ r₁ / R ^ ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_pow hc_arg₁_pos.le)
              hJ₁_r₁_pos.le) (Real.rpow_nonneg hR_pos.le _)
      _ ≤ arg₁ := harg₁_ge
  have h₁_low : c_h₁ * h₁ (1 / R) ≤ h₁ arg₁ :=
    (hM_h₁ R hR_ge_Mh₁).trans (hh₁_mono
      ⟨lt_min zero_lt_one (mul_pos hA₁_pos (Real.rpow_pos_of_pos hR_pos _)), min_le_left _ _⟩
      ⟨harg₁_pos, harg₁_le_one⟩ (min_le_of_right_le harg₁_ge_A₁))
  have h1R_mem : 1 / R ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hR_pos, (div_le_one hR_pos).mpr hR_ge_one⟩
  have hh₁_1R_pos : 0 < h₁ (1 / R) := hh₁_pos (1 / R) h1R_mem
  have hh₂_1R_pos : 0 < h₂ (1 / R) := hh₂_pos (1 / R) h1R_mem
  have hJ₂_ρ_low :
      c_J₂ * Δ ^ (1 + ((m₂ : ℝ) - 1) * mu₁) * R ^ ((1 - mu₁) * ((n : ℝ) - 1)) *
        (J₁ r₁) ^ mu₁ * h₁ (1 / R) ≤ J₂ ρ := by
    have h36r := h36_right r₁ ρ hr₁_pos hr₁_lt_ρ
    have hJ₂_r₁_nn : 0 ≤ J₂ r₁ := hJ₂_nonneg_fn r₁
    have harg₁_pow := Real.rpow_le_rpow (by positivity) harg₁_ge (zero_le_one.trans hmu₁)
    have hpow_expand :
        (c_arg₁ * Δ ^ ((m₂ : ℝ) - 1) * J₁ r₁ / R ^ ((n : ℝ) - 1)) ^ mu₁ =
        c_arg₁ ^ mu₁ * Δ ^ (((m₂ : ℝ) - 1) * mu₁) * (J₁ r₁) ^ mu₁ *
          R ^ (-mu₁ * ((n : ℝ) - 1)) := by
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
        Real.mul_rpow (by positivity) hJ₁_r₁_pos.le,
        Real.mul_rpow hc_arg₁_pos.le (Real.rpow_nonneg hΔ_pos.le _),
        ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hR_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hR_pos.le, mul_comm ((n : ℝ) - 1) mu₁, neg_mul]
    have hR_combine : R ^ (n - 1) * R ^ (-mu₁ * ((n : ℝ) - 1)) =
        R ^ ((1 - mu₁) * ((n : ℝ) - 1)) := by
      rw [← Real.rpow_natCast R (n - 1), ← Real.rpow_add hR_pos, Nat.cast_sub hn, Nat.cast_one]
      congr 1; ring
    have hΔ_combine : Δ * Δ ^ (((m₂ : ℝ) - 1) * mu₁) = Δ ^ (1 + ((m₂ : ℝ) - 1) * mu₁) := by
      conv_lhs => arg 1; rw [← Real.rpow_one Δ]
      rw [← Real.rpow_add hΔ_pos]
    calc
      c_J₂ * Δ ^ (1 + ((m₂ : ℝ) - 1) * mu₁) * R ^ ((1 - mu₁) * ((n : ℝ) - 1)) *
          (J₁ r₁) ^ mu₁ * h₁ (1 / R)
        = C_R * ((Δ / 2) * R ^ (n - 1)) *
            (c_arg₁ ^ mu₁ * Δ ^ (((m₂ : ℝ) - 1) * mu₁) * (J₁ r₁) ^ mu₁ *
              R ^ (-mu₁ * ((n : ℝ) - 1))) * (c_h₁ * h₁ (1 / R)) := by
          dsimp [c_J₂]; rw [← hΔ_combine, ← hR_combine]; ring
      _ ≤ C_R * (ρ ^ n - r₁ ^ n) * (arg₁ ^ mu₁ * h₁ arg₁) := by
          rw [← hpow_expand, ← mul_assoc (C_R * (ρ ^ n - r₁ ^ n)) (arg₁ ^ mu₁)]
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow₁_low hC_R_pos.le)
              harg₁_pow (by positivity) (by positivity))
            h₁_low (mul_nonneg hc_h₁_pos.le hh₁_1R_pos.le) (by positivity)
      _ ≤ C_R * (ρ ^ n - r₁ ^ n) * f₁ arg₁ :=
          mul_le_mul_of_nonneg_left (hf₁_small arg₁ ⟨harg₁_pos, harg₁_le_one⟩) (by positivity)
      _ ≤ J₂ ρ - J₂ r₁ := h36r
      _ ≤ J₂ ρ := by linarith
  let arg₂ : ℝ := σ_L * (r₂ - ρ) ^ m₁ / (r₂ ^ n - ρ ^ n) * J₂ ρ
  have harg₂_pos : 0 < arg₂ :=
    mul_pos (div_pos (mul_pos hσ_L_pos (pow_pos (sub_pos.mpr hρ_lt_r₂) m₁)) hr₂n_sub_pos)
      hJ₂_ρ_pos
  have harg₂_le_one : arg₂ ≤ 1 := by
    have hquot_le := rpow_sub_div_rpow_nat_sub_le hn hm₁ hR_pos hΔ_pos
      (by dsimp [Δ]; linarith) hpow₂_low
    rw [← hdiff₂] at hquot_le
    calc
      arg₂ = σ_L * ((r₂ - ρ) ^ m₁ / (r₂ ^ n - ρ ^ n)) * J₂ ρ := by dsimp [arg₂]; ring
      _ ≤ σ_L * (R ^ ((n : ℝ) - (m₁ : ℝ)))⁻¹ * J₂ (2 * R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hquot_le hσ_L_pos.le)
            (hJ₂_mono_fn hρ_pos.le (hρ_lt_r₂.le.trans hr₂R)) hJ₂_ρ_pos.le (by positivity)
      _ = σ_L * (J₂ (2 * R) / R ^ ((n : ℝ) - (m₁ : ℝ))) := by ring
      _ ≤ 1 := (hM_arg₂ R hR_ge_Marg₂).le
  have harg₂_ge :
      c_arg₂ * Δ ^ p_Δ * R ^ (-mu₁ * ((n : ℝ) - 1)) * (J₁ r₁) ^ mu₁ * h₁ (1 / R) ≤ arg₂ := by
    have hquot_ge :
        (σ_L / (K_n * (2 : ℝ) ^ (m₁ - 1))) * Δ ^ ((m₁ : ℝ) - 1) / R ^ ((n : ℝ) - 1) ≤
          σ_L * (r₂ - ρ) ^ m₁ / (r₂ ^ n - ρ ^ n) := by
      have hq := rpow_sub_div_rpow_nat_sub_ge hn hm₁ hR_pos hΔ_pos hr₂n_sub_pos hpow₂_high
      rw [← hdiff₂] at hq
      have hmul := mul_le_mul_of_nonneg_left hq hσ_L_pos.le
      have hlhs : (σ_L / (K_n * (2 : ℝ) ^ (m₁ - 1))) * Δ ^ ((m₁ : ℝ) - 1) / R ^ ((n : ℝ) - 1) =
          σ_L * (1 / (K_n * (2 : ℝ) ^ (m₁ - 1)) * Δ ^ ((m₁ : ℝ) - 1) / R ^ ((n : ℝ) - 1)) := by
        dsimp [K_n]; ring
      rw [← hlhs, ← mul_div_assoc] at hmul
      exact hmul
    have hΔ_combine : Δ ^ ((m₁ : ℝ) - 1) * Δ ^ (1 + ((m₂ : ℝ) - 1) * mu₁) = Δ ^ p_Δ := by
      rw [← Real.rpow_add hΔ_pos]; congr 1; dsimp [p_Δ]; ring
    have hR_combine : (R ^ ((n : ℝ) - 1))⁻¹ * R ^ ((1 - mu₁) * ((n : ℝ) - 1)) =
        R ^ (-mu₁ * ((n : ℝ) - 1)) := by
      rw [← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]; congr 1; ring
    calc
      c_arg₂ * Δ ^ p_Δ * R ^ (-mu₁ * ((n : ℝ) - 1)) * (J₁ r₁) ^ mu₁ * h₁ (1 / R)
        = ((σ_L / (K_n * (2 : ℝ) ^ (m₁ - 1))) * Δ ^ ((m₁ : ℝ) - 1) / R ^ ((n : ℝ) - 1)) *
            (c_J₂ * Δ ^ (1 + ((m₂ : ℝ) - 1) * mu₁) * R ^ ((1 - mu₁) * ((n : ℝ) - 1)) *
              (J₁ r₁) ^ mu₁ * h₁ (1 / R)) := by
          dsimp [c_arg₂]; rw [div_eq_mul_inv, ← hΔ_combine, ← hR_combine]; ring
      _ ≤ (σ_L * (r₂ - ρ) ^ m₁ / (r₂ ^ n - ρ ^ n)) * J₂ ρ :=
          mul_le_mul hquot_ge hJ₂_ρ_low (by positivity) (by positivity)
      _ = arg₂ := rfl
  have hh₁_rpow : C_h * R ^ (-σ_h) ≤ h₁ (1 / R) := by
    have hlog_ge_one : 1 ≤ Real.log R := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_ge_e
    have hpow_le : R ^ (-σ_h) ≤ (Real.log R) ^ (-σ_h) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlog_ge_one)
        (by linarith [Real.log_le_sub_one_of_pos hR_pos]) (neg_nonpos.mpr hσ_h_pos.le)
    exact (mul_le_mul_of_nonneg_left hpow_le hC_h_pos.le).trans (h33_h R hR_ge_e)
  have harg₂_ge_A₂ : A₂ * R ^ (-α₂) ≤ arg₂ := by
    have hΔ_pow : R ^ (ε * p_Δ) * (J₁ r₁) ^ (-ε * p_Δ) ≤ Δ ^ p_Δ := by
      have h1 := Real.rpow_le_rpow (by positivity) hΔ_ge (zero_le_one.trans hp_Δ_ge_one)
      rwa [Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) (Real.rpow_nonneg hJ₁_r₁_pos.le _),
        ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hJ₁_r₁_pos.le] at h1
    have hJ₁_pow : (J₁ R₁) ^ (mu₁ - ε * p_Δ) ≤ (J₁ r₁) ^ (-ε * p_Δ) * (J₁ r₁) ^ mu₁ := by
      have h1 : (J₁ r₁) ^ (-ε * p_Δ) * (J₁ r₁) ^ mu₁ = (J₁ r₁) ^ (mu₁ - ε * p_Δ) := by
        rw [← Real.rpow_add hJ₁_r₁_pos]; congr 1; ring
      rw [h1]
      exact Real.rpow_le_rpow hJ₁_R₁_pos.le (hJ₁_R_ge.trans hJ₁_r₁_ge) hmu₁_sub_pos.le
    have hR_pow : R ^ (ε * p_Δ) * R ^ (-mu₁ * ((n : ℝ) - 1)) * R ^ (-σ_h) = R ^ (-α₂) := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; dsimp [α₂]; ring
    calc
      A₂ * R ^ (-α₂)
        = c_arg₂ * (R ^ (ε * p_Δ) * R ^ (-mu₁ * ((n : ℝ) - 1)) * R ^ (-σ_h)) *
            (J₁ R₁) ^ (mu₁ - ε * p_Δ) * C_h := by dsimp [A₂]; rw [← hR_pow]; ring
      _ ≤ c_arg₂ * (R ^ (ε * p_Δ) * R ^ (-mu₁ * ((n : ℝ) - 1)) * R ^ (-σ_h)) *
            ((J₁ r₁) ^ (-ε * p_Δ) * (J₁ r₁) ^ mu₁) * C_h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ₁_pow (by positivity))
            hC_h_pos.le
      _ = c_arg₂ * (R ^ (ε * p_Δ) * (J₁ r₁) ^ (-ε * p_Δ)) *
            R ^ (-mu₁ * ((n : ℝ) - 1)) * (J₁ r₁) ^ mu₁ * (C_h * R ^ (-σ_h)) := by ring
      _ ≤ c_arg₂ * Δ ^ p_Δ * R ^ (-mu₁ * ((n : ℝ) - 1)) * (J₁ r₁) ^ mu₁ * h₁ (1 / R) := by
          refine mul_le_mul ?_ hh₁_rpow (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ₁_r₁_pos.le _)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR_pos.le _)
          exact mul_le_mul_of_nonneg_left hΔ_pow hc_arg₂_pos.le
      _ ≤ arg₂ := harg₂_ge
  have h₂_low : c_h₂ * h₂ (1 / R) ≤ h₂ arg₂ :=
    (hM_h₂ R hR_ge_Mh₂).trans (hh₂_mono
      ⟨lt_min zero_lt_one (mul_pos hA₂_pos (Real.rpow_pos_of_pos hR_pos _)), min_le_left _ _⟩
      ⟨harg₂_pos, harg₂_le_one⟩ (min_le_of_right_le harg₂_ge_A₂))
  have h36l := h36_left ρ r₂ hρ_pos hρ_lt_r₂
  have hJ₁_mono := hJ₁_mono_fn hr₁_pos.le hr₁_lt_ρ.le
  have harg₂_pow := Real.rpow_le_rpow (by positivity) harg₂_ge (zero_le_one.trans hmu₂)
  have hpow_expand :
      (c_arg₂ * Δ ^ p_Δ * R ^ (-mu₁ * ((n : ℝ) - 1)) * (J₁ r₁) ^ mu₁ * h₁ (1 / R)) ^ mu₂ =
      c_arg₂ ^ mu₂ * Δ ^ (p_Δ * mu₂) * R ^ ((-mu₁ * ((n : ℝ) - 1)) * mu₂) *
        (J₁ r₁) ^ (mu₁ * mu₂) * (h₁ (1 / R)) ^ mu₂ := by
    rw [Real.mul_rpow (by positivity) hh₁_1R_pos.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hJ₁_r₁_pos.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
      Real.mul_rpow hc_arg₂_pos.le (Real.rpow_nonneg hΔ_pos.le _),
      ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hJ₁_r₁_pos.le]
  have hΔ_final : Δ * Δ ^ (p_Δ * mu₂) =
      Δ ^ (1 + (m₁ : ℝ) * mu₂ + ((m₂ : ℝ) - 1) * (mu₁ * mu₂)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one Δ]
    rw [← Real.rpow_add hΔ_pos]; congr 1; dsimp [p_Δ]; ring
  have hR_final : R ^ (n - 1) * R ^ ((-mu₁ * ((n : ℝ) - 1)) * mu₂) =
      R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) := by
    rw [← Real.rpow_natCast R (n - 1), ← Real.rpow_add hR_pos, Nat.cast_sub hn, Nat.cast_one]
    congr 1; ring
  calc
    C_step * Δ ^ (1 + (m₁ : ℝ) * mu₂ + ((m₂ : ℝ) - 1) * (mu₁ * mu₂)) *
        R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
        (J₁ r₁) ^ (mu₁ * mu₂)
      = C_L * ((Δ / 2) * R ^ (n - 1)) *
          (c_arg₂ ^ mu₂ * Δ ^ (p_Δ * mu₂) * R ^ ((-mu₁ * ((n : ℝ) - 1)) * mu₂) *
            (J₁ r₁) ^ (mu₁ * mu₂) * (h₁ (1 / R)) ^ mu₂) *
          (c_h₂ * h₂ (1 / R)) := by
        dsimp [C_step]; rw [← hΔ_final, ← hR_final]; ring
    _ ≤ C_L * (r₂ ^ n - ρ ^ n) * (arg₂ ^ mu₂ * h₂ arg₂) := by
        rw [← hpow_expand, ← mul_assoc (C_L * (r₂ ^ n - ρ ^ n)) (arg₂ ^ mu₂)]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow₂_low hC_L_pos.le)
            harg₂_pow (by positivity) (by positivity))
          h₂_low (mul_nonneg hc_h₂_pos.le hh₂_1R_pos.le) (by positivity)
    _ ≤ C_L * (r₂ ^ n - ρ ^ n) * f₂ arg₂ :=
        mul_le_mul_of_nonneg_left (hf₂_small arg₂ ⟨harg₂_pos, harg₂_le_one⟩) (by positivity)
    _ ≤ J₁ r₂ - J₁ ρ := h36l
    _ ≤ J₁ r₂ - J₁ r₁ := by linarith

/-- Shared dyadic step lower bound `(3.29)` (`PL3.7.8`) and `Ξ₁`-interval length estimate
for all `1 ≤ mu₁` and `1 ≤ mu₂`. -/
theorem dyadic_step_small_scale_bound {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
    let ε : ℝ := 1 / (2 * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1))
    0 < ε ∧ ε < 1 ∧
    ∃ C_step > 0, ∃ R_base : ℝ, Real.exp 1 ≤ R_base ∧ ∀ R ≥ R_base,
      0 < J₁ R ∧
      (∀ r₁ r₂ : ℝ, R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R → R ^ ε * (J₁ r₁) ^ (-ε) ≤ r₂ - r₁ →
        C_step * (r₂ - r₁) ^ (1 + (m₁ : ℝ) * mu₂ + ((m₂ : ℝ) - 1) * (mu₁ * mu₂)) *
          R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
          (J₁ r₁) ^ (mu₁ * mu₂) ≤ J₁ r₂ - J₁ r₁) ∧
      (∀ (l : ℕ) (r : ℕ → ℝ),
        1 ≤ l → r 0 = R → r l = 2 * R →
        (∀ i ≤ l - 1, J₁ (r i) = (2 : ℝ) ^ i * J₁ R) →
        ∑ i ∈ (Finset.range l).filter (fun i ↦ r (i + 1) - r i < R ^ ε * (J₁ (r i)) ^ (-ε)),
          (r (i + 1) - r i) < R / 2) := by
  obtain ⟨R_pos₀, _, hpos_nontriv⟩ :=
    exists_pos_threshold_of_nontrivial hab hf₁ hf₂ hb hsol hnontriv
  obtain ⟨C_L, hC_L_pos, σ_L, hσ_L_pos, h36_left⟩ := lemma_3_6_left hn hm₁ hab hf₁ hf₂ hsol
  obtain ⟨C_R, hC_R_pos, σ_R, hσ_R_pos, h36_right⟩ := lemma_3_6_right hn hm₂ hab hf₁ hf₂ hsol
  obtain ⟨C_h, hC_h_pos, σ_h, hσ_h_pos, h33_h⟩ := lemma_3_3_h hb
  have ⟨_, _, hf₁u₂_loc, hf₂u₁_loc, _, _⟩ := hsol
  exact dyadic_two_step_core hn hm₁ hm₂ hb
    (fun hs₁ hs₁₂ ↦ ballNonlinIntegral_le_of_le hf₂ hf₂u₁_loc hs₁ hs₁₂)
    (fun hs₁ hs₁₂ ↦ ballNonlinIntegral_le_of_le hf₁ hf₁u₂_loc hs₁ hs₁₂)
    (ballNonlinIntegral_nonneg hf₁ u₂)
    (tendsto_J1_div_rpow hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint)
    (tendsto_J2_div_rpow hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint)
    (fun R hR ↦ ⟨(hpos_nontriv R hR).2.2.1, (hpos_nontriv R hR).2.2.2⟩)
    hC_L_pos hσ_L_pos h36_left hC_R_pos hσ_R_pos h36_right hC_h_pos hσ_h_pos
    (fun ζ hζ ↦ (h33_h ζ hζ).1)

end DyadicSmallScaleStep

end Papers.arxiv_2507_10495

end
