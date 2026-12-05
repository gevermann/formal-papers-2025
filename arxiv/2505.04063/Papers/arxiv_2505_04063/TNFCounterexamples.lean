module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.TNFScalarOrbit

/-!
# Case-1 Counterexamples for Lemma 1 (`arXiv:2505.04063v1`, §3.3 & §C.1)

This module establishes the explicit `1 × 1 × 1` counterexamples for Lemma 1 (`lemma1P`, eq. (17)):

* `lemma_1_counterexample_at_zero`: eq. (17) fails at `k = 0` even with the sharp repaired
  coefficient `8 * M^2 / δ^6` for arbitrarily large `μ₁, μ₂`.
* `lemma_1_counterexample_four_coeff`: the manuscript's eq. (17) coefficient `4 * M^2 / δ^6` fails
  even at `k = 1` for arbitrarily large `μ₁, μ₂`.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

/-- Case-1 counterexample 1: eq. (17) fails at `k = 0` even with the sharp coefficient
`8 * M² / δ⁶` (and hence with the paper's `4 * M² / δ⁶`) for arbitrarily large `μ₁, μ₂`. -/
theorem lemma_1_counterexample_at_zero :
    ∀ μ₀ : ℝ, ∃ (μ₁ μ₂ : ℝ) (X : Tensor3 1 1 1) (lam : ℝ) (C : ℕ → TNFState 1 1 1)
      (M δ : ℝ), μ₀ ≤ μ₁ ∧ μ₀ ≤ μ₂ ∧ 0 < lam ∧ 0 < δ ∧
        IsTNFADMMSeq X lam μ₁ μ₂ C ∧
        (∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M) ∧
        (∀ k : ℕ, δ ≤ ‖C k 1‖) ∧
        (2 * (min 1 1 : ℝ) / δ ^ 4) * ‖C 1 0 - C 0 0‖ ^ 2 +
          (8 * M ^ 2 / δ ^ 6) * ‖C 1 1 - C 0 1‖ ^ 2 < ‖C 1 3 - C 0 3‖ ^ 2 := by
  intro μ₀; set μ₁ := max μ₀ 1000
  have hμ₁ : 1000 ≤ μ₁ := le_max_right _ _
  have h1m : 1 / μ₁ ≤ 1 / 1000 :=
    cdiv_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1000) hμ₁
  refine ⟨μ₁, 3 * μ₁, scalarTensor 1, 10, ceStateSeq μ₁, 1 + 1 / μ₁, 1 - 1 / μ₁,
    le_max_left _ _, by linarith [le_max_left μ₀ 1000], by norm_num, by linarith,
    ceStateSeq_isTNFADMMSeq hμ₁, (ceStateSeq_A1_A2 hμ₁).1, (ceStateSeq_A1_A2 hμ₁).2, ?_⟩
  have hs0 := ceStep_step0 hμ₁
  rcases h_eq : ceScalarSeq μ₁ 1 with ⟨l₁, h₁, e₁, y₁, z₁⟩
  rw [h_eq] at hs0; rcases hs0 with ⟨hl₁, hh₁_l, hh₁_u, _, hy₁_l, hy₁_u, _⟩
  rw [show ceStateSeq μ₁ 0 =
      mkTNFStateVec (scalarVec 1) (scalarVec 1) (scalarVec 0) (scalarVec 0) (scalarVec 0) by
      rw [ceStateSeq_def, ceScalarSeq_zero],
    show ceStateSeq μ₁ 1 =
      mkTNFStateVec (scalarVec l₁) (scalarVec h₁) (scalarVec e₁) (scalarVec y₁) (scalarVec z₁) by
      rw [ceStateSeq_def, h_eq]]
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_3, scalarVec_sub, norm_scalarVec]
  have hl_diff : |l₁ - 1| ≤ 1 / 4000 := by
    rw [hl₁, show 1 - 1 / (4 * μ₁) - 1 =
      -(1 / (4 * μ₁)) by ring, abs_neg, abs_of_pos (by positivity)]
    exact cdiv_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 4000) (by linarith)
  have hh_diff : |h₁ - 1| ≤ 1 / 1000 := by
    rw [abs_le]
    have h34 : 3 / (4 * μ₁) ≤ 3 / 4000 :=
      cdiv_le (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 4000) (by linarith)
    have h34_nn : (0 : ℝ) ≤ 3 / (4 * μ₁) := by positivity
    have h16 : 16 / μ₁ ^ 2 ≤ 16 / (1000 : ℝ) ^ 2 :=
      cdiv2_le (by norm_num : (0 : ℝ) ≤ 16) (by norm_num : (0 : ℝ) < 1000) hμ₁
    have h10 : 10 / μ₁ ^ 2 ≤ 10 / (1000 : ℝ) ^ 2 :=
      cdiv2_le (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) < 1000) hμ₁
    constructor <;> linarith
  have hy_diff : 99 / 100 ≤ |y₁ - 0| := by
    rw [sub_zero]
    have h74 : 7 / (4 * μ₁) ≤ 7 / 4000 :=
      cdiv_le (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (0 : ℝ) < 4000) (by linarith)
    have h115 : 115 / μ₁ ^ 2 ≤ 115 / (1000 : ℝ) ^ 2 :=
      cdiv2_le (by norm_num : (0 : ℝ) ≤ 115) (by norm_num : (0 : ℝ) < 1000) hμ₁
    exact (by linarith : (99 / 100 : ℝ) ≤ -y₁).trans (neg_le_abs y₁)
  have hl_sq : |l₁ - 1| ^ 2 ≤ (1 / 4000) ^ 2 := by nlinarith [abs_nonneg (l₁ - 1)]
  have hh_sq : |h₁ - 1| ^ 2 ≤ (1 / 1000) ^ 2 := by nlinarith [abs_nonneg (h₁ - 1)]
  have hy_sq : (99 / 100) ^ 2 ≤ |y₁ - 0| ^ 2 := by nlinarith
  have hd4 : (999 / 1000 : ℝ) ^ 4 ≤ (1 - 1 / μ₁) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hd6 : (999 / 1000 : ℝ) ^ 6 ≤ (1 - 1 / μ₁) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have ht1 : (2 * (min 1 1 : ℝ) / (1 - 1 / μ₁) ^ 4) * |l₁ - 1| ^ 2 ≤
      (2 / (999 / 1000 : ℝ) ^ 4) * (1 / 4000) ^ 2 := by
    rw [min_self, mul_one]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd4)
      hl_sq (sq_nonneg _) (by positivity)
  have hnum8 : 8 * (1 + 1 / μ₁) ^ 2 ≤ 8 * (1001 / 1000 : ℝ) ^ 2 := by
    have h1 : (1 + 1 / μ₁) ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have ht2 : (8 * (1 + 1 / μ₁) ^ 2 / (1 - 1 / μ₁) ^ 6) * |h₁ - 1| ^ 2 ≤
      (8 * (1001 / 1000 : ℝ) ^ 2 / (999 / 1000 : ℝ) ^ 6) * (1 / 1000) ^ 2 :=
    mul_le_mul (div_le_div₀ (by positivity) hnum8 (by positivity) hd6)
      hh_sq (sq_nonneg _) (by positivity)
  have hnum_lt : (2 / (999 / 1000 : ℝ) ^ 4) * (1 / 4000) ^ 2 +
      (8 * (1001 / 1000 : ℝ) ^ 2 / (999 / 1000 : ℝ) ^ 6) * (1 / 1000) ^ 2 <
      (99 / 100 : ℝ) ^ 2 := by norm_num
  linarith

private lemma ceStep_step1_l2 {μ₁ h₁ e₁ y₁ z₁ : ℝ} (hμ₁ : 10000 ≤ μ₁)
    (hh₁_l : 3 / (4 * μ₁) - 16 / μ₁ ^ 2 ≤ h₁ - 1)
    (hh₁_u : h₁ - 1 ≤ 3 / (4 * μ₁) + 10 / μ₁ ^ 2)
    (he₁_eq : e₁ = 0)
    (hy₁_l : 7 / (4 * μ₁) - 115 / μ₁ ^ 2 ≤ y₁ + 1)
    (hy₁_u : y₁ + 1 ≤ 7 / (4 * μ₁) + 115 / μ₁ ^ 2)
    (hz₁_eq : z₁ = -3 / 4) :
    let μ₂ := 3 * μ₁
    let aL := (μ₁ * h₁ + μ₂ * (1 - e₁) - y₁ - z₁) / (μ₁ + μ₂)
    let τL := ((μ₁ + μ₂) * |h₁|)⁻¹
    let l₂ := Real.softThreshold τL aL
    1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2 ≤ l₂ ∧ l₂ ≤ 1 + 3 / (8 * μ₁) + 3 / μ₁ ^ 2 := by
  intro μ₂ aL τL l₂
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁]
  have h16m : 16 / μ₁ ^ 2 ≤ 16 / (10000 : ℝ) ^ 2 :=
    cdiv2_le (by norm_num : (0 : ℝ) ≤ 16) (by norm_num : (0 : ℝ) < 10000) hμ₁
  have h10m : 10 / μ₁ ^ 2 ≤ 10 / (10000 : ℝ) ^ 2 :=
    cdiv2_le (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) < 10000) hμ₁
  have h34m : 3 / (4 * μ₁) ≤ 3 / 40000 :=
    cdiv_le (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 40000) (by linarith only [hμ₁])
  have h34_nn : (0 : ℝ) ≤ 3 / (4 * μ₁) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
  have hh₁_pos : 99 / 100 ≤ h₁ := by linarith only [hh₁_l, h16m, h34_nn]
  have hh₁_le2 : h₁ ≤ 101 / 100 := by linarith only [hh₁_u, h10m, h34m]
  have hh₁_ne : h₁ ≠ 0 := by linarith only [hh₁_pos]
  have hτL_eq : τL = 1 / (4 * μ₁ * h₁) := by
    dsimp [τL, μ₂]; rw [abs_of_pos (by linarith only [hh₁_pos] : 0 < h₁), one_div]; ring
  have haL_sub : aL - τL - 1 = (μ₁ * (h₁ - 1) - (y₁ + 1) - z₁ + (1 - h₁⁻¹)) / (4 * μ₁) := by
    rw [hτL_eq]; dsimp [aL, μ₂]; rw [he₁_eq]; field_simp [hμ₁_pos.ne', hh₁_ne]; ring
  have hh₁_inv_err : 0 ≤ 1 - h₁⁻¹ ∧ 1 - h₁⁻¹ ≤ 1 / μ₁ := by
    rw [show 1 - h₁⁻¹ = (h₁ - 1) / h₁ by field_simp [hh₁_ne]]
    have hh₁_m1_nn : 0 ≤ h₁ - 1 := by
      have h16_le : 16 / μ₁ ^ 2 ≤ 1 / (4 * μ₁) := by
        rw [show 16 / μ₁ ^ 2 = (64 / μ₁) / (4 * μ₁) by ring]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
          (mul_nonneg (by norm_num) hμ₁_pos.le)
      have h1_3 : 1 / (4 * μ₁) ≤ 3 / (4 * μ₁) :=
        div_le_div_of_nonneg_right (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
      linarith only [hh₁_l, h16_le, h1_3]
    have hh₁_m1_le : h₁ - 1 ≤ 9 / (10 * μ₁) := by
      have h1 : 10 / μ₁ ^ 2 ≤ 1 / (10 * μ₁) := by
        rw [show 10 / μ₁ ^ 2 = (100 / μ₁) / (10 * μ₁) by ring]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
          (mul_nonneg (by norm_num) hμ₁_pos.le)
      have h2 : 3 / (4 * μ₁) + 1 / (10 * μ₁) ≤ 9 / (10 * μ₁) := by
        rw [show 3 / (4 * μ₁) + 1 / (10 * μ₁) = (17 / 2) / (10 * μ₁) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
      linarith only [hh₁_u, h1, h2]
    refine ⟨div_nonneg hh₁_m1_nn (by linarith only [hh₁_pos]), ?_⟩
    rw [div_le_iff₀ (by linarith only [hh₁_pos] : 0 < h₁)]
    have h99 : 9 / (10 * μ₁) ≤ (1 / μ₁) * (99 / 100) := by
      rw [show (1 / μ₁) * (99 / 100 : ℝ) = (99 / 10) / (10 * μ₁) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
    have hmul : (1 / μ₁) * (99 / 100) ≤ (1 / μ₁) * h₁ :=
      mul_le_mul_of_nonneg_left hh₁_pos (div_nonneg zero_le_one hμ₁_pos.le)
    linarith only [hh₁_m1_le, h99, hmul]
  have hnum_low : 3 / 2 - 20 / μ₁ ≤ μ₁ * (h₁ - 1) - (y₁ + 1) - z₁ + (1 - h₁⁻¹) := by
    have hmh : 3 / 4 - 16 / μ₁ ≤ μ₁ * (h₁ - 1) := by
      have := mul_le_mul_of_nonneg_left hh₁_l hμ₁_pos.le
      rw [show μ₁ * (3 / (4 * μ₁) - 16 / μ₁ ^ 2) =
        3 / 4 - 16 / μ₁ by field_simp [hμ₁_pos.ne']] at this
      exact this
    have h115 : 115 / μ₁ ^ 2 ≤ 1 / μ₁ := by
      rw [show 115 / μ₁ ^ 2 = (115 / μ₁) / μ₁ by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
        hμ₁_pos.le
    have h74 : 7 / (4 * μ₁) ≤ 3 / μ₁ := by
      rw [show 7 / (4 * μ₁) = (7 / 4) / μ₁ by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
    have h20_id : (16 / μ₁ + 1 / μ₁ + 3 / μ₁ : ℝ) = 20 / μ₁ := by ring
    have h32_id : (3 / 4 - (-3 / 4 : ℝ)) = 3 / 2 := by ring
    linarith only [hmh, hy₁_u, h115, h74, hz₁_eq, hh₁_inv_err.1, h20_id, h32_id]
  have hnum_up : μ₁ * (h₁ - 1) - (y₁ + 1) - z₁ + (1 - h₁⁻¹) ≤ 3 / 2 + 12 / μ₁ := by
    have hmh : μ₁ * (h₁ - 1) ≤ 3 / 4 + 10 / μ₁ := by
      have := mul_le_mul_of_nonneg_left hh₁_u hμ₁_pos.le
      rw [show μ₁ * (3 / (4 * μ₁) + 10 / μ₁ ^ 2) =
        3 / 4 + 10 / μ₁ by field_simp [hμ₁_pos.ne']] at this
      exact this
    have h115 : 115 / μ₁ ^ 2 ≤ 7 / (4 * μ₁) := by
      rw [show 115 / μ₁ ^ 2 = (460 / μ₁) / (4 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
        (mul_nonneg (by norm_num) hμ₁_pos.le)
    have h11_12 : (10 / μ₁ + 1 / μ₁ : ℝ) ≤ 12 / μ₁ := by
      rw [show (10 / μ₁ + 1 / μ₁ : ℝ) = 11 / μ₁ by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
    have h32_id : (3 / 4 - (-3 / 4 : ℝ)) = 3 / 2 := by ring
    linarith only [hmh, hy₁_l, h115, h11_12, hz₁_eq, hh₁_inv_err.2, h32_id]
  have h4mu_nn : (0 : ℝ) ≤ 4 * μ₁ := mul_nonneg (by norm_num) hμ₁_pos.le
  have hl₂_eq : l₂ = aL - τL := by
    dsimp [l₂]
    refine Real.softThreshold_of_ge (by dsimp [τL]; positivity) ?_
    have h1 := div_le_div_of_nonneg_right hnum_low h4mu_nn
    have h20 : 20 / μ₁ ≤ 20 / 10000 :=
      cdiv_le (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (0 : ℝ) < 10000) hμ₁
    have h32_nn : 0 ≤ 3 / 2 - 20 / μ₁ := by linarith only [h20]
    have hdiv_nn : 0 ≤ (3 / 2 - 20 / μ₁) / (4 * μ₁) := div_nonneg h32_nn h4mu_nn
    have hτ : τL ≤ 1 / 4 := by
      rw [hτL_eq, div_le_iff₀
        (mul_pos (mul_pos (by norm_num) hμ₁_pos) (by linarith only [hh₁_pos]))]
      nlinarith only [hμ₁, hh₁_pos]
    linarith only [haL_sub, h1, hdiv_nn, hτ]
  have hl₂_low : 1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2 ≤ l₂ := by
    have h1 := div_le_div_of_nonneg_right hnum_low h4mu_nn
    rw [← haL_sub, ← hl₂_eq] at h1
    linarith only [h1, show (3 / 2 - 20 / μ₁) / (4 * μ₁) = 3 / (8 * μ₁) - 5 / μ₁ ^ 2 by ring]
  have hl₂_up : l₂ ≤ 1 + 3 / (8 * μ₁) + 3 / μ₁ ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hnum_up h4mu_nn
    rw [← haL_sub, ← hl₂_eq] at h1
    linarith only [h1, show (3 / 2 + 12 / μ₁) / (4 * μ₁) = 3 / (8 * μ₁) + 3 / μ₁ ^ 2 by ring]
  exact ⟨hl₂_low, hl₂_up⟩

private lemma ceStep_step1_h2 {μ₁ l₂ y₁ : ℝ} (hμ₁ : 10000 ≤ μ₁)
    (hl₂_low : 1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2 ≤ l₂)
    (hl₂_up : l₂ ≤ 1 + 3 / (8 * μ₁) + 3 / μ₁ ^ 2)
    (hy₁_l : 7 / (4 * μ₁) - 115 / μ₁ ^ 2 ≤ y₁ + 1)
    (hy₁_u : y₁ + 1 ≤ 7 / (4 * μ₁) + 115 / μ₁ ^ 2) :
    let kH := l₂ + y₁ / μ₁
    let h₂ := cardanoScale (|l₂| / (μ₁ * |kH| ^ 3)) * kH
    0 < kH ∧ 1 + 3 / (8 * μ₁) - 26 / μ₁ ^ 2 ≤ h₂ ∧ h₂ ≤ 1 + 3 / (8 * μ₁) + 15 / μ₁ ^ 2 := by
  intro kH h₂
  have h1000 : 1000 ≤ μ₁ := by linarith only [hμ₁]
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁]
  have hkH_low : 1 - 5 / (8 * μ₁) - 8 / μ₁ ^ 2 ≤ kH := by
    have hy_div : -1 / μ₁ + 7 / (4 * μ₁ ^ 2) - 115 / μ₁ ^ 3 ≤ y₁ / μ₁ := by
      rw [le_div_iff₀ hμ₁_pos, show (-1 / μ₁ + 7 / (4 * μ₁ ^ 2) - 115 / μ₁ ^ 3) * μ₁ =
        -1 + 7 / (4 * μ₁) - 115 / μ₁ ^ 2 by field_simp [hμ₁_pos.ne']]
      linarith only [hy₁_l]
    have h115 : 115 / μ₁ ^ 3 ≤ 3 / μ₁ ^ 2 := by
      rw [show 115 / μ₁ ^ 3 = (115 / μ₁) / μ₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
        (sq_nonneg μ₁)
    have h_alg : 1 - 5 / (8 * μ₁) - 8 / μ₁ ^ 2 ≤
        (1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2) + (-1 / μ₁ + 7 / (4 * μ₁ ^ 2) - 3 / μ₁ ^ 2) := by
      rw [← sub_nonneg,
        show (1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2) + (-1 / μ₁ + 7 / (4 * μ₁ ^ 2) - 3 / μ₁ ^ 2) -
          (1 - 5 / (8 * μ₁) - 8 / μ₁ ^ 2) = 7 / (4 * μ₁ ^ 2) by ring]
      exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg μ₁))
    dsimp [kH]; linarith only [hl₂_low, hy_div, h115, h_alg]
  have hkH_up : kH ≤ 1 - 5 / (8 * μ₁) + 5 / μ₁ ^ 2 := by
    have hy_div : y₁ / μ₁ ≤ -1 / μ₁ + 7 / (4 * μ₁ ^ 2) + 115 / μ₁ ^ 3 := by
      rw [div_le_iff₀ hμ₁_pos, show (-1 / μ₁ + 7 / (4 * μ₁ ^ 2) + 115 / μ₁ ^ 3) * μ₁ =
        -1 + 7 / (4 * μ₁) + 115 / μ₁ ^ 2 by field_simp [hμ₁_pos.ne']]
      linarith only [hy₁_u]
    have h115 : 115 / μ₁ ^ 3 ≤ 1 / (4 * μ₁ ^ 2) := by
      rw [show 115 / μ₁ ^ 3 = (460 / μ₁) / (4 * μ₁ ^ 2) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
        (mul_nonneg (by norm_num) (sq_nonneg μ₁))
    have h_alg : (1 + 3 / (8 * μ₁) + 3 / μ₁ ^ 2) + (-1 / μ₁ + 7 / (4 * μ₁ ^ 2) + 1 / (4 * μ₁ ^ 2)) =
        1 - 5 / (8 * μ₁) + 5 / μ₁ ^ 2 := by ring
    dsimp [kH]; linarith only [hl₂_up, hy_div, h115, h_alg]
  set s := cardanoScale (|l₂| / (μ₁ * |kH| ^ 3))
  have h5m2 : 5 / μ₁ ^ 2 ≤ 1 / μ₁ := by
    rw [show 5 / μ₁ ^ 2 = (5 / μ₁) / μ₁ by ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁])) hμ₁_pos.le
  have h8m2 : 8 / μ₁ ^ 2 ≤ 1 / μ₁ := by
    rw [show 8 / μ₁ ^ 2 = (8 / μ₁) / μ₁ by ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁])) hμ₁_pos.le
  have h3m2 : 3 / μ₁ ^ 2 ≤ 1 / μ₁ := by
    rw [show 3 / μ₁ ^ 2 = (3 / μ₁) / μ₁ by ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁])) hμ₁_pos.le
  have h38_le : 3 / (8 * μ₁) ≤ 1 / μ₁ := by
    rw [show 3 / (8 * μ₁) = (3 / 8) / μ₁ by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
  have h58_le : 5 / (8 * μ₁) ≤ 1 / μ₁ := by
    rw [show 5 / (8 * μ₁) = (5 / 8) / μ₁ by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
  have h12m : 1 / μ₁ ≤ 2 / μ₁ := div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
  have h2m_id : (1 / μ₁ + 1 / μ₁ : ℝ) = 2 / μ₁ := by ring
  have hpos38 : 1 - 5 / μ₁ ^ 2 ≤ 1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2 := by
    have h38 : (0 : ℝ) ≤ 3 / (8 * μ₁) :=
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
    linarith only [h38]
  have hneg58 : 1 - 5 / (8 * μ₁) + 5 / μ₁ ^ 2 ≤ 1 + 5 / μ₁ ^ 2 := by
    have h58 : (0 : ℝ) ≤ 5 / (8 * μ₁) :=
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
    linarith only [h58]
  have hs := cardanoScale_inv_cube_bounds h1000 (l := l₂) (kH := kH)
    (by linarith only [hl₂_low, hpos38, h5m2, h12m])
    (by linarith only [hl₂_up, h38_le, h3m2, h2m_id])
    (by linarith only [hkH_low, h58_le, h8m2, h12m, h2m_id])
    (by linarith only [hkH_up, hneg58, h5m2, h12m])
  change 1 / μ₁ - 15 / μ₁ ^ 2 ≤ s - 1 ∧ s - 1 ≤ 1 / μ₁ + 10 / μ₁ ^ 2 at hs
  have hkH_err_low : 1 - 2 / μ₁ ≤ kH := by linarith only [hkH_low, h58_le, h8m2, h2m_id]
  have hkH_err_up : kH ≤ 1 := by
    have : 5 / μ₁ ^ 2 ≤ 5 / (8 * μ₁) := by
      rw [show 5 / μ₁ ^ 2 = (40 / μ₁) / (8 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
        (mul_nonneg (by norm_num) hμ₁_pos.le)
    linarith only [hkH_up, this]
  have h2m_le : 2 / μ₁ ≤ 2 / 10000 :=
    cdiv_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 10000) hμ₁
  have h15m_le : 15 / μ₁ ^ 2 ≤ 1 / μ₁ := by
    rw [show 15 / μ₁ ^ 2 = (15 / μ₁) / μ₁ by ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁])) hμ₁_pos.le
  have hkH_pos : 0 < kH := by linarith only [hkH_err_low, h2m_le]
  have hh₂_low : 1 + 3 / (8 * μ₁) - 26 / μ₁ ^ 2 ≤ h₂ := by
    have h1 := mul_le_mul hs.1 hkH_err_low
      (by linarith only [hkH_err_low, h2m_le]) (by linarith only [hs.1, h15m_le])
    have h25_26 : (17 / μ₁ ^ 2 + 8 / μ₁ ^ 2 : ℝ) ≤ 26 / μ₁ ^ 2 := by
      rw [show (17 / μ₁ ^ 2 + 8 / μ₁ ^ 2 : ℝ) = 25 / μ₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    linarith only [h1, hkH_low, h25_26,
      show (1 / μ₁ - 15 / μ₁ ^ 2) * (1 - 2 / μ₁) =
        1 / μ₁ - 17 / μ₁ ^ 2 + 30 / μ₁ ^ 3 by ring,
      div_nonneg (by norm_num : (0 : ℝ) ≤ 30) (pow_nonneg hμ₁_pos.le 3),
      show h₂ - 1 = (s - 1) * kH + (kH - 1) by dsimp [h₂]; ring,
      show 1 / μ₁ - 5 / (8 * μ₁) = 3 / (8 * μ₁) by ring]
  have hh₂_up : h₂ ≤ 1 + 3 / (8 * μ₁) + 15 / μ₁ ^ 2 := by
    have hs_up_nn : 0 ≤ 1 / μ₁ + 10 / μ₁ ^ 2 :=
      add_nonneg (div_nonneg zero_le_one hμ₁_pos.le) (div_nonneg (by norm_num) (sq_nonneg μ₁))
    have h1 := mul_le_mul hs.2 hkH_err_up hkH_pos.le hs_up_nn
    have h10_5 : (10 / μ₁ ^ 2 + 5 / μ₁ ^ 2 : ℝ) = 15 / μ₁ ^ 2 := by ring
    linarith only [h1, hkH_up, h10_5,
      show h₂ - 1 = (s - 1) * kH + (kH - 1) by dsimp [h₂]; ring,
      show 1 / μ₁ - 5 / (8 * μ₁) = 3 / (8 * μ₁) by ring]
  exact ⟨hkH_pos, hh₂_low, hh₂_up⟩

private lemma ceStep_step1 {μ₁ : ℝ} (hμ₁ : 10000 ≤ μ₁) :
    let (l₁, h₁, _, y₁, _) := ceScalarSeq μ₁ 1
    let (l₂, h₂, _, y₂, _) := ceScalarSeq μ₁ 2
    |l₂ - l₁| ≤ 5 / (8 * μ₁) + 20 / μ₁ ^ 2 ∧
    |h₂ - h₁| ≤ 3 / (8 * μ₁) + 60 / μ₁ ^ 2 ∧
    11 / (8 * μ₁) - 350 / μ₁ ^ 2 ≤ |y₂ - y₁| := by
  have h1000 : 1000 ≤ μ₁ := by linarith only [hμ₁]
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁]
  have h1m : 1 / μ₁ ≤ 1 / 10000 :=
    cdiv_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 10000) hμ₁
  have hs0 := ceStep_step0 h1000
  rcases h1_eq : ceScalarSeq μ₁ 1 with ⟨l₁, h₁, e₁, y₁, z₁⟩
  rw [h1_eq] at hs0; rcases hs0 with ⟨hl₁_eq, hh₁_l, hh₁_u, he₁_eq, hy₁_l, hy₁_u, hz₁_eq⟩
  rw [ceScalarSeq_succ, h1_eq]
  have hstep_eq := ceStep_apply μ₁ l₁ h₁ e₁ y₁ z₁
  set μ₂ := 3 * μ₁
  set aL := (μ₁ * h₁ + μ₂ * (1 - e₁) - y₁ - z₁) / (μ₁ + μ₂)
  set τL := ((μ₁ + μ₂) * |h₁|)⁻¹
  set l₂ := Real.softThreshold τL aL
  set kH := l₂ + y₁ / μ₁
  set h₂ := cardanoScale (|l₂| / (μ₁ * |kH| ^ 3)) * kH
  set y₂ := y₁ + μ₁ * (l₂ - h₂)
  rw [hstep_eq]
  change |l₂ - l₁| ≤ 5 / (8 * μ₁) + 20 / μ₁ ^ 2 ∧
    |h₂ - h₁| ≤ 3 / (8 * μ₁) + 60 / μ₁ ^ 2 ∧
    11 / (8 * μ₁) - 350 / μ₁ ^ 2 ≤ |y₂ - y₁|
  obtain ⟨hl₂_low, hl₂_up⟩ :=
    ceStep_step1_l2 hμ₁ hh₁_l hh₁_u he₁_eq hy₁_l hy₁_u hz₁_eq
  obtain ⟨hkH_pos, hh₂_low, hh₂_up⟩ :=
    ceStep_step1_h2 hμ₁ hl₂_low hl₂_up hy₁_l hy₁_u
  change 1 + 3 / (8 * μ₁) - 5 / μ₁ ^ 2 ≤ l₂ at hl₂_low
  change l₂ ≤ 1 + 3 / (8 * μ₁) + 3 / μ₁ ^ 2 at hl₂_up
  change 0 < kH at hkH_pos
  change 1 + 3 / (8 * μ₁) - 26 / μ₁ ^ 2 ≤ h₂ at hh₂_low
  change h₂ ≤ 1 + 3 / (8 * μ₁) + 15 / μ₁ ^ 2 at hh₂_up
  have h5m2 : 5 / μ₁ ^ 2 ≤ 1 / μ₁ := by
    rw [show 5 / μ₁ ^ 2 = (5 / μ₁) / μ₁ by ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁])) hμ₁_pos.le
  have h38_nn : (0 : ℝ) ≤ 3 / (8 * μ₁) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) hμ₁_pos.le)
  have hl₂_nn : 0 ≤ l₂ := by
    have h5one : 5 / μ₁ ^ 2 ≤ 1 := by linarith only [h5m2, h1m]
    linarith only [hl₂_low, h5one, h38_nn]
  have hy₂_eq : y₂ = -l₂ / h₂ ^ 2 :=
    ceStep_y_eq_neg_div hμ₁_pos hl₂_nn rfl hkH_pos
  have hl₂_low' : 1 + (3 / 8) / μ₁ - 5 / μ₁ ^ 2 ≤ l₂ := by
    linarith only [hl₂_low, show (3 / 8 : ℝ) / μ₁ = 3 / (8 * μ₁) by ring]
  have hl₂_up' : l₂ ≤ 1 + (3 / 8) / μ₁ + 5 / μ₁ ^ 2 := by
    have h35 : 3 / μ₁ ^ 2 ≤ 5 / μ₁ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    linarith only [hl₂_up, h35, show (3 / 8 : ℝ) / μ₁ = 3 / (8 * μ₁) by ring]
  have hh₂_low' : 1 + (3 / 8) / μ₁ - 26 / μ₁ ^ 2 ≤ h₂ := by
    linarith only [hh₂_low, show (3 / 8 : ℝ) / μ₁ = 3 / (8 * μ₁) by ring]
  have hh₂_up' : h₂ ≤ 1 + (3 / 8) / μ₁ + 26 / μ₁ ^ 2 := by
    have h1526 : 15 / μ₁ ^ 2 ≤ 26 / μ₁ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    linarith only [hh₂_up, h1526, show (3 / 8 : ℝ) / μ₁ = 3 / (8 * μ₁) by ring]
  have hy₂_bd := ceStep_y_bounds h1000 hy₂_eq (aL := 3 / 8) (bL := 5) (aH := 3 / 8) (bH := 26)
    hl₂_low' hl₂_up' hh₂_low' hh₂_up' (by norm_num) ⟨by norm_num,
      by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    have h1 : 3 / μ₁ ^ 2 ≤ 20 / μ₁ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    have h2 : 5 / μ₁ ^ 2 ≤ 5 / (8 * μ₁) := by
      rw [show 5 / μ₁ ^ 2 = (40 / μ₁) / (8 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith only [hμ₁]))
        (mul_nonneg (by norm_num) hμ₁_pos.le)
    have hneg_id : (-(5 / (8 * μ₁) + 20 / μ₁ ^ 2) : ℝ) = -(5 / (8 * μ₁)) - 20 / μ₁ ^ 2 := by ring
    have hconst_id : 1 + 3 / (8 * μ₁) - (1 - 1 / (4 * μ₁)) = 5 / (8 * μ₁) := by ring
    constructor <;> linarith only [hl₁_eq, hl₂_low, hl₂_up, h1, h2, h38_nn, hneg_id, hconst_id]
  · rw [abs_le]
    have ha : 31 / μ₁ ^ 2 ≤ 60 / μ₁ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    have hb : 36 / μ₁ ^ 2 ≤ 60 / μ₁ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    have hlo_id : (1 + 3 / (8 * μ₁) - 26 / μ₁ ^ 2) - (1 + 3 / (4 * μ₁) + 10 / μ₁ ^ 2) =
        -(3 / (8 * μ₁)) - 36 / μ₁ ^ 2 := by ring
    have hhi_id : (1 + 3 / (8 * μ₁) + 15 / μ₁ ^ 2) - (1 + 3 / (4 * μ₁) - 16 / μ₁ ^ 2) =
        -(3 / (8 * μ₁)) + 31 / μ₁ ^ 2 := by ring
    have hneg_id : (-(3 / (8 * μ₁) + 60 / μ₁ ^ 2) : ℝ) = -(3 / (8 * μ₁)) - 60 / μ₁ ^ 2 := by ring
    constructor <;>
      linarith only [hh₁_l, hh₁_u, hh₂_low, hh₂_up, ha, hb, h38_nn, hlo_id, hhi_id, hneg_id]
  · have h260 : 260 / μ₁ ^ 2 ≤ 350 / μ₁ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    have h1 : ((5 + 2 * 26 + 80 : ℝ) / μ₁ ^ 2 + 115 / μ₁ ^ 2 : ℝ) ≤ 260 / μ₁ ^ 2 := by
      rw [show ((5 + 2 * 26 + 80 : ℝ) / μ₁ ^ 2 + 115 / μ₁ ^ 2 : ℝ) = 252 / μ₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ₁)
    have hconst_id : (2 * (3 / 8 : ℝ) - 3 / 8) / μ₁ - 7 / (4 * μ₁) = -(11 / (8 * μ₁)) := by ring
    have hneg_id : -(11 / (8 * μ₁) - 350 / μ₁ ^ 2) = -(11 / (8 * μ₁)) + 350 / μ₁ ^ 2 := by ring
    exact (by linarith only [hy₁_l, hy₂_bd.2, h260, h1, hconst_id, hneg_id] :
      11 / (8 * μ₁) - 350 / μ₁ ^ 2 ≤ -(y₂ - y₁)).trans (neg_le_abs _)

/-- Case-1 counterexample 2: the paper's eq. (17) coefficient `4 * M² / δ⁶` fails even at
`k = 1` for arbitrarily large `μ₁, μ₂`. -/
theorem lemma_1_counterexample_four_coeff :
    ∀ μ₀ : ℝ, ∃ (μ₁ μ₂ : ℝ) (X : Tensor3 1 1 1) (lam : ℝ) (C : ℕ → TNFState 1 1 1)
      (M δ : ℝ), μ₀ ≤ μ₁ ∧ μ₀ ≤ μ₂ ∧ 0 < lam ∧ 0 < δ ∧
        IsTNFADMMSeq X lam μ₁ μ₂ C ∧
        (∀ k : ℕ, tensorNuclearNorm (ofVec (C k 0)) ≤ M) ∧
        (∀ k : ℕ, δ ≤ ‖C k 1‖) ∧
        (2 * (min 1 1 : ℝ) / δ ^ 4) * ‖C 2 0 - C 1 0‖ ^ 2 +
          (4 * M ^ 2 / δ ^ 6) * ‖C 2 1 - C 1 1‖ ^ 2 < ‖C 2 3 - C 1 3‖ ^ 2 := by
  intro μ₀; set μ₁ := max μ₀ 10000
  have hμ₁ : 10000 ≤ μ₁ := le_max_right _ _
  have h1000 : 1000 ≤ μ₁ := by linarith
  have h1m : 1 / μ₁ ≤ 1 / 10000 :=
    cdiv_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 10000) hμ₁
  refine ⟨μ₁, 3 * μ₁, scalarTensor 1, 10, ceStateSeq μ₁, 1 + 1 / μ₁, 1 - 1 / μ₁,
    le_max_left _ _, by linarith [le_max_left μ₀ 10000], by norm_num, by linarith,
    ceStateSeq_isTNFADMMSeq h1000, (ceStateSeq_A1_A2 h1000).1, (ceStateSeq_A1_A2 h1000).2, ?_⟩
  have hs1 := ceStep_step1 hμ₁
  rcases h1_eq : ceScalarSeq μ₁ 1 with ⟨l₁, h₁, e₁, y₁, z₁⟩
  rcases h2_eq : ceScalarSeq μ₁ 2 with ⟨l₂, h₂, e₂, y₂, z₂⟩
  rw [h1_eq, h2_eq] at hs1; rcases hs1 with ⟨hl_diff, hh_diff, hy_diff⟩
  rw [show ceStateSeq μ₁ 1 =
      mkTNFStateVec (scalarVec l₁) (scalarVec h₁) (scalarVec e₁) (scalarVec y₁) (scalarVec z₁) by
      rw [ceStateSeq_def, h1_eq],
    show ceStateSeq μ₁ 2 =
      mkTNFStateVec (scalarVec l₂) (scalarVec h₂) (scalarVec e₂) (scalarVec y₂) (scalarVec z₂) by
      rw [ceStateSeq_def, h2_eq]]
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_3, scalarVec_sub, norm_scalarVec]
  have hμ₁_pos : 0 < μ₁ := by linarith
  have hl_up : |l₂ - l₁| ≤ 63 / (100 * μ₁) := by
    have h20 : 20 / μ₁ ^ 2 ≤ 5 / (1000 * μ₁) := by
      rw [show 20 / μ₁ ^ 2 = (20000 / μ₁) / (1000 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    linarith only [hl_diff, h20, show 5 / (8 * μ₁) + 5 / (1000 * μ₁) = 63 / (100 * μ₁) by ring]
  have hh_up : |h₂ - h₁| ≤ 39 / (100 * μ₁) := by
    have h60 : 60 / μ₁ ^ 2 ≤ 15 / (1000 * μ₁) := by
      rw [show 60 / μ₁ ^ 2 = (60000 / μ₁) / (1000 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    linarith only [hh_diff, h60, show 3 / (8 * μ₁) + 15 / (1000 * μ₁) = 39 / (100 * μ₁) by ring]
  have hy_low : 134 / (100 * μ₁) ≤ |y₂ - y₁| := by
    have h350 : 350 / μ₁ ^ 2 ≤ 35 / (1000 * μ₁) := by
      rw [show 350 / μ₁ ^ 2 = (350000 / μ₁) / (1000 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    linarith only [hy_diff, h350, show 11 / (8 * μ₁) - 35 / (1000 * μ₁) = 134 / (100 * μ₁) by ring]
  have hl_sq : |l₂ - l₁| ^ 2 ≤ (63 / 100 : ℝ) ^ 2 / μ₁ ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hl_up 2).trans (le_of_eq (by ring))
  have hh_sq : |h₂ - h₁| ^ 2 ≤ (39 / 100 : ℝ) ^ 2 / μ₁ ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hh_up 2).trans (le_of_eq (by ring))
  have hy_sq : (134 / 100 : ℝ) ^ 2 / μ₁ ^ 2 ≤ |y₂ - y₁| ^ 2 :=
    (le_of_eq (by ring)).trans (pow_le_pow_left₀ (by positivity) hy_low 2)
  have hd4 : (9999 / 10000 : ℝ) ^ 4 ≤ (1 - 1 / μ₁) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hd6 : (9999 / 10000 : ℝ) ^ 6 ≤ (1 - 1 / μ₁) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have ht1 : (2 * (min 1 1 : ℝ) / (1 - 1 / μ₁) ^ 4) * |l₂ - l₁| ^ 2 ≤
      (2 / (9999 / 10000 : ℝ) ^ 4) * ((63 / 100 : ℝ) ^ 2 / μ₁ ^ 2) := by
    rw [min_self, mul_one]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd4)
      hl_sq (sq_nonneg _) (by positivity)
  have hnum4 : 4 * (1 + 1 / μ₁) ^ 2 ≤ 4 * (10001 / 10000 : ℝ) ^ 2 := by
    have h1 : (1 + 1 / μ₁) ^ 2 ≤ (10001 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith only [h1]
  have ht2 : (4 * (1 + 1 / μ₁) ^ 2 / (1 - 1 / μ₁) ^ 6) * |h₂ - h₁| ^ 2 ≤
      (4 * (10001 / 10000 : ℝ) ^ 2 / (9999 / 10000 : ℝ) ^ 6) * ((39 / 100 : ℝ) ^ 2 / μ₁ ^ 2) :=
    mul_le_mul (div_le_div₀ (by positivity) hnum4 (by positivity) hd6)
      hh_sq (sq_nonneg _) (by positivity)
  have hnum_lt : (2 / (9999 / 10000 : ℝ) ^ 4) * (63 / 100 : ℝ) ^ 2 +
      (4 * (10001 / 10000 : ℝ) ^ 2 / (9999 / 10000 : ℝ) ^ 6) * (39 / 100 : ℝ) ^ 2 <
      (134 / 100 : ℝ) ^ 2 := by norm_num
  have hdiv_lt := div_lt_div_of_pos_right hnum_lt (by positivity : 0 < μ₁ ^ 2)
  have halg_id : (2 / (9999 / 10000 : ℝ) ^ 4) * ((63 / 100 : ℝ) ^ 2 / μ₁ ^ 2) +
      (4 * (10001 / 10000 : ℝ) ^ 2 / (9999 / 10000 : ℝ) ^ 6) * ((39 / 100 : ℝ) ^ 2 / μ₁ ^ 2) =
    ((2 / (9999 / 10000 : ℝ) ^ 4) * (63 / 100 : ℝ) ^ 2 +
      (4 * (10001 / 10000 : ℝ) ^ 2 / (9999 / 10000 : ℝ) ^ 6) * (39 / 100 : ℝ) ^ 2) / μ₁ ^ 2 := by
    ring
  linarith only [ht1, ht2, hy_sq, hdiv_lt, halg_id]

end Papers.arxiv_2505_04063
