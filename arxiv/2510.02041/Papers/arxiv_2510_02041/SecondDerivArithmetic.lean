module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Arithmetic Case-Split Bounds for Lemma 4.1

This module supplies the real-analytic case-split inequalities used to combine the subinterval
exponential-sum bounds into the global second-derivative van der Corput bound (`lemma4_1` in
`Papers.arxiv_2510_02041.SecondDerivSum`, `riemann-zeta.tex` lines 399–408).
-/

@[expose] public section

open Real Finset

namespace Papers.arxiv_2510_02041

/-- Trivial length bound `V * x ≤ (1/5) * (x + 1) * (8 * W^{1/2} + 15)` when `0 ≤ x < 3.6` and
`0 < V ≤ min(W, 10.3)`. -/
theorem lemma4_1_small_x {x V W : ℝ} (hx0 : 0 ≤ x) (hx4 : x < 3.6)
    (hV : 0 < V) (hVW : V ≤ W) (hV10 : V ≤ 10.3) :
    V * x ≤ (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  by_cases hV375 : V ≤ 3.75
  · have hW_nn : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hV.le.trans hVW) (1 / 2 : ℝ)
    have hVx : V * x ≤ 3.75 * x := mul_le_mul_of_nonneg_right hV375 hx0
    have h1 : (1 / 5 : ℝ) * (x + 1) * 15 ≤ (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  push Not at hV375
  by_cases hV76 : V ≤ 7.6
  · have hW_sqrt : (1.936 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.936)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hVx : V * x ≤ 7.6 * x := mul_le_mul_of_nonneg_right hV76 hx0
    have h1 : (1 / 5 : ℝ) * (x + 1) * (8 * 1.936 + 15) ≤
        (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  push Not at hV76
  by_cases hV93 : V ≤ 9.3
  · have hW_sqrt : (2.756 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.756)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hVx : V * x ≤ 9.3 * x := mul_le_mul_of_nonneg_right hV93 hx0
    have h1 : (1 / 5 : ℝ) * (x + 1) * (8 * 2.756 + 15) ≤
        (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  push Not at hV93
  by_cases hV100 : V ≤ 10.0
  · have hW_sqrt : (3.049 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.049)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hVx : V * x ≤ 10.0 * x := mul_le_mul_of_nonneg_right hV100 hx0
    have h1 : (1 / 5 : ℝ) * (x + 1) * (8 * 3.049 + 15) ≤
        (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  push Not at hV100
  by_cases hV102 : V ≤ 10.2
  · have hW_sqrt : (3.162 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.162)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hVx : V * x ≤ 10.2 * x := mul_le_mul_of_nonneg_right hV102 hx0
    have h1 : (1 / 5 : ℝ) * (x + 1) * (8 * 3.162 + 15) ≤
        (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  push Not at hV102
  have hW_sqrt : (3.193 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.193)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hVx : V * x ≤ 10.3 * x := mul_le_mul_of_nonneg_right hV10 hx0
  have h1 : (1 / 5 : ℝ) * (x + 1) * (8 * 3.193 + 15) ≤
      (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Single-interval (`M = 0`) numerical bound for Lemma 4.1 when `x > 1/2` and
`W^{1/2} ≥ 3.209`. -/
theorem lemma4_1_M0_bound {x W hc : ℝ} (hx : 1 / 2 < x) (hW : 3.209 ≤ W ^ (1 / 2 : ℝ))
    (hhc : hc ≤ 2) :
    1 + hc * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (0 + 1) * (1 + 4 / Real.pi) ≤
      (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hdiv : 4 / Real.pi ≤ 4 / 3.14159 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have hW_nn : 0 ≤ W ^ (1 / 2 : ℝ) := by linarith
  have h1 : hc * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤ 2 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hhc (by positivity)
  have h2 : (8 / 5 : ℝ) * (1 / 2 : ℝ) * 3.209 ≤ (8 / 5 : ℝ) * x * W ^ (1 / 2 : ℝ) := by
    have ha : (8 / 5 : ℝ) * (1 / 2 : ℝ) ≤ (8 / 5 : ℝ) * x := by linarith
    exact mul_le_mul ha hW (by norm_num) (by positivity)
  have h3 : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
      (8 / 5 : ℝ) * x * W ^ (1 / 2 : ℝ) + 3 * x + (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + 3 := by ring
  linarith

/-- Combines the interval-partition bound `hmain_sum` and trivial length bound `htriv_bound` into
either the global Lemma 4.1 inequality `(1/5) * (L/V + 1) * (8 * W^{1/2} + 15)` or one of the
three boundary subcases (`M = 1`, `M = 2`, `M = 3`). -/
theorem lemma4_1_pos_of_main_sum (L M : ℕ) (K₁ K₂ : ℤ) {V W S fa fb : ℝ}
    (hV : 0 < V) (hVW : V < W) (hsmall : 1 / 2 < (L : ℝ) / V)
    (hK₁_gt : fa + 1 / 2 < (K₁ : ℝ) + 1)
    (hK₂_le : (K₂ : ℝ) ≤ fb + 1 / 2)
    (hf'_diff_lt : fb - fa < (L : ℝ) / V) (hM_real : (M : ℝ) = (K₂ : ℝ) - (K₁ : ℝ))
    (hpi4_le : 1 + 4 / Real.pi ≤ 2.274)
    (hmain_sum : S ≤ (∑ j ∈ Finset.range (M + 1),
      if (j = 0 ∧ (K₁ : ℝ) ≤ fa) ∨ (j = M ∧ fb ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
      ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + ((M : ℝ) + 1) * (1 + 4 / Real.pi))
    (htriv_bound : S ≤ (L : ℝ)) :
    S ≤ (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) ∨
      ((L : ℝ) / V < 0.52 ∧ (3.209 : ℝ) ≤ W ^ (1 / 2 : ℝ)) ∨
      (M = 2 ∧ (L : ℝ) / V < 1.095 ∧ 13 < V ∧ (3.605 : ℝ) ≤ W ^ (1 / 2 : ℝ)) ∨
      (M = 3 ∧ (L : ℝ) / V < 2.05 ∧ 12 < V ∧ (3.464 : ℝ) ≤ W ^ (1 / 2 : ℝ)) := by
  let halfCount : ℝ := ∑ j ∈ Finset.range (M + 1),
    if (j = 0 ∧ (K₁ : ℝ) ≤ fa) ∨ (j = M ∧ fb ≤ (K₂ : ℝ)) then (1 : ℝ) else 2
  change S ≤ halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) +
    ((M : ℝ) + 1) * (1 + 4 / Real.pi) at hmain_sum
  have hhalf_eq_of_pos : 1 ≤ M → halfCount =
      (if (K₁ : ℝ) ≤ fa then (1 : ℝ) else 2) + 2 * ((M : ℝ) - 1) +
        (if fb ≤ (K₂ : ℝ) then (1 : ℝ) else 2) := by
    intro hM_pos
    have hsplit_sum : halfCount =
        (if (K₁ : ℝ) ≤ fa then (1 : ℝ) else 2) +
        (∑ _j ∈ Finset.Ico 1 M, (2 : ℝ)) +
        (if fb ≤ (K₂ : ℝ) then (1 : ℝ) else 2) := by
      dsimp [halfCount]
      have hdecomp : Finset.range (M + 1) = insert 0 (insert M (Finset.Ico 1 M)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdecomp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have h0_if : (if (0 = 0 ∧ (K₁ : ℝ) ≤ fa) ∨ (0 = M ∧ fb ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
          if (K₁ : ℝ) ≤ fa then 1 else 2 := by
        simp [Ne.symm (Nat.ne_of_gt hM_pos)]
      have hM_if : (if (M = 0 ∧ (K₁ : ℝ) ≤ fa) ∨ (M = M ∧ fb ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
          if fb ≤ (K₂ : ℝ) then 1 else 2 := by
        simp [Nat.ne_of_gt hM_pos]
      have hmid_if : (∑ j ∈ Finset.Ico 1 M,
          if (j = 0 ∧ (K₁ : ℝ) ≤ fa) ∨ (j = M ∧ fb ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
          ∑ j ∈ Finset.Ico 1 M, (2 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        simp [show j ≠ 0 by omega, show j ≠ M by omega]
      rw [h0_if, hM_if, hmid_if]
      ring
    have hmid_val : (∑ _j ∈ Finset.Ico 1 M, (2 : ℝ)) = 2 * ((M : ℝ) - 1) := by
      simp [Finset.sum_const, Nat.card_Ico, Nat.cast_sub hM_pos]
      ring
    rw [hsplit_sum, hmid_val]
  have hhalf_le : halfCount ≤ 2 * ((L : ℝ) / V + 1) := by
    by_cases hM0 : M = 0
    · dsimp [halfCount]
      rw [hM0, Finset.sum_range_one]
      split_ifs <;> linarith only [hsmall]
    rw [hhalf_eq_of_pos (by omega)]
    split_ifs with ha_cond hb_cond hb_cond <;>
      linarith only [hM_real, hK₁_gt, hK₂_le, hf'_diff_lt, hsmall, ha_cond, hb_cond]
  have hW_nn : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hV.trans hVW).le _
  have hM_le_raw : (M : ℝ) ≤ (L : ℝ) / V + 1 := by
    linarith only [hM_real, hK₂_le, hK₁_gt, hf'_diff_lt]
  set x : ℝ := (L : ℝ) / V
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hL_eq : (L : ℝ) = V * x := by dsimp [x]; field_simp [hV.ne']
  by_cases hx4 : 3.6 ≤ x
  · left
    have hM_le : (M : ℝ) ≤ x + 1 := hM_le_raw
    have hnonint : 1 + ((M : ℝ) + 1) * (1 + 4 / Real.pi) ≤ 3 * (x + 1) := by
      have hm2 : ((M : ℝ) + 1) * (1 + 4 / Real.pi) ≤ (x + 2) * 2.274 :=
        mul_le_mul (by linarith only [hM_le]) hpi4_le (by positivity) (by linarith only [hx4])
      linarith only [hm2, hx4]
    have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
        (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by dsimp [x]; exact hhalf_le) (by positivity)
    have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
        2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
    linarith only [hmain_sum, hnonint, h1, h_exp]
  push Not at hx4
  by_cases hV10 : V ≤ 10.3
  · left
    refine htriv_bound.trans ?_
    rw [hL_eq]
    exact lemma4_1_small_x (by positivity) hx4 hV hVW.le hV10
  push Not at hV10
  have hW_sqrt : (3.209 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.209)]
    exact Real.sqrt_le_sqrt (by linarith only [hVW, hV10])
  have h45W : (2.567 : ℝ) ≤ (4 / 5 : ℝ) * W ^ (1 / 2 : ℝ) := by linarith only [hW_sqrt]
  have hM_lt5 : (M : ℝ) < 5 := by linarith only [hM_le_raw, hx4]
  have hM_lt5' : M < 5 := Nat.cast_lt.mp hM_lt5
  rcases (by omega : M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4) with
    hM_eq | hM_eq | hM_eq | hM_eq | hM_eq
  · left
    have hMr : (M : ℝ) = 0 := by exact_mod_cast hM_eq
    have hhc : halfCount ≤ 2 := by
      dsimp [halfCount]; rw [hM_eq, Finset.sum_range_one]; split_ifs <;> norm_num
    rw [hMr] at hmain_sum
    have hm0 := lemma4_1_M0_bound hsmall hW_sqrt hhc
    exact hmain_sum.trans (by linarith only [hm0])
  · have hMr : (M : ℝ) = 1 := by exact_mod_cast hM_eq
    by_cases hx1 : 1 ≤ x
    · left
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp [x]; exact hhalf_le) (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      rw [hMr] at hmain_sum
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx1]
    push Not at hx1
    have hend : (K₁ : ℝ) ≤ fa ∨ fb ≤ (K₂ : ℝ) := by
      by_contra hneither; push Not at hneither
      linarith only [hM_real, hMr, hf'_diff_lt, hx1, hneither.1, hneither.2]
    have hhc3 : halfCount ≤ 3 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hend with ha1 | hb1 <;> split_ifs <;> linarith
    by_cases hx052 : 0.52 ≤ x
    · left
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          3 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hhc3 (mul_nonneg (by norm_num) hW_nn)
      have h2 : (0.04 : ℝ) * (2.567 : ℝ) ≤
          (2 * x - 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul (by linarith only [hx052]) h45W (by norm_num) (by linarith only [hx052])
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h2, h_exp, hx052]
    push Not at hx052
    exact Or.inr (Or.inl ⟨hx052, hW_sqrt⟩)
  · have hMr : (M : ℝ) = 2 := by exact_mod_cast hM_eq
    have hx_gt1 : 1 < x := by
      linarith only [hM_real, hMr, hK₁_gt, hK₂_le, hf'_diff_lt]
    by_cases hx2 : 2 ≤ x
    · left
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp [x]; exact hhalf_le) (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      rw [hMr] at hmain_sum
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx2]
    push Not at hx2
    have hend : (K₁ : ℝ) ≤ fa ∨ fb ≤ (K₂ : ℝ) := by
      by_contra hneither; push Not at hneither
      linarith only [hM_real, hMr, hf'_diff_lt, hx2, hneither.1, hneither.2]
    have hhc5 : halfCount ≤ 5 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hend with ha1 | hb1 <;> split_ifs <;> linarith
    by_cases hx15 : 1.5 ≤ x
    · left
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hhc5, hx15]) (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx15]
    push Not at hx15
    have hboth : (K₁ : ℝ) ≤ fa ∧ fb ≤ (K₂ : ℝ) := by
      constructor
      · by_contra hna; push Not at hna
        linarith only [hM_real, hMr, hK₂_le, hf'_diff_lt, hx15, hna]
      · by_contra hnb; push Not at hnb
        linarith only [hM_real, hMr, hK₁_gt, hf'_diff_lt, hx15, hnb]
    have hhc4 : halfCount ≤ 4 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hboth with ⟨ha1, hb1⟩; split_ifs; linarith
    by_cases hx128 : 1.28 ≤ x
    · left
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hhc4, hx_gt1])
          (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx128]
    push Not at hx128
    by_cases hV13 : V ≤ 13
    · left
      refine htriv_bound.trans ?_
      rw [hL_eq]
      have hVx : V * x ≤ 13 * x := mul_le_mul_of_nonneg_right hV13 (by linarith only [hx_pos])
      have h3 : (1 / 5 : ℝ) * (x + 1) * (8 * 3.209 + 15) ≤
          (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
        mul_le_mul_of_nonneg_left (by linarith only [hW_sqrt]) (by linarith only [hx_pos])
      linarith only [hVx, h3, hx_gt1, hx128]
    push Not at hV13
    have hW_sqrt13 : (3.605 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.605)]
      exact Real.sqrt_le_sqrt (by linarith only [hVW, hV13])
    by_cases hx1095 : 1.095 ≤ x
    · left
      have h45W13 : (2.884 : ℝ) ≤ (4 / 5 : ℝ) * W ^ (1 / 2 : ℝ) := by linarith only [hW_sqrt13]
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤ 4 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hhc4 (mul_nonneg (by norm_num) hW_nn)
      have h2 : (2 * x - 2) * (2.884 : ℝ) ≤
          (2 * x - 2) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h45W13 (by linarith only [hx_gt1])
      have h_lin : 4 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) -
            (2 * x - 2) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) := by ring
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h2, h_lin, h_exp, hx1095]
    push Not at hx1095
    exact Or.inr (Or.inr (Or.inl ⟨hM_eq, hx1095, hV13, hW_sqrt13⟩))
  · have hMr : (M : ℝ) = 3 := by exact_mod_cast hM_eq
    have hx_gt2 : 2 < x := by
      linarith only [hM_real, hMr, hK₁_gt, hK₂_le, hf'_diff_lt]
    by_cases hx25 : 2.5 ≤ x
    · left
      have hhc7 : halfCount ≤ 2 * (x + 1) := by
        by_cases hx3 : 3 ≤ x
        · dsimp [x]; exact hhalf_le
        push Not at hx3
        have hend : (K₁ : ℝ) ≤ fa ∨ fb ≤ (K₂ : ℝ) := by
          by_contra hneither; push Not at hneither
          linarith only [hM_real, hMr, hf'_diff_lt, hx3, hneither.1, hneither.2]
        have hhc7' : halfCount ≤ 7 := by
          rw [hhalf_eq_of_pos (by omega), hMr]
          rcases hend with ha1 | hb1 <;> split_ifs <;> linarith
        linarith only [hhc7', hx25]
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hhc7 (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx25]
    push Not at hx25
    have hboth : (K₁ : ℝ) ≤ fa ∧ fb ≤ (K₂ : ℝ) := by
      constructor
      · by_contra hna; push Not at hna
        linarith only [hM_real, hMr, hK₂_le, hf'_diff_lt, hx25, hna]
      · by_contra hnb; push Not at hnb
        linarith only [hM_real, hMr, hK₁_gt, hf'_diff_lt, hx25, hnb]
    have hhc6 : halfCount ≤ 6 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hboth with ⟨ha1, hb1⟩; split_ifs; linarith
    by_cases hx205 : 2.05 ≤ x
    · left
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hhc6, hx_gt2])
          (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx205]
    push Not at hx205
    by_cases hV12 : V ≤ 12
    · left
      refine htriv_bound.trans ?_
      rw [hL_eq]
      have hVx : V * x ≤ 12 * x := mul_le_mul_of_nonneg_right hV12 (by linarith only [hx_pos])
      have h3 : (1 / 5 : ℝ) * (x + 1) * (8 * 3.209 + 15) ≤
          (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
        mul_le_mul_of_nonneg_left (by linarith only [hW_sqrt]) (by linarith only [hx_pos])
      linarith only [hVx, h3, hx_gt2, hx205]
    push Not at hV12
    have hW_sqrt12 : (3.464 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.464)]
      exact Real.sqrt_le_sqrt (by linarith only [hVW, hV12])
    exact Or.inr (Or.inr (Or.inr ⟨hM_eq, hx205, hV12, hW_sqrt12⟩))
  · left
    have hMr : (M : ℝ) = 4 := by exact_mod_cast hM_eq
    have hx_gt3 : 3 < x := by
      linarith only [hM_real, hMr, hK₁_gt, hK₂_le, hf'_diff_lt]
    by_cases hx35 : 3.5 ≤ x
    · have hend : (K₁ : ℝ) ≤ fa ∨ fb ≤ (K₂ : ℝ) := by
        by_contra hneither; push Not at hneither
        linarith only [hM_real, hMr, hf'_diff_lt, hx4, hneither.1, hneither.2]
      have hhc9 : halfCount ≤ 9 := by
        rw [hhalf_eq_of_pos (by omega), hMr]
        rcases hend with ha1 | hb1 <;> split_ifs <;> linarith
      rw [hMr] at hmain_sum
      have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
          (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hhc9, hx35]) (mul_nonneg (by norm_num) hW_nn)
      have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
          2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
      linarith only [hmain_sum, hpi4_le, h1, h_exp, hx35]
    push Not at hx35
    have hboth : (K₁ : ℝ) ≤ fa ∧ fb ≤ (K₂ : ℝ) := by
      constructor
      · by_contra hna; push Not at hna
        linarith only [hM_real, hMr, hK₂_le, hf'_diff_lt, hx35, hna]
      · by_contra hnb; push Not at hnb
        linarith only [hM_real, hMr, hK₁_gt, hf'_diff_lt, hx35, hnb]
    have hhc8 : halfCount ≤ 8 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hboth with ⟨ha1, hb1⟩; split_ifs; linarith
    rw [hMr] at hmain_sum
    have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
        (2 * (x + 1)) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hhc8, hx_gt3]) (mul_nonneg (by norm_num) hW_nn)
    have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
        2 * (x + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + 3 * (x + 1) := by ring
    linarith only [hmain_sum, hpi4_le, h1, h_exp, hx_gt3]

end Papers.arxiv_2510_02041
