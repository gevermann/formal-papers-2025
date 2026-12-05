module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalia Adlerteg, Linus Carlsson, "Bounds of
   sub-triangles", arXiv:2505.03749 (v1), https://arxiv.org/abs/2505.03749. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_03749.SigmaAngles

/-!
# Longest-Edge Trisection Conformal Normalizations `W_L`, `W_M`, `W_R`

Verifies the 4-step Möbius normalization of Eqs. (1)–(4), derives the explicit piecewise formulas
for `W_L`, `W_M`, `W_R` across all chambers of `UpperHalfPlane`, proves forward invariance of
`Sigma` under `{W_L, W_M, W_R}` and along `orbit`, and proves global continuity of `W_L`, `W_M`,
`W_R`.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Explicit complex formulas for `W_L`, `W_M`, `W_R` -/

private lemma coe_mkGL2_of_det_pos {a b c d : ℝ} (hdet : 0 < a * d - b * c) (z : UpperHalfPlane) :
    ((mkGL2 a b c d hdet.ne' • z : UpperHalfPlane) : ℂ) =
      ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [mkGL2_det_val]; exact hdet)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma coe_mkGL2_of_det_neg {a b c d : ℝ} (hdet : a * d - b * c < 0) (z : UpperHalfPlane) :
    ((mkGL2 a b c d (ne_of_lt hdet) • z : UpperHalfPlane) : ℂ) =
      ((a : ℂ) * star (z : ℂ) + b) / ((c : ℂ) * star (z : ℂ) + d) := by
  rw [UpperHalfPlane.coe_smul]
  have hσ : UpperHalfPlane.σ (mkGL2 a b c d (ne_of_lt hdet)) = Complex.conjCAE := by
    ext w
    have hnot : ¬ (0 < (mkGL2 a b c d (ne_of_lt hdet)).det.val) := by
      rw [mkGL2_det_val]; linarith
    simp only [UpperHalfPlane.σ, hnot, ↓reduceIte, Complex.conjCAE_apply]
  rw [hσ]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

/-- Verification of the 4-step Möbius composition `f₄ ∘ f₃ ∘ f₂ ∘ f₁ (2/3)` in Eqs. (1)–(4). -/
theorem four_step_right_normalization (z : UpperHalfPlane) :
    f4Magnification (z : ℂ) (f3Inversion (f2Rotation (z : ℂ) (f1Translation (z : ℂ) (2 / 3)))) =
      (3 * star (z : ℂ) - 2) / (3 * star (z : ℂ) - 3) := by
  have hz1 : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (coe_ne_one z).symm
  have hs1 : star ((1 : ℂ) - (z : ℂ)) ≠ 0 := star_ne_zero.mpr hz1
  have hmul : ((1 : ℂ) - (z : ℂ)) * star ((1 : ℂ) - (z : ℂ)) =
      (‖(1 : ℂ) - (z : ℂ)‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hst23 : star ((2 : ℂ) / 3 - (z : ℂ)) = 2 / 3 - star (z : ℂ) := by simp
  have hst1z : star ((1 : ℂ) - (z : ℂ)) = 1 - star (z : ℂ) := by simp
  have hden3 : 3 * star (z : ℂ) - 3 ≠ 0 := by
    have : 3 * star (z : ℂ) - 3 = -3 * star ((1 : ℂ) - (z : ℂ)) := by rw [hst1z]; ring
    rw [this]
    exact mul_ne_zero (by norm_num) hs1
  simp only [f1Translation, f2Rotation, f3Inversion, f4Magnification,
    star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, star_star, hst23]
  calc
    (1 - (z : ℂ)) / ↑‖1 - (z : ℂ)‖ * (2 / 3 - star (z : ℂ)) / ↑‖1 - (z : ℂ)‖
      = (2 / 3 - star (z : ℂ)) * (1 - (z : ℂ)) / (↑‖1 - (z : ℂ)‖) ^ 2 := by ring
    _ = (2 / 3 - star (z : ℂ)) * (1 - (z : ℂ)) /
          ((1 - (z : ℂ)) * star ((1 : ℂ) - (z : ℂ))) := by rw [hmul]
    _ = (2 / 3 - star (z : ℂ)) / star ((1 : ℂ) - (z : ℂ)) := by
          rw [div_eq_div_iff (mul_ne_zero hz1 hs1) hs1]; ring
    _ = (2 / 3 - star (z : ℂ)) / (1 - star (z : ℂ)) := by rw [hst1z]
    _ = (3 * star (z : ℂ) - 2) / (3 * star (z : ℂ) - 3) := by
          rw [div_eq_div_iff (by rw [← hst1z]; exact hs1) hden3]
          ring

lemma coe_W_R_of_le {z : UpperHalfPlane} (h : ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3) :
    ((W_R z : UpperHalfPlane) : ℂ) = (3 * star (z : ℂ) - 2) / (3 * star (z : ℂ) - 3) := by
  rw [W_R, ite_eq_left h]
  simp only [gR1, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-3) - (-2) * 3 < 0)]
  push_cast
  ring

lemma coe_W_R_of_gt {z : UpperHalfPlane} (h : 1 / 3 < ‖(z : ℂ) - 2 / 3‖) :
    ((W_R z : UpperHalfPlane) : ℂ) = 1 / (3 * (1 - (z : ℂ))) := by
  rw [W_R, ite_eq_right (not_le.mpr h)]
  simp only [gR2, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 3 - 1 * (-3))]
  push_cast
  ring

lemma coe_W_M_of_ge {z : UpperHalfPlane} (h : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖) :
    ((W_M z : UpperHalfPlane) : ℂ) = 1 / (2 - 3 * (z : ℂ)) := by
  rw [W_M, ite_eq_left h]
  simp only [gM1, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 2 - 1 * (-3))]
  push_cast
  ring

lemma coe_W_M_of_mid {z : UpperHalfPlane} (h1 : ‖(z : ℂ) - 1 / 3‖ < 1 / 3)
    (h2 : 1 / 3 < ‖(z : ℂ) - 2 / 3‖) :
    ((W_M z : UpperHalfPlane) : ℂ) = (3 * star (z : ℂ) - 1) / (3 * star (z : ℂ) - 2) := by
  rw [W_M, ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2)]
  simp only [gM2, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-2) - (-1) * 3 < 0)]
  push_cast
  ring

lemma coe_W_M_of_le {z : UpperHalfPlane} (h1 : ‖(z : ℂ) - 1 / 3‖ < 1 / 3)
    (h2 : ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3) :
    ((W_M z : UpperHalfPlane) : ℂ) = 3 * (z : ℂ) - 1 := by
  rw [W_M, ite_eq_right (not_le.mpr h1), ite_eq_left h2]
  simp only [gM3, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 1 - (-1) * 0)]
  push_cast
  ring

lemma coe_W_L_1a {z : UpperHalfPlane} (h1 : 1 / 3 ≤ ‖(z : ℂ)‖) (h3 : 1 / 6 ≤ z.re)
    (h2 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3) :
    ((W_L z : UpperHalfPlane) : ℂ) = (3 * (z : ℂ) - 1) / (3 * (z : ℂ)) := by
  rw [W_L, ite_eq_left h1, ite_eq_left h3, ite_eq_left h2]
  simp only [gL1a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 0 - (-1) * 3)]
  push_cast
  ring

lemma coe_W_L_1b {z : UpperHalfPlane} (h1 : 1 / 3 ≤ ‖(z : ℂ)‖) (h3 : 1 / 6 ≤ z.re)
    (h2 : 1 / 3 < ‖(z : ℂ) - 1 / 3‖) :
    ((W_L z : UpperHalfPlane) : ℂ) = 1 / (3 * star (z : ℂ)) := by
  rw [W_L, ite_eq_left h1, ite_eq_left h3, ite_eq_right (not_le.mpr h2)]
  simp only [gL1b, coe_mkGL2_of_det_neg (by norm_num : (0 : ℝ) * 0 - 1 * 3 < 0)]
  push_cast
  ring

lemma coe_W_L_2a {z : UpperHalfPlane} (h1 : ‖(z : ℂ)‖ < 1 / 3)
    (h2 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖) :
    ((W_L z : UpperHalfPlane) : ℂ) = (3 * star (z : ℂ)) / (3 * star (z : ℂ) - 1) := by
  rw [W_L, ite_eq_right (not_le.mpr h1), ite_eq_left h2]
  simp only [gL2a, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-1) - 0 * 3 < 0)]
  push_cast
  ring

lemma coe_W_L_2b {z : UpperHalfPlane} (h1 : 1 / 3 ≤ ‖(z : ℂ)‖) (h3 : z.re < 1 / 6) :
    ((W_L z : UpperHalfPlane) : ℂ) = 1 / (1 - 3 * (z : ℂ)) := by
  rw [W_L, ite_eq_left h1, ite_eq_right (not_le.mpr h3)]
  simp only [gL2b, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 1 - 1 * (-3))]
  push_cast
  ring

lemma coe_W_L_3a {z : UpperHalfPlane} (h1 : ‖(z : ℂ)‖ < 1 / 3)
    (h2 : ‖(z : ℂ) - 1 / 3‖ < 1 / 3) (h3 : z.re ≤ 1 / 6) :
    ((W_L z : UpperHalfPlane) : ℂ) = 3 * (z : ℂ) := by
  rw [W_L, ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), ite_eq_left h3]
  simp only [gL3a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 1 - 0 * 0)]
  push_cast
  ring

lemma coe_W_L_3b {z : UpperHalfPlane} (h1 : ‖(z : ℂ)‖ < 1 / 3)
    (h2 : ‖(z : ℂ) - 1 / 3‖ < 1 / 3) (h3 : 1 / 6 < z.re) :
    ((W_L z : UpperHalfPlane) : ℂ) = 1 - 3 * star (z : ℂ) := by
  rw [W_L, ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2),
    ite_eq_right (not_le.mpr h3)]
  simp only [gL3b, coe_mkGL2_of_det_neg (by norm_num : (-3 : ℝ) * 1 - 1 * 0 < 0)]
  push_cast
  ring

/-! ### Forward invariance of `Sigma` under `W_L`, `W_M`, `W_R` -/

private lemma coe_norm_sub_one_third_sq (z : UpperHalfPlane) :
    ‖(z : ℂ) - 1 / 3‖ ^ 2 = (z.re - 1 / 3) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma coe_norm_sub_two_thirds_sq (z : UpperHalfPlane) :
    ‖(z : ℂ) - 2 / 3‖ ^ 2 = (z.re - 2 / 3) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma mem_sigma_of_norm_le {w : UpperHalfPlane}
    (h1 : ‖(w : ℂ)‖ ≤ ‖(w : ℂ) - 1‖) (h2 : ‖(w : ℂ) - 1‖ ≤ 1) : w ∈ Sigma := by
  refine ⟨?_, h2⟩
  have hsq : ‖(w : ℂ)‖ ^ 2 ≤ ‖(w : ℂ) - 1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [coe_norm_sq, coe_norm_sub_one_sq] at hsq
  linarith

private lemma linear_complex_ne_zero (z : UpperHalfPlane) {a b : ℝ} (ha : a ≠ 0) :
    (a : ℂ) * (z : ℂ) + b ≠ 0 := by
  intro h0
  have him : ((a : ℂ) * (z : ℂ) + b).im = 0 := by rw [h0]; simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, UpperHalfPlane.coe_im] at him
  rcases mul_eq_zero.mp him with h | h
  · exact ha h
  · linarith [z.im_pos]

private lemma linear_star_ne_zero (z : UpperHalfPlane) {a b : ℝ} (ha : a ≠ 0) :
    (a : ℂ) * star (z : ℂ) + b ≠ 0 := by
  intro h0
  have him : ((a : ℂ) * star (z : ℂ) + b).im = 0 := by rw [h0]; simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.star_def, Complex.conj_im, UpperHalfPlane.coe_im, mul_neg,
    neg_eq_zero] at him
  rcases mul_eq_zero.mp him with h | h
  · exact ha h
  · linarith [z.im_pos]

private lemma norm_star_sub_ofReal (z : UpperHalfPlane) (a : ℝ) :
    ‖star (z : ℂ) - (a : ℂ)‖ = ‖(z : ℂ) - (a : ℂ)‖ := by
  have : star (z : ℂ) - (a : ℂ) = star ((z : ℂ) - (a : ℂ)) := by simp
  rw [this, norm_star]

theorem W_R_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) : W_R z ∈ Sigma := by
  have hx := hz.1
  have hz1 : ‖(z : ℂ) - 1‖ ≤ 1 := hz.2
  have h31 : 1 / 3 < ‖(z : ℂ) - 1‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), coe_norm_sub_one_sq]
    nlinarith [sq_pos_of_pos z.im_pos]
  have h23_1 : ‖(z : ℂ) - 2 / 3‖ ≤ ‖(z : ℂ) - 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sub_two_thirds_sq,
      coe_norm_sub_one_sq]
    nlinarith
  have hn3 : ‖(3 : ℂ)‖ = 3 := Complex.norm_ofNat 3
  by_cases h : ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3
  · have hden : 3 * star (z : ℂ) - 3 ≠ 0 := by
      simpa [sub_eq_add_neg] using linear_star_ne_zero z (a := 3) (b := -3) (by norm_num)
    have hnum_eq : 3 * star (z : ℂ) - 2 = 3 * (star (z : ℂ) - 2 / 3) := by ring
    have hden_eq : 3 * star (z : ℂ) - 3 = 3 * (star (z : ℂ) - 1) := by ring
    have hs1 : star (z : ℂ) - 1 ≠ 0 := by
      intro h0; apply hden; rw [hden_eq, h0, mul_zero]
    have hsub_eq : (3 * star (z : ℂ) - 2) / (3 * star (z : ℂ) - 3) - 1 =
        1 / (3 * (star (z : ℂ) - 1)) := by
      rw [div_sub_one hden, div_eq_div_iff hden (mul_ne_zero (by norm_num) hs1)]
      ring
    have hns1 : ‖star (z : ℂ) - 1‖ = ‖(z : ℂ) - 1‖ := by
      simpa using norm_star_sub_ofReal z 1
    have hns23 : ‖star (z : ℂ) - 2 / 3‖ = ‖(z : ℂ) - 2 / 3‖ := by
      simpa using norm_star_sub_ofReal z (2 / 3)
    apply mem_sigma_of_norm_le
    · rw [coe_W_R_of_le h, hsub_eq, norm_div, norm_div, hnum_eq, hden_eq,
        norm_mul, norm_mul, norm_one, hns1, hns23, hn3]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [coe_W_R_of_le h, hsub_eq, norm_div, norm_one, norm_mul, hns1, hn3,
        div_le_one (by positivity)]
      linarith
  · push Not at h
    have hz1' : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (coe_ne_one z).symm
    have hsub_eq : 1 / (3 * (1 - (z : ℂ))) - 1 =
        (3 * ((z : ℂ) - 2 / 3)) / (3 * (1 - (z : ℂ))) := by
      rw [div_sub_one (mul_ne_zero (by norm_num) hz1')]
      congr 1; ring
    have h1z : ‖(1 : ℂ) - (z : ℂ)‖ = ‖(z : ℂ) - 1‖ := norm_sub_rev 1 (z : ℂ)
    apply mem_sigma_of_norm_le
    · rw [coe_W_R_of_gt h, hsub_eq, norm_div, norm_div, norm_one, norm_mul, hn3]
      exact div_le_div_of_nonneg_right (by rw [norm_mul, hn3]; linarith [h23_1]) (by positivity)
    · rw [coe_W_R_of_gt h, hsub_eq, norm_div, norm_mul, norm_mul, h1z, hn3,
        div_le_one (by positivity)]
      linarith [h23_1]

theorem W_M_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) : W_M z ∈ Sigma := by
  have hx := hz.1
  have h13_23 : ‖(z : ℂ) - 1 / 3‖ ≤ ‖(z : ℂ) - 2 / 3‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sub_one_third_sq,
      coe_norm_sub_two_thirds_sq]
    nlinarith
  have hn3 : ‖(3 : ℂ)‖ = 3 := Complex.norm_ofNat 3
  have hnm3 : ‖(-3 : ℂ)‖ = 3 := by rw [norm_neg, hn3]
  by_cases h1 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖
  · have h23 : 2 - 3 * (z : ℂ) ≠ 0 := by
      have := linear_complex_ne_zero z (a := -3) (b := 2) (by norm_num)
      convert this using 1; push_cast; ring
    have h23_eq : 2 - 3 * (z : ℂ) = -3 * ((z : ℂ) - 2 / 3) := by ring
    have hsub : 1 / (2 - 3 * (z : ℂ)) - 1 = (3 * ((z : ℂ) - 1 / 3)) / (2 - 3 * (z : ℂ)) := by
      rw [div_sub_one h23]; congr 1; ring
    have hpos23 : 0 < ‖(z : ℂ) - 2 / 3‖ := lt_of_lt_of_le (by norm_num) (h1.trans h13_23)
    apply mem_sigma_of_norm_le
    · rw [coe_W_M_of_ge h1, hsub, norm_div, norm_div, norm_one, norm_mul, hn3]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [coe_W_M_of_ge h1, hsub, norm_div, h23_eq, norm_mul, norm_mul, hn3, hnm3,
        div_le_one (by positivity)]
      linarith
  · push Not at h1
    by_cases h2 : ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3
    · have h1_eq : 3 * (z : ℂ) - 1 = 3 * ((z : ℂ) - 1 / 3) := by ring
      have h2_eq : 3 * (z : ℂ) - 1 - 1 = 3 * ((z : ℂ) - 2 / 3) := by ring
      apply mem_sigma_of_norm_le
      · rw [coe_W_M_of_le h1 h2, h2_eq, h1_eq, norm_mul, norm_mul, hn3]
        linarith
      · rw [coe_W_M_of_le h1 h2, h2_eq, norm_mul, hn3]
        linarith
    · push Not at h2
      have hd : 3 * star (z : ℂ) - 2 ≠ 0 := by
        simpa [sub_eq_add_neg] using linear_star_ne_zero z (a := 3) (b := -2) (by norm_num)
      have hnum : 3 * star (z : ℂ) - 1 = 3 * (star (z : ℂ) - 1 / 3) := by ring
      have hden : 3 * star (z : ℂ) - 2 = 3 * (star (z : ℂ) - 2 / 3) := by ring
      have hs2 : star (z : ℂ) - 2 / 3 ≠ 0 := by
        intro h0; apply hd; rw [hden, h0, mul_zero]
      have hsub : (3 * star (z : ℂ) - 1) / (3 * star (z : ℂ) - 2) - 1 =
          1 / (3 * (star (z : ℂ) - 2 / 3)) := by
        rw [div_sub_one hd, div_eq_div_iff hd (mul_ne_zero (by norm_num) hs2)]
        ring
      have hns13 : ‖star (z : ℂ) - 1 / 3‖ = ‖(z : ℂ) - 1 / 3‖ := by
        simpa using norm_star_sub_ofReal z (1 / 3)
      have hns23 : ‖star (z : ℂ) - 2 / 3‖ = ‖(z : ℂ) - 2 / 3‖ := by
        simpa using norm_star_sub_ofReal z (2 / 3)
      apply mem_sigma_of_norm_le
      · rw [coe_W_M_of_mid h1 h2, hsub, norm_div, norm_div, hnum, hden,
          norm_mul, norm_mul, norm_one, hns13, hns23, hn3]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · rw [coe_W_M_of_mid h1 h2, hsub, norm_div, norm_one, norm_mul, hns23, hn3,
          div_le_one (by positivity)]
        linarith

theorem W_L_mem_sigma {z : UpperHalfPlane} (_hz : z ∈ Sigma) : W_L z ∈ Sigma := by
  have hn3 : ‖(3 : ℂ)‖ = 3 := Complex.norm_ofNat 3
  have hnm3 : ‖(-3 : ℂ)‖ = 3 := by rw [norm_neg, hn3]
  have hns13 : ‖star (z : ℂ) - 1 / 3‖ = ‖(z : ℂ) - 1 / 3‖ := by
    simpa using norm_star_sub_ofReal z (1 / 3)
  by_cases h1 : 1 / 3 ≤ ‖(z : ℂ)‖
  · by_cases h3 : 1 / 6 ≤ z.re
    · have h13_le : ‖(z : ℂ) - 1 / 3‖ ≤ ‖(z : ℂ)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sub_one_third_sq, coe_norm_sq]
        nlinarith
      by_cases h2 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3
      · have hz0 : (z : ℂ) ≠ 0 := coe_ne_zero z
        have hnum : 3 * (z : ℂ) - 1 = 3 * ((z : ℂ) - 1 / 3) := by ring
        have hsub : (3 * (z : ℂ) - 1) / (3 * (z : ℂ)) - 1 = -1 / (3 * (z : ℂ)) := by
          rw [div_sub_one (mul_ne_zero (by norm_num) hz0)]; congr 1; ring
        apply mem_sigma_of_norm_le
        · rw [coe_W_L_1a h1 h3 h2, hsub, norm_div, norm_div, hnum,
            norm_mul, norm_mul, norm_neg, norm_one, hn3]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · rw [coe_W_L_1a h1 h3 h2, hsub, norm_div, norm_neg, norm_one, norm_mul, hn3,
            div_le_one (by positivity)]
          linarith
      · push Not at h2
        have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr (coe_ne_zero z)
        have hsub : 1 / (3 * star (z : ℂ)) - 1 =
            (-3 * (star (z : ℂ) - 1 / 3)) / (3 * star (z : ℂ)) := by
          rw [div_sub_one (mul_ne_zero (by norm_num) hzs)]; congr 1; ring
        apply mem_sigma_of_norm_le
        · rw [coe_W_L_1b h1 h3 h2, hsub, norm_div, norm_div, norm_one,
            norm_mul, norm_mul, hnm3, hn3, hns13, norm_star]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · rw [coe_W_L_1b h1 h3 h2, hsub, norm_div, norm_mul, norm_mul, hnm3, hn3,
            hns13, norm_star, div_le_one (by positivity)]
          linarith
    · push Not at h3
      have h13_gt : ‖(z : ℂ)‖ < ‖(z : ℂ) - 1 / 3‖ := by
        rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_third_sq]
        nlinarith
      have hd : 1 - 3 * (z : ℂ) ≠ 0 := by
        have := linear_complex_ne_zero z (a := -3) (b := 1) (by norm_num)
        convert this using 1; push_cast; ring
      have hd_eq : 1 - 3 * (z : ℂ) = -3 * ((z : ℂ) - 1 / 3) := by ring
      have hsub : 1 / (1 - 3 * (z : ℂ)) - 1 = (3 * (z : ℂ)) / (1 - 3 * (z : ℂ)) := by
        rw [div_sub_one hd]; congr 1; ring
      have hpos13 : 0 < ‖(z : ℂ) - 1 / 3‖ := lt_trans (by norm_num) (lt_of_le_of_lt h1 h13_gt)
      apply mem_sigma_of_norm_le
      · rw [coe_W_L_2b h1 h3, hsub, norm_div, norm_div, norm_one, norm_mul, hn3]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · rw [coe_W_L_2b h1 h3, hsub, norm_div, hd_eq, norm_mul, norm_mul, hn3, hnm3,
          div_le_one (by positivity)]
        linarith
  · push Not at h1
    by_cases h2 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖
    · have hd : 3 * star (z : ℂ) - 1 ≠ 0 := by
        simpa [sub_eq_add_neg] using linear_star_ne_zero z (a := 3) (b := -1) (by norm_num)
      have hden : 3 * star (z : ℂ) - 1 = 3 * (star (z : ℂ) - 1 / 3) := by ring
      have hs : star (z : ℂ) - 1 / 3 ≠ 0 := by
        intro h0; apply hd; rw [hden, h0, mul_zero]
      have hsub : (3 * star (z : ℂ)) / (3 * star (z : ℂ) - 1) - 1 =
          1 / (3 * (star (z : ℂ) - 1 / 3)) := by
        rw [div_sub_one hd, div_eq_div_iff hd (mul_ne_zero (by norm_num) hs)]
        ring
      apply mem_sigma_of_norm_le
      · rw [coe_W_L_2a h1 h2, hsub, norm_div, norm_div, hden,
          norm_mul, norm_mul, norm_one, hn3, norm_star, hns13]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · rw [coe_W_L_2a h1 h2, hsub, norm_div, norm_one, norm_mul, hn3, hns13,
          div_le_one (by positivity)]
        linarith
    · push Not at h2
      by_cases h3 : z.re ≤ 1 / 6
      · have hle : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - 1 / 3‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_third_sq]
          have hre_sq : z.re ^ 2 ≤ (z.re - 1 / 3) ^ 2 := by nlinarith
          linarith
        have hsub : 3 * (z : ℂ) - 1 = 3 * ((z : ℂ) - 1 / 3) := by ring
        apply mem_sigma_of_norm_le
        · rw [coe_W_L_3a h1 h2 h3, hsub, norm_mul, norm_mul, hn3]; linarith
        · rw [coe_W_L_3a h1 h2 h3, hsub, norm_mul, hn3]; linarith
      · push Not at h3
        have hlt : ‖(z : ℂ) - 1 / 3‖ < ‖(z : ℂ)‖ := by
          rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sub_one_third_sq, coe_norm_sq]
          have hre_sq : (z.re - 1 / 3) ^ 2 < z.re ^ 2 := by nlinarith
          linarith
        have h1_eq : 1 - 3 * star (z : ℂ) = -3 * (star (z : ℂ) - 1 / 3) := by ring
        have hsub : 1 - 3 * star (z : ℂ) - 1 = -3 * star (z : ℂ) := by ring
        apply mem_sigma_of_norm_le
        · rw [coe_W_L_3b h1 h2 h3, hsub, h1_eq, norm_mul, norm_mul, hnm3,
            norm_star, hns13]
          linarith
        · rw [coe_W_L_3b h1 h2 h3, hsub, norm_mul, hnm3, norm_star]
          linarith

theorem orbit_subset_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) : orbit z ⊆ Sigma := by
  intro w hw
  induction hw with
  | refl => exact hz
  | tail _ hstep ih =>
    rcases hstep with rfl | rfl | rfl
    · exact W_L_mem_sigma ih
    · exact W_M_mem_sigma ih
    · exact W_R_mem_sigma ih

/-! ### Continuity of `W_L`, `W_M`, `W_R` on `UpperHalfPlane` -/

private lemma frontier_le_const_eq {f : UpperHalfPlane → ℝ} (hf : Continuous f) (c : ℝ)
    {w : UpperHalfPlane} (hw : w ∈ frontier { u | f u ≤ c }) : f w = c := by
  have hcl : f w ≤ c := by
    have h := hw.1
    rwa [(isClosed_le hf continuous_const).closure_eq] at h
  have hnotlt : ¬ (f w < c) := fun hlt =>
    hw.2 (interior_maximal (fun _ h => le_of_lt h) (isOpen_lt hf continuous_const) hlt)
  exact le_antisymm hcl (not_lt.mp hnotlt)

private lemma frontier_const_le_eq {f : UpperHalfPlane → ℝ} (hf : Continuous f) (c : ℝ)
    {w : UpperHalfPlane} (hw : w ∈ frontier { u | c ≤ f u }) : f w = c := by
  have hcl : c ≤ f w := by
    have h := hw.1
    rwa [(isClosed_le continuous_const hf).closure_eq] at h
  have hnotlt : ¬ (c < f w) := fun hlt =>
    hw.2 (interior_maximal (fun _ h => le_of_lt h) (isOpen_lt continuous_const hf) hlt)
  exact le_antisymm (not_lt.mp hnotlt) hcl

private lemma mul_star_sub_one_third_eq {w : UpperHalfPlane}
    (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    ((w : ℂ) - 1 / 3) * (star (w : ℂ) - 1 / 3) = 1 / 9 := by
  have hst : star ((w : ℂ) - 1 / 3) = star (w : ℂ) - 1 / 3 := by simp
  rw [← hst, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma mul_star_sub_two_thirds_eq {w : UpperHalfPlane}
    (h : ‖(w : ℂ) - 2 / 3‖ = 1 / 3) :
    ((w : ℂ) - 2 / 3) * (star (w : ℂ) - 2 / 3) = 1 / 9 := by
  have hst : star ((w : ℂ) - 2 / 3) = star (w : ℂ) - 2 / 3 := by simp
  rw [← hst, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma mul_star_eq_one_ninth {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3) :
    (w : ℂ) * star (w : ℂ) = 1 / 9 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma eq_gR1_gR2_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ) - 2 / 3‖ = 1 / 3) :
    gR1 • w = gR2 • w := by
  apply UpperHalfPlane.ext
  have h1 : ((gR1 • w : UpperHalfPlane) : ℂ) =
      (3 * star (w : ℂ) - 2) / (3 * star (w : ℂ) - 3) := by
    simp only [gR1, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-3) - (-2) * 3 < 0)]
    push_cast; ring
  have h2 : ((gR2 • w : UpperHalfPlane) : ℂ) = 1 / (3 * (1 - (w : ℂ))) := by
    simp only [gR2, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 3 - 1 * (-3))]
    push_cast; ring
  rw [h1, h2]
  have hsq := mul_star_sub_two_thirds_eq h
  have hz1 : 1 - (w : ℂ) ≠ 0 := sub_ne_zero.mpr (coe_ne_one w).symm
  have hd : 3 * star (w : ℂ) - 3 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_star_ne_zero w (a := 3) (b := -3) (by norm_num)
  rw [div_eq_div_iff hd (mul_ne_zero (by norm_num) hz1)]
  linear_combination -9 * hsq

private lemma eq_gM3_gM2_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ) - 2 / 3‖ = 1 / 3) :
    gM3 • w = gM2 • w := by
  apply UpperHalfPlane.ext
  have h3 : ((gM3 • w : UpperHalfPlane) : ℂ) = 3 * (w : ℂ) - 1 := by
    simp only [gM3, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 1 - (-1) * 0)]
    push_cast; ring
  have h2 : ((gM2 • w : UpperHalfPlane) : ℂ) =
      (3 * star (w : ℂ) - 1) / (3 * star (w : ℂ) - 2) := by
    simp only [gM2, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-2) - (-1) * 3 < 0)]
    push_cast; ring
  rw [h3, h2]
  have hsq := mul_star_sub_two_thirds_eq h
  have hd : 3 * star (w : ℂ) - 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_star_ne_zero w (a := 3) (b := -2) (by norm_num)
  rw [eq_div_iff hd]
  linear_combination 9 * hsq

private lemma eq_gM1_gM2_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    gM1 • w = gM2 • w := by
  apply UpperHalfPlane.ext
  have h1 : ((gM1 • w : UpperHalfPlane) : ℂ) = 1 / (2 - 3 * (w : ℂ)) := by
    simp only [gM1, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 2 - 1 * (-3))]
    push_cast; ring
  have h2 : ((gM2 • w : UpperHalfPlane) : ℂ) =
      (3 * star (w : ℂ) - 1) / (3 * star (w : ℂ) - 2) := by
    simp only [gM2, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-2) - (-1) * 3 < 0)]
    push_cast; ring
  rw [h1, h2]
  have hsq := mul_star_sub_one_third_eq h
  have hd1 : 2 - 3 * (w : ℂ) ≠ 0 := by
    have := linear_complex_ne_zero w (a := -3) (b := 2) (by norm_num)
    convert this using 1; push_cast; ring
  have hd2 : 3 * star (w : ℂ) - 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_star_ne_zero w (a := 3) (b := -2) (by norm_num)
  rw [div_eq_div_iff hd1 hd2]
  linear_combination 9 * hsq

private lemma eq_gL1a_gL1b_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    gL1a • w = gL1b • w := by
  apply UpperHalfPlane.ext
  have h1a : ((gL1a • w : UpperHalfPlane) : ℂ) = (3 * (w : ℂ) - 1) / (3 * (w : ℂ)) := by
    simp only [gL1a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 0 - (-1) * 3)]
    push_cast; ring
  have h1b : ((gL1b • w : UpperHalfPlane) : ℂ) = 1 / (3 * star (w : ℂ)) := by
    simp only [gL1b, coe_mkGL2_of_det_neg (by norm_num : (0 : ℝ) * 0 - 1 * 3 < 0)]
    push_cast; ring
  rw [h1a, h1b]
  have hsq := mul_star_sub_one_third_eq h
  have hz0 : (w : ℂ) ≠ 0 := coe_ne_zero w
  have hzs : star (w : ℂ) ≠ 0 := star_ne_zero.mpr hz0
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hz0) (mul_ne_zero (by norm_num) hzs)]
  linear_combination 9 * hsq

private lemma eq_gL1b_gL2b_of_re {w : UpperHalfPlane} (h : w.re = 1 / 6) :
    gL1b • w = gL2b • w := by
  apply UpperHalfPlane.ext
  have h1b : ((gL1b • w : UpperHalfPlane) : ℂ) = 1 / (3 * star (w : ℂ)) := by
    simp only [gL1b, coe_mkGL2_of_det_neg (by norm_num : (0 : ℝ) * 0 - 1 * 3 < 0)]
    push_cast; ring
  have h2b : ((gL2b • w : UpperHalfPlane) : ℂ) = 1 / (1 - 3 * (w : ℂ)) := by
    simp only [gL2b, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 1 - 1 * (-3))]
    push_cast; ring
  rw [h1b, h2b]
  congr 1
  apply Complex.ext
  · simp [h]; ring
  · simp

private lemma eq_gL3a_gL3b_of_re {w : UpperHalfPlane} (h : w.re = 1 / 6) :
    gL3a • w = gL3b • w := by
  apply UpperHalfPlane.ext
  have h3a : ((gL3a • w : UpperHalfPlane) : ℂ) = 3 * (w : ℂ) := by
    simp only [gL3a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 1 - 0 * 0)]
    push_cast; ring
  have h3b : ((gL3b • w : UpperHalfPlane) : ℂ) = 1 - 3 * star (w : ℂ) := by
    simp only [gL3b, coe_mkGL2_of_det_neg (by norm_num : (-3 : ℝ) * 1 - 1 * 0 < 0)]
    push_cast; ring
  rw [h3a, h3b]
  apply Complex.ext
  · simp [h]; ring
  · simp

private lemma eq_gL2a_gL3a_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    gL2a • w = gL3a • w := by
  apply UpperHalfPlane.ext
  have h2a : ((gL2a • w : UpperHalfPlane) : ℂ) =
      (3 * star (w : ℂ)) / (3 * star (w : ℂ) - 1) := by
    simp only [gL2a, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-1) - 0 * 3 < 0)]
    push_cast; ring
  have h3a : ((gL3a • w : UpperHalfPlane) : ℂ) = 3 * (w : ℂ) := by
    simp only [gL3a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 1 - 0 * 0)]
    push_cast; ring
  rw [h2a, h3a]
  have hsq := mul_star_sub_one_third_eq h
  have hd : 3 * star (w : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_star_ne_zero w (a := 3) (b := -1) (by norm_num)
  rw [div_eq_iff hd]
  linear_combination -9 * hsq

private lemma eq_gL1a_gL2a_of_norm_and_re {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3)
    (hre : w.re = 1 / 6) : gL1a • w = gL2a • w := by
  apply UpperHalfPlane.ext
  have h1a : ((gL1a • w : UpperHalfPlane) : ℂ) = (3 * (w : ℂ) - 1) / (3 * (w : ℂ)) := by
    simp only [gL1a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 0 - (-1) * 3)]
    push_cast; ring
  have h2a : ((gL2a • w : UpperHalfPlane) : ℂ) =
      (3 * star (w : ℂ)) / (3 * star (w : ℂ) - 1) := by
    simp only [gL2a, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-1) - 0 * 3 < 0)]
    push_cast; ring
  rw [h1a, h2a]
  have hsq := mul_star_eq_one_ninth h
  have hsum : (w : ℂ) + star (w : ℂ) = 1 / 3 := by
    apply Complex.ext
    · simp [hre]; ring
    · simp
  have hz0 : (w : ℂ) ≠ 0 := coe_ne_zero w
  have hd : 3 * star (w : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_star_ne_zero w (a := 3) (b := -1) (by norm_num)
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hz0) hd]
  linear_combination -3 * hsum

private lemma eq_gL1a_gL3b_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3) :
    gL1a • w = gL3b • w := by
  apply UpperHalfPlane.ext
  have h1a : ((gL1a • w : UpperHalfPlane) : ℂ) = (3 * (w : ℂ) - 1) / (3 * (w : ℂ)) := by
    simp only [gL1a, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 3 * 0 - (-1) * 3)]
    push_cast; ring
  have h3b : ((gL3b • w : UpperHalfPlane) : ℂ) = 1 - 3 * star (w : ℂ) := by
    simp only [gL3b, coe_mkGL2_of_det_neg (by norm_num : (-3 : ℝ) * 1 - 1 * 0 < 0)]
    push_cast; ring
  rw [h1a, h3b]
  have hsq := mul_star_eq_one_ninth h
  have hz0 : (w : ℂ) ≠ 0 := coe_ne_zero w
  rw [div_eq_iff (mul_ne_zero (by norm_num) hz0)]
  linear_combination 9 * hsq

private lemma eq_gL2b_gL2a_of_norm {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3) :
    gL2b • w = gL2a • w := by
  apply UpperHalfPlane.ext
  have h2b : ((gL2b • w : UpperHalfPlane) : ℂ) = 1 / (1 - 3 * (w : ℂ)) := by
    simp only [gL2b, coe_mkGL2_of_det_pos (by norm_num : (0 : ℝ) < 0 * 1 - 1 * (-3))]
    push_cast; ring
  have h2a : ((gL2a • w : UpperHalfPlane) : ℂ) =
      (3 * star (w : ℂ)) / (3 * star (w : ℂ) - 1) := by
    simp only [gL2a, coe_mkGL2_of_det_neg (by norm_num : (3 : ℝ) * (-1) - 0 * 3 < 0)]
    push_cast; ring
  rw [h2b, h2a]
  have hsq := mul_star_eq_one_ninth h
  have hd1 : 1 - 3 * (w : ℂ) ≠ 0 := by
    have := linear_complex_ne_zero w (a := -3) (b := 1) (by norm_num)
    convert this using 1; push_cast; ring
  have hd2 : 3 * star (w : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_star_ne_zero w (a := 3) (b := -1) (by norm_num)
  rw [div_eq_div_iff hd1 hd2]
  linear_combination 9 * hsq

theorem continuous_W_R : Continuous W_R := by
  have hcont : Continuous (fun u : UpperHalfPlane => ‖(u : ℂ) - 2 / 3‖) :=
    continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const)
  refine Continuous.if ?_ (continuous_const_smul gR1) (continuous_const_smul gR2)
  intro w hw
  exact eq_gR1_gR2_of_norm (frontier_le_const_eq hcont (1 / 3) hw)

theorem continuousOn_W_M_half : ContinuousOn W_M { z : UpperHalfPlane | z.re ≤ 1 / 2 } := by
  let S : Set UpperHalfPlane := { z | z.re ≤ 1 / 2 }
  let M1 : Set UpperHalfPlane := { z | z.re ≤ 1 / 2 ∧ 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ }
  let M2 : Set UpperHalfPlane :=
    { z | z.re ≤ 1 / 2 ∧ ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 ∧ 1 / 3 ≤ ‖(z : ℂ) - 2 / 3‖ }
  let M3 : Set UpperHalfPlane :=
    { z | z.re ≤ 1 / 2 ∧ ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 ∧ ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3 }
  have h13_le_23 : ∀ {w : UpperHalfPlane}, w.re ≤ 1 / 2 →
      ‖(w : ℂ) - 1 / 3‖ ≤ ‖(w : ℂ) - 2 / 3‖ := by
    intro w hw
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sub_one_third_sq,
      coe_norm_sub_two_thirds_sq]
    nlinarith
  have hcont_re : Continuous (fun u : UpperHalfPlane => u.re) := UpperHalfPlane.continuous_re
  have hcont13 : Continuous (fun u : UpperHalfPlane => ‖(u : ℂ) - 1 / 3‖) :=
    continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const)
  have hcont23 : Continuous (fun u : UpperHalfPlane => ‖(u : ℂ) - 2 / 3‖) :=
    continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const)
  have hc1 : IsClosed M1 :=
    (isClosed_le hcont_re continuous_const).inter (isClosed_le continuous_const hcont13)
  have hc2 : IsClosed M2 :=
    (isClosed_le hcont_re continuous_const).inter
      ((isClosed_le hcont13 continuous_const).inter (isClosed_le continuous_const hcont23))
  have hc3 : IsClosed M3 :=
    (isClosed_le hcont_re continuous_const).inter
      ((isClosed_le hcont13 continuous_const).inter (isClosed_le hcont23 continuous_const))
  have heq1 : Set.EqOn W_M (fun z => gM1 • z) M1 := by
    intro z hz; rw [W_M, ite_eq_left hz.2]
  have heq2 : Set.EqOn W_M (fun z => gM2 • z) M2 := by
    intro z hz
    rcases eq_or_lt_of_le hz.2.1 with h13 | h13
    · rw [W_M, ite_eq_left (le_of_eq h13.symm)]
      exact eq_gM1_gM2_of_norm h13
    · rcases eq_or_lt_of_le hz.2.2 with h23 | h23
      · rw [W_M, ite_eq_right (not_le.mpr h13), ite_eq_left (le_of_eq h23.symm)]
        exact eq_gM3_gM2_of_norm h23.symm
      · rw [W_M, ite_eq_right (not_le.mpr h13), ite_eq_right (not_le.mpr h23)]
  have heq3 : Set.EqOn W_M (fun z => gM3 • z) M3 := by
    intro z hz
    have h13_le : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 :=
      (h13_le_23 hz.1).trans hz.2.2
    rcases eq_or_lt_of_le h13_le with h13 | h13
    · have h23_eq : ‖(z : ℂ) - 2 / 3‖ = 1 / 3 :=
        le_antisymm hz.2.2 (h13 ▸ h13_le_23 hz.1)
      rw [W_M, ite_eq_left (le_of_eq h13.symm), eq_gM1_gM2_of_norm h13,
        ← eq_gM3_gM2_of_norm h23_eq]
    · rw [W_M, ite_eq_right (not_le.mpr h13), ite_eq_left hz.2.2]
  have hM12 : ContinuousOn W_M (M1 ∪ M2) :=
    ((continuous_const_smul gM1).continuousOn.congr heq1).union_of_isClosed
      ((continuous_const_smul gM2).continuousOn.congr heq2) hc1 hc2
  have hM123 : ContinuousOn W_M (M1 ∪ M2 ∪ M3) :=
    hM12.union_of_isClosed ((continuous_const_smul gM3).continuousOn.congr heq3)
      (hc1.union hc2) hc3
  refine hM123.mono ?_
  intro z hz
  by_cases h1 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖
  · exact Or.inl (Or.inl ⟨hz, h1⟩)
  · push Not at h1
    by_cases h2 : 1 / 3 ≤ ‖(z : ℂ) - 2 / 3‖
    · exact Or.inl (Or.inr ⟨hz, h1.le, h2⟩)
    · push Not at h2
      exact Or.inr ⟨hz, h1.le, h2.le⟩

theorem continuousOn_W_M_sigma : ContinuousOn W_M Sigma :=
  continuousOn_W_M_half.mono (fun _ hz => hz.1)

theorem continuous_W_L : Continuous W_L := by
  let K1a : Set UpperHalfPlane :=
    { z | 1 / 3 ≤ ‖(z : ℂ)‖ ∧ 1 / 6 ≤ z.re ∧ ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 }
  let K1b : Set UpperHalfPlane :=
    { z | 1 / 3 ≤ ‖(z : ℂ)‖ ∧ 1 / 6 ≤ z.re ∧ 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ }
  let K2b : Set UpperHalfPlane :=
    { z | 1 / 3 ≤ ‖(z : ℂ)‖ ∧ z.re ≤ 1 / 6 }
  let K2a : Set UpperHalfPlane :=
    { z | ‖(z : ℂ)‖ ≤ 1 / 3 ∧ 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ }
  let K3a : Set UpperHalfPlane :=
    { z | ‖(z : ℂ)‖ ≤ 1 / 3 ∧ ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 ∧ z.re ≤ 1 / 6 }
  let K3b : Set UpperHalfPlane :=
    { z | ‖(z : ℂ)‖ ≤ 1 / 3 ∧ ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 ∧ 1 / 6 ≤ z.re }
  have hcont0 : Continuous (fun u : UpperHalfPlane => ‖(u : ℂ)‖) :=
    continuous_norm.comp UpperHalfPlane.continuous_coe
  have hcont13 : Continuous (fun u : UpperHalfPlane => ‖(u : ℂ) - 1 / 3‖) :=
    continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const)
  have hcont_re : Continuous (fun u : UpperHalfPlane => u.re) := UpperHalfPlane.continuous_re
  have hc1a : IsClosed K1a :=
    (isClosed_le continuous_const hcont0).inter
      ((isClosed_le continuous_const hcont_re).inter (isClosed_le hcont13 continuous_const))
  have hc1b : IsClosed K1b :=
    (isClosed_le continuous_const hcont0).inter
      ((isClosed_le continuous_const hcont_re).inter (isClosed_le continuous_const hcont13))
  have hc2b : IsClosed K2b :=
    (isClosed_le continuous_const hcont0).inter (isClosed_le hcont_re continuous_const)
  have hc2a : IsClosed K2a :=
    (isClosed_le hcont0 continuous_const).inter (isClosed_le continuous_const hcont13)
  have hc3a : IsClosed K3a :=
    (isClosed_le hcont0 continuous_const).inter
      ((isClosed_le hcont13 continuous_const).inter (isClosed_le hcont_re continuous_const))
  have hc3b : IsClosed K3b :=
    (isClosed_le hcont0 continuous_const).inter
      ((isClosed_le hcont13 continuous_const).inter (isClosed_le continuous_const hcont_re))
  have heq1a : Set.EqOn W_L (fun z => gL1a • z) K1a := by
    intro z hz; rw [W_L, ite_eq_left hz.1, ite_eq_left hz.2.1, ite_eq_left hz.2.2]
  have heq1b : Set.EqOn W_L (fun z => gL1b • z) K1b := by
    intro z hz
    rcases eq_or_lt_of_le hz.2.2 with h13 | h13
    · rw [W_L, ite_eq_left hz.1, ite_eq_left hz.2.1, ite_eq_left (le_of_eq h13.symm)]
      exact eq_gL1a_gL1b_of_norm h13.symm
    · rw [W_L, ite_eq_left hz.1, ite_eq_left hz.2.1, ite_eq_right (not_le.mpr h13)]
  have heq2b : Set.EqOn W_L (fun z => gL2b • z) K2b := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with hre | hre
    · have h13_ge : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ := by
        have heq_norm : ‖(z : ℂ)‖ = ‖(z : ℂ) - 1 / 3‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_third_sq,
            hre]
          ring
        exact heq_norm ▸ hz.1
      rcases eq_or_lt_of_le h13_ge with h13 | h13
      · have h0_eq : ‖(z : ℂ)‖ = 1 / 3 := by
          have heq_norm : ‖(z : ℂ)‖ = ‖(z : ℂ) - 1 / 3‖ := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_third_sq,
              hre]
            ring
          exact heq_norm.trans h13.symm
        rw [W_L, ite_eq_left hz.1, ite_eq_left (le_of_eq hre.symm),
          ite_eq_left (le_of_eq h13.symm), eq_gL1a_gL2a_of_norm_and_re h0_eq hre,
          ← eq_gL2b_gL2a_of_norm h0_eq]
      · rw [W_L, ite_eq_left hz.1, ite_eq_left (le_of_eq hre.symm),
          ite_eq_right (not_le.mpr h13)]
        exact eq_gL1b_gL2b_of_re hre
    · rw [W_L, ite_eq_left hz.1, ite_eq_right (not_le.mpr hre)]
  have heq2a : Set.EqOn W_L (fun z => gL2a • z) K2a := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · have hre_le : z.re ≤ 1 / 6 := by
        have hsq0 : z.re ^ 2 + z.im ^ 2 = 1 / 9 := by rw [← coe_norm_sq, h0]; norm_num
        have hsq13 : 1 / 9 ≤ (z.re - 1 / 3) ^ 2 + z.im ^ 2 := by
          rw [← coe_norm_sub_one_third_sq]; nlinarith [hz.2]
        nlinarith
      rcases eq_or_lt_of_le hre_le with hre | hre
      · have h13_eq : ‖(z : ℂ) - 1 / 3‖ = 1 / 3 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), coe_norm_sub_one_third_sq]
          have hsq0 : z.re ^ 2 + z.im ^ 2 = 1 / 9 := by rw [← coe_norm_sq, h0]; norm_num
          rw [hre] at hsq0 ⊢; linarith
        rw [W_L, ite_eq_left (le_of_eq h0.symm), ite_eq_left (le_of_eq hre.symm),
          ite_eq_left (le_of_eq h13_eq)]
        exact eq_gL1a_gL2a_of_norm_and_re h0 hre
      · rw [W_L, ite_eq_left (le_of_eq h0.symm), ite_eq_right (not_le.mpr hre)]
        exact eq_gL2b_gL2a_of_norm h0
    · rw [W_L, ite_eq_right (not_le.mpr h0), ite_eq_left hz.2]
  have heq3a : Set.EqOn W_L (fun z => gL3a • z) K3a := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · have h13_eq : ‖(z : ℂ) - 1 / 3‖ = 1 / 3 := by
        have hle : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - 1 / 3‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_third_sq]
          have := hz.2.2; nlinarith
        exact le_antisymm hz.2.1 (h0 ▸ hle)
      rw [W_L, ite_eq_left (le_of_eq h0.symm)]
      have hre_eq : z.re = 1 / 6 := by
        have hsq0 : z.re ^ 2 + z.im ^ 2 = 1 / 9 := by rw [← coe_norm_sq, h0]; norm_num
        have hsq13 : (z.re - 1 / 3) ^ 2 + z.im ^ 2 = 1 / 9 := by
          rw [← coe_norm_sub_one_third_sq, h13_eq]; norm_num
        nlinarith
      rw [ite_eq_left (le_of_eq hre_eq.symm), ite_eq_left hz.2.1,
        eq_gL1a_gL2a_of_norm_and_re h0 hre_eq, eq_gL2a_gL3a_of_norm h13_eq]
    · rcases eq_or_lt_of_le hz.2.1 with h13 | h13
      · rw [W_L, ite_eq_right (not_le.mpr h0), ite_eq_left (le_of_eq h13.symm)]
        exact eq_gL2a_gL3a_of_norm h13
      · rw [W_L, ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h13),
          ite_eq_left hz.2.2]
  have heq3b : Set.EqOn W_L (fun z => gL3b • z) K3b := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · rw [W_L, ite_eq_left (le_of_eq h0.symm), ite_eq_left hz.2.2, ite_eq_left hz.2.1]
      exact eq_gL1a_gL3b_of_norm h0
    · rcases eq_or_lt_of_le hz.2.1 with h13 | h13
      · have hre_eq : z.re = 1 / 6 := by
          have hsq0 : z.re ^ 2 + z.im ^ 2 < 1 / 9 := by
            rw [← coe_norm_sq]; nlinarith [norm_nonneg (z : ℂ)]
          have hsq13 : (z.re - 1 / 3) ^ 2 + z.im ^ 2 = 1 / 9 := by
            rw [← coe_norm_sub_one_third_sq, h13]; norm_num
          have := hz.2.2; nlinarith
        rw [W_L, ite_eq_right (not_le.mpr h0), ite_eq_left (le_of_eq h13.symm),
          eq_gL2a_gL3a_of_norm h13, eq_gL3a_gL3b_of_re hre_eq]
      · rcases eq_or_lt_of_le hz.2.2 with hre | hre
        · rw [W_L, ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h13),
            ite_eq_left (le_of_eq hre.symm)]
          exact eq_gL3a_gL3b_of_re hre.symm
        · rw [W_L, ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h13),
            ite_eq_right (not_le.mpr hre)]
  have h1ab : ContinuousOn W_L (K1a ∪ K1b) :=
    ((continuous_const_smul gL1a).continuousOn.congr heq1a).union_of_isClosed
      ((continuous_const_smul gL1b).continuousOn.congr heq1b) hc1a hc1b
  have h12b : ContinuousOn W_L (K1a ∪ K1b ∪ K2b) :=
    h1ab.union_of_isClosed ((continuous_const_smul gL2b).continuousOn.congr heq2b)
      (hc1a.union hc1b) hc2b
  have h12ba : ContinuousOn W_L (K1a ∪ K1b ∪ K2b ∪ K2a) :=
    h12b.union_of_isClosed ((continuous_const_smul gL2a).continuousOn.congr heq2a)
      ((hc1a.union hc1b).union hc2b) hc2a
  have h12ba3a : ContinuousOn W_L (K1a ∪ K1b ∪ K2b ∪ K2a ∪ K3a) :=
    h12ba.union_of_isClosed ((continuous_const_smul gL3a).continuousOn.congr heq3a)
      (((hc1a.union hc1b).union hc2b).union hc2a) hc3a
  have hU : ContinuousOn W_L (K1a ∪ K1b ∪ K2b ∪ K2a ∪ K3a ∪ K3b) :=
    h12ba3a.union_of_isClosed ((continuous_const_smul gL3b).continuousOn.congr heq3b)
      ((((hc1a.union hc1b).union hc2b).union hc2a).union hc3a) hc3b
  refine continuousOn_univ.mp (hU.mono fun z _ => ?_)
  by_cases h1 : 1 / 3 ≤ ‖(z : ℂ)‖
  · by_cases h3 : 1 / 6 ≤ z.re
    · by_cases h2 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h3, h2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h3, le_of_not_ge h2⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, le_of_not_ge h3⟩)))
  · push Not at h1
    by_cases h2 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖
    · exact Or.inl (Or.inl (Or.inr ⟨h1.le, h2⟩))
    · push Not at h2
      by_cases h3 : z.re ≤ 1 / 6
      · exact Or.inl (Or.inr ⟨h1.le, h2.le, h3⟩)
      · exact Or.inr ⟨h1.le, h2.le, le_of_not_ge h3⟩

end Papers.arxiv_2505_03749
