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

public import «Papers».arxiv_2505_03749.HyperbolicNonIncreasing

/-!
# Exact LE3 Orbit of the Equilateral Triangle `z_eq` (Lemma 2)

Formalizes the exact orbit decomposition `orbit zEq = (orbit zEq ∩ CUnion) ∪ S10True`
(repaired Lemma 2 `\label{Lemma:orbit}`), proves `zGammaPrime ∈ orbit zEq`, and provides
compiling disproofs showing that the literal `S10Paper` coordinates (`Manuscript.tex`
lines 226–228) are not disjoint from `CUnion` and cannot satisfy `orbit zEq = C ∪ S10Paper`
for any `C ⊆ CUnion`.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### The ten orbit points outside `C₁ ∪ C₂ ∪ C₃` -/

@[simp] private noncomputable def eqP1 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 2) (by norm_num)
@[simp] private noncomputable def eqP2 : UpperHalfPlane := mkSqrt3 (1 / 14) (3 / 14) (by norm_num)
@[simp] private noncomputable def eqP3 : UpperHalfPlane := mkSqrt3 (1 / 6) (1 / 6) (by norm_num)
@[simp] private noncomputable def eqP4 : UpperHalfPlane := mkSqrt3 (5 / 26) (3 / 26) (by norm_num)
@[simp] private noncomputable def eqP5 : UpperHalfPlane := mkSqrt3 (13 / 42) (1 / 14) (by norm_num)
@[simp] private noncomputable def eqP6 : UpperHalfPlane := mkSqrt3 (5 / 14) (1 / 14) (by norm_num)
@[simp] private noncomputable def eqP7 : UpperHalfPlane := mkSqrt3 (7 / 18) (1 / 18) (by norm_num)
@[simp] private noncomputable def eqP8 : UpperHalfPlane := mkSqrt3 (29 / 62) (3 / 62) (by norm_num)
@[simp] private noncomputable def eqP9 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 18) (by norm_num)
@[simp] private noncomputable def eqP10 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 6) (by norm_num)

private lemma eqP1_eq_zEq : eqP1 = zEq := by
  apply UpperHalfPlane.ext; apply Complex.ext <;> simp [mkSqrt3, zEq]; ring

private lemma eqP8_eq_zGammaPrime : eqP8 = zGammaPrime := by
  apply UpperHalfPlane.ext; apply Complex.ext <;> simp [mkSqrt3, zGammaPrime]; ring

@[simp] private lemma mkSqrt3_norm_sq (x y : ℝ) (hy : 0 < y) :
    ‖(mkSqrt3 x y hy : ℂ)‖ ^ 2 = x ^ 2 + 3 * y ^ 2 := by
  rw [coe_norm_sq, mkSqrt3_re, mkSqrt3_im]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma mkSqrt3_norm_sub_rat_sq (x y r : ℝ) (hy : 0 < y) :
    ‖(mkSqrt3 x y hy : ℂ) - (r : ℂ)‖ ^ 2 = (x - r) ^ 2 + 3 * y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, UpperHalfPlane.coe_re, Complex.ofReal_re, mkSqrt3_re,
    Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, mkSqrt3_im, sub_zero, sq]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

@[simp] private lemma mkSqrt3_norm_sub_one_third_sq (x y : ℝ) (hy : 0 < y) :
    ‖(mkSqrt3 x y hy : ℂ) - 3⁻¹‖ ^ 2 = (x - 1 / 3) ^ 2 + 3 * y ^ 2 := by
  simpa using mkSqrt3_norm_sub_rat_sq x y (1 / 3) hy

@[simp] private lemma mkSqrt3_norm_sub_two_thirds_sq (x y : ℝ) (hy : 0 < y) :
    ‖(mkSqrt3 x y hy : ℂ) - 2 / 3‖ ^ 2 = (x - 2 / 3) ^ 2 + 3 * y ^ 2 := by
  simpa using mkSqrt3_norm_sub_rat_sq x y (2 / 3) hy

private lemma sqrt_three_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
  rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt_three_lt : Real.sqrt 3 < (1733 : ℝ) / 1000 := by
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

private lemma mkSqrt3_mem_C1 {x y : ℝ} {hy : 0 < y}
    (h : (x - 1 / 3) ^ 2 + 3 * y ^ 2 + 1 / 4 - y * (1732 / 1000) ≤ 1 / 36) :
    mkSqrt3 x y hy ∈ C1 := by
  rw [mem_C1_iff, mkSqrt3_re, mkSqrt3_im]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt : y * (1732 / 1000) < y * Real.sqrt 3 :=
    mul_lt_mul_of_pos_left sqrt_three_gt hy
  nlinarith

private lemma mkSqrt3_mem_C2 {x y : ℝ} {hy : 0 < y}
    (h : (x - 1 / 3) ^ 2 + 3 * y ^ 2 + 1 / 16 - y * (1732 / 1000) / 2 ≤ 1 / 144) :
    mkSqrt3 x y hy ∈ C2 := by
  rw [mem_C2_iff, mkSqrt3_re, mkSqrt3_im]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt : y * (1732 / 1000) < y * Real.sqrt 3 :=
    mul_lt_mul_of_pos_left sqrt_three_gt hy
  nlinarith

private lemma mkSqrt3_ext_of_div {w : UpperHalfPlane} {num den : ℂ} {x' y' : ℝ} {hy' : 0 < y'}
    (hw : (w : ℂ) = num / den) (hden : den ≠ 0)
    (heq : num = (mkSqrt3 x' y' hy' : ℂ) * den) :
    w = mkSqrt3 x' y' hy' := by
  apply UpperHalfPlane.ext
  rw [hw, div_eq_iff hden]
  exact heq

/-! ### Exact transition table of `W_L`, `W_M`, `W_R` on `S10True` -/

private lemma W_L_eqP1 : W_L eqP1 = eqP3 := by
  have h1 : 1 / 3 ≤ ‖(eqP1 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP1.re := by simp [eqP1]; norm_num
  have h2 : 1 / 3 < ‖(eqP1 : ℂ) - 1 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1b h1 h3 h2)
    (mul_ne_zero (by norm_num) (star_ne_zero.mpr (coe_ne_zero eqP1))) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP1 : W_M eqP1 = eqP2 := by
  have h1 : 1 / 3 ≤ ‖(eqP1 : ℂ) - 1 / 3‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have hden : 2 - 3 * (eqP1 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_M_of_ge h1) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_R_eqP1 : W_R eqP1 = eqP3 := by
  have h : 1 / 3 < ‖(eqP1 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one eqP1).symm)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP2_mem_C1 : W_L eqP2 ∈ C1 := by
  have h1 : 1 / 3 ≤ ‖(eqP2 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : eqP2.re < 1 / 6 := by simp; norm_num
  have hden : 1 - 3 * (eqP2 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have heq : W_L eqP2 = mkSqrt3 (11 / 26) (9 / 26) (by norm_num) := by
    refine mkSqrt3_ext_of_div (coe_W_L_2b h1 h3) hden ?_
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith
  rw [heq]
  exact mkSqrt3_mem_C1 (by norm_num)

private lemma W_M_eqP2_mem_C2 : W_M eqP2 ∈ C2 := by
  have h1 : 1 / 3 ≤ ‖(eqP2 : ℂ) - 1 / 3‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have hden : 2 - 3 * (eqP2 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have heq : W_M eqP2 = mkSqrt3 (25 / 62) (9 / 62) (by norm_num) := by
    refine mkSqrt3_ext_of_div (coe_W_M_of_ge h1) hden ?_
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith
  rw [heq]
  exact mkSqrt3_mem_C2 (by norm_num)

private lemma W_R_eqP2 : W_R eqP2 = eqP5 := by
  have h : 1 / 3 < ‖(eqP2 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one eqP2).symm)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP3 : W_L eqP3 = eqP1 := by
  have h1 : 1 / 3 ≤ ‖(eqP3 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP3.re := by simp
  have h2 : ‖(eqP3 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP3)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP3 : W_M eqP3 = eqP10 := by
  have h1 : 1 / 3 ≤ ‖(eqP3 : ℂ) - 1 / 3‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have hden : 2 - 3 * (eqP3 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_M_of_ge h1) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_R_eqP3 : W_R eqP3 = eqP6 := by
  have h : 1 / 3 < ‖(eqP3 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one eqP3).symm)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP4_mem_C1 : W_L eqP4 ∈ C1 := by
  have h1 : ‖(eqP4 : ℂ)‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : ‖(eqP4 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h3 : 1 / 6 < eqP4.re := by simp; norm_num
  have heq : W_L eqP4 = mkSqrt3 (11 / 26) (9 / 26) (by norm_num) := by
    apply UpperHalfPlane.ext
    rw [coe_W_L_3b h1 h2 h3]
    apply Complex.ext <;> simp [mkSqrt3] <;> ring
  rw [heq]
  exact mkSqrt3_mem_C1 (by norm_num)

private lemma W_M_eqP4_mem_C2 : W_M eqP4 ∈ C2 := by
  have h1 : ‖(eqP4 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : 1 / 3 < ‖(eqP4 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have hden : 3 * star (eqP4 : ℂ) - 2 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have heq : W_M eqP4 = mkSqrt3 (25 / 62) (9 / 62) (by norm_num) := by
    refine mkSqrt3_ext_of_div (coe_W_M_of_mid h1 h2) hden ?_
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith
  rw [heq]
  exact mkSqrt3_mem_C2 (by norm_num)

private lemma W_R_eqP4 : W_R eqP4 = eqP7 := by
  have h : 1 / 3 < ‖(eqP4 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one eqP4).symm)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP5 : W_L eqP5 = eqP2 := by
  have h1 : 1 / 3 ≤ ‖(eqP5 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP5.re := by simp; norm_num
  have h2 : ‖(eqP5 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP5)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP5 : W_M eqP5 = eqP3 := by
  have h1 : ‖(eqP5 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : 1 / 3 < ‖(eqP5 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have hden : 3 * star (eqP5 : ℂ) - 2 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_M_of_mid h1 h2) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_R_eqP5 : W_R eqP5 = eqP8 := by
  have h : 1 / 3 < ‖(eqP5 : ℂ) - 2 / 3‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one eqP5).symm)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP6 : W_L eqP6 = eqP3 := by
  have h1 : 1 / 3 ≤ ‖(eqP6 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP6.re := by simp; norm_num
  have h2 : ‖(eqP6 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP6)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP6 : W_M eqP6 = eqP2 := by
  have h1 : ‖(eqP6 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : ‖(eqP6 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  apply UpperHalfPlane.ext
  rw [coe_W_M_of_le h1 h2]
  apply Complex.ext <;> simp [mkSqrt3] <;> ring

private lemma W_R_eqP6 : W_R eqP6 = eqP9 := by
  have h : ‖(eqP6 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have hden : 3 * star (eqP6 : ℂ) - 3 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_R_of_le h) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP7 : W_L eqP7 = eqP4 := by
  have h1 : 1 / 3 ≤ ‖(eqP7 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP7.re := by simp; norm_num
  have h2 : ‖(eqP7 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP7)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP7 : W_M eqP7 = eqP3 := by
  have h1 : ‖(eqP7 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : ‖(eqP7 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  apply UpperHalfPlane.ext
  rw [coe_W_M_of_le h1 h2]
  apply Complex.ext <;> simp [mkSqrt3] <;> ring

private lemma W_R_eqP7 : W_R eqP7 = eqP8 := by
  have h : ‖(eqP7 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have hden : 3 * star (eqP7 : ℂ) - 3 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_R_of_le h) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP8 : W_L eqP8 = eqP5 := by
  have h1 : 1 / 3 ≤ ‖(eqP8 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP8.re := by simp; norm_num
  have h2 : ‖(eqP8 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP8)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP8_mem_C2 : W_M eqP8 ∈ C2 := by
  have h1 : ‖(eqP8 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : ‖(eqP8 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have heq : W_M eqP8 = mkSqrt3 (25 / 62) (9 / 62) (by norm_num) := by
    apply UpperHalfPlane.ext
    rw [coe_W_M_of_le h1 h2]
    apply Complex.ext <;> simp [mkSqrt3] <;> ring
  rw [heq]
  exact mkSqrt3_mem_C2 (by norm_num)

private lemma W_R_eqP8 : W_R eqP8 = eqP7 := by
  have h : ‖(eqP8 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have hden : 3 * star (eqP8 : ℂ) - 3 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_R_of_le h) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP9 : W_L eqP9 = eqP6 := by
  have h1 : 1 / 3 ≤ ‖(eqP9 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP9.re := by simp; norm_num
  have h2 : ‖(eqP9 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP9)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP9 : W_M eqP9 = eqP10 := by
  have h1 : ‖(eqP9 : ℂ) - 1 / 3‖ < 1 / 3 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have h2 : ‖(eqP9 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  apply UpperHalfPlane.ext
  rw [coe_W_M_of_le h1 h2]
  apply Complex.ext <;> simp [mkSqrt3] <;> ring

private lemma W_R_eqP9 : W_R eqP9 = eqP6 := by
  have h : ‖(eqP9 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have hden : 3 * star (eqP9 : ℂ) - 3 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_R_of_le h) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_L_eqP10 : W_L eqP10 = eqP10 := by
  have h1 : 1 / 3 ≤ ‖(eqP10 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have h3 : 1 / 6 ≤ eqP10.re := by simp; norm_num
  have h2 : ‖(eqP10 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  refine mkSqrt3_ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero eqP10)) ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_M_eqP10 : W_M eqP10 = eqP1 := by
  have h1 : 1 / 3 ≤ ‖(eqP10 : ℂ) - 1 / 3‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; simp; norm_num
  have hden : 2 - 3 * (eqP10 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_M_of_ge h1) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

private lemma W_R_eqP10 : W_R eqP10 = eqP10 := by
  have h : ‖(eqP10 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]; simp; norm_num
  have hden : 3 * star (eqP10 : ℂ) - 3 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine mkSqrt3_ext_of_div (coe_W_R_of_le h) hden ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [mkSqrt3] <;> nlinarith

/-! ### Repaired Lemma 2 (`Lemma:orbit`) and disproof of verbatim `S10Paper` -/

theorem S10True_subset_orbit_zEq : S10True ⊆ orbit zEq := by
  have h1 : eqP1 ∈ orbit zEq := eqP1_eq_zEq ▸ self_mem_orbit zEq
  have h2 : eqP2 ∈ orbit zEq := W_M_eqP1 ▸ wM_mem_orbit h1
  have h3 : eqP3 ∈ orbit zEq := W_L_eqP1 ▸ wL_mem_orbit h1
  have h5 : eqP5 ∈ orbit zEq := W_R_eqP2 ▸ wR_mem_orbit h2
  have h6 : eqP6 ∈ orbit zEq := W_R_eqP3 ▸ wR_mem_orbit h3
  have h8 : eqP8 ∈ orbit zEq := W_R_eqP5 ▸ wR_mem_orbit h5
  have h7 : eqP7 ∈ orbit zEq := W_R_eqP8 ▸ wR_mem_orbit h8
  have h4 : eqP4 ∈ orbit zEq := W_L_eqP7 ▸ wL_mem_orbit h7
  have h9 : eqP9 ∈ orbit zEq := W_R_eqP6 ▸ wR_mem_orbit h6
  have h10 : eqP10 ∈ orbit zEq := W_M_eqP3 ▸ wM_mem_orbit h3
  intro z hz
  simp only [S10True, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

theorem zGammaPrime_mem_orbit_zEq : zGammaPrime ∈ orbit zEq := by
  rw [← eqP8_eq_zGammaPrime]
  apply S10True_subset_orbit_zEq
  simp [S10True, eqP8]

theorem orbit_zEq_subset_CUnion_union_S10True : orbit zEq ⊆ CUnion ∪ S10True := by
  have h1 : eqP1 ∈ S10True := by simp [S10True, eqP1]
  have h2 : eqP2 ∈ S10True := by simp [S10True, eqP2]
  have h3 : eqP3 ∈ S10True := by simp [S10True, eqP3]
  have h4 : eqP4 ∈ S10True := by simp [S10True, eqP4]
  have h5 : eqP5 ∈ S10True := by simp [S10True, eqP5]
  have h6 : eqP6 ∈ S10True := by simp [S10True, eqP6]
  have h7 : eqP7 ∈ S10True := by simp [S10True, eqP7]
  have h8 : eqP8 ∈ S10True := by simp [S10True, eqP8]
  have h9 : eqP9 ∈ S10True := by simp [S10True, eqP9]
  have h10 : eqP10 ∈ S10True := by simp [S10True, eqP10]
  intro w hw
  induction hw with
  | refl => exact Or.inr (eqP1_eq_zEq ▸ h1)
  | tail hw' hstep ih =>
    have hw'_sig : _ ∈ Sigma := orbit_subset_sigma zEq_mem_sigma hw'
    rcases ih with hc | hs
    · left
      rcases hstep with rfl | rfl | rfl
      · exact W_L_mem_CUnion hw'_sig hc
      · exact W_M_mem_CUnion hw'_sig hc
      · exact W_R_mem_CUnion hw'_sig hc
    · simp only [S10True, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP1 ▸ h3)
        · exact Or.inr (W_M_eqP1 ▸ h2)
        · exact Or.inr (W_R_eqP1 ▸ h3)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl W_L_eqP2_mem_C1))
        · exact Or.inl (Or.inl (Or.inr W_M_eqP2_mem_C2))
        · exact Or.inr (W_R_eqP2 ▸ h5)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP3 ▸ h1)
        · exact Or.inr (W_M_eqP3 ▸ h10)
        · exact Or.inr (W_R_eqP3 ▸ h6)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl W_L_eqP4_mem_C1))
        · exact Or.inl (Or.inl (Or.inr W_M_eqP4_mem_C2))
        · exact Or.inr (W_R_eqP4 ▸ h7)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP5 ▸ h2)
        · exact Or.inr (W_M_eqP5 ▸ h3)
        · exact Or.inr (W_R_eqP5 ▸ h8)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP6 ▸ h3)
        · exact Or.inr (W_M_eqP6 ▸ h2)
        · exact Or.inr (W_R_eqP6 ▸ h9)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP7 ▸ h4)
        · exact Or.inr (W_M_eqP7 ▸ h3)
        · exact Or.inr (W_R_eqP7 ▸ h8)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP8 ▸ h5)
        · exact Or.inl (Or.inl (Or.inr W_M_eqP8_mem_C2))
        · exact Or.inr (W_R_eqP8 ▸ h7)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP9 ▸ h6)
        · exact Or.inr (W_M_eqP9 ▸ h10)
        · exact Or.inr (W_R_eqP9 ▸ h6)
      · rcases hstep with rfl | rfl | rfl
        · exact Or.inr (W_L_eqP10 ▸ h10)
        · exact Or.inr (W_M_eqP10 ▸ h1)
        · exact Or.inr (W_R_eqP10 ▸ h10)

/-- Repaired Lemma 2 (`\label{Lemma:orbit}`): `Γ_eq = (Γ_eq ∩ (C₁ ∪ C₂ ∪ C₃)) ∪ S₁₀`. -/
theorem orbit_zEq_eq : orbit zEq = (orbit zEq ∩ CUnion) ∪ S10True := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases orbit_zEq_subset_CUnion_union_S10True hz with hc | hs
    · exact Or.inl ⟨hz, hc⟩
    · exact Or.inr hs
  · intro z hz
    rcases hz with ⟨hz_orb, _⟩ | hs
    · exact hz_orb
    · exact S10True_subset_orbit_zEq hs

/-- Compiling counterexample to the literal text of `Manuscript.tex` lines 226–228 (`Lemma:orbit`):
the misprinted point `13/42 + (3√3/14)i ∈ S10Paper` actually lies inside `C₁ ⊆ CUnion` (and is not
in the true external set `S10True`), so `S10Paper` is not disjoint from `CUnion`. -/
theorem erratum_S10Paper_not_disjoint_CUnion : ¬ Disjoint S10Paper CUnion := by
  rw [Set.not_disjoint_iff]
  refine ⟨mkSqrt3 (13 / 42) (3 / 14) (by norm_num), ?_, ?_⟩
  · simp only [S10Paper, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
  · left; left
    exact mkSqrt3_mem_C1 (by norm_num)

private lemma mkSqrt3_not_mem_CUnion {x y : ℝ} {hy : 0 < y}
    (h1 : (x - 1 / 3) ^ 2 + 3 * y ^ 2 + 1 / 4 - y * (1733 / 1000) > 1 / 36)
    (h2 : (x - 1 / 3) ^ 2 + 3 * y ^ 2 + 1 / 16 - y * (1733 / 1000) / 2 > 1 / 144)
    (h3 : (x - 4 / 9) ^ 2 + 3 * y ^ 2 + 1 / 36 - y * (1733 / 1000) / 3 > 1 / 324) :
    mkSqrt3 x y hy ∉ CUnion := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : y * Real.sqrt 3 < y * (1733 / 1000) :=
    mul_lt_mul_of_pos_left sqrt_three_lt hy
  rintro ((hc1 | hc2) | hc3)
  · rw [mem_C1_iff, mkSqrt3_re, mkSqrt3_im] at hc1; nlinarith
  · rw [mem_C2_iff, mkSqrt3_re, mkSqrt3_im] at hc2; nlinarith
  · rw [mem_C3_iff, mkSqrt3_re, mkSqrt3_im] at hc3; nlinarith

/-- The ten points of `S10True` lie strictly outside `CUnion = C₁ ∪ C₂ ∪ C₃`. -/
theorem disjoint_CUnion_S10True : Disjoint CUnion S10True := by
  rw [Set.disjoint_left]
  intro z hz_c hz_s
  simp only [S10True, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_s
  rcases hz_s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c
  · exact mkSqrt3_not_mem_CUnion (by norm_num) (by norm_num) (by norm_num) hz_c

/-- Disproof of the literal `Manuscript.tex:217–236` (`Lemma:orbit`) claim for `S10Paper`:
no subset `C ⊆ C₁ ∪ C₂ ∪ C₃` satisfies `orbit zEq = C ∪ S10Paper`, because
`eqP5 = 13/42 + (√3/14)i ∈ orbit zEq` lies outside `CUnion ∪ S10Paper`. -/
theorem erratum_S10Paper_ne_orbit_zEq :
    ¬ ∃ C ⊆ CUnion, orbit zEq = C ∪ S10Paper := by
  rintro ⟨C, hC_sub, heq⟩
  have hp5_orb : eqP5 ∈ orbit zEq :=
    S10True_subset_orbit_zEq (by simp [S10True, eqP5])
  rw [heq] at hp5_orb
  rcases hp5_orb with hp5_C | hp5_paper
  · exact (Set.disjoint_left.mp disjoint_CUnion_S10True) (hC_sub hp5_C)
      (by simp [S10True, eqP5])
  · simp only [S10Paper, Set.mem_insert_iff, Set.mem_singleton_iff] at hp5_paper
    rcases hp5_paper with h | h | h | h | h | h | h | h | h | h <;>
      · have hi := congrArg UpperHalfPlane.im h
        simp only [eqP5, mkSqrt3_im] at hi
        have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
        nlinarith

end Papers.arxiv_2505_03749
