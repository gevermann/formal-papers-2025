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

public import «Papers».arxiv_2505_03749.Defs

/-!
# Geometry of `Σ`, Ordered Angles, and Hyperbolic Circles `C₁, C₂, C₃`

Establishes coordinate bounds on `Sigma`, ordered triangle angle identities (`alpha_pos`,
`α ≤ β ≤ γ`, law of cosines, cotangent formula, `π / 3 ≤ γ`), and Euclidean circle
characterizations of `C₁`, `C₂`, `C₃`.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Basic geometric properties of `Sigma` -/

lemma coe_norm_sq (z : UpperHalfPlane) : ‖(z : ℂ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

lemma coe_norm_sub_one_sq (z : UpperHalfPlane) :
    ‖(z : ℂ) - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

lemma coe_norm_sub_ofReal_sq (z : UpperHalfPlane) (a : ℝ) :
    ‖(z : ℂ) - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

lemma re_nonneg_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) : 0 ≤ z.re := by
  have h1 : ‖(z : ℂ) - 1‖ ^ 2 ≤ 1 := by
    have := hz.2
    nlinarith [norm_nonneg ((z : ℂ) - 1)]
  rw [coe_norm_sub_one_sq] at h1
  have hy : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
  nlinarith

lemma norm_le_norm_sub_one_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) :
    ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - 1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_sq]
  have hx := hz.1
  nlinarith

lemma norm_le_one_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) : ‖(z : ℂ)‖ ≤ 1 :=
  (norm_le_norm_sub_one_of_mem_sigma hz).trans hz.2

lemma im_le_sqrt_three_div_two_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) :
    z.im ≤ Real.sqrt 3 / 2 := by
  have hx0 : 0 ≤ z.re := re_nonneg_of_mem_sigma hz
  have hx1 : z.re ≤ 1 / 2 := hz.1
  have h1 : ‖(z : ℂ) - 1‖ ^ 2 ≤ 1 := by
    have := hz.2
    nlinarith [norm_nonneg ((z : ℂ) - 1)]
  rw [coe_norm_sub_one_sq] at h1
  have hy2 : z.im ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  nlinarith [z.im_pos, Real.sqrt_nonneg 3]

lemma isClosed_sigma : IsClosed Sigma := by
  have h1 : IsClosed { z : UpperHalfPlane | z.re ≤ 1 / 2 } :=
    isClosed_le UpperHalfPlane.continuous_re continuous_const
  have h2 : IsClosed { z : UpperHalfPlane | ‖(z : ℂ) - 1‖ ≤ 1 } :=
    isClosed_le (continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const))
      continuous_const
  exact h1.inter h2

lemma zEq_mem_sigma : zEq ∈ Sigma := by
  refine ⟨by simp, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
  simp only [zEq_re, zEq_im, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

lemma zRight_mem_sigma : zRight ∈ Sigma := by
  refine ⟨by simp, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
  simp only [zRight_re, zRight_im]
  norm_num

lemma zGammaPrime_mem_sigma : zGammaPrime ∈ Sigma := by
  refine ⟨by simp; norm_num, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
  simp only [zGammaPrime_re, zGammaPrime_im, div_pow, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

lemma omega1_mem_sigma : omega1 ∈ Sigma := by
  refine ⟨by simp; norm_num, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
  simp only [omega1_re, one_div, omega1_im, one_pow]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma omega2_mem_sigma : omega2 ∈ Sigma := by
  refine ⟨by simp; norm_num, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
  simp only [omega2_re, one_div, omega2_im, one_pow]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma omega3_mem_sigma : omega3 ∈ Sigma := by
  refine ⟨by simp; norm_num, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
  simp only [omega3_re, omega3_im, one_pow]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Triangle angles `α ≤ β ≤ γ` on `UpperHalfPlane` and `Sigma` -/

lemma coe_ne_zero (z : UpperHalfPlane) : (z : ℂ) ≠ 0 := by
  intro h
  have : z.im = 0 := by rw [← UpperHalfPlane.coe_im, h]; simp
  linarith [z.im_pos]

lemma coe_ne_one (z : UpperHalfPlane) : (z : ℂ) ≠ 1 := by
  intro h
  have : z.im = 0 := by rw [← UpperHalfPlane.coe_im, h]; simp
  linarith [z.im_pos]

lemma not_collinear_triangle (z : UpperHalfPlane) :
    ¬ Collinear ℝ ({(0 : ℂ), 1, (z : ℂ)} : Set ℂ) := by
  rw [collinear_iff_of_mem (by simp : (0 : ℂ) ∈ _)]
  rintro ⟨v, hv⟩
  obtain ⟨t1, ht1⟩ := hv (1 : ℂ) (by simp)
  obtain ⟨tz, htz⟩ := hv (z : ℂ) (by simp)
  simp only [vadd_eq_add, add_zero] at ht1 htz
  have hv_im : v.im = 0 := by
    have : (1 : ℂ).im = t1 * v.im := by simpa using congrArg Complex.im ht1
    rw [Complex.one_im] at this
    rcases mul_eq_zero.mp this.symm with rfl | h
    · exfalso; rw [zero_smul] at ht1; exact one_ne_zero ht1
    · exact h
  have hz_im : z.im = 0 := by
    rw [Complex.real_smul] at htz
    have : (z : ℂ).im = tz * v.im := by simpa using congrArg Complex.im htz
    simpa [hv_im] using this
  linarith [z.im_pos]

lemma alpha_pos (z : UpperHalfPlane) : 0 < alpha z :=
  EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_triangle z)

lemma gamma_lt_pi (z : UpperHalfPlane) : gamma z < Real.pi := by
  refine EuclideanGeometry.angle_lt_pi_of_not_collinear ?_
  have hnc := not_collinear_triangle z
  have hset : ({(0 : ℂ), (z : ℂ), 1} : Set ℂ) = {(0 : ℂ), 1, (z : ℂ)} := by ext; simp; tauto
  rwa [hset]

lemma alpha_add_beta_add_gamma (z : UpperHalfPlane) :
    alpha z + beta z + gamma z = Real.pi := by
  rw [alpha_def, beta_def, gamma_def]
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (z : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [EuclideanGeometry.angle_comm (1 : ℂ) (z : ℂ) 0,
    EuclideanGeometry.angle_comm (z : ℂ) 0 1] at h
  linarith

lemma alpha_le_beta_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) :
    alpha z ≤ beta z := by
  rw [alpha_def, beta_def, EuclideanGeometry.angle_comm (0 : ℂ) 1 (z : ℂ),
    EuclideanGeometry.angle_comm (1 : ℂ) 0 (z : ℂ)]
  rw [EuclideanGeometry.angle_le_iff_dist_le (by
    have hnc := not_collinear_triangle z
    have hset : ({(z : ℂ), 0, 1} : Set ℂ) = {(0 : ℂ), 1, (z : ℂ)} := by ext; simp; tauto
    rwa [hset])]
  simpa [dist_zero_left, Complex.dist_eq] using norm_le_norm_sub_one_of_mem_sigma hz

lemma beta_le_gamma_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) :
    beta z ≤ gamma z := by
  rw [beta_def, gamma_def, EuclideanGeometry.angle_comm (0 : ℂ) (z : ℂ) 1]
  rw [EuclideanGeometry.angle_le_iff_dist_le (by
    have hnc := not_collinear_triangle z
    have hset : ({(1 : ℂ), (z : ℂ), 0} : Set ℂ) = {(0 : ℂ), 1, (z : ℂ)} := by ext; simp; tauto
    rwa [hset])]
  simpa [dist_zero_right, Complex.dist_eq, norm_sub_rev] using hz.2

lemma pi_div_three_le_gamma_of_mem_sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) :
    Real.pi / 3 ≤ gamma z := by
  have h1 := alpha_le_beta_of_mem_sigma hz
  have h2 := beta_le_gamma_of_mem_sigma hz
  have hsum := alpha_add_beta_add_gamma z
  linarith

lemma cos_gamma (z : UpperHalfPlane) :
    Real.cos (gamma z) =
      (‖(z : ℂ)‖ ^ 2 + ‖(z : ℂ) - 1‖ ^ 2 - 1) / (2 * ‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖) := by
  rw [gamma_def]
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (0 : ℂ) (z : ℂ) 1
  simp only [dist_zero_left, Complex.dist_eq, norm_one, norm_sub_rev] at hlaw
  have hz0 : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (coe_ne_zero z)
  have hz1 : ‖(z : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
  have hden : 2 * ‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖ ≠ 0 := by positivity
  rw [eq_div_iff hden]
  linarith [sq ‖(z : ℂ)‖, sq ‖(z : ℂ) - 1‖]

lemma gamma_eq_arccos (z : UpperHalfPlane) :
    gamma z = Real.arccos
      ((‖(z : ℂ)‖ ^ 2 + ‖(z : ℂ) - 1‖ ^ 2 - 1) / (2 * ‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖)) := by
  rw [← cos_gamma z, gamma_def, Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_le_pi _ _ _)]

lemma cos_gamma_cot_formula (z : UpperHalfPlane) :
    Real.cos (gamma z) =
      (z.im - z.re * (1 - z.re) / z.im) * (z.im / (‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖)) := by
  rw [cos_gamma, coe_norm_sq, coe_norm_sub_one_sq]
  have hy : z.im ≠ 0 := z.im_ne_zero
  have hz0 : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (coe_ne_zero z)
  have hz1 : ‖(z : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
  field_simp
  ring

lemma sin_gamma (z : UpperHalfPlane) :
    Real.sin (gamma z) = z.im / (‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖) := by
  have hpos : 0 ≤ Real.sin (gamma z) := by
    rw [gamma_def]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
  have hy : 0 < z.im := z.im_pos
  have hz0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (coe_ne_zero z)
  have hz1 : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
  rw [← sq_eq_sq₀ hpos (by positivity)]
  rw [Real.sin_sq, cos_gamma, coe_norm_sq, coe_norm_sub_one_sq]
  have hnsq : (‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖) ^ 2 =
      (z.re ^ 2 + z.im ^ 2) * ((z.re - 1) ^ 2 + z.im ^ 2) := by
    rw [mul_pow, coe_norm_sq, coe_norm_sub_one_sq]
  field_simp
  nlinarith

lemma cot_gamma (z : UpperHalfPlane) :
    Real.cos (gamma z) / Real.sin (gamma z) = z.im - z.re * (1 - z.re) / z.im := by
  rw [cos_gamma_cot_formula, sin_gamma]
  have hy : 0 < z.im := z.im_pos
  have hz0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (coe_ne_zero z)
  have hz1 : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
  have hs : z.im / (‖(z : ℂ)‖ * ‖(z : ℂ) - 1‖) ≠ 0 := by positivity
  exact mul_div_cancel_right₀ _ hs

lemma gamma_zEq : gamma zEq = Real.pi / 3 := by
  rw [gamma_eq_arccos, coe_norm_sq, coe_norm_sub_one_sq]
  have h1 : ‖(zEq : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sq]
    simp only [zEq_re, zEq_im, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have h2 : ‖(zEq : ℂ) - 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
    simp only [zEq_re, zEq_im, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  rw [h1, h2]
  have harg : ((zEq.re ^ 2 + zEq.im ^ 2) + ((zEq.re - 1) ^ 2 + zEq.im ^ 2) - 1) /
      (2 * 1 * 1) = 1 / 2 := by
    simp only [zEq_re, zEq_im, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  rw [harg, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

lemma gamma_zRight : gamma zRight = Real.pi / 2 := by
  rw [gamma_eq_arccos, coe_norm_sq, coe_norm_sub_one_sq]
  have harg : ((zRight.re ^ 2 + zRight.im ^ 2) + ((zRight.re - 1) ^ 2 + zRight.im ^ 2) - 1) /
      (2 * ‖(zRight : ℂ)‖ * ‖(zRight : ℂ) - 1‖) = 0 := by
    simp only [zRight_re, zRight_im]
    norm_num
  rw [harg, Real.arccos_zero]

lemma gamma_zGammaPrime : gamma zGammaPrime = Real.arccos (-5 / (2 * Real.sqrt 7)) := by
  rw [gamma_eq_arccos]
  congr 1
  have h1 : ‖(zGammaPrime : ℂ)‖ = Real.sqrt 7 / Real.sqrt 31 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), coe_norm_sq, div_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    simp only [zGammaPrime_re, zGammaPrime_im, div_pow, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have h2 : ‖(zGammaPrime : ℂ) - 1‖ = 3 / Real.sqrt 31 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), coe_norm_sub_one_sq, div_pow,
      Real.sq_sqrt (by norm_num)]
    simp only [zGammaPrime_re, zGammaPrime_im, div_pow, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  rw [h1, h2]
  have hs7 : Real.sqrt 7 ≠ 0 := by positivity
  have hs31 : Real.sqrt 31 ≠ 0 := by positivity
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h31 : Real.sqrt 31 * Real.sqrt 31 = 31 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

/-! ### Euclidean disk characterizations of `C₁`, `C₂`, `C₃` -/

lemma cosh_circleRadius : Real.cosh circleRadius = 3 * Real.sqrt 2 / 4 := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [circleRadius, Real.cosh_log hpos]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

lemma sinh_circleRadius : Real.sinh circleRadius = Real.sqrt 2 / 4 := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [circleRadius, Real.sinh_log hpos]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

lemma mem_C1_iff {z : UpperHalfPlane} :
    z ∈ C1 ↔ (z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2 ≤ (1 / 6) ^ 2 := by
  rw [C1, Metric.mem_closedBall, UpperHalfPlane.dist_le_iff_dist_coe_center_le,
    ← sq_le_sq₀ dist_nonneg (by
      have := omega1.im_pos
      have : 0 ≤ Real.sinh circleRadius := Real.sinh_nonneg_iff.mpr (Real.log_nonneg (by norm_num))
      positivity)]
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.center_re,
    UpperHalfPlane.center_im, omega1_re, omega1_im, cosh_circleRadius, sinh_circleRadius,
    Complex.sub_re, Complex.sub_im, sq]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 2 / 3 * (3 * Real.sqrt 2 / 4) = 1 / 2 := by nlinarith
  have hr : Real.sqrt 2 / 3 * (Real.sqrt 2 / 4) = 1 / 6 := by nlinarith
  rw [hc, hr]

lemma mem_C2_iff {z : UpperHalfPlane} :
    z ∈ C2 ↔ (z.re - 1 / 3) ^ 2 + (z.im - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 := by
  rw [C2, Metric.mem_closedBall, UpperHalfPlane.dist_le_iff_dist_coe_center_le,
    ← sq_le_sq₀ dist_nonneg (by
      have := omega2.im_pos
      have : 0 ≤ Real.sinh circleRadius := Real.sinh_nonneg_iff.mpr (Real.log_nonneg (by norm_num))
      positivity)]
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.center_re,
    UpperHalfPlane.center_im, omega2_re, omega2_im, cosh_circleRadius, sinh_circleRadius,
    Complex.sub_re, Complex.sub_im, sq]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 2 / 6 * (3 * Real.sqrt 2 / 4) = 1 / 4 := by nlinarith
  have hr : Real.sqrt 2 / 6 * (Real.sqrt 2 / 4) = 1 / 12 := by nlinarith
  rw [hc, hr]

lemma mem_C3_iff {z : UpperHalfPlane} :
    z ∈ C3 ↔ (z.re - 4 / 9) ^ 2 + (z.im - 1 / 6) ^ 2 ≤ (1 / 18) ^ 2 := by
  rw [C3, Metric.mem_closedBall, UpperHalfPlane.dist_le_iff_dist_coe_center_le,
    ← sq_le_sq₀ dist_nonneg (by
      have := omega3.im_pos
      have : 0 ≤ Real.sinh circleRadius := Real.sinh_nonneg_iff.mpr (Real.log_nonneg (by norm_num))
      positivity)]
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.center_re,
    UpperHalfPlane.center_im, omega3_re, omega3_im, cosh_circleRadius, sinh_circleRadius,
    Complex.sub_re, Complex.sub_im, sq]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 2 / 9 * (3 * Real.sqrt 2 / 4) = 1 / 6 := by nlinarith
  have hr : Real.sqrt 2 / 9 * (Real.sqrt 2 / 4) = 1 / 18 := by nlinarith
  rw [hc, hr]

lemma isClosed_CUnion : IsClosed CUnion :=
  (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).union Metric.isClosed_closedBall

lemma isCompact_C1 : IsCompact C1 := isCompact_closedBall _ _
lemma isCompact_C2 : IsCompact C2 := isCompact_closedBall _ _
lemma isCompact_C3 : IsCompact C3 := isCompact_closedBall _ _

lemma zRight_mem_C1 : zRight ∈ C1 := by
  rw [mem_C1_iff]
  simp only [zRight_re, zRight_im]
  norm_num

end Papers.arxiv_2505_03749
