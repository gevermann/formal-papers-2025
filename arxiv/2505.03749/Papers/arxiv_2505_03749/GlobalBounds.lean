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

public import «Papers».arxiv_2505_03749.OmegaOneInvariance
public import «Papers».arxiv_2505_03749.RegionOmegaTwo

/-!
# Global Angle Bound Across `Σ = Ω₁ ∪ Ω₂` and Hyperbolic Distance Identity

Combines Theorem 4 (`theorem4_Omega1`), Theorem 5 (`theorem5_Omega2`), and the cover
`Omega1_union_Omega2_eq_Sigma` to establish the global largest-angle bound across all of `Σ`
(`Manuscript.tex:82–84`), together with the explicit hyperbolic distance identity Eq. (5)
(`Manuscript.tex:203–204`).
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-- Hyperbolic distance identity Eq. (5) (`\label{eq:hyperbolic distance}`,
`Manuscript.tex:203–204`): `cosh d(z₁, z₂) = 1 + ‖z₁ - z₂‖² / (2 Im(z₁) Im(z₂))`. -/
lemma eq5_hyperbolic_cosh_dist (z₁ z₂ : UpperHalfPlane) :
    Real.cosh (dist z₁ z₂) =
      1 + ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 / (2 * z₁.im * z₂.im) := by
  rw [UpperHalfPlane.cosh_dist', Complex.sq_norm, Complex.normSq_apply]
  have hy1 : z₁.im ≠ 0 := z₁.im_ne_zero
  have hy2 : z₂.im ≠ 0 := z₂.im_ne_zero
  simp only [Complex.sub_re, UpperHalfPlane.coe_re, Complex.sub_im, UpperHalfPlane.coe_im]
  field_simp
  ring

/-- Strict comparison between the `Ω₂` constant `2.1652` and the `Ω₁` constant
`arccos (-5 / (2√7)) / (π / 3)`: `(21652 / 10000) < arccos (-5 / (2√7)) / (π / 3)`. -/
lemma two_one_six_five_two_lt_c_omega1 :
    (21652 / 10000 : ℝ) < Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h_lt : Real.sqrt 2 / 2 < 5 / (2 * Real.sqrt 7) := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, div_pow, mul_pow, hs2, hs7]
    norm_num
  have h_le_one : 5 / (2 * Real.sqrt 7) ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) zero_le_one, div_pow, mul_pow, hs7]
    norm_num
  have h_cmp : -5 / (2 * Real.sqrt 7) < -(Real.sqrt 2 / 2) := by
    rw [neg_div]; linarith
  have h_ge_neg_one : -1 ≤ -5 / (2 * Real.sqrt 7) := by
    rw [neg_div]; linarith
  have hcos_34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have harc_gt : 3 * Real.pi / 4 < Real.arccos (-5 / (2 * Real.sqrt 7)) := by
    have h1 : Real.arccos (-(Real.sqrt 2 / 2)) = 3 * Real.pi / 4 := by
      rw [← hcos_34, Real.arccos_cos (by positivity) (by linarith)]
    rw [← h1]
    exact Real.arccos_lt_arccos h_ge_neg_one h_cmp (by linarith [Real.sqrt_nonneg 2])
  have h94 : (9 / 4 : ℝ) < Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Global largest-angle bound across all of `Σ = Ω₁ ∪ Ω₂` (`Manuscript.tex:82–84`):
for every starting triangle `z ∈ Σ` and any sub-triangle `z' ∈ orbit z`,
`γ(z') ≤ γ(z) * (arccos (-5 / (2√7)) / (π / 3))`. -/
theorem global_angle_bound_on_Sigma {z z' : UpperHalfPlane} (hz : z ∈ Sigma)
    (hz' : z' ∈ orbit z) :
    gamma z' ≤ gamma z * (Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3)) := by
  have hz_cov : z ∈ Omega1 ∪ Omega2 := by
    rw [Omega1_union_Omega2_eq_Sigma]
    exact hz
  rcases hz_cov with hz1 | hz2
  · exact theorem4_Omega1 hz1 hz'
  · have h_lt : gamma z' < (21652 / 10000 : ℝ) * gamma z := theorem5_Omega2 hz2 hz'
    have hγ_pos : 0 < gamma z :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 3) (pi_div_three_le_gamma_of_mem_sigma hz)
    have h_const : (21652 / 10000 : ℝ) * gamma z ≤
        gamma z * (Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left two_one_six_five_two_lt_c_omega1.le hγ_pos.le
    exact h_lt.le.trans h_const

end Papers.arxiv_2505_03749
