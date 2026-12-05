module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01084.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Verified Counterexamples to Minor Discrepancies in `arXiv:2511.01084`

This module formalizes five explicit counterexamples documenting the four repairable discrepancies
in Gjokaj–Kalaj–Vujadinovic (`arXiv:2511.01084`, see `README.md#formalization-notes`), proved under
standard Lean
axioms:

1. `counterexample_medium_literal_extension`: the literal piecewise extension
   `h_p(|t| - π)` on `π < |t| ≤ 2π` violates the main trigonometric inequality when `2 ≤ p ≤ 4`.
2. `counterexample_medium_missing_power`: omitting the exponent `p` on the constant `a_{p,c}`
   violates the two-variable pointwise inequality.
3. `counterexample_kao_equality_p_eq_two`: at `p = 2`, for every `c > 0`, nontrivial constant
   harmonic mappings achieve exact equality on every circle, refuting the claim of strict
   inequality for all `p ≥ 2`.
4. `counterexample_lemapm_second_claim`: the auxiliary quotient `h(u, v) = (g(u, v) - g(v, v)) /
   (u - v)` fails to satisfy `h(u, v) ≥ cos(π / p) * (1 - cos(π / p))` throughout the stated
   domain.
5. `counterexample_lemapm_reversed_claim`: the reversed inequality
   `h(u, v) ≤ cos(π / p) * (1 - cos(π / p))` also fails on the stated domain.
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set Metric MeasureTheory

public section

/-- Auxiliary linear-in-`u` expression `U(q, u, v)` with `q = π / p` from the discriminant
reduction in the case `u ≥ v`. -/
noncomputable def lemapmU (p u v : ℝ) : ℝ :=
  1 + 2 * u - 3 * u * v + (1 - 2 * v + u * (-2 + 3 * v)) * Real.cos (Real.pi / p)

/-- Defining equation for `lemapmU`. -/
lemma lemapmU_def (p u v : ℝ) :
    lemapmU p u v =
      1 + 2 * u - 3 * u * v + (1 - 2 * v + u * (-2 + 3 * v)) * Real.cos (Real.pi / p) := by
  rfl

/-- Auxiliary radicand `V(q, u, v)` with `q = π / p` from the discriminant reduction in the case
`u ≥ v`. -/
noncomputable def lemapmV (p u v : ℝ) : ℝ :=
  (v - 1) * (1 - u ^ 2 + (1 + u ^ 2 - 2 * v) * Real.cos (Real.pi / p)) *
    (-1 - v + (-1 + v) * Real.cos (Real.pi / p))

/-- Defining equation for `lemapmV`. -/
lemma lemapmV_def (p u v : ℝ) :
    lemapmV p u v =
      (v - 1) * (1 - u ^ 2 + (1 + u ^ 2 - 2 * v) * Real.cos (Real.pi / p)) *
        (-1 - v + (-1 + v) * Real.cos (Real.pi / p)) := by
  rfl

/-- Auxiliary function `g(u, v) = -cos(π / p) * (U + √V)` from the discriminant reduction. -/
noncomputable def lemapmG (p u v : ℝ) : ℝ :=
  -Real.cos (Real.pi / p) * (lemapmU p u v + Real.sqrt (lemapmV p u v))

/-- Defining equation for `lemapmG`. -/
lemma lemapmG_def (p u v : ℝ) :
    lemapmG p u v = -Real.cos (Real.pi / p) * (lemapmU p u v + Real.sqrt (lemapmV p u v)) := by
  rfl

/-- Difference quotient `h(u, v) = (g(u, v) - g(v, v)) / (u - v)` from the discriminant
reduction. -/
noncomputable def lemapmH (p u v : ℝ) : ℝ :=
  (lemapmG p u v - lemapmG p v v) / (u - v)

/-- Defining equation for `lemapmH`. -/
lemma lemapmH_def (p u v : ℝ) :
    lemapmH p u v = (lemapmG p u v - lemapmG p v v) / (u - v) := by
  rfl

/-- Closed-form diagonal value `g(v, v) = 2 (v - 1) v (1 - cos(π / p)) cos(π / p)` for `2 < p`
and `1 ≤ v`. -/
lemma lemapmG_diag {p v : ℝ} (hp : 2 < p) (hv : 1 ≤ v) :
    lemapmG p v v =
      2 * (v - 1) * v * (1 - Real.cos (Real.pi / p)) * Real.cos (Real.pi / p) := by
  set c := Real.cos (Real.pi / p)
  have hq0 : 0 < Real.pi / p := div_pos Real.pi_pos (by linarith)
  have hq2 : Real.pi / p < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith [Real.pi_pos]
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hq2⟩
  have hsin : 0 < Real.sin (Real.pi / p) :=
    Real.sin_pos_of_pos_of_lt_pi hq0 (by linarith [Real.pi_pos])
  have hc1 : c < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p), sq_pos_of_pos hsin]
  have hV : lemapmV p v v = ((v - 1) * (1 + v + (1 - v) * c)) ^ 2 := by
    rw [lemapmV_def]; ring
  have hfactor : 0 ≤ (v - 1) * (1 + v + (1 - v) * c) := by
    have h1 : 0 ≤ v - 1 := by linarith
    have h2 : 0 ≤ 1 + v + (1 - v) * c := by
      have : 1 + v + (1 - v) * c = (1 + c) + v * (1 - c) := by ring
      rw [this]
      nlinarith
    exact mul_nonneg h1 h2
  rw [lemapmG_def, lemapmU_def, hV, Real.sqrt_sq hfactor]
  ring

/-- Counterexample showing that the literal extension `h_p(|t| - π)` on `π < |t| ≤ 2π` violates
the main trigonometric inequality for `2 ≤ p ≤ 4`. -/
theorem counterexample_medium_literal_extension :
    ∃ p r t c : ℝ, 2 ≤ p ∧ p ≤ 4 ∧ 0 < r ∧ t ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi) ∧
      0 < c ∧
      A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ (p / 2) -
        B_const p c * h_fn_literal p t - ((c + r ^ 2) / (2 * r)) ^ (p / 2) < 0 := by
  refine ⟨3, 1, 4 * Real.pi / 3, 1, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · have hA : A_const 3 1 = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [A_const_eq_of_R_const (by norm_num) (by norm_num), R_const_one (by norm_num),
        Real.cos_pi_div_three]
      norm_num
    have hcos : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hsplit : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [hsplit, Real.cos_add_pi, Real.cos_pi_div_three]
    have hhlit : h_fn_literal 3 (4 * Real.pi / 3) = 1 := by
      rw [h_fn_literal_def, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi / 3)]
      have hnot : ¬ (4 * Real.pi / 3 ≤ Real.pi) := by linarith [Real.pi_pos]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      have harg : (3 : ℝ) / 2 * (Real.pi - (4 * Real.pi / 3 - Real.pi)) = Real.pi := by ring
      rw [harg, Real.cos_pi, neg_neg]
    have hprod :
        A_const 3 1 * ((1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos (4 * Real.pi / 3)) / (2 * 1)) ^
          ((3 : ℝ) / 2) = 1 := by
      rw [hA, hcos]
      have hhalf : (1 + (1 : ℝ) ^ 2 + 2 * 1 * -(1 / 2 : ℝ)) / (2 * 1) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, ← Real.mul_rpow (by positivity) (by positivity), mul_inv_cancel₀ (by norm_num),
        Real.one_rpow]
    have hone : (((1 : ℝ) + 1 ^ 2) / (2 * 1)) ^ ((3 : ℝ) / 2) = 1 := by
      norm_num
    have hB : 0 < B_const 3 1 := B_const_pos (by norm_num) (by norm_num)
    rw [hprod, hhlit, hone]
    linarith

/-- Counterexample showing that the two-variable pointwise inequality fails if the factor
`a_const p c ^ p` is replaced by the unpowered constant `a_const p c`. -/
theorem counterexample_medium_missing_power :
    ∃ (p c : ℝ) (z w : ℂ), 2 ≤ p ∧ 0 < c ∧
      a_const p c * ‖z + star w‖ ^ p -
          b_const p c * ‖z * w‖ ^ (p / 2) * h_fn p (Complex.arg (z * w)) <
        (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) := by
  let z : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  refine ⟨3, 1, z, 1, by norm_num, by norm_num, ?_⟩
  have hznorm : ‖z‖ = 1 := by
    simpa [z] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 3)
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hsplit : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have hsplit : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsplit, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hzre : z.re = -(1 / 2 : ℝ) := by
    simp only [z, Complex.exp_ofReal_mul_I_re, hcos]
  have hzim : z.im = Real.sqrt 3 / 2 := by
    simp only [z, Complex.exp_ofReal_mul_I_im, hsin]
  have hsum_norm : ‖z + star (1 : ℂ)‖ = 1 := by
    have hsq : ‖z + star (1 : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [star_one, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hzre,
        hzim]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg (z + star (1 : ℂ))]
  have harg : Complex.arg (z * 1) = 2 * Real.pi / 3 := by
    rw [mul_one]
    have hzcs :
        z = Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) +
          Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      simpa [z] using Complex.exp_mul_I ((2 * Real.pi / 3 : ℝ) : ℂ)
    rw [hzcs]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hh0 : h_fn 3 (Complex.arg (z * 1)) = 0 := by
    rw [harg]
    have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsub]
    exact h_fn_pi_sub_pi_div 3 (by norm_num)
  have ha : a_const 3 1 = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [a_const_one (by norm_num : (2 : ℝ) ≤ 3)]
    have h6 : Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
    rw [h6, Real.sin_pi_div_six]
    have h2 : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (1 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    norm_num
  rw [hsum_norm, hh0, hznorm, norm_one, Real.one_rpow, mul_one, mul_zero, sub_zero, ha]
  have hrhs : ((1 : ℝ) ^ 2 + 1 * (1 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    norm_num
  rw [hrhs]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- Counterexample showing that at `p = 2`, for every `c > 0`, there exist nontrivial constant
harmonic mappings satisfying the zero-product real-part condition and achieving exact equality
on every circle of radius `r ∈ [0, 1)`. -/
theorem counterexample_kao_equality_p_eq_two {c : ℝ} (hc : 0 < c) :
    ∃ g h : ℂ → ℂ, MemHarmonicHardySpace 2 g h ∧ (g 0 * h 0).re = 0 ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1, g z + star (h z) ≠ 0) ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1,
        (∫ θ, (‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 +
            c * ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ ((2 : ℝ) / 2)
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / (2 : ℝ)) =
        a_const 2 c *
          (Complex.DiskHardySpace.radialMean 2 (fun z ↦ g z + star (h z)) r) ^ (1 / (2 : ℝ)) := by
  have ha_sq : a_const 2 c ^ (2 : ℝ) = max 1 c := by
    rw [a_const_rpow_eq_A_const hc, A_const_two]
  have ha_eq : a_const 2 c = (max 1 c) ^ (1 / (2 : ℝ)) := by
    have ha_pos : 0 < a_const 2 c := a_const_pos le_rfl hc
    rw [← ha_sq, ← Real.rpow_mul ha_pos.le]
    norm_num
  have hmean_one :
      ∀ r : ℝ, Complex.DiskHardySpace.radialMean 2 (fun _ : ℂ ↦ (1 : ℂ)) r = 1 := by
    intro r
    rw [Complex.DiskHardySpace.radialMean_def]
    simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul]
  have hbound_one : Complex.DiskHardySpace.SatisfiesHardyBound 2 (fun _ : ℂ ↦ (1 : ℂ)) := by
    rw [Complex.DiskHardySpace.satisfiesHardyBound_iff]
    exact ⟨1, fun r _ ↦ (hmean_one r).le⟩
  by_cases hc1 : c ≤ 1
  · refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩
    · rw [memHarmonicHardySpace_iff]
      refine ⟨differentiableOn_const 1, differentiableOn_const 0, ?_⟩
      simpa only [star_zero, add_zero] using hbound_one
    · simp
    · exact ⟨0, Metric.mem_ball_self zero_lt_one, by simp⟩
    · intro r _
      have hrm :
          Complex.DiskHardySpace.radialMean 2 (fun _ : ℂ ↦ (1 : ℂ) + star (0 : ℂ)) r = 1 := by
        simpa only [star_zero, add_zero] using hmean_one r
      rw [hrm, ha_eq, max_eq_left hc1]
      simp only [norm_one, norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, div_self, Real.rpow_one, integral_const, probReal_univ,
        one_smul, Real.one_rpow, mul_one]
  · have hc_gt : 1 < c := lt_of_not_ge hc1
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
    · rw [memHarmonicHardySpace_iff]
      refine ⟨differentiableOn_const 0, differentiableOn_const 1, ?_⟩
      simpa only [star_one, zero_add] using hbound_one
    · simp
    · exact ⟨0, Metric.mem_ball_self zero_lt_one, by simp⟩
    · intro r _
      have hrm :
          Complex.DiskHardySpace.radialMean 2 (fun _ : ℂ ↦ (0 : ℂ) + star (1 : ℂ)) r = 1 := by
        simpa only [star_one, zero_add] using hmean_one r
      rw [hrm, ha_eq, max_eq_right hc_gt.le]
      simp only [norm_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        one_pow, mul_one, zero_add, div_self, Real.rpow_one, integral_const, probReal_univ,
        one_smul, Real.one_rpow, mul_one]

/-- Counterexample showing that the difference quotient `lemapmH p u v` does not satisfy the
lower bound `cos(π / p) * (1 - cos(π / p))` throughout the stated parameter domain. -/
theorem counterexample_lemapm_second_claim :
    ∃ p u v : ℝ, 2 < p ∧ 1 < v ∧ v ≤ (1 + (Real.cos (Real.pi / p))⁻¹) / 2 ∧ v < u ∧
      lemapmH p u v < Real.cos (Real.pi / p) * (1 - Real.cos (Real.pi / p)) := by
  refine ⟨3, 2, 5 / 4, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [lemapmH_def, lemapmG_diag (by norm_num : (2 : ℝ) < 3) (by norm_num : (1 : ℝ) ≤ 5 / 4),
      lemapmG_def, lemapmU_def, lemapmV_def, Real.cos_pi_div_three]
    have hV :
        ((5 / 4 : ℝ) - 1) * (1 - 2 ^ 2 + (1 + 2 ^ 2 - 2 * (5 / 4)) * (1 / 2)) *
            (-1 - 5 / 4 + (-1 + 5 / 4) * (1 / 2)) = 119 / 128 := by
      norm_num
    rw [hV]
    have hsqrt : (7 / 8 : ℝ) < Real.sqrt (119 / 128) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- Counterexample showing that the reversed upper bound
`lemapmH p u v ≤ cos(π / p) * (1 - cos(π / p))` also fails on the stated parameter domain. -/
theorem counterexample_lemapm_reversed_claim :
    ∃ p u v : ℝ, 2 < p ∧ 1 < v ∧ v ≤ (1 + (Real.cos (Real.pi / p))⁻¹) / 2 ∧ v < u ∧
      Real.cos (Real.pi / p) * (1 - Real.cos (Real.pi / p)) < lemapmH p u v := by
  let q : ℝ := Real.arccos (1 / 4)
  have hq_pos : 0 < q := by
    have h1 : Real.arccos 1 < Real.arccos (1 / 4) :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    simpa [q, Real.arccos_one] using h1
  have hq_lt : q < Real.pi / 2 := by
    have h0 : Real.arccos (1 / 4) < Real.arccos 0 :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    rw [Real.arccos_zero] at h0
    exact h0
  let p : ℝ := Real.pi / q
  have hp : 2 < p := by
    dsimp [p]
    rw [lt_div_iff₀ hq_pos]
    linarith
  have hpi_div_p : Real.pi / p = q := by
    dsimp [p]
    rw [div_div_cancel₀ Real.pi_pos.ne']
  have hcos : Real.cos (Real.pi / p) = 1 / 4 := by
    rw [hpi_div_p]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  refine ⟨p, 3, 2, hp, by norm_num, ?_, by norm_num, ?_⟩
  · rw [hcos]; norm_num
  · rw [lemapmH_def, lemapmG_diag hp (by norm_num : (1 : ℝ) ≤ 2),
      lemapmG_def, lemapmU_def, lemapmV_def, hcos]
    have hV :
        ((2 : ℝ) - 1) * (1 - 3 ^ 2 + (1 + 3 ^ 2 - 2 * 2) * (1 / 4)) *
            (-1 - 2 + (-1 + 2) * (1 / 4)) = 143 / 8 := by
      norm_num
    rw [hV]
    have hsqrt : Real.sqrt (143 / 8) < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

end

end Papers.arxiv_2511_01084
