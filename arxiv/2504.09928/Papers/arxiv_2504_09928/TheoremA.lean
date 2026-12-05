module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "On the
   difference of the two initial logarithmic coefficients for Bazilevic class of univalent
   functions", arXiv:2504.09928, https://arxiv.org/abs/2504.09928v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Sharp Bounds on $|\gamma_2| - |\gamma_1|$ for the Class $\mathcal{S}$

This module formalizes the sharp two-sided bounds on $|\gamma_2(f)| - |\gamma_1(f)|$ for every
normalized univalent (*schlicht*) function $f \in \mathcal{S}$:
$$-\frac{\sqrt{2}}{2} \le |\gamma_2(f)| - |\gamma_1(f)| \le \frac{1}{2},$$
together with explicit extremal functions in $\mathcal{S}$ attaining both bounds sharply:
$f_+(z) = z / (1 - z^2)$ for the upper bound and $f_-(z) = z / (1 - \sqrt{2} z + z^2)$ for the
lower bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_09928.IsSchlicht.norm_coeff_two_sq_sub_coeff_three_le_one`:
  the area-theorem estimate $|a_2^2 - a_3| \le 1$ for $f \in \mathcal{S}$.
* `Papers.arxiv_2504_09928.theoremA_upper`, `Papers.arxiv_2504_09928.theoremA_lower`,
  `Papers.arxiv_2504_09928.theoremA`: sharp bounds on $|\gamma_2| - |\gamma_1|$ in
  $\mathcal{S}$.
* `Papers.arxiv_2504_09928.theoremAUpperExtremal`,
  `Papers.arxiv_2504_09928.theoremA_upper_sharp`,
  `Papers.arxiv_2504_09928.theoremALowerExtremal`,
  `Papers.arxiv_2504_09928.theoremA_lower_sharp`: sharpness witnesses in $\mathcal{S}$.

## Source correspondence

Anchored to `arXiv:2504.09928v1` (`main.tex`, lines 78–102):
* Logarithmic coefficient definition `\label{eq2}` and initial coefficient formulas `\label{eq3}`
  (`main.tex`, lines 79–90), reusing `Complex.logCoeff`.
* Theorem A (`main.tex`, line 102): sharp bounds $-\sqrt{2}/2 \le |\gamma_2| - |\gamma_1| \le 1/2$
  over $\mathcal{S}$ (`theoremA_lower`, `theoremA_upper`, `theoremA`, `theoremA_upper_sharp`,
  `theoremA_lower_sharp`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09928

open Complex Filter Metric Set
open scoped Topology

private lemma dslope_zero_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, hf.deriv_zero]
  · rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
    exact div_ne_zero
      (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0

private lemma taylorCoeffZero_inv_dslope_one_two {f : ℂ → ℂ} (hf : IsSchlicht f) :
    let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
    taylorCoeffZero q 0 = 1 ∧
      taylorCoeffZero q 1 = -(iteratedDeriv 2 f 0 / 2) ∧
      taylorCoeffZero q 2 = (iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6 := by
  intro q
  set p : ℂ → ℂ := dslope f 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hf.differentiableOn
  have hp_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z ≠ 0 :=
    fun _ hz ↦ dslope_zero_ne_zero_of_isSchlicht hf hz
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hp_diff.inv hp_ne
  have hp1_diff : DifferentiableOn ℂ (deriv p) (Metric.ball 0 1) := hp_diff.deriv isOpen_ball
  have hp2_diff : DifferentiableOn ℂ (deriv (deriv p)) (Metric.ball 0 1) :=
    hp1_diff.deriv isOpen_ball
  have hq1_diff : DifferentiableOn ℂ (deriv q) (Metric.ball 0 1) := hq_diff.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hf_eq : f = fun z ↦ z * p z := funext hf.isNormalizedAnalytic.eq_mul_dslope
  have hd1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ p z + z * deriv p z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (hasDerivAt_id' z).fun_mul (hd hp_diff z hz)
    rw [← hf_eq] at h
    simpa using h.deriv
  have hd2 : deriv (deriv f) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 2 * deriv p z + z * deriv (deriv p) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1.eventuallyEq_nhds] with z hz hev
    linear_combination hev.deriv_eq.trans
      ((hd hp_diff z hz).fun_add ((hasDerivAt_id' z).fun_mul (hd hp1_diff z hz))).deriv
  have hp0 : p 0 = 1 := hf.isNormalizedAnalytic.dslope_zero
  have hq0 : q 0 = 1 := by
    change (p 0)⁻¹ = 1
    rw [hp0, inv_one]
  have hp'0 : deriv p 0 = iteratedDeriv 2 f 0 / 2 := by
    have h := hd2.self_of_nhds
    simp only [zero_mul, add_zero] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one, h]
    ring
  have hp''0 : deriv (deriv p) 0 = iteratedDeriv 3 f 0 / 3 := by
    have hEq := hd2.deriv_eq.trans
      (((hd hp1_diff 0 h0).const_mul 2).fun_add
        ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hp2_diff 0 h0))).deriv
    simp only [one_mul, zero_mul, add_zero] at hEq
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    linear_combination -hEq / 3
  have hqp_eq : (fun z ↦ q z * p z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact inv_mul_cancel₀ (hp_ne z hz)
  have hqp_deriv : (fun z ↦ deriv q z * p z + q z * deriv p z) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0, hqp_eq.eventuallyEq_nhds] with z hz hev
    have hdqp := ((hd hq_diff z hz).fun_mul (hd hp_diff z hz)).deriv
    have h0deriv : deriv (fun w ↦ q w * p w) z = 0 := hev.deriv_eq.trans (deriv_const z 1)
    rw [← hdqp, h0deriv]
  have hq'0 : deriv q 0 = -(iteratedDeriv 2 f 0 / 2) := by
    have h := hqp_deriv.self_of_nhds
    simp only [hp0, hq0, mul_one, one_mul, hp'0] at h
    linear_combination h
  have hq''0 : deriv (deriv q) 0 =
      2 * ((iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6) := by
    have hEq := hqp_deriv.deriv_eq.trans (deriv_const (0 : ℂ) (0 : ℂ))
    have hprod := (((hd hq1_diff 0 h0).fun_mul (hd hp_diff 0 h0)).fun_add
      ((hd hq_diff 0 h0).fun_mul (hd hp1_diff 0 h0))).deriv
    have hEq' :
        deriv (deriv q) 0 * p 0 + deriv q 0 * deriv p 0 +
          (deriv q 0 * deriv p 0 + q 0 * deriv (deriv p) 0) = 0 :=
      hprod.symm.trans hEq
    simp only [hp0, hq0, mul_one, one_mul, hp'0, hp''0, hq'0] at hEq'
    linear_combination hEq'
  refine ⟨by rw [taylorCoeffZero_zero, hq0], by rw [taylorCoeffZero_one, hq'0], ?_⟩
  rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one, hq''0]
  norm_num

/-- Area-theorem coefficient estimate for normalized schlicht functions:
`|(f''(0)/2)^2 - f'''(0)/6| ≤ 1`. -/
theorem IsSchlicht.norm_coeff_two_sq_sub_coeff_three_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖(iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6‖ ≤ 1 := by
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  let a₂ : ℂ := iteratedDeriv 2 f 0 / 2
  let b : ℕ → ℂ := fun n ↦ if n = 0 then 0 else taylorCoeffZero q (n + 1)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hf.differentiableOn
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hp_diff.inv fun _ hz ↦ dslope_zero_ne_zero_of_isSchlicht hf hz
  obtain ⟨hq0, hq1, hq2⟩ := taylorCoeffZero_inv_dslope_one_two hf
  have hf_inv_ne : ∀ ⦃ζ : ℂ⦄, 1 < ‖ζ‖ → f ζ⁻¹ ≠ 0 := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have hinv_mem : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hζ
    exact fun h0' ↦ inv_ne_zero hζ0 (hf.injOn hinv_mem h0 (h0'.trans hf.map_zero.symm))
  have hg_exp : HasExteriorSchlichtExpansion g (-a₂) b := by
    refine hasExteriorSchlichtExpansion_iff.mpr ⟨?_, ?_, ?_⟩
    · intro ζ hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
      have hinv_mem : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ hζ
      have hf_at : DifferentiableAt ℂ f ζ⁻¹ :=
        hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hinv_mem)
      exact ((hf_at.comp ζ (differentiableAt_inv hζ0)).inv
        (hf_inv_ne hζ)).differentiableWithinAt
    · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
      have hinv1 : ζ₁⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ hζ₁
      have hinv2 : ζ₂⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ hζ₂
      exact inv_inj.mp (hf.injOn hinv1 hinv2 (inv_inj.mp heq))
    · intro ζ hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
      have hinv_mem : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ hζ
      have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
      have hsum_q := hasSum_taylorCoeffZero_mul_pow hq_diff hinv_mem
      have hsum2 :
          ∑ m ∈ Finset.range 2, taylorCoeffZero q m * (ζ⁻¹) ^ m = 1 - a₂ * ζ⁻¹ := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hq0, hq1]
        dsimp [a₂]
        ring
      have hshift : HasSum (fun n : ℕ ↦ taylorCoeffZero q (n + 2) * (ζ⁻¹) ^ (n + 2))
          (q ζ⁻¹ - (1 - a₂ * ζ⁻¹)) := by
        rw [← hsum2]
        exact (hasSum_nat_add_iff' 2).mpr hsum_q
      have hg_eq : g ζ - ζ - (-a₂) = ζ * (q ζ⁻¹ - (1 - a₂ * ζ⁻¹)) := by
        have hfz_ne : f ζ⁻¹ ≠ 0 := hf_inv_ne hζ
        dsimp [g, q]
        rw [dslope_of_ne _ hinv_ne, slope_def_field, hf.map_zero, sub_zero, sub_zero]
        field_simp [hζ0, hfz_ne]
        ring
      rw [hg_eq]
      refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
      have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega,
          pow_succ ζ (n + 1)]
        field_simp [hζ0]
      have hb : b (n + 1) = taylorCoeffZero q (n + 2) := by dsimp [b]
      rw [hb, ← hexp]
      ring
  have hle := norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion hg_exp
  have hb1 : b 1 = (iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6 := by
    dsimp [b]
    exact hq2
  rwa [hb1] at hle

/-- Sharp upper bound on the difference of the first two logarithmic coefficients for normalized
schlicht functions: `‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 2`. -/
theorem theoremA_upper {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 2 := by
  set a₂ : ℂ := iteratedDeriv 2 f 0 / 2
  set a₃ : ℂ := iteratedDeriv 3 f 0 / 6
  have ha₂ : ‖a₂‖ ≤ 2 := norm_iteratedDeriv_two_zero_div_two_le_two hf
  have ha23 : ‖a₂ ^ 2 - a₃‖ ≤ 1 := IsSchlicht.norm_coeff_two_sq_sub_coeff_three_le_one hf
  have hl1 : ‖logCoeff f 1‖ = ‖a₂‖ / 2 := by
    rw [hf.isNormalizedAnalytic.logCoeff_one, norm_div, Complex.norm_ofNat]
  have hl2 : ‖logCoeff f 2‖ = ‖2 * a₃ - a₂ ^ 2‖ / 4 := by
    rw [hf.isNormalizedAnalytic.logCoeff_two, norm_div, Complex.norm_ofNat]
  have htri : ‖2 * a₃ - a₂ ^ 2‖ ≤ 2 + ‖a₂‖ ^ 2 := by
    have heq : 2 * a₃ - a₂ ^ 2 = -(2 * (a₂ ^ 2 - a₃)) + a₂ ^ 2 := by ring
    calc
      ‖2 * a₃ - a₂ ^ 2‖ = ‖-(2 * (a₂ ^ 2 - a₃)) + a₂ ^ 2‖ := by rw [heq]
      _ ≤ ‖-(2 * (a₂ ^ 2 - a₃))‖ + ‖a₂ ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖a₂ ^ 2 - a₃‖ + ‖a₂‖ ^ 2 := by
        rw [norm_neg, norm_mul, Complex.norm_ofNat, norm_pow]
      _ ≤ 2 * 1 + ‖a₂‖ ^ 2 := by linarith
      _ = 2 + ‖a₂‖ ^ 2 := by ring
  rw [hl1, hl2]
  nlinarith [norm_nonneg a₂]

/-- Sharp lower bound on the difference of the first two logarithmic coefficients for normalized
schlicht functions: `-(Real.sqrt 2 / 2) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖`. -/
theorem theoremA_lower {f : ℂ → ℂ} (hf : IsSchlicht f) :
    -(Real.sqrt 2 / 2) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ := by
  set a₂ : ℂ := iteratedDeriv 2 f 0 / 2
  set a₃ : ℂ := iteratedDeriv 3 f 0 / 6
  have ha23 : ‖a₂ ^ 2 - a₃‖ ≤ 1 := IsSchlicht.norm_coeff_two_sq_sub_coeff_three_le_one hf
  have hl1 : ‖logCoeff f 1‖ = ‖a₂‖ / 2 := by
    rw [hf.isNormalizedAnalytic.logCoeff_one, norm_div, Complex.norm_ofNat]
  have hl2 : ‖logCoeff f 2‖ = ‖2 * a₃ - a₂ ^ 2‖ / 4 := by
    rw [hf.isNormalizedAnalytic.logCoeff_two, norm_div, Complex.norm_ofNat]
  by_cases hx : ‖a₂‖ ≤ Real.sqrt 2
  · rw [hl1]
    have hnonneg : 0 ≤ ‖logCoeff f 2‖ := norm_nonneg _
    linarith
  · push Not at hx
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hrev : ‖a₂‖ ^ 2 - 2 ≤ ‖2 * a₃ - a₂ ^ 2‖ := by
      have heq : 2 * a₃ - a₂ ^ 2 = a₂ ^ 2 - 2 * (a₂ ^ 2 - a₃) := by ring
      have hsub := norm_sub_norm_le (a₂ ^ 2) (2 * (a₂ ^ 2 - a₃))
      rw [norm_pow, norm_mul, Complex.norm_ofNat] at hsub
      rw [heq]
      linarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hdiff : (‖a₂‖ ^ 2 - 2) / 4 - ‖a₂‖ / 2 - -(Real.sqrt 2 / 2) =
        (‖a₂‖ - Real.sqrt 2) * (‖a₂‖ + Real.sqrt 2 - 2) / 4 := by
      linarith [show (‖a₂‖ - Real.sqrt 2) * (‖a₂‖ + Real.sqrt 2 - 2) =
        ‖a₂‖ ^ 2 - (Real.sqrt 2) ^ 2 - 2 * ‖a₂‖ + 2 * Real.sqrt 2 by ring, hsq2]
    have hprod : 0 ≤ (‖a₂‖ - Real.sqrt 2) * (‖a₂‖ + Real.sqrt 2 - 2) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    rw [hl1, hl2]
    linarith

/-- Sharp two-sided bounds on the difference of the first two logarithmic coefficients for
normalized schlicht functions:
`-(Real.sqrt 2 / 2) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 2`. -/
theorem theoremA {f : ℂ → ℂ} (hf : IsSchlicht f) :
    -(Real.sqrt 2 / 2) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ∧
      ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 2 :=
  ⟨theoremA_lower hf, theoremA_upper hf⟩

private lemma isSchlicht_of_quadratic_denom {c d : ℂ} (hd : ‖d‖ ≤ 1) {f : ℂ → ℂ}
    (hf_eq : ∀ z : ℂ, f z = z / (1 + c * z + d * z ^ 2))
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + c * z + d * z ^ 2 ≠ 0) :
    IsSchlicht f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_fun : f = fun z : ℂ ↦ z / (1 + c * z + d * z ^ 2) := funext hf_eq
  have hP_deriv : ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ 1 + c * w + d * w ^ 2) (c + 2 * d * z) z := fun z ↦ by
    have h1 := ((hasDerivAt_id z).const_mul c).const_add (1 : ℂ)
    have h2 := ((hasDerivAt_pow 2 z).const_mul d)
    exact (h1.add h2).congr_deriv (by ring)
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f ((1 - d * z ^ 2) / (1 + c * z + d * z ^ 2) ^ 2) z := fun z hz ↦ by
    rw [hf_fun]
    exact ((hasDerivAt_id z).div (hP_deriv z) (hden z hz)).congr_deriv (by
      field_simp [hden z hz]
      simp only [id_eq]
      ring)
  refine isSchlicht_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [hf_eq z₁, hf_eq z₂, div_eq_div_iff (hden z₁ hz₁) (hden z₂ hz₂)] at heq
    have hfac : (z₁ - z₂) * (1 - d * z₁ * z₂) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hnorm : ‖d * z₁ * z₂‖ = 1 := by rw [(sub_eq_zero.mp hprod).symm, norm_one]
      rw [norm_mul, norm_mul] at hnorm
      have hz1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
      have hz2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
      have hle1 : ‖d‖ * ‖z₁‖ ≤ ‖z₁‖ := mul_le_of_le_one_left (norm_nonneg z₁) hd
      have hle2 : ‖d‖ * ‖z₁‖ * ‖z₂‖ ≤ ‖z₂‖ := mul_le_of_le_one_left (norm_nonneg z₂) (by linarith)
      linarith
  · simp [hf_eq]
  · simpa using (hf_deriv 0 h0).deriv

private lemma iteratedDeriv_two_three_of_quadratic_denom {c d : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmul : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + c * z + d * z ^ 2) * f z = z) :
    iteratedDeriv 2 f 0 / 2 = -c ∧ iteratedDeriv 3 f 0 / 6 = c ^ 2 - d := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
  have hf2_diff : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    hf1_diff.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hP_deriv : ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ 1 + c * w + d * w ^ 2) (c + 2 * d * z) z := fun z ↦
    ((((hasDerivAt_id z).const_mul c).const_add 1).add
      ((hasDerivAt_pow 2 z).const_mul d)).congr_deriv (by ring)
  have hQ_deriv : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ c + 2 * d * w) (2 * d) z := fun z ↦
    (((hasDerivAt_id z).const_mul (2 * d)).const_add c).congr_deriv (by ring)
  have hev0 : (fun z : ℂ ↦ (1 + c * z + d * z ^ 2) * f z) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact hmul z hz
  have hf0 : f 0 = 0 := by simpa using hmul 0 h0
  have hev1 : (fun z : ℂ ↦ (c + 2 * d * z) * f z + (1 + c * z + d * z ^ 2) * deriv f z)
      =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0, hev0.eventuallyEq_nhds] with z hz hdeq
    have hmul_d := ((hP_deriv z).fun_mul (hd hf z hz)).deriv
    have hid_d : deriv (fun w : ℂ ↦ (1 + c * w + d * w ^ 2) * f w) z = 1 :=
      hdeq.deriv_eq.trans (hasDerivAt_id z).deriv
    rw [← hmul_d, hid_d]
  have hf1_0 : deriv f 0 = 1 := by
    have h := hev1.self_of_nhds
    simpa [hf0] using h
  have hev2 : (fun z : ℂ ↦ 2 * d * f z + 2 * (c + 2 * d * z) * deriv f z +
      (1 + c * z + d * z ^ 2) * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0, hev1.eventuallyEq_nhds] with z hz hdeq
    have hdsum := ((((hQ_deriv z).fun_mul (hd hf z hz)).add
      ((hP_deriv z).fun_mul (hd hf1_diff z hz)))).deriv
    have h0_d : deriv (fun w : ℂ ↦
        (c + 2 * d * w) * f w + (1 + c * w + d * w ^ 2) * deriv f w) z = 0 :=
      hdeq.deriv_eq.trans (deriv_const z 1)
    have hsum_eq :
        2 * d * f z + (c + 2 * d * z) * deriv f z +
          ((c + 2 * d * z) * deriv f z + (1 + c * z + d * z ^ 2) * deriv (deriv f) z) = 0 :=
      hdsum.symm.trans h0_d
    linear_combination hsum_eq
  have hf2_0 : deriv (deriv f) 0 = -2 * c := by
    have h := hev2.self_of_nhds
    simp only [hf0, hf1_0, mul_zero, zero_add, mul_one, add_zero] at h
    linear_combination h
  have hf3_0 : deriv (deriv (deriv f)) 0 = 6 * (c ^ 2 - d) := by
    have h0_d := hev2.deriv_eq.trans (deriv_const (0 : ℂ) 0)
    have hterm1 := (hd hf 0 h0).const_mul (2 * d)
    have hterm2 := ((hQ_deriv 0).const_mul 2).fun_mul (hd hf1_diff 0 h0)
    have hterm3 := (hP_deriv 0).fun_mul (hd hf2_diff 0 h0)
    have htot := ((hterm1.add hterm2).add hterm3).deriv
    have hsum_eq :
        2 * d * deriv f 0 + (2 * (2 * d) * deriv f 0 + 2 * (c + 2 * d * 0) * deriv (deriv f) 0) +
          ((c + 2 * d * 0) * deriv (deriv f) 0 +
            (1 + c * 0 + d * 0 ^ 2) * deriv (deriv (deriv f)) 0) = 0 :=
      htot.symm.trans h0_d
    simp only [hf1_0, hf2_0, mul_zero, add_zero, mul_one] at hsum_eq
    linear_combination hsum_eq
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hf2_0]
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hf3_0]
    ring

/-- Upper-bound extremal normalized schlicht function $f_+(z) = z / (1 - z^2)$. -/
noncomputable def theoremAUpperExtremal (z : ℂ) : ℂ := z / (1 - z ^ 2)

/-- Definitional formula for `theoremAUpperExtremal` as a function `ℂ → ℂ`. -/
theorem theoremAUpperExtremal_def :
    theoremAUpperExtremal = fun z : ℂ ↦ z / (1 - z ^ 2) := by rfl

/-- Pointwise evaluation formula `theoremAUpperExtremal z = z / (1 - z ^ 2)`. -/
@[simp, grind =]
theorem theoremAUpperExtremal_apply (z : ℂ) :
    theoremAUpperExtremal z = z / (1 - z ^ 2) := by rfl

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 := by
  have hlt : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

/-- The upper extremal function `theoremAUpperExtremal` belongs to $\mathcal{S}$. -/
theorem isSchlicht_theoremAUpperExtremal : IsSchlicht theoremAUpperExtremal := by
  refine isSchlicht_of_quadratic_denom (c := 0) (d := -1) (by simp) (fun z ↦ ?_) fun z hz ↦ ?_
  · simp [theoremAUpperExtremal_apply]
    ring_nf
  · convert one_sub_sq_ne_zero_of_mem_ball hz using 1
    ring

/-- First logarithmic coefficient of `theoremAUpperExtremal`: $\gamma_1(f_+) = 0$. -/
theorem logCoeff_theoremAUpperExtremal_one : logCoeff theoremAUpperExtremal 1 = 0 := by
  have hf := isSchlicht_theoremAUpperExtremal
  obtain ⟨ha2, _⟩ := iteratedDeriv_two_three_of_quadratic_denom (c := 0) (d := -1)
    hf.differentiableOn fun z hz ↦ by
    have hden : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
    rw [theoremAUpperExtremal_apply, show (1 + 0 * z + -1 * z ^ 2 : ℂ) = 1 - z ^ 2 by ring]
    field_simp [hden]
  rw [hf.isNormalizedAnalytic.logCoeff_one, ha2]
  simp

/-- Second logarithmic coefficient of `theoremAUpperExtremal`: $\gamma_2(f_+) = 1/2$. -/
theorem logCoeff_theoremAUpperExtremal_two : logCoeff theoremAUpperExtremal 2 = 1 / 2 := by
  have hf := isSchlicht_theoremAUpperExtremal
  obtain ⟨ha2, ha3⟩ := iteratedDeriv_two_three_of_quadratic_denom (c := 0) (d := -1)
    hf.differentiableOn fun z hz ↦ by
    have hden : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
    rw [theoremAUpperExtremal_apply, show (1 + 0 * z + -1 * z ^ 2 : ℂ) = 1 - z ^ 2 by ring]
    field_simp [hden]
  rw [hf.isNormalizedAnalytic.logCoeff_two, ha2, ha3]
  norm_num

/-- Sharpness of the upper bound `1 / 2` on `‖logCoeff f 2‖ - ‖logCoeff f 1‖` over
`IsSchlicht`. -/
theorem theoremA_upper_sharp :
    ∃ f : ℂ → ℂ, IsSchlicht f ∧ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ = 1 / 2 :=
  ⟨theoremAUpperExtremal, isSchlicht_theoremAUpperExtremal, by
    rw [logCoeff_theoremAUpperExtremal_one, logCoeff_theoremAUpperExtremal_two]
    norm_num⟩

/-- Lower-bound extremal normalized schlicht function $f_-(z) = z / (1 - \sqrt{2} z + z^2)$. -/
noncomputable def theoremALowerExtremal (z : ℂ) : ℂ :=
  z / (1 - (Real.sqrt 2 : ℂ) * z + z ^ 2)

/-- Definitional formula for `theoremALowerExtremal` as a function `ℂ → ℂ`. -/
theorem theoremALowerExtremal_def :
    theoremALowerExtremal = fun z : ℂ ↦ z / (1 - (Real.sqrt 2 : ℂ) * z + z ^ 2) := by rfl

/-- Pointwise evaluation formula
`theoremALowerExtremal z = z / (1 - (Real.sqrt 2 : ℂ) * z + z ^ 2)`. -/
@[simp, grind =]
theorem theoremALowerExtremal_apply (z : ℂ) :
    theoremALowerExtremal z = z / (1 - (Real.sqrt 2 : ℂ) * z + z ^ 2) := by rfl

private lemma one_sub_sqrt_two_mul_add_sq_ne_zero_of_mem_ball {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - (Real.sqrt 2 : ℂ) * z + z ^ 2 ≠ 0 := by
  let s : ℂ := (Real.sqrt 2 / 2 : ℂ)
  let ω₁ : ℂ := s + I * s
  let ω₂ : ℂ := s - I * s
  have hs2 : s ^ 2 = (1 / 2 : ℂ) := by
    dsimp [s]
    have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by positivity)
    linear_combination hr / 4
  have hfac : 1 - (Real.sqrt 2 : ℂ) * z + z ^ 2 = (1 - ω₁ * z) * (1 - ω₂ * z) := by
    have hsum : ω₁ + ω₂ = (Real.sqrt 2 : ℂ) := by dsimp [ω₁, ω₂, s]; ring
    have hprod : ω₁ * ω₂ = 1 := by
      dsimp [ω₁, ω₂]
      rw [show (s + I * s) * (s - I * s) = s ^ 2 - I ^ 2 * s ^ 2 by ring, I_sq, hs2]
      norm_num
    rw [show (1 - ω₁ * z) * (1 - ω₂ * z) = 1 - (ω₁ + ω₂) * z + (ω₁ * ω₂) * z ^ 2 by ring,
      hsum, hprod, one_mul]
  have hnorm1 : ‖ω₁‖ = 1 := by
    have hns : Complex.normSq ω₁ = 1 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      simp only [ω₁, s, Complex.normSq_apply, add_re, mul_re, I_re, zero_mul, I_im, zero_sub,
        add_im, mul_im, one_mul, ofReal_im, div_im, ofReal_re, div_re]
      norm_num
      nlinarith [hsq]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hnorm2 : ‖ω₂‖ = 1 := by
    have hns : Complex.normSq ω₂ = 1 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      simp only [ω₂, s, Complex.normSq_apply, sub_re, mul_re, I_re, zero_mul, I_im, zero_sub,
        sub_im, mul_im, one_mul, ofReal_im, div_im, ofReal_re, div_re]
      norm_num
      nlinarith [hsq]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have h1 : 1 - ω₁ * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
    rw [norm_mul, hnorm1, one_mul]; exact mem_ball_zero_iff.mp hz)).ne_zero
  have h2 : 1 - ω₂ * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
    rw [norm_mul, hnorm2, one_mul]; exact mem_ball_zero_iff.mp hz)).ne_zero
  rw [hfac]
  exact mul_ne_zero h1 h2

/-- The lower extremal function `theoremALowerExtremal` belongs to $\mathcal{S}$. -/
theorem isSchlicht_theoremALowerExtremal : IsSchlicht theoremALowerExtremal := by
  refine isSchlicht_of_quadratic_denom (c := -(Real.sqrt 2 : ℂ)) (d := 1) (by simp)
    (fun z ↦ ?_) fun z hz ↦ ?_
  · simp [theoremALowerExtremal_apply]
    ring_nf
  · convert one_sub_sqrt_two_mul_add_sq_ne_zero_of_mem_ball hz using 1
    ring

/-- First logarithmic coefficient of `theoremALowerExtremal`: $\gamma_1(f_-) = \sqrt{2}/2$. -/
theorem logCoeff_theoremALowerExtremal_one :
    logCoeff theoremALowerExtremal 1 = (Real.sqrt 2 : ℂ) / 2 := by
  have hf := isSchlicht_theoremALowerExtremal
  obtain ⟨ha2, _⟩ := iteratedDeriv_two_three_of_quadratic_denom (c := -(Real.sqrt 2 : ℂ)) (d := 1)
    hf.differentiableOn fun z hz ↦ by
    have hden := one_sub_sqrt_two_mul_add_sq_ne_zero_of_mem_ball hz
    rw [theoremALowerExtremal_apply,
      show (1 + -(Real.sqrt 2 : ℂ) * z + 1 * z ^ 2 : ℂ) =
        1 - (Real.sqrt 2 : ℂ) * z + z ^ 2 by ring]
    field_simp [hden]
  rw [hf.isNormalizedAnalytic.logCoeff_one, ha2, neg_neg]

/-- Second logarithmic coefficient of `theoremALowerExtremal`: $\gamma_2(f_-) = 0$. -/
theorem logCoeff_theoremALowerExtremal_two : logCoeff theoremALowerExtremal 2 = 0 := by
  have hf := isSchlicht_theoremALowerExtremal
  obtain ⟨ha2, ha3⟩ := iteratedDeriv_two_three_of_quadratic_denom
    (c := -(Real.sqrt 2 : ℂ)) (d := 1) hf.differentiableOn fun z hz ↦ by
    have hden := one_sub_sqrt_two_mul_add_sq_ne_zero_of_mem_ball hz
    rw [theoremALowerExtremal_apply,
      show (1 + -(Real.sqrt 2 : ℂ) * z + 1 * z ^ 2 : ℂ) =
        1 - (Real.sqrt 2 : ℂ) * z + z ^ 2 by ring]
    field_simp [hden]
  rw [hf.isNormalizedAnalytic.logCoeff_two, ha2, ha3]
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by positivity)
  linear_combination hr / 4

/-- Sharpness of the lower bound `-(Real.sqrt 2 / 2)` on `‖logCoeff f 2‖ - ‖logCoeff f 1‖` over
`IsSchlicht`. -/
theorem theoremA_lower_sharp :
    ∃ f : ℂ → ℂ, IsSchlicht f ∧ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ = -(Real.sqrt 2 / 2) :=
  ⟨theoremALowerExtremal, isSchlicht_theoremALowerExtremal, by
    rw [logCoeff_theoremALowerExtremal_one, logCoeff_theoremALowerExtremal_two,
      norm_zero, zero_sub, norm_div, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]⟩

end Papers.arxiv_2504_09928
