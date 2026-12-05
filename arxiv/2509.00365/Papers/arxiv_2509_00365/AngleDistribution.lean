module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxin Li, Shuibing He, Jiahao Guo,
   Xuechen Zhang, Xian-He Sun, Gang Chen, "CRouting: Reducing Expensive Distance Calls in
   Graph-Based Approximate Nearest Neighbor Search", arXiv:2509.00365,
   https://arxiv.org/abs/2509.00365. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# High-Dimensional Random Vector Angle Distribution (Equation 3)

This module formalizes Equation (3) (`\label{equation1}`, Section 3.3, `main.tex:714-728`) of
*CRouting: Reducing Expensive Distance Calls in Graph-Based Approximate Nearest Neighbor Search*
(`arXiv:2509.00365`): the probability density function

$$P(\eta) = \frac{\Gamma(d / 2)}{\Gamma((d - 1) / 2)\sqrt{\pi}} \sin^{d - 2} \eta$$

of the angle `η ∈ [0, π]` between two independent random vectors in `ℝ^d` (`d ≥ 2`), together
with its normalization, symmetry, unimodal peak at orthogonality `π / 2`, exact realization as
the law of `InnerProductGeometry.angle X Y` for independent standard Gaussian vectors
`X, Y ~ stdGaussian (EuclideanSpace ℝ (Fin d))`, and exponential concentration around `π / 2`
as `d → ∞`.

## Main definitions

* `Papers.arxiv_2509_00365.anglePDFConst`: normalizing constant
  `Γ(d / 2) / (Γ((d - 1) / 2) * √π)`.
* `Papers.arxiv_2509_00365.anglePDF`: the angle probability density function `P_d(η)`
  (Equation 3, `main.tex:720-723`).

## Main results

* `Papers.arxiv_2509_00365.integral_anglePDF_eq_one`: `∫ η in 0..π, anglePDF d η = 1` for
  all `d ≥ 2`.
* `Papers.arxiv_2509_00365.anglePDF_symm`,
  `Papers.arxiv_2509_00365.anglePDF_strictMonoOn`,
  `Papers.arxiv_2509_00365.anglePDF_strictAntiOn`,
  `Papers.arxiv_2509_00365.anglePDF_le_pi_div_two`:
  symmetry around `π / 2` and unimodal maximum at orthogonality `η = π / 2`.
* `Papers.arxiv_2509_00365.anglePDFConst_le_sqrt`,
  `Papers.arxiv_2509_00365.sqrt_le_anglePDFConst`,
  `Papers.arxiv_2509_00365.anglePDF_tail_le`,
  `Papers.arxiv_2509_00365.tendsto_anglePDF_tail_zero`:
  sharp asymptotic bracket on the normalizing constant and exponential concentration around
  `π / 2` as `d → ∞`.
* `Papers.arxiv_2509_00365.stdGaussian_angle_fixed_measureReal_eq`,
  `Papers.arxiv_2509_00365.stdGaussian_prod_angle_measureReal_eq`,
  `Papers.arxiv_2509_00365.tendsto_stdGaussian_angle_orthogonal`:
  exact realization of Equation (3) as the distribution of the angle between two independent
  standard Gaussian vectors in `ℝ^d` (`d ≥ 2`) and high-dimensional almost-orthogonality
  (`main.tex:438, 715-727`).
-/

public section

namespace Papers.arxiv_2509_00365

open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

/-! ### Equation (3): Definition, Normalization, Symmetry, and Unimodality -/

/-- Normalizing constant `Γ(d / 2) / (Γ((d - 1) / 2) * √π)` in Equation (3)
(`main.tex:722`). -/
noncomputable def anglePDFConst (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) / (Real.Gamma (((d : ℝ) - 1) / 2) * Real.sqrt Real.pi)

/-- Equation (3) (`\label{equation1}`, `main.tex:720-723`): probability density function
`P_d(η) = (Γ(d / 2) / (Γ((d - 1) / 2) * √π)) * sin(η) ^ (d - 2)` of the angle `η ∈ [0, π]`
between two independent random vectors in `ℝ^d`. -/
noncomputable def anglePDF (d : ℕ) (η : ℝ) : ℝ :=
  anglePDFConst d * Real.sin η ^ (d - 2)

/-- The normalizing constant `anglePDFConst d` is strictly positive for every `d ≥ 2`. -/
theorem anglePDFConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < anglePDFConst d := by
  unfold anglePDFConst
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have h2 : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hd1_pos
  have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Exact Wallis–Gamma integral identity: for all `d ≥ 2`,
`∫ η in 0..π, sin(η) ^ (d - 2) = (anglePDFConst d)⁻¹`. -/
theorem integral_sin_pow_eq_inv_anglePDFConst {d : ℕ} (hd : 2 ≤ d) :
    (∫ η in (0 : ℝ)..Real.pi, Real.sin η ^ (d - 2)) = (anglePDFConst d)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hmain : ∀ m : ℕ,
      (∫ η in (0 : ℝ)..Real.pi, Real.sin η ^ m) = (anglePDFConst (m + 2))⁻¹ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 =>
        simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        unfold anglePDFConst
        have h1 : ((0 + 2 : ℕ) : ℝ) / 2 = 1 := by norm_num
        have h2 : (((0 + 2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
        rw [h1, h2, Real.Gamma_one, Real.Gamma_one_half_eq, inv_div, div_one,
          Real.mul_self_sqrt Real.pi_pos.le]
      | 1 =>
        simp only [pow_one, integral_sin, Real.cos_zero, Real.cos_pi]
        unfold anglePDFConst
        have h1 : ((1 + 2 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
        have h2 : (((1 + 2 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
        rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one,
          one_mul, inv_div]
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hpi]
        ring
      | m + 2 =>
        have hrec := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) (n := m)
        simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_self,
          zero_div, zero_add] at hrec
        rw [hrec, ih m (by omega)]
        unfold anglePDFConst
        have hnum : ((m + 2 + 2 : ℕ) : ℝ) / 2 = ((m + 2 : ℕ) : ℝ) / 2 + 1 := by
          push_cast; ring
        have hden : (((m + 2 + 2 : ℕ) : ℝ) - 1) / 2 = (((m + 2 : ℕ) : ℝ) - 1) / 2 + 1 := by
          push_cast; ring
        have hne1 : ((m + 2 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
        have hne2 : (((m + 2 : ℕ) : ℝ) - 1) / 2 ≠ 0 := by
          have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          push_cast
          linarith
        rw [hnum, hden, Real.Gamma_add_one hne1, Real.Gamma_add_one hne2]
        have hg1 : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hg2 : Real.Gamma ((((m + 2 : ℕ) : ℝ) - 1) / 2) ≠ 0 := by
          apply (Real.Gamma_pos_of_pos _).ne'
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast; linarith
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        rw [inv_div, inv_div]
        push_cast
        field_simp [hg1, hg2, hpi, hm2]
        ring
  simpa using hmain n

/-- Equation (3) integrates to `1` over `[0, π]` for all `d ≥ 2` (`main.tex:718-724`). -/
theorem integral_anglePDF_eq_one {d : ℕ} (hd : 2 ≤ d) :
    (∫ η in (0 : ℝ)..Real.pi, anglePDF d η) = 1 := by
  unfold anglePDF
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_eq_inv_anglePDFConst hd]
  exact mul_inv_cancel₀ (anglePDFConst_pos hd).ne'

/-- Set-integral normalization of `anglePDF` on `(0, π)`. -/
theorem setIntegral_anglePDF_Ioo_eq_one {d : ℕ} (hd : 2 ≤ d) :
    (∫ η in Set.Ioo (0 : ℝ) Real.pi, anglePDF d η) = 1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact integral_anglePDF_eq_one hd

/-- Non-negativity of `anglePDF d η` on `[0, π]` for `d ≥ 2`. -/
theorem anglePDF_nonneg {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (h0 : 0 ≤ η) (hpi : η ≤ Real.pi) :
    0 ≤ anglePDF d η := by
  unfold anglePDF
  have hc : 0 < anglePDFConst d := anglePDFConst_pos hd
  have hsin : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  positivity

/-- Symmetry of Equation (3) around orthogonality `π / 2`: `P_d(π - η) = P_d(η)`. -/
theorem anglePDF_symm (d : ℕ) (η : ℝ) : anglePDF d (Real.pi - η) = anglePDF d η := by
  unfold anglePDF
  rw [Real.sin_pi_sub]

/-- Value of `anglePDF d` at orthogonality `η = π / 2` equals `anglePDFConst d`. -/
theorem anglePDF_pi_div_two (d : ℕ) : anglePDF d (Real.pi / 2) = anglePDFConst d := by
  unfold anglePDF
  rw [Real.sin_pi_div_two, one_pow, mul_one]

/-- Maximum at orthogonality: for all `d ≥ 2` and `η ∈ [0, π]`,
`anglePDF d η ≤ anglePDF d (π / 2)`. -/
theorem anglePDF_le_pi_div_two {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (h0 : 0 ≤ η) (hpi : η ≤ Real.pi) :
    anglePDF d η ≤ anglePDF d (Real.pi / 2) := by
  rw [anglePDF_pi_div_two]
  unfold anglePDF
  have hc : 0 ≤ anglePDFConst d := (anglePDFConst_pos hd).le
  have hsin0 : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hpow : Real.sin η ^ (d - 2) ≤ 1 := pow_le_one₀ hsin0 (Real.sin_le_one η)
  nlinarith

/-- Strict monotonicity of `anglePDF d` on `[0, π / 2]` for `d ≥ 3`. -/
theorem anglePDF_strictMonoOn {d : ℕ} (hd : 3 ≤ d) :
    StrictMonoOn (anglePDF d) (Set.Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  unfold anglePDF
  have hc : 0 < anglePDFConst d := anglePDFConst_pos (by omega)
  have hsin_lt : Real.sin x < Real.sin y :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
      ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩ hxy
  have hsin_nn : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hx.2])
  have hexp : d - 2 ≠ 0 := by omega
  have hpow : Real.sin x ^ (d - 2) < Real.sin y ^ (d - 2) :=
    pow_lt_pow_left₀ hsin_lt hsin_nn hexp
  exact mul_lt_mul_of_pos_left hpow hc

/-- Strict antitonicity of `anglePDF d` on `[π / 2, π]` for `d ≥ 3`. -/
theorem anglePDF_strictAntiOn {d : ℕ} (hd : 3 ≤ d) :
    StrictAntiOn (anglePDF d) (Set.Icc (Real.pi / 2) Real.pi) := by
  intro x hx y hy hxy
  rw [← anglePDF_symm d x, ← anglePDF_symm d y]
  exact anglePDF_strictMonoOn hd ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-! ### Sharp Asymptotic Bounds and Exponential Concentration Around `π / 2` -/

/-- Exact telescoping product identity:
`anglePDFConst d * anglePDFConst (d + 1) = (d - 1) / (2 * π)` for all `d ≥ 2`. -/
theorem anglePDFConst_mul_succ {d : ℕ} (hd : 2 ≤ d) :
    anglePDFConst d * anglePDFConst (d + 1) = ((d : ℝ) - 1) / (2 * Real.pi) := by
  unfold anglePDFConst
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) / 2 := by push_cast; ring
  have h2 : ((d + 1 : ℕ) : ℝ) / 2 = ((d : ℝ) - 1) / 2 + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_add_one hd1_pos.ne']
  have hg1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hg2 : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd1_pos).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hg1, hg2, hpi]
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- The peak density `anglePDFConst d` is monotonically non-decreasing in dimension `d ≥ 2`. -/
theorem anglePDFConst_le_succ {d : ℕ} (hd : 2 ≤ d) :
    anglePDFConst d ≤ anglePDFConst (d + 1) := by
  have hle : (anglePDFConst (d + 1))⁻¹ ≤ (anglePDFConst d)⁻¹ := by
    rw [← integral_sin_pow_eq_inv_anglePDFConst (by omega),
      ← integral_sin_pow_eq_inv_anglePDFConst hd]
    have hsub : d + 1 - 2 = (d - 2) + 1 := by omega
    rw [hsub]
    exact integral_sin_pow_succ_le (d - 2)
  exact (inv_le_inv₀ (anglePDFConst_pos (by omega)) (anglePDFConst_pos hd)).mp hle

/-- Sharp upper bound on the normalizing constant: `anglePDFConst d ≤ √((d - 1) / (2 * π))`. -/
theorem anglePDFConst_le_sqrt {d : ℕ} (hd : 2 ≤ d) :
    anglePDFConst d ≤ Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) := by
  have hpos := anglePDFConst_pos hd
  have hsq : anglePDFConst d ^ 2 ≤ ((d : ℝ) - 1) / (2 * Real.pi) := by
    rw [sq, ← anglePDFConst_mul_succ hd]
    exact mul_le_mul_of_nonneg_left (anglePDFConst_le_succ hd) hpos.le
  rw [← Real.sqrt_sq hpos.le]
  exact Real.sqrt_le_sqrt hsq

/-- Sharp lower bound on the normalizing constant: `√((d - 2) / (2 * π)) ≤ anglePDFConst d`
for all `d ≥ 3`. -/
theorem sqrt_le_anglePDFConst {d : ℕ} (hd : 3 ≤ d) :
    Real.sqrt (((d : ℝ) - 2) / (2 * Real.pi)) ≤ anglePDFConst d := by
  have hpos := anglePDFConst_pos (d := d) (by omega)
  have hsq : ((d : ℝ) - 2) / (2 * Real.pi) ≤ anglePDFConst d ^ 2 := by
    have hprod := anglePDFConst_mul_succ (d := d - 1) (by omega)
    have hsub : d - 1 + 1 = d := by omega
    have hcast : (((d - 1 : ℕ) : ℝ) - 1) = (d : ℝ) - 2 := by
      have : (1 : ℕ) ≤ d := by omega
      rw [Nat.cast_sub this]; norm_num; ring
    rw [hsub, hcast] at hprod
    rw [sq, ← hprod]
    have hmono := anglePDFConst_le_succ (d := d - 1) (by omega)
    rw [hsub] at hmono
    exact mul_le_mul_of_nonneg_right hmono hpos.le
  rw [← Real.sqrt_sq hpos.le]
  exact Real.sqrt_le_sqrt hsq

private theorem measurableSet_abs_sub_ge (ε : ℝ) :
    MeasurableSet {η : ℝ | ε ≤ |η - Real.pi / 2|} :=
  measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))

/-- Explicit exponential upper bound on the tail probability `{η ∈ (0, π) | |η - π/2| ≥ ε}`
for Equation (3) (`main.tex:727`):
`∫ η in Ioo 0 π ∩ {|η - π/2| ≥ ε}, anglePDF d η ≤ π * √((d - 1) / (2 * π)) * (cos ε) ^ (d - 2)`. -/
theorem anglePDF_tail_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    (∫ η in Set.Ioo (0 : ℝ) Real.pi ∩ {η | ε ≤ |η - Real.pi / 2|}, anglePDF d η) ≤
      Real.pi * Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) * (Real.cos ε) ^ (d - 2) := by
  set S : Set ℝ := Set.Ioo (0 : ℝ) Real.pi ∩ {η | ε ≤ |η - Real.pi / 2|}
  have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_abs_sub_ge ε)
  have hS_sub : S ⊆ Set.Ioo (0 : ℝ) Real.pi := Set.inter_subset_left
  have hcos_nn : 0 ≤ Real.cos ε :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hεpi.le⟩
  have hbound : ∀ η ∈ S, anglePDF d η ≤ anglePDFConst d * (Real.cos ε) ^ (d - 2) := by
    intro η hη
    unfold anglePDF
    have hη2 : ε ≤ |η - Real.pi / 2| := hη.2
    have hsin_nn : 0 ≤ Real.sin η :=
      Real.sin_nonneg_of_nonneg_of_le_pi hη.1.1.le hη.1.2.le
    have hsin_le : Real.sin η ≤ Real.cos ε := by
      rcases le_or_gt η (Real.pi / 2) with hle | hgt
      · have hη_le : η ≤ Real.pi / 2 - ε := by
          have habs : |η - Real.pi / 2| = Real.pi / 2 - η := by
            rw [abs_of_nonpos (by linarith)]; ring
          linarith
        rw [← Real.sin_pi_div_two_sub]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hη.1.1], hle⟩
          ⟨by linarith [Real.pi_pos, hεpi], by linarith⟩ hη_le
      · have hη_ge : Real.pi / 2 + ε ≤ η := by
          have habs : |η - Real.pi / 2| = η - Real.pi / 2 := abs_of_pos (by linarith)
          linarith
        rw [← Real.sin_pi_sub η, ← Real.sin_pi_div_two_sub]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hη.1.2], by linarith⟩
          ⟨by linarith [Real.pi_pos, hεpi], by linarith⟩ (by linarith)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsin_nn hsin_le (d - 2)) (anglePDFConst_pos hd).le
  have hcont : Continuous (anglePDF d) := by
    unfold anglePDF
    fun_prop
  have hint : IntegrableOn (anglePDF d) S volume :=
    (hcont.integrableOn_Icc.mono_set (hS_sub.trans Set.Ioo_subset_Icc_self))
  have hvol_lt : volume S < ∞ :=
    (measure_mono hS_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ anglePDFConst d * Real.cos ε ^ (d - 2)) S volume :=
    integrableOn_const hvol_lt.ne
  have hstep1 :
      (∫ η in S, anglePDF d η) ≤
        ∫ _ in S, anglePDFConst d * (Real.cos ε) ^ (d - 2) :=
    setIntegral_mono_on hint hconst_int hS_meas hbound
  rw [setIntegral_const, smul_eq_mul] at hstep1
  have hvol_le : volume.real S ≤ Real.pi := by
    have hle : volume S ≤ volume (Set.Ioo (0 : ℝ) Real.pi) := measure_mono hS_sub
    have hfin : volume (Set.Ioo (0 : ℝ) Real.pi) ≠ ∞ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hreal : volume.real S ≤ volume.real (Set.Ioo (0 : ℝ) Real.pi) :=
      ENNReal.toReal_mono hfin hle
    simpa [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal Real.pi_pos.le] using hreal
  have hstep2 :
      volume.real S * (anglePDFConst d * Real.cos ε ^ (d - 2)) ≤
        Real.pi * (Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) * Real.cos ε ^ (d - 2)) := by
    have hnn1 : 0 ≤ anglePDFConst d * Real.cos ε ^ (d - 2) := by
      have := anglePDFConst_pos hd
      positivity
    have h1 : anglePDFConst d * Real.cos ε ^ (d - 2) ≤
        Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) * Real.cos ε ^ (d - 2) :=
      mul_le_mul_of_nonneg_right (anglePDFConst_le_sqrt hd) (pow_nonneg hcos_nn _)
    exact mul_le_mul hvol_le h1 hnn1 Real.pi_pos.le
  linarith

/-- High-dimensional concentration around orthogonality for Equation (3) (`main.tex:715-727`):
for any tolerance `ε ∈ (0, π / 2)`, the probability mass of `anglePDF d` outside
`(π / 2 - ε, π / 2 + ε)` converges to `0` as `d → ∞`. -/
theorem tendsto_anglePDF_tail_zero {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    Tendsto
      (fun d : ℕ ↦ ∫ η in Set.Ioo (0 : ℝ) Real.pi ∩ {η | ε ≤ |η - Real.pi / 2|}, anglePDF d η)
      atTop (𝓝 0) := by
  have hcos_nn : 0 ≤ Real.cos ε :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hεpi.le⟩
  have hcos_lt : Real.cos ε < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hε0.le, by linarith [Real.pi_pos]⟩ hε0
  set C : ℝ := Real.pi / Real.sqrt (2 * Real.pi)
  have hlim_base : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.cos ε) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hcos_nn hcos_lt
  have hlim_shift :
      Tendsto (fun d : ℕ ↦ (C * ((d - 2 : ℕ) : ℝ) + C) * (Real.cos ε) ^ (d - 2))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * (Real.cos ε) ^ n) +
        C * (Real.cos ε) ^ n) atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * (Real.cos ε) ^ n)) atTop (𝓝 (C * 0)) :=
        hlim_base.const_mul C
      have hb : Tendsto (fun n : ℕ ↦ C * (Real.cos ε) ^ n) atTop (𝓝 (C * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hcos_nn hcos_lt).const_mul C
      simpa using ha.add hb
    have h2 : Tendsto (fun d : ℕ ↦ C * (((d - 2 : ℕ) : ℝ) * (Real.cos ε) ^ (d - 2)) +
        C * (Real.cos ε) ^ (d - 2)) atTop (𝓝 0) :=
      h1.comp (tendsto_sub_atTop_nat 2)
    refine h2.congr fun d ↦ ?_
    ring
  refine squeeze_zero' ?_ ?_ hlim_shift
  · filter_upwards [eventually_ge_atTop 2] with d hd
    exact setIntegral_nonneg
      (measurableSet_Ioo.inter (measurableSet_abs_sub_ge ε))
      fun η hη ↦ anglePDF_nonneg hd hη.1.1.le hη.1.2.le
  · filter_upwards [eventually_ge_atTop 2] with d hd
    refine (anglePDF_tail_le hd hε0 hεpi).trans ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hsqrt_le :
        Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) ≤
          ((d : ℝ) - 1) / Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_div (by linarith)]
      have hsq : Real.sqrt ((d : ℝ) - 1) ≤ (d : ℝ) - 1 := by
        calc
          Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (((d : ℝ) - 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          _ = (d : ℝ) - 1 := Real.sqrt_sq (by linarith)
      exact div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg _)
    have hd_cast : ((d - 2 : ℕ) : ℝ) + 1 = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd]; push_cast; ring
    have hmul :
        Real.pi * Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) ≤
          C * ((d - 2 : ℕ) : ℝ) + C := by
      have h1 : Real.pi * Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) ≤
          Real.pi * (((d : ℝ) - 1) / Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hsqrt_le Real.pi_pos.le
      have h2 : Real.pi * (((d : ℝ) - 1) / Real.sqrt (2 * Real.pi)) =
          C * ((d - 2 : ℕ) : ℝ) + C := by
        rw [← hd_cast]
        simp only [C]
        ring
      linarith
    exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hcos_nn _)

/-! ### Exact Realization for Independent Standard Gaussian Vectors in `ℝ^d` -/

/-- Auxiliary 2D angle map `(x₀, r) ↦ arccos(x₀ / √(x₀ ^ 2 + r ^ 2))`. -/
private noncomputable def ang2 (x₀ r : ℝ) : ℝ :=
  Real.arccos (x₀ / Real.sqrt (x₀ ^ 2 + r ^ 2))

private theorem measurable_ang2 : Measurable (fun p : ℝ × ℝ ↦ ang2 p.1 p.2) := by
  unfold ang2
  fun_prop

private theorem measurable_innerProductAngle (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ InnerProductGeometry.angle p.1 p.2) := by
  have hfun : (fun p : E × E ↦ InnerProductGeometry.angle p.1 p.2) =
      fun p : E × E ↦ Real.arccos (⟪p.1, p.2⟫ / (‖p.1‖ * ‖p.2‖)) := by
    ext p
    rfl
  rw [hfun]
  fun_prop

private theorem angle_single_zero_eq_ang2 {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 2))) :
    InnerProductGeometry.angle (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) x =
      ang2 (x 0) ‖WithLp.toLp 2 (fun j : Fin (k + 1) ↦ x j.succ)‖ := by
  set e0 : EuclideanSpace ℝ (Fin (k + 2)) := EuclideanSpace.single 0 1
  set y : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun j : Fin (k + 1) ↦ x j.succ)
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin (k + 2)) (𝕜 := ℝ)).1 0
  have hinner : ⟪e0, x⟫ = x 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [y, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖x‖ = Real.sqrt (x 0 ^ 2 + ‖y‖ ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg x)]
  change Real.arccos (⟪e0, x⟫ / (‖e0‖ * ‖x‖)) = ang2 (x 0) ‖y‖
  rw [hinner, he0_norm, one_mul, hnorm]
  rfl

private theorem ang2_polarCoord_symm {ρ η : ℝ} (hρ : 0 < ρ) (hη0 : 0 < η) (hηpi : η < Real.pi) :
    ang2 (ρ * Real.cos η) (ρ * Real.sin η) = η := by
  unfold ang2
  have hsq : (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2 = ρ ^ 2 := by
    calc
      (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2
          = ρ ^ 2 * (Real.cos η ^ 2 + Real.sin η ^ 2) := by ring
      _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = ρ ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hρ.le, mul_div_cancel_left₀ _ hρ.ne',
    Real.arccos_cos hη0.le hηpi.le]

private theorem stdGaussian_eq_withDensity_volume (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, TauCeti.Probability.pi_gaussianReal_eq_withDensity]
  have hvol : (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) =
      (volume : Measure (Fin n → ℝ)) := rfl
  rw [hvol]
  set f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hcomp : (fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) =
      f ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    ext x
    simp only [Function.comp_apply, f]
    rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one]
    congr 2
    · simp
    · rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
  rw [hcomp]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      volume volume := PiLp.volume_preserving_toLp (Fin n)
  ext s hs
  rw [Measure.map_apply hmp.measurable hs, withDensity_apply _ (hmp.measurable hs),
    withDensity_apply _ hs]
  rw [← hmp.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding f s]
  rfl

private theorem stdGaussian_split_measurePreserving (k : ℕ) :
    MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦
        (x 0, WithLp.toLp 2 (fun j : Fin (k + 1) ↦ x j.succ)))
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 2))))
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) := by
  let e1 : (Fin (k + 2) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k + 2)) :=
    MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)
  let e2 : (Fin (k + 2) → ℝ) ≃ᵐ ℝ × (Fin (k + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
  let e3 : (Fin (k + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)
  have h1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (k + 2) ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))) :=
    ⟨e1.measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving e2 (Measure.pi fun _ : Fin (k + 2) ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ gaussianReal 0 1) 0
  have h3 : MeasurePreserving (Prod.map id e3)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1))
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) :=
    MeasurePreserving.prod (MeasurePreserving.id _)
      ⟨e3.measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hcomp : MeasurePreserving ((Prod.map id e3 ∘ e2) ∘ e1.symm)
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 2))))
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) :=
    (h3.comp h2).comp (h1.symm e1)
  have hfun : ((Prod.map id e3 ∘ e2) ∘ e1.symm : EuclideanSpace ℝ (Fin (k + 2)) →
      ℝ × EuclideanSpace ℝ (Fin (k + 1))) =
      fun x ↦ (x 0, WithLp.toLp 2 (fun j : Fin (k + 1) ↦ x j.succ)) := by
    ext x
    · rfl
    · rfl
  exact hfun ▸ hcomp

private theorem integral_gaussian_inner_rad (k : ℕ) {t : Set ℝ} (x₀ : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin (k + 1)),
        t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ ‖y‖)
        ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))) =
      (2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
        (((k + 1 : ℕ) : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) *
          ∫ r in Set.Ioi (0 : ℝ),
            r ^ k * (Real.exp (-r ^ 2 / 2) * t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))) := by
  rw [stdGaussian_eq_withDensity_volume (k + 1),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp :
      (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
          (ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-‖y‖ ^ 2 / 2))).toReal •
          t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ ‖y‖)) =
        fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
          (2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
            (Real.exp (-‖y‖ ^ 2 / 2) * t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ ‖y‖)) := by
    ext y
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc]
  rw [hsimp, integral_const_mul]
  congr 1
  have hrad := MeasureTheory.integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))))
    (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 := by
    simp [finrank_euclideanSpace]
  rw [hdim, Nat.add_sub_cancel] at hrad
  simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using hrad

private theorem integral_polar_ang2 (k : ℕ) {t : Set ℝ} (ht : MeasurableSet t) :
    (∫ x₀ : ℝ, ∫ r : ℝ,
        (Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) *
            t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r)) r) =
      (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (k + 1) * Real.exp (-ρ ^ 2 / 2)) *
        ∫ η in t ∩ Set.Ioo (0 : ℝ) Real.pi, Real.sin η ^ k := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    (Set.Ioi (0 : ℝ)).indicator
      (fun r ↦ r ^ k * Real.exp (-(p.1 ^ 2 + r ^ 2) / 2) *
        t.indicator (fun _ ↦ (1 : ℝ)) (ang2 p.1 r)) p.2
  have hF_int : Integrable F (volume.prod volume) := by
    have hdom1 : Integrable (fun x₀ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x₀ ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hdom2 : Integrable
        ((Set.Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ r ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)))
        volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)
        (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hdom := hdom1.mul_prod hdom2
    refine hdom.mono ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have hF_eq : F = fun p : ℝ × ℝ ↦
          ((Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
            (fun q : ℝ × ℝ ↦ q.2 ^ k * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2) *
              t.indicator (fun _ ↦ (1 : ℝ)) (ang2 q.1 q.2))) p := by
        ext ⟨x₀, r⟩
        by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [F, hr]
      rw [hF_eq]
      refine Measurable.indicator ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
      have hind_meas :
          Measurable (fun q : ℝ × ℝ ↦ t.indicator (fun _ ↦ (1 : ℝ)) (ang2 q.1 q.2)) :=
        (measurable_const.indicator ht).comp measurable_ang2
      exact ((measurable_snd.pow_const k).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg.div_const 2))).mul
        hind_meas
    · refine ae_of_all _ fun ⟨x₀, r⟩ ↦ ?_
      by_cases hr : r ∈ Set.Ioi (0 : ℝ)
      · have hr_pos : 0 < r := hr
        simp only [F, Set.indicator_of_mem hr, Real.norm_eq_abs]
        have h1 : |r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) *
            t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r)| ≤
            r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) := by
          have hnn : 0 ≤ r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) := by positivity
          by_cases hm : ang2 x₀ r ∈ t
          · rw [Set.indicator_of_mem hm, mul_one, abs_of_nonneg hnn]
          · rw [Set.indicator_of_notMem hm, mul_zero, abs_zero]
            exact hnn
        have h2 : r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) =
            Real.exp (-(1 / 2 : ℝ) * x₀ ^ 2) *
              (r ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by
          rw [Real.rpow_natCast]
          have hexp : Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) =
              Real.exp (-(1 / 2 : ℝ) * x₀ ^ 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        have h3 : 0 ≤ Real.exp (-(1 / 2 : ℝ) * x₀ ^ 2) *
            (r ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by positivity
        rw [abs_of_nonneg h3, ← h2]
        exact h1
      · simp [F, hr]
  change (∫ x₀ : ℝ, ∫ r : ℝ, F (x₀, r)) = _
  rw [← MeasureTheory.integral_prod F hF_int, ← Measure.volume_eq_prod,
    ← integral_comp_polarCoord_symm F]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hintegrand : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • F (polarCoord.symm p))
      (fun p : ℝ × ℝ ↦
        (p.1 ^ (k + 1) * Real.exp (-p.1 ^ 2 / 2)) *
          ((Set.Ioo (0 : ℝ) Real.pi).indicator
            (fun η ↦ Real.sin η ^ k * t.indicator (fun _ ↦ (1 : ℝ)) η) p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨ρ, η⟩ ⟨hρ, hη⟩
    have hρ_pos : 0 < ρ := hρ
    have hsymm : polarCoord.symm (ρ, η) = (ρ * Real.cos η, ρ * Real.sin η) := rfl
    simp only [smul_eq_mul, hsymm, F]
    by_cases hη_pos : η ∈ Set.Ioo (0 : ℝ) Real.pi
    · have hsin_pos : 0 < ρ * Real.sin η :=
        mul_pos hρ_pos (Real.sin_pos_of_pos_of_lt_pi hη_pos.1 hη_pos.2)
      have hmem : ρ * Real.sin η ∈ Set.Ioi (0 : ℝ) := hsin_pos
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hη_pos]
      rw [ang2_polarCoord_symm hρ_pos hη_pos.1 hη_pos.2]
      have hsq : (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2 = ρ ^ 2 := by
        calc
          (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2
              = ρ ^ 2 * (Real.cos η ^ 2 + Real.sin η ^ 2) := by ring
          _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = ρ ^ 2 := mul_one _
      rw [hsq, mul_pow]
      ring
    · have hη_nonpos : η ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact hη_pos ⟨hlt, hη.2⟩
      have hsin_nonpos : Real.sin η ≤ 0 := by
        have hneg : 0 ≤ -η := by linarith
        have hle : -η ≤ Real.pi := by linarith [hη.1]
        have := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle
        rw [Real.sin_neg] at this
        linarith
      have hnotmem : ρ * Real.sin η ∉ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos hρ_pos.le hsin_nonpos
      simp [Set.indicator_of_notMem hnotmem, Set.indicator_of_notMem hη_pos]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hintegrand]
  have hprod_mul := MeasureTheory.setIntegral_prod_mul
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun ρ : ℝ ↦ ρ ^ (k + 1) * Real.exp (-ρ ^ 2 / 2))
    (g := fun η : ℝ ↦ (Set.Ioo (0 : ℝ) Real.pi).indicator
      (fun η ↦ Real.sin η ^ k * t.indicator (fun _ ↦ (1 : ℝ)) η) η)
    (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi)
  rw [Measure.volume_eq_prod, hprod_mul]
  congr 1
  have hsub : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi :=
    fun x hx ↦ ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hcongr :
      (fun η : ℝ ↦ Real.sin η ^ k * t.indicator (fun _ ↦ (1 : ℝ)) η) =
        t.indicator (fun η : ℝ ↦ Real.sin η ^ k) := by
    ext η
    by_cases h : η ∈ t <;> simp [h]
  rw [hcongr, setIntegral_indicator ht, Set.inter_comm]

private theorem stdGaussian_angle_single_zero_measureReal_eq (k : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))).real
      {x | InnerProductGeometry.angle (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) x ∈ s} =
      ∫ η in s ∩ Set.Ioo (0 : ℝ) Real.pi, anglePDF (k + 2) η := by
  let g : ℝ × EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun p ↦ ang2 p.1 ‖p.2‖
  have hg_meas : Measurable g := by
    unfold g ang2
    fun_prop
  have hsplit := stdGaussian_split_measurePreserving k
  let K : ℝ :=
    (Real.sqrt (2 * Real.pi))⁻¹ *
      ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
        (((k + 1 : ℕ) : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) *
          ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (k + 1) * Real.exp (-ρ ^ 2 / 2)))
  have hprod_eq : ∀ t : Set ℝ, MeasurableSet t →
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))).real
        {x | InnerProductGeometry.angle
          (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) x ∈ t} =
        K * ∫ η in t ∩ Set.Ioo (0 : ℝ) Real.pi, Real.sin η ^ k := by
    intro t ht
    have hpre_t :
        {x : EuclideanSpace ℝ (Fin (k + 2)) |
            InnerProductGeometry.angle
              (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) x ∈ t} =
          (fun x ↦ (x 0, WithLp.toLp 2 (fun j : Fin (k + 1) ↦ x j.succ))) ⁻¹' (g ⁻¹' t) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, g]
      rw [angle_single_zero_eq_ang2]
    have hgt : MeasurableSet (g ⁻¹' t) := hg_meas ht
    have hstep1 :
        (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))).real
          {x | InnerProductGeometry.angle
            (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) x ∈ t} =
          ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))).real
            (g ⁻¹' t) := by
      rw [hpre_t, Measure.real, Measure.real, hsplit.measure_preimage hgt.nullMeasurableSet]
    rw [hstep1, ← integral_indicator_one hgt]
    have hint_ind : Integrable ((g ⁻¹' t).indicator (1 : ℝ × EuclideanSpace ℝ (Fin (k + 1)) → ℝ))
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) :=
      (integrable_const (1 : ℝ)).indicator hgt
    rw [MeasureTheory.integral_prod _ hint_ind]
    have hdens1 : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [hdens1, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hinner : ∀ x₀ : ℝ,
        (∫ y : EuclideanSpace ℝ (Fin (k + 1)),
            (g ⁻¹' t).indicator (1 : ℝ × EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (x₀, y)
            ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))) =
          (2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
            (((k + 1 : ℕ) : ℝ) *
              (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) *
              ∫ r in Set.Ioi (0 : ℝ),
                r ^ k * (Real.exp (-r ^ 2 / 2) * t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))) := by
      intro x₀
      have hcongr :
          (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦
              (g ⁻¹' t).indicator (1 : ℝ × EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (x₀, y)) =
            fun y ↦ t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ ‖y‖) := by
        ext y
        by_cases hy : ang2 x₀ ‖y‖ ∈ t <;> simp [g, hy]
      rw [hcongr]
      exact integral_gaussian_inner_rad k x₀
    simp_rw [hinner]
    have hfn :
        (fun x₀ : ℝ ↦
            (gaussianPDF 0 1 x₀).toReal •
              ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
                (((k + 1 : ℕ) : ℝ) *
                  (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) *
                  ∫ r in Set.Ioi (0 : ℝ),
                    r ^ k * (Real.exp (-r ^ 2 / 2) *
                      t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))))) =
          fun x₀ : ℝ ↦
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
                (((k + 1 : ℕ) : ℝ) *
                  (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1)))) *
              ∫ r : ℝ,
                (Set.Ioi (0 : ℝ)).indicator
                  (fun r ↦ r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) *
                    t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r)) r := by
      ext x₀
      rw [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [← integral_indicator measurableSet_Ioi]
      have hpull :
          Real.exp (-x₀ ^ 2 / 2) *
              ∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator
                (fun r ↦ r ^ k * (Real.exp (-r ^ 2 / 2) *
                  t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))) r =
            ∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator
              (fun r ↦ r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) *
                t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r)) r := by
        rw [← integral_const_mul]
        congr 1
        ext r
        by_cases hr : r ∈ Set.Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hr]
          have hexp : Real.exp (-x₀ ^ 2 / 2) * Real.exp (-r ^ 2 / 2) =
              Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            Real.exp (-x₀ ^ 2 / 2) *
                (r ^ k * (Real.exp (-r ^ 2 / 2) * t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r)))
                = r ^ k * (Real.exp (-x₀ ^ 2 / 2) * Real.exp (-r ^ 2 / 2)) *
                    t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r) := by ring
            _ = r ^ k * Real.exp (-(x₀ ^ 2 + r ^ 2) / 2) *
                    t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r) := by rw [hexp]
        · simp [Set.indicator_of_notMem hr]
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x₀ ^ 2 / 2) *
            ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
              (((k + 1 : ℕ) : ℝ) *
                (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1) *
                ∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator
                  (fun r ↦ r ^ k * (Real.exp (-r ^ 2 / 2) *
                    t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))) r))
            = ((Real.sqrt (2 * Real.pi))⁻¹ *
                ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
                  (((k + 1 : ℕ) : ℝ) *
                    (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).real (Metric.ball 0 1)))) *
                (Real.exp (-x₀ ^ 2 / 2) *
                  ∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator
                    (fun r ↦ r ^ k * (Real.exp (-r ^ 2 / 2) *
                      t.indicator (fun _ ↦ (1 : ℝ)) (ang2 x₀ r))) r) := by ring
        _ = _ := by rw [hpull]
    rw [hfn, integral_const_mul, integral_polar_ang2 k ht]
    simp only [K]
    ring
  have huniv := hprod_eq Set.univ MeasurableSet.univ
  have hlhs_univ :
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))).real
        {x | InnerProductGeometry.angle (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) x ∈
          (Set.univ : Set ℝ)} = 1 := by
    simp [Measure.real]
  rw [hlhs_univ, Set.univ_inter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le] at huniv
  have hsin_int : (∫ η in (0 : ℝ)..Real.pi, Real.sin η ^ k) = (anglePDFConst (k + 2))⁻¹ := by
    simpa using integral_sin_pow_eq_inv_anglePDFConst (d := k + 2) (by omega)
  rw [hsin_int] at huniv
  have hK : K = anglePDFConst (k + 2) := by
    have hpos : 0 < anglePDFConst (k + 2) := anglePDFConst_pos (by omega)
    have hmul : K * (anglePDFConst (k + 2))⁻¹ = 1 := huniv.symm
    calc
      K = K * (anglePDFConst (k + 2))⁻¹ * anglePDFConst (k + 2) := by
        rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      _ = 1 * anglePDFConst (k + 2) := by rw [hmul]
      _ = anglePDFConst (k + 2) := one_mul _
  rw [hprod_eq s hs, hK]
  unfold anglePDF
  simp only [Nat.add_sub_cancel]
  rw [← integral_const_mul]

/-- Exact law of the angle between a fixed nonzero vector `v` and a standard Gaussian vector
`X ~ stdGaussian (EuclideanSpace ℝ (Fin d))` (`d ≥ 2`, `main.tex:718-724`). -/
theorem stdGaussian_angle_fixed_measureReal_eq {d : ℕ} (hd : 2 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | InnerProductGeometry.angle v x ∈ s} =
      ∫ η in s ∩ Set.Ioo (0 : ℝ) Real.pi, anglePDF d η := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  set u : EuclideanSpace ℝ (Fin (k + 2)) := (‖v‖⁻¹) • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have horth :
      Orthonormal ℝ (({(0 : Fin (k + 2))} : Set (Fin (k + 2))).domRestrict (fun _ ↦ u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by simpa using hi
    have hj0 : j = 0 := by simpa using hj
    subst hi0; subst hj0
    simp [hu_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = Fintype.card (Fin (k + 2)) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbu : b 0 = u := hb0 0 (Set.mem_singleton 0)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))).map b.repr =
      stdGaussian (EuclideanSpace ℝ (Fin (k + 2))) :=
    ProbabilityTheory.stdGaussian_map b.repr
  have hmp : MeasurePreserving b.repr (stdGaussian (EuclideanSpace ℝ (Fin (k + 2))))
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 2)))) :=
    ⟨b.repr.continuous.measurable, hmap⟩
  have hpre :
      {x : EuclideanSpace ℝ (Fin (k + 2)) | InnerProductGeometry.angle v x ∈ s} =
        b.repr ⁻¹'
          {y | InnerProductGeometry.angle (EuclideanSpace.single (0 : Fin (k + 2)) 1) y ∈ s} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hscale : InnerProductGeometry.angle v x = InnerProductGeometry.angle u x :=
      (InnerProductGeometry.angle_smul_left_of_pos v x (inv_pos.mpr hv_pos)).symm
    rw [hscale, ← b.repr.toLinearIsometry.angle_map u x, ← hbu]
    change InnerProductGeometry.angle (b.repr (b 0)) (b.repr x) ∈ s ↔ _
    rw [b.repr_self]
  have hmeas_y : MeasurableSet
      {y : EuclideanSpace ℝ (Fin (k + 2)) |
        InnerProductGeometry.angle (EuclideanSpace.single (0 : Fin (k + 2)) 1) y ∈ s} :=
    ((measurable_innerProductAngle _).comp (measurable_const.prodMk measurable_id)) hs
  rw [hpre, Measure.real, hmp.measure_preimage hmeas_y.nullMeasurableSet]
  exact stdGaussian_angle_single_zero_measureReal_eq k hs

/-- Equation (3) (`\label{equation1}`, `main.tex:718-724`): for `d ≥ 2`, the angle
`InnerProductGeometry.angle X Y` between two independent standard Gaussian random vectors
`X, Y ~ stdGaussian (EuclideanSpace ℝ (Fin d))` has exact probability density `anglePDF d`
on `(0, π)`. -/
theorem stdGaussian_prod_angle_measureReal_eq {d : ℕ} (hd : 2 ≤ d) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
      {p | InnerProductGeometry.angle p.1 p.2 ∈ s} =
      ∫ η in s ∩ Set.Ioo (0 : ℝ) Real.pi, anglePDF d η := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | InnerProductGeometry.angle p.1 p.2 ∈ s}
  have hS_meas : MeasurableSet S := (measurable_innerProductAngle _) hs
  have hzero : stdGaussian (EuclideanSpace ℝ (Fin d)) {0} = 0 := by
    rw [stdGaussian_eq_withDensity_volume d, withDensity_apply _ (measurableSet_singleton 0)]
    have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
          simp only [finrank_euclideanSpace, Fintype.card_fin]
          omega
        exact Module.nontrivial_of_finrank_pos hpos
      exact measure_singleton 0
    simp [hvol0]
  have hae_ne : ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)), y ≠ 0 := by
    rw [ae_iff]
    simpa using hzero
  set I : ℝ := ∫ η in s ∩ Set.Ioo (0 : ℝ) Real.pi, anglePDF d η
  have hI_nn : 0 ≤ I :=
    setIntegral_nonneg (hs.inter measurableSet_Ioo) fun η hη ↦
      anglePDF_nonneg hd hη.2.1.le hη.2.2.le
  have hprod :
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) S = ENNReal.ofReal I := by
    rw [Measure.prod_apply hS_meas]
    have hcongr :
        (fun y : EuclideanSpace ℝ (Fin d) ↦
            stdGaussian (EuclideanSpace ℝ (Fin d)) (Prod.mk y ⁻¹' S)) =ᵐ[
          stdGaussian (EuclideanSpace ℝ (Fin d))]
          fun _ ↦ ENNReal.ofReal I := by
      filter_upwards [hae_ne] with y hy
      have hfix := stdGaussian_angle_fixed_measureReal_eq hd hy hs
      have hfin : stdGaussian (EuclideanSpace ℝ (Fin d))
          {x | InnerProductGeometry.angle y x ∈ s} ≠ ∞ := measure_ne_top _ _
      change stdGaussian (EuclideanSpace ℝ (Fin d))
        {x | InnerProductGeometry.angle y x ∈ s} = ENNReal.ofReal I
      rw [← ENNReal.ofReal_toReal hfin]
      exact congrArg ENNReal.ofReal hfix
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  rw [Measure.real, hprod, ENNReal.toReal_ofReal hI_nn]

/-- High-dimensional almost-orthogonality of random vectors (`main.tex:438, 715-727`): for any
`ε ∈ (0, π / 2)`, the probability that two independent standard Gaussian vectors in `ℝ^d` form
an angle deviating from `π / 2` by at least `ε` converges to `0` as `d → ∞`. -/
theorem tendsto_stdGaussian_angle_orthogonal {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    Tendsto
      (fun d : ℕ ↦
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
          {p | ε ≤ |InnerProductGeometry.angle p.1 p.2 - Real.pi / 2|})
      atTop (𝓝 0) := by
  have hs_meas : MeasurableSet {η : ℝ | ε ≤ |η - Real.pi / 2|} :=
    measurableSet_abs_sub_ge ε
  refine (tendsto_anglePDF_tail_zero hε0 hεpi).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hEq := stdGaussian_prod_angle_measureReal_eq hd hs_meas
  rw [Set.inter_comm] at hEq
  exact hEq.symm

end Papers.arxiv_2509_00365

end
