module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Defs
public import Papers.arxiv_2504_15276.QMCSDP
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rank-3 Gaussian Rounding and the Briët–de Oliveira Filho–Vallentin Function `F₃`

This module formalizes the rank-3 Gaussian rounding map `PROD` of Gharibian–Parekh (2019) and
Briët–de Oliveira Filho–Vallentin (2010) used in §2.3 and §4.2 (`eq:F`) of `arXiv:2504.15276`.

## Main definitions

* `brietF3`: the rank-3 rounding curve
  `F₃(s) = (4 s / π) ∫₀¹ (1 - p²) / √(1 - s² p²) dp`.
* `stdGaussianMat`: probability measure of 3 i.i.d. standard Gaussian vectors in `ℝ^V`.
* `psdGramVectors`: Gram factorization of a real PSD matrix `S` via the spectral theorem.
* `prodRoundBloch`: randomized unit Bloch vectors produced by rank-3 Gaussian rounding of `S`.

## Main results

* `brietF3_zero`, `brietF3_neg`, `brietF3_nonneg`, `brietF3_one`: symmetry and sign properties.
* `abs_brietF3_le_abs`: `|F₃(s)| ≤ |s|` for all `s ∈ [-1, 1]` (used in Remark 2).
* `brietF3_ge_poly3`: degree-3 polynomial lower bound
  `F₃(u) ≥ (8 / (3 π)) u (1 + u² / 10)` on `[0, 1]`.
* `brietF3_eq_closed`: exact closed form
  `F₃(s) = (2 / (π s²)) ((2 s² - 1) arcsin s + s √(1 - s²))` for `0 < |s| ≤ 1`.
* `integral_prodRoundBloch_dotProduct`: exact expectation
  `𝔼[b_i · b_j] = F₃(S_{ij})` for every PSD correlation matrix `S` with unit diagonal.
-/

public section

open Matrix Finset MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_15276

/-! ### Section 1: The Briët–de Oliveira Filho–Vallentin Function `F₃` -/

section BrietF3

/-- The rank-3 Briët–de Oliveira Filho–Vallentin rounding function:
`F₃(s) = (4 s / π) ∫₀¹ (1 - p²) / √(1 - s² p²) dp` (`eq:F`). -/
@[expose] noncomputable def brietF3 (s : ℝ) : ℝ :=
  (4 * s / Real.pi) * ∫ p in (0 : ℝ)..1, (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2)

@[simp] theorem brietF3_zero : brietF3 0 = 0 := by
  simp [brietF3]

/-- `F₃` is an odd function (`eq:F`). -/
theorem brietF3_neg (s : ℝ) : brietF3 (-s) = -brietF3 s := by
  unfold brietF3
  simp only [neg_sq]
  ring

/-- `F₃(s) ≥ 0` for `s ≥ 0`. -/
theorem brietF3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ brietF3 s := by
  unfold brietF3
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun p hp => ?_
  exact div_nonneg (by nlinarith [hp.1, hp.2]) (Real.sqrt_nonneg _)

/-- Integrability of the `F₃` integrand on `[0, 1]` for all `|s| ≤ 1`. -/
theorem brietF3_integrable {s : ℝ} (hs : |s| ≤ 1) :
    IntervalIntegrable (fun p : ℝ => (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2)) volume 0 1 := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
  by_cases h1 : s ^ 2 = 1
  · have hcont : Continuous (fun p : ℝ => Real.sqrt (1 - p ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    refine (hcont.intervalIntegrable 0 1).congr fun p hp => ?_
    rw [Set.uIoc_of_le zero_le_one] at hp
    rw [h1, one_mul]
    by_cases hp1 : p = 1
    · subst hp1; simp
    · have hpos : 0 < 1 - p ^ 2 := by
        have hlt : p < 1 := lt_of_le_of_ne hp.2 hp1
        nlinarith [hp.1, hlt]
      exact (Real.div_sqrt).symm
  · have hlt : s ^ 2 < 1 := lt_of_le_of_ne hs2 h1
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div (continuous_const.sub (continuous_pow 2)).continuousOn
      (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).continuousOn
      fun p hp => ?_
    have hpos : 0 < 1 - s ^ 2 * p ^ 2 := by
      have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      nlinarith [sq_nonneg s, sq_nonneg p]
    exact (Real.sqrt_pos.mpr hpos).ne'

/-- Quarter-circle area `∫₀¹ √(1 - p²) dp = π / 4`. -/
private theorem integral_sqrt_one_sub_sq :
    ∫ p in (0 : ℝ)..1, Real.sqrt (1 - p ^ 2) = Real.pi / 4 := by
  let F : ℝ → ℝ := fun p => (p * Real.sqrt (1 - p ^ 2) + Real.arcsin p) / 2
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_id.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_pow 2)))).add Real.continuous_arcsin).div_const 2
  have hderiv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Real.sqrt (1 - p ^ 2)) p := fun p hp => by
    have hpos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hne : 1 - p ^ 2 ≠ 0 := hpos.ne'
    have hsq_pos : 0 < Real.sqrt (1 - p ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * p)) p := by
      have h := (hasDerivAt_pow 2 p).const_sub (1 : ℝ)
      convert h using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        (-(2 * p) / (2 * Real.sqrt (1 - p ^ 2))) p :=
      h1.sqrt hne
    have h3 : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - x ^ 2))
        (1 * Real.sqrt (1 - p ^ 2) + p * (-(2 * p) / (2 * Real.sqrt (1 - p ^ 2)))) p :=
      (hasDerivAt_id p).mul h2
    have h4 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - p ^ 2)) p :=
      Real.hasDerivAt_arcsin (by linarith [hp.1]) (by linarith [hp.2])
    have h5 := (h3.add h4).div_const 2
    have heq : (1 * Real.sqrt (1 - p ^ 2) + p * (-(2 * p) / (2 * Real.sqrt (1 - p ^ 2))) +
        1 / Real.sqrt (1 - p ^ 2)) / 2 = Real.sqrt (1 - p ^ 2) := by
      field_simp [hsq_pos.ne']
      have hsq : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hpos.le
      nlinarith
    rwa [heq] at h5
  have hint : IntervalIntegrable (fun p : ℝ => Real.sqrt (1 - p ^ 2)) volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [F, one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_add, Real.arcsin_one,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one, Real.arcsin_zero, add_zero]
  ring

/-- `F₃(1) = 1`. -/
@[simp] theorem brietF3_one : brietF3 1 = 1 := by
  unfold brietF3
  have heq : ∫ p in (0 : ℝ)..1, (1 - p ^ 2) / Real.sqrt (1 - 1 ^ 2 * p ^ 2) =
      ∫ p in (0 : ℝ)..1, Real.sqrt (1 - p ^ 2) := by
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    rw [one_pow, one_mul]
    by_cases hp1 : p = 1
    · subst hp1; simp
    · have hpos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, lt_of_le_of_ne hp.2 hp1]
      exact Real.div_sqrt
  rw [heq, integral_sqrt_one_sub_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- For `s ∈ [0, 1]`, `F₃(s) ≤ s`. -/
theorem brietF3_le_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : brietF3 s ≤ s := by
  unfold brietF3
  have hint_l : IntervalIntegrable (fun p : ℝ => (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2))
      volume 0 1 := brietF3_integrable (abs_le.mpr ⟨by linarith, hs1⟩)
  have hint_r : IntervalIntegrable (fun p : ℝ => Real.sqrt (1 - p ^ 2)) volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).intervalIntegrable 0 1
  have hle : ∫ p in (0 : ℝ)..1, (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2) ≤
      ∫ p in (0 : ℝ)..1, Real.sqrt (1 - p ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_l hint_r fun p hp => ?_
    by_cases hp1 : p = 1
    · subst hp1; simp
    · have hpos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, lt_of_le_of_ne hp.2 hp1]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hge : 1 - p ^ 2 ≤ 1 - s ^ 2 * p ^ 2 := by
        have hmul : s ^ 2 * p ^ 2 ≤ 1 * p ^ 2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg p)
        linarith
      have hsq : Real.sqrt (1 - p ^ 2) ≤ Real.sqrt (1 - s ^ 2 * p ^ 2) := Real.sqrt_le_sqrt hge
      have hsq_pos : 0 < Real.sqrt (1 - p ^ 2) := Real.sqrt_pos.mpr hpos
      calc (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2)
          ≤ (1 - p ^ 2) / Real.sqrt (1 - p ^ 2) :=
            div_le_div_of_nonneg_left hpos.le hsq_pos hsq
        _ = Real.sqrt (1 - p ^ 2) := Real.div_sqrt
  rw [integral_sqrt_one_sub_sq] at hle
  calc (4 * s / Real.pi) * ∫ p in (0 : ℝ)..1, (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2)
      ≤ (4 * s / Real.pi) * (Real.pi / 4) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = s := by field_simp [Real.pi_ne_zero]

/-- `|F₃(s)| ≤ |s|` for all `s ∈ [-1, 1]` (Remark 2, `rem:s_t_negative`). -/
theorem abs_brietF3_le_abs {s : ℝ} (hs : |s| ≤ 1) : |brietF3 s| ≤ |s| := by
  by_cases h0 : 0 ≤ s
  · rw [abs_of_nonneg h0, abs_of_nonneg (brietF3_nonneg h0)]
    exact brietF3_le_self h0 (le_trans (le_abs_self s) hs)
  · push Not at h0
    have hneg : 0 ≤ -s := by linarith
    have hneg1 : -s ≤ 1 := by linarith [(abs_le.mp hs).1]
    have h1 : brietF3 (-s) ≤ -s := brietF3_le_self hneg hneg1
    have h2 : 0 ≤ brietF3 (-s) := brietF3_nonneg hneg
    rw [brietF3_neg] at h1 h2
    rw [abs_of_neg h0, abs_of_nonpos (by linarith)]
    linarith

/-- Degree-3 polynomial lower bound on `F₃`: for all `u ∈ [0, 1]`,
`(8 / (3 π)) * u * (1 + u² / 10) ≤ F₃(u)`. -/
theorem brietF3_ge_poly3 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (8 / (3 * Real.pi)) * u * (1 + u ^ 2 / 10) ≤ brietF3 u := by
  unfold brietF3
  let g : ℝ → ℝ := fun p => (1 - p ^ 2) * (1 + u ^ 2 * p ^ 2 / 2)
  have hint_g : IntervalIntegrable g volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (continuous_const.sub (continuous_pow 2)).mul
      (continuous_const.add ((continuous_const.mul (continuous_pow 2)).div_const 2))
  have hint_f : IntervalIntegrable (fun p : ℝ => (1 - p ^ 2) / Real.sqrt (1 - u ^ 2 * p ^ 2))
      volume 0 1 := brietF3_integrable (abs_le.mpr ⟨by linarith, hu1⟩)
  have hle : ∫ p in (0 : ℝ)..1, g p ≤
      ∫ p in (0 : ℝ)..1, (1 - p ^ 2) / Real.sqrt (1 - u ^ 2 * p ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_g hint_f fun p hp => ?_
    by_cases hp1 : p = 1
    · subst hp1; simp [g]
    · have hp_lt : p < 1 := lt_of_le_of_ne hp.2 hp1
      have h1p : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp_lt]
      have ht0 : 0 ≤ u ^ 2 * p ^ 2 := by positivity
      have ht1 : u ^ 2 * p ^ 2 < 1 := by
        have hu2 : u ^ 2 ≤ 1 := by nlinarith
        have hp2 : p ^ 2 < 1 := by nlinarith [hp.1, hp_lt]
        calc u ^ 2 * p ^ 2 ≤ 1 * p ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg p)
          _ < 1 := by linarith
      have hpos : 0 < 1 - u ^ 2 * p ^ 2 := by linarith
      have hsq_pos : 0 < Real.sqrt (1 - u ^ 2 * p ^ 2) := Real.sqrt_pos.mpr hpos
      have hbound : (1 + u ^ 2 * p ^ 2 / 2) * Real.sqrt (1 - u ^ 2 * p ^ 2) ≤ 1 := by
        have hsq : ((1 + u ^ 2 * p ^ 2 / 2) * Real.sqrt (1 - u ^ 2 * p ^ 2)) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpos.le]
          set t := u ^ 2 * p ^ 2
          nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) ht0]
        nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + u ^ 2 * p ^ 2 / 2) hsq_pos.le]
      have hinv : 1 + u ^ 2 * p ^ 2 / 2 ≤ 1 / Real.sqrt (1 - u ^ 2 * p ^ 2) := by
        rw [le_div_iff₀ hsq_pos]
        exact hbound
      calc g p = (1 - p ^ 2) * (1 + u ^ 2 * p ^ 2 / 2) := rfl
        _ ≤ (1 - p ^ 2) * (1 / Real.sqrt (1 - u ^ 2 * p ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv h1p.le
        _ = (1 - p ^ 2) / Real.sqrt (1 - u ^ 2 * p ^ 2) := mul_one_div _ _
  have hg_val : ∫ p in (0 : ℝ)..1, g p = (2 / 3 : ℝ) * (1 + u ^ 2 / 10) := by
    let G : ℝ → ℝ := fun p => p - p ^ 3 / 3 + u ^ 2 / 2 * (p ^ 3 / 3 - p ^ 5 / 5)
    have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g p) p := fun p _ => by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - 3 * p ^ 2 / 3) p := by
        have h := (hasDerivAt_id' p).sub ((hasDerivAt_pow 3 p).div_const 3)
        convert h using 1
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 5 / 5)
          (3 * p ^ 2 / 3 - 5 * p ^ 4 / 5) p := by
        have h := ((hasDerivAt_pow 3 p).div_const 3).sub ((hasDerivAt_pow 5 p).div_const 5)
        convert h using 1
      have h3 := h1.add (h2.const_mul (u ^ 2 / 2))
      convert h3 using 1
      simp only [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    simp only [G]; ring
  rw [hg_val] at hle
  calc (8 / (3 * Real.pi)) * u * (1 + u ^ 2 / 10)
      = (4 * u / Real.pi) * ((2 / 3 : ℝ) * (1 + u ^ 2 / 10)) := by ring
    _ ≤ (4 * u / Real.pi) * ∫ p in (0 : ℝ)..1, (1 - p ^ 2) / Real.sqrt (1 - u ^ 2 * p ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)

/-- Closed-form expression for `F₃(s)` on `0 < |s| ≤ 1`:
`F₃(s) = (2 / (π s²)) ((2 s² - 1) arcsin s + s √(1 - s²))`. -/
theorem brietF3_eq_closed {s : ℝ} (hs0 : s ≠ 0) (hs1 : |s| ≤ 1) :
    brietF3 s =
      (2 / (Real.pi * s ^ 2)) * ((2 * s ^ 2 - 1) * Real.arcsin s + s * Real.sqrt (1 - s ^ 2)) := by
  unfold brietF3
  let G : ℝ → ℝ := fun p =>
    ((2 * s ^ 2 - 1) * Real.arcsin (s * p) + s * p * Real.sqrt (1 - s ^ 2 * p ^ 2)) / (2 * s ^ 3)
  have hcont : ContinuousOn G (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.mul
      (Real.continuous_arcsin.comp (continuous_const.mul continuous_id))).add
      ((continuous_const.mul continuous_id).mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))))).div_const _)
  have hderiv : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G ((1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2)) p := fun p hp => by
    have hsp_abs : |s * p| < 1 := by
      rw [abs_mul, abs_of_pos hp.1]
      calc |s| * p ≤ 1 * p := mul_le_mul_of_nonneg_right hs1 hp.1.le
        _ < 1 := by linarith [hp.2]
    have hsp_bounds := abs_lt.mp hsp_abs
    have hpos : 0 < 1 - s ^ 2 * p ^ 2 := by
      have : (s * p) ^ 2 < 1 := by nlinarith [hsp_bounds.1, hsp_bounds.2]
      linarith [show (s * p) ^ 2 = s ^ 2 * p ^ 2 by ring]
    have hsq_pos : 0 < Real.sqrt (1 - s ^ 2 * p ^ 2) := Real.sqrt_pos.mpr hpos
    have hlin : HasDerivAt (fun x : ℝ => s * x) s p := by
      simpa using (hasDerivAt_id p).const_mul s
    have harc : HasDerivAt (fun x : ℝ => Real.arcsin (s * x))
        (1 / Real.sqrt (1 - (s * p) ^ 2) * s) p :=
      (Real.hasDerivAt_arcsin hsp_bounds.1.ne' hsp_bounds.2.ne).comp p hlin
    have hinner : HasDerivAt (fun x : ℝ => 1 - s ^ 2 * x ^ 2) (-(s ^ 2 * (2 * p))) p := by
      have h := ((hasDerivAt_pow 2 p).const_mul (s ^ 2)).const_sub (1 : ℝ)
      convert h using 1; ring
    have hroot : HasDerivAt (fun x : ℝ => Real.sqrt (1 - s ^ 2 * x ^ 2))
        (-(s ^ 2 * (2 * p)) / (2 * Real.sqrt (1 - s ^ 2 * p ^ 2))) p :=
      hinner.sqrt hpos.ne'
    have hprod : HasDerivAt (fun x : ℝ => s * x * Real.sqrt (1 - s ^ 2 * x ^ 2))
        (s * Real.sqrt (1 - s ^ 2 * p ^ 2) +
          s * p * (-(s ^ 2 * (2 * p)) / (2 * Real.sqrt (1 - s ^ 2 * p ^ 2)))) p :=
      hlin.mul hroot
    have htot := ((harc.const_mul (2 * s ^ 2 - 1)).add hprod).div_const (2 * s ^ 3)
    have hsp2 : (s * p) ^ 2 = s ^ 2 * p ^ 2 := by ring
    rw [hsp2] at htot
    have heq : ((2 * s ^ 2 - 1) * (1 / Real.sqrt (1 - s ^ 2 * p ^ 2) * s) +
        (s * Real.sqrt (1 - s ^ 2 * p ^ 2) +
          s * p * (-(s ^ 2 * (2 * p)) / (2 * Real.sqrt (1 - s ^ 2 * p ^ 2))))) / (2 * s ^ 3) =
        (1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2) := by
      have hs3 : 2 * s ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hs0)
      field_simp [hsq_pos.ne', hs0]
      have hsq : Real.sqrt (1 - s ^ 2 * p ^ 2) ^ 2 = 1 - s ^ 2 * p ^ 2 := Real.sq_sqrt hpos.le
      nlinarith
    rwa [heq] at htot
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (brietF3_integrable hs1)]
  simp only [G, mul_one, one_pow, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    Real.arcsin_zero, zero_add]
  field_simp [Real.pi_ne_zero, hs0]
  ring

end BrietF3

/-! ### Section 2: Laplace Transform and 2D Gaussian Moments -/

section GaussianMoments

/-- Laplace transform of `1 / R`: `∫₀^∞ a^(-1/2) e^(-R² a) da = √π / R` (`R > 0`). -/
private theorem integral_laplace_inv_sqrt {R : ℝ} (hR : 0 < R) :
    ∫ a in Set.Ioi (0 : ℝ), (Real.sqrt a)⁻¹ * Real.exp (-(R ^ 2 * a)) = Real.sqrt Real.pi / R := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ)) (r := R ^ 2)
    (by norm_num) (sq_pos_of_pos hR)
  have hcongr : ∫ a in Set.Ioi (0 : ℝ), (Real.sqrt a)⁻¹ * Real.exp (-(R ^ 2 * a)) =
      ∫ a in Set.Ioi (0 : ℝ), a ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(R ^ 2 * a)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    congr 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt ha),
      ← Real.sqrt_eq_rpow]
  rw [hcongr, h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one,
    Real.sqrt_one, Real.sqrt_sq hR.le]
  ring

/-- Integrability of `a ↦ (√a)⁻¹ e^(-R² a)` on `(0, ∞)` (`R > 0`). -/
private theorem integrableOn_laplace_inv_sqrt {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun a : ℝ => (Real.sqrt a)⁻¹ * Real.exp (-(R ^ 2 * a))) (Set.Ioi 0) volume := by
  have h : IntegrableOn (fun a : ℝ => a ^ (-(1 / 2 : ℝ)) * Real.exp (-(R ^ 2 * a)))
      (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun a : ℝ => a ^ ((1 / 2 : ℝ) - 1) * Real.exp (-a)) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
        (fun _ _ => mul_comm _ _) measurableSet_Ioi
    have hsc' : IntegrableOn (fun a : ℝ => (R ^ 2 * a) ^ ((1 / 2 : ℝ) - 1) *
        Real.exp (-(R ^ 2 * a))) (Set.Ioi 0) := by
      have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-x)) (0 : ℝ) (sq_pos_of_pos hR)
      rw [mul_zero] at hiff
      exact hiff.mpr h2
    have hmul : IntegrableOn (fun a : ℝ => (R ^ 2) ^ (1 / 2 : ℝ) *
        ((R ^ 2 * a) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(R ^ 2 * a)))) (Set.Ioi 0) :=
      hsc'.const_mul ((R ^ 2) ^ (1 / 2 : ℝ))
    refine hmul.congr_fun (fun a ha => ?_) measurableSet_Ioi
    have ha0 : 0 ≤ a := le_of_lt ha
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    dsimp only
    rw [Real.mul_rpow hR2 ha0, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      ← mul_assoc, ← mul_assoc, ← Real.rpow_add (sq_pos_of_pos hR)]
    simp
  refine h.congr_fun (fun a ha => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg (le_of_lt ha), ← Real.sqrt_eq_rpow]

/-- Second moment of a centered Gaussian: `∫ x, x² e^(-b x²) = √(π / b) / (2 b)` (`b > 0`). -/
private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt (Real.pi / b) / (4 * b) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := b)
      (by norm_num) (by norm_num) hb
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp
    rw [hcongr, h, show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    have hbp : b ^ (-(3 / 2 : ℝ)) = 1 / (b * Real.sqrt b) := by
      rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hb,
        Real.rpow_neg_one, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
      field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']
    rw [show -((2 : ℝ) + 1) / 2 = -(3 / 2 : ℝ) by norm_num, hbp, Real.sqrt_div Real.pi_pos.le]
    field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']
    ring
  have hint : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    exact this.congr (Filter.Eventually.of_forall fun x => by simp)
  have hsplit : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      (∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)) +
      (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)) := by
    rw [← Set.compl_Iic]
    exact (MeasureTheory.integral_add_compl measurableSet_Iic hint).symm
  have hneg : ∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x => x ^ 2 * Real.exp (-b * x ^ 2))
    simp only [neg_zero, neg_sq] at h1
    exact h1.symm
  rw [hsplit, hneg, hIoi]
  ring

/-- Odd first moment of a centered Gaussian vanishes: `∫ x, x e^(-b x²) = 0` (`b > 0`). -/
private theorem integral_mul_exp_neg_mul_sq_eq_zero {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hint : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq hb
  have hsplit : ∫ x : ℝ, x * Real.exp (-b * x ^ 2) =
      (∫ x in Set.Iic (0 : ℝ), x * Real.exp (-b * x ^ 2)) +
      (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2)) := by
    rw [← Set.compl_Iic]
    exact (MeasureTheory.integral_add_compl measurableSet_Iic hint).symm
  have hneg : ∫ x in Set.Iic (0 : ℝ), x * Real.exp (-b * x ^ 2) =
      -(∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2)) := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x => x * Real.exp (-b * x ^ 2))
    simp only [neg_zero] at h1
    have hfn : (fun x : ℝ => (-x) * Real.exp (-b * (-x) ^ 2)) =
        fun x => -(x * Real.exp (-b * x ^ 2)) := by
      ext x; rw [neg_sq, neg_mul]
    rw [hfn, integral_neg] at h1
    exact h1.symm
  rw [hsplit, hneg, neg_add_cancel]

/-- Standard 1D Gaussian pair measure `N(0,1) × N(0,1)`. -/
private noncomputable def stdGaussPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

private instance : IsProbabilityMeasure stdGaussPair :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

/-- Key 2D Gaussian moment 1: `𝔼[e^(-a X² - b (s X + c Y)²)] = (√D)⁻¹` where
`c = √(1 - s²)` and `D = (1 + 2a)(1 + 2b) - 4 s² a b`. -/
private theorem integral_gaussPair_exp {s a b : ℝ} (hs : |s| < 1) (ha : 0 < a) (hb : 0 < b) :
    let c := Real.sqrt (1 - s ^ 2)
    let D := (1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b
    ∫ z : ℝ × ℝ, Real.exp (-a * z.1 ^ 2 - b * (s * z.1 + c * z.2) ^ 2) ∂stdGaussPair =
      (Real.sqrt D)⁻¹ := by
  dsimp only
  set c := Real.sqrt (1 - s ^ 2)
  set D := (1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b
  have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  set α := 1 + 2 * b * c ^ 2
  have hα : 0 < α := by nlinarith [hc2, hb]
  have hD : 0 < D := by
    have h1 : D = 1 + 2 * a + 2 * b + 4 * a * b * (1 - s ^ 2) := by ring
    have h2 : 0 < 4 * a * b * (1 - s ^ 2) := by
      have : 0 < 1 - s ^ 2 := by linarith
      positivity
    linarith
  have hint : Integrable (fun z : ℝ × ℝ =>
      Real.exp (-a * z.1 ^ 2 - b * (s * z.1 + c * z.2) ^ 2)) stdGaussPair := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z => ?_)
    · exact (Real.continuous_exp.comp (((continuous_const.mul ((continuous_fst).pow 2)).sub
        (continuous_const.mul (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).pow 2))))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg z.1, sq_nonneg (s * z.1 + c * z.2), ha, hb]
  rw [stdGaussPair, MeasureTheory.integral_prod _ hint]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2) ∂(gaussianReal 0 1) =
        (Real.sqrt α)⁻¹ * Real.exp (-(D / α - 1) / 2 * x ^ 2) := fun x => by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      smul_eq_mul]
    set β := 2 * b * s * c / α
    have hsq_id : ∀ y : ℝ,
        -(y ^ 2 / 2) + (-a * x ^ 2 - b * (s * x + c * y) ^ 2) =
          -(α / 2) * (y + β * x) ^ 2 + (-(D / α - 1) / 2 * x ^ 2) := fun y => by
      have hD_id : D = α * (1 + 2 * a + 2 * b * s ^ 2) - 4 * b ^ 2 * s ^ 2 * c ^ 2 := by
        simp only [D, α]
        linear_combination -(2 * b + 4 * a * b) * hc2
      simp only [β]
      field_simp [hα.ne']
      linear_combination x ^ 2 * hD_id
    have hrew : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2)) =
        fun y : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(D / α - 1) / 2 * x ^ 2)) *
          Real.exp (-(α / 2) * (y + β * x) ^ 2) := by
      ext y
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      linarith [hsq_id y]
    rw [hrew, integral_const_mul, MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ => Real.exp (-(α / 2) * y ^ 2)) (β * x), integral_gaussian (α / 2)]
    rw [div_div_eq_mul_div, show Real.pi * 2 = 2 * Real.pi by ring,
      Real.sqrt_div (by positivity)]
    have hpi_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hα_sq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hpi_sq, hα_sq]
  simp_rw [hinner]
  rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hrew2 : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
      Real.exp (-(D / α - 1) / 2 * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(D / (2 * α)) * x ^ 2) := by
    ext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2; field_simp [hα.ne']; ring
  rw [hrew2, integral_const_mul, integral_gaussian (D / (2 * α))]
  rw [show Real.pi / (D / (2 * α)) = (2 * Real.pi) * α / D by field_simp [hα.ne', hD.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hpi_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hα_sq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hD_sq : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp [hpi_sq, hα_sq, hD_sq]

/-- Key 2D Gaussian moment 2: `𝔼[X (s X + c Y) e^(-a X² - b (s X + c Y)²)] = s / (D √D)`. -/
private theorem integral_gaussPair_mul_exp {s a b : ℝ} (hs : |s| < 1) (ha : 0 < a) (hb : 0 < b) :
    let c := Real.sqrt (1 - s ^ 2)
    let D := (1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b
    ∫ z : ℝ × ℝ, z.1 * (s * z.1 + c * z.2) *
        Real.exp (-a * z.1 ^ 2 - b * (s * z.1 + c * z.2) ^ 2) ∂stdGaussPair =
      s / (D * Real.sqrt D) := by
  dsimp only
  set c := Real.sqrt (1 - s ^ 2)
  set D := (1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b
  have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  set α := 1 + 2 * b * c ^ 2
  have hα : 0 < α := by nlinarith [hc2, hb]
  have hD : 0 < D := by
    have h1 : D = 1 + 2 * a + 2 * b + 4 * a * b * (1 - s ^ 2) := by ring
    have h2 : 0 < 4 * a * b * (1 - s ^ 2) := by
      have : 0 < 1 - s ^ 2 := by linarith
      positivity
    linarith
  have hint : Integrable (fun z : ℝ × ℝ => z.1 * (s * z.1 + c * z.2) *
      Real.exp (-a * z.1 ^ 2 - b * (s * z.1 + c * z.2) ^ 2)) stdGaussPair := by
    -- Bounded by `(a * z.1^2 + b * w^2) / (2 * √(a * b)) * exp(...) ≤ 1 / (2 * √(a * b))`
    have hbound_val : ∀ x w : ℝ, |x * w| * Real.exp (-a * x ^ 2 - b * w ^ 2) ≤
        1 / (2 * Real.sqrt (a * b)) := fun x w => by
      have hab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
      have h1 : 2 * Real.sqrt (a * b) * |x * w| ≤ a * x ^ 2 + b * w ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt a * |x| - Real.sqrt b * |w|) ^ 2 := sq_nonneg _
        have hmul_ab : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) :=
          (Real.sqrt_mul ha.le b).symm
        have hexp' : (Real.sqrt a * |x| - Real.sqrt b * |w|) ^ 2 =
            a * x ^ 2 + b * w ^ 2 - 2 * Real.sqrt (a * b) * |x * w| := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, sq_abs, sq_abs,
            abs_mul]
          linear_combination -2 * |x| * |w| * hmul_ab
        linarith
      have hexp : (a * x ^ 2 + b * w ^ 2) * Real.exp (-(a * x ^ 2 + b * w ^ 2)) ≤ 1 := by
        have hle := Real.add_one_le_exp (a * x ^ 2 + b * w ^ 2)
        have hepos : 0 < Real.exp (a * x ^ 2 + b * w ^ 2) := Real.exp_pos _
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hepos]
        linarith
      have hrew : -a * x ^ 2 - b * w ^ 2 = -(a * x ^ 2 + b * w ^ 2) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]
      calc |x * w| * Real.exp (-(a * x ^ 2 + b * w ^ 2)) * (2 * Real.sqrt (a * b))
          = (2 * Real.sqrt (a * b) * |x * w|) * Real.exp (-(a * x ^ 2 + b * w ^ 2)) := by ring
        _ ≤ (a * x ^ 2 + b * w ^ 2) * Real.exp (-(a * x ^ 2 + b * w ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ 1 := hexp
    refine Integrable.of_bound ?_ (1 / (2 * Real.sqrt (a * b)))
      (Filter.Eventually.of_forall fun z => ?_)
    · exact ((continuous_fst.mul ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd))).mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_fst.pow 2)).sub
          (continuous_const.mul (((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)).pow 2)))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact hbound_val z.1 (s * z.1 + c * z.2)
  rw [stdGaussPair, MeasureTheory.integral_prod _ hint]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, x * (s * x + c * y) *
          Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2) ∂(gaussianReal 0 1) =
        (s / (α * Real.sqrt α)) * (x ^ 2 * Real.exp (-(D / α - 1) / 2 * x ^ 2)) := fun x => by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      smul_eq_mul]
    set β := 2 * b * s * c / α
    have hsq_id : ∀ y : ℝ,
        -(y ^ 2 / 2) + (-a * x ^ 2 - b * (s * x + c * y) ^ 2) =
          -(α / 2) * (y + β * x) ^ 2 + (-(D / α - 1) / 2 * x ^ 2) := fun y => by
      have hD_id : D = α * (1 + 2 * a + 2 * b * s ^ 2) - 4 * b ^ 2 * s ^ 2 * c ^ 2 := by
        simp only [D, α]
        linear_combination -(2 * b + 4 * a * b) * hc2
      simp only [β]
      field_simp [hα.ne']
      linear_combination x ^ 2 * hD_id
    have hlin_id : ∀ y : ℝ, s * x + c * y = (s / α) * x + c * (y + β * x) := fun y => by
      simp only [β, α]
      field_simp [hα.ne']
      ring
    have hrew : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        (x * (s * x + c * y) * Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2))) =
        fun y : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * x * Real.exp (-(D / α - 1) / 2 * x ^ 2)) *
          (((s / α) * x) * Real.exp (-(α / 2) * (y + β * x) ^ 2) +
            c * ((y + β * x) * Real.exp (-(α / 2) * (y + β * x) ^ 2))) := by
      ext y
      have hexp : Real.exp (-y ^ 2 / 2) * Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2) =
          Real.exp (-(D / α - 1) / 2 * x ^ 2) * Real.exp (-(α / 2) * (y + β * x) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; linarith [hsq_id y]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
            (x * (s * x + c * y) * Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * x * (s * x + c * y) *
            (Real.exp (-y ^ 2 / 2) * Real.exp (-a * x ^ 2 - b * (s * x + c * y) ^ 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * x * ((s / α) * x + c * (y + β * x)) *
            (Real.exp (-(D / α - 1) / 2 * x ^ 2) *
              Real.exp (-(α / 2) * (y + β * x) ^ 2)) := by rw [hexp, hlin_id y]
        _ = _ := by ring
    rw [hrew, integral_const_mul]
    have hint1 : Integrable
        (fun y : ℝ => ((s / α) * x) * Real.exp (-(α / 2) * (y + β * x) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < α / 2)).comp_add_right (β * x)).const_mul _
    have hint2 : Integrable
        (fun y : ℝ => c * ((y + β * x) * Real.exp (-(α / 2) * (y + β * x) ^ 2))) :=
      ((integrable_mul_exp_neg_mul_sq (by positivity : 0 < α / 2)).comp_add_right
        (β * x)).const_mul _
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      MeasureTheory.integral_add_right_eq_self
        (fun y : ℝ => Real.exp (-(α / 2) * y ^ 2)) (β * x),
      MeasureTheory.integral_add_right_eq_self
        (fun y : ℝ => y * Real.exp (-(α / 2) * y ^ 2)) (β * x),
      integral_gaussian (α / 2),
      integral_mul_exp_neg_mul_sq_eq_zero (by positivity : 0 < α / 2), mul_zero, add_zero]
    rw [div_div_eq_mul_div, show Real.pi * 2 = 2 * Real.pi by ring,
      Real.sqrt_div (by positivity)]
    have hpi_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hα_sq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hpi_sq, hα_sq, hα.ne']
  simp_rw [hinner]
  rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hrew2 : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
      (x ^ 2 * Real.exp (-(D / α - 1) / 2 * x ^ 2))) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(D / (2 * α)) * x ^ 2)) := by
    ext x
    have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-(D / α - 1) / 2 * x ^ 2) =
        Real.exp (-(D / (2 * α)) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
          (x ^ 2 * Real.exp (-(D / α - 1) / 2 * x ^ 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * (Real.exp (-x ^ 2 / 2) *
          Real.exp (-(D / α - 1) / 2 * x ^ 2))) := by ring
      _ = _ := by rw [hexp]
  rw [hrew2, integral_const_mul, integral_sq_mul_exp_neg_mul_sq (by positivity : 0 < D / (2 * α))]
  rw [show Real.pi / (D / (2 * α)) = (2 * Real.pi) * α / D by field_simp [hα.ne', hD.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hpi_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hα_sq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hD_sq : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp [hpi_sq, hα_sq, hD_sq, hα.ne', hD.ne']

end GaussianMoments

/-! ### Section 3: The 2D Parameter Integral Equals `F₃(s)` -/

section ParameterIntegral

/-- Change of variables `φ(p) = p² / (2 (1 - p²))` mapping `(0, 1)` bijectively onto `(0, ∞)`. -/
private noncomputable def phiSub (p : ℝ) : ℝ := p ^ 2 / (2 * (1 - p ^ 2))

private theorem hasDerivAt_phiSub {p : ℝ} (hp : 1 - p ^ 2 ≠ 0) :
    HasDerivAt phiSub (p / (1 - p ^ 2) ^ 2) p := by
  have hden : 2 * (1 - p ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hp
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
  have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x ^ 2)) (2 * (-(2 * p))) p := by
    have h := ((hasDerivAt_pow 2 p).const_sub (1 : ℝ)).const_mul 2
    convert h using 1; ring
  have hq := h1.fun_div h2 hden
  unfold phiSub
  convert hq using 1
  field_simp [hp]
  ring

private theorem phiSub_injOn : Set.InjOn phiSub (Set.Ioo 0 1) := by
  intro p hp q hq heq
  have hp1 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hq1 : 0 < 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
  simp only [phiSub] at heq
  have h2 : p ^ 2 * (2 * (1 - q ^ 2)) = q ^ 2 * (2 * (1 - p ^ 2)) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp heq
  nlinarith [hp.1, hq.1]

private theorem phiSub_image : phiSub '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp1 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    exact div_pos (sq_pos_of_pos hp.1) (by positivity)
  · intro ha
    have hden : 0 < 1 + 2 * a := by linarith [Set.mem_Ioi.mp ha]
    refine ⟨Real.sqrt (2 * a / (1 + 2 * a)), ⟨?_, ?_⟩, ?_⟩
    · exact Real.sqrt_pos.mpr (div_pos (by linarith [Set.mem_Ioi.mp ha]) hden)
    · rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]
      linarith
    · simp only [phiSub]
      rw [Real.sq_sqrt (div_nonneg (by linarith [Set.mem_Ioi.mp ha]) hden.le)]
      field_simp [hden.ne']
      ring

/-- Inner `q`-integral: `∫₀¹ (1 - q²) / (1 - c² q²)^(5/2) dq = 2 / (3 √(1 - c²))` for `|c| < 1`. -/
private theorem integral_q_briet {c : ℝ} (hc : |c| < 1) :
    ∫ q in Set.Ioo (0 : ℝ) 1, (1 - q ^ 2) / ((1 - c ^ 2 * q ^ 2) ^ 2 *
        Real.sqrt (1 - c ^ 2 * q ^ 2)) = 2 / (3 * Real.sqrt (1 - c ^ 2)) := by
  have hc2 : c ^ 2 < 1 := by nlinarith [(abs_lt.mp hc).1, (abs_lt.mp hc).2]
  have hpos_all : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - c ^ 2 * q ^ 2 := fun q hq => by
    have hq2 : q ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
    nlinarith [sq_nonneg c, sq_nonneg q]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let H : ℝ → ℝ := fun q =>
    (q - (1 + 2 * c ^ 2) / 3 * q ^ 3) / ((1 - c ^ 2 * q ^ 2) * Real.sqrt (1 - c ^ 2 * q ^ 2))
  have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H
      ((1 - q ^ 2) / ((1 - c ^ 2 * q ^ 2) ^ 2 * Real.sqrt (1 - c ^ 2 * q ^ 2))) q := fun q hq => by
    rw [Set.uIcc_of_le zero_le_one] at hq
    have hpos : 0 < 1 - c ^ 2 * q ^ 2 := hpos_all q hq
    have hsq_pos : 0 < Real.sqrt (1 - c ^ 2 * q ^ 2) := Real.sqrt_pos.mpr hpos
    have hnum : HasDerivAt (fun x : ℝ => x - (1 + 2 * c ^ 2) / 3 * x ^ 3)
        (1 - (1 + 2 * c ^ 2) / 3 * (3 * q ^ 2)) q := by
      have h := (hasDerivAt_id' q).sub ((hasDerivAt_pow 3 q).const_mul ((1 + 2 * c ^ 2) / 3))
      convert h using 1
    have hinner : HasDerivAt (fun x : ℝ => 1 - c ^ 2 * x ^ 2) (-(c ^ 2 * (2 * q))) q := by
      have h := ((hasDerivAt_pow 2 q).const_mul (c ^ 2)).const_sub (1 : ℝ)
      convert h using 1; ring
    have hroot : HasDerivAt (fun x : ℝ => Real.sqrt (1 - c ^ 2 * x ^ 2))
        (-(c ^ 2 * (2 * q)) / (2 * Real.sqrt (1 - c ^ 2 * q ^ 2))) q :=
      hinner.sqrt hpos.ne'
    have hden : HasDerivAt (fun x : ℝ => (1 - c ^ 2 * x ^ 2) * Real.sqrt (1 - c ^ 2 * x ^ 2))
        (-(c ^ 2 * (2 * q)) * Real.sqrt (1 - c ^ 2 * q ^ 2) +
          (1 - c ^ 2 * q ^ 2) * (-(c ^ 2 * (2 * q)) / (2 * Real.sqrt (1 - c ^ 2 * q ^ 2)))) q :=
      hinner.mul hroot
    have hq' := hnum.fun_div hden (mul_ne_zero hpos.ne' hsq_pos.ne')
    convert hq' using 1
    set u := 1 - c ^ 2 * q ^ 2
    set r := Real.sqrt u
    have hu : u ≠ 0 := hpos.ne'
    have hr : r ≠ 0 := hsq_pos.ne'
    have hsq : r ^ 2 = u := Real.sq_sqrt hpos.le
    have hnum_eq : ((1 - (1 + 2 * c ^ 2) / 3 * (3 * q ^ 2)) * (u * r) -
        (q - (1 + 2 * c ^ 2) / 3 * q ^ 3) *
          (-(c ^ 2 * (2 * q)) * r + u * (-(c ^ 2 * (2 * q)) / (2 * r)))) * (2 * r) =
        2 * u * (1 - q ^ 2) := by
      have hsub : u * (-(c ^ 2 * (2 * q)) / (2 * r)) * (2 * r) = -(u * (c ^ 2 * (2 * q))) := by
        field_simp [hr]
      have h1 : ((1 - (1 + 2 * c ^ 2) / 3 * (3 * q ^ 2)) * (u * r) -
          (q - (1 + 2 * c ^ 2) / 3 * q ^ 3) *
            (-(c ^ 2 * (2 * q)) * r + u * (-(c ^ 2 * (2 * q)) / (2 * r)))) * (2 * r) =
          2 * r ^ 2 * u * (1 - (1 + 2 * c ^ 2) * q ^ 2) +
          (q - (1 + 2 * c ^ 2) / 3 * q ^ 3) * (4 * c ^ 2 * q * r ^ 2) -
          (q - (1 + 2 * c ^ 2) / 3 * q ^ 3) *
            (u * (-(c ^ 2 * (2 * q)) / (2 * r)) * (2 * r)) := by ring
      rw [h1, hsub, hsq]
      simp only [u]; ring
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hu) hr) (pow_ne_zero 2 (mul_ne_zero hu hr))]
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hr)
    calc (1 - q ^ 2) * (u * r) ^ 2 * (2 * r)
        = 2 * u * (1 - q ^ 2) * (u * r ^ 2 * r) := by ring
      _ = ((1 - (1 + 2 * c ^ 2) / 3 * (3 * q ^ 2)) * (u * r) -
            (q - (1 + 2 * c ^ 2) / 3 * q ^ 3) *
              (-(c ^ 2 * (2 * q)) * r + u * (-(c ^ 2 * (2 * q)) / (2 * r)))) *
            (2 * r) * (u ^ 2 * r) := by rw [hnum_eq, hsq]; ring
      _ = _ := by ring
  have hint : IntervalIntegrable (fun q : ℝ =>
      (1 - q ^ 2) / ((1 - c ^ 2 * q ^ 2) ^ 2 * Real.sqrt (1 - c ^ 2 * q ^ 2))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div (continuous_const.sub (continuous_pow 2)).continuousOn
      (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow 2).mul
        (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_const.mul (continuous_pow 2))))).continuousOn
      fun q hq => mul_ne_zero (pow_ne_zero 2 (hpos_all q hq).ne')
        (Real.sqrt_pos.mpr (hpos_all q hq)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [H, one_pow, mul_one, zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero, zero_div]
  have h1c : 0 < 1 - c ^ 2 := by linarith
  field_simp [h1c.ne', (Real.sqrt_pos.mpr h1c).ne']
  ring

/-- The 2D Laplace parameter integral equals `brietF3 s` for `|s| < 1`. -/
private theorem integral_ab_eq_brietF3 {s : ℝ} (hs : |s| < 1) :
    (3 * s / Real.pi) *
      ∫ a in Set.Ioi (0 : ℝ), ∫ b in Set.Ioi (0 : ℝ),
        (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ /
          (((1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b) ^ 2 *
            Real.sqrt ((1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b)) =
      brietF3 s := by
  have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hderiv_w : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt phiSub (p / (1 - p ^ 2) ^ 2) (Set.Ioo 0 1) p := fun p hp =>
    (hasDerivAt_phiSub (by nlinarith [hp.1, hp.2])).hasDerivWithinAt
  have houter : ∀ f : ℝ → ℝ, ∫ a in Set.Ioi (0 : ℝ), f a =
      ∫ p in Set.Ioo (0 : ℝ) 1, (p / (1 - p ^ 2) ^ 2) * f (phiSub p) := fun f => by
    rw [← phiSub_image, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv_w phiSub_injOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    have hpos : 0 < p / (1 - p ^ 2) ^ 2 := div_pos hp.1 (sq_pos_of_pos (by nlinarith [hp.1, hp.2]))
    rw [smul_eq_mul, abs_of_pos hpos]
  rw [houter]
  have hinner_eq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (p / (1 - p ^ 2) ^ 2) * ∫ b in Set.Ioi (0 : ℝ),
          (Real.sqrt (phiSub p))⁻¹ * (Real.sqrt b)⁻¹ /
            (((1 + 2 * phiSub p) * (1 + 2 * b) - 4 * s ^ 2 * phiSub p * b) ^ 2 *
              Real.sqrt ((1 + 2 * phiSub p) * (1 + 2 * b) - 4 * s ^ 2 * phiSub p * b)) =
        (4 / 3 : ℝ) * ((1 - p ^ 2) / Real.sqrt (1 - s ^ 2 * p ^ 2)) := fun p hp => by
    rw [houter, ← integral_const_mul]
    have hp1 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hsp : |s * p| < 1 := by
      rw [abs_mul, abs_of_pos hp.1]
      exact (mul_le_mul_of_nonneg_right hs.le hp.1.le).trans_lt (by linarith [hp.2])
    have hcongr : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        (p / (1 - p ^ 2) ^ 2) *
          ((q / (1 - q ^ 2) ^ 2) *
            ((Real.sqrt (phiSub p))⁻¹ * (Real.sqrt (phiSub q))⁻¹ /
              (((1 + 2 * phiSub p) * (1 + 2 * phiSub q) - 4 * s ^ 2 * phiSub p * phiSub q) ^ 2 *
                Real.sqrt ((1 + 2 * phiSub p) * (1 + 2 * phiSub q) -
                  4 * s ^ 2 * phiSub p * phiSub q)))) =
          2 * (1 - p ^ 2) * ((1 - q ^ 2) /
            ((1 - (s * p) ^ 2 * q ^ 2) ^ 2 * Real.sqrt (1 - (s * p) ^ 2 * q ^ 2))) := fun q hq => by
      have hq1 : 0 < 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
      have h1spq : 0 < 1 - s ^ 2 * p ^ 2 * q ^ 2 := by
        have hp2 : p ^ 2 < 1 := by nlinarith [hp.1, hp.2]
        have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
        have hsp2 : s ^ 2 * p ^ 2 < 1 := by
          calc s ^ 2 * p ^ 2 ≤ 1 * p ^ 2 := mul_le_mul_of_nonneg_right hs2.le (sq_nonneg p)
            _ < 1 := by linarith
        have hspq2 : s ^ 2 * p ^ 2 * q ^ 2 < 1 := by
          calc s ^ 2 * p ^ 2 * q ^ 2 ≤ 1 * q ^ 2 :=
                mul_le_mul_of_nonneg_right hsp2.le (sq_nonneg q)
            _ < 1 := by linarith
        linarith
      have hD_eq : (1 + 2 * phiSub p) * (1 + 2 * phiSub q) - 4 * s ^ 2 * phiSub p * phiSub q =
          (1 - s ^ 2 * p ^ 2 * q ^ 2) / ((1 - p ^ 2) * (1 - q ^ 2)) := by
        simp only [phiSub]; field_simp [hp1.ne', hq1.ne']; ring
      have hsq_p : Real.sqrt (phiSub p) = p / Real.sqrt (2 * (1 - p ^ 2)) := by
        simp only [phiSub]; rw [Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp.1.le]
      have hsq_q : Real.sqrt (phiSub q) = q / Real.sqrt (2 * (1 - q ^ 2)) := by
        simp only [phiSub]; rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_sq hq.1.le]
      have hsq_D : Real.sqrt ((1 - s ^ 2 * p ^ 2 * q ^ 2) / ((1 - p ^ 2) * (1 - q ^ 2))) =
          Real.sqrt (1 - s ^ 2 * p ^ 2 * q ^ 2) /
            (Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2)) := by
        rw [Real.sqrt_div h1spq.le, Real.sqrt_mul hp1.le]
      rw [hD_eq, hsq_p, hsq_q, hsq_D,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (s * p) ^ 2 * q ^ 2 = s ^ 2 * p ^ 2 * q ^ 2 by ring]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hp1s : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
      have hq1s : Real.sqrt (1 - q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq1).ne'
      have hDs : Real.sqrt (1 - s ^ 2 * p ^ 2 * q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1spq).ne'
      field_simp [hp.1.ne', hq.1.ne', hp1.ne', hq1.ne', h1spq.ne', h2ne, hp1s, hq1s, hDs]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqp : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hp1.le
      have hsqq : Real.sqrt (1 - q ^ 2) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt hq1.le
      rw [hsq2, hsqp, hsqq]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, integral_q_briet hsp,
      show (s * p) ^ 2 = s ^ 2 * p ^ 2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  unfold brietF3
  ring

end ParameterIntegral

/-! ### Section 4: 3D Gaussian Expectation Equals `F₃(s)` -/

section Gaussian3D

private theorem dotProduct3_nonneg (g : Fin 3 → ℝ) : 0 ≤ g ⬝ᵥ g := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  positivity

private theorem dotProduct3_pos_of_ne_zero {g : Fin 3 → ℝ} (hg : g ≠ 0) : 0 < g ⬝ᵥ g := by
  refine lt_of_le_of_ne (dotProduct3_nonneg g) fun heq => hg ?_
  have hsum : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using heq.symm
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
    nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]

/-- Normalize a 3D vector to a unit vector (defaulting to `(1, 0, 0)` at `0`). -/
@[expose] noncomputable def normalizeVec3 (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if g = 0 then ![1, 0, 0] else (Real.sqrt (g ⬝ᵥ g))⁻¹ • g

/-- `normalizeVec3 g` always has unit Euclidean norm (`b · b = 1`). -/
theorem normalizeVec3_unit (g : Fin 3 → ℝ) : normalizeVec3 g ⬝ᵥ normalizeVec3 g = 1 := by
  unfold normalizeVec3
  split_ifs with h0
  · simp [dotProduct, Fin.sum_univ_three]
  · have hpos : 0 < g ⬝ᵥ g := dotProduct3_pos_of_ne_zero h0
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Cauchy–Schwarz for 3D dot products: `|a · b| ≤ √(a · a) * √(b · b)`. -/
private theorem abs_dotProduct_le_sqrt_mul_sqrt (a b : Fin 3 → ℝ) :
    |a ⬝ᵥ b| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have ha : 0 ≤ a ⬝ᵥ a := dotProduct3_nonneg a
  have hsq : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul ha]
  exact Real.sqrt_le_sqrt hsq

/-- Measurability of `normalizeVec3`. -/
private theorem measurable_normalizeVec3 : Measurable normalizeVec3 := by
  unfold normalizeVec3
  have hmeas0 : MeasurableSet ({0} : Set (Fin 3 → ℝ)) := measurableSet_singleton 0
  refine Measurable.ite hmeas0 measurable_const ?_
  have hdot : Measurable (fun g : Fin 3 → ℝ => g ⬝ᵥ g) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul (measurable_pi_apply i)
  exact ((Real.continuous_sqrt.measurable.comp hdot).inv).smul measurable_id

/-- Three i.i.d. pairs `(x_r, y_r) ~ N(0, 1) × N(0, 1)`. -/
private noncomputable def stdGaussPair3 : Measure (Fin 3 → ℝ × ℝ) :=
  Measure.pi fun _ : Fin 3 => stdGaussPair

private instance : IsProbabilityMeasure stdGaussPair3 :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => stdGaussPair))

/-- Under `N(0, 1) × N(0, 1)` repeated 3 times, `X ≠ 0` and `s X + c Y ≠ 0` a.s. (`|s| < 1`). -/
private theorem ae_ne_zero_stdGaussPair3 {s : ℝ} (hs : |s| < 1) :
    ∀ᵐ p : Fin 3 → ℝ × ℝ ∂stdGaussPair3,
      (fun r => (p r).1) ≠ 0 ∧ (fun r => s * (p r).1 + Real.sqrt (1 - s ^ 2) * (p r).2) ≠ 0 := by
  have h1 : ∀ᵐ p : Fin 3 → ℝ × ℝ ∂stdGaussPair3, (p 0).1 ≠ 0 := by
    have hq :=
      MeasureTheory.Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => stdGaussPair) 0
    have h0 : stdGaussPair {z : ℝ × ℝ | z.1 = 0} = 0 := by
      have heq : {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext z; simp
      rw [heq, stdGaussPair, Measure.prod_prod]
      have hg0 : gaussianReal 0 1 {0} = 0 := by
        rw [ProbabilityTheory.gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
        simp
      rw [hg0, zero_mul]
    have h0' : stdGaussPair {z : ℝ × ℝ | ¬z.1 ≠ 0} = 0 := by simpa only [not_not] using h0
    exact hq.ae (ae_iff.mpr h0')
  have h2 : ∀ᵐ p : Fin 3 → ℝ × ℝ ∂stdGaussPair3,
      s * (p 0).1 + Real.sqrt (1 - s ^ 2) * (p 0).2 ≠ 0 := by
    have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    have hc_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hq :=
      MeasureTheory.Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => stdGaussPair) 0
    have h0 : stdGaussPair {z : ℝ × ℝ | s * z.1 + Real.sqrt (1 - s ^ 2) * z.2 = 0} = 0 := by
      have hmeas : MeasurableSet {z : ℝ × ℝ | s * z.1 + Real.sqrt (1 - s ^ 2) * z.2 = 0} :=
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
          (measurableSet_singleton 0)
      rw [stdGaussPair, Measure.prod_apply hmeas]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr ?_
      refine Filter.Eventually.of_forall fun x => ?_
      have hsec : Prod.mk x ⁻¹' {z : ℝ × ℝ | s * z.1 + Real.sqrt (1 - s ^ 2) * z.2 = 0} =
          {-(s * x / Real.sqrt (1 - s ^ 2))} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [hc_pos.ne']; linarith
        · intro h; subst h; field_simp [hc_pos.ne']; ring
      dsimp only
      rw [hsec, ProbabilityTheory.gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
      simp
    have h0' : stdGaussPair {z : ℝ × ℝ | ¬s * z.1 + Real.sqrt (1 - s ^ 2) * z.2 ≠ 0} = 0 := by
      simpa only [not_not] using h0
    exact hq.ae (ae_iff.mpr h0')
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨fun h => hp1 (congrFun h 0), fun h => hp2 (congrFun h 0)⟩

/-- Core 3D Gaussian rounding theorem for `|s| < 1`:
`𝔼[normalizeVec3 X · normalizeVec3 (s X + √(1 - s²) Y)] = F₃(s)`. -/
private theorem integral_stdGaussPair3_dotProduct {s : ℝ} (hs : |s| < 1) :
    ∫ p : Fin 3 → ℝ × ℝ,
      normalizeVec3 (fun r => (p r).1) ⬝ᵥ
        normalizeVec3 (fun r => s * (p r).1 + Real.sqrt (1 - s ^ 2) * (p r).2) ∂stdGaussPair3 =
      brietF3 s := by
  set c := Real.sqrt (1 - s ^ 2)
  let X : (Fin 3 → ℝ × ℝ) → (Fin 3 → ℝ) := fun p r => (p r).1
  let W : (Fin 3 → ℝ × ℝ) → (Fin 3 → ℝ) := fun p r => s * (p r).1 + c * (p r).2
  let μab : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
  let Φ : (Fin 3 → ℝ × ℝ) → ℝ × ℝ → ℝ := fun p ab =>
    (Real.sqrt ab.1)⁻¹ * (Real.sqrt ab.2)⁻¹ * (X p ⬝ᵥ W p) *
      Real.exp (-ab.1 * (X p ⬝ᵥ X p) - ab.2 * (W p ⬝ᵥ W p))
  -- Step 1: rewrite pointwise a.e. as `(1 / π) * ∫_{ab} Φ p ab ∂μab`
  have hpoint : ∀ᵐ p ∂stdGaussPair3,
      normalizeVec3 (X p) ⬝ᵥ normalizeVec3 (W p) = (1 / Real.pi) * ∫ ab, Φ p ab ∂μab := by
    filter_upwards [ae_ne_zero_stdGaussPair3 hs] with p ⟨hXne, hWne⟩
    have hX2 : 0 < X p ⬝ᵥ X p := dotProduct3_pos_of_ne_zero hXne
    have hW2 : 0 < W p ⬝ᵥ W p := dotProduct3_pos_of_ne_zero hWne
    have hRX : 0 < Real.sqrt (X p ⬝ᵥ X p) := Real.sqrt_pos.mpr hX2
    have hRW : 0 < Real.sqrt (W p ⬝ᵥ W p) := Real.sqrt_pos.mpr hW2
    have hsep : (fun ab : ℝ × ℝ => Φ p ab) = fun ab =>
        (X p ⬝ᵥ W p) * (((Real.sqrt ab.1)⁻¹ * Real.exp (-(Real.sqrt (X p ⬝ᵥ X p) ^ 2 * ab.1))) *
          ((Real.sqrt ab.2)⁻¹ * Real.exp (-(Real.sqrt (W p ⬝ᵥ W p) ^ 2 * ab.2)))) := by
      ext ⟨a, b⟩
      simp only [Φ]
      rw [Real.sq_sqrt hX2.le, Real.sq_sqrt hW2.le]
      have hexp : Real.exp (-a * (X p ⬝ᵥ X p) - b * (W p ⬝ᵥ W p)) =
          Real.exp (-(X p ⬝ᵥ X p * a)) * Real.exp (-(W p ⬝ᵥ W p * b)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hsep, integral_const_mul]
    dsimp only [μab]
    rw [MeasureTheory.integral_prod_mul
        (fun a : ℝ => (Real.sqrt a)⁻¹ * Real.exp (-(Real.sqrt (X p ⬝ᵥ X p) ^ 2 * a)))
        (fun b : ℝ => (Real.sqrt b)⁻¹ * Real.exp (-(Real.sqrt (W p ⬝ᵥ W p) ^ 2 * b))),
      integral_laplace_inv_sqrt hRX, integral_laplace_inv_sqrt hRW]
    have hXne' : X p ≠ 0 := hXne
    have hWne' : W p ≠ 0 := hWne
    simp only [normalizeVec3, hXne', hWne', ↓reduceIte, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    field_simp [Real.pi_ne_zero, hRX.ne', hRW.ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  -- Step 2: joint integrability of `Φ` via constant Tonelli bound `π`
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hX : Measurable X :=
      Measurable.of_eval fun r => measurable_fst.comp (measurable_pi_apply r)
    have hW : Measurable W := Measurable.of_eval fun r =>
      (measurable_const.mul (measurable_fst.comp (measurable_pi_apply r))).add
        (measurable_const.mul (measurable_snd.comp (measurable_pi_apply r)))
    have hdot : ∀ (f g : (Fin 3 → ℝ × ℝ) → Fin 3 → ℝ), Measurable f → Measurable g →
        Measurable (fun p => f p ⬝ᵥ g p) := fun f g hf hg => by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun r _ =>
        ((measurable_pi_apply r).comp hf).mul ((measurable_pi_apply r).comp hg)
    have hXp : Measurable (fun q : (Fin 3 → ℝ × ℝ) × ℝ × ℝ => X q.1 ⬝ᵥ X q.1) :=
      (hdot X X hX hX).comp measurable_fst
    have hWp : Measurable (fun q : (Fin 3 → ℝ × ℝ) × ℝ × ℝ => W q.1 ⬝ᵥ W q.1) :=
      (hdot W W hW hW).comp measurable_fst
    have hXWp : Measurable (fun q : (Fin 3 → ℝ × ℝ) × ℝ × ℝ => X q.1 ⬝ᵥ W q.1) :=
      (hdot X W hX hW).comp measurable_fst
    have ha : Measurable (fun q : (Fin 3 → ℝ × ℝ) × ℝ × ℝ => q.2.1) :=
      measurable_fst.comp measurable_snd
    have hb : Measurable (fun q : (Fin 3 → ℝ × ℝ) × ℝ × ℝ => q.2.2) :=
      measurable_snd.comp measurable_snd
    exact (((Real.continuous_sqrt.measurable.comp ha).inv.mul
        (Real.continuous_sqrt.measurable.comp hb).inv).mul hXWp).mul
      (Real.measurable_exp.comp (((ha.neg).mul hXp).sub (hb.mul hWp)))
  have hΦ_int : Integrable (Function.uncurry Φ) (stdGaussPair3.prod μab) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hΦ_meas.eNorm.aemeasurable]
    have hle_pi : ∀ᵐ p ∂stdGaussPair3,
        ∫⁻ ab, ‖Φ p ab‖ₑ ∂μab ≤ ENNReal.ofReal Real.pi := by
      filter_upwards [ae_ne_zero_stdGaussPair3 hs] with p ⟨hXne, hWne⟩
      have hX2 : 0 < X p ⬝ᵥ X p := dotProduct3_pos_of_ne_zero hXne
      have hW2 : 0 < W p ⬝ᵥ W p := dotProduct3_pos_of_ne_zero hWne
      have hRX : 0 < Real.sqrt (X p ⬝ᵥ X p) := Real.sqrt_pos.mpr hX2
      have hRW : 0 < Real.sqrt (W p ⬝ᵥ W p) := Real.sqrt_pos.mpr hW2
      let fa : ℝ → ℝ := fun a => Real.sqrt (X p ⬝ᵥ X p) * ((Real.sqrt a)⁻¹ *
        Real.exp (-(Real.sqrt (X p ⬝ᵥ X p) ^ 2 * a)))
      let fb : ℝ → ℝ := fun b => Real.sqrt (W p ⬝ᵥ W p) * ((Real.sqrt b)⁻¹ *
        Real.exp (-(Real.sqrt (W p ⬝ᵥ W p) ^ 2 * b)))
      have hfa_meas : Measurable (fun a => ENNReal.ofReal (fa a)) :=
        (measurable_const.mul ((Real.continuous_sqrt.measurable.inv).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))).ennreal_ofReal
      have hfb_meas : Measurable (fun b => ENNReal.ofReal (fb b)) :=
        (measurable_const.mul ((Real.continuous_sqrt.measurable.inv).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))).ennreal_ofReal
      have hpt : ∀ ab : ℝ × ℝ,
          ‖Φ p ab‖ₑ ≤ ENNReal.ofReal (fa ab.1) * ENNReal.ofReal (fb ab.2) := by
        rintro ⟨a, b⟩
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ fa a), Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Φ, fa, fb, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          abs_of_pos (Real.exp_pos _)]
        rw [Real.sq_sqrt hX2.le, Real.sq_sqrt hW2.le]
        have hexp : Real.exp (-a * (X p ⬝ᵥ X p) - b * (W p ⬝ᵥ W p)) =
            Real.exp (-(X p ⬝ᵥ X p * a)) * Real.exp (-(W p ⬝ᵥ W p * b)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        have hcs := abs_dotProduct_le_sqrt_mul_sqrt (X p) (W p)
        have hfac : 0 ≤ (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ *
            (Real.exp (-(X p ⬝ᵥ X p * a)) * Real.exp (-(W p ⬝ᵥ W p * b))) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hcs hfac]
      calc ∫⁻ ab, ‖Φ p ab‖ₑ ∂μab
          ≤ ∫⁻ ab, ENNReal.ofReal (fa ab.1) * ENNReal.ofReal (fb ab.2) ∂μab :=
            lintegral_mono hpt
        _ = (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (fa a)) *
            (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (fb b)) :=
            lintegral_prod_mul hfa_meas.aemeasurable hfb_meas.aemeasurable
        _ = ENNReal.ofReal (∫ a in Set.Ioi (0 : ℝ), fa a) *
            ENNReal.ofReal (∫ b in Set.Ioi (0 : ℝ), fb b) := by
            rw [ofReal_integral_eq_lintegral_ofReal
                ((integrableOn_laplace_inv_sqrt hRX).const_mul _)
                (Filter.Eventually.of_forall fun _ => by positivity),
              ofReal_integral_eq_lintegral_ofReal
                ((integrableOn_laplace_inv_sqrt hRW).const_mul _)
                (Filter.Eventually.of_forall fun _ => by positivity)]
        _ = ENNReal.ofReal Real.pi := by
            simp only [fa, fb, integral_const_mul, integral_laplace_inv_sqrt hRX,
              integral_laplace_inv_sqrt hRW, mul_div_cancel₀ _ hRX.ne', mul_div_cancel₀ _ hRW.ne']
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt Real.pi_pos.le]
    calc ∫⁻ p, ∫⁻ ab, ‖Φ p ab‖ₑ ∂μab ∂stdGaussPair3
        ≤ ∫⁻ _p, ENNReal.ofReal Real.pi ∂stdGaussPair3 := lintegral_mono_ae hle_pi
      _ = ENNReal.ofReal Real.pi := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  -- Step 3: swap integrals by Fubini, evaluate inner 6D Gaussian integral
  rw [integral_congr_ae hpoint, integral_const_mul, MeasureTheory.integral_integral_swap hΦ_int]
  have hinner_p : ∀ ab : ℝ × ℝ, 0 < ab.1 → 0 < ab.2 →
      ∫ p : Fin 3 → ℝ × ℝ, Φ p ab ∂stdGaussPair3 =
        3 * s * ((Real.sqrt ab.1)⁻¹ * (Real.sqrt ab.2)⁻¹ /
          (((1 + 2 * ab.1) * (1 + 2 * ab.2) - 4 * s ^ 2 * ab.1 * ab.2) ^ 2 *
            Real.sqrt ((1 + 2 * ab.1) * (1 + 2 * ab.2) - 4 * s ^ 2 * ab.1 * ab.2))) := by
    rintro ⟨a, b⟩ ha hb
    dsimp only at ha hb ⊢
    set D := (1 + 2 * a) * (1 + 2 * b) - 4 * s ^ 2 * a * b
    have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    have hD : 0 < D := by
      have h1 : D = 1 + 2 * a + 2 * b + 4 * a * b * (1 - s ^ 2) := by ring
      have h2 : 0 < 4 * a * b * (1 - s ^ 2) := by
        have : 0 < 1 - s ^ 2 := by linarith
        positivity
      linarith
    let g0 : ℝ × ℝ → ℝ := fun z => Real.exp (-a * z.1 ^ 2 - b * (s * z.1 + c * z.2) ^ 2)
    let g1 : ℝ × ℝ → ℝ := fun z => z.1 * (s * z.1 + c * z.2) * g0 z
    have hΦ_sum : ∀ p : Fin 3 → ℝ × ℝ,
        Φ p (a, b) = (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ *
          ∑ r₀ : Fin 3, ∏ r : Fin 3, if r = r₀ then g1 (p r) else g0 (p r) := fun p => by
      simp only [Φ, X, W, dotProduct]
      have hexp : Real.exp (-a * ∑ r : Fin 3, (p r).1 * (p r).1 -
          b * ∑ r : Fin 3, (s * (p r).1 + c * (p r).2) * (s * (p r).1 + c * (p r).2)) =
          ∏ r : Fin 3, g0 (p r) := by
        rw [← Real.exp_sum]
        congr 1
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sq]
      rw [hexp, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ
          (fun r => if r = r₀ then g1 (p r) else g0 (p r)) (Finset.mem_univ r₀),
        ite_eq_left rfl,
        ← Finset.mul_prod_erase Finset.univ (fun r => g0 (p r)) (Finset.mem_univ r₀)]
      have hrest : ∏ r ∈ Finset.univ.erase r₀, (if r = r₀ then g1 (p r) else g0 (p r)) =
          ∏ r ∈ Finset.univ.erase r₀, g0 (p r) :=
        Finset.prod_congr rfl fun r hr => ite_eq_right (Finset.mem_erase.mp hr).1
      rw [hrest]
      simp only [g1]; ring
    simp_rw [hΦ_sum]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum]
    · have hterm : ∀ r₀ : Fin 3,
          ∫ p : Fin 3 → ℝ × ℝ,
              (∏ r : Fin 3, if r = r₀ then g1 (p r) else g0 (p r)) ∂stdGaussPair3 =
            s / (D ^ 2 * Real.sqrt D) := fun r₀ => by
        rw [stdGaussPair3, MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun r z => if r = r₀ then g1 z else g0 z)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [↓reduceIte]
        have hrest : ∏ r ∈ Finset.univ.erase r₀,
            ∫ z, (if r = r₀ then g1 z else g0 z) ∂stdGaussPair =
            (∫ z, g0 z ∂stdGaussPair) ^ 2 := by
          have hcon : ∀ r ∈ Finset.univ.erase r₀,
              ∫ z, (if r = r₀ then g1 z else g0 z) ∂stdGaussPair =
                ∫ z, g0 z ∂stdGaussPair := fun r hr => by
            simp only [ite_eq_right (Finset.mem_erase.mp hr).1]
          rw [Finset.prod_congr rfl hcon, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
        rw [hrest, integral_gaussPair_mul_exp hs ha hb, integral_gaussPair_exp hs ha hb]
        change s / (D * Real.sqrt D) * (Real.sqrt D)⁻¹ ^ 2 = s / (D ^ 2 * Real.sqrt D)
        have hDsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
        have hDsq_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
        field_simp [hD.ne', hDsq_ne]
        rw [hDsq]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · intro r₀ _
      -- Bounded continuous product of 2D Gaussian terms is integrable
      have hbd1 : ∃ C : ℝ, ∀ z : ℝ × ℝ, |g1 z| ≤ C := by
        refine ⟨1 / (2 * Real.sqrt (a * b)), fun z => ?_⟩
        simp only [g1, g0, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
        set w := s * z.1 + c * z.2
        have h1 : 2 * Real.sqrt (a * b) * |z.1 * w| ≤ a * z.1 ^ 2 + b * w ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt a * |z.1| - Real.sqrt b * |w|) ^ 2 := sq_nonneg _
          have hmul_ab : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) :=
            (Real.sqrt_mul ha.le b).symm
          have hexp' : (Real.sqrt a * |z.1| - Real.sqrt b * |w|) ^ 2 =
              a * z.1 ^ 2 + b * w ^ 2 - 2 * Real.sqrt (a * b) * |z.1 * w| := by
            rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, sq_abs, sq_abs,
              abs_mul]
            linear_combination -2 * |z.1| * |w| * hmul_ab
          linarith
        have hexp : (a * z.1 ^ 2 + b * w ^ 2) * Real.exp (-(a * z.1 ^ 2 + b * w ^ 2)) ≤ 1 := by
          have hle := Real.add_one_le_exp (a * z.1 ^ 2 + b * w ^ 2)
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
        rw [show -a * z.1 ^ 2 - b * w ^ 2 = -(a * z.1 ^ 2 + b * w ^ 2) by ring,
          le_div_iff₀ (by positivity)]
        calc |z.1| * |w| * Real.exp (-(a * z.1 ^ 2 + b * w ^ 2)) * (2 * Real.sqrt (a * b))
            = (2 * Real.sqrt (a * b) * |z.1 * w|) * Real.exp (-(a * z.1 ^ 2 + b * w ^ 2)) := by
              rw [abs_mul]; ring
          _ ≤ (a * z.1 ^ 2 + b * w ^ 2) * Real.exp (-(a * z.1 ^ 2 + b * w ^ 2)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ 1 := hexp
      obtain ⟨C, hC⟩ := hbd1
      refine Integrable.of_bound ?_ (max C 0) (Filter.Eventually.of_forall fun p => ?_)
      · refine (Finset.measurable_prod _ fun r _ => ?_).aestronglyMeasurable
        by_cases hr : r = r₀
        · simp only [hr, ↓reduceIte]
          exact ((continuous_fst.mul ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd))).mul
            (Real.continuous_exp.comp (((continuous_const.mul (continuous_fst.pow 2)).sub
              (continuous_const.mul (((continuous_const.mul continuous_fst).add
                (continuous_const.mul continuous_snd)).pow 2)))))).measurable.comp
            (measurable_pi_apply r₀)
        · simp only [hr, ↓reduceIte]
          exact (Real.continuous_exp.comp (((continuous_const.mul (continuous_fst.pow 2)).sub
            (continuous_const.mul (((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd)).pow 2))))).measurable.comp
            (measurable_pi_apply r)
      · rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          ite_eq_left rfl]
        have hle1 : ∏ r ∈ Finset.univ.erase r₀, |if r = r₀ then g1 (p r) else g0 (p r)| ≤ 1 := by
          refine (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
            (fun _ _ ha' hb' =>
              ⟨mul_nonneg ha'.1 hb'.1, by nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]⟩)
            ⟨zero_le_one, le_rfl⟩ fun r hr => ⟨abs_nonneg _, ?_⟩).2
          rw [ite_eq_right (Finset.mem_erase.mp hr).1, abs_of_pos (Real.exp_pos _),
            Real.exp_le_one_iff]
          nlinarith [sq_nonneg (p r).1, sq_nonneg (s * (p r).1 + c * (p r).2), ha, hb]
        calc |g1 (p r₀)| * ∏ r ∈ Finset.univ.erase r₀, |if r = r₀ then g1 (p r) else g0 (p r)|
            ≤ |g1 (p r₀)| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
          _ ≤ max C 0 := by rw [mul_one]; exact (hC (p r₀)).trans (le_max_left _ _)
  have hΦ_swap_int : Integrable (fun ab : ℝ × ℝ => ∫ p, Φ p ab ∂stdGaussPair3) μab :=
    hΦ_int.integral_prod_right
  have hae_ab : ∀ᵐ ab : ℝ × ℝ ∂μab, 0 < ab.1 ∧ 0 < ab.2 := by
    have h1 : ∀ᵐ a : ℝ ∂volume.restrict (Set.Ioi 0), 0 < a := ae_restrict_mem measurableSet_Ioi
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (h1.mono fun _ ha => h1.mono fun _ hb => ⟨ha, hb⟩)
  have hcongr_ab : ∫ ab : ℝ × ℝ, (∫ p, Φ p ab ∂stdGaussPair3) ∂μab =
      ∫ ab : ℝ × ℝ, 3 * s * ((Real.sqrt ab.1)⁻¹ * (Real.sqrt ab.2)⁻¹ /
        (((1 + 2 * ab.1) * (1 + 2 * ab.2) - 4 * s ^ 2 * ab.1 * ab.2) ^ 2 *
          Real.sqrt ((1 + 2 * ab.1) * (1 + 2 * ab.2) - 4 * s ^ 2 * ab.1 * ab.2))) ∂μab :=
    integral_congr_ae (hae_ab.mono fun ab ⟨ha, hb⟩ => hinner_p ab ha hb)
  have hrhs_int : Integrable (fun ab : ℝ × ℝ =>
      3 * s * ((Real.sqrt ab.1)⁻¹ * (Real.sqrt ab.2)⁻¹ /
        (((1 + 2 * ab.1) * (1 + 2 * ab.2) - 4 * s ^ 2 * ab.1 * ab.2) ^ 2 *
          Real.sqrt ((1 + 2 * ab.1) * (1 + 2 * ab.2) - 4 * s ^ 2 * ab.1 * ab.2)))) μab :=
    hΦ_swap_int.congr (hae_ab.mono fun ab ⟨ha, hb⟩ => hinner_p ab ha hb)
  rw [hcongr_ab, MeasureTheory.integral_prod _ hrhs_int]
  simp_rw [integral_const_mul]
  rw [← mul_assoc, show 1 / Real.pi * (3 * s) = 3 * s / Real.pi by ring]
  exact integral_ab_eq_brietF3 hs

end Gaussian3D

/-! ### Section 5: Gharibian–Parekh `PROD` Rounding for Any PSD Correlation Matrix `S` -/

section ProdRounding

open scoped RealInnerProductSpace

/-- Probability measure of 3 i.i.d. standard Gaussian vectors in `EuclideanSpace ℝ V`. -/
@[expose] noncomputable def stdGaussianMat (V : Type*) [Fintype V] :
    Measure (Fin 3 → EuclideanSpace ℝ V) :=
  Measure.pi fun _ : Fin 3 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)

/-- Product-measure representation of `stdGaussianMat`. -/
theorem stdGaussianMat_eq_pi (V : Type*) [Fintype V] : stdGaussianMat V =
    Measure.pi fun _ : Fin 3 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V) := rfl

instance instIsProbabilityMeasureStdGaussianMat {V : Type*} [Fintype V] :
    IsProbabilityMeasure (stdGaussianMat V) :=
  inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gram factorization of a real PSD matrix `S`: vectors `u_v ∈ ℝ^V` with `⟪u_i, u_j⟫ = S_{ij}`. -/
noncomputable def psdGramVectors (S : Matrix V V ℝ) (hS : S.PosSemidef) (v : V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun k : V =>
    Real.sqrt (hS.isHermitian.eigenvalues k) * (hS.isHermitian.eigenvectorUnitary.1 v k)

/-- Exact Gram inner product identity: `⟪u_i, u_j⟫ = S_{ij}`. -/
theorem psdGramVectors_inner {S : Matrix V V ℝ} (hS : S.PosSemidef) (i j : V) :
    ⟪psdGramVectors S hS i, psdGramVectors S hS j⟫ = S i j := by
  let hH := hS.isHermitian
  let U : Matrix V V ℝ := hH.eigenvectorUnitary.1
  have hspec := congrFun₂ hH.spectral_theorem i j
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_apply,
    star_trivial, Function.comp_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, psdGramVectors, WithLp.ofLp_toLp]
  rw [hspec]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) = hH.eigenvalues k :=
    Real.mul_self_sqrt (hS.eigenvalues_nonneg k)
  calc Real.sqrt (hH.eigenvalues k) * U j k * (Real.sqrt (hH.eigenvalues k) * U i k)
      = (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) * U i k * U j k := by ring
    _ = U i k * hH.eigenvalues k * U j k := by rw [hsq]; ring

/-- Rank-3 Gharibian–Parekh `PROD` rounding map: given a PSD correlation matrix `S` and Gaussian
sample `Z : Fin 3 → ℝ^V`, produces unit Bloch vectors `b_v ∈ S²`. -/
noncomputable def prodRoundBloch (S : Matrix V V ℝ) (hS : S.PosSemidef)
    (Z : Fin 3 → EuclideanSpace ℝ V) (v : V) : Fin 3 → ℝ :=
  normalizeVec3 (fun r => ⟪psdGramVectors S hS v, Z r⟫)

/-- Every rounded Bloch vector `prodRoundBloch S hS Z v` lies on the unit sphere `S²`. -/
theorem prodRoundBloch_unit {S : Matrix V V ℝ} (hS : S.PosSemidef)
    (Z : Fin 3 → EuclideanSpace ℝ V) (v : V) :
    prodRoundBloch S hS Z v ⬝ᵥ prodRoundBloch S hS Z v = 1 :=
  normalizeVec3_unit _

/-- Dot product of two nonzero-projection rounded Bloch vectors. -/
theorem prodRoundBloch_dotProduct_eq {S : Matrix V V ℝ} (hS : S.PosSemidef)
    (Z : Fin 3 → EuclideanSpace ℝ V) {i j : V}
    (hi : (fun r => ⟪psdGramVectors S hS i, Z r⟫) ≠ 0)
    (hj : (fun r => ⟪psdGramVectors S hS j, Z r⟫) ≠ 0) :
    let X : Fin 3 → ℝ := fun r => ⟪psdGramVectors S hS i, Z r⟫
    let Y : Fin 3 → ℝ := fun r => ⟪psdGramVectors S hS j, Z r⟫
    prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j =
      (X ⬝ᵥ Y) / (Real.sqrt (X ⬝ᵥ X) * Real.sqrt (Y ⬝ᵥ Y)) := by
  intro X Y
  simp only [prodRoundBloch, normalizeVec3, hi, hj, ↓reduceIte, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, X, Y]
  field_simp [(Real.sqrt_pos.mpr (dotProduct3_pos_of_ne_zero hi)).ne',
    (Real.sqrt_pos.mpr (dotProduct3_pos_of_ne_zero hj)).ne']

/-- Measurability of `Z ↦ prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j`. -/
theorem measurable_prodRoundBloch_dotProduct {S : Matrix V V ℝ} (hS : S.PosSemidef) (i j : V) :
    Measurable (fun Z : Fin 3 → EuclideanSpace ℝ V =>
      prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j) := by
  have hm : ∀ v, Measurable (fun Z : Fin 3 → EuclideanSpace ℝ V => prodRoundBloch S hS Z v) :=
    fun v => measurable_normalizeVec3.comp
      (Measurable.of_eval fun r =>
        (Continuous.measurable (continuous_const.inner continuous_id)).comp (measurable_pi_apply r))
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun r _ =>
    ((measurable_pi_apply r).comp (hm i)).mul ((measurable_pi_apply r).comp (hm j))

/-- Boundedness & integrability of `Z ↦ prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j`. -/
theorem integrable_prodRoundBloch_dotProduct {S : Matrix V V ℝ} (hS : S.PosSemidef) (i j : V) :
    Integrable (fun Z : Fin 3 → EuclideanSpace ℝ V =>
      prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j) (stdGaussianMat V) := by
  refine Integrable.of_bound (measurable_prodRoundBloch_dotProduct hS i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_dotProduct_le_sqrt_mul_sqrt (prodRoundBloch S hS Z i) (prodRoundBloch S hS Z j)
  rw [prodRoundBloch_unit hS Z i, prodRoundBloch_unit hS Z j, Real.sqrt_one, mul_one] at hcs
  exact hcs

/-- **Briët–de Oliveira Filho–Vallentin / Gharibian–Parekh rank-3 rounding identity**
(`main.tex` line 461): for every PSD correlation matrix `S` with unit diagonal and any `i, j ∈ V`,
`𝔼_{Z}[b_i(Z) · b_j(Z)] = F₃(S_{ij})`. -/
theorem integral_prodRoundBloch_dotProduct {S : Matrix V V ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ v, S v v = 1) (i j : V) :
    ∫ Z, prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j ∂(stdGaussianMat V) =
      brietF3 (S i j) := by
  set uᵢ := psdGramVectors S hS i
  set uⱼ := psdGramVectors S hS j
  set s := S i j
  have huᵢ_norm : ‖uᵢ‖ = 1 := by
    have hsq : ‖uᵢ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, psdGramVectors_inner hS i i, hdiag i]
    nlinarith [norm_nonneg uᵢ]
  have huⱼ_norm : ‖uⱼ‖ = 1 := by
    have hsq : ‖uⱼ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, psdGramVectors_inner hS j j, hdiag j]
    nlinarith [norm_nonneg uⱼ]
  have hu_inner : ⟪uᵢ, uⱼ⟫ = s := psdGramVectors_inner hS i j
  have hs_abs : |s| ≤ 1 := abs_entry_le_one_of_posSemidef_diag_one hS hdiag i j
  by_cases hs1 : |s| = 1
  · -- Collinear case `s = ± 1`: `uⱼ = s • uᵢ`, so `b_i · b_j = s` a.e.
    have hs_sq : s ^ 2 = 1 := by rw [← sq_abs, hs1, one_pow]
    have hcol : uⱼ = s • uᵢ := by
      have hdiff : ‖uⱼ - s • uᵢ‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm uᵢ uⱼ,
          huᵢ_norm, huⱼ_norm, hu_inner]
        simp only [conj_trivial]; nlinarith [hs_sq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (uⱼ - s • uᵢ)]))
    have hae : ∀ᵐ Z ∂(stdGaussianMat V), (fun r => ⟪uᵢ, Z r⟫) ≠ 0 := by
      have hq := MeasureTheory.Measure.quasiMeasurePreserving_eval
        (μ := fun _ : Fin 3 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)) 0
      have h0 : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V) {x | ⟪uᵢ, x⟫ = 0} = 0 := by
        have hmap := ProbabilityTheory.stdGaussian_map_inner uᵢ
        have hmeas : Measurable (fun x : EuclideanSpace ℝ V => ⟪uᵢ, x⟫) :=
          Continuous.measurable (continuous_const.inner continuous_id)
        have hpre : {x : EuclideanSpace ℝ V | ⟪uᵢ, x⟫ = 0} = (fun x => ⟪uᵢ, x⟫) ⁻¹' {0} := rfl
        rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0), hmap]
        have hnn : ‖uᵢ‖₊ ^ 2 = 1 := by ext; simp [huᵢ_norm]
        rw [hnn, ProbabilityTheory.gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
        simp
      have h0_not :
          ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V) {x | ¬⟪uᵢ, x⟫ ≠ 0} = 0 := by
        simpa only [not_not] using h0
      have h0' : ∀ᵐ Z ∂(stdGaussianMat V), ⟪uᵢ, Z 0⟫ ≠ 0 := hq.ae (ae_iff.mpr h0_not)
      filter_upwards [h0'] with Z hZ hzero
      exact hZ (congrFun hzero 0)
    have hcongr : ∀ᵐ Z ∂(stdGaussianMat V),
        prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j = s := by
      filter_upwards [hae] with Z hZ
      change normalizeVec3 (fun r => ⟪uᵢ, Z r⟫) ⬝ᵥ normalizeVec3 (fun r => ⟪uⱼ, Z r⟫) = s
      simp only [hcol, inner_smul_left, conj_trivial]
      have hZ' : (fun r => s * ⟪uᵢ, Z r⟫) ≠ 0 := by
        intro h0
        apply hZ; ext r
        have := congrFun h0 r
        exact (mul_eq_zero.mp this).resolve_left
          (by intro hs0; rw [hs0, abs_zero] at hs1; norm_num at hs1)
      have hdot : (fun r => s * ⟪uᵢ, Z r⟫) ⬝ᵥ (fun r => s * ⟪uᵢ, Z r⟫) =
          (fun r => ⟪uᵢ, Z r⟫) ⬝ᵥ (fun r => ⟪uᵢ, Z r⟫) := by
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [hs_sq]
      simp only [normalizeVec3, hZ, hZ', ↓reduceIte, hdot, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      have hpos : 0 < (fun r => ⟪uᵢ, Z r⟫) ⬝ᵥ (fun r => ⟪uᵢ, Z r⟫) :=
        dotProduct3_pos_of_ne_zero hZ
      have hdot2 : (fun r => ⟪uᵢ, Z r⟫) ⬝ᵥ (fun r => s * ⟪uᵢ, Z r⟫) =
          s * ((fun r => ⟪uᵢ, Z r⟫) ⬝ᵥ (fun r => ⟪uᵢ, Z r⟫)) := by
        simp only [dotProduct, Fin.sum_univ_three]; ring
      rw [hdot2, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]
      field_simp [hpos.ne']
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    rcases eq_or_eq_neg_of_abs_eq hs1 with hpos | hneg
    · rw [hpos, brietF3_one]
    · rw [hneg, brietF3_neg, brietF3_one]
  · -- Non-collinear case `|s| < 1`: Gram-Schmidt `e₁ = uᵢ`, `e₂ = (uⱼ - s uᵢ) / √(1 - s²)`
    have hs_lt : |s| < 1 := lt_of_le_of_ne hs_abs hs1
    have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs_lt).1, (abs_lt.mp hs_lt).2]
    set c := Real.sqrt (1 - s ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    set e₂ := c⁻¹ • (uⱼ - s • uᵢ)
    have he₂_orth : ⟪uᵢ, e₂⟫ = 0 := by
      simp only [e₂, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        huᵢ_norm, hu_inner]
      ring
    have he₂_norm : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [e₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_comm uᵢ uⱼ, huᵢ_norm, huⱼ_norm, hu_inner,
          conj_trivial]
        have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
        field_simp [hc_pos.ne']; nlinarith [hc2]
      nlinarith [norm_nonneg e₂]
    have huⱼ_eq : uⱼ = s • uᵢ + c • e₂ := by
      simp only [e₂, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, add_sub_cancel]
    -- Pushforward along `proj : Z ↦ fun r => (⟪uᵢ, Z r⟫, ⟪e₂, Z r⟫)` gives `stdGaussPair3`
    let proj1 : EuclideanSpace ℝ V → ℝ × ℝ := fun x => (⟪uᵢ, x⟫, ⟪e₂, x⟫)
    let proj : (Fin 3 → EuclideanSpace ℝ V) → (Fin 3 → ℝ × ℝ) := fun Z r => proj1 (Z r)
    have hproj1_meas : Measurable proj1 :=
      (Continuous.measurable (continuous_const.inner continuous_id)).prodMk
        (Continuous.measurable (continuous_const.inner continuous_id))
    have hproj1_map :
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)).map proj1 = stdGaussPair := by
      have hmap := ProbabilityTheory.stdGaussian_map_inner_prod he₂_orth
      have hn1 : ‖uᵢ‖₊ ^ 2 = 1 := by ext; simp [huᵢ_norm]
      have hn2 : ‖e₂‖₊ ^ 2 = 1 := by ext; simp [he₂_norm]
      simpa [proj1, stdGaussPair, hn1, hn2] using hmap
    have hproj_map : (stdGaussianMat V).map proj = stdGaussPair3 := by
      have hsf : ∀ r : Fin 3,
          SigmaFinite ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)).map proj1) :=
        fun _ => by rw [hproj1_map]; infer_instance
      have h := MeasureTheory.Measure.pi_map_pi
        (μ := fun _ : Fin 3 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V))
        (f := fun _ => proj1) (fun _ => hproj1_meas.aemeasurable)
      simpa [stdGaussianMat, stdGaussPair3, proj, hproj1_map] using h
    have hcomp : ∀ Z : Fin 3 → EuclideanSpace ℝ V,
        prodRoundBloch S hS Z i ⬝ᵥ prodRoundBloch S hS Z j =
        normalizeVec3 (fun r => (proj Z r).1) ⬝ᵥ
          normalizeVec3 (fun r => s * (proj Z r).1 + c * (proj Z r).2) := fun Z => by
      change normalizeVec3 (fun r => ⟪uᵢ, Z r⟫) ⬝ᵥ normalizeVec3 (fun r => ⟪uⱼ, Z r⟫) = _
      simp only [proj, proj1, huⱼ_eq, inner_add_left, inner_smul_left, conj_trivial]
    have hg_meas : Measurable (fun p : Fin 3 → ℝ × ℝ =>
        normalizeVec3 (fun r => (p r).1) ⬝ᵥ
          normalizeVec3 (fun r => s * (p r).1 + c * (p r).2)) := by
      have hm1 : Measurable (fun p : Fin 3 → ℝ × ℝ => normalizeVec3 (fun r => (p r).1)) :=
        measurable_normalizeVec3.comp
          (Measurable.of_eval fun r => measurable_fst.comp (measurable_pi_apply r))
      have hm2 : Measurable (fun p : Fin 3 → ℝ × ℝ =>
          normalizeVec3 (fun r => s * (p r).1 + c * (p r).2)) :=
        measurable_normalizeVec3.comp (Measurable.of_eval fun r =>
          (measurable_const.mul (measurable_fst.comp (measurable_pi_apply r))).add
            (measurable_const.mul (measurable_snd.comp (measurable_pi_apply r))))
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun r _ =>
        ((measurable_pi_apply r).comp hm1).mul ((measurable_pi_apply r).comp hm2)
    have hproj_meas : Measurable proj :=
      Measurable.of_eval fun r => hproj1_meas.comp (measurable_pi_apply r)
    simp_rw [hcomp]
    rw [← MeasureTheory.integral_map hproj_meas.aemeasurable hg_meas.aestronglyMeasurable,
      hproj_map]
    exact integral_stdGaussPair3_dotProduct hs_lt

end ProdRounding

end Papers.arxiv_2504_15276
