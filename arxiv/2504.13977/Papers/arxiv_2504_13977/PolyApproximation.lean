module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13977.ChebyshevBernstein

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Fejér–Korovkin Kernel and Uniform Bernstein Approximation Witness

Formalization of Fejér–Korovkin positive trigonometric kernel approximation, Lemma
`lemma:uniform_approx_by_Bernstein`, and Corollary `cor:approx_witness` for `1`-Lipschitz
functions on `[0, 1]` in the Bernstein basis, corresponding to Section 3.2 and Appendix B of
Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan, *Testing Random Effects for Binomial
Data* (`arXiv:2504.13977`).

## Main declarations

* Fejér–Korovkin kernel and trigonometric moments:
  `fkCoeff`, `fkDenom`, `fkKernel`, `integral_fkKernel`, `integral_cos_mul_fkKernel`.
* Shifted-Chebyshev and degree-`t` Bernstein approximation:
  `fejerKorovkin_chebyshev_approx`, `uniform_approx_by_Bernstein_chebyshev`,
  `uniform_approx_by_Bernstein`, and `uniform_approx_by_Bernstein_sub_mid`.
* Wasserstein witness bounds via expected fingerprints:
  `w1Dist_le_of_uniform_bernstein_approx` and `w1Dist_le_bernstein_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory Set Finset
open scoped unitInterval BigOperators

noncomputable section

/-! ### Fejér–Korovkin Polynomial Approximation and Uniform Bernstein Witness -/

/-- Fejér–Korovkin kernel weights `d_j = sin ((j + 1) * π / (k + 2))`. -/
def fkCoeff (k j : ℕ) : ℝ :=
  Real.sin (((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 2))

/-- Unfolding lemma for `fkCoeff`. -/
theorem fkCoeff_def (k j : ℕ) :
    fkCoeff k j = Real.sin (((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 2)) := rfl

/-- Normalization denominator `∑ j ∈ range (k + 1), fkCoeff k j ^ 2` for `fkKernel`. -/
def fkDenom (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), fkCoeff k j ^ 2

/-- Unfolding lemma for `fkDenom`. -/
theorem fkDenom_def (k : ℕ) :
    fkDenom k = ∑ j ∈ Finset.range (k + 1), fkCoeff k j ^ 2 := rfl

/-- Positivity of `fkDenom k` for all `k : ℕ`. -/
theorem fkDenom_pos (k : ℕ) : 0 < fkDenom k := by
  rw [fkDenom_def]
  have hsin : 0 < fkCoeff k 0 := by
    rw [fkCoeff_def, Nat.cast_zero, zero_add, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      (div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact lt_of_lt_of_le (sq_pos_of_pos hsin) (Finset.single_le_sum (fun j _ ↦ sq_nonneg _)
    (Finset.mem_range.mpr (Nat.succ_pos k)))

/-- Fejér–Korovkin trigonometric kernel of degree `k`. -/
def fkKernel (k : ℕ) (u : ℝ) : ℝ :=
  (fkDenom k)⁻¹ *
    ((∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.cos ((j : ℝ) * u)) ^ 2 +
     (∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.sin ((j : ℝ) * u)) ^ 2)

/-- Unfolding lemma for `fkKernel`. -/
theorem fkKernel_def (k : ℕ) (u : ℝ) :
    fkKernel k u =
      (fkDenom k)⁻¹ *
        ((∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.cos ((j : ℝ) * u)) ^ 2 +
         (∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.sin ((j : ℝ) * u)) ^ 2) := rfl

/-- Nonnegativity of `fkKernel`. -/
theorem fkKernel_nonneg (k : ℕ) (u : ℝ) : 0 ≤ fkKernel k u :=
  mul_nonneg (inv_nonneg.mpr (fkDenom_pos k).le) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Evenness `fkKernel k (-u) = fkKernel k u`. -/
theorem fkKernel_neg (k : ℕ) (u : ℝ) : fkKernel k (-u) = fkKernel k u := by
  simp only [fkKernel_def, mul_neg, Real.cos_neg, Real.sin_neg]; rw [Finset.sum_neg_distrib, neg_sq]

/-- Periodicity `fkKernel k (u + 2 * π) = fkKernel k u`. -/
theorem fkKernel_periodic (k : ℕ) : Function.Periodic (fkKernel k) (2 * Real.pi) := by
  intro u
  simp only [fkKernel_def, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Continuity of `fkKernel k`. -/
theorem fkKernel_continuous (k : ℕ) : Continuous (fkKernel k) := by unfold fkKernel; fun_prop

/-- Cosine-difference expansion of `fkKernel k`. -/
theorem fkKernel_eq_sum_cos (k : ℕ) (u : ℝ) :
  fkKernel k u =
    (fkDenom k)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
        fkCoeff k j * fkCoeff k m * Real.cos (((j : ℤ) - m : ℤ) * u) := by
  rw [fkKernel_def]; congr 1
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show Real.cos (((j : ℤ) - m : ℤ) * u) = Real.cos ((j : ℝ) * u) * Real.cos ((m : ℝ) * u) +
    Real.sin ((j : ℝ) * u) * Real.sin ((m : ℝ) * u) by push_cast; rw [sub_mul, Real.cos_sub]]; ring

/-- Integral of `cos (n * u)` over `[-π, π]`. -/
private lemma integral_neg_pi_pi_cos_int_mul (n : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * u) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · simp [hn]; ring
  · simp [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0),
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi]

/-- Unit-mass normalization `(2 * π)⁻¹ * ∫ u in (-π)..π, fkKernel k u = 1`. -/
theorem integral_fkKernel (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, fkKernel k u = 1 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hD : fkDenom k ≠ 0 := (fkDenom_pos k).ne'
  simp_rw [fkKernel_eq_sum_cos]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hinner (j : ℕ) : (∫ u in (-Real.pi)..Real.pi, ∑ m ∈ Finset.range (k + 1),
        fkCoeff k j * fkCoeff k m * Real.cos (((j : ℤ) - m : ℤ) * u)) =
      ∑ m ∈ Finset.range (k + 1), fkCoeff k j * fkCoeff k m *
        (if (j : ℤ) - m = 0 then 2 * Real.pi else 0) := by
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_neg_pi_pi_cos_int_mul]
  have hsum : (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
      fkCoeff k j * fkCoeff k m * (if (j : ℤ) - m = 0 then 2 * Real.pi else 0)) =
      fkDenom k * (2 * Real.pi) := by
    rw [fkDenom_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [show (j : ℤ) - m ≠ 0 by omega])
      (fun hj' ↦ absurd hj hj')]; simp [sq, mul_assoc]
  simp_rw [hinner]; rw [hsum]; field_simp [hpi, hD]

/-- Trigonometric telescoping identity for `fkCoeff`:
`∑ j ∈ range k, d_j * d_{j+1} = cos (π / (k + 2)) * fkDenom k`. -/
private lemma sum_fkCoeff_mul_succ (k : ℕ) :
    ∑ j ∈ Finset.range k, fkCoeff k j * fkCoeff k (j + 1) =
      Real.cos (Real.pi / ((k : ℝ) + 2)) * fkDenom k := by
  let α : ℝ := Real.pi / ((k : ℝ) + 2)
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2cos (j : ℕ) : 2 * Real.cos α * fkCoeff k j =
      Real.sin (((j : ℝ) + 2) * α) + Real.sin ((j : ℝ) * α) := by
    rw [fkCoeff_def, show ((j : ℝ) + 2) * α = ((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 2) + α by
      dsimp [α]; ring, show (j : ℝ) * α = ((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 2) - α by
      dsimp [α]; ring, Real.sin_add, Real.sin_sub]; ring
  have hsum : 2 * Real.cos α * fkDenom k =
      ∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.sin (((j : ℝ) + 2) * α) +
        ∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.sin ((j : ℝ) * α) := by
    rw [fkDenom_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sq, ← mul_assoc, h2cos j]; ring
  have h1 : ∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.sin (((j : ℝ) + 2) * α) =
      ∑ j ∈ Finset.range k, fkCoeff k j * fkCoeff k (j + 1) := by
    rw [Finset.sum_range_succ, show ((k : ℝ) + 2) * α = Real.pi by dsimp [α]; field_simp [hk2],
      Real.sin_pi, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fkCoeff_def]; dsimp [α]; congr 2; push_cast; ring
  have h2 : ∑ j ∈ Finset.range (k + 1), fkCoeff k j * Real.sin ((j : ℝ) * α) =
      ∑ j ∈ Finset.range k, fkCoeff k j * fkCoeff k (j + 1) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [fkCoeff_def, mul_comm]; dsimp [α]; congr 2; push_cast; ring
  rw [h1, h2] at hsum; linarith

/-- First cosine moment `(2 * π)⁻¹ * ∫ u in (-π)..π, cos u * fkKernel k u = cos (π / (k + 2))`. -/
theorem integral_cos_mul_fkKernel (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, Real.cos u * fkKernel k u =
      Real.cos (Real.pi / ((k : ℝ) + 2)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hD : fkDenom k ≠ 0 := (fkDenom_pos k).ne'
  have hrew (u : ℝ) : Real.cos u * fkKernel k u =
      (fkDenom k)⁻¹ * ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
        fkCoeff k j * fkCoeff k m * ((Real.cos (((j : ℤ) - m + 1 : ℤ) * u) +
          Real.cos (((j : ℤ) - m - 1 : ℤ) * u)) / 2) := by
    rw [fkKernel_eq_sum_cos, ← mul_assoc, mul_comm (Real.cos u), mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := Real.two_mul_cos_mul_cos (((j : ℤ) - m : ℤ) * u) u
    rw [show ((j : ℤ) - m : ℤ) * u + u = (((j : ℤ) - m + 1 : ℤ) : ℝ) * u by push_cast; ring,
      show ((j : ℤ) - m : ℤ) * u - u = (((j : ℤ) - m - 1 : ℤ) : ℝ) * u by push_cast; ring] at h1
    rw [mul_left_comm (Real.cos u)]; congr 1; linarith
  have hinner (j : ℕ) : (∫ u in (-Real.pi)..Real.pi, ∑ m ∈ Finset.range (k + 1),
        fkCoeff k j * fkCoeff k m * ((Real.cos (((j : ℤ) - m + 1 : ℤ) * u) +
          Real.cos (((j : ℤ) - m - 1 : ℤ) * u)) / 2)) =
      Real.pi * ∑ m ∈ Finset.range (k + 1),
        ((if m = j + 1 then fkCoeff k j * fkCoeff k m else 0) +
         (if j = m + 1 then fkCoeff k j * fkCoeff k m else 0)) := by
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_neg_pi_pi_cos_int_mul, integral_neg_pi_pi_cos_int_mul]
    simp only [show ((j : ℤ) - m + 1 = 0) ↔ m = j + 1 by omega,
      show ((j : ℤ) - m - 1 = 0) ↔ j = m + 1 by omega]; split_ifs <;> ring
  have hs1 : (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
      if m = j + 1 then fkCoeff k j * fkCoeff k m else 0) =
      ∑ j ∈ Finset.range k, fkCoeff k j * fkCoeff k (j + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm ↦ ite_eq_right
      (by rw [Finset.mem_range] at hm; omega)), add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.sum_ite_eq']; simp [Finset.mem_range.mpr
      (by rw [Finset.mem_range] at hj; omega : j + 1 < k + 1)]
  have hs2 : (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
      if j = m + 1 then fkCoeff k j * fkCoeff k m else 0) =
      ∑ j ∈ Finset.range k, fkCoeff k j * fkCoeff k (j + 1) :=
    Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp [mul_comm]).trans hs1)
  simp_rw [hrew]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hs1, hs2, ← two_mul, sum_fkCoeff_mul_succ]; field_simp [hpi, hD]

/-- Cosine change of variables mapping `θ : ℝ` to `(1 + cos θ) / 2 ∈ [0, 1]`. -/
private def fkUnitArg (θ : ℝ) : unitInterval :=
  ⟨(1 + Real.cos θ) / 2, ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩⟩

/-- Lift `f : unitInterval → ℝ` to a `2 * π`-periodic even function `θ ↦ f ((1 + cos θ) / 2)`. -/
private def fkUnitLift (f : unitInterval → ℝ) (θ : ℝ) : ℝ := f (fkUnitArg θ)

private lemma fkUnitLift_periodic (f : unitInterval → ℝ) :
    Function.Periodic (fkUnitLift f) (2 * Real.pi) := fun θ ↦ by
  simp [fkUnitLift, fkUnitArg, Real.cos_add_two_pi]

private lemma fkUnitLift_neg (f : unitInterval → ℝ) (θ : ℝ) :
    fkUnitLift f (-θ) = fkUnitLift f θ := by simp [fkUnitLift, fkUnitArg, Real.cos_neg]

private lemma fkUnitLift_continuous {f : unitInterval → ℝ} (hf : Continuous f) :
    Continuous (fkUnitLift f) := hf.comp (Continuous.subtype_mk (by fun_prop) _)

private lemma abs_fkUnitLift_sub_le {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) (θ u : ℝ) :
    |fkUnitLift f (θ - u) - fkUnitLift f θ| ≤ |Real.sin (u / 2)| := by
  have h := hf.dist_le_mul (fkUnitArg (θ - u)) (fkUnitArg θ)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at h
  have hc : (fkUnitArg (θ - u) : ℝ) - (fkUnitArg θ : ℝ) =
      Real.sin (θ - u / 2) * Real.sin (u / 2) := by
    have hs := Real.cos_sub_cos (θ - u) θ
    rw [show (θ - u + θ) / 2 = θ - u / 2 by ring,
      show (θ - u - θ) / 2 = -(u / 2) by ring, Real.sin_neg] at hs
    dsimp [fkUnitArg]; linarith
  rw [hc, abs_mul] at h
  exact h.trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))

private lemma abs_fkUnitLift_le_half {f : unitInterval → ℝ} (hf : LipschitzWith 1 f)
    (hf0 : f ⟨1 / 2, by norm_num⟩ = 0) (θ : ℝ) : |fkUnitLift f θ| ≤ 1 / 2 := by
  have h := hf.dist_le_mul (fkUnitArg θ) ⟨1 / 2, by norm_num⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, hf0, sub_zero, Real.dist_eq] at h
  refine h.trans ?_; rw [show (fkUnitArg θ : ℝ) - (1 / 2 : ℝ) = Real.cos θ / 2 by
    dsimp [fkUnitArg]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.abs_cos_le_one θ]

/-- Fejér–Korovkin trigonometric convolution of `fkUnitLift f` against `fkKernel k`. -/
private def fkConv (f : unitInterval → ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, fkUnitLift f (θ - u) * fkKernel k u

private lemma fkConv_error_le {k : ℕ} (hk : 1 ≤ k) {f : unitInterval → ℝ}
    (hf : LipschitzWith 1 f) (θ : ℝ) :
    |fkConv f k θ - fkUnitLift f θ| ≤ Real.pi / (2 * (k : ℝ)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcont_f : Continuous (fkUnitLift f) := fkUnitLift_continuous hf.continuous
  have hcont_k : Continuous (fkKernel k) := fkKernel_continuous k
  have hsub : fkConv f k θ - fkUnitLift f θ = (2 * Real.pi)⁻¹ *
      ∫ u in (-Real.pi)..Real.pi, (fkUnitLift f (θ - u) - fkUnitLift f θ) * fkKernel k u := by
    have hunit : fkUnitLift f θ =
        (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, fkUnitLift f θ * fkKernel k u := by
      rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_fkKernel, mul_one]
    rw [fkConv]; conv_lhs => rhs; rw [hunit]
    rw [← mul_sub, ← intervalIntegral.integral_sub]
    · exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    · exact ((hcont_f.comp (continuous_const.sub continuous_id)).mul hcont_k).intervalIntegrable
        (-Real.pi) Real.pi
    · exact (continuous_const.mul hcont_k).intervalIntegrable (-Real.pi) Real.pi
  let B : ℝ := Real.sin (Real.pi / (2 * ((k : ℝ) + 2)))
  have hB0 : 0 < B := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by linarith : (1 : ℝ) < 2 * ((k : ℝ) + 2)))
  have hpt (u : ℝ) : 2 * B * (|Real.sin (u / 2)| * fkKernel k u) ≤
      ((1 - Real.cos u) / 2 + B ^ 2) * fkKernel k u := by
    have hsq : 2 * B * |Real.sin (u / 2)| ≤ (1 - Real.cos u) / 2 + B ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (u / 2); rw [show 2 * (u / 2) = u by ring] at h
      nlinarith [sq_nonneg (|Real.sin (u / 2)| - B), sq_abs (Real.sin (u / 2))]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsq (fkKernel_nonneg k u)
  have hsin_cont : Continuous fun u : ℝ ↦ |Real.sin (u / 2)| * fkKernel k u :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).abs.mul hcont_k
  have hmono : 2 * B * ∫ u in (-Real.pi)..Real.pi, |Real.sin (u / 2)| * fkKernel k u ≤
      ∫ u in (-Real.pi)..Real.pi, ((1 - Real.cos u) / 2 + B ^ 2) * fkKernel k u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((continuous_const.mul hsin_cont).intervalIntegrable (-Real.pi) Real.pi)
      ((((continuous_const.sub Real.continuous_cos).div_const 2 |>.add continuous_const).mul
        hcont_k).intervalIntegrable (-Real.pi) Real.pi) (fun u _ ↦ hpt u)
  have hRHS : (2 * Real.pi)⁻¹ *
      ∫ u in (-Real.pi)..Real.pi, ((1 - Real.cos u) / 2 + B ^ 2) * fkKernel k u = 2 * B ^ 2 := by
    simp_rw [show ∀ u, ((1 - Real.cos u) / 2 + B ^ 2) * fkKernel k u =
      (1 / 2 + B ^ 2) * fkKernel k u - (1 / 2 : ℝ) * (Real.cos u * fkKernel k u) from
      fun _ ↦ by ring]
    rw [intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub,
        mul_left_comm _ (1 / 2 + B ^ 2), integral_fkKernel, mul_left_comm _ (1 / 2),
        integral_cos_mul_fkKernel]
      have h := Real.cos_two_mul_eq_one_sub (Real.pi / (2 * ((k : ℝ) + 2)))
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [show 2 * (Real.pi / (2 * ((k : ℝ) + 2))) = Real.pi / ((k : ℝ) + 2) by
        field_simp [hk2]] at h
      dsimp [B] at *; linarith
    · exact (continuous_const.mul hcont_k).intervalIntegrable (-Real.pi) Real.pi
    · exact (continuous_const.mul (Real.continuous_cos.mul hcont_k)).intervalIntegrable
        (-Real.pi) Real.pi
  have hsin_bound :
      (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, |Real.sin (u / 2)| * fkKernel k u ≤ B := by
    have h2 : 2 * B * ((2 * Real.pi)⁻¹ *
        ∫ u in (-Real.pi)..Real.pi, |Real.sin (u / 2)| * fkKernel k u) ≤ 2 * B ^ 2 := by
      rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq hRHS
    nlinarith
  have hsin_le : B ≤ Real.pi / (2 * (k : ℝ)) := (Real.sin_le (by positivity)).trans
    (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity : (0 : ℝ) < 2 * (k : ℝ)) (by linarith))
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
    (by linarith [Real.pi_pos])).trans (intervalIntegral.integral_mono_on
    (by linarith [Real.pi_pos]) ?_ (hsin_cont.intervalIntegrable (-Real.pi) Real.pi) fun u _ ↦ by
      rw [abs_mul, abs_of_nonneg (fkKernel_nonneg k u)]
      exact mul_le_mul_of_nonneg_right (abs_fkUnitLift_sub_le hf θ u) (fkKernel_nonneg k u)))
    (by positivity)).trans (hsin_bound.trans hsin_le)
  exact (((hcont_f.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
    hcont_k).abs.intervalIntegrable (-Real.pi) Real.pi

/-- Explicit cosine-polynomial coefficients of `fkConv f k`. -/
private def fkChebCoeff (f : unitInterval → ℝ) (k r : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * (fkDenom k)⁻¹ *
    (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
      if Int.natAbs ((j : ℤ) - m) = r then fkCoeff k j * fkCoeff k m else 0) *
    ∫ v in (-Real.pi)..Real.pi, fkUnitLift f v * Real.cos ((r : ℝ) * v)

private lemma fkConv_eq_sum_cos {f : unitInterval → ℝ} (hf : Continuous f) (k : ℕ) (θ : ℝ) :
    fkConv f k θ = ∑ r ∈ Finset.range (k + 1), fkChebCoeff f k r * Real.cos ((r : ℝ) * θ) := by
  have hcont_f : Continuous (fkUnitLift f) := fkUnitLift_continuous hf
  have hper : Function.Periodic (fun v ↦ fkUnitLift f v * fkKernel k (θ - v)) (2 * Real.pi) :=
    fun v ↦ congrArg₂ (· * ·) (fkUnitLift_periodic f v) (by
      rw [← fkKernel_neg k (θ - (v + 2 * Real.pi)), neg_sub,
        show v + 2 * Real.pi - θ = (v - θ) + 2 * Real.pi by ring, fkKernel_periodic,
        ← fkKernel_neg, neg_sub])
  have hshift : ∫ u in (-Real.pi)..Real.pi, fkUnitLift f (θ - u) * fkKernel k u =
      ∫ v in (-Real.pi)..Real.pi, fkUnitLift f v * fkKernel k (θ - v) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v ↦ fkUnitLift f v * fkKernel k (θ - v)) θ (a := -Real.pi) (b := Real.pi)
    rw [intervalIntegral.integral_congr (a := -Real.pi) (b := Real.pi)
      (fun _ _ ↦ by rw [sub_sub_cancel]), show θ - (-Real.pi) = (θ - Real.pi) + 2 * Real.pi by
      ring] at hcomp
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hcomp.trans (hper.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi))
  have hsin_odd (n : ℤ) : ∫ v in (-Real.pi)..Real.pi, fkUnitLift f v * Real.sin ((n : ℝ) * v) =
      0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun v ↦ fkUnitLift f v * Real.sin ((n : ℝ) * v)) (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg, fkUnitLift_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg]
      at hneg; linarith
  have hcos_abs (n : ℤ) (x : ℝ) : Real.cos ((n : ℝ) * x) = Real.cos ((n.natAbs : ℝ) * x) := by
    rcases Int.natAbs_eq n with hn | hn
    · simpa using congrArg (fun z : ℤ ↦ Real.cos ((z : ℝ) * x)) hn
    · simpa [Real.cos_neg] using congrArg (fun z : ℤ ↦ Real.cos ((z : ℝ) * x)) hn
  have hcont_term (j m : ℕ) : Continuous fun v : ℝ ↦
      fkUnitLift f v * (fkCoeff k j * fkCoeff k m * Real.cos (((j : ℤ) - m : ℤ) * (θ - v))) :=
    hcont_f.mul (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.sub continuous_id))))
  have hinner (j : ℕ) : (∫ v in (-Real.pi)..Real.pi, ∑ m ∈ Finset.range (k + 1),
        fkUnitLift f v * (fkCoeff k j * fkCoeff k m * Real.cos (((j : ℤ) - m : ℤ) * (θ - v)))) =
      ∑ m ∈ Finset.range (k + 1), fkCoeff k j * fkCoeff k m *
        Real.cos ((Int.natAbs ((j : ℤ) - m) : ℝ) * θ) *
        ∫ v in (-Real.pi)..Real.pi,
          fkUnitLift f v * Real.cos ((Int.natAbs ((j : ℤ) - m) : ℝ) * v) := by
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hcont_term j m).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [show ∀ v : ℝ, fkUnitLift f v * (fkCoeff k j * fkCoeff k m *
        Real.cos (((j : ℤ) - m : ℤ) * (θ - v))) =
      (fkCoeff k j * fkCoeff k m * Real.cos ((Int.natAbs ((j : ℤ) - m) : ℝ) * θ)) *
        (fkUnitLift f v * Real.cos ((Int.natAbs ((j : ℤ) - m) : ℝ) * v)) +
      (fkCoeff k j * fkCoeff k m * Real.sin (((j : ℤ) - m : ℤ) * θ)) *
        (fkUnitLift f v * Real.sin (((j : ℤ) - m : ℤ) * v)) from fun v ↦ by
      rw [mul_sub, Real.cos_sub, hcos_abs ((j : ℤ) - m) θ, hcos_abs ((j : ℤ) - m) v]; ring]
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin_odd,
        mul_zero, add_zero]
    · exact (continuous_const.mul (hcont_f.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    · exact (continuous_const.mul (hcont_f.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [fkConv, hshift]; simp_rw [fkKernel_eq_sum_cos, mul_left_comm (fkUnitLift f _) (fkDenom k)⁻¹,
    intervalIntegral.integral_const_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (continuous_finsetSum _ fun m _ ↦ hcont_term j m).intervalIntegrable _ _]
  simp_rw [hinner]
  trans (2 * Real.pi)⁻¹ * (fkDenom k)⁻¹ *
      ∑ r ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
        if Int.natAbs ((j : ℤ) - m) = r then fkCoeff k j * fkCoeff k m *
          Real.cos ((r : ℝ) * θ) *
          ∫ v in (-Real.pi)..Real.pi, fkUnitLift f v * Real.cos ((r : ℝ) * v) else 0
  · rw [← mul_assoc]; refine congrArg _ ((Finset.sum_congr rfl fun j hj ↦
      (Finset.sum_congr rfl fun m hm ↦ by
        have hmem : Int.natAbs ((j : ℤ) - m) ∈ Finset.range (k + 1) :=
          Finset.mem_range.mpr (by rw [Finset.mem_range] at hj hm; omega)
        symm; rw [Finset.sum_ite_eq]; simp [hmem]).trans Finset.sum_comm).trans Finset.sum_comm)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [fkChebCoeff, mul_assoc, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
      mul_zero, zero_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma fkConv_l2_le_half {f : unitInterval → ℝ} (hf : LipschitzWith 1 f)
    (hf0 : f ⟨1 / 2, by norm_num⟩ = 0) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), fkChebCoeff f k r ^ 2 ≤ 1 / 2 := by
  have hcont_f : Continuous (fkUnitLift f) := fkUnitLift_continuous hf.continuous
  have hbd (θ : ℝ) : fkConv f k θ ^ 2 ≤ 1 / 4 := by
    have habs : |fkConv f k θ| ≤ 1 / 2 := by
      rw [fkConv, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]
      have hm : ∫ u in (-Real.pi)..Real.pi, |fkUnitLift f (θ - u) * fkKernel k u| ≤
          ∫ u in (-Real.pi)..Real.pi, (1 / 2 : ℝ) * fkKernel k u :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (((hcont_f.comp (continuous_const.sub continuous_id)).mul
            (fkKernel_continuous k)).abs.intervalIntegrable _ _)
          ((continuous_const.mul (fkKernel_continuous k)).intervalIntegrable _ _) fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (fkKernel_nonneg k u)]
            exact mul_le_mul_of_nonneg_right (abs_fkUnitLift_le_half hf hf0 (θ - u))
              (fkKernel_nonneg k u)
      refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
        (by linarith [Real.pi_pos])).trans hm) (by positivity)).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_fkKernel, mul_one]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq; linarith
  have horth (r s : ℕ) :
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) =
        if r = s then (if r = 0 then Real.pi else Real.pi / 2) else 0 := by
    simp_rw [show ∀ θ, Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) =
      (Real.cos (((r : ℤ) + s : ℤ) * θ) + Real.cos (((r : ℤ) - s : ℤ) * θ)) / 2 from fun θ ↦ by
        have h := Real.two_mul_cos_mul_cos ((r : ℝ) * θ) ((s : ℝ) * θ)
        rw [show (r : ℝ) * θ + (s : ℝ) * θ = (((r : ℤ) + s : ℤ) : ℝ) * θ by push_cast; ring,
          show (r : ℝ) * θ - (s : ℝ) * θ = (((r : ℤ) - s : ℤ) : ℝ) * θ by push_cast; ring] at h
        linarith]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      TauCeti.integral_cos_int_mul, TauCeti.integral_cos_int_mul]
    by_cases hrs : r = s
    · subst hrs; by_cases hr0 : r = 0 <;> simp [hr0]
    · simp [hrs, show (r : ℤ) + s ≠ 0 by omega, show (r : ℤ) - s ≠ 0 by omega]
  have hint_sq : ∫ θ in (0 : ℝ)..Real.pi, fkConv f k θ ^ 2 = ∑ r ∈ Finset.range (k + 1),
      fkChebCoeff f k r ^ 2 * (if r = 0 then Real.pi else Real.pi / 2) := by
    simp_rw [fkConv_eq_sum_cos hf.continuous k, sq, Finset.sum_mul, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp_rw [show ∀ s θ, fkChebCoeff f k r * Real.cos ((r : ℝ) * θ) *
        (fkChebCoeff f k s * Real.cos ((s : ℝ) * θ)) =
      (fkChebCoeff f k r * fkChebCoeff f k s) * (Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ))
      from fun _ _ ↦ by ring, intervalIntegral.integral_const_mul, horth r]
    rw [Finset.sum_eq_single r (fun s _ hrs ↦ by simp [hrs.symm]) (fun hnr ↦ absurd hr hnr)]
    simp only [↓reduceIte]
  have h1 : (Real.pi / 2) * ∑ r ∈ Finset.range (k + 1), fkChebCoeff f k r ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, fkConv f k θ ^ 2 := by
    rw [hint_sq, Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (by split_ifs <;> linarith [Real.pi_pos]) (sq_nonneg _))
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, fkConv f k θ ^ 2 ≤ Real.pi / 4 := by
    refine (intervalIntegral.integral_mono_on Real.pi_pos.le (by
      simp_rw [fkConv_eq_sum_cos hf.continuous k]
      exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun θ _ ↦ hbd θ).trans_eq (by simp; ring)
  nlinarith [Real.pi_pos, h1.trans h2]

/-- Fejér–Korovkin approximation in the shifted Chebyshev basis for `1`-Lipschitz functions on
`[0, 1]` vanishing at `1 / 2`. -/
theorem fejerKorovkin_chebyshev_approx {k : ℕ} (hk : 1 ≤ k) {f : unitInterval → ℝ}
    (hf : LipschitzWith 1 f) (hf0 : f ⟨1 / 2, by norm_num⟩ = 0) :
    ∃ a : Fin (k + 1) → ℝ, ∑ m : Fin (k + 1), a m ^ 2 ≤ 1 / 2 ∧
      ∀ x : unitInterval,
        |f x - ∑ m : Fin (k + 1), a m * (shiftedChebyshev m).eval (x : ℝ)| ≤
          Real.pi / (2 * (k : ℝ)) := by
  refine ⟨fun m ↦ fkChebCoeff f k m, ?_, fun x ↦ ?_⟩
  · simpa [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ fkChebCoeff f k m ^ 2)] using
      fkConv_l2_le_half hf hf0 k
  · set θ : ℝ := Real.arccos (2 * (x : ℝ) - 1)
    have hc : Real.cos θ = 2 * (x : ℝ) - 1 :=
      Real.cos_arccos (by linarith [x.2.1]) (by linarith [x.2.2])
    have hx : (x : ℝ) = (1 + Real.cos θ) / 2 := by linarith
    have hfx : f x = fkUnitLift f θ := by
      dsimp [fkUnitLift, fkUnitArg]; exact congrArg f (Subtype.ext hx)
    have hsum : ∑ m : Fin (k + 1), fkChebCoeff f k m * (shiftedChebyshev m).eval (x : ℝ) =
        fkConv f k θ := by
      rw [fkConv_eq_sum_cos hf.continuous k θ,
        ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ fkChebCoeff f k m * Real.cos ((m : ℝ) * θ))]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hx, shiftedChebyshev_eval_cos]
    rw [hfx, hsum, abs_sub_comm]; exact fkConv_error_le hk hf θ

/-- Fejér–Korovkin Chebyshev-to-Bernstein uniform approximation on `[0, 1]` for `1`-Lipschitz
functions vanishing at `1 / 2`. -/
theorem uniform_approx_by_Bernstein_chebyshev {t k : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t)
    {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) (hf0 : f ⟨1 / 2, by norm_num⟩ = 0) :
    ∃ c : Fin (t + 1) → ℝ,
      (∀ x : unitInterval,
        |f x - ∑ j : Fin (t + 1), c j * bernsteinBasis t j (x : ℝ)| ≤
          (Real.pi / 2) / (k : ℝ)) ∧
      (k = t → ∀ j, |c j| ≤ Real.sqrt t * (2 : ℝ) ^ t) ∧
      (∀ j, |c j| ≤ Real.sqrt k * Real.exp k) ∧
      (k < t → ∀ j, |c j| ≤ Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) := by
  obtain ⟨a, ha_sq, ha_err⟩ := fejerKorovkin_chebyshev_approx hk hf hf0
  let c : Fin (t + 1) → ℝ := fun j ↦ ∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j
  refine ⟨c, fun x ↦ ?_, fun hkt' j ↦ (prop_coeff_bound_of_half hk hkt ha_sq j).1 hkt',
    fun j ↦ (prop_coeff_bound_of_half hk hkt ha_sq j).2.1,
    fun hlt j ↦ (prop_coeff_bound_of_half hk hkt ha_sq j).2.2 hlt⟩
  have hsum : ∑ j : Fin (t + 1), c j * bernsteinBasis t j (x : ℝ) =
      ∑ m : Fin (k + 1), a m * (shiftedChebyshev m).eval (x : ℝ) := by
    simp only [c, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum,
      ← shiftedChebyshev_eval_eq_sum_bernstein_fin ((Nat.lt_succ_iff.mp m.isLt).trans hkt) (x : ℝ)]
  rw [hsum, div_div]; exact ha_err x

/-- Uniform degree-`t` Bernstein and Fejér–Korovkin approximation bounds for `1`-Lipschitz
functions on `[0, 1]` vanishing at `1 / 2`. -/
theorem uniform_approx_by_Bernstein {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkt : k ≤ t)
    {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) (hf0 : f ⟨1 / 2, by norm_num⟩ = 0) :
    (∃ c_bern : Fin (t + 1) → ℝ,
      (∀ x : unitInterval,
        |f x - ∑ j : Fin (t + 1), c_bern j * bernsteinBasis t j (x : ℝ)| ≤ 2 / Real.sqrt t) ∧
      (∀ j, |c_bern j| ≤ 1)) ∧
    (∃ c_cheb : Fin (t + 1) → ℝ,
      (∀ x : unitInterval,
        |f x - ∑ j : Fin (t + 1), c_cheb j * bernsteinBasis t j (x : ℝ)| ≤
          (Real.pi / 2) / (k : ℝ)) ∧
      (k = t → ∀ j, |c_cheb j| ≤ Real.sqrt t * (2 : ℝ) ^ t) ∧
      (∀ j, |c_cheb j| ≤ Real.sqrt k * Real.exp k) ∧
      (k < t → ∀ j, |c_cheb j| ≤ Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t))) :=
  ⟨⟨fun j ↦ f (bernstein.z j), fun x ↦ bernsteinApproximation_lipschitz_error_two ht hf x,
    fun j ↦ abs_eval_bernstein_z_le_one_of_mid hf hf0 j⟩,
   uniform_approx_by_Bernstein_chebyshev hk hkt hf hf0⟩

/-- Shift-normalized version of `uniform_approx_by_Bernstein` for arbitrary `1`-Lipschitz `f` on
`[0, 1]`, approximating `x ↦ f x - f (1 / 2)`. -/
theorem uniform_approx_by_Bernstein_sub_mid {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkt : k ≤ t)
    {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) :
    (∃ c_bern : Fin (t + 1) → ℝ,
      (∀ x : unitInterval,
        |(f x - f ⟨1 / 2, by norm_num⟩) -
            ∑ j : Fin (t + 1), c_bern j * bernsteinBasis t j (x : ℝ)| ≤ 2 / Real.sqrt t) ∧
      (∀ j, |c_bern j| ≤ 1)) ∧
    (∃ c_cheb : Fin (t + 1) → ℝ,
      (∀ x : unitInterval,
        |(f x - f ⟨1 / 2, by norm_num⟩) -
            ∑ j : Fin (t + 1), c_cheb j * bernsteinBasis t j (x : ℝ)| ≤
          (Real.pi / 2) / (k : ℝ)) ∧
      (k = t → ∀ j, |c_cheb j| ≤ Real.sqrt t * (2 : ℝ) ^ t) ∧
      (∀ j, |c_cheb j| ≤ Real.sqrt k * Real.exp k) ∧
      (k < t → ∀ j, |c_cheb j| ≤ Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t))) :=
  uniform_approx_by_Bernstein ht hk hkt (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y) (sub_self _)

/-- General `1`-Wasserstein upper bound derived from any uniform degree-`t` Bernstein approximation
of normalized `1`-Lipschitz witness functions on `[0, 1]`. -/
theorem w1Dist_le_of_uniform_bernstein_approx (t : ℕ) (π₁ π₀ : MixingDist) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (happrox : ∀ f : unitInterval → ℝ, LipschitzWith 1 f → f ⟨1 / 2, by norm_num⟩ = 0 →
      ∃ c : Fin (t + 1) → ℝ, (∀ j, |c j| ≤ C) ∧
        (∀ x : unitInterval,
          |f x - ∑ j : Fin (t + 1), c j * bernsteinBasis t j (x : ℝ)| ≤ ε)) :
    w1Dist π₁ π₀ ≤
      2 * ε + C * ∑ j : Fin (t + 1), |expectedFingerprint t π₁ j - expectedFingerprint t π₀ j| := by
  let L1 : ℝ := ∑ j : Fin (t + 1), |expectedFingerprint t π₁ j - expectedFingerprint t π₀ j|
  have hL1 : 0 ≤ L1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw : TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval) ≤
      ENNReal.ofReal (2 * ε + C * L1) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    let g : unitInterval → ℝ := fun x ↦ f x - f ⟨1 / 2, by norm_num⟩
    have hg : LipschitzWith 1 g := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      simpa [g, Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y
    obtain ⟨c, hc_bd, hc_err⟩ := happrox g hg (sub_self _)
    let p : unitInterval → ℝ := fun x ↦ ∑ j : Fin (t + 1), c j * bernsteinBasis t j (x : ℝ)
    have hp_cont : Continuous p := by simp only [p, bernsteinBasis_apply]; fun_prop
    have hshift : ∫ x, f x ∂(π₁ : Measure unitInterval) - ∫ x, f x ∂(π₀ : Measure unitInterval) =
        ∫ x, g x ∂(π₁ : Measure unitInterval) - ∫ x, g x ∂(π₀ : Measure unitInterval) := by
      simp only [g,
        integral_sub (integrable_continuous_mixing π₁ hf.continuous) (integrable_const _),
        integral_sub (integrable_continuous_mixing π₀ hf.continuous) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul]; ring
    have herr (π : MixingDist) :
        |∫ x, g x ∂(π : Measure unitInterval) - ∫ x, p x ∂(π : Measure unitInterval)| ≤ ε := by
      have hgπ := integrable_continuous_mixing π hg.continuous
      have hpπ := integrable_continuous_mixing π hp_cont
      rw [← integral_sub hgπ hpπ]; exact abs_integral_le_integral_abs.trans
        ((integral_mono (hgπ.sub hpπ).abs (integrable_const ε) hc_err).trans_eq (by simp))
    have hpoly (π : MixingDist) : ∫ x, p x ∂(π : Measure unitInterval) =
        ∑ j : Fin (t + 1), c j * expectedFingerprint t π j := by
      simp only [p]; rw [integral_finsetSum _ fun j _ ↦ (integrable_continuous_mixing π (by
        simp_rw [bernsteinBasis_def]
        exact (bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val)).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, expectedFingerprint_def]
    have hp_diff : |∫ x, p x ∂(π₁ : Measure unitInterval) - ∫ x, p x ∂(π₀ : Measure unitInterval)| ≤
        C * L1 := by
      rw [hpoly π₁, hpoly π₀, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [← Finset.mul_sum]))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bd j) (abs_nonneg _)
    linarith [(abs_le.mp (herr π₁)).2, (abs_le.mp (herr π₀)).1, (abs_le.mp hp_diff).2]
  rw [w1Dist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Wasserstein witness approximation upper bound for mixing distributions on `[0, 1]` via
degree-`t` expected fingerprints. -/
theorem w1Dist_le_bernstein_witness {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkt : k ≤ t)
    (π₁ π₀ : MixingDist) :
    let L1 : ℝ := ∑ j : Fin (t + 1), |expectedFingerprint t π₁ j - expectedFingerprint t π₀ j|
    w1Dist π₁ π₀ ≤ 1 / Real.sqrt t + L1 ∧
    w1Dist π₁ π₀ ≤ 4 / Real.sqrt t + L1 ∧
    w1Dist π₁ π₀ ≤ Real.pi / (k : ℝ) + (Real.sqrt k * Real.exp k) * L1 ∧
    (k = t → w1Dist π₁ π₀ ≤ Real.pi / (t : ℝ) + (Real.sqrt t * (2 : ℝ) ^ t) * L1) ∧
    (k < t → w1Dist π₁ π₀ ≤
      Real.pi / (k : ℝ) + (Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) * L1) := by
  intro L1
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by positivity)
  have h1' : w1Dist π₁ π₀ ≤ 1 / Real.sqrt t + L1 := by
    have h1 := w1Dist_le_of_uniform_bernstein_approx t π₁ π₀ (ε := 1 / (2 * Real.sqrt t)) (C := 1)
      (by positivity) zero_le_one fun f hf hf0 ↦ ⟨fun j ↦ f (bernstein.z j),
        abs_eval_bernstein_z_le_one_of_mid hf hf0, bernsteinApproximation_lipschitz_error ht hf⟩
    have heq : 2 * (1 / (2 * Real.sqrt t)) = 1 / Real.sqrt t := by field_simp [hsqrt_pos.ne']
    linarith
  have hcheb (C : ℝ) (hC : 0 ≤ C)
      (hbd : ∀ c : Fin (t + 1) → ℝ, (k = t → ∀ j, |c j| ≤ Real.sqrt t * (2 : ℝ) ^ t) →
        (∀ j, |c j| ≤ Real.sqrt k * Real.exp k) →
        (k < t → ∀ j, |c j| ≤ Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) →
        ∀ j, |c j| ≤ C) : w1Dist π₁ π₀ ≤ Real.pi / (k : ℝ) + C * L1 := by
    have hbd' := w1Dist_le_of_uniform_bernstein_approx t π₁ π₀
      (ε := (Real.pi / 2) / (k : ℝ)) (C := C) (by positivity) hC fun f hf hf0 ↦ by
        obtain ⟨c, h1, h2, h3, h4⟩ := uniform_approx_by_Bernstein_chebyshev hk hkt hf hf0
        exact ⟨c, hbd c h2 h3 h4, h1⟩
    linarith [show 2 * ((Real.pi / 2) / (k : ℝ)) = Real.pi / (k : ℝ) by ring]
  exact ⟨h1',
    by linarith [h1', div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) hsqrt_pos.le],
    hcheb _ (by positivity) (fun _ _ h _ ↦ h),
    fun hkt' ↦ by simpa [hkt'] using hcheb _ (by positivity) (fun _ h _ _ ↦ h hkt'),
    fun hlt ↦ hcheb _ (by positivity) (fun _ _ _ h ↦ h hlt)⟩

end
end Papers.arxiv_2504_13977
