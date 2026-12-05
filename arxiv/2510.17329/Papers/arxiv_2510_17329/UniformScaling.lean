module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Discrete Uniform Distributions and Continuous Scaling Limits

Formalizes Section 4 of Godrèche and Luck (`arXiv:2510.17329v1`): the discrete uniform step
distribution `uniformStepDist K`, its diffusion coefficient `D = K(K + 1)/6`, generating function,
Dirichlet Fourier kernel, self-reciprocal triangular-number polynomial `uniformRecipPoly K`,
root factorization, convergence and positivity of the continuous scaling constants `omegaCont`
and `ellCont`, and large-`K` integral asymptotics for the enhancement factor and extrapolation
length.

## Main declarations

* `Papers.«arxiv-2510.17329».uniformStepDist_isSymmFiniteRangeStepDist`: standing step-distribution
  assumptions for `uniformStepDist K` (`1 ≤ K`).
* `Papers.«arxiv-2510.17329».diffusionCoeff_uniformStepDist`: `D = K (K + 1) / 6`.
* `Papers.«arxiv-2510.17329».stepGenFun_uniformStepDist`: closed form of `stepGenFun` for
  `uniformStepDist K`.
* `Papers.«arxiv-2510.17329».stepFourier_uniformStepDist`: Dirichlet kernel formula for
  `stepFourier` of `uniformStepDist K`.
* `Papers.«arxiv-2510.17329».uniformRecipPoly`,
  `Papers.«arxiv-2510.17329».charPoly_uniformStepDist`,
  `Papers.«arxiv-2510.17329».uniformRecipPoly_rootFactorization`: self-reciprocal polynomial of
  degree `2 K - 2` with triangular-number coefficients and its root factorization.
* `Papers.«arxiv-2510.17329».tendsto_omegaCont_integral`,
  `Papers.«arxiv-2510.17329».omegaCont_pos`: convergence and positivity of `omegaCont`.
* `Papers.«arxiv-2510.17329».integrableOn_ellCont`,
  `Papers.«arxiv-2510.17329».ellCont_pos`: integrability and positivity of `ellCont`.
* `Papers.«arxiv-2510.17329».uniformLogIntegral_tendsto`: large-`K` logarithmic integral limit
  for the enhancement factor (`eq. (4.22)`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`):
  Section `\ref{uniform}` (`\ref{rhouni}`--`\ref{momasy}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Discrete Uniform Step Distribution and Triangular-Number Polynomials -/

private lemma two_mul_natCast_add_one_pos (K : ℕ) : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity

private lemma uniformStepDist_of_abs_le {K : ℕ} {k : ℤ} (hk : |k| ≤ (K : ℤ)) :
    uniformStepDist K k = 1 / (2 * (K : ℝ) + 1) := by
  rw [uniformStepDist_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

private lemma uniformStepDist_of_lt_abs {K : ℕ} {k : ℤ} (hk : (K : ℤ) < |k|) :
    uniformStepDist K k = 0 := by
  rw [uniformStepDist_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd hk (not_lt.mpr h)

private lemma mem_Icc_neg_self_iff_abs_le (K : ℕ) (k : ℤ) :
    k ∈ Finset.Icc (-(K : ℤ)) K ↔ |k| ≤ (K : ℤ) := by rw [Finset.mem_Icc, abs_le]

private lemma sum_Icc_neg_self_succ {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), f k =
      f (-((K + 1 : ℕ) : ℤ)) + f ((K + 1 : ℕ) : ℤ) + ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f k := by
  have hsub : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
      insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_assoc]

/-- For `1 ≤ K`, `uniformStepDist K` satisfies `IsSymmFiniteRangeStepDist K`. -/
theorem uniformStepDist_isSymmFiniteRangeStepDist {K : ℕ} (hK : 1 ≤ K) :
    IsSymmFiniteRangeStepDist K (uniformStepDist K) where
  one_le_range := hK
  nonneg k := by rw [uniformStepDist_def]; split_ifs <;> positivity
  support_subset _ hk := uniformStepDist_of_lt_abs hk
  sum_eq_one := by
    have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, uniformStepDist K k =
        ∑ _k ∈ Finset.Icc (-(K : ℤ)) K, (1 / (2 * (K : ℝ) + 1)) :=
      Finset.sum_congr rfl fun k hk ↦
        uniformStepDist_of_abs_le ((mem_Icc_neg_self_iff_abs_le K k).mp hk)
    have hcard : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    field_simp [ne_of_gt (two_mul_natCast_add_one_pos K)]
  symm k := by simp [uniformStepDist_def, abs_neg]
  pos_one := by
    rw [uniformStepDist_of_abs_le (by simp only [abs_one]; exact Int.ofNat_le.mpr hK)]; positivity
  pos_range := by rw [uniformStepDist_of_abs_le (by simp)]; positivity

private lemma sum_sq_Icc_neg_self (K : ℕ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) ^ 2 = (K : ℝ) * (K + 1) * (2 * K + 1) / 3 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_Icc_neg_self_succ K, ih]; push_cast; ring

/-- Diffusion coefficient `D = K (K + 1) / 6` for `uniformStepDist K`. -/
theorem diffusionCoeff_uniformStepDist (K : ℕ) :
    diffusionCoeff K (uniformStepDist K) = (K : ℝ) * (K + 1) / 6 := by
  rw [diffusionCoeff_def]
  have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) ^ 2 * uniformStepDist K k =
      (∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) ^ 2) * (1 / (2 * (K : ℝ) + 1)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [uniformStepDist_of_abs_le ((mem_Icc_neg_self_iff_abs_le K k).mp hk)]
  rw [hsum, sum_sq_Icc_neg_self]
  field_simp [ne_of_gt (two_mul_natCast_add_one_pos K)]; ring

/-- Complex step generating function of `uniformStepDist K` away from `0` and `1`. -/
theorem stepGenFun_uniformStepDist (K : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    stepGenFun K (uniformStepDist K) z =
      (z ^ (2 * K + 1) - 1) / ((2 * (K : ℂ) + 1) * z ^ K * (z - 1)) := by
  rw [stepGenFun_def]
  have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (uniformStepDist K k : ℂ) * z ^ k =
      (1 / (2 * (K : ℂ) + 1)) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, z ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [uniformStepDist_of_abs_le ((mem_Icc_neg_self_iff_abs_le K k).mp hk)]; push_cast; ring
  have h2K : (2 * (K : ℂ) + 1) ≠ 0 := by exact_mod_cast ne_of_gt (two_mul_natCast_add_one_pos K)
  have hshift : z ^ K * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, z ^ k =
      ∑ m ∈ Finset.range (2 * K + 1), z ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k + K).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun m hm ↦ by
        rw [Finset.mem_range] at hm
        exact ⟨(m : ℤ) - K, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [← zpow_natCast z K, ← zpow_add₀ hz0, ← zpow_natCast z (k + K).toNat]; congr 1; omega
  rw [hsum, eq_div_iff (mul_ne_zero (mul_ne_zero h2K (pow_ne_zero K hz0)) (sub_ne_zero.mpr hz1))]
  calc
    (1 / (2 * (K : ℂ) + 1)) * (∑ k ∈ Finset.Icc (-(K : ℤ)) K, z ^ k) *
        ((2 * (K : ℂ) + 1) * z ^ K * (z - 1))
      = (z ^ K * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, z ^ k) * (z - 1) := by field_simp [h2K]
    _ = (∑ m ∈ Finset.range (2 * K + 1), z ^ m) * (z - 1) := by rw [hshift]
    _ = z ^ (2 * K + 1) - 1 := geom_sum_mul z (2 * K + 1)

private lemma sum_cos_Icc_mul_sin (K : ℕ) (α : ℝ) :
    (∑ k ∈ Finset.Icc (-(K : ℤ)) K, Real.cos ((k : ℝ) * α)) * Real.sin (α / 2) =
      Real.sin ((2 * (K : ℝ) + 1) * α / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_neg_self_succ K, add_mul, add_mul, ih,
      show (((-((K + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α) = -(((K + 1 : ℕ) : ℝ) * α) by push_cast; ring,
      Real.cos_neg,
      show ((((K + 1 : ℕ) : ℤ) : ℝ) * α) = ((K + 1 : ℕ) : ℝ) * α by norm_cast]
    have hprod : 2 * Real.cos (((K + 1 : ℕ) : ℝ) * α) * Real.sin (α / 2) =
        Real.sin ((2 * ((K + 1 : ℕ) : ℝ) + 1) * α / 2) - Real.sin ((2 * (K : ℝ) + 1) * α / 2) := by
      rw [show (2 * ((K + 1 : ℕ) : ℝ) + 1) * α / 2 = ((K + 1 : ℕ) : ℝ) * α + α / 2 by
            push_cast; ring,
        show (2 * (K : ℝ) + 1) * α / 2 = ((K + 1 : ℕ) : ℝ) * α - α / 2 by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
    linarith

/-- Dirichlet Fourier kernel formula for `stepFourier` of `uniformStepDist K`. -/
theorem stepFourier_uniformStepDist (K : ℕ) {α : ℝ} (hα : Real.sin (α / 2) ≠ 0) :
    stepFourier K (uniformStepDist K) α =
      Real.sin ((2 * (K : ℝ) + 1) * α / 2) / ((2 * (K : ℝ) + 1) * Real.sin (α / 2)) := by
  rw [stepFourier_def]
  have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, uniformStepDist K k * Real.cos ((k : ℝ) * α) =
      (1 / (2 * (K : ℝ) + 1)) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, Real.cos ((k : ℝ) * α) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [uniformStepDist_of_abs_le ((mem_Icc_neg_self_iff_abs_le K k).mp hk)]
  have h2K : (2 * (K : ℝ) + 1) ≠ 0 := ne_of_gt (two_mul_natCast_add_one_pos K)
  rw [hsum, eq_div_iff (mul_ne_zero h2K hα)]
  calc
    (1 / (2 * (K : ℝ) + 1)) * (∑ k ∈ Finset.Icc (-(K : ℤ)) K, Real.cos ((k : ℝ) * α)) *
        ((2 * (K : ℝ) + 1) * Real.sin (α / 2))
      = (∑ k ∈ Finset.Icc (-(K : ℤ)) K, Real.cos ((k : ℝ) * α)) * Real.sin (α / 2) := by
          field_simp [h2K]; simp only [mul_comm α]
    _ = Real.sin ((2 * (K : ℝ) + 1) * α / 2) := sum_cos_Icc_mul_sin K α

/-- Self-reciprocal polynomial `P_K(X)` of degree `2 K - 2` with ascending and descending
triangular-number coefficients. -/
noncomputable def uniformRecipPoly (K : ℕ) : Polynomial ℝ :=
  Polynomial.C ((K : ℝ) * (K + 1) / 2) * Polynomial.X ^ (K - 1) +
    ∑ m ∈ Finset.range (K - 1), Polynomial.C (((m + 1 : ℝ) * (m + 2)) / 2) *
      (Polynomial.X ^ m + Polynomial.X ^ (2 * K - 2 - m))

theorem uniformRecipPoly_def (K : ℕ) :
    uniformRecipPoly K =
      Polynomial.C ((K : ℝ) * (K + 1) / 2) * Polynomial.X ^ (K - 1) +
        ∑ m ∈ Finset.range (K - 1), Polynomial.C (((m + 1 : ℝ) * (m + 2)) / 2) *
          (Polynomial.X ^ m + Polynomial.X ^ (2 * K - 2 - m)) := by rfl

open Polynomial in
private lemma sum_linear_mul_X_sub_one (n : ℕ) :
    (∑ m ∈ Finset.range n, C ((m + 1 : ℝ)) * X ^ m) * (X - 1) =
      C (n : ℝ) * X ^ n - ∑ m ∈ Finset.range n, X ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Finset.sum_range_succ]
    push_cast; simp only [map_add, map_one, pow_succ']; ring

private lemma C_triang (a : ℝ) :
    Polynomial.C (a * (a + 1) / 2) = Polynomial.C (1 / 2 : ℝ) * Polynomial.C (a * (a + 1)) := by
  rw [← Polynomial.C_mul]; ring_nf

private lemma C_triang_succ (n : ℕ) :
    Polynomial.C ((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) / 2) =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [← Polynomial.C_mul]; push_cast; ring_nf

private lemma C_half_mul_two : (Polynomial.C (1 / 2 : ℝ) : Polynomial ℝ) * 2 = 1 := by
  rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num

open Polynomial in
private lemma sum_triang_asc_mul_X_sub_one (n : ℕ) :
    (∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ m) * (X - 1) =
      C ((n : ℝ) * (n + 1) / 2) * X ^ n - ∑ m ∈ Finset.range n, C ((m + 1 : ℝ)) * X ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc2 : C (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) =
        C (1 / 2 : ℝ) * C (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simpa [add_assoc, one_add_one_eq_two] using C_triang ((n : ℝ) + 1)
    rw [Finset.sum_range_succ, add_mul, ih, Finset.sum_range_succ, C_triang (n : ℝ), hc2,
      C_triang_succ n]
    simp only [C_add, C_mul, C_1, C_ofNat, pow_succ']
    linear_combination (X ^ n * (-1 - C (n : ℝ))) * C_half_mul_two

open Polynomial in
private lemma sum_triang_desc_mul_X_sub_one_sq (n : ℕ) :
    (∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ (2 * n + 2 - m)) *
        (X - 1) ^ 2 =
      C ((n : ℝ) * (n + 1) / 2) * X ^ (n + 3) * (1 - X) - C (n : ℝ) * X ^ (n + 4) +
        ∑ m ∈ Finset.range n, X ^ (2 * n + 4 - m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ m ∈ Finset.range (n + 1),
        C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ (2 * (n + 1) + 2 - m)) =
        X ^ 2 * (∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ (2 * n + 2 - m)) +
          C (((n + 1 : ℝ) * (n + 2)) / 2) * X ^ (n + 4) := by
      rw [Finset.sum_range_succ, Finset.mul_sum, show 2 * (n + 1) + 2 - n = n + 4 by omega]
      congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [show 2 * (n + 1) + 2 - m = 2 + (2 * n + 2 - m) by omega, pow_add]; ring
    have htail : (∑ m ∈ Finset.range (n + 1), (X : Polynomial ℝ) ^ (2 * (n + 1) + 4 - m)) =
        X ^ 2 * (∑ m ∈ Finset.range n, X ^ (2 * n + 4 - m)) + X ^ (n + 6) := by
      rw [Finset.sum_range_succ, Finset.mul_sum, show 2 * (n + 1) + 4 - n = n + 6 by omega]
      congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [show 2 * (n + 1) + 4 - m = 2 + (2 * n + 4 - m) by omega, pow_add]
    have hc2 : C (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) =
        C (1 / 2 : ℝ) * C (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simpa [add_assoc, one_add_one_eq_two] using C_triang ((n : ℝ) + 1)
    rw [hsplit, add_mul, show X ^ 2 * _ * (X - 1) ^ 2 =
      X ^ 2 * ((∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) *
        X ^ (2 * n + 2 - m)) * (X - 1) ^ 2) by ring, ih, htail,
      show n + 1 + 3 = n + 4 by omega, show n + 1 + 4 = n + 5 by omega,
      pow_add X n 3, pow_add X n 4, pow_add X n 5, pow_add X n 6,
      C_triang (n : ℝ), hc2, C_triang_succ n]
    push_cast; simp only [C_add, C_mul, C_1, C_ofNat]
    linear_combination (X ^ n * ((-1 - C (n : ℝ)) * X ^ 5 + (1 + C (n : ℝ)) * X ^ 6)) *
      C_half_mul_two

open Polynomial in
private lemma geom_sum_split_mid (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n + 3), (X : Polynomial ℝ) ^ m =
      (∑ m ∈ Finset.range n, X ^ m) + X ^ n + X ^ (n + 1) + X ^ (n + 2) +
        ∑ m ∈ Finset.range n, X ^ (2 * n + 2 - m) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [show 2 * (n + 1) + 3 = (2 * n + 3) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have hsum_shift : (∑ k ∈ Finset.range (2 * n + 3), (X : Polynomial ℝ) ^ (k + 1)) =
        X * ∑ m ∈ Finset.range (2 * n + 3), X ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' X k
    have hasc_shift : (∑ m ∈ Finset.range (n + 1), (X : Polynomial ℝ) ^ m) =
        1 + X * ∑ m ∈ Finset.range n, X ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [pow_zero, pow_succ']; ring
    have hdesc_shift : (∑ m ∈ Finset.range (n + 1), (X : Polynomial ℝ) ^ (2 * (n + 1) + 2 - m)) =
        X ^ (2 * n + 4) + X * ∑ m ∈ Finset.range n, X ^ (2 * n + 2 - m) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, show 2 * (n + 1) + 2 - 0 = 2 * n + 4 by omega]
      have hcongr : (∑ k ∈ Finset.range n, (X : Polynomial ℝ) ^ (2 * (n + 1) + 2 - (k + 1))) =
          ∑ m ∈ Finset.range n, X * X ^ (2 * n + 2 - m) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show 2 * (n + 1) + 2 - (k + 1) = (2 * n + 2 - k) + 1 by omega, pow_succ']
      rw [hcongr]; ring
    rw [hsum_shift, ih, hasc_shift, hdesc_shift, show n + 1 + 1 = n + 2 by omega,
      show n + 1 + 2 = n + 3 by omega, pow_zero X, pow_succ X n, pow_add X n 2, pow_add X n 3,
      show 2 * n + 3 + 1 = 2 * n + 4 by omega]; ring

open Polynomial in
private lemma X_sub_one_sq_mul_uniformRecipPoly {K : ℕ} (hK : 1 ≤ K) :
    (X - 1) ^ 2 * uniformRecipPoly K =
      (∑ m ∈ Finset.range (2 * K + 1), X ^ m) - C (2 * (K : ℝ) + 1) * X ^ K := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hK
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : Polynomial ℝ) ≠ 0))
  rw [uniformRecipPoly_def, show n + 1 - 1 = n by omega, show 2 * (n + 1) - 2 = 2 * n by omega,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  have hsplit : X ^ 2 * ((X - 1) ^ 2 *
      (C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * X ^ n +
        ∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * (X ^ m + X ^ (2 * n - m)))) =
      X ^ 2 * (C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * X ^ n * (X - 1) ^ 2) +
      X ^ 2 * ((∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ m) * (X - 1) ^ 2) +
      (∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ (2 * n + 2 - m)) *
        (X - 1) ^ 2 := by
    rw [mul_add, mul_add]
    rw [show X ^ 2 * ((X - 1) ^ 2 *
        (C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * X ^ n)) =
        X ^ 2 * (C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * X ^ n * (X - 1) ^ 2) by
        ring, add_assoc]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    calc
      X ^ 2 * ((X - 1) ^ 2 * (C (((m + 1 : ℝ) * (m + 2)) / 2) * (X ^ m + X ^ (2 * n - m))))
        = X ^ 2 * (C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ m * (X - 1) ^ 2) +
            C (((m + 1 : ℝ) * (m + 2)) / 2) * (X ^ 2 * X ^ (2 * n - m)) * (X - 1) ^ 2 := by ring
      _ = X ^ 2 * (C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ m * (X - 1) ^ 2) +
            C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ (2 * n + 2 - m) * (X - 1) ^ 2 := by
          rw [← pow_add, show 2 + (2 * n - m) = 2 * n + 2 - m by omega]
  have hasc : (∑ m ∈ Finset.range n, C (((m + 1 : ℝ) * (m + 2)) / 2) * X ^ m) * (X - 1) ^ 2 =
      C ((n : ℝ) * (n + 1) / 2) * X ^ n * (X - 1) - C (n : ℝ) * X ^ n +
        ∑ m ∈ Finset.range n, X ^ m := by
    rw [sq, ← mul_assoc, sum_triang_asc_mul_X_sub_one, sub_mul, sum_linear_mul_X_sub_one]; ring
  rw [hsplit, hasc, sum_triang_desc_mul_X_sub_one_sq, geom_sum_split_mid]
  have hshift : (∑ m ∈ Finset.range n, (X : Polynomial ℝ) ^ (2 * n + 4 - m)) =
      X ^ 2 * ∑ m ∈ Finset.range n, X ^ (2 * n + 2 - m) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; rw [show 2 * n + 4 - m = 2 + (2 * n + 2 - m) by omega, pow_add]
  rw [hshift, C_triang (n : ℝ), C_triang_succ n, pow_succ X n, pow_add X n 2, pow_add X n 3,
    pow_add X n 4]
  push_cast; simp only [C_add, C_mul, C_1, C_ofNat]
  linear_combination (X ^ n * ((1 + C (n : ℝ)) * X ^ 2 - (2 + 2 * C (n : ℝ)) * X ^ 3 +
    (1 + C (n : ℝ)) * X ^ 4)) * C_half_mul_two

/-- Cleared characteristic polynomial factorization for `uniformStepDist K` (`1 ≤ K`). -/
theorem charPoly_uniformStepDist {K : ℕ} (hK : 1 ≤ K) :
    charPoly K (uniformStepDist K) =
      -Polynomial.C (1 / (2 * (K : ℝ) + 1)) * (Polynomial.X - 1) ^ 2 * uniformRecipPoly K := by
  rw [charPoly_def]
  have hsum : ∑ m ∈ Finset.range (2 * K + 1),
      Polynomial.C (uniformStepDist K ((m : ℤ) - K)) * Polynomial.X ^ m =
      Polynomial.C (1 / (2 * (K : ℝ) + 1)) * ∑ m ∈ Finset.range (2 * K + 1), Polynomial.X ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; rw [uniformStepDist_of_abs_le (abs_le.mpr (by omega))]
  rw [hsum, mul_assoc, X_sub_one_sq_mul_uniformRecipPoly hK]
  have h2K : (2 * (K : ℝ) + 1) ≠ 0 := ne_of_gt (two_mul_natCast_add_one_pos K)
  have hcancel : Polynomial.C (1 / (2 * (K : ℝ) + 1)) *
      (Polynomial.C (2 * (K : ℝ) + 1) * Polynomial.X ^ K) = Polynomial.X ^ K := by
    rw [← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel h2K, Polynomial.C_1, one_mul]
  calc
    Polynomial.X ^ K - Polynomial.C (1 / (2 * (K : ℝ) + 1)) *
        ∑ m ∈ Finset.range (2 * K + 1), Polynomial.X ^ m
      = Polynomial.C (1 / (2 * (K : ℝ) + 1)) * (Polynomial.C (2 * (K : ℝ) + 1) * Polynomial.X ^ K) -
          Polynomial.C (1 / (2 * (K : ℝ) + 1)) *
            ∑ m ∈ Finset.range (2 * K + 1), Polynomial.X ^ m := by rw [hcancel]
    _ = -Polynomial.C (1 / (2 * (K : ℝ) + 1)) *
          ((∑ m ∈ Finset.range (2 * K + 1), Polynomial.X ^ m) -
            Polynomial.C (2 * (K : ℝ) + 1) * Polynomial.X ^ K) := by ring

/-- Root factorization of `uniformRecipPoly K` over `ℂ` (`1 ≤ K`). -/
theorem uniformRecipPoly_rootFactorization {K : ℕ} (hK : 1 ≤ K)
    (rf : RootFactorization K (uniformStepDist K)) :
    (uniformRecipPoly K).map (algebraMap ℝ ℂ) =
      ∏ a : Fin (K - 1),
        ((Polynomial.X + Polynomial.C (rf.roots a)) *
          (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)) := by
  have h1 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (charPoly_uniformStepDist hK)
  rw [rf.poly_eq] at h1
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at h1
  rw [uniformStepDist_of_abs_le (by simp)] at h1; push_cast at h1
  have h2K : (2 * (K : ℂ) + 1) ≠ 0 := by exact_mod_cast ne_of_gt (two_mul_natCast_add_one_pos K)
  have h1' : Polynomial.C (-(1 / (2 * (K : ℂ) + 1))) * (Polynomial.X - 1) ^ 2 *
      ∏ a : Fin (K - 1),
        ((Polynomial.X + Polynomial.C (rf.roots a)) *
          (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)) =
      Polynomial.C (-(1 / (2 * (K : ℂ) + 1))) * (Polynomial.X - 1) ^ 2 *
        (uniformRecipPoly K).map (algebraMap ℝ ℂ) := by simpa [mul_assoc] using h1
  exact (mul_left_cancel₀ (mul_ne_zero (by simp [h2K])
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))) h1').symm

/-! ### Continuous Uniform Scaling Constants `omegaCont` and `ellCont` -/

private lemma sin_sub_id_add_cube_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  let g1 : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  let g2 : ℝ → ℝ := fun t ↦ -t + t ^ 3 / 6 + Real.sin t
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24)
        (0 - (2 : ℝ) * t ^ (2 - 1) / 2 + (4 : ℝ) * t ^ (4 - 1) / 24) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24))
    convert h1.sub (Real.hasDerivAt_cos t) using 1; dsimp [g2]; ring
  have hg1_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := fun t ht ↦ by
    have hmono : MonotoneOn g1 (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hd1 u).hasDerivWithinAt) fun u hu ↦ by
          dsimp [g2]; linarith [Real.sin_ge_sub_cube (interior_subset hu)]
    simpa [g1] using hmono (Set.mem_Ici.mpr le_rfl) ht ht
  have hd0 : ∀ t : ℝ, HasDerivAt g (g1 t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - (3 : ℝ) * t ^ (3 - 1) / 6 + (5 : ℝ) * t ^ (5 - 1) / 120) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120))
    convert h1.sub (Real.hasDerivAt_sin t) using 1; dsimp [g1]; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd0 t).hasDerivWithinAt) fun t ht ↦ hg1_nonneg t (interior_subset ht)
  have hgx : 0 ≤ g x := by simpa [g] using hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at hgx; linarith

private lemma one_sub_sinc_pos_of_ne_zero {q : ℝ} (hq : q ≠ 0) : 0 < 1 - Real.sinc q := by
  have hlt : Real.sinc q < 1 := by
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (ne_of_gt (neg_pos.mpr hneg))]
      exact (div_lt_one (neg_pos.mpr hneg)).mpr (Real.sin_lt (neg_pos.mpr hneg))
    · rw [Real.sinc_of_ne_zero hq]; exact (div_lt_one hpos).mpr (Real.sin_lt hpos)
  linarith

private lemma one_sub_sinc_ge_of_abs_le_one {q : ℝ} (hq : |q| ≤ 1) :
    q ^ 2 / 12 ≤ 1 - Real.sinc q := by
  by_cases h0 : q = 0
  · subst h0; simp
  · have hpos : 0 < |q| := abs_pos.mpr h0
    have hsinc : Real.sinc q = Real.sin |q| / |q| := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · rw [abs_of_neg hlt, Real.sinc_of_ne_zero h0, Real.sin_neg]; ring
      · rw [abs_of_pos hgt, Real.sinc_of_ne_zero h0]
    have hsin := sin_sub_id_add_cube_le hpos.le
    have hsub : |q| ^ 2 / 12 ≤ 1 - Real.sin |q| / |q| := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
      have h5 : |q| ^ 5 ≤ |q| ^ 3 := by
        have hq2 : |q| ^ 2 ≤ 1 := by nlinarith [hq]
        have hq3 : 0 ≤ |q| ^ 3 := by positivity
        nlinarith
      nlinarith
    rwa [sq_abs, ← hsinc] at hsub

private lemma abs_sinc_le_of_one_le {q : ℝ} (hq : 1 ≤ |q|) : |Real.sinc q| ≤ 89 / 100 := by
  have h0 : q ≠ 0 := by intro h; subst h; norm_num at hq
  by_cases h2 : 100 / 89 ≤ |q|
  · rw [Real.sinc_of_ne_zero h0, abs_div]
    exact le_trans (div_le_div₀ zero_le_one (Real.abs_sin_le_one q) (by norm_num) h2) (by norm_num)
  · push Not at h2
    have hpos : 0 < |q| := by linarith
    have hsin_pos : 0 ≤ Real.sin |q| :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_gt_three])
    have hsinc : |Real.sinc q| = Real.sin |q| / |q| := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have heq : Real.sinc q = Real.sin |q| / |q| := by
          rw [abs_of_neg hlt, Real.sinc_of_ne_zero h0, Real.sin_neg]; ring
        rw [heq, abs_of_nonneg (div_nonneg hsin_pos hpos.le)]
      · have heq : Real.sinc q = Real.sin |q| / |q| := by
          rw [abs_of_pos hgt, Real.sinc_of_ne_zero h0]
        rw [heq, abs_of_nonneg (div_nonneg hsin_pos hpos.le)]
    rw [hsinc, div_le_iff₀ hpos]
    have hsin := sin_sub_id_add_cube_le hpos.le
    have hq4 : |q| ^ 4 ≤ (100 / 89 : ℝ) ^ 4 := pow_le_pow_left₀ hpos.le h2.le 4
    have hq2 : 1 ≤ |q| ^ 2 := by nlinarith
    nlinarith

private lemma intervalIntegrable_abs_log_abs_Ioc {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun q : ℝ ↦ |Real.log (|q|)|) volume 0 b := by
  refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := b)).abs.congr_ae ?_
  rw [Set.uIoc_of_le hb]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq; simp [abs_of_pos hq.1]

private lemma abs_log_one_sub_sinc_le {q : ℝ} (hq : q ≠ 0) :
    |Real.log (1 - Real.sinc q)| ≤ 2 * |Real.log (|q|)| + Real.log 12 + Real.log 100 := by
  have hpos := one_sub_sinc_pos_of_ne_zero hq
  have hlog_le : Real.log (1 - Real.sinc q) ≤ Real.log 12 :=
    le_trans (Real.log_le_log hpos (by linarith [neg_abs_le (Real.sinc q), Real.abs_sinc_le_one q]))
      (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 12))
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hlog100 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  rcases le_or_gt |q| 1 with hle1 | hgt1
  · have hge := Real.log_le_log (by positivity : 0 < q ^ 2 / 12)
      (one_sub_sinc_ge_of_abs_le_one hle1)
    rw [Real.log_div (ne_of_gt (sq_pos_of_ne_zero hq)) (by norm_num), ← sq_abs,
      Real.log_pow] at hge; push_cast at hge
    exact ⟨by linarith [neg_abs_le (Real.log |q|)], by linarith [abs_nonneg (Real.log |q|)]⟩
  · have hlow : 1 / 100 ≤ 1 - Real.sinc q := by
      linarith [abs_sinc_le_of_one_le hgt1.le, le_abs_self (Real.sinc q)]
    have hge := Real.log_le_log (by norm_num) hlow
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hge
    exact ⟨by linarith [abs_nonneg (Real.log |q|)], by linarith [abs_nonneg (Real.log |q|)]⟩

private lemma intervalIntegrable_log_one_sub_sinc (a b : ℝ) :
    IntervalIntegrable (fun q : ℝ ↦ Real.log (1 - Real.sinc q)) volume a b := by
  let R := max 1 (max |a| |b|)
  have hR1 : 1 ≤ R := le_max_left _ _
  have haR : -R ≤ a ∧ a ≤ R := abs_le.mp (le_trans (le_max_left _ _) (le_max_right _ _))
  have hbR : -R ≤ b ∧ b ≤ R := abs_le.mp (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsub : Set.uIcc a b ⊆ Set.uIcc (-R) R := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    exact Set.uIcc_subset_Icc ⟨haR.1, haR.2⟩ ⟨hbR.1, hbR.2⟩
  refine IntervalIntegrable.mono_set ?_ hsub
  have hl_abs : IntervalIntegrable (fun q : ℝ ↦ |Real.log (|q|)|) volume (-R) R := by
    have h1' : IntervalIntegrable (fun q : ℝ ↦ |Real.log (|q|)|) volume (-R) 0 := by
      refine (intervalIntegral.intervalIntegrable_log' (a := -R) (b := 0)).abs.congr_ae ?_
      rw [Set.uIoc_of_le (by linarith)]
      have hae : ∀ᵐ q ∂(volume.restrict (Set.Ioc (-R) 0)), q ≠ 0 :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := 0)))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with q hq hne
      simp [abs_of_neg (lt_of_le_of_ne hq.2 hne)]
    exact h1'.trans (intervalIntegrable_abs_log_abs_Ioc (by linarith))
  have hlog : IntervalIntegrable (fun q : ℝ ↦ 2 * |Real.log (|q|)| + Real.log 12 + Real.log 100)
      volume (-R) R :=
    ((hl_abs.const_mul 2).add intervalIntegrable_const).add intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hlog ⊢
  refine hlog.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hae0 : ∀ᵐ q ∂(volume.restrict (Set.Ioc (-R) R)), q ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := 0)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae0] with q _ hne
  rw [Real.norm_eq_abs]; exact abs_log_one_sub_sinc_le hne

private lemma integrableOn_omegaCont_rem :
    IntegrableOn (fun q : ℝ ↦ -Real.log (1 - Real.sinc q) - Real.sinc q) (Set.Ioi 1) := by
  have hrpow : IntegrableOn (fun q : ℝ ↦ (10 : ℝ) * q ^ (-2 : ℝ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 10
  refine hrpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  have hpos : 0 < q := lt_trans zero_lt_one hq
  have hsinc_le : |Real.sinc q| ≤ 89 / 100 :=
    abs_sinc_le_of_one_le (by rw [abs_of_pos hpos]; exact hq.le)
  have hrem := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt hsinc_le (by norm_num)) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hrem
  rw [Real.norm_eq_abs, show -Real.log (1 - Real.sinc q) - Real.sinc q =
      -(Real.sinc q + Real.log (1 - Real.sinc q)) by ring, abs_neg]
  have hsinc_q : |Real.sinc q| ≤ 1 / q := by
    rw [Real.sinc_of_ne_zero (ne_of_gt hpos), abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one q) hpos.le
  have hsq : |Real.sinc q| ^ 2 ≤ q ^ (-2 : ℝ) :=
    le_trans (pow_le_pow_left₀ (abs_nonneg _) hsinc_q 2) (by
      rw [one_div, inv_pow, ← Real.rpow_natCast q 2, ← Real.rpow_neg hpos.le]; norm_num)
  calc
    |Real.sinc q + Real.log (1 - Real.sinc q)| ≤ |Real.sinc q| ^ 2 / (1 - |Real.sinc q|) := hrem
    _ ≤ |Real.sinc q| ^ 2 / (11 / 100) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    _ ≤ 10 * |Real.sinc q| ^ 2 := by linarith [sq_nonneg |Real.sinc q|]
    _ ≤ 10 * q ^ (-2 : ℝ) := by linarith

/-- Convergence of the improper sinc-logarithm integral defining `omegaCont`. -/
theorem tendsto_omegaCont_integral :
    Tendsto (fun T : ℝ ↦ -(1 / Real.pi) * ∫ q in (0 : ℝ)..T, Real.log (1 - Real.sinc q))
      atTop (nhds omegaCont) := by
  let L : ℝ := (1 / Real.pi) *
    ((-∫ q in (0 : ℝ)..1, Real.log (1 - Real.sinc q)) +
      (Real.pi / 2 - ∫ q in (0 : ℝ)..1, Real.sinc q) +
      ∫ q in Set.Ioi (1 : ℝ), (-Real.log (1 - Real.sinc q) - Real.sinc q))
  have htend : Tendsto (fun T : ℝ ↦
      -(1 / Real.pi) * ∫ q in (0 : ℝ)..T, Real.log (1 - Real.sinc q)) atTop (nhds L) := by
    have hsinc_tail : Tendsto (fun T : ℝ ↦ ∫ q in (1 : ℝ)..T, Real.sinc q) atTop
        (nhds (Real.pi / 2 - ∫ q in (0 : ℝ)..1, Real.sinc q)) := by
      refine (TauCeti.Contour.tendsto_integral_sinc_atTop.sub_const
        (∫ q in (0 : ℝ)..1, Real.sinc q)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable Real.continuous_sinc 0 1 (μ := volume))
        (Continuous.intervalIntegrable Real.continuous_sinc 1 T (μ := volume))
      linarith
    have hrem_tail :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 integrableOn_omegaCont_rem tendsto_id
    refine ((((tendsto_const_nhds
      (x := -∫ q in (0 : ℝ)..1, Real.log (1 - Real.sinc q))).add hsinc_tail).add
        hrem_tail).const_mul (1 / Real.pi)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
    have hint1 := intervalIntegrable_log_one_sub_sinc 0 1
    have hintT := intervalIntegrable_log_one_sub_sinc 1 T
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hintT
    have hsub := intervalIntegral.integral_sub (f := fun q ↦ -Real.log (1 - Real.sinc q))
      (g := Real.sinc) hintT.neg
      (Continuous.intervalIntegrable Real.continuous_sinc 1 T (μ := volume))
    simp only [id_eq]; rw [intervalIntegral.integral_neg] at hsub; rw [hsub, ← hadj]; ring
  rw [omegaCont_def, htend.limUnder_eq]; exact htend

private lemma integral_sinc_two_pi_mul_succ_nonneg (m : ℕ) :
    0 ≤ ∫ q in (2 * (m : ℝ) * Real.pi)..(2 * ((m + 1 : ℕ) : ℝ) * Real.pi), Real.sinc q := by
  let mid : ℝ := (2 * (m : ℝ) + 1) * Real.pi
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable Real.continuous_sinc (2 * (m : ℝ) * Real.pi) mid (μ := volume))
    (Continuous.intervalIntegrable Real.continuous_sinc mid (2 * ((m + 1 : ℕ) : ℝ) * Real.pi)
      (μ := volume))
  have hs1 : ∫ u in (0 : ℝ)..Real.pi, Real.sinc (2 * (m : ℝ) * Real.pi + u) =
      ∫ q in (2 * (m : ℝ) * Real.pi)..mid, Real.sinc q := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := Real.pi)
      Real.sinc (2 * (m : ℝ) * Real.pi)
    rwa [add_zero, show 2 * (m : ℝ) * Real.pi + Real.pi = mid by dsimp [mid]; ring] at h
  have hs2 : ∫ u in (0 : ℝ)..Real.pi, Real.sinc (mid + u) =
      ∫ q in mid..(2 * ((m + 1 : ℕ) : ℝ) * Real.pi), Real.sinc q := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := Real.pi) Real.sinc mid
    rwa [add_zero,
      show mid + Real.pi = 2 * ((m + 1 : ℕ) : ℝ) * Real.pi by dsimp [mid]; push_cast; ring] at h
  have hint_u1 : IntervalIntegrable (fun u ↦ Real.sinc (2 * (m : ℝ) * Real.pi + u))
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (Real.continuous_sinc.comp (by fun_prop)) 0 Real.pi
  have hint_u2 : IntervalIntegrable (fun u ↦ Real.sinc (mid + u)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (Real.continuous_sinc.comp (by fun_prop)) 0 Real.pi
  rw [← hadj, ← hs1, ← hs2, ← intervalIntegral.integral_add
    (f := fun u ↦ Real.sinc (2 * (m : ℝ) * Real.pi + u))
    (g := fun u ↦ Real.sinc (mid + u)) hint_u1 hint_u2]
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun u hu ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0
    have h1 : 0 ≤ Real.sinc (2 * (m : ℝ) * Real.pi + 0) := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [Real.sinc_of_ne_zero (by positivity), add_zero,
          show 2 * (m : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi, zero_div]
    have h2 : Real.sinc (mid + 0) = 0 := by
      have hne : mid + 0 ≠ 0 := by dsimp [mid]; positivity
      rw [Real.sinc_of_ne_zero hne, add_zero,
        show mid = ((2 * m + 1 : ℕ) : ℝ) * Real.pi by dsimp [mid]; push_cast; ring,
        Real.sin_nat_mul_pi, zero_div]
    linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
    have hd1 : 0 < 2 * (m : ℝ) * Real.pi + u := by positivity
    have hd2 : 0 < mid + u := by dsimp [mid]; positivity
    rw [Real.sinc_of_ne_zero (ne_of_gt hd1), Real.sinc_of_ne_zero (ne_of_gt hd2)]
    have hsin1 : Real.sin (2 * (m : ℝ) * Real.pi + u) = Real.sin u := by
      simpa [mul_assoc, mul_comm, mul_left_comm, add_comm] using Real.sin_periodic.nat_mul m u
    have hsin2 : Real.sin (mid + u) = -Real.sin u := by
      have hper := Real.sin_periodic.nat_mul m (u + Real.pi)
      rw [Real.sin_add_pi] at hper
      rwa [show mid + u = u + Real.pi + (m : ℝ) * (2 * Real.pi) by dsimp [mid]; ring]
    rw [hsin1, hsin2, neg_div]
    have hden : 2 * (m : ℝ) * Real.pi + u ≤ mid + u := by dsimp [mid]; linarith [Real.pi_pos]
    linarith [div_le_div_of_nonneg_left hsin_nn hd1 hden]

private lemma neg_log_one_sub_sinc_sub_sinc_nonneg {q : ℝ} (hq : q ≠ 0) :
    0 ≤ -Real.log (1 - Real.sinc q) - Real.sinc q := by
  linarith [Real.log_le_sub_one_of_pos (one_sub_sinc_pos_of_ne_zero hq)]

private lemma neg_integral_log_one_sub_sinc_two_pi_mul_succ_ge (m : ℕ) :
    0 ≤ -(∫ q in (2 * (m : ℝ) * Real.pi)..(2 * ((m + 1 : ℕ) : ℝ) * Real.pi),
      Real.log (1 - Real.sinc q)) := by
  have ha_le_b : 2 * (m : ℝ) * Real.pi ≤ 2 * ((m + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; nlinarith [Real.pi_pos]
  rw [← intervalIntegral.integral_neg]
  have hae0 : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ 0 :=
    compl_mem_ae_iff.mpr (Real.volume_singleton (a := 0))
  have hmono : ∫ q in (2 * (m : ℝ) * Real.pi)..(2 * ((m + 1 : ℕ) : ℝ) * Real.pi), Real.sinc q ≤
      ∫ q in (2 * (m : ℝ) * Real.pi)..(2 * ((m + 1 : ℕ) : ℝ) * Real.pi),
        -Real.log (1 - Real.sinc q) := by
    refine intervalIntegral.integral_mono_ae ha_le_b
      (Continuous.intervalIntegrable Real.continuous_sinc _ _ (μ := volume))
      (intervalIntegrable_log_one_sub_sinc _ _).neg ?_
    filter_upwards [hae0] with q hq; linarith [neg_log_one_sub_sinc_sub_sinc_nonneg hq]
  linarith [integral_sinc_two_pi_mul_succ_nonneg m]

/-- Strict positivity `0 < omegaCont` of the continuous uniform scaling constant. -/
theorem omegaCont_pos : 0 < omegaCont := by
  have h2pi_pos : 0 < -(∫ q in (0 : ℝ)..(2 * Real.pi), Real.log (1 - Real.sinc q)) := by
    let f : ℝ → ℝ := fun q ↦ -Real.log (1 - Real.sinc q) - Real.sinc q
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
      (intervalIntegrable_log_one_sub_sinc a b).neg.sub
        (Continuous.intervalIntegrable Real.continuous_sinc a b)
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 1)
      (hf_int 1 (2 * Real.pi))
    have h01 : 0 < ∫ q in (0 : ℝ)..1, f q := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hf_int 0 1) (fun q hq ↦ ?_)
        zero_lt_one
      have hs_pos : 0 < Real.sinc q := by
        rw [Real.sinc_of_ne_zero (ne_of_gt hq.1)]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, Real.pi_gt_three]))
          hq.1
      have hs_lt1 : Real.sinc q < 1 := by linarith [one_sub_sinc_pos_of_ne_zero (ne_of_gt hq.1)]
      have hhas := Real.hasSum_pow_div_log_of_abs_lt_one
        (show |Real.sinc q| < 1 by rw [abs_of_pos hs_pos]; exact hs_lt1)
      have hsum2 := hhas.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by positivity
      rw [hhas.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsum2
      simp only [zero_add, pow_one, Nat.cast_zero, div_one, Nat.cast_one] at hsum2
      dsimp [f]; nlinarith
    have h12pi : 0 ≤ ∫ q in (1 : ℝ)..(2 * Real.pi), f q :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_gt_three])
        fun q hq ↦ neg_log_one_sub_sinc_sub_sinc_nonneg (ne_of_gt (lt_of_lt_of_le zero_lt_one hq.1))
    have hdiff_pos : 0 < ∫ q in (0 : ℝ)..(2 * Real.pi), f q := by linarith
    have hlin : ∫ q in (0 : ℝ)..(2 * Real.pi), f q =
        -(∫ q in (0 : ℝ)..(2 * Real.pi), Real.log (1 - Real.sinc q)) -
          ∫ q in (0 : ℝ)..(2 * Real.pi), Real.sinc q := by
      have hsub := intervalIntegral.integral_sub (f := fun q ↦ -Real.log (1 - Real.sinc q))
        (g := Real.sinc) (intervalIntegrable_log_one_sub_sinc 0 (2 * Real.pi)).neg
        (Continuous.intervalIntegrable Real.continuous_sinc 0 (2 * Real.pi))
      simpa [f, intervalIntegral.integral_neg] using hsub
    have hsinc0 := integral_sinc_two_pi_mul_succ_nonneg 0
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_one, mul_one] at hsinc0
    linarith
  have hind : ∀ k : ℕ,
      -(∫ q in (0 : ℝ)..(2 * Real.pi), Real.log (1 - Real.sinc q)) ≤
        -(∫ q in (0 : ℝ)..(2 * ((k + 1 : ℕ) : ℝ) * Real.pi), Real.log (1 - Real.sinc q)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_one_sub_sinc 0 (2 * ((k + 1 : ℕ) : ℝ) * Real.pi))
        (intervalIntegrable_log_one_sub_sinc (2 * ((k + 1 : ℕ) : ℝ) * Real.pi)
          (2 * ((k + 2 : ℕ) : ℝ) * Real.pi))
      linarith [neg_integral_log_one_sub_sinc_two_pi_mul_succ_ge (k + 1)]
  have htend_sub : Tendsto (fun k : ℕ ↦
      -(1 / Real.pi) *
        ∫ q in (0 : ℝ)..(2 * ((k + 1 : ℕ) : ℝ) * Real.pi), Real.log (1 - Real.sinc q))
      atTop (nhds omegaCont) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_omegaCont_integral.comp
      ((h1.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos)
  have hle : (1 / Real.pi) * (-(∫ q in (0 : ℝ)..(2 * Real.pi), Real.log (1 - Real.sinc q))) ≤
      omegaCont := by
    refine ge_of_tendsto htend_sub (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [show -(1 / Real.pi) *
        ∫ q in (0 : ℝ)..(2 * ((k + 1 : ℕ) : ℝ) * Real.pi), Real.log (1 - Real.sinc q) =
        (1 / Real.pi) *
          (-(∫ q in (0 : ℝ)..(2 * ((k + 1 : ℕ) : ℝ) * Real.pi), Real.log (1 - Real.sinc q)))
        by ring]
    exact mul_le_mul_of_nonneg_left (hind k) (by positivity)
  exact lt_of_lt_of_le (mul_pos (by positivity) h2pi_pos) hle

private lemma q_sub_sin_bounds {q : ℝ} (hq : 0 < q) :
    0 < q - Real.sin q ∧ q ^ 3 / 6 - q ^ 5 / 120 ≤ q - Real.sin q ∧
      q - Real.sin q < q ^ 3 / 6 :=
  ⟨sub_pos.mpr (Real.sin_lt hq), by linarith [sin_sub_id_add_cube_le hq.le],
    by linarith [Real.sin_gt_sub_cube hq]⟩

/-- Integrability of `(1 / q^2) ln(q^3 / (6 (q - sin q)))` on `(0, ∞)`. -/
theorem integrableOn_ellCont :
    IntegrableOn (fun q : ℝ ↦ (1 / q ^ 2) * Real.log (q ^ 3 / (6 * (q - Real.sin q))))
      (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_two).symm]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    obtain ⟨hsub_pos, hsub_ge, hsub_lt⟩ := q_sub_sin_bounds hq.1
    have hq3 : 0 < q ^ 3 := pow_pos hq.1 3
    have hratio_gt1 : 1 < q ^ 3 / (6 * (q - Real.sin q)) :=
      (one_lt_div (by positivity)).mpr (by linarith)
    have h20_q2_pos : 0 < 20 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hratio_le : q ^ 3 / (6 * (q - Real.sin q)) ≤ 1 + q ^ 2 / (20 - q ^ 2) := by
      have heq : 1 + q ^ 2 / (20 - q ^ 2) = 20 / (20 - q ^ 2) := by
        field_simp [ne_of_gt h20_q2_pos]; ring
      rw [heq, div_le_div_iff₀ (by positivity) h20_q2_pos]; nlinarith
    have hlog_nn : 0 ≤ Real.log (q ^ 3 / (6 * (q - Real.sin q))) := Real.log_nonneg hratio_gt1.le
    have hlog_le : Real.log (q ^ 3 / (6 * (q - Real.sin q))) ≤ q ^ 2 / 16 := by
      have h1 := Real.log_le_log (by positivity) hratio_le
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + q ^ 2 / (20 - q ^ 2))
      have h3 : q ^ 2 / (20 - q ^ 2) ≤ q ^ 2 / 16 :=
        div_le_div_of_nonneg_left (sq_nonneg q) (by norm_num) (by nlinarith [hq.1, hq.2])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)]
    calc
      1 / q ^ 2 * Real.log (q ^ 3 / (6 * (q - Real.sin q)))
        ≤ 1 / q ^ 2 * (q ^ 2 / 16) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 1 / 16 := by have hq0 : q ≠ 0 := ne_of_gt hq.1; field_simp [hq0]
      _ ≤ 1 := by norm_num
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
        zero_lt_two).const_mul (4 : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq_pos : 0 < q := lt_trans zero_lt_two hq
    obtain ⟨hsub_pos, _, hsub_lt⟩ := q_sub_sin_bounds hq_pos
    have hratio_gt1 : 1 < q ^ 3 / (6 * (q - Real.sin q)) :=
      (one_lt_div (by positivity)).mpr (by linarith)
    have hsub_ge_half : q / 2 ≤ q - Real.sin q := by
      have hgt2 : 2 < q := hq; linarith [Real.sin_le_one q]
    have hratio_le : q ^ 3 / (6 * (q - Real.sin q)) ≤ q ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg q]
    have hlog_nn : 0 ≤ Real.log (q ^ 3 / (6 * (q - Real.sin q))) := Real.log_nonneg hratio_gt1.le
    have hlog_le : Real.log (q ^ 3 / (6 * (q - Real.sin q))) ≤ 4 * q ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hratio_le
      rw [Real.log_pow] at h1
      linarith [Real.log_le_rpow_div hq_pos.le (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)]
    calc
      1 / q ^ 2 * Real.log (q ^ 3 / (6 * (q - Real.sin q)))
        ≤ 1 / q ^ 2 * (4 * q ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 4 * (q ^ (-2 : ℝ) * q ^ (1 / 2 : ℝ)) := by
          have hq2 : 1 / q ^ 2 = q ^ (-2 : ℝ) := by
            rw [one_div, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq_pos.le]; norm_num
          rw [hq2]; ring
      _ = 4 * q ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add hq_pos]; norm_num

/-- Strict positivity `0 < ellCont` of the continuous uniform extrapolation constant. -/
theorem ellCont_pos : 0 < ellCont := by
  rw [ellCont_def]; refine mul_pos (by positivity) ?_
  have hsub_set : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun q : ℝ ↦ (1 / q ^ 2) * Real.log (q ^ 3 / (6 * (q - Real.sin q))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    obtain ⟨hsub_pos, _, hsub_lt⟩ := q_sub_sin_bounds hq
    have hq3 : 0 < q ^ 3 := pow_pos hq 3
    have hgt1 : 1 < q ^ 3 / (6 * (q - Real.sin q)) :=
      (one_lt_div (by positivity)).mpr (by linarith)
    exact mul_nonneg (by positivity) (Real.log_nonneg hgt1.le)
  have hle := setIntegral_mono_set integrableOn_ellCont hnn hsub_set.eventuallySubset
  have hpos_01 : 0 < ∫ q in Set.Ioc (0 : ℝ) 1,
      (1 / q ^ 2) * Real.log (q ^ 3 / (6 * (q - Real.sin q))) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrableOn_ellCont.mono_set hsub_set)) ?_ zero_lt_one
    intro q hq
    obtain ⟨hsub_pos, _, hsub_lt⟩ := q_sub_sin_bounds hq.1
    have hq3 : 0 < q ^ 3 := pow_pos hq.1 3
    have hgt1 : 1 < q ^ 3 / (6 * (q - Real.sin q)) :=
      (one_lt_div (mul_pos (by norm_num) hsub_pos)).mpr (by linarith)
    exact mul_pos (div_pos zero_lt_one (sq_pos_of_pos hq.1)) (Real.log_pos hgt1)
  linarith

/-! ### Large-`K` Logarithmic Integral Asymptotic (`eq. (4.22)`) -/

private noncomputable def uniKer (L q : ℝ) : ℝ :=
  Real.sin q / (L * Real.sin (q / L))

private lemma mul_sin_div_ge_half_mul {L q : ℝ} (hL : 0 < L) (hq0 : 0 ≤ q)
    (hq : q ≤ L * Real.pi / 2) : (1 / 2 : ℝ) * q ≤ L * Real.sin (q / L) := by
  have h1 := Real.mul_le_sin (div_nonneg hq0 hL.le) ((div_le_iff₀ hL).mpr (by linarith))
  have h2 : (2 / Real.pi) * q ≤ L * Real.sin (q / L) := by
    calc
      (2 / Real.pi) * q = L * ((2 / Real.pi) * (q / L)) := by field_simp [ne_of_gt hL]
      _ ≤ L * Real.sin (q / L) := mul_le_mul_of_nonneg_left h1 hL.le
  have hpi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  nlinarith

private lemma mul_sin_div_pos {L q : ℝ} (hL : 0 < L) (hq0 : 0 < q) (hq : q ≤ L * Real.pi / 2) :
    0 < L * Real.sin (q / L) := by
  have hden := mul_sin_div_ge_half_mul hL hq0.le hq; linarith

private lemma intervalIntegrable_uniKer {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ L * Real.pi / 2) : IntervalIntegrable (uniKer L) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab
    (ContinuousOn.div Real.continuous_sin.continuousOn
      (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).continuousOn fun q hq ↦ ?_)
  exact ne_of_gt (mul_sin_div_pos hL (by linarith [hq.1]) (le_trans hq.2 hb))

private lemma abs_uniKer_le {L q : ℝ} (hL : 0 < L) (hq0 : 0 < q) (hq : q ≤ L * Real.pi / 2) :
    |uniKer L q| ≤ 2 / q := by
  have hden := mul_sin_div_ge_half_mul hL hq0.le hq
  rw [uniKer, abs_div, abs_of_pos (mul_sin_div_pos hL hq0 hq)]
  calc
    |Real.sin q| / (L * Real.sin (q / L)) ≤ 1 / ((1 / 2 : ℝ) * q) :=
      div_le_div₀ zero_le_one (Real.abs_sin_le_one q) (by positivity) hden
    _ = 2 / q := by field_simp [ne_of_gt hq0]

private lemma abs_uniKer_sub_sinc_le {L q : ℝ} (hL : 0 < L) (hq0 : 0 < q)
    (hq : q ≤ L * Real.pi / 2) : |uniKer L q - Real.sinc q| ≤ q / (3 * L ^ 2) := by
  have hden := mul_sin_div_ge_half_mul hL hq0.le hq
  have hden_pos : 0 < L * Real.sin (q / L) := mul_sin_div_pos hL hq0 hq
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hdiff : uniKer L q - Real.sinc q =
      Real.sin q * (q - L * Real.sin (q / L)) / (q * (L * Real.sin (q / L))) := by
    rw [uniKer, Real.sinc_of_ne_zero hq_ne, div_sub_div _ _ (ne_of_gt hden_pos) hq_ne]; ring
  have hu0 : 0 < q / L := div_pos hq0 hL
  have hsin_ub : L * Real.sin (q / L) ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sin_lt hu0).le hL.le)
      (mul_div_cancel₀ q hL_ne).le
  have hsin_lb : q - q ^ 3 / (6 * L ^ 2) ≤ L * Real.sin (q / L) := by
    calc
      q - q ^ 3 / (6 * L ^ 2) = L * (q / L - (q / L) ^ 3 / 6) := by field_simp [hL_ne]
      _ ≤ L * Real.sin (q / L) := mul_le_mul_of_nonneg_left (Real.sin_gt_sub_cube hu0).le hL.le
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hsin_ub), abs_of_pos hq0,
    abs_of_pos hden_pos]
  calc
    |Real.sin q| * (q - L * Real.sin (q / L)) / (q * (L * Real.sin (q / L)))
      ≤ (1 * (q ^ 3 / (6 * L ^ 2))) / (q * ((1 / 2 : ℝ) * q)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (Real.abs_sin_le_one q) (by linarith) (by linarith) zero_le_one)
          (by positivity) (mul_le_mul_of_nonneg_left hden hq0.le)
    _ = q / (3 * L ^ 2) := by field_simp [hq_ne, hL_ne]; ring

private lemma abs_log_one_sub_uniKer_le_of_Ioc_four {L q : ℝ} (hL : 9 ≤ L) (hq0 : 0 < q)
    (hq4 : q ≤ 4) :
    |Real.log (1 - uniKer L q)| ≤ 2 * |Real.log (|q|)| + Real.log 1600 + Real.log 3 := by
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hq_pi : q ≤ L * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hden := mul_sin_div_ge_half_mul hL_pos hq0.le hq_pi
  have hden_pos : 0 < L * Real.sin (q / L) := mul_sin_div_pos hL_pos hq0 hq_pi
  have hub : 1 - uniKer L q ≤ 3 := by
    have habs := abs_uniKer_le hL_pos hq0 hq_pi
    rcases le_or_gt q 1 with hq1 | hq1
    · have hpos : 0 < uniKer L q := div_pos
        (Real.sin_pos_of_pos_of_lt_pi hq0 (by linarith [Real.pi_gt_three])) hden_pos
      linarith
    · have h2 : 2 / q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
      linarith [neg_le_abs (uniKer L q)]
  have hden_lb : q - q ^ 3 / 486 ≤ L * Real.sin (q / L) := by
    have h1 := Real.sin_gt_sub_cube (div_pos hq0 hL_pos)
    have h2 : q - q ^ 3 / (6 * L ^ 2) ≤ L * Real.sin (q / L) := by
      calc
        q - q ^ 3 / (6 * L ^ 2) = L * (q / L - (q / L) ^ 3 / 6) := by field_simp [hL_ne]
        _ ≤ L * Real.sin (q / L) := mul_le_mul_of_nonneg_left h1.le hL_pos.le
    have h3 : q ^ 3 / (6 * L ^ 2) ≤ q ^ 3 / 486 :=
      div_le_div_of_nonneg_left (pow_nonneg hq0.le 3) (by norm_num) (by nlinarith)
    linarith
  have hlb : q ^ 2 / 1600 ≤ 1 - uniKer L q := by
    rcases le_or_gt q 1 with hq1 | hq1
    · have hsinq := sin_sub_id_add_cube_le hq0.le
      have h12 : q ^ 2 / 12 ≤ 1 - uniKer L q := by
        rw [uniKer, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden_pos]
        have hq2 : q ^ 2 ≤ 1 := by nlinarith
        have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
        have hq5 : q ^ 5 ≤ q ^ 3 := by nlinarith
        nlinarith
      linarith [show q ^ 2 / 1600 ≤ q ^ 2 / 12 by nlinarith [sq_nonneg q]]
    · have h100 : 1 / 100 ≤ 1 - uniKer L q := by
        rcases le_or_gt Real.pi q with hpi | hpi
        · have hsin_np : Real.sin q ≤ 0 := by
            rw [← neg_nonneg, ← Real.sin_sub_pi]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
          have hker_np : uniKer L q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsin_np hden_pos.le
          linarith
        · have hsinq := sin_sub_id_add_cube_le hq0.le
          have hq2_ub : q ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four]
          have hquad : 19 ≤ q ^ 2 * (20 - q ^ 2) := by
            have : -9 ≤ q ^ 2 - 10 ∧ q ^ 2 - 10 ≤ 9 := ⟨by nlinarith, by nlinarith⟩
            nlinarith
          rw [uniKer, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden_pos]
          nlinarith
      linarith [show q ^ 2 / 1600 ≤ 1 / 100 by nlinarith]
  have hpos_k : 0 < 1 - uniKer L q := lt_of_lt_of_le (by positivity) hlb
  have hle := Real.log_le_log hpos_k hub
  have hge := Real.log_le_log (by positivity : 0 < q ^ 2 / 1600) hlb
  rw [Real.log_div (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hq0))) (by norm_num),
    ← sq_abs, Real.log_pow] at hge; push_cast at hge
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog1600 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log |q|)], by linarith [abs_nonneg (Real.log |q|)]⟩

private lemma abs_log_one_sub_uniKer_add_le {L q : ℝ} (hL : 0 < L) (hq4 : 4 < q)
    (hqT : q ≤ L * Real.pi / 2) :
    |Real.log (1 - uniKer L q) + uniKer L q| ≤ 8 * q ^ (-2 : ℝ) := by
  have habs_k := abs_uniKer_le hL (by linarith) hqT
  have hlt1 : |uniKer L q| < 1 :=
    lt_of_le_of_lt habs_k ((div_lt_one (by linarith)).mpr (by linarith))
  have hrem := Real.abs_log_sub_add_sum_range_le hlt1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hrem
  rw [show Real.log (1 - uniKer L q) + uniKer L q = uniKer L q + Real.log (1 - uniKer L q) by ring]
  have hsq : |uniKer L q| ^ 2 ≤ 4 * q ^ (-2 : ℝ) := by
    calc
      |uniKer L q| ^ 2 ≤ (2 / q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_k 2
      _ = 4 * q ^ (-2 : ℝ) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast q 2, ← Real.rpow_neg (by linarith)]
        norm_num
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - |uniKer L q| := by
    have : 2 / q ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith); linarith
  calc
    |uniKer L q + Real.log (1 - uniKer L q)| ≤ |uniKer L q| ^ 2 / (1 - |uniKer L q|) := hrem
    _ ≤ (4 * q ^ (-2 : ℝ)) / (1 / 2) := div_le_div₀ (by positivity) hsq (by norm_num) hden_ge
    _ = 8 * q ^ (-2 : ℝ) := by ring

private lemma intervalIntegrable_log_one_sub_uniKer {L : ℝ} (hL : 9 ≤ L) :
    IntervalIntegrable (fun q ↦ Real.log (1 - uniKer L q)) volume 0 (L * Real.pi / 2) := by
  have hL_pos : 0 < L := by linarith
  have hT4 : 4 < L * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have h04 : IntervalIntegrable (fun q ↦ Real.log (1 - uniKer L q)) volume 0 4 := by
    have hdom : IntervalIntegrable
        (fun q : ℝ ↦ 2 * |Real.log (|q|)| + Real.log 1600 + Real.log 3) volume 0 4 :=
      (((intervalIntegrable_abs_log_abs_Ioc (by norm_num)).const_mul 2).add
        intervalIntegrable_const).add intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hdom ⊢
    refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [uniKer]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact abs_log_one_sub_uniKer_le_of_Ioc_four hL hq.1 hq.2
  have h4T : IntervalIntegrable (fun q ↦ Real.log (1 - uniKer L q)) volume 4 (L * Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT4.le
      (Real.continuousOn_log.comp (continuousOn_const.sub
        (ContinuousOn.div Real.continuous_sin.continuousOn
          (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).continuousOn ?_)) ?_)
    · intro q hq; exact ne_of_gt (mul_sin_div_pos hL_pos (by linarith [hq.1]) hq.2)
    · intro q hq
      have habs_k := abs_uniKer_le hL_pos (by linarith [hq.1]) hq.2
      have : 2 / q ≤ 1 / 2 := (div_le_iff₀ (by linarith [hq.1])).mpr (by linarith [hq.1])
      exact ne_of_gt (by linarith [le_abs_self (uniKer L q)])
  exact h04.trans h4T

private lemma abs_integral_uniKer_le {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ L * Real.pi / 2) : |∫ q in a..b, uniKer L q| ≤ Real.pi / a := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  let w : ℝ → ℝ := fun q ↦ (L * Real.sin (q / L))⁻¹
  let w' : ℝ → ℝ := fun q ↦ -Real.cos (q / L) / (L * Real.sin (q / L)) ^ 2
  have hw_deriv : ∀ q ∈ Set.uIcc a b, HasDerivAt w (w' q) q := fun q hq ↦ by
    rw [Set.uIcc_of_le hab] at hq
    have hden_pos := mul_sin_div_pos hL (lt_of_lt_of_le ha hq.1) (le_trans hq.2 hb)
    have h1 : HasDerivAt (fun x : ℝ ↦ L * Real.sin (x / L)) (Real.cos (q / L)) q :=
      ((((hasDerivAt_id q).div_const L).sin).const_mul L).congr_deriv
        (by simp only [id_eq, one_div]; field_simp [hL_ne])
    exact h1.inv (ne_of_gt hden_pos)
  have hw'_cont : ContinuousOn w' (Set.Icc a b) :=
    ContinuousOn.div (Real.continuous_cos.comp (by fun_prop)).neg.continuousOn
      ((continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).pow 2).continuousOn
      fun q hq ↦ pow_ne_zero 2 (ne_of_gt
        (mul_sin_div_pos hL (lt_of_lt_of_le ha hq.1) (le_trans hq.2 hb)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw_deriv
    (fun q _ ↦ (Real.hasDerivAt_cos q).neg) (hw'_cont.intervalIntegrable_of_Icc hab)
    (Continuous.intervalIntegrable Real.continuous_sin a b).neg.neg
  simp only [neg_neg, Pi.neg_apply] at hibp
  rw [show (fun q ↦ w q * Real.sin q) = uniKer L by ext q; dsimp [w, uniKer]; ring] at hibp
  have hftc : ∫ q in a..b, (-w' q) = w a - w b := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
        (hw'_cont.intervalIntegrable_of_Icc hab)]; ring
  have hrem_le : |∫ q in a..b, w' q * (-Real.cos q)| ≤ w a - w b := by
    rw [← Real.norm_eq_abs, ← hftc]
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun q hq ↦ ?_) (hw'_cont.intervalIntegrable_of_Icc hab).neg
    have hu1 : q / L ≤ Real.pi / 2 := (div_le_iff₀ hL).mpr (by linarith [le_trans hq.2 hb])
    have hw'_nn : 0 ≤ -w' q := by
      dsimp [w']; rw [neg_div, neg_neg]
      exact div_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [div_nonneg (lt_of_lt_of_le ha hq.1.le).le hL.le, Real.pi_pos], hu1⟩)
        (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonpos (by linarith)]
    nlinarith [Real.abs_cos_le_one q]
  have hwa_nn : 0 ≤ w a := inv_nonneg.mpr (mul_sin_div_pos hL ha (le_trans hab hb)).le
  have hwb_nn : 0 ≤ w b := inv_nonneg.mpr (mul_sin_div_pos hL (lt_of_lt_of_le ha hab) hb).le
  have hwa_le : w a ≤ Real.pi / (2 * a) := by
    have h1 := Real.mul_le_sin (div_nonneg ha.le hL.le)
      ((div_le_iff₀ hL).mpr (by linarith [le_trans hab hb]))
    have hden : (2 / Real.pi) * a ≤ L * Real.sin (a / L) := by
      calc
        (2 / Real.pi) * a = L * ((2 / Real.pi) * (a / L)) := by field_simp [hL_ne]
        _ ≤ L * Real.sin (a / L) := mul_le_mul_of_nonneg_left h1 hL.le
    dsimp [w]; rw [show Real.pi / (2 * a) = (2 * a / Real.pi)⁻¹ by rw [inv_div],
      inv_le_inv₀ (mul_sin_div_pos hL ha (le_trans hab hb)) (by positivity)]
    linarith [show 2 * a / Real.pi = (2 / Real.pi) * a by ring]
  have hb_term : |w b * (-Real.cos b)| ≤ w b := by
    rw [abs_mul, abs_neg, abs_of_nonneg hwb_nn]; nlinarith [Real.abs_cos_le_one b]
  have ha_term : |w a * (-Real.cos a)| ≤ w a := by
    rw [abs_mul, abs_neg, abs_of_nonneg hwa_nn]; nlinarith [Real.abs_cos_le_one a]
  rw [hibp]
  have htri1 := abs_sub (w b * (-Real.cos b) - w a * (-Real.cos a))
    (∫ q in a..b, w' q * (-Real.cos q))
  have htri2 := abs_sub (w b * (-Real.cos b)) (w a * (-Real.cos a))
  have hpi_eq : 2 * (Real.pi / (2 * a)) = Real.pi / a := by ring
  linarith

private lemma uniformLogIntegral_eq_rescaled (K : ℕ) :
    -((2 * (K : ℝ) + 1) / 2) *
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - stepFourier K (uniformStepDist K) α) / (2 * Real.pi) =
    -(1 / Real.pi) *
      ∫ q in (0 : ℝ)..((2 * (K : ℝ) + 1) * Real.pi / 2),
        Real.log (1 - uniKer (2 * (K : ℝ) + 1) q) := by
  let L : ℝ := 2 * (K : ℝ) + 1
  have hL : 0 < L := two_mul_natCast_add_one_pos K
  have hL_ne : L ≠ 0 := ne_of_gt hL
  let g : ℝ → ℝ := fun α ↦ Real.log (1 - stepFourier K (uniformStepDist K) α)
  let h : ℝ → ℝ := fun q ↦ Real.log (1 - uniKer L q)
  have hg_left : ∀ α ∈ Set.Ioo (0 : ℝ) Real.pi, g α = h (α * (L / 2)) := fun α hα ↦ by
    have hsin : Real.sin (α / 2) ≠ 0 := ne_of_gt
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos]))
    dsimp [g, h, uniKer]; rw [stepFourier_uniformStepDist K hsin]
    rw [show (2 * (K : ℝ) + 1) * α / 2 = α * (L / 2) by dsimp [L]; ring,
      show (2 * (K : ℝ) + 1) * Real.sin (α / 2) = L * Real.sin (α * (L / 2) / L) by
        dsimp [L]; field_simp [hL_ne]]
  have hg_right : ∀ α ∈ Set.Ioo (0 : ℝ) Real.pi, g (2 * Real.pi - α) = h (α * (L / 2)) := by
    intro α hα
    have hsin_eq : Real.sin ((2 * Real.pi - α) / 2) = Real.sin (α / 2) := by
      rw [show (2 * Real.pi - α) / 2 = Real.pi - α / 2 by ring, Real.sin_pi_sub]
    have hsin : Real.sin ((2 * Real.pi - α) / 2) ≠ 0 := by
      rw [hsin_eq]; exact ne_of_gt
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos]))
    dsimp [g, h, uniKer]; rw [stepFourier_uniformStepDist K hsin, hsin_eq]
    rw [show (2 * (K : ℝ) + 1) * (2 * Real.pi - α) / 2 =
          (Real.pi - α * (L / 2)) + (K : ℝ) * (2 * Real.pi) by dsimp [L]; ring,
      Real.sin_periodic.nat_mul K, Real.sin_pi_sub,
      show (2 * (K : ℝ) + 1) * Real.sin (α / 2) = L * Real.sin (α * (L / 2) / L) by
        dsimp [L]; field_simp [hL_ne]]
  have hint_g1 : IntervalIntegrable g volume 0 Real.pi := by
    rcases eq_or_ne K 0 with rfl | hK0
    · have : g = fun _ ↦ 0 := by ext α; simp [g, stepFourier_def, uniformStepDist_def]
      rw [this]; exact intervalIntegrable_const
    · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
      let c : ℝ := 2 / (L * Real.pi ^ 2)
      have hc : 0 < c := by positivity
      have hdom : IntervalIntegrable
          (fun α : ℝ ↦ 2 * |Real.log (|α|)| + |Real.log c| + Real.log 2) volume 0 Real.pi :=
        (((intervalIntegrable_abs_log_abs_Ioc Real.pi_pos.le).const_mul 2).add
          intervalIntegrable_const).add intervalIntegrable_const
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hdom ⊢
      refine hdom.mono' (Measurable.aestronglyMeasurable (by
        simp only [g, stepFourier_def]; fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      have hsum1 : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (1 / L) = 1 := by
        have hcard : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; dsimp [L]; push_cast; field_simp [hL_ne]
      have hsub_eq : 1 - stepFourier K (uniformStepDist K) α =
          ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (1 / L) * (1 - Real.cos ((k : ℝ) * α)) := by
        conv_lhs => rw [← hsum1, stepFourier_def]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [uniformStepDist_of_abs_le ((mem_Icc_neg_self_iff_abs_le K k).mp hk)]; ring
      have hterm_ge : (1 / L) * (2 * Real.sin (α / 2) ^ 2) ≤
          1 - stepFourier K (uniformStepDist K) α := by
        have hcos_id : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
          have := Real.sin_sq_add_cos_sq (α / 2); have h2 := Real.cos_two_mul (α / 2)
          rw [show 2 * (α / 2) = α by ring] at h2; linarith
        rw [← hcos_id, hsub_eq]
        simpa using Finset.single_le_sum
          (f := fun k : ℤ ↦ (1 / L) * (1 - Real.cos ((k : ℝ) * α)))
          (fun k _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (1 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K)
      have hsin_lb : α / Real.pi ≤ Real.sin (α / 2) := by
        have := Real.mul_le_sin (div_nonneg hα.1.le zero_le_two)
          (div_le_div_of_nonneg_right hα.2 zero_le_two)
        linarith [show (2 / Real.pi) * (α / 2) = α / Real.pi by ring]
      have hlow : c * α ^ 2 ≤ 1 - stepFourier K (uniformStepDist K) α := by
        have hsq : (α / Real.pi) ^ 2 ≤ Real.sin (α / 2) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hα.1.le Real.pi_pos.le) hsin_lb 2
        have hmul_le : (1 / L) * (2 * (α / Real.pi) ^ 2) ≤ (1 / L) * (2 * Real.sin (α / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hceq : c * α ^ 2 = (1 / L) * (2 * (α / Real.pi) ^ 2) := by
          dsimp [c]; field_simp [hL_ne, Real.pi_ne_zero]
        linarith
      have hup : 1 - stepFourier K (uniformStepDist K) α ≤ 2 := by
        have : -1 ≤ stepFourier K (uniformStepDist K) α := by
          rw [← hsum1, stepFourier_def, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [uniformStepDist_of_abs_le ((mem_Icc_neg_self_iff_abs_le K k).mp hk)]
          have hcos := Real.neg_one_le_cos ((k : ℝ) * α)
          have h1L : (0 : ℝ) ≤ 1 / L := by positivity
          nlinarith
        linarith
      have hca_pos : 0 < c * α ^ 2 := mul_pos hc (sq_pos_of_ne_zero (ne_of_gt hα.1))
      have hlog_ge := Real.log_le_log hca_pos hlow
      rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hα.1))),
        ← sq_abs, Real.log_pow] at hlog_ge; push_cast at hlog_ge
      have hlog_le := Real.log_le_log (lt_of_lt_of_le hca_pos hlow) hup
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log |α|)],
        by linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log |α|)]⟩
  have hae_pi : ∀ᵐ α ∂volume, α ≠ Real.pi :=
    compl_mem_ae_iff.mpr (Real.volume_singleton (a := Real.pi))
  have hint_g2 : IntervalIntegrable g volume Real.pi (2 * Real.pi) := by
    have h1 : IntervalIntegrable (fun α ↦ g (2 * Real.pi - α)) volume 0 Real.pi := by
      refine hint_g1.congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_pi, ae_restrict_mem measurableSet_uIoc] with α hne hmem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
      have hα : α ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      rw [hg_left α hα, hg_right α hα]
    have h2 := h1.comp_sub_left (c := 2 * Real.pi)
    simp only [sub_sub_cancel, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h2
    exact h2.symm
  have hint_eq : ∫ α in Real.pi..(2 * Real.pi), g α = ∫ α in (0 : ℝ)..Real.pi, g α := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) g (2 * Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h1
    rw [← h1]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_pi] with α hne hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    have hα : α ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hg_right α hα, hg_left α hα]
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2
  have hcomp : (L / 2) * ∫ α in (0 : ℝ)..Real.pi, g α =
      ∫ q in (0 : ℝ)..(L * Real.pi / 2), h q := by
    have hcongr : ∫ α in (0 : ℝ)..Real.pi, g α = ∫ α in (0 : ℝ)..Real.pi, h (α * (L / 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_pi] with α hne hmem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
      exact hg_left α ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    have hmul := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := Real.pi)
      (c := L / 2) (f := h)
    simp only [zero_mul, show Real.pi * (L / 2) = L * Real.pi / 2 by ring] at hmul
    rw [hcongr, hmul]
  rw [intervalIntegral.integral_div]
  change -(L / 2) * ((∫ α in (0 : ℝ)..(2 * Real.pi), g α) / (2 * Real.pi)) =
    -(1 / Real.pi) * ∫ q in (0 : ℝ)..(L * Real.pi / 2), h q
  rw [← hadj, hint_eq, ← two_mul]
  have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
  calc
    -(L / 2) * ((2 * ∫ x in (0 : ℝ)..Real.pi, g x) / (2 * Real.pi))
      = -(1 / Real.pi) * ((L / 2) * ∫ x in (0 : ℝ)..Real.pi, g x) := by field_simp [hpi_ne]
    _ = -(1 / Real.pi) * ∫ q in (0 : ℝ)..(L * Real.pi / 2), h q := by rw [hcomp]

private lemma tendsto_uniKer_atTop {L : ℕ → ℝ} (hL_tend : Tendsto L atTop atTop) {q : ℝ}
    (hq : 0 < q) : Tendsto (fun K : ℕ ↦ uniKer (L K) q) atTop (nhds (Real.sinc q)) := by
  have hsinc : Tendsto (fun K : ℕ ↦ Real.sinc (q / L K)) atTop (nhds 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_sinc.tendsto 0).comp ((tendsto_const_nhds (x := q)).div_atTop hL_tend)
  have hden : Tendsto (fun K : ℕ ↦ L K * Real.sin (q / L K)) atTop (nhds q) := by
    have hq1 : Tendsto (fun K : ℕ ↦ q * Real.sinc (q / L K)) atTop (nhds q) := by
      simpa using (tendsto_const_nhds (x := q)).mul hsinc
    refine hq1.congr' ?_
    filter_upwards [hL_tend.eventually_ge_atTop 1] with K hLK
    have hne : q / L K ≠ 0 := div_ne_zero (ne_of_gt hq) (by linarith)
    rw [Real.sinc_of_ne_zero hne]; field_simp [hne, show L K ≠ 0 by linarith]
  have hdiv2 : Tendsto (fun K : ℕ ↦ Real.sin q / (L K * Real.sin (q / L K))) atTop
      (nhds (Real.sin q / q)) := tendsto_const_nhds.div hden (ne_of_gt hq)
  rwa [← Real.sinc_of_ne_zero (ne_of_gt hq)] at hdiv2

private lemma tendsto_uniKer_sub_sinc_Ioc_four {L : ℕ → ℝ} (hL_tend : Tendsto L atTop atTop)
    (hL9 : ∀ᶠ K : ℕ in atTop, 9 ≤ L K) :
    Tendsto (fun K : ℕ ↦
      ∫ q in (0 : ℝ)..4, (Real.log (1 - uniKer (L K) q) - Real.log (1 - Real.sinc q)))
      atTop (nhds 0) := by
  have hbound_int : IntegrableOn
      (fun q : ℝ ↦ 4 * |Real.log (|q|)| + Real.log 1600 + Real.log 3 + Real.log 12 + Real.log 100)
      (Set.Ioc 0 4) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (((((intervalIntegrable_abs_log_abs_Ioc (by norm_num)).const_mul 4).add
      intervalIntegrable_const).add intervalIntegrable_const).add
      intervalIntegrable_const).add intervalIntegrable_const
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℕ)) (μ := volume.restrict (Set.Ioc (0 : ℝ) 4))
    (F := fun K q ↦ Real.log (1 - uniKer (L K) q) - Real.log (1 - Real.sinc q))
    (f := fun _ ↦ (0 : ℝ))
    (fun q ↦ 4 * |Real.log (|q|)| + Real.log 1600 + Real.log 3 + Real.log 12 + Real.log 100)
    (Filter.Eventually.of_forall fun K ↦
      Measurable.aestronglyMeasurable (by dsimp [uniKer]; fun_prop)) ?_ hbound_int ?_
  · simpa [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)] using hdct
  · filter_upwards [hL9] with K hLK
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hb_k := abs_log_one_sub_uniKer_le_of_Ioc_four hLK hq.1 hq.2
    have hb_s := abs_log_one_sub_sinc_le (ne_of_gt hq.1)
    rw [Real.norm_eq_abs]
    linarith [abs_sub (Real.log (1 - uniKer (L K) q)) (Real.log (1 - Real.sinc q))]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hpos_s : 0 < 1 - Real.sinc q := one_sub_sinc_pos_of_ne_zero (ne_of_gt hq.1)
    have h1 : Tendsto (fun K ↦ Real.log (1 - uniKer (L K) q)) atTop
        (nhds (Real.log (1 - Real.sinc q))) :=
      (Real.continuousAt_log (ne_of_gt hpos_s)).tendsto.comp
        (tendsto_const_nhds.sub (tendsto_uniKer_atTop hL_tend hq.1))
    simpa using h1.sub (tendsto_const_nhds (x := Real.log (1 - Real.sinc q)))

private lemma tendsto_uniKer_rem_Ioc {L T : ℕ → ℝ} (hL_tend : Tendsto L atTop atTop)
    (hT_tend : Tendsto T atTop atTop) (hL9 : ∀ᶠ K : ℕ in atTop, 9 ≤ L K)
    (h4T : ∀ᶠ K : ℕ in atTop, 4 < T K ∧ T K ≤ L K * Real.pi / 2) :
    Tendsto (fun K : ℕ ↦
      ∫ q in (4 : ℝ)..(T K),
        ((Real.log (1 - uniKer (L K) q) + uniKer (L K) q) -
          (Real.log (1 - Real.sinc q) + Real.sinc q))) atTop (nhds 0) := by
  have hrem_ioi4 :
      IntegrableOn (fun q : ℝ ↦ Real.log (1 - Real.sinc q) + Real.sinc q) (Set.Ioi 4) :=
    (integrableOn_omegaCont_rem.mono_set
      (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 4))).neg.congr_fun
      (fun q _ ↦ by dsimp; ring) measurableSet_Ioi
  have h2 : Tendsto (fun K : ℕ ↦ ∫ q in (4 : ℝ)..(T K), (Real.log (1 - Real.sinc q) + Real.sinc q))
      atTop (nhds (∫ q in Set.Ioi (4 : ℝ), (Real.log (1 - Real.sinc q) + Real.sinc q))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 4 hrem_ioi4 hT_tend
  have hbound : IntegrableOn (fun q : ℝ ↦ (8 : ℝ) * q ^ (-2 : ℝ)) (Set.Ioi 4) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 8
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℕ)) (μ := volume.restrict (Set.Ioi (4 : ℝ)))
    (F := fun K ↦ (Set.Ioc 4 (T K)).indicator
      (fun q ↦ Real.log (1 - uniKer (L K) q) + uniKer (L K) q))
    (f := fun q ↦ Real.log (1 - Real.sinc q) + Real.sinc q)
    (fun q ↦ (8 : ℝ) * q ^ (-2 : ℝ))
    (Filter.Eventually.of_forall fun K ↦
      (Measurable.aestronglyMeasurable (by dsimp [uniKer]; fun_prop)).indicator measurableSet_Ioc)
    ?_ hbound ?_
  · have h1 : Tendsto (fun K : ℕ ↦
        ∫ q in (4 : ℝ)..(T K), (Real.log (1 - uniKer (L K) q) + uniKer (L K) q)) atTop
        (nhds (∫ q in Set.Ioi (4 : ℝ), (Real.log (1 - Real.sinc q) + Real.sinc q))) := by
      refine hdct.congr' ?_
      filter_upwards [h4T] with K hK
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self),
        intervalIntegral.integral_of_le hK.1.le]
    have hsub0 : Tendsto (fun K : ℕ ↦
        (∫ q in (4 : ℝ)..(T K), (Real.log (1 - uniKer (L K) q) + uniKer (L K) q)) -
          ∫ q in (4 : ℝ)..(T K), (Real.log (1 - Real.sinc q) + Real.sinc q))
        atTop (nhds 0) := by simpa using h1.sub h2
    refine hsub0.congr' ?_
    filter_upwards [hL9, h4T] with K hLK hK
    have hint_a : IntervalIntegrable (fun q ↦ Real.log (1 - uniKer (L K) q) + uniKer (L K) q)
        volume 4 (T K) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK.1.le]
      refine (hbound.mono_set Set.Ioc_subset_Ioi_self).mono'
        (Measurable.aestronglyMeasurable (by dsimp [uniKer]; fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      rw [Real.norm_eq_abs]
      exact abs_log_one_sub_uniKer_add_le (by linarith) hq.1 (le_trans hq.2 hK.2)
    have hint_b : IntervalIntegrable (fun q ↦ Real.log (1 - Real.sinc q) + Real.sinc q)
        volume 4 (T K) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hK.1.le).mpr
        (hrem_ioi4.mono_set Set.Ioc_subset_Ioi_self)
    exact (intervalIntegral.integral_sub hint_a hint_b).symm
  · filter_upwards [hL9, h4T] with K hLK hK
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq4 : 4 < q := hq
    by_cases hmem : q ∈ Set.Ioc 4 (T K)
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs]
      exact abs_log_one_sub_uniKer_add_le (by linarith) hq4 (le_trans hmem.2 hK.2)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq4 : 4 < q := hq
    have hpos_s : 0 < 1 - Real.sinc q := one_sub_sinc_pos_of_ne_zero (ne_of_gt (by linarith))
    have htend_q : Tendsto (fun K ↦ Real.log (1 - uniKer (L K) q) + uniKer (L K) q) atTop
        (nhds (Real.log (1 - Real.sinc q) + Real.sinc q)) :=
      ((Real.continuousAt_log (ne_of_gt hpos_s)).tendsto.comp
        (tendsto_const_nhds.sub (tendsto_uniKer_atTop hL_tend (by linarith)))).add
        (tendsto_uniKer_atTop hL_tend (by linarith))
    refine htend_q.congr' ?_
    filter_upwards [hT_tend.eventually_ge_atTop q] with K hqT
    rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hq4, hqT⟩)]

private lemma tendsto_uniKer_osc_Ioc {L T : ℕ → ℝ} (hL_tend : Tendsto L atTop atTop)
    (hT_tend : Tendsto T atTop atTop) (hL9 : ∀ᶠ K : ℕ in atTop, 9 ≤ L K)
    (hTM : ∀ᶠ K : ℕ in atTop, Real.sqrt (L K) + 4 < T K ∧ T K ≤ L K * Real.pi / 2) :
    Tendsto (fun K : ℕ ↦
      ∫ q in (4 : ℝ)..(T K), (uniKer (L K) q - Real.sinc q)) atTop (nhds 0) := by
  let M : ℕ → ℝ := fun K ↦ Real.sqrt (L K) + 4
  have hM_tend : Tendsto M atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL_tend |>.congr
      (fun K ↦ (Real.sqrt_eq_rpow (L K)).symm)).atTop_add tendsto_const_nhds
  have hMT : ∀ᶠ K : ℕ in atTop, 4 < M K ∧ M K < T K ∧ T K ≤ L K * Real.pi / 2 := by
    filter_upwards [hL9, hTM] with K hLK hK
    have hsp : 0 < Real.sqrt (L K) := Real.sqrt_pos.mpr (by linarith)
    exact ⟨by dsimp [M]; linarith, hK.1, hK.2⟩
  have hmid_tend : Tendsto (fun K : ℕ ↦ ∫ q in (4 : ℝ)..(M K), (uniKer (L K) q - Real.sinc q))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun K : ℕ ↦ M K ^ 2 / (3 * L K ^ 2)) ?_ ?_
    · filter_upwards [hL9, hMT] with K hLK hK
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 4) (b := M K)
        (f := fun q ↦ uniKer (L K) q - Real.sinc q) (C := M K / (3 * L K ^ 2)) fun q hq ↦ by
        rw [Set.uIoc_of_le hK.1.le] at hq; rw [Real.norm_eq_abs]
        exact le_trans (abs_uniKer_sub_sinc_le (by linarith) (by linarith [hq.1])
          (le_trans hq.2 (le_trans hK.2.1.le hK.2.2)))
          (div_le_div_of_nonneg_right hq.2 (by positivity))
      rw [abs_of_pos (sub_pos.mpr hK.1)] at h1
      have h2 : M K / (3 * L K ^ 2) * (M K - 4) ≤ M K ^ 2 / (3 * L K ^ 2) := by
        have := mul_le_mul_of_nonneg_left (show M K - 4 ≤ M K by linarith)
          (show (0 : ℝ) ≤ M K / (3 * L K ^ 2) by positivity)
        linarith [show M K / (3 * L K ^ 2) * M K = M K ^ 2 / (3 * L K ^ 2) by ring]
      linarith
    · have hratio : Tendsto (fun K : ℕ ↦ M K / L K) atTop (nhds 0) := by
        have h1 : Tendsto (fun K : ℕ ↦ Real.sqrt (L K) / L K + 4 / L K) atTop (nhds 0) := by
          have hsq_tend : Tendsto (fun K : ℕ ↦ Real.sqrt (L K) / L K) atTop (nhds 0) := by
            have hinv : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
              tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
            refine (hinv.comp hL_tend).congr' ?_
            filter_upwards [hL9] with K hLK
            have hpos : 0 < L K := by linarith
            rw [Function.comp_apply, Real.sqrt_eq_rpow,
              show (L K) ^ (1 / 2 : ℝ) / L K = (L K) ^ (1 / 2 : ℝ) * (L K) ^ (-1 : ℝ) by
                rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hpos]; norm_num
          simpa using hsq_tend.add (tendsto_const_nhds.div_atTop hL_tend)
        refine h1.congr fun K ↦ ?_; dsimp [M]; ring
      have hsq : Tendsto (fun K : ℕ ↦ (1 / 3 : ℝ) * (M K / L K * (M K / L K))) atTop (nhds 0) := by
        simpa using (hratio.mul hratio).const_mul (1 / 3 : ℝ)
      exact hsq.congr fun K ↦ by ring
  have htail_ker : Tendsto (fun K : ℕ ↦ ∫ q in (M K)..(T K), uniKer (L K) q) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := Real.pi)).div_atTop hM_tend)
    filter_upwards [hL9, hMT] with K hLK hK
    rw [Real.norm_eq_abs]
    exact abs_integral_uniKer_le (by linarith) (by linarith [hK.1]) hK.2.1.le hK.2.2
  have htail_sinc : Tendsto (fun K : ℕ ↦ ∫ q in (M K)..(T K), Real.sinc q) atTop (nhds 0) := by
    have hdiff_s : Tendsto (fun K : ℕ ↦
        (∫ q in (0 : ℝ)..(T K), Real.sinc q) - ∫ q in (0 : ℝ)..(M K), Real.sinc q)
        atTop (nhds 0) := by
      simpa using (TauCeti.Contour.tendsto_integral_sinc_atTop.comp hT_tend).sub
        (TauCeti.Contour.tendsto_integral_sinc_atTop.comp hM_tend)
    refine hdiff_s.congr' ?_
    filter_upwards [hMT] with K _
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) Real.continuous_sinc 0 (M K))
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) Real.continuous_sinc (M K) (T K))
    linarith
  simpa using (hmid_tend.add (htail_ker.sub htail_sinc)).congr' (by
    filter_upwards [hL9, hMT] with K hLK hK
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_uniKer (by linarith) (by norm_num) hK.1.le
        (le_trans hK.2.1.le hK.2.2)).sub
        (Continuous.intervalIntegrable Real.continuous_sinc 4 (M K)))
      ((intervalIntegrable_uniKer (by linarith) (by linarith [hK.1]) hK.2.1.le hK.2.2).sub
        (Continuous.intervalIntegrable Real.continuous_sinc (M K) (T K)))
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_uniKer (by linarith) (by linarith [hK.1]) hK.2.1.le hK.2.2)
      (Continuous.intervalIntegrable Real.continuous_sinc (M K) (T K))
    rw [← hadj, hsub])

/-- Large-`K` asymptotic limit of the logarithmic integral for the enhancement factor. -/
theorem uniformLogIntegral_tendsto :
    Tendsto
      (fun K : ℕ ↦
        -((2 * (K : ℝ) + 1) / 2) *
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.log (1 - stepFourier K (uniformStepDist K) α) / (2 * Real.pi))
      atTop (nhds omegaCont) := by
  let L : ℕ → ℝ := fun K ↦ 2 * (K : ℝ) + 1
  let T : ℕ → ℝ := fun K ↦ L K * Real.pi / 2
  have hL_tend : Tendsto L atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  have hT_tend : Tendsto T atTop atTop := by
    simpa [T, mul_div_assoc] using hL_tend.atTop_mul_const (by positivity : 0 < Real.pi / 2)
  have hL9 : ∀ᶠ K : ℕ in atTop, 9 ≤ L K := by
    filter_upwards [eventually_ge_atTop 4] with K hK
    dsimp [L]; exact_mod_cast (by omega : 9 ≤ 2 * K + 1)
  have hTM : ∀ᶠ K : ℕ in atTop, Real.sqrt (L K) + 4 < T K ∧ T K ≤ L K * Real.pi / 2 := by
    filter_upwards [hL9] with K hLK
    have hsq : Real.sqrt (L K) ≤ L K := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact ⟨by dsimp [T]; nlinarith [Real.pi_gt_three], le_rfl⟩
  have h4T : ∀ᶠ K : ℕ in atTop, 4 < T K ∧ T K ≤ L K * Real.pi / 2 := by
    filter_upwards [hL9, hTM] with K hLK hK
    have hsp : 0 < Real.sqrt (L K) := Real.sqrt_pos.mpr (by linarith)
    exact ⟨by linarith [hK.1], hK.2⟩
  let S : ℕ → ℝ := fun K ↦
    (∫ q in (0 : ℝ)..4, (Real.log (1 - uniKer (L K) q) - Real.log (1 - Real.sinc q))) +
    ((∫ q in (4 : ℝ)..(T K),
        ((Real.log (1 - uniKer (L K) q) + uniKer (L K) q) -
          (Real.log (1 - Real.sinc q) + Real.sinc q))) -
      (∫ q in (4 : ℝ)..(T K), (uniKer (L K) q - Real.sinc q)))
  have hS : Tendsto S atTop (nhds 0) := by
    simpa [S] using (tendsto_uniKer_sub_sinc_Ioc_four hL_tend hL9).add
      ((tendsto_uniKer_rem_Ioc hL_tend hT_tend hL9 h4T).sub
        (tendsto_uniKer_osc_Ioc hL_tend hT_tend hL9 hTM))
  have hdiff_tend : Tendsto (fun K : ℕ ↦
      -(1 / Real.pi) *
        (∫ q in (0 : ℝ)..(T K), (Real.log (1 - uniKer (L K) q) - Real.log (1 - Real.sinc q))))
      atTop (nhds 0) := by
    have hmul : Tendsto (fun K : ℕ ↦ -(1 / Real.pi) * S K) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -(1 / Real.pi))).mul hS
    refine hmul.congr' ?_
    filter_upwards [hL9, h4T] with K hLK hK
    have hint_k := intervalIntegrable_log_one_sub_uniKer hLK
    have hsub := intervalIntegral.integral_sub hint_k (intervalIntegrable_log_one_sub_sinc 0 (T K))
    have hsub04_set : Set.uIcc (0 : ℝ) 4 ⊆ Set.uIcc 0 (T K) := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith [hK.1])]
      exact Set.Icc_subset_Icc_right (by linarith [hK.1])
    have hsub4T_set : Set.uIcc (4 : ℝ) (T K) ⊆ Set.uIcc 0 (T K) := by
      rw [Set.uIcc_of_le (by linarith [hK.1]), Set.uIcc_of_le (by linarith [hK.1])]
      exact Set.Icc_subset_Icc_left (by norm_num)
    have hadj0T := intervalIntegral.integral_add_adjacent_intervals
      ((hint_k.mono_set hsub04_set).sub (intervalIntegrable_log_one_sub_sinc 0 4))
      ((hint_k.mono_set hsub4T_set).sub (intervalIntegrable_log_one_sub_sinc 4 (T K)))
    have hint_ker_4T := intervalIntegrable_uniKer (L := L K) (a := 4) (b := T K)
      (by linarith) (by norm_num) (by linarith [hK.1]) hK.2
    have hlin4T : ∫ q in (4 : ℝ)..(T K),
        ((Real.log (1 - uniKer (L K) q) + uniKer (L K) q) -
          (Real.log (1 - Real.sinc q) + Real.sinc q)) =
        (∫ q in (4 : ℝ)..(T K), (Real.log (1 - uniKer (L K) q) - Real.log (1 - Real.sinc q))) +
          ∫ q in (4 : ℝ)..(T K), (uniKer (L K) q - Real.sinc q) := by
      rw [← intervalIntegral.integral_add
        ((hint_k.mono_set hsub4T_set).sub (intervalIntegrable_log_one_sub_sinc 4 (T K)))
        (hint_ker_4T.sub (Continuous.intervalIntegrable Real.continuous_sinc 4 (T K)))]
      refine intervalIntegral.integral_congr fun q _ ↦ by ring
    dsimp [S]; rw [← hadj0T, hlin4T]; ring
  simpa using ((tendsto_omegaCont_integral.comp hT_tend).add hdiff_tend).congr' (by
    filter_upwards [hL9] with K hLK
    have hres := uniformLogIntegral_eq_rescaled K
    rw [intervalIntegral.integral_div] at hres
    have hsub := intervalIntegral.integral_sub (intervalIntegrable_log_one_sub_uniKer hLK)
      (intervalIntegrable_log_one_sub_sinc 0 (T K))
    simp only [Function.comp_apply]; rw [hsub, ← neg_mul]; linear_combination -hres)

end

end Papers.arxiv_2510_17329
