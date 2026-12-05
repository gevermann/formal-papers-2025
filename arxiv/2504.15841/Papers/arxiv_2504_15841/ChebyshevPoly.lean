module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2504_15841.GaussianDVR
public import Papers.arxiv_2504_15841.JacobiPoly
public import Papers.arxiv_2504_15841.LaguerrePoly

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Chebyshev Orthogonal Polynomials of the First and Second Kinds (Appendix B.II)

This module formalizes the Chebyshev polynomial families (`main.tex:607-631`) of Pliś and Zak
(arXiv:2504.15841), bridged to Mathlib's `Polynomial.Chebyshev` and TauCeti's
`TauCeti.normalizedChebyshevT`: trigonometric identities, three-term recurrences, explicit
binomial sums, Jacobi proportionality formulas and equality disproofs, `L²` orthogonality and
norms, `OrthogonalPolySystem` instances, and DVR / rescaled recurrences (including the `q = 2`
and `γ_q` source-note disproofs and exact repairs).

## Main definitions
* `Papers.arxiv_2504_15841.chebyshevU` and `chebyshevT`: 2nd- and 1st-kind Chebyshev
  polynomials (`Polynomial.Chebyshev.U ℝ`, `Polynomial.Chebyshev.T ℝ`).
* `Papers.arxiv_2504_15841.chebyshevU_orthoPolySystem` and `chebyshevT_orthoPolySystem`:
  concrete `OrthogonalPolySystem` instances.
* `Papers.arxiv_2504_15841.chebyshevUGamma` and `chebyshevTGammaRepaired`: rescaling factors
  for sign-alternating recurrences (`main.tex:616, 629`).

## Main results
* `Papers.arxiv_2504_15841.chebyshevU_trig`, `chebyshevU_explicit_sum`,
  `chebyshevU_proportional_jacobi`, `sourceNote_chebyshevU_ne_jacobi`, `chebyshevU_l2Norm`,
  `chebyshevU_dvr_recurrence`, `chebyshevU_rescaled_recurrence` (`main.tex:607-618`).
* `Papers.arxiv_2504_15841.chebyshevT_trig`, `chebyshevT_explicit_sum`,
  `chebyshevT_proportional_jacobi`, `sourceNote_chebyshevT_ne_jacobi`, `chebyshevT_l2Norm_zero`,
  `chebyshevT_l2Norm_pos`, `sourceNote_chebyshevT_dvr_q2_counterexample`,
  `chebyshevT_dvr_recurrence_two`, `chebyshevT_dvr_recurrence_gt_two`,
  `sourceNote_chebyshevT_gamma_counterexample`, `chebyshevT_rescaled_recurrence_repaired`
  (`main.tex:620-631`).
-/

public section

namespace Papers.arxiv_2504_15841

open MeasureTheory Polynomial Set Filter
open scoped Topology ENNReal

/-! ### Chebyshev polynomials of the second kind (`main.tex:607-618`) -/

/-- Chebyshev polynomial of the second kind `U_n ∈ ℝ[X]` (`Polynomial.Chebyshev.U ℝ n`). -/
noncomputable abbrev chebyshevU (n : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.U ℝ (n : ℤ)

/-- Trigonometric identity `U_n(cos t) = sin((n + 1) t) / sin t` (`main.tex:611`). -/
theorem chebyshevU_trig (n : ℕ) {t : ℝ} (hs : Real.sin t ≠ 0) :
    (chebyshevU n).eval (Real.cos t) = Real.sin (((n + 1 : ℕ) : ℝ) * t) / Real.sin t := by
  have h := Polynomial.Chebyshev.U_real_cos (n := (n : ℤ)) (θ := t)
  simp only [Int.cast_natCast] at h
  rw [eq_div_iff hs]
  simp [Nat.cast_add, Nat.cast_one]

/-- Three-term recurrence for `U_n` (`main.tex:613`): `U_n = 2 X U_{n-1} - U_{n-2}` (`n ≥ 2`). -/
theorem chebyshevU_recurrence {n : ℕ} (hn : 2 ≤ n) :
    chebyshevU n = 2 * X * chebyshevU (n - 1) - chebyshevU (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := Polynomial.Chebyshev.U_add_two (R := ℝ) (m : ℤ)
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  simpa only [chebyshevU, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h

/-- Explicit binomial formula for `U_n` (`main.tex:611`):
`U_n(x) = ∑_{k=0}^{⌊n/2⌋} (-1)^k C(n - k, k) (2 x)^{n - 2k}`. -/
theorem chebyshevU_explicit_sum (n : ℕ) :
    chebyshevU n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℝ) ^ k * ((n - k).choose k : ℝ)) * (2 * X) ^ (n - 2 * k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebyshevU]
    | 1 => simp [chebyshevU]
    | m + 2 =>
      rw [chebyshevU_recurrence (by omega : 2 ≤ m + 2)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hterm1 : 2 * X * ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
            C ((-1 : ℝ) ^ k * (((m + 1) - k).choose k : ℝ)) * (2 * X) ^ ((m + 1) - 2 * k) =
          ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
            C ((-1 : ℝ) ^ k * ((m + 1 - k).choose k : ℝ)) * (2 * X) ^ (m + 2 - 2 * k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk2 : 2 * k ≤ m + 1 := by have := Finset.mem_range.mp hk; omega
        have hexp : m + 2 - 2 * k = (m + 1 - 2 * k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hterm1]
      -- Pad both sums to `range ((m + 2) / 2 + 1)` and shift index in the second sum (`j = k + 1`).
      have hsub1 : ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
            C ((-1 : ℝ) ^ k * ((m + 1 - k).choose k : ℝ)) * (2 * X) ^ (m + 2 - 2 * k) =
          ∑ k ∈ Finset.range ((m + 2) / 2 + 1),
            C ((-1 : ℝ) ^ k * ((m + 1 - k).choose k : ℝ)) * (2 * X) ^ (m + 2 - 2 * k) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        have h1 : k < (m + 2) / 2 + 1 := Finset.mem_range.mp hk
        have h2 : ¬ k < (m + 1) / 2 + 1 := by simpa [Finset.mem_range] using hnot
        have hlt : m + 1 - k < k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      have hsub2 : ∑ k ∈ Finset.range (m / 2 + 1),
            C ((-1 : ℝ) ^ k * ((m - k).choose k : ℝ)) * (2 * X) ^ (m - 2 * k) =
          ∑ k ∈ Finset.range ((m + 2) / 2 + 1),
            if k = 0 then 0 else
              C ((-1 : ℝ) ^ (k - 1) * ((m + 1 - k).choose (k - 1) : ℝ)) *
                (2 * X) ^ (m + 2 - 2 * k) := by
        have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
        conv_rhs => rw [hdiv, Finset.sum_range_succ']
        simp only [ite_true, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ite_false, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : m + 1 - (k + 1) = m - k := by omega
        have h2 : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
        rw [h1, h2]
      rw [hsub1, hsub2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        have hk2 : 2 * (k + 1) ≤ m + 2 := by have := Finset.mem_range.mp hk; omega
        have hpas : (m + 2 - (k + 1)).choose (k + 1) =
            (m + 1 - (k + 1)).choose (k + 1) + (m + 1 - (k + 1)).choose k := by
          have heq : m + 2 - (k + 1) = (m + 1 - (k + 1)) + 1 := by omega
          rw [heq, Nat.choose_succ_succ]
          ring
        have hcast : ((m + 2 - (k + 1)).choose (k + 1) : ℝ) =
            ((m + 1 - (k + 1)).choose (k + 1) : ℝ) + ((m + 1 - (k + 1)).choose k : ℝ) := by
          exact_mod_cast hpas
        have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
        rw [hcast, hpow, ← sub_mul, ← map_sub]
        congr 2
        ring

/-- Integral bridge between the second-kind Chebyshev measure `jacobiMeasure (1/2) (1/2)` and the
cosine integral `∫ θ in 0..π, f (cos θ) * sin² θ`. -/
theorem integral_jacobiHalf_eq_integral_cos (f : ℝ → ℝ) :
    ∫ x, f x ∂(jacobiMeasure (1 / 2) (1 / 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ 2 := by
  rw [integral_jacobiMeasure_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∫ x in (-1 : ℝ)..1, f x * ((1 - x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2)) =
      ∫ x in (-1 : ℝ)..1, (f x * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -1 ∧ x ≠ 1 := by
      have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -1 := by rw [ae_iff]; simp
      have h2 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
      exact h1.and h2
    filter_upwards [hae] with x ⟨hx1, hx2⟩ hxI
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hxI
    have hlt1 : -1 < x := lt_of_le_of_ne (le_of_lt hxI.1) hx1.symm
    have hlt2 : x < 1 := lt_of_le_of_ne hxI.2 hx2
    have hp1 : 0 < 1 - x := sub_pos.mpr hlt2
    have hp2 : 0 < 1 + x := by linarith
    have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hp1.le,
      show (1 - x) * (1 + x) = 1 - x ^ 2 by ring, Real.sqrt_inv]
    have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    field_simp [hs]
    rw [Real.sq_sqrt hsq_pos.le]
  rw [hcongr, ← Polynomial.Chebyshev.integral_measureT,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]

private lemma integral_cos_nat_mul_zero_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then Real.pi else 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ))
          (Real.cos (((k + 1 : ℕ) : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t) ((k + 1 : ℕ) : ℝ) θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul ((k + 1 : ℕ) : ℝ)
      have h2 := (Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const ((k + 1 : ℕ) : ℝ)
      rwa [mul_div_cancel_right₀ _ hk] at h3
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * θ)) volume 0
        Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.sin_nat_mul_pi (k + 1), mul_zero, Real.sin_zero]
    simp

/-- Exact `L²(√(1 - x^2) χ_{(-1,1)})` orthogonality and norm squared of `U_n` (`main.tex:614`):
`∫_{-1}^1 U_m(x) U_n(x) √(1 - x^2) dx = (π / 2) δ_{mn}`. -/
theorem chebyshevU_integral_mul (m n : ℕ) :
    ∫ x, (chebyshevU m).eval x * (chebyshevU n).eval x ∂(jacobiMeasure (1 / 2) (1 / 2)) =
      if m = n then Real.pi / 2 else 0 := by
  rw [integral_jacobiHalf_eq_integral_cos]
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
        (chebyshevU m).eval (Real.cos θ) * (chebyshevU n).eval (Real.cos θ) * Real.sin θ ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ) -
          Real.cos (((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ)) / 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hsin : (chebyshevU m).eval (Real.cos θ) * (chebyshevU n).eval (Real.cos θ) *
          Real.sin θ ^ 2 =
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      have h1' : (chebyshevU m).eval (Real.cos θ) * Real.sin θ =
          Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
        simpa only [chebyshevU, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using
          Polynomial.Chebyshev.U_real_cos (n := (m : ℤ)) (θ := θ)
      have h2' : (chebyshevU n).eval (Real.cos θ) * Real.sin θ =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
        simpa only [chebyshevU, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using
          Polynomial.Chebyshev.U_real_cos (n := (n : ℤ)) (θ := θ)
      calc (chebyshevU m).eval (Real.cos θ) * (chebyshevU n).eval (Real.cos θ) * Real.sin θ ^ 2
          = ((chebyshevU m).eval (Real.cos θ) * Real.sin θ) *
              ((chebyshevU n).eval (Real.cos θ) * Real.sin θ) := by ring
        _ = Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
            rw [h1', h2']
    rw [hsin, Real.cos_sub, Real.cos_add]
    ring
  rw [hcongr]
  have hadd : (fun θ : ℝ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ)) =
      fun θ : ℝ ↦ Real.cos (((m + n + 2 : ℕ) : ℝ) * θ) := by
    ext θ; congr 1; push_cast; ring
  have hsub : (fun θ : ℝ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ)) =
      fun θ : ℝ ↦ Real.cos (((Nat.dist m n : ℕ) : ℝ) * θ) := by
    ext θ
    rcases le_total n m with hnm | hmn
    · have hd : Nat.dist m n = m - n := Nat.dist_eq_sub_of_le_right hnm
      rw [hd, Nat.cast_sub hnm]
      congr 1; push_cast; ring
    · have hd : Nat.dist m n = n - m := Nat.dist_eq_sub_of_le hmn
      rw [hd, Nat.cast_sub hmn, ← Real.cos_neg]
      congr 1; push_cast; ring
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((Nat.dist m n : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((m + n + 2 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hrew : (fun θ : ℝ ↦
        (Real.cos (((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ) -
          Real.cos (((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ)) / 2) =
      fun θ : ℝ ↦
        (Real.cos (((Nat.dist m n : ℕ) : ℝ) * θ) - Real.cos (((m + n + 2 : ℕ) : ℝ) * θ)) / 2 := by
    ext θ
    have h1 := congrFun hsub θ
    have h2 := congrFun hadd θ
    rw [h1, h2]
  rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
    integral_cos_nat_mul_zero_pi, integral_cos_nat_mul_zero_pi]
  have hd0 : Nat.dist m n = 0 ↔ m = n := by
    rcases le_total n m with h | h
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
    · rw [Nat.dist_eq_sub_of_le h]; omega
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false, sub_zero, hd0]
  by_cases hmn : m = n <;> simp [hmn]

/-- `L²` norm of `U_n` (`main.tex:614`): `‖U_n‖_{L²(√(1 - x^2) χ_{(-1,1)})} = √(π / 2)`. -/
theorem chebyshevU_l2Norm (n : ℕ) :
    Real.sqrt (∫ x, (chebyshevU n).eval x ^ 2 ∂(jacobiMeasure (1 / 2) (1 / 2))) =
      Real.sqrt (Real.pi / 2) := by
  have hsq : (fun x : ℝ ↦ (chebyshevU n).eval x ^ 2) =
      fun x : ℝ ↦ (chebyshevU n).eval x * (chebyshevU n).eval x := by ext x; ring
  rw [hsq, chebyshevU_integral_mul n n]
  simp only [ite_true]

/-- `OrthogonalPolySystem` for second-kind Chebyshev polynomials `U_n`. -/
noncomputable def chebyshevU_orthoPolySystem :
    OrthogonalPolySystem (jacobiMeasure (1 / 2) (1 / 2)) where
  poly := chebyshevU
  natDegree_eq n := Polynomial.Chebyshev.natDegree_U_natCast ℝ n
  integrable_poly f :=
    (jacobiPoly_orthoPolySystem (α := 1 / 2) (β := 1 / 2) (by norm_num)
      (by norm_num)).integrable_poly f
  normSq_pos n := by
    rw [chebyshevU_integral_mul n n]
    simp only [ite_true]
    exact half_pos Real.pi_pos
  orthogonal hmn := by
    rw [chebyshevU_integral_mul]
    simp only [hmn, ite_false]

/-- The degree-`n` polynomial of `chebyshevU_orthoPolySystem` is `chebyshevU n`. -/
theorem chebyshevU_orthoPolySystem_poly (n : ℕ) :
    chebyshevU_orthoPolySystem.poly n = chebyshevU n := by rfl

/-- Proportionality between `P_n^{(1/2, 1/2)}` and `U_n`:
`P_n^{(1/2, 1/2)} = (realChoose (n + 1/2) n / (n + 1)) * U_n`. -/
theorem chebyshevU_proportional_jacobi (n : ℕ) :
    jacobiPoly (1 / 2) (1 / 2) n =
      C (realChoose ((n : ℝ) + 1 / 2) n / ((n : ℝ) + 1)) * chebyshevU n := by
  -- Both `jacobiPoly (1/2) (1/2) n` and `chebyshevU n` have degree `n` and are orthogonal to
  -- every polynomial of degree `< n` w.r.t. `jacobiMeasure (1/2) (1/2)`; match at `x = 1`!
  let c : ℝ := realChoose ((n : ℝ) + 1 / 2) n / ((n : ℝ) + 1)
  let r : Polynomial ℝ := jacobiPoly (1 / 2) (1 / 2) n - C c * chebyshevU n
  have hr_deg : r.natDegree ≤ n := by
    refine le_trans (natDegree_sub_le _ _) (max_le (jacobiPoly_natDegree_le _ _ n) ?_)
    refine le_trans natDegree_mul_le ?_
    simp [Polynomial.Chebyshev.natDegree_U_natCast]
  -- Expand `r` in `{U_0, ..., U_n}`: actually `r` is orthogonal to `U_0, ..., U_{n-1}`, so `r` is a
  -- scalar multiple of `U_n`, and `r.eval 1 = 0`, while `U_n(1) = n + 1 ≠ 0`!
  have hr_eval1 : r.eval 1 = 0 := by
    simp only [r, eval_sub, eval_mul, eval_C, jacobiPoly_eval_one, chebyshevU,
      Polynomial.Chebyshev.U_eval_one, Int.cast_natCast]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hn1]
    ring
  have hr_orth : ∀ k < n,
      ∫ x, r.eval x * (chebyshevU k).eval x ∂(jacobiMeasure (1 / 2) (1 / 2)) = 0 := by
    intro k hk
    have hS := jacobiPoly_orthoPolySystem (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
    have h1 : Integrable (fun x ↦ (jacobiPoly (1 / 2) (1 / 2) n).eval x * (chebyshevU k).eval x)
        (jacobiMeasure (1 / 2) (1 / 2)) := by
      simpa only [eval_mul] using hS.integrable_poly (jacobiPoly (1 / 2) (1 / 2) n * chebyshevU k)
    have h2 : Integrable (fun x ↦ c * ((chebyshevU n).eval x * (chebyshevU k).eval x))
        (jacobiMeasure (1 / 2) (1 / 2)) :=
      (by simpa only [eval_mul] using hS.integrable_poly (chebyshevU n * chebyshevU k)
        : Integrable _ _).const_mul c
    have hrew : (fun x ↦ r.eval x * (chebyshevU k).eval x) =
        fun x ↦ (jacobiPoly (1 / 2) (1 / 2) n).eval x * (chebyshevU k).eval x -
          c * ((chebyshevU n).eval x * (chebyshevU k).eval x) := by
      ext x; simp only [r, eval_sub, eval_mul, eval_C]; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul, chebyshevU_integral_mul n k,
      show (if n = k then Real.pi / 2 else 0) = 0 from by simp [show n ≠ k by omega],
      mul_zero, sub_zero]
    rw [integral_jacobiMeasure_eq]
    have hcomm : (fun x ↦ (jacobiPoly (1 / 2) (1 / 2) n).eval x * (chebyshevU k).eval x *
          ((1 - x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2))) =
        fun x ↦ (chebyshevU k).eval x * (jacobiPoly (1 / 2) (1 / 2) n).eval x *
          ((1 - x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2)) := by ext x; ring
    rw [hcomm, integral_poly_mul_jacobiPoly_Ioo (by norm_num) (by norm_num) n (chebyshevU k)]
    have hd : (chebyshevU k).natDegree < n := by
      rw [Polynomial.Chebyshev.natDegree_U_natCast]; exact hk
    rw [iterate_derivative_eq_zero hd]
    simp
  -- Expand `r` in `{U_0, ..., U_n}` by induction on degree!
  have hexp : ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d →
      ∃ a : ℕ → ℝ, q = ∑ k ∈ Finset.range (d + 1), C (a k) * chebyshevU k := by
    intro d
    induction d with
    | zero =>
      intro q hq
      refine ⟨fun _ ↦ q.coeff 0, ?_⟩
      rw [Finset.sum_range_one, chebyshevU, Nat.cast_zero, Polynomial.Chebyshev.U_zero, mul_one]
      exact eq_C_of_natDegree_le_zero hq
    | succ d ih =>
      intro q hq
      let a := q.coeff (d + 1) / (2 : ℝ) ^ (d + 1)
      let q' := q - C a * chebyshevU (d + 1)
      have hq' : q'.natDegree ≤ d := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        simp only [q', coeff_sub, coeff_C_mul]
        by_cases hkeq : k = d + 1
        · subst hkeq
          have hlc : (chebyshevU (d + 1)).coeff (d + 1) = (2 : ℝ) ^ (d + 1) := by
            have hd := Polynomial.Chebyshev.natDegree_U_natCast ℝ (d + 1)
            have hl := Polynomial.Chebyshev.leadingCoeff_U_natCast ℝ (d + 1)
            rw [leadingCoeff, hd] at hl
            exact hl
          rw [hlc]; dsimp only [a]; field_simp [pow_ne_zero (d + 1) (by norm_num : (2 : ℝ) ≠ 0)]
          ring
        · have hgt : d + 1 < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt),
            coeff_eq_zero_of_natDegree_lt
              (by rw [Polynomial.Chebyshev.natDegree_U_natCast]; exact hgt),
            mul_zero, sub_zero]
      obtain ⟨b, hb⟩ := ih q' hq'
      refine ⟨fun k ↦ if k = d + 1 then a else b k, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hsum : ∑ k ∈ Finset.range (d + 1),
            C (if k = d + 1 then a else b k) * chebyshevU k = q' := by
        rw [hb]
        refine Finset.sum_congr rfl fun k hk ↦ by
          have : k ≠ d + 1 := by have := Finset.mem_range.mp hk; omega
          simp [this]
      rw [hsum]; dsimp only [q']; ring
  obtain ⟨a, ha⟩ := hexp n r hr_deg
  have ha_zero : ∀ k < n, a k = 0 := by
    intro k hk
    have ho := hr_orth k hk
    let hS := chebyshevU_orthoPolySystem
    have heval : (fun x ↦ r.eval x * (chebyshevU k).eval x) =
        fun x ↦ ∑ j ∈ Finset.range (n + 1),
          a j * ((chebyshevU j).eval x * (chebyshevU k).eval x) := by
      ext x; rw [ha]; simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heval, integral_finsetSum _ fun j _ ↦
      (by simpa only [eval_mul] using hS.integrable_poly (chebyshevU j * chebyshevU k)
        : Integrable _ _).const_mul (a j)] at ho
    rw [Finset.sum_eq_single k] at ho
    · rw [integral_const_mul, chebyshevU_integral_mul k k] at ho
      simp only [ite_true] at ho
      exact (mul_eq_zero.mp ho).resolve_right (half_pos Real.pi_pos).ne'
    · intro j _ hjk
      rw [integral_const_mul, chebyshevU_integral_mul j k]
      simp only [hjk, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hr_eq : r = C (a n) * chebyshevU n := by
    rw [ha, Finset.sum_range_succ]
    have h0 : ∑ k ∈ Finset.range n, C (a k) * chebyshevU k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [ha_zero k (Finset.mem_range.mp hk), map_zero, zero_mul]
    rw [h0, zero_add]
  have han : a n = 0 := by
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) hr_eq
    rw [hr_eval1, eval_mul, eval_C, chebyshevU, Polynomial.Chebyshev.U_eval_one,
      Int.cast_natCast] at h1
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1.symm).resolve_right hn1
  rw [han, map_zero, zero_mul] at hr_eq
  exact sub_eq_zero.mp hr_eq

/-- Source note disproof (`main.tex:611`): `U_n` is only proportional — not equal — to
`P_n^{(1/2, 1/2)}` for `n ≥ 1`; at `n = 1, x = 1`, `U_1(1) = 2 ≠ 3/2 = P_1^{(1/2, 1/2)}(1)`. -/
theorem sourceNote_chebyshevU_ne_jacobi :
    (chebyshevU 1).eval 1 = 2 ∧
      (jacobiPoly (1 / 2) (1 / 2) 1).eval 1 = 3 / 2 ∧
      chebyshevU 1 ≠ jacobiPoly (1 / 2) (1 / 2) 1 := by
  have hU : (chebyshevU 1).eval 1 = 2 := by
    rw [chebyshevU, Nat.cast_one, Polynomial.Chebyshev.U_eval_one]; norm_num
  have hP : (jacobiPoly (1 / 2) (1 / 2) 1).eval 1 = 3 / 2 := by
    rw [jacobiPoly_eval_one]; norm_num
  refine ⟨hU, hP, fun heq ↦ ?_⟩
  have := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) heq
  rw [hU, hP] at this
  norm_num at this

/-- Second-kind Chebyshev DVR matrix recurrence (`main.tex:615`):
`t_q = 2 x t_{q-1} - t_{q-2}` for `q ≥ 2`. -/
theorem chebyshevU_dvr_recurrence (w x : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let t : ℕ → ℝ := fun k ↦ Real.sqrt (2 / Real.pi) * Real.sqrt w * (chebyshevU k).eval x
    t q = 2 * x * t (q - 1) - t (q - 2) := by
  intro t
  dsimp only [t]
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x) (chebyshevU_recurrence hq)
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
  rw [h]
  ring

/-- Rescaling sign factor `γ_q = (-1)^⌊(q + 1) / 2⌋` for second-kind Chebyshev DVR (`main.tex:616`).
-/
def chebyshevUGamma (q : ℕ) : ℝ := (-1 : ℝ) ^ ((q + 1) / 2)

/-- Rescaled second-kind Chebyshev DVR recurrence (`main.tex:618`):
for `t'_q = γ_q t_q`, `t'_q = (-1)^q * 2 x t'_{q-1} + t'_{q-2}` for all `q ≥ 2`. -/
theorem chebyshevU_rescaled_recurrence (w x : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let t : ℕ → ℝ := fun k ↦ Real.sqrt (2 / Real.pi) * Real.sqrt w * (chebyshevU k).eval x
    let t' : ℕ → ℝ := fun k ↦ chebyshevUGamma k * t k
    t' q = (-1 : ℝ) ^ q * 2 * x * t' (q - 1) + t' (q - 2) := by
  intro t t'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  dsimp only [t', chebyshevUGamma]
  have hrec := chebyshevU_dvr_recurrence w x (show 2 ≤ m + 2 by omega)
  dsimp only at hrec
  rw [hsub1, hsub2] at hrec
  change (-1 : ℝ) ^ ((m + 2 + 1) / 2) *
        (Real.sqrt (2 / Real.pi) * Real.sqrt w * (chebyshevU (m + 2)).eval x) = _
  rw [hrec]
  have hdiv2 : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
  have hsign2 : (-1 : ℝ) ^ ((m + 2 + 1) / 2) = -((-1 : ℝ) ^ ((m + 1) / 2)) := by
    rw [hdiv2, pow_succ]; ring
  have hsign1 : (-1 : ℝ) ^ ((m + 2 + 1) / 2) =
      (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ ((m + 1 + 1) / 2) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 2 + 1) / 2 = k + 1 := by omega
      have h2 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (-1 : ℝ) ^ (k + k + 2) = 1 := by
        rw [show k + k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
      rw [h1, h2, h3, one_mul]
    · have h1 : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by omega
      have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (-1 : ℝ) ^ (2 * k + 1 + 2) = -1 := by
        rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [h1, h2, h3, pow_succ]; ring
  calc (-1 : ℝ) ^ ((m + 2 + 1) / 2) * (2 * x * t (m + 1) - t m)
      = (-1 : ℝ) ^ ((m + 2 + 1) / 2) * 2 * x * t (m + 1) -
          (-1 : ℝ) ^ ((m + 2 + 1) / 2) * t m := by ring
    _ = (-1 : ℝ) ^ (m + 2) * 2 * x * ((-1 : ℝ) ^ ((m + 1 + 1) / 2) * t (m + 1)) +
          (-1 : ℝ) ^ ((m + 1) / 2) * t m := by
        conv_lhs => arg 1; rw [hsign1]
        rw [hsign2]
        ring

/-! ### Chebyshev polynomials of the first kind (`main.tex:620-631`) -/

/-- Chebyshev polynomial of the first kind `T_n ∈ ℝ[X]` (`Polynomial.Chebyshev.T ℝ n`). -/
noncomputable abbrev chebyshevT (n : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.T ℝ (n : ℤ)

/-- `T_0 = 1`. -/
theorem chebyshevT_zero : chebyshevT 0 = 1 := by
  rw [chebyshevT, Nat.cast_zero, Polynomial.Chebyshev.T_zero]

/-- Degree of `chebyshevT n`: `natDegree (T_n) = n`. -/
theorem chebyshevT_natDegree (n : ℕ) : (chebyshevT n).natDegree = n := by
  rw [chebyshevT, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]

/-- Leading coefficient of `chebyshevT (n + 1)`: `leadingCoeff (T_{n+1}) = 2^n`. -/
theorem chebyshevT_leadingCoeff (n : ℕ) : (chebyshevT (n + 1)).leadingCoeff = (2 : ℝ) ^ n := by
  rw [chebyshevT, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel]

/-- Parity symmetry `T_n(-x) = (-1)^n T_n(x)`. -/
theorem chebyshevT_eval_neg (n : ℕ) (x : ℝ) :
    (chebyshevT n).eval (-x) = (-1 : ℝ) ^ n * (chebyshevT n).eval x := by
  rw [chebyshevT, Polynomial.Chebyshev.T_eval_neg]
  congr 1
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih, pow_succ]
    ring

/-- Integral of `T_m` against `Polynomial.Chebyshev.measureT`: `π` if `m = 0`, else `0`. -/
theorem integral_chebyshevT_measureT (m : ℕ) :
    ∫ x, (chebyshevT m).eval x ∂Polynomial.Chebyshev.measureT =
      if m = 0 then Real.pi else 0 := by
  cases m with
  | zero =>
    rw [chebyshevT, Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_measureT_zero]
    simp only [ite_true]
  | succ k =>
    rw [chebyshevT,
      Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by positivity)]
    simp only [Nat.succ_ne_zero, ite_false]

/-- Trigonometric identity `T_n(cos t) = cos(n t)` (`main.tex:624`). -/
theorem chebyshevT_trig (n : ℕ) (t : ℝ) :
    (chebyshevT n).eval (Real.cos t) = Real.cos ((n : ℝ) * t) := by
  simpa only [chebyshevT, Int.cast_natCast] using
    Polynomial.Chebyshev.T_real_cos (n := (n : ℤ)) (θ := t)

/-- Three-term recurrence for `T_n` (`main.tex:626`): `T_n = 2 X T_{n-1} - T_{n-2}` (`n ≥ 2`). -/
theorem chebyshevT_recurrence {n : ℕ} (hn : 2 ≤ n) :
    chebyshevT n = 2 * X * chebyshevT (n - 1) - chebyshevT (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := Polynomial.Chebyshev.T_add_two (R := ℝ) (m : ℤ)
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  simpa only [chebyshevT, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h

/-- Explicit binomial formula for `T_n` (`main.tex:624`):
`T_n(x) = ∑_{k=0}^{⌊n/2⌋} C(n, 2k) (x^2 - 1)^k x^{n - 2k}`. -/
theorem chebyshevT_explicit_sum (n : ℕ) :
    chebyshevT n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (n.choose (2 * k) : ℝ) * (X ^ 2 - 1) ^ k * X ^ (n - 2 * k) := by
  -- Evaluate both polynomials at `x = cos θ` for all `θ ∈ [0, π]` (infinite set!) using de Moivre!
  let Q : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n / 2 + 1),
      C (n.choose (2 * k) : ℝ) * (X ^ 2 - 1) ^ k * X ^ (n - 2 * k)
  suffices hsub : chebyshevT n - Q = 0 from sub_eq_zero.mp hsub
  by_contra hne
  have hinf : (Ioo (0 : ℝ) Real.pi).Infinite := Set.Ioo_infinite Real.pi_pos
  have hcos_inj : Set.InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    (Real.strictAntiOn_cos.mono Ioo_subset_Icc_self).injOn
  have himg_inf : (Real.cos '' Ioo (0 : ℝ) Real.pi).Infinite := hinf.image hcos_inj
  have hsub_roots : Real.cos '' Ioo (0 : ℝ) Real.pi ⊆
      ((chebyshevT n - Q).roots.toFinset : Set ℝ) := by
    rintro _ ⟨θ, _, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub]
    rw [chebyshevT_trig]
    -- Compute `Re((cos θ + I * sin θ)^n) = cos(n θ)` via binomial expansion.
    have hdm : ((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) ^ n).re =
        Real.cos ((n : ℝ) * θ) := by
      rw [Complex.cos_add_sin_mul_I_pow]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.cos_ofReal_re]
      have hre : (Complex.sin ↑((n : ℝ) * θ)).im = 0 := Complex.sin_ofReal_im _
      linarith
    have hpow : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) ^ n =
        ∑ j ∈ Finset.range (n + 1),
          ((Complex.sin (θ : ℂ) * Complex.I) ^ j * Complex.cos (θ : ℂ) ^ (n - j)) *
            (n.choose j : ℂ) := by
      rw [add_comm, add_pow]
    have hre_sum : ((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) ^ n).re =
        ∑ j ∈ Finset.range (n + 1),
          if Even j then
            (n.choose j : ℝ) * (Real.cos θ ^ 2 - 1) ^ (j / 2) * Real.cos θ ^ (n - j)
          else 0 := by
      rw [hpow, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, ← Complex.ofReal_natCast]
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : Even (k + k) := ⟨k, rfl⟩
        have hdiv : (k + k) / 2 = k := by omega
        simp only [hev, ite_true, hdiv]
        have hIk : Complex.I ^ (k + k) = ((-1 : ℝ) ^ k : ℂ) := by
          rw [show k + k = 2 * k by omega, pow_mul, Complex.I_sq]
          norm_cast
        rw [hIk]
        have hreal : (↑(Real.sin θ ^ (k + k)) * ((-1 : ℝ) ^ k : ℂ) *
              ↑(Real.cos θ ^ (n - (k + k))) * ((n.choose (k + k) : ℝ) : ℂ)) =
            ((Real.sin θ ^ (k + k) * (-1 : ℝ) ^ k * Real.cos θ ^ (n - (k + k)) *
              (n.choose (k + k) : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hreal, Complex.ofReal_re]
        have hsin2 : Real.sin θ ^ (k + k) * (-1 : ℝ) ^ k = (Real.cos θ ^ 2 - 1) ^ k := by
          rw [show k + k = 2 * k by omega, pow_mul, ← mul_pow]
          congr 1
          linarith [Real.sin_sq_add_cos_sq θ]
        calc Real.sin θ ^ (k + k) * (-1 : ℝ) ^ k * Real.cos θ ^ (n - (k + k)) *
              (n.choose (k + k) : ℝ)
            = (n.choose (k + k) : ℝ) * (Real.sin θ ^ (k + k) * (-1 : ℝ) ^ k) *
                Real.cos θ ^ (n - (k + k)) := by ring
          _ = (n.choose (k + k) : ℝ) * (Real.cos θ ^ 2 - 1) ^ k *
                Real.cos θ ^ (n - (k + k)) := by rw [hsin2]
      · have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        simp only [hnev, ite_false]
        have hIk : Complex.I ^ (2 * k + 1) = ((-1 : ℝ) ^ k : ℂ) * Complex.I := by
          rw [pow_succ, pow_mul, Complex.I_sq]; norm_cast
        rw [hIk]
        have him : (↑(Real.sin θ ^ (2 * k + 1)) * (((-1 : ℝ) ^ k : ℂ) * Complex.I) *
              ↑(Real.cos θ ^ (n - (2 * k + 1))) * ((n.choose (2 * k + 1) : ℝ) : ℂ)) =
            ((Real.sin θ ^ (2 * k + 1) * (-1 : ℝ) ^ k * Real.cos θ ^ (n - (2 * k + 1)) *
              (n.choose (2 * k + 1) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [him, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    have hre_Q : ∑ j ∈ Finset.range (n + 1),
          (if Even j then
            (n.choose j : ℝ) * (Real.cos θ ^ 2 - 1) ^ (j / 2) * Real.cos θ ^ (n - j)
          else 0) = Q.eval (Real.cos θ) := by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij' (fun k ↦ 2 * k) (fun j ↦ j / 2) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨by omega, even_two_mul k⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
      · intro k _; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rcases hj.2 with ⟨m, rfl⟩
        omega
      · intro k _; simp
    rw [← hdm, hre_sum, hre_Q, sub_self]
  exact himg_inf ((Finset.finite_toSet _).subset hsub_roots)

/-- `L²(measureT)` norm of `T_0` (`main.tex:627`): `‖T_0‖_{L²(μ)} = √π`. -/
theorem chebyshevT_l2Norm_zero :
    Real.sqrt (∫ x, (chebyshevT 0).eval x ^ 2 ∂Polynomial.Chebyshev.measureT) =
      Real.sqrt Real.pi := by
  have hsq : (fun x : ℝ ↦ (chebyshevT 0).eval x ^ 2) =
      fun x : ℝ ↦ (chebyshevT 0).eval x * (chebyshevT 0).eval x := by ext x; ring
  rw [hsq, chebyshevT, Nat.cast_zero,
    Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]

/-- `L²(measureT)` norm of `T_n` for `n > 0` (`main.tex:627`): `‖T_n‖_{L²(μ)} = √(π / 2)`. -/
theorem chebyshevT_l2Norm_pos {n : ℕ} (hn : 0 < n) :
    Real.sqrt (∫ x, (chebyshevT n).eval x ^ 2 ∂Polynomial.Chebyshev.measureT) =
      Real.sqrt (Real.pi / 2) := by
  have hsq : (fun x : ℝ ↦ (chebyshevT n).eval x ^ 2) =
      fun x : ℝ ↦ (chebyshevT n).eval x * (chebyshevT n).eval x := by ext x; ring
  rw [hsq, chebyshevT,
    Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hn.ne']

/-- `OrthogonalPolySystem` for first-kind Chebyshev polynomials `T_n` with respect to Mathlib's
`Polynomial.Chebyshev.measureT`. -/
noncomputable def chebyshevT_orthoPolySystem :
    OrthogonalPolySystem Polynomial.Chebyshev.measureT where
  poly := chebyshevT
  natDegree_eq n := by
    simp [chebyshevT]
  integrable_poly f := Polynomial.Chebyshev.integrable_measureT f.continuous.continuousOn
  normSq_pos n := by
    cases n with
    | zero =>
      rw [chebyshevT, Nat.cast_zero,
        Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      exact Real.pi_pos
    | succ k =>
      rw [chebyshevT,
        Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero (Nat.succ_ne_zero k)]
      exact half_pos Real.pi_pos
  orthogonal hmn :=
    Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmn

/-- The degree-`n` polynomial of `chebyshevT_orthoPolySystem` is `chebyshevT n`. -/
theorem chebyshevT_orthoPolySystem_poly (n : ℕ) :
    chebyshevT_orthoPolySystem.poly n = chebyshevT n := by rfl

/-- Bridge between `jacobiMeasure (-1/2) (-1/2)` and Mathlib's `Polynomial.Chebyshev.measureT`. -/
theorem integral_jacobiNegHalf_eq_measureT (f : ℝ → ℝ) :
    ∫ x, f x ∂(jacobiMeasure (-1 / 2) (-1 / 2)) =
      ∫ x, f x ∂Polynomial.Chebyshev.measureT := by
  rw [integral_jacobiMeasure_eq, Polynomial.Chebyshev.integral_measureT,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx1, hx2⟩ ↦ ?_
  have hp1 : 0 < 1 - x := sub_pos.mpr hx2
  have hp2 : 0 < 1 + x := by linarith
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hneg : (-1 : ℝ) / 2 = -(1 / 2) := by ring
  rw [hsq, hneg, Real.rpow_neg hp1.le, Real.rpow_neg hp2.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hp1.le, Real.sqrt_inv]

/-- Proportionality between `P_n^{(-1/2, -1/2)}` and `T_n`:
`P_n^{(-1/2, -1/2)} = realChoose (n - 1/2) n * T_n`. -/
theorem chebyshevT_proportional_jacobi (n : ℕ) :
    jacobiPoly (-1 / 2) (-1 / 2) n = C (realChoose ((n : ℝ) - 1 / 2) n) * chebyshevT n := by
  let c : ℝ := realChoose ((n : ℝ) - 1 / 2) n
  let r : Polynomial ℝ := jacobiPoly (-1 / 2) (-1 / 2) n - C c * chebyshevT n
  have hr_deg : r.natDegree ≤ n := by
    refine le_trans (natDegree_sub_le _ _) (max_le (jacobiPoly_natDegree_le _ _ n) ?_)
    refine le_trans natDegree_mul_le ?_
    simp [chebyshevT, Polynomial.Chebyshev.natDegree_T]
  have hr_eval1 : r.eval 1 = 0 := by
    simp only [r, eval_sub, eval_mul, eval_C, jacobiPoly_eval_one, chebyshevT,
      Polynomial.Chebyshev.T_eval_one, mul_one, c]
    have hsub : (n : ℝ) + -1 / 2 = (n : ℝ) - 1 / 2 := by ring
    rw [hsub, sub_self]
  have hr_orth : ∀ k < n,
      ∫ x, r.eval x * (chebyshevT k).eval x ∂Polynomial.Chebyshev.measureT = 0 := by
    intro k hk
    have h1 : Integrable (fun x ↦ (jacobiPoly (-1 / 2) (-1 / 2) n).eval x * (chebyshevT k).eval x)
        Polynomial.Chebyshev.measureT := by
      simpa only [eval_mul] using
        chebyshevT_orthoPolySystem.integrable_poly (jacobiPoly (-1 / 2) (-1 / 2) n * chebyshevT k)
    have h2 : Integrable (fun x ↦ c * ((chebyshevT n).eval x * (chebyshevT k).eval x))
        Polynomial.Chebyshev.measureT :=
      (by simpa only [eval_mul] using
        chebyshevT_orthoPolySystem.integrable_poly (chebyshevT n * chebyshevT k)
        : Integrable _ _).const_mul c
    have hrew : (fun x ↦ r.eval x * (chebyshevT k).eval x) =
        fun x ↦ (jacobiPoly (-1 / 2) (-1 / 2) n).eval x * (chebyshevT k).eval x -
          c * ((chebyshevT n).eval x * (chebyshevT k).eval x) := by
      ext x; simp only [r, eval_sub, eval_mul, eval_C]; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul,
      Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne (by omega),
      mul_zero, sub_zero, ← integral_jacobiNegHalf_eq_measureT, integral_jacobiMeasure_eq]
    have hcomm : (fun x ↦ (jacobiPoly (-1 / 2) (-1 / 2) n).eval x * (chebyshevT k).eval x *
          ((1 - x) ^ (-1 / 2 : ℝ) * (1 + x) ^ (-1 / 2 : ℝ))) =
        fun x ↦ (chebyshevT k).eval x * (jacobiPoly (-1 / 2) (-1 / 2) n).eval x *
          ((1 - x) ^ (-1 / 2 : ℝ) * (1 + x) ^ (-1 / 2 : ℝ)) := by ext x; ring
    rw [hcomm, integral_poly_mul_jacobiPoly_Ioo (by norm_num) (by norm_num) n (chebyshevT k)]
    have hd : (chebyshevT k).natDegree < n := by
      simpa [chebyshevT, Polynomial.Chebyshev.natDegree_T] using hk
    rw [iterate_derivative_eq_zero hd]
    simp
  have hexp : ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d →
      ∃ a : ℕ → ℝ, q = ∑ k ∈ Finset.range (d + 1), C (a k) * chebyshevT k := by
    intro d
    induction d with
    | zero =>
      intro q hq
      refine ⟨fun _ ↦ q.coeff 0, ?_⟩
      rw [Finset.sum_range_one, chebyshevT, Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
      exact eq_C_of_natDegree_le_zero hq
    | succ d ih =>
      intro q hq
      let a := q.coeff (d + 1) / (2 : ℝ) ^ d
      let q' := q - C a * chebyshevT (d + 1)
      have hq' : q'.natDegree ≤ d := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        simp only [q', coeff_sub, coeff_C_mul]
        by_cases hkeq : k = d + 1
        · subst hkeq
          have hlc : (chebyshevT (d + 1)).coeff (d + 1) = (2 : ℝ) ^ d := by
            have hd : (chebyshevT (d + 1)).natDegree = d + 1 := by
              rw [chebyshevT, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
            have hl : (chebyshevT (d + 1)).leadingCoeff = (2 : ℝ) ^ d := by
              rw [chebyshevT, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast,
                Nat.add_sub_cancel]
            rw [leadingCoeff, hd] at hl
            exact hl
          rw [hlc]; dsimp only [a]; field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
          ring
        · have hgt : d + 1 < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt),
            coeff_eq_zero_of_natDegree_lt
              (by rw [chebyshevT, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hgt),
            mul_zero, sub_zero]
      obtain ⟨b, hb⟩ := ih q' hq'
      refine ⟨fun k ↦ if k = d + 1 then a else b k, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hsum : ∑ k ∈ Finset.range (d + 1),
            C (if k = d + 1 then a else b k) * chebyshevT k = q' := by
        rw [hb]
        refine Finset.sum_congr rfl fun k hk ↦ by
          have : k ≠ d + 1 := by have := Finset.mem_range.mp hk; omega
          simp [this]
      rw [hsum]; dsimp only [q']; ring
  obtain ⟨a, ha⟩ := hexp n r hr_deg
  have ha_zero : ∀ k < n, a k = 0 := by
    intro k hk
    have ho := hr_orth k hk
    let hS := chebyshevT_orthoPolySystem
    have heval : (fun x ↦ r.eval x * (chebyshevT k).eval x) =
        fun x ↦ ∑ j ∈ Finset.range (n + 1),
          a j * ((chebyshevT j).eval x * (chebyshevT k).eval x) := by
      ext x; rw [ha]; simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heval, integral_finsetSum _ fun j _ ↦
      (by simpa only [eval_mul] using hS.integrable_poly (chebyshevT j * chebyshevT k)
        : Integrable _ _).const_mul (a j)] at ho
    rw [Finset.sum_eq_single k] at ho
    · rw [integral_const_mul] at ho
      exact (mul_eq_zero.mp ho).resolve_right (hS.normSq_pos k).ne'
    · intro j _ hjk
      rw [integral_const_mul,
        Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hr_eq : r = C (a n) * chebyshevT n := by
    rw [ha, Finset.sum_range_succ]
    have h0 : ∑ k ∈ Finset.range n, C (a k) * chebyshevT k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [ha_zero k (Finset.mem_range.mp hk), map_zero, zero_mul]
    rw [h0, zero_add]
  have han : a n = 0 := by
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) hr_eq
    rw [hr_eval1, eval_mul, eval_C, chebyshevT, Polynomial.Chebyshev.T_eval_one, mul_one] at h1
    exact h1.symm
  rw [han, map_zero, zero_mul] at hr_eq
  exact sub_eq_zero.mp hr_eq

/-- Source note disproof (`main.tex:624`): `T_n` is only proportional — not equal — to
`P_n^{(-1/2, -1/2)}` for `n ≥ 1`; at `n = 1, x = 1`, `T_1(1) = 1 ≠ 1/2 = P_1^{(-1/2, -1/2)}(1)`. -/
theorem sourceNote_chebyshevT_ne_jacobi :
    (chebyshevT 1).eval 1 = 1 ∧
      (jacobiPoly (-1 / 2) (-1 / 2) 1).eval 1 = 1 / 2 ∧
      chebyshevT 1 ≠ jacobiPoly (-1 / 2) (-1 / 2) 1 := by
  have hT : (chebyshevT 1).eval 1 = 1 := by
    rw [chebyshevT, Nat.cast_one, Polynomial.Chebyshev.T_eval_one]
  have hP : (jacobiPoly (-1 / 2) (-1 / 2) 1).eval 1 = 1 / 2 := by
    rw [jacobiPoly_eval_one]; norm_num
  refine ⟨hT, hP, fun heq ↦ ?_⟩
  have := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) heq
  rw [hT, hP] at this
  norm_num at this

/-- Normalized first-kind Chebyshev DVR value `t_q(x) = N_q √w T_q(x)` with
`N_0 = 1 / √π` and `N_q = √(2 / π)` for `q > 0`. -/
noncomputable def chebyshevTDVRVal (w x : ℝ) (q : ℕ) : ℝ :=
  (if q = 0 then (Real.sqrt Real.pi)⁻¹ else Real.sqrt (2 / Real.pi)) *
    Real.sqrt w * (chebyshevT q).eval x

/-- Repaired first-kind Chebyshev DVR recurrence at `q = 2` (`main.tex:628`, fixing `√(1/2)` to
`√2`): `t_2 = 2 x t_1 - √2 t_0`. -/
theorem chebyshevT_dvr_recurrence_two (w x : ℝ) :
    chebyshevTDVRVal w x 2 =
      2 * x * chebyshevTDVRVal w x 1 - Real.sqrt 2 * chebyshevTDVRVal w x 0 := by
  simp only [chebyshevTDVRVal, OfNat.ofNat_ne_zero, one_ne_zero, ite_false, ite_true]
  have h2 : (chebyshevT 2).eval x = 2 * x * (chebyshevT 1).eval x - (chebyshevT 0).eval x := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x) (chebyshevT_recurrence (le_refl 2))
    simpa [eval_sub, eval_mul, eval_ofNat, eval_X] using h
  rw [h2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- First-kind Chebyshev DVR recurrence for `q > 2` (`main.tex:628`):
`t_q = 2 x t_{q-1} - t_{q-2}`. -/
theorem chebyshevT_dvr_recurrence_gt_two (w x : ℝ) {q : ℕ} (hq : 2 < q) :
    chebyshevTDVRVal w x q =
      2 * x * chebyshevTDVRVal w x (q - 1) - chebyshevTDVRVal w x (q - 2) := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q - 1 ≠ 0 := by omega
  have hq2 : q - 2 ≠ 0 := by omega
  simp only [chebyshevTDVRVal, hq0, hq1, hq2, ite_false]
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x) (chebyshevT_recurrence (by omega : 2 ≤ q))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
  rw [h]
  ring

/-- Source note disproof (`main.tex:628`): at `x = 0, w = 1`, `t_2 = -√(2 / π)`, whereas the
expression `2 x t_1 - √(1/2) t_0` printed in `main.tex:628` evaluates to `-1 / √(2 π) ≠ t_2`. -/
theorem sourceNote_chebyshevT_dvr_q2_counterexample :
    chebyshevTDVRVal 1 0 2 = -Real.sqrt (2 / Real.pi) ∧
      2 * 0 * chebyshevTDVRVal 1 0 1 - Real.sqrt (1 / 2) * chebyshevTDVRVal 1 0 0 =
        -(Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ ∧
      chebyshevTDVRVal 1 0 2 ≠
        2 * 0 * chebyshevTDVRVal 1 0 1 - Real.sqrt (1 / 2) * chebyshevTDVRVal 1 0 0 := by
  have ht2 : chebyshevTDVRVal 1 0 2 = -Real.sqrt (2 / Real.pi) := by
    simp only [chebyshevTDVRVal, OfNat.ofNat_ne_zero, ite_false, Real.sqrt_one, mul_one,
      chebyshevT]
    rw [show (2 : ℕ) = (2 : ℤ) from rfl, Polynomial.Chebyshev.T_two]
    simp
  have hpaper : 2 * 0 * chebyshevTDVRVal 1 0 1 - Real.sqrt (1 / 2) * chebyshevTDVRVal 1 0 0 =
      -(Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ := by
    simp only [chebyshevTDVRVal, ite_true, mul_zero, zero_mul, zero_sub, Real.sqrt_one, mul_one,
      chebyshevT, Nat.cast_zero, Polynomial.Chebyshev.T_zero, eval_one,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
    ring
  refine ⟨ht2, hpaper, ?_⟩
  rw [ht2, hpaper, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  intro heq
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : -(Real.sqrt 2 / Real.sqrt Real.pi) * (Real.sqrt 2 * Real.sqrt Real.pi) =
      -(Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * Real.sqrt Real.pi) := by rw [heq]
  field_simp [hpi, hs2] at hmul
  nlinarith [hsq2]

/-- Repaired rescaling factor for first-kind Chebyshev DVR (`main.tex:629`):
`γ_0 = √2` and `γ_q = (-1)^⌊(q + 1) / 2⌋` for `q ≥ 1`. -/
noncomputable def chebyshevTGammaRepaired (q : ℕ) : ℝ :=
  if q = 0 then Real.sqrt 2 else (-1 : ℝ) ^ ((q + 1) / 2)

/-- Repaired first-kind Chebyshev rescaled recurrence (`main.tex:629-631`): with
`chebyshevTGammaRepaired`, `t'_q = (-1)^q * 2 x t'_{q-1} + t'_{q-2}` holds for EVERY `q ≥ 2`. -/
theorem chebyshevT_rescaled_recurrence_repaired (w x : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let t' : ℕ → ℝ := fun k ↦ chebyshevTGammaRepaired k * chebyshevTDVRVal w x k
    t' q = (-1 : ℝ) ^ q * 2 * x * t' (q - 1) + t' (q - 2) := by
  intro t'
  by_cases hq2 : q = 2
  · subst hq2
    dsimp only [t', chebyshevTGammaRepaired]
    rw [chebyshevT_dvr_recurrence_two]
    norm_num
    ring
  · have hge3 : 3 ≤ q := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge3
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    rw [hsub1, hsub2]
    dsimp only [t', chebyshevTGammaRepaired]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ite_false]
    have hrec := chebyshevT_dvr_recurrence_gt_two w x (show 2 < m + 3 by omega)
    rw [hsub1, hsub2] at hrec
    rw [hrec]
    have hdiv2 : (m + 3 + 1) / 2 = (m + 1 + 1) / 2 + 1 := by omega
    have hsign2 : (-1 : ℝ) ^ ((m + 3 + 1) / 2) = -((-1 : ℝ) ^ ((m + 1 + 1) / 2)) := by
      rw [hdiv2, pow_succ]; ring
    have hsign1 : (-1 : ℝ) ^ ((m + 3 + 1) / 2) =
        (-1 : ℝ) ^ (m + 3) * (-1 : ℝ) ^ ((m + 2 + 1) / 2) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k + 3 + 1) / 2 = k + 2 := by omega
        have h2 : (k + k + 2 + 1) / 2 = k + 1 := by omega
        have h3 : (-1 : ℝ) ^ (k + k + 3) = -1 := by
          rw [show k + k + 3 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [h1, h2, h3, pow_succ]; ring
      · have h1 : (2 * k + 1 + 3 + 1) / 2 = k + 2 := by omega
        have h2 : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by omega
        have h3 : (-1 : ℝ) ^ (2 * k + 1 + 3) = 1 := by
          rw [show 2 * k + 1 + 3 = 2 * (k + 2) by omega, pow_mul]; norm_num
        rw [h1, h2, h3, one_mul]
    calc (-1 : ℝ) ^ ((m + 3 + 1) / 2) *
          (2 * x * chebyshevTDVRVal w x (m + 2) - chebyshevTDVRVal w x (m + 1))
        = (-1 : ℝ) ^ ((m + 3 + 1) / 2) * 2 * x * chebyshevTDVRVal w x (m + 2) -
            (-1 : ℝ) ^ ((m + 3 + 1) / 2) * chebyshevTDVRVal w x (m + 1) := by ring
      _ = (-1 : ℝ) ^ (m + 3) * 2 * x *
            ((-1 : ℝ) ^ ((m + 2 + 1) / 2) * chebyshevTDVRVal w x (m + 2)) +
            (-1 : ℝ) ^ ((m + 1 + 1) / 2) * chebyshevTDVRVal w x (m + 1) := by
          conv_lhs => arg 1; rw [hsign1]
          rw [hsign2]
          ring

/-- Source note disproof (`main.tex:629-631`): with the printed scaling factor
`γ_q = (-1)^⌊(q + 1)/2⌋ √((3 + (-1)^q) / 2)` (`main.tex:629`), the claimed recurrence
`t'_q = (-1)^q * 2 x t'_{q-1} + t'_{q-2}` (`main.tex:631`) already fails at `q = 3, x = 1, w = 1`:
`t'_3 = √(2/π)` while `(-1)^3 * 2 * 1 * t'_2 + t'_1 = (2√2 - 1) √(2/π) ≠ √(2/π)`. -/
theorem sourceNote_chebyshevT_gamma_counterexample :
    let γPaper : ℕ → ℝ := fun q ↦
      (-1 : ℝ) ^ ((q + 1) / 2) * Real.sqrt ((3 + (-1 : ℝ) ^ q) / 2)
    let t' : ℕ → ℝ := fun q ↦ γPaper q * chebyshevTDVRVal 1 1 q
    t' 3 ≠ (-1 : ℝ) ^ 3 * 2 * 1 * t' 2 + t' 1 := by
  intro γPaper t' heq
  have hT1 : (chebyshevT 1).eval 1 = 1 := by
    rw [chebyshevT, Nat.cast_one, Polynomial.Chebyshev.T_eval_one]
  have hT2 : (chebyshevT 2).eval 1 = 1 := by
    rw [chebyshevT, show (2 : ℕ) = (2 : ℤ) from rfl, Polynomial.Chebyshev.T_eval_one]
  have hT3 : (chebyshevT 3).eval 1 = 1 := by
    rw [chebyshevT, show (3 : ℕ) = (3 : ℤ) from rfl, Polynomial.Chebyshev.T_eval_one]
  have hval : ∀ q : ℕ, 0 < q → (chebyshevT q).eval 1 = 1 →
      chebyshevTDVRVal 1 1 q = Real.sqrt (2 / Real.pi) := fun q hq hT ↦ by
    simp [chebyshevTDVRVal, hq.ne', hT]
  have h3 : t' 3 = Real.sqrt (2 / Real.pi) := by
    dsimp only [t', γPaper]
    rw [hval 3 (by norm_num) hT3]
    norm_num
  have h2 : t' 2 = -Real.sqrt 2 * Real.sqrt (2 / Real.pi) := by
    dsimp only [t', γPaper]
    rw [hval 2 (by norm_num) hT2]
    norm_num
  have h1 : t' 1 = -Real.sqrt (2 / Real.pi) := by
    dsimp only [t', γPaper]
    rw [hval 1 (by norm_num) hT1]
    norm_num
  rw [h3, h2, h1] at heq
  have hpos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hfac : (2 * Real.sqrt 2 - 2) * Real.sqrt (2 / Real.pi) = 0 := by linarith
  have hs2 : Real.sqrt 2 = 1 := by
    have := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
    linarith
  have hsq := congrArg (fun r ↦ r ^ 2) hs2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq


end Papers.arxiv_2504_15841
