module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "New Quantum Algorithm For
   Solving Linear System of Equations", arXiv:2502.13630, https://arxiv.org/abs/2502.13630.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Approximation of the Error Function via Binomial–Chebyshev Truncation

Self-contained proof on standard Lean axioms of the binomial–Chebyshev polynomial approximation
to the scaled error function `scaledErf β u = 2 √(2 β / π) ∫_0^u e^{-2 β v²} dv` on `[-2, 2]`,
supporting Lemma 7 (`lemma: amp_amp`, Gilyén et al. 2019 Theorem 30) in `arXiv:2502.13630`.

## Main definitions

- `Papers.arxiv_2502_13630.scaledErf`: scaled error function `2 √(2 β / π) ∫_0^u e^{-2 β v²} dv`.
- `Papers.arxiv_2502_13630.erfTruncPoly`: odd polynomial approximation on `[-2, 2]`.

## Main results

- `Papers.arxiv_2502_13630.erfTruncPoly_approx`: uniform error bound on `[-2, 2]`.
- `Papers.arxiv_2502_13630.scaledErf_tail`, `scaledErf_range`, `scaledErf_odd`, `scaledErf_mono`:
  tail, range, symmetry, and monotonicity bounds for `scaledErf`.
-/

public section

open scoped BigOperators
open Polynomial MeasureTheory

namespace Papers.arxiv_2502_13630

/-! ### Part 1: Elementary Analytic Bounds and Chebyshev Antiderivatives -/

section AnalyticHelpers

private theorem eval_finset_sum_sva {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem coeff_finset_sum_sva {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simpa only [Finset.sum_insert hi] using hi_int.add hs_int
    · simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add hi_int hs_int, hs_eq]

theorem even_poly_odd_coeff_zero (p : ℝ[X]) (heven : ∀ x : ℝ, p.eval (-x) = p.eval x)
    (k : ℕ) (hodd : Odd k) : p.coeff k = 0 := by
  have hcomp : p.comp (C (-1 : ℝ) * X) = p := by
    apply Polynomial.funext; intro x; simpa [Polynomial.eval_comp] using heven x
  have hneg : (p.comp (C (-1 : ℝ) * X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, coeff_finset_sum_sva]
    have hterm : ∀ j : ℕ,
        (C (p.coeff j) * (C (-1 : ℝ) ^ j * X ^ j)).coeff k =
          if j = k then (-1 : ℝ) ^ k * p.coeff k else 0 := by
      intro j
      rw [← map_pow C, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp [mul_comm]
      · simp [hjk, Ne.symm hjk]
    simp_rw [hterm]
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro h; exact (h hk).elim
    · have hgt : p.natDegree < k := by rw [Finset.mem_range] at hk; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [show j ≠ k from fun h => hk (h ▸ hj)]
  have hc := congrArg (fun q => q.coeff k) hcomp
  rcases hodd with ⟨m, rfl⟩
  rw [hneg, show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul]] at hc
  linarith

/-- Elementary Chernoff helper: `cosh t ≤ exp (t² / 2)` for all `t : ℝ`. -/
private theorem cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices hnn : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnn t ht
    · simpa [Real.cosh_neg, neg_sq] using hnn (-t) (neg_nonneg.2 ht)
  intro u hu
  have hsinh_le : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    let g : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
    have hgd : ∀ y : ℝ, HasDerivAt g (y * Real.sinh y) y := by
      intro y
      have h1 : HasDerivAt (fun z => z * Real.cosh z)
          (1 * Real.cosh y + y * Real.sinh y) y :=
        (hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)
      have h2 := h1.sub (Real.hasDerivAt_sinh y)
      convert h2 using 1
      ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hgd y).continuousAt.continuousWithinAt)
        (fun y _ => (hgd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Ici] at hy
          rw [(hgd y).deriv]
          exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.2 (le_of_lt hy)))
    have h0 : g 0 ≤ g x := hmono (le_refl (0 : ℝ)) hx hx
    simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  let f : ℝ → ℝ := fun y => y ^ 2 / 2 - Real.log (Real.cosh y)
  have hfd : ∀ y : ℝ, HasDerivAt f (y - Real.sinh y / Real.cosh y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) ((2 * y) / 2) y := by
      have := (hasDerivAt_pow 2 y).div_const (2 : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun z => Real.log (Real.cosh z))
        (Real.sinh y / Real.cosh y) y :=
      (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hfmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hfd y).continuousAt.continuousWithinAt)
      (fun y _ => (hfd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        rw [(hfd y).deriv]
        have hpos : 0 < Real.cosh y := Real.cosh_pos y
        have hle : Real.sinh y / Real.cosh y ≤ y :=
          (div_le_iff₀ hpos).2 (hsinh_le y (le_of_lt hy))
        linarith)
  have hf0 : f 0 ≤ f u := hfmono (le_refl (0 : ℝ)) hu hu
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.cosh_zero, Real.log_one, sub_self] at hf0
  have hlog : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by linarith
  calc Real.cosh u = Real.exp (Real.log (Real.cosh u)) :=
        (Real.exp_log (Real.cosh_pos u)).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.2 hlog

/-- Two-sided Chernoff tail bound for symmetric binomial coefficients: for `1 ≤ r`,
`2^{-r} ∑_{j : d < |2j - r|} C(r, j) ≤ 2 exp (-d² / (2 r))`. -/
private theorem binom_tail_bound {r d : ℕ} (hr : 1 ≤ r) :
    ((2 : ℝ) ^ r)⁻¹ *
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
        (Nat.choose r j : ℝ) ≤
      2 * Real.exp (-((d : ℝ) ^ 2 / (2 * (r : ℝ)))) := by
  let t : ℝ := (d : ℝ) / (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have ht_nn : 0 ≤ t := div_nonneg (Nat.cast_nonneg d) hr_pos.le
  have hmgf : ∀ s : ℝ,
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) * Real.exp (s * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) =
      (2 * Real.cosh s) ^ r := by
    intro s
    have hpow := add_pow (Real.exp s) (Real.exp (-s)) r
    have h2cosh : Real.exp s + Real.exp (-s) = 2 * Real.cosh s := by
      rw [Real.cosh_eq]; ring
    rw [h2cosh] at hpow
    rw [hpow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    have hcast : ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) = 2 * (j : ℝ) - (r : ℝ) := by
      push_cast; ring
    have hrj : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr
    rw [hcast, hrj]
    have hexp_eq : s * (2 * (j : ℝ) - (r : ℝ)) = (j : ℝ) * s + ((r : ℝ) - (j : ℝ)) * -s := by
      ring
    rw [hexp_eq, mul_comm]
  have hmarkov :
      Real.exp (t * (d : ℝ)) *
        ∑ j ∈ (Finset.range (r + 1)).filter
            (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
          (Nat.choose r j : ℝ) ≤
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) *
          (Real.exp (t * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
            Real.exp ((-t) * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ))) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (r + 1)).filter
            (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
            Real.exp (t * (d : ℝ)) * (Nat.choose r j : ℝ)
        ≤ ∑ j ∈ (Finset.range (r + 1)).filter
            (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
            (Nat.choose r j : ℝ) *
              (Real.exp (t * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
                Real.exp ((-t) * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hgt : d < Int.natAbs (2 * (j : ℤ) - (r : ℤ)) := (Finset.mem_filter.1 hj).2
          have hdle : (d : ℝ) ≤ |((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)| := by
            have : (d : ℝ) ≤ (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℝ) := by
              exact_mod_cast le_of_lt hgt
            simpa [Int.cast_abs] using this
          have hexp_le : Real.exp (t * (d : ℝ)) ≤
              Real.exp (t * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
                Real.exp ((-t) * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) := by
            set v : ℝ := ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)
            rcases le_total 0 v with hv | hv
            · rw [abs_of_nonneg hv] at hdle
              have h1 : Real.exp (t * (d : ℝ)) ≤ Real.exp (t * v) :=
                Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdle ht_nn)
              linarith [Real.exp_pos ((-t) * v)]
            · rw [abs_of_nonpos hv] at hdle
              have h1 : Real.exp (t * (d : ℝ)) ≤ Real.exp ((-t) * v) :=
                Real.exp_le_exp.2 (by nlinarith)
              linarith [Real.exp_pos (t * v)]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) *
              (Real.exp (t * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
                Real.exp ((-t) * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro j _ _
          exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hsum_eq :
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) *
          (Real.exp (t * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
            Real.exp ((-t) * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ))) =
      2 * (2 * Real.cosh t) ^ r := by
    simp_rw [mul_add, Finset.sum_add_distrib, hmgf, Real.cosh_neg]
    ring
  rw [hsum_eq] at hmarkov
  have hcosh_pow : (2 * Real.cosh t) ^ r ≤ (2 : ℝ) ^ r * Real.exp ((r : ℝ) * (t ^ 2 / 2)) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (Real.cosh t) ^ r ≤ (Real.exp (t ^ 2 / 2)) ^ r :=
          pow_le_pow_left₀ (Real.cosh_pos t).le (cosh_le_exp_half_sq t) r
      _ = Real.exp ((r : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ r).symm
  have hstep1 :
      ((2 : ℝ) ^ r)⁻¹ *
        ∑ j ∈ (Finset.range (r + 1)).filter
            (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
          (Nat.choose r j : ℝ) ≤
      Real.exp (-(t * (d : ℝ))) * (2 * Real.exp ((r : ℝ) * (t ^ 2 / 2))) := by
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hmul : Real.exp (t * (d : ℝ)) *
        (((2 : ℝ) ^ r)⁻¹ *
          ∑ j ∈ (Finset.range (r + 1)).filter
              (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
            (Nat.choose r j : ℝ)) ≤
        2 * Real.exp ((r : ℝ) * (t ^ 2 / 2)) := by
      calc Real.exp (t * (d : ℝ)) *
            (((2 : ℝ) ^ r)⁻¹ *
              ∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
                (Nat.choose r j : ℝ))
          = ((2 : ℝ) ^ r)⁻¹ *
              (Real.exp (t * (d : ℝ)) *
                ∑ j ∈ (Finset.range (r + 1)).filter
                    (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
                  (Nat.choose r j : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ r)⁻¹ * (2 * (2 * Real.cosh t) ^ r) :=
              mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.2 h2r_pos.le)
        _ ≤ ((2 : ℝ) ^ r)⁻¹ * (2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (t ^ 2 / 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcosh_pow (by norm_num))
                (inv_nonneg.2 h2r_pos.le)
        _ = 2 * Real.exp ((r : ℝ) * (t ^ 2 / 2)) := by field_simp [h2r_pos.ne']
    have hle := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-(t * (d : ℝ)))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hle
  refine hstep1.trans_eq ?_
  rw [show Real.exp (-(t * (d : ℝ))) * (2 * Real.exp ((r : ℝ) * (t ^ 2 / 2))) =
      2 * (Real.exp (-(t * (d : ℝ))) * Real.exp ((r : ℝ) * (t ^ 2 / 2))) by ring,
    ← Real.exp_add]
  congr 2
  dsimp [t]
  field_simp [hr_pos.ne']
  ring

/-- Degree bound `(Chebyshev.T ℝ n).natDegree ≤ n` for `n : ℕ`. -/
private theorem chebyshev_T_natDegree_le (n : ℕ) : (Chebyshev.T ℝ (n : ℤ)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | k + 2 =>
      have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (k : ℤ) := by
        have h := Chebyshev.T_add_two ℝ (k : ℤ)
        have h1 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        have h2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2] at h
        exact h
      rw [hrec]
      have hk0 : (Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k + 2 := (ih k (by omega)).trans (by omega)
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hk0)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h2X : ((2 : ℝ[X]) * X).natDegree ≤ 1 := by
        rw [show (2 : ℝ[X]) = C (2 : ℝ) from (map_ofNat C 2).symm]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hk1 := ih (k + 1) (by omega)
      omega

/-- Exact polynomial antiderivative of `Chebyshev.T ℝ (2 * m)` vanishing at `0`. -/
private noncomputable def chebEvenAntideriv : ℕ → ℝ[X]
  | 0 => X
  | m + 1 =>
      C ((2 : ℝ) * (2 * (m + 1) + 1))⁻¹ * Chebyshev.T ℝ (2 * (m + 1 : ℤ) + 1) -
        C ((2 : ℝ) * (2 * (m + 1) - 1))⁻¹ * Chebyshev.T ℝ (2 * (m + 1 : ℤ) - 1)

private theorem chebEvenAntideriv_natDegree_le (m : ℕ) :
    (chebEvenAntideriv m).natDegree ≤ 2 * m + 1 := by
  cases m with
  | zero => simp [chebEvenAntideriv]
  | succ m =>
    simp only [chebEvenAntideriv]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have h := chebyshev_T_natDegree_le (2 * (m + 1) + 1)
      have hcast : ((2 * (m + 1) + 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) + 1 := by push_cast; ring
      rwa [hcast] at h
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have h := chebyshev_T_natDegree_le (2 * m + 1)
      have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) - 1 := by push_cast; ring
      rw [hcast] at h
      omega

private theorem chebEvenAntideriv_odd (m : ℕ) (x : ℝ) :
    (chebEvenAntideriv m).eval (-x) = -(chebEvenAntideriv m).eval x := by
  cases m with
  | zero => simp [chebEvenAntideriv]
  | succ m =>
    simp only [chebEvenAntideriv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Chebyshev.T_eval_neg]
    have h1 : ((2 * ((m : ℤ) + 1) + 1).negOnePow : ℝ) = -1 := by
      have : (2 * ((m : ℤ) + 1) + 1).negOnePow = -1 := by
        rw [Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]; rfl
      rw [this]; norm_num
    have h2 : ((2 * ((m : ℤ) + 1) - 1).negOnePow : ℝ) = -1 := by
      have : 2 * ((m : ℤ) + 1) - 1 = 2 * (m : ℤ) + 1 := by ring
      rw [this]
      have hodd : (2 * (m : ℤ) + 1).negOnePow = -1 := by
        rw [Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]; rfl
      rw [hodd]; norm_num
    rw [h1, h2]; ring

private theorem chebEvenAntideriv_eval_zero (m : ℕ) : (chebEvenAntideriv m).eval 0 = 0 := by
  have h := chebEvenAntideriv_odd m 0
  simp only [neg_zero] at h
  linarith

private theorem chebEvenAntideriv_deriv (m : ℕ) :
    (chebEvenAntideriv m).derivative = Chebyshev.T ℝ (2 * (m : ℤ)) := by
  cases m with
  | zero => simp [chebEvenAntideriv, Chebyshev.T_zero]
  | succ m =>
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := Set.Ioo (-1 : ℝ) 1) ?_ (Set.Ioo_infinite (by norm_num))
    intro x hx
    simp only [Set.mem_ofPred_eq]
    set θ : ℝ := Real.arccos x
    have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
    have hsin_pos : 0 < Real.sin θ := by
      rw [Real.sin_arccos]
      exact Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
    have hTderiv : ∀ k : ℤ,
        ((Chebyshev.T ℝ k).derivative.eval x) * Real.sin θ =
          (k : ℝ) * Real.sin ((k : ℝ) * θ) := by
      intro k
      have hd1 : HasDerivAt (fun φ => (Chebyshev.T ℝ k).eval (Real.cos φ))
          (((Chebyshev.T ℝ k).derivative.eval (Real.cos θ)) * (-Real.sin θ)) θ :=
        ((Chebyshev.T ℝ k).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
      have hd2 : HasDerivAt (fun φ => Real.cos ((k : ℝ) * φ))
          (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ := by
        have hlin : HasDerivAt (fun φ : ℝ => (k : ℝ) * φ) ((k : ℝ) * 1) θ :=
          (hasDerivAt_id θ).const_mul (k : ℝ)
        have hc := (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hlin
        simpa [Function.comp_def] using hc
      have hfun : (fun φ => (Chebyshev.T ℝ k).eval (Real.cos φ)) =
          fun φ => Real.cos ((k : ℝ) * φ) :=
        funext fun φ => Chebyshev.T_real_cos φ k
      rw [hfun] at hd1
      have heq := hd1.unique hd2
      rw [hcosθ] at heq
      linarith
    have hmul : ((chebEvenAntideriv (m + 1)).derivative.eval x) * Real.sin θ =
        ((Chebyshev.T ℝ (2 * ((m + 1 : ℕ) : ℤ))).eval x) * Real.sin θ := by
      simp only [chebEvenAntideriv, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C]
      have h1 := hTderiv (2 * ((m : ℤ) + 1) + 1)
      have h2 := hTderiv (2 * ((m : ℤ) + 1) - 1)
      have hpos1 : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
      have hpos2 : (2 * ((m : ℝ) + 1) - 1) ≠ 0 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hLHS :
          (((2 : ℝ) * (2 * ((m : ℝ) + 1) + 1))⁻¹ *
              (Chebyshev.T ℝ (2 * ((m : ℤ) + 1) + 1)).derivative.eval x -
            ((2 : ℝ) * (2 * ((m : ℝ) + 1) - 1))⁻¹ *
              (Chebyshev.T ℝ (2 * ((m : ℤ) + 1) - 1)).derivative.eval x) * Real.sin θ =
          (1 / 2 : ℝ) * (Real.sin ((2 * ((m : ℝ) + 1) + 1) * θ) -
            Real.sin ((2 * ((m : ℝ) + 1) - 1) * θ)) := by
        calc (((2 : ℝ) * (2 * ((m : ℝ) + 1) + 1))⁻¹ *
                (Chebyshev.T ℝ (2 * ((m : ℤ) + 1) + 1)).derivative.eval x -
              ((2 : ℝ) * (2 * ((m : ℝ) + 1) - 1))⁻¹ *
                (Chebyshev.T ℝ (2 * ((m : ℤ) + 1) - 1)).derivative.eval x) * Real.sin θ
            = ((2 : ℝ) * (2 * ((m : ℝ) + 1) + 1))⁻¹ *
                ((Chebyshev.T ℝ (2 * ((m : ℤ) + 1) + 1)).derivative.eval x * Real.sin θ) -
              ((2 : ℝ) * (2 * ((m : ℝ) + 1) - 1))⁻¹ *
                ((Chebyshev.T ℝ (2 * ((m : ℤ) + 1) - 1)).derivative.eval x * Real.sin θ) := by
                  ring
          _ = ((2 : ℝ) * (2 * ((m : ℝ) + 1) + 1))⁻¹ *
                ((2 * ((m : ℝ) + 1) + 1) * Real.sin ((2 * ((m : ℝ) + 1) + 1) * θ)) -
              ((2 : ℝ) * (2 * ((m : ℝ) + 1) - 1))⁻¹ *
                ((2 * ((m : ℝ) + 1) - 1) * Real.sin ((2 * ((m : ℝ) + 1) - 1) * θ)) := by
                  rw [h1, h2]; push_cast; rfl
          _ = (1 / 2 : ℝ) * (Real.sin ((2 * ((m : ℝ) + 1) + 1) * θ) -
                Real.sin ((2 * ((m : ℝ) + 1) - 1) * θ)) := by
                  field_simp [hpos1, hpos2]
      have htrig : (1 / 2 : ℝ) * (Real.sin ((2 * ((m : ℝ) + 1) + 1) * θ) -
          Real.sin ((2 * ((m : ℝ) + 1) - 1) * θ)) =
          Real.cos ((2 * ((m : ℝ) + 1)) * θ) * Real.sin θ := by
        have ha : (2 * ((m : ℝ) + 1) + 1) * θ = (2 * ((m : ℝ) + 1)) * θ + θ := by ring
        have hb : (2 * ((m : ℝ) + 1) - 1) * θ = (2 * ((m : ℝ) + 1)) * θ - θ := by ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]
        ring
      have hRHS : (Chebyshev.T ℝ (2 * ((m + 1 : ℕ) : ℤ))).eval x =
          Real.cos ((2 * ((m : ℝ) + 1)) * θ) := by
        rw [← hcosθ, Chebyshev.T_real_cos]; push_cast; rfl
      push_cast at hLHS hRHS ⊢
      rw [hLHS, htrig, hRHS]
    exact mul_right_cancel₀ hsin_pos.ne' hmul

private theorem integral_chebyshev_T_even (m : ℕ) (s : ℝ) :
    ∫ v in (0 : ℝ)..s, (Chebyshev.T ℝ (2 * (m : ℤ))).eval v = (chebEvenAntideriv m).eval s := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun v => (chebEvenAntideriv m).eval v)
        ((Chebyshev.T ℝ (2 * (m : ℤ))).eval x) x := by
    intro x _
    rw [← chebEvenAntideriv_deriv m]
    exact (chebEvenAntideriv m).hasDerivAt x
  have hint : IntervalIntegrable (fun v => (Chebyshev.T ℝ (2 * (m : ℤ))).eval v) volume 0 s :=
    (continuous_iff_continuousAt.2 fun v =>
      ((Chebyshev.T ℝ (2 * (m : ℤ))).hasDerivAt v).continuousAt).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    chebEvenAntideriv_eval_zero, sub_zero]

private theorem abs_chebEvenAntideriv_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebEvenAntideriv m).eval s| ≤ 1 / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hT_le : ∀ n : ℤ, |(Chebyshev.T ℝ n).eval s| ≤ 1 := by
    intro n
    rw [← Real.cos_arccos hs.1 hs.2, Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  simp only [chebEvenAntideriv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  set r : ℝ := (k : ℝ) + 1
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha : 0 < 2 * (2 * r + 1) := by linarith
  have hb : 0 < 2 * (2 * r - 1) := by linarith
  have h1 : |((2 : ℝ) * (2 * r + 1))⁻¹ * (Chebyshev.T ℝ (2 * ((k : ℤ) + 1) + 1)).eval s| ≤
      ((2 : ℝ) * (2 * r + 1))⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 ha)]
    exact mul_le_of_le_one_right (inv_nonneg.2 ha.le) (hT_le _)
  have h2 : |((2 : ℝ) * (2 * r - 1))⁻¹ * (Chebyshev.T ℝ (2 * ((k : ℤ) + 1) - 1)).eval s| ≤
      ((2 : ℝ) * (2 * r - 1))⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hb)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hb.le) (hT_le _)
  have htri : |((2 : ℝ) * (2 * r + 1))⁻¹ * (Chebyshev.T ℝ (2 * ((k : ℤ) + 1) + 1)).eval s -
      ((2 : ℝ) * (2 * r - 1))⁻¹ * (Chebyshev.T ℝ (2 * ((k : ℤ) + 1) - 1)).eval s| ≤
      ((2 : ℝ) * (2 * r + 1))⁻¹ + ((2 : ℝ) * (2 * r - 1))⁻¹ :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  have hfrac : ((2 : ℝ) * (2 * r + 1))⁻¹ + ((2 : ℝ) * (2 * r - 1))⁻¹ ≤ 1 / r := by
    have hprod : 0 < (2 * (2 * r + 1)) * (2 * (2 * r - 1)) * r := by positivity
    refine le_of_mul_le_mul_right ?_ hprod
    have hL : (((2 : ℝ) * (2 * r + 1))⁻¹ + ((2 : ℝ) * (2 * r - 1))⁻¹) *
        ((2 * (2 * r + 1)) * (2 * (2 * r - 1)) * r) = 8 * r ^ 2 := by
      have ha' : 2 * r + 1 ≠ 0 := by linarith
      have hb' : 2 * r - 1 ≠ 0 := by linarith
      rw [add_mul]
      have h1' : ((2 : ℝ) * (2 * r + 1))⁻¹ * ((2 * (2 * r + 1)) * (2 * (2 * r - 1)) * r) =
          (2 * (2 * r - 1)) * r := by field_simp [ha']
      have h2' : ((2 : ℝ) * (2 * r - 1))⁻¹ * ((2 * (2 * r + 1)) * (2 * (2 * r - 1)) * r) =
          (2 * (2 * r + 1)) * r := by field_simp [hb']
      rw [h1', h2']; ring
    have hR : (1 / r) * ((2 * (2 * r + 1)) * (2 * (2 * r - 1)) * r) = 16 * r ^ 2 - 4 := by
      have hr' : r ≠ 0 := by linarith
      field_simp [hr']; ring
    rw [hL, hR]; nlinarith
  have hgoal : ((k + 1 : ℕ) : ℝ) = r := by push_cast; rfl
  rw [hgoal]
  simpa [r] using htri.trans hfrac

/-- Exact binomial–Chebyshev expansion of `(1 - 2 v²) ^ r` for `v ∈ [-1, 1]`. -/
private theorem one_sub_two_sq_pow_eq (r : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - 2 * v ^ 2) ^ r =
      ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.choose r j : ℝ) *
            (Chebyshev.T ℝ (2 * (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℤ))).eval v := by
  set θ : ℝ := Real.arccos v
  have hcosθ : Real.cos θ = v := Real.cos_arccos hv.1 hv.2
  have hcos2 : 1 - 2 * v ^ 2 = -Real.cos (2 * θ) := by
    rw [← hcosθ, Real.cos_two_mul]; ring
  have hcomplex :
      ((Real.cos (2 * θ) : ℝ) : ℂ) ^ r =
        ((2 : ℂ) ^ r)⁻¹ *
          ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℂ) *
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ))) := by
    have heuler : ((Real.cos (2 * θ) : ℝ) : ℂ) =
        (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (2 * θ : ℝ)) +
          Complex.exp (-(Complex.I * (2 * θ : ℝ)))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h2 : ((2 * θ : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * θ : ℝ) : ℂ) := mul_comm _ _
      rw [neg_mul, h2]; ring
    rw [heuler, mul_pow, inv_pow, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : (j : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)) +
        ((r - j : ℕ) : ℂ) * -(Complex.I * ((2 * θ : ℝ) : ℂ)) =
        Complex.I * (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)) := by
      have hrj : ((r - j : ℕ) : ℂ) = (r : ℂ) - (j : ℂ) := Nat.cast_sub hjr
      rw [hrj]; push_cast; ring
    rw [harg, mul_comm]
  have hreal : (Real.cos (2 * θ)) ^ r =
      ((2 : ℝ) ^ r)⁻¹ *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.choose r j : ℝ) * Real.cos (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)) := by
    have hre := congrArg Complex.re hcomplex
    have hLHS : (((Real.cos (2 * θ) : ℝ) : ℂ) ^ r).re = (Real.cos (2 * θ)) ^ r := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hinv_re : (((2 : ℂ) ^ r)⁻¹ : ℂ) = ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hLHS, hinv_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    rw [hre]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hC : (Nat.choose r j : ℂ) = ((Nat.choose r j : ℝ) : ℂ) := by push_cast; rfl
    rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hexp_re :
        (Complex.exp (Complex.I * (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)))).re =
        Real.cos (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)) := by
      have hcomm : Complex.I * (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ) : ℂ) =
          ((((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcomm, Complex.exp_ofReal_mul_I_re]
    rw [hexp_re]
  rw [hcos2, neg_eq_neg_one_mul, mul_pow, hreal]
  calc (-1 : ℝ) ^ r * (((2 : ℝ) ^ r)⁻¹ *
          ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) * Real.cos (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)))
      = ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
          ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) * Real.cos (((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)) := by
              ring
    _ = ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
          ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) *
              (Chebyshev.T ℝ (2 * (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℤ))).eval v := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [← hcosθ, Chebyshev.T_real_cos]
          set z : ℤ := 2 * (j : ℤ) - (r : ℤ)
          rcases Int.natAbs_eq z with hz | hz
          · conv_lhs => rw [hz]
            congr 1; push_cast; ring
          · conv_lhs => rw [hz]
            rw [Int.cast_neg, neg_mul, Real.cos_neg]
            congr 1; push_cast; ring

/-- Exponential Taylor tail bound: for `λ > 0`, `|x| ≤ λ`, and `R : ℕ`,
`|exp x - ∑_{r < R} x^r / r!| ≤ exp (3 λ - R)`. -/
private theorem exp_taylor_tail_bound {lam x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ lam) (R : ℕ) :
    |Real.exp x - ∑ r ∈ Finset.range R, x ^ r / (r.factorial : ℝ)| ≤
      Real.exp (3 * lam - (R : ℝ)) := by
  have hexp_eq : Real.exp x = ∑' r : ℕ, x ^ r / (r.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsx : Summable fun r : ℕ => x ^ r / (r.factorial : ℝ) := Real.summable_pow_div_factorial x
  have htail_eq : Real.exp x - ∑ r ∈ Finset.range R, x ^ r / (r.factorial : ℝ) =
      ∑' k : ℕ, x ^ (k + R) / ((k + R).factorial : ℝ) := by
    rw [hexp_eq, ← hsx.sum_add_tsum_nat_add R, add_sub_cancel_left]
  have hshift_x : Summable fun k : ℕ => x ^ (k + R) / ((k + R).factorial : ℝ) :=
    (summable_nat_add_iff R).2 hsx
  have hshift_l : Summable fun k : ℕ => lam ^ (k + R) / ((k + R).factorial : ℝ) :=
    (summable_nat_add_iff R).2 (Real.summable_pow_div_factorial lam)
  have hle_abs : |Real.exp x - ∑ r ∈ Finset.range R, x ^ r / (r.factorial : ℝ)| ≤
      ∑' k : ℕ, lam ^ (k + R) / ((k + R).factorial : ℝ) := by
    rw [htail_eq]
    calc |∑' k : ℕ, x ^ (k + R) / ((k + R).factorial : ℝ)|
        ≤ ∑' k : ℕ, |x ^ (k + R) / ((k + R).factorial : ℝ)| :=
          norm_tsum_le_tsum_norm hshift_x.norm
      _ ≤ ∑' k : ℕ, lam ^ (k + R) / ((k + R).factorial : ℝ) := by
          refine Summable.tsum_le_tsum (fun k => ?_) hshift_x.norm hshift_l
          rw [abs_div, abs_pow,
            abs_of_pos (a := ((k + R).factorial : ℝ)) (Nat.cast_pos.2 (Nat.factorial_pos _))]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _)
            (Nat.cast_nonneg _)
  have hchernoff : Real.exp (R : ℝ) * ∑' k : ℕ, lam ^ (k + R) / ((k + R).factorial : ℝ) ≤
      Real.exp (3 * lam) := by
    rw [← tsum_mul_left]
    have hshift_3 : Summable fun k : ℕ => (3 * lam) ^ (k + R) / ((k + R).factorial : ℝ) :=
      (summable_nat_add_iff R).2 (Real.summable_pow_div_factorial (3 * lam))
    have hterm : ∀ k : ℕ,
        Real.exp (R : ℝ) * (lam ^ (k + R) / ((k + R).factorial : ℝ)) ≤
          (3 * lam) ^ (k + R) / ((k + R).factorial : ℝ) := by
      intro k
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h1 : Real.exp (R : ℝ) ≤ (3 : ℝ) ^ (k + R) := by
        calc Real.exp (R : ℝ) = (Real.exp 1) ^ R := by
              rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (3 : ℝ) ^ R := pow_le_pow_left₀ (Real.exp_pos 1).le he3 R
          _ ≤ (3 : ℝ) ^ (k + R) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left R k)
      rw [mul_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (pow_nonneg hlam.le _)) (Nat.cast_nonneg _)
    calc ∑' k : ℕ, Real.exp (R : ℝ) * (lam ^ (k + R) / ((k + R).factorial : ℝ))
        ≤ ∑' k : ℕ, (3 * lam) ^ (k + R) / ((k + R).factorial : ℝ) :=
          Summable.tsum_le_tsum hterm (hshift_l.mul_left _) hshift_3
      _ ≤ ∑' m : ℕ, (3 * lam) ^ m / (m.factorial : ℝ) := by
          have hs3 := Real.summable_pow_div_factorial (3 * lam)
          rw [← hs3.sum_add_tsum_nat_add R]
          have hnn : 0 ≤ ∑ r ∈ Finset.range R, (3 * lam) ^ r / (r.factorial : ℝ) :=
            Finset.sum_nonneg fun r _ => by positivity
          linarith
      _ = Real.exp (3 * lam) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hdiv : ∑' k : ℕ, lam ^ (k + R) / ((k + R).factorial : ℝ) ≤
      Real.exp (3 * lam - (R : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hchernoff (Real.exp_pos (-(R : ℝ))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add,
      show -(R : ℝ) + 3 * lam = 3 * lam - (R : ℝ) by ring] at hmul
    exact hmul
  exact hle_abs.trans hdiv

/-- Gaussian tail bound: for `β > 0` and `t > 0`,
`∫ u in Ioi t, exp (-2 β u²) ≤ exp (-2 β t²) / (4 β t)`. -/
private theorem gaussian_tail_bound {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    ∫ u in Set.Ioi t, Real.exp (-(2 * β) * u ^ 2) ≤
      Real.exp (-(2 * β) * t ^ 2) / (4 * β * t) := by
  have hint_full : Integrable (fun u : ℝ => Real.exp (-(2 * β) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity : 0 < 2 * β)
  have hint_Ioi : IntegrableOn (fun u : ℝ => Real.exp (-(2 * β) * u ^ 2)) (Set.Ioi t) volume :=
    hint_full.integrableOn
  have htend : Filter.Tendsto (fun b : ℝ => ∫ u in t..b, Real.exp (-(2 * β) * u ^ 2))
      Filter.atTop (nhds (∫ u in Set.Ioi t, Real.exp (-(2 * β) * u ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi t hint_Ioi Filter.tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop t] with b hb
  have hle_int : ∫ u in t..b, Real.exp (-(2 * β) * u ^ 2) ≤
      ∫ u in t..b, (u / t) * Real.exp (-(2 * β) * u ^ 2) := by
    refine intervalIntegral.integral_mono_on hb
      hint_full.intervalIntegrable
      (((continuous_id.div_const t).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable
        t b) fun u hu => ?_
    have h1 : (1 : ℝ) ≤ u / t := (one_le_div ht).2 hu.1
    nlinarith [Real.exp_pos (-(2 * β) * u ^ 2)]
  have hftc : ∫ u in t..b, (u / t) * Real.exp (-(2 * β) * u ^ 2) =
      (-(Real.exp (-(2 * β) * b ^ 2) / (4 * β * t))) -
        (-(Real.exp (-(2 * β) * t ^ 2) / (4 * β * t))) := by
    have hderiv : ∀ x ∈ Set.uIcc t b,
        HasDerivAt (fun u => -(Real.exp (-(2 * β) * u ^ 2) / (4 * β * t)))
          ((x / t) * Real.exp (-(2 * β) * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => -(2 * β) * u ^ 2) (-(2 * β) * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-(2 * β))
      have h2 := ((h1.exp).div_const (4 * β * t)).neg
      convert h2 using 1
      field_simp [hβ.ne', ht.ne']
      ring
    have hint2 : IntervalIntegrable (fun u => (u / t) * Real.exp (-(2 * β) * u ^ 2)) volume t b :=
      ((continuous_id.div_const t).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable t b
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2
  rw [hftc] at hle_int
  have hnn : 0 ≤ Real.exp (-(2 * β) * b ^ 2) / (4 * β * t) := by positivity
  linarith

end AnalyticHelpers

/-! ### Part 2: Error-Function and Linear-Amplification Polynomials -/

section AmplificationPolynomial

/-- Scaled error function `2 √(2 β / π) ∫_0^u e^{-2 β v²} dv`. -/
noncomputable def scaledErf (β u : ℝ) : ℝ :=
  2 * Real.sqrt (2 * β / Real.pi) * ∫ v in (0 : ℝ)..u, Real.exp (-(2 * β) * v ^ 2)

/-- Odd polynomial approximation to the scaled error function
`F_β(t) = 2 √(2 β / π) ∫_0^t e^{-2 β u²} du` on `[-2, 2]`. -/
noncomputable def erfTruncPoly (β : ℝ) (R d : ℕ) : ℝ[X] :=
  C (4 * Real.sqrt (2 * β / Real.pi) * Real.exp (-(4 * β))) *
    ∑ r ∈ Finset.range R,
      C ((4 * β) ^ r / (r.factorial : ℝ) * ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r) *
        ∑ j ∈ (Finset.range (r + 1)).filter
            (fun j : ℕ => Int.natAbs (2 * (j : ℤ) - (r : ℤ)) ≤ d),
          C (Nat.choose r j : ℝ) *
            (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).comp (C (1 / 2 : ℝ) * X)

theorem erfTruncPoly_natDegree_le (β : ℝ) (R d : ℕ) :
    (erfTruncPoly β R d).natDegree ≤ 2 * d + 1 := by
  unfold erfTruncPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hjd : Int.natAbs (2 * (j : ℤ) - (r : ℤ)) ≤ d := (Finset.mem_filter.1 hj).2
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_comp_le).trans ?_
  have h1 : (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).natDegree ≤ 2 * d + 1 :=
    (chebEvenAntideriv_natDegree_le _).trans (by omega)
  have h2 : (C (1 / 2 : ℝ) * X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  nlinarith

theorem erfTruncPoly_odd (β : ℝ) (R d : ℕ) (t : ℝ) :
    (erfTruncPoly β R d).eval (-t) = -(erfTruncPoly β R d).eval t := by
  simp only [erfTruncPoly, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum_sva,
    Polynomial.eval_comp, Polynomial.eval_X, mul_neg, chebEvenAntideriv_odd, mul_neg,
    Finset.sum_neg_distrib]

/-- Uniform approximation of `F_β(t) = 2 √(2 β / π) ∫_0^t e^{-2 β u²} du` by `erfTruncPoly β R d`
on `[-2, 2]` for `β > 0` and `1 ≤ d`. -/
theorem erfTruncPoly_approx {β : ℝ} (hβ : 0 < β) (R : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    |scaledErf β t - (erfTruncPoly β R d).eval t| ≤
      4 * Real.sqrt (2 * β / Real.pi) * Real.exp (8 * β - (R : ℝ)) +
        (8 * Real.sqrt (2 * β / Real.pi) / (d : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) := by
  unfold scaledErf
  set α : ℝ := Real.sqrt (2 * β / Real.pi)
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  set s : ℝ := t / 2
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2]⟩
  have hts : t = 2 * s := by dsimp [s]; ring
  -- Change of variable u = 2 v: ∫_0^t exp(-2 β u²) du = 2 ∫_0^s exp(-8 β v²) dv.
  have hchg : ∫ u in (0 : ℝ)..t, Real.exp (-(2 * β) * u ^ 2) =
      2 * ∫ v in (0 : ℝ)..s, Real.exp (-(4 * β)) * Real.exp (4 * β * (1 - 2 * v ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => Real.exp (-(2 * β) * u ^ 2)) (a := (0 : ℝ)) (b := s) (c := (2 : ℝ))
      (by norm_num)
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [← hts] at hcomp
    have h2 : ∫ u in (0 : ℝ)..t, Real.exp (-(2 * β) * u ^ 2) =
        2 * ∫ v in (0 : ℝ)..s, Real.exp (-(2 * β) * (2 * v) ^ 2) := by
      have hmul := congrArg (2 * ·) hcomp
      field_simp at hmul
      linarith
    rw [h2]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← Real.exp_add]
    congr 1; ring
  -- Define exact R-term Poisson integral S_R(s).
  set S_R : ℝ := 4 * α * Real.exp (-(4 * β)) *
      ∑ r ∈ Finset.range R,
        ((4 * β) ^ r / (r.factorial : ℝ)) * (∫ v in (0 : ℝ)..s, (1 - 2 * v ^ 2) ^ r)
  have hsplit : 2 * α * (∫ u in (0 : ℝ)..t, Real.exp (-(2 * β) * u ^ 2)) -
      (erfTruncPoly β R d).eval t =
      (2 * α * (∫ u in (0 : ℝ)..t, Real.exp (-(2 * β) * u ^ 2)) - S_R) +
        (S_R - (erfTruncPoly β R d).eval t) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Part A: Poisson truncation error ≤ 4 α exp (8 β - R).
    have hSR_int : S_R = 4 * α * Real.exp (-(4 * β)) *
        ∫ v in (0 : ℝ)..s,
          ∑ r ∈ Finset.range R, (4 * β * (1 - 2 * v ^ 2)) ^ r / (r.factorial : ℝ) := by
      dsimp [S_R]
      congr 1
      have hint_term : ∀ r ∈ Finset.range R, IntervalIntegrable
          (fun v : ℝ => (4 * β * (1 - 2 * v ^ 2)) ^ r / (r.factorial : ℝ)) volume 0 s :=
        fun r _ => (((continuous_const.mul (continuous_const.sub
          (continuous_const.mul (continuous_pow 2)))).pow r).div_const _).intervalIntegrable 0 s
      rw [(intervalIntegral_finset_sum (Finset.range R) hint_term).2]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [mul_pow (4 * β) (1 - 2 * v ^ 2) r]; ring
    have hdiff : 2 * α * (∫ u in (0 : ℝ)..t, Real.exp (-(2 * β) * u ^ 2)) - S_R =
        4 * α * Real.exp (-(4 * β)) *
          ∫ v in (0 : ℝ)..s,
            (Real.exp (4 * β * (1 - 2 * v ^ 2)) -
              ∑ r ∈ Finset.range R, (4 * β * (1 - 2 * v ^ 2)) ^ r / (r.factorial : ℝ)) := by
      rw [hchg, hSR_int, intervalIntegral.integral_const_mul]
      have hfac : 2 * α * (2 * (Real.exp (-(4 * β)) *
          ∫ v in (0 : ℝ)..s, Real.exp (4 * β * (1 - 2 * v ^ 2)))) =
          4 * α * Real.exp (-(4 * β)) *
            ∫ v in (0 : ℝ)..s, Real.exp (4 * β * (1 - 2 * v ^ 2)) := by ring
      rw [hfac, ← mul_sub, ← intervalIntegral.integral_sub]
      · exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub
            (continuous_const.mul (continuous_pow 2))))).intervalIntegrable 0 s
      · exact (intervalIntegral_finset_sum (Finset.range R) fun r _ =>
          (((continuous_const.mul (continuous_const.sub
            (continuous_const.mul (continuous_pow 2)))).pow r).div_const _).intervalIntegrable
            0 s).1
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * α * Real.exp (-(4 * β)))]
    have hint_le : |∫ v in (0 : ℝ)..s,
          (Real.exp (4 * β * (1 - 2 * v ^ 2)) -
            ∑ r ∈ Finset.range R, (4 * β * (1 - 2 * v ^ 2)) ^ r / (r.factorial : ℝ))| ≤
        Real.exp (3 * (4 * β) - (R : ℝ)) * |s - 0| := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun v : ℝ => Real.exp (4 * β * (1 - 2 * v ^ 2)) -
          ∑ r ∈ Finset.range R, (4 * β * (1 - 2 * v ^ 2)) ^ r / (r.factorial : ℝ))
        (a := (0 : ℝ)) (b := s) (C := Real.exp (3 * (4 * β) - (R : ℝ))) fun v hv => by
          have hv_Icc : v ∈ Set.Icc (-1 : ℝ) 1 := by
            rcases le_total 0 s with h0s | hs0
            · rw [Set.uIoc_of_le h0s] at hv
              exact ⟨by linarith [hv.1], by linarith [hv.2, hs.2]⟩
            · rw [Set.uIoc_of_ge hs0] at hv
              exact ⟨by linarith [hv.1, hs.1], by linarith [hv.2]⟩
          have hbd : |4 * β * (1 - 2 * v ^ 2)| ≤ 4 * β := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * β)]
            have hv1 : |1 - 2 * v ^ 2| ≤ 1 := by
              rw [abs_le]; constructor <;> nlinarith [hv_Icc.1, hv_Icc.2]
            nlinarith
          rw [Real.norm_eq_abs]
          exact exp_taylor_tail_bound (by positivity : 0 < 4 * β) hbd R
      rwa [Real.norm_eq_abs] at hnorm
    have hs_le1 : |s - 0| ≤ 1 := by
      rw [sub_zero, abs_le]; exact hs
    calc 4 * α * Real.exp (-(4 * β)) *
          |∫ v in (0 : ℝ)..s,
            (Real.exp (4 * β * (1 - 2 * v ^ 2)) -
              ∑ r ∈ Finset.range R, (4 * β * (1 - 2 * v ^ 2)) ^ r / (r.factorial : ℝ))|
        ≤ 4 * α * Real.exp (-(4 * β)) * (Real.exp (3 * (4 * β) - (R : ℝ)) * |s - 0|) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ 4 * α * Real.exp (-(4 * β)) * (Real.exp (3 * (4 * β) - (R : ℝ)) * 1) := by
          gcongr
      _ = 4 * α * Real.exp (8 * β - (R : ℝ)) := by
          rw [mul_one, mul_assoc, ← Real.exp_add]
          congr 2; ring
  · -- Part B: Binomial–Chebyshev truncation error ≤ (8 α / d) exp (-d² / (2 R)).
    have hpoly_val : (erfTruncPoly β R d).eval t =
        4 * α * Real.exp (-(4 * β)) *
          ∑ r ∈ Finset.range R,
            ((4 * β) ^ r / (r.factorial : ℝ)) *
              (((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
                ∑ j ∈ (Finset.range (r + 1)).filter
                    (fun j : ℕ => Int.natAbs (2 * (j : ℤ) - (r : ℤ)) ≤ d),
                  (Nat.choose r j : ℝ) *
                    (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s) := by
      simp only [erfTruncPoly, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum_sva,
        Polynomial.eval_comp, Polynomial.eval_X, α]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hs_eq : (1 / 2 : ℝ) * t = s := by dsimp [s]; ring
      rw [hs_eq]; ring
    have hint_exact : ∀ r : ℕ,
        ∫ v in (0 : ℝ)..s, (1 - 2 * v ^ 2) ^ r =
          ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
            ∑ j ∈ Finset.range (r + 1),
              (Nat.choose r j : ℝ) *
                (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s := by
      intro r
      have hcongr : ∫ v in (0 : ℝ)..s, (1 - 2 * v ^ 2) ^ r =
          ∫ v in (0 : ℝ)..s,
            ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
              ∑ j ∈ Finset.range (r + 1),
                (Nat.choose r j : ℝ) *
                  (Chebyshev.T ℝ (2 * (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℤ))).eval v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        have hv_Icc : v ∈ Set.Icc (-1 : ℝ) 1 := by
          rcases le_total 0 s with h0s | hs0
          · rw [Set.uIcc_of_le h0s] at hv
            exact ⟨by linarith [hv.1], by linarith [hv.2, hs.2]⟩
          · rw [Set.uIcc_of_ge hs0] at hv
            exact ⟨by linarith [hv.1, hs.1], by linarith [hv.2]⟩
        exact one_sub_two_sq_pow_eq r hv_Icc
      rw [hcongr, intervalIntegral.integral_const_mul,
        (intervalIntegral_finset_sum (Finset.range (r + 1))
          (f := fun j v => (Nat.choose r j : ℝ) *
            (Chebyshev.T ℝ (2 * (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℤ))).eval v)
          fun j _ => (continuous_const.mul (continuous_iff_continuousAt.2 fun v =>
            ((Chebyshev.T ℝ _).hasDerivAt v).continuousAt)).intervalIntegrable 0 s).2]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_chebyshev_T_even]
    have hdiff_r : ∀ r ∈ Finset.range R,
        |(∫ v in (0 : ℝ)..s, (1 - 2 * v ^ 2) ^ r) -
            ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
              ∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => Int.natAbs (2 * (j : ℤ) - (r : ℤ)) ≤ d),
                (Nat.choose r j : ℝ) *
                  (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s| ≤
          (2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) := by
      intro r hrR
      have hr_lt : r < R := Finset.mem_range.1 hrR
      rw [hint_exact r, ← mul_sub]
      have hsplit_sum := (Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1))
        (fun j : ℕ => Int.natAbs (2 * (j : ℤ) - (r : ℤ)) ≤ d)
        (fun j => (Nat.choose r j : ℝ) *
          (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s)).symm
      rw [hsplit_sum, add_sub_cancel_left]
      simp only [not_le]
      rcases eq_or_ne r 0 with rfl | hr0
      · have hempty : ((Finset.range (0 + 1)).filter
            (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - ((0 : ℕ) : ℤ)))) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          intro ⟨hj, hgt⟩
          have hj0 : j = 0 := by omega
          subst hj0; simp at hgt
        rw [hempty, Finset.sum_empty, mul_zero, abs_zero]
        positivity
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr0
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ r)⁻¹),
          abs_pow, abs_neg, abs_one, one_pow, mul_one]
        calc ((2 : ℝ) ^ r)⁻¹ *
              |∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
                (Nat.choose r j : ℝ) *
                  (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s|
            ≤ ((2 : ℝ) ^ r)⁻¹ *
                ∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
                |(Nat.choose r j : ℝ) *
                  (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ ((2 : ℝ) ^ r)⁻¹ *
                ∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
                (Nat.choose r j : ℝ) * (1 / (d : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
              have hgt : d < Int.natAbs (2 * (j : ℤ) - (r : ℤ)) := (Finset.mem_filter.1 hj).2
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have h1 : |(chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s| ≤
                  1 / (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℝ) :=
                abs_chebEvenAntideriv_le (by omega) hs
              have h2 : 1 / (Int.natAbs (2 * (j : ℤ) - (r : ℤ)) : ℝ) ≤ 1 / (d : ℝ) :=
                one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega))
                  (by exact_mod_cast le_of_lt hgt)
              exact h1.trans h2
          _ = (1 / (d : ℝ)) * (((2 : ℝ) ^ r)⁻¹ *
                ∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => d < Int.natAbs (2 * (j : ℤ) - (r : ℤ))),
                (Nat.choose r j : ℝ)) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ (1 / (d : ℝ)) * (2 * Real.exp (-((d : ℝ) ^ 2 / (2 * (r : ℝ))))) :=
              mul_le_mul_of_nonneg_left (binom_tail_bound hr1) (by positivity)
          _ ≤ (1 / (d : ℝ)) * (2 * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)) (by positivity)
              rw [neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (sq_nonneg _)
                (by positivity : 0 < 2 * (r : ℝ)) (by exact_mod_cast Nat.mul_le_mul_left 2 hr_lt.le)
          _ = (2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) := by ring
    rw [hpoly_val]
    dsimp [S_R]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 4 * α * Real.exp (-(4 * β)))]
    have hsum_le : |∑ r ∈ Finset.range R,
        (((4 * β) ^ r / (r.factorial : ℝ)) * (∫ v in (0 : ℝ)..s, (1 - 2 * v ^ 2) ^ r) -
          ((4 * β) ^ r / (r.factorial : ℝ)) *
            (((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ r *
              ∑ j ∈ (Finset.range (r + 1)).filter
                  (fun j : ℕ => Int.natAbs (2 * (j : ℤ) - (r : ℤ)) ≤ d),
                (Nat.choose r j : ℝ) *
                  (chebEvenAntideriv (Int.natAbs (2 * (j : ℤ) - (r : ℤ)))).eval s))| ≤
        (∑ r ∈ Finset.range R, (4 * β) ^ r / (r.factorial : ℝ)) *
          ((2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ))))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hrR => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 * β) ^ r / (r.factorial : ℝ))]
      exact mul_le_mul_of_nonneg_left (hdiff_r r hrR) (by positivity)
    have hexp_sum : ∑ r ∈ Finset.range R, (4 * β) ^ r / (r.factorial : ℝ) ≤ Real.exp (4 * β) :=
      Real.sum_le_exp_of_nonneg (by positivity) R
    calc 4 * α * Real.exp (-(4 * β)) * _
        ≤ 4 * α * Real.exp (-(4 * β)) *
            ((∑ r ∈ Finset.range R, (4 * β) ^ r / (r.factorial : ℝ)) *
              ((2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 4 * α * Real.exp (-(4 * β)) *
            (Real.exp (4 * β) * ((2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))))) := by
          gcongr
      _ = (8 * α / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) := by
          have h1 : Real.exp (-(4 * β)) * Real.exp (4 * β) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc 4 * α * Real.exp (-(4 * β)) *
                (Real.exp (4 * β) * ((2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ))))))
              = 4 * α * (Real.exp (-(4 * β)) * Real.exp (4 * β)) *
                  ((2 / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ))))) := by ring
            _ = (8 * α / (d : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (2 * (R : ℝ)))) := by
                  rw [h1]; ring

private theorem scaledErf_full {β : ℝ} (hβ : 0 < β) :
    2 * Real.sqrt (2 * β / Real.pi) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(2 * β) * v ^ 2) = 1 := by
  rw [integral_gaussian_Ioi (2 * β)]
  rw [show 2 * Real.sqrt (2 * β / Real.pi) * (Real.sqrt (Real.pi / (2 * β)) / 2) =
      Real.sqrt (2 * β / Real.pi) * Real.sqrt (Real.pi / (2 * β)) by ring,
    ← Real.sqrt_mul (by positivity)]
  have hprod : (2 * β / Real.pi) * (Real.pi / (2 * β)) = 1 := by
    field_simp [hβ.ne', Real.pi_pos.ne']
  rw [hprod, Real.sqrt_one]

theorem scaledErf_odd (β u : ℝ) : scaledErf β (-u) = -scaledErf β u := by
  dsimp [scaledErf]
  have h := intervalIntegral.integral_comp_neg (f := fun v => Real.exp (-(2 * β) * v ^ 2))
    (a := (0 : ℝ)) (b := u)
  simp only [neg_zero, neg_sq] at h
  rw [intervalIntegral.integral_symm (-u) 0, ← h]; ring

theorem scaledErf_range {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) :
    0 ≤ scaledErf β u ∧ scaledErf β u ≤ 1 := by
  constructor
  · exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hu fun _ _ => (Real.exp_pos _).le)
  · rw [← scaledErf_full hβ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le hu]
    refine setIntegral_mono_set (integrable_exp_neg_mul_sq (by positivity)).integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hv => hv.1)

theorem scaledErf_mono {β a b : ℝ} (hab : a ≤ b) :
    scaledErf β a ≤ scaledErf β b := by
  dsimp [scaledErf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcont : Continuous (fun v : ℝ => Real.exp (-(2 * β) * v ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun v : ℝ => Real.exp (-(2 * β) * v ^ 2)) (a := (0 : ℝ)) (b := a) (c := b)
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
  have hnn : 0 ≤ ∫ v in a..b, Real.exp (-(2 * β) * v ^ 2) :=
    intervalIntegral.integral_nonneg hab fun _ _ => (Real.exp_pos _).le
  linarith

theorem scaledErf_tail {β w u : ℝ} (hβ : 0 < β) (hw : 0 < w)
    (hbw : 1 < β * w ^ 2) (hu : w ≤ u) :
    1 - Real.exp (-(2 * β) * w ^ 2) ≤ scaledErf β u := by
  have hu_pos : 0 < u := lt_of_lt_of_le hw hu
  have hint : IntegrableOn (fun v : ℝ => Real.exp (-(2 * β) * v ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * β)).integrableOn
  have hsplit_Ioi : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(2 * β) * v ^ 2)) =
      (∫ v in (0 : ℝ)..u, Real.exp (-(2 * β) * v ^ 2)) +
        ∫ v in Set.Ioi u, Real.exp (-(2 * β) * v ^ 2) := by
    rw [intervalIntegral.integral_of_le hu_pos.le]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 u ∪ Set.Ioi u :=
      (Set.Ioc_union_Ioi_eq_Ioi hu_pos.le).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hu_pos.le))]
  have h1mF : 1 - scaledErf β u =
      2 * Real.sqrt (2 * β / Real.pi) * ∫ v in Set.Ioi u, Real.exp (-(2 * β) * v ^ 2) := by
    dsimp [scaledErf]; rw [← scaledErf_full hβ, hsplit_Ioi]; ring
  have hα_le : Real.sqrt (2 * β / Real.pi) ≤ Real.sqrt β := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hfac : 2 * Real.sqrt (2 * β / Real.pi) / (4 * β * u) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1_lt : 1 < w * Real.sqrt β := by
      have : 1 < (w * Real.sqrt β) ^ 2 := by rw [mul_pow, Real.sq_sqrt hβ.le]; linarith
      nlinarith [mul_nonneg hw.le (Real.sqrt_nonneg β)]
    have h1u : 1 ≤ u * Real.sqrt β := by nlinarith [Real.sqrt_nonneg β]
    have h2 : Real.sqrt β ≤ (u * Real.sqrt β) * Real.sqrt β :=
      le_mul_of_one_le_left (Real.sqrt_nonneg β) h1u
    rw [mul_assoc, Real.mul_self_sqrt hβ.le, mul_comm u β] at h2
    nlinarith [Real.sqrt_nonneg β]
  have htail_u : 2 * Real.sqrt (2 * β / Real.pi) * ∫ v in Set.Ioi u, Real.exp (-(2 * β) * v ^ 2) ≤
      Real.exp (-(2 * β) * w ^ 2) := by
    have hg := gaussian_tail_bound hβ hu_pos
    have hwu : w ^ 2 ≤ u ^ 2 := by nlinarith
    have hexp_u : Real.exp (-(2 * β) * u ^ 2) ≤ Real.exp (-(2 * β) * w ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc 2 * Real.sqrt (2 * β / Real.pi) * ∫ v in Set.Ioi u, Real.exp (-(2 * β) * v ^ 2)
        ≤ 2 * Real.sqrt (2 * β / Real.pi) * (Real.exp (-(2 * β) * u ^ 2) / (4 * β * u)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (2 * Real.sqrt (2 * β / Real.pi) / (4 * β * u)) * Real.exp (-(2 * β) * u ^ 2) := by ring
      _ ≤ 1 * Real.exp (-(2 * β) * w ^ 2) :=
          mul_le_mul hfac hexp_u (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-(2 * β) * w ^ 2) := one_mul _
  linarith

end AmplificationPolynomial

end Papers.arxiv_2502_13630
