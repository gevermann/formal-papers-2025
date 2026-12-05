module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Gabriella Escobar, Valentin Garcia,
   Anastasiia Minenkova, "Early State Exclusion in 7-Qubit Spin Chains", arXiv:2507.18767 (v1),
   https://arxiv.org/abs/2507.18767. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2507_18767.SpinChain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infinite Family with ESE, Centered Corollary, Conjecture, and Figure Examples

Formalization of Sections 3.2, 3.3 (centered corollary for the ESE family), and 4 of Escobar,
Garcia, and Minenkova, *Early State Exclusion in 7-Qubit Spin Chains* (`arXiv:2507.18767v1`),
under standard Lean axioms:

1. **Section 3.2 (Theorem 3.4)**: the `7 × 7` persymmetric Jacobi matrix realizing PST with
   spectrum `{0, ±(2m + 1), ±(2m + 2), ±(2m + 3)}` (`m ≥ 1`) exhibits ESE at exactly `2m` times
   in `(0, π)`. Here the upper bound `≤ 2m` is proved via the degree-`(2m + 3)` Chebyshev
   polynomial `withESEChebPoly m` divisible by `(X + 1)^3`, and the lower bound `≥ 2m` uses
   sign alternation across the `2m + 1` test points `k π / (2m + 2)` (`0 ≤ k ≤ 2m`).
2. **Section 3.3 (Centered Corollary)**: affine rescaling `c • J + μ • 1` (`c > 0`) preserves ESE
   and the exact count of `2m` ESE times.
3. **Section 4 (Conjecture and Figure Examples)**: formalization of `SevenQubitESEConjecture` and
   proofs of the five concrete spectra from Figures 2, 3, 6, 7, and 8 (`{0, ±1, ±2, ±3}` and
   `{0, ±1, ±4, ±7}` without ESE; `{0, ±3, ±4, ±5}` with exact `2` ESE times; `{0, ±3, ±6, ±11}`
   and `{0, ±3, ±4, ±9}` with ESE).
-/

@[expose] public section

namespace Papers.arxiv_2507_18767

open Matrix Polynomial
open scoped BigOperators

/-! ### 1. Explicit Amplitude, Chebyshev Quotient, and Upper Bound on ESE Times -/

section WithESEChebyshev

private lemma withESE_ordered (m : ℕ) :
    (0 : ℝ) < (2 * m + 1 : ℝ) ∧ (2 * m + 1 : ℝ) < (2 * m + 2 : ℝ) ∧
      (2 * m + 2 : ℝ) < (2 * m + 3 : ℝ) := by
  refine ⟨by positivity, by linarith, by linarith⟩

/-- Explicit simplified formula for the first-qubit survival amplitude `amp7` on the ESE family
`{0, ±(2m + 1), ±(2m + 2), ±(2m + 3)}`. -/
theorem amp7_withESE_eq {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) t =
      (2 * (4 * m + 5 : ℝ) * (4 * m + 3) +
          (4 * m + 5) * (m + 1) * (2 * m + 3) ^ 2 * Real.cos ((2 * m + 1 : ℝ) * t) +
          2 * (4 * m ^ 2 + 8 * m + 3) ^ 2 * Real.cos ((2 * m + 2 : ℝ) * t) +
          (2 * m + 1) ^ 2 * (4 * m ^ 2 + 7 * m + 3) * Real.cos ((2 * m + 3 : ℝ) * t)) /
        (32 * (m + 1 : ℝ) ^ 2 * (2 * m ^ 2 + 4 * m + 3)) := by
  rw [amp7_def]
  have hden1 : 2 * (2 * (m : ℝ) + 2) ^ 2 * ((2 * (m : ℝ) + 3) ^ 2 - (2 * (m : ℝ) + 1) ^ 2) *
      ((2 * (m : ℝ) + 1) ^ 2 - (2 * (m : ℝ) + 2) ^ 2 + (2 * (m : ℝ) + 3) ^ 2) ≠ 0 := by
    have h3 : (2 * (m : ℝ) + 3) ^ 2 - (2 * (m : ℝ) + 1) ^ 2 = 8 * ((m : ℝ) + 1) := by ring
    have h4 : (2 * (m : ℝ) + 1) ^ 2 - (2 * (m : ℝ) + 2) ^ 2 + (2 * (m : ℝ) + 3) ^ 2 =
        2 * (2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 3) := by ring
    rw [h3, h4]
    positivity
  have hden2 : 32 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 3) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  ring

/-- Chebyshev polynomial representation `P(x)` satisfying `P(cos t) = amp7 (2m+1) (2m+2) (2m+3) t`.
-/
noncomputable def withESEChebPoly (m : ℕ) : ℝ[X] :=
  C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 0) +
    C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 1) *
      Polynomial.Chebyshev.T ℝ (2 * m + 1) +
    C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 2) *
      Polynomial.Chebyshev.T ℝ (2 * m + 2) +
    C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 3) *
      Polynomial.Chebyshev.T ℝ (2 * m + 3)

/-- Definitional expansion of `withESEChebPoly`. -/
theorem withESEChebPoly_def (m : ℕ) :
    withESEChebPoly m =
      C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 0) +
        C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 1) *
          Polynomial.Chebyshev.T ℝ (2 * m + 1) +
        C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 2) *
          Polynomial.Chebyshev.T ℝ (2 * m + 2) +
        C (coeff7 (2 * m + 1) (2 * m + 2) (2 * m + 3) 3) *
          Polynomial.Chebyshev.T ℝ (2 * m + 3) := rfl

/-- Evaluating `withESEChebPoly m` at `cos t` recovers `amp7 (2m + 1) (2m + 2) (2m + 3) t`. -/
theorem eval_cos_withESEChebPoly (m : ℕ) (t : ℝ) :
    (withESEChebPoly m).eval (Real.cos t) =
      amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) t := by
  obtain ⟨hx, hxy, hyz⟩ := withESE_ordered m
  rw [withESEChebPoly_def, amp7_eq_sum_coeff7 hx hxy hyz]
  simp only [eval_add, eval_mul, eval_C, Polynomial.Chebyshev.T_real_cos]
  push_cast
  ring

private lemma coeff7_three_pos {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < coeff7 x y z 3 := by
  rw [coeff7_three_eq hx hxy hyz]
  have hy : 0 < y := hx.trans hxy
  have hD : 0 < x ^ 2 - y ^ 2 + z ^ 2 := by nlinarith
  have hyx : 0 < y ^ 2 - x ^ 2 := by nlinarith
  have hzx : 0 < z ^ 2 - x ^ 2 := by nlinarith
  positivity

private lemma degree_C_mul_T_le (c : ℝ) (n : ℕ) :
    (C c * Polynomial.Chebyshev.T ℝ (n : ℤ)).degree ≤ (n : WithBot ℕ) := by
  refine (degree_mul_le _ _).trans ?_
  calc
    (C c).degree + (Polynomial.Chebyshev.T ℝ (n : ℤ)).degree
        ≤ 0 + (n : WithBot ℕ) := by
          refine add_le_add degree_C_le ?_
          rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
    _ = (n : WithBot ℕ) := zero_add _

private lemma degree_withESEChebPoly (m : ℕ) :
    (withESEChebPoly m).degree = ((2 * m + 3 : ℕ) : WithBot ℕ) := by
  obtain ⟨hx, hxy, hyz⟩ := withESE_ordered m
  have hc3 : coeff7 (2 * m + 1 : ℝ) (2 * m + 2) (2 * m + 3) 3 ≠ 0 :=
    (coeff7_three_pos hx hxy hyz).ne'
  let p0 : ℝ[X] := C (coeff7 (2 * m + 1 : ℝ) (2 * m + 2) (2 * m + 3) 0)
  let p1 : ℝ[X] := C (coeff7 (2 * m + 1 : ℝ) (2 * m + 2) (2 * m + 3) 1) *
    Polynomial.Chebyshev.T ℝ (2 * m + 1)
  let p2 : ℝ[X] := C (coeff7 (2 * m + 1 : ℝ) (2 * m + 2) (2 * m + 3) 2) *
    Polynomial.Chebyshev.T ℝ (2 * m + 2)
  let p3 : ℝ[X] := C (coeff7 (2 * m + 1 : ℝ) (2 * m + 2) (2 * m + 3) 3) *
    Polynomial.Chebyshev.T ℝ (2 * m + 3)
  have hdeg0 : p0.degree ≤ ((2 * m + 2 : ℕ) : WithBot ℕ) :=
    degree_C_le.trans (by exact_mod_cast Nat.zero_le (2 * m + 2))
  have hdeg1 : p1.degree ≤ ((2 * m + 2 : ℕ) : WithBot ℕ) :=
    (degree_C_mul_T_le _ (2 * m + 1)).trans (Nat.cast_le.mpr (by omega))
  have hdeg2 : p2.degree ≤ ((2 * m + 2 : ℕ) : WithBot ℕ) := by
    exact_mod_cast degree_C_mul_T_le _ (2 * m + 2)
  have hdeg3 : p3.degree = ((2 * m + 3 : ℕ) : WithBot ℕ) := by
    rw [show p3 = C (coeff7 (2 * m + 1 : ℝ) (2 * m + 2) (2 * m + 3) 3) *
        Polynomial.Chebyshev.T ℝ (2 * m + 3) from rfl,
      degree_C_mul hc3, Polynomial.Chebyshev.degree_T,
      show (2 * (m : ℤ) + 3) = ((2 * m + 3 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  have hdeg012 : (p0 + p1 + p2).degree < p3.degree := by
    have hle : (p0 + p1 + p2).degree ≤ ((2 * m + 2 : ℕ) : WithBot ℕ) :=
      (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le hdeg0 hdeg1)) hdeg2)
    refine hle.trans_lt ?_
    rw [hdeg3]
    exact Nat.cast_lt.mpr (by omega)
  rw [withESEChebPoly_def]
  change (p0 + p1 + p2 + p3).degree = ↑(2 * m + 3)
  rw [degree_add_eq_right_of_degree_lt hdeg012, hdeg3]

/-- `withESEChebPoly m` is nonzero for every `m : ℕ`. -/
theorem withESEChebPoly_ne_zero (m : ℕ) : withESEChebPoly m ≠ 0 := by
  intro h0
  have hdeg := degree_withESEChebPoly m
  rw [h0, degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

/-- The degree of `withESEChebPoly m` is `2 * m + 3` for every `m : ℕ`. -/
theorem natDegree_withESEChebPoly (m : ℕ) :
    (withESEChebPoly m).natDegree = 2 * m + 3 := by
  exact natDegree_eq_of_degree_eq_some (degree_withESEChebPoly m)

private lemma coeff7_alt_sum_zero {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 0 - coeff7 x y z 1 + coeff7 x y z 2 - coeff7 x y z 3 = 0 := by
  rw [coeff7_zero_eq hx hxy hyz, coeff7_one_eq hx hxy hyz, coeff7_two_eq hx hxy hyz,
    coeff7_three_eq hx hxy hyz]
  have hy : 0 < y := hx.trans hxy
  have hzx : z ^ 2 - x ^ 2 ≠ 0 := (by nlinarith : 0 < z ^ 2 - x ^ 2).ne'
  have hD : x ^ 2 - y ^ 2 + z ^ 2 ≠ 0 := (by nlinarith : 0 < x ^ 2 - y ^ 2 + z ^ 2).ne'
  field_simp [hy.ne', hzx, hD]
  ring

private lemma coeff7_alt_sum_sq {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 1 * x ^ 2 - coeff7 x y z 2 * y ^ 2 + coeff7 x y z 3 * z ^ 2 = 0 := by
  rw [coeff7_one_eq hx hxy hyz, coeff7_two_eq hx hxy hyz, coeff7_three_eq hx hxy hyz]
  have hy : 0 < y := hx.trans hxy
  have hzx : z ^ 2 - x ^ 2 ≠ 0 := (by nlinarith : 0 < z ^ 2 - x ^ 2).ne'
  have hD : x ^ 2 - y ^ 2 + z ^ 2 ≠ 0 := (by nlinarith : 0 < x ^ 2 - y ^ 2 + z ^ 2).ne'
  field_simp [hy.ne', hzx, hD]
  ring

private lemma coeff7_alt_sum_pow_four {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 1 * x ^ 4 - coeff7 x y z 2 * y ^ 4 + coeff7 x y z 3 * z ^ 4 = 0 := by
  rw [coeff7_one_eq hx hxy hyz, coeff7_two_eq hx hxy hyz, coeff7_three_eq hx hxy hyz]
  have hy : 0 < y := hx.trans hxy
  have hzx : z ^ 2 - x ^ 2 ≠ 0 := (by nlinarith : 0 < z ^ 2 - x ^ 2).ne'
  have hD : x ^ 2 - y ^ 2 + z ^ 2 ≠ 0 := (by nlinarith : 0 < x ^ 2 - y ^ 2 + z ^ 2).ne'
  field_simp [hy.ne', hzx, hD]
  ring

private noncomputable def quadPoly (a b c : ℝ) : ℝ[X] :=
  C a + C b * (X + 1) + C c * (X + 1) ^ 2

private lemma quadPoly_zero : quadPoly 0 0 0 = 0 := by
  simp [quadPoly]

private lemma quadPoly_rec_identity (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    (2 * (X + 1) - 2) * quadPoly a₁ b₁ c₁ - quadPoly a₀ b₀ c₀ - quadPoly a₂ b₂ c₂ =
      quadPoly (-2 * a₁ - a₀ - a₂) (2 * a₁ - 2 * b₁ - b₀ - b₂)
        (2 * b₁ - 2 * c₁ - c₀ - c₂) + C (2 * c₁) * (X + 1) ^ 3 := by
  simp only [quadPoly, C_sub, C_mul, C_neg, C_ofNat]
  ring

private lemma quadPoly_lin_comb (d₀ d₁ d₂ d₃ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) :
    C d₀ + C d₁ * quadPoly a₁ b₁ c₁ + C d₂ * quadPoly a₂ b₂ c₂ +
        C d₃ * quadPoly a₃ b₃ c₃ =
      quadPoly (d₀ + d₁ * a₁ + d₂ * a₂ + d₃ * a₃)
        (d₁ * b₁ + d₂ * b₂ + d₃ * b₃) (d₁ * c₁ + d₂ * c₂ + d₃ * c₃) := by
  simp only [quadPoly, C_add, C_mul]
  ring

private noncomputable def chebRemAtNegOne (n : ℕ) : ℝ[X] :=
  quadPoly ((-1 : ℝ) ^ n) (-((-1 : ℝ) ^ n * (n : ℝ) ^ 2))
    ((-1 : ℝ) ^ n * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6))

private lemma x_add_one_cube_dvd_T_sub (n : ℕ) :
    (X + 1 : ℝ[X]) ^ 3 ∣ Polynomial.Chebyshev.T ℝ (n : ℤ) - chebRemAtNegOne n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero]
    simp [chebRemAtNegOne, quadPoly]
  | one =>
    rw [Nat.cast_one, Polynomial.Chebyshev.T_one]
    have hrem : chebRemAtNegOne 1 = X := by
      simp [chebRemAtNegOne, quadPoly]
    rw [hrem, sub_self]
    exact dvd_zero _
  | more n h₀ h₁ =>
    obtain ⟨q₀, hq₀⟩ := h₀
    obtain ⟨q₁, hq₁⟩ := h₁
    have hT₀ : Polynomial.Chebyshev.T ℝ (n : ℤ) = chebRemAtNegOne n + (X + 1) ^ 3 * q₀ := by
      linear_combination hq₀
    have hT₁ : Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) =
        chebRemAtNegOne (n + 1) + (X + 1) ^ 3 * q₁ := by
      linear_combination hq₁
    have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
        (2 * (X + 1) - 2) * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (n : ℤ) := by
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.T_add_two]
      push_cast
      ring
    set s : ℝ := (-1 : ℝ) ^ n
    set k : ℝ := (n : ℝ)
    have h0_eq : -2 * (-s) - s - s = 0 := by ring
    have h1_eq : 2 * (-s) - 2 * (-(-s * (k + 1) ^ 2)) - (-(s * k ^ 2)) -
        (-(s * (k + 2) ^ 2)) = 0 := by ring
    have h2_eq : 2 * (-(-s * (k + 1) ^ 2)) -
        2 * (-s * ((k + 1) ^ 2 * ((k + 1) ^ 2 - 1) / 6)) -
        s * (k ^ 2 * (k ^ 2 - 1) / 6) - s * ((k + 2) ^ 2 * ((k + 2) ^ 2 - 1) / 6) = 0 := by
      ring
    have hpow1 : (-1 : ℝ) ^ (n + 1) = -s := by rw [pow_succ]; ring
    have hpow2 : (-1 : ℝ) ^ (n + 2) = s := by rw [pow_succ, pow_succ]; ring
    have hstep : (2 * (X + 1) - 2) * chebRemAtNegOne (n + 1) - chebRemAtNegOne n -
        chebRemAtNegOne (n + 2) =
        C (2 * (-s * ((k + 1) ^ 2 * ((k + 1) ^ 2 - 1) / 6))) * (X + 1) ^ 3 := by
      rw [chebRemAtNegOne, chebRemAtNegOne, chebRemAtNegOne, hpow1, hpow2]
      push_cast
      rw [quadPoly_rec_identity, h0_eq, h1_eq, h2_eq, quadPoly_zero, zero_add]
    have hdiff : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) - chebRemAtNegOne (n + 2) =
        (X + 1) ^ 3 * (C (2 * (-s * ((k + 1) ^ 2 * ((k + 1) ^ 2 - 1) / 6))) +
          (2 * (X + 1) - 2) * q₁ - q₀) := by
      rw [hrec, hT₀, hT₁]
      linear_combination hstep
    exact ⟨_, hdiff⟩

/-- `(X + 1) ^ 3` divides `withESEChebPoly m` in `ℝ[X]`. -/
theorem x_add_one_cube_dvd_withESEChebPoly (m : ℕ) :
    (X + 1 : ℝ[X]) ^ 3 ∣ withESEChebPoly m := by
  obtain ⟨hx, hxy, hyz⟩ := withESE_ordered m
  set x : ℝ := 2 * m + 1
  set y : ℝ := 2 * m + 2
  set z : ℝ := 2 * m + 3
  have h1 := (x_add_one_cube_dvd_T_sub (2 * m + 1)).mul_left (C (coeff7 x y z 1))
  have h2 := (x_add_one_cube_dvd_T_sub (2 * m + 2)).mul_left (C (coeff7 x y z 2))
  have h3 := (x_add_one_cube_dvd_T_sub (2 * m + 3)).mul_left (C (coeff7 x y z 3))
  have hsum_dvd := (h1.add h2).add h3
  have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow]; norm_num
  have hpow2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow]; norm_num
  have hpow3 : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow]; norm_num
  have h0 : coeff7 x y z 0 - coeff7 x y z 1 + coeff7 x y z 2 - coeff7 x y z 3 = 0 :=
    coeff7_alt_sum_zero hx hxy hyz
  have hsq : coeff7 x y z 1 * x ^ 2 - coeff7 x y z 2 * y ^ 2 + coeff7 x y z 3 * z ^ 2 = 0 :=
    coeff7_alt_sum_sq hx hxy hyz
  have h4 : coeff7 x y z 1 * x ^ 4 - coeff7 x y z 2 * y ^ 4 + coeff7 x y z 3 * z ^ 4 = 0 :=
    coeff7_alt_sum_pow_four hx hxy hyz
  have hrem_zero : C (coeff7 x y z 0) + C (coeff7 x y z 1) * chebRemAtNegOne (2 * m + 1) +
      C (coeff7 x y z 2) * chebRemAtNegOne (2 * m + 2) +
      C (coeff7 x y z 3) * chebRemAtNegOne (2 * m + 3) = 0 := by
    simp only [chebRemAtNegOne, hpow1, hpow2, hpow3]
    push_cast
    change C (coeff7 x y z 0) +
        C (coeff7 x y z 1) * quadPoly (-1) (-(-1 * x ^ 2)) (-1 * (x ^ 2 * (x ^ 2 - 1) / 6)) +
        C (coeff7 x y z 2) * quadPoly 1 (-(1 * y ^ 2)) (1 * (y ^ 2 * (y ^ 2 - 1) / 6)) +
        C (coeff7 x y z 3) * quadPoly (-1) (-(-1 * z ^ 2)) (-1 * (z ^ 2 * (z ^ 2 - 1) / 6)) = 0
    rw [quadPoly_lin_comb]
    have ha : coeff7 x y z 0 + coeff7 x y z 1 * (-1) + coeff7 x y z 2 * 1 +
        coeff7 x y z 3 * (-1) = 0 := by linarith
    have hb : coeff7 x y z 1 * -(-1 * x ^ 2) + coeff7 x y z 2 * -(1 * y ^ 2) +
        coeff7 x y z 3 * -(-1 * z ^ 2) = 0 := by linarith
    have hc : coeff7 x y z 1 * (-1 * (x ^ 2 * (x ^ 2 - 1) / 6)) +
        coeff7 x y z 2 * (1 * (y ^ 2 * (y ^ 2 - 1) / 6)) +
        coeff7 x y z 3 * (-1 * (z ^ 2 * (z ^ 2 - 1) / 6)) = 0 := by linarith
    rw [ha, hb, hc, quadPoly_zero]
  have heq : withESEChebPoly m =
      C (coeff7 x y z 1) *
          (Polynomial.Chebyshev.T ℝ (2 * m + 1) - chebRemAtNegOne (2 * m + 1)) +
        C (coeff7 x y z 2) *
          (Polynomial.Chebyshev.T ℝ (2 * m + 2) - chebRemAtNegOne (2 * m + 2)) +
        C (coeff7 x y z 3) *
          (Polynomial.Chebyshev.T ℝ (2 * m + 3) - chebRemAtNegOne (2 * m + 3)) := by
    rw [withESEChebPoly_def]
    linear_combination hrem_zero
  rw [heq]
  exact hsum_dvd

/-- For every `m : ℕ`, `amp7 (2m + 1) (2m + 2) (2m + 3)` has finitely many roots in `(0, π)`,
and at most `2m` of them. -/
theorem amp7_withESE_roots_ncard_le (m : ℕ) :
    {t ∈ Set.Ioo 0 Real.pi |
        amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) t = 0}.Finite ∧
      {t ∈ Set.Ioo 0 Real.pi |
        amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) t = 0}.ncard ≤ 2 * m := by
  obtain ⟨Q, hQ⟩ := x_add_one_cube_dvd_withESEChebPoly m
  have hP0 : withESEChebPoly m ≠ 0 := withESEChebPoly_ne_zero m
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hP0)
  have hX1_monic : (X + 1 : ℝ[X]).Monic := by
    rw [← C_1]; exact monic_X_add_C 1
  have hX1_cube_ne : (X + 1 : ℝ[X]) ^ 3 ≠ 0 := (hX1_monic.pow 3).ne_zero
  have hdegQ : Q.natDegree = 2 * m := by
    have hdegP := natDegree_withESEChebPoly m
    rw [hQ, natDegree_mul hX1_cube_ne hQ0, hX1_monic.natDegree_pow,
      show (X + 1 : ℝ[X]).natDegree = 1 by rw [← C_1, natDegree_X_add_C]] at hdegP
    omega
  let S : Set ℝ := {t ∈ Set.Ioo 0 Real.pi |
    amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) t = 0}
  have hinj : Set.InjOn Real.cos S :=
    Real.strictAntiOn_cos.injOn.mono fun _ ht ↦ Set.Ioo_subset_Icc_self ht.1
  have hmaps : Set.MapsTo Real.cos S (Q.roots.toFinset : Set ℝ) := by
    intro t ht
    have hcos_gt : -1 < Real.cos t := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨ht.1.1.le, ht.1.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.1.2
    have hcos_ne : Real.cos t + 1 ≠ 0 := by linarith
    have hev : (Real.cos t + 1) ^ 3 * Q.eval (Real.cos t) = 0 := by
      have h1 := eval_cos_withESEChebPoly m t
      rw [hQ, eval_mul, eval_pow, eval_add, eval_X, eval_one] at h1
      linarith [ht.2]
    have hQeval : Q.eval (Real.cos t) = 0 :=
      (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 3 hcos_ne)
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr hQeval))
  have hfin : S.Finite := (Q.roots.toFinset.finite_toSet).of_injOn hmaps hinj
  have hle : S.ncard ≤ 2 * m := by
    calc
      S.ncard ≤ (Q.roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard_of_injOn Real.cos hmaps hinj (Q.roots.toFinset.finite_toSet)
      _ = Q.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = 2 * m := hdegQ
  exact ⟨hfin, hle⟩

end WithESEChebyshev

/-! ### 2. Sign-Alternation Test Points, Theorem 3.4, and Centered Corollary -/

section Theorem34

/-- Sign-alternation test points `t_k = k π / (2m + 2)` in `[0, π)`. -/
noncomputable def withESETestPoint (m k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / (2 * (m : ℝ) + 2)

/-- Definitional expansion of `withESETestPoint`. -/
theorem withESETestPoint_def (m k : ℕ) :
    withESETestPoint m k = (k : ℝ) * Real.pi / (2 * (m : ℝ) + 2) := rfl

private lemma cos_withESETestPoint_even (m l : ℕ) :
    let t := withESETestPoint m (2 * l)
    Real.cos ((2 * (m : ℝ) + 2) * t) = 1 ∧
      Real.cos ((2 * (m : ℝ) + 1) * t) = Real.cos ((l : ℝ) * Real.pi / ((m : ℝ) + 1)) ∧
      Real.cos ((2 * (m : ℝ) + 3) * t) = Real.cos ((l : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
  dsimp only
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have ht : withESETestPoint m (2 * l) = (l : ℝ) * Real.pi / ((m : ℝ) + 1) := by
    rw [withESETestPoint_def]; push_cast; field_simp [hm1]
  have h2m2 : (2 * (m : ℝ) + 2) * withESETestPoint m (2 * l) = (l : ℕ) * (2 * Real.pi) := by
    rw [ht]; field_simp [hm1]
  have h2m1 : (2 * (m : ℝ) + 1) * withESETestPoint m (2 * l) =
      (l : ℕ) * (2 * Real.pi) - (l : ℝ) * Real.pi / ((m : ℝ) + 1) := by
    rw [ht]; field_simp [hm1]; ring
  have h2m3 : (2 * (m : ℝ) + 3) * withESETestPoint m (2 * l) =
      (l : ℝ) * Real.pi / ((m : ℝ) + 1) + (l : ℕ) * (2 * Real.pi) := by
    rw [ht]; field_simp [hm1]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h2m2, Real.cos_nat_mul_two_pi]
  · rw [h2m1, Real.cos_nat_mul_two_pi_sub]
  · rw [h2m3, Real.cos_add_nat_mul_two_pi]

/-- At even test points `t_{2l}` (`0 ≤ l ≤ m`), `amp7` equals `(1 + cos (l π / (m + 1))) / 2` and
is strictly positive. -/
theorem amp7_withESETestPoint_even_pos {m l : ℕ} (hm : 1 ≤ m) (hl : l ≤ m) :
    amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) (withESETestPoint m (2 * l)) =
      (1 + Real.cos ((l : ℝ) * Real.pi / ((m : ℝ) + 1))) / 2 ∧
      0 < amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) (withESETestPoint m (2 * l)) := by
  obtain ⟨hc2, hc1, hc3⟩ := cos_withESETestPoint_even m l
  have hamp := amp7_withESE_eq hm (withESETestPoint m (2 * l))
  rw [hc1, hc2, hc3] at hamp
  have hden : 32 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 + 4 * m + 3) ≠ 0 := by positivity
  have heq : amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ)
      (withESETestPoint m (2 * l)) =
      (1 + Real.cos ((l : ℝ) * Real.pi / ((m : ℝ) + 1))) / 2 := by
    rw [hamp]
    field_simp [hden]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hθ0 : 0 ≤ (l : ℝ) * Real.pi / ((m : ℝ) + 1) := by positivity
  have hθπ : (l : ℝ) * Real.pi / ((m : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1), mul_comm Real.pi]
    have hlt : (l : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : l < m + 1)
    exact mul_lt_mul_of_pos_right hlt Real.pi_pos
  have hcos : -1 < Real.cos ((l : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ0, hθπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθπ
  linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
      (((hasDerivAt_id' t).pow 4).div_const 24)
    convert h1.sub (Real.hasDerivAt_cos t) using 1
    norm_num; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t).deriv]
      exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle
  linarith [Real.cos_zero]

private lemma cos_withESETestPoint_odd (m l : ℕ) :
    let t := withESETestPoint m (2 * l + 1)
    Real.cos ((2 * (m : ℝ) + 2) * t) = -1 ∧
      Real.cos ((2 * (m : ℝ) + 1) * t) = -Real.cos t ∧
      Real.cos ((2 * (m : ℝ) + 3) * t) = -Real.cos t := by
  dsimp only
  have hm2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  have h2m2 : (2 * (m : ℝ) + 2) * withESETestPoint m (2 * l + 1) =
      (l : ℕ) * (2 * Real.pi) + Real.pi := by
    rw [withESETestPoint_def]; push_cast; field_simp [hm2]
  have h2m1 : (2 * (m : ℝ) + 1) * withESETestPoint m (2 * l + 1) =
      ((2 * l + 1 : ℕ) : ℝ) * Real.pi - withESETestPoint m (2 * l + 1) := by
    rw [withESETestPoint_def]; push_cast; field_simp [hm2]; ring
  have h2m3 : (2 * (m : ℝ) + 3) * withESETestPoint m (2 * l + 1) =
      withESETestPoint m (2 * l + 1) + ((2 * l + 1 : ℕ) : ℝ) * Real.pi := by
    rw [withESETestPoint_def]; push_cast; field_simp [hm2]; ring
  have hpow : (-1 : ℝ) ^ (2 * l + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2m2, Real.cos_nat_mul_two_pi_add_pi]
  · rw [h2m1, Real.cos_nat_mul_pi_sub, hpow, neg_one_mul]
  · rw [h2m3, Real.cos_add_nat_mul_pi, hpow, neg_one_mul]

/-- At odd test points `t_{2l + 1}` (`0 ≤ l < m`), `amp7` is strictly negative. -/
theorem amp7_withESETestPoint_odd_neg {m l : ℕ} (hm : 1 ≤ m) (hl : l < m) :
    amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) (withESETestPoint m (2 * l + 1)) < 0 := by
  set t := withESETestPoint m (2 * l + 1)
  obtain ⟨hc2, hc1, hc3⟩ := cos_withESETestPoint_odd m l
  have hamp := amp7_withESE_eq hm t
  rw [hc1, hc2, hc3] at hamp
  set u : ℝ := (m : ℝ) + 1
  have hu : 2 ≤ u := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hden : 8 * u ^ 2 * (2 * u ^ 2 + 1) ≠ 0 := by positivity
  have hden_pos : 0 < 8 * u ^ 2 * (2 * u ^ 2 + 1) := by positivity
  have hden_eq : 32 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 + 4 * m + 3) =
      4 * (8 * u ^ 2 * (2 * u ^ 2 + 1)) := by dsimp [u]; ring
  have hform : amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) t =
      -((8 * (m : ℝ) ^ 4 + 32 * m ^ 3 + 36 * m ^ 2 + 8 * m - 3 +
        4 * u ^ 2 * (2 * u ^ 2 + 1) * Real.cos t) / (8 * u ^ 2 * (2 * u ^ 2 + 1))) := by
    rw [hamp, hden_eq]
    dsimp [u]
    field_simp [hden]
    ring
  rw [hform, neg_lt_zero]
  refine div_pos ?_ hden_pos
  set θ : ℝ := 3 * Real.pi / (2 * u)
  have hθ0 : 0 ≤ θ := by positivity
  have ht0 : 0 ≤ t := by dsimp [t]; rw [withESETestPoint_def]; positivity
  have hle_tmax : t ≤ Real.pi - θ := by
    have hl_le : 2 * (l : ℝ) + 1 ≤ 2 * (m : ℝ) - 1 := by
      have hlm : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
      linarith
    have h1 : t ≤ (2 * (m : ℝ) - 1) * Real.pi / (2 * u) := by
      dsimp [t, u]
      rw [withESETestPoint_def, show 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 by ring]
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl_le Real.pi_pos.le)
        (by positivity)
    have h2 : (2 * (m : ℝ) - 1) * Real.pi / (2 * u) = Real.pi - θ := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      dsimp [θ, u]
      field_simp [hm1]
      ring
    exact h1.trans_eq h2
  have hpi_sub_le : Real.pi - θ ≤ Real.pi := by linarith
  have hcos_le : -Real.cos θ ≤ Real.cos t := by
    rw [← Real.cos_pi_sub θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 hpi_sub_le hle_tmax
  have hcos_ub : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_pow_four_div_24 hθ0
  have hcos_lb : -(1 - θ ^ 2 / 2 + θ ^ 4 / 24) ≤ Real.cos t := le_trans (neg_le_neg hcos_ub) hcos_le
  have hmono_lb : 8 * (m : ℝ) ^ 4 + 32 * m ^ 3 + 36 * m ^ 2 + 8 * m - 3 -
      4 * u ^ 2 * (2 * u ^ 2 + 1) * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) ≤
      8 * (m : ℝ) ^ 4 + 32 * m ^ 3 + 36 * m ^ 2 + 8 * m - 3 +
        4 * u ^ 2 * (2 * u ^ 2 + 1) * Real.cos t := by
    have hmul := mul_le_mul_of_nonneg_left hcos_lb (by positivity : 0 ≤ 4 * u ^ 2 * (2 * u ^ 2 + 1))
    linarith only [hmul]
  have hclear : 32 * u ^ 2 * (8 * (m : ℝ) ^ 4 + 32 * m ^ 3 + 36 * m ^ 2 + 8 * m - 3 -
      4 * u ^ 2 * (2 * u ^ 2 + 1) * (1 - θ ^ 2 / 2 + θ ^ 4 / 24)) =
      (2 * u ^ 2 + 1) * (144 * Real.pi ^ 2 * u ^ 2 - 27 * Real.pi ^ 4) -
        32 * u ^ 2 * (16 * u ^ 2 - 1) := by
    have hm_eq : (m : ℝ) = u - 1 := by dsimp [u]; ring
    have hu_ne : u ≠ 0 := by positivity
    rw [hm_eq]; dsimp [θ]; field_simp [hu_ne]; ring
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hpi4 : Real.pi ^ 4 < 99 := by
    have hlt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpos : 0 < Real.pi := Real.pi_pos
    have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith only [hpos, hlt]
    nlinarith only [hpos, hsq]
  have hu2 : 4 ≤ u ^ 2 := by nlinarith only [hu]
  have h_c4 : 2080 * u ^ 4 ≤ (288 * Real.pi ^ 2 - 512) * u ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith only [hpi2]) (by positivity)
  have h_c2 : -4018 * u ^ 2 ≤ (144 * Real.pi ^ 2 - 54 * Real.pi ^ 4 + 32) * u ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hpi2, hpi4]) (by positivity)
  have h_c0 : -2673 < -27 * Real.pi ^ 4 := by linarith only [hpi4]
  have hpoly_id : (2 * u ^ 2 + 1) * (144 * Real.pi ^ 2 * u ^ 2 - 27 * Real.pi ^ 4) -
      32 * u ^ 2 * (16 * u ^ 2 - 1) =
      (288 * Real.pi ^ 2 - 512) * u ^ 4 + (144 * Real.pi ^ 2 - 54 * Real.pi ^ 4 + 32) * u ^ 2 -
        27 * Real.pi ^ 4 := by ring
  have h_sos : 2080 * u ^ 4 - 4018 * u ^ 2 - 2673 =
      2080 * (u ^ 2 - 4) ^ 2 + 12622 * (u ^ 2 - 4) + 14535 := by ring
  have h_sos_pos : 0 < 2080 * u ^ 4 - 4018 * u ^ 2 - 2673 := by
    rw [h_sos]
    have hs1 : 0 ≤ 2080 * (u ^ 2 - 4) ^ 2 := by positivity
    have hs2 : 0 ≤ 12622 * (u ^ 2 - 4) := mul_nonneg (by norm_num) (by linarith only [hu2])
    linarith only [hs1, hs2]
  have hpoly_pos : 0 < (2 * u ^ 2 + 1) * (144 * Real.pi ^ 2 * u ^ 2 - 27 * Real.pi ^ 4) -
      32 * u ^ 2 * (16 * u ^ 2 - 1) := by
    linarith only [hpoly_id, h_c4, h_c2, h_c0, h_sos_pos]
  have hmul_pos : 0 < 8 * (m : ℝ) ^ 4 + 32 * m ^ 3 + 36 * m ^ 2 + 8 * m - 3 -
      4 * u ^ 2 * (2 * u ^ 2 + 1) * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) :=
    pos_of_mul_pos_right (hclear ▸ hpoly_pos) (by positivity)
  linarith only [hmono_lb, hmul_pos]

private lemma withESE_coprime (m : ℕ) :
    Nat.gcd (2 * m + 1) (Nat.gcd (2 * m + 2) (2 * m + 3)) = 1 := by
  have hdvd : Nat.gcd (2 * m + 2) (2 * m + 3) ∣ 1 := by
    have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (2 * m + 2) (2 * m + 3))
      (Nat.gcd_dvd_left (2 * m + 2) (2 * m + 3))
    rwa [show 2 * m + 3 - (2 * m + 2) = 1 by omega] at hsub
  rw [Nat.dvd_one.mp hdvd, Nat.gcd_one_right]

private lemma withESE_eq_jacobi7 {m : ℕ} {J : Matrix (Fin 7) (Fin 7) ℝ}
    (hJ : J.IsJacobiMatrix) (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T)
    (hspec : hJ.orderedEigenvalues =
      symmetricSevenSpectrum (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ)) :
    J = jacobi7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) := by
  obtain ⟨T, hT, hpstT⟩ := hpst
  have hcent := ((realizesPST_iff_kay hJ hT).mp hpstT).1
  obtain ⟨hx, hxy, hyz⟩ := withESE_ordered m
  exact eq_jacobi7_of_spectrum hx hxy hyz ⟨hJ, hcent⟩ hspec

private lemma exists_roots_withESE_strictMono {m : ℕ} (hm : 1 ≤ m) :
    ∃ τs : Fin (2 * m) → ℝ, StrictMono τs ∧
      ∀ k : Fin (2 * m), τs k ∈ Set.Ioo 0 Real.pi ∧
        amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) (τs k) = 0 := by
  let f : ℝ → ℝ := amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ)
  have hf_eq : f = fun t ↦
      (((2 * (m : ℝ) + 2) ^ 2 - (2 * m + 1) ^ 2) *
          ((2 * (m : ℝ) + 3) ^ 2 - (2 * m + 1) ^ 2) *
          ((2 * (m : ℝ) + 3) ^ 2 - (2 * m + 2) ^ 2) +
        (2 * (m : ℝ) + 2) ^ 2 * (2 * m + 3) ^ 2 * ((2 * m + 3) ^ 2 - (2 * m + 2) ^ 2) *
          Real.cos ((2 * m + 1) * t) +
        (2 * (m : ℝ) + 1) ^ 2 * (2 * m + 3) ^ 2 * ((2 * m + 3) ^ 2 - (2 * m + 1) ^ 2) *
          Real.cos ((2 * m + 2) * t) +
        (2 * (m : ℝ) + 1) ^ 2 * (2 * m + 2) ^ 2 * ((2 * m + 2) ^ 2 - (2 * m + 1) ^ 2) *
          Real.cos ((2 * m + 3) * t)) /
        (2 * (2 * (m : ℝ) + 2) ^ 2 * ((2 * m + 3) ^ 2 - (2 * m + 1) ^ 2) *
          ((2 * m + 1) ^ 2 - (2 * m + 2) ^ 2 + (2 * m + 3) ^ 2)) :=
    funext fun t ↦ amp7_def _ _ _ t
  have hf_cont : Continuous f := by rw [hf_eq]; fun_prop
  have hex : ∀ k : Fin (2 * m), ∃ τ ∈ Set.Ioo (withESETestPoint m k.1)
      (withESETestPoint m (k.1 + 1)), f τ = 0 := fun k ↦ by
    have hlt_pt : withESETestPoint m k.1 < withESETestPoint m (k.1 + 1) := by
      rw [withESETestPoint_def, withESETestPoint_def]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      exact mul_lt_mul_of_pos_right (by push_cast; linarith) Real.pi_pos
    rcases Nat.even_or_odd' k.1 with ⟨l, hk | hk⟩
    · have hl_le : l ≤ m := by have := k.2; omega
      have hl_lt : l < m := by have := k.2; omega
      have hpos := (amp7_withESETestPoint_even_pos hm hl_le).2
      have hneg := amp7_withESETestPoint_odd_neg hm hl_lt
      rw [← hk] at hpos
      rw [show k.1 + 1 = 2 * l + 1 by omega] at hlt_pt ⊢
      exact intermediate_value_Ioo' hlt_pt.le hf_cont.continuousOn ⟨hneg, hpos⟩
    · have hl_lt : l < m := by have := k.2; omega
      have hl1_le : l + 1 ≤ m := by omega
      have hneg := amp7_withESETestPoint_odd_neg hm hl_lt
      have hpos := (amp7_withESETestPoint_even_pos hm hl1_le).2
      rw [← hk] at hneg
      rw [show k.1 + 1 = 2 * (l + 1) by omega] at hlt_pt ⊢
      exact intermediate_value_Ioo hlt_pt.le hf_cont.continuousOn ⟨hneg, hpos⟩
  let τs : Fin (2 * m) → ℝ := fun k ↦ (hex k).choose
  refine ⟨τs, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · have hi := (hex i).choose_spec.1
    have hj := (hex j).choose_spec.1
    have hle_pt : withESETestPoint m (i.1 + 1) ≤ withESETestPoint m j.1 := by
      rw [withESETestPoint_def, withESETestPoint_def]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hij' : ((i.1 + 1 : ℕ) : ℝ) ≤ j.1 := by exact_mod_cast (Fin.lt_def.mp hij : i.1 + 1 ≤ j.1)
      exact mul_le_mul_of_nonneg_right hij' Real.pi_pos.le
    exact hi.2.trans_le (hle_pt.trans hj.1.le)
  · have hk := (hex k).choose_spec
    have h0_le : 0 ≤ withESETestPoint m k.1 := by rw [withESETestPoint_def]; positivity
    have h_lt_pi : withESETestPoint m (k.1 + 1) < Real.pi := by
      rw [withESETestPoint_def, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m + 2),
        mul_comm Real.pi]
      have hlt : ((k.1 + 1 : ℕ) : ℝ) < 2 * (m : ℝ) + 2 := by
        exact_mod_cast (by have := k.2; omega : k.1 + 1 < 2 * m + 2)
      exact mul_lt_mul_of_pos_right hlt Real.pi_pos
    exact ⟨⟨h0_le.trans_lt hk.1.1, hk.1.2.trans h_lt_pi⟩, hk.2⟩

/-- Exact ESE root count for the infinite symmetric-spectrum family: for `m ≥ 1`, any `7 × 7` real
Jacobi matrix realizing PST with symmetric spectrum `{0, ±(2m + 1), ±(2m + 2), ±(2m + 3)}`
exhibits ESE at exactly `2m` times in `(0, π)`, enumerated by a strictly increasing
`τs : Fin (2 * m) → ℝ`. -/
theorem ese_count_withESE_family {m : ℕ} (hm : 1 ≤ m) {J : Matrix (Fin 7) (Fin 7) ℝ}
    (hJ : J.IsJacobiMatrix) (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T)
    (hspec : hJ.orderedEigenvalues =
      symmetricSevenSpectrum (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ)) :
    {τ : ℝ | HasESEAt J τ}.Finite ∧ {τ : ℝ | HasESEAt J τ}.ncard = 2 * m ∧
      ∃ τs : Fin (2 * m) → ℝ, StrictMono τs ∧ Set.range τs = {τ : ℝ | HasESEAt J τ} := by
  have hJeq := withESE_eq_jacobi7 hJ hpst hspec
  have heseAt : ∀ τ : ℝ, HasESEAt J τ ↔ τ ∈ Set.Ioo 0 Real.pi ∧
      amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) τ = 0 := fun τ ↦ by
    have hiff := hasESEAt_jacobi7_iff (x := 2 * m + 1) (y := 2 * m + 2) (z := 2 * m + 3)
      (by omega) (by omega) (by omega) (withESE_coprime m) ⟨m, rfl⟩ ⟨m + 1, by ring⟩
      ⟨m + 1, by ring⟩ τ
    push_cast at hiff
    rw [hJeq, hiff, Set.mem_Ioo, and_assoc]
  have hset_eq : {τ : ℝ | HasESEAt J τ} = {τ ∈ Set.Ioo 0 Real.pi |
      amp7 (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) τ = 0} := by
    ext τ; exact heseAt τ
  obtain ⟨hfin, hle⟩ := amp7_withESE_roots_ncard_le m
  rw [← hset_eq] at hfin hle
  obtain ⟨τs, hmono, hτs⟩ := exists_roots_withESE_strictMono hm
  have hsub : Set.range τs ⊆ {τ : ℝ | HasESEAt J τ} := by
    rintro _ ⟨k, rfl⟩
    exact (heseAt (τs k)).mpr (hτs k)
  have hrange_card : (Set.range τs).ncard = 2 * m := by
    rw [Set.ncard_range_of_injective hmono.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrange_eq : Set.range τs = {τ : ℝ | HasESEAt J τ} :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
  exact ⟨hfin, by rw [← hrange_eq, hrange_card], τs, hmono, hrange_eq⟩

/-- Existence of ESE for the infinite symmetric-spectrum family: for `m ≥ 1`, any `7 × 7` real
Jacobi matrix realizing PST with symmetric spectrum `{0, ±(2m + 1), ±(2m + 2), ±(2m + 3)}`
exhibits ESE. -/
theorem hasESE_withESE_family {m : ℕ} (hm : 1 ≤ m) {J : Matrix (Fin 7) (Fin 7) ℝ}
    (hJ : J.IsJacobiMatrix) (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T)
    (hspec : hJ.orderedEigenvalues =
      symmetricSevenSpectrum (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ)) :
    HasESE J := by
  obtain ⟨_, _, τs, _, hrange⟩ := ese_count_withESE_family hm hJ hpst hspec
  refine ⟨τs ⟨0, by omega⟩, ?_⟩
  have hmem : τs ⟨0, by omega⟩ ∈ Set.range τs := Set.mem_range_self _
  rw [hrange] at hmem
  exact hmem

/-- Centered affine-rescaling corollary: for `m ≥ 1`, `c > 0`, and `μ ∈ ℝ`, any `7 × 7` real Jacobi
matrix realizing PST with centered spectrum `{μ + c λ_k}` where `λ_k` is
`symmetricSevenSpectrum (2m + 1) (2m + 2) (2m + 3)` has ESE at exactly `2m` times. -/
theorem hasESE_centered_withESE_family {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (μ : ℝ)
    {J : Matrix (Fin 7) (Fin 7) ℝ} (hJ : J.IsJacobiMatrix)
    (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T)
    (hspec : ∀ k : Fin 7, hJ.orderedEigenvalues k =
      c * symmetricSevenSpectrum (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) k + μ) :
    HasESE J ∧ {τ : ℝ | HasESEAt J τ}.Finite ∧ {τ : ℝ | HasESEAt J τ}.ncard = 2 * m := by
  set J₀ : Matrix (Fin 7) (Fin 7) ℝ := c⁻¹ • J + (-c⁻¹ * μ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)
  have hJ₀ : J₀.IsJacobiMatrix := hJ.smul_add_smul_one (inv_pos.mpr hc) (-c⁻¹ * μ)
  have hJ_eq : J = c • J₀ + μ • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    dsimp [J₀]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_assoc, ← add_smul,
      show c * (-c⁻¹ * μ) + μ = -(c * c⁻¹) * μ + μ by ring, mul_inv_cancel₀ hc.ne',
      neg_one_mul, neg_add_cancel, zero_smul, add_zero]
  have hspec₀ : hJ₀.orderedEigenvalues =
      symmetricSevenSpectrum (2 * m + 1 : ℝ) (2 * m + 2 : ℝ) (2 * m + 3 : ℝ) := by
    ext k
    rw [hJ.orderedEigenvalues_smul_add_smul_one (inv_pos.mpr hc) (-c⁻¹ * μ) k, hspec k]
    field_simp [hc.ne']
    ring
  have hpst₀ : ∃ T' : ℝ, 0 < T' ∧ RealizesPST J₀ T' := by
    obtain ⟨T, hT, hPT⟩ := hpst
    refine ⟨c * T, mul_pos hc hT, ?_⟩
    rw [hJ_eq, realizesPST_smul_add_smul_one_iff] at hPT
    exact hPT
  have hESE₀ := hasESE_withESE_family hm hJ₀ hpst₀ hspec₀
  obtain ⟨hfin₀, hcard₀, _⟩ := ese_count_withESE_family hm hJ₀ hpst₀ hspec₀
  have hESE : HasESE J := by
    rw [hJ_eq, hasESE_smul_add_smul_one_iff hc μ]
    exact hESE₀
  have hset_eq : {τ : ℝ | HasESEAt J τ} = (fun s ↦ s / c) '' {s : ℝ | HasESEAt J₀ s} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hτ
      rw [hJ_eq, hasESEAt_smul_add_smul_one_iff hc μ] at hτ
      exact ⟨c * τ, hτ, mul_div_cancel_left₀ τ hc.ne'⟩
    · rintro ⟨s, hs, rfl⟩
      rw [hJ_eq, hasESEAt_smul_add_smul_one_iff hc μ, mul_div_cancel₀ _ hc.ne']
      exact hs
  have hinj : Function.Injective (fun s : ℝ ↦ s / c) := fun a b hab ↦
    mul_right_cancel₀ (inv_ne_zero hc.ne') (by simpa [div_eq_mul_inv] using hab)
  refine ⟨hESE, ?_, ?_⟩
  · rw [hset_eq]; exact hfin₀.image _
  · rw [hset_eq, Set.ncard_image_of_injective _ hinj, hcard₀]

end Theorem34

/-! ### 3. Section 4 Conjecture and Concrete Figure Examples -/

section ConjectureAndFigures

/-- Open conjecture: a `7 × 7` real Jacobi matrix `J` with symmetric spectrum realizing PST does
not exhibit ESE if and only if its positive eigenvalues `λ_5` and `λ_6` are integer multiples of
its smallest positive eigenvalue `λ_4`. -/
def SevenQubitESEConjecture : Prop :=
  ∀ (J : Matrix (Fin 7) (Fin 7) ℝ) (hJ : J.IsJacobiMatrix),
    (∃ T : ℝ, 0 < T ∧ RealizesPST J T) → IsSymmetricSpectrum hJ.orderedEigenvalues →
    (¬ HasESE J ↔
      (∃ k₁ : ℕ, hJ.orderedEigenvalues 5 = (k₁ : ℝ) * hJ.orderedEigenvalues 4) ∧
      (∃ k₂ : ℕ, hJ.orderedEigenvalues 6 = (k₂ : ℝ) * hJ.orderedEigenvalues 4))

/-- Definitional expansion of `SevenQubitESEConjecture`. -/
theorem sevenQubitESEConjecture_def :
    SevenQubitESEConjecture =
      (∀ (J : Matrix (Fin 7) (Fin 7) ℝ) (hJ : J.IsJacobiMatrix),
        (∃ T : ℝ, 0 < T ∧ RealizesPST J T) → IsSymmetricSpectrum hJ.orderedEigenvalues →
        (¬ HasESE J ↔
          (∃ k₁ : ℕ, hJ.orderedEigenvalues 5 = (k₁ : ℝ) * hJ.orderedEigenvalues 4) ∧
          (∃ k₂ : ℕ, hJ.orderedEigenvalues 6 = (k₂ : ℝ) * hJ.orderedEigenvalues 4))) := rfl

/-- Equivalence characterization of `SevenQubitESEConjecture`. -/
@[simp, grind =]
theorem sevenQubitESEConjecture_iff :
    SevenQubitESEConjecture ↔
      ∀ (J : Matrix (Fin 7) (Fin 7) ℝ) (hJ : J.IsJacobiMatrix),
        (∃ T : ℝ, 0 < T ∧ RealizesPST J T) → IsSymmetricSpectrum hJ.orderedEigenvalues →
        (¬ HasESE J ↔
          (∃ k₁ : ℕ, hJ.orderedEigenvalues 5 = (k₁ : ℝ) * hJ.orderedEigenvalues 4) ∧
          (∃ k₂ : ℕ, hJ.orderedEigenvalues 6 = (k₂ : ℝ) * hJ.orderedEigenvalues 4)) := Iff.rfl

private lemma realizesPST_jacobi7_pi {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) :
    RealizesPST (jacobi7 x y z) Real.pi := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
  have hyzR : (y : ℝ) < z := by exact_mod_cast hyz
  have hPJ := isPersymmetricJacobiMatrix_jacobi7 hxR hxyR hyzR
  exact (realizesPST_seven_coprime_iff hPJ.isJacobiMatrix
    (orderedEigenvalues_jacobi7 hxR hxyR hyzR)).mpr
      ⟨hPJ.isCentrosymmetric, hx_odd, hy_even, hz_odd⟩

private lemma cheb_T_two_eval (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ 2).eval u = 2 * u ^ 2 - 1 := by
  rw [Polynomial.Chebyshev.T_two]; simp

private lemma cheb_T_three_eval (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ 3).eval u = 4 * u ^ 3 - 3 * u := by
  rw [show (3 : ℤ) = (1 : ℕ) + 2 from rfl, Polynomial.Chebyshev.T_add_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.cast_one,
    show (1 : ℤ) + 1 = 2 from rfl, cheb_T_two_eval, Polynomial.Chebyshev.T_one]
  ring

private lemma cheb_T_four_eval (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ 4).eval u = 8 * u ^ 4 - 8 * u ^ 2 + 1 := by
  rw [show (4 : ℤ) = (2 : ℕ) + 2 from rfl, Polynomial.Chebyshev.T_add_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.cast_ofNat,
    show (2 : ℤ) + 1 = 3 from rfl, cheb_T_three_eval, cheb_T_two_eval]
  ring

private lemma cheb_T_five_eval (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ 5).eval u = 16 * u ^ 5 - 20 * u ^ 3 + 5 * u := by
  rw [show (5 : ℤ) = (3 : ℕ) + 2 from rfl, Polynomial.Chebyshev.T_add_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.cast_ofNat,
    show (3 : ℤ) + 1 = 4 from rfl, cheb_T_four_eval, cheb_T_three_eval]
  ring

private lemma cheb_T_six_eval (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ 6).eval u = 32 * u ^ 6 - 48 * u ^ 4 + 18 * u ^ 2 - 1 := by
  rw [show (6 : ℤ) = (4 : ℕ) + 2 from rfl, Polynomial.Chebyshev.T_add_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.cast_ofNat,
    show (4 : ℤ) + 1 = 5 from rfl, cheb_T_five_eval, cheb_T_four_eval]
  ring

private lemma cheb_T_seven_eval (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ 7).eval u = 64 * u ^ 7 - 112 * u ^ 5 + 56 * u ^ 3 - 7 * u := by
  rw [show (7 : ℤ) = (5 : ℕ) + 2 from rfl, Polynomial.Chebyshev.T_add_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.cast_ofNat,
    show (5 : ℤ) + 1 = 6 from rfl, cheb_T_six_eval, cheb_T_five_eval]
  ring

private lemma cos_add_one_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    0 < Real.cos t + 1 := by
  have hcos : -1 < Real.cos t := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
  linarith

/-- The Jacobi matrix `jacobi7 1 2 3` (spectrum `{0, ±1, ±2, ±3}`) realizes PST at `π` and has no
ESE. -/
theorem not_hasESE_spectrum_1_2_3 :
    RealizesPST (jacobi7 1 2 3) Real.pi ∧ ¬ HasESE (jacobi7 1 2 3) := by
  have hpst : RealizesPST (jacobi7 1 2 3) Real.pi := by
    simpa using realizesPST_jacobi7_pi (x := 1) (y := 2) (z := 3) (by omega) (by omega) (by omega)
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩
  refine ⟨hpst, ?_⟩
  have hiff := hasESE_jacobi7_iff (x := 1) (y := 2) (z := 3) (by omega) (by omega) (by omega)
    (by decide) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩
  norm_num at hiff
  rw [hiff]
  rintro ⟨t, ht, hamp⟩
  have hcos2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := by
    simpa [cheb_T_two_eval] using (Polynomial.Chebyshev.T_real_cos t 2).symm
  have hcos3 : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := by
    simpa [cheb_T_three_eval] using (Polynomial.Chebyshev.T_real_cos t 3).symm
  have hval : amp7 1 2 3 t = (Real.cos t + 1) ^ 3 / 8 := by
    rw [amp7_def, one_mul, hcos2, hcos3]
    ring
  have hpos : 0 < amp7 1 2 3 t := by
    rw [hval]
    exact div_pos (pow_pos (cos_add_one_pos_of_mem_Ioo ht) 3) (by norm_num)
  linarith

/-- The Jacobi matrix `jacobi7 3 4 5` (spectrum `{0, ±3, ±4, ±5}`) realizes PST at `π` and
exhibits ESE at exactly `2` times in `(0, π)`. -/
theorem hasESE_spectrum_3_4_5 :
    RealizesPST (jacobi7 3 4 5) Real.pi ∧ HasESE (jacobi7 3 4 5) ∧
      {τ : ℝ | HasESEAt (jacobi7 3 4 5) τ}.Finite ∧
      {τ : ℝ | HasESEAt (jacobi7 3 4 5) τ}.ncard = 2 := by
  have hpst : RealizesPST (jacobi7 3 4 5) Real.pi := by
    simpa using realizesPST_jacobi7_pi (x := 3) (y := 4) (z := 5) (by omega) (by omega) (by omega)
      ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨2, rfl⟩
  have hPJ := isPersymmetricJacobiMatrix_jacobi7 (x := 3) (y := 4) (z := 5)
    (by norm_num) (by norm_num) (by norm_num)
  have heig : hPJ.isJacobiMatrix.orderedEigenvalues =
      symmetricSevenSpectrum (2 * (1 : ℕ) + 1 : ℝ) (2 * (1 : ℕ) + 2 : ℝ)
        (2 * (1 : ℕ) + 3 : ℝ) := by
    rw [orderedEigenvalues_jacobi7 (x := 3) (y := 4) (z := 5)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hESE := hasESE_withESE_family (m := 1) le_rfl hPJ.isJacobiMatrix
    ⟨Real.pi, Real.pi_pos, hpst⟩ heig
  obtain ⟨hfin, hcard, _⟩ := ese_count_withESE_family (m := 1) le_rfl hPJ.isJacobiMatrix
    ⟨Real.pi, Real.pi_pos, hpst⟩ heig
  exact ⟨hpst, hESE, hfin, hcard⟩

/-- The Jacobi matrix `jacobi7 1 4 7` (spectrum `{0, ±1, ±4, ±7}`) realizes PST at `π` and has no
ESE. -/
theorem not_hasESE_spectrum_1_4_7 :
    RealizesPST (jacobi7 1 4 7) Real.pi ∧ ¬ HasESE (jacobi7 1 4 7) := by
  have hpst : RealizesPST (jacobi7 1 4 7) Real.pi := by
    simpa using realizesPST_jacobi7_pi (x := 1) (y := 4) (z := 7) (by omega) (by omega) (by omega)
      ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩
  refine ⟨hpst, ?_⟩
  have hiff := hasESE_jacobi7_iff (x := 1) (y := 4) (z := 7) (by omega) (by omega) (by omega)
    (by decide) ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩
  norm_num at hiff
  rw [hiff]
  rintro ⟨t, ht, hamp⟩
  have hcos4 : Real.cos (4 * t) = 8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1 := by
    simpa [cheb_T_four_eval] using (Polynomial.Chebyshev.T_real_cos t 4).symm
  have hcos7 : Real.cos (7 * t) =
      64 * Real.cos t ^ 7 - 112 * Real.cos t ^ 5 + 56 * Real.cos t ^ 3 - 7 * Real.cos t := by
    simpa [cheb_T_seven_eval] using (Polynomial.Chebyshev.T_real_cos t 7).symm
  have hval : amp7 1 4 7 t = (Real.cos t + 1) ^ 3 *
      (40 * Real.cos t ^ 4 - 120 * Real.cos t ^ 3 + 170 * Real.cos t ^ 2 -
        141 * Real.cos t + 68) / 136 := by
    rw [amp7_def, one_mul, hcos4, hcos7]
    ring
  have hquart : 0 < 40 * Real.cos t ^ 4 - 120 * Real.cos t ^ 3 + 170 * Real.cos t ^ 2 -
      141 * Real.cos t + 68 := by
    have hfac : 40 * Real.cos t ^ 4 - 120 * Real.cos t ^ 3 + 170 * Real.cos t ^ 2 -
        141 * Real.cos t + 68 =
        40 * Real.cos t ^ 2 * (Real.cos t - 3 / 2) ^ 2 + 80 * (Real.cos t - 141 / 160) ^ 2 +
          1879 / 320 := by ring
    rw [hfac]
    have h1 : 0 ≤ 40 * Real.cos t ^ 2 * (Real.cos t - 3 / 2) ^ 2 := by positivity
    have h2 : 0 ≤ 80 * (Real.cos t - 141 / 160) ^ 2 := by positivity
    linarith
  have hpos : 0 < amp7 1 4 7 t := by
    rw [hval]
    exact div_pos (mul_pos (pow_pos (cos_add_one_pos_of_mem_Ioo ht) 3) hquart) (by norm_num)
  linarith

private lemma cos_three_pi_div_four : Real.cos (3 * (Real.pi / 4)) = -Real.sqrt 2 / 2 := by
  rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]
  ring

private lemma cos_six_pi_div_four : Real.cos (6 * (Real.pi / 4)) = 0 := by
  rw [show 6 * (Real.pi / 4) = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_pi, neg_zero]

private lemma cos_eleven_pi_div_four : Real.cos (11 * (Real.pi / 4)) = -Real.sqrt 2 / 2 := by
  rw [show 11 * (Real.pi / 4) = 3 * (Real.pi / 4) + (1 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, cos_three_pi_div_four]

private lemma cos_four_pi_div_four : Real.cos (4 * (Real.pi / 4)) = -1 := by
  rw [show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]

private lemma cos_nine_pi_div_four : Real.cos (9 * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
  rw [show 9 * (Real.pi / 4) = Real.pi / 4 + (1 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]

private lemma hasESE_of_amp7_pi_div_four_neg {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hcop : Nat.gcd x (Nat.gcd y z) = 1) (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z)
    (hneg : amp7 (x : ℝ) y z (Real.pi / 4) < 0) : HasESE (jacobi7 x y z) := by
  rw [hasESE_jacobi7_iff hx hxy hyz hcop hx_odd hy_even hz_odd]
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
  have hyzR : (y : ℝ) < z := by exact_mod_cast hyz
  have h0 : amp7 (x : ℝ) y z 0 = 1 := amp7_zero hxR hxyR hyzR
  have hfun : amp7 (x : ℝ) y z = fun t ↦
      (((y : ℝ) ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) +
        y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) * Real.cos (x * t) +
        x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2) * Real.cos (y * t) +
        x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2) * Real.cos (z * t)) /
        (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) :=
    funext fun t ↦ amp7_def _ _ _ t
  have hcont : Continuous (amp7 (x : ℝ) y z) := by rw [hfun]; fun_prop
  have hle : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  obtain ⟨τ, hτ_mem, hτ_root⟩ :=
    intermediate_value_Ioo' hle hcont.continuousOn ⟨hneg, by linarith⟩
  exact ⟨τ, ⟨hτ_mem.1, hτ_mem.2.trans (by linarith [Real.pi_pos])⟩, hτ_root⟩

/-- The Jacobi matrix `jacobi7 3 6 11` (spectrum `{0, ±3, ±6, ±11}`) realizes PST at `π` and
exhibits ESE. -/
theorem hasESE_spectrum_3_6_11 :
    RealizesPST (jacobi7 3 6 11) Real.pi ∧ HasESE (jacobi7 3 6 11) := by
  have hpst : RealizesPST (jacobi7 3 6 11) Real.pi := by
    simpa using realizesPST_jacobi7_pi (x := 3) (y := 6) (z := 11) (by omega) (by omega) (by omega)
      ⟨1, rfl⟩ ⟨3, rfl⟩ ⟨5, rfl⟩
  refine ⟨hpst, ?_⟩
  have hval : amp7 3 6 11 (Real.pi / 4) =
      (257040 - 189504 * Real.sqrt 2) / (2 * 36 * 112 * 94) := by
    rw [amp7_def, cos_three_pi_div_four, cos_six_pi_div_four, cos_eleven_pi_div_four]
    ring
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hnum : 257040 - 189504 * Real.sqrt 2 < 0 := by nlinarith
  have hneg : amp7 3 6 11 (Real.pi / 4) < 0 := by
    rw [hval]
    exact div_neg_of_neg_of_pos hnum (by norm_num)
  simpa using hasESE_of_amp7_pi_div_four_neg (x := 3) (y := 6) (z := 11)
    (by omega) (by omega) (by omega) (by decide) ⟨1, rfl⟩ ⟨3, rfl⟩ ⟨5, rfl⟩ (by simpa using hneg)

/-- The Jacobi matrix `jacobi7 3 4 9` (spectrum `{0, ±3, ±4, ±9}`) realizes PST at `π` and
exhibits ESE. -/
theorem hasESE_spectrum_3_4_9 :
    RealizesPST (jacobi7 3 4 9) Real.pi ∧ HasESE (jacobi7 3 4 9) := by
  have hpst : RealizesPST (jacobi7 3 4 9) Real.pi := by
    simpa using realizesPST_jacobi7_pi (x := 3) (y := 4) (z := 9) (by omega) (by omega) (by omega)
      ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨4, rfl⟩
  refine ⟨hpst, ?_⟩
  have hval : amp7 3 4 9 (Real.pi / 4) =
      (-19728 - 41616 * Real.sqrt 2) / (2 * 16 * 72 * 74) := by
    rw [amp7_def, cos_three_pi_div_four, cos_four_pi_div_four, cos_nine_pi_div_four]
    ring
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hnum : -19728 - 41616 * Real.sqrt 2 < 0 := by nlinarith
  have hneg : amp7 3 4 9 (Real.pi / 4) < 0 := by
    rw [hval]
    exact div_neg_of_neg_of_pos hnum (by norm_num)
  simpa using hasESE_of_amp7_pi_div_four_neg (x := 3) (y := 4) (z := 9)
    (by omega) (by omega) (by omega) (by decide) ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨4, rfl⟩ (by simpa using hneg)

end ConjectureAndFigures

end Papers.arxiv_2507_18767
