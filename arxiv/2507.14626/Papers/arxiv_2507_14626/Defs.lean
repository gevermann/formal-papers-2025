module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Bernstein
public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import PaperLib.Analysis.Polynomial.Bernstein
import TauCeti.Data.Nat.Choose.Basic

/-!
# Core Definitions for Elephant Random Walks with Multiple Extractions

Defines the stochastic models for elephant random walks with multiple extractions and general
reinforcement functions under sampling with replacement and sampling without replacement, together
with the drift and transition polynomials `g`, `H`, `h`, `H_n`, `gHat`, `hHat`, `F_n`, `f_n`, the
asymptotic order relation `IsTheta`, and their fundamental algebraic, analytic, and conditional
expectation identities.

## Main declarations

* `Papers.arxiv_2507_14626.reinforcementProb`: the effective `+1` transition probability `g(x)`.
* `Papers.arxiv_2507_14626.driftPoly`, `Papers.arxiv_2507_14626.driftDiff`: the fixed-sample
  drift polynomial `H(x)` and centered drift `h(x) = H(x) - x`.
* `Papers.arxiv_2507_14626.driftPolySeq`, `Papers.arxiv_2507_14626.scaledReinforcement`,
  `Papers.arxiv_2507_14626.limitDrift`: the growing-sample polynomials `H_n(x)` and limiting
  drift `gHat(x) = 2 g(x) - 1`, `hHat(x) = 2 g((1 + x) / 2) - x - 1`.
* `Papers.arxiv_2507_14626.hypergeomDrift`, `Papers.arxiv_2507_14626.hypergeomDriftDiff`:
  the without-replacement transition function `F_n(x)` and `f_n(x) = F_n(x) - x`.
* `Papers.arxiv_2507_14626.IsWithReplacementERW`,
  `Papers.arxiv_2507_14626.IsWithoutReplacementERW`: predicates formalizing the models of
  Sections 2.1 and 2.2 on a filtered probability space.
* `Papers.arxiv_2507_14626.IsTheta`: two-sided asymptotic order `a(n) = Θ(b(n))`.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\label{subsec:with}` (`\eqref{X_{n+1}_distribution}`, `\eqref{C_{n}^{+}}`, `\eqref{S_{n}}`):
    `IsWithReplacementERW`, `samplePlusCount`, `walkPosition`.
  - `\label{subsec:without}` (`\eqref{without_replacement_distribution}`):
    `IsWithoutReplacementERW`.
  - `\label{g_defn}`: `reinforcementProb`.
  - `\label{H_defn}`: `driftPoly`.
  - `\label{h_error_defns}`: `driftDiff`.
  - `\label{H_{n}_defn}`, `\label{hat_h_error_defns}`: `driftPolySeq`, `scaledReinforcement`,
    `limitDrift`.
  - `\label{F_{n}_defn}`: `hypergeomDrift`, `hypergeomDriftDiff`.
  - `\label{H_bounds}`, `\label{H_derivative}`: `driftPoly_mem_Icc`, `hasDerivAt_driftPoly`,
    `hasDerivAt_deriv_driftPoly`.
  - `\label{0th_moment}`,
    `\label{2nd_moment_centered}`: `hypergeom_zero_moment`, `hypergeom_first_moment`,
    `hypergeom_second_moment`, `hypergeom_second_central_moment`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Polynomial
export PaperLib.Polynomial (bernsteinOperator eval_bernsteinOperator
  eval_zero_bernsteinOperator eval_one_bernsteinOperator bernsteinOperator_id
  sum_abs_sub_mul_bernsteinPolynomial_le
  sum_abs_sub_mul_bernsteinPolynomial_le_inv_two_sqrt
  abs_eval_bernsteinOperator_sub_le_five_fourths)
end Polynomial

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Reinforcement and Drift Functions -/

/-- The effective probability `g(x) = p f(x) + (1 - p)(1 - f(x))` of stepping `+1` given sample
proportion `x ∈ [0, 1]` of `+1` steps and memory parameter `p`. -/
def reinforcementProb (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  p * f x + (1 - p) * (1 - f x)

theorem reinforcementProb_def (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    reinforcementProb p f x = p * f x + (1 - p) * (1 - f x) := by
  unfold reinforcementProb; rfl

@[simp]
theorem reinforcementProb_apply (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    reinforcementProb p f x = (2 * p - 1) * f x + (1 - p) := by
  rw [reinforcementProb_def]; ring

theorem reinforcementProb_mem_Icc (p : ℝ) {f : ℝ → ℝ}
    {x : ℝ} (hf0 : 0 ≤ f x) (hf1 : f x ≤ 1) :
    reinforcementProb p f x ∈ Icc (min p (1 - p)) (max p (1 - p)) := by
  simp only [reinforcementProb_def, mem_Icc]
  have h1f : 0 ≤ 1 - f x := by linarith
  constructor
  · by_cases hp : p ≤ 1 - p
    · rw [min_eq_left hp]; nlinarith
    · push Not at hp; rw [min_eq_right hp.le]; nlinarith
  · by_cases hp : p ≤ 1 - p
    · rw [max_eq_right hp]; nlinarith
    · push Not at hp; rw [max_eq_left hp.le]; nlinarith

theorem reinforcementProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    {x : ℝ} (hf0 : 0 ≤ f x) (hf1 : f x ≤ 1) :
    0 < reinforcementProb p f x := by
  have h := reinforcementProb_mem_Icc p hf0 hf1
  exact lt_of_lt_of_le (lt_min hp0 (by linarith)) h.1

theorem reinforcementProb_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    {x : ℝ} (hf0 : 0 ≤ f x) (hf1 : f x ≤ 1) :
    reinforcementProb p f x < 1 := by
  have h := reinforcementProb_mem_Icc p hf0 hf1
  exact lt_of_le_of_lt h.2 (max_lt hp1 (by linarith))

/-- The fixed-sample transition polynomial `H(x)` on `[-1, 1]` defined in `\eqref{H_defn}`. -/
def driftPoly (k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) *
    ∑ i ∈ Finset.range (k + 1),
      reinforcementProb p f ((i : ℝ) / k) * (k.choose i : ℝ) *
        (1 + x) ^ i * (1 - x) ^ (k - i) - 1

theorem driftPoly_def (k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    driftPoly k p f x =
      (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) *
        ∑ i ∈ Finset.range (k + 1),
          reinforcementProb p f ((i : ℝ) / k) * (k.choose i : ℝ) *
            (1 + x) ^ i * (1 - x) ^ (k - i) - 1 := by
  unfold driftPoly; rfl

/-- Connection between `driftPoly k p f x` and the `k`-th Bernstein polynomial operator of
`y ↦ 2 g(y) - 1` evaluated at `y = (1 + x) / 2`. -/
theorem driftPoly_eq_bernsteinOperator (k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    driftPoly k p f x =
      (Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)).eval
        ((1 + x) / 2) := by
  rw [driftPoly_def, Polynomial.eval_bernsteinOperator]
  have h2k : (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) = 2 * ((2 : ℝ) ^ k)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast]
  have hsum1 : ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ((1 + x) / 2) ^ i * (1 - (1 + x) / 2) ^ (k - i) = 1 := by
    have h := (add_pow ((1 + x) / 2) (1 - (1 + x) / 2) k).symm
    have h1 : (1 + x) / 2 + (1 - (1 + x) / 2) = 1 := by ring
    rw [h1, one_pow] at h
    convert h using 2 with i
    ring
  rw [h2k, Fin.sum_univ_eq_sum_range (f := fun i ↦
    (2 * reinforcementProb p f ((i : ℝ) / k) - 1) *
      (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2))]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (2 * reinforcementProb p f ((i : ℝ) / k) - 1) *
        (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2) =
      2 * ((2 : ℝ) ^ k)⁻¹ * (reinforcementProb p f ((i : ℝ) / k) * (k.choose i : ℝ) *
        (1 + x) ^ i * (1 - x) ^ (k - i)) -
      (k.choose i : ℝ) * ((1 + x) / 2) ^ i * (1 - (1 + x) / 2) ^ (k - i) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hpow : ((1 + x) / 2) ^ i * (1 - (1 + x) / 2) ^ (k - i) =
        ((2 : ℝ) ^ k)⁻¹ * ((1 + x) ^ i * (1 - x) ^ (k - i)) := by
      have hsub : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
      rw [hsub, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      have h2i : ((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ (k - i))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by
        rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hik]
      calc (1 + x) ^ i * ((2 : ℝ) ^ i)⁻¹ * ((1 - x) ^ (k - i) * ((2 : ℝ) ^ (k - i))⁻¹)
          = (((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ (k - i))⁻¹) * ((1 + x) ^ i * (1 - x) ^ (k - i)) := by
              ring
        _ = ((2 : ℝ) ^ k)⁻¹ * ((1 + x) ^ i * (1 - x) ^ (k - i)) := by rw [h2i]
    rw [mul_assoc (k.choose i : ℝ), hpow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]

theorem driftPoly_mem_Icc {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    driftPoly k p f x ∈ Icc (-1 : ℝ) 1 := by
  rw [driftPoly_eq_bernsteinOperator, Polynomial.eval_bernsteinOperator]
  have hy0 : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
  have hy1 : (1 + x) / 2 ≤ 1 := by linarith [hx.2]
  have hsum1 : ∑ i : Fin (k + 1), (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2) = 1 := by
    have h := Polynomial.sum_intervalBernstein 0 1 k ((1 + x) / 2)
    simp only [Polynomial.intervalBernstein_def, sub_zero, div_one] at h
    rw [Fin.sum_univ_eq_sum_range (f := fun i ↦ (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2))]
    exact h
  have hnonneg : ∀ i : Fin (k + 1), 0 ≤ (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2) :=
    fun i ↦ Polynomial.bernsteinPolynomial_eval_nonneg hy0 hy1
  have hcoeff : ∀ i : Fin (k + 1),
      2 * reinforcementProb p f ((i : ℝ) / k) - 1 ∈ Icc (-1 : ℝ) 1 := by
    intro i
    have hik : (i : ℝ) / k ∈ Icc (0 : ℝ) 1 := by
      by_cases hk : k = 0
      · simp [hk]
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))]
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
    have hg := reinforcementProb_mem_Icc p (hf _ hik).1 (hf _ hik).2
    have hmin : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
    have hmax : max p (1 - p) ≤ 1 := max_le hp1 (by linarith)
    exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = ∑ i : Fin (k + 1), (-1) * (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2) := by
            rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ i : Fin (k + 1), (2 * reinforcementProb p f ((i : ℝ) / k) - 1) *
            (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoeff i).1 (hnonneg i)
  · calc ∑ i : Fin (k + 1), (2 * reinforcementProb p f ((i : ℝ) / k) - 1) *
            (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2)
        ≤ ∑ i : Fin (k + 1), 1 * (bernsteinPolynomial ℝ k i).eval ((1 + x) / 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoeff i).2 (hnonneg i)
      _ = 1 := by rw [← Finset.mul_sum, hsum1, one_mul]

@[simp]
theorem driftPoly_neg_one (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    driftPoly k p f (-1) = 2 * reinforcementProb p f 0 - 1 := by
  rw [driftPoly_eq_bernsteinOperator]
  have h0 : (1 + (-1 : ℝ)) / 2 = 0 := by ring
  rw [h0, Polynomial.eval_zero_bernsteinOperator]

@[simp]
theorem driftPoly_one {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (f : ℝ → ℝ) :
    driftPoly k p f 1 = 2 * reinforcementProb p f 1 - 1 := by
  rw [driftPoly_eq_bernsteinOperator]
  have h1 : (1 + (1 : ℝ)) / 2 = 1 := by ring
  rw [h1, Polynomial.eval_one_bernsteinOperator (Nat.pos_iff_ne_zero.mp hk)]

/-- First derivative formula `\eqref{H_derivative}` for `driftPoly k p f`. -/
theorem hasDerivAt_driftPoly {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (driftPoly k p f)
      ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * (2 * p - 1) *
        ∑ i ∈ Finset.range k,
          (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
            (1 + x) ^ i * (1 - x) ^ (k - 1 - i)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have heq : driftPoly (m + 1) p f =
      fun t ↦ (Polynomial.bernsteinOperator (m + 1) (fun y ↦ 2 * reinforcementProb p f y - 1)).eval
        ((1 + t) / 2) := funext (driftPoly_eq_bernsteinOperator (m + 1) p f)
  rw [heq]
  have h_inner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add 1).div_const 2
  have h_poly :=
    (Polynomial.bernsteinOperator (m + 1) (fun y ↦ 2 * reinforcementProb p f y - 1)).hasDerivAt
      ((1 + x) / 2)
  have h_comp := h_poly.comp x h_inner
  dsimp only [Function.comp_def] at h_comp
  convert h_comp using 1
  rw [Polynomial.derivative_bernsteinOperator_succ]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
    Finset.sum_range, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  have h2m : (2 : ℝ) ^ ((1 : ℤ) - ((m + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
    have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast]
  rw [h2m]
  simp only [Nat.succ_sub_one]
  have hterm : ∀ i : Fin (m + 1),
      ((2 * reinforcementProb p f (((i : ℝ) + 1) / ((m : ℝ) + 1)) - 1) -
        (2 * reinforcementProb p f ((i : ℝ) / ((m : ℝ) + 1)) - 1)) *
      (bernsteinPolynomial ℝ m i).eval ((1 + x) / 2) =
      2 * (2 * p - 1) * ((2 : ℝ) ^ m)⁻¹ *
        ((f (((i : ℝ) + 1) / ((m : ℝ) + 1)) - f ((i : ℝ) / ((m : ℝ) + 1))) *
          (m.choose i : ℝ) * (1 + x) ^ (i : ℕ) * (1 - x) ^ (m - i)) := by
    intro i
    simp only [reinforcementProb_apply, bernsteinPolynomial, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one]
    have him : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.2
    have hpow : ((1 + x) / 2) ^ (i : ℕ) * (1 - (1 + x) / 2) ^ (m - i) =
        ((2 : ℝ) ^ m)⁻¹ * ((1 + x) ^ (i : ℕ) * (1 - x) ^ (m - i)) := by
      have hsub : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
      rw [hsub, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      have h2i : ((2 : ℝ) ^ (i : ℕ))⁻¹ * ((2 : ℝ) ^ (m - i))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
        rw [← mul_inv, ← pow_add, Nat.add_sub_of_le him]
      calc (1 + x) ^ (i : ℕ) * ((2 : ℝ) ^ (i : ℕ))⁻¹ * ((1 - x) ^ (m - i) * ((2 : ℝ) ^ (m - i))⁻¹)
          = (((2 : ℝ) ^ (i : ℕ))⁻¹ * ((2 : ℝ) ^ (m - i))⁻¹) *
              ((1 + x) ^ (i : ℕ) * (1 - x) ^ (m - i)) := by ring
        _ = ((2 : ℝ) ^ m)⁻¹ * ((1 + x) ^ (i : ℕ) * (1 - x) ^ (m - i)) := by rw [h2i]
    rw [mul_assoc (m.choose i : ℝ), hpow]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  push_cast
  ring

/-- Second derivative formula for `driftPoly k p f` used in Proposition 4.3 (`prop:main_2`). -/
theorem hasDerivAt_deriv_driftPoly {k : ℕ} (hk : 2 ≤ k) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (driftPoly k p f))
      ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1) * (2 * p - 1) *
        ∑ j ∈ Finset.range (k - 1),
          (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
            ((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk1 : 1 ≤ 2 + m := by omega
  have hderiv_eq : deriv (driftPoly (2 + m) p f) =
      fun t ↦ (2 : ℝ) ^ ((1 : ℤ) - ((2 + m : ℕ) : ℤ)) * ((2 + m : ℕ) : ℝ) * (2 * p - 1) *
        ∑ i ∈ Finset.range (2 + m),
          (f (((i : ℝ) + 1) / ((2 + m : ℕ) : ℝ)) - f ((i : ℝ) / ((2 + m : ℕ) : ℝ))) *
            (((2 + m - 1).choose i : ℝ) * (1 + t) ^ i * (1 - t) ^ (2 + m - 1 - i)) := by
    ext t
    rw [(hasDerivAt_driftPoly hk1 p f t).deriv]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hderiv_eq]
  let c : ℕ → ℝ := fun i ↦
    f (((i : ℝ) + 1) / ((2 + m : ℕ) : ℝ)) - f ((i : ℝ) / ((2 + m : ℕ) : ℝ))
  have hsum_eq : ∀ t : ℝ,
      ∑ i ∈ Finset.range (2 + m),
        c i * (((2 + m - 1).choose i : ℝ) * (1 + t) ^ i * (1 - t) ^ (2 + m - 1 - i)) =
      (2 : ℝ) ^ (m + 1) *
        (Polynomial.bernsteinOperator (m + 1) (fun y ↦ c (Nat.floor (y * ((m + 1 : ℕ) : ℝ))))).eval
          ((1 + t) / 2) := by
    intro t
    rw [Polynomial.eval_bernsteinOperator]
    have hidx : 2 + m - 1 = m + 1 := by omega
    have hrange : 2 + m = m + 1 + 1 := by omega
    rw [hidx, hrange, Fin.sum_univ_eq_sum_range (f := fun i ↦
      c (Nat.floor (((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ))) *
        (bernsteinPolynomial ℝ (m + 1) i).eval ((1 + t) / 2)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfloor : Nat.floor (((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ)) = i := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hm1, Nat.floor_natCast]
    rw [hfloor]
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hpow : ((1 + t) / 2) ^ i * (1 - (1 + t) / 2) ^ (m + 1 - i) =
        ((2 : ℝ) ^ (m + 1))⁻¹ * ((1 + t) ^ i * (1 - t) ^ (m + 1 - i)) := by
      have hsub : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
      rw [hsub, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      have h2i : ((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ (m + 1 - i))⁻¹ = ((2 : ℝ) ^ (m + 1))⁻¹ := by
        rw [← mul_inv, ← pow_add, Nat.add_sub_of_le him]
      calc (1 + t) ^ i * ((2 : ℝ) ^ i)⁻¹ * ((1 - t) ^ (m + 1 - i) * ((2 : ℝ) ^ (m + 1 - i))⁻¹)
          = (((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ (m + 1 - i))⁻¹) *
              ((1 + t) ^ i * (1 - t) ^ (m + 1 - i)) := by ring
        _ = ((2 : ℝ) ^ (m + 1))⁻¹ * ((1 + t) ^ i * (1 - t) ^ (m + 1 - i)) := by rw [h2i]
    rw [show c i * (((m + 1).choose i : ℝ) * ((1 + t) / 2) ^ i *
          (1 - (1 + t) / 2) ^ (m + 1 - i)) =
        c i * ((m + 1).choose i : ℝ) *
          (((1 + t) / 2) ^ i * (1 - (1 + t) / 2) ^ (m + 1 - i)) by ring, hpow]
    have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    field_simp [h2ne]
  have hfun_eq : (fun t ↦ (2 : ℝ) ^ ((1 : ℤ) - ((2 + m : ℕ) : ℤ)) * ((2 + m : ℕ) : ℝ) *
      (2 * p - 1) * ∑ i ∈ Finset.range (2 + m),
        c i * (((2 + m - 1).choose i : ℝ) * (1 + t) ^ i * (1 - t) ^ (2 + m - 1 - i))) =
      fun t ↦ ((2 : ℝ) ^ ((1 : ℤ) - ((2 + m : ℕ) : ℤ)) * ((2 + m : ℕ) : ℝ) *
        (2 * p - 1) * (2 : ℝ) ^ (m + 1)) *
        (Polynomial.bernsteinOperator (m + 1)
          (fun y ↦ c (Nat.floor (y * ((m + 1 : ℕ) : ℝ))))).eval ((1 + t) / 2) := by
    ext t; rw [hsum_eq t]; ring
  rw [hfun_eq]
  have h_inner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add 1).div_const 2
  have h_poly :=
    (Polynomial.bernsteinOperator (m + 1)
      (fun y ↦ c (Nat.floor (y * ((m + 1 : ℕ) : ℝ))))).hasDerivAt ((1 + x) / 2)
  have h_deriv := (h_poly.comp x h_inner).const_mul
    ((2 : ℝ) ^ ((1 : ℤ) - ((2 + m : ℕ) : ℤ)) * ((2 + m : ℕ) : ℝ) *
      (2 * p - 1) * (2 : ℝ) ^ (m + 1))
  dsimp only [Function.comp_def] at h_deriv
  convert h_deriv using 1
  rw [Polynomial.derivative_bernsteinOperator_succ]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
    Finset.sum_range, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  have hidx1 : 2 + m - 1 = m + 1 := by omega
  have hidx2 : 2 + m - 2 = m := by omega
  rw [hidx1, hidx2]
  have hterm : ∀ j : Fin (m + 1),
      (c (Nat.floor ((((j : ℝ) + 1) / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ))) -
        c (Nat.floor (((j : ℝ) / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ)))) *
      (bernsteinPolynomial ℝ m j).eval ((1 + x) / 2) =
      ((2 : ℝ) ^ m)⁻¹ *
        ((f (((j : ℝ) + 2) / ((2 + m : ℕ) : ℝ)) -
          2 * f (((j : ℝ) + 1) / ((2 + m : ℕ) : ℝ)) +
          f ((j : ℝ) / ((2 + m : ℕ) : ℝ))) *
          (m.choose j : ℝ) * (1 + x) ^ (j : ℕ) * (1 - x) ^ (m - j)) := by
    intro j
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1' : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hfl1 : Nat.floor ((((j : ℝ) + 1) / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ)) = j + 1 := by
      rw [hm1', div_mul_cancel₀ _ hm1, ← Nat.cast_add_one, Nat.floor_natCast]
    have hfl0 : Nat.floor (((j : ℝ) / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ)) = j := by
      rw [hm1', div_mul_cancel₀ _ hm1, Nat.floor_natCast]
    rw [hfl1, hfl0]
    simp only [c, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hjm : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
    have hsub : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
    have h2i : ((2 : ℝ) ^ (j : ℕ))⁻¹ * ((2 : ℝ) ^ (m - j))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
      rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hjm]
    have hpow : ((1 + x) / 2) ^ (j : ℕ) * (1 - (1 + x) / 2) ^ (m - j) =
        ((2 : ℝ) ^ m)⁻¹ * ((1 + x) ^ (j : ℕ) * (1 - x) ^ (m - j)) := by
      rw [hsub, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      calc (1 + x) ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹ * ((1 - x) ^ (m - j) * ((2 : ℝ) ^ (m - j))⁻¹)
          = (((2 : ℝ) ^ (j : ℕ))⁻¹ * ((2 : ℝ) ^ (m - j))⁻¹) *
              ((1 + x) ^ (j : ℕ) * (1 - x) ^ (m - j)) := by ring
        _ = ((2 : ℝ) ^ m)⁻¹ * ((1 + x) ^ (j : ℕ) * (1 - x) ^ (m - j)) := by rw [h2i]
    rw [mul_assoc (m.choose j : ℝ), hpow]
    push_cast
    ring
  rw [Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
  have h2pow : (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m)⁻¹ = 2 := by
    rw [pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  push_cast
  calc
    (2 : ℝ) ^ ((1 : ℤ) - (2 + (m : ℤ))) * (2 + (m : ℝ)) * (2 + (m : ℝ) - 1) * (2 * p - 1) *
        ∑ j : Fin (m + 1),
          (f (((j : ℝ) + 2) / (2 + (m : ℝ))) - 2 * f (((j : ℝ) + 1) / (2 + (m : ℝ))) +
            f ((j : ℝ) / (2 + (m : ℝ)))) *
          (m.choose j : ℝ) * (1 + x) ^ (j : ℕ) * (1 - x) ^ (m - j)
      = (2 : ℝ) ^ ((1 : ℤ) - (2 + (m : ℤ))) * (2 + (m : ℝ)) * (2 + (m : ℝ) - 1) * (2 * p - 1) *
          ((2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m)⁻¹ * (1 / 2)) *
          ∑ j : Fin (m + 1),
            (f (((j : ℝ) + 2) / (2 + (m : ℝ))) - 2 * f (((j : ℝ) + 1) / (2 + (m : ℝ))) +
              f ((j : ℝ) / (2 + (m : ℝ)))) *
            (m.choose j : ℝ) * (1 + x) ^ (j : ℕ) * (1 - x) ^ (m - j) := by
          rw [h2pow]; ring
    _ = _ := by ring

/-- Centered drift `h(x) = H(x) - x` defined in `\eqref{h_error_defns}`. -/
def driftDiff (k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  driftPoly k p f x - x

theorem driftDiff_def (k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    driftDiff k p f x = driftPoly k p f x - x := by
  unfold driftDiff; rfl

theorem driftDiff_bdd_linear {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |driftDiff k p f x| ≤ 1 + |x| := by
  rw [driftDiff_def]
  have hH : driftPoly k p f x ∈ Icc (-1 : ℝ) 1 := driftPoly_mem_Icc hp0 hp1 hf hx
  have habsH : |driftPoly k p f x| ≤ 1 := abs_le.mpr ⟨hH.1, hH.2⟩
  calc |driftPoly k p f x - x| ≤ |driftPoly k p f x| + |x| := abs_sub _ _
    _ ≤ 1 + |x| := add_le_add_left habsH _

/-- Growing-sample transition polynomial `H_n(x)` defined in `\eqref{H_{n}_defn}`. -/
def driftPolySeq (k : ℕ → ℕ) (p : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  driftPoly (k n) p f x

theorem driftPolySeq_def (k : ℕ → ℕ) (p : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    driftPolySeq k p f n x = driftPoly (k n) p f x := by
  unfold driftPolySeq; rfl

/-- Rescaled reinforcement function `\hat{g}(x) = 2 g(x) - 1` on `[0, 1]`. -/
def scaledReinforcement (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * reinforcementProb p f x - 1

theorem scaledReinforcement_def (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scaledReinforcement p f x = 2 * reinforcementProb p f x - 1 := by
  unfold scaledReinforcement; rfl

/-- Limiting centered drift `\hat{h}(x) = 2 g((1 + x) / 2) - x - 1` defined in
`\eqref{hat_h_error_defns}`. -/
def limitDrift (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  scaledReinforcement p f ((1 + x) / 2) - x

theorem limitDrift_def (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    limitDrift p f x = scaledReinforcement p f ((1 + x) / 2) - x := by
  unfold limitDrift; rfl

theorem limitDrift_bdd_linear {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |limitDrift p f x| ≤ 1 + |x| := by
  rw [limitDrift_def, scaledReinforcement_def]
  have hy : (1 + x) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg := reinforcementProb_mem_Icc p (hf _ hy).1 (hf _ hy).2
  have hmin : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
  have hmax : max p (1 - p) ≤ 1 := max_le hp1 (by linarith)
  have hg_abs : |2 * reinforcementProb p f ((1 + x) / 2) - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
  calc |2 * reinforcementProb p f ((1 + x) / 2) - 1 - x|
      ≤ |2 * reinforcementProb p f ((1 + x) / 2) - 1| + |x| := abs_sub _ _
    _ ≤ 1 + |x| := add_le_add_left hg_abs _

/-- Without-replacement transition function `F_n(x)` defined in `\eqref{F_{n}_defn}` via
generalized binomial coefficients `Ring.choose`. -/
def hypergeomDrift (n k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (n.choose k : ℝ)⁻¹ *
    ∑ i ∈ Finset.range (k + 1),
      reinforcementProb p f ((i : ℝ) / k) *
        Ring.choose ((n : ℝ) * (1 + x) / 2) i *
        Ring.choose ((n : ℝ) * (1 - x) / 2) (k - i) - 1

theorem hypergeomDrift_def (n k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hypergeomDrift n k p f x =
      2 * (n.choose k : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          reinforcementProb p f ((i : ℝ) / k) *
            Ring.choose ((n : ℝ) * (1 + x) / 2) i *
            Ring.choose ((n : ℝ) * (1 - x) / 2) (k - i) - 1 := by
  unfold hypergeomDrift; rfl

/-- Centered without-replacement drift `f_n(x) = F_n(x) - x`. -/
def hypergeomDriftDiff (n k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  hypergeomDrift n k p f x - x

theorem hypergeomDriftDiff_def (n k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hypergeomDriftDiff n k p f x = hypergeomDrift n k p f x - x := by
  unfold hypergeomDriftDiff; rfl

private lemma ring_choose_add (r s : ℝ) (k : ℕ) :
    Ring.choose (r + s) k =
      ∑ i ∈ Finset.range (k + 1), Ring.choose r i * Ring.choose s (k - i) := by
  have hpoch := Ring.descPochhammer_smeval_add (R := ℝ) (r := r) (s := s) k (Commute.all r s)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Ring.choose_eq_smul, smul_eq_mul, hpoch, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul]
  have hcho : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hifac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hkifac : ((k - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp [hfac_ne, hifac, hkifac]
  calc (k.choose i : ℝ) *
        (descPochhammer ℤ i).smeval r * (descPochhammer ℤ (k - i)).smeval s *
        (i.factorial : ℝ) * ((k - i).factorial : ℝ)
      = ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) *
          ((descPochhammer ℤ i).smeval r * (descPochhammer ℤ (k - i)).smeval s) := by ring
    _ = _ := by rw [hcho, mul_assoc]

private lemma ring_mul_choose_succ (r : ℝ) (i : ℕ) :
    (((i + 1 : ℕ) : ℝ)) * Ring.choose r (i + 1) = r * Ring.choose (r - 1) i := by
  have h := Ring.choose_smul_choose r (Nat.succ_pos i)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.succ_sub_one,
    Nat.cast_one] at h
  exact h

/-- Chu–Vandermonde identity `\eqref{0th_moment}` for generalized binomial coefficients on `ℝ`. -/
theorem hypergeom_zero_moment (n k : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1),
      Ring.choose ((n : ℝ) * y) i * Ring.choose ((n : ℝ) * (1 - y)) (k - i) =
    (n.choose k : ℝ) := by
  rw [← ring_choose_add]
  have hsum : (n : ℝ) * y + (n : ℝ) * (1 - y) = (n : ℝ) := by ring
  rw [hsum, Ring.choose_natCast]

/-- First moment identity `\eqref{1st_moment}` for generalized hypergeometric weights. -/
theorem hypergeom_first_moment {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1),
      ((i : ℝ) / k) * Ring.choose ((n : ℝ) * y) i * Ring.choose ((n : ℝ) * (1 - y)) (k - i) =
    y * (n.choose k : ℝ) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hterm : ∀ i ∈ Finset.range (k' + 1),
      (((i + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) *
        Ring.choose (((n' + 1 : ℕ) : ℝ) * y) (i + 1) *
        Ring.choose (((n' + 1 : ℕ) : ℝ) * (1 - y)) (k' + 1 - (i + 1)) =
      y * (((n' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) *
        (Ring.choose (((n' + 1 : ℕ) : ℝ) * y - 1) i *
          Ring.choose (((n' + 1 : ℕ) : ℝ) * (1 - y)) (k' - i)) := by
    intro i _
    have hch := ring_mul_choose_succ (((n' + 1 : ℕ) : ℝ) * y) i
    have hsubk : k' + 1 - (i + 1) = k' - i := Nat.succ_sub_succ k' i
    rw [hsubk]
    have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk1]
    calc (((i + 1 : ℕ) : ℝ) * Ring.choose (((n' + 1 : ℕ) : ℝ) * y) (i + 1)) *
          Ring.choose (((n' + 1 : ℕ) : ℝ) * (1 - y)) (k' - i)
        = (((n' + 1 : ℕ) : ℝ) * y) * Ring.choose (((n' + 1 : ℕ) : ℝ) * y - 1) i *
            Ring.choose (((n' + 1 : ℕ) : ℝ) * (1 - y)) (k' - i) := by rw [hch]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← ring_choose_add]
  have hsum : ((n' + 1 : ℕ) : ℝ) * y - 1 + ((n' + 1 : ℕ) : ℝ) * (1 - y) = (n' : ℝ) := by
    push_cast; ring
  rw [hsum, Ring.choose_natCast]
  have hcho : (((n' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * (n'.choose k' : ℝ) =
      ((n' + 1).choose (k' + 1) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq n' k'
    have hcast : (((n' + 1) * n'.choose k' : ℕ) : ℝ) =
        (((n' + 1).choose (k' + 1) * (k' + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast ⊢
    have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk1]
    linarith
  rw [mul_assoc, hcho]

/-- Second moment identity `\eqref{2nd_moment}` for generalized hypergeometric weights. -/
theorem hypergeom_second_moment {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1),
      ((i : ℝ) / k) ^ 2 * Ring.choose ((n : ℝ) * y) i *
        Ring.choose ((n : ℝ) * (1 - y)) (k - i) =
    (y * ((n : ℝ) * y * (k : ℝ) + (n : ℝ) * (1 - y) - (k : ℝ)) /
      ((k : ℝ) * ((n : ℝ) - 1))) * (n.choose k : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, Nat.cast_one, div_one, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
      one_pow, one_mul, Ring.choose_one_right, Nat.choose_one_right]
    rw [Ring.choose_zero_right, mul_one]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn1]
    ring
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk2
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsum1 := hypergeom_first_moment (by omega : 1 ≤ 2 + n') (by omega : 1 ≤ 2 + k') y
    have hsplit : ∑ i ∈ Finset.range (2 + k' + 1),
        ((i : ℝ) / ((2 + k' : ℕ) : ℝ)) ^ 2 *
          Ring.choose (((2 + n' : ℕ) : ℝ) * y) i *
          Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (2 + k' - i) =
        ∑ i ∈ Finset.range (2 + k' + 1),
          (((i : ℝ) * ((i : ℝ) - 1)) / ((2 + k' : ℕ) : ℝ) ^ 2) *
            Ring.choose (((2 + n' : ℕ) : ℝ) * y) i *
            Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (2 + k' - i) +
        (1 / ((2 + k' : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range (2 + k' + 1),
            ((i : ℝ) / ((2 + k' : ℕ) : ℝ)) *
              Ring.choose (((2 + n' : ℕ) : ℝ) * y) i *
              Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (2 + k' - i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hkpos : ((2 + k' : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hkpos]
      ring
    rw [hsplit, hsum1]
    have hrange : 2 + k' + 1 = (k' + 1) + 2 := by omega
    rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    have hterm2 : ∀ j ∈ Finset.range (k' + 1),
        ((((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) / ((2 + k' : ℕ) : ℝ) ^ 2) *
          Ring.choose (((2 + n' : ℕ) : ℝ) * y) (j + 2) *
          Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (2 + k' - (j + 2)) =
        (((2 + n' : ℕ) : ℝ) * y * (((2 + n' : ℕ) : ℝ) * y - 1) / ((2 + k' : ℕ) : ℝ) ^ 2) *
          (Ring.choose (((2 + n' : ℕ) : ℝ) * y - 2) j *
            Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (k' - j)) := by
      intro j _
      have h1 := ring_mul_choose_succ (((2 + n' : ℕ) : ℝ) * y) (j + 1)
      have h2 := ring_mul_choose_succ (((2 + n' : ℕ) : ℝ) * y - 1) j
      have hsub1 : ((2 + n' : ℕ) : ℝ) * y - 1 - 1 = ((2 + n' : ℕ) : ℝ) * y - 2 := by ring
      rw [hsub1] at h2
      have hch2 : (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) *
          Ring.choose (((2 + n' : ℕ) : ℝ) * y) (j + 2) =
          (((2 + n' : ℕ) : ℝ) * y) * (((2 + n' : ℕ) : ℝ) * y - 1) *
            Ring.choose (((2 + n' : ℕ) : ℝ) * y - 2) j := by
        have hj1 : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        have hj2 : (j + 1) + 1 = j + 2 := rfl
        calc (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) *
              Ring.choose (((2 + n' : ℕ) : ℝ) * y) (j + 2)
            = ((j + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) *
                Ring.choose (((2 + n' : ℕ) : ℝ) * y) (j + 1 + 1)) := by
                rw [hj1, ← hj2]; ring
          _ = (((2 + n' : ℕ) : ℝ) * y) *
                (((j + 1 : ℕ) : ℝ) * Ring.choose (((2 + n' : ℕ) : ℝ) * y - 1) (j + 1)) := by
                rw [h1]; ring
          _ = _ := by rw [h2]; ring
      have hsubk : 2 + k' - (j + 2) = k' - j := by omega
      rw [hsubk]
      have hkpos : ((2 + k' : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hkpos]
      calc (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
            Ring.choose (((2 + n' : ℕ) : ℝ) * y) (j + 2)) *
            Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (k' - j)
          = (((2 + n' : ℕ) : ℝ) * y * (((2 + n' : ℕ) : ℝ) * y - 1) *
              Ring.choose (((2 + n' : ℕ) : ℝ) * y - 2) j) *
              Ring.choose (((2 + n' : ℕ) : ℝ) * (1 - y)) (k' - j) := by rw [hch2]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, ← ring_choose_add]
    have hsum2 : ((2 + n' : ℕ) : ℝ) * y - 2 + ((2 + n' : ℕ) : ℝ) * (1 - y) = (n' : ℝ) := by
      push_cast; ring
    rw [hsum2, Ring.choose_natCast]
    have hcho1 : ((2 + n' : ℕ) : ℝ) * ((n' + 1).choose (k' + 1) : ℝ) =
        ((2 + k' : ℕ) : ℝ) * ((2 + n').choose (2 + k') : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (n' + 1) (k' + 1)
      have hcast : (((n' + 2) * (n' + 1).choose (k' + 1) : ℕ) : ℝ) =
          (((n' + 2).choose (k' + 2) * (k' + 2) : ℕ) : ℝ) := by exact_mod_cast h
      have hn2 : n' + 2 = 2 + n' := by omega
      have hk2' : k' + 2 = 2 + k' := by omega
      rw [hn2, hk2'] at hcast
      push_cast at hcast ⊢
      linarith
    have hcho2 : (((n' + 1 : ℕ) : ℝ)) * (n'.choose k' : ℝ) =
        (((k' + 1 : ℕ) : ℝ)) * ((n' + 1).choose (k' + 1) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq n' k'
      have hcast : (((n' + 1) * n'.choose k' : ℕ) : ℝ) =
          (((n' + 1).choose (k' + 1) * (k' + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hcast ⊢
      linarith
    have hkpos : ((2 + k' : ℕ) : ℝ) ≠ 0 := by positivity
    have hn1pos : ((2 + n' : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    have hcho_rel : (n'.choose k' : ℝ) =
        (((k' + 1 : ℕ) : ℝ) * ((2 + k' : ℕ) : ℝ)) /
          (((n' + 1 : ℕ) : ℝ) * ((2 + n' : ℕ) : ℝ)) * ((2 + n').choose (2 + k') : ℝ) := by
      have hn1ne : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2ne : ((2 + n' : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1ne, hn2ne]
      calc (n'.choose k' : ℝ) * ((n' + 1 : ℕ) : ℝ) * ((2 + n' : ℕ) : ℝ)
          = (((n' + 1 : ℕ) : ℝ) * (n'.choose k' : ℝ)) * ((2 + n' : ℕ) : ℝ) := by ring
        _ = (((k' + 1 : ℕ) : ℝ) * ((n' + 1).choose (k' + 1) : ℝ)) * ((2 + n' : ℕ) : ℝ) := by
              rw [hcho2]
        _ = ((k' + 1 : ℕ) : ℝ) * (((2 + n' : ℕ) : ℝ) * ((n' + 1).choose (k' + 1) : ℝ)) := by
              ring
        _ = ((k' + 1 : ℕ) : ℝ) * (((2 + k' : ℕ) : ℝ) * ((2 + n').choose (2 + k') : ℝ)) := by
              rw [hcho1]
        _ = _ := by ring
    rw [hcho_rel]
    push_cast at hkpos hn1pos ⊢
    field_simp [hkpos, hn1pos]
    ring

/-- Centered second moment identity `\eqref{2nd_moment_centered}` for `hypergeomDrift`. -/
theorem hypergeom_second_central_moment {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1),
      ((i : ℝ) / k - y) ^ 2 * Ring.choose ((n : ℝ) * y) i *
        Ring.choose ((n : ℝ) * (1 - y)) (k - i) =
    (y * (1 - y) * ((n : ℝ) - (k : ℝ)) / ((k : ℝ) * ((n : ℝ) - 1))) * (n.choose k : ℝ) := by
  have h0 := hypergeom_zero_moment n k y
  have h1 := hypergeom_first_moment (by omega : 1 ≤ n) hk y
  have h2 := hypergeom_second_moment hn hk y
  have hexp : ∑ i ∈ Finset.range (k + 1),
      ((i : ℝ) / k - y) ^ 2 * Ring.choose ((n : ℝ) * y) i *
        Ring.choose ((n : ℝ) * (1 - y)) (k - i) =
      ∑ i ∈ Finset.range (k + 1),
        ((i : ℝ) / k) ^ 2 * Ring.choose ((n : ℝ) * y) i *
          Ring.choose ((n : ℝ) * (1 - y)) (k - i) -
      2 * y * ∑ i ∈ Finset.range (k + 1),
        ((i : ℝ) / k) * Ring.choose ((n : ℝ) * y) i *
          Ring.choose ((n : ℝ) * (1 - y)) (k - i) +
      y ^ 2 * ∑ i ∈ Finset.range (k + 1),
        Ring.choose ((n : ℝ) * y) i * Ring.choose ((n : ℝ) * (1 - y)) (k - i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, h2, h1, h0]
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hn1pos : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hkpos, hn1pos]
  ring

/-! ### Stochastic Process Models and Asymptotic Order Notation -/

/-- Number of `+1`-valued steps among the `k` sampled time-stamps `U_{n,1}, ..., U_{n,k}`,
defined in `\eqref{C_{n}^{+}}`. -/
def samplePlusCount {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (U : Fin k → ℕ) (ω : Ω) : ℕ :=
  ∑ i : Fin k, if X (U i) ω = 1 then 1 else 0

theorem samplePlusCount_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (U : Fin k → ℕ) (ω : Ω) :
    samplePlusCount X k U ω = ∑ i : Fin k, if X (U i) ω = 1 then 1 else 0 := by
  unfold samplePlusCount; rfl

theorem samplePlusCount_le {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (U : Fin k → ℕ) (ω : Ω) :
    samplePlusCount X k U ω ≤ k := by
  rw [samplePlusCount_def]
  calc ∑ i : Fin k, (if X (U i) ω = 1 then 1 else 0) ≤ ∑ _i : Fin k, 1 :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = k := by simp

/-- Position `S_n = ∑_{i=1}^n X_i` of the elephant walker at time-stamp `n` (`\eqref{S_{n}}`). -/
def walkPosition {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, X i ω

theorem walkPosition_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkPosition X n ω = ∑ i ∈ Finset.Icc 1 n, X i ω := by
  unfold walkPosition; rfl

@[simp]
theorem walkPosition_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    walkPosition X 0 ω = 0 := by simp [walkPosition]

theorem walkPosition_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkPosition X (n + 1) ω = walkPosition X n ω + X (n + 1) ω := by
  simp [walkPosition, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

theorem abs_walkPosition_le {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (n : ℕ) (ω : Ω) :
    |walkPosition X n ω| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkPosition_succ, Nat.cast_succ]
    have h1 : |X (n + 1) ω| = 1 := by
      rcases hX n ω with h | h <;> simp [h]
    calc |walkPosition X n ω + X (n + 1) ω|
        ≤ |walkPosition X n ω| + |X (n + 1) ω| := abs_add_le _ _
      _ ≤ (n : ℝ) + 1 := add_le_add ih h1.le

theorem walkPosition_div_mem_Icc {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    walkPosition X n ω / n ∈ Icc (-1 : ℝ) 1 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [mem_Icc, le_div_iff₀ hnpos, div_le_iff₀ hnpos, neg_one_mul, one_mul]
  exact abs_le.mp (abs_walkPosition_le hX n ω)

/-- Elephant random walk with multiple extractions sampled *with replacement*
(`\S\ref{subsec:with}`), with sample-size schedule `k : ℕ → ℕ` (`1 ≤ k n ≤ n` for `n ≥ 1`),
memory parameter `p`, initial bias `q`, and reinforcement function `f : [0, 1] → [0, 1]`. -/
structure IsWithReplacementERW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (k : ℕ → ℕ)
    (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)) (p q : ℝ) (f : ℝ → ℝ) : Prop where
  step_zero : ∀ ω, X 0 ω = 0
  step_pm_one : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1
  adapted_X : StronglyAdapted ℱ X
  measurable_U : ∀ n, Measurable[ℱ (n + 1)] (U n)
  init_rademacher : P.real {ω | X 1 ω = 1} = q
  sample_indep : ∀ n ≥ 1, Indep (MeasurableSpace.comap (U n) inferInstance) (ℱ n) P
  sample_law : ∀ n ≥ 1, ∀ u : Fin (k n) → ℕ,
    P.real {ω | U n ω = u} =
      if ∀ j, u j ∈ Finset.Icc 1 n then ((n : ℝ)⁻¹) ^ (k n) else 0
  cond_step_law : ∀ n ≥ 1,
    P[fun ω ↦ (X (n + 1) ω + 1) / 2 |
      ℱ n ⊔ MeasurableSpace.comap (U n) inferInstance] =ᵐ[P]
    fun ω ↦ reinforcementProb p f
      ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n))

/-- Elephant random walk with multiple extractions sampled *without replacement*
(`\S\ref{subsec:without}`), starting from `n₀` initial i.i.d. `Rademacher(q)` steps (`n₀ = k`
for constant sample size `k`, or `n₀ = 1` when `k n ≤ n` for all `n ≥ 1`). -/
structure IsWithoutReplacementERW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (n₀ : ℕ) (k : ℕ → ℕ)
    (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)) (p q : ℝ) (f : ℝ → ℝ) : Prop where
  step_zero : ∀ ω, X 0 ω = 0
  step_pm_one : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1
  adapted_X : StronglyAdapted ℱ X
  measurable_U : ∀ n, Measurable[ℱ (n + 1)] (U n)
  init_rademacher : ∀ i ∈ Finset.Icc 1 n₀, P.real {ω | X i ω = 1} = q
  sample_indep : ∀ n ≥ n₀, Indep (MeasurableSpace.comap (U n) inferInstance) (ℱ n) P
  sample_law : ∀ n ≥ n₀, ∀ u : Fin (k n) → ℕ,
    P.real {ω | U n ω = u} =
      if Function.Injective u ∧ ∀ j, u j ∈ Finset.Icc 1 n then
        ((n.choose (k n) * (k n).factorial : ℝ))⁻¹
      else 0
  cond_step_law : ∀ n ≥ n₀,
    P[fun ω ↦ (X (n + 1) ω + 1) / 2 |
      ℱ n ⊔ MeasurableSpace.comap (U n) inferInstance] =ᵐ[P]
    fun ω ↦ reinforcementProb p f
      ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n))

/-- Two-sided asymptotic order `a(n) = Θ(b(n))` defined in Section 4.1 (after Corollary 4.8):
there exist `0 < C₁ < C₂` such that `C₁ |b(n)| < |a(n)| < C₂ |b(n)|` for all large `n`. -/
def IsTheta (a b : ℕ → ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧
    ∀ᶠ n in atTop, C₁ * |b n| < |a n| ∧ |a n| < C₂ * |b n|

theorem isTheta_def (a b : ℕ → ℝ) :
    IsTheta a b ↔
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧
        ∀ᶠ n in atTop, C₁ * |b n| < |a n| ∧ |a n| < C₂ * |b n| := by
  unfold IsTheta; rfl

end

end Papers.arxiv_2507_14626
