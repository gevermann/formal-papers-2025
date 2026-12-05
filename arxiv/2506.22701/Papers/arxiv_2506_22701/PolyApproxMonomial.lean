module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Chebyshev–Binomial Monomial Polynomial Approximation

Unconditional formalization of the monomial polynomial approximation bound
(`\label{prop:sacdeva}`, Sachdeva–Vishnoi 2014, Theorem 3.3) used in Section 3
(`\label{sec:upperbk}`) of Shi Jie Yu, *Lower bounds for trace estimation via Block Krylov and
other methods* (`arXiv:2506.22701`):

1. **Exact Chebyshev expansion of $2^s X^s$** (`two_pow_mul_X_pow_eq_sum_chebyshevT`):
   $2^s X^s = \sum_{k=0}^s \binom{s}{k} T_{s - 2k}(X)$ in $\mathbb{R}[X]$.
2. **Sachdeva–Vishnoi monomial approximation** (`exists_poly_approx_monomial`,
   `\label{prop:sacdeva}`): for every positive integer $s \ge 1$ and $0 < \delta < 1$, there exists
   a real polynomial $p_{s, \delta}$ of degree $\lceil \sqrt{2 s \ln(2 / \delta)} \rceil$ such
   that $|p_{s, \delta}(x) - x^s| \le \delta$ for all $x \in [-1, 1]$.

## Main declarations

- `Papers.«arxiv-2506.22701».two_pow_mul_X_pow_eq_sum_chebyshevT`
- `Papers.«arxiv-2506.22701».exists_poly_approx_monomial`

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:upperbk}`):
  - `\label{prop:sacdeva}` (Sachdeva–Vishnoi 2014, Theorem 3.3): `exists_poly_approx_monomial`.
-/

public section

noncomputable section

open MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_22701

/-! ### Chebyshev–binomial expansion and Sachdeva–Vishnoi monomial approximation -/

section MonomialApprox

/-- Exact expansion of $2^s X^s$ in Chebyshev polynomials of the first kind:
$$2^s X^s = \sum_{k=0}^s \binom{s}{k} T_{s - 2k}(X).$$ -/
theorem two_pow_mul_X_pow_eq_sum_chebyshevT (s : ℕ) :
    (2 : ℝ[X]) ^ s * X ^ s =
      ∑ k ∈ Finset.range (s + 1),
        (Nat.choose s k : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : (2 : ℝ[X]) ^ (s + 1) * X ^ (s + 1) = (2 * X) * ((2 : ℝ[X]) ^ s * X ^ s) := by
      ring
    rw [hstep, ih, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (s + 1),
        (2 * X) * ((Nat.choose s k : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))) =
          (Nat.choose s k : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (k : ℤ)) +
          (Nat.choose s k : ℝ[X]) *
            Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      intro k _
      have hcheb := Polynomial.Chebyshev.T_add_one ℝ ((s : ℤ) - 2 * (k : ℤ))
      have h1 : (s : ℤ) - 2 * (k : ℤ) + 1 = (s + 1 : ℤ) - 2 * (k : ℤ) := by ring
      have h2 : (s : ℤ) - 2 * (k : ℤ) - 1 = (s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, h2] at hcheb
      linear_combination -(Nat.choose s k : ℝ[X]) * hcheb
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsplit : ∑ k ∈ Finset.range (s + 2),
          (Nat.choose (s + 1) k : ℝ[X]) *
            Polynomial.Chebyshev.T ℝ (((s + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) =
        (Nat.choose (s + 1) 0 : ℝ[X]) *
            Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (0 : ℤ)) +
          ∑ k ∈ Finset.range (s + 1),
            (Nat.choose (s + 1) (k + 1) : ℝ[X]) *
              Polynomial.Chebyshev.T ℝ (((s + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp
    rw [hsplit]
    have hchoose : ∑ k ∈ Finset.range (s + 1),
          (Nat.choose (s + 1) (k + 1) : ℝ[X]) *
            Polynomial.Chebyshev.T ℝ (((s + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (s + 1),
            (Nat.choose s (k + 1) : ℝ[X]) *
              Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) +
          ∑ k ∈ Finset.range (s + 1),
            (Nat.choose s k : ℝ[X]) *
              Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [hchoose]
    have hhead : (Nat.choose (s + 1) 0 : ℝ[X]) *
          Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (0 : ℤ)) +
        ∑ k ∈ Finset.range (s + 1),
          (Nat.choose s (k + 1) : ℝ[X]) *
            Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (s + 1),
          (Nat.choose s k : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (k : ℤ)) := by
      have h0 : (Nat.choose (s + 1) 0 : ℝ[X]) *
            Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (0 : ℤ)) =
          (Nat.choose s 0 : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (0 : ℤ)) := by
        simp
      rw [h0]
      have hdrop : ∑ k ∈ Finset.range (s + 1),
            (Nat.choose s (k + 1) : ℝ[X]) *
              Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range s,
            (Nat.choose s (k + 1) : ℝ[X]) *
              Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ]
        simp
      rw [hdrop, Finset.sum_range_succ'
        (fun k ↦ (Nat.choose s k : ℝ[X]) *
          Polynomial.Chebyshev.T ℝ ((s + 1 : ℤ) - 2 * (k : ℤ))) s]
      simp [add_comm]
    linear_combination -hhead

/-- Hyperbolic cosine sub-Gaussian bound `(exp t + exp (-t)) / 2 ≤ exp (t ^ 2 / 2)`. -/
private lemma half_exp_add_exp_neg_le (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hmem : ∀ᵐ x : ℝ ∂TauCeti.Probability.rademacherMeasure, id x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]
    simp [Set.mem_Icc]
  have hmean : TauCeti.Probability.rademacherMeasure[id] = 0 :=
    TauCeti.Probability.integral_id_rademacherMeasure
  have hsub :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hmem hmean
  have hmgf := hsub.mgf_le t
  rw [TauCeti.Probability.mgf_id_rademacherMeasure, Real.cosh_eq] at hmgf
  norm_num at hmgf
  exact hmgf

/-- Chernoff tail bound for symmetric binomial sums:
$$2^{-s} \sum_{|s - 2k| > d} \binom{s}{k} \le 2 \exp(-d^2 / (2s)).$$ -/
private lemma rademacher_binomial_tail_le (s : ℕ) (hs : 1 ≤ s) {d : ℝ} (hd : 0 < d) :
    (2 : ℝ)⁻¹ ^ s *
        ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < |(s : ℝ) - 2 * (k : ℝ)|) (Finset.range (s + 1)),
          (Nat.choose s k : ℝ) ≤
      2 * Real.exp (-d ^ 2 / (2 * (s : ℝ))) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hmgf_id : ∀ t : ℝ,
      (2 : ℝ)⁻¹ ^ s * ∑ k ∈ Finset.range (s + 1),
          (Nat.choose s k : ℝ) * Real.exp (t * ((s : ℝ) - 2 * (k : ℝ))) ≤
        Real.exp ((s : ℝ) * t ^ 2 / 2) := fun t ↦ by
    have hbinom : (Real.exp t + Real.exp (-t)) ^ s =
        ∑ k ∈ Finset.range (s + 1),
          (Nat.choose s k : ℝ) * Real.exp (t * ((s : ℝ) - 2 * (k : ℝ))) := by
      rw [add_comm (Real.exp t), add_pow]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_sub hk_le, ← Real.exp_add,
        mul_comm _ (Nat.choose s k : ℝ)]
      congr 2; ring
    calc (2 : ℝ)⁻¹ ^ s * ∑ k ∈ Finset.range (s + 1),
            (Nat.choose s k : ℝ) * Real.exp (t * ((s : ℝ) - 2 * (k : ℝ)))
        = ((Real.exp t + Real.exp (-t)) / 2) ^ s := by
            rw [div_pow, inv_pow, div_eq_inv_mul, hbinom]
      _ ≤ (Real.exp (t ^ 2 / 2)) ^ s :=
            pow_le_pow_left₀ (by positivity) (half_exp_add_exp_neg_le t) s
      _ = Real.exp ((s : ℝ) * t ^ 2 / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have h_one_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (2 : ℝ)⁻¹ ^ s *
          ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
            (Finset.range (s + 1)), (Nat.choose s k : ℝ) ≤
        Real.exp (-d ^ 2 / (2 * (s : ℝ))) := fun sgn hsgn ↦ by
    set t : ℝ := sgn * (d / (s : ℝ))
    have ht_sgn : sgn * t = d / (s : ℝ) := by
      rcases hsgn with rfl | rfl <;> simp [t]
    have ht_sq : t ^ 2 = (d / (s : ℝ)) ^ 2 := by
      rcases hsgn with rfl | rfl <;> simp [t]
    have hmarkov : Real.exp (t * (sgn * d)) *
          ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
            (Finset.range (s + 1)), (Nat.choose s k : ℝ) ≤
        ∑ k ∈ Finset.range (s + 1),
          (Nat.choose s k : ℝ) * Real.exp (t * ((s : ℝ) - 2 * (k : ℝ))) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
          (Finset.range (s + 1)))
        fun _ _ _ ↦ by positivity).trans' ?_
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : d < sgn * ((s : ℝ) - 2 * (k : ℝ)) := (Finset.mem_filter.mp hk).2
      have harg : t * (sgn * d) ≤ t * ((s : ℝ) - 2 * (k : ℝ)) := by
        have h1 : t * (sgn * d) = (d / (s : ℝ)) * d := by
          calc t * (sgn * d) = (sgn * t) * d := by ring
            _ = (d / (s : ℝ)) * d := by rw [ht_sgn]
        have h2 : t * ((s : ℝ) - 2 * (k : ℝ)) =
            (d / (s : ℝ)) * (sgn * ((s : ℝ) - 2 * (k : ℝ))) := by
          calc t * ((s : ℝ) - 2 * (k : ℝ)) = (sgn * t) * (sgn * ((s : ℝ) - 2 * (k : ℝ))) := by
                rcases hsgn with rfl | rfl <;> ring
            _ = (d / (s : ℝ)) * (sgn * ((s : ℝ) - 2 * (k : ℝ))) := by rw [ht_sgn]
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hk_lt.le (by positivity)
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Nat.cast_nonneg _)
    have hexp_eq : Real.exp (t * (sgn * d)) = Real.exp (d ^ 2 / (s : ℝ)) := by
      congr 1
      calc t * (sgn * d) = (sgn * t) * d := by ring
        _ = (d / (s : ℝ)) * d := by rw [ht_sgn]
        _ = d ^ 2 / (s : ℝ) := by ring
    have hexp_cancel : Real.exp (-(d ^ 2 / (s : ℝ))) * Real.exp (t * (sgn * d)) = 1 := by
      rw [hexp_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (2 : ℝ)⁻¹ ^ s *
            ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
              (Finset.range (s + 1)), (Nat.choose s k : ℝ)
        = Real.exp (-(d ^ 2 / (s : ℝ))) *
            ((2 : ℝ)⁻¹ ^ s * (Real.exp (t * (sgn * d)) *
              ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
                (Finset.range (s + 1)), (Nat.choose s k : ℝ))) := by
            calc (2 : ℝ)⁻¹ ^ s *
                    ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
                      (Finset.range (s + 1)), (Nat.choose s k : ℝ)
                = 1 * ((2 : ℝ)⁻¹ ^ s *
                    ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
                      (Finset.range (s + 1)), (Nat.choose s k : ℝ)) := (one_mul _).symm
              _ = (Real.exp (-(d ^ 2 / (s : ℝ))) * Real.exp (t * (sgn * d))) *
                    ((2 : ℝ)⁻¹ ^ s *
                      ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < sgn * ((s : ℝ) - 2 * (k : ℝ)))
                        (Finset.range (s + 1)), (Nat.choose s k : ℝ)) := by
                    rw [hexp_cancel]
              _ = _ := by ring
      _ ≤ Real.exp (-(d ^ 2 / (s : ℝ))) *
            ((2 : ℝ)⁻¹ ^ s * ∑ k ∈ Finset.range (s + 1),
              (Nat.choose s k : ℝ) * Real.exp (t * ((s : ℝ) - 2 * (k : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmarkov (by positivity))
              (Real.exp_nonneg _)
      _ ≤ Real.exp (-(d ^ 2 / (s : ℝ))) * Real.exp ((s : ℝ) * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (hmgf_id t) (Real.exp_nonneg _)
      _ = Real.exp (-d ^ 2 / (2 * (s : ℝ))) := by
            rw [← Real.exp_add, ht_sq]; congr 1; field_simp [hs_pos.ne']; ring
  have hsub :
      Finset.filter (fun k : ℕ ↦ d < |(s : ℝ) - 2 * (k : ℝ)|) (Finset.range (s + 1)) ⊆
      Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
        (Finset.range (s + 1)) ∪
      Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
        (Finset.range (s + 1)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_abs.mp hk.2 with h1 | h2
    · exact Or.inl ⟨hk.1, by linarith⟩
    · exact Or.inr ⟨hk.1, by linarith⟩
  have hunion_le :
      ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
            (Finset.range (s + 1)) ∪
          Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
            (Finset.range (s + 1)),
          (Nat.choose s k : ℝ) ≤
        ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
            (Finset.range (s + 1)), (Nat.choose s k : ℝ) +
          ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
            (Finset.range (s + 1)), (Nat.choose s k : ℝ) := by
    have hui := Finset.sum_union_inter
      (s₁ := Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
        (Finset.range (s + 1)))
      (s₂ := Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
        (Finset.range (s + 1)))
      (f := fun k : ℕ ↦ (Nat.choose s k : ℝ))
    have hinter_nn : 0 ≤ ∑ k ∈
        Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
          (Finset.range (s + 1)) ∩
        Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
          (Finset.range (s + 1)),
        (Nat.choose s k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  calc (2 : ℝ)⁻¹ ^ s *
          ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < |(s : ℝ) - 2 * (k : ℝ)|) (Finset.range (s + 1)),
            (Nat.choose s k : ℝ)
      ≤ (2 : ℝ)⁻¹ ^ s *
          (∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
              (Finset.range (s + 1)), (Nat.choose s k : ℝ) +
            ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
              (Finset.range (s + 1)), (Nat.choose s k : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
              hunion_le)
            (by positivity)
    _ = (2 : ℝ)⁻¹ ^ s *
            ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
              (Finset.range (s + 1)), (Nat.choose s k : ℝ) +
          (2 : ℝ)⁻¹ ^ s *
            ∑ k ∈ Finset.filter (fun k : ℕ ↦ d < (-1 : ℝ) * ((s : ℝ) - 2 * (k : ℝ)))
              (Finset.range (s + 1)), (Nat.choose s k : ℝ) := by ring
    _ ≤ Real.exp (-d ^ 2 / (2 * (s : ℝ))) + Real.exp (-d ^ 2 / (2 * (s : ℝ))) :=
          add_le_add (h_one_side 1 (Or.inl rfl)) (h_one_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-d ^ 2 / (2 * (s : ℝ))) := by ring

/-- Pointwise bound `|(T ℝ n).eval x| ≤ 1` for all `x ∈ [-1, 1]` and `n : ℤ`. -/
private lemma abs_chebyshevT_eval_le_one (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Helper identity `|s - 2k| = ↑((s : ℤ) - 2 * (k : ℤ)).natAbs` in `ℝ`. -/
private lemma abs_sub_two_mul_eq_natAbs (s k : ℕ) :
    |(s : ℝ) - 2 * (k : ℝ)| = (((s : ℤ) - 2 * (k : ℤ)).natAbs : ℝ) := by
  have hcast : (s : ℝ) - 2 * (k : ℝ) = (((s : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- **Monomial polynomial approximation** (`\label{prop:sacdeva}`, Sachdeva–Vishnoi 2014,
Theorem 3.3): for any positive integer $s \ge 1$ and $0 < \delta < 1$, there exists a polynomial
$p_{s, \delta} \in \mathbb{R}[X]$ of degree $\lceil \sqrt{2 s \ln(2 / \delta)} \rceil$ such that
$|p_{s, \delta}(x) - x^s| \le \delta$ for all $x \in [-1, 1]$. -/
theorem exists_poly_approx_monomial {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ p : ℝ[X],
      p.natDegree = Nat.ceil (Real.sqrt (2 * (s : ℝ) * Real.log (2 / δ))) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - x ^ s| ≤ δ := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs_ge_one : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  set D : ℕ := Nat.ceil (Real.sqrt (2 * (s : ℝ) * Real.log (2 / δ)))
  have hD_ge_two : 2 ≤ D := by
    have h2d : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have he2 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      nlinarith
    have hlog2 : 1 / 2 < Real.log (2 / δ) := by
      rw [show (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) by rw [Real.log_exp]]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2)]
    have harg : 1 < 2 * (s : ℝ) * Real.log (2 / δ) := by nlinarith
    have hsqrt : 1 < Real.sqrt (2 * (s : ℝ) * Real.log (2 / δ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one harg
    have h1 : 1 < D := Nat.one_lt_cast.mp (hsqrt.trans_le (Nat.le_ceil _))
    omega
  set p0 : ℝ[X] := Polynomial.C ((2 : ℝ)⁻¹ ^ s) *
    ∑ k ∈ Finset.filter (fun k : ℕ ↦ |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ)) (Finset.range (s + 1)),
      (Nat.choose s k : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))
  have hp0_deg : p0.natDegree ≤ D := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le D, fun k hk ↦ ?_⟩
    have hk_le : |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ) := (Finset.mem_filter.mp hk).2
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_natCast, zero_add, Polynomial.Chebyshev.natDegree_T]
    have habs : (((s : ℤ) - 2 * (k : ℤ)).natAbs : ℝ) ≤ (D : ℝ) := by
      rw [← abs_sub_two_mul_eq_natAbs s k]; exact hk_le
    exact Nat.cast_le.mp habs
  have hp0_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |p0.eval x - x ^ s| ≤
        (2 : ℝ)⁻¹ ^ s *
          ∑ k ∈ Finset.filter (fun k : ℕ ↦ (D : ℝ) < |(s : ℝ) - 2 * (k : ℝ)|)
            (Finset.range (s + 1)), (Nat.choose s k : ℝ) := fun x hx ↦ by
    have hexp := congrArg (Polynomial.eval x) (two_pow_mul_X_pow_eq_sum_chebyshevT s)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hexp
    rw [← Polynomial.coe_evalRingHom, map_sum] at hexp
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_natCast] at hexp
    have hxs : x ^ s = (2 : ℝ)⁻¹ ^ s * ∑ k ∈ Finset.range (s + 1),
        (Nat.choose s k : ℝ) * (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).eval x := by
      rw [← hexp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    have hp0_eval : p0.eval x = (2 : ℝ)⁻¹ ^ s *
        ∑ k ∈ Finset.filter (fun k : ℕ ↦ |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ))
          (Finset.range (s + 1)),
          (Nat.choose s k : ℝ) * (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).eval x := by
      simp [p0, ← Polynomial.coe_evalRingHom, map_sum]
    have hsum_split : ∑ k ∈ Finset.range (s + 1),
          (Nat.choose s k : ℝ) * (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).eval x =
        ∑ k ∈ Finset.filter (fun k : ℕ ↦ |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ))
          (Finset.range (s + 1)),
          (Nat.choose s k : ℝ) * (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).eval x +
        ∑ k ∈ Finset.filter (fun k : ℕ ↦ ¬ |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ))
          (Finset.range (s + 1)),
          (Nat.choose s k : ℝ) * (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).eval x :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hdiff : p0.eval x - x ^ s = -(2 : ℝ)⁻¹ ^ s *
        ∑ k ∈ Finset.filter (fun k : ℕ ↦ (D : ℝ) < |(s : ℝ) - 2 * (k : ℝ)|)
          (Finset.range (s + 1)),
          (Nat.choose s k : ℝ) * (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).eval x := by
      rw [hp0_eval, hxs, hsum_split]
      simp only [not_le]
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_chebyshevT_eval_le_one _ hx)
  by_cases hdeg : p0.natDegree = D
  · refine ⟨p0, hdeg, fun x hx ↦ (hp0_err x hx).trans ?_⟩
    refine (rademacher_binomial_tail_le s hs (by positivity)).trans ?_
    have hceil : Real.sqrt (2 * (s : ℝ) * Real.log (2 / δ)) ≤ D := Nat.le_ceil _
    have hsq : 2 * (s : ℝ) * Real.log (2 / δ) ≤ (D : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hceil
      rw [Real.mul_self_sqrt (by positivity), ← sq] at this
      exact this
    have hexp_le : Real.exp (-(D : ℝ) ^ 2 / (2 * (s : ℝ))) ≤ δ / 2 := by
      have harg : -(D : ℝ) ^ 2 / (2 * (s : ℝ)) ≤ -Real.log (2 / δ) := by
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))]
        linarith
      calc Real.exp (-(D : ℝ) ^ 2 / (2 * (s : ℝ)))
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
        _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = δ / 2 := by field_simp
    linarith
  · have hp0_lt : p0.natDegree < D := lt_of_le_of_ne hp0_deg hdeg
    have htail_strict :
        (2 : ℝ)⁻¹ ^ s *
          ∑ k ∈ Finset.filter (fun k : ℕ ↦ (D : ℝ) < |(s : ℝ) - 2 * (k : ℝ)|)
            (Finset.range (s + 1)), (Nat.choose s k : ℝ) < δ := by
      by_cases hDs : s < D
      · have hempty :
            Finset.filter (fun k : ℕ ↦ (D : ℝ) < |(s : ℝ) - 2 * (k : ℝ)|)
              (Finset.range (s + 1)) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
            not_lt]
          intro hk
          have hk_le : k ≤ s := Nat.lt_succ_iff.mp hk
          rw [abs_le]
          constructor <;> linarith [show (k : ℝ) ≤ s by exact_mod_cast hk_le,
            show (s : ℝ) < D by exact_mod_cast hDs]
        rw [hempty, Finset.sum_empty, mul_zero]
        exact hδ0
      · have hDs' : D ≤ s := Nat.le_of_not_lt hDs
        have hpar : ¬ (s % 2 = D % 2) := by
          intro hpar_eq
          have hk_le : (s - D) / 2 ≤ s := by omega
          have hk_mem : (s - D) / 2 ∈
              Finset.filter (fun k : ℕ ↦ |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ))
                (Finset.range (s + 1)) := by
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            have habs_eq : (s : ℝ) - 2 * (((s - D) / 2 : ℕ) : ℝ) = (D : ℝ) := by
              have : (2 : ℝ) * (((s - D) / 2 : ℕ) : ℝ) = (s : ℝ) - (D : ℝ) := by
                exact_mod_cast (by omega : 2 * ((s - D) / 2) = s - D)
              linarith
            rw [habs_eq, abs_of_nonneg (Nat.cast_nonneg D)]
          have hcoeff_pos : 0 < p0.coeff D := by
            simp only [p0, Polynomial.coeff_C_mul]
            rw [← Polynomial.lcoeff_apply, map_sum]
            refine mul_pos (by positivity) ?_
            have hnonneg : ∀ k ∈ Finset.filter
                (fun k : ℕ ↦ |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ)) (Finset.range (s + 1)),
                0 ≤ (Polynomial.lcoeff ℝ D) ((Nat.choose s k : ℝ[X]) *
                  Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))) := by
              intro k hk
              simp only [Polynomial.lcoeff_apply]
              have hk_le' : |(s : ℝ) - 2 * (k : ℝ)| ≤ (D : ℝ) := (Finset.mem_filter.mp hk).2
              have hnatAbs_le : ((s : ℤ) - 2 * (k : ℤ)).natAbs ≤ D := by
                rw [abs_sub_two_mul_eq_natAbs s k] at hk_le'
                exact Nat.cast_le.mp hk_le'
              rcases eq_or_lt_of_le hnatAbs_le with heq | hlt
              · have hdegT : (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).natDegree = D := by
                  rw [Polynomial.Chebyshev.natDegree_T, heq]
                rw [Polynomial.coeff_natCast_mul]
                refine mul_nonneg (Nat.cast_nonneg _) ?_
                have hlc : (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).coeff D =
                    (Polynomial.Chebyshev.T ℝ ((s : ℤ) - 2 * (k : ℤ))).leadingCoeff := by
                  rw [← hdegT, Polynomial.coeff_natDegree]
                rw [hlc, Polynomial.Chebyshev.leadingCoeff_T]
                positivity
              · rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
                  (by rw [Polynomial.Chebyshev.natDegree_T]; exact hlt), mul_zero]
            refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg hk_mem)
            simp only [Polynomial.lcoeff_apply]
            have hdegT : (Polynomial.Chebyshev.T ℝ
                ((s : ℤ) - 2 * (((s - D) / 2 : ℕ) : ℤ))).natDegree = D := by
              rw [Polynomial.Chebyshev.natDegree_T]
              omega
            rw [Polynomial.coeff_natCast_mul]
            refine mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk_le)) ?_
            have hlc : (Polynomial.Chebyshev.T ℝ
                ((s : ℤ) - 2 * (((s - D) / 2 : ℕ) : ℤ))).coeff D =
                (Polynomial.Chebyshev.T ℝ
                  ((s : ℤ) - 2 * (((s - D) / 2 : ℕ) : ℤ))).leadingCoeff := by
              conv_lhs => arg 2; rw [← hdegT]
              exact Polynomial.coeff_natDegree
            rw [hlc, Polynomial.Chebyshev.leadingCoeff_T]
            positivity
          exact hdeg (le_antisymm hp0_deg (Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne'))
        have hfilter_eq :
            Finset.filter (fun k : ℕ ↦ (D : ℝ) < |(s : ℝ) - 2 * (k : ℝ)|)
              (Finset.range (s + 1)) =
            Finset.filter (fun k : ℕ ↦ (D : ℝ) + 1 / 2 < |(s : ℝ) - 2 * (k : ℝ)|)
              (Finset.range (s + 1)) := by
          ext k
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          rw [abs_sub_two_mul_eq_natAbs s k]
          constructor
          · intro hlt
            have hDlt : D < ((s : ℤ) - 2 * (k : ℤ)).natAbs := Nat.cast_lt.mp hlt
            have h1 : (D + 1 : ℕ) ≤ ((s : ℤ) - 2 * (k : ℤ)).natAbs := hDlt
            have h2 : ((D + 1 : ℕ) : ℝ) ≤ (((s : ℤ) - 2 * (k : ℤ)).natAbs : ℝ) :=
              Nat.cast_le.mpr h1
            push_cast at h2
            linarith
          · intro hlt; linarith
        rw [hfilter_eq]
        refine (rademacher_binomial_tail_le s hs (by positivity)).trans_lt ?_
        have hceil : Real.sqrt (2 * (s : ℝ) * Real.log (2 / δ)) ≤ D := Nat.le_ceil _
        have hsq : 2 * (s : ℝ) * Real.log (2 / δ) ≤ (D : ℝ) ^ 2 := by
          have := mul_self_le_mul_self (Real.sqrt_nonneg _) hceil
          rw [Real.mul_self_sqrt (by positivity), ← sq] at this
          exact this
        have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
        have harg : -((D : ℝ) + 1 / 2) ^ 2 / (2 * (s : ℝ)) < -Real.log (2 / δ) := by
          rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
          nlinarith
        calc 2 * Real.exp (-((D : ℝ) + 1 / 2) ^ 2 / (2 * (s : ℝ)))
            < 2 * Real.exp (-Real.log (2 / δ)) :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) zero_lt_two
          _ = δ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    set B : ℝ := (2 : ℝ)⁻¹ ^ s *
      ∑ k ∈ Finset.filter (fun k : ℕ ↦ (D : ℝ) < |(s : ℝ) - 2 * (k : ℝ)|)
        (Finset.range (s + 1)), (Nat.choose s k : ℝ)
    set η : ℝ := δ - B
    have hη_pos : 0 < η := sub_pos.mpr htail_strict
    refine ⟨p0 + Polynomial.C η * X ^ D, ?_, fun x hx ↦ ?_⟩
    · have hdeg_mon : (Polynomial.C η * X ^ D).natDegree = D := by
        rw [Polynomial.natDegree_C_mul_X_pow D η hη_pos.ne']
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (hp0_lt.trans_eq hdeg_mon.symm),
        hdeg_mon]
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have hx_abs : |x ^ D| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
      calc |p0.eval x + η * x ^ D - x ^ s|
          = |(p0.eval x - x ^ s) + η * x ^ D| := by ring_nf
        _ ≤ |p0.eval x - x ^ s| + |η * x ^ D| := abs_add_le _ _
        _ ≤ B + η * |x ^ D| := by
            rw [abs_mul, abs_of_pos hη_pos]
            exact add_le_add (hp0_err x hx) le_rfl
        _ ≤ B + η * 1 := by gcongr
        _ = δ := by simp [η]

end MonomialApprox

end Papers.arxiv_2506_22701
