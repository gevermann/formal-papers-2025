module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Approximations
   of the Rounding Function", arXiv:2504.19026 (v1), https://arxiv.org/abs/2504.19026v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2504_19026.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Smooth Approximations of the Rounding Function: Smoothness and Differentiability

This module formalizes Section 3.2 (and finite-sum smoothness used in Section 3.3) of
Stanislav Semenov, *Smooth Approximations of the Rounding Function* (`arXiv:2504.19026v1`),
establishing explicit first-derivative formulas, infinite differentiability (`C^∞`), strict
monotonicity, and monotone integer-interval interpolation for both `roundSigma` and `roundNorm`.

## Main declarations

- `Papers.arxiv_2504_19026.rhoDeriv`: the spatial derivative
  `ρ'_n(x, k) = k^2 (1 - 2σ(k(x - n))) σ(k(x - n))(1 - σ(k(x - n)))` of the local bell-shaped
  density `rho n x k`.
- `Papers.arxiv_2504_19026.hasDerivAt_roundSigma`, `Papers.arxiv_2504_19026.deriv_roundSigma`,
  `Papers.arxiv_2504_19026.deriv_roundSigma_eq_deriv_sigmoid`, and
  `Papers.arxiv_2504_19026.deriv_roundSigma_eq_tsum_sigmoidDeriv`: term-by-term
  differentiation of `roundSigma` and its telescoping positive-series representation
  `d/dx round_σ(x, k) = k * ∑' n : ℤ, σ'(k(x - (n - 1 / 2)))`.
- `Papers.arxiv_2504_19026.hasDerivAt_roundNorm`, `Papers.arxiv_2504_19026.deriv_roundNorm`:
  quotient-rule differentiation of `roundNorm`, yielding
  `d/dx round_norm(x, k) = ((∑' n, n ρ'_n)(∑' n, ρ_n) - (∑' n, n ρ_n)(∑' n, ρ'_n))`
  divided by `(∑' n, ρ_n)^2`.
- `Papers.arxiv_2504_19026.exists_polynomial_iteratedDeriv_sigmoid`: every positive-order
  derivative `iteratedDeriv m Real.sigmoid` (`m ≥ 1`) equals `P.eval ∘ Real.sigmoid` for a
  polynomial `P : ℝ[X]` vanishing at `0` and `1`.
- `Papers.arxiv_2504_19026.contDiff_roundSigma`, `Papers.arxiv_2504_19026.contDiff_roundNorm`:
  both `roundSigma · k` and `roundNorm · k` belong to `C^∞(ℝ)` (`ContDiff ℝ (⊤ : ℕ∞)`) for every
  finite `k > 0`.
- `Papers.arxiv_2504_19026.deriv_roundSigma_pos`, `Papers.arxiv_2504_19026.deriv_roundNorm_pos`,
  `Papers.arxiv_2504_19026.strictMono_roundSigma`,
  `Papers.arxiv_2504_19026.strictMono_roundNorm`,
  `Papers.arxiv_2504_19026.roundSigma_mem_Icc`, `Papers.arxiv_2504_19026.roundNorm_mem_Icc`:
  positivity of derivatives, strict monotonicity on `ℝ`, and monotone interpolation of `[m, m+1]`.
- `Papers.arxiv_2504_19026.contDiff_finset_sum_roundSigmaTerm`,
  `Papers.arxiv_2504_19026.contDiff_finset_roundNorm`: `C^∞(ℝ)` smoothness of any nonempty
  finite neighbor-window truncation.

## Source correspondence

- Section 3.2 (`rounding_function.tex`, lines 216–233) and
  Section 2.2–2.4 (`rounding_function.tex`, lines 111–189):
  `hasDerivAt_sigmoid`, `deriv_sigmoid_eq`, `hasDerivAt_sigmoidDeriv`, `rhoDeriv`, `rhoDeriv_eq`,
  `hasDerivAt_rho`, `hasDerivAt_roundSigma`, `deriv_roundSigma`,
  `deriv_roundSigma_eq_deriv_sigmoid`, `deriv_roundSigma_eq_tsum_sigmoidDeriv`,
  `hasDerivAt_roundNormNum`, `hasDerivAt_roundNormDen`, `hasDerivAt_roundNorm`, `deriv_roundNorm`,
  `contDiff_roundSigma`, `contDiff_roundNorm`, `strictMono_roundSigma`, `strictMono_roundNorm`,
  `roundSigma_mem_Icc`, `roundNorm_mem_Icc`.
- Section 3.3 (`rounding_function.tex`, lines 234–242):
  `contDiff_finset_sum_roundSigmaTerm` and `contDiff_finset_roundNorm`.
-/

public section

namespace Papers.arxiv_2504_19026

open Filter Real Set
open scoped Topology

/-! ### Section 3.2.1: Explicit First Derivatives of Kernels and Summands -/

/-- The standard sigmoid `Real.sigmoid` has derivative `sigmoidDeriv z` at every `z : ℝ`. -/
theorem hasDerivAt_sigmoid (z : ℝ) : HasDerivAt Real.sigmoid (sigmoidDeriv z) z := by
  simpa only [sigmoidDeriv_def] using Real.hasDerivAt_sigmoid z

/-- `deriv` form of `hasDerivAt_sigmoid`. -/
theorem deriv_sigmoid_eq (z : ℝ) : deriv Real.sigmoid z = sigmoidDeriv z :=
  (hasDerivAt_sigmoid z).deriv

/-- The derivative kernel `sigmoidDeriv z = σ(z)(1 - σ(z))` has derivative
`(1 - 2 * σ(z)) * sigmoidDeriv z` at every `z : ℝ`. -/
theorem hasDerivAt_sigmoidDeriv (z : ℝ) :
    HasDerivAt sigmoidDeriv ((1 - 2 * Real.sigmoid z) * sigmoidDeriv z) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.sigmoid u) (-sigmoidDeriv z) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_sigmoid z)
  have hmul : HasDerivAt (fun u : ℝ ↦ Real.sigmoid u * (1 - Real.sigmoid u))
      (sigmoidDeriv z * (1 - Real.sigmoid z) + Real.sigmoid z * (-sigmoidDeriv z)) z :=
    (hasDerivAt_sigmoid z).mul h1
  have hfun : sigmoidDeriv = fun u : ℝ ↦ Real.sigmoid u * (1 - Real.sigmoid u) :=
    funext sigmoidDeriv_def
  rw [hfun]
  refine hmul.congr_deriv ?_
  rw [sigmoidDeriv_def]
  ring

/-- The derivative function of `sigmoidDeriv` on `ℝ`. -/
theorem deriv_sigmoidDeriv :
    deriv sigmoidDeriv = fun z ↦ (1 - 2 * Real.sigmoid z) * sigmoidDeriv z :=
  funext fun z ↦ (hasDerivAt_sigmoidDeriv z).deriv

/-- Spatial derivative `ρ'_n(x, k) = k^2 (1 - 2σ(k(x - n))) σ(k(x - n))(1 - σ(k(x - n)))`
of the local bell-shaped density `rho n x k` with respect to `x`. -/
@[expose] noncomputable def rhoDeriv (n : ℤ) (x k : ℝ) : ℝ :=
  k ^ 2 * (1 - 2 * Real.sigmoid (k * (x - (n : ℝ)))) * sigmoidDeriv (k * (x - (n : ℝ)))

lemma rhoDeriv_def (n : ℤ) (x k : ℝ) :
    rhoDeriv n x k =
      k ^ 2 * (1 - 2 * Real.sigmoid (k * (x - (n : ℝ)))) * sigmoidDeriv (k * (x - (n : ℝ))) :=
  rfl

/-- Expanded form of `rhoDeriv n x k` matching the paper's explicit formula. -/
theorem rhoDeriv_eq (n : ℤ) (x k : ℝ) :
    rhoDeriv n x k =
      k ^ 2 * (1 - 2 * Real.sigmoid (k * (x - (n : ℝ)))) *
        (Real.sigmoid (k * (x - (n : ℝ))) * (1 - Real.sigmoid (k * (x - (n : ℝ))))) := by
  rw [rhoDeriv_def, sigmoidDeriv_def]

private lemma hasDerivAt_affine_shift (x k a : ℝ) :
    HasDerivAt (fun y : ℝ ↦ k * (y - a)) k x := by
  have h : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
  simpa using h.const_mul k

/-- Each localized sigmoid window `y ↦ sigmoidWindow n y k` has explicit `x`-derivative
`k * (sigmoidDeriv (k * (x - (n - 1 / 2))) - sigmoidDeriv (k * (x - (n + 1 / 2))))`. -/
theorem hasDerivAt_sigmoidWindow (n : ℤ) (x k : ℝ) :
    HasDerivAt (fun y ↦ sigmoidWindow n y k)
      (k * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))) x := by
  have h1 : HasDerivAt (fun y ↦ Real.sigmoid (k * (y - ((n : ℝ) - 1 / 2))))
      (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) * k) x :=
    (hasDerivAt_sigmoid _).comp x (hasDerivAt_affine_shift x k ((n : ℝ) - 1 / 2))
  have h2 : HasDerivAt (fun y ↦ Real.sigmoid (k * (y - ((n : ℝ) + 1 / 2))))
      (sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))) * k) x :=
    (hasDerivAt_sigmoid _).comp x (hasDerivAt_affine_shift x k ((n : ℝ) + 1 / 2))
  have hfun : (fun y ↦ sigmoidWindow n y k) =
      fun y ↦ Real.sigmoid (k * (y - ((n : ℝ) - 1 / 2))) -
        Real.sigmoid (k * (y - ((n : ℝ) + 1 / 2))) :=
    funext fun y ↦ sigmoidWindow_def n y k
  rw [hfun]
  convert h1.fun_sub h2 using 1
  ring

/-- Each `n`-th summand `y ↦ roundSigmaTerm n y k` of `roundSigma` has explicit `x`-derivative
`k * n * (sigmoidDeriv (k * (x - (n - 1 / 2))) - sigmoidDeriv (k * (x - (n + 1 / 2))))`. -/
theorem hasDerivAt_roundSigmaTerm (n : ℤ) (x k : ℝ) :
    HasDerivAt (fun y ↦ roundSigmaTerm n y k)
      (k * (n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))) x := by
  have hfun : (fun y ↦ roundSigmaTerm n y k) = fun y ↦ (n : ℝ) * sigmoidWindow n y k :=
    funext fun y ↦ roundSigmaTerm_def n y k
  rw [hfun]
  convert (hasDerivAt_sigmoidWindow n x k).const_mul (n : ℝ) using 1
  ring

/-- Each local bell-shaped density `y ↦ rho n y k` has explicit `x`-derivative `rhoDeriv n x k`. -/
theorem hasDerivAt_rho (n : ℤ) (x k : ℝ) :
    HasDerivAt (fun y ↦ rho n y k) (rhoDeriv n x k) x := by
  have hcomp : HasDerivAt (fun y ↦ sigmoidDeriv (k * (y - (n : ℝ))))
      (((1 - 2 * Real.sigmoid (k * (x - (n : ℝ)))) *
        sigmoidDeriv (k * (x - (n : ℝ)))) * k) x :=
    (hasDerivAt_sigmoidDeriv _).comp x (hasDerivAt_affine_shift x k (n : ℝ))
  have hfun : (fun y ↦ rho n y k) = fun y ↦ k * sigmoidDeriv (k * (y - (n : ℝ))) := by
    ext y
    rw [rho_def, sigmoidDeriv_def]
  rw [hfun]
  convert hcomp.const_mul k using 1
  rw [rhoDeriv_def]
  ring

/-! ### Section 3.2.2: Exponential Decay Bounds and Summability of Termwise Derivatives -/

/-- Upper bound `|(1 - 2σ(z)) σ'(z)| ≤ exp (-|z|)` valid for all `z : ℝ`. -/
theorem abs_deriv_sigmoidDeriv_le (z : ℝ) :
    |(1 - 2 * Real.sigmoid z) * sigmoidDeriv z| ≤ Real.exp (-|z|) := by
  have h0 : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have h1 : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  have habs1 : |1 - 2 * Real.sigmoid z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (sigmoidDeriv_nonneg z)]
  calc |1 - 2 * Real.sigmoid z| * sigmoidDeriv z
      ≤ 1 * sigmoidDeriv z := mul_le_mul_of_nonneg_right habs1 (sigmoidDeriv_nonneg z)
    _ = sigmoidDeriv z := one_mul _
    _ ≤ Real.exp (-|z|) := sigmoidDeriv_le_exp_neg_abs z

private lemma exp_neg_mul_abs_sub_half_le (n : ℤ) (y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Real.exp (-|k * (y - ((n : ℝ) - 1 / 2))|) ≤
      Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by
  rw [← Real.exp_add]
  gcongr
  rw [abs_mul, abs_of_nonneg hk]
  have htri : |y - (n : ℝ)| ≤ |y - ((n : ℝ) - 1 / 2)| + 1 / 2 := by
    have h1 := abs_add_le (y - ((n : ℝ) - 1 / 2)) (-1 / 2)
    have h2 : y - ((n : ℝ) - 1 / 2) + -1 / 2 = y - (n : ℝ) := by ring
    have h3 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [h2, h3] at h1
    linarith
  nlinarith

private lemma exp_neg_mul_abs_add_half_le (n : ℤ) (y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Real.exp (-|k * (y - ((n : ℝ) + 1 / 2))|) ≤
      Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by
  rw [← Real.exp_add]
  gcongr
  rw [abs_mul, abs_of_nonneg hk]
  have htri : |y - (n : ℝ)| ≤ |y - ((n : ℝ) + 1 / 2)| + 1 / 2 := by
    have h1 := abs_add_le (y - ((n : ℝ) + 1 / 2)) (1 / 2)
    have h2 : y - ((n : ℝ) + 1 / 2) + 1 / 2 = y - (n : ℝ) := by ring
    have h3 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [h2, h3] at h1
    linarith
  nlinarith

/-- Two-sided exponential decay bound for the `x`-derivative of `roundSigmaTerm n y k`. -/
theorem abs_deriv_roundSigmaTerm_le (n : ℤ) (y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    |k * (n : ℝ) * (sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) -
      sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2))))| ≤
      2 * k * Real.exp (k / 2) * |(n : ℝ)| * Real.exp (-k * |y - (n : ℝ)|) := by
  have hdiff :
      |sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2)))| ≤
        2 * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by
    calc |sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) -
            sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2)))|
        ≤ |sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2)))| +
            |sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2)))| := abs_sub _ _
      _ = sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) +
            sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2))) := by
          rw [abs_of_nonneg (sigmoidDeriv_nonneg _), abs_of_nonneg (sigmoidDeriv_nonneg _)]
      _ ≤ Real.exp (-|k * (y - ((n : ℝ) - 1 / 2))|) +
            Real.exp (-|k * (y - ((n : ℝ) + 1 / 2))|) :=
          add_le_add (sigmoidDeriv_le_exp_neg_abs _) (sigmoidDeriv_le_exp_neg_abs _)
      _ ≤ Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) +
            Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) :=
          add_le_add (exp_neg_mul_abs_sub_half_le n y hk) (exp_neg_mul_abs_add_half_le n y hk)
      _ = 2 * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by ring
  rw [abs_mul, abs_mul, abs_of_nonneg hk]
  calc k * |(n : ℝ)| *
        |sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) -
          sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2)))|
      ≤ k * |(n : ℝ)| * (2 * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|)) := by gcongr
    _ = 2 * k * Real.exp (k / 2) * |(n : ℝ)| * Real.exp (-k * |y - (n : ℝ)|) := by ring

/-- Exponential decay bound `|rhoDeriv n y k| ≤ k^2 * exp (-k * |y - n|)` for `k ≥ 0`. -/
theorem abs_rhoDeriv_le (n : ℤ) (y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    |rhoDeriv n y k| ≤ k ^ 2 * Real.exp (-k * |y - (n : ℝ)|) := by
  rw [rhoDeriv_def, mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg k)]
  have h := abs_deriv_sigmoidDeriv_le (k * (y - (n : ℝ)))
  have habs : |k * (y - (n : ℝ))| = k * |y - (n : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hk]
  rw [habs, ← neg_mul] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg k)

/-- Weighted exponential decay bound `|n * rhoDeriv n y k| ≤ k^2 * |n| * exp (-k * |y - n|)`. -/
theorem abs_int_mul_rhoDeriv_le (n : ℤ) (y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    |(n : ℝ) * rhoDeriv n y k| ≤ k ^ 2 * |(n : ℝ)| * Real.exp (-k * |y - (n : ℝ)|) := by
  rw [abs_mul]
  calc |(n : ℝ)| * |rhoDeriv n y k|
      ≤ |(n : ℝ)| * (k ^ 2 * Real.exp (-k * |y - (n : ℝ)|)) := by
        gcongr
        exact abs_rhoDeriv_le n y hk
    _ = k ^ 2 * |(n : ℝ)| * Real.exp (-k * |y - (n : ℝ)|) := by ring

private lemma exp_neg_mul_abs_sub_le_on_Icc {R : ℝ} (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-R) R)
    {k : ℝ} (hk : 0 ≤ k) :
    Real.exp (-k * |y - (n : ℝ)|) ≤ Real.exp (k * R) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by
  rw [← Real.exp_add]
  gcongr
  have hyabs : |y| ≤ R := abs_le.mpr hy
  have htri : |(0 : ℝ) - (n : ℝ)| ≤ |y - (n : ℝ)| + |y| := by
    have h1 := abs_sub_le (0 : ℝ) y (n : ℝ)
    rw [zero_sub, zero_sub, abs_neg, abs_neg] at h1
    rw [zero_sub, abs_neg]
    linarith
  nlinarith

/-- Summability of the differentiated sigmoid-difference series for `k > 0`. -/
theorem summable_int_mul_sigmoidDeriv_diff (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ (n : ℝ) *
      (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))) := by
  refine .of_norm_bounded (summable_int_mul_exp_neg_abs (2 * Real.exp (k / 2)) x hk) fun n ↦ ?_
  have h := abs_deriv_roundSigmaTerm_le n x hk.le
  rw [mul_assoc k] at h
  rw [abs_mul, abs_of_nonneg hk.le] at h
  rw [Real.norm_eq_abs]
  have hdiv : k * |(n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
      sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))| ≤
      k * (2 * Real.exp (k / 2) * |(n : ℝ)| * Real.exp (-k * |x - (n : ℝ)|)) := by
    linarith
  exact le_of_mul_le_mul_left hdiv hk

/-- Summability of `∑' n : ℤ, rhoDeriv n x k` for `k > 0`. -/
theorem summable_rhoDeriv (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ rhoDeriv n x k) := by
  refine .of_norm_bounded (summable_int_exp_neg_abs (k ^ 2) x hk) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_rhoDeriv_le n x hk.le

/-- Summability of `∑' n : ℤ, n * rhoDeriv n x k` for `k > 0`. -/
theorem summable_int_mul_rhoDeriv (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n : ℤ ↦ (n : ℝ) * rhoDeriv n x k) := by
  refine .of_norm_bounded (summable_int_mul_exp_neg_abs (k ^ 2) x hk) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_int_mul_rhoDeriv_le n x hk.le

/-! ### Section 3.2.3: Explicit First Derivatives of `roundSigma` and `roundNorm` -/

private lemma hasDerivAt_tsum_of_local_bound (g g' : ℤ → ℝ → ℝ) (x : ℝ)
    (hg : ∀ (n : ℤ) (y : ℝ), HasDerivAt (g n) (g' n y) y)
    (hg0 : Summable fun n : ℤ ↦ g n x)
    (hbound : ∀ (R : ℝ), 0 < R → ∃ u : ℤ → ℝ, Summable u ∧
      ∀ (n : ℤ) (y : ℝ), y ∈ Set.Icc (-R) R → |g' n y| ≤ u n) :
    HasDerivAt (fun y ↦ ∑' n : ℤ, g n y) (∑' n : ℤ, g' n x) x := by
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hxR : x ∈ Ioo (-R) R := by
    rw [mem_Ioo]
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  obtain ⟨u, hu, hle⟩ := hbound R hR
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ hg n y)
    (fun n y hy ↦ by
      rw [Real.norm_eq_abs]
      exact hle n y ⟨hy.1.le, hy.2.le⟩)
    hxR hg0 hxR

/-- Explicit first derivative of `roundSigma · k` at any `x : ℝ` for `k > 0`:
`d/dx round_σ(x, k) = k * ∑' n : ℤ, n * (σ'(k(x - (n - 1/2))) - σ'(k(x - (n + 1/2))))`. -/
theorem hasDerivAt_roundSigma (x : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y ↦ roundSigma y k)
      (k * ∑' n : ℤ, (n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))) x := by
  have hderiv := hasDerivAt_tsum_of_local_bound
    (fun n y ↦ roundSigmaTerm n y k)
    (fun n y ↦ k * (n : ℝ) * (sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) -
      sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2)))))
    x (fun n y ↦ hasDerivAt_roundSigmaTerm n y k) (summable_roundSigmaTerm x hk)
    (fun R _ ↦ ⟨fun n ↦ (2 * k * Real.exp (k / 2) * Real.exp (k * R)) * |(n : ℝ)| *
        Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
      summable_int_mul_exp_neg_abs _ 0 hk, fun n y hy ↦ by
        calc |k * (n : ℝ) * (sigmoidDeriv (k * (y - ((n : ℝ) - 1 / 2))) -
                sigmoidDeriv (k * (y - ((n : ℝ) + 1 / 2))))|
            ≤ 2 * k * Real.exp (k / 2) * |(n : ℝ)| * Real.exp (-k * |y - (n : ℝ)|) :=
              abs_deriv_roundSigmaTerm_le n y hk.le
          _ ≤ 2 * k * Real.exp (k / 2) * |(n : ℝ)| *
                (Real.exp (k * R) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|)) := by
              gcongr
              exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
          _ = (2 * k * Real.exp (k / 2) * Real.exp (k * R)) * |(n : ℝ)| *
                Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by ring⟩)
  have htsum :
      (∑' n : ℤ, k * (n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))) =
      k * ∑' n : ℤ, (n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2)))) := by
    simp_rw [mul_assoc k]
    exact tsum_mul_left
  have hfun : (fun y ↦ roundSigma y k) = fun y ↦ ∑' n : ℤ, roundSigmaTerm n y k :=
    funext fun y ↦ roundSigma_def y k
  rw [hfun, ← htsum]
  exact hderiv

/-- `deriv` form of `hasDerivAt_roundSigma`. -/
theorem deriv_roundSigma (x : ℝ) {k : ℝ} (hk : 0 < k) :
    deriv (fun y ↦ roundSigma y k) x =
      k * ∑' n : ℤ, (n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
        sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2)))) :=
  (hasDerivAt_roundSigma x hk).deriv

/-- Explicit first derivative of `roundSigma` expressed directly with `deriv Real.sigmoid`,
matching the formula in Section 3.2 of the paper. -/
theorem deriv_roundSigma_eq_deriv_sigmoid (x : ℝ) {k : ℝ} (hk : 0 < k) :
    deriv (fun y ↦ roundSigma y k) x =
      k * ∑' n : ℤ, (n : ℝ) * (deriv Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) -
        deriv Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2)))) := by
  simp_rw [deriv_sigmoid_eq]
  exact deriv_roundSigma x hk

/-- Telescoping summation-by-parts identity for the derivative of `roundSigma`:
`d/dx round_σ(x, k) = k * ∑' n : ℤ, σ'(k(x - (n - 1 / 2)))`. -/
theorem deriv_roundSigma_eq_tsum_sigmoidDeriv (x : ℝ) {k : ℝ} (hk : 0 < k) :
    deriv (fun y ↦ roundSigma y k) x =
      k * ∑' n : ℤ, sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) := by
  rw [deriv_roundSigma x hk]
  congr 1
  let b : ℤ → ℝ := fun n ↦ sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2)))
  have hb_le : ∀ n : ℤ, b n ≤ Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|) := fun n ↦
    (sigmoidDeriv_le_exp_neg_abs _).trans (exp_neg_mul_abs_sub_half_le n x hk.le)
  have hb_sum : Summable b := by
    refine .of_norm_bounded (summable_int_exp_neg_abs (Real.exp (k / 2)) x hk) fun n ↦ ?_
    rw [Real.norm_of_nonneg (sigmoidDeriv_nonneg _)]
    exact hb_le n
  have hnb_sum : Summable (fun n : ℤ ↦ (n : ℝ) * b n) := by
    refine .of_norm_bounded (summable_int_mul_exp_neg_abs (Real.exp (k / 2)) x hk) fun n ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sigmoidDeriv_nonneg _)]
    calc |(n : ℝ)| * b n
        ≤ |(n : ℝ)| * (Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hb_le n) (abs_nonneg _)
      _ = Real.exp (k / 2) * |(n : ℝ)| * Real.exp (-k * |x - (n : ℝ)|) := by ring
  have hn1b_sum : Summable (fun n : ℤ ↦ ((n + 1 : ℤ) : ℝ) * b (n + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hnb_sum
  have hb1_sum : Summable (fun n : ℤ ↦ b (n + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hb_sum
  have h_eq : (fun n : ℤ ↦ (n : ℝ) * (sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) -
      sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))))) =
      fun n : ℤ ↦ ((n : ℝ) * b n - ((n + 1 : ℤ) : ℝ) * b (n + 1)) + b (n + 1) := by
    ext n
    have hbnext : b (n + 1) = sigmoidDeriv (k * (x - ((n : ℝ) + 1 / 2))) := by
      dsimp [b]
      congr 2
      push_cast
      ring
    dsimp [b] at hbnext ⊢
    rw [hbnext, Int.cast_add, Int.cast_one]
    ring
  rw [h_eq, (hnb_sum.sub hn1b_sum).tsum_add hb1_sum, hnb_sum.tsum_sub hn1b_sum]
  have hshift1 : (∑' n : ℤ, ((n + 1 : ℤ) : ℝ) * b (n + 1)) = ∑' n : ℤ, (n : ℝ) * b n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ (n : ℝ) * b n)
  have hshift2 : (∑' n : ℤ, b (n + 1)) = ∑' n : ℤ, b n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq b
  rw [hshift1, sub_self, zero_add, hshift2]

/-- Explicit first derivative of the numerator `roundNormNum · k` at any `x : ℝ` for `k > 0`. -/
theorem hasDerivAt_roundNormNum (x : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y ↦ roundNormNum y k) (∑' n : ℤ, (n : ℝ) * rhoDeriv n x k) x := by
  have hderiv := hasDerivAt_tsum_of_local_bound
    (fun n y ↦ (n : ℝ) * rho n y k)
    (fun n y ↦ (n : ℝ) * rhoDeriv n y k)
    x (fun n y ↦ (hasDerivAt_rho n y k).const_mul (n : ℝ)) (summable_int_mul_rho x hk)
    (fun R _ ↦ ⟨fun n ↦ (k ^ 2 * Real.exp (k * R)) * |(n : ℝ)| *
        Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
      summable_int_mul_exp_neg_abs _ 0 hk, fun n y hy ↦ by
        calc |(n : ℝ) * rhoDeriv n y k|
            ≤ k ^ 2 * |(n : ℝ)| * Real.exp (-k * |y - (n : ℝ)|) :=
              abs_int_mul_rhoDeriv_le n y hk.le
          _ ≤ k ^ 2 * |(n : ℝ)| * (Real.exp (k * R) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|)) := by
              gcongr
              exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
          _ = (k ^ 2 * Real.exp (k * R)) * |(n : ℝ)| * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by
              ring⟩)
  have hfun : (fun y ↦ roundNormNum y k) = fun y ↦ ∑' n : ℤ, (n : ℝ) * rho n y k :=
    funext fun y ↦ roundNormNum_def y k
  rwa [hfun]

/-- Explicit first derivative of the denominator `roundNormDen · k` at any `x : ℝ` for `k > 0`. -/
theorem hasDerivAt_roundNormDen (x : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y ↦ roundNormDen y k) (∑' n : ℤ, rhoDeriv n x k) x := by
  have hderiv := hasDerivAt_tsum_of_local_bound
    (fun n y ↦ rho n y k)
    (fun n y ↦ rhoDeriv n y k)
    x (fun n y ↦ hasDerivAt_rho n y k) (summable_rho x hk)
    (fun R _ ↦ ⟨fun n ↦ (k ^ 2 * Real.exp (k * R)) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
      summable_int_exp_neg_abs _ 0 hk, fun n y hy ↦ by
        calc |rhoDeriv n y k|
            ≤ k ^ 2 * Real.exp (-k * |y - (n : ℝ)|) := abs_rhoDeriv_le n y hk.le
          _ ≤ k ^ 2 * (Real.exp (k * R) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|)) := by
              gcongr
              exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
          _ = (k ^ 2 * Real.exp (k * R)) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by ring⟩)
  have hfun : (fun y ↦ roundNormDen y k) = fun y ↦ ∑' n : ℤ, rho n y k :=
    funext fun y ↦ roundNormDen_def y k
  rwa [hfun]

/-- Explicit first derivative of `roundNorm · k` via the quotient rule at any `x : ℝ` for
`k > 0`:
`d/dx round_norm(x, k) = ((∑' n, n ρ'_n)(∑' n, ρ_n) - (∑' n, n ρ_n)(∑' n, ρ'_n)) / (∑' n, ρ_n)^2`.
-/
theorem hasDerivAt_roundNorm (x : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y ↦ roundNorm y k)
      (((∑' n : ℤ, (n : ℝ) * rhoDeriv n x k) * roundNormDen x k -
        roundNormNum x k * (∑' n : ℤ, rhoDeriv n x k)) / (roundNormDen x k) ^ 2) x := by
  have hfun : (fun y ↦ roundNorm y k) = fun y ↦ roundNormNum y k / roundNormDen y k :=
    funext fun y ↦ roundNorm_def y k
  rw [hfun]
  exact (hasDerivAt_roundNormNum x hk).div (hasDerivAt_roundNormDen x hk)
    (roundNormDen_ne_zero x hk)

/-- `deriv` form of `hasDerivAt_roundNorm`. -/
theorem deriv_roundNorm (x : ℝ) {k : ℝ} (hk : 0 < k) :
    deriv (fun y ↦ roundNorm y k) x =
      ((∑' n : ℤ, (n : ℝ) * rhoDeriv n x k) * roundNormDen x k -
        roundNormNum x k * (∑' n : ℤ, rhoDeriv n x k)) / (roundNormDen x k) ^ 2 :=
  (hasDerivAt_roundNorm x hk).deriv

/-! ### Section 3.2.4: Polynomial Representation and Higher-Order Decay -/

private lemma contDiff_real_sigmoid : ContDiff ℝ (⊤ : ℕ∞) Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- Every positive-order derivative `iteratedDeriv m Real.sigmoid` (`m ≥ 1`) equals
`P.eval ∘ Real.sigmoid` for a polynomial `P : ℝ[X]` vanishing at `0` and `1`. -/
theorem exists_polynomial_iteratedDeriv_sigmoid {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧ P.eval 1 = 0 ∧
      ∀ z : ℝ, iteratedDeriv m Real.sigmoid z = P.eval (Real.sigmoid z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  obtain ⟨p, hp⟩ := Real.exists_iteratedDeriv_sigmoid_eq_eval d
  refine ⟨p.derivative * (Polynomial.X * (1 - Polynomial.X)), by simp, by simp, fun z ↦ ?_⟩
  rw [iteratedDeriv_succ, funext hp]
  have hcomp : HasDerivAt (fun u : ℝ ↦ p.eval (Real.sigmoid u))
      (p.derivative.eval (Real.sigmoid z) * sigmoidDeriv z) z :=
    (p.hasDerivAt (Real.sigmoid z)).comp z (hasDerivAt_sigmoid z)
  rw [hcomp.deriv, sigmoidDeriv_def]
  simp

/-- Every positive-order derivative of `Real.sigmoid` decays exponentially as `|z| → ∞`:
for each `m ≥ 1`, there exists `C ≥ 0` with `|iteratedDeriv m Real.sigmoid z| ≤ C * exp (-|z|)`. -/
theorem exists_bound_iteratedDeriv_sigmoid {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |iteratedDeriv m Real.sigmoid z| ≤ C * Real.exp (-|z|) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  obtain ⟨p, hp⟩ := Real.exists_iteratedDeriv_sigmoid_eq_eval d
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.differentiable.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun z ↦ ?_⟩
  rw [iteratedDeriv_succ, funext hp]
  have hcomp : HasDerivAt (fun u : ℝ ↦ p.eval (Real.sigmoid u))
      (p.derivative.eval (Real.sigmoid z) * sigmoidDeriv z) z :=
    (p.hasDerivAt (Real.sigmoid z)).comp z (hasDerivAt_sigmoid z)
  rw [hcomp.deriv, abs_mul, abs_of_nonneg (sigmoidDeriv_nonneg z)]
  have hmem : Real.sigmoid z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sigmoid_nonneg z, Real.sigmoid_le_one z⟩
  have hbound : |p.derivative.eval (Real.sigmoid z)| ≤ max C₀ 0 := by
    simpa [Real.norm_eq_abs] using (hC₀ (Real.sigmoid z) hmem).trans (le_max_left C₀ 0)
  calc |p.derivative.eval (Real.sigmoid z)| * sigmoidDeriv z
      ≤ max C₀ 0 * sigmoidDeriv z :=
        mul_le_mul_of_nonneg_right hbound (sigmoidDeriv_nonneg z)
    _ ≤ max C₀ 0 * Real.exp (-|z|) :=
        mul_le_mul_of_nonneg_left (sigmoidDeriv_le_exp_neg_abs z) (le_max_right C₀ 0)

/-- Iterated derivative of the affine-rescaled sigmoid `t ↦ Real.sigmoid (k * (t - a))`. -/
theorem iteratedDeriv_sigmoid_affine (m : ℕ) (k a y : ℝ) :
    iteratedDeriv m (fun t ↦ Real.sigmoid (k * (t - a))) y =
      k ^ m * iteratedDeriv m Real.sigmoid (k * (y - a)) := by
  have h1 : iteratedDeriv m (fun t ↦ Real.sigmoid (k * (t - a))) y =
      iteratedDeriv m (fun u ↦ Real.sigmoid (k * u)) (y - a) :=
    congrFun
      (iteratedDeriv_comp_sub_const (n := m) (f := fun u ↦ Real.sigmoid (k * u)) (s := a)) y
  have h2 : iteratedDeriv m (fun u ↦ Real.sigmoid (k * u)) (y - a) =
      k ^ m * iteratedDeriv m Real.sigmoid (k * (y - a)) :=
    congrFun (iteratedDeriv_comp_const_mul (contDiff_sigmoid.of_le le_top) k) (y - a)
  exact h1.trans h2

/-- Each `sigmoidWindow n · k` is `C^∞` on `ℝ`. -/
theorem contDiff_sigmoidWindow (n : ℤ) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sigmoidWindow n x k) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2)))) :=
    contDiff_real_sigmoid.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2)))) :=
    contDiff_real_sigmoid.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hfun : (fun x ↦ sigmoidWindow n x k) =
      fun x ↦ Real.sigmoid (k * (x - ((n : ℝ) - 1 / 2))) -
        Real.sigmoid (k * (x - ((n : ℝ) + 1 / 2))) :=
    funext fun x ↦ sigmoidWindow_def n x k
  rw [hfun]
  exact h1.sub h2

/-- Each summand `roundSigmaTerm n · k` is `C^∞` on `ℝ`. -/
theorem contDiff_roundSigmaTerm (n : ℤ) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ roundSigmaTerm n x k) := by
  have hfun : (fun x ↦ roundSigmaTerm n x k) = fun x ↦ (n : ℝ) * sigmoidWindow n x k :=
    funext fun x ↦ roundSigmaTerm_def n x k
  rw [hfun]
  exact contDiff_const.mul (contDiff_sigmoidWindow n k)

/-- Each local bell-shaped density `rho n · k` is `C^∞` on `ℝ`. -/
theorem contDiff_rho (n : ℤ) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ rho n x k) := by
  have hsig : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.sigmoid (k * (x - (n : ℝ)))) :=
    contDiff_real_sigmoid.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hfun : (fun x ↦ rho n x k) =
      fun x ↦ k * (Real.sigmoid (k * (x - (n : ℝ))) *
        (1 - Real.sigmoid (k * (x - (n : ℝ))))) :=
    funext fun x ↦ rho_def n x k
  rw [hfun]
  exact contDiff_const.mul (hsig.mul (contDiff_const.sub hsig))

/-! ### Section 3.2.5: Infinite Differentiability (`C^∞`) of Smooth Rounding -/

private lemma exists_summable_bound_iteratedDeriv_roundSigmaTerm
    {k : ℝ} (hk : 0 < k) (M : ℝ) (m : ℕ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ (n : ℤ) (y : ℝ), y ∈ Set.Icc (-M) M →
        |iteratedDeriv m (fun t ↦ roundSigmaTerm n t k) y| ≤ u n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun n ↦ (Real.exp (k / 2) * Real.exp (k * M)) * |(n : ℝ)| *
        Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
      summable_int_mul_exp_neg_abs _ 0 hk, fun n y hy ↦ ?_⟩
    rw [iteratedDeriv_zero, roundSigmaTerm_def, abs_mul,
      abs_of_nonneg (sigmoidWindow_nonneg n y hk.le)]
    calc |(n : ℝ)| * sigmoidWindow n y k
        ≤ |(n : ℝ)| * (Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|)) := by
          gcongr
          exact sigmoidWindow_le_exp_abs n y k
      _ ≤ |(n : ℝ)| * (Real.exp (k / 2) *
            (Real.exp (k * M) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|))) := by
          gcongr
          exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
      _ = (Real.exp (k / 2) * Real.exp (k * M)) * |(n : ℝ)| *
            Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by ring
  · obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_sigmoid hm
    let A : ℝ := 2 * k ^ m * C * Real.exp (k / 2) * Real.exp (k * M)
    refine ⟨fun n ↦ A * |(n : ℝ)| * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
      summable_int_mul_exp_neg_abs A 0 hk, fun n y hy ↦ ?_⟩
    have hfun : (fun t ↦ roundSigmaTerm n t k) =
        (fun t ↦ (n : ℝ) * (Real.sigmoid (k * (t - ((n : ℝ) - 1 / 2))) -
          Real.sigmoid (k * (t - ((n : ℝ) + 1 / 2))))) := by
      ext t
      rw [roundSigmaTerm_def, sigmoidWindow_def]
    have hcd1 : ContDiff ℝ m (fun t ↦ Real.sigmoid (k * (t - ((n : ℝ) - 1 / 2)))) :=
      (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hcd2 : ContDiff ℝ m (fun t ↦ Real.sigmoid (k * (t - ((n : ℝ) + 1 / 2)))) :=
      (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    rw [hfun, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sub hcd1.contDiffAt hcd2.contDiffAt,
      iteratedDeriv_sigmoid_affine, iteratedDeriv_sigmoid_affine]
    have hb1 : |iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) - 1 / 2)))| ≤
        C * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by
      calc |iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) - 1 / 2)))|
          ≤ C * Real.exp (-|k * (y - ((n : ℝ) - 1 / 2))|) := hC _
        _ ≤ C * (Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (exp_neg_mul_abs_sub_half_le n y hk.le) hC0
        _ = C * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by ring
    have hb2 : |iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) + 1 / 2)))| ≤
        C * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by
      calc |iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) + 1 / 2)))|
          ≤ C * Real.exp (-|k * (y - ((n : ℝ) + 1 / 2))|) := hC _
        _ ≤ C * (Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (exp_neg_mul_abs_add_half_le n y hk.le) hC0
        _ = C * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|) := by ring
    rw [abs_mul, ← mul_sub, abs_mul, abs_pow, abs_of_nonneg hk.le]
    calc |(n : ℝ)| * (k ^ m * |iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) - 1 / 2))) -
          iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) + 1 / 2)))|)
        ≤ |(n : ℝ)| * (k ^ m * (|iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) - 1 / 2)))| +
            |iteratedDeriv m Real.sigmoid (k * (y - ((n : ℝ) + 1 / 2)))|)) := by
          gcongr
          exact abs_sub _ _
      _ ≤ |(n : ℝ)| * (k ^ m * (2 * C * Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|))) := by
          gcongr
          linarith
      _ ≤ |(n : ℝ)| * (k ^ m * (2 * C * Real.exp (k / 2) *
            (Real.exp (k * M) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|)))) := by
          gcongr
          exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
      _ = A * |(n : ℝ)| * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by
          dsimp [A]
          ring

private lemma exists_bound_iteratedDeriv_rho
    {k : ℝ} (hk : 0 < k) (M : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℤ) (y : ℝ), y ∈ Set.Icc (-M) M →
        |iteratedDeriv m (fun t ↦ rho n t k) y| ≤ C * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨k * Real.exp (k * M), by positivity, fun n y hy ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (rho_nonneg n y hk.le)]
    calc rho n y k
        ≤ k * Real.exp (-k * |y - (n : ℝ)|) := rho_le_exp n y hk.le
      _ ≤ k * (Real.exp (k * M) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|)) := by
          gcongr
          exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
      _ = (k * Real.exp (k * M)) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by ring
  · obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_sigmoid (Nat.le_add_left 1 m)
    refine ⟨k ^ (m + 1) * C * Real.exp (k * M), by positivity, fun n y hy ↦ ?_⟩
    have hrho_eq : (fun t ↦ rho n t k) = deriv (fun t ↦ Real.sigmoid (k * (t - (n : ℝ)))) := by
      ext t
      have hd : HasDerivAt (fun s ↦ Real.sigmoid (k * (s - (n : ℝ)))) (rho n t k) t := by
        have hcomp := (hasDerivAt_sigmoid (k * (t - (n : ℝ)))).comp t
          (hasDerivAt_affine_shift t k (n : ℝ))
        refine hcomp.congr_deriv ?_
        rw [rho_def, sigmoidDeriv_def]
        ring
      exact hd.deriv.symm
    rw [hrho_eq, ← iteratedDeriv_succ', iteratedDeriv_sigmoid_affine, abs_mul, abs_pow,
      abs_of_nonneg hk.le]
    have h1 := hC (k * (y - (n : ℝ)))
    rw [abs_mul, abs_of_nonneg hk.le, ← neg_mul] at h1
    calc k ^ (m + 1) * |iteratedDeriv (m + 1) Real.sigmoid (k * (y - (n : ℝ)))|
        ≤ k ^ (m + 1) * (C * Real.exp (-k * |y - (n : ℝ)|)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hk.le (m + 1))
      _ ≤ k ^ (m + 1) * (C * (Real.exp (k * M) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|))) := by
          gcongr
          exact exp_neg_mul_abs_sub_le_on_Icc n hy hk.le
      _ = (k ^ (m + 1) * C * Real.exp (k * M)) * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by ring

private lemma contDiff_tsum_of_local_bound (g : ℤ → ℝ → ℝ)
    (hg : ∀ n : ℤ, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hbound : ∀ (R : ℝ), 0 < R → ∀ m : ℕ, ∃ u : ℤ → ℝ, Summable u ∧
      ∀ (n : ℤ) (y : ℝ), y ∈ Set.Icc (-R) R → |iteratedDeriv m (g n) y| ≤ u n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' n : ℤ, g n x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let φ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := φ.contDiff
  have hcoeff : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ Set.Icc (-(R + 1)) (R + 1), |iteratedDeriv j φ y| ≤ M := by
    intro j
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hφ.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).continuousOn
        (s := Set.Icc (-(R + 1)) (R + 1)))
    refine ⟨max M₀ 0, le_max_right M₀ 0, fun y hy ↦ ?_⟩
    simpa [Real.norm_eq_abs] using (hM₀ y hy).trans (le_max_left M₀ 0)
  choose M hM0 hM using hcoeff
  choose u hu_sum hu_le using hbound (R + 1) (by linarith)
  let v : ℕ → ℤ → ℝ := fun m n ↦
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * M j * u (m - j) n
  have hv_sum : ∀ m : ℕ, Summable (v m) := by
    intro m
    refine summable_sum fun j _ ↦ ?_
    exact (hu_sum (m - j)).mul_left _
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∑' n : ℤ, φ y * g n y) := by
    refine contDiff_tsum (fun n ↦ hφ.mul (hg n)) (fun m _ ↦ hv_sum m) ?_
    intro m n y _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    by_cases hy : y ∈ Set.Icc (-(R + 1)) (R + 1)
    · have hφ_m : ContDiffAt ℝ m φ y :=
        (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hg_m : ContDiffAt ℝ m (g n) y :=
        ((hg n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hleib : iteratedDeriv m (fun t ↦ φ t * g n t) y =
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * iteratedDeriv j φ y * iteratedDeriv (m - j) (g n) y :=
        iteratedDeriv_mul hφ_m hg_m
      rw [hleib]
      calc |∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * iteratedDeriv j φ y * iteratedDeriv (m - j) (g n) y|
          ≤ ∑ j ∈ Finset.range (m + 1),
              |(m.choose j : ℝ) * iteratedDeriv j φ y * iteratedDeriv (m - j) (g n) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * M j * u (m - j) n := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 := hM j y hy
            have h2 := hu_le (m - j) n y hy
            have h3 : 0 ≤ u (m - j) n := (abs_nonneg _).trans h2
            have h4 : 0 ≤ (m.choose j : ℝ) * M j :=
              mul_nonneg (Nat.cast_nonneg _) (hM0 j)
            gcongr
    · have hy_gt : R + 1 < |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy1 | hy2
        · linarith [neg_abs_le y]
        · linarith [le_abs_self y]
      have hzero_ev : (fun t ↦ φ t * g n t) =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {t : ℝ | R + 1 < |t|} :=
          isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hy_gt] with t ht
        have hdist : φ.rOut ≤ dist t 0 := by
          rw [Real.dist_eq, sub_zero]
          exact ht.le
        simp [φ.zero_of_le_dist hdist]
      have hderiv_zero : iteratedDeriv m (fun t ↦ φ t * g n t) y = 0 := by
        rw [hzero_ev.iteratedDeriv_eq]
        simp
      rw [hderiv_zero, abs_zero]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hun_nonneg : 0 ≤ u (m - j) n :=
        (abs_nonneg _).trans (hu_le (m - j) n 0 ⟨by linarith, by linarith⟩)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 j)) hun_nonneg
  have hev : (fun y ↦ ∑' n : ℤ, φ y * g n y) =ᶠ[𝓝 x] (fun y ↦ ∑' n : ℤ, g n y) := by
    have hxball : x ∈ Metric.ball (0 : ℝ) φ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      dsimp [φ, R]
      linarith
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hxball] with y hy
    simp [hy]
  exact hcut.contDiffAt.congr_of_eventuallyEq hev.symm

/-- `roundSigma · k` is infinitely differentiable (`C^∞`) on `ℝ` for every `k > 0`. -/
theorem contDiff_roundSigma {k : ℝ} (hk : 0 < k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ roundSigma x k) := by
  have hfun : (fun x ↦ roundSigma x k) = fun x ↦ ∑' n : ℤ, roundSigmaTerm n x k :=
    funext fun x ↦ roundSigma_def x k
  rw [hfun]
  exact contDiff_tsum_of_local_bound (fun n x ↦ roundSigmaTerm n x k)
    (fun n ↦ contDiff_roundSigmaTerm n k)
    (fun R _ m ↦ exists_summable_bound_iteratedDeriv_roundSigmaTerm hk R m)

/-- The numerator `roundNormNum · k` is infinitely differentiable (`C^∞`) on `ℝ` for every
`k > 0`. -/
theorem contDiff_roundNormNum {k : ℝ} (hk : 0 < k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ roundNormNum x k) := by
  have hfun : (fun x ↦ roundNormNum x k) = fun x ↦ ∑' n : ℤ, (n : ℝ) * rho n x k :=
    funext fun x ↦ roundNormNum_def x k
  rw [hfun]
  refine contDiff_tsum_of_local_bound (fun n x ↦ (n : ℝ) * rho n x k)
    (fun n ↦ contDiff_const.mul (contDiff_rho n k))
    (fun R _ m ↦ ?_)
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_rho hk R m
  refine ⟨fun n ↦ C * |(n : ℝ)| * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
    summable_int_mul_exp_neg_abs C 0 hk, fun n y hy ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul]
  calc |(n : ℝ)| * |iteratedDeriv m (fun t ↦ rho n t k) y|
      ≤ |(n : ℝ)| * (C * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (hC n y hy) (abs_nonneg _)
    _ = C * |(n : ℝ)| * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|) := by ring

/-- The denominator `roundNormDen · k` is infinitely differentiable (`C^∞`) on `ℝ` for every
`k > 0`. -/
theorem contDiff_roundNormDen {k : ℝ} (hk : 0 < k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ roundNormDen x k) := by
  have hfun : (fun x ↦ roundNormDen x k) = fun x ↦ ∑' n : ℤ, rho n x k :=
    funext fun x ↦ roundNormDen_def x k
  rw [hfun]
  refine contDiff_tsum_of_local_bound (fun n x ↦ rho n x k)
    (fun n ↦ contDiff_rho n k)
    (fun R _ m ↦ ?_)
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_rho hk R m
  exact ⟨fun n ↦ C * Real.exp (-k * |(0 : ℝ) - (n : ℝ)|),
    summable_int_exp_neg_abs C 0 hk, fun n y hy ↦ hC n y hy⟩

/-- `roundNorm · k` is infinitely differentiable (`C^∞`) on `ℝ` for every `k > 0`. -/
theorem contDiff_roundNorm {k : ℝ} (hk : 0 < k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ roundNorm x k) := by
  have hfun : (fun x ↦ roundNorm x k) = fun x ↦ roundNormNum x k / roundNormDen x k :=
    funext fun x ↦ roundNorm_def x k
  rw [hfun]
  exact (contDiff_roundNormNum hk).fun_div (contDiff_roundNormDen hk)
    (fun x ↦ roundNormDen_ne_zero x hk)

/-! ### Section 3.2.6: Strict Monotonicity and Monotone Integer Interpolation -/

/-- `roundSigma · k` has strictly positive derivative everywhere on `ℝ` for every `k > 0`. -/
theorem deriv_roundSigma_pos (x : ℝ) {k : ℝ} (hk : 0 < k) :
    0 < deriv (fun y ↦ roundSigma y k) x := by
  rw [deriv_roundSigma_eq_tsum_sigmoidDeriv x hk]
  have hb_sum : Summable (fun n : ℤ ↦ sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2)))) := by
    refine .of_norm_bounded (summable_int_exp_neg_abs (Real.exp (k / 2)) x hk) fun n ↦ ?_
    rw [Real.norm_of_nonneg (sigmoidDeriv_nonneg _)]
    exact (sigmoidDeriv_le_exp_neg_abs _).trans (exp_neg_mul_abs_sub_half_le n x hk.le)
  have hterm0 : 0 < sigmoidDeriv (k * (x - ((0 : ℤ) - 1 / 2))) := sigmoidDeriv_pos _
  have htsum_pos : 0 < ∑' n : ℤ, sigmoidDeriv (k * (x - ((n : ℝ) - 1 / 2))) :=
    hterm0.trans_le (hb_sum.le_tsum 0 fun n _ ↦ sigmoidDeriv_nonneg _)
  exact mul_pos hk htsum_pos

/-- `roundSigma · k` is strictly increasing on `ℝ` for every `k > 0`. -/
theorem strictMono_roundSigma {k : ℝ} (hk : 0 < k) :
    StrictMono (fun x ↦ roundSigma x k) :=
  strictMono_of_deriv_pos fun x ↦ deriv_roundSigma_pos x hk

/-- For `k > 0`, `roundSigma · k` maps `[m, m + 1]` monotonically into `[m, m + 1]`. -/
theorem roundSigma_mem_Icc {m : ℤ} {x k : ℝ} (hk : 0 < k)
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    roundSigma x k ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
  have hmono := (strictMono_roundSigma hk).monotone
  have hlow : (m : ℝ) ≤ roundSigma x k := by
    simpa [roundSigma_intCast m hk] using hmono hx.1
  have hhigh : roundSigma x k ≤ (m : ℝ) + 1 := by
    have hm1 : roundSigma ((m + 1 : ℤ) : ℝ) k = ((m + 1 : ℤ) : ℝ) := roundSigma_intCast (m + 1) hk
    push_cast at hm1
    simpa [hm1] using hmono hx.2
  exact ⟨hlow, hhigh⟩

/-- For `k > 0`, `roundSigma · k` maps `(m, m + 1)` strictly into `(m, m + 1)`. -/
theorem roundSigma_mem_Ioo {m : ℤ} {x k : ℝ} (hk : 0 < k)
    (hx : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :
    roundSigma x k ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) := by
  have hsm := strictMono_roundSigma hk
  have hlow : (m : ℝ) < roundSigma x k := by
    simpa [roundSigma_intCast m hk] using hsm hx.1
  have hhigh : roundSigma x k < (m : ℝ) + 1 := by
    have hm1 : roundSigma ((m + 1 : ℤ) : ℝ) k = ((m + 1 : ℤ) : ℝ) := roundSigma_intCast (m + 1) hk
    push_cast at hm1
    simpa [hm1] using hsm hx.2
  exact ⟨hlow, hhigh⟩

/-- `roundNorm · k` has strictly positive derivative everywhere on `ℝ` for every `k > 0`. -/
theorem deriv_roundNorm_pos (x : ℝ) {k : ℝ} (hk : 0 < k) :
    0 < deriv (fun y ↦ roundNorm y k) x := by
  rw [deriv_roundNorm x hk]
  set μ : ℝ := roundNorm x k
  set D : ℝ := roundNormDen x k
  have hD_pos : 0 < D := roundNormDen_pos x hk
  set c : ℝ := k * (1 - 2 * Real.sigmoid (k * (x - μ)))
  let g : ℤ → ℝ := fun n ↦ k * (1 - 2 * Real.sigmoid (k * (x - (n : ℝ))))
  let w : ℤ → ℝ := fun n ↦ ((n : ℝ) - μ) * (g n - c) * rho n x k
  have hrhoDeriv_eq : ∀ n : ℤ, rhoDeriv n x k = g n * rho n x k := fun n ↦ by
    rw [rhoDeriv_def, rho_def, sigmoidDeriv_def]
    dsimp [g]
    ring
  have h_zero_sum : Summable (fun n : ℤ ↦ ((n : ℝ) - μ) * rho n x k) := by
    have h1 : (fun n : ℤ ↦ ((n : ℝ) - μ) * rho n x k) =
        fun n : ℤ ↦ (n : ℝ) * rho n x k - μ * rho n x k := funext fun n ↦ by ring
    rw [h1]
    exact (summable_int_mul_rho x hk).sub ((summable_rho x hk).mul_left μ)
  have h_zero : (∑' n : ℤ, ((n : ℝ) - μ) * rho n x k) = 0 := by
    have h1 : (fun n : ℤ ↦ ((n : ℝ) - μ) * rho n x k) =
        fun n : ℤ ↦ (n : ℝ) * rho n x k - μ * rho n x k := funext fun n ↦ by ring
    rw [h1, (summable_int_mul_rho x hk).tsum_sub ((summable_rho x hk).mul_left μ),
      ← roundNormNum_def, tsum_mul_left, ← roundNormDen_def]
    change roundNormNum x k - roundNorm x k * D = 0
    rw [roundNorm_def]
    change roundNormNum x k - (roundNormNum x k / D) * D = 0
    rw [div_mul_cancel₀ _ hD_pos.ne', sub_self]
  have hw_eq : w = fun n : ℤ ↦ ((n : ℝ) * rhoDeriv n x k - μ * rhoDeriv n x k) -
      c * (((n : ℝ) - μ) * rho n x k) := by
    ext n
    dsimp [w]
    rw [hrhoDeriv_eq n]
    ring
  have hw_sum : Summable w := by
    rw [hw_eq]
    exact ((summable_int_mul_rhoDeriv x hk).sub ((summable_rhoDeriv x hk).mul_left μ)).sub
      (h_zero_sum.mul_left c)
  have htsum_w : (∑' n : ℤ, w n) =
      (∑' n : ℤ, (n : ℝ) * rhoDeriv n x k) - μ * (∑' n : ℤ, rhoDeriv n x k) := by
    rw [hw_eq,
      ((summable_int_mul_rhoDeriv x hk).sub ((summable_rhoDeriv x hk).mul_left μ)).tsum_sub
        (h_zero_sum.mul_left c),
      (summable_int_mul_rhoDeriv x hk).tsum_sub ((summable_rhoDeriv x hk).mul_left μ),
      tsum_mul_left, tsum_mul_left, h_zero, mul_zero, sub_zero]
  have hnum_eq :
      (∑' n : ℤ, (n : ℝ) * rhoDeriv n x k) * D - roundNormNum x k * (∑' n : ℤ, rhoDeriv n x k) =
        D * ∑' n : ℤ, w n := by
    have hnum_id : roundNormNum x k = μ * D := by
      change roundNormNum x k = roundNorm x k * D
      rw [roundNorm_def]
      change roundNormNum x k = (roundNormNum x k / D) * D
      exact (div_mul_cancel₀ _ hD_pos.ne').symm
    rw [htsum_w, hnum_id]
    ring
  have hw_nonneg : ∀ n : ℤ, 0 ≤ w n := fun n ↦ by
    have hsig_diff :
        g n - c = 2 * k * (Real.sigmoid (k * (x - μ)) - Real.sigmoid (k * (x - (n : ℝ)))) := by
      dsimp [g, c]
      ring
    dsimp [w]
    rw [hsig_diff]
    rcases le_total μ (n : ℝ) with hle | hge
    · have hs : Real.sigmoid (k * (x - (n : ℝ))) ≤ Real.sigmoid (k * (x - μ)) :=
        Real.sigmoid_le (by nlinarith)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) (by nlinarith)) (rho_nonneg n x hk.le)
    · have hs : Real.sigmoid (k * (x - μ)) ≤ Real.sigmoid (k * (x - (n : ℝ))) :=
        Real.sigmoid_le (by nlinarith)
      have h1 : 0 ≤ ((n : ℝ) - μ) *
          (2 * k * (Real.sigmoid (k * (x - μ)) - Real.sigmoid (k * (x - (n : ℝ))))) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge) (by nlinarith)
      exact mul_nonneg h1 (rho_nonneg n x hk.le)
  let n₀ : ℤ := ⌊μ⌋ + 1
  have hn₀_gt : μ < (n₀ : ℝ) := by
    dsimp [n₀]
    push_cast
    exact Int.lt_floor_add_one μ
  have hw_n₀_pos : 0 < w n₀ := by
    have hsig_lt : Real.sigmoid (k * (x - (n₀ : ℝ))) < Real.sigmoid (k * (x - μ)) :=
      Real.sigmoid_lt (by nlinarith)
    have hdiff_pos : 0 < g n₀ - c := by
      dsimp [g, c]
      nlinarith
    exact mul_pos (mul_pos (sub_pos.mpr hn₀_gt) hdiff_pos) (rho_pos n₀ x hk)
  have htsum_pos : 0 < ∑' n : ℤ, w n :=
    hw_n₀_pos.trans_le (hw_sum.le_tsum n₀ fun n _ ↦ hw_nonneg n)
  rw [hnum_eq]
  exact div_pos (mul_pos hD_pos htsum_pos) (sq_pos_of_pos hD_pos)

/-- `roundNorm · k` is strictly increasing on `ℝ` for every `k > 0`. -/
theorem strictMono_roundNorm {k : ℝ} (hk : 0 < k) :
    StrictMono (fun x ↦ roundNorm x k) :=
  strictMono_of_deriv_pos fun x ↦ deriv_roundNorm_pos x hk

/-- For `k > 0`, `roundNorm · k` maps `[m, m + 1]` monotonically into `[m, m + 1]`. -/
theorem roundNorm_mem_Icc {m : ℤ} {x k : ℝ} (hk : 0 < k)
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    roundNorm x k ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
  have hmono := (strictMono_roundNorm hk).monotone
  have hlow : (m : ℝ) ≤ roundNorm x k := by
    simpa [roundNorm_intCast m hk] using hmono hx.1
  have hhigh : roundNorm x k ≤ (m : ℝ) + 1 := by
    have hm1 : roundNorm ((m + 1 : ℤ) : ℝ) k = ((m + 1 : ℤ) : ℝ) := roundNorm_intCast (m + 1) hk
    push_cast at hm1
    simpa [hm1] using hmono hx.2
  exact ⟨hlow, hhigh⟩

/-- For `k > 0`, `roundNorm · k` maps `(m, m + 1)` strictly into `(m, m + 1)`. -/
theorem roundNorm_mem_Ioo {m : ℤ} {x k : ℝ} (hk : 0 < k)
    (hx : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :
    roundNorm x k ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) := by
  have hsm := strictMono_roundNorm hk
  have hlow : (m : ℝ) < roundNorm x k := by
    simpa [roundNorm_intCast m hk] using hsm hx.1
  have hhigh : roundNorm x k < (m : ℝ) + 1 := by
    have hm1 : roundNorm ((m + 1 : ℤ) : ℝ) k = ((m + 1 : ℤ) : ℝ) := roundNorm_intCast (m + 1) hk
    push_cast at hm1
    simpa [hm1] using hsm hx.2
  exact ⟨hlow, hhigh⟩

/-- Any finite neighbor-window sum `∑ n ∈ s, roundSigmaTerm n x k` (`s : Finset ℤ`) is `C^∞` on
`ℝ`. -/
theorem contDiff_finset_sum_roundSigmaTerm (s : Finset ℤ) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ n ∈ s, roundSigmaTerm n x k) :=
  ContDiff.sum fun n _ ↦ contDiff_roundSigmaTerm n k

private lemma finset_sum_rho_pos {s : Finset ℤ} (hs : s.Nonempty) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    0 < ∑ n ∈ s, rho n x k :=
  Finset.sum_pos (fun n _ ↦ rho_pos n x hk) hs

private lemma finset_sum_rho_ne_zero {s : Finset ℤ} (hs : s.Nonempty) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    (∑ n ∈ s, rho n x k) ≠ 0 :=
  (finset_sum_rho_pos hs x hk).ne'

/-- Any nonempty finite neighbor-window truncation `(∑ n ∈ s, n * rho n x k) / (∑ n ∈ s, rho n x k)`
is infinitely differentiable (`C^∞`) on `ℝ` for every `k > 0`. -/
theorem contDiff_finset_roundNorm {s : Finset ℤ} (hs : s.Nonempty) {k : ℝ} (hk : 0 < k) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (∑ n ∈ s, (n : ℝ) * rho n x k) / (∑ n ∈ s, rho n x k)) := by
  refine ContDiff.fun_div ?_ ?_ (fun x ↦ finset_sum_rho_ne_zero hs x hk)
  · exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_rho n k)
  · exact ContDiff.sum fun n _ ↦ contDiff_rho n k

end Papers.arxiv_2504_19026
