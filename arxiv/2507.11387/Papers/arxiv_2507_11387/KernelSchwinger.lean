module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Schwinger–Tonelli–Mellin Fourier Kernel Identities

This module proves the elementary Schwinger–Tonelli–Mellin Fourier kernel identities
underlying the representation theorems for positive, higher-order, and negative-power
energy divergences on `EuclideanSpace ℝ (Fin n)` (`arXiv:2507.11387v1`, Section 7.1),
under standard Lean axioms.

## Main Definitions and Results

* `cosTaylorRem`, `cosTaylorRem_nonneg`, `cosTaylorRem_le_of_small`, `cosTaylorRem_le_of_large`:
  signed truncated Taylor remainders of `Real.cos` and their unconditional nonnegativity
  and small- and large-argument bounds.
* `expTaylorRem`, `expTaylorRem_nonneg`: signed truncated Taylor remainders of
  `fun u => Real.exp (-u)` and their nonnegativity on `[0, ∞)`.
* `integral_exp_neg_mul_norm_sq_mul_cos`, `integral_exp_neg_mul_norm_sq_mul_inner_pow`,
  `integral_exp_neg_mul_norm_sq_mul_cosTaylorRem`: Gaussian integrals against cosine, even
  directional polynomials, and `cosTaylorRem`.
* `rpow_neg_eq_integral_exp`, `integral_rpow_neg_mul_expTaylorRem`: one-dimensional
  Schwinger and Mellin-remainder Gamma integrals.
* `lintegral_cosTaylorRem_div_norm_rpow`, `integrable_cosTaylorRem_div_norm_rpow`,
  `integral_cosTaylorRem_div_norm_rpow`, `integral_one_sub_cos_div_norm_rpow`:
  Fourier representation of `‖z‖ ^ α` for `2 * k < α < 2 * k + 2`.
* `integral_exp_neg_mul_norm_sq_eq_fourier`, `norm_rpow_neg_eq_integral_exp`,
  `integral_schwinger_neg_weight`: negative-power Gaussian Schwinger kernel identities
  for `0 < β < n`.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace BigOperators Nat Topology ENNReal

namespace Papers.arxiv_2507_11387

/-! ### Section 1: Truncated Taylor Remainders of `cos` and `exp (- ·)` -/

/-- The signed truncated Taylor remainder of `Real.cos` at order `2 * k`:
`(-1)^(k+1) * (cos u - ∑ j ≤ k, (-1)^j u^(2j) / (2j)!)`. -/
def cosTaylorRem (k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) *
    (Real.cos u -
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ))

/-- The first derivative of `cosTaylorRem k`, equal to the signed truncated Taylor remainder
of `Real.sin` at order `2 * k - 1`. -/
def cosTaylorRemDeriv (k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ k *
    (Real.sin u -
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))

/-- Unfolding equation for `cosTaylorRem`. -/
theorem cosTaylorRem_def (k : ℕ) (u : ℝ) :
    cosTaylorRem k u = (-1 : ℝ) ^ (k + 1) *
      (Real.cos u -
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
  rfl

/-- Unfolding equation for `cosTaylorRemDeriv`. -/
theorem cosTaylorRemDeriv_def (k : ℕ) (u : ℝ) :
    cosTaylorRemDeriv k u = (-1 : ℝ) ^ k *
      (Real.sin u -
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
  rfl

/-- The zeroth signed Taylor remainder of `Real.cos` is `1 - Real.cos u`. -/
@[simp]
theorem cosTaylorRem_zero (u : ℝ) : cosTaylorRem 0 u = 1 - Real.cos u := by
  simp [cosTaylorRem]

/-- The zeroth derivative remainder `cosTaylorRemDeriv 0 u` equals `Real.sin u`. -/
@[simp]
theorem cosTaylorRemDeriv_zero (u : ℝ) : cosTaylorRemDeriv 0 u = Real.sin u := by
  simp [cosTaylorRemDeriv]

/-- Every signed cosine Taylor remainder `cosTaylorRem k` vanishes at `0`. -/
@[simp]
theorem cosTaylorRem_at_zero (k : ℕ) : cosTaylorRem k 0 = 0 := by
  simp only [cosTaylorRem, Real.cos_zero, Finset.sum_range_succ']
  have hsum : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * (0 : ℝ) ^ (2 * (j + 1)) /
      ((2 * (j + 1)).factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [zero_pow (by omega : 2 * (j + 1) ≠ 0)]
  rw [hsum]
  simp

/-- Every `cosTaylorRemDeriv k` vanishes at `0`. -/
@[simp]
theorem cosTaylorRemDeriv_at_zero (k : ℕ) : cosTaylorRemDeriv k 0 = 0 := by
  simp only [cosTaylorRemDeriv, Real.sin_zero]
  have hsum : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (0 : ℝ) ^ (2 * j + 1) /
      ((2 * j + 1).factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero (2 * j))]
  rw [hsum, sub_zero, mul_zero]

/-- The signed cosine Taylor remainder `cosTaylorRem k` is an even function. -/
@[simp]
theorem cosTaylorRem_neg (k : ℕ) (u : ℝ) : cosTaylorRem k (-u) = cosTaylorRem k u := by
  simp only [cosTaylorRem, Real.cos_neg]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_mul (-u), neg_sq, ← pow_mul]

/-- Adjacent signed cosine Taylor remainders sum to the `(2 * k + 2)`-nd Taylor term. -/
theorem cosTaylorRem_add_succ (k : ℕ) (u : ℝ) :
    cosTaylorRem (k + 1) u + cosTaylorRem k u =
      u ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
  rw [cosTaylorRem, cosTaylorRem]
  conv_lhs => lhs; rw [Finset.sum_range_succ]
  have hsq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul]
    simp
  rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ (-1 : ℝ) (k + 1)]
  calc
    ((-1 : ℝ) ^ (k + 1) * -1) * (Real.cos u - (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ) +
        (-1 : ℝ) ^ (k + 1) * u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))) +
      (-1 : ℝ) ^ (k + 1) * (Real.cos u - ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ))
      = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) *
          u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by ring
    _ = u ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
      rw [hsq, one_mul, show 2 * (k + 1) = 2 * k + 2 by omega]

/-- The derivative of `cosTaylorRem k` at `u` is `cosTaylorRemDeriv k u`. -/
theorem hasDerivAt_cosTaylorRem (k : ℕ) (u : ℝ) :
    HasDerivAt (cosTaylorRem k) (cosTaylorRemDeriv k u) u := by
  have hterm : ∀ j ∈ Finset.range k, HasDerivAt
      (fun x : ℝ => (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (-((-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) u := by
    intro j _
    convert ((hasDerivAt_pow (2 * (j + 1)) u).const_mul ((-1 : ℝ) ^ (j + 1))).div_const
      ((2 * (j + 1)).factorial : ℝ) using 1
    have hfac : ((2 * (j + 1)).factorial : ℝ) =
        ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hne1 : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, pow_succ, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    push_cast
    field_simp
    ring
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ))
      (-(∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) u := by
    have hrew : (fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) =
        fun x => (∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ)) + 1 := by
      ext x
      rw [Finset.sum_range_succ']
      simp
    rw [hrew, ← Finset.sum_neg_distrib]
    exact (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
  have hd : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (k + 1) * (Real.cos x -
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)))
      (cosTaylorRemDeriv k u) u := by
    convert ((Real.hasDerivAt_cos u).sub hsum).const_mul ((-1 : ℝ) ^ (k + 1)) using 1
    rw [cosTaylorRemDeriv_def, pow_succ]
    ring
  exact hd

/-- The derivative of `cosTaylorRemDeriv (k + 1)` at `u` is `cosTaylorRem k u`. -/
theorem hasDerivAt_cosTaylorRemDeriv (k : ℕ) (u : ℝ) :
    HasDerivAt (cosTaylorRemDeriv (k + 1)) (cosTaylorRem k u) u := by
  have hterm : ∀ j ∈ Finset.range (k + 1), HasDerivAt
      (fun x : ℝ => (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      ((-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)) u := by
    intro j _
    convert ((hasDerivAt_pow (2 * j + 1) u).const_mul ((-1 : ℝ) ^ j)).div_const
      ((2 * j + 1).factorial : ℝ) using 1
    have hfac : ((2 * j + 1).factorial : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne1 : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, show 2 * j + 1 - 1 = 2 * j by omega]
    push_cast
    field_simp
  have hd : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (k + 1) * (Real.sin x -
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)))
      (cosTaylorRem k u) u := by
    convert ((Real.hasDerivAt_sin u).sub (HasDerivAt.fun_sum hterm)).const_mul
      ((-1 : ℝ) ^ (k + 1)) using 1
    rw [cosTaylorRem_def]
  exact hd

/-- The signed cosine Taylor remainder `cosTaylorRem k` is continuous. -/
theorem continuous_cosTaylorRem (k : ℕ) : Continuous (cosTaylorRem k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cosTaylorRem k x).continuousAt

/-- The signed cosine Taylor remainder `cosTaylorRem k u` is everywhere nonnegative. -/
theorem cosTaylorRem_nonneg (k : ℕ) (u : ℝ) : 0 ≤ cosTaylorRem k u := by
  induction k generalizing u with
  | zero =>
    rw [cosTaylorRem_zero, sub_nonneg]
    exact Real.cos_le_one u
  | succ k ih =>
    have hpos : ∀ v : ℝ, 0 ≤ v → 0 ≤ cosTaylorRem (k + 1) v := by
      intro v hv
      have hd_mono := monotone_of_hasDerivAt_nonneg (fun x => hasDerivAt_cosTaylorRemDeriv k x) ih
      have hmono : MonotoneOn (cosTaylorRem (k + 1)) (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
          (fun x _ => (hasDerivAt_cosTaylorRem (k + 1) x).continuousAt.continuousWithinAt)
          (fun x _ => (hasDerivAt_cosTaylorRem (k + 1) x).hasDerivWithinAt)
          fun x hx => by
            rw [interior_Ici] at hx
            simpa [cosTaylorRemDeriv_at_zero] using hd_mono hx.le
      simpa [cosTaylorRem_at_zero] using hmono (mem_Ici.mpr le_rfl) hv hv
    rcases le_total 0 u with hu | hu
    · exact hpos u hu
    · rw [← cosTaylorRem_neg]
      exact hpos (-u) (neg_nonneg.mpr hu)

/-- Small-argument upper bound on `cosTaylorRem k u` by the next Taylor monomial. -/
theorem cosTaylorRem_le_of_small (k : ℕ) (u : ℝ) :
    cosTaylorRem k u ≤ u ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
  linarith [cosTaylorRem_add_succ k u, cosTaylorRem_nonneg (k + 1) u]

private lemma pow_le_one_add_of_nonneg {a : ℝ} (ha : 0 ≤ a) {j k : ℕ} (hjk : j ≤ k) :
    a ^ j ≤ 1 + a ^ k := by
  rcases le_total a 1 with h1 | h1
  · exact (pow_le_one₀ ha h1).trans (le_add_of_nonneg_right (pow_nonneg ha k))
  · exact (pow_le_pow_right₀ h1 hjk).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial upper bound on `cosTaylorRem k u` for large arguments. -/
theorem cosTaylorRem_le_of_large (k : ℕ) (u : ℝ) :
    cosTaylorRem k u ≤ ((k : ℝ) + 2) * (1 + u ^ (2 * k)) := by
  have habs : cosTaylorRem k u ≤ |Real.cos u| +
      ∑ j ∈ Finset.range (k + 1), |(-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)| := by
    calc
      cosTaylorRem k u = |cosTaylorRem k u| := (abs_of_nonneg (cosTaylorRem_nonneg k u)).symm
      _ = |Real.cos u - ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)| := by
        rw [cosTaylorRem, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ |Real.cos u| + ∑ j ∈ Finset.range (k + 1),
          |(-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)| :=
        (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
  have hcos : |Real.cos u| ≤ 1 + u ^ (2 * k) :=
    (Real.abs_cos_le_one u).trans
      (le_add_of_nonneg_right (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k))
  have hsum : ∑ j ∈ Finset.range (k + 1),
      |(-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
      ((k : ℝ) + 1) * (1 + u ^ (2 * k)) := by
    calc
      ∑ j ∈ Finset.range (k + 1), |(-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)|
        = ∑ j ∈ Finset.range (k + 1), (u ^ 2) ^ j / ((2 * j).factorial : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hfacpos : (0 : ℝ) < ((2 * j).factorial : ℝ) :=
            Nat.cast_pos.mpr (2 * j).factorial_pos
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, pow_mul,
            abs_of_nonneg (pow_nonneg (sq_nonneg u) j), abs_of_pos hfacpos]
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 + u ^ (2 * k)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hfac1 : (1 : ℝ) ≤ ((2 * j).factorial : ℝ) := by
            exact_mod_cast (2 * j).factorial_pos
          rw [pow_mul u 2 k]
          exact (div_le_self (pow_nonneg (sq_nonneg u) j) hfac1).trans
            (pow_le_one_add_of_nonneg (sq_nonneg u) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = ((k : ℝ) + 1) * (1 + u ^ (2 * k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linarith

/-- The signed truncated Taylor remainder of `fun u => Real.exp (-u)` at order `k`:
`(-1)^(k+1) * (exp (-u) - ∑ j ≤ k, (-u)^j / j!)`. -/
def expTaylorRem (k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) *
    (Real.exp (-u) - ∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ))

/-- Unfolding equation for `expTaylorRem`. -/
theorem expTaylorRem_def (k : ℕ) (u : ℝ) :
    expTaylorRem k u = (-1 : ℝ) ^ (k + 1) *
      (Real.exp (-u) - ∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ)) := by
  rfl

/-- The zeroth signed Taylor remainder of `exp (-u)` is `1 - Real.exp (-u)`. -/
@[simp]
theorem expTaylorRem_zero (u : ℝ) : expTaylorRem 0 u = 1 - Real.exp (-u) := by
  simp [expTaylorRem]

/-- Every signed exponential Taylor remainder `expTaylorRem k` vanishes at `0`. -/
@[simp]
theorem expTaylorRem_at_zero (k : ℕ) : expTaylorRem k 0 = 0 := by
  simp only [expTaylorRem, neg_zero, Real.exp_zero, Finset.sum_range_succ']
  have hsum : ∑ j ∈ Finset.range k, (0 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero j)]
  rw [hsum]
  simp

/-- Adjacent signed exponential Taylor remainders sum to the `(k + 1)`-st Taylor term. -/
theorem expTaylorRem_add_succ (k : ℕ) (u : ℝ) :
    expTaylorRem (k + 1) u + expTaylorRem k u = u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [expTaylorRem, expTaylorRem]
  conv_lhs => lhs; rw [Finset.sum_range_succ]
  have hsq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul]
    simp
  have hneg : (-u) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) := by
    rw [show -u = (-1 : ℝ) * u by ring, mul_pow]
  rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ (-1 : ℝ) (k + 1), hneg]
  calc
    ((-1 : ℝ) ^ (k + 1) * -1) * (Real.exp (-u) - (∑ j ∈ Finset.range (k + 1),
        (-u) ^ j / (j.factorial : ℝ) +
        (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) / ((k + 1).factorial : ℝ))) +
      (-1 : ℝ) ^ (k + 1) * (Real.exp (-u) - ∑ j ∈ Finset.range (k + 1),
        (-u) ^ j / (j.factorial : ℝ))
      = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) * u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        ring
    _ = u ^ (k + 1) / ((k + 1).factorial : ℝ) := by rw [hsq, one_mul]

/-- The derivative of `expTaylorRem 0` at `u` is `Real.exp (-u)`. -/
theorem hasDerivAt_expTaylorRem_zero (u : ℝ) :
    HasDerivAt (expTaylorRem 0) (Real.exp (-u)) u := by
  have h : expTaylorRem 0 = fun x => 1 - Real.exp (-x) := funext expTaylorRem_zero
  rw [h]
  convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_neg u).exp) using 1
  simp

/-- The derivative of `expTaylorRem (k + 1)` at `u` is `expTaylorRem k u`. -/
theorem hasDerivAt_expTaylorRem_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (expTaylorRem (k + 1)) (expTaylorRem k u) u := by
  have hterm : ∀ j ∈ Finset.range (k + 1), HasDerivAt
      (fun x : ℝ => (-x) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (-((-u) ^ j / (j.factorial : ℝ))) u := by
    intro j _
    convert (((hasDerivAt_neg u).pow (j + 1)).div_const ((j + 1).factorial : ℝ)) using 1
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, show j + 1 - 1 = j by omega]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range (k + 2), (-x) ^ j / (j.factorial : ℝ))
      (-(∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ))) u := by
    have hrew : (fun x : ℝ => ∑ j ∈ Finset.range (k + 2), (-x) ^ j / (j.factorial : ℝ)) =
        fun x => (∑ j ∈ Finset.range (k + 1), (-x) ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 := by
      ext x
      rw [Finset.sum_range_succ']
      simp
    rw [hrew, ← Finset.sum_neg_distrib]
    exact (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_neg u).exp using 1
    ring
  have hd : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (k + 2) * (Real.exp (-x) -
      ∑ j ∈ Finset.range (k + 2), (-x) ^ j / (j.factorial : ℝ))) (expTaylorRem k u) u := by
    convert (hexp.sub hsum).const_mul ((-1 : ℝ) ^ (k + 2)) using 1
    rw [expTaylorRem_def, pow_succ]
    ring
  exact hd

/-- The signed exponential Taylor remainder `expTaylorRem k` is continuous. -/
theorem continuous_expTaylorRem (k : ℕ) : Continuous (expTaylorRem k) := by
  cases k with
  | zero =>
    exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_expTaylorRem_zero x).continuousAt
  | succ m =>
    exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_expTaylorRem_succ m x).continuousAt

/-- The signed exponential Taylor remainder `expTaylorRem k u` is nonnegative for `0 ≤ u`. -/
theorem expTaylorRem_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ expTaylorRem k u := by
  induction k generalizing u with
  | zero =>
    rw [expTaylorRem_zero, sub_nonneg, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hu
  | succ k ih =>
    have hmono : MonotoneOn (expTaylorRem (k + 1)) (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (fun x _ => (hasDerivAt_expTaylorRem_succ k x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_expTaylorRem_succ k x).hasDerivWithinAt)
        fun x hx => by
          rw [interior_Ici] at hx
          exact ih hx.le
    simpa [expTaylorRem_at_zero] using hmono (mem_Ici.mpr le_rfl) hu hu

/-- Small-argument upper bound on `expTaylorRem k u` for `0 ≤ u`. -/
theorem expTaylorRem_le_of_small (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expTaylorRem k u ≤ u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  linarith [expTaylorRem_add_succ k u, expTaylorRem_nonneg (k + 1) hu]

/-- Polynomial upper bound on `expTaylorRem k u` for `0 ≤ u`. -/
theorem expTaylorRem_le_of_large (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expTaylorRem k u ≤ ((k : ℝ) + 2) * (1 + u ^ k) := by
  have habs : expTaylorRem k u ≤ Real.exp (-u) +
      ∑ j ∈ Finset.range (k + 1), |(-u) ^ j / (j.factorial : ℝ)| := by
    calc
      expTaylorRem k u = |expTaylorRem k u| := (abs_of_nonneg (expTaylorRem_nonneg k hu)).symm
      _ = |Real.exp (-u) - ∑ j ∈ Finset.range (k + 1), (-u) ^ j / (j.factorial : ℝ)| := by
        rw [expTaylorRem, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ |Real.exp (-u)| + ∑ j ∈ Finset.range (k + 1), |(-u) ^ j / (j.factorial : ℝ)| :=
        (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ = Real.exp (-u) + ∑ j ∈ Finset.range (k + 1), |(-u) ^ j / (j.factorial : ℝ)| := by
        rw [abs_of_pos (Real.exp_pos (-u))]
  have hexp : Real.exp (-u) ≤ 1 + u ^ k :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)).trans (le_add_of_nonneg_right (pow_nonneg hu k))
  have hsum : ∑ j ∈ Finset.range (k + 1), |(-u) ^ j / (j.factorial : ℝ)| ≤
      ((k : ℝ) + 1) * (1 + u ^ k) := by
    calc
      ∑ j ∈ Finset.range (k + 1), |(-u) ^ j / (j.factorial : ℝ)|
        = ∑ j ∈ Finset.range (k + 1), u ^ j / (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hfacpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
          rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hu, abs_of_pos hfacpos]
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 + u ^ k) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
          exact (div_le_self (pow_nonneg hu j) hfac1).trans
            (pow_le_one_add_of_nonneg hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = ((k : ℝ) + 1) * (1 + u ^ k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linarith

/-! ### Section 2: Gaussian Integrals of Cosine, Moments, and `cosTaylorRem` -/

private def householderEquiv {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  classical
  by_cases huv : u = v
  · exact
      { toLinearEquiv := LinearEquiv.refl ℝ _
        norm_map' := fun _ => rfl }
  · let w : EuclideanSpace ℝ (Fin n) := u - v
    have hw0 : w ≠ 0 := sub_ne_zero.mpr huv
    have hw2ne : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw0)).ne'
    let fFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x => x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fFun
        map_add' := fun x y => by
          dsimp only [fFun]
          simp only [inner_add_right, mul_add, add_div, add_smul]
          abel
        map_smul' := fun r x => by
          dsimp only [fFun]
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
          congr 2
          ring }
    have hff : ∀ x, f (f x) = x := by
      intro x
      change fFun (fFun x) = x
      have hin : ⟪w, fFun x⟫_ℝ = -⟪w, x⟫_ℝ := by
        dsimp only [fFun]
        simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hw2ne]
        ring
      dsimp only [fFun]
      rw [hin, show 2 * -⟪w, x⟫_ℝ / ‖w‖ ^ 2 = -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) by ring, neg_smul,
        sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      change ‖fFun x‖ = ‖x‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp only [fFun]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x w]
      field_simp [hw2ne]
      ring
    exact
      { toFun := f
        invFun := f
        left_inv := hff
        right_inv := hff
        map_add' := f.map_add'
        map_smul' := f.map_smul'
        norm_map' := hnorm }

private lemma householderEquiv_apply_eq {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householderEquiv u v u = v := by
  dsimp only [householderEquiv]
  split_ifs with huv
  · exact huv
  · have hwu : 2 * ⟪u - v, u⟫_ℝ = ‖u - v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, hv,
        real_inner_comm v u]
      ring
    have hwne : ‖u - v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))).ne'
    simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hwu, div_self hwne, one_smul, sub_sub_cancel]

private lemma rpow_mul_rpow_eq {x a b : ℝ} (c : ℝ) (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by
  rw [← Real.rpow_add hx, h]

private lemma integral_real_exp_neg_mul_sq_mul_pow {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∫ x : ℝ, Real.exp (-t * x ^ 2) * x ^ (2 * m) =
      (Real.pi / t) ^ ((1 : ℝ) / 2) * ((2 * m).factorial : ℝ) /
        ((m.factorial : ℝ) * (4 * t) ^ m) := by
  have hint : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2) * x ^ (2 * m)) := by
    convert integrable_rpow_mul_exp_neg_mul_sq ht (by linarith : (-1 : ℝ) < (2 * m : ℕ)) using 1
    ext x
    rw [Real.rpow_natCast, mul_comm]
  have hiic : ∫ x in Set.Iic (0 : ℝ), Real.exp (-t * x ^ 2) * x ^ (2 * m) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x ^ 2) * x ^ (2 * m) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi (0 : ℝ) (fun x => Real.exp (-t * x ^ 2) * x ^ (2 * m)),
      neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [neg_sq, pow_mul (-x), neg_sq, ← pow_mul]
  have hsplit : ∫ x : ℝ, Real.exp (-t * x ^ 2) * x ^ (2 * m) =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x ^ 2) * x ^ (2 * m) := by
    rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi, hiic, ← two_mul]
  have hgam : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x ^ 2) * x ^ (2 * m) =
      t ^ (-(((2 * m : ℝ) + 1) / 2)) * (1 / 2) * Real.Gamma (((2 * m : ℝ) + 1) / 2) := by
    rw [show -(((2 * m : ℝ) + 1) / 2) = -((2 * m : ℝ) + 1) / 2 by ring]
    convert integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith : (-1 : ℝ) < (2 * m : ℝ)) ht
      using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_comm (Real.exp _)]
    congr 1
    · rw [← Real.rpow_natCast x (2 * m)]
      push_cast
      rfl
    · rw [Real.rpow_two]
  have hfac : (((2 * m - 1 : ℕ)‼ : ℝ) * (2 ^ m * (m.factorial : ℝ))) =
      ((2 * m).factorial : ℝ) := by
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (2 * (k + 1)).factorial = (2 * k + 2)‼ * (2 * k + 1)‼ := by
        simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] using
          Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      have h2 : (2 * k + 2)‼ = 2 ^ (k + 1) * (k + 1).factorial := by
        simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using
          Nat.doubleFactorial_two_mul (k + 1)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h1, h2]
      push_cast
      ring
  have hgamma_val : Real.Gamma (((2 * m : ℝ) + 1) / 2) =
      ((2 * m - 1 : ℕ)‼ : ℝ) * √Real.pi / (2 : ℝ) ^ m := by
    rw [show ((2 * m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by ring]
    exact Real.Gamma_nat_add_half m
  have htrpow : t ^ (-(((2 * m : ℝ) + 1) / 2)) = t ^ (-(1 / 2 : ℝ)) * (t ^ m)⁻¹ := by
    rw [show -(((2 * m : ℝ) + 1) / 2) = -(1 / 2 : ℝ) + (-(m : ℝ)) by ring, Real.rpow_add ht]
    simp_rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  have hsqrt : (Real.pi / t) ^ ((1 : ℝ) / 2) = √Real.pi * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow Real.pi_pos.le ht.le, ← Real.sqrt_eq_rpow, Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hsplit, hgam, hgamma_val, htrpow]
  have hmne : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have htne : t ^ m ≠ 0 := by positivity
  calc
    2 * (t ^ (-(1 / 2 : ℝ)) * (t ^ m)⁻¹ * (1 / 2) *
        (((2 * m - 1 : ℕ)‼ : ℝ) * √Real.pi / (2 : ℝ) ^ m))
      = (√Real.pi * t ^ (-(1 / 2 : ℝ))) * (((2 * m - 1 : ℕ)‼ : ℝ) *
          (2 ^ m * (m.factorial : ℝ))) / ((m.factorial : ℝ) * (4 * t) ^ m) := by
        rw [mul_pow, show (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
        field_simp
    _ = (Real.pi / t) ^ ((1 : ℝ) / 2) * ((2 * m).factorial : ℝ) /
        ((m.factorial : ℝ) * (4 * t) ^ m) := by rw [← hsqrt, hfac]

private lemma cexp_gaussian_re_eq {n : ℕ} (t : ℝ) (z ξ : EuclideanSpace ℝ (Fin n)) :
    (Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪z, ξ⟫_ℝ : ℂ))).re =
      Real.exp (-t * ‖ξ‖ ^ 2) * Real.cos ⟪z, ξ⟫_ℝ := by
  have hexp1 : Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
      ((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by norm_cast
  have hexp2 : Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) =
      ((Real.cos ⟪z, ξ⟫_ℝ : ℝ) : ℂ) + ((Real.sin ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.exp_add, hexp1, hexp2]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Integrability of `exp (-t * ‖ξ‖^2) * cos ⟪z, ξ⟫` on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_exp_neg_mul_norm_sq_mul_cos {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-t * ‖ξ‖ ^ 2) * Real.cos ⟪z, ξ⟫_ℝ) := by
  have hintc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin n)) (by simpa using ht : 0 < (t : ℂ).re) Complex.I z
  refine hintc.re.congr (ae_of_all _ fun ξ => cexp_gaussian_re_eq t z ξ)

/-- Exact Gaussian Fourier transform of `exp (-t * ‖ξ‖^2) * cos ⟪z, ξ⟫`. -/
theorem integral_exp_neg_mul_norm_sq_mul_cos {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), Real.exp (-t * ‖ξ‖ ^ 2) * Real.cos ⟪z, ξ⟫_ℝ =
      (Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hintc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin n)) (by simpa using ht : 0 < (t : ℂ).re) Complex.I z
  have hval := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin n)) (by simpa using ht : 0 < (t : ℂ).re) Complex.I z
  simp_rw [← cexp_gaussian_re_eq t z, ← RCLike.re_to_complex]
  rw [integral_re hintc, hval, finrank_euclideanSpace_fin, Complex.I_sq, RCLike.re_to_complex]
  have h1 : (Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) =
      (((Real.pi / t) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
  have h2 : Complex.exp (-1 * (‖z‖ : ℂ) ^ 2 / (4 * (t : ℂ))) =
      ((Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [neg_one_mul]
    norm_cast
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma inner_pow_gaussian_aux {n : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * m)) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n), Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * m) =
        (Real.pi / t) ^ ((n : ℝ) / 2) * ((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (4 * t) ^ m) * ‖z‖ ^ (2 * m) := by
  by_cases hz : z = 0
  · subst hz
    cases m with
    | zero =>
      simp only [inner_zero_left, mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one, norm_zero]
      refine ⟨?_, ?_⟩
      · have hint := integrable_exp_neg_mul_norm_sq_mul_cos ht (0 : EuclideanSpace ℝ (Fin n))
        simpa using hint
      · convert GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) ht
          using 2
        rw [finrank_euclideanSpace_fin]
    | succ k =>
      simp only [inner_zero_left, ne_eq, Nat.mul_eq_zero, OfNat.ofNat_ne_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, not_false_eq_true, zero_pow,
        mul_zero, norm_zero]
      exact ⟨integrable_zero _ _ _, by simp⟩
  · have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hz (Subsingleton.elim z 0)
    let i₀ : Fin n := ⟨0, hn⟩
    let u₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    let e₀ : EuclideanSpace ℝ (Fin n) := (‖z‖⁻¹) • z
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    let H := householderEquiv u₀ e₀
    let emb := H.toHomeomorph.measurableEmbedding
    let embLp := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    let f : Fin n → ℝ → ℝ := fun i y =>
      if i = i₀ then Real.exp (-t * y ^ 2) * y ^ (2 * m) else Real.exp (-t * y ^ 2)
    have hcomp : (fun x : Fin n → ℝ =>
        Real.exp (-t * ‖H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)‖ ^ 2) *
          ⟪z, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ ^ (2 * m)) =
        fun x : Fin n → ℝ => ‖z‖ ^ (2 * m) * ∏ i : Fin n, f i (x i) := by
      ext x
      have hH_norm : ‖H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
        rw [H.norm_map, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [MeasurableEquiv.toLp_apply, Real.norm_eq_abs, sq_abs]
      have hH_in : ⟪z, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ = ‖z‖ * x i₀ := by
        have hz_eq : z = ‖z‖ • e₀ := by
          simp [e₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]
        calc
          ⟪z, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ
            = ⟪‖z‖ • e₀, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ := by
              conv_lhs => rw [hz_eq]
          _ = ‖z‖ * ⟪e₀, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ :=
            real_inner_smul_left _ _ _
          _ = ‖z‖ * ⟪H u₀, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ := by
            rw [householderEquiv_apply_eq hu₀ he₀]
          _ = ‖z‖ * ⟪u₀, MeasurableEquiv.toLp 2 (Fin n → ℝ) x⟫_ℝ := by rw [H.inner_map_map]
          _ = ‖z‖ * x i₀ := by
            simp [u₀, EuclideanSpace.inner_single_left, MeasurableEquiv.toLp_apply]
      rw [hH_norm, hH_in, mul_pow, ← mul_assoc, Finset.mul_sum, Real.exp_sum]
      have hprod : (∏ i : Fin n, Real.exp (-t * x i ^ 2)) * x i₀ ^ (2 * m) =
          ∏ i : Fin n, f i (x i) := by
        conv_lhs =>
          lhs
          rw [← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-t * x i ^ 2))
            (Finset.mem_univ i₀)]
        conv_rhs =>
          rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (x i)) (Finset.mem_univ i₀)]
        have hi₀ : f i₀ (x i₀) = Real.exp (-t * x i₀ ^ 2) * x i₀ ^ (2 * m) := by
          simp [f]
        have herase : ∏ i ∈ Finset.univ.erase i₀, f i (x i) =
            ∏ i ∈ Finset.univ.erase i₀, Real.exp (-t * x i ^ 2) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [f, (Finset.mem_erase.mp hi).1]
        rw [hi₀, herase]
        ring
      rw [mul_right_comm _ (‖z‖ ^ (2 * m)), hprod]
      ring
    have hint_prod : Integrable (fun x : Fin n → ℝ => ‖z‖ ^ (2 * m) * ∏ i : Fin n, f i (x i)) := by
      rw [MeasureTheory.volume_pi]
      refine Integrable.const_mul (Integrable.fintype_prod fun i => ?_) _
      dsimp only [f]
      split_ifs
      · convert integrable_rpow_mul_exp_neg_mul_sq ht (by linarith : (-1 : ℝ) < (2 * m : ℕ))
          using 1
        ext y
        rw [Real.rpow_natCast, mul_comm]
      · exact integrable_exp_neg_mul_sq ht
    have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * m)) := by
      rw [← H.measurePreserving.integrable_comp_emb emb,
        ← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb embLp]
      change Integrable (fun x : Fin n → ℝ =>
        Real.exp (-t * ‖H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)‖ ^ 2) *
          ⟪z, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ ^ (2 * m))
      rw [hcomp]
      exact hint_prod
    refine ⟨hint, ?_⟩
    rw [← H.measurePreserving.integral_comp emb,
      ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp embLp]
    change ∫ x : Fin n → ℝ,
      Real.exp (-t * ‖H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)‖ ^ 2) *
        ⟪z, H (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)⟫_ℝ ^ (2 * m) = _
    rw [hcomp, integral_const_mul, integral_fintype_prod_volume_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, ∫ y : ℝ, f i y =
        ((Real.pi / t) ^ ((1 : ℝ) / 2)) ^ (n - 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase i₀,
          (∫ y : ℝ, f i y) = (Real.pi / t) ^ ((1 : ℝ) / 2) := by
        intro i hi
        simp only [f, (Finset.mem_erase.mp hi).1, ite_false, integral_gaussian, Real.sqrt_eq_rpow]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have hi₀_int : ∫ y : ℝ, f i₀ y =
        (Real.pi / t) ^ ((1 : ℝ) / 2) * ((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (4 * t) ^ m) := by
      simp only [f, ite_true]
      exact integral_real_exp_neg_mul_sq_mul_pow ht m
    rw [hrest, hi₀_int]
    have hpi_pow : (Real.pi / t) ^ ((1 : ℝ) / 2) * ((Real.pi / t) ^ ((1 : ℝ) / 2)) ^ (n - 1) =
        (Real.pi / t) ^ ((n : ℝ) / 2) := by
      rw [← pow_succ', Nat.sub_add_cancel hn, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_pos Real.pi_pos ht).le]
      congr 1
      ring
    calc
      ‖z‖ ^ (2 * m) * ((Real.pi / t) ^ ((1 : ℝ) / 2) * ((2 * m).factorial : ℝ) /
          ((m.factorial : ℝ) * (4 * t) ^ m) * ((Real.pi / t) ^ ((1 : ℝ) / 2)) ^ (n - 1))
        = ((Real.pi / t) ^ ((1 : ℝ) / 2) * ((Real.pi / t) ^ ((1 : ℝ) / 2)) ^ (n - 1)) *
            ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * (4 * t) ^ m) * ‖z‖ ^ (2 * m) := by
          ring
      _ = (Real.pi / t) ^ ((n : ℝ) / 2) * ((2 * m).factorial : ℝ) /
            ((m.factorial : ℝ) * (4 * t) ^ m) * ‖z‖ ^ (2 * m) := by rw [hpi_pow]

/-- Integrability of the Gaussian `exp (-t * ‖ξ‖^2)` weighted by `⟪z, ξ⟫^(2 * m)`. -/
theorem integrable_exp_neg_mul_norm_sq_mul_inner_pow {n : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * m)) :=
  (inner_pow_gaussian_aux m ht z).1

/-- Exact even directional moment `∫ exp (-t * ‖ξ‖^2) * ⟪z, ξ⟫^(2 * m)` via rotation. -/
theorem integral_exp_neg_mul_norm_sq_mul_inner_pow {n : ℕ} (m : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * m) =
      (Real.pi / t) ^ ((n : ℝ) / 2) * ((2 * m).factorial : ℝ) /
        ((m.factorial : ℝ) * (4 * t) ^ m) * ‖z‖ ^ (2 * m) :=
  (inner_pow_gaussian_aux m ht z).2

private lemma exp_neg_mul_norm_sq_mul_cosTaylorRem_eq {n : ℕ} (k : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ) =
      fun ξ => (-1 : ℝ) ^ (k + 1) * (Real.exp (-t * ‖ξ‖ ^ 2) * Real.cos ⟪z, ξ⟫_ℝ -
        ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) *
          (Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * j))) := by
  ext ξ
  rw [cosTaylorRem, mul_left_comm]
  congr 1
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Integrability of `exp (-t * ‖ξ‖^2) * cosTaylorRem k ⟪z, ξ⟫`. -/
theorem integrable_exp_neg_mul_norm_sq_mul_cosTaylorRem {n : ℕ} (k : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ) := by
  rw [exp_neg_mul_norm_sq_mul_cosTaylorRem_eq k t z]
  refine ((integrable_exp_neg_mul_norm_sq_mul_cos ht z).sub
    (integrable_finsetSum _ fun j _ =>
      (integrable_exp_neg_mul_norm_sq_mul_inner_pow j ht z).const_mul _)).const_mul _

/-- Exact Gaussian integral against `cosTaylorRem k ⟪z, ξ⟫`, giving `expTaylorRem`. -/
theorem integral_exp_neg_mul_norm_sq_mul_cosTaylorRem {n : ℕ} (k : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ =
      (Real.pi / t) ^ ((n : ℝ) / 2) * expTaylorRem k (‖z‖ ^ 2 / (4 * t)) := by
  have hsum_int : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) *
          (Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * j))) := fun j _ =>
    (integrable_exp_neg_mul_norm_sq_mul_inner_pow j ht z).const_mul _
  rw [exp_neg_mul_norm_sq_mul_cosTaylorRem_eq k t z, integral_const_mul,
    integral_sub (integrable_exp_neg_mul_norm_sq_mul_cos ht z) (integrable_finsetSum _ hsum_int),
    integral_finsetSum _ hsum_int, integral_exp_neg_mul_norm_sq_mul_cos ht z]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (∫ ξ : EuclideanSpace ℝ (Fin n), ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) *
          (Real.exp (-t * ‖ξ‖ ^ 2) * ⟪z, ξ⟫_ℝ ^ (2 * j))) =
        (Real.pi / t) ^ ((n : ℝ) / 2) * ((-(‖z‖ ^ 2 / (4 * t))) ^ j / (j.factorial : ℝ)) := by
    intro j _
    rw [integral_const_mul, integral_exp_neg_mul_norm_sq_mul_inner_pow j ht z]
    have hfac2 : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hpow_neg : (-(‖z‖ ^ 2 / (4 * t))) ^ j =
        (-1 : ℝ) ^ j * (‖z‖ ^ (2 * j) / (4 * t) ^ j) := by
      rw [show -(‖z‖ ^ 2 / (4 * t)) = (-1 : ℝ) * (‖z‖ ^ 2 / (4 * t)) by ring, mul_pow,
        div_pow, ← pow_mul]
    rw [hpow_neg]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, expTaylorRem_def, neg_div]
  ring

/-! ### Section 3: One-Dimensional Gamma and Schwinger–Mellin Identities -/

/-- Schwinger integral representation of `r ^ (-s)` for `0 < r` and `0 < s`. -/
theorem rpow_neg_eq_integral_exp {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r ^ (-s) = (Real.Gamma (s / 2))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t * r ^ 2) := by
  have hg : ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t * r ^ 2) =
      (1 / r ^ 2) ^ (s / 2) * Real.Gamma (s / 2) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hs) (sq_pos_of_pos hr)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring_nf
  have hrpow : (1 / r ^ 2) ^ (s / 2) = r ^ (-s) := by
    rw [one_div, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hgam : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hs)).ne'
  rw [hg, hrpow]
  field_simp

/-- Integrability on `(0, ∞)` of `u ^ (-(α / 2) - 1) * expTaylorRem k u` for `2k < α < 2k + 2`. -/
theorem integrableOn_rpow_neg_mul_expTaylorRem (k : ℕ) {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) :
    IntegrableOn (fun u : ℝ => u ^ (-(α / 2) - 1) * expTaylorRem k u) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  have hmeas : AEStronglyMeasurable (fun u : ℝ => u ^ (-(α / 2) - 1) * expTaylorRem k u) :=
    ((measurable_id'.pow_const _).mul (continuous_expTaylorRem k).measurable).aestronglyMeasurable
  constructor
  · have hpow_int :
        IntegrableOn (fun u : ℝ => ((k + 1).factorial : ℝ)⁻¹ * u ^ ((k : ℝ) - α / 2))
          (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul _
    refine Integrable.mono' hpow_int hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (expTaylorRem_nonneg k hu0.le))]
    calc
      u ^ (-(α / 2) - 1) * expTaylorRem k u
        ≤ u ^ (-(α / 2) - 1) * (u ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          gcongr
          exact expTaylorRem_le_of_small k hu0.le
      _ = ((k + 1).factorial : ℝ)⁻¹ * u ^ ((k : ℝ) - α / 2) := by
          rw [← Real.rpow_natCast u (k + 1), div_eq_mul_inv (u ^ ((k + 1 : ℕ) : ℝ))]
          have hmul : u ^ (-(α / 2) - 1) * (u ^ ((k + 1 : ℕ) : ℝ) *
                ((k + 1).factorial : ℝ)⁻¹) =
              ((k + 1).factorial : ℝ)⁻¹ * (u ^ (-(α / 2) - 1) * u ^ ((k + 1 : ℕ) : ℝ)) := by
            ring
          rw [hmul, rpow_mul_rpow_eq ((k : ℝ) - α / 2) hu0 (by push_cast; ring)]
  · have hpow_int : IntegrableOn (fun u : ℝ => 2 * ((k : ℝ) + 2) * u ^ ((k : ℝ) - α / 2 - 1))
        (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine Integrable.mono' hpow_int hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (expTaylorRem_nonneg k hu0.le))]
    have h1u : 1 + u ^ k ≤ 2 * u ^ k := by
      have h1le : 1 ≤ u ^ k := one_le_pow₀ hu1.le
      linarith
    calc
      u ^ (-(α / 2) - 1) * expTaylorRem k u
        ≤ u ^ (-(α / 2) - 1) * (((k : ℝ) + 2) * (1 + u ^ k)) := by
          gcongr
          exact expTaylorRem_le_of_large k hu0.le
      _ ≤ u ^ (-(α / 2) - 1) * (((k : ℝ) + 2) * (2 * u ^ k)) := by gcongr
      _ = 2 * ((k : ℝ) + 2) * u ^ ((k : ℝ) - α / 2 - 1) := by
          rw [← Real.rpow_natCast u k,
            show u ^ (-(α / 2) - 1) * (((k : ℝ) + 2) * (2 * u ^ (k : ℝ))) =
              2 * ((k : ℝ) + 2) * (u ^ (-(α / 2) - 1) * u ^ (k : ℝ)) by ring,
            rpow_mul_rpow_eq ((k : ℝ) - α / 2 - 1) hu0 (by ring)]

private lemma abs_gamma_neg_eq_inv_mul_abs_gamma_add_one {β : ℝ} (hβ : 0 < β) :
    |Real.Gamma (-β)| = β⁻¹ * |Real.Gamma (-(β - 1))| := by
  have h1 := Real.Gamma_add_one (by linarith : -β ≠ 0)
  rw [show -β + 1 = -(β - 1) by ring] at h1
  have h2 : |Real.Gamma (-(β - 1))| = β * |Real.Gamma (-β)| := by
    rw [h1, abs_mul, abs_neg, abs_of_pos hβ]
  rw [h2, inv_mul_cancel_left₀ hβ.ne']

private lemma tendsto_rpow_neg_mul_expTaylorRem_nhdsGT_zero (m : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hm1 : β < (m : ℝ) + 1) :
    Tendsto (fun x : ℝ => (-β)⁻¹ * x ^ (-β) * expTaylorRem m x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Tendsto (fun x : ℝ => β⁻¹ * ((m + 1).factorial : ℝ)⁻¹ * x ^ ((m : ℝ) + 1 - β))
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x ^ ((m : ℝ) + 1 - β)) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ ((m : ℝ) + 1 - β))) :=
      ((continuousAt_rpow_const _ _ (Or.inr (by linarith))).tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (by linarith)] at ht
    simpa using ht.const_mul (β⁻¹ * ((m + 1).factorial : ℝ)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_neg, abs_of_pos hβ0,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_of_nonneg (expTaylorRem_nonneg m hx0.le)]
  calc
    β⁻¹ * x ^ (-β) * expTaylorRem m x
      ≤ β⁻¹ * x ^ (-β) * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        gcongr
        exact expTaylorRem_le_of_small m hx0.le
    _ = β⁻¹ * ((m + 1).factorial : ℝ)⁻¹ * x ^ ((m : ℝ) + 1 - β) := by
        rw [← Real.rpow_natCast x (m + 1),
          show β⁻¹ * x ^ (-β) * (x ^ ((m + 1 : ℕ) : ℝ) / ((m + 1).factorial : ℝ)) =
            β⁻¹ * ((m + 1).factorial : ℝ)⁻¹ * (x ^ (-β) * x ^ ((m + 1 : ℕ) : ℝ)) by ring,
          rpow_mul_rpow_eq ((m : ℝ) + 1 - β) hx0 (by push_cast; ring)]

private lemma tendsto_rpow_neg_mul_expTaylorRem_atTop (m : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hm : (m : ℝ) < β) :
    Tendsto (fun x : ℝ => (-β)⁻¹ * x ^ (-β) * expTaylorRem m x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Tendsto (fun x : ℝ => β⁻¹ * (2 * ((m : ℝ) + 2)) * x ^ (-((β : ℝ) - m)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < β - (m : ℝ))).const_mul
      (β⁻¹ * (2 * ((m : ℝ) + 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_neg, abs_of_pos hβ0,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_of_nonneg (expTaylorRem_nonneg m hx0.le)]
  have h1x : 1 + x ^ m ≤ 2 * x ^ m := by
    have h1le : 1 ≤ x ^ m := one_le_pow₀ hx1.le
    linarith
  calc
    β⁻¹ * x ^ (-β) * expTaylorRem m x
      ≤ β⁻¹ * x ^ (-β) * (((m : ℝ) + 2) * (1 + x ^ m)) := by
        gcongr
        exact expTaylorRem_le_of_large m hx0.le
    _ ≤ β⁻¹ * x ^ (-β) * (((m : ℝ) + 2) * (2 * x ^ m)) := by gcongr
    _ = β⁻¹ * (2 * ((m : ℝ) + 2)) * x ^ (-((β : ℝ) - m)) := by
        rw [← Real.rpow_natCast x m,
          show β⁻¹ * x ^ (-β) * (((m : ℝ) + 2) * (2 * x ^ (m : ℝ))) =
            β⁻¹ * (2 * ((m : ℝ) + 2)) * (x ^ (-β) * x ^ (m : ℝ)) by ring,
          rpow_mul_rpow_eq (-((β : ℝ) - m)) hx0 (by ring)]

private lemma integral_rpow_neg_mul_expTaylorRem_step (m : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hm : (m : ℝ) < β) (hm1 : β < (m : ℝ) + 1)
    {v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt (expTaylorRem m) (v' x) x)
    (hv'int : IntegrableOn (fun x : ℝ => (-β)⁻¹ * x ^ (-β) * v' x) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (-β - 1) * expTaylorRem m x =
      β⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (-β) * v' x := by
  let uFn : ℝ → ℝ := fun x => (-β)⁻¹ * x ^ (-β)
  let u'Fn : ℝ → ℝ := fun x => x ^ (-β - 1)
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt uFn (u'Fn x) x := by
    intro x hx
    have hd := (hasDerivAt_rpow_const (p := -β) (Or.inl (Set.mem_Ioi.mp hx).ne')).const_mul
      ((-β)⁻¹)
    convert hd using 1
    have hinv : (-β)⁻¹ * (-β) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hβ0.ne')
    rw [← mul_assoc, hinv, one_mul]
  have hu'v : IntegrableOn (u'Fn * expTaylorRem m) (Set.Ioi 0) := by
    have hi := integrableOn_rpow_neg_mul_expTaylorRem m (α := 2 * β) (by linarith) (by linarith)
    refine hi.congr (ae_of_all _ fun x => ?_)
    simp only [u'Fn, Pi.mul_apply]
    ring_nf
  have hzero : Tendsto (uFn * expTaylorRem m) (𝓝[>] 0) (𝓝 0) := by
    simpa [uFn, Pi.mul_def] using tendsto_rpow_neg_mul_expTaylorRem_nhdsGT_zero m hβ0 hm1
  have htop : Tendsto (uFn * expTaylorRem m) atTop (𝓝 0) := by
    simpa [uFn, Pi.mul_def] using tendsto_rpow_neg_mul_expTaylorRem_atTop m hβ0 hm
  have hv'int' : IntegrableOn (uFn * v') (Set.Ioi 0) := by
    simpa [uFn, Pi.mul_def] using hv'int
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu (fun x _ => hv x) hv'int' hu'v hzero htop
  have hL : ∫ x in Set.Ioi (0 : ℝ), uFn x * v' x =
      (-β)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (-β) * v' x := by
    simp only [uFn, mul_assoc]
    exact integral_const_mul (-β)⁻¹ _
  rw [hL, sub_self, zero_sub, inv_neg, neg_mul] at hibp
  have hR : ∫ x in Set.Ioi (0 : ℝ), u'Fn x * expTaylorRem m x =
      β⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (-β) * v' x := by
    linarith [hibp]
  simpa [u'Fn] using hR

/-- Mellin-remainder identity giving `|Γ(-α/2)|` for `2k < α < 2k + 2`. -/
theorem integral_rpow_neg_mul_expTaylorRem (k : ℕ) {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (-(α / 2) - 1) * expTaylorRem k u =
      |Real.Gamma (-(α / 2))| := by
  induction k generalizing α with
  | zero =>
    push_cast at hk hk'
    have hα0 : 0 < α := by linarith
    have hα2 : α < 2 := by linarith
    have hβ0 : 0 < α / 2 := half_pos hα0
    have hβ1 : α / 2 < 1 := by linarith
    have hv'int : IntegrableOn (fun x : ℝ => (-(α / 2))⁻¹ * x ^ (-(α / 2)) * Real.exp (-x))
        (Set.Ioi 0) := by
      have hg : IntegrableOn (fun x : ℝ => (-(α / 2))⁻¹ * (Real.exp (-x) * x ^ ((1 - α / 2) - 1)))
          (Set.Ioi 0) :=
        (Real.GammaIntegral_convergent (by linarith : 0 < 1 - α / 2)).const_mul _
      refine hg.congr (ae_of_all _ fun x => ?_)
      ring_nf
    have hstep := integral_rpow_neg_mul_expTaylorRem_step 0 hβ0 (by simpa using hβ0)
      (by simpa using hβ1) hasDerivAt_expTaylorRem_zero hv'int
    have hgam : ∫ x in Set.Ioi (0 : ℝ), x ^ (-(α / 2)) * Real.exp (-x) =
        Real.Gamma (1 - α / 2) := by
      rw [Real.Gamma_eq_integral (by linarith : 0 < 1 - α / 2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring_nf
    rw [hstep, hgam, abs_gamma_neg_eq_inv_mul_abs_gamma_add_one hβ0,
      show -(α / 2 - 1) = 1 - α / 2 by ring,
      abs_of_pos (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α / 2))]
  | succ k ih =>
    push_cast at hk hk'
    have hβ0 : 0 < α / 2 := by linarith
    have hkβ : (k : ℝ) + 1 < α / 2 := by linarith
    have hkβ1 : α / 2 < (k : ℝ) + 2 := by linarith
    have hv'int : IntegrableOn
        (fun x : ℝ => (-(α / 2))⁻¹ * x ^ (-(α / 2)) * expTaylorRem k x) (Set.Ioi 0) := by
      have hint := (integrableOn_rpow_neg_mul_expTaylorRem k (α := α - 2) (by linarith)
        (by linarith)).const_mul (-(α / 2))⁻¹
      refine hint.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [show -((α - 2) / 2) - 1 = -(α / 2) by ring, ← mul_assoc]
    have hstep := integral_rpow_neg_mul_expTaylorRem_step (k + 1) hβ0 (by push_cast; exact hkβ)
      (by push_cast; linarith) (hasDerivAt_expTaylorRem_succ k) hv'int
    have hrec : ∫ x in Set.Ioi (0 : ℝ), x ^ (-(α / 2)) * expTaylorRem k x =
        |Real.Gamma (-(α / 2 - 1))| := by
      convert ih (α := α - 2) (by linarith) (by linarith) using 2 with x
      · rw [show -((α - 2) / 2) - 1 = -(α / 2) by ring]
      · congr 2
        ring
    rw [hstep, hrec, abs_gamma_neg_eq_inv_mul_abs_gamma_add_one hβ0]

/-! ### Section 4: Positive and Higher-Order Fourier Kernel Representation -/

private lemma integral_rpow_sub_one_mul_expTaylorRem_div {k : ℕ} {α c : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (α / 2 - 1) * expTaylorRem k (c / t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ (α / 2 - 1) * expTaylorRem k (c / t) =
        c ^ (α / 2) * |Real.Gamma (-(α / 2))| := by
  let h : ℝ → ℝ := fun v => v ^ (-(α / 2) - 1) * expTaylorRem k v
  let g : ℝ → ℝ := fun u => h (c * u)
  have hh_int : IntegrableOn h (Set.Ioi 0) := integrableOn_rpow_neg_mul_expTaylorRem k hk hk'
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff h 0 hc, mul_zero]
    exact hh_int
  have hcomp_int : IntegrableOn (fun t : ℝ => t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)))
      (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff' g (p := -1) (by norm_num)).mpr hg_int
  have heq : Set.EqOn (fun t : ℝ => t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)))
      (fun t : ℝ => c ^ (-(α / 2) - 1) * (t ^ (α / 2 - 1) * expTaylorRem k (c / t)))
      (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hcdiv : c * t ^ (-1 : ℝ) = c / t := by rw [Real.rpow_neg_one, div_eq_mul_inv]
    simp only [g, h, hcdiv]
    rw [Real.div_rpow hc.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    have hmul : t ^ ((-1 : ℝ) - 1) * (c ^ (-(α / 2) - 1) * t ^ (-(-(α / 2) - 1)) *
          expTaylorRem k (c / t)) =
        c ^ (-(α / 2) - 1) * ((t ^ ((-1 : ℝ) - 1) * t ^ (-(-(α / 2) - 1))) *
          expTaylorRem k (c / t)) := by
      ring
    rw [hmul, rpow_mul_rpow_eq (α / 2 - 1) ht0 (by ring)]
  have hres_int : IntegrableOn (fun t : ℝ => t ^ (α / 2 - 1) * expTaylorRem k (c / t))
      (Set.Ioi 0) := by
    have h1 := (hcomp_int.congr (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => heq ht)).const_mul (c ^ (α / 2 + 1))
    refine h1.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hc]
    simp
  have hcomp_eq : ∫ t in Set.Ioi (0 : ℝ), t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    convert integral_comp_rpow_Ioi g (p := -1) (by norm_num) using 3 with t
    simp
  have hg_eq : ∫ u in Set.Ioi (0 : ℝ), g u = c⁻¹ * ∫ v in Set.Ioi (0 : ℝ), h v := by
    simpa [g, mul_zero] using integral_comp_mul_left_Ioi h 0 hc
  have hleft : ∫ t in Set.Ioi (0 : ℝ), t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)) =
      c ^ (-(α / 2) - 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (α / 2 - 1) * expTaylorRem k (c / t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  refine ⟨hres_int, ?_⟩
  rw [hleft, hg_eq, integral_rpow_neg_mul_expTaylorRem k hk hk'] at hcomp_eq
  have hmul := congrArg (fun y => c ^ (α / 2 + 1) * y) hcomp_eq
  have hpow1 : c ^ (α / 2 + 1) * c ^ (-(α / 2) - 1) = 1 := by
    rw [← Real.rpow_add hc]
    simp
  have hpow2 : c ^ (α / 2 + 1) * c⁻¹ = c ^ (α / 2) := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]
    ring_nf
  calc
    ∫ t in Set.Ioi (0 : ℝ), t ^ (α / 2 - 1) * expTaylorRem k (c / t)
      = c ^ (α / 2 + 1) * (c ^ (-(α / 2) - 1) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (α / 2 - 1) * expTaylorRem k (c / t)) := by
        rw [← mul_assoc, hpow1, one_mul]
    _ = c ^ (α / 2 + 1) * (c⁻¹ * |Real.Gamma (-(α / 2))|) := hmul
    _ = c ^ (α / 2) * |Real.Gamma (-(α / 2))| := by rw [← mul_assoc, hpow2]

/-- Extended `lintegral` evaluation of `cosTaylorRem k ⟪z, ξ⟫ / ‖ξ‖ ^ (n + α)`. -/
theorem lintegral_cosTaylorRem_div_norm_rpow {n : ℕ} (k : ℕ) {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) (z : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α)) =
      ENNReal.ofReal ((Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-(α / 2))| /
        ((2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2))) * ‖z‖ ^ α) := by
  have hα0 : 0 < α := by linarith
  by_cases hz : z = 0
  · subst hz
    simp only [inner_zero_left, cosTaylorRem_at_zero, zero_div, ENNReal.ofReal_zero,
      lintegral_zero, norm_zero, Real.zero_rpow hα0.ne', mul_zero]
  have hp : 0 < (n : ℝ) + α := by positivity
  let p : ℝ := (n : ℝ) + α
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun ξ t =>
    ENNReal.ofReal (t ^ (p / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ)
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ p) =
        ENNReal.ofReal ((Real.Gamma (p / 2))⁻¹) * ∫⁻ t in Set.Ioi (0 : ℝ), F ξ t := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp only [F, inner_zero_right, cosTaylorRem_at_zero, zero_div, mul_zero, ENNReal.ofReal_zero,
        lintegral_zero]
    · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hint_t : IntegrableOn (fun t : ℝ => t ^ (p / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2))
          (Set.Ioi 0) := by
        have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p / 2 - 1)
          zero_lt_one (sq_pos_of_pos hnorm)
        refine hi.congr (ae_of_all _ fun t => ?_)
        dsimp only
        rw [Real.rpow_one]
        ring_nf
      have hlin : ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ),
          t ^ (p / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2)) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2)) :=
        ofReal_integral_eq_lintegral_ofReal hint_t (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t ht => mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
            (Real.exp_pos _).le)
      have hdiv : cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ p =
          (Real.Gamma (p / 2))⁻¹ * (cosTaylorRem k ⟪z, ξ⟫_ℝ *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (p / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hnorm.le, rpow_neg_eq_integral_exp hnorm hp]
        ring
      have hcos_nn : 0 ≤ cosTaylorRem k ⟪z, ξ⟫_ℝ := cosTaylorRem_nonneg k _
      have hgam_nn : 0 ≤ (Real.Gamma (p / 2))⁻¹ :=
        inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hp)).le
      rw [hdiv, ENNReal.ofReal_mul hgam_nn, ENNReal.ofReal_mul hcos_nn, hlin]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← ENNReal.ofReal_mul hcos_nn, mul_comm (cosTaylorRem k ⟪z, ξ⟫_ℝ)]
  have haemeas : AEMeasurable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Set.Ioi 0))) := by
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((measurable_snd.pow_const _).mul (Continuous.measurable (by fun_prop))).mul ?_
    exact ((continuous_cosTaylorRem k).comp (continuous_const.inner continuous_fst)).measurable
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n), F ξ t = ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) *
        (t ^ (α / 2 - 1) * expTaylorRem k (‖z‖ ^ 2 / (4 * t)))) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hpow_nn : 0 ≤ t ^ (p / 2 - 1) := Real.rpow_nonneg ht0.le _
    have hlin_ξ : ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ) =
        ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ) :=
      ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sq_mul_cosTaylorRem k ht0 z)
        (ae_of_all _ fun ξ => mul_nonneg (Real.exp_pos _).le (cosTaylorRem_nonneg k _))
    have hrewrite : (fun ξ : EuclideanSpace ℝ (Fin n) => F ξ t) = fun ξ =>
        ENNReal.ofReal (t ^ (p / 2 - 1)) *
          ENNReal.ofReal (Real.exp (-t * ‖ξ‖ ^ 2) * cosTaylorRem k ⟪z, ξ⟫_ℝ) := by
      ext ξ
      simp only [F, ← ENNReal.ofReal_mul hpow_nn, mul_assoc]
    rw [hrewrite, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hlin_ξ,
      integral_exp_neg_mul_norm_sq_mul_cosTaylorRem k ht0 z, ← ENNReal.ofReal_mul hpow_nn]
    congr 1
    have hpi : (Real.pi / t) ^ ((n : ℝ) / 2) =
        Real.pi ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by
      rw [Real.div_rpow Real.pi_pos.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    rw [hpi]
    calc
      t ^ (p / 2 - 1) * (Real.pi ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) *
          expTaylorRem k (‖z‖ ^ 2 / (4 * t)))
        = Real.pi ^ ((n : ℝ) / 2) * ((t ^ (p / 2 - 1) * t ^ (-((n : ℝ) / 2))) *
            expTaylorRem k (‖z‖ ^ 2 / (4 * t))) := by ring
      _ = Real.pi ^ ((n : ℝ) / 2) * (t ^ (α / 2 - 1) * expTaylorRem k (‖z‖ ^ 2 / (4 * t))) := by
        rw [rpow_mul_rpow_eq (α / 2 - 1) ht0 (by simp only [p]; ring)]
  let c : ℝ := ‖z‖ ^ 2 / 4
  have hc : 0 < c := by positivity
  obtain ⟨houter_int, houter_val⟩ := integral_rpow_sub_one_mul_expTaylorRem_div hk hk' hc
  have houter_lin : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (α / 2 - 1) * expTaylorRem k (c / t)) =
      ENNReal.ofReal (c ^ (α / 2) * |Real.Gamma (-(α / 2))|) := by
    rw [← houter_val]
    refine (ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)).symm
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (expTaylorRem_nonneg k (div_nonneg hc.le ht0.le))
  have hc_pow : c ^ (α / 2) = ‖z‖ ^ α / (2 : ℝ) ^ α := by
    have hceq : c = (‖z‖ / 2) ^ 2 := by simp only [c]; ring
    rw [hceq, ← Real.rpow_natCast (‖z‖ / 2) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring,
      Real.div_rpow (norm_nonneg z) zero_le_two]
  have hpi_nn : 0 ≤ Real.pi ^ ((n : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le _
  have hgam_nn : 0 ≤ (Real.Gamma (p / 2))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hp)).le
  calc
    ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ p)
      = ENNReal.ofReal ((Real.Gamma (p / 2))⁻¹) *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ∫⁻ t in Set.Ioi (0 : ℝ), F ξ t := by
        rw [lintegral_congr hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((Real.Gamma (p / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) *
            (t ^ (α / 2 - 1) * expTaylorRem k (c / t))) := by
        rw [lintegral_lintegral_swap haemeas]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simpa [c, div_div, mul_comm 4 t] using hinner_t t ht
    _ = ENNReal.ofReal ((Real.Gamma (p / 2))⁻¹) *
          (ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) *
            ENNReal.ofReal (c ^ (α / 2) * |Real.Gamma (-(α / 2))|)) := by
        congr 1
        simp_rw [ENNReal.ofReal_mul hpi_nn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, houter_lin]
    _ = ENNReal.ofReal ((Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-(α / 2))| /
          ((2 : ℝ) ^ α * Real.Gamma (p / 2))) * ‖z‖ ^ α) := by
        rw [← ENNReal.ofReal_mul hpi_nn, ← ENNReal.ofReal_mul hgam_nn, hc_pow]
        congr 1
        ring

/-- Bochner integrability of `cosTaylorRem k ⟪z, ξ⟫ / ‖ξ‖ ^ (n + α)` for `2k < α < 2k + 2`. -/
theorem integrable_cosTaylorRem_div_norm_rpow {n : ℕ} (k : ℕ) {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α)) := by
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α)) :=
    (((continuous_cosTaylorRem k).comp (continuous_const.inner continuous_id)).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hnorm_eq : (fun ξ : EuclideanSpace ℝ (Fin n) =>
      ‖cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α)‖ₑ) = fun ξ =>
      ENNReal.ofReal (cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α)) := by
    ext ξ
    have hnn : 0 ≤ cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α) :=
      div_nonneg (cosTaylorRem_nonneg k _) (Real.rpow_nonneg (norm_nonneg ξ) _)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  rw [HasFiniteIntegral, hnorm_eq, lintegral_cosTaylorRem_div_norm_rpow k hk hk' z]
  exact ENNReal.ofReal_lt_top

/-- Fourier representation of `‖z‖ ^ α` via `cosTaylorRem k ⟪z, ξ⟫ / ‖ξ‖ ^ (n + α)`. -/
theorem integral_cosTaylorRem_div_norm_rpow {n : ℕ} (k : ℕ) {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α) =
      (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-(α / 2))| /
        ((2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2))) * ‖z‖ ^ α := by
  have hint := integrable_cosTaylorRem_div_norm_rpow k hk hk' z
  have hnn : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))]
      fun ξ => cosTaylorRem k ⟪z, ξ⟫_ℝ / ‖ξ‖ ^ ((n : ℝ) + α) :=
    ae_of_all _ fun ξ => div_nonneg (cosTaylorRem_nonneg k _) (Real.rpow_nonneg (norm_nonneg ξ) _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    lintegral_cosTaylorRem_div_norm_rpow k hk hk' z, ENNReal.toReal_ofReal]
  have hα0 : 0 < α := by linarith
  have hgam : 0 ≤ Real.Gamma (((n : ℝ) + α) / 2) := (Real.Gamma_pos_of_pos (by positivity)).le
  positivity

/-- Specialization of the Fourier representation of `‖z‖ ^ α` to `0 < α < 2`. -/
theorem integral_one_sub_cos_div_norm_rpow {n : ℕ} {α : ℝ}
    (h0 : 0 < α) (h2 : α < 2) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        (1 - Real.cos ⟪z, ξ⟫_ℝ) / ‖ξ‖ ^ ((n : ℝ) + α) =
      (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (1 - α / 2) /
        (α * (2 : ℝ) ^ (α - 1) * Real.Gamma (((n : ℝ) + α) / 2))) * ‖z‖ ^ α := by
  have h := integral_cosTaylorRem_div_norm_rpow 0 (by simpa using h0) (by simpa using h2) z
  simp only [cosTaylorRem_zero] at h
  rw [h]
  have hgam : |Real.Gamma (-(α / 2))| = (α / 2)⁻¹ * Real.Gamma (1 - α / 2) := by
    rw [abs_gamma_neg_eq_inv_mul_abs_gamma_add_one (half_pos h0),
      show -(α / 2 - 1) = 1 - α / 2 by ring,
      abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
  have hpow2 : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have hαne : α ≠ 0 := h0.ne'
  have h2ne : (2 : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hgamne : Real.Gamma (((n : ℝ) + α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hgam, hpow2]
  field_simp

/-! ### Section 5: Negative-Power Gaussian Schwinger Kernel Identity -/

/-- Gaussian Fourier inversion expressing `exp (-t * ‖x‖^2)` as a cosine integral. -/
theorem integral_exp_neg_mul_norm_sq_eq_fourier {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-t * ‖x‖ ^ 2) = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      ∫ ξ : EuclideanSpace ℝ (Fin n), Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * Real.cos ⟪x, ξ⟫_ℝ := by
  have hcos := integral_exp_neg_mul_norm_sq_mul_cos (n := n) (t := (4 * t)⁻¹) (by positivity) x
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-(4 * t)⁻¹ * ‖ξ‖ ^ 2) * Real.cos ⟪x, ξ⟫_ℝ) =
      fun ξ => Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * Real.cos ⟪x, ξ⟫_ℝ := by
    ext ξ
    ring_nf
  rw [heq] at hcos
  have hpi : (Real.pi / (4 * t)⁻¹) ^ ((n : ℝ) / 2) = (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by
    rw [div_inv_eq_mul]
    congr 1
    ring
  have hexp : Real.exp (-‖x‖ ^ 2 / (4 * (4 * t)⁻¹)) = Real.exp (-t * ‖x‖ ^ 2) := by
    congr 1
    field_simp
  rw [hpi, hexp] at hcos
  rw [hcos, ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t)]
  have hzero : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [hzero, Real.rpow_zero, one_mul]

/-- Schwinger integral representation of `‖x‖ ^ (-β)` for nonzero `x` and `0 < β`. -/
theorem norm_rpow_neg_eq_integral_exp {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖x‖ ^ (-β) = (Real.Gamma (β / 2))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) :=
  rpow_neg_eq_integral_exp (norm_pos_iff.mpr hx) hβ

private lemma schwinger_neg_weight_aux {n : ℕ} {β : ℝ} (hβn : β < n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / (4 * t))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)) =
        (Real.Gamma (((n : ℝ) - β) / 2) / (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ β)) *
          ‖ξ‖ ^ (-((n : ℝ) - β)) := by
  let a : ℝ := ((n : ℝ) - β) / 2
  let c : ℝ := ‖ξ‖ ^ 2 / 4
  have ha : 0 < a := by simp only [a]; linarith
  have hc : 0 < c := by simp only [c]; positivity [norm_pos_iff.mpr hξ]
  let g : ℝ → ℝ := fun u => u ^ (a - 1) * Real.exp (-(c * u))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    simpa [g] using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1)
      zero_lt_one hc
  have hcomp_int : IntegrableOn (fun t : ℝ => t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)))
      (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff' g (p := -1) (by norm_num)).mpr hg_int
  have heq : Set.EqOn (fun t : ℝ => (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        (t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ))))
      (fun t : ℝ => t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / (4 * t)))
      (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    simp only [g, Real.rpow_neg_one]
    have ht_split : (4 * Real.pi * t) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) :=
      Real.mul_rpow (by positivity) ht0.le
    have hexp_eq : -(c * t⁻¹) = -‖ξ‖ ^ 2 / (4 * t) := by simp only [c]; ring
    rw [ht_split, hexp_eq, ← Real.rpow_neg_one t, ← Real.rpow_mul ht0.le,
      show (4 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ ((-1 : ℝ) - 1) * (t ^ (-1 * (a - 1)) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)))) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ ((-1 : ℝ) - 1) * t ^ (-1 * (a - 1))) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)) by ring,
      rpow_mul_rpow_eq ((β / 2 - 1) + (-(n : ℝ) / 2)) ht0 (by simp only [a]; ring),
      Real.rpow_add ht0]
    ring
  have hres_int : IntegrableOn (fun t : ℝ => t ^ (β / 2 - 1) *
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * t))) (Set.Ioi 0) :=
    (hcomp_int.const_mul _).congr (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => heq ht)
  have hcomp_val : ∫ t in Set.Ioi (0 : ℝ), t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    convert integral_comp_rpow_Ioi g (p := -1) (by norm_num) using 3 with t
    simp
  have hg_val : ∫ u in Set.Ioi (0 : ℝ), g u = (1 / c) ^ a * Real.Gamma a :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc
  refine ⟨hres_int, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hcomp_val, hg_val]
  have hc_pow : (1 / c) ^ a = (4 : ℝ) ^ (((n : ℝ) - β) / 2) * ‖ξ‖ ^ (-((n : ℝ) - β)) := by
    have h1c : 1 / c = 4 / ‖ξ‖ ^ 2 := by simp only [c]; ring
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [h1c, Real.div_rpow zero_le_four (sq_nonneg ‖ξ‖), ← Real.rpow_natCast ‖ξ‖ 2,
      ← Real.rpow_mul hnorm.le, div_eq_mul_inv, ← Real.rpow_neg hnorm.le]
    congr 2
    simp only [a]
    ring
  have h4pi : (4 * Real.pi) ^ (-(n : ℝ) / 2) =
      (4 : ℝ) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2) :=
    Real.mul_rpow zero_le_four Real.pi_pos.le
  have h4pow : (4 : ℝ) ^ (-(n : ℝ) / 2) * (4 : ℝ) ^ (((n : ℝ) - β) / 2) =
      ((2 : ℝ) ^ β)⁻¹ := by
    rw [← Real.rpow_add zero_lt_four, show -(n : ℝ) / 2 + ((n : ℝ) - β) / 2 = -(β / 2) by ring,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul zero_le_two, show ((2 : ℕ) : ℝ) * -(β / 2) = -β by norm_num; ring,
      Real.rpow_neg zero_le_two]
  have hpinv : Real.pi ^ (-(n : ℝ) / 2) = (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le]
    congr 1
    ring
  rw [hc_pow, h4pi, hpinv]
  calc
    ((4 : ℝ) ^ (-(n : ℝ) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹) *
        ((4 : ℝ) ^ (((n : ℝ) - β) / 2) * ‖ξ‖ ^ (-((n : ℝ) - β)) * Real.Gamma a)
      = ((4 : ℝ) ^ (-(n : ℝ) / 2) * (4 : ℝ) ^ (((n : ℝ) - β) / 2)) *
          (Real.pi ^ ((n : ℝ) / 2))⁻¹ * Real.Gamma a * ‖ξ‖ ^ (-((n : ℝ) - β)) := by ring
    _ = (Real.Gamma (((n : ℝ) - β) / 2) / (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ β)) *
          ‖ξ‖ ^ (-((n : ℝ) - β)) := by
        rw [h4pow]
        simp only [a]
        ring

/-- Integrability on `(0, ∞)` of the negative-power Schwinger heat-kernel weight for `β < n`. -/
theorem integrableOn_schwinger_neg_weight {n : ℕ} {β : ℝ}
    (hβn : β < n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖ξ‖ ^ 2 / (4 * t))) (Set.Ioi 0) :=
  (schwinger_neg_weight_aux hβn hξ).1

/-- Exact `t`-integral of the Schwinger heat-kernel weight yielding `‖ξ‖ ^ (-(n - β))`. -/
theorem integral_schwinger_neg_weight {n : ℕ} {β : ℝ}
    (hβn : β < n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / (4 * t)) =
      (Real.Gamma (((n : ℝ) - β) / 2) / (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ β)) *
        ‖ξ‖ ^ (-((n : ℝ) - β)) :=
  (schwinger_neg_weight_aux hβn hξ).2

end Papers.arxiv_2507_11387
