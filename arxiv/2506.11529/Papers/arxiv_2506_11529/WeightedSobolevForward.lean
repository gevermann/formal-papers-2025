module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.Defs

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Sobolev Space $L_2^r$ and Forward Embedding into $W_2^r$

Defines the weighted Sobolev space $L_2^r$ (`MemWeightedSobolevL2`), its norm
`weightedSobolevL2Norm`, and proves the forward direction of Remark `\ref{Tom}`: every
function in $L_2^r$ ($r \ge 1$) belongs to the weighted Wiener space $W_2^r$, together with
orthonormal associated Legendre polynomial helpers and weighted integration by parts.

## Main declarations

* `Papers.arxiv_2506_11529.weightedSobolevWeight`: Jacobi weight $(1 - t)^j (1 + t)^j$.
* `Papers.arxiv_2506_11529.MemWeightedSobolevL2`: weighted Sobolev space $L_2^r$ (`\ref{Tom}`).
* `Papers.arxiv_2506_11529.weightedSobolevL2Norm`: norm $\Vert f \Vert_{L_2^r}$.
* `Papers.arxiv_2506_11529.ibp_weighted_legendre`: iterated weighted integration by parts
  for Legendre coefficients.
* `Papers.arxiv_2506_11529.memWeightedWiener_two_of_memWeightedSobolevL2`: forward
  inclusion $L_2^r \subseteq W_2^r$ (`\ref{Tom}`).

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 1 (lines 160–179, Remark
  `\label{Tom}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Polynomial Real Topology ENNReal

namespace Papers.arxiv_2506_11529

/-! ### Weighted Sobolev Space $L_2^r$ (`\ref{Tom}`) -/

/-- Weight $(1 - t)^j (1 + t)^j = (1 - t^2)^j$ in the weighted Sobolev space $L_2^r$
(`\ref{Tom}`). -/
@[expose] def weightedSobolevWeight (j : ℕ) (t : ℝ) : ℝ :=
  (1 - t) ^ j * (1 + t) ^ j

/-- Definitional unfolding of `weightedSobolevWeight`. -/
lemma weightedSobolevWeight_def (j : ℕ) (t : ℝ) :
    weightedSobolevWeight j t = (1 - t) ^ j * (1 + t) ^ j := rfl

/-- Algebraic identity $(1 - t)^j (1 + t)^j = (1 - t^2)^j$. -/
theorem weightedSobolevWeight_eq_one_sub_sq_pow (j : ℕ) (t : ℝ) :
    weightedSobolevWeight j t = (1 - t ^ 2) ^ j := by
  rw [weightedSobolevWeight_def, ← mul_pow]; congr 1; ring

/-- Nonnegativity of `weightedSobolevWeight j t` on $[-1, 1]$. -/
theorem weightedSobolevWeight_nonneg (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ weightedSobolevWeight j t := by
  rw [weightedSobolevWeight_def]
  exact mul_nonneg (pow_nonneg (by linarith [ht.2]) j) (pow_nonneg (by linarith [ht.1]) j)

/-- Continuity of `weightedSobolevWeight j`. -/
theorem continuous_weightedSobolevWeight (j : ℕ) : Continuous (weightedSobolevWeight j) := by
  rw [show weightedSobolevWeight j = fun t ↦ (1 - t ^ 2) ^ j from
    funext (weightedSobolevWeight_eq_one_sub_sq_pow j)]
  fun_prop

/-- Membership in the weighted Sobolev space $L_2^r$ (`\ref{Tom}`, $r \ge 1$): $f \in L^2([-1, 1])$
admits weak derivatives $g_0, g_1, \dots, g_r$ on $(-1, 1)$ with $g_0 = f$, $g_j$ absolutely
continuous with derivative $g_{j+1}$ on every compact subinterval $[\eta_1, \eta_2] \subset (-1, 1)$
for $j < r$, and $\int_{-1}^1 (1 - t)^j (1 + t)^j g_j(t)^2\,dt < \infty$ for all $j \le r$. -/
def MemWeightedSobolevL2 (r : ℕ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 intervalMeasure ∧
    ∃ g : ℕ → ℝ → ℝ,
      g 0 = f ∧
      (∀ j < r, ∀ η₁ η₂ : ℝ, -1 < η₁ → η₁ < η₂ → η₂ < 1 →
        IntervalIntegrable (g (j + 1)) volume η₁ η₂ ∧
          ∀ t ∈ Set.Icc η₁ η₂, g j t - g j η₁ = ∫ u in η₁..t, g (j + 1) u) ∧
      (∀ j ≤ r,
        IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g j t) ^ 2) volume (-1) 1)

/-- Unfolding lemma for `MemWeightedSobolevL2`. -/
@[simp, grind =]
theorem memWeightedSobolevL2_iff (r : ℕ) (f : ℝ → ℝ) :
    MemWeightedSobolevL2 r f ↔
      MemLp f 2 intervalMeasure ∧
        ∃ g : ℕ → ℝ → ℝ,
          g 0 = f ∧
          (∀ j < r, ∀ η₁ η₂ : ℝ, -1 < η₁ → η₁ < η₂ → η₂ < 1 →
            IntervalIntegrable (g (j + 1)) volume η₁ η₂ ∧
              ∀ t ∈ Set.Icc η₁ η₂, g j t - g j η₁ = ∫ u in η₁..t, g (j + 1) u) ∧
          (∀ j ≤ r, IntervalIntegrable
            (fun t ↦ weightedSobolevWeight j t * (g j t) ^ 2) volume (-1) 1) :=
  Iff.rfl

/-- Weighted Sobolev norm $\Vert f \Vert_{L_2^r}$ (`\ref{Tom}`) for $f \in L_2^r$ (and $0$
outside $L_2^r$). -/
@[expose] def weightedSobolevL2Norm (r : ℕ) (f : ℝ → ℝ) : ℝ :=
  @dite ℝ (MemWeightedSobolevL2 r f) (Classical.propDecidable _)
    (fun hf ↦ Real.sqrt (∑ j ∈ Finset.range (r + 1),
      ∫ t in (-1 : ℝ)..1,
        weightedSobolevWeight j t * ((memWeightedSobolevL2_iff r f).mp hf).2.choose j t ^ 2))
    (fun _ ↦ 0)

/-- Definitional unfolding of `weightedSobolevL2Norm`. -/
lemma weightedSobolevL2Norm_def (r : ℕ) (f : ℝ → ℝ) :
    weightedSobolevL2Norm r f =
      @dite ℝ (MemWeightedSobolevL2 r f) (Classical.propDecidable _)
        (fun hf ↦ Real.sqrt (∑ j ∈ Finset.range (r + 1),
          ∫ t in (-1 : ℝ)..1, weightedSobolevWeight j t *
            ((memWeightedSobolevL2_iff r f).mp hf).2.choose j t ^ 2))
        (fun _ ↦ 0) := rfl

/-- Nonnegativity of `weightedSobolevL2Norm`. -/
theorem weightedSobolevL2Norm_nonneg (r : ℕ) (f : ℝ → ℝ) : 0 ≤ weightedSobolevL2Norm r f := by
  rw [weightedSobolevL2Norm_def]
  split_ifs with hf
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-! ### Orthonormal Associated Legendre Polynomials and Bessel Inequality -/

/-- Normalized associated Legendre function of degree `k` and order `r` on `[-1, 1]`. -/
@[expose] def orthonormalAssocLegendre (r k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
    (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ))) *
    Real.assocLegendre k (r : ℤ) t

/-- Definitional unfolding of `orthonormalAssocLegendre`. -/
lemma orthonormalAssocLegendre_def (r k : ℕ) (t : ℝ) :
    orthonormalAssocLegendre r k t =
      Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
        (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ))) *
        Real.assocLegendre k (r : ℤ) t := rfl

private lemma continuous_orthonormalAssocLegendre (r k : ℕ) :
    Continuous (orthonormalAssocLegendre r k) := by
  rw [show orthonormalAssocLegendre r k = fun t ↦
      Real.sqrt (((2 * (k : ℝ) + 1) / 2) * (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ))) *
        ((-1 : ℝ) ^ r * (1 - t ^ 2) ^ ((r : ℝ) / 2) *
          ((Polynomial.derivative^[r]) (Polynomial.legendre k)).eval t) from
      funext fun t ↦ by rw [orthonormalAssocLegendre_def, Real.assocLegendre_natCast]]
  exact continuous_const.mul ((continuous_const.mul
    ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by positivity))).mul
    ((Polynomial.derivative^[r]) (Polynomial.legendre k)).continuous)

/-- Any continuous function `f : ℝ → ℝ` belongs to $L^2([-1, 1])$. -/
theorem memLp_two_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 intervalMeasure := by
  have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent (by norm_num)

/-- Every normalized associated Legendre function belongs to $L^2([-1, 1])$. -/
theorem memLp_two_orthonormalAssocLegendre (r k : ℕ) :
    MemLp (orthonormalAssocLegendre r k) 2 intervalMeasure :=
  memLp_two_of_continuous (continuous_orthonormalAssocLegendre r k)

/-- Orthonormality of `orthonormalAssocLegendre r k₁` and `orthonormalAssocLegendre r k₂`
on $[-1, 1]$ for `r ≤ k₁`. -/
theorem integral_orthonormalAssocLegendre_mul {r k₁ k₂ : ℕ} (hk₁ : r ≤ k₁) :
    ∫ t in (-1 : ℝ)..1,
      orthonormalAssocLegendre r k₁ t * orthonormalAssocLegendre r k₂ t =
      if k₁ = k₂ then 1 else 0 := by
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
    (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ)))
  have hfun : (fun t : ℝ ↦ orthonormalAssocLegendre r k₁ t * orthonormalAssocLegendre r k₂ t) =
      fun t ↦ (a k₁ * a k₂) *
        (Real.assocLegendre k₁ (r : ℤ) t * Real.assocLegendre k₂ (r : ℤ) t) := by
    ext t; simp only [orthonormalAssocLegendre_def, a]; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  by_cases h12 : k₁ = k₂
  · subst h12
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hm : |(r : ℤ)| ≤ (k₁ : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg r)]; exact Nat.cast_le.mpr hk₁
    rw [SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self hm]
    simp only [← Int.natCast_add, Int.toNat_natCast, ← Int.natCast_sub hk₁, a]
    rw [Real.mul_self_sqrt (by positivity)]
    field_simp [show (2 * (k₁ : ℝ) + 1) ≠ 0 by positivity,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k₁ - r)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k₁ + r))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12,
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne (r : ℤ) h12,
      mul_zero]

/-- Linearity of interval integrals on `[-1, 1]` over finite sums of functions. -/
theorem intervalIntegral_finset_sum_fun (s : Finset ℕ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ k ∈ s, IntervalIntegrable (F k) volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, ∑ k ∈ s, F k t = ∑ k ∈ s, ∫ t in (-1 : ℝ)..1, F k t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have hint_s : IntervalIntegrable (fun t ↦ ∑ k ∈ s, F k t) volume (-1) 1 := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun k hk ↦
        hF k (Finset.mem_cons_of_mem hk)
    rw [intervalIntegral.integral_add (hF a (Finset.mem_cons_self a s)) hint_s,
      ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)]

private lemma bessel_orthonormalAssocLegendre {r : ℕ} {G : ℝ → ℝ}
    (hG : MemLp G 2 intervalMeasure) (N : ℕ) :
    ∑ k ∈ Finset.Icc r N,
      (∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r k t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (G t) ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ ∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r k t
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc r N, c k * orthonormalAssocLegendre r k t
  have := continuous_orthonormalAssocLegendre r
  have hnonneg : 0 ≤ ∫ t in (-1 : ℝ)..1, (G t - S t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hG1 := intervalIntegrable_of_memLp_two hG
  have hG2 := intervalIntegrable_sq_of_memLp_two hG
  have hS_cont : Continuous S := by fun_prop
  have hcross : ∫ t in (-1 : ℝ)..1, G t * S t = ∑ k ∈ Finset.Icc r N, c k ^ 2 := by
    rw [show (fun t : ℝ ↦ G t * S t) =
        fun t ↦ ∑ k ∈ Finset.Icc r N, c k * (G t * orthonormalAssocLegendre r k t) by
        ext t; dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    refine (intervalIntegral_finset_sum_fun _ _ fun k _ ↦
      (hG1.mul_continuousOn (continuous_orthonormalAssocLegendre r k).continuousOn).const_mul
        _).trans (Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul, sq])
  have hsq_sum : ∫ t in (-1 : ℝ)..1, (S t) ^ 2 = ∑ k ∈ Finset.Icc r N, c k ^ 2 := by
    rw [show (fun t : ℝ ↦ (S t) ^ 2) = fun t ↦
        ∑ k₁ ∈ Finset.Icc r N, ∑ k₂ ∈ Finset.Icc r N,
          (c k₁ * orthonormalAssocLegendre r k₁ t) * (c k₂ * orthonormalAssocLegendre r k₂ t) by
        ext t; simp only [S, sq, Finset.sum_mul_sum]]
    refine (intervalIntegral_finset_sum_fun _ _ fun k₁ _ ↦
      (by fun_prop : Continuous fun t ↦ ∑ k₂ ∈ Finset.Icc r N,
        (c k₁ * orthonormalAssocLegendre r k₁ t) *
          (c k₂ * orthonormalAssocLegendre r k₂ t)).intervalIntegrable _ _).trans
      (Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_)
    refine (intervalIntegral_finset_sum_fun _ _ fun k₂ _ ↦
      (by fun_prop : Continuous fun t ↦
        (c k₁ * orthonormalAssocLegendre r k₁ t) *
          (c k₂ * orthonormalAssocLegendre r k₂ t)).intervalIntegrable _ _).trans ?_
    have hinner : ∀ k₂ ∈ Finset.Icc r N,
        (∫ t in (-1 : ℝ)..1,
          (c k₁ * orthonormalAssocLegendre r k₁ t) * (c k₂ * orthonormalAssocLegendre r k₂ t)) =
        if k₂ = k₁ then c k₁ ^ 2 else 0 := fun k₂ _ ↦ by
      rw [show (fun t : ℝ ↦
          (c k₁ * orthonormalAssocLegendre r k₁ t) * (c k₂ * orthonormalAssocLegendre r k₂ t)) =
          fun t ↦ (c k₁ * c k₂) *
            (orthonormalAssocLegendre r k₁ t * orthonormalAssocLegendre r k₂ t) by ext t; ring,
        intervalIntegral.integral_const_mul,
        integral_orthonormalAssocLegendre_mul (Finset.mem_Icc.mp hk₁).1]
      by_cases h12 : k₂ = k₁ <;> [subst h12; simp [h12, Ne.symm h12]]
      simp [sq]
    refine (Finset.sum_congr rfl hinner).trans ?_
    rw [Finset.sum_ite_eq' (Finset.Icc r N) k₁, ite_eq_left_iff.mpr fun h ↦ absurd hk₁ h]
  have hexpand : ∫ t in (-1 : ℝ)..1, (G t - S t) ^ 2 =
      (∫ t in (-1 : ℝ)..1, (G t) ^ 2) - 2 * (∫ t in (-1 : ℝ)..1, G t * S t) +
        ∫ t in (-1 : ℝ)..1, (S t) ^ 2 := by
    have hGS := (hG1.mul_continuousOn hS_cont.continuousOn).const_mul 2
    rw [show (fun t : ℝ ↦ (G t - S t) ^ 2) = fun t ↦ ((G t) ^ 2 - 2 * (G t * S t)) + (S t) ^ 2
        from funext fun t ↦ by ring,
      intervalIntegral.integral_add (hG2.sub hGS)
        ((by fun_prop : Continuous fun t ↦ (S t) ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_sub hG2 hGS, intervalIntegral.integral_const_mul]
  linarith

/-- Expressing `∫ t in -1..1, G t * orthonormalAssocLegendre r k t` in terms of `g_r` when
`G t = (1 - t ^ 2) ^ (r / 2) * g_r t` on `(-1, 1)`. -/
theorem integral_orthonormalAssocLegendre_mul_rpow {r k : ℕ} {g_r G : ℝ → ℝ}
    (hG : Set.EqOn G (fun t ↦ (1 - t ^ 2) ^ ((r : ℝ) / 2) * g_r t) (Set.Ioo (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r k t =
      (-1 : ℝ) ^ r * Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
        (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ))) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ r * g_r t *
        ((Polynomial.derivative^[r]) (Polynomial.legendre k)).eval t := by
  let a := Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
    (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ)))
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    show (∫ t in Set.Ioo (-1 : ℝ) 1, G t * orthonormalAssocLegendre r k t) =
      ∫ t in Set.Ioo (-1 : ℝ) 1, ((-1 : ℝ) ^ r * a) * ((1 - t ^ 2) ^ r * g_r t *
        ((Polynomial.derivative^[r]) (Polynomial.legendre k)).eval t) from
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [hG ht, orthonormalAssocLegendre_def, Real.assocLegendre_natCast]
        have hpow : (1 - t ^ 2) ^ ((r : ℝ) / 2) * (1 - t ^ 2) ^ ((r : ℝ) / 2) =
            (1 - t ^ 2) ^ r := by
          rw [← Real.rpow_add (by nlinarith [ht.1, ht.2]), add_halves, Real.rpow_natCast]
        let P := ((Polynomial.derivative^[r]) (Polynomial.legendre k)).eval t
        change (1 - t ^ 2) ^ ((r : ℝ) / 2) * g_r t *
            (a * ((-1 : ℝ) ^ r * (1 - t ^ 2) ^ ((r : ℝ) / 2) * P)) =
          ((-1 : ℝ) ^ r * a) * ((1 - t ^ 2) ^ r * g_r t * P)
        linear_combination (-1 : ℝ) ^ r * a * g_r t * P * hpow,
    MeasureTheory.integral_const_mul]

/-! ### Factorial Ratio Bounds and Measurability Exhaustion Helpers -/

private lemma prod_sub_mul_add_eq_factorial_div {r k : ℕ} (hrk : r ≤ k) :
    ∏ j ∈ Finset.range r, ((k : ℝ) - j) * (k + j + 1) =
      ((k + r).factorial : ℝ) / ((k - r).factorial : ℝ) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, add_zero, Nat.sub_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).symm
  | succ r ih =>
    rw [Finset.prod_range_succ, ih (by omega)]
    have hsub : k - r = (k - (r + 1)) + 1 := by omega
    have hadd : k + (r + 1) = (k + r) + 1 := by omega
    rw [hadd, Nat.factorial_succ (k + r), hsub, Nat.factorial_succ (k - (r + 1))]
    push_cast
    have hcast : ((k - (r + 1) : ℕ) : ℝ) + 1 = (k : ℝ) - r := by
      have : ((k - (r + 1) + 1 : ℕ) : ℝ) = ((k - r : ℕ) : ℝ) := by rw [← hsub]
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    have hne3 : (k : ℝ) - r ≠ 0 := by
      have : (r : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    rw [hcast]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - (r + 1))), hne3]

private lemma factorial_div_ge_two_pow_mul_pow {r k : ℕ} (h2rk : 2 * r ≤ k) :
    (1 / 2 : ℝ) ^ r * (k : ℝ) ^ (2 * r) ≤
      ((k + r).factorial : ℝ) / ((k - r).factorial : ℝ) := by
  rw [← prod_sub_mul_add_eq_factorial_div (by omega),
    show (1 / 2 : ℝ) ^ r * (k : ℝ) ^ (2 * r) =
      ∏ _j ∈ Finset.range r, ((1 / 2 : ℝ) * (k : ℝ) ^ 2) by
      rw [Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hjr ↦ ?_
  have hj : (2 * j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hjr; omega)
  have h1 : (k : ℝ) ≤ 2 * ((k : ℝ) - j) := by linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Upper bound `(k + r)! / (k - r)! ≤ (2k)^{2r}` for `r ≤ k`. -/
theorem factorial_div_le_two_mul_pow {r k : ℕ} (hrk : r ≤ k) :
    ((k + r).factorial : ℝ) / ((k - r).factorial : ℝ) ≤ (2 * (k : ℝ)) ^ (2 * r) := by
  rw [← prod_sub_mul_add_eq_factorial_div hrk,
    show (2 * (k : ℝ)) ^ (2 * r) = ∏ _j ∈ Finset.range r, (2 * (k : ℝ)) ^ 2 by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]]
  refine Finset.prod_le_prod₀ (fun j hjr ↦ ?_) fun j hjr ↦ ?_
  · have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by have := Finset.mem_range.mp hjr; omega)
    exact mul_nonneg (by linarith) (by positivity)
  · have h2 : (k : ℝ) + j + 1 ≤ 2 * (k : ℝ) := by
      exact_mod_cast (by have := Finset.mem_range.mp hjr; omega : k + j + 1 ≤ 2 * k)
    have h3 : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by have := Finset.mem_range.mp hjr; omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]

/-- Almost every point in `(-1, 1]` lies in `(-1, 1)` under Lebesgue measure. -/
theorem ae_Ioc_imp_Ioo :
    ∀ᵐ t ∂volume, t ∈ Set.Ioc (-1 : ℝ) 1 → t ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) (measure_singleton (1 : ℝ)))
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo, not_imp, not_and_or, not_lt] at ht
  rcases ht with ⟨⟨_, h2⟩, h3 | h3⟩ <;> [linarith; simp [le_antisymm h2 h3]]

/-- Measurability on `(-1, 1]` from interval integrability on all compact exhaustions
`[-1 + 1/(n+2), 1 - 1/(n+2)]`. -/
theorem aesm_Ioc_of_Icc_exhaustion {g : ℝ → ℝ}
    (hg : ∀ n : ℕ,
      IntervalIntegrable g volume (-1 + 1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))) :
    AEStronglyMeasurable g (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  let a : ℕ → ℝ := fun n ↦ -1 + 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [a, b]; linarith
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ↦ (Set.Ioc (a n) (b n)).indicator g) (fun n ↦ ?_) ?_
  · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mp
      (hg n)).aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  · filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mpr ae_Ioc_imp_Ioo] with t ht
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (t + 1) (1 - t))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hmin_pos : 0 < min (t + 1) (1 - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    have hinv : 1 / ((n : ℝ) + 2) < min (t + 1) (1 - t) := by
      rw [div_lt_comm₀ (by positivity) hmin_pos]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    have hmem : t ∈ Set.Ioc (a n) (b n) := by
      dsimp [a, b]
      exact ⟨by linarith [min_le_left (t + 1) (1 - t)], by linarith [min_le_right (t + 1) (1 - t)]⟩
    simp [Set.indicator_of_mem hmem]

/-! ### Weighted Integration by Parts for Legendre Coefficients -/

private lemma intervalIntegrable_one_sub_sq_pow_mul_poly (j : ℕ) {g : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hint : IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g t) ^ 2) volume (-1) 1)
    (P : ℝ[X]) :
    IntervalIntegrable (fun t ↦ (1 - t ^ 2) ^ j * g t * P.eval t) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint ⊢
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  let B := max C 0
  refine (((by fun_prop : Continuous (fun t : ℝ ↦ (B / 2) * (1 - t ^ 2) ^ j)).integrableOn_Ioc).add
    (hint.const_mul (B / 2))).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun t ht ↦ ?_
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [htIcc.1, htIcc.2]
  have hP : |P.eval t| ≤ B := (hC t htIcc).trans (le_max_left _ _)
  have hg_abs : |g t| ≤ (1 + (g t) ^ 2) / 2 := by
    have : 0 ≤ (1 - |g t|) ^ 2 := sq_nonneg _; nlinarith [sq_abs (g t)]
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1t j),
    weightedSobolevWeight_eq_one_sub_sq_pow j t]
  have hB : 0 ≤ B := le_max_right _ _
  calc (1 - t ^ 2) ^ j * |g t| * |P.eval t|
      ≤ (1 - t ^ 2) ^ j * ((1 + (g t) ^ 2) / 2) * B := by gcongr
    _ = (B / 2) * (1 - t ^ 2) ^ j + (B / 2) * ((1 - t ^ 2) ^ j * (g t) ^ 2) := by ring

private lemma ibp_weighted_legendre_step {j k : ℕ} {g₀ g₁ : ℝ → ℝ}
    (hg_ac : ∀ η₁ η₂ : ℝ, -1 < η₁ → η₁ < η₂ → η₂ < 1 →
      IntervalIntegrable g₁ volume η₁ η₂ ∧
        ∀ t ∈ Set.Icc η₁ η₂, g₀ t - g₀ η₁ = ∫ u in η₁..t, g₁ u)
    (hg0_int : IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g₀ t) ^ 2) volume (-1) 1)
    (hg0_meas : AEStronglyMeasurable g₀ (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hg1_int :
      IntervalIntegrable (fun t ↦ weightedSobolevWeight (j + 1) t * (g₁ t) ^ 2) volume (-1) 1)
    (hg1_meas : AEStronglyMeasurable g₁ (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :
    ((k : ℝ) - j) * (k + j + 1) *
      (∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ j * g₀ t * ((Polynomial.derivative^[j]) (Polynomial.legendre k)).eval t) =
      ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ (j + 1) * g₁ t *
          ((Polynomial.derivative^[j + 1]) (Polynomial.legendre k)).eval t := by
  let P0 : ℝ[X] := (Polynomial.derivative^[j]) (Polynomial.legendre k)
  let P1 : ℝ[X] := (Polynomial.derivative^[j + 1]) (Polynomial.legendre k)
  let Φ0 : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ j * g₀ t * P0.eval t
  let Φ1 : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (j + 1) * g₁ t * P1.eval t
  have hΦ0_int := intervalIntegrable_one_sub_sq_pow_mul_poly j hg0_meas hg0_int P0
  have hΦ1_int := intervalIntegrable_one_sub_sq_pow_mul_poly (j + 1) hg1_meas hg1_int P1
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn P1.continuous.continuousOn
  let B := max CP 1
  let M := (∫ t in (-1 : ℝ)..1, weightedSobolevWeight j t * (g₀ t) ^ 2) + 1
  have hM_pos : 0 < M := by
    linarith [intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      fun t ht ↦ mul_nonneg (weightedSobolevWeight_nonneg j ht) (sq_nonneg (g₀ t))]
  have hexists_pt : ∀ (n : ℕ) (α β : ℝ), -1 ≤ α → α < β → β ≤ 1 →
      β - α = 1 / (2 * ((n : ℝ) + 2)) →
      ∃ x ∈ Set.Icc α β, weightedSobolevWeight j x * (g₀ x) ^ 2 ≤ 2 * ((n : ℝ) + 2) * M := by
    intro n α β hα1 hαβ hβ1 hlen; by_contra! hall
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle1 : M ≤ ∫ t in α..β, weightedSobolevWeight j t * (g₀ t) ^ 2 := by
      have hconst : ∫ _t in α..β, 2 * ((n : ℝ) + 2) * M = M := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; field_simp [hn_pos.ne']
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hαβ.le intervalIntegrable_const
        (hg0_int.mono_set ?_) fun x hx ↦ (hall x hx).le
      rw [Set.uIcc_of_le hαβ.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hα1 hβ1
    have hle2 : ∫ t in α..β, weightedSobolevWeight j t * (g₀ t) ^ 2 ≤ M - 1 := by
      dsimp [M]
      rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le (by norm_num)]
      have hset := MeasureTheory.setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hg0_int)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
          mul_nonneg (weightedSobolevWeight_nonneg j (Set.Ioc_subset_Icc_self hx)) (sq_nonneg _))
        (Eventually.of_forall (Set.Ioc_subset_Ioc hα1 hβ1))
      linarith
    linarith
  have h12_le : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hhalf_lt : ∀ n : ℕ, 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := fun n ↦
    one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose b hb_mem hb_bound using fun n : ℕ ↦ hexists_pt n
    (1 - 1 / ((n : ℝ) + 2)) (1 - 1 / (2 * ((n : ℝ) + 2)))
    (by linarith [h12_le n]) (by linarith [hhalf_lt n])
    (by linarith [show (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 2)) by positivity])
    (by have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp [hn.ne']; ring)
  choose a ha_mem ha_bound using fun n : ℕ ↦ hexists_pt n
    (-1 + 1 / (2 * ((n : ℝ) + 2))) (-1 + 1 / ((n : ℝ) + 2))
    (by linarith [show (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 2)) by positivity])
    (by linarith [hhalf_lt n]) (by linarith [h12_le n])
    (by have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp [hn.ne']; ring)
  have hinv_t : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp; push_cast; ring
  have hinv2_t : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) atTop (nhds 0) := by
    simpa using (hinv_t.const_mul (1 / 2 : ℝ)).congr fun n ↦ by ring
  have ha_tendsto : Tendsto a atTop (nhds (-1)) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.add hinv2_t) (by simpa using tendsto_const_nhds.add hinv_t)
    (fun n ↦ (ha_mem n).1) (fun n ↦ (ha_mem n).2)
  have hb_tendsto : Tendsto b atTop (nhds 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hinv_t) (by simpa using tendsto_const_nhds.sub hinv2_t)
    (fun n ↦ (hb_mem n).1) (fun n ↦ (hb_mem n).2)
  have hab_lt : ∀ n : ℕ, -1 < a n ∧ a n < b n ∧ b n < 1 := fun n ↦ by
    have := h12_le n; have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
    exact ⟨by linarith [(ha_mem n).1], by linarith [(ha_mem n).2, (hb_mem n).1],
      by linarith [(hb_mem n).2]⟩
  have ha_Icc : ∀ n, a n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
    ⟨(hab_lt n).1.le, ((hab_lt n).2.1.trans (hab_lt n).2.2).le⟩
  have hb_Icc : ∀ n, b n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
    ⟨((hab_lt n).1.trans (hab_lt n).2.1).le, (hab_lt n).2.2.le⟩
  have hbdry_tendsto : ∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ n, 1 - (x n) ^ 2 ≤ 2 / ((n : ℝ) + 2)) →
      (∀ n, weightedSobolevWeight j (x n) * (g₀ (x n)) ^ 2 ≤ 2 * ((n : ℝ) + 2) * M) →
      Tendsto (fun n : ℕ ↦ (1 - (x n) ^ 2) ^ (j + 1) * g₀ (x n) * P1.eval (x n))
        atTop (nhds 0) := by
    intro x hxIcc hx1 hx2; rw [Metric.tendsto_atTop]; intro ε hε
    let K := B ^ 2 * 2 ^ (j + 3) * M + 1
    obtain ⟨N, hN⟩ := exists_nat_gt (K / ε ^ 2); refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1x : 0 ≤ 1 - (x n) ^ 2 := by nlinarith [(hxIcc n).1, (hxIcc n).2]
    have hP : (P1.eval (x n)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (P1.eval (x n))]
      exact sq_le_sq' (by linarith [abs_nonneg (P1.eval (x n)), le_max_right CP 1])
        (by simpa only [Real.norm_eq_abs] using (hCP (x n) (hxIcc n)).trans (le_max_left CP 1))
    have hw := hx2 n; rw [weightedSobolevWeight_eq_one_sub_sq_pow] at hw
    have hpow_n : (2 / ((n : ℝ) + 2)) ^ (j + 2) ≤ 2 ^ (j + 2) / ((n : ℝ) + 2) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
    have hsq : ((1 - (x n) ^ 2) ^ (j + 1) * g₀ (x n) * P1.eval (x n)) ^ 2 ≤
        K / ((n : ℝ) + 2) := by
      calc ((1 - (x n) ^ 2) ^ (j + 1) * g₀ (x n) * P1.eval (x n)) ^ 2
          = (P1.eval (x n)) ^ 2 * (1 - (x n) ^ 2) ^ (j + 2) *
              ((1 - (x n) ^ 2) ^ j * (g₀ (x n)) ^ 2) := by ring
        _ ≤ B ^ 2 * (2 ^ (j + 2) / ((n : ℝ) + 2) ^ 2) * (2 * ((n : ℝ) + 2) * M) := by
            have h1 := mul_le_mul hP (pow_le_pow_left₀ h1x (hx1 n) (j + 2))
              (pow_nonneg h1x _) (sq_nonneg B)
            exact mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hpow_n (sq_nonneg B))) hw
              (mul_nonneg (pow_nonneg h1x j) (sq_nonneg (g₀ (x n)))) (by positivity)
        _ = (B ^ 2 * 2 ^ (j + 3) * M) / ((n : ℝ) + 2) := by field_simp [hn_pos.ne']; ring
        _ ≤ K / ((n : ℝ) + 2) := by gcongr; dsimp [K]; linarith
    have hlt_eps2 : K / ((n : ℝ) + 2) < ε ^ 2 := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      rw [div_lt_iff₀ hn_pos, ← div_lt_iff₀' (sq_pos_of_pos hε)]; linarith
    have habs_sq : |(1 - (x n) ^ 2) ^ (j + 1) * g₀ (x n) * P1.eval (x n)| ^ 2 < ε ^ 2 := by
      rw [sq_abs]; exact hsq.trans_lt hlt_eps2
    nlinarith [abs_nonneg ((1 - (x n) ^ 2) ^ (j + 1) * g₀ (x n) * P1.eval (x n))]
  have ha_bdry := hbdry_tendsto a ha_Icc (fun n ↦ by
    rw [show 1 - (a n) ^ 2 = (1 - a n) * (1 + a n) by ring,
      show (2 : ℝ) / ((n : ℝ) + 2) = 2 * (1 / ((n : ℝ) + 2)) by ring]
    exact mul_le_mul (by linarith [(ha_Icc n).1]) (by linarith [(ha_mem n).2])
      (by linarith [(ha_Icc n).1]) (by norm_num)) ha_bound
  have hb_bdry := hbdry_tendsto b hb_Icc (fun n ↦ by
    rw [show 1 - (b n) ^ 2 = (1 - b n) * (1 + b n) by ring,
      show (2 : ℝ) / ((n : ℝ) + 2) = (1 / ((n : ℝ) + 2)) * 2 by ring]
    exact mul_le_mul (by linarith [(hb_mem n).1]) (by linarith [(hb_Icc n).2])
      (by linarith [(hb_Icc n).1]) (by positivity)) hb_bound
  have hibp_n : ∀ n : ℕ, ((k : ℝ) - j) * (k + j + 1) * (∫ t in (a n)..(b n), Φ0 t) =
      ((1 - (a n) ^ 2) ^ (j + 1) * g₀ (a n) * P1.eval (a n) -
       (1 - (b n) ^ 2) ^ (j + 1) * g₀ (b n) * P1.eval (b n)) +
      ∫ t in (a n)..(b n), Φ1 t := by
    intro n; obtain ⟨h1, h2, h3⟩ := hab_lt n
    obtain ⟨hg1_ab, hg0_ftc⟩ := hg_ac (a n) (b n) h1 h2 h3
    let u : ℝ → ℝ := fun t ↦ (∫ s in (a n)..t, g₁ s) + g₀ (a n)
    let v₀ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (j + 1) * P1.eval t
    let v' : ℝ → ℝ := fun t ↦ -(((k : ℝ) - j) * (k + j + 1) * (1 - t ^ 2) ^ j * P0.eval t)
    let v : ℝ → ℝ := fun t ↦ (∫ s in (a n)..t, v' s) + v₀ (a n)
    have hu_eq : ∀ t ∈ Set.Icc (a n) (b n), u t = g₀ t := fun t ht ↦ by
      dsimp [u]; linarith [hg0_ftc t ht]
    have hv₀_deriv : ∀ t : ℝ, HasDerivAt v₀ (v' t) t := fun t ↦ by
      have hw : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2) using 1; ring
      have hw_pow : HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ j * (-2 * t)) t := by
        convert (hasDerivAt_pow (j + 1) (1 - t ^ 2)).comp t hw using 1
        · rfl
        · rw [Nat.add_sub_cancel]
      have hp_deriv : HasDerivAt (fun z ↦ P1.eval z)
          ((Polynomial.derivative^[j + 2] (Polynomial.legendre k)).eval t) t := by
        convert P1.hasDerivAt t using 1; dsimp [P1]
        rw [← Function.iterate_succ_apply' Polynomial.derivative j,
          ← Function.iterate_succ_apply Polynomial.derivative j]
      convert hw_pow.mul hp_deriv using 1
      have hode := Polynomial.iterate_derivative_legendre_eval_ode k j t
      dsimp [v', P0, P1]; push_cast; rw [pow_succ (1 - t ^ 2) j]
      simp only [Function.iterate_succ_apply Polynomial.derivative] at hode ⊢
      linear_combination -(1 - t ^ 2) ^ j * hode
    have hv'_cont : Continuous v' := by dsimp [v', P0]; fun_prop
    have hv_eq : ∀ t : ℝ, v t = v₀ t := fun t ↦ by
      dsimp [v]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hv₀_deriv x)
        (hv'_cont.intervalIntegrable _ _)]; ring
    have hlip : ∀ c : ℝ, LipschitzWith 1 (fun x : ℝ ↦ x + c) := fun c ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
    have hibp_raw := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((hlip (g₀ (a n))).comp_absolutelyContinuousOnInterval
        (hg1_ab.absolutelyContinuousOnInterval_intervalIntegral (c := a n) Set.left_mem_uIcc))
      ((hlip (v₀ (a n))).comp_absolutelyContinuousOnInterval
        ((hv'_cont.intervalIntegrable (a n) (b n)).absolutelyContinuousOnInterval_intervalIntegral
          (c := a n) Set.left_mem_uIcc))
      (by filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg1_ab] with t ht hmem
          exact (ht (Set.uIoc_subset_uIcc hmem) (a n) Set.left_mem_uIcc).add_const (g₀ (a n)))
      (Eventually.of_forall fun t _ ↦ by
        change HasDerivAt v (v' t) t; rw [funext hv_eq]; exact hv₀_deriv t)
    change (∫ t in (a n)..(b n), u t * v' t) =
      u (b n) * v (b n) - u (a n) * v (a n) - ∫ t in (a n)..(b n), g₁ t * v t at hibp_raw
    rw [show (∫ t in (a n)..(b n), u t * v' t) =
          -(((k : ℝ) - j) * (k + j + 1) * ∫ t in (a n)..(b n), Φ0 t) by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le h2.le] at ht; rw [hu_eq t ht]; dsimp [v', Φ0]; ring,
      show (∫ t in (a n)..(b n), g₁ t * v t) = ∫ t in (a n)..(b n), Φ1 t from
        intervalIntegral.integral_congr fun t _ ↦ by rw [hv_eq t]; dsimp [v₀, Φ1]; ring,
      hu_eq (b n) ⟨h2.le, le_rfl⟩, hu_eq (a n) ⟨le_rfl, h2.le⟩,
      hv_eq (b n), hv_eq (a n)] at hibp_raw
    dsimp [v₀, Φ0, Φ1] at hibp_raw ⊢
    rw [mul_left_comm (g₀ (b n)), mul_left_comm (g₀ (a n)), ← mul_assoc, ← mul_assoc] at hibp_raw
    linarith [hibp_raw]
  have hlim_Φ : ∀ (Φ : ℝ → ℝ), IntervalIntegrable Φ volume (-1) 1 →
      Tendsto (fun n : ℕ ↦ ∫ t in (a n)..(b n), Φ t) atTop (nhds (∫ t in (-1 : ℝ)..1, Φ t)) := by
    intro Φ hΦ; let F : ℝ → ℝ := fun x ↦ ∫ t in (-1 : ℝ)..x, Φ t
    have hF_cont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
      have hac := (hΦ.absolutelyContinuousOnInterval_intervalIntegral
        (c := -1) Set.left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hac
    have heq : ∀ n : ℕ, ∫ t in (a n)..(b n), Φ t = F (b n) - F (a n) := fun n ↦ by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hΦ.mono_set (by rw [Set.uIcc_of_le (ha_Icc n).1, Set.uIcc_of_le (by norm_num)]
                         exact Set.Icc_subset_Icc le_rfl (ha_Icc n).2))
        (hΦ.mono_set (by rw [Set.uIcc_of_le (hab_lt n).2.1.le, Set.uIcc_of_le (by norm_num)]
                         exact Set.Icc_subset_Icc (ha_Icc n).1 (hb_Icc n).2))
      dsimp [F]; linarith
    simp_rw [heq]
    simpa [F] using ((hF_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tendsto
          (Eventually.of_forall hb_Icc))).sub
      ((hF_cont (-1) ⟨le_rfl, by norm_num⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tendsto
          (Eventually.of_forall ha_Icc)))
  have h_lhs := (hlim_Φ Φ0 hΦ0_int).const_mul (((k : ℝ) - j) * (k + j + 1))
  have h_rhs := (ha_bdry.sub hb_bdry).add (hlim_Φ Φ1 hΦ1_int)
  simp only [sub_zero, zero_add] at h_rhs; simp_rw [hibp_n] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Iterated weighted integration by parts for Legendre coefficients on `[-1, 1]` (`r ≤ k`). -/
theorem ibp_weighted_legendre {r k : ℕ} (hrk : r ≤ k) {g : ℕ → ℝ → ℝ}
    (hg_ac : ∀ j < r, ∀ η₁ η₂ : ℝ, -1 < η₁ → η₁ < η₂ → η₂ < 1 →
      IntervalIntegrable (g (j + 1)) volume η₁ η₂ ∧
        ∀ t ∈ Set.Icc η₁ η₂, g j t - g j η₁ = ∫ u in η₁..t, g (j + 1) u)
    (hg_int : ∀ j ≤ r,
      IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g j t) ^ 2) volume (-1) 1)
    (hg_meas : ∀ j ≤ r, AEStronglyMeasurable (g j) (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :
    (((k + r).factorial : ℝ) / ((k - r).factorial : ℝ)) *
      (∫ t in (-1 : ℝ)..1, g 0 t * (Polynomial.legendre k).eval t) =
      ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ r * g r t * ((Polynomial.derivative^[r]) (Polynomial.legendre k)).eval t := by
  have hstep : ∀ m ≤ r,
      (∏ j ∈ Finset.range m, ((k : ℝ) - j) * (k + j + 1)) *
        (∫ t in (-1 : ℝ)..1, g 0 t * (Polynomial.legendre k).eval t) =
        ∫ t in (-1 : ℝ)..1,
          (1 - t ^ 2) ^ m * g m t *
            ((Polynomial.derivative^[m]) (Polynomial.legendre k)).eval t := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_comm _ (((k : ℝ) - m) * (k + m + 1)),
        mul_assoc, ih (by omega)]
      exact ibp_weighted_legendre_step (hg_ac m (by omega)) (hg_int m (by omega))
        (hg_meas m (by omega)) (hg_int (m + 1) hm) (hg_meas (m + 1) hm)
  rw [← prod_sub_mul_add_eq_factorial_div hrk]; exact hstep r le_rfl

/-! ### Forward Embedding $L_2^r \subseteq W_2^r$ (`\ref{Tom}`) -/

/-- Remark `\ref{Tom}` (forward direction): for $r \ge 1$, every function $f \in L_2^r$ belongs to
the weighted Wiener space $W_2^r$. -/
theorem memWeightedWiener_two_of_memWeightedSobolevL2 {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : MemWeightedSobolevL2 r f) : MemWeightedWiener 2 (r : ℝ) f := by
  obtain ⟨hf2, g, hg0, hg_ac, hg_int⟩ := (memWeightedSobolevL2_iff r f).mp hf
  rw [memWeightedWiener_iff]; refine ⟨hf2, ?_⟩
  have hg_meas : ∀ j ≤ r, AEStronglyMeasurable (g j) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    intro j hj; rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hg0]; exact hf2.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    · refine aesm_Ioc_of_Icc_exhaustion fun n ↦ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h12 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa only [Nat.sub_add_cancel hjpos] using (hg_ac (j - 1) (by omega)
        (-1 + 1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2)) (by linarith) (by linarith)
        (by linarith)).1
  let G : ℝ → ℝ :=
    (Set.Ioo (-1 : ℝ) 1).indicator (fun t ↦ (1 - t ^ 2) ^ ((r : ℝ) / 2) * g r t)
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (((Continuous.aestronglyMeasurable
      ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by positivity))).mul
      (hg_meas r le_rfl))).indicator measurableSet_Ioo
  have hG_sq_ae : (fun t ↦ (G t) ^ 2) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)]
      fun t ↦ weightedSobolevWeight r t * (g r t) ^ 2 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_Ioc_imp_Ioo] with t ht hIoc
    have hIoo := ht hIoc; dsimp [G]
    rw [Set.indicator_of_mem hIoo, weightedSobolevWeight_eq_one_sub_sq_pow, mul_pow,
      sq ((1 - t ^ 2) ^ ((r : ℝ) / 2)), ← Real.rpow_add (by nlinarith [hIoo.1, hIoo.2]),
      add_halves, Real.rpow_natCast]
  have hG2 : MemLp G 2 intervalMeasure := by
    rw [show intervalMeasure = volume.restrict (Set.Ioc (-1 : ℝ) 1) from
      (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm, memLp_two_iff_integrable_sq hG_meas]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hg_int r le_rfl)).congr_fun_ae hG_sq_ae.symm
  have hcoeff_rel : ∀ k ≥ r,
      (∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r k t) ^ 2 =
        (((k + r).factorial : ℝ) / ((k - r).factorial : ℝ)) * (fourierLegendreCoeff f k) ^ 2 := by
    intro k hk; have hibp := ibp_weighted_legendre hk hg_ac hg_int hg_meas; rw [hg0] at hibp
    rw [integral_orthonormalAssocLegendre_mul_rpow (G := G) (g_r := g r)
        (fun _ ht ↦ Set.indicator_of_mem ht _), ← hibp, fourierLegendreCoeff_def,
      show (∫ t in (-1 : ℝ)..1, f t * (orthonormalLegendre k).eval t) =
        Real.sqrt ((k : ℝ) + 1 / 2) * ∫ t in (-1 : ℝ)..1, f t * (Polynomial.legendre k).eval t by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t
        rw [orthonormalLegendre_eval]; ring]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq,
      one_pow, one_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))]
  rw [← summable_nat_add_iff (2 * r)]
  have hsumm_G : Summable (fun m : ℕ ↦
      2 ^ r * (∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r (m + 2 * r) t) ^ 2) := by
    refine (summable_of_sum_range_le (c := ∫ t in (-1 : ℝ)..1, (G t) ^ 2)
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_).mul_left (2 ^ r)
    have hsub : (Finset.range N).image (· + 2 * r) ⊆ Finset.Icc r (N + 2 * r) := by
      intro x hx; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_image (f := fun k ↦
        (∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r k t) ^ 2)
        (g := (· + 2 * r)) (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      (bessel_orthonormalAssocLegendre hG2 (N + 2 * r))
  refine hsumm_G.of_nonneg_of_le
    (fun m ↦ mul_nonneg (wienerWeight_pos _ _ _).le (by positivity)) fun m ↦ ?_
  let k := m + 2 * r
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  change wienerWeight 2 (r : ℝ) k * |fourierLegendreCoeff f k| ^ 2 ≤
    2 ^ r * (∫ t in (-1 : ℝ)..1, G t * orthonormalAssocLegendre r k t) ^ 2
  rw [wienerWeight_def, max_eq_right hk1, Real.rpow_mul (by positivity), Real.rpow_two,
    Real.rpow_two, Real.rpow_natCast, ← pow_mul, sq_abs, hcoeff_rel k (by omega)]
  have hfac := factorial_div_ge_two_pow_mul_pow (by omega : 2 * r ≤ k)
  rw [show (k : ℝ) ^ (2 * r) * (fourierLegendreCoeff f k) ^ 2 =
      2 ^ r * ((1 / 2 : ℝ) ^ r * (k : ℝ) ^ (2 * r)) * (fourierLegendreCoeff f k) ^ 2 by
      rw [← mul_assoc, ← mul_pow]; norm_num, mul_assoc (2 ^ r)]
  gcongr

end Papers.arxiv_2506_11529
