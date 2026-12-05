module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Eshima, Luc Deike, Howard A. Stone,
   "Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems",
   arXiv:2511.00672, https://arxiv.org/abs/2511.00672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00672.BurgersProfile
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.OrderClosed

/-!
# Spatial Derivative Suprema and Blowup Rates for Similarity Profiles

This module formalizes the global derivative bounds, exact attainment points, suprema, and
pre-shock blowup rates for the cubic similarity profile and its affine spatial rescalings from
Eshima, Deike, and Stone (`arXiv:2511.00672`, Section 5).

## Main declarations

* **First-derivative supremum (`eq:first_deriv`)**: `abs_deriv_cubicProfile_le_one`,
  `deriv_cubicProfile_zero`, `abs_deriv_cubicProfile_zero`, `abs_deriv_cubicProfile_eq_one_iff`,
  `bddAbove_range_abs_deriv_cubicProfile`, `isGreatest_range_abs_deriv_cubicProfile`, and
  `sSup_range_abs_deriv_cubicProfile`, establishing $\sup_\xi |F'(\xi)| = 1$ attained uniquely at
  the shock center $\xi = 0$.
* **Second-derivative sharp supremum (`eq:second_deriv`)**: `cubicSecondDeriv_poly_identity`,
  `abs_iteratedDeriv_two_cubicProfile_le`, `cubicInflectionXi`, `cubicProfile_cubicInflectionXi`,
  `abs_iteratedDeriv_two_cubicProfile_cubicInflectionXi`,
  `abs_iteratedDeriv_two_cubicProfile_eq_iff`,
  `isGreatest_range_abs_iteratedDeriv_two_cubicProfile`,
  `sSup_range_abs_iteratedDeriv_two_cubicProfile`, `iteratedDeriv_two_cubicProfile_zero`, and
  `strictMonoOn_sSup_abs_iteratedDeriv_two_cubicProfile`, proving
  $\sup_\xi |F''(\xi)| = \frac{25\sqrt{15}}{108} K^{1/2}$ attained at
  $\xi = \pm \frac{16}{15\sqrt{15 K}}$ and strictly increasing in $K > 0$.
* **Affine rescalings and time-dependent blowup laws**: `hasDerivAt_rescaledCubic`,
  `hasDerivAt_deriv_rescaledCubic`, `iteratedDeriv_two_rescaledCubic`,
  `isGreatest_abs_deriv_rescaledCubic`, `sSup_range_abs_deriv_rescaledCubic`,
  `isGreatest_abs_iteratedDeriv_two_rescaledCubic`,
  `sSup_range_abs_iteratedDeriv_two_rescaledCubic`, `similarity_firstDeriv_factor`,
  `abs_similarity_firstDeriv_factor`, `similarity_secondDeriv_factor`,
  `abs_similarity_secondDeriv_factor`, together with the pre-shock spatial-profile blowup
  formulas `sSup_range_abs_deriv_similaritySpatialProfile` ($(t_* - t)^{-1}$),
  `sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile` ($(t_* - t)^{-5/2}$), their
  vanishing for $e_i = 0$, and divergence `tendsto_sSup_abs_deriv_similaritySpatialProfile` /
  `tendsto_sSup_abs_iteratedDeriv_two_similaritySpatialProfile` as $t \to t_*^-$.

## Source correspondence

* `main.tex`, Section 5 (`sec:corollaries`, lines 258–273):
  `eq:first_deriv` and `eq:second_deriv`.

## Formalization Notes

None in Section 5 (`sec:corollaries`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2511_00672

/-! ### 1. First-derivative maximum and supremum of `cubicProfile K` -/

section FirstDerivMaximum

/-- For `K > 0`, the derivative of `cubicProfile K` is strictly negative everywhere on `ℝ`. -/
theorem deriv_cubicProfile_neg {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    deriv (cubicProfile K) ξ < 0 := by
  rw [deriv_cubicProfile hK ξ]
  have hden : 0 < 1 + 3 * K * (cubicProfile K ξ) ^ 2 := by positivity
  linarith [inv_pos.mpr hden]

/-- For `K > 0`, `deriv (cubicProfile K) ξ` is bounded below by `-1`. -/
theorem neg_one_le_deriv_cubicProfile {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    -1 ≤ deriv (cubicProfile K) ξ := by
  rw [deriv_cubicProfile hK ξ]
  have hden : 1 ≤ 1 + 3 * K * (cubicProfile K ξ) ^ 2 := by
    have hnonneg : 0 ≤ 3 * K * (cubicProfile K ξ) ^ 2 := by positivity
    linarith
  have hinv : (1 + 3 * K * (cubicProfile K ξ) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hden
  linarith

/-- For `K > 0`, `deriv (cubicProfile K)` is an even function of `ξ`. -/
theorem deriv_cubicProfile_neg_arg {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    deriv (cubicProfile K) (-ξ) = deriv (cubicProfile K) ξ := by
  rw [deriv_cubicProfile hK (-ξ), deriv_cubicProfile hK ξ, cubicProfile_neg hK ξ, neg_sq]

/-- Global first-derivative bound `|F'(ξ)| ≤ 1` for `cubicProfile K` (`K > 0`). -/
theorem abs_deriv_cubicProfile_le_one {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    |deriv (cubicProfile K) ξ| ≤ 1 := by
  rw [abs_of_neg (deriv_cubicProfile_neg hK ξ)]
  linarith [neg_one_le_deriv_cubicProfile hK ξ]

/-- At the shock center `ξ = 0`, `deriv (cubicProfile K) 0 = -1` for `K > 0`. -/
@[simp]
theorem deriv_cubicProfile_zero {K : ℝ} (hK : 0 < K) :
    deriv (cubicProfile K) 0 = -1 := by
  rw [deriv_cubicProfile hK 0, cubicProfile_zero hK]
  norm_num

/-- At the shock center `ξ = 0`, `|deriv (cubicProfile K) 0| = 1` for `K > 0`. -/
theorem abs_deriv_cubicProfile_zero {K : ℝ} (hK : 0 < K) :
    |deriv (cubicProfile K) 0| = 1 := by
  rw [deriv_cubicProfile_zero hK]
  norm_num

/-- For `K > 0`, `|deriv (cubicProfile K) ξ| = 1` if and only if `ξ = 0`. -/
theorem abs_deriv_cubicProfile_eq_one_iff {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    |deriv (cubicProfile K) ξ| = 1 ↔ ξ = 0 := by
  constructor
  · intro h
    rw [abs_of_neg (deriv_cubicProfile_neg hK ξ), deriv_cubicProfile hK ξ, neg_neg] at h
    have hden : 0 < 1 + 3 * K * (cubicProfile K ξ) ^ 2 := by positivity
    have hinv : 1 + 3 * K * (cubicProfile K ξ) ^ 2 = 1 := by
      simpa using congrArg Inv.inv h
    have hsq : (cubicProfile K ξ) ^ 2 = 0 := by nlinarith
    have hy : cubicProfile K ξ = 0 := sq_eq_zero_iff.mp hsq
    rw [cubicProfile_eq_iff hK] at hy
    linarith
  · rintro rfl
    exact abs_deriv_cubicProfile_zero hK

/-- The range of `ξ ↦ |deriv (cubicProfile K) ξ|` is bounded above for `K > 0`. -/
theorem bddAbove_range_abs_deriv_cubicProfile {K : ℝ} (hK : 0 < K) :
    BddAbove (Set.range fun ξ ↦ |deriv (cubicProfile K) ξ|) :=
  ⟨1, by rintro _ ⟨ξ, rfl⟩; exact abs_deriv_cubicProfile_le_one hK ξ⟩

/-- `1` is the greatest element of `Set.range (fun ξ ↦ |deriv (cubicProfile K) ξ|)` for `K > 0`. -/
theorem isGreatest_range_abs_deriv_cubicProfile {K : ℝ} (hK : 0 < K) :
    IsGreatest (Set.range fun ξ ↦ |deriv (cubicProfile K) ξ|) 1 :=
  ⟨⟨0, abs_deriv_cubicProfile_zero hK⟩,
    by rintro _ ⟨ξ, rfl⟩; exact abs_deriv_cubicProfile_le_one hK ξ⟩

/-- Global first-derivative supremum `sSup (Set.range fun ξ ↦ |deriv (cubicProfile K) ξ|) = 1`. -/
theorem sSup_range_abs_deriv_cubicProfile {K : ℝ} (hK : 0 < K) :
    sSup (Set.range fun ξ ↦ |deriv (cubicProfile K) ξ|) = 1 :=
  (isGreatest_range_abs_deriv_cubicProfile hK).csSup_eq

end FirstDerivMaximum

/-! ### 2. Second-derivative sharp maximum and supremum of `cubicProfile K` -/

section SecondDerivMaximum

/-- At the shock center `ξ = 0`, the second derivative of `cubicProfile K` vanishes. -/
@[simp]
theorem iteratedDeriv_two_cubicProfile_zero {K : ℝ} (hK : 0 < K) :
    iteratedDeriv 2 (cubicProfile K) 0 = 0 := by
  rw [iteratedDeriv_two_cubicProfile hK 0, cubicProfile_zero hK]
  ring

/-- For `K > 0`, `iteratedDeriv 2 (cubicProfile K)` is an odd function of `ξ`. -/
theorem iteratedDeriv_two_cubicProfile_neg_arg {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    iteratedDeriv 2 (cubicProfile K) (-ξ) = -iteratedDeriv 2 (cubicProfile K) ξ := by
  rw [iteratedDeriv_two_cubicProfile hK (-ξ), iteratedDeriv_two_cubicProfile hK ξ,
    cubicProfile_neg hK ξ]
  ring

/-- Algebraic factorization underlying the sharp `25 * √15 / 108` second-derivative bound for
`t = 3 * K * F(ξ) ^ 2 ≥ 0`. -/
theorem cubicSecondDeriv_poly_identity (t : ℝ) :
    3125 * (1 + t) ^ 6 - 46656 * t =
      (5 * t - 1) ^ 2 * (125 * t ^ 4 + 800 * t ^ 3 + 2190 * t ^ 2 + 3344 * t + 3125) := by
  ring

private lemma cubicSecondDeriv_poly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 3125 * (1 + t) ^ 6 - 46656 * t := by
  rw [cubicSecondDeriv_poly_identity t]
  have h1 : 0 ≤ (5 * t - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 125 * t ^ 4 + 800 * t ^ 3 + 2190 * t ^ 2 + 3344 * t + 3125 := by positivity
  exact mul_nonneg h1 h2

private lemma cubicSecondDeriv_const_sq (K : ℝ) (hK : 0 ≤ K) :
    ((25 * Real.sqrt 15 / 108) * Real.sqrt K) ^ 2 = (3125 / 3888 : ℝ) * K := by
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hK]
  ring

private lemma cubicSecondDeriv_sq_eq {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 =
      12 * K * (3 * K * (cubicProfile K ξ) ^ 2) /
        (1 + 3 * K * (cubicProfile K ξ) ^ 2) ^ 6 := by
  rw [iteratedDeriv_two_cubicProfile hK ξ, div_pow, ← pow_mul]
  ring

/-- Global second-derivative bound `|F''(ξ)| ≤ (25 * Real.sqrt 15 / 108) * Real.sqrt K` for
`K > 0`. -/
theorem abs_iteratedDeriv_two_cubicProfile_le {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    |iteratedDeriv 2 (cubicProfile K) ξ| ≤ (25 * Real.sqrt 15 / 108) * Real.sqrt K := by
  let C : ℝ := (25 * Real.sqrt 15 / 108) * Real.sqrt K
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  let y : ℝ := cubicProfile K ξ
  let t : ℝ := 3 * K * y ^ 2
  have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
  have h1t_pos : 0 < 1 + t := by linarith
  have hsq_val : (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 = 12 * K * t / (1 + t) ^ 6 :=
    cubicSecondDeriv_sq_eq hK ξ
  have hdiff :
      C ^ 2 - (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 =
        K * (3125 * (1 + t) ^ 6 - 46656 * t) / (3888 * (1 + t) ^ 6) := by
    rw [show C ^ 2 = (3125 / 3888 : ℝ) * K from cubicSecondDeriv_const_sq K hK.le, hsq_val]
    have hden : (1 + t) ^ 6 ≠ 0 := (pow_pos h1t_pos 6).ne'
    field_simp [hden]
    ring
  have hpoly : 0 ≤ 3125 * (1 + t) ^ 6 - 46656 * t := cubicSecondDeriv_poly_nonneg ht_nonneg
  have hden_pos : 0 < 3888 * (1 + t) ^ 6 := by positivity
  have hsq_le : (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 ≤ C ^ 2 := by
    have h0 : 0 ≤ C ^ 2 - (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg hK.le hpoly) hden_pos.le
    linarith
  rw [← sq_abs (iteratedDeriv 2 (cubicProfile K) ξ)] at hsq_le
  exact (abs_le_of_sq_le_sq' hsq_le hC_nonneg).2

/-- Negative similarity coordinate `ξ = -16 / (15 * √(15 * K))` at which `|F''(ξ)|` attains its
global maximum. -/
def cubicInflectionXi (K : ℝ) : ℝ :=
  -(16 / (15 * Real.sqrt (15 * K)))

/-- Definitional unfolding of `cubicInflectionXi`. -/
theorem cubicInflectionXi_def (K : ℝ) :
    cubicInflectionXi K = -(16 / (15 * Real.sqrt (15 * K))) :=
  rfl

/-- Evaluation formula for `cubicInflectionXi`. -/
@[simp, grind =]
theorem cubicInflectionXi_apply (K : ℝ) :
    cubicInflectionXi K = -(16 / (15 * Real.sqrt (15 * K))) :=
  rfl

/-- For `K > 0`, `cubicInflectionXi K` is strictly negative. -/
theorem cubicInflectionXi_neg {K : ℝ} (hK : 0 < K) :
    cubicInflectionXi K < 0 := by
  rw [cubicInflectionXi_apply]
  have hs : 0 < Real.sqrt (15 * K) := Real.sqrt_pos.mpr (by positivity)
  linarith [div_pos (by norm_num : (0 : ℝ) < 16) (mul_pos (by norm_num : (0 : ℝ) < 15) hs)]

/-- Exact profile value `cubicProfile K (cubicInflectionXi K) = (Real.sqrt (15 * K))⁻¹` for
`K > 0`. -/
theorem cubicProfile_cubicInflectionXi {K : ℝ} (hK : 0 < K) :
    cubicProfile K (cubicInflectionXi K) = (Real.sqrt (15 * K))⁻¹ := by
  rw [cubicProfile_eq_iff hK, cubicInflectionXi_apply]
  let s : ℝ := Real.sqrt (15 * K)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 15 * K := Real.sq_sqrt (by positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  change -(s⁻¹ + K * (s⁻¹) ^ 3) = -(16 / (15 * s))
  calc -(s⁻¹ + K * (s⁻¹) ^ 3)
      = -(s⁻¹ * (1 + K / s ^ 2)) := by ring
    _ = -(s⁻¹ * (1 + K / (15 * K))) := by rw [hs_sq]
    _ = -(16 / (15 * s)) := by field_simp [hs_ne, hK.ne']; ring

/-- Exact profile value at `-cubicInflectionXi K` for `K > 0`. -/
theorem cubicProfile_neg_cubicInflectionXi {K : ℝ} (hK : 0 < K) :
    cubicProfile K (-cubicInflectionXi K) = -(Real.sqrt (15 * K))⁻¹ := by
  rw [cubicProfile_neg hK, cubicProfile_cubicInflectionXi hK]

/-- Exact second derivative at `cubicInflectionXi K` for `K > 0`. -/
theorem iteratedDeriv_two_cubicProfile_cubicInflectionXi {K : ℝ} (hK : 0 < K) :
    iteratedDeriv 2 (cubicProfile K) (cubicInflectionXi K) =
      -((25 * Real.sqrt 15 / 108) * Real.sqrt K) := by
  rw [iteratedDeriv_two_cubicProfile hK, cubicProfile_cubicInflectionXi hK]
  have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have hs15K_eq : Real.sqrt (15 * K) = Real.sqrt 15 * Real.sqrt K :=
    Real.sqrt_mul (by norm_num) K
  have h15_sq : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hK_sq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
  have hsq : ((Real.sqrt (15 * K))⁻¹) ^ 2 = (15 * K)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hden : 1 + 3 * K * (15 * K)⁻¹ = (6 / 5 : ℝ) := by
    field_simp [hK.ne']
    norm_num
  rw [hden, hs15K_eq]
  have hK_sub : K = (Real.sqrt K) ^ 2 := hK_sq.symm
  have h15_sub : (15 : ℝ) = (Real.sqrt 15) ^ 2 := h15_sq.symm
  calc -6 * K * (Real.sqrt 15 * Real.sqrt K)⁻¹ / (6 / 5 : ℝ) ^ 3
      = -(125 / 36 : ℝ) * ((Real.sqrt K) ^ 2 * (Real.sqrt 15 * Real.sqrt K)⁻¹) := by
          rw [← hK_sub]
          ring
    _ = -(125 / 36 : ℝ) * (Real.sqrt K * (Real.sqrt 15)⁻¹) := by
          field_simp [hs15, hsK]
    _ = -((25 * Real.sqrt 15 / 108) * Real.sqrt K) := by
          have hrat : (Real.sqrt 15)⁻¹ = Real.sqrt 15 / 15 := by
            field_simp [hs15]
            exact h15_sq.symm
          rw [hrat]
          ring

/-- Exact second derivative at `-cubicInflectionXi K` for `K > 0`. -/
theorem iteratedDeriv_two_cubicProfile_neg_cubicInflectionXi {K : ℝ} (hK : 0 < K) :
    iteratedDeriv 2 (cubicProfile K) (-cubicInflectionXi K) =
      (25 * Real.sqrt 15 / 108) * Real.sqrt K := by
  rw [iteratedDeriv_two_cubicProfile_neg_arg hK,
    iteratedDeriv_two_cubicProfile_cubicInflectionXi hK, neg_neg]

/-- Attainment of the sharp second-derivative bound at `cubicInflectionXi K`. -/
theorem abs_iteratedDeriv_two_cubicProfile_cubicInflectionXi {K : ℝ} (hK : 0 < K) :
    |iteratedDeriv 2 (cubicProfile K) (cubicInflectionXi K)| =
      (25 * Real.sqrt 15 / 108) * Real.sqrt K := by
  rw [iteratedDeriv_two_cubicProfile_cubicInflectionXi hK, abs_neg,
    abs_of_nonneg (by positivity)]

/-- Uniqueness of the two second-derivative extremizers `±cubicInflectionXi K` for `K > 0`. -/
theorem abs_iteratedDeriv_two_cubicProfile_eq_iff {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    |iteratedDeriv 2 (cubicProfile K) ξ| = (25 * Real.sqrt 15 / 108) * Real.sqrt K ↔
      ξ = cubicInflectionXi K ∨ ξ = -cubicInflectionXi K := by
  constructor
  · intro heq
    let C : ℝ := (25 * Real.sqrt 15 / 108) * Real.sqrt K
    let y : ℝ := cubicProfile K ξ
    let t : ℝ := 3 * K * y ^ 2
    have h1t_pos : 0 < 1 + t := by dsimp [t]; positivity
    have hsq_eq : (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 = C ^ 2 := by
      rw [← sq_abs, heq]
    have hsq_val : (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 = 12 * K * t / (1 + t) ^ 6 :=
      cubicSecondDeriv_sq_eq hK ξ
    have hdiff :
        C ^ 2 - (iteratedDeriv 2 (cubicProfile K) ξ) ^ 2 =
          K * (3125 * (1 + t) ^ 6 - 46656 * t) / (3888 * (1 + t) ^ 6) := by
      rw [show C ^ 2 = (3125 / 3888 : ℝ) * K from cubicSecondDeriv_const_sq K hK.le, hsq_val]
      have hden : (1 + t) ^ 6 ≠ 0 := (pow_pos h1t_pos 6).ne'
      field_simp [hden]
      ring
    have hzero : K * (3125 * (1 + t) ^ 6 - 46656 * t) / (3888 * (1 + t) ^ 6) = 0 := by
      rw [← hdiff, hsq_eq, sub_self]
    have hden_ne : 3888 * (1 + t) ^ 6 ≠ 0 := by positivity
    have hnum_zero : K * (3125 * (1 + t) ^ 6 - 46656 * t) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hden_ne
    have hpoly_zero : 3125 * (1 + t) ^ 6 - 46656 * t = 0 :=
      (mul_eq_zero.mp hnum_zero).resolve_left hK.ne'
    rw [cubicSecondDeriv_poly_identity t] at hpoly_zero
    have hpos_fac : 0 < 125 * t ^ 4 + 800 * t ^ 3 + 2190 * t ^ 2 + 3344 * t + 3125 := by
      have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
      positivity
    have h5t : (5 * t - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hpoly_zero).resolve_right hpos_fac.ne'
    have ht_val : t = 1 / 5 := by linarith [sq_eq_zero_iff.mp h5t]
    have hy_sq : y ^ 2 = ((Real.sqrt (15 * K))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      dsimp [t] at ht_val
      field_simp [hK.ne'] at ht_val ⊢
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_pos | hy_neg
    · left
      have hspec := cubicProfile_spec hK ξ
      have hinf := cubicProfile_spec hK (cubicInflectionXi K)
      change -(y + K * y ^ 3) = ξ at hspec
      rw [cubicProfile_cubicInflectionXi hK] at hinf
      rw [hy_pos] at hspec
      linarith
    · right
      have hspec := cubicProfile_spec hK ξ
      have hinf := cubicProfile_spec hK (-cubicInflectionXi K)
      change -(y + K * y ^ 3) = ξ at hspec
      rw [cubicProfile_neg_cubicInflectionXi hK] at hinf
      rw [hy_neg] at hspec
      linarith
  · rintro (rfl | rfl)
    · exact abs_iteratedDeriv_two_cubicProfile_cubicInflectionXi hK
    · rw [iteratedDeriv_two_cubicProfile_neg_cubicInflectionXi hK, abs_of_nonneg (by positivity)]

/-- The range of `ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|` is bounded above for `K > 0`. -/
theorem bddAbove_range_abs_iteratedDeriv_two_cubicProfile {K : ℝ} (hK : 0 < K) :
    BddAbove (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|) :=
  ⟨(25 * Real.sqrt 15 / 108) * Real.sqrt K,
    by rintro _ ⟨ξ, rfl⟩; exact abs_iteratedDeriv_two_cubicProfile_le hK ξ⟩

/-- `(25 * Real.sqrt 15 / 108) * Real.sqrt K` is the greatest element of
`Set.range (fun ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|)` for `K > 0`. -/
theorem isGreatest_range_abs_iteratedDeriv_two_cubicProfile {K : ℝ} (hK : 0 < K) :
    IsGreatest (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|)
      ((25 * Real.sqrt 15 / 108) * Real.sqrt K) :=
  ⟨⟨cubicInflectionXi K, abs_iteratedDeriv_two_cubicProfile_cubicInflectionXi hK⟩,
    by rintro _ ⟨ξ, rfl⟩; exact abs_iteratedDeriv_two_cubicProfile_le hK ξ⟩

/-- Sharp global second-derivative supremum for `cubicProfile K` (`K > 0`). -/
theorem sSup_range_abs_iteratedDeriv_two_cubicProfile {K : ℝ} (hK : 0 < K) :
    sSup (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|) =
      (25 * Real.sqrt 15 / 108) * Real.sqrt K :=
  (isGreatest_range_abs_iteratedDeriv_two_cubicProfile hK).csSup_eq

/-- `(25 * Real.sqrt 15 / 108) * Real.sqrt K` is also the signed maximum of
`iteratedDeriv 2 (cubicProfile K)`, attained at `-cubicInflectionXi K`. -/
theorem isGreatest_range_iteratedDeriv_two_cubicProfile {K : ℝ} (hK : 0 < K) :
    IsGreatest (Set.range fun ξ ↦ iteratedDeriv 2 (cubicProfile K) ξ)
      ((25 * Real.sqrt 15 / 108) * Real.sqrt K) :=
  ⟨⟨-cubicInflectionXi K, iteratedDeriv_two_cubicProfile_neg_cubicInflectionXi hK⟩,
    by
      rintro _ ⟨ξ, rfl⟩
      exact (le_abs_self _).trans (abs_iteratedDeriv_two_cubicProfile_le hK ξ)⟩

/-- Signed global second-derivative supremum for `cubicProfile K` (`K > 0`). -/
theorem sSup_range_iteratedDeriv_two_cubicProfile {K : ℝ} (hK : 0 < K) :
    sSup (Set.range fun ξ ↦ iteratedDeriv 2 (cubicProfile K) ξ) =
      (25 * Real.sqrt 15 / 108) * Real.sqrt K :=
  (isGreatest_range_iteratedDeriv_two_cubicProfile hK).csSup_eq

/-- Strict monotonicity in `K > 0` of the second-derivative supremum (so fitting the second-
derivative prefactor uniquely determines `K`). -/
theorem sSup_range_abs_iteratedDeriv_two_cubicProfile_lt {K₁ K₂ : ℝ}
    (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    sSup (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K₁) ξ|) <
      sSup (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K₂) ξ|) := by
  have hK₂ : 0 < K₂ := hK₁.trans hK
  rw [sSup_range_abs_iteratedDeriv_two_cubicProfile hK₁,
    sSup_range_abs_iteratedDeriv_two_cubicProfile hK₂]
  have hc : 0 < 25 * Real.sqrt 15 / 108 := by positivity
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hK₁.le hK) hc

/-- `K ↦ sSup (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|)` is strictly monotone on
`(0, ∞)`. -/
theorem strictMonoOn_sSup_abs_iteratedDeriv_two_cubicProfile :
    StrictMonoOn (fun K : ℝ ↦ sSup (Set.range fun ξ ↦ |iteratedDeriv 2 (cubicProfile K) ξ|))
      (Set.Ioi 0) :=
  fun _ hK₁ _ _ hlt ↦ sSup_range_abs_iteratedDeriv_two_cubicProfile_lt hK₁ hlt

end SecondDerivMaximum

/-! ### 3. Affine spatial rescaling and time-dependent pre-shock blowup rates -/

section RescaledCubicAndBlowup

/-- An affine spatial rescaling `x ↦ base + A * cubicProfile K ((x - shift) / B)` is $C^\infty$
on `ℝ` for `K > 0`. -/
theorem contDiff_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ base + A * cubicProfile K ((x - shift) / B)) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x - shift) / B) :=
    (contDiff_id.sub contDiff_const).div_const B
  exact contDiff_const.add (contDiff_const.mul ((contDiff_cubicProfile hK).comp hlin))

/-- Exact pointwise `HasDerivAt` for an affine spatial rescaling of `cubicProfile K`. -/
theorem hasDerivAt_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) (x : ℝ) :
    HasDerivAt (fun y ↦ base + A * cubicProfile K ((y - shift) / B))
      ((A / B) * deriv (cubicProfile K) ((x - shift) / B)) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ (y - shift) / B) B⁻¹ x := by
    have h := ((hasDerivAt_id x).sub_const shift).div_const B
    simpa [one_div] using h
  have hF : HasDerivAt (cubicProfile K) (deriv (cubicProfile K) ((x - shift) / B))
      ((x - shift) / B) :=
    ((contDiff_cubicProfile hK).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp := (((hF.comp x harg).const_mul A).const_add base)
  refine hcomp.congr_deriv ?_
  ring

/-- Exact first derivative of an affine spatial rescaling of `cubicProfile K`. -/
theorem deriv_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) (x : ℝ) :
    deriv (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x =
      (A / B) * deriv (cubicProfile K) ((x - shift) / B) :=
  (hasDerivAt_rescaledCubic hK x).deriv

/-- Exact `HasDerivAt` of the first derivative of an affine spatial rescaling of
`cubicProfile K`. -/
theorem hasDerivAt_deriv_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) (x : ℝ) :
    HasDerivAt (deriv (fun y ↦ base + A * cubicProfile K ((y - shift) / B)))
      ((A / B ^ 2) * iteratedDeriv 2 (cubicProfile K) ((x - shift) / B)) x := by
  have hfun : deriv (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) =
      fun y ↦ (A / B) * deriv (cubicProfile K) ((y - shift) / B) :=
    funext (deriv_rescaledCubic hK)
  rw [hfun]
  have harg : HasDerivAt (fun y : ℝ ↦ (y - shift) / B) B⁻¹ x := by
    have h := ((hasDerivAt_id x).sub_const shift).div_const B
    simpa [one_div] using h
  have hd2 : HasDerivAt (deriv (cubicProfile K))
      (iteratedDeriv 2 (cubicProfile K) ((x - shift) / B)) ((x - shift) / B) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_cubicProfile hK ((x - shift) / B)).deriv ▸
      (hasDerivAt_deriv_cubicProfile hK ((x - shift) / B))
  have hcomp := (hd2.comp x harg).const_mul (A / B)
  refine hcomp.congr_deriv ?_
  ring

/-- Exact second derivative `iteratedDeriv 2` of an affine spatial rescaling of
`cubicProfile K`. -/
theorem iteratedDeriv_two_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x =
      (A / B ^ 2) * iteratedDeriv 2 (cubicProfile K) ((x - shift) / B) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_rescaledCubic hK x).deriv

/-- Boundedness above for `|deriv|` of an affine spatial rescaling of `cubicProfile K`. -/
theorem bddAbove_range_abs_deriv_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) :
    BddAbove (Set.range fun x ↦ |deriv (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x|) :=
  ⟨|A / B|, by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [deriv_rescaledCubic hK x, abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (abs_deriv_cubicProfile_le_one hK ((x - shift) / B))
        (abs_nonneg (A / B))⟩

/-- `|A / B|` is the greatest element of the range of `|deriv|` of an affine spatial rescaling of
`cubicProfile K`. -/
theorem isGreatest_abs_deriv_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) :
    IsGreatest
      (Set.range fun x ↦ |deriv (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x|)
      |A / B| := by
  refine ⟨⟨shift, ?_⟩, ?_⟩
  · dsimp only
    rw [deriv_rescaledCubic hK shift, sub_self, zero_div, abs_mul,
      abs_deriv_cubicProfile_zero hK, mul_one]
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [deriv_rescaledCubic hK x, abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (abs_deriv_cubicProfile_le_one hK ((x - shift) / B))
        (abs_nonneg (A / B))

/-- Global first-derivative supremum for an affine spatial rescaling of `cubicProfile K`. -/
theorem sSup_range_abs_deriv_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) :
    sSup (Set.range fun x ↦ |deriv (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x|) =
      |A / B| :=
  (isGreatest_abs_deriv_rescaledCubic hK).csSup_eq

/-- Boundedness above for `|iteratedDeriv 2|` of an affine spatial rescaling of
`cubicProfile K`. -/
theorem bddAbove_range_abs_iteratedDeriv_two_rescaledCubic {A B shift base K : ℝ} (hK : 0 < K) :
    BddAbove
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x|) :=
  ⟨|A / B ^ 2| * ((25 * Real.sqrt 15 / 108) * Real.sqrt K), by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [iteratedDeriv_two_rescaledCubic hK x, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDeriv_two_cubicProfile_le hK ((x - shift) / B))
      (abs_nonneg (A / B ^ 2))⟩

/-- `|A / B ^ 2| * ((25 * Real.sqrt 15 / 108) * Real.sqrt K)` is the greatest element of the
range of `|iteratedDeriv 2|` of an affine spatial rescaling of `cubicProfile K`. -/
theorem isGreatest_abs_iteratedDeriv_two_rescaledCubic {A B shift base K : ℝ}
    (hB : B ≠ 0) (hK : 0 < K) :
    IsGreatest
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x|)
      (|A / B ^ 2| * ((25 * Real.sqrt 15 / 108) * Real.sqrt K)) := by
  refine ⟨⟨shift + B * cubicInflectionXi K, ?_⟩, ?_⟩
  · have harg : ((shift + B * cubicInflectionXi K) - shift) / B = cubicInflectionXi K := by
      field_simp [hB]
      ring
    dsimp only
    rw [iteratedDeriv_two_rescaledCubic hK _, harg, abs_mul,
      abs_iteratedDeriv_two_cubicProfile_cubicInflectionXi hK]
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [iteratedDeriv_two_rescaledCubic hK x, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDeriv_two_cubicProfile_le hK ((x - shift) / B))
      (abs_nonneg (A / B ^ 2))

/-- Global second-derivative supremum for an affine spatial rescaling of `cubicProfile K`. -/
theorem sSup_range_abs_iteratedDeriv_two_rescaledCubic {A B shift base K : ℝ}
    (hB : B ≠ 0) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ base + A * cubicProfile K ((y - shift) / B)) x|) =
      |A / B ^ 2| * ((25 * Real.sqrt 15 / 108) * Real.sqrt K) :=
  (isGreatest_abs_iteratedDeriv_two_rescaledCubic hB hK).csSup_eq

/-- Pre-shock first-derivative scaling ratio identity for `t < tStar` and `c ≠ 0`. -/
theorem similarity_firstDeriv_factor {tStar t e_i c : ℝ} (ht : t < tStar) (hc : c ≠ 0) :
    (e_i * (tStar - t) ^ (1 / 2 : ℝ)) / (c * (tStar - t) ^ (3 / 2 : ℝ)) =
      (e_i * c⁻¹) / (tStar - t) := by
  have hτ : 0 < tStar - t := sub_pos.mpr ht
  have h12 : (tStar - t) ^ (1 / 2 : ℝ) * (tStar - t) = (tStar - t) ^ (3 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (tStar - t)]
    rw [← Real.rpow_add hτ]
    norm_num
  have hp : (tStar - t) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  rw [← h12]
  field_simp [hc, hτ.ne', hp]

/-- Absolute first-derivative blowup prefactor `|e_i * c⁻¹| / (tStar - t)` for `t < tStar` and
`c ≠ 0`. -/
theorem abs_similarity_firstDeriv_factor {tStar t e_i c : ℝ} (ht : t < tStar) (hc : c ≠ 0) :
    |(e_i * (tStar - t) ^ (1 / 2 : ℝ)) / (c * (tStar - t) ^ (3 / 2 : ℝ))| =
      |e_i * c⁻¹| / (tStar - t) := by
  rw [similarity_firstDeriv_factor ht hc, abs_div, abs_of_pos (sub_pos.mpr ht)]

/-- Pre-shock second-derivative scaling ratio identity for `t < tStar` and `c ≠ 0`. -/
theorem similarity_secondDeriv_factor {tStar t e_i c : ℝ} (ht : t < tStar) (hc : c ≠ 0) :
    (e_i * (tStar - t) ^ (1 / 2 : ℝ)) / (c * (tStar - t) ^ (3 / 2 : ℝ)) ^ 2 =
      (e_i * c⁻¹ ^ 2) / (tStar - t) ^ (5 / 2 : ℝ) := by
  have hτ : 0 < tStar - t := sub_pos.mpr ht
  have hsq : ((tStar - t) ^ (3 / 2 : ℝ)) ^ 2 = (tStar - t) ^ (3 : ℝ) := by
    rw [sq, ← Real.rpow_add hτ]
    norm_num
  have hmul : (tStar - t) ^ (1 / 2 : ℝ) * (tStar - t) ^ (5 / 2 : ℝ) = (tStar - t) ^ (3 : ℝ) := by
    rw [← Real.rpow_add hτ]
    norm_num
  have hp3 : (tStar - t) ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  have hp5 : (tStar - t) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  rw [mul_pow, hsq]
  field_simp [hc, hp3, hp5]
  calc e_i * (tStar - t) ^ (1 / 2 : ℝ) * (tStar - t) ^ (5 / 2 : ℝ)
      = e_i * ((tStar - t) ^ (1 / 2 : ℝ) * (tStar - t) ^ (5 / 2 : ℝ)) := by ring
    _ = e_i * (tStar - t) ^ (3 : ℝ) := by rw [hmul]

/-- Absolute second-derivative blowup prefactor `|e_i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2)` for
`t < tStar` and `c ≠ 0`. -/
theorem abs_similarity_secondDeriv_factor {tStar t e_i c : ℝ} (ht : t < tStar) (hc : c ≠ 0) :
    |(e_i * (tStar - t) ^ (1 / 2 : ℝ)) / (c * (tStar - t) ^ (3 / 2 : ℝ)) ^ 2| =
      |e_i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ) := by
  have hpos : 0 < (tStar - t) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  rw [similarity_secondDeriv_factor ht hc, abs_div, abs_of_pos hpos]

private lemma similaritySpatialProfile_eq_rescaled
    (fStar_i xStar tStar lam c K e_i t : ℝ) :
    (fun y : ℝ ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
        e_i) =
      fun y : ℝ ↦ fStar_i + (e_i * (tStar - t) ^ (1 / 2 : ℝ)) *
        cubicProfile K ((y - (xStar + lam * (tStar - t))) / (c * (tStar - t) ^ (3 / 2 : ℝ))) :=
  funext fun y ↦ by ring_nf

private lemma similarityScale_ne_zero {tStar t c : ℝ} (ht : t < tStar) (hc : c ≠ 0) :
    c * (tStar - t) ^ (3 / 2 : ℝ) ≠ 0 :=
  mul_ne_zero hc (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).ne'

/-- Exact spatial `HasDerivAt` of a component of the self-similar shock-formation profile at fixed
pre-shock time `t < tStar`. -/
theorem hasDerivAt_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) (x : ℝ) :
    HasDerivAt
      (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
        e_i)
      (((e_i * c⁻¹) / (tStar - t)) *
        deriv (cubicProfile K)
          ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ)))) x := by
  rw [similaritySpatialProfile_eq_rescaled]
  have hd := hasDerivAt_rescaledCubic
    (A := e_i * (tStar - t) ^ (1 / 2 : ℝ)) (B := c * (tStar - t) ^ (3 / 2 : ℝ))
    (shift := xStar + lam * (tStar - t)) (base := fStar_i) hK x
  rwa [similarity_firstDeriv_factor ht hc,
    show x - (xStar + lam * (tStar - t)) = x - xStar - lam * (tStar - t) by ring] at hd

/-- Exact spatial `iteratedDeriv 2` of a component of the self-similar shock-formation profile at
fixed pre-shock time `t < tStar`. -/
theorem iteratedDeriv_two_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) (x : ℝ) :
    iteratedDeriv 2
      (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
        e_i) x =
      ((e_i * c⁻¹ ^ 2) / (tStar - t) ^ (5 / 2 : ℝ)) *
        iteratedDeriv 2 (cubicProfile K)
          ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) := by
  rw [similaritySpatialProfile_eq_rescaled]
  rw [iteratedDeriv_two_rescaledCubic hK x, similarity_secondDeriv_factor ht hc,
    show x - (xStar + lam * (tStar - t)) = x - xStar - lam * (tStar - t) by ring]

/-- Attainment and upper bound for the spatial first derivative of the self-similar shock-formation
profile at pre-shock time `t < tStar`. -/
theorem isGreatest_abs_deriv_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    IsGreatest
      (Set.range fun x ↦
        |deriv (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          e_i) x|)
      (|e_i * c⁻¹| / (tStar - t)) := by
  rw [similaritySpatialProfile_eq_rescaled]
  simpa only [abs_similarity_firstDeriv_factor ht hc] using
    isGreatest_abs_deriv_rescaledCubic (A := e_i * (tStar - t) ^ (1 / 2 : ℝ))
      (B := c * (tStar - t) ^ (3 / 2 : ℝ)) (shift := xStar + lam * (tStar - t))
      (base := fStar_i) hK

/-- Pre-shock first-derivative blowup law: for `t < tStar`, `c ≠ 0`, and `K > 0`, the spatial
supremum of `|∂_x f_i|` equals `|e_i * c⁻¹| / (tStar - t)`. -/
theorem sSup_range_abs_deriv_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          e_i) x|) =
      |e_i * c⁻¹| / (tStar - t) :=
  (isGreatest_abs_deriv_similaritySpatialProfile ht hc hK).csSup_eq

/-- Attainment and upper bound for the spatial second derivative of the self-similar
shock-formation profile at pre-shock time `t < tStar`. -/
theorem isGreatest_abs_iteratedDeriv_two_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    IsGreatest
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          e_i) x|)
      ((|e_i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ)) *
        ((25 * Real.sqrt 15 / 108) * Real.sqrt K)) := by
  rw [similaritySpatialProfile_eq_rescaled]
  have hB := similarityScale_ne_zero ht hc
  simpa only [abs_similarity_secondDeriv_factor ht hc] using
    isGreatest_abs_iteratedDeriv_two_rescaledCubic
      (A := e_i * (tStar - t) ^ (1 / 2 : ℝ)) (B := c * (tStar - t) ^ (3 / 2 : ℝ))
      (shift := xStar + lam * (tStar - t)) (base := fStar_i) hB hK

/-- Pre-shock second-derivative blowup law: for `t < tStar`, `c ≠ 0`, and `K > 0`, the spatial
supremum of `|∂_x^2 f_i|` equals
`(|e_i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2)) * ((25 * Real.sqrt 15 / 108) * Real.sqrt K)`. -/
theorem sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          e_i) x|) =
      (|e_i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ)) *
        ((25 * Real.sqrt 15 / 108) * Real.sqrt K) :=
  (isGreatest_abs_iteratedDeriv_two_similaritySpatialProfile ht hc hK).csSup_eq

/-- Power-notation variant of `sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile` with
`K ^ (1 / 2 : ℝ)`. -/
theorem sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile_rpow
    {fStar_i xStar tStar lam c K e_i t : ℝ}
    (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          e_i) x|) =
      (|e_i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ)) *
        ((25 * Real.sqrt 15 / 108) * K ^ (1 / 2 : ℝ)) := by
  rw [sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile ht hc hK, Real.sqrt_eq_rpow K]

/-- When `e_i = 0`, the spatial first-derivative supremum of the leading-order similarity profile
vanishes. -/
theorem sSup_range_abs_deriv_similaritySpatialProfile_of_zero
    {fStar_i xStar tStar lam c K t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          (0 : ℝ)) x|) = 0 := by
  rw [sSup_range_abs_deriv_similaritySpatialProfile ht hc hK]
  simp

/-- When `e_i = 0`, the spatial second-derivative supremum of the leading-order similarity profile
vanishes. -/
theorem sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile_of_zero
    {fStar_i xStar tStar lam c K t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
          cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
          (0 : ℝ)) x|) = 0 := by
  rw [sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile ht hc hK]
  simp

private lemma tendsto_tStar_sub_nhdsLT (tStar : ℝ) :
    Tendsto (fun t : ℝ ↦ tStar - t) (𝓝[<] tStar) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ tStar - t) := continuous_const.sub continuous_id
    simpa [sub_self] using (hcont.continuousAt (x := tStar)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < tStar)
    exact sub_pos.mpr ht

/-- As `t → tStar⁻`, the spatial first-derivative supremum diverges to `+∞` whenever `e_i ≠ 0`. -/
theorem tendsto_sSup_abs_deriv_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i : ℝ}
    (hc : c ≠ 0) (hK : 0 < K) (he : e_i ≠ 0) :
    Tendsto
      (fun t ↦ sSup
        (Set.range fun x ↦
          |deriv (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
            cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
            e_i) x|))
      (𝓝[<] tStar) atTop := by
  have heq :
      (fun t ↦ sSup
        (Set.range fun x ↦
          |deriv (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
            cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
            e_i) x|)) =ᶠ[𝓝[<] tStar]
      fun t ↦ |e_i * c⁻¹| * (tStar - t)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < tStar)
    rw [sSup_range_abs_deriv_similaritySpatialProfile ht hc hK, div_eq_mul_inv]
  have hinv : Tendsto (fun t : ℝ ↦ (tStar - t)⁻¹) (𝓝[<] tStar) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_tStar_sub_nhdsLT tStar)
  have hcoef : 0 < |e_i * c⁻¹| := abs_pos.mpr (mul_ne_zero he (inv_ne_zero hc))
  exact (Tendsto.const_mul_atTop hcoef hinv).congr' heq.symm

/-- As `t → tStar⁻`, the spatial second-derivative supremum diverges to `+∞` whenever `e_i ≠ 0`. -/
theorem tendsto_sSup_abs_iteratedDeriv_two_similaritySpatialProfile
    {fStar_i xStar tStar lam c K e_i : ℝ}
    (hc : c ≠ 0) (hK : 0 < K) (he : e_i ≠ 0) :
    Tendsto
      (fun t ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
            cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
            e_i) x|))
      (𝓝[<] tStar) atTop := by
  let C : ℝ := |e_i * c⁻¹ ^ 2| * ((25 * Real.sqrt 15 / 108) * Real.sqrt K)
  have heq :
      (fun t ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ fStar_i + (tStar - t) ^ (1 / 2 : ℝ) *
            cubicProfile K ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
            e_i) x|)) =ᶠ[𝓝[<] tStar]
      fun t ↦ C * ((tStar - t) ^ (5 / 2 : ℝ))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < tStar)
    rw [sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile ht hc hK, div_eq_mul_inv]
    dsimp [C]
    ring
  have hsub := tendsto_tStar_sub_nhdsLT tStar
  have hrpow : Tendsto (fun t : ℝ ↦ (tStar - t) ^ (5 / 2 : ℝ)) (𝓝[<] tStar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun u : ℝ ↦ u ^ (5 / 2 : ℝ)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
      have h0 : ((0 : ℝ) ^ (5 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
      have hlim := (hcont.continuousAt (x := 0)).tendsto.comp
        (tendsto_nhdsWithin_iff.mp hsub).1
      simpa [Function.comp_def, h0] using hlim
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < tStar)
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  have hinv : Tendsto (fun t : ℝ ↦ ((tStar - t) ^ (5 / 2 : ℝ))⁻¹) (𝓝[<] tStar) atTop :=
    tendsto_inv_nhdsGT_zero.comp hrpow
  have hcoef : 0 < C := by
    have h1 : 0 < |e_i * c⁻¹ ^ 2| :=
      abs_pos.mpr (mul_ne_zero he (pow_ne_zero 2 (inv_ne_zero hc)))
    have h2 : 0 < (25 * Real.sqrt 15 / 108) * Real.sqrt K := by
      have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
      have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
      positivity
    exact mul_pos h1 h2
  exact (Tendsto.const_mul_atTop hcoef hinv).congr' heq.symm

end RescaledCubicAndBlowup

end Papers.arxiv_2511_00672

end

end
