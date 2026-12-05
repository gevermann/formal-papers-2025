module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor Asymptotic Expansions, Consistency Remarks, and MinMod Smooth Realization

Formalization of the smooth Taylor remainder helpers, Section 4.1 consistency remarks
(`remark2` and `caremark`), and the Section 3 MinMod smooth-profile realization from S. Sahu,
E. Macca, and R. Samala, *"Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws
with Relaxed Source Term"* (`arXiv:2510.08134`,
`manuscript.tex`).

## Main declarations

* **Smooth Taylor remainder and scaling helpers**: `taylor_remainder_isBigO_zero`,
  `taylor_order2_isBigO_zero`, `taylor_order3_isBigO_zero`,
  `taylor_order2_shift_isBigO_nhdsWithin`, `taylor_order3_shift_isBigO_nhdsWithin`,
  `taylor_order4_shift_isBigO_nhdsWithin`, `differentiableAt_shift_mul_isBigO_nhdsWithin`,
  `isBigO_mul_dx_of_isBigO`, `isBigO_div_dx_of_isBigO`.
* **Half-grid and slope asymptotic expansions**: `taylor_right_half_isBigO`,
  `taylor_left_half_isBigO`, `deriv_shift_half_isBigO`, `iteratedDeriv_two_shift_isBigO`,
  `slope_right_half_isBigO`, `slope_left_half_isBigO`, `midpoint_reconstruction_isBigO`,
  `central_diff_half_isBigO`, `slope_diff_second_deriv_isBigO`.
* **MinMod smooth-profile realization**: `minmodGridSlope`, `minmodGridSlope_def`,
  `minmodGridSlope_zero_dx`, `minmodGridSlope_const`, `minmodGridSlope_affine`,
  `minmodGridSlope_div_eq_minmod_forwardDiff_backwardDiff`,
  `minmodGridSlope_smooth_expansion_of_mul_pos`, `minmodGridSlope_smooth_expansion_of_mul_neg`,
  `exists_minmodGridSlope_smooth_expansion`.

## Source correspondence

Anchored to `manuscript.tex`:

* Section 3 (`\eqref{eq:minmod}`): `minmodGridSlope`,
  `minmodGridSlope_div_eq_minmod_forwardDiff_backwardDiff`,
  `exists_minmodGridSlope_smooth_expansion`.
* Section 4.1, Remark `\label{remark2}` (`\eqref{18}`): `taylor_right_half_isBigO`,
  `taylor_left_half_isBigO`, `slope_right_half_isBigO`, `slope_left_half_isBigO`.
* Section 4.1, Remark `\label{caremark}` (`\eqref{17}`): `midpoint_reconstruction_isBigO`,
  `central_diff_half_isBigO`, `slope_diff_second_deriv_isBigO`.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_08134

open Filter Set NumericalAnalysis.FiniteVolume
open scoped Asymptotics Topology

/-! ### 1. Smooth Taylor Remainder Helpers -/

section TaylorHelpers

private lemma taylorWithinEval_Icc_zero_one_eq {g : ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ (n + 1) g) (t : ℝ) :
    taylorWithinEval g n (Icc 0 1) 0 t =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * t ^ k) * iteratedDeriv k g 0 := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [sub_zero, smul_eq_mul,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_le (by exact_mod_cast hk'.trans (Nat.le_succ n))).contDiffAt
      (left_mem_Icc.mpr zero_le_one)]

/-- General Taylor remainder estimate of order `n + 1` at `0` for `C^{n+1}` scalar functions,
proved via `exists_taylor_mean_remainder_bound`. -/
theorem taylor_remainder_isBigO_zero {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    (fun h : ℝ ↦
      f h - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound (a := 0) (b := 1) (n := n) (f := f)
    hf.contDiffOn
  have hg : ContDiff ℝ (n + 1) (fun t : ℝ ↦ f (-t)) := hf.comp contDiff_neg
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound (a := 0) (b := 1) (n := n) hg.contDiffOn
  refine Asymptotics.isBigO_iff.mpr ⟨max (max C₁ C₂) 0, ?_⟩
  filter_upwards
    [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with h hh
  rcases le_total 0 h with hh0 | hh0
  · have hb := hC₁ h ⟨hh0, hh.2⟩
    rw [taylorWithinEval_Icc_zero_one_eq hf h, sub_zero] at hb
    refine hb.trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0 _)]
    exact mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ 0))
      (pow_nonneg hh0 _)
  · have hb := hC₂ (-h) ⟨neg_nonneg.mpr hh0, by linarith [hh.1]⟩
    rw [taylorWithinEval_Icc_zero_one_eq hg (-h), sub_zero, neg_neg] at hb
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * (-h) ^ k) * iteratedDeriv k (fun t : ℝ ↦ f (-t)) 0 =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, neg_eq_neg_one_mul h, mul_pow]
        have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [show ((k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ k * h ^ k)) *
            ((-1 : ℝ) ^ k * iteratedDeriv k f 0) =
            ((k.factorial : ℝ)⁻¹ * h ^ k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              iteratedDeriv k f 0 by ring, hsq, mul_one]
    rw [hsum] at hb
    refine hb.trans ?_
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonpos hh0]
    exact mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ 0))
      (pow_nonneg (neg_nonneg.mpr hh0) _)

private lemma iteratedDeriv_comp_add_mul {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ k f) (x c : ℝ) :
    iteratedDeriv k (fun dx : ℝ ↦ f (x + c * dx)) 0 = c ^ k * iteratedDeriv k f x := by
  have hadd : ContDiff ℝ k (fun y : ℝ ↦ f (x + y)) := hf.comp (contDiff_const.add contDiff_id)
  have h1 := congrFun (iteratedDeriv_comp_const_mul hadd c) 0
  have h2 := congrFun (iteratedDeriv_comp_const_add k f x) 0
  change iteratedDeriv k (fun dx : ℝ ↦ f (x + c * dx)) 0 =
    c ^ k * iteratedDeriv k (fun y : ℝ ↦ f (x + y)) (c * 0) at h1
  rw [h1, mul_zero, h2, add_zero]

private lemma taylor_order_shift_isBigO_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) (x c : ℝ) :
    (fun dx : ℝ ↦
      f (x + c * dx) -
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * (c * dx) ^ k) * iteratedDeriv k f x)
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ (n + 1)) := by
  have hg : ContDiff ℝ (n + 1 : ℕ) (fun dx : ℝ ↦ f (x + c * dx)) :=
    hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  refine (taylor_remainder_isBigO_zero hg).congr_left fun dx ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : (k : ℕ) ≤ n + 1 :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n)
  rw [iteratedDeriv_comp_add_mul (hf.of_le (m := k) (by exact_mod_cast hkn)) x c, mul_pow]
  ring

/-- Second-order Taylor remainder estimate at `x` for `C^2` functions on `ℝ`. -/
theorem taylor_order2_isBigO_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    (fun h : ℝ ↦ f (x + h) - (f x + deriv f x * h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  refine (taylor_order_shift_isBigO_zero (n := 1) hf x 1).congr_left fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
    one_mul, iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Third-order Taylor remainder estimate at `x` for `C^3` functions on `ℝ`. -/
theorem taylor_order3_isBigO_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ f (x + h) - (f x + deriv f x * h + (1 / 2) * iteratedDeriv 2 f x * h ^ 2))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  refine (taylor_order_shift_isBigO_zero (n := 2) hf x 1).congr_left fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, mul_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Second-order Taylor expansion along scaled shifts `x + c * dx` as `dx → 0⁺`. -/
theorem taylor_order2_shift_isBigO_nhdsWithin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x c : ℝ) :
    (fun dx : ℝ ↦ f (x + c * dx) - (f x + c * deriv f x * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  refine ((taylor_order_shift_isBigO_zero (n := 1) hf x c).mono
    (nhdsWithin_le_nhds (s := Ioi 0))).congr_left fun dx ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
    iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Third-order Taylor expansion along scaled shifts `x + c * dx` as `dx → 0⁺`. -/
theorem taylor_order3_shift_isBigO_nhdsWithin {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x c : ℝ) :
    (fun dx : ℝ ↦
      f (x + c * dx) -
        (f x + c * deriv f x * dx + (1 / 2) * c ^ 2 * iteratedDeriv 2 f x * dx ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  refine ((taylor_order_shift_isBigO_zero (n := 2) hf x c).mono
    (nhdsWithin_le_nhds (s := Ioi 0))).congr_left fun dx ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Fourth-order Taylor expansion along scaled shifts `x + c * dx` as `dx → 0⁺`. -/
theorem taylor_order4_shift_isBigO_nhdsWithin {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x c : ℝ) :
    (fun dx : ℝ ↦
      f (x + c * dx) -
        (f x + c * deriv f x * dx +
          (1 / 2) * c ^ 2 * iteratedDeriv 2 f x * dx ^ 2 +
          (1 / 6) * c ^ 3 * iteratedDeriv 3 f x * dx ^ 3))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 4) := by
  refine ((taylor_order_shift_isBigO_zero (n := 3) hf x c).mono
    (nhdsWithin_le_nhds (s := Ioi 0))).congr_left fun dx ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, inv_one, pow_zero,
    pow_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- First-order continuity increment `(A (x + c * dx) - A x) * dx = O(dx^2)` as `dx → 0⁺` for
functions differentiable at `x`. -/
theorem differentiableAt_shift_mul_isBigO_nhdsWithin {A : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ A x) (c : ℝ) :
    (fun dx : ℝ ↦ (A (x + c * dx) - A x) * dx) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hsub : (fun y : ℝ ↦ A y - A x) =O[𝓝 x] (fun y : ℝ ↦ y - x) :=
    (hA.hasDerivAt.isLittleO.isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (deriv A x))).congr_left fun y ↦ by simp only [smul_eq_mul]; ring
  have htend : Tendsto (fun dx : ℝ ↦ x + c * dx) (𝓝 0) (𝓝 x) := by
    simpa using (by fun_prop : Continuous fun dx : ℝ ↦ x + c * dx).tendsto 0
  have hshift : (fun dx : ℝ ↦ A (x + c * dx) - A x) =O[𝓝 0] (fun dx : ℝ ↦ dx) :=
    (hsub.comp_tendsto htend).trans (((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx) (𝓝 0)
      ).const_mul_left c).congr_left fun dx ↦ by simp [Function.comp_apply])
  exact ((hshift.mono (nhdsWithin_le_nhds (s := Ioi 0))).mul
    (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx) (𝓝[>] 0))).congr_right fun dx ↦ by ring

/-- Multiplying an `O(dx ^ k)` function by `dx` as `dx → 0⁺` yields an `O(dx ^ (k + 1))`
estimate. -/
theorem isBigO_mul_dx_of_isBigO {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ k)) :
    (fun dx : ℝ ↦ f dx * dx) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (k + 1)) :=
  (hf.mul (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx) (𝓝[>] 0))).congr_right fun dx ↦
    pow_succ dx k

/-- Dividing an `O(dx ^ (k + 1))` function by `dx` as `dx → 0⁺` yields an `O(dx ^ k)`
estimate. -/
theorem isBigO_div_dx_of_isBigO {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (k + 1))) :
    (fun dx : ℝ ↦ f dx / dx) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ k) := by
  refine (hf.mul (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx⁻¹) (𝓝[>] 0))).congr'
    (Filter.Eventually.of_forall fun dx ↦ (div_eq_mul_inv (f dx) dx).symm) ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  rw [pow_succ, mul_assoc, mul_inv_cancel₀ hdx.ne', mul_one]

end TaylorHelpers

/-! ### 2. Half-Grid and Slope Asymptotic Expansions -/

section ConsistencyRemarks

/-- Third-order Taylor expansion of `u (x + dx / 2)` about `x` as `dx → 0⁺`. -/
theorem taylor_right_half_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    (fun dx : ℝ ↦
      u (x + dx / 2) -
        (u x + (1 / 2) * deriv u x * dx + (1 / 8) * iteratedDeriv 2 u x * dx ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
  (taylor_order3_shift_isBigO_nhdsWithin hu x (1 / 2)).congr_left fun dx ↦ by
    rw [show x + (1 / 2 : ℝ) * dx = x + dx / 2 by ring]; ring_nf

/-- Third-order Taylor expansion of `u (x - dx / 2)` about `x` as `dx → 0⁺`. -/
theorem taylor_left_half_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    (fun dx : ℝ ↦
      u (x - dx / 2) -
        (u x - (1 / 2) * deriv u x * dx + (1 / 8) * iteratedDeriv 2 u x * dx ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
  (taylor_order3_shift_isBigO_nhdsWithin hu x (-(1 / 2))).congr_left fun dx ↦ by
    rw [show x + -(1 / 2 : ℝ) * dx = x - dx / 2 by ring]; ring_nf

/-- Second-order Taylor expansion of `deriv u (x + c * dx)` about `x` as `dx → 0⁺`. -/
theorem deriv_shift_half_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x c : ℝ) :
    (fun dx : ℝ ↦ deriv u (x + c * dx) - (deriv u x + c * iteratedDeriv 2 u x * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hu' : ContDiff ℝ 2 (deriv u) := hu.deriv' (n := 2)
  refine (taylor_order2_shift_isBigO_nhdsWithin hu' x c).congr_left fun dx ↦ ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Second-order Taylor expansion of `iteratedDeriv 2 u (x + c * dx)` about `x` as `dx → 0⁺`. -/
theorem iteratedDeriv_two_shift_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (x c : ℝ) :
    (fun dx : ℝ ↦
      iteratedDeriv 2 u (x + c * dx) - (iteratedDeriv 2 u x + c * iteratedDeriv 3 u x * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hu2 : ContDiff ℝ 2 (iteratedDeriv 2 u) := by
    rw [iteratedDeriv_eq_iterate]
    exact hu.iterate_deriv' 2 2
  refine (taylor_order2_shift_isBigO_nhdsWithin hu2 x c).congr_left fun dx ↦ ?_
  rw [← iteratedDeriv_succ (f := u) (n := 2)]

/-- Second-order expansion of the discrete slope `uPrime dx (x + dx / 2) / dx` around `x` as
`dx → 0⁺`. -/
theorem slope_right_half_isBigO {u A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ 3 u) (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx : ℝ ↦
      uPrime dx (x + dx / 2) / dx - (deriv u (x + dx / 2) + A (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      uPrime dx (x + dx / 2) / dx - (deriv u x + (A x + (1 / 2) * iteratedDeriv 2 u x) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hd := (deriv_shift_half_isBigO hu x (1 / 2)).congr_left fun dx ↦ by
    rw [show x + (1 / 2 : ℝ) * dx = x + dx / 2 by ring]
  have hAd := (differentiableAt_shift_mul_isBigO_nhdsWithin hA (1 / 2)).congr_left fun dx ↦ by
    rw [show x + (1 / 2 : ℝ) * dx = x + dx / 2 by ring]
  exact ((hp.add hd).add hAd).congr_left fun dx ↦ by ring

/-- Second-order expansion of the discrete slope `uPrime dx (x - dx / 2) / dx` around `x` as
`dx → 0⁺`. -/
theorem slope_left_half_isBigO {u A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ 3 u) (hA : DifferentiableAt ℝ A x)
    (hm : (fun dx : ℝ ↦
      uPrime dx (x - dx / 2) / dx - (deriv u (x - dx / 2) + A (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      uPrime dx (x - dx / 2) / dx - (deriv u x + (A x - (1 / 2) * iteratedDeriv 2 u x) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hd := (deriv_shift_half_isBigO hu x (-(1 / 2))).congr_left fun dx ↦ by
    rw [show x + -(1 / 2 : ℝ) * dx = x - dx / 2 by ring]
  have hAd :=
    (differentiableAt_shift_mul_isBigO_nhdsWithin hA (-(1 / 2))).congr_left fun dx ↦ by
      rw [show x + -(1 / 2 : ℝ) * dx = x - dx / 2 by ring]
  exact ((hm.add hd).add hAd).congr_left fun dx ↦ by ring

/-- Third-order midpoint cell-average reconstruction identity from staggered values and slopes. -/
theorem midpoint_reconstruction_isBigO {u A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ 3 u) (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx : ℝ ↦
      uPrime dx (x + dx / 2) / dx - (deriv u (x + dx / 2) + A (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2))
    (hm : (fun dx : ℝ ↦
      uPrime dx (x - dx / 2) / dx - (deriv u (x - dx / 2) + A (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      (1 / 2) * (u (x - dx / 2) + u (x + dx / 2)) +
        (1 / 8) * (uPrime dx (x - dx / 2) - uPrime dx (x + dx / 2)) - u x)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hval := ((taylor_left_half_isBigO hu x).add (taylor_right_half_isBigO hu x)).const_mul_left
    (1 / 2 : ℝ)
  have hsp : (fun dx : ℝ ↦
      (uPrime dx (x - dx / 2) - uPrime dx (x + dx / 2)) + iteratedDeriv 2 u x * dx ^ 2)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    have hdiff := isBigO_mul_dx_of_isBigO
      ((slope_left_half_isBigO hu hA hm).sub (slope_right_half_isBigO hu hA hp))
    refine hdiff.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
    field_simp [hdx.ne']; ring
  refine (hval.add (hsp.const_mul_left (1 / 8 : ℝ))).congr_left fun dx ↦ ?_
  ring

/-- Second-order centered difference approximation of `deriv u x` using half-step shifts
`x ± dx / 2`. -/
theorem central_diff_half_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    (fun dx : ℝ ↦ (u (x + dx / 2) - u (x - dx / 2)) / dx - deriv u x)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hdiff := isBigO_div_dx_of_isBigO
    ((taylor_right_half_isBigO hu x).sub (taylor_left_half_isBigO hu x))
  refine hdiff.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  field_simp [hdx.ne']; ring

/-- First-order approximation of `iteratedDeriv 2 u x` by the scaled slope difference
`(uPrime dx (x + dx / 2) - uPrime dx (x - dx / 2)) / dx ^ 2`. -/
theorem slope_diff_second_deriv_isBigO {u A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ 3 u) (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx : ℝ ↦
      uPrime dx (x + dx / 2) / dx - (deriv u (x + dx / 2) + A (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2))
    (hm : (fun dx : ℝ ↦
      uPrime dx (x - dx / 2) / dx - (deriv u (x - dx / 2) + A (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2)) :
    (fun dx : ℝ ↦
      (uPrime dx (x + dx / 2) - uPrime dx (x - dx / 2)) / dx ^ 2 - iteratedDeriv 2 u x)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) := by
  have hdiff := isBigO_div_dx_of_isBigO
    ((slope_right_half_isBigO hu hA hp).sub (slope_left_half_isBigO hu hA hm))
  refine hdiff.congr' ?_ (Filter.Eventually.of_forall fun dx ↦ by simp)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  field_simp [hdx.ne']; ring

end ConsistencyRemarks

/-! ### 3. MinMod Smooth-Profile Realization -/

section MinmodRealization

/-- MinMod-limited cell difference `minmod (u (y + dx) - u y) (u y - u (y - dx))` on a uniform
grid of spacing `dx`. -/
def minmodGridSlope (u : ℝ → ℝ) (dx y : ℝ) : ℝ :=
  minmod (u (y + dx) - u y) (u y - u (y - dx))

/-- Unfolding identity for `minmodGridSlope`. -/
theorem minmodGridSlope_def (u : ℝ → ℝ) (dx y : ℝ) :
    minmodGridSlope u dx y = minmod (u (y + dx) - u y) (u y - u (y - dx)) := by rfl

/-- At zero grid spacing `dx = 0`, `minmodGridSlope` vanishes identically. -/
@[simp, grind =]
theorem minmodGridSlope_zero_dx (u : ℝ → ℝ) (y : ℝ) : minmodGridSlope u 0 y = 0 := by
  simp [minmodGridSlope_def]

/-- On a constant profile, `minmodGridSlope` vanishes identically. -/
@[simp]
theorem minmodGridSlope_const (c dx y : ℝ) :
    minmodGridSlope (fun _ : ℝ ↦ c) dx y = 0 := by
  simp [minmodGridSlope_def]

/-- On an affine profile `z ↦ m * z + b`, `minmodGridSlope` evaluates to `m * dx`. -/
theorem minmodGridSlope_affine (m b dx y : ℝ) :
    minmodGridSlope (fun z : ℝ ↦ m * z + b) dx y = m * dx := by
  rw [minmodGridSlope_def,
    show m * (y + dx) + b - (m * y + b) = m * dx by ring,
    show m * y + b - (m * (y - dx) + b) = m * dx by ring,
    minmod_self]

/-- For `0 < dx`, the divided MinMod slope `minmodGridSlope u dx y / dx` equals `minmod` of the
forward and backward finite differences of `j ↦ u (y + cellCenter dx j)`. -/
theorem minmodGridSlope_div_eq_minmod_forwardDiff_backwardDiff (u : ℝ → ℝ) {dx : ℝ}
    (hdx : 0 < dx) (y : ℝ) :
    minmodGridSlope u dx y / dx =
      minmod
        (forwardDiff dx (fun j ↦ u (y + cellCenter dx j)) 0)
        (backwardDiff dx (fun j ↦ u (y + cellCenter dx j)) 0) := by
  rw [minmodGridSlope_def, ← minmod_div_of_pos hdx,
    forwardDiff_def, backwardDiff_def, cellCenter_def, cellCenter_def, cellCenter_def]
  simp [div_eq_inv_mul, sub_eq_add_neg]

private lemma uniform_taylor3_remainder_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    ∃ M ≥ 0, ∀ y ∈ Icc (x - 1) (x + 1), ∀ h ∈ Icc (-1 : ℝ) 1,
      |u (y + h) - (u y + deriv u y * h + (1 / 2) * iteratedDeriv 2 u y * h ^ 2)| ≤
        M * |h| ^ 3 := by
  have hcont3 : Continuous (iteratedDeriv 3 u) := hu.continuous_iteratedDeriv 3 le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := x - 2) (b := x + 2)).bddAbove_image
    (f := fun z ↦ ‖iteratedDeriv 3 u z‖) hcont3.norm.continuousOn
  refine ⟨max C 0 / 6, by positivity, fun y hy h hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · have hne : y ≠ y + h := fun heq ↦ hh0 (by linarith)
    obtain ⟨x', hx', hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := u) (x := y + h) (x₀ := y) (n := 2)
        hne hu.contDiffOn
    have hx'mem : x' ∈ Icc (x - 2) (x + 2) := by
      rcases Set.mem_uIcc.mp (Ioo_subset_Icc_self hx') with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith only [hy.1, hh.1, h1], by linarith only [hy.2, hh.2, h2]⟩
      · exact ⟨by linarith only [hy.1, hh.1, h1], by linarith only [hy.2, hh.2, h2]⟩
    have htay : taylorWithinEval u 2 (uIcc y (y + h)) y (y + h) =
        u y + deriv u y * h + (1 / 2) * iteratedDeriv 2 u y * h ^ 2 := by
      rw [taylor_within_apply]
      have hsub : ∀ k ≤ 2, iteratedDerivWithin k u (uIcc y (y + h)) y = iteratedDeriv k u y :=
        fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
          (hu.of_le (by exact_mod_cast hk.trans (by decide : 2 ≤ 3))).contDiffAt
          left_mem_uIcc
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        add_sub_cancel_left, hsub 0 (by decide), hsub 1 (by decide), hsub 2 (by decide),
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
        Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, smul_eq_mul,
        iteratedDeriv_zero, iteratedDeriv_one]
      ring
    rw [htay, add_sub_cancel_left] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow,
      show ((2 + 1 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial],
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hCx' : |iteratedDeriv 3 u x'| ≤ max C 0 :=
      (hC ⟨x', hx'mem, rfl⟩).trans (le_max_left C 0)
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCx' (pow_nonneg (abs_nonneg h) 3))
      (by norm_num : (0 : ℝ) ≤ 6)
    linarith only [hmul]

private lemma fwd_bwd_shift_bounds {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x c : ℝ) :
    ∃ M ≥ 0, ∀ dx ∈ Ioo (0 : ℝ) (min 1 (1 / (|c| + 1))),
      |(u (x + c * dx + dx) - u (x + c * dx)) / dx -
        (deriv u (x + c * dx) + (1 / 2) * iteratedDeriv 2 u (x + c * dx) * dx)| ≤ M * dx ^ 2 ∧
      |(u (x + c * dx) - u (x + c * dx - dx)) / dx -
        (deriv u (x + c * dx) - (1 / 2) * iteratedDeriv 2 u (x + c * dx) * dx)| ≤
        M * dx ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := uniform_taylor3_remainder_bound hu x
  refine ⟨M, hM0, fun dx hdx ↦ ?_⟩
  have hdx0 : 0 < dx := hdx.1
  have hdx1 : dx ≤ 1 := (hdx.2.trans_le (min_le_left _ _)).le
  have hcdx : |c * dx| ≤ 1 := by
    have hmul : (|c| + 1) * dx < 1 := (lt_div_iff₀' (by positivity)).mp
      (hdx.2.trans_le (min_le_right _ _))
    rw [abs_mul, abs_of_pos hdx0]
    exact (mul_le_mul_of_nonneg_right (by linarith only) hdx0.le).trans hmul.le
  have hab := abs_le.mp hcdx
  have hy : x + c * dx ∈ Icc (x - 1) (x + 1) :=
    ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hp := hM (x + c * dx) hy dx ⟨by linarith only [hdx0], hdx1⟩
  have hm := hM (x + c * dx) hy (-dx) ⟨by linarith only [hdx1], by linarith only [hdx0]⟩
  rw [abs_of_pos hdx0] at hp; rw [abs_neg, abs_of_pos hdx0] at hm
  refine ⟨?_, ?_⟩
  · have heq : (u (x + c * dx + dx) - u (x + c * dx)) / dx -
        (deriv u (x + c * dx) + (1 / 2) * iteratedDeriv 2 u (x + c * dx) * dx) =
        (u (x + c * dx + dx) - (u (x + c * dx) + deriv u (x + c * dx) * dx +
          (1 / 2) * iteratedDeriv 2 u (x + c * dx) * dx ^ 2)) / dx := by
      field_simp [hdx0.ne']; ring
    rw [heq, abs_div, abs_of_pos hdx0, div_le_iff₀ hdx0]; exact hp.trans_eq (by ring)
  · have heq : (u (x + c * dx) - u (x + c * dx - dx)) / dx -
        (deriv u (x + c * dx) - (1 / 2) * iteratedDeriv 2 u (x + c * dx) * dx) =
        -(u (x + c * dx + -dx) - (u (x + c * dx) + deriv u (x + c * dx) * (-dx) +
          (1 / 2) * iteratedDeriv 2 u (x + c * dx) * (-dx) ^ 2)) / dx := by
      rw [show x + c * dx + -dx = x + c * dx - dx by ring]; field_simp [hdx0.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hdx0, div_le_iff₀ hdx0]; exact hm.trans_eq (by ring)

private lemma minmod_select_of_signs {u1x u2x fwd bwd : ℝ} (hux : u1x ≠ 0) (hu2x : u2x ≠ 0)
    (hfwd_pos : 0 < u1x → 0 < fwd) (hfwd_neg : u1x < 0 → fwd < 0)
    (hbwd_pos : 0 < u1x → 0 < bwd) (hbwd_neg : u1x < 0 → bwd < 0)
    (hlt_pos : 0 < u2x → bwd < fwd) (hlt_neg : u2x < 0 → fwd < bwd) :
    minmod fwd bwd = if 0 < u1x * u2x then bwd else fwd := by
  rw [minmod_def]
  rcases lt_or_gt_of_ne hux with hu1 | hu1 <;> rcases lt_or_gt_of_ne hu2x with hu2 | hu2
  · have hmul := mul_pos_of_neg_of_neg hu1 hu2
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_and.mpr fun h _ ↦ (hfwd_neg hu1).not_gt h)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hfwd_neg hu1, hbwd_neg hu1⟩),
      ite_eq_left_of_eq_true _ _ (eq_true hmul), max_eq_right (hlt_neg hu2).le]
  · have hmul := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hu1.le hu2.le)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_and.mpr fun h _ ↦ (hfwd_neg hu1).not_gt h)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hfwd_neg hu1, hbwd_neg hu1⟩),
      ite_eq_right_of_eq_false _ _ (eq_false hmul), max_eq_left (hlt_pos hu2).le]
  · have hmul := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hu1.le hu2.le)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hfwd_pos hu1, hbwd_pos hu1⟩),
      ite_eq_right_of_eq_false _ _ (eq_false hmul), min_eq_left (hlt_neg hu2).le]
  · have hmul := mul_pos hu1 hu2
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hfwd_pos hu1, hbwd_pos hu1⟩),
      ite_eq_left_of_eq_true _ _ (eq_true hmul), min_eq_right (hlt_pos hu2).le]

private lemma minmodGridSlope_eventually_branch {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x : ℝ}
    (hux : deriv u x ≠ 0) (hu2x : iteratedDeriv 2 u x ≠ 0) (c : ℝ) :
    ∀ᶠ dx : ℝ in 𝓝[>] 0,
      minmodGridSlope u dx (x + c * dx) / dx =
        if 0 < deriv u x * iteratedDeriv 2 u x then
          (u (x + c * dx) - u (x + c * dx - dx)) / dx
        else
          (u (x + c * dx + dx) - u (x + c * dx)) / dx := by
  obtain ⟨M, hM0, hMb⟩ := fwd_bwd_shift_bounds hu x c
  have hcont1 : ContinuousAt (deriv u) x := (hu.deriv' (n := 2)).continuous.continuousAt
  have hcont2 : ContinuousAt (iteratedDeriv 2 u) x :=
    (hu.continuous_iteratedDeriv 2 (by norm_num)).continuousAt
  obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.mem_nhds_iff.mp
    (hcont1 (Metric.ball_mem_nhds (deriv u x) (half_pos (abs_pos.mpr hux))))
  obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.mem_nhds_iff.mp
    (hcont2 (Metric.ball_mem_nhds (iteratedDeriv 2 u x) (half_pos (abs_pos.mpr hu2x))))
  set δ := min (min δ₁ δ₂) 1
  set r₁ := δ / (|c| + 1)
  set r₂ := (|deriv u x| / 2) / ((3 / 2) * |iteratedDeriv 2 u x| + M + 1)
  set r₃ := (|iteratedDeriv 2 u x| / 2) / (2 * M + 1)
  have hrpos : 0 < min 1 (min r₁ (min r₂ r₃)) :=
    lt_min one_pos (lt_min (div_pos (lt_min (lt_min hδ₁ hδ₂) one_pos) (by positivity))
      (lt_min (div_pos (half_pos (abs_pos.mpr hux)) (by positivity))
        (div_pos (half_pos (abs_pos.mpr hu2x)) (by positivity))))
  filter_upwards [Ioo_mem_nhdsGT hrpos] with dx hdx
  have hdx_pos : 0 < dx := hdx.1; have hdx_lt1 : dx < 1 := hdx.2.trans_le (min_le_left _ _)
  have hdx_ltr1 : dx < r₁ := (hdx.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hdx_ltr2 : dx < r₂ :=
    ((hdx.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hdx_ltr3 : dx < r₃ :=
    ((hdx.2.trans_le (min_le_right _ _)).trans_le
      (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨hfwd_b, hbwd_b⟩ := hMb dx ⟨hdx_pos, lt_min hdx_lt1
    (hdx_ltr1.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))⟩
  set y := x + c * dx
  have hcdx_lt : |c * dx| < δ := by
    have hmul : (|c| + 1) * dx < δ := (lt_div_iff₀' (by positivity)).mp hdx_ltr1
    rw [abs_mul, abs_of_pos hdx_pos]
    exact (mul_le_mul_of_nonneg_right (by linarith only) hdx_pos.le).trans_lt hmul
  have hy1 : |deriv u y - deriv u x| < |deriv u x| / 2 := by
    simpa [Real.dist_eq] using hball1 (show dist y x < δ₁ by
      rw [Real.dist_eq, show y - x = c * dx by ring]
      exact hcdx_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hy2 : |iteratedDeriv 2 u y - iteratedDeriv 2 u x| < |iteratedDeriv 2 u x| / 2 := by
    simpa [Real.dist_eq] using hball2 (show dist y x < δ₂ by
      rw [Real.dist_eq, show y - x = c * dx by ring]
      exact hcdx_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hu2y_abs : |iteratedDeriv 2 u y| ≤ (3 / 2) * |iteratedDeriv 2 u x| := by
    linarith only [abs_sub_abs_le_abs_sub (iteratedDeriv 2 u y) (iteratedDeriv 2 u x), hy2]
  have hdx_sq : dx ^ 2 ≤ dx := by
    simpa [sq] using mul_le_mul_of_nonneg_left hdx_lt1.le hdx_pos.le
  have herr_small : (1 / 2) * |iteratedDeriv 2 u y| * dx + M * dx ^ 2 < |deriv u x| / 2 := by
    have h1 : ((3 / 2) * |iteratedDeriv 2 u x| + M + 1) * dx < |deriv u x| / 2 :=
      (lt_div_iff₀' (by positivity)).mp hdx_ltr2
    rw [add_mul, add_mul, one_mul] at h1
    have h2 : (1 / 2) * |iteratedDeriv 2 u y| * dx ≤ (3 / 2) * |iteratedDeriv 2 u x| * dx :=
      mul_le_mul_of_nonneg_right (by linarith only [hu2y_abs, abs_nonneg (iteratedDeriv 2 u x)])
        hdx_pos.le
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hdx_sq hM0, hdx_pos]
  have hdiff_small : 2 * M * dx ^ 2 < (|iteratedDeriv 2 u x| / 2) * dx := by
    have h1 : (2 * M + 1) * dx < |iteratedDeriv 2 u x| / 2 :=
      (lt_div_iff₀' (by positivity)).mp hdx_ltr3
    have hsq : 0 < dx * dx := mul_pos hdx_pos hdx_pos
    have h2 : 2 * M * dx ^ 2 < (2 * M + 1) * dx * dx := by
      linarith only [show 2 * M * dx ^ 2 = 2 * M * (dx * dx) by ring,
        show (2 * M + 1) * dx * dx = 2 * M * (dx * dx) + dx * dx by ring, hsq]
    exact h2.trans (mul_lt_mul_of_pos_right h1 hdx_pos)
  set fwd := (u (y + dx) - u y) / dx; set bwd := (u y - u (y - dx)) / dx
  have hu2y_dx : |(1 / 2) * iteratedDeriv 2 u y * dx| = (1 / 2) * |iteratedDeriv 2 u y| * dx := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hdx_pos]
  have hfwd_close : |fwd - deriv u y| ≤ (1 / 2) * |iteratedDeriv 2 u y| * dx + M * dx ^ 2 := by
    rw [show fwd - deriv u y = (fwd - (deriv u y + (1 / 2) * iteratedDeriv 2 u y * dx)) +
      (1 / 2) * iteratedDeriv 2 u y * dx by ring]
    exact (abs_add_le _ _).trans (by rw [hu2y_dx]; linarith only [hfwd_b])
  have hbwd_close : |bwd - deriv u y| ≤ (1 / 2) * |iteratedDeriv 2 u y| * dx + M * dx ^ 2 := by
    rw [show bwd - deriv u y = (bwd - (deriv u y - (1 / 2) * iteratedDeriv 2 u y * dx)) -
      (1 / 2) * iteratedDeriv 2 u y * dx by ring]
    exact (abs_sub _ _).trans (by rw [hu2y_dx]; linarith only [hbwd_b])
  have hgap : |fwd - bwd - iteratedDeriv 2 u y * dx| ≤ 2 * M * dx ^ 2 := by
    rw [show fwd - bwd - iteratedDeriv 2 u y * dx =
      (fwd - (deriv u y + (1 / 2) * iteratedDeriv 2 u y * dx)) -
      (bwd - (deriv u y - (1 / 2) * iteratedDeriv 2 u y * dx)) by ring]
    exact (abs_sub _ _).trans (by linarith only [hfwd_b, hbwd_b])
  have hy1_pos : 0 < deriv u x → |deriv u x| / 2 < deriv u y := fun hp ↦ by
    rw [abs_of_pos hp] at hy1 ⊢; linarith only [(abs_lt.mp hy1).1]
  have hy1_neg : deriv u x < 0 → deriv u y < -(|deriv u x| / 2) := fun hn ↦ by
    rw [abs_of_neg hn] at hy1 ⊢; linarith only [(abs_lt.mp hy1).2]
  have hy2_pos : 0 < iteratedDeriv 2 u x → |iteratedDeriv 2 u x| / 2 < iteratedDeriv 2 u y :=
    fun hp ↦ by rw [abs_of_pos hp] at hy2 ⊢; linarith only [(abs_lt.mp hy2).1]
  have hy2_neg :
      iteratedDeriv 2 u x < 0 → iteratedDeriv 2 u y < -(|iteratedDeriv 2 u x| / 2) :=
    fun hn ↦ by rw [abs_of_neg hn] at hy2 ⊢; linarith only [(abs_lt.mp hy2).2]
  rw [minmodGridSlope_def, ← minmod_div_of_pos hdx_pos]
  refine minmod_select_of_signs hux hu2x
    (fun hp ↦ by linarith only [(abs_le.mp hfwd_close).1, herr_small, hy1_pos hp])
    (fun hn ↦ by linarith only [(abs_le.mp hfwd_close).2, herr_small, hy1_neg hn])
    (fun hp ↦ by linarith only [(abs_le.mp hbwd_close).1, herr_small, hy1_pos hp])
    (fun hn ↦ by linarith only [(abs_le.mp hbwd_close).2, herr_small, hy1_neg hn])
    (fun hp ↦ by
      have hdxm := mul_lt_mul_of_pos_right (hy2_pos hp) hdx_pos
      linarith only [(abs_le.mp hgap).1, hdiff_small, hdxm])
    (fun hn ↦ by
      have hdxm := mul_lt_mul_of_pos_right (hy2_neg hn) hdx_pos
      linarith only [(abs_le.mp hgap).2, hdiff_small, hdxm])

private lemma minmodGridSlope_shift_isBigO_of_mul_pos {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x : ℝ}
    (hux : deriv u x ≠ 0) (hu2x : iteratedDeriv 2 u x ≠ 0)
    (hmul : 0 < deriv u x * iteratedDeriv 2 u x) (c : ℝ) :
    (fun dx : ℝ ↦
      minmodGridSlope u dx (x + c * dx) / dx -
        (deriv u (x + c * dx) + (-(1 / 2) * iteratedDeriv 2 u (x + c * dx)) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  obtain ⟨M, _, hMb⟩ := fwd_bwd_shift_bounds hu x c
  refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [minmodGridSlope_eventually_branch hu hux hu2x c,
    Ioo_mem_nhdsGT (lt_min one_pos (div_pos one_pos (by positivity : (0 : ℝ) < |c| + 1)))]
    with dx hev hdx
  rw [hev, ite_eq_left_of_eq_true _ _ (eq_true hmul), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg dx)]
  simpa [sub_eq_add_neg, neg_mul] using (hMb dx hdx).2

private lemma minmodGridSlope_shift_isBigO_of_mul_neg {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x : ℝ}
    (hux : deriv u x ≠ 0) (hu2x : iteratedDeriv 2 u x ≠ 0)
    (hmul : deriv u x * iteratedDeriv 2 u x < 0) (c : ℝ) :
    (fun dx : ℝ ↦
      minmodGridSlope u dx (x + c * dx) / dx -
        (deriv u (x + c * dx) + ((1 / 2) * iteratedDeriv 2 u (x + c * dx)) * dx))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  obtain ⟨M, _, hMb⟩ := fwd_bwd_shift_bounds hu x c
  refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [minmodGridSlope_eventually_branch hu hux hu2x c,
    Ioo_mem_nhdsGT (lt_min one_pos (div_pos one_pos (by positivity : (0 : ℝ) < |c| + 1)))]
    with dx hev hdx
  rw [hev, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hmul.le)), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dx)]
  exact (hMb dx hdx).1

private lemma differentiableAt_iteratedDeriv_two {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    DifferentiableAt ℝ (iteratedDeriv 2 u) x := by
  have h1 : ContDiff ℝ 1 (deriv^[2] u) := hu.iterate_deriv' 1 2
  rw [iteratedDeriv_eq_iterate]
  exact (h1.differentiable one_ne_zero) x

/-- When `deriv u x * iteratedDeriv 2 u x > 0`, the MinMod grid slope `minmodGridSlope u`
satisfies the smooth slope expansion with `A = -(1 / 2) * iteratedDeriv 2 u`. -/
theorem minmodGridSlope_smooth_expansion_of_mul_pos {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x : ℝ}
    (hux : deriv u x ≠ 0) (hu2x : iteratedDeriv 2 u x ≠ 0)
    (hmul : 0 < deriv u x * iteratedDeriv 2 u x) :
    let A : ℝ → ℝ := fun y ↦ -(1 / 2) * iteratedDeriv 2 u y
    DifferentiableAt ℝ A x ∧
      (fun dx : ℝ ↦ minmodGridSlope u dx (x + dx / 2) / dx -
        (deriv u (x + dx / 2) + A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) ∧
      (fun dx : ℝ ↦ minmodGridSlope u dx (x - dx / 2) / dx -
        (deriv u (x - dx / 2) + A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  refine ⟨(differentiableAt_iteratedDeriv_two hu x).const_mul _, ?_, ?_⟩
  · exact (minmodGridSlope_shift_isBigO_of_mul_pos hu hux hu2x hmul (1 / 2)).congr_left
      fun dx ↦ by rw [show x + (1 / 2 : ℝ) * dx = x + dx / 2 by ring]
  · exact (minmodGridSlope_shift_isBigO_of_mul_pos hu hux hu2x hmul (-(1 / 2))).congr_left
      fun dx ↦ by rw [show x + -(1 / 2 : ℝ) * dx = x - dx / 2 by ring]

/-- When `deriv u x * iteratedDeriv 2 u x < 0`, the MinMod grid slope `minmodGridSlope u`
satisfies the smooth slope expansion with `A = (1 / 2) * iteratedDeriv 2 u`. -/
theorem minmodGridSlope_smooth_expansion_of_mul_neg {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x : ℝ}
    (hux : deriv u x ≠ 0) (hu2x : iteratedDeriv 2 u x ≠ 0)
    (hmul : deriv u x * iteratedDeriv 2 u x < 0) :
    let A : ℝ → ℝ := fun y ↦ (1 / 2) * iteratedDeriv 2 u y
    DifferentiableAt ℝ A x ∧
      (fun dx : ℝ ↦ minmodGridSlope u dx (x + dx / 2) / dx -
        (deriv u (x + dx / 2) + A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) ∧
      (fun dx : ℝ ↦ minmodGridSlope u dx (x - dx / 2) / dx -
        (deriv u (x - dx / 2) + A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  refine ⟨(differentiableAt_iteratedDeriv_two hu x).const_mul _, ?_, ?_⟩
  · exact (minmodGridSlope_shift_isBigO_of_mul_neg hu hux hu2x hmul (1 / 2)).congr_left
      fun dx ↦ by rw [show x + (1 / 2 : ℝ) * dx = x + dx / 2 by ring]
  · exact (minmodGridSlope_shift_isBigO_of_mul_neg hu hux hu2x hmul (-(1 / 2))).congr_left
      fun dx ↦ by rw [show x + -(1 / 2 : ℝ) * dx = x - dx / 2 by ring]

/-- Non-vacuity realization: for any `C^3` function `u` with `deriv u x ≠ 0` and
`iteratedDeriv 2 u x ≠ 0`, `minmodGridSlope u` admits a function `A` differentiable at `x`
satisfying the half-grid smooth slope premises. -/
theorem exists_minmodGridSlope_smooth_expansion {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x : ℝ}
    (hux : deriv u x ≠ 0) (hu2x : iteratedDeriv 2 u x ≠ 0) :
    ∃ A : ℝ → ℝ, DifferentiableAt ℝ A x ∧
      (fun dx : ℝ ↦ minmodGridSlope u dx (x + dx / 2) / dx -
        (deriv u (x + dx / 2) + A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) ∧
      (fun dx : ℝ ↦ minmodGridSlope u dx (x - dx / 2) / dx -
        (deriv u (x - dx / 2) + A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  rcases lt_or_gt_of_ne (mul_ne_zero hux hu2x) with hneg | hpos
  · exact ⟨fun y ↦ (1 / 2) * iteratedDeriv 2 u y,
      minmodGridSlope_smooth_expansion_of_mul_neg hu hux hu2x hneg⟩
  · exact ⟨fun y ↦ -(1 / 2) * iteratedDeriv 2 u y,
      minmodGridSlope_smooth_expansion_of_mul_pos hu hux hu2x hpos⟩

end MinmodRealization

end Papers.arxiv_2510_08134
