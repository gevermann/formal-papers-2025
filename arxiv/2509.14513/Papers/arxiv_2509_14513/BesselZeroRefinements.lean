module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Papers.arxiv_2509_14513.MainInequality

import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bessel-Zero Power-Weighted Hardy Refinements and Weak-Derivative Regularity Extension

This file formalizes two further components of Rosenzweig and Stanfill (`arXiv:2509.14513v1`):
1. Strict positivity of `Real.besselJ ν` on `(0, j_{ν, 1})` for every real order `ν > -1`
   (`besselJ_pos_of_mem_Ioo`), where `j_{ν, 1} = Real.besselJOrderZero ν 1` is the first
   positive zero of `J_ν`.
2. Example 4.4 (`\label{ex4.1a}`): the Bessel Sturm–Liouville solution `besselHardySol`, its
   differential equation on `(0, ∞)` (`besselHardySol_sturmLiouville_ode`), its strict positivity
   on `(0, b)` at the first Bessel zero parameter (`besselHardySol_pos`), the resulting
   two-term Bessel-zero refinement of the power-weighted Hardy inequality on `(0, b)`
   (`integral_rpow_bessel_hardy_le`, `integral_rpow_bessel_hardy_le_testFunction`), and the sharp
   positivity threshold `ν < |1 - γ| / (2 + μ - γ)` for the first coefficient
   (`rpow_bessel_hardy_first_coeff_pos_iff`).
3. Remark 2.4 (`\label{rem2.4}`): weak iterated derivatives on open subsets of `ℝ`
   (`HasWeakIteratedDerivOn`), the weak-derivative factorization coefficients
   `weakFactorizationCoeff`, the higher-order `L²` factorization remainder identity and integral
   inequality under `L²_{loc}` and weak-derivative regularity
   (`integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq`,
   `integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization`,
   `integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization_testFunction`), and the `n = 1`
   specialization (`integral_first_order_factorization_le_of_weakDeriv`). Note that in Remark 2.4(b)
   the paper writes the upper summation limit `\lfloor (j + k) / 2 \rfloor` for the derivative
   order `k - j - 2\ell`, whereas for `\ell > \lfloor (k - j) / 2 \rfloor` the index `k - j - 2\ell`
   is negative and absent from Eq. `(2.12)`; we index over `\ell \le (k - j) / 2`.

## Main declarations

* `besselJ_pos_of_mem_Ioo`: strict positivity `0 < Real.besselJ ν z` for `-1 < ν` and
  `0 < z < Real.besselJOrderZero ν 1`.
* `besselHardySol`, `besselHardySol_def`, `besselHardySol_apply`,
  `besselHardySol_sturmLiouville_ode`, `besselHardySol_pos`: Sturm–Liouville solution
  `x^{(1 - γ)/2} J_ν(2 c^{1/2} x^{(2 + μ - γ)/2} / (2 + μ - γ))` and its positivity on `(0, b)`.
* `integral_rpow_bessel_hardy_le`, `integral_rpow_bessel_hardy_le_testFunction`,
  `rpow_bessel_hardy_first_coeff_pos_iff`: Bessel-zero refinement of the power-weighted Hardy
  inequality on `(0, b)` and positivity range of the leading Hardy coefficient.
* `HasWeakIteratedDerivOn`, `hasWeakIteratedDerivOn_def`,
  `HasWeakIteratedDerivOn.integral_mul_iteratedDeriv_eq`,
  `hasWeakIteratedDerivOn_iteratedDeriv_of_contDiffOn`: distributional weak iterated derivatives
  on open subsets of `ℝ`.
* `weakFactorizationCoeff`, `weakFactorizationCoeff_def`, `weakFactorizationCoeff_one_zero`,
  `integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq`,
  `integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization`,
  `integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization_testFunction`,
  `integral_first_order_factorization_le_of_weakDeriv`: weak-regularity extension of the main
  higher-order and first-order integral inequalities.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Example `\label{ex4.1a}`, Eqs. `\label{4.7a}`, `\label{4.9a}`, `\label{4.11a}`, `\label{4.12a}`,
    Eq. `(755)`, Eq. `(781)`, lines 747–783 (`besselJ_pos_of_mem_Ioo`, `besselHardySol`,
    `besselHardySol_sturmLiouville_ode`, `besselHardySol_pos`,
    `integral_rpow_bessel_hardy_le`, `integral_rpow_bessel_hardy_le_testFunction`,
    `rpow_bessel_hardy_first_coeff_pos_iff`)
  * Remark `\label{rem2.4}`, lines 555–562 (`HasWeakIteratedDerivOn`, `weakFactorizationCoeff`,
    `integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq`,
    `integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization`,
    `integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization_testFunction`,
    `integral_first_order_factorization_le_of_weakDeriv`)
-/

@[expose] public section

open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Real

/-! ### Real-order Bessel positivity on `(0, j_{ν, 1})` -/

/-- For every real order `ν > -1`, `Real.besselJ ν` is strictly positive on `(0, j_{ν, 1})`,
where `j_{ν, 1} = Real.besselJOrderZero ν 1` is the first positive zero of `J_ν`. -/
theorem besselJ_pos_of_mem_Ioo {ν : ℝ} (hν : -1 < ν)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 (Real.besselJOrderZero ν 1)) :
    0 < Real.besselJ ν z := by
  by_contra! hlez
  have hgam_pos : 0 < (Real.Gamma (ν + 1))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have htend := Real.tendsto_div_two_rpow_neg_mul_besselJ_nhdsGT_zero ν
  have hev_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < (x / 2) ^ (-ν) * Real.besselJ ν x :=
    htend.eventually (lt_mem_nhds hgam_pos)
  obtain ⟨x₀, hx₀_mem, hx₀_prod⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hz.1) hev_pos).exists
  have hx₀_rpow : 0 < (x₀ / 2) ^ (-ν) := Real.rpow_pos_of_pos (half_pos hx₀_mem.1) _
  have hx₀_pos : 0 < Real.besselJ ν x₀ :=
    pos_of_mul_pos_right hx₀_prod hx₀_rpow.le
  have hcont : ContinuousOn (Real.besselJ ν) (Set.Icc x₀ z) :=
    (Real.contDiffOn_besselJ ν).continuousOn.mono fun _ hx ↦ hx₀_mem.1.trans_le hx.1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hx₀_mem.2.le hcont ⟨hlez, hx₀_pos.le⟩
  have hr_pos : 0 < r := hx₀_mem.1.trans_le hr.1
  obtain ⟨m, hm1, rfl⟩ :=
    (Real.besselJ_eq_zero_iff_exists_besselJOrderZero hν hr_pos).mp hr0
  have hmono := (Real.strictMono_besselJOrderZero hν).monotone hm1
  linarith [hr.2, hz.2]

/-! ### Example 4.4: Power-weighted Hardy inequality with Bessel zero refinement -/

/-- Sturm–Liouville Bessel solution
`u(x) = x^{(1 - γ) / 2} J_ν(2 c^{1/2} x^{(2 + μ - γ) / 2} / (2 + μ - γ))`
from Example 4.4 (`\label{4.12a}`). -/
noncomputable def besselHardySol (γ μ ν c x : ℝ) : ℝ :=
  x ^ ((1 - γ) / 2) * Real.besselJ ν (2 * √c * x ^ ((2 + μ - γ) / 2) / (2 + μ - γ))

/-- Explicit formula for `besselHardySol`. -/
theorem besselHardySol_def (γ μ ν c x : ℝ) :
    besselHardySol γ μ ν c x =
      x ^ ((1 - γ) / 2) * Real.besselJ ν (2 * √c * x ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) :=
  rfl

/-- Simplification lemma for `besselHardySol`. -/
@[simp]
theorem besselHardySol_apply (γ μ ν c x : ℝ) :
    besselHardySol γ μ ν c x =
      x ^ ((1 - γ) / 2) * Real.besselJ ν (2 * √c * x ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) :=
  rfl

private lemma hasDerivAt_deriv_besselJ_pos (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (Real.besselJ ν)) (deriv (deriv (Real.besselJ ν)) r) r := by
  have hev : deriv (Real.besselJ ν) =ᶠ[𝓝 r]
      fun y ↦ (Real.besselJ (ν - 1) y - Real.besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hr] with y hy using Real.deriv_besselJ_eq_sub_div ν hy
  exact ((((Real.hasDerivAt_besselJ_div (ν - 1) hr).sub
    (Real.hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

private lemma hasDerivAt_besselHardySol {γ μ ν c : ℝ} (hα : 0 < 2 + μ - γ) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselHardySol γ μ ν c)
      (((1 - γ) / 2) * x ^ ((1 - γ) / 2 - 1) *
          Real.besselJ ν (2 * √c * x ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) +
        x ^ ((1 - γ) / 2) *
          (deriv (Real.besselJ ν) (2 * √c * x ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) *
            (2 * √c * (((2 + μ - γ) / 2) * x ^ ((2 + μ - γ) / 2 - 1)) / (2 + μ - γ)))) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ ((1 - γ) / 2))
      (((1 - γ) / 2) * x ^ ((1 - γ) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hq : HasDerivAt (fun y : ℝ ↦ y ^ ((2 + μ - γ) / 2))
      (((2 + μ - γ) / 2) * x ^ ((2 + μ - γ) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  let z : ℝ → ℝ := fun y ↦ 2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ)
  have hz : HasDerivAt z
      (2 * √c * (((2 + μ - γ) / 2) * x ^ ((2 + μ - γ) / 2 - 1)) / (2 + μ - γ)) x :=
    (hq.const_mul (2 * √c)).div_const (2 + μ - γ)
  have harg_pos : 0 < z x :=
    div_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hc))
      (Real.rpow_pos_of_pos hx _)) hα
  have hdJ_at : HasDerivAt (Real.besselJ ν) (deriv (Real.besselJ ν) (z x)) (z x) :=
    (Real.hasDerivAt_besselJ ν harg_pos).differentiableAt.hasDerivAt
  have hJ : HasDerivAt (fun y : ℝ ↦ Real.besselJ ν (z y))
      (deriv (Real.besselJ ν) (z x) *
        (2 * √c * (((2 + μ - γ) / 2) * x ^ ((2 + μ - γ) / 2 - 1)) / (2 + μ - γ))) x :=
    HasDerivAt.comp x hdJ_at hz
  exact hp.mul hJ

private lemma eqOn_rpow_mul_deriv_besselHardySol (γ μ ν c : ℝ) (hα : 0 < 2 + μ - γ)
    (hc : 0 < c) :
    Set.EqOn (fun y ↦ y ^ γ * deriv (besselHardySol γ μ ν c) y)
      (fun y ↦ ((1 - γ) / 2) * (y ^ ((γ - 1) / 2) *
          Real.besselJ ν (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) +
        √c * (y ^ ((μ + 1) / 2) *
          deriv (Real.besselJ ν) (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))))
      (Set.Ioi 0) := by
  intro y (hy : 0 < y)
  dsimp only
  have hα_ne : 2 + μ - γ ≠ 0 := hα.ne'
  rw [(hasDerivAt_besselHardySol hα hc hy).deriv]
  have h1 : y ^ γ * y ^ ((1 - γ) / 2 - 1) = y ^ ((γ - 1) / 2) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have h2 : y ^ γ * (y ^ ((1 - γ) / 2) * y ^ ((2 + μ - γ) / 2 - 1)) = y ^ ((μ + 1) / 2) := by
    rw [← mul_assoc, ← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  calc
    y ^ γ *
        (((1 - γ) / 2) * y ^ ((1 - γ) / 2 - 1) *
            Real.besselJ ν (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) +
          y ^ ((1 - γ) / 2) *
            (deriv (Real.besselJ ν) (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ)) *
              (2 * √c * (((2 + μ - γ) / 2) * y ^ ((2 + μ - γ) / 2 - 1)) / (2 + μ - γ))))
      = ((1 - γ) / 2) * ((y ^ γ * y ^ ((1 - γ) / 2 - 1)) *
          Real.besselJ ν (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) +
        √c * (2 * ((2 + μ - γ) / 2) / (2 + μ - γ)) *
          ((y ^ γ * (y ^ ((1 - γ) / 2) * y ^ ((2 + μ - γ) / 2 - 1))) *
            deriv (Real.besselJ ν) (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) := by
        ring
    _ = ((1 - γ) / 2) * (y ^ ((γ - 1) / 2) *
          Real.besselJ ν (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) +
        √c * (y ^ ((μ + 1) / 2) *
          deriv (Real.besselJ ν) (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) := by
        rw [h1, h2, show 2 * ((2 + μ - γ) / 2) / (2 + μ - γ) = 1 by field_simp [hα_ne],
          mul_one]

private lemma hasDerivAt_rpow_mul_deriv_besselHardySol {γ μ ν c x : ℝ}
    (hα : 0 < 2 + μ - γ) (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun y ↦ y ^ γ * deriv (besselHardySol γ μ ν c) y)
      (-(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * x ^ (γ - 2) + c * x ^ μ) *
        besselHardySol γ μ ν c x) x := by
  have hα_ne : 2 + μ - γ ≠ 0 := hα.ne'
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  let z : ℝ → ℝ := fun y ↦ 2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ)
  have hzx : 0 < z x := by
    dsimp only [z]
    exact div_pos (mul_pos (mul_pos two_pos hsc) (Real.rpow_pos_of_pos hx _)) hα
  have hz_deriv : HasDerivAt z
      (√c * x ^ ((2 + μ - γ) / 2 - 1)) x := by
    refine (((Real.hasDerivAt_rpow_const (p := (2 + μ - γ) / 2) (Or.inl hx.ne')).const_mul
      (2 * √c)).div_const (2 + μ - γ)).congr_deriv ?_
    field_simp [hα_ne]
  have hdJ_zx : HasDerivAt (Real.besselJ ν) (deriv (Real.besselJ ν) (z x)) (z x) :=
    (Real.hasDerivAt_besselJ ν hzx).differentiableAt.hasDerivAt
  have hJ : HasDerivAt (fun y ↦ Real.besselJ ν (z y))
      (deriv (Real.besselJ ν) (z x) * (√c * x ^ ((2 + μ - γ) / 2 - 1))) x :=
    HasDerivAt.comp x hdJ_zx hz_deriv
  have hdJ : HasDerivAt (fun y ↦ deriv (Real.besselJ ν) (z y))
      (deriv (deriv (Real.besselJ ν)) (z x) * (√c * x ^ ((2 + μ - γ) / 2 - 1))) x :=
    HasDerivAt.comp x (hasDerivAt_deriv_besselJ_pos ν hzx) hz_deriv
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ ((γ - 1) / 2))
      (((γ - 1) / 2) * x ^ ((γ - 1) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ ((μ + 1) / 2))
      (((μ + 1) / 2) * x ^ ((μ + 1) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_rhs := ((hp1.mul hJ).const_mul ((1 - γ) / 2)).add ((hp2.mul hdJ).const_mul √c)
  refine (hd_rhs.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
      (eqOn_rpow_mul_deriv_besselHardySol γ μ ν c hα hc))).congr_deriv ?_
  have hbess := Real.sq_mul_deriv_deriv_besselJ_add ν hzx
  have he1 : x ^ ((γ - 1) / 2 - 1) = x ^ (γ - 2 + (1 - γ) / 2) := by congr 1; ring
  have he2 : x ^ ((γ - 1) / 2) * x ^ ((2 + μ - γ) / 2 - 1) =
      x ^ (γ - 2 + (1 - γ) / 2 + (2 + μ - γ) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have he3 : x ^ ((μ + 1) / 2 - 1) = x ^ (γ - 2 + (1 - γ) / 2 + (2 + μ - γ) / 2) := by
    congr 1; ring
  have he4 : x ^ ((μ + 1) / 2) * x ^ ((2 + μ - γ) / 2 - 1) =
      x ^ (γ - 2 + (1 - γ) / 2 + 2 * ((2 + μ - γ) / 2)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hr1 : x ^ (γ - 2 + (1 - γ) / 2) = x ^ (γ - 2) * x ^ ((1 - γ) / 2) :=
    Real.rpow_add hx _ _
  have hr2 : x ^ (γ - 2 + (1 - γ) / 2 + (2 + μ - γ) / 2) =
      x ^ (γ - 2) * x ^ ((1 - γ) / 2) * x ^ ((2 + μ - γ) / 2) := by
    rw [Real.rpow_add hx, Real.rpow_add hx]
  have hr3 : x ^ (γ - 2 + (1 - γ) / 2 + 2 * ((2 + μ - γ) / 2)) =
      x ^ (γ - 2) * x ^ ((1 - γ) / 2) * (x ^ ((2 + μ - γ) / 2)) ^ 2 := by
    rw [Real.rpow_add hx, Real.rpow_add hx, two_mul, Real.rpow_add hx, sq]
  have hr_mu : x ^ μ * x ^ ((1 - γ) / 2) =
      x ^ (γ - 2) * x ^ ((1 - γ) / 2) * (x ^ ((2 + μ - γ) / 2)) ^ 2 := by
    rw [← hr3, ← Real.rpow_add hx]; congr 1; ring
  set A : ℝ := x ^ (γ - 2) * x ^ ((1 - γ) / 2)
  set X : ℝ := x ^ ((2 + μ - γ) / 2)
  have ht1 : x ^ ((γ - 1) / 2 - 1) = A := he1.trans hr1
  have ht2 : x ^ ((γ - 1) / 2) * (deriv (Real.besselJ ν) (z x) *
      (√c * x ^ ((2 + μ - γ) / 2 - 1))) =
      A * deriv (Real.besselJ ν) (z x) * (√c * X) := by
    calc
      x ^ ((γ - 1) / 2) * (deriv (Real.besselJ ν) (z x) *
          (√c * x ^ ((2 + μ - γ) / 2 - 1)))
        = (x ^ ((γ - 1) / 2) * x ^ ((2 + μ - γ) / 2 - 1)) *
            deriv (Real.besselJ ν) (z x) * √c := by ring
      _ = (A * X) * deriv (Real.besselJ ν) (z x) * √c := by rw [he2, hr2]
      _ = A * deriv (Real.besselJ ν) (z x) * (√c * X) := by ring
  have ht3 : x ^ ((μ + 1) / 2 - 1) = A * X := he3.trans hr2
  have ht4 : x ^ ((μ + 1) / 2) * (deriv (deriv (Real.besselJ ν)) (z x) *
      (√c * x ^ ((2 + μ - γ) / 2 - 1))) =
      A * X ^ 2 * deriv (deriv (Real.besselJ ν)) (z x) * √c := by
    have hX2 : x ^ ((μ + 1) / 2) * x ^ ((2 + μ - γ) / 2 - 1) = A * X ^ 2 := he4.trans hr3
    calc
      x ^ ((μ + 1) / 2) * (deriv (deriv (Real.besselJ ν)) (z x) *
          (√c * x ^ ((2 + μ - γ) / 2 - 1)))
        = (x ^ ((μ + 1) / 2) * x ^ ((2 + μ - γ) / 2 - 1)) *
            deriv (deriv (Real.besselJ ν)) (z x) * √c := by ring
      _ = A * X ^ 2 * deriv (deriv (Real.besselJ ν)) (z x) * √c := by rw [hX2]
  rw [ht1, ht2, ht3, ht4]
  have hzx_def : z x = 2 * √c * X / (2 + μ - γ) := rfl
  rw [besselHardySol_def, ← hzx_def]
  have hrhs_rew :
      -(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * x ^ (γ - 2) + c * x ^ μ) *
        (x ^ ((1 - γ) / 2) * Real.besselJ ν (z x)) =
      -(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4) * A * Real.besselJ ν (z x) -
        √c ^ 2 * (A * X ^ 2) * Real.besselJ ν (z x) := by
    have hmul_mu : c * x ^ μ * (x ^ ((1 - γ) / 2) * Real.besselJ ν (z x)) =
        √c ^ 2 * (A * X ^ 2) * Real.besselJ ν (z x) := by
      calc
        c * x ^ μ * (x ^ ((1 - γ) / 2) * Real.besselJ ν (z x))
          = c * (x ^ μ * x ^ ((1 - γ) / 2)) * Real.besselJ ν (z x) := by ring
        _ = √c ^ 2 * (A * X ^ 2) * Real.besselJ ν (z x) := by
            rw [hr_mu, Real.sq_sqrt hc.le]
    dsimp only [A] at hmul_mu ⊢
    linarith
  rw [hrhs_rew]
  have hcomb :
      ((1 - γ) / 2) * (((γ - 1) / 2) * A * Real.besselJ ν (z x) +
          A * deriv (Real.besselJ ν) (z x) * (√c * X)) +
        √c * (((μ + 1) / 2) * (A * X) * deriv (Real.besselJ ν) (z x) +
          A * X ^ 2 * deriv (deriv (Real.besselJ ν)) (z x) * √c) -
      (-(((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4) * A * Real.besselJ ν (z x) -
        √c ^ 2 * (A * X ^ 2) * Real.besselJ ν (z x)) =
      ((2 + μ - γ) ^ 2 / 4 * A) *
        (z x ^ 2 * deriv (deriv (Real.besselJ ν)) (z x) +
          z x * deriv (Real.besselJ ν) (z x) +
          (z x ^ 2 - ν ^ 2) * Real.besselJ ν (z x)) := by
    rw [hzx_def]
    field_simp [hα_ne]; ring
  rw [sub_eq_zero.mp (hcomb.trans (by rw [hbess, mul_zero]))]

/-- Sturm–Liouville differential equation `\label{4.11a}` for `besselHardySol` on `(0, ∞)`:
for `2 + μ - γ > 0`, `c > 0`, and `x > 0`,
`-(x^γ u'(x))' - (((1 - γ)^2 - (2 + μ - γ)^2 ν^2) / 4 * x^(γ - 2) + c * x^μ) * u(x) = 0`. -/
theorem besselHardySol_sturmLiouville_ode {γ μ ν c x : ℝ}
    (hα : 0 < 2 + μ - γ) (hc : 0 < c) (hx : 0 < x) :
    -deriv (fun y ↦ y ^ γ * deriv (besselHardySol γ μ ν c) y) x -
      (((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * x ^ (γ - 2) + c * x ^ μ) *
        besselHardySol γ μ ν c x = 0 := by
  rw [(hasDerivAt_rpow_mul_deriv_besselHardySol hα hc hx).deriv]
  ring

/-- Strict positivity of `besselHardySol` on `(0, b)` (`b > 0`) for `-1 < ν`, `2 + μ - γ > 0`,
and `c = b^{-(2 + μ - γ)} ((2 + μ - γ) j_{ν, 1} / 2)^2` (Eq. `\label{4.9a}`). -/
theorem besselHardySol_pos {γ μ ν b : ℝ} (hν : -1 < ν) (hα : 0 < 2 + μ - γ) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 b) :
    0 < besselHardySol γ μ ν
      (b ^ (-(2 + μ - γ)) * ((2 + μ - γ) * Real.besselJOrderZero ν 1 / 2) ^ 2) x := by
  have hj_pos : 0 < Real.besselJOrderZero ν 1 := Real.besselJOrderZero_pos hν le_rfl
  have hb_pow : b ^ (-(2 + μ - γ)) = (b ^ (-((2 + μ - γ) / 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; ring
  have hk_pos : 0 < b ^ (-((2 + μ - γ) / 2)) * ((2 + μ - γ) * Real.besselJOrderZero ν 1 / 2) := by
    have h1 : 0 < b ^ (-((2 + μ - γ) / 2)) := Real.rpow_pos_of_pos hb _
    have h2 : 0 < (2 + μ - γ) * Real.besselJOrderZero ν 1 / 2 := by positivity
    exact mul_pos h1 h2
  have hsqrt :
      √(b ^ (-(2 + μ - γ)) * ((2 + μ - γ) * Real.besselJOrderZero ν 1 / 2) ^ 2) =
        b ^ (-((2 + μ - γ) / 2)) * ((2 + μ - γ) * Real.besselJOrderZero ν 1 / 2) := by
    rw [hb_pow, ← mul_pow, Real.sqrt_sq hk_pos.le]
  rw [besselHardySol_def, hsqrt]
  have harg_eq :
      2 * (b ^ (-((2 + μ - γ) / 2)) * ((2 + μ - γ) * Real.besselJOrderZero ν 1 / 2)) *
          x ^ ((2 + μ - γ) / 2) / (2 + μ - γ) =
        Real.besselJOrderZero ν 1 * (x / b) ^ ((2 + μ - γ) / 2) := by
    have hα_ne : 2 + μ - γ ≠ 0 := hα.ne'
    rw [Real.rpow_neg hb.le, Real.div_rpow hx.1.le hb.le]
    field_simp [hα_ne]
  rw [harg_eq]
  have hxb_pos : 0 < x / b := div_pos hx.1 hb
  have hxb_lt : x / b < 1 := (div_lt_one hb).mpr hx.2
  have hrpow_pos : 0 < (x / b) ^ ((2 + μ - γ) / 2) := Real.rpow_pos_of_pos hxb_pos _
  have hrpow_lt : (x / b) ^ ((2 + μ - γ) / 2) < 1 :=
    Real.rpow_lt_one hxb_pos.le hxb_lt (half_pos hα)
  have hmem : Real.besselJOrderZero ν 1 * (x / b) ^ ((2 + μ - γ) / 2) ∈
      Set.Ioo 0 (Real.besselJOrderZero ν 1) :=
    ⟨mul_pos hj_pos hrpow_pos, by nlinarith⟩
  exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (besselJ_pos_of_mem_Ioo hν hmem)

private lemma integrableOn_mul_norm_sq_of_continuousOn_Ioo {a b : ℝ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo a b)) {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {f : ℝ → 𝕜} (hf : Continuous f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ g x * ‖f x‖ ^ 2) (Set.Ioo a b) := by
  have hcont : Continuous (fun x ↦ g x * ‖f x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Set.Ioo a b
    · exact (hg.continuousAt (isOpen_Ioo.mem_nhds hx)).mul ((hf.norm.pow 2).continuousAt)
    · have hx_not : x ∉ tsupport f := fun hxt ↦ hx (ht hxt)
      have hev : (fun y ↦ g y * ‖f y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
        simp [hy]
      exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport (fun x ↦ g x * ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦
      subset_tsupport f fun hfx ↦ hx (by simp [hfx])
  exact hcont.integrable_of_hasCompactSupport hcs |>.integrableOn

/-- Power-weighted Hardy inequality with Bessel zero refinement on `(0, b)` (Eq. `\label{4.7a}`):
for `0 ≤ ν`, `0 < 2 + μ - γ`, `0 < b`, and every smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (0, b)`, all three weighted `L²` integrals are finite and
`((1 - γ)^2 - (2 + μ - γ)^2 ν^2) / 4 * ∫_{(0, b)} x^{γ - 2} ‖f x‖^2 dx +
(j_{ν, 1}^2 (2 + μ - γ)^2 / (4 b^{2 + μ - γ})) * ∫_{(0, b)} x^μ ‖f x‖^2 dx ≤
∫_{(0, b)} x^γ ‖f'(x)‖^2 dx`. -/
theorem integral_rpow_bessel_hardy_le {γ μ ν b : ℝ}
    (hν : 0 ≤ ν) (hα : 0 < 2 + μ - γ) (hb : 0 < b)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo 0 b) :
    IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo 0 b) ∧
      IntegrableOn (fun x ↦ x ^ μ * ‖f x‖ ^ 2) (Set.Ioo 0 b) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo 0 b) ∧
      ((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 *
          (∫ x in Set.Ioo 0 b, x ^ (γ - 2) * ‖f x‖ ^ 2) +
        ((Real.besselJOrderZero ν 1) ^ 2 * (2 + μ - γ) ^ 2 / (4 * b ^ (2 + μ - γ))) *
          (∫ x in Set.Ioo 0 b, x ^ μ * ‖f x‖ ^ 2) ≤
        ∫ x in Set.Ioo 0 b, x ^ γ * ‖deriv f x‖ ^ 2 := by
  have hν_gt : -1 < ν := by linarith
  have hj_pos : 0 < Real.besselJOrderZero ν 1 := Real.besselJOrderZero_pos hν_gt le_rfl
  let c : ℝ := b ^ (-(2 + μ - γ)) * ((2 + μ - γ) * Real.besselJOrderZero ν 1 / 2) ^ 2
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos hb _) (sq_pos_of_pos (by positivity))
  have hc_eq : c = (Real.besselJOrderZero ν 1) ^ 2 * (2 + μ - γ) ^ 2 / (4 * b ^ (2 + μ - γ)) := by
    dsimp only [c]
    rw [Real.rpow_neg hb.le]
    field_simp [(Real.rpow_pos_of_pos hb (2 + μ - γ)).ne']; ring
  let a₁ : ℝ → ℝ := fun x ↦ x ^ (γ / 2)
  let g : ℝ → ℝ := fun x ↦
    ((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 * x ^ (γ - 2) + c * x ^ μ
  let u : ℝ → ℝ := besselHardySol γ μ ν c
  have hrpow_cont : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ioo 0 b) := fun p _ hx ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl hx.1.ne')).continuousWithinAt
  have ha₁ : ContinuousOn a₁ (Set.Ioo 0 b) := hrpow_cont (γ / 2)
  have hg : ContinuousOn g (Set.Ioo 0 b) :=
    (continuousOn_const.mul (hrpow_cont (γ - 2))).add (continuousOn_const.mul (hrpow_cont μ))
  have hJ_cont : ContinuousOn
      (fun y ↦ Real.besselJ ν (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ))) (Set.Ioo 0 b) := by
    refine (Real.contDiffOn_besselJ ν).continuousOn.comp
      (((continuousOn_const.mul (hrpow_cont ((2 + μ - γ) / 2))).div_const _)) fun y hy ↦ ?_
    exact div_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hc_pos))
      (Real.rpow_pos_of_pos hy.1 _)) hα
  have hdJ_cont : ContinuousOn
      (fun y ↦ deriv (Real.besselJ ν) (2 * √c * y ^ ((2 + μ - γ) / 2) / (2 + μ - γ)))
      (Set.Ioo 0 b) := by
    have hd_eq : Set.EqOn (deriv (Real.besselJ ν))
        (fun r ↦ (Real.besselJ (ν - 1) r - Real.besselJ (ν + 1) r) / 2) (Set.Ioi 0) :=
      fun _ hr ↦ Real.deriv_besselJ_eq_sub_div ν hr
    refine (((((Real.contDiffOn_besselJ (ν - 1)).continuousOn.sub
      (Real.contDiffOn_besselJ (ν + 1)).continuousOn).div_const 2).congr hd_eq).comp
      (((continuousOn_const.mul (hrpow_cont ((2 + μ - γ) / 2))).div_const _))) fun y hy ↦ ?_
    exact div_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hc_pos))
      (Real.rpow_pos_of_pos hy.1 _)) hα
  have hu : ContDiffOn ℝ 1 u (Set.Ioo 0 b) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦
      (hasDerivAt_besselHardySol hα hc_pos hx.1).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    have hc1 : ContinuousOn (fun _ : ℝ ↦ (1 - γ) / 2) (Set.Ioo 0 b) := continuousOn_const
    have hc2 : ContinuousOn (fun _ : ℝ ↦ 2 * √c) (Set.Ioo 0 b) := continuousOn_const
    have hc3 : ContinuousOn (fun _ : ℝ ↦ (2 + μ - γ) / 2) (Set.Ioo 0 b) := continuousOn_const
    refine (((hc1.mul (hrpow_cont ((1 - γ) / 2 - 1))).mul hJ_cont).add
      ((hrpow_cont ((1 - γ) / 2)).mul
        (hdJ_cont.mul ((hc2.mul
          (hc3.mul (hrpow_cont ((2 + μ - γ) / 2 - 1)))).div_const (2 + μ - γ))))).congr ?_
    intro x hx
    exact (hasDerivAt_besselHardySol hα hc_pos hx.1).deriv
  have hu_ne : ∀ x ∈ Set.Ioo 0 b, u x ≠ 0 :=
    fun x hx ↦ (besselHardySol_pos hν_gt hα hb hx).ne'
  have ha₁_sq : ∀ y ∈ Set.Ioo 0 b, a₁ y ^ 2 = y ^ γ := fun y hy ↦ by
    dsimp only [a₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1.le]; congr 1; ring
  have hdiff : DifferentiableOn ℝ (fun y ↦ a₁ y ^ 2 * deriv u y) (Set.Ioo 0 b) := by
    refine DifferentiableOn.congr (f := fun y ↦ y ^ γ * deriv u y)
      (fun x hx ↦ (hasDerivAt_rpow_mul_deriv_besselHardySol hα hc_pos hx.1
        ).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [ha₁_sq y hy])
  have hode : ∀ x ∈ Set.Ioo 0 b, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    intro x hx
    have hev : (fun y ↦ a₁ y ^ 2 * deriv u y) =ᶠ[𝓝 x] fun y ↦ y ^ γ * deriv u y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [ha₁_sq y hy]
    rw [hev.deriv_eq]
    exact besselHardySol_sturmLiouville_ode hα hc_pos hx.1
  have hab_er : (0 : EReal) < (b : EReal) := by
    rw [← EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.mpr hb
  have hIoo_eq : erealOpenInterval (0 : EReal) (b : EReal) = Set.Ioo (0 : ℝ) b := by
    rw [← EReal.coe_zero, erealOpenInterval_coe_coe]
  have ha₁' : ContinuousOn a₁ (erealOpenInterval (0 : EReal) (b : EReal)) := by rwa [hIoo_eq]
  have hg' : ContinuousOn g (erealOpenInterval (0 : EReal) (b : EReal)) := by rwa [hIoo_eq]
  have hu' : ContDiffOn ℝ 1 u (erealOpenInterval (0 : EReal) (b : EReal)) := by rwa [hIoo_eq]
  have hu_ne' : ∀ x ∈ erealOpenInterval (0 : EReal) (b : EReal), u x ≠ 0 := by rwa [hIoo_eq]
  have hdiff' : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x)
      (erealOpenInterval (0 : EReal) (b : EReal)) := by rwa [hIoo_eq]
  have hode' : ∀ x ∈ erealOpenInterval (0 : EReal) (b : EReal),
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by rwa [hIoo_eq]
  have ht' : tsupport f ⊆ erealOpenInterval (0 : EReal) (b : EReal) := by rwa [hIoo_eq]
  obtain ⟨_, hint_rhs, hineq⟩ :=
    integral_first_order_of_sturmLiouville hab_er ha₁' hg' hu' hu_ne' hdiff' hode' hf hsupp ht'
  rw [hIoo_eq] at hint_rhs hineq
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo 0 b) := fun x hx ↦ by
    dsimp only; rw [ha₁_sq x hx]
  have hint_1 : IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo 0 b) :=
    integrableOn_mul_norm_sq_of_continuousOn_Ioo (hrpow_cont (γ - 2)) hf.continuous hsupp ht
  have hint_2 : IntegrableOn (fun x ↦ x ^ μ * ‖f x‖ ^ 2) (Set.Ioo 0 b) :=
    integrableOn_mul_norm_sq_of_continuousOn_Ioo (hrpow_cont μ) hf.continuous hsupp ht
  let c₁ : ℝ := ((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4
  have hlhs_eq : (fun x ↦ g x * ‖f x‖ ^ 2) =
      fun x ↦ c₁ * (x ^ (γ - 2) * ‖f x‖ ^ 2) + c * (x ^ μ * ‖f x‖ ^ 2) := by
    ext x; dsimp only [g, c₁]; ring
  refine ⟨hint_1, hint_2, hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [hlhs_eq, integral_add (hint_1.const_mul c₁) (hint_2.const_mul c), integral_const_mul,
    integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hrhs_eq] at hineq
  rw [← hc_eq]
  exact hineq

/-- Power-weighted Hardy inequality with Bessel zero refinement on `(0, b)` (Eq. `\label{4.7a}`)
for bundled complex test functions `f ∈ 𝓓(⟨Set.Ioo 0 b, isOpen_Ioo⟩, ℂ)`. -/
theorem integral_rpow_bessel_hardy_le_testFunction {γ μ ν b : ℝ}
    (hν : 0 ≤ ν) (hα : 0 < 2 + μ - γ) (hb : 0 < b)
    (f : 𝓓(⟨Set.Ioo 0 b, isOpen_Ioo⟩, ℂ)) :
    ((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 *
        (∫ x in Set.Ioo 0 b, x ^ (γ - 2) * ‖(f : ℝ → ℂ) x‖ ^ 2) +
      ((Real.besselJOrderZero ν 1) ^ 2 * (2 + μ - γ) ^ 2 / (4 * b ^ (2 + μ - γ))) *
        (∫ x in Set.Ioo 0 b, x ^ μ * ‖(f : ℝ → ℂ) x‖ ^ 2) ≤
      ∫ x in Set.Ioo 0 b, x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_bessel_hardy_le hν hα hb f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

/-- Positivity characterization Eq. `(755)` for the first coefficient in Eq. `\label{4.7a}`:
for `0 ≤ ν` and `0 < 2 + μ - γ`, `0 < ((1 - γ)^2 - (2 + μ - γ)^2 ν^2) / 4` if and only if
`ν < |1 - γ| / (2 + μ - γ)`. -/
theorem rpow_bessel_hardy_first_coeff_pos_iff {γ μ ν : ℝ}
    (hν : 0 ≤ ν) (hα : 0 < 2 + μ - γ) :
    0 < ((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4 ↔ ν < |1 - γ| / (2 + μ - γ) := by
  have hprod_nn : 0 ≤ (2 + μ - γ) * ν := mul_nonneg hα.le hν
  have habs_nn : 0 ≤ |1 - γ| := abs_nonneg _
  rw [lt_div_iff₀' hα]
  constructor
  · intro hpos
    have hsq : ((2 + μ - γ) * ν) ^ 2 < |1 - γ| ^ 2 := by
      rw [sq_abs, mul_pow]; linarith
    nlinarith
  · intro hlt
    have hsq : ((2 + μ - γ) * ν) ^ 2 < |1 - γ| ^ 2 := by nlinarith
    rw [sq_abs, mul_pow] at hsq
    linarith

/-! ### Remark 2.4: Weak-derivative / `L^2_{loc}` regularity extension -/

/-- Distributional weak `r`-th derivative on an open set `U ⊆ ℝ`: `p` and `w` are locally
integrable on `U`, and for every smooth compactly supported real test function
`φ ∈ 𝓓(⟨U, hU⟩, ℝ)`, `∫_U p(x) φ^{(r)}(x) dx = (-1)^r ∫_U w(x) φ(x) dx`. -/
def HasWeakIteratedDerivOn (p w : ℝ → ℝ) (r : ℕ) (U : Set ℝ) : Prop :=
  LocallyIntegrableOn p U ∧ LocallyIntegrableOn w U ∧
    ∀ (hU : IsOpen U) (φ : 𝓓(⟨U, hU⟩, ℝ)),
      ∫ x in U, p x * iteratedDeriv r (φ : ℝ → ℝ) x =
        (-1 : ℝ) ^ r * ∫ x in U, w x * (φ : ℝ → ℝ) x

/-- Characterization of `HasWeakIteratedDerivOn` by local integrability and integration against
smooth compactly supported test functions. -/
theorem hasWeakIteratedDerivOn_def (p w : ℝ → ℝ) (r : ℕ) (U : Set ℝ) :
    HasWeakIteratedDerivOn p w r U ↔
      LocallyIntegrableOn p U ∧ LocallyIntegrableOn w U ∧
        ∀ (hU : IsOpen U) (φ : 𝓓(⟨U, hU⟩, ℝ)),
          ∫ x in U, p x * iteratedDeriv r (φ : ℝ → ℝ) x =
            (-1 : ℝ) ^ r * ∫ x in U, w x * (φ : ℝ → ℝ) x :=
  Iff.rfl

/-- Integration-by-parts identity for any real-valued smooth compactly supported function `g` with
`tsupport g ⊆ U` against a weak `r`-th derivative `HasWeakIteratedDerivOn p w r U`. -/
theorem HasWeakIteratedDerivOn.integral_mul_iteratedDeriv_eq
    {p w : ℝ → ℝ} {r : ℕ} {U : Set ℝ} (h : HasWeakIteratedDerivOn p w r U)
    (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ U) :
    ∫ x in U, p x * iteratedDeriv r g x = (-1 : ℝ) ^ r * ∫ x in U, w x * g x :=
  h.2.2 hU ⟨g, hg, hsupp, ht⟩

private lemma integrableOn_mul_of_locallyIntegrableOn_of_tsupport
    {U : Set ℝ} (hU : MeasurableSet U) {h : ℝ → ℝ} (hh : LocallyIntegrableOn h U)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g) (ht : tsupport g ⊆ U) :
    IntegrableOn (fun x ↦ h x * g x) U := by
  have hint_K : IntegrableOn h (tsupport g) := (hh.mono_set ht).integrableOn_isCompact hsupp
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hg
  have hmul_K : IntegrableOn (fun x ↦ g x * h x) (tsupport g) :=
    Integrable.bdd_mul hint_K hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hC x)
  have hmul_K' : IntegrableOn (fun x ↦ h x * g x) (tsupport g) :=
    hmul_K.congr_fun (fun _ _ ↦ mul_comm _ _) (isClosed_tsupport g).measurableSet
  exact hmul_K'.of_forall_sdiff_eq_zero hU fun x hx ↦ by
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx.2
    simp [hg0]

private lemma integrableOn_finsetSum {ι E : Type*} [NormedAddCommGroup E] {s : Finset ι}
    {f : ι → ℝ → E} {U : Set ℝ} (h : ∀ i ∈ s, IntegrableOn (f i) U) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {U : Set ℝ} (h : ∀ i ∈ s, IntegrableOn (f i) U) :
    (∫ x in U, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in U, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (h a (Finset.mem_insert_self a s))
          (integrableOn_finsetSum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

private lemma tsupport_iteratedDeriv_subset {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (f : ℝ → 𝕜) :
    tsupport (iteratedDeriv m f) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have hev : iteratedDeriv m f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedDeriv m] with y hy
    simpa using hy
  exact notMem_tsupport_iff_eventuallyEq.mpr hev hx

private lemma hasCompactSupport_iteratedDeriv {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {f : ℝ → 𝕜}
    (hsupp : HasCompactSupport f) : HasCompactSupport (iteratedDeriv m f) :=
  IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) (tsupport_iteratedDeriv_subset m f)

private lemma tsupport_norm_sq_subset {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (g : ℝ → 𝕜) :
    tsupport (fun x ↦ ‖g x‖ ^ 2) ⊆ tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)
  rw [Function.mem_support] at hx
  exact subset_tsupport g fun h0 ↦ hx (by simp [h0])

private lemma hasCompactSupport_norm_sq {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {g : ℝ → 𝕜}
    (hsupp : HasCompactSupport g) : HasCompactSupport (fun x ↦ ‖g x‖ ^ 2) :=
  IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) (tsupport_norm_sq_subset g)

private lemma tsupport_sq_subset_real (g : ℝ → ℝ) :
    tsupport (fun x ↦ g x ^ 2) ⊆ tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)
  rw [Function.mem_support] at hx
  exact subset_tsupport g fun h0 ↦ hx (by simp [h0])

private lemma hasCompactSupport_sq_real {g : ℝ → ℝ} (hsupp : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ g x ^ 2) :=
  IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) (tsupport_sq_subset_real g)

private lemma tsupport_mul_subset_left {f g : ℝ → ℝ} :
    tsupport (fun x ↦ f x * g x) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have hev : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
    simp [hy]
  exact notMem_tsupport_iff_eventuallyEq.mpr hev hx

private lemma hasCompactSupport_mul_left {f g : ℝ → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ f x * g x) :=
  IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) tsupport_mul_subset_left

private lemma contDiff_infty_iteratedDeriv_any {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k f)
  | 0 => hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iteratedDeriv_any hf k)).2

private lemma contDiff_infty_iteratedDeriv_real {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k f) :=
  contDiff_infty_iteratedDeriv_any hf k

private lemma iteratedDeriv_comp_clm_real {𝕜 : Type*} [RCLike 𝕜]
    (L : 𝕜 →L[ℝ] ℝ) {k : ℕ} {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    iteratedDeriv k (fun y ↦ L (f y)) x = L (iteratedDeriv k f x) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
      have h_eq : iteratedDeriv k (fun y ↦ L (f y)) = fun y ↦ L (iteratedDeriv k f y) :=
        funext fun y ↦ ih hf y
      have hdf : DifferentiableAt ℝ (iteratedDeriv k f) x :=
        ((contDiff_infty_iff_deriv.mp
          (contDiff_infty_iteratedDeriv_any hf k)).1).differentiableAt
      rw [iteratedDeriv_succ, iteratedDeriv_succ, h_eq]
      exact (L.hasFDerivAt.comp_hasDerivAt x hdf.hasDerivAt).deriv

private lemma sq_sum_range_succ_real (n : ℕ) (v : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), v k) ^ 2 =
      (∑ k ∈ Finset.range (n + 1), v k ^ 2) +
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n, 2 * v j * v k := by
  induction n with
  | zero => simp
  | succ r ih =>
      have hrhs_cross :
          ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.Icc (j + 1) (r + 1), 2 * v j * v k =
            (∑ j ∈ Finset.range r, ∑ k ∈ Finset.Icc (j + 1) r, 2 * v j * v k) +
              (∑ j ∈ Finset.range r, 2 * v j * v (r + 1)) + 2 * v r * v (r + 1) := by
        rw [Finset.sum_range_succ _ r, Finset.Icc_self, Finset.sum_singleton]
        congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          Finset.sum_Icc_succ_top (by rw [Finset.mem_range] at hj; omega) _
      calc
        (∑ k ∈ Finset.range (r + 2), v k) ^ 2
          = (∑ k ∈ Finset.range (r + 1), v k + v (r + 1)) ^ 2 := by rw [Finset.sum_range_succ]
        _ = (∑ k ∈ Finset.range (r + 1), v k) ^ 2 + v (r + 1) ^ 2 +
              2 * (∑ j ∈ Finset.range (r + 1), v j) * v (r + 1) := by ring
        _ = (∑ k ∈ Finset.range (r + 1), v k ^ 2) +
              (∑ j ∈ Finset.range r, ∑ k ∈ Finset.Icc (j + 1) r, 2 * v j * v k) +
              v (r + 1) ^ 2 +
              ((∑ j ∈ Finset.range r, 2 * v j * v (r + 1)) + 2 * v r * v (r + 1)) := by
              rw [ih, Finset.sum_range_succ (fun j ↦ v j) r, mul_add, add_mul, Finset.mul_sum,
                Finset.sum_mul]
        _ = (∑ k ∈ Finset.range (r + 2), v k ^ 2) +
              ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.Icc (j + 1) (r + 1), 2 * v j * v k := by
              rw [Finset.sum_range_succ (fun k ↦ v k ^ 2) (r + 1), hrhs_cross]
              ring

private lemma sum_lucas_reindexing_weak (n : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1), F j k (j + ℓ)) =
      ∑ m ∈ Finset.range n, ∑ j ∈ Finset.Iic m,
        ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n, F j k m := by
  let S₁ : Finset (Σ j : ℕ, Σ k : ℕ, ℕ) :=
    (Finset.range n).sigma fun j ↦
      (Finset.Icc (j + 1) n).sigma fun k ↦ Finset.range ((k - j) / 2 + 1)
  let S₂ : Finset (Σ m : ℕ, Σ j : ℕ, ℕ) :=
    (Finset.range n).sigma fun m ↦
      (Finset.Iic m).sigma fun j ↦ Finset.Icc (max (j + 1) (2 * m - j)) n
  have hL : (∑ p ∈ S₁, F p.1 p.2.1 (p.1 + p.2.2)) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1), F j k (j + ℓ) := by
    simp only [S₁, Finset.sum_sigma']
  have hR : (∑ q ∈ S₂, F q.2.1 q.2.2 q.1) =
      ∑ m ∈ Finset.range n, ∑ j ∈ Finset.Iic m,
        ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n, F j k m := by
    simp only [S₂, Finset.sum_sigma']
  rw [← hL, ← hR]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2.2, ⟨p.1, p.2.1⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k, ℓ⟩ hp
    simp only [S₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    simp only [S₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic, Finset.mem_Icc]
    exact ⟨by omega, ⟨by omega, ⟨max_le (by omega) (by omega), hp.2.1.2⟩⟩⟩
  · rintro ⟨j₁, k₁, ℓ₁⟩ _ ⟨j₂, k₂, ℓ₂⟩ _ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨hm, rfl, rfl⟩ := heq
    obtain rfl : ℓ₁ = ℓ₂ := by omega
    rfl
  · rintro ⟨m, j, k⟩ hq
    simp only [S₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic, Finset.mem_Icc] at hq
    refine ⟨⟨j, k, m - j⟩, ?_, ?_⟩
    · simp only [S₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      have hj1 : j + 1 ≤ k := le_trans (le_max_left _ _) hq.2.2.1
      have h2m : 2 * m - j ≤ k := le_trans (le_max_right _ _) hq.2.2.1
      exact ⟨by omega, ⟨⟨hj1, hq.2.2.2⟩, by omega⟩⟩
    · have hm : j + (m - j) = m := by omega
      simp [hm]
  · rintro ⟨j, k, ℓ⟩ _; rfl

/-- Classical `C^r` derivatives induce distributional weak iterated derivatives on
`erealOpenInterval a b`. -/
theorem hasWeakIteratedDerivOn_iteratedDeriv_of_contDiffOn {a b : EReal}
    {p : ℝ → ℝ} {r : ℕ} (hp : ContDiffOn ℝ r p (erealOpenInterval a b)) :
    HasWeakIteratedDerivOn p (iteratedDeriv r p) r (erealOpenInterval a b) := by
  have hU := isOpen_erealOpenInterval a b
  have hp_cont : ContinuousOn p (erealOpenInterval a b) := hp.continuousOn
  have hw_cont : ContinuousOn (iteratedDeriv r p) (erealOpenInterval a b) :=
    ContDiffOn.continuousOn (n := 0) fun x hx ↦ by
      rw [iteratedDeriv_eq_equiv_comp]
      exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) ℝ).symm.contDiff.contDiffAt.comp x
        ((hp.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
          (by exact_mod_cast (by omega : 0 + r ≤ r)))).contDiffWithinAt
  refine ⟨hp_cont.locallyIntegrableOn (measurableSet_erealOpenInterval a b),
    hw_cont.locallyIntegrableOn (measurableSet_erealOpenInterval a b), fun _ φ ↦ ?_⟩
  by_cases hab : a < b
  · obtain ⟨α, β, hαβ, hIcc, _, hzero⟩ :=
      exists_Icc_subset_erealOpenInterval_of_tsupport hab φ.hasCompactSupport φ.tsupport_subset
    have hφ0 : ∀ m x, x ∉ Set.Ioo α β → iteratedDeriv m (φ : ℝ → ℝ) x = 0 :=
      fun m x hx ↦ by simpa using (hzero x hx).iteratedDeriv_eq m
    have hint_L : ∫ x in erealOpenInterval a b, p x * iteratedDeriv r (φ : ℝ → ℝ) x =
        ∫ x in α..β, p x * iteratedDeriv r (φ : ℝ → ℝ) x := by
      rw [intervalIntegral.integral_of_le hαβ.le]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_erealOpenInterval a b)
        (Set.Ioc_subset_Icc_self.trans hIcc) fun x hx ↦ by
          have hm : x ∉ Set.Ioo α β := fun hmem ↦ hx.2 ⟨hmem.1, hmem.2.le⟩
          simp [hφ0 r x hm]
    have hint_R : ∫ x in erealOpenInterval a b, iteratedDeriv r p x * (φ : ℝ → ℝ) x =
        ∫ x in α..β, iteratedDeriv r p x * (φ : ℝ → ℝ) x := by
      rw [intervalIntegral.integral_of_le hαβ.le]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_erealOpenInterval a b)
        (Set.Ioc_subset_Icc_self.trans hIcc) fun x hx ↦ by
          have hm : x ∉ Set.Ioo α β := fun hmem ↦ hx.2 ⟨hmem.1, hmem.2.le⟩
          have h0 : (φ : ℝ → ℝ) x = 0 := by simpa using hφ0 0 x hm
          simp [h0]
    rw [hint_L, hint_R]
    clear hp_cont hw_cont hint_L hint_R
    induction r generalizing p with
    | zero => simp
    | succ r ih =>
        have hp' : ContDiffOn ℝ r (deriv p) (erealOpenInterval a b) :=
          hp.deriv_of_isOpen hU le_rfl
        have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := p) (u' := deriv p)
          (v := iteratedDeriv r (φ : ℝ → ℝ))
          (v' := iteratedDeriv (r + 1) (φ : ℝ → ℝ))
          (fun x hx ↦ by
            rw [Set.uIcc_of_le hαβ.le] at hx
            exact ((hp.contDiffAt (hU.mem_nhds (hIcc hx))).differentiableAt
              (by norm_num)).hasDerivAt)
          (fun x _ ↦ by
            rw [iteratedDeriv_succ]
            exact ((contDiff_infty_iff_deriv.mp
              (contDiff_infty_iteratedDeriv_real φ.contDiff r)).1.differentiableAt).hasDerivAt)
          ((hp'.continuousOn.mono hIcc).intervalIntegrable_of_Icc hαβ.le)
          ((contDiff_infty_iteratedDeriv_real φ.contDiff (r + 1)).continuous.intervalIntegrable α β)
        have hβ : iteratedDeriv r (φ : ℝ → ℝ) β = 0 := hφ0 r β (by simp)
        have hα0 : iteratedDeriv r (φ : ℝ → ℝ) α = 0 := hφ0 r α (by simp)
        rw [hβ, hα0, mul_zero, mul_zero, sub_zero] at h_ibp
        have hstep : ∫ x in α..β, p x * iteratedDeriv (r + 1) (φ : ℝ → ℝ) x =
            -∫ x in α..β, deriv p x * iteratedDeriv r (φ : ℝ → ℝ) x := by
          rw [h_ibp, zero_sub]
        rw [hstep, ih hp']
        have hiter : iteratedDeriv r (deriv p) = iteratedDeriv (r + 1) p := by
          rw [iteratedDeriv_succ']
        rw [hiter, pow_succ']; ring
  · have hemp : erealOpenInterval a b = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (mt erealOpenInterval_nonempty_iff.mp hab)
    simp [hemp]

/-- Weak-derivative factorization coefficient function `c_{n, m}(x)` (Remark `\label{rem2.4}`),
replacing the classical derivative `(a_j a_k)^{(k + j - 2m)}` by the weak derivative
`w_{j, k, m - j}` of order `k - j - 2(m - j) = k + j - 2m`. -/
noncomputable def weakFactorizationCoeff (n : ℕ) (coeff : ℕ → ℝ → ℝ)
    (w : ℕ → ℕ → ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  -coeff m x ^ 2 -
    ∑ j ∈ Finset.Iic m,
      ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
        (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          w j k (m - j) x

/-- Explicit unfolding of `weakFactorizationCoeff n coeff w m x`. -/
theorem weakFactorizationCoeff_def (n : ℕ) (coeff : ℕ → ℝ → ℝ)
    (w : ℕ → ℕ → ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    weakFactorizationCoeff n coeff w m x =
      -coeff m x ^ 2 -
        ∑ j ∈ Finset.Iic m,
          ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
            (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
              w j k (m - j) x :=
  rfl

/-- First-order weak factorization coefficient formula `c_{1, 0}(x) = -a_0(x)^2 + w(x)`. -/
@[simp]
theorem weakFactorizationCoeff_one_zero (coeff : ℕ → ℝ → ℝ)
    (w : ℕ → ℕ → ℕ → ℝ → ℝ) (x : ℝ) :
    weakFactorizationCoeff 1 coeff w 0 x = -coeff 0 x ^ 2 + w 0 1 0 x := by
  rw [weakFactorizationCoeff_def]
  rw [show (Finset.Iic 0 : Finset ℕ) = {0} from rfl, Finset.sum_singleton,
    show Finset.Icc (max (0 + 1) (2 * 0 - 0)) 1 = {1} from rfl, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_one, lucasDerivCoeff_zero_right le_rfl, Int.cast_one, mul_one]
  ring

private lemma locallyIntegrableOn_coeff_mul_of_weak {a b : EReal} {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    {w : ℕ → ℕ → ℕ → ℝ → ℝ}
    (hloc : ∀ k ≤ n, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b))
    (hweak : ∀ j k, j < k → k ≤ n → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b))
    {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    LocallyIntegrableOn (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b) := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact (hweak j k hlt hk 0 (Nat.zero_le _)).1
  · simpa only [sq] using hloc j hj
  · have h := (hweak k j hgt hj 0 (Nat.zero_le _)).1
    have hfn : (fun x ↦ coeff j x * coeff k x) = fun x ↦ coeff k x * coeff j x :=
      funext fun _ ↦ mul_comm _ _
    rwa [hfn]

private lemma integrableOn_weakFactorizationCoeff_mul_norm_sq
    {a b : EReal} {n m : ℕ} (hm : m < n) {coeff : ℕ → ℝ → ℝ} {w : ℕ → ℕ → ℕ → ℝ → ℝ}
    (hloc : ∀ k ≤ n, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b))
    (hweak : ∀ j k, j < k → k ≤ n → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn
      (fun x ↦ weakFactorizationCoeff n coeff w m x * ‖iteratedDeriv m f x‖ ^ 2)
      (erealOpenInterval a b) := by
  have hmeas := measurableSet_erealOpenInterval a b
  have hg_cont : Continuous (fun x ↦ ‖iteratedDeriv m f x‖ ^ 2) :=
    (contDiff_infty_iteratedDeriv_any hf m).continuous.norm.pow 2
  have hg_supp : HasCompactSupport (fun x ↦ ‖iteratedDeriv m f x‖ ^ 2) :=
    hasCompactSupport_norm_sq (hasCompactSupport_iteratedDeriv m hsupp)
  have hg_tsupp : tsupport (fun x ↦ ‖iteratedDeriv m f x‖ ^ 2) ⊆ erealOpenInterval a b :=
    (tsupport_norm_sq_subset _).trans ((tsupport_iteratedDeriv_subset m f).trans ht)
  have hterm0 : IntegrableOn (fun x ↦ (-coeff m x ^ 2) * ‖iteratedDeriv m f x‖ ^ 2)
      (erealOpenInterval a b) :=
    integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas (hloc m (by omega)).neg
      hg_cont hg_supp hg_tsupp
  have hsum_int : IntegrableOn
      (fun x ↦ ∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
        ((-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) * w j k (m - j) x) *
          ‖iteratedDeriv m f x‖ ^ 2)
      (erealOpenInterval a b) := by
    refine integrableOn_finsetSum fun j hj ↦ integrableOn_finsetSum fun k hk ↦ ?_
    rw [Finset.mem_Iic] at hj; rw [Finset.mem_Icc] at hk
    have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans (le_max_left _ _) hk.1)
    have h2m : 2 * m - j ≤ k := le_trans (le_max_right _ _) hk.1
    have hℓ : m - j ≤ (k - j) / 2 := by omega
    have hw_loc := (hweak j k hjk hk.2 (m - j) hℓ).2.1
    exact integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas
      (hw_loc.smul ((-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ)))
      hg_cont hg_supp hg_tsupp
  refine (hterm0.sub hsum_int).congr_fun (fun x _ ↦ ?_) hmeas
  change (-coeff m x ^ 2) * ‖iteratedDeriv m f x‖ ^ 2 -
      (∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
        ((-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) * w j k (m - j) x) *
          ‖iteratedDeriv m f x‖ ^ 2) =
    weakFactorizationCoeff n coeff w m x * ‖iteratedDeriv m f x‖ ^ 2
  rw [weakFactorizationCoeff_def, sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

private lemma integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq_real
    {a b : EReal} (_hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    {w : ℕ → ℕ → ℕ → ℝ → ℝ}
    (hloc : ∀ k ≤ n, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b))
    (hweak : ∀ j k, j < k → k ≤ n → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    (∫ x in erealOpenInterval a b, (coeff n x * iteratedDeriv n f x) ^ 2) -
        ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            weakFactorizationCoeff n coeff w m x * iteratedDeriv m f x ^ 2 =
      ∫ x in erealOpenInterval a b, diffOp n coeff f x ^ 2 := by
  have hU := isOpen_erealOpenInterval a b
  have hmeas := measurableSet_erealOpenInterval a b
  have hprod_loc : ∀ j ≤ n, ∀ k ≤ n,
      LocallyIntegrableOn (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b) :=
    fun j hj k hk ↦ locallyIntegrableOn_coeff_mul_of_weak hloc hweak hj hk
  have hterm_prod_int : ∀ j ≤ n, ∀ k ≤ n,
      IntegrableOn (fun x ↦ (coeff j x * coeff k x) *
          (iteratedDeriv j f x * iteratedDeriv k f x))
        (erealOpenInterval a b) := by
    intro j hj k hk
    have hgj : ContDiff ℝ ∞ (iteratedDeriv j f) := contDiff_infty_iteratedDeriv_real hf j
    have hgk : ContDiff ℝ ∞ (iteratedDeriv k f) := contDiff_infty_iteratedDeriv_real hf k
    refine integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas (hprod_loc j hj k hk)
      (hgj.continuous.mul hgk.continuous)
      (hasCompactSupport_mul_left (hasCompactSupport_iteratedDeriv j hsupp))
      (tsupport_mul_subset_left.trans ((tsupport_iteratedDeriv_subset j f).trans ht))
  have hint_top : IntegrableOn (fun x ↦ (coeff n x * iteratedDeriv n f x) ^ 2)
      (erealOpenInterval a b) := by
    simpa [sq, mul_mul_mul_comm] using hterm_prod_int n le_rfl n le_rfl
  have hint_op : IntegrableOn (fun x ↦ diffOp n coeff f x ^ 2) (erealOpenInterval a b) := by
    have hexp : (fun x ↦ diffOp n coeff f x ^ 2) =
        fun x ↦ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (coeff j x * coeff k x) * (iteratedDeriv j f x * iteratedDeriv k f x) := by
      ext x
      rw [diffOp_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    refine integrableOn_finsetSum fun j hj ↦ integrableOn_finsetSum fun k hk ↦ ?_
    rw [Finset.mem_range] at hj hk
    exact hterm_prod_int j (by omega) k (by omega)
  suffices hmain :
      (∫ x in erealOpenInterval a b,
          (coeff n x * iteratedDeriv n f x) ^ 2 - diffOp n coeff f x ^ 2) =
        ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            weakFactorizationCoeff n coeff w m x * iteratedDeriv m f x ^ 2 by
    rw [integral_sub hint_top hint_op] at hmain; linarith
  have hpt : ∀ x,
      (coeff n x * iteratedDeriv n f x) ^ 2 - diffOp n coeff f x ^ 2 =
        -(∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2) -
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
            ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
              (lucasDerivCoeff (k - j) ℓ : ℝ) *
                ((coeff j x * coeff k x) *
                  iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x) := by
    intro x
    rw [diffOp_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [sq_sum_range_succ_real]
    have hdiag : (∑ m ∈ Finset.range (n + 1), (coeff m x * iteratedDeriv m f x) ^ 2) =
        (∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2) +
          (coeff n x * iteratedDeriv n f x) ^ 2 := by
      rw [Finset.sum_range_succ]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag]
    have hsub_eq : (coeff n x * iteratedDeriv n f x) ^ 2 -
        ((∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2) +
          (coeff n x * iteratedDeriv n f x) ^ 2 +
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
            2 * (coeff j x * iteratedDeriv j f x) * (coeff k x * iteratedDeriv k f x)) =
        -(∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2) -
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
            2 * (coeff j x * iteratedDeriv j f x) * (coeff k x * iteratedDeriv k f x) := by ring
    rw [hsub_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have h_lucas := two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff_of_contDiffAt
      (𝕜 := ℝ) (n := k - j) (f := iteratedDeriv j f) (x := x)
      (((contDiff_infty_iteratedDeriv_real hf j).of_le (by simp)).contDiffAt)
    have hadd_iter : iteratedDeriv (k - j) (iteratedDeriv j f) x = iteratedDeriv k f x := by
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        show k - j + j = k by omega]
    rw [hadd_iter] at h_lucas
    rw [show 2 * (coeff j x * iteratedDeriv j f x) * (coeff k x * iteratedDeriv k f x) =
      (coeff j x * coeff k x) * (2 * iteratedDeriv j f x * iteratedDeriv k f x) by ring,
      h_lucas, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hadd_jl : iteratedDeriv ℓ (iteratedDeriv j f) = iteratedDeriv (j + ℓ) f := by
      ext y
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm ℓ j]
    rw [hadd_jl]; ring
  simp_rw [hpt]
  have hint_sq : ∀ m ∈ Finset.range n,
      IntegrableOn (fun x ↦ coeff m x ^ 2 * iteratedDeriv m f x ^ 2)
        (erealOpenInterval a b) := by
    intro m hm; rw [Finset.mem_range] at hm
    simpa [sq, mul_mul_mul_comm] using hterm_prod_int m (by omega) m (by omega)
  have hint_ct : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.Icc (j + 1) n,
      ∀ ℓ ∈ Finset.range ((k - j) / 2 + 1),
        IntegrableOn
          (fun x ↦ (lucasDerivCoeff (k - j) ℓ : ℝ) *
            ((coeff j x * coeff k x) *
              iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x))
          (erealOpenInterval a b) := by
    intro j hj k hk ℓ _; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hk
    have hφ_cd : ContDiff ℝ ∞ (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) :=
      (contDiff_infty_iteratedDeriv_real hf (j + ℓ)).pow 2
    have hφ_supp : HasCompactSupport (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) :=
      hasCompactSupport_sq_real (hasCompactSupport_iteratedDeriv (j + ℓ) hsupp)
    have hφ_tsupp : tsupport (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) ⊆
        erealOpenInterval a b :=
      (tsupport_sq_subset_real _).trans ((tsupport_iteratedDeriv_subset (j + ℓ) f).trans ht)
    have hmul_eq : (fun x ↦ (lucasDerivCoeff (k - j) ℓ : ℝ) *
        ((coeff j x * coeff k x) *
          iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x)) =
        fun x ↦ ((lucasDerivCoeff (k - j) ℓ : ℝ) * (coeff j x * coeff k x)) *
          iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x := by
      ext x; ring
    rw [hmul_eq]
    exact integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas
      ((hprod_loc j (by omega) k hk.2).smul (lucasDerivCoeff (k - j) ℓ : ℝ))
      (contDiff_infty_iteratedDeriv_real hφ_cd (k - j - 2 * ℓ)).continuous
      (hasCompactSupport_iteratedDeriv (k - j - 2 * ℓ) hφ_supp)
      ((tsupport_iteratedDeriv_subset (k - j - 2 * ℓ) _).trans hφ_tsupp)
  have hint_sq_neg : IntegrableOn
      (fun x ↦ -∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2)
      (erealOpenInterval a b) :=
    (integrableOn_finsetSum hint_sq).neg
  have hint_ct_sum : IntegrableOn
      (fun x ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
          (lucasDerivCoeff (k - j) ℓ : ℝ) *
            ((coeff j x * coeff k x) *
              iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x))
      (erealOpenInterval a b) :=
    integrableOn_finsetSum fun j hj ↦ integrableOn_finsetSum fun k hk ↦
      integrableOn_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ
  have hsum3_eq :
      (∫ x in erealOpenInterval a b,
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
            ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
              (lucasDerivCoeff (k - j) ℓ : ℝ) *
                ((coeff j x * coeff k x) *
                  iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x)) =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
          ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
            ∫ x in erealOpenInterval a b,
              (lucasDerivCoeff (k - j) ℓ : ℝ) *
                ((coeff j x * coeff k x) *
                  iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x) := by
    rw [setIntegral_finsetSum fun j hj ↦ integrableOn_finsetSum fun k hk ↦
      integrableOn_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [setIntegral_finsetSum fun k hk ↦ integrableOn_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ]
    exact Finset.sum_congr rfl fun k hk ↦ setIntegral_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ
  rw [integral_sub hint_sq_neg hint_ct_sum, integral_neg,
    setIntegral_finsetSum hint_sq, hsum3_eq]
  have hcross_ibp :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
          ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
            ∫ x in erealOpenInterval a b,
              (lucasDerivCoeff (k - j) ℓ : ℝ) *
                ((coeff j x * coeff k x) *
                  iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x)) =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
          ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
            ∫ x in erealOpenInterval a b,
              (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) ((j + ℓ) - j) : ℝ) *
                w j k ((j + ℓ) - j) x * iteratedDeriv (j + ℓ) f x ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦
      Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hj hℓ; rw [Finset.mem_Icc] at hk
    have hφ_cd : ContDiff ℝ ∞ (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) :=
      (contDiff_infty_iteratedDeriv_real hf (j + ℓ)).pow 2
    have hφ_supp : HasCompactSupport (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) :=
      hasCompactSupport_sq_real (hasCompactSupport_iteratedDeriv (j + ℓ) hsupp)
    have hφ_tsupp : tsupport (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) ⊆
        erealOpenInterval a b :=
      (tsupport_sq_subset_real _).trans ((tsupport_iteratedDeriv_subset (j + ℓ) f).trans ht)
    have hibp := (hweak j k (by omega) hk.2 ℓ (by omega)).integral_mul_iteratedDeriv_eq
      hU hφ_cd hφ_supp hφ_tsupp
    have hpow_even : (-1 : ℝ) ^ (k - j - 2 * ℓ) = (-1 : ℝ) ^ (k - j) := by
      have hs : k - j = (k - j - 2 * ℓ) + 2 * ℓ := by omega
      nth_rw 2 [hs]; rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [integral_const_mul, hibp, hpow_even, ← mul_assoc, ← integral_const_mul,
      show (j + ℓ) - j = ℓ by omega]
    exact setIntegral_congr_fun hmeas fun _ _ ↦ by ring
  rw [hcross_ibp,
    sum_lucas_reindexing_weak n (fun j k m ↦
      ∫ x in erealOpenInterval a b,
        (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          w j k (m - j) x * iteratedDeriv m f x ^ 2),
    ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hint_in : ∀ j ∈ Finset.Iic m, ∀ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
      IntegrableOn
        (fun x ↦ (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          w j k (m - j) x * iteratedDeriv m f x ^ 2)
        (erealOpenInterval a b) := by
    intro j hj k hk
    rw [Finset.mem_Iic] at hj; rw [Finset.mem_Icc] at hk
    have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans (le_max_left _ _) hk.1)
    have h2m : 2 * m - j ≤ k := le_trans (le_max_right _ _) hk.1
    have hℓ : m - j ≤ (k - j) / 2 := by omega
    have hw_loc := (hweak j k hjk hk.2 (m - j) hℓ).2.1
    have hfm_cd : ContDiff ℝ ∞ (fun y ↦ iteratedDeriv m f y ^ 2) :=
      (contDiff_infty_iteratedDeriv_real hf m).pow 2
    have hfm_supp : HasCompactSupport (fun y ↦ iteratedDeriv m f y ^ 2) :=
      hasCompactSupport_sq_real (hasCompactSupport_iteratedDeriv m hsupp)
    have hfm_tsupp : tsupport (fun y ↦ iteratedDeriv m f y ^ 2) ⊆ erealOpenInterval a b :=
      (tsupport_sq_subset_real _).trans ((tsupport_iteratedDeriv_subset m f).trans ht)
    have hmul_eq : (fun x ↦ (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
        w j k (m - j) x * iteratedDeriv m f x ^ 2) =
        fun x ↦ ((-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          w j k (m - j) x) * iteratedDeriv m f x ^ 2 := by ext x; ring
    rw [hmul_eq]
    exact integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas
      (hw_loc.smul ((-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ)))
      hfm_cd.continuous hfm_supp hfm_tsupp
  have hpull :
      -(∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
          ∫ x in erealOpenInterval a b,
            (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
              w j k (m - j) x * iteratedDeriv m f x ^ 2) =
        ∫ x in erealOpenInterval a b,
          -(∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
            (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
              w j k (m - j) x * iteratedDeriv m f x ^ 2) := by
    rw [integral_neg, setIntegral_finsetSum
      (fun j hj ↦ integrableOn_finsetSum fun k hk ↦ hint_in j hj k hk)]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      (setIntegral_finsetSum fun k hk ↦ hint_in j hj k hk).symm
  have hint_m1 : IntegrableOn
      (fun x ↦ -(coeff m x ^ 2 * iteratedDeriv m f x ^ 2)) (erealOpenInterval a b) :=
    (hint_sq m hm).neg
  have hint_m2 : IntegrableOn
      (fun x ↦ -∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
        (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          w j k (m - j) x * iteratedDeriv m f x ^ 2) (erealOpenInterval a b) :=
    (integrableOn_finsetSum fun j hj ↦
      integrableOn_finsetSum fun k hk ↦ hint_in j hj k hk).neg
  rw [← integral_neg, hpull, ← integral_add hint_m1 hint_m2]
  refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
  rw [weakFactorizationCoeff_def, sub_eq_add_neg, add_mul, neg_mul, neg_mul, Finset.sum_mul]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact `L²` remainder identity under weak derivatives (Remark `\label{rem2.4}`):
when `coeff k ∈ L²_{loc}((a, b))` for `k ≤ n` and `coeff j * coeff k` has weak `(k - j - 2ℓ)`-th
derivative `w j k ℓ` on `(a, b)` for `j < k ≤ n` and `ℓ ≤ (k - j) / 2`, every smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)` satisfies
`∫_{(a, b)} ‖a_n f^{(n)}‖^2 - ∑_{m = 0}^{n - 1} ∫_{(a, b)} c_{n, m}^{weak} ‖f^{(m)}‖^2 =
∫_{(a, b)} ‖T f‖^2`. -/
theorem integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    {w : ℕ → ℕ → ℕ → ℝ → ℝ}
    (hloc : ∀ k ≤ n, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b))
    (hweak : ∀ j k, j < k → k ≤ n → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    (∫ x in erealOpenInterval a b, ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2) -
        ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            weakFactorizationCoeff n coeff w m x * ‖iteratedDeriv m f x‖ ^ 2 =
      ∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 := by
  have hmeas := measurableSet_erealOpenInterval a b
  let f₁ : ℝ → ℝ := fun x ↦ RCLike.re (f x)
  let f₂ : ℝ → ℝ := fun x ↦ RCLike.im (f x)
  have hf₁ : ContDiff ℝ ∞ f₁ := (RCLike.reCLM (K := 𝕜)).contDiff.comp hf
  have hf₂ : ContDiff ℝ ∞ f₂ := (RCLike.imCLM (K := 𝕜)).contDiff.comp hf
  have hsupp₁ : HasCompactSupport f₁ := hsupp.comp_left (map_zero (RCLike.reCLM (K := 𝕜)))
  have hsupp₂ : HasCompactSupport f₂ := hsupp.comp_left (map_zero (RCLike.imCLM (K := 𝕜)))
  have ht₁ : tsupport f₁ ⊆ erealOpenInterval a b :=
    (tsupport_comp_subset (map_zero (RCLike.reCLM (K := 𝕜))) f).trans ht
  have ht₂ : tsupport f₂ ⊆ erealOpenInterval a b :=
    (tsupport_comp_subset (map_zero (RCLike.imCLM (K := 𝕜))) f).trans ht
  have h_re := integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq_real hab hloc hweak
    hf₁ hsupp₁ ht₁
  have h_im := integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq_real hab hloc hweak
    hf₂ hsupp₂ ht₂
  have hderiv_re : ∀ k x, iteratedDeriv k f₁ x = RCLike.re (iteratedDeriv k f x) := fun k x ↦
    iteratedDeriv_comp_clm_real (RCLike.reCLM (K := 𝕜)) hf x
  have hderiv_im : ∀ k x, iteratedDeriv k f₂ x = RCLike.im (iteratedDeriv k f x) := fun k x ↦
    iteratedDeriv_comp_clm_real (RCLike.imCLM (K := 𝕜)) hf x
  have hnorm_deriv : ∀ m x, ‖iteratedDeriv m f x‖ ^ 2 =
      iteratedDeriv m f₁ x ^ 2 + iteratedDeriv m f₂ x ^ 2 := fun m x ↦ by
    rw [hderiv_re, hderiv_im, RCLike.norm_sq_eq_def]; ring
  have hnorm_top : ∀ x, ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2 =
      (coeff n x * iteratedDeriv n f₁ x) ^ 2 + (coeff n x * iteratedDeriv n f₂ x) ^ 2 := fun x ↦ by
    rw [← RCLike.real_smul_eq_coe_mul, RCLike.norm_sq_eq_def, RCLike.smul_re, RCLike.smul_im,
      hderiv_re, hderiv_im]
    ring
  have hnorm_op : ∀ x, ‖diffOp n coeff f x‖ ^ 2 =
      diffOp n coeff f₁ x ^ 2 + diffOp n coeff f₂ x ^ 2 := fun x ↦ by
    have hre_op : RCLike.re (diffOp n coeff f x) = diffOp n coeff f₁ x := by
      rw [diffOp_apply, diffOp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, hderiv_re]; simp
    have him_op : RCLike.im (diffOp n coeff f x) = diffOp n coeff f₂ x := by
      rw [diffOp_apply, diffOp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_im, hderiv_im]; simp
    rw [RCLike.norm_sq_eq_def, ← sq, ← sq, hre_op, him_op]
  have hint_top_real : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ erealOpenInterval a b →
      IntegrableOn (fun x ↦ (coeff n x * iteratedDeriv n g x) ^ 2) (erealOpenInterval a b) := by
    intro g hg hsg htg
    have hgd := contDiff_infty_iteratedDeriv_real hg n
    have heq : (fun x ↦ (coeff n x * iteratedDeriv n g x) ^ 2) =
        fun x ↦ coeff n x ^ 2 * iteratedDeriv n g x ^ 2 := by ext x; ring
    rw [heq]
    exact integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas (hloc n le_rfl)
      (hgd.continuous.pow 2)
      (hasCompactSupport_sq_real (hasCompactSupport_iteratedDeriv n hsg))
      ((tsupport_sq_subset_real _).trans ((tsupport_iteratedDeriv_subset n g).trans htg))
  have hint_op_real : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ erealOpenInterval a b →
      IntegrableOn (fun x ↦ diffOp n coeff g x ^ 2) (erealOpenInterval a b) := by
    intro g hg hsg htg
    have hexp : (fun x ↦ diffOp n coeff g x ^ 2) =
        fun x ↦ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (coeff j x * coeff k x) * (iteratedDeriv j g x * iteratedDeriv k g x) := by
      ext x; rw [diffOp_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    refine integrableOn_finsetSum fun j hj ↦ integrableOn_finsetSum fun k hk ↦ ?_
    rw [Finset.mem_range] at hj hk
    have hgj := contDiff_infty_iteratedDeriv_real hg j
    have hgk := contDiff_infty_iteratedDeriv_real hg k
    exact integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas
      (locallyIntegrableOn_coeff_mul_of_weak hloc hweak (by omega) (by omega))
      (hgj.continuous.mul hgk.continuous)
      (hasCompactSupport_mul_left (hasCompactSupport_iteratedDeriv j hsg))
      (tsupport_mul_subset_left.trans ((tsupport_iteratedDeriv_subset j g).trans htg))
  have hint_top₁ := hint_top_real f₁ hf₁ hsupp₁ ht₁
  have hint_top₂ := hint_top_real f₂ hf₂ hsupp₂ ht₂
  have hint_op₁ := hint_op_real f₁ hf₁ hsupp₁ ht₁
  have hint_op₂ := hint_op_real f₂ hf₂ hsupp₂ ht₂
  simp_rw [hnorm_top, hnorm_deriv, hnorm_op, mul_add]
  rw [integral_add hint_top₁ hint_top₂, integral_add hint_op₁ hint_op₂]
  have hsum_split :
      (∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            weakFactorizationCoeff n coeff w m x * iteratedDeriv m f₁ x ^ 2 +
              weakFactorizationCoeff n coeff w m x * iteratedDeriv m f₂ x ^ 2) =
        (∑ m ∈ Finset.range n,
            ∫ x in erealOpenInterval a b,
              weakFactorizationCoeff n coeff w m x * iteratedDeriv m f₁ x ^ 2) +
          ∑ m ∈ Finset.range n,
            ∫ x in erealOpenInterval a b,
              weakFactorizationCoeff n coeff w m x * iteratedDeriv m f₂ x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hm1 : IntegrableOn
        (fun x ↦ weakFactorizationCoeff n coeff w m x * iteratedDeriv m f₁ x ^ 2)
        (erealOpenInterval a b) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        integrableOn_weakFactorizationCoeff_mul_norm_sq (𝕜 := ℝ) hm hloc hweak hf₁ hsupp₁ ht₁
    have hm2 : IntegrableOn
        (fun x ↦ weakFactorizationCoeff n coeff w m x * iteratedDeriv m f₂ x ^ 2)
        (erealOpenInterval a b) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        integrableOn_weakFactorizationCoeff_mul_norm_sq (𝕜 := ℝ) hm hloc hweak hf₂ hsupp₂ ht₂
    exact integral_add hm1 hm2
  rw [hsum_split]; linarith

/-- General `n` weak-regularity extension of the higher-order integral inequality
(Remark `\label{rem2.4}`): if `a < b`, `coeff k ∈ L²_{loc}((a, b))` for `k ≤ n`, and
`coeff j * coeff k` admits weak `(k - j - 2ℓ)`-th derivative `w j k ℓ` on `(a, b)` for
`j < k ≤ n` and `ℓ ≤ (k - j) / 2`, then every smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (a, b)` satisfies integrability of all terms and
`∑_{m = 0}^{n - 1} ∫_{(a, b)} c_{n, m}^{weak} ‖f^{(m)}‖^2 ≤ ∫_{(a, b)} ‖a_n f^{(n)}‖^2`. -/
theorem integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    {w : ℕ → ℕ → ℕ → ℝ → ℝ}
    (hloc : ∀ k ≤ n, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b))
    (hweak : ∀ j k, j < k → k ≤ n → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn
        (fun x ↦ ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2)
        (erealOpenInterval a b) ∧
      (∀ m < n, IntegrableOn
        (fun x ↦ weakFactorizationCoeff n coeff w m x * ‖iteratedDeriv m f x‖ ^ 2)
        (erealOpenInterval a b)) ∧
      ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            weakFactorizationCoeff n coeff w m x * ‖iteratedDeriv m f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b,
          ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2 := by
  have hmeas := measurableSet_erealOpenInterval a b
  have hrem := integral_mul_iteratedDeriv_sq_sub_sum_weakFactorization_eq hab hloc hweak
    hf hsupp ht
  have hnn : 0 ≤ ∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 :=
    setIntegral_nonneg hmeas fun _ _ ↦ sq_nonneg _
  have hint_top : IntegrableOn
      (fun x ↦ ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2)
      (erealOpenInterval a b) := by
    have heq : (fun x ↦ ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2) =
        fun x ↦ coeff n x ^ 2 * ‖iteratedDeriv n f x‖ ^ 2 := by
      ext x; simp [norm_mul, mul_pow, sq_abs]
    rw [heq]
    have hgn : ContDiff ℝ ∞ (iteratedDeriv n f) := contDiff_infty_iteratedDeriv_any hf n
    exact integrableOn_mul_of_locallyIntegrableOn_of_tsupport hmeas (hloc n le_rfl)
      (hgn.continuous.norm.pow 2)
      (hasCompactSupport_norm_sq (hasCompactSupport_iteratedDeriv n hsupp))
      ((tsupport_norm_sq_subset _).trans ((tsupport_iteratedDeriv_subset n f).trans ht))
  refine ⟨hint_top, fun m hm ↦
    integrableOn_weakFactorizationCoeff_mul_norm_sq hm hloc hweak hf hsupp ht, by linarith⟩

/-- Weak-regularity extension of the higher-order integral inequality for bundled complex test
functions `f ∈ 𝓓(erealOpens a b, ℂ)` (Remark `\label{rem2.4}`). -/
theorem integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization_testFunction
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    {w : ℕ → ℕ → ℕ → ℝ → ℝ}
    (hloc : ∀ k ≤ n, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b))
    (hweak : ∀ j k, j < k → k ≤ n → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b))
    (f : 𝓓(erealOpens a b, ℂ)) :
    ∑ m ∈ Finset.range n,
        ∫ x in erealOpenInterval a b,
          weakFactorizationCoeff n coeff w m x * ‖iteratedDeriv m (f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in erealOpenInterval a b,
        ‖(coeff n x : ℂ) * iteratedDeriv n (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization hab hloc hweak
    f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-- First-order (`n = 1`) weak-regularity factorization inequality (Remark `\label{rem2.4}`):
if `a < b`, `a_0^2, a_1^2, a_0 a_1 ∈ L^1_{loc}((a, b))`, and `a_0 a_1` has weak derivative
`w ∈ L^1_{loc}((a, b))` on `(a, b)`, then for every smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (a, b)`, both integrals are finite and
`∫_{(a, b)} (-a_0(x)^2 + w(x)) ‖f(x)‖^2 dx ≤ ∫_{(a, b)} a_1(x)^2 ‖f'(x)‖^2 dx`. -/
theorem integral_first_order_factorization_le_of_weakDeriv
    {a b : EReal} (hab : a < b) {a₀ a₁ w : ℝ → ℝ}
    (ha₀ : LocallyIntegrableOn (fun x ↦ a₀ x ^ 2) (erealOpenInterval a b))
    (ha₁ : LocallyIntegrableOn (fun x ↦ a₁ x ^ 2) (erealOpenInterval a b))
    (hprod : LocallyIntegrableOn (fun x ↦ a₀ x * a₁ x) (erealOpenInterval a b))
    (hw : HasWeakIteratedDerivOn (fun x ↦ a₀ x * a₁ x) w 1 (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ (-a₀ x ^ 2 + w x) * ‖f x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2) (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, (-a₀ x ^ 2 + w x) * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
  let coeff : ℕ → ℝ → ℝ := fun k ↦ if k = 0 then a₀ else a₁
  let w' : ℕ → ℕ → ℕ → ℝ → ℝ := fun _ _ _ ↦ w
  have hloc : ∀ k ≤ 1, LocallyIntegrableOn (fun x ↦ coeff k x ^ 2) (erealOpenInterval a b) := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa [coeff] using ha₀
    · simpa [coeff] using ha₁
  have hweak : ∀ j k, j < k → k ≤ 1 → ∀ ℓ ≤ (k - j) / 2,
      HasWeakIteratedDerivOn (fun x ↦ coeff j x * coeff k x) (w' j k ℓ)
        (k - j - 2 * ℓ) (erealOpenInterval a b) := by
    intro j k hjk hk ℓ hℓ
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 1 := by omega
    obtain rfl : ℓ = 0 := by omega
    exact ⟨hprod, hw.2.1, hw.2.2⟩
  have hnorm_rhs : (fun x ↦ ‖(coeff 1 x : 𝕜) * iteratedDeriv 1 f x‖ ^ 2) =
      fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
    ext x
    simp [coeff, iteratedDeriv_one, norm_mul, mul_pow]
  have h_lhs_eq : (fun x ↦ weakFactorizationCoeff 1 coeff w' 0 x * ‖iteratedDeriv 0 f x‖ ^ 2) =
      fun x ↦ (-a₀ x ^ 2 + w x) * ‖f x‖ ^ 2 := by ext x; simp [coeff, w']
  obtain ⟨hint_top, hint_m, hineq⟩ :=
    integral_mul_iteratedDeriv_sq_ge_sum_weakFactorization hab hloc hweak hf hsupp ht
  have hint0 := hint_m 0 zero_lt_one
  rw [h_lhs_eq] at hint0
  rw [hnorm_rhs] at hint_top
  rw [Finset.sum_range_one, h_lhs_eq, hnorm_rhs] at hineq
  exact ⟨hint0, hint_top, hineq⟩

end Papers.arxiv_2509_14513
