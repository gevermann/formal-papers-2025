module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.PhiDivergence
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace
public import PaperLib.Probability.Copula.Multivariate.Basic
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import TauCeti.Analysis.CompletelyMonotone.Basic
import PaperLib.Probability.Copula.Multivariate.Calculus
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv

/-!
# Piecewise Non-Differentiable Generators, Bell Polynomials, and Kimberling's Theorem

This module formalizes three foundational components for power-divergence and Archimedean copulas
under standard Lean axioms:

1. **Piecewise non-`C¹` Archimedean generator (`phiPw`, `phiPwInv`, `phiPwOp`)**: an extended
   $\phi$-divergence generator (`isExtendedPhiDivGenerator_phiPw`) on `(0, 1]` with `φ(1) = 0`,
   `φ'(1) = 0`, `φ''(1) = 2 > 0`, and `lim_{x → 0⁺} φ(x) = ∞` that fails to be differentiable at
   `x = 1 / 2`, together with its strict inverse `phiPwInv = extendedPhiDivInv phiPw` on `[0, ∞)`
   failing differentiability at `t = 1 / 4`, generating a valid bivariate copula
   (`isCopula_phiPwOp_two`, `extendedPhiDivCopula_phiPw_apply`) that fails to define a `d`-copula
   in any dimension `d ≥ 3` (`not_isMultivariateCopula_phiPwOp`).
2. **Incomplete exponential Bell polynomial sign-alternation and quadratic recurrence**:
   sign-alternation `(-1)^k B_{k, j}(x₁, …, x_{k - j + 1}) ≥ 0` when `(-1)^m x_m ≥ 0` for
   `1 ≤ m ≤ k - j + 1` (`bellPoly_altSign_nonneg`, `bellPoly_nonneg_of_even`,
   `bellPoly_nonpos_of_odd`), and the `j = 2` binomial recurrence `incompleteBellPoly_two_eq_sum`.
3. **Kimberling's theorem (`isMultivariateCopula_strictArchimedeanMultiOp`)**: every continuous
   completely monotone function `ψ` on `[0, ∞)` with `ψ(0) = 1` and `lim_{t → ∞} ψ(t) = 0` is a
   strict Laplace-type generator
   (`strictLaplaceGenerator_of_isContinuousCompletelyMonotoneOnIoi`) and generates a valid
   `d`-dimensional Archimedean copula `strictArchimedeanMultiOp ψ d` for every dimension `d`.

## Main declarations

* `Papers.arxiv_2510_06177.phiPw`, `Papers.arxiv_2510_06177.phiPwInv`,
  `Papers.arxiv_2510_06177.phiPwOp`: piecewise generator, strict inverse, and `d`-ary operation.
* `Papers.arxiv_2510_06177.phiPw_one`, `Papers.arxiv_2510_06177.hasDerivAt_phiPw_one`,
  `Papers.arxiv_2510_06177.deriv_deriv_phiPw_one`, `Papers.arxiv_2510_06177.convexOn_phiPw_Ioi`,
  `Papers.arxiv_2510_06177.strictAntiOn_phiPw_Ioc`,
  `Papers.arxiv_2510_06177.tendsto_phiPw_nhdsGT_zero`,
  `Papers.arxiv_2510_06177.isExtendedPhiDivGenerator_phiPw`,
  `Papers.arxiv_2510_06177.not_differentiableAt_phiPw_half`: regularity, extended
  $\phi$-divergence generator verification, and kink properties of `phiPw`.
* `Papers.arxiv_2510_06177.phiPwInv_mem_Ioc`, `Papers.arxiv_2510_06177.phiPw_phiPwInv`,
  `Papers.arxiv_2510_06177.phiPwInv_phiPw`,
  `Papers.arxiv_2510_06177.phiPwInv_eq_extendedPhiDivInv`,
  `Papers.arxiv_2510_06177.isStrictLaplaceGenerator_phiPwInv`,
  `Papers.arxiv_2510_06177.not_differentiableAt_phiPwInv_quarter`: inversion and generator
  properties of `phiPwInv`.
* `Papers.arxiv_2510_06177.isCopula_phiPwOp_two`,
  `Papers.arxiv_2510_06177.extendedPhiDivCopula_phiPw_apply`,
  `Papers.arxiv_2510_06177.not_isMultivariateCopula_phiPwOp`: bivariate copula validity,
  agreement with `extendedPhiDivCopula`, and failure in dimensions `d ≥ 3`.
* `Papers.arxiv_2510_06177.bellPoly_altSign_nonneg`,
  `Papers.arxiv_2510_06177.bellPoly_nonneg_of_even`,
  `Papers.arxiv_2510_06177.bellPoly_nonpos_of_odd`,
  `Papers.arxiv_2510_06177.incompleteBellPoly_two_eq_sum`: Bell polynomial sign-alternation and
  `j = 2` binomial identity.
* `Papers.arxiv_2510_06177.strictArchimedeanMultiOp`,
  `Papers.arxiv_2510_06177.strictLaplaceGenerator_of_isContinuousCompletelyMonotoneOnIoi`,
  `Papers.arxiv_2510_06177.isMultivariateCopula_strictArchimedeanMultiOp`: multivariate
  Archimedean construction and complete-monotonicity criterion.

## Source correspondence

Source file: `PearseBondell_ArchCopula_Arxiv.tex`:

* Section 2.3 (`\label{sec:multivariate_Archimedean}`) and Section 2.5
  (`\label{sec:Archimedean_phi_copulas}`): `strictArchimedeanMultiOp`,
  `strictLaplaceGenerator_of_isContinuousCompletelyMonotoneOnIoi`,
  `isMultivariateCopula_strictArchimedeanMultiOp`.
* Supplement S2 (`\label{fig:piecewise}`): `phiPw`, `phiPwInv`, `phiPw_one`,
  `hasDerivAt_phiPw_one`, `deriv_deriv_phiPw_one`, `convexOn_phiPw_Ioi`,
  `strictAntiOn_phiPw_Ioc`, `tendsto_phiPw_nhdsGT_zero`, `isExtendedPhiDivGenerator_phiPw`,
  `not_differentiableAt_phiPw_half`, `phiPwInv_mem_Ioc`, `phiPw_phiPwInv`, `phiPwInv_phiPw`,
  `phiPwInv_eq_extendedPhiDivInv`, `isStrictLaplaceGenerator_phiPwInv`,
  `not_differentiableAt_phiPwInv_quarter`, `phiPwOp`, `isCopula_phiPwOp_two`,
  `extendedPhiDivCopula_phiPw_apply`, `not_isMultivariateCopula_phiPwOp`.
* Supplement S6 (`\label{def:Bell_polynomial}`, `\label{lem:Bell_polynomials}`) and Supplement S7
  (`\label{sec:proofs}`): `bellPoly_altSign_nonneg`, `bellPoly_nonneg_of_even`,
  `bellPoly_nonpos_of_odd`, `incompleteBellPoly_two_eq_sum`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_06177

/-! ### 1. Piecewise Non-Differentiable Archimedean Generator -/

/-- Piecewise convex divergence generator `φ_pw(x)` equal to `1 / 4 - exp 2 + exp (1 / x)` on
`(0, 1 / 2)` and `(1 - x) ^ 2` on `[1 / 2, ∞)`. -/
def phiPw (x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 / 4 - Real.exp 2 + Real.exp (1 / x) else (1 - x) ^ 2

/-- Definitional unfolding of `phiPw`. -/
theorem phiPw_def (x : ℝ) :
    phiPw x = if x < 1 / 2 then 1 / 4 - Real.exp 2 + Real.exp (1 / x) else (1 - x) ^ 2 :=
  (rfl)

/-- Strict inverse `φ_pw⁻¹(t)` on `[0, ∞)`, equal to `1 - √t` for `t < 1 / 4` and
`(log (t - 1 / 4 + exp 2))⁻¹` for `1 / 4 ≤ t`. -/
def phiPwInv (t : ℝ) : ℝ :=
  if t < 1 / 4 then 1 - Real.sqrt t else (Real.log (t - 1 / 4 + Real.exp 2))⁻¹

/-- Definitional unfolding of `phiPwInv`. -/
theorem phiPwInv_def (t : ℝ) :
    phiPwInv t = if t < 1 / 4 then 1 - Real.sqrt t else (Real.log (t - 1 / 4 + Real.exp 2))⁻¹ :=
  (rfl)

/-- Boundary normalization `phiPw 1 = 0`. -/
@[simp, grind =]
theorem phiPw_one : phiPw 1 = 0 := by
  rw [phiPw_def, ite_eq_right (by norm_num)]
  norm_num

private def phiPwLeft (x : ℝ) : ℝ := 1 / 4 - Real.exp 2 + Real.exp (1 / x)

private def phiPwRight (x : ℝ) : ℝ := (1 - x) ^ 2

private lemma sqrt_one_fourth : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hasDerivAt_phiPwLeft {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt phiPwLeft (-(1 / x ^ 2) * Real.exp (1 / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (1 / t)) (Real.exp (1 / x) * -(1 / x ^ 2)) x :=
    hinv.exp
  change HasDerivAt (fun t : ℝ ↦ 1 / 4 - Real.exp 2 + Real.exp (1 / t))
    (-(1 / x ^ 2) * Real.exp (1 / x)) x
  convert (hasDerivAt_const x (1 / 4 - Real.exp 2)).add hexp using 1
  ring

private lemma hasDerivAt_phiPwLeft_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(1 / t ^ 2) * Real.exp (1 / t))
      ((2 / x ^ 3 + 1 / x ^ 4) * Real.exp (1 / x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / t ^ 2)) (2 / x ^ 3) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * x ^ 1) / (x ^ 2) ^ 2) x :=
      hp.inv (pow_ne_zero 2 hx)
    convert hinv.neg using 1
    · ext t; simp [one_div]
    · field_simp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (1 / t)) (-(1 / x ^ 2) * Real.exp (1 / x)) x := by
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx
    simpa [mul_comm] using hinv.exp
  convert h1.mul h2 using 1
  ring

private lemma hasDerivAt_phiPwRight (x : ℝ) :
    HasDerivAt phiPwRight (-2 * (1 - x)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  change HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - x)) x
  convert hsub.pow 2 using 1
  ring

private lemma continuousOn_phiPwLeft : ContinuousOn phiPwLeft (Set.Ioi 0) := by
  change ContinuousOn (fun x : ℝ ↦ 1 / 4 - Real.exp 2 + Real.exp (1 / x)) (Set.Ioi 0)
  exact ContinuousOn.add continuousOn_const
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx))

private lemma convexOn_phiPwLeft : ConvexOn ℝ (Set.Ioi 0) phiPwLeft := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) continuousOn_phiPwLeft ?_ ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx ↦ (hasDerivAt_phiPwLeft (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    have heq : Set.EqOn (deriv phiPwLeft) (fun t : ℝ ↦ -(1 / t ^ 2) * Real.exp (1 / t))
        (Set.Ioi 0) :=
      fun t ht ↦ (hasDerivAt_phiPwLeft (ne_of_gt ht)).deriv
    rw [differentiableOn_congr heq]
    exact fun x hx ↦
      (hasDerivAt_phiPwLeft_deriv (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx_pos : 0 < x := hx
    have hderiv_eq : deriv phiPwLeft =ᶠ[𝓝 x] fun t : ℝ ↦ -(1 / t ^ 2) * Real.exp (1 / t) := by
      filter_upwards [eventually_gt_nhds hx_pos] with t ht
      exact (hasDerivAt_phiPwLeft ht.ne').deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      hderiv_eq.deriv_eq, (hasDerivAt_phiPwLeft_deriv hx_pos.ne').deriv]
    positivity

private lemma tangent_le_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y f' : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f f' x) :
    f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl : f' ≤ slope f x y := hf.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hsl
    linarith
  · simp
  · have hsl : slope f y x ≤ f' := hf.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

private lemma convexOn_of_supporting_lines {s : Set ℝ} (hs : Convex ℝ s) (f : ℝ → ℝ)
    (hsupp : ∀ y ∈ s, ∃ m : ℝ, ∀ x ∈ s, f y + m * (x - y) ≤ f x) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨m, hm⟩ := hsupp (a • x + b • y) (hs hx hy ha hb hab)
  have h1 : a * (f (a * x + b * y) + m * (x - (a * x + b * y))) ≤ a * f x := by
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hm x hx) ha
  have h2 : b * (f (a * x + b * y) + m * (y - (a * x + b * y))) ≤ b * f y := by
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hm y hy) hb
  simp only [smul_eq_mul]
  calc f (a * x + b * y)
      = (a + b) * f (a * x + b * y) := by rw [hab, one_mul]
    _ = a * (f (a * x + b * y) + m * (x - (a * x + b * y))) +
          b * (f (a * x + b * y) + m * (y - (a * x + b * y))) -
          m * (a * x + b * y - (a + b) * (a * x + b * y)) := by ring
    _ = a * (f (a * x + b * y) + m * (x - (a * x + b * y))) +
          b * (f (a * x + b * y) + m * (y - (a * x + b * y))) := by rw [hab]; ring
    _ ≤ a * f x + b * f y := add_le_add h1 h2

/-- First derivative `φ_pw'(1) = 0`. -/
theorem hasDerivAt_phiPw_one : HasDerivAt phiPw 0 1 := by
  have heq : phiPw =ᶠ[𝓝 (1 : ℝ)] phiPwRight := by
    filter_upwards [eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    rw [phiPw_def, ite_eq_right (not_lt.mpr hx.le)]
    rfl
  have hr : HasDerivAt phiPwRight 0 1 := by
    simpa using hasDerivAt_phiPwRight 1
  exact hr.congr_of_eventuallyEq heq

/-- Second derivative `φ_pw''(1) = 2`. -/
theorem deriv_deriv_phiPw_one : deriv (deriv phiPw) 1 = 2 := by
  have heq : phiPw =ᶠ[𝓝 (1 : ℝ)] phiPwRight := by
    filter_upwards [eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    rw [phiPw_def, ite_eq_right (not_lt.mpr hx.le)]
    rfl
  have hderiv : deriv phiPwRight = fun x : ℝ ↦ -2 * (1 - x) :=
    funext fun x ↦ (hasDerivAt_phiPwRight x).deriv
  have hd2 : HasDerivAt (fun x : ℝ ↦ -2 * (1 - x)) 2 1 := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    simpa using hsub.const_mul (-2)
  rw [heq.deriv.deriv_eq, hderiv, hd2.deriv]

/-- Convexity of `phiPw` on `(0, ∞)`. -/
theorem convexOn_phiPw_Ioi : ConvexOn ℝ (Set.Ioi 0) phiPw := by
  refine convexOn_of_supporting_lines (convex_Ioi 0) phiPw fun y hy ↦ ?_
  have hy_pos : 0 < y := hy
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hhalf_eq : phiPwLeft (1 / 2) = 1 / 4 := by
    norm_num [phiPwLeft]
  have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  by_cases hy_half : y < 1 / 2
  · refine ⟨-(1 / y ^ 2) * Real.exp (1 / y), fun x hx ↦ ?_⟩
    have hphi_y : phiPw y = phiPwLeft y := by rw [phiPw_def, ite_eq_left hy_half]; rfl
    have hm_le : -(1 / y ^ 2) * Real.exp (1 / y) ≤ -1 := by
      have hy2 : y ^ 2 < 1 / 4 := by nlinarith
      have h4 : 4 < 1 / y ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hy_pos)]; linarith
      have hexp1 : 1 ≤ Real.exp (1 / y) := Real.one_le_exp (by positivity)
      nlinarith
    rw [hphi_y]
    by_cases hx_half : x < 1 / 2
    · have hphi_x : phiPw x = phiPwLeft x := by rw [phiPw_def, ite_eq_left hx_half]; rfl
      rw [hphi_x]
      exact tangent_le_of_convexOn convexOn_phiPwLeft hy hx (hasDerivAt_phiPwLeft hy_pos.ne')
    · have hx_ge : 1 / 2 ≤ x := not_lt.mp hx_half
      have hphi_x : phiPw x = (1 - x) ^ 2 := by rw [phiPw_def, ite_eq_right hx_half]
      have htang := tangent_le_of_convexOn convexOn_phiPwLeft hy hhalf_mem
        (hasDerivAt_phiPwLeft hy_pos.ne')
      rw [hhalf_eq] at htang
      have hmul : (-(1 / y ^ 2) * Real.exp (1 / y)) * (x - 1 / 2) ≤ (-1) * (x - 1 / 2) :=
        mul_le_mul_of_nonneg_right hm_le (sub_nonneg.mpr hx_ge)
      have hquad : 1 / 4 + (-1) * (x - 1 / 2) ≤ (1 - x) ^ 2 := by
        nlinarith [sq_nonneg (x - 1 / 2)]
      rw [hphi_x]
      linarith
  · have hy_ge : 1 / 2 ≤ y := not_lt.mp hy_half
    refine ⟨-2 * (1 - y), fun x hx ↦ ?_⟩
    have hphi_y : phiPw y = (1 - y) ^ 2 := by rw [phiPw_def, ite_eq_right hy_half]
    have hm_ge : -1 ≤ -2 * (1 - y) := by linarith
    rw [hphi_y]
    by_cases hx_half : x < 1 / 2
    · have hphi_x : phiPw x = phiPwLeft x := by rw [phiPw_def, ite_eq_left hx_half]; rfl
      have hd : HasDerivAt phiPwLeft (-4 * Real.exp 2) (1 / 2) := by
        convert hasDerivAt_phiPwLeft (by norm_num : (1 / 2 : ℝ) ≠ 0) using 1
        norm_num
      have htang := tangent_le_of_convexOn convexOn_phiPwLeft hhalf_mem hx hd
      rw [hhalf_eq] at htang
      have hslope_le : -4 * Real.exp 2 ≤ -2 * (1 - y) := by linarith
      have hmul : (-2 * (1 - y)) * (x - 1 / 2) ≤ (-4 * Real.exp 2) * (x - 1 / 2) :=
        mul_le_mul_of_nonpos_right hslope_le (sub_nonpos.mpr hx_half.le)
      have hquad :
          (1 - y) ^ 2 + (-2 * (1 - y)) * (x - y) ≤ 1 / 4 + (-2 * (1 - y)) * (x - 1 / 2) := by
        nlinarith [sq_nonneg (y - 1 / 2)]
      rw [hphi_x]
      linarith
    · have hphi_x : phiPw x = (1 - x) ^ 2 := by rw [phiPw_def, ite_eq_right hx_half]
      rw [hphi_x]
      nlinarith [sq_nonneg (x - y)]

/-- Strict decrease of `phiPw` on `(0, 1]`. -/
theorem strictAntiOn_phiPw_Ioc : StrictAntiOn phiPw (Set.Ioc 0 1) := by
  have hleft_anti : StrictAntiOn phiPwLeft (Set.Ioc 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 2))
      (continuousOn_phiPwLeft.mono fun x hx ↦ hx.1) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_phiPwLeft (ne_of_gt hx.1)).deriv]
    have hx_pos : 0 < x := hx.1
    have hexp : 0 < Real.exp (1 / x) := Real.exp_pos _
    have hinv2 : 0 < 1 / x ^ 2 := by positivity
    nlinarith
  have hright_anti : StrictAntiOn phiPwRight (Set.Icc (1 / 2) 1) := by
    have hcontR : Continuous phiPwRight := by
      change Continuous fun x : ℝ ↦ (1 - x) ^ 2
      fun_prop
    refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1) hcontR.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phiPwRight x).deriv]
    linarith [hx.2]
  intro x hx y hy hxy
  by_cases hy_half : y < 1 / 2
  · have hx_half : x < 1 / 2 := hxy.trans hy_half
    have hy_eq : phiPw y = phiPwLeft y := by rw [phiPw_def, ite_eq_left hy_half]; rfl
    have hx_eq : phiPw x = phiPwLeft x := by rw [phiPw_def, ite_eq_left hx_half]; rfl
    rw [hy_eq, hx_eq]
    exact hleft_anti ⟨hx.1, hx_half.le⟩ ⟨hy.1, hy_half.le⟩ hxy
  · have hy_ge : 1 / 2 ≤ y := not_lt.mp hy_half
    by_cases hx_half : x < 1 / 2
    · have h1 : phiPwRight y ≤ phiPwRight (1 / 2) :=
        hright_anti.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hy_ge, hy.2⟩ hy_ge
      have h2 : phiPwLeft (1 / 2) < phiPwLeft x :=
        hleft_anti ⟨hx.1, hx_half.le⟩ ⟨by norm_num, le_rfl⟩ hx_half
      have hmid : phiPwRight (1 / 2) = phiPwLeft (1 / 2) := by
        norm_num [phiPwRight, phiPwLeft]
      have hy_eq : phiPw y = phiPwRight y := by rw [phiPw_def, ite_eq_right hy_half]; rfl
      have hx_eq : phiPw x = phiPwLeft x := by rw [phiPw_def, ite_eq_left hx_half]; rfl
      rw [hy_eq, hx_eq]
      exact h1.trans_lt (hmid ▸ h2)
    · have hx_ge : 1 / 2 ≤ x := not_lt.mp hx_half
      have hy_eq : phiPw y = phiPwRight y := by rw [phiPw_def, ite_eq_right hy_half]; rfl
      have hx_eq : phiPw x = phiPwRight x := by rw [phiPw_def, ite_eq_right hx_half]; rfl
      rw [hy_eq, hx_eq]
      exact hright_anti ⟨hx_ge, hx.2⟩ ⟨hy_ge, hy.2⟩ hxy

/-- Right-hand divergence `lim_{x → 0⁺} phiPw x = ∞`. -/
theorem tendsto_phiPw_nhdsGT_zero : Tendsto phiPw (𝓝[>] 0) atTop := by
  have hev : phiPw =ᶠ[𝓝[>] (0 : ℝ)] phiPwLeft := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [phiPw_def, ite_eq_left hx.2]
    rfl
  refine Tendsto.congr' hev.symm ?_
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (1 / x)) (𝓝[>] 0) atTop := by
    convert Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero using 1
    ext x
    simp [one_div]
  exact tendsto_const_nhds.add_atTop hexp

/-- Non-differentiability of `phiPw` at the transition point `x = 1 / 2`. -/
theorem not_differentiableAt_phiPw_half : ¬ DifferentiableAt ℝ phiPw (1 / 2) := by
  intro hd
  have hleft_eq : phiPw (1 / 2) = phiPwLeft (1 / 2) := by
    rw [phiPw_def, ite_eq_right (by norm_num)]
    norm_num [phiPwLeft]
  have hleft_der : HasDerivAt phiPwLeft (-4 * Real.exp 2) (1 / 2) := by
    convert hasDerivAt_phiPwLeft (by norm_num : (1 / 2 : ℝ) ≠ 0) using 1
    norm_num
  have hleft_w : HasDerivWithinAt phiPw (-4 * Real.exp 2) (Set.Iio (1 / 2)) (1 / 2) :=
    hleft_der.hasDerivWithinAt.congr
      (fun x hx ↦ by rw [phiPw_def, ite_eq_left (mem_Iio.mp hx)]; rfl) hleft_eq
  have hright_der : HasDerivAt phiPwRight (-1) (1 / 2) := by
    convert hasDerivAt_phiPwRight (1 / 2) using 1
    norm_num
  have hright_w : HasDerivWithinAt phiPw (-1) (Set.Ioi (1 / 2)) (1 / 2) :=
    hright_der.hasDerivWithinAt.congr
      (fun x hx ↦ by rw [phiPw_def, ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hx)))]; rfl)
      (by rw [phiPw_def, ite_eq_right (by norm_num)]; rfl)
  have eq1 : deriv phiPw (1 / 2) = -4 * Real.exp 2 :=
    (uniqueDiffWithinAt_Iio (1 / 2)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hleft_w
  have eq2 : deriv phiPw (1 / 2) = -1 :=
    (uniqueDiffWithinAt_Ioi (1 / 2)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright_w
  have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  linarith

/-- Range containment: for every `t ≥ 0`, `phiPwInv t ∈ (0, 1]`. -/
theorem phiPwInv_mem_Ioc {t : ℝ} (ht : 0 ≤ t) : phiPwInv t ∈ Set.Ioc 0 1 := by
  rw [phiPwInv_def]
  split_ifs with hlt
  · have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hsqrt_lt : Real.sqrt t < 1 / 2 := by
      have h : Real.sqrt t < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt ht hlt
      rwa [sqrt_one_fourth] at h
    exact ⟨by linarith, by linarith⟩
  · have hge : 1 / 4 ≤ t := not_lt.mp hlt
    have hexp_le : Real.exp 2 ≤ t - 1 / 4 + Real.exp 2 := by linarith
    have hlog_ge : 2 ≤ Real.log (t - 1 / 4 + Real.exp 2) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (t - 1 / 4 + Real.exp 2) :=
            Real.log_le_log (Real.exp_pos 2) hexp_le
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    exact (inv_le_one_of_one_le₀ (by linarith)).trans le_rfl

/-- Right-inversion `phiPw (phiPwInv t) = t` for every `t ≥ 0`. -/
theorem phiPw_phiPwInv {t : ℝ} (ht : 0 ≤ t) : phiPw (phiPwInv t) = t := by
  rw [phiPwInv_def, phiPw_def]
  split_ifs with hlt hlt2 hlt3
  · have hsqrt_lt : Real.sqrt t < 1 / 2 := by
      have h : Real.sqrt t < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt ht hlt
      rwa [sqrt_one_fourth] at h
    linarith
  · have hsq : (1 - (1 - Real.sqrt t)) ^ 2 = Real.sqrt t ^ 2 := by ring
    rw [hsq, Real.sq_sqrt ht]
  · have hge : 1 / 4 ≤ t := not_lt.mp hlt
    have hexp_pos : 0 < t - 1 / 4 + Real.exp 2 := by linarith [Real.exp_pos 2]
    have hinv_eq : 1 / (Real.log (t - 1 / 4 + Real.exp 2))⁻¹ =
        Real.log (t - 1 / 4 + Real.exp 2) := by simp
    rw [hinv_eq, Real.exp_log hexp_pos]
    ring
  · have hge : 1 / 4 ≤ t := not_lt.mp hlt
    have hge2 : 1 / 2 ≤ (Real.log (t - 1 / 4 + Real.exp 2))⁻¹ := not_lt.mp hlt3
    have hlog_ge : 2 ≤ Real.log (t - 1 / 4 + Real.exp 2) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (t - 1 / 4 + Real.exp 2) :=
            Real.log_le_log (Real.exp_pos 2) (by linarith)
    have hlog_pos : 0 < Real.log (t - 1 / 4 + Real.exp 2) := by linarith
    have hlog_le : Real.log (t - 1 / 4 + Real.exp 2) ≤ 2 := by
      rw [← inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hlog_pos]
      norm_num
      exact hge2
    have hlog_eq : Real.log (t - 1 / 4 + Real.exp 2) = 2 := le_antisymm hlog_le hlog_ge
    have hexp_eq : t - 1 / 4 + Real.exp 2 = Real.exp 2 := by
      have hexp_pos : 0 < t - 1 / 4 + Real.exp 2 := by linarith [Real.exp_pos 2]
      calc t - 1 / 4 + Real.exp 2 = Real.exp (Real.log (t - 1 / 4 + Real.exp 2)) :=
          (Real.exp_log hexp_pos).symm
        _ = Real.exp 2 := by rw [hlog_eq]
    have ht_eq : t = 1 / 4 := by linarith
    subst ht_eq
    norm_num [Real.log_exp]

/-- Left-inversion `phiPwInv (phiPw x) = x` for every `x ∈ (0, 1]`. -/
theorem phiPwInv_phiPw {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : phiPwInv (phiPw x) = x := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  rw [phiPw_def, phiPwInv_def]
  split_ifs with h1 h2 h3
  · have h2x : 2 < 1 / x := by
      rw [lt_div_iff₀ hx0]; linarith
    have hexp : Real.exp 2 < Real.exp (1 / x) := Real.exp_lt_exp.mpr h2x
    linarith
  · have harg : 1 / 4 - Real.exp 2 + Real.exp (1 / x) - 1 / 4 + Real.exp 2 = Real.exp (1 / x) := by
      ring
    rw [harg, Real.log_exp, one_div, inv_inv]
  · rw [Real.sqrt_sq (by linarith)]
    ring
  · have hx_ge : 1 / 2 ≤ x := not_lt.mp h1
    have hsq_ge : 1 / 4 ≤ (1 - x) ^ 2 := not_lt.mp h3
    have hx_le : x ≤ 1 / 2 := by nlinarith
    have hx_eq : x = 1 / 2 := le_antisymm hx_le hx_ge
    subst hx_eq
    norm_num [Real.log_exp]

/-- `phiPwInv` is a strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_phiPwInv : IsStrictLaplaceGenerator phiPwInv := by
  rw [isStrictLaplaceGenerator_iff]
  have hzero : phiPwInv 0 = 1 := by
    rw [phiPwInv_def, ite_eq_left (by norm_num)]
    norm_num
  have htop : Tendsto phiPwInv atTop (𝓝 0) := by
    have hev : phiPwInv =ᶠ[atTop] fun t : ℝ ↦ (Real.log (t - 1 / 4 + Real.exp 2))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 / 4 : ℝ)] with t ht
      rw [phiPwInv_def, ite_eq_right (not_lt.mpr ht)]
    refine Tendsto.congr' hev.symm ?_
    have hid : Tendsto (fun t : ℝ ↦ t) atTop atTop := tendsto_id
    have hconst : Tendsto (fun _ : ℝ ↦ -1 / 4 + Real.exp 2) atTop (𝓝 (-1 / 4 + Real.exp 2)) :=
      tendsto_const_nhds
    have harg : Tendsto (fun t : ℝ ↦ t - 1 / 4 + Real.exp 2) atTop atTop := by
      convert hid.atTop_add hconst using 1
      ext t
      ring
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp harg)
  have hcont : ContinuousOn phiPwInv (Set.Ici 0) := by
    have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 (1 / 4) ∪ Set.Ici (1 / 4) := by
      ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      exact ⟨fun ht ↦ by rcases le_total t (1 / 4) with h | h <;> tauto,
        fun h ↦ by rcases h with ⟨ht, _⟩ | h <;> linarith⟩
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · refine Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ 1 - Real.sqrt t) |>.congr
        fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · dsimp only
        rw [phiPwInv_def, ite_eq_right (by norm_num)]
        have h14 : (1 : ℝ) - Real.sqrt (1 / 4) = 1 / 2 := by rw [sqrt_one_fourth]; norm_num
        rw [h14]
        norm_num [Real.log_exp]
      · rw [phiPwInv_def, ite_eq_left hlt]
    · have hlog_cont :
          ContinuousOn (fun t : ℝ ↦ Real.log (t - 1 / 4 + Real.exp 2)) (Set.Ici (1 / 4)) :=
        ((continuousOn_id.sub continuousOn_const).add continuousOn_const).log fun t ht ↦ by
          simp only [Pi.add_apply, Pi.sub_apply, id_eq]
          linarith [Set.mem_Ici.mp ht, Real.exp_pos 2]
      refine (hlog_cont.inv₀ ?_).congr fun t ht ↦ ?_
      · intro t ht
        have hexp : Real.exp 2 ≤ t - 1 / 4 + Real.exp 2 := by linarith [Set.mem_Ici.mp ht]
        have h2 : 2 ≤ Real.log (t - 1 / 4 + Real.exp 2) := by
          calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
            _ ≤ Real.log (t - 1 / 4 + Real.exp 2) := Real.log_le_log (Real.exp_pos 2) hexp
        linarith
      · rw [phiPwInv_def, ite_eq_right (not_lt.mpr (Set.mem_Ici.mp ht))]
        rfl
  have hanti : StrictAntiOn phiPwInv (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    by_contra hle
    push Not at hle
    have hphi : phiPw (phiPwInv t₂) ≤ phiPw (phiPwInv t₁) :=
      strictAntiOn_phiPw_Ioc.antitoneOn (phiPwInv_mem_Ioc ht₁) (phiPwInv_mem_Ioc ht₂) hle
    rw [phiPw_phiPwInv ht₂, phiPw_phiPwInv ht₁] at hphi
    linarith
  have hconv : ConvexOn ℝ (Set.Ici 0) phiPwInv := by
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hx₁ : phiPwInv t₁ ∈ Set.Ioc (0 : ℝ) 1 := phiPwInv_mem_Ioc ht₁
    have hx₂ : phiPwInv t₂ ∈ Set.Ioc (0 : ℝ) 1 := phiPwInv_mem_Ioc ht₂
    let y : ℝ := a * phiPwInv t₁ + b * phiPwInv t₂
    have hy_pos : 0 < y := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [y, hb1] using hx₂.1
      · have h1 : 0 < a * phiPwInv t₁ := mul_pos ha_pos hx₁.1
        have h2 : 0 ≤ b * phiPwInv t₂ := mul_nonneg hb hx₂.1.le
        linarith
    have hy_le : y ≤ 1 := by
      calc y = a * phiPwInv t₁ + b * phiPwInv t₂ := rfl
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha)
            (mul_le_mul_of_nonneg_left hx₂.2 hb)
        _ = 1 := by linarith
    have hy_mem : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy_pos, hy_le⟩
    have hphi_y_nn : 0 ≤ phiPw y := by
      simpa [phiPw_one] using
        strictAntiOn_phiPw_Ioc.antitoneOn hy_mem ⟨zero_lt_one, le_rfl⟩ hy_le
    have hconv_phi : phiPw y ≤ a * t₁ + b * t₂ := by
      have h := convexOn_phiPw_Ioi.2 hx₁.1 hx₂.1 ha hb hab
      simpa [y, smul_eq_mul, phiPw_phiPwInv ht₁, phiPw_phiPwInv ht₂] using h
    have hanti_inv : phiPwInv (a * t₁ + b * t₂) ≤ phiPwInv (phiPw y) :=
      hanti.antitoneOn hphi_y_nn (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) hconv_phi
    simpa [y, smul_eq_mul, phiPwInv_phiPw hy_mem] using hanti_inv
  exact ⟨hzero, htop, hcont, hanti, hconv⟩

/-- Non-differentiability of `phiPwInv` at the transition point `t = 1 / 4`. -/
theorem not_differentiableAt_phiPwInv_quarter : ¬ DifferentiableAt ℝ phiPwInv (1 / 4) := by
  intro hd
  have hquarter : phiPwInv (1 / 4) = 1 / 2 := by
    rw [phiPwInv_def, ite_eq_right (by norm_num)]
    norm_num [Real.log_exp]
  have hleft_der : HasDerivAt (fun t : ℝ ↦ 1 - Real.sqrt t) (-1) (1 / 4) := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 / 4))) (1 / 4) :=
      (hasDerivAt_id (1 / 4 : ℝ)).sqrt (by norm_num)
    convert hsq.const_sub 1 using 1
    rw [sqrt_one_fourth]
    norm_num
  have hleft_w : HasDerivWithinAt phiPwInv (-1) (Set.Iio (1 / 4)) (1 / 4) :=
    hleft_der.hasDerivWithinAt.congr
      (fun t ht ↦ by rw [phiPwInv_def, ite_eq_left (mem_Iio.mp ht)])
      (by rw [hquarter, sqrt_one_fourth]; norm_num)
  have hright_der : HasDerivAt (fun t : ℝ ↦ (Real.log (t - 1 / 4 + Real.exp 2))⁻¹)
      (-(1 / Real.exp 2) / 2 ^ 2) (1 / 4) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 4 + Real.exp 2) 1 (1 / 4) := by
      simpa using ((hasDerivAt_id (1 / 4 : ℝ)).sub_const (1 / 4)).add_const (Real.exp 2)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1 / 4 + Real.exp 2))
        (1 / (1 / 4 - 1 / 4 + Real.exp 2)) (1 / 4) :=
      hlin.log (by norm_num [Real.exp_ne_zero])
    have hlog_val : Real.log ((1 / 4 : ℝ) - 1 / 4 + Real.exp 2) = 2 := by
      norm_num [Real.log_exp]
    have hinv := hlog.inv (by rw [hlog_val]; norm_num)
    convert hinv using 1
    rw [hlog_val]
    ring
  have hright_w :
      HasDerivWithinAt phiPwInv (-(1 / Real.exp 2) / 2 ^ 2) (Set.Ioi (1 / 4)) (1 / 4) :=
    hright_der.hasDerivWithinAt.congr
      (fun t ht ↦ by rw [phiPwInv_def, ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp ht)))])
      (by rw [phiPwInv_def, ite_eq_right (by norm_num)])
  have eq1 : deriv phiPwInv (1 / 4) = -1 :=
    (uniqueDiffWithinAt_Iio (1 / 4)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hleft_w
  have eq2 : deriv phiPwInv (1 / 4) = -(1 / Real.exp 2) / 2 ^ 2 :=
    (uniqueDiffWithinAt_Ioi (1 / 4)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright_w
  have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have heq : (-1 : ℝ) = -(1 / Real.exp 2) / 2 ^ 2 := eq1.symm.trans eq2
  have hne : Real.exp 2 ≠ 0 := Real.exp_ne_zero 2
  have hmul : (4 : ℝ) * Real.exp 2 = 1 := by
    field_simp at heq
    linarith
  linarith

/-- The `d`-ary Archimedean operation generated by `phiPw` and `phiPwInv`. -/
def phiPwOp (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i, u i = 0 then 0 else phiPwInv (∑ i, phiPw (u i))

/-- Definitional unfolding of `phiPwOp`. -/
theorem phiPwOp_def (d : ℕ) (u : Fin d → unitInterval) :
    phiPwOp d u = if ∃ i, u i = 0 then 0 else phiPwInv (∑ i, phiPw (u i)) :=
  (rfl)

private lemma strictLaplaceInv_phiPwInv_eq {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    strictLaplaceInv phiPwInv x = phiPw x := by
  have hphi_nn : 0 ≤ phiPw x := by
    simpa [phiPw_one] using strictAntiOn_phiPw_Ioc.antitoneOn hx ⟨zero_lt_one, le_rfl⟩ hx.2
  have hinv := strictLaplaceInv_apply_self isStrictLaplaceGenerator_phiPwInv hphi_nn
  rwa [phiPwInv_phiPw hx] at hinv

/-- In dimension `d = 2`, `phiPwOp 2` defines a valid bivariate copula. -/
theorem isCopula_phiPwOp_two : IsCopula (fun u v ↦ phiPwOp 2 ![u, v]) := by
  have heq : (fun u v : unitInterval ↦ phiPwOp 2 ![u, v]) = strictArchimedeanOp phiPwInv := by
    funext u v
    rw [phiPwOp_def, strictArchimedeanOp_def]
    by_cases hu0 : u = 0
    · subst hu0
      have hex : ∃ i : Fin 2, ![0, v] i = 0 := ⟨0, rfl⟩
      simp [hex]
    · by_cases hv0 : v = 0
      · subst hv0
        have hex : ∃ i : Fin 2, ![u, 0] i = 0 := ⟨1, rfl⟩
        simp [hex]
      · have hu_pos : 0 < (u : ℝ) :=
          lt_of_le_of_ne' (unitInterval.nonneg u) (Subtype.coe_ne_coe.mpr hu0)
        have hv_pos : 0 < (v : ℝ) :=
          lt_of_le_of_ne' (unitInterval.nonneg v) (Subtype.coe_ne_coe.mpr hv0)
        have hex : ¬ ∃ i : Fin 2, ![u, v] i = 0 := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hu0 hi
          · exact hv0 hi
        have hsum2 : (∑ i : Fin 2, phiPw (![u, v] i : ℝ)) = phiPw u + phiPw v := by
          rw [Fin.sum_univ_two]
          rfl
        rw [ite_eq_right hex, ite_eq_right (not_or.mpr ⟨hu_pos.ne', hv_pos.ne'⟩), hsum2,
          strictLaplaceInv_phiPwInv_eq ⟨hu_pos, u.2.2⟩,
          strictLaplaceInv_phiPwInv_eq ⟨hv_pos, v.2.2⟩]
  rw [heq]
  exact isCopula_strictArchimedeanOp isStrictLaplaceGenerator_phiPwInv

/-- `phiPw` satisfies `IsExtendedPhiDivGenerator` on `(0, ∞)`. -/
theorem isExtendedPhiDivGenerator_phiPw : IsExtendedPhiDivGenerator phiPw := by
  refine isExtendedPhiDivGenerator_iff.mpr
    ⟨convexOn_phiPw_Ioi, fun x hx ↦ ?_, phiPw_one, hasDerivAt_phiPw_one,
      by rw [deriv_deriv_phiPw_one]; exact zero_lt_two, tendsto_phiPw_nhdsGT_zero⟩
  by_cases hlt : x < 1 / 2
  · have hmem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, by linarith⟩
    simpa [phiPw_one] using strictAntiOn_phiPw_Ioc.antitoneOn hmem ⟨zero_lt_one, le_rfl⟩ hmem.2
  · rw [phiPw_def, ite_eq_right hlt]
    exact sq_nonneg _

/-- On `[0, ∞)`, `phiPwInv` coincides with `extendedPhiDivInv phiPw`. -/
theorem phiPwInv_eq_extendedPhiDivInv {t : ℝ} (ht : 0 ≤ t) :
    phiPwInv t = extendedPhiDivInv phiPw t := by
  have hx := phiPwInv_mem_Ioc ht
  conv_rhs => rw [← phiPw_phiPwInv ht]
  exact (extendedPhiDivInv_apply_self isExtendedPhiDivGenerator_phiPw hx).symm

/-- Pointwise agreement of `extendedPhiDivCopula phiPw isExtendedPhiDivGenerator_phiPw` with
`phiPwOp 2`. -/
theorem extendedPhiDivCopula_phiPw_apply (u v : unitInterval) :
    extendedPhiDivCopula phiPw isExtendedPhiDivGenerator_phiPw u v = phiPwOp 2 ![u, v] := by
  rw [extendedPhiDivCopula_apply, strictArchimedeanOp_def, phiPwOp_def]
  by_cases hu0 : u = 0
  · subst hu0
    have hex : ∃ i : Fin 2, ![0, v] i = 0 := ⟨0, rfl⟩
    simp [hex]
  · by_cases hv0 : v = 0
    · subst hv0
      have hex : ∃ i : Fin 2, ![u, 0] i = 0 := ⟨1, rfl⟩
      simp [hex]
    · have hu_pos : 0 < (u : ℝ) :=
        lt_of_le_of_ne' (unitInterval.nonneg u) (Subtype.coe_ne_coe.mpr hu0)
      have hv_pos : 0 < (v : ℝ) :=
        lt_of_le_of_ne' (unitInterval.nonneg v) (Subtype.coe_ne_coe.mpr hv0)
      have hex : ¬ ∃ i : Fin 2, ![u, v] i = 0 := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hu0 hi
        · exact hv0 hi
      have hgen := isStrictLaplaceGenerator_extendedPhiDivInv isExtendedPhiDivGenerator_phiPw
      have hinv : ∀ {w : unitInterval}, 0 < (w : ℝ) →
          strictLaplaceInv (extendedPhiDivInv phiPw) w = phiPw w := fun {w} hw ↦ by
        have hw_mem : (w : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw, w.2.2⟩
        have hnn : 0 ≤ phiPw w := isExtendedPhiDivGenerator_phiPw.nonneg hw
        have h1 := strictLaplaceInv_apply_self hgen hnn
        rwa [extendedPhiDivInv_apply_self isExtendedPhiDivGenerator_phiPw hw_mem] at h1
      have hsum2 : (∑ i : Fin 2, phiPw (![u, v] i : ℝ)) = phiPw u + phiPw v := by
        rw [Fin.sum_univ_two]
        rfl
      rw [ite_eq_right (not_or.mpr ⟨hu_pos.ne', hv_pos.ne'⟩), ite_eq_right hex,
        hinv hu_pos, hinv hv_pos, hsum2,
        ← phiPwInv_eq_extendedPhiDivInv
          (add_nonneg (isExtendedPhiDivGenerator_phiPw.nonneg hu_pos)
            (isExtendedPhiDivGenerator_phiPw.nonneg hv_pos))]

private lemma hyperrectVol_three_eq (C : (Fin 3 → unitInterval) → ℝ) (a b : Fin 3 → unitInterval) :
    hyperrectVol C a b =
      C ![b 0, b 1, b 2] - C ![a 0, b 1, b 2] - C ![b 0, a 1, b 2] - C ![b 0, b 1, a 2] +
        C ![a 0, a 1, b 2] + C ![a 0, b 1, a 2] + C ![b 0, a 1, a 2] - C ![a 0, a 1, a 2] := by
  rw [hyperrectVol_def, ← Finset.powerset_univ]
  have huniv : (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
    decide
  have hv000 : boxVertex a b ∅ = ![b 0, b 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv100 : boxVertex a b {0} = ![a 0, b 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv010 : boxVertex a b {1} = ![b 0, a 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv001 : boxVertex a b {2} = ![b 0, b 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv110 : boxVertex a b {0, 1} = ![a 0, a 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv101 : boxVertex a b {0, 2} = ![a 0, b 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv011 : boxVertex a b {1, 2} = ![b 0, a 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv111 : boxVertex a b {0, 1, 2} = ![a 0, a 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hv000, hv100, hv010, hv001, hv110, hv101, hv011, hv111]
  have hc0 : (∅ : Finset (Fin 3)).card = 0 := by decide
  have hc1 : ({0} : Finset (Fin 3)).card = 1 := by decide
  have hc2 : ({1} : Finset (Fin 3)).card = 1 := by decide
  have hc3 : ({2} : Finset (Fin 3)).card = 1 := by decide
  have hc4 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc5 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc6 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc7 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  ring

private lemma phiPwOp_three_eval {t₀ t₁ t₂ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    let u : Fin 3 → unitInterval :=
      ![⟨phiPwInv t₀, (phiPwInv_mem_Ioc ht₀).1.le, (phiPwInv_mem_Ioc ht₀).2⟩,
        ⟨phiPwInv t₁, (phiPwInv_mem_Ioc ht₁).1.le, (phiPwInv_mem_Ioc ht₁).2⟩,
        ⟨phiPwInv t₂, (phiPwInv_mem_Ioc ht₂).1.le, (phiPwInv_mem_Ioc ht₂).2⟩]
    phiPwOp 3 u = phiPwInv (t₀ + t₁ + t₂) := by
  intro u
  have hne : ¬ ∃ i : Fin 3, u i = 0 := by
    rintro ⟨i, hi⟩
    have hval : (u i : ℝ) = 0 := congrArg Subtype.val hi
    fin_cases i
    · exact (phiPwInv_mem_Ioc ht₀).1.ne' hval
    · exact (phiPwInv_mem_Ioc ht₁).1.ne' hval
    · exact (phiPwInv_mem_Ioc ht₂).1.ne' hval
  rw [phiPwOp_def, ite_eq_right hne, Fin.sum_univ_three]
  dsimp [u]
  rw [phiPw_phiPwInv ht₀, phiPw_phiPwInv ht₁, phiPw_phiPwInv ht₂]

private lemma phiPwOp_three_not_copula : ¬ IsMultivariateCopula 3 (phiPwOp 3) := by
  intro hC
  let δ : ℝ := 180 / 2401
  let x₀ : ℝ := 1 / 4 - 2 * δ
  let y₀ : ℝ := 1 / 4 - δ
  let x₁ : ℝ := 0
  let y₁ : ℝ := δ
  let x₂ : ℝ := 0
  let y₂ : ℝ := δ
  have hx₀_nn : 0 ≤ x₀ := by norm_num [x₀, δ]
  have hy₀_nn : 0 ≤ y₀ := by norm_num [y₀, δ]
  have hx₁_nn : 0 ≤ x₁ := le_rfl
  have hy₁_nn : 0 ≤ y₁ := by norm_num [y₁, δ]
  have hx₂_nn : 0 ≤ x₂ := le_rfl
  have hy₂_nn : 0 ≤ y₂ := by norm_num [y₂, δ]
  let mkU : ∀ {t : ℝ}, 0 ≤ t → unitInterval :=
    fun {t} ht ↦ ⟨phiPwInv t, (phiPwInv_mem_Ioc ht).1.le, (phiPwInv_mem_Ioc ht).2⟩
  let a : Fin 3 → unitInterval := ![mkU hy₀_nn, mkU hy₁_nn, mkU hy₂_nn]
  let b : Fin 3 → unitInterval := ![mkU hx₀_nn, mkU hx₁_nn, mkU hx₂_nn]
  have hab : a ≤ b := by
    intro i
    have hanti := isStrictLaplaceGenerator_phiPwInv.strictAntiOn.antitoneOn
    fin_cases i
    · exact Subtype.coe_le_coe.mpr (hanti hx₀_nn hy₀_nn (by norm_num [x₀, y₀, δ]))
    · exact Subtype.coe_le_coe.mpr (hanti hx₁_nn hy₁_nn (by norm_num [x₁, y₁, δ]))
    · exact Subtype.coe_le_coe.mpr (hanti hx₂_nn hy₂_nn (by norm_num [x₂, y₂, δ]))
  have hvol_nn : 0 ≤ hyperrectVol (phiPwOp 3) a b :=
    (isMultivariateCopula_iff.mp hC).2.2 hab
  have hvol_eq : hyperrectVol (phiPwOp 3) a b =
      phiPwInv (1 / 4 - 2 * δ) - 3 * phiPwInv (1 / 4 - δ) + 3 * phiPwInv (1 / 4) -
        phiPwInv (1 / 4 + δ) := by
    rw [hyperrectVol_three_eq]
    dsimp [a, b, mkU]
    rw [phiPwOp_three_eval hx₀_nn hx₁_nn hx₂_nn, phiPwOp_three_eval hy₀_nn hx₁_nn hx₂_nn,
      phiPwOp_three_eval hx₀_nn hy₁_nn hx₂_nn, phiPwOp_three_eval hx₀_nn hx₁_nn hy₂_nn,
      phiPwOp_three_eval hy₀_nn hy₁_nn hx₂_nn, phiPwOp_three_eval hy₀_nn hx₁_nn hy₂_nn,
      phiPwOp_three_eval hx₀_nn hy₁_nn hy₂_nn, phiPwOp_three_eval hy₀_nn hy₁_nn hy₂_nn]
    have hs000 : x₀ + x₁ + x₂ = 1 / 4 - 2 * δ := by norm_num [x₀, x₁, x₂, δ]
    have hs100 : y₀ + x₁ + x₂ = 1 / 4 - δ := by norm_num [y₀, x₁, x₂, δ]
    have hs010 : x₀ + y₁ + x₂ = 1 / 4 - δ := by norm_num [x₀, y₁, x₂, δ]
    have hs001 : x₀ + x₁ + y₂ = 1 / 4 - δ := by norm_num [x₀, x₁, y₂, δ]
    have hs110 : y₀ + y₁ + x₂ = 1 / 4 := by norm_num [y₀, y₁, x₂, δ]
    have hs101 : y₀ + x₁ + y₂ = 1 / 4 := by norm_num [y₀, x₁, y₂, δ]
    have hs011 : x₀ + y₁ + y₂ = 1 / 4 := by norm_num [x₀, y₁, y₂, δ]
    have hs111 : y₀ + y₁ + y₂ = 1 / 4 + δ := by norm_num [y₀, y₁, y₂, δ]
    rw [hs000, hs100, hs010, hs001, hs110, hs101, hs011, hs111]
    ring
  have hv1 : phiPwInv (1 / 4 - 2 * δ) = 67 / 98 := by
    rw [phiPwInv_def, ite_eq_left (by norm_num [δ]),
      show (1 / 4 : ℝ) - 2 * δ = (31 / 98) ^ 2 by norm_num [δ],
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hv2 : phiPwInv (1 / 4 - δ) = 57 / 98 := by
    rw [phiPwInv_def, ite_eq_left (by norm_num [δ]),
      show (1 / 4 : ℝ) - δ = (41 / 98) ^ 2 by norm_num [δ],
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hv3 : phiPwInv (1 / 4) = 1 / 2 := by
    rw [phiPwInv_def, ite_eq_right (by norm_num)]
    norm_num [Real.log_exp]
  have hv4 : 43 / 98 < phiPwInv (1 / 4 + δ) := by
    rw [phiPwInv_def, ite_eq_right (by norm_num [δ])]
    have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
    have harg_eq : (1 / 4 : ℝ) + δ - 1 / 4 + Real.exp 2 = Real.exp 2 * (1 + δ / Real.exp 2) := by
      field_simp; ring
    have hpos1 : 0 < 1 + δ / Real.exp 2 := by positivity
    have hlog_le : Real.log (1 + δ / Real.exp 2) ≤ δ / Real.exp 2 := by
      simpa using Real.log_le_sub_one_of_pos hpos1
    have hdiv_le : δ / Real.exp 2 ≤ δ := div_le_self (by norm_num [δ]) hexp2
    have hlog_lt : Real.log ((1 / 4 : ℝ) + δ - 1 / 4 + Real.exp 2) < 98 / 43 := by
      rw [harg_eq, Real.log_mul hexp_pos.ne' hpos1.ne', Real.log_exp]
      linarith [show (2 : ℝ) + δ < 98 / 43 by norm_num [δ]]
    have hlog_pos : 0 < Real.log ((1 / 4 : ℝ) + δ - 1 / 4 + Real.exp 2) := by
      have h2 : 2 ≤ Real.log ((1 / 4 : ℝ) + δ - 1 / 4 + Real.exp 2) := by
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log ((1 / 4 : ℝ) + δ - 1 / 4 + Real.exp 2) :=
              Real.log_le_log hexp_pos (by norm_num [δ])
      linarith
    rw [show (43 / 98 : ℝ) = (98 / 43 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ hlog_pos hlog_lt
  linarith

private lemma phiPwOp_snoc_one (m : ℕ) (u : Fin m → unitInterval) :
    phiPwOp (m + 1) (Fin.snoc u 1) = phiPwOp m u := by
  rw [phiPwOp_def, phiPwOp_def]
  have hex : (∃ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ unitInterval) u 1 i = 0) ↔
      ∃ j : Fin m, u j = 0 := by
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simp [hj]⟩⟩
    rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact ⟨j, by simpa using hi⟩
    · simp at hi
  by_cases hu : ∃ j : Fin m, u j = 0
  · simp [hex.mpr hu, hu]
  · have hne : ¬ ∃ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ unitInterval) u 1 i = 0 :=
      mt hex.mp hu
    rw [ite_eq_right hne, ite_eq_right hu]
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Set.Icc.coe_one,
      phiPw_one, add_zero]

/-- For every dimension `d ≥ 3`, `phiPwOp d` fails to be a multivariate `d`-copula. -/
theorem not_isMultivariateCopula_phiPwOp {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsMultivariateCopula d (phiPwOp d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  intro hC
  have hind : ∀ m : ℕ, ∀ C : MultivariateCopula (3 + m),
      (∀ u, C u = phiPwOp (3 + m) u) → False := by
    intro m
    induction m with
    | zero =>
      intro C hCeq
      have heq : (C : (Fin 3 → unitInterval) → ℝ) = phiPwOp 3 := funext hCeq
      have hcop : IsMultivariateCopula 3 (phiPwOp 3) := heq ▸ C.isMultivariateCopula
      exact phiPwOp_three_not_copula hcop
    | succ m ih =>
      intro C hCeq
      refine ih C.marginalLast fun u ↦ ?_
      rw [C.marginalLast_apply, hCeq]
      exact phiPwOp_snoc_one (3 + m) u
  exact hind k (MultivariateCopula.ofIsMultivariateCopula (phiPwOp (3 + k)) hC) fun _ ↦ by simp

/-! ### 2. Incomplete Exponential Bell Polynomial Sign-Alternation and Quadratic Identity -/

/-- Sign-alternation for incomplete exponential Bell polynomials: if `1 ≤ j ≤ k` and
`0 ≤ (-1) ^ m * x m` for all `1 ≤ m ≤ k - j + 1`, then
`0 ≤ (-1) ^ k * incompleteBellPoly k j x`. -/
theorem bellPoly_altSign_nonneg {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {x : ℕ → ℝ}
    (hx : ∀ m, 1 ≤ m → m ≤ k - j + 1 → 0 ≤ (-1 : ℝ) ^ m * x m) :
    0 ≤ (-1 : ℝ) ^ k * Combinatorics.incompleteBellPoly k j x := by
  let y : ℕ → ℝ := fun m ↦ if m ≤ k - j + 1 then (-1 : ℝ) ^ m * x m else 0
  have hcongr : Combinatorics.incompleteBellPoly k j x =
      Combinatorics.incompleteBellPoly k j (fun m ↦ (-1 : ℝ) ^ m * y m) := by
    refine Combinatorics.incompleteBellPoly_congr_sub hj hjk fun m _ hm ↦ ?_
    simp only [y, hm, ↓reduceIte, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hcongr, Combinatorics.incompleteBellPoly_pow_mul k j (-1 : ℝ) y,
    ← mul_assoc, ← mul_pow]
  have hpow1 : ((-1 : ℝ) * (-1 : ℝ)) ^ k = 1 := by norm_num
  rw [hpow1, one_mul, Combinatorics.incompleteBellPoly_eq_sum_fin hjk y]
  refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (by positivity)) ?_
  refine Finset.prod_nonneg fun m _ ↦
    pow_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (by positivity)) ?_) _
  have hm_le : m.1 + 1 ≤ k - j + 1 := m.2
  simp only [y, hm_le, ↓reduceIte]
  exact hx (m.1 + 1) (Nat.succ_pos m.1) hm_le

/-- Nonnegativity of `incompleteBellPoly k j x` for even `k` when `0 ≤ (-1) ^ m * x m`. -/
theorem bellPoly_nonneg_of_even {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : Even k) {x : ℕ → ℝ}
    (hx : ∀ m, 1 ≤ m → m ≤ k - j + 1 → 0 ≤ (-1 : ℝ) ^ m * x m) :
    0 ≤ Combinatorics.incompleteBellPoly k j x := by
  have h := bellPoly_altSign_nonneg hj hjk hx
  rwa [hk.neg_one_pow, one_mul] at h

/-- Nonpositivity of `incompleteBellPoly k j x` for odd `k` when `0 ≤ (-1) ^ m * x m`. -/
theorem bellPoly_nonpos_of_odd {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : Odd k) {x : ℕ → ℝ}
    (hx : ∀ m, 1 ≤ m → m ≤ k - j + 1 → 0 ≤ (-1 : ℝ) ^ m * x m) :
    Combinatorics.incompleteBellPoly k j x ≤ 0 := by
  have h := bellPoly_altSign_nonneg hj hjk hx
  rw [hk.neg_one_pow] at h
  linarith

/-- Binomial expansion of the second-column incomplete exponential Bell polynomial
`B_{n + 2, 2}(x)`. -/
theorem incompleteBellPoly_two_eq_sum (n : ℕ) (x : ℕ → ℝ) :
    Combinatorics.incompleteBellPoly (n + 2) 2 x =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 (n + 1),
        ((n + 2).choose i : ℝ) * x i * x (n + 2 - i) := by
  rw [Combinatorics.incompleteBellPoly_def]
  let y : ℕ → ℝ := fun m ↦ algebraMap ℚ ℝ ((m.factorial : ℚ)⁻¹) * x m
  change algebraMap ℚ ℝ (((n + 2).factorial : ℚ) / (Nat.factorial 2 : ℚ)) *
    ordBellPoly (n + 2) 2 y = _
  rw [ordBellPoly_succ_succ (n + 1) 1 y, Finset.sum_Icc_succ_top (Nat.succ_pos (n + 1)),
    Nat.sub_self, ordBellPoly_zero_succ, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_le : i ≤ n + 2 := by omega
  have hsub_pos : 1 ≤ n + 2 - i := by omega
  rw [ordBellPoly_one hsub_pos y]
  have hch : ((n + 2).choose i : ℝ) * (i.factorial : ℝ) * ((n + 2 - i).factorial : ℝ) =
      ((n + 2).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
  have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsub_ne : ((n + 2 - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2 - i))
  simp only [y, eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_inv]
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
  field_simp
  linear_combination (x i * x (n + 2 - i)) * hch.symm

/-! ### 3. Multivariate Strict Archimedean Copulas and Kimberling's Theorem -/

/-- The `d`-ary strict Archimedean operation generated by `ψ : ℝ → ℝ`:
`0` if any coordinate vanishes, and `ψ (∑ i, strictLaplaceInv ψ (u i))` otherwise. -/
def strictArchimedeanMultiOp (ψ : ℝ → ℝ) (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i, u i = 0 then 0 else ψ (∑ i, strictLaplaceInv ψ (u i))

/-- Definitional unfolding of `strictArchimedeanMultiOp`. -/
theorem strictArchimedeanMultiOp_def (ψ : ℝ → ℝ) (d : ℕ) (u : Fin d → unitInterval) :
    strictArchimedeanMultiOp ψ d u =
      if ∃ i, u i = 0 then 0 else ψ (∑ i, strictLaplaceInv ψ (u i)) :=
  (rfl)

/-- Every continuous completely monotone function `ψ` on `[0, ∞)` with `ψ 0 = 1` and
`lim_{t → ∞} ψ t = 0` is a strict Laplace-type generator. -/
theorem strictLaplaceGenerator_of_isContinuousCompletelyMonotoneOnIoi {ψ : ℝ → ℝ}
    (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi ψ) (h0 : ψ 0 = 1)
    (htop : Tendsto ψ atTop (𝓝 0)) : IsStrictLaplaceGenerator ψ := by
  rw [isStrictLaplaceGenerator_iff]
  let μ : Measure ℝ≥0 := TauCeti.bernsteinMeasure ψ
  have huniv : μ.real Set.univ = 1 := (TauCeti.bernsteinMeasure_real_univ hcm).trans h0
  have hanti : StrictAntiOn ψ (Set.Ici 0) := by
    intro s hs t ht hst
    let g : ℝ≥0 → ℝ := fun x ↦ Real.exp (-(s * (x : ℝ))) - Real.exp (-(t * (x : ℝ)))
    have hgs : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(s * (x : ℝ)))) μ :=
      TauCeti.integrable_exp_neg_mul μ hs
    have hgt : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) μ :=
      TauCeti.integrable_exp_neg_mul μ ht
    have hg_int : Integrable g μ := hgs.sub hgt
    have hg_nn : 0 ≤ g := fun x ↦
      sub_nonneg.mpr
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst.le x.coe_nonneg)))
    have hdiff : ψ s - ψ t = ∫ x : ℝ≥0, g x ∂μ := by
      rw [← TauCeti.laplaceTransform_bernsteinMeasure hcm hs,
        ← TauCeti.laplaceTransform_bernsteinMeasure hcm ht,
        TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply, ← integral_sub hgs hgt]
    have hint_nn : 0 ≤ ∫ x : ℝ≥0, g x ∂μ := integral_nonneg hg_nn
    have hint_ne : ∫ x : ℝ≥0, g x ∂μ ≠ 0 := by
      intro hzero
      have hae : g =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hzero
      have hpsi_one : ∀ u : ℝ, 0 ≤ u → ψ u = 1 := by
        intro u hu
        rw [← TauCeti.laplaceTransform_bernsteinMeasure hcm hu, TauCeti.laplaceTransform_apply]
        have hae_u : (fun x : ℝ≥0 ↦ Real.exp (-(u * (x : ℝ)))) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hae] with x hx
          have hexp_eq : Real.exp (-(s * (x : ℝ))) = Real.exp (-(t * (x : ℝ))) :=
            sub_eq_zero.mp hx
          have hmul_eq : -(s * (x : ℝ)) = -(t * (x : ℝ)) := Real.exp_injective hexp_eq
          have hx0 : (x : ℝ) = 0 := by
            have hmul : (t - s) * (x : ℝ) = 0 := by linarith
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hst.ne')
          simp [hx0]
        rw [integral_congr_ae hae_u, integral_const, smul_eq_mul, mul_one, huniv]
      have htend1 : Tendsto ψ atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun u hu ↦ (hpsi_one u hu).symm⟩)
      exact one_ne_zero (tendsto_nhds_unique htend1 htop)
    have hpos : 0 < ψ s - ψ t := hdiff ▸ lt_of_le_of_ne' hint_nn hint_ne
    linarith
  have hconv : ConvexOn ℝ (Set.Ici 0) ψ := by
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have ht12 : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    rw [← TauCeti.laplaceTransform_bernsteinMeasure hcm ht₁,
      ← TauCeti.laplaceTransform_bernsteinMeasure hcm ht₂,
      ← TauCeti.laplaceTransform_bernsteinMeasure hcm ht12]
    simp_rw [TauCeti.laplaceTransform_apply]
    have h1 : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t₁ * (x : ℝ)))) μ :=
      TauCeti.integrable_exp_neg_mul μ ht₁
    have h2 : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t₂ * (x : ℝ)))) μ :=
      TauCeti.integrable_exp_neg_mul μ ht₂
    have h12 : Integrable (fun x : ℝ≥0 ↦ Real.exp (-((a * t₁ + b * t₂) * (x : ℝ)))) μ :=
      TauCeti.integrable_exp_neg_mul μ ht12
    rw [← integral_const_mul a, ← integral_const_mul b,
      ← integral_add (h1.const_mul a) (h2.const_mul b)]
    refine integral_mono h12 ((h1.const_mul a).add (h2.const_mul b)) fun x ↦ ?_
    have hexp_c := convexOn_exp.2 (Set.mem_univ (-(t₁ * (x : ℝ))))
      (Set.mem_univ (-(t₂ * (x : ℝ)))) ha hb hab
    simp only [smul_eq_mul] at hexp_c
    have harg :
        -((a * t₁ + b * t₂) * (x : ℝ)) = a * -(t₁ * (x : ℝ)) + b * -(t₂ * (x : ℝ)) := by
      ring
    rw [harg]
    exact hexp_c
  exact ⟨h0, htop, hcm.continuousOn, hanti, hconv⟩

private def bernsteinKernel (ψ : ℝ → ℝ) (v : unitInterval) (x : ℝ≥0) : ℝ :=
  if (v : ℝ) = 0 then 0 else Real.exp (-(strictLaplaceInv ψ v * (x : ℝ)))

private lemma bernsteinKernel_zero (ψ : ℝ → ℝ) (x : ℝ≥0) :
    bernsteinKernel ψ 0 x = 0 := by
  simp [bernsteinKernel]

private lemma bernsteinKernel_mono {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) (x : ℝ≥0) :
    bernsteinKernel ψ v₁ x ≤ bernsteinKernel ψ v₂ x := by
  by_cases hv₁ : (v₁ : ℝ) = 0
  · simp only [bernsteinKernel, hv₁, ↓reduceIte]
    by_cases hv₂ : (v₂ : ℝ) = 0
    · simp [hv₂]
    · simp [hv₂, (Real.exp_pos _).le]
  · have hv₁_pos : 0 < (v₁ : ℝ) := lt_of_le_of_ne' (unitInterval.nonneg v₁) hv₁
    have hv₂_pos : 0 < (v₂ : ℝ) := hv₁_pos.trans_le hv
    have hinv : strictLaplaceInv ψ v₂ ≤ strictLaplaceInv ψ v₁ :=
      (strictAntiOn_strictLaplaceInv hψ).antitoneOn ⟨hv₁_pos, v₁.2.2⟩ ⟨hv₂_pos, v₂.2.2⟩ hv
    simp only [bernsteinKernel, hv₁_pos.ne', hv₂_pos.ne', ↓reduceIte]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hinv x.coe_nonneg))

private lemma integrable_prod_bernsteinKernel {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) {d : ℕ} (u : Fin d → unitInterval) :
    Integrable (fun x : ℝ≥0 ↦ ∏ i : Fin d, bernsteinKernel ψ (u i) x)
      (TauCeti.bernsteinMeasure ψ) := by
  by_cases hu : ∃ i : Fin d, u i = 0
  · obtain ⟨i₀, hi₀⟩ := hu
    have hzero : (fun x : ℝ≥0 ↦ ∏ i : Fin d, bernsteinKernel ψ (u i) x) = fun _ ↦ 0 := by
      ext x
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, bernsteinKernel_zero])
    rw [hzero]
    exact integrable_zero _ _ _
  · push Not at hu
    have hu_pos : ∀ i : Fin d, 0 < (u i : ℝ) :=
      fun i ↦ lt_of_le_of_ne' (unitInterval.nonneg (u i)) (Subtype.coe_ne_coe.mpr (hu i))
    have hS_nn : 0 ≤ ∑ i : Fin d, strictLaplaceInv ψ (u i) :=
      Finset.sum_nonneg fun i _ ↦ strictLaplaceInv_nonneg hψ (hu_pos i)
    have hexp : (fun x : ℝ≥0 ↦ ∏ i : Fin d, bernsteinKernel ψ (u i) x) =
        fun x : ℝ≥0 ↦ Real.exp (-((∑ i : Fin d, strictLaplaceInv ψ (u i)) * (x : ℝ))) := by
      ext x
      have hterm : ∀ i : Fin d, bernsteinKernel ψ (u i) x =
          Real.exp (-(strictLaplaceInv ψ (u i) * (x : ℝ))) :=
        fun i ↦ by rw [bernsteinKernel, ite_eq_right (hu_pos i).ne']
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, ← Real.exp_sum, Finset.sum_neg_distrib,
        ← Finset.sum_mul]
    rw [hexp]
    exact TauCeti.integrable_exp_neg_mul (TauCeti.bernsteinMeasure ψ) hS_nn

private lemma integral_prod_bernsteinKernel {ψ : ℝ → ℝ}
    (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi ψ) (hψ : IsStrictLaplaceGenerator ψ)
    {d : ℕ} (u : Fin d → unitInterval) :
    (∫ x : ℝ≥0, (∏ i : Fin d, bernsteinKernel ψ (u i) x) ∂(TauCeti.bernsteinMeasure ψ)) =
      strictArchimedeanMultiOp ψ d u := by
  rw [strictArchimedeanMultiOp_def]
  by_cases hu : ∃ i : Fin d, u i = 0
  · obtain ⟨i₀, hi₀⟩ := hu
    have hzero : (fun x : ℝ≥0 ↦ ∏ i : Fin d, bernsteinKernel ψ (u i) x) = fun _ ↦ 0 := by
      ext x
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, bernsteinKernel_zero])
    rw [hzero, integral_zero, ite_eq_left ⟨i₀, hi₀⟩]
  · rw [ite_eq_right hu]
    push Not at hu
    have hu_pos : ∀ i : Fin d, 0 < (u i : ℝ) :=
      fun i ↦ lt_of_le_of_ne' (unitInterval.nonneg (u i)) (Subtype.coe_ne_coe.mpr (hu i))
    have hS_nn : 0 ≤ ∑ i : Fin d, strictLaplaceInv ψ (u i) :=
      Finset.sum_nonneg fun i _ ↦ strictLaplaceInv_nonneg hψ (hu_pos i)
    have hexp : (fun x : ℝ≥0 ↦ ∏ i : Fin d, bernsteinKernel ψ (u i) x) =
        fun x : ℝ≥0 ↦ Real.exp (-((∑ i : Fin d, strictLaplaceInv ψ (u i)) * (x : ℝ))) := by
      ext x
      have hterm : ∀ i : Fin d, bernsteinKernel ψ (u i) x =
          Real.exp (-(strictLaplaceInv ψ (u i) * (x : ℝ))) :=
        fun i ↦ by rw [bernsteinKernel, ite_eq_right (hu_pos i).ne']
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, ← Real.exp_sum, Finset.sum_neg_distrib,
        ← Finset.sum_mul]
    rw [hexp, ← TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_bernsteinMeasure hcm hS_nn]

private lemma integrable_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ x, f i x ∂μ) = ∫ x, (∑ i ∈ s, f i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum_apply μ s f hf_s
    simp only [Finset.sum_insert hi]
    rw [ih hf_s, ← integral_add hf_i hsum_int]

private lemma sum_pow_card_mul_prod_boxVertex {d : ℕ} (g : Fin d → unitInterval → ℝ)
    (a b : Fin d → unitInterval) :
    (∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * ∏ i : Fin d, g i (boxVertex a b S i)) =
      ∏ i : Fin d, (g i (b i) - g i (a i)) := by
  rw [Finset.prod_sub (fun i ↦ g i (b i)) (fun i ↦ g i (a i)) Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit := (Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i : Fin d ↦ g i (boxVertex a b S i))).symm
  rw [mul_assoc]
  congr 1
  rw [hsplit]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hi.2])
    (Finset.prod_congr rfl fun i hi ↦ by simp [hi])

/-- Complete-monotonicity criterion for multivariate strict Archimedean copulas: if `ψ` is
continuous on `[0, ∞)` and completely monotone on `(0, ∞)` with `ψ 0 = 1` and
`lim_{t → ∞} ψ t = 0`, then `strictArchimedeanMultiOp ψ d` is a multivariate `d`-copula for every
dimension `d`. -/
theorem isMultivariateCopula_strictArchimedeanMultiOp {ψ : ℝ → ℝ}
    (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi ψ) (h0 : ψ 0 = 1)
    (htop : Tendsto ψ atTop (𝓝 0)) (d : ℕ) :
    IsMultivariateCopula d (strictArchimedeanMultiOp ψ d) := by
  have hψ : IsStrictLaplaceGenerator ψ :=
    strictLaplaceGenerator_of_isContinuousCompletelyMonotoneOnIoi hcm h0 htop
  rw [isMultivariateCopula_iff]
  refine ⟨fun u hu ↦ by simp [strictArchimedeanMultiOp_def, hu], fun i t ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      have hex : ∃ j : Fin d, Function.update (1 : Fin d → unitInterval) i 0 j = 0 :=
        ⟨i, Function.update_self i 0 1⟩
      rw [strictArchimedeanMultiOp_def, ite_eq_left hex]
      rfl
    · have ht_pos : 0 < (t : ℝ) :=
        lt_of_le_of_ne' (unitInterval.nonneg t) (Subtype.coe_ne_coe.mpr ht0)
      have hne : ¬ ∃ j : Fin d, Function.update (1 : Fin d → unitInterval) i t j = 0 := by
        rintro ⟨j, hj⟩
        rcases eq_or_ne j i with rfl | hji
        · simp [ht0] at hj
        · simp [hji] at hj
      rw [strictArchimedeanMultiOp_def, ite_eq_right hne]
      have hsum : (∑ j : Fin d,
          strictLaplaceInv ψ ((Function.update (1 : Fin d → unitInterval) i t j :
            unitInterval) : ℝ)) = strictLaplaceInv ψ t := by
        refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
        simp [hji, strictLaplaceInv_one hψ]
      rw [hsum, apply_strictLaplaceInv hψ ⟨ht_pos, t.2.2⟩]
  · let μ : Measure ℝ≥0 := TauCeti.bernsteinMeasure ψ
    rw [hyperrectVol_def]
    have hterm : ∀ S : Finset (Fin d),
        (-1 : ℝ) ^ S.card * strictArchimedeanMultiOp ψ d (boxVertex a b S) =
          ∫ x : ℝ≥0, (-1 : ℝ) ^ S.card * (∏ i : Fin d, bernsteinKernel ψ (boxVertex a b S i) x)
            ∂μ := fun S ↦ by
      rw [← integral_prod_bernsteinKernel hcm hψ (boxVertex a b S), integral_const_mul]
    simp_rw [hterm]
    rw [integral_finset_sum_apply μ Finset.univ _ fun S _ ↦
      (integrable_prod_bernsteinKernel hψ (boxVertex a b S)).const_mul _]
    refine integral_nonneg fun x ↦ ?_
    rw [sum_pow_card_mul_prod_boxVertex (fun _ v ↦ bernsteinKernel ψ v x) a b]
    exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (bernsteinKernel_mono hψ (hab i) x)

end Papers.arxiv_2510_06177
