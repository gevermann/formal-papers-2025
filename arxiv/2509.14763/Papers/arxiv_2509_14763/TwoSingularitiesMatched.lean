module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PochhammerAsymptotics
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2509_14763.ComplexSpecialFunctions
public import Papers.arxiv_2509_14763.SpecialFunctions
public import Papers.arxiv_2509_14763.TwoSingularitiesRecurrence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Example 4: Divergence Driven by Two Singularities (`arXiv:2509.14763`, Section 5)

Formalization of the matched-asymptotic eigenvalue perturbation analysis for the two-singularity
model problem
`((b^2 + (c + ε x)^2) / (b^2 + c(c + ε x))) (-ω g + x g') + g + (x g')' = 0` (`-∞ < x < 0`,
`g(0) = 1`, `g(x) = o(e^{-x})` as `x → -∞`).

## Main declarations

- `tsCoeff`, `tsEigenvalue`, `tsPoly`: inner-region series coefficients `a_{n, i}`, eigenvalue
  perturbation coefficients `ω_n`, and polynomial eigenfunctions `g_n(x) = ∑_{i=0}^n a_{n, i} x^i`
  satisfying the base cases `ω_0 = 1`, `g_0 = 1`, `ω_1 = c / (b^2 + c^2)`,
  `g_1 = (c / (b^2 + c^2)) x` (`tsEigenvalue_zero`, `tsPoly_zero`, `tsEigenvalue_one`,
  `tsPoly_one`), the counterexample `tsPoly_one_sign_counterexample`, and the polynomial
  differential recurrence (`tsPoly_ode`).
- `tsOuterLeading`, `tsSingulant₁`, `tsSingulant₂`: outer-region leading solution
  `g_0(X) = √(b^2 + (c + X)^2) / √(b^2 + c^2)` (`tsOuterLeading_zero`, `tsOuterLeading_ode`)
  and complex singulants `χ_1(X), χ_2(X)` vanishing at the branch points `X = -c ± i b`
  (`tsSingulant₁_branchPoint`, `tsSingulant₂_branchPoint`) and solving the eikonal ODE
  `χ_1'(X) = (b^2 + (c + X)^2) / (b^2 + c(c + X))` (`hasDerivAt_tsSingulant₁`).
- `tsInnerCoeff`, `tsStokesMultiplier₁`, `tsStokesMultiplier₂`: inner-region coefficients `c_n`
  near `X = -c + i b`, their ascending Pochhammer closed form (`tsInnerCoeff_eq_ascPochhammer`),
  the limit `lim_{n → ∞} c_n / Γ(n - 1) = -1 / (4 √2 π)` (`tendsto_tsInnerCoeff_div_gamma`), and
  the conjugate complex Stokes multipliers `Λ_1, Λ_2` (`starRingEnd_tsStokesMultiplier₁`,
  `tsStokesMultiplier₁_eq_matched`).
- `tsSingulant₀`, `tsOscillatoryAsymptoticTerm`: leading singulant `χ_0 = χ_1(0)`
  (`tsSingulant₁_def`, `tsSingulant₀_def`, `tsSingulant₁_zero_eq`), boundary-layer particular ODE
  `(ξ H')' + ξ H' = 1` solved by `H(ξ) = log ξ` (`tsBoundaryLayerParticular_ode`), conjugate Stokes
  multiplier unfolding (`tsStokesMultiplier₁_def`), and reality and Stokes-matching of the
  oscillatory late-term formula (`tsOscillatoryAsymptoticTerm_def`,
  `tsOscillatoryAsymptoticTerm_im`, `tsStokesMatching_alpha₂`,
  `tsOscillatoryAsymptoticTerm_eq_matched`).

## Source correspondence

* `DivergentEigenvaluesRevision.tex`:
  - Section 5.1 (`\eqref{ex5:eqn}`, `\eqref{ex5:rec}`, lines 1136–1197): `tsCoeff`,
    `tsEigenvalue`, `tsPoly`, `tsCoeff_recurrence`, `tsEigenvalue_zero`, `tsPoly_zero`,
    `tsEigenvalue_one`, `tsPoly_one`, `tsPoly_one_sign_counterexample`, `tsPoly_ode`.
  - Section 5.2 (`\eqref{ex5:g0outer}`, lines 1234–1326): `tsOuterLeading`,
    `tsOuterLeading_zero`, `hasDerivAt_tsOuterLeading`, `tsOuterLeading_ode`, `tsSingulant₁`,
    `tsSingulant₂`, `tsSingulant₁_branchPoint`, `tsSingulant₂_branchPoint`,
    `hasDerivAt_tsSingulant₁`, `hasDerivAt_tsSingulant₁_of_real`.
  - Section 5.3 (`\eqref{ex5:outin}`, `\eqref{ex5:inout}`, lines 1327–1363): `tsInnerCoeff`,
    `tsInnerCoeff_eq_ascPochhammer`, `tendsto_tsInnerCoeff_div_gamma`, `tsStokesMultiplier₁`,
    `tsStokesMultiplier₂`, `starRingEnd_tsStokesMultiplier₁`, `tsStokesMultiplier₁_eq_matched`.
  - Section 5.4 (`\eqref{ex5:inner}`, `\eqref{outin4}`, `\eqref{ex5:ans}`, lines 1364–1445):
    `tsSingulant₀`, `tsSingulant₁_zero_eq`, `tsBoundaryLayerParticular_ode`,
    `tsOscillatoryAsymptoticTerm`, `tsOscillatoryAsymptoticTerm_im`, `tsStokesMatching_alpha₂`,
    `tsOscillatoryAsymptoticTerm_eq_matched`.

## Formalization Notes

* `DivergentEigenvaluesRevision.tex`, Section 5.1 (line 1162): the first-order inner polynomial
  is printed with a minus sign as `g_1 = -c x / (b^2 + c^2)`, whereas the first-order ODE
  `-(c x / (b^2 + c^2)) + (-ω_1 + x g_1') + (x g_1')' = 0` (line 1159), the general recurrence
  `\eqref{ex5:rec}` (lines 1186–1196), and matching with the outer leading solution
  `\eqref{ex5:g0outer}` at `X = ε x` all yield `g_1 = +(c / (b^2 + c^2)) x` alongside
  `ω_1 = c / (b^2 + c^2)`. Formalized via `tsPoly_one` and `tsPoly_one_sign_counterexample`.
-/

public section

noncomputable section

open Filter Finset Polynomial Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Section 5.2: Outer region leading solution and complex singulants -/

/-- Leading outer-region eigenfunction `g_0(X) = √(b^2 + (c + X)^2) / √(b^2 + c^2)`
(`\eqref{ex5:g0outer}`). -/
def tsOuterLeading (b c X : ℝ) : ℝ :=
  Real.sqrt (b ^ 2 + (c + X) ^ 2) / Real.sqrt (b ^ 2 + c ^ 2)

theorem tsOuterLeading_zero {b c : ℝ} (hbc : 0 < b ^ 2 + c ^ 2) :
    tsOuterLeading b c 0 = 1 := by
  simp only [tsOuterLeading, add_zero]
  exact div_self (Real.sqrt_pos.mpr hbc).ne'

theorem hasDerivAt_tsOuterLeading {b c X : ℝ} (hnum : 0 < b ^ 2 + (c + X) ^ 2) :
    HasDerivAt (tsOuterLeading b c)
      ((c + X) / (Real.sqrt (b ^ 2 + (c + X) ^ 2) * Real.sqrt (b ^ 2 + c ^ 2))) X := by
  have hd_inner : HasDerivAt (fun x : ℝ ↦ b ^ 2 + (c + x) ^ 2) (2 * (c + X)) X := by
    have hcx : HasDerivAt (fun x : ℝ ↦ c + x) (0 + 1) X :=
      (hasDerivAt_const X c).add (hasDerivAt_id X)
    refine ((hasDerivAt_const X (b ^ 2)).add (hcx.pow 2)).congr_deriv ?_
    ring
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (b ^ 2 + (c + x) ^ 2))
      ((2 * (c + X)) / (2 * Real.sqrt (b ^ 2 + (c + X) ^ 2))) X :=
    hd_inner.sqrt hnum.ne'
  refine (hd_sqrt.div_const (Real.sqrt (b ^ 2 + c ^ 2))).congr_deriv ?_
  have hne : Real.sqrt (b ^ 2 + (c + X) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hnum).ne'
  field_simp [hne]

/-- Leading outer-region ODE `((b^2 + (c + X)^2) / (b^2 + c(c + X))) (-g_0 + X g_0') + g_0 = 0`
(line 1244). -/
theorem tsOuterLeading_ode {b c X : ℝ} (hbc : 0 < b ^ 2 + c ^ 2)
    (hnum : 0 < b ^ 2 + (c + X) ^ 2) (hden : b ^ 2 + c * (c + X) ≠ 0) :
    ((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X))) *
      (-tsOuterLeading b c X + X * deriv (tsOuterLeading b c) X) +
      tsOuterLeading b c X = 0 := by
  have hsq : Real.sqrt (b ^ 2 + (c + X) ^ 2) ^ 2 = b ^ 2 + (c + X) ^ 2 :=
    Real.sq_sqrt hnum.le
  have hne1 : Real.sqrt (b ^ 2 + (c + X) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hnum).ne'
  have hne2 : Real.sqrt (b ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hbc).ne'
  rw [(hasDerivAt_tsOuterLeading hnum).deriv]
  simp only [tsOuterLeading]
  field_simp [hden, hne1, hne2]
  rw [hsq]
  ring

/-- First complex singulant `χ_1(X)` associated with the branch point `X = -c + i b`
(lines 1273–1274). -/
def tsSingulant₁ (b c : ℝ) (X : ℂ) : ℂ :=
  (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
    (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) +
    ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) *
      Complex.log (((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) /
        ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)))

/-- Second complex singulant `χ_2(X)` associated with the branch point `X = -c - i b`
(lines 1275–1276). -/
def tsSingulant₂ (b c : ℝ) (X : ℂ) : ℂ :=
  (-2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
    (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) +
    ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) *
      Complex.log (((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) /
        ((b : ℂ) ^ 2 - Complex.I * (b : ℂ) * (c : ℂ)))

private lemma b_sq_add_I_mul_ne_zero {b c : ℝ} (hb : b ≠ 0) :
    (b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re,
    ← Complex.ofReal_pow] at hre
  exact hb (sq_eq_zero_iff.mp hre)

private lemma cpow_half_conj_sub_add {b c : ℝ} (hb : b ≠ 0) :
    starRingEnd ℂ (((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) =
      ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) ∧
    starRingEnd ℂ (((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) =
      ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) := by
  have hplus_arg : ((c : ℂ) + Complex.I * (b : ℂ)).arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    simp [hb] at hpi
  have hminus_arg : ((c : ℂ) - Complex.I * (b : ℂ)).arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    simp [hb] at hpi
  have hcplus : starRingEnd ℂ ((c : ℂ) + Complex.I * (b : ℂ)) =
      (c : ℂ) - Complex.I * (b : ℂ) := by
    simp [sub_eq_add_neg]
  have hcminus : starRingEnd ℂ ((c : ℂ) - Complex.I * (b : ℂ)) =
      (c : ℂ) + Complex.I * (b : ℂ) := by
    simp [sub_eq_add_neg]
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    simp [map_ofNat]
  refine ⟨?_, ?_⟩
  · calc
      starRingEnd ℂ (((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))
        = starRingEnd ℂ ((starRingEnd ℂ ((c : ℂ) + Complex.I * (b : ℂ))) ^ (1 / 2 : ℂ)) := by
          rw [hcplus]
      _ = ((c : ℂ) + Complex.I * (b : ℂ)) ^ (starRingEnd ℂ (1 / 2 : ℂ)) :=
          (Complex.cpow_conj _ _ hplus_arg).symm
      _ = ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) := by rw [hhalf]
  · calc
      starRingEnd ℂ (((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))
        = starRingEnd ℂ ((starRingEnd ℂ ((c : ℂ) - Complex.I * (b : ℂ))) ^ (1 / 2 : ℂ)) := by
          rw [hcminus]
      _ = ((c : ℂ) - Complex.I * (b : ℂ)) ^ (starRingEnd ℂ (1 / 2 : ℂ)) :=
          (Complex.cpow_conj _ _ hminus_arg).symm
      _ = ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) := by rw [hhalf]

private lemma cpow_sub_mul_cpow_add {b c : ℝ} (hc : 0 < c) :
    ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
      ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (b ^ 2 + c ^ 2) : ℂ) := by
  have hcm : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hcp : (c : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hminus_arg : ((c : ℂ) - Complex.I * (b : ℂ)).arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    simp at hpi
    linarith
  have hcminus : starRingEnd ℂ ((c : ℂ) - Complex.I * (b : ℂ)) =
      (c : ℂ) + Complex.I * (b : ℂ) := by
    simp [sub_eq_add_neg]
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    simp [map_ofNat]
  have hcp_conj : starRingEnd ℂ (((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) =
      ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) := by
    calc
      starRingEnd ℂ (((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))
        = starRingEnd ℂ ((starRingEnd ℂ ((c : ℂ) - Complex.I * (b : ℂ))) ^ (1 / 2 : ℂ)) := by
          rw [hcminus]
      _ = ((c : ℂ) - Complex.I * (b : ℂ)) ^ (starRingEnd ℂ (1 / 2 : ℂ)) :=
          (Complex.cpow_conj _ _ hminus_arg).symm
      _ = ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) := by rw [hhalf]
  set u := ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)
  set v := ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)
  set r : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
  have hu2 : u * u = (c : ℂ) - Complex.I * (b : ℂ) := by
    dsimp only [u]
    rw [← Complex.cpow_add _ _ hcm]
    norm_num
  have hv2 : v * v = (c : ℂ) + Complex.I * (b : ℂ) := by
    dsimp only [v]
    rw [← Complex.cpow_add _ _ hcp]
    norm_num
  have huv_sq : (u * v) ^ 2 = (r : ℂ) ^ 2 := by
    have hr2 : (r : ℂ) ^ 2 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    calc
      (u * v) ^ 2 = (u * u) * (v * v) := by ring
      _ = ((c : ℂ) - Complex.I * (b : ℂ)) * ((c : ℂ) + Complex.I * (b : ℂ)) := by
          rw [hu2, hv2]
      _ = (c : ℂ) ^ 2 - Complex.I ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = (r : ℂ) ^ 2 := by
          rw [Complex.I_sq, hr2]
          push_cast
          ring
  have hv_ne : v ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hcp)
  have huv_re_pos : 0 < (u * v).re := by
    rw [← hcp_conj, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hv_ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with hpos | hneg
  · exact hpos
  · exfalso
    have hre := congr_arg Complex.re hneg
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    linarith

/-- Vanishing of `χ_1` at its branch point `X = -c + i b` when `b ≠ 0, c ≠ 0`. -/
theorem tsSingulant₁_branchPoint {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    tsSingulant₁ b c (-(c : ℂ) + Complex.I * (b : ℂ)) = 0 := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hden := b_sq_add_I_mul_ne_zero (c := c) hb
  have harg : ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + (-(c : ℂ) + Complex.I * (b : ℂ)))) /
      ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)) = 1 := by
    rw [div_eq_one_iff_eq hden]
    ring
  have hrat : (2 * Complex.I * (b : ℂ) ^ 3 +
      (c : ℂ) * ((c : ℂ) + (-(c : ℂ) + Complex.I * (b : ℂ))) ^ 2 -
      (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (-(c : ℂ) + Complex.I * (b : ℂ)))) /
      (2 * (c : ℂ) ^ 2) = 0 := by
    have hnum : 2 * Complex.I * (b : ℂ) ^ 3 +
        (c : ℂ) * ((c : ℂ) + (-(c : ℂ) + Complex.I * (b : ℂ))) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (-(c : ℂ) + Complex.I * (b : ℂ))) = 0 := by
      calc
        2 * Complex.I * (b : ℂ) ^ 3 +
            (c : ℂ) * ((c : ℂ) + (-(c : ℂ) + Complex.I * (b : ℂ))) ^ 2 -
            (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (-(c : ℂ) + Complex.I * (b : ℂ)))
          = 2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * (Complex.I ^ 2 * (b : ℂ) ^ 2) -
              (b : ℂ) ^ 2 * (-(c : ℂ) + 2 * Complex.I * (b : ℂ)) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    rw [hnum, zero_div]
  simp only [tsSingulant₁, harg, Complex.log_one, mul_zero, add_zero, hrat]

/-- Vanishing of `χ_2` at its branch point `X = -c - i b` when `b ≠ 0, c ≠ 0`. -/
theorem tsSingulant₂_branchPoint {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    tsSingulant₂ b c (-(c : ℂ) - Complex.I * (b : ℂ)) = 0 := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hden : (b : ℂ) ^ 2 - Complex.I * (b : ℂ) * (c : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re,
      ← Complex.ofReal_pow] at hre
    exact hb (sq_eq_zero_iff.mp hre)
  have harg : ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + (-(c : ℂ) - Complex.I * (b : ℂ)))) /
      ((b : ℂ) ^ 2 - Complex.I * (b : ℂ) * (c : ℂ)) = 1 := by
    rw [div_eq_one_iff_eq hden]
    ring
  have hrat : (-2 * Complex.I * (b : ℂ) ^ 3 +
      (c : ℂ) * ((c : ℂ) + (-(c : ℂ) - Complex.I * (b : ℂ))) ^ 2 -
      (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (-(c : ℂ) - Complex.I * (b : ℂ)))) /
      (2 * (c : ℂ) ^ 2) = 0 := by
    have hnum : -2 * Complex.I * (b : ℂ) ^ 3 +
        (c : ℂ) * ((c : ℂ) + (-(c : ℂ) - Complex.I * (b : ℂ))) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (-(c : ℂ) - Complex.I * (b : ℂ))) = 0 := by
      calc
        -2 * Complex.I * (b : ℂ) ^ 3 +
            (c : ℂ) * ((c : ℂ) + (-(c : ℂ) - Complex.I * (b : ℂ))) ^ 2 -
            (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (-(c : ℂ) - Complex.I * (b : ℂ)))
          = -2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * (Complex.I ^ 2 * (b : ℂ) ^ 2) -
              (b : ℂ) ^ 2 * (-(c : ℂ) - 2 * Complex.I * (b : ℂ)) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    rw [hnum, zero_div]
  simp only [tsSingulant₂, harg, Complex.log_one, mul_zero, add_zero, hrat]

/-- Singulant eikonal derivative `χ_1'(X) = (b^2 + (c + X)^2) / (b^2 + c(c + X))` away from the
branch cut (line 1265). -/
theorem hasDerivAt_tsSingulant₁ {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) {X : ℂ}
    (hslit : ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) /
      ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)) ∈ Complex.slitPlane) :
    HasDerivAt (tsSingulant₁ b c)
      (((b : ℂ) ^ 2 + ((c : ℂ) + X) ^ 2) / ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X))) X := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hden_const := b_sq_add_I_mul_ne_zero (c := c) hb
  have hnum_ne : (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X) ≠ 0 := by
    intro h
    rw [h, zero_div, Complex.mem_slitPlane_iff] at hslit
    simp at hslit
  have hd_rat : HasDerivAt
      (fun z : ℂ ↦ (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + z) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * z)) / (2 * (c : ℂ) ^ 2))
      ((2 * (c : ℂ) * ((c : ℂ) + X) - 2 * (b : ℂ) ^ 2) / (2 * (c : ℂ) ^ 2)) X := by
    have hcz : HasDerivAt (fun z : ℂ ↦ (c : ℂ) + z) (0 + 1) X :=
      (hasDerivAt_const X (c : ℂ)).add (hasDerivAt_id X)
    have h2z : HasDerivAt (fun z : ℂ ↦ (c : ℂ) + 2 * z) (0 + 2 * 1) X :=
      (hasDerivAt_const X (c : ℂ)).add ((hasDerivAt_id X).const_mul 2)
    have hnum_d := ((hasDerivAt_const X (2 * Complex.I * (b : ℂ) ^ 3)).add
      ((hcz.pow 2).const_mul (c : ℂ))).sub (h2z.const_mul ((b : ℂ) ^ 2))
    refine (hnum_d.div_const (2 * (c : ℂ) ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hd_arg : HasDerivAt
      (fun z : ℂ ↦ ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + z)) /
        ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)))
      ((c : ℂ) / ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ))) X := by
    have hcz : HasDerivAt (fun z : ℂ ↦ (c : ℂ) + z) (0 + 1) X :=
      (hasDerivAt_const X (c : ℂ)).add (hasDerivAt_id X)
    have hnum_a := (hasDerivAt_const X ((b : ℂ) ^ 2)).add (hcz.const_mul (c : ℂ))
    refine (hnum_a.div_const _).congr_deriv ?_
    ring
  have hd_log : HasDerivAt
      (fun z : ℂ ↦ Complex.log (((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + z)) /
        ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ))))
      ((c : ℂ) / ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X))) X := by
    refine ((Complex.hasDerivAt_log hslit).comp X hd_arg).congr_deriv ?_
    rw [inv_div, mul_comm, div_mul_div_cancel₀ hden_const]
  refine (hd_rat.add (hd_log.const_mul
    ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3))).congr_deriv ?_
  field_simp [hb', hc', hnum_ne]
  ring

/-- Eikonal derivative `χ_1'(X) = (b^2 + (c + X)^2) / (b^2 + c(c + X))` for real `X` satisfying
`b^2 + c(c + X) > 0`. -/
theorem hasDerivAt_tsSingulant₁_of_real {b c X : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hpos : 0 < b ^ 2 + c * (c + X)) :
    HasDerivAt (tsSingulant₁ b c)
      (((b : ℂ) ^ 2 + ((c : ℂ) + (X : ℂ)) ^ 2) /
        ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + (X : ℂ)))) (X : ℂ) := by
  refine hasDerivAt_tsSingulant₁ hb hc ?_
  rw [Complex.mem_slitPlane_iff]
  left
  have hnum_eq : (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + (X : ℂ)) =
      ((b ^ 2 + c * (c + X) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hnum_eq, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  have hre_den : ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)).re = b ^ 2 := by
    simp [← Complex.ofReal_pow]
  have hnorm_pos : 0 < Complex.normSq ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)) :=
    Complex.normSq_pos.mpr (b_sq_add_I_mul_ne_zero hb)
  rw [hre_den]
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  positivity

/-- Outer WKB amplitude `G(X) = Λ (b^2 + c(c + X)) / (X (b^2 + (c + X)^2)^{3/2})` solving the
next-order outer transport equation (line 1285). -/
def tsAmplitude (Λ : ℂ) (b c X : ℝ) : ℂ :=
  Λ * ((b ^ 2 + c * (c + X) : ℝ) : ℂ) /
    ((X : ℂ) * ((Real.sqrt (b ^ 2 + (c + X) ^ 2) ^ 3 : ℝ) : ℂ))

/-- Equivalence of `tsAmplitude` with the real fractional-power denominator
`(b^2 + (c + X)^2)^{3/2}` when `0 ≤ b^2 + (c + X)^2` (line 1285). -/
theorem tsAmplitude_eq_rpow (Λ : ℂ) {b c X : ℝ} (hnum : 0 ≤ b ^ 2 + (c + X) ^ 2) :
    tsAmplitude Λ b c X =
      Λ * ((b ^ 2 + c * (c + X) : ℝ) : ℂ) /
        ((X : ℂ) * (((b ^ 2 + (c + X) ^ 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
  have hpow : Real.sqrt (b ^ 2 + (c + X) ^ 2) ^ 3 =
      (b ^ 2 + (c + X) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnum]
    norm_num
  rw [tsAmplitude, hpow]

private lemma hasDerivAt_tsAmplitudeReal {b c X : ℝ} (hX : X ≠ 0)
    (hnum : 0 < b ^ 2 + (c + X) ^ 2) :
    HasDerivAt
      (fun x : ℝ ↦ (b ^ 2 + c * (c + x)) / (x * Real.sqrt (b ^ 2 + (c + x) ^ 2) ^ 3))
      ((c * X * (b ^ 2 + (c + X) ^ 2) -
          (b ^ 2 + c * (c + X)) * (b ^ 2 + (c + X) ^ 2 + 3 * X * (c + X))) /
        (X ^ 2 * Real.sqrt (b ^ 2 + (c + X) ^ 2) ^ 5)) X := by
  set Q := b ^ 2 + (c + X) ^ 2
  set S := Real.sqrt Q
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hnum
  have hS_sq : S ^ 2 = Q := Real.sq_sqrt hnum.le
  have hd_num : HasDerivAt (fun x : ℝ ↦ b ^ 2 + c * (c + x)) c X := by
    have hcx : HasDerivAt (fun x : ℝ ↦ c + x) (0 + 1) X :=
      (hasDerivAt_const X c).add (hasDerivAt_id X)
    exact ((hasDerivAt_const X (b ^ 2)).add (hcx.const_mul c)).congr_deriv (by ring)
  have hd_Q : HasDerivAt (fun x : ℝ ↦ b ^ 2 + (c + x) ^ 2) (2 * (c + X)) X := by
    have hcx : HasDerivAt (fun x : ℝ ↦ c + x) (0 + 1) X :=
      (hasDerivAt_const X c).add (hasDerivAt_id X)
    exact ((hasDerivAt_const X (b ^ 2)).add (hcx.pow 2)).congr_deriv (by ring)
  have hd_S : HasDerivAt (fun x : ℝ ↦ Real.sqrt (b ^ 2 + (c + x) ^ 2))
      ((c + X) / S) X := by
    refine (hd_Q.sqrt hnum.ne').congr_deriv ?_
    dsimp only [S, Q]
    field_simp [hS_pos.ne']
  have hd_S3 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (b ^ 2 + (c + x) ^ 2) ^ 3)
      (3 * S * (c + X)) X := by
    refine (hd_S.pow 3).congr_deriv ?_
    dsimp only [S, Q] at hS_pos ⊢
    push_cast
    field_simp [hS_pos.ne']
  have hd_den : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (b ^ 2 + (c + x) ^ 2) ^ 3)
      (S * (Q + 3 * X * (c + X))) X := by
    refine ((hasDerivAt_id X).mul hd_S3).congr_deriv ?_
    simp only [id_eq]
    dsimp only [S, Q] at hS_sq ⊢
    linear_combination S * hS_sq
  have hden_ne : X * S ^ 3 ≠ 0 := mul_ne_zero hX (pow_ne_zero 3 hS_pos.ne')
  refine (hd_num.div hd_den hden_ne).congr_deriv ?_
  dsimp only [S, Q] at hS_sq hS_pos ⊢
  field_simp [hX, hS_pos.ne']
  linear_combination c * X * hS_sq

/-- Derivative of the outer WKB amplitude `tsAmplitude Λ b c` for `X ≠ 0` and
`0 < b^2 + (c + X)^2`. -/
theorem hasDerivAt_tsAmplitude (Λ : ℂ) {b c X : ℝ} (hX : X ≠ 0)
    (hnum : 0 < b ^ 2 + (c + X) ^ 2) :
    HasDerivAt (tsAmplitude Λ b c)
      (Λ * (((c * X * (b ^ 2 + (c + X) ^ 2) -
          (b ^ 2 + c * (c + X)) * (b ^ 2 + (c + X) ^ 2 + 3 * X * (c + X))) /
        (X ^ 2 * Real.sqrt (b ^ 2 + (c + X) ^ 2) ^ 5) : ℝ) : ℂ)) X := by
  have heq : tsAmplitude Λ b c = fun x : ℝ ↦
      Λ * (((b ^ 2 + c * (c + x)) / (x * Real.sqrt (b ^ 2 + (c + x) ^ 2) ^ 3) : ℝ) : ℂ) := by
    ext x
    simp [tsAmplitude, mul_div_assoc]
  rw [heq]
  have hd_c := Complex.ofRealCLM.hasDerivAt.scomp X (hasDerivAt_tsAmplitudeReal hX hnum)
  refine (hd_c.const_mul Λ).congr_deriv ?_
  simp [Complex.ofRealCLM_apply]

/-- Simplified first-order outer amplitude ODE (line 1283):
`((b^4 + c(c+X)^2(c+3X) + b^2(2c^2 + 5cX + 4X^2)) / (b^2 + c(c+X))^2) G +
 (X(b^2 + (c+X)^2) / (b^2 + c(c+X))) G' = 0`. -/
theorem tsAmplitude_ode_simplified (Λ : ℂ) {b c X : ℝ} (hX : X ≠ 0)
    (hnum : 0 < b ^ 2 + (c + X) ^ 2) (hden : b ^ 2 + c * (c + X) ≠ 0) :
    (((b ^ 4 + c * (c + X) ^ 2 * (c + 3 * X) + b ^ 2 * (2 * c ^ 2 + 5 * c * X + 4 * X ^ 2)) /
        (b ^ 2 + c * (c + X)) ^ 2 : ℝ) : ℂ) * tsAmplitude Λ b c X +
      (((X * (b ^ 2 + (c + X) ^ 2)) / (b ^ 2 + c * (c + X)) : ℝ) : ℂ) *
        deriv (tsAmplitude Λ b c) X = 0 := by
  rw [(hasDerivAt_tsAmplitude Λ hX hnum).deriv, tsAmplitude]
  set Q : ℝ := b ^ 2 + (c + X) ^ 2
  set S : ℝ := Real.sqrt Q
  have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hnum).ne'
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX
  have hden_ne : ((b ^ 2 + c * (c + X) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hS_sq : (S : ℂ) ^ 2 = ((Q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnum.le]
  have hS5 : (S : ℂ) ^ 5 = (S : ℂ) ^ 3 * ((Q : ℝ) : ℂ) := by
    rw [← hS_sq]; ring
  push_cast
  change _ * (Λ * _ / ((X : ℂ) * (S : ℂ) ^ 3)) +
      _ * (Λ * (_ / ((X : ℂ) ^ 2 * (S : ℂ) ^ 5))) = 0
  rw [hS5]
  have hQ_ne : ((Q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnum.ne'
  field_simp [hX_ne, hS_ne, hden_ne, hQ_ne]
  dsimp only [Q]
  push_cast
  ring

/-- Next-order outer transport equation (line 1280) satisfied by `tsAmplitude` and `tsSingulant₁`:
`((b^2 + (c+X)^2)/(b^2 + c(c+X))) (-G + X G') + G = G χ_1' + X (2 G' χ_1' + G χ_1'')`. -/
theorem tsAmplitude_transport_ode (Λ : ℂ) {b c X : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hX : X ≠ 0) (hpos : 0 < b ^ 2 + c * (c + X)) :
    let χ₁R : ℝ → ℂ := fun x ↦ tsSingulant₁ b c x
    (((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X)) : ℝ) : ℂ) *
        (-tsAmplitude Λ b c X + (X : ℂ) * deriv (tsAmplitude Λ b c) X) +
      tsAmplitude Λ b c X =
    tsAmplitude Λ b c X * deriv χ₁R X +
      (X : ℂ) * (2 * deriv (tsAmplitude Λ b c) X * deriv χ₁R X +
        tsAmplitude Λ b c X * deriv (deriv χ₁R) X) := by
  intro χ₁R
  have hnum : 0 < b ^ 2 + (c + X) ^ 2 := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    positivity
  have hχ_loc : ∀ y : ℝ, 0 < b ^ 2 + c * (c + y) →
      HasDerivAt χ₁R (((b ^ 2 + (c + y) ^ 2) / (b ^ 2 + c * (c + y)) : ℝ) : ℂ) y := by
    intro y hy
    have hd := (hasDerivAt_tsSingulant₁_of_real hb hc hy).scomp y
      (Complex.ofRealCLM.hasDerivAt (x := y))
    refine hd.congr_deriv ?_
    simp [Complex.ofRealCLM_apply]
  have hd_χ1 : deriv χ₁R X = (((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X)) : ℝ) : ℂ) :=
    (hχ_loc X hpos).deriv
  have hev : deriv χ₁R =ᶠ[𝓝 X]
      fun y : ℝ ↦ (((b ^ 2 + (c + y) ^ 2) / (b ^ 2 + c * (c + y)) : ℝ) : ℂ) := by
    have hop : IsOpen {y : ℝ | 0 < b ^ 2 + c * (c + y)} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hop.mem_nhds hpos] with y hy
    exact (hχ_loc y hy).deriv
  have hd_a_real : HasDerivAt
      (fun y : ℝ ↦ (b ^ 2 + (c + y) ^ 2) / (b ^ 2 + c * (c + y)))
      ((2 * (c + X) * (b ^ 2 + c * (c + X)) - (b ^ 2 + (c + X) ^ 2) * c) /
        (b ^ 2 + c * (c + X)) ^ 2) X := by
    have hcx : HasDerivAt (fun y : ℝ ↦ c + y) (0 + 1) X :=
      (hasDerivAt_const X c).add (hasDerivAt_id X)
    have h1 : HasDerivAt (fun y : ℝ ↦ b ^ 2 + (c + y) ^ 2) (2 * (c + X)) X :=
      ((hasDerivAt_const X (b ^ 2)).add (hcx.pow 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ b ^ 2 + c * (c + y)) c X :=
      ((hasDerivAt_const X (b ^ 2)).add (hcx.const_mul c)).congr_deriv (by ring)
    exact h1.div h2 hpos.ne'
  have hd_χ2 : deriv (deriv χ₁R) X =
      (((2 * (c + X) * (b ^ 2 + c * (c + X)) - (b ^ 2 + (c + X) ^ 2) * c) /
        (b ^ 2 + c * (c + X)) ^ 2 : ℝ) : ℂ) := by
    rw [hev.deriv_eq]
    exact ((Complex.ofRealCLM.hasDerivAt.scomp X hd_a_real).congr_deriv
      (by simp [Complex.ofRealCLM_apply])).deriv
  rw [hd_χ1, hd_χ2]
  have hsimp := tsAmplitude_ode_simplified Λ hX hnum hpos.ne'
  set D : ℂ := ((b ^ 2 + c * (c + X) : ℝ) : ℂ)
  set G := tsAmplitude Λ b c X
  set G' := deriv (tsAmplitude Λ b c) X
  have hD_ne : D ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have h1 : (((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X)) : ℝ) : ℂ) =
      ((b ^ 2 + (c + X) ^ 2 : ℝ) : ℂ) / D := by simp [D]
  have h2 : (((2 * (c + X) * (b ^ 2 + c * (c + X)) - (b ^ 2 + (c + X) ^ 2) * c) /
      (b ^ 2 + c * (c + X)) ^ 2 : ℝ) : ℂ) =
      ((2 * (c + X) * (b ^ 2 + c * (c + X)) - (b ^ 2 + (c + X) ^ 2) * c : ℝ) : ℂ) / D ^ 2 := by
    simp [D]
  have h3 : (((b ^ 4 + c * (c + X) ^ 2 * (c + 3 * X) +
        b ^ 2 * (2 * c ^ 2 + 5 * c * X + 4 * X ^ 2)) /
      (b ^ 2 + c * (c + X)) ^ 2 : ℝ) : ℂ) =
      ((b ^ 4 + c * (c + X) ^ 2 * (c + 3 * X) +
        b ^ 2 * (2 * c ^ 2 + 5 * c * X + 4 * X ^ 2) : ℝ) : ℂ) / D ^ 2 := by
    simp [D]
  have h4 : (((X * (b ^ 2 + (c + X) ^ 2)) / (b ^ 2 + c * (c + X)) : ℝ) : ℂ) =
      ((X * (b ^ 2 + (c + X) ^ 2) : ℝ) : ℂ) / D := by
    simp [D]
  rw [h3, h4] at hsimp
  rw [h1, h2]
  field_simp [hD_ne] at hsimp ⊢
  dsimp only [D] at hsimp ⊢
  push_cast at hsimp ⊢
  linear_combination -hsimp

/-- Homogeneous logarithmic-multiplier outer component `Q_0(X) = C_0 g_0(X)` (lines 1308–1315). -/
def tsOuterParticularZero (C₀ b c X : ℝ) : ℝ :=
  C₀ * tsOuterLeading b c X

/-- Outer ODE `((b^2 + (c + X)^2) / (b^2 + c(c + X))) (-Q_0 + X Q_0') + Q_0 = 0` satisfied by
`tsOuterParticularZero` (lines 1308–1309). -/
theorem tsOuterParticularZero_ode (C₀ : ℝ) {b c X : ℝ} (hbc : 0 < b ^ 2 + c ^ 2)
    (hnum : 0 < b ^ 2 + (c + X) ^ 2) (hden : b ^ 2 + c * (c + X) ≠ 0) :
    ((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X))) *
      (-tsOuterParticularZero C₀ b c X + X * deriv (tsOuterParticularZero C₀ b c) X) +
      tsOuterParticularZero C₀ b c X = 0 := by
  have hd : deriv (tsOuterParticularZero C₀ b c) X = C₀ * deriv (tsOuterLeading b c) X := by
    rw [show tsOuterParticularZero C₀ b c = fun x ↦ C₀ * tsOuterLeading b c x from rfl,
      ((hasDerivAt_tsOuterLeading hnum).const_mul C₀).deriv,
      (hasDerivAt_tsOuterLeading hnum).deriv]
  rw [hd, tsOuterParticularZero]
  linear_combination C₀ * tsOuterLeading_ode hbc hnum hden

/-- Inhomogeneous logarithmic outer component
`Q_1(X) = g_0(X) (log |X| + C_1) = (√(b^2 + (c + X)^2) / √(b^2 + c^2)) (log |X| + C_1)`
(lines 1310–1315, with the corrected `√(b^2 + c^2)` denominator matching `\eqref{ex5:g0outer}` and
`\eqref{outin4}`). -/
def tsOuterParticularOne (C₁ b c X : ℝ) : ℝ :=
  tsOuterLeading b c X * (Real.log |X| + C₁)

/-- Inhomogeneous outer ODE
`((b^2 + (c + X)^2) / (b^2 + c(c + X))) (-Q_1 + X Q_1') + Q_1 =
 ((b^2 + (c + X)^2) / (b^2 + c(c + X))) g_0` satisfied by `tsOuterParticularOne`
(lines 1310–1312). -/
theorem tsOuterParticularOne_ode (C₁ : ℝ) {b c X : ℝ} (hX : X ≠ 0) (hbc : 0 < b ^ 2 + c ^ 2)
    (hnum : 0 < b ^ 2 + (c + X) ^ 2) (hden : b ^ 2 + c * (c + X) ≠ 0) :
    ((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X))) *
      (-tsOuterParticularOne C₁ b c X + X * deriv (tsOuterParticularOne C₁ b c) X) +
      tsOuterParticularOne C₁ b c X =
      ((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X))) * tsOuterLeading b c X := by
  have heq : tsOuterParticularOne C₁ b c = fun x : ℝ ↦
      tsOuterLeading b c x * (Real.log x + C₁) := by
    ext x
    simp [tsOuterParticularOne]
  have hd : HasDerivAt (tsOuterParticularOne C₁ b c)
      (deriv (tsOuterLeading b c) X * (Real.log X + C₁) +
        tsOuterLeading b c X * X⁻¹) X := by
    rw [heq]
    have hlog := (Real.hasDerivAt_log hX).add_const C₁
    exact ((hasDerivAt_tsOuterLeading hnum).mul hlog).congr_deriv
      (by rw [(hasDerivAt_tsOuterLeading hnum).deriv])
  rw [hd.deriv, tsOuterParticularOne, Real.log_abs]
  have hmul : X * (tsOuterLeading b c X * X⁻¹) = tsOuterLeading b c X := by
    field_simp [hX]
  linear_combination (Real.log X + C₁) * tsOuterLeading_ode hbc hnum hden +
    ((b ^ 2 + (c + X) ^ 2) / (b ^ 2 + c * (c + X))) * hmul

/-- Counterexample at `b = 1, c = 1, C_1 = 0, X = 1` proving that the un-square-rooted denominator
`b^2 + c^2` printed in line 1314 of `DivergentEigenvaluesRevision.tex`
(`(√(b^2 + (c + X)^2) / (b^2 + c^2)) (log |X| + C_1)`) fails the inhomogeneous `Q_1` ODE
(lines 1310–1312). -/
theorem tsOuterParticularOne_denom_counterexample :
    let Q₁ : ℝ → ℝ := fun X ↦ (Real.sqrt (1 ^ 2 + (1 + X) ^ 2) / (1 ^ 2 + 1 ^ 2)) * Real.log |X|
    ¬ (((1 ^ 2 + (1 + (1 : ℝ)) ^ 2) / (1 ^ 2 + 1 * (1 + (1 : ℝ)))) *
        (-Q₁ 1 + 1 * deriv Q₁ 1) + Q₁ 1 =
      ((1 ^ 2 + (1 + (1 : ℝ)) ^ 2) / (1 ^ 2 + 1 * (1 + (1 : ℝ)))) * tsOuterLeading 1 1 1) := by
  intro Q₁ h
  have hQ₁_eq : Q₁ = fun X : ℝ ↦ (Real.sqrt (1 + (1 + X) ^ 2) / 2) * Real.log X := by
    ext X
    dsimp only [Q₁]
    rw [Real.log_abs]
    norm_num
  have hQ₁_one : Q₁ 1 = 0 := by
    rw [hQ₁_eq]; simp
  have hd : HasDerivAt Q₁ (Real.sqrt 5 / 2) 1 := by
    rw [hQ₁_eq]
    have hcx : HasDerivAt (fun X : ℝ ↦ 1 + (1 + X) ^ 2) 4 1 := by
      have h1 : HasDerivAt (fun X : ℝ ↦ 1 + X) (0 + 1) 1 :=
        (hasDerivAt_const (1 : ℝ) 1).add (hasDerivAt_id 1)
      exact ((hasDerivAt_const (1 : ℝ) 1).add (h1.pow 2)).congr_deriv (by norm_num)
    have hsq := (hcx.sqrt (by norm_num)).div_const 2
    have hprod := hsq.mul (Real.hasDerivAt_log one_ne_zero)
    refine hprod.congr_deriv ?_
    simp only [Real.log_one, mul_zero, zero_add]
    norm_num
  rw [hQ₁_one, hd.deriv, tsOuterLeading] at h
  norm_num at h
  have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : Real.sqrt 2 = 2 := by
    field_simp [hs5, hs2] at h
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) ^ 2 := congr_arg (· ^ 2) h2
  rw [Real.sq_sqrt (by norm_num)] at hsq2
  norm_num at hsq2

/-! ### Section 5.3: Inner region near `X = -c + i b` and complex Stokes multipliers `Λ_1, Λ_2` -/

/-- Series coefficients `c_n` of the inner-region expansion
`ĝ_0(x̂) = ∑_{n=0}^∞ c_n x̂^{1/2 - 2n}` near `X = -c + i b` (line 1344). -/
def tsInnerCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      ((2 * ((n + 1 : ℕ) : ℝ) - 5 / 2) * (2 * ((n + 1 : ℕ) : ℝ) - 3 / 2)) /
        (4 * ((n + 1 : ℕ) : ℝ)) * tsInnerCoeff n

@[simp]
theorem tsInnerCoeff_zero : tsInnerCoeff 0 = 1 := by
  rw [tsInnerCoeff]

theorem tsInnerCoeff_succ (n : ℕ) :
    tsInnerCoeff (n + 1) =
      ((2 * ((n + 1 : ℕ) : ℝ) - 5 / 2) * (2 * ((n + 1 : ℕ) : ℝ) - 3 / 2)) /
        (4 * ((n + 1 : ℕ) : ℝ)) * tsInnerCoeff n := by
  rw [tsInnerCoeff]

/-- Ascending Pochhammer closed form for `c_n` (`n ≥ 1`, line 1347):
`c_n = -(3/4)_{n-1} (5/4)_{n-1} / (16 (2)_{n-1})`. -/
theorem tsInnerCoeff_eq_ascPochhammer {n : ℕ} (hn : 1 ≤ n) :
    tsInnerCoeff n =
      -((ascPochhammer ℝ (n - 1)).eval (3 / 4) * (ascPochhammer ℝ (n - 1)).eval (5 / 4)) /
        (16 * (ascPochhammer ℝ (n - 1)).eval 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [tsInnerCoeff_succ, tsInnerCoeff_zero, Nat.sub_self, ascPochhammer_zero, eval_one]
    norm_num
  | succ k hk ih =>
    rw [tsInnerCoeff_succ, ih]
    simp only [Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [ascPochhammer_succ_eval]
    have hm2 : (2 : ℝ) + (m : ℝ) ≠ 0 := by positivity
    have hpoch2 : (ascPochhammer ℝ m).eval 2 ≠ 0 :=
      (ascPochhammer_pos m 2 (by norm_num)).ne'
    push_cast
    field_simp [hm2, hpoch2]
    ring

/-- Inner-region coefficient ratio limit `lim_{n → ∞} c_n / Γ(n - 1) = -1 / (4 √2 π)`
(line 1356–1357). -/
theorem tendsto_tsInnerCoeff_div_gamma :
    Tendsto (fun n : ℕ ↦ tsInnerCoeff n / Real.Gamma (n - 1))
      atTop (𝓝 (-1 / (4 * Real.sqrt 2 * Real.pi))) := by
  have hpoch := Real.tendsto_ascPochhammer_mul_div_two_mul_Gamma
    (a := 3 / 4) (b := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hscaled := (hpoch.const_mul (-(1 / 16 : ℝ))).comp (tendsto_sub_atTop_nat 1)
  have hlim : -(1 / 16 : ℝ) * (Real.Gamma (3 / 4) * Real.Gamma (5 / 4))⁻¹ =
      -1 / (4 * Real.sqrt 2 * Real.pi) := by
    rw [Real.gamma_three_quarters_mul_five_quarters]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Real.pi_ne_zero]
    norm_num
  rw [hlim] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [tsInnerCoeff_eq_ascPochhammer hn, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Complex Stokes multiplier `Λ_1 = i b (c - i b)^{1/2} / (√2 π (c + i b)^{1/2})`
associated with the singularity `X = -c + i b` (line 1357). -/
def tsStokesMultiplier₁ (b c : ℝ) : ℂ :=
  (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) /
    (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))

/-- Complex Stokes multiplier `Λ_2 = -i b (c + i b)^{1/2} / (√2 π (c - i b)^{1/2})`
associated with the singularity `X = -c - i b` (line 1360). -/
def tsStokesMultiplier₂ (b c : ℝ) : ℂ :=
  (-Complex.I * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) /
    (Real.sqrt 2 * Real.pi * ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))

/-- Complex conjugation symmetry `Λ_2 = \bar{Λ}_1` (line 1361). -/
theorem starRingEnd_tsStokesMultiplier₁ (b c : ℝ) :
    starRingEnd ℂ (tsStokesMultiplier₁ b c) = tsStokesMultiplier₂ b c := by
  by_cases hb : b = 0
  · subst hb
    simp [tsStokesMultiplier₁, tsStokesMultiplier₂]
  · obtain ⟨hcp1, hcp2⟩ := cpow_half_conj_sub_add (c := c) hb
    simp only [tsStokesMultiplier₁, tsStokesMultiplier₂, map_div₀, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hcp1, hcp2]

/-- Van Dyke inner-outer matching formula for `Λ_1` near `X = -c + i b` (lines 1356–1357). -/
theorem tsStokesMultiplier₁_eq_matched {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    -(Real.sqrt 2 * (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 4 : ℂ) /
        (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)) *
      (2 * Real.sqrt 2 * (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ (3 / 4 : ℂ)) *
      (-1 / (4 * Real.sqrt 2 * Real.pi) : ℂ) = tsStokesMultiplier₁ b c := by
  have hib : Complex.I * (b : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
  have hcm : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hcp : (c : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hib_pow : (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) * (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.I * (b : ℂ) := by
    rw [← Complex.cpow_add _ _ hib]
    norm_num
  have hcm_pow : ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 4 : ℂ) *
      ((c : ℂ) - Complex.I * (b : ℂ)) ^ (3 / 4 : ℂ) =
      ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hcm, ← Complex.cpow_add _ _ hcm]
    norm_num
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt_bc_ne : (Real.sqrt (b ^ 2 + c ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcp_half_ne : ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hcp)
  calc
    -(Real.sqrt 2 * (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 4 : ℂ) /
        (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)) *
      (2 * Real.sqrt 2 * (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ (3 / 4 : ℂ)) *
      (-1 / (4 * Real.sqrt 2 * Real.pi) : ℂ)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * 2 *
          ((Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) * (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) *
          (((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 4 : ℂ) *
            ((c : ℂ) - Complex.I * (b : ℂ)) ^ (3 / 4 : ℂ)) /
          (4 * (Real.sqrt 2 : ℂ) * (Real.pi : ℂ) * (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)) := by
        ring
    _ = 4 * (Complex.I * (b : ℂ)) *
          (((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
            ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) /
          (4 * (Real.sqrt 2 : ℂ) * (Real.pi : ℂ) *
            (((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
              ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))) := by
        rw [hsqrt2, hib_pow, hcm_pow, cpow_sub_mul_cpow_add hc]
        ring
    _ = tsStokesMultiplier₁ b c := by
        have hcm_half_ne : ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl hcm)
        simp only [tsStokesMultiplier₁]
        field_simp [hsqrt2_ne, hpi_ne, hcp_half_ne, hcm_half_ne]

/-! ### Section 5.4: Boundary layer near `X = 0` and oscillatory asymptotic -/

/-- Leading singulant value `χ_0 = χ_1(0)` at the origin `X = 0` (lines 1378–1379). -/
def tsSingulant₀ (b c : ℝ) : ℂ :=
  (2 * Complex.I * (b : ℂ) ^ 3 - (b : ℂ) ^ 2 * (c : ℂ) + (c : ℂ) ^ 3) / (2 * (c : ℂ) ^ 2) +
    ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) *
      Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))

/-- Evaluation `χ_1(0) = χ_0` for `b ≠ 0, c ≠ 0` (line 1378). -/
theorem tsSingulant₁_zero_eq {b c : ℝ} (hb : b ≠ 0) (_hc : c ≠ 0) :
    tsSingulant₁ b c 0 = tsSingulant₀ b c := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hden := b_sq_add_I_mul_ne_zero (c := c) hb
  have harg : ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + 0)) /
      ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ)) =
      1 - Complex.I * (c : ℂ) / (b : ℂ) := by
    have hfac : (b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ) =
        ((b : ℂ) + Complex.I * (c : ℂ)) * (b : ℂ) := by ring
    have hden2 : (b : ℂ) + Complex.I * (c : ℂ) ≠ 0 :=
      left_ne_zero_of_mul (hfac ▸ hden)
    have hnum : (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + 0) =
        ((b : ℂ) + Complex.I * (c : ℂ)) * ((b : ℂ) - Complex.I * (c : ℂ)) := by
      calc
        (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + 0)
          = (b : ℂ) ^ 2 - Complex.I ^ 2 * (c : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = ((b : ℂ) + Complex.I * (c : ℂ)) * ((b : ℂ) - Complex.I * (c : ℂ)) := by ring
    rw [hfac, hnum, mul_div_mul_left _ _ hden2]
    field_simp [hb']
  simp only [tsSingulant₁, tsSingulant₀, harg]
  congr 1
  ring

/-- Particular boundary-layer ODE `(ξ H')' + ξ H' = 1` solved by `H(ξ) = log ξ` for `ξ > 0`
(lines 1406–1408). -/
theorem tsBoundaryLayerParticular_ode {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun x : ℝ ↦ x * deriv Real.log x) ξ + ξ * deriv Real.log ξ = 1 := by
  have hd1 : deriv Real.log ξ = ξ⁻¹ := (Real.hasDerivAt_log hξ.ne').deriv
  have hev : (fun x : ℝ ↦ x * deriv Real.log x) =ᶠ[𝓝 ξ] (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hξ] with x (hx : 0 < x)
    rw [(Real.hasDerivAt_log hx.ne').deriv]
    exact mul_inv_cancel₀ hx.ne'
  have hd2 : deriv (fun x : ℝ ↦ x * deriv Real.log x) ξ = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [hd2, hd1, zero_add, mul_inv_cancel₀ hξ.ne']

/-- Strict lower bound `c / 2 < (tsSingulant₀ b c).re` for all `b ≠ 0` and `0 < c`. -/
theorem tsSingulant₀_re_gt_half {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    c / 2 < (tsSingulant₀ b c).re := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  set t : ℝ := c ^ 2 / b ^ 2
  have ht_pos : 0 < t := div_pos hc2 hb2
  have h1t_pos : 0 < 1 + t := by linarith
  have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlog_gt : t / (1 + t) < Real.log (1 + t) := by
    have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr hlog_pos.ne')
    rw [Real.exp_neg, Real.exp_log h1t_pos] at hexp
    have hinv : (1 + t)⁻¹ = 1 / (1 + t) := (one_div (1 + t)).symm
    rw [hinv] at hexp
    have hsub : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp [h1t_pos.ne']; ring
    linarith
  have hnorm : ‖(1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)‖ = Real.sqrt (1 + t) := by
    have hz : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
        ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.norm_def, Complex.normSq_add_mul_I]
    congr 1
    dsimp only [t]
    ring
  have hlog_re : (Complex.log ((1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ))).re =
      (1 / 2 : ℝ) * Real.log (1 + t) := by
    rw [Complex.log_re, hnorm, Real.log_sqrt h1t_pos.le]
    ring
  have hre_eq : (tsSingulant₀ b c).re =
      c / 2 + (b ^ 2 / (2 * c)) * (((1 + t) / t) * Real.log (1 + t) - 1) := by
    have h1 : (2 * Complex.I * (b : ℂ) ^ 3 - (b : ℂ) ^ 2 * (c : ℂ) + (c : ℂ) ^ 3) /
        (2 * (c : ℂ) ^ 2) =
        (((-b ^ 2 * c + c ^ 3) / (2 * c ^ 2) : ℝ) : ℂ) +
          ((b ^ 3 / c ^ 2 : ℝ) : ℂ) * Complex.I := by
      have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast
      field_simp [hc_c]
      ring
    have h2 : ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) =
        ((b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [tsSingulant₀, h1, h2, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.re_ofReal_mul, hlog_re]
    dsimp only [t]
    field_simp [hb, hc.ne']
    ring
  rw [hre_eq]
  have hmul_gt : 1 < ((1 + t) / t) * Real.log (1 + t) := by
    have hm := mul_lt_mul_of_pos_left hlog_gt (div_pos h1t_pos ht_pos)
    have h1 : ((1 + t) / t) * (t / (1 + t)) = 1 := by field_simp [ht_pos.ne', h1t_pos.ne']
    linarith
  have hpos_term : 0 < (b ^ 2 / (2 * c)) * (((1 + t) / t) * Real.log (1 + t) - 1) :=
    mul_pos (div_pos hb2 (by positivity)) (by linarith)
  linarith

/-- Strict positivity `0 < (tsSingulant₀ b c).re` for `b ≠ 0, 0 < c`. -/
theorem tsSingulant₀_re_pos {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    0 < (tsSingulant₀ b c).re :=
  lt_trans (half_pos hc) (tsSingulant₀_re_gt_half hb hc)

/-- Non-vanishing `tsSingulant₀ b c ≠ 0` for `b ≠ 0, 0 < c`. -/
theorem tsSingulant₀_ne_zero {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    tsSingulant₀ b c ≠ 0 := by
  intro h0
  have hre := tsSingulant₀_re_pos hb hc
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private lemma inv_tsSingulant₀_mem_slitPlane {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    (tsSingulant₀ b c)⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.inv_re]
  exact div_pos (tsSingulant₀_re_pos hb hc) (Complex.normSq_pos.mpr (tsSingulant₀_ne_zero hb hc))

private lemma div_tsSingulant₀_mem_slitPlane {b c ξ : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hξ : 0 < ξ) :
    (ξ : ℂ) / tsSingulant₀ b c ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos hξ
    (div_pos (tsSingulant₀_re_pos hb hc) (Complex.normSq_pos.mpr (tsSingulant₀_ne_zero hb hc)))

/-- Homogeneous complex boundary-layer solution `G(ξ) = α_1 + α_2 Ei(-ξ / χ_0)` for `ξ > 0`
(line 1419). -/
def tsBoundaryLayerHomogeneous (α₁ α₂ : ℂ) (b c : ℝ) (ξ : ℝ) : ℂ :=
  α₁ + α₂ * complexExpIntegral (-((ξ : ℂ) / tsSingulant₀ b c))

/-- Derivative `(d/dξ) tsBoundaryLayerHomogeneous = (α_2 / ξ) exp(-ξ / χ_0)` for `ξ > 0`. -/
theorem hasDerivAt_tsBoundaryLayerHomogeneous (α₁ α₂ : ℂ) {b c ξ : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hξ : 0 < ξ) :
    HasDerivAt (tsBoundaryLayerHomogeneous α₁ α₂ b c)
      ((α₂ / (ξ : ℂ)) * Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c))) ξ := by
  have hslit : -(-((ξ : ℂ) / tsSingulant₀ b c)) ∈ Complex.slitPlane := by
    rw [neg_neg]
    exact div_tsSingulant₀_mem_slitPlane hb hc hξ
  have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) / tsSingulant₀ b c))
      (-(1 / tsSingulant₀ b c)) ξ := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := ξ)).div_const (tsSingulant₀ b c)
    exact h1.neg.congr_deriv (by simp [Complex.ofRealCLM_apply])
  have hei := (hasDerivAt_complexExpIntegral hslit).scomp ξ hlin
  have htot := (hasDerivAt_const ξ α₁).add (hei.const_mul α₂)
  refine htot.congr_deriv ?_
  have hξ_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb hc
  simp only [smul_eq_mul]
  field_simp [hξ_ne, hχ_ne]
  ring

/-- Homogeneous boundary-layer ODE `χ_0 (ξ G')' + ξ G' = 0` satisfied by
`tsBoundaryLayerHomogeneous` for `ξ > 0` (line 1417). -/
theorem tsBoundaryLayerHomogeneous_ode (α₁ α₂ : ℂ) {b c ξ : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hξ : 0 < ξ) :
    tsSingulant₀ b c *
        deriv (fun x : ℝ ↦ (x : ℂ) * deriv (tsBoundaryLayerHomogeneous α₁ α₂ b c) x) ξ +
      (ξ : ℂ) * deriv (tsBoundaryLayerHomogeneous α₁ α₂ b c) ξ = 0 := by
  have hd1 := (hasDerivAt_tsBoundaryLayerHomogeneous α₁ α₂ hb hc hξ).deriv
  have hev : (fun x : ℝ ↦ (x : ℂ) * deriv (tsBoundaryLayerHomogeneous α₁ α₂ b c) x) =ᶠ[𝓝 ξ]
      fun x : ℝ ↦ α₂ * Complex.exp (-((x : ℂ) / tsSingulant₀ b c)) := by
    filter_upwards [Ioi_mem_nhds hξ] with x (hx : 0 < x)
    rw [(hasDerivAt_tsBoundaryLayerHomogeneous α₁ α₂ hb hc hx).deriv]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp [hx_ne]
  have hd_exp : HasDerivAt (fun x : ℝ ↦ α₂ * Complex.exp (-((x : ℂ) / tsSingulant₀ b c)))
      (-(α₂ / tsSingulant₀ b c) * Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c))) ξ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) / tsSingulant₀ b c))
        (-(1 / tsSingulant₀ b c)) ξ := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := ξ)).div_const (tsSingulant₀ b c)
      exact h1.neg.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have he := ((Complex.hasDerivAt_exp _).scomp ξ hlin).const_mul α₂
    refine he.congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  rw [hev.deriv_eq, hd_exp.deriv, hd1]
  have hξ_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb hc
  field_simp [hξ_ne, hχ_ne]
  ring

/-- Small-argument logarithmic asymptotic `G(ξ) - α_2 log ξ → L` as `ξ → 0⁺` for
`tsBoundaryLayerHomogeneous` (lines 1424–1427). -/
theorem exists_tendsto_tsBoundaryLayerHomogeneous_sub_log (α₁ α₂ : ℂ) {b c : ℝ}
    (hb : b ≠ 0) (hc : 0 < c) :
    ∃ L : ℂ,
      Tendsto (fun ξ : ℝ ↦ tsBoundaryLayerHomogeneous α₁ α₂ b c ξ - α₂ * (Real.log ξ : ℂ))
        (𝓝[>] 0) (𝓝 L) := by
  have hslit : -(-(tsSingulant₀ b c)⁻¹) ∈ Complex.slitPlane := by
    rw [neg_neg]; exact inv_tsSingulant₀_mem_slitPlane hb hc
  obtain ⟨L₀, hL₀⟩ := exists_tendsto_complexExpIntegral_sub_log hslit
  refine ⟨α₁ + α₂ * L₀, ?_⟩
  have hcomb := (tendsto_const_nhds (x := α₁)).add (hL₀.const_mul α₂)
  refine hcomb.congr fun ξ ↦ ?_
  simp only [tsBoundaryLayerHomogeneous]
  have harg : -((ξ : ℂ) / tsSingulant₀ b c) = (ξ : ℂ) * (-(tsSingulant₀ b c)⁻¹) := by ring
  rw [harg]
  ring

/-- Large-argument Stokes asymptotic of `tsBoundaryLayerHomogeneous` as `ξ → +∞` (lines 1429–1435):
`(G(ξ) - α_1) / (e^{-ξ / χ_0} / ξ) → -α_2 χ_0`. -/
theorem tendsto_tsBoundaryLayerHomogeneous_atTop (α₁ α₂ : ℂ) {b c : ℝ}
    (hb : b ≠ 0) (hc : 0 < c) :
    Tendsto
      (fun ξ : ℝ ↦
        (tsBoundaryLayerHomogeneous α₁ α₂ b c ξ - α₁) /
          (Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c)) / (ξ : ℂ)))
      atTop (𝓝 (-α₂ * tsSingulant₀ b c)) := by
  have hslit : -(-(tsSingulant₀ b c)⁻¹) ∈ Complex.slitPlane := by
    rw [neg_neg]; exact inv_tsSingulant₀_mem_slitPlane hb hc
  have hlim := (tendsto_complexExpIntegral_div hslit).const_mul (-α₂ * tsSingulant₀ b c)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  have hξ_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb hc
  have hexp_ne : Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c)) ≠ 0 := Complex.exp_ne_zero _
  have harg : (ξ : ℂ) * (-(tsSingulant₀ b c)⁻¹) = -((ξ : ℂ) / tsSingulant₀ b c) := by ring
  simp only [tsBoundaryLayerHomogeneous, add_sub_cancel_left]
  rw [harg]
  field_simp [hξ_ne, hχ_ne, hexp_ne]

/-- Oscillatory leading late-term asymptotic approximation for `ω_n` (`\eqref{ex5:ans}`,
lines 1441–1445):
`(i b / (√2 π (c + i b))) (Γ(n) / χ_0^n) - (i b / (√2 π (c - i b))) (Γ(n) / \bar{χ}_0^n)`. -/
def tsOscillatoryAsymptoticTerm (b c : ℝ) (n : ℕ) : ℂ :=
  (Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) *
      ((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ n) -
    (Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) - Complex.I * (b : ℂ)))) *
      ((Real.Gamma n : ℂ) / starRingEnd ℂ (tsSingulant₀ b c) ^ n)

/-- Reality of the oscillatory late-term asymptotic approximation: it is the sum of two complex
conjugate terms, so its imaginary part vanishes identically. -/
theorem tsOscillatoryAsymptoticTerm_im (b c : ℝ) (n : ℕ) :
    (tsOscillatoryAsymptoticTerm b c n).im = 0 := by
  set z : ℂ :=
    (Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) *
      ((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ n)
  have hconj : starRingEnd ℂ z =
      -((Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) - Complex.I * (b : ℂ)))) *
        ((Real.Gamma n : ℂ) / starRingEnd ℂ (tsSingulant₀ b c) ^ n)) := by
    simp only [z, map_mul, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal, map_add,
      sub_eq_add_neg]
    ring
  have heq : tsOscillatoryAsymptoticTerm b c n = z + starRingEnd ℂ z := by
    rw [hconj]
    simp only [tsOscillatoryAsymptoticTerm, z]
    ring
  rw [heq]
  simp

/-- Van Dyke boundary-layer matching relation
`α_2 = -Λ_1 / √(b^2 + c^2) = -i b / (√2 π (c + i b))` for `c > 0` (lines 1437–1438). -/
theorem tsStokesMatching_alpha₂ {b c : ℝ} (hc : 0 < c) :
    -tsStokesMultiplier₁ b c / (Real.sqrt (b ^ 2 + c ^ 2) : ℂ) =
      -(Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) := by
  have hcp : (c : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hcp_sq : ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
      ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) =
      (c : ℂ) + Complex.I * (b : ℂ) := by
    rw [← Complex.cpow_add _ _ hcp]
    norm_num
  have hsqrt_bc_ne : (Real.sqrt (b ^ 2 + c ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcp_half_ne : ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hcp)
  calc
    -tsStokesMultiplier₁ b c / (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)
      = -(Complex.I * (b : ℂ) * (((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
          ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ))) /
          (Real.sqrt 2 * Real.pi * (((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ) *
            ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) *
            (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)) := by
        simp only [tsStokesMultiplier₁]
        field_simp [hsqrt_bc_ne, hsqrt2_ne, hpi_ne, hcp_half_ne]
    _ = -(Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) := by
        rw [cpow_sub_mul_cpow_add hc, hcp_sq]
        field_simp [hsqrt_bc_ne, hsqrt2_ne, hpi_ne, hcp]

/-- Derivation of `α_2 = -Λ_1 / √(b^2 + c^2) = -i b / (√2 π (c + i b))` from the `ξ → +∞` Van Dyke
matching limit between `(tsBoundaryLayerHomogeneous α₁ α₂ b c ξ - α₁) * (Γ(n) / χ_0^n)` and the
inner limit of the outer solution `(Λ_1 / (ξ √(b^2 + c^2))) (Γ(n) / χ_0^{n-1}) e^{-ξ / χ_0}`
(lines 1393–1394 and 1429–1439). -/
theorem tsStokesMatching_alpha₂_from_limit {α₁ α₂ : ℂ} {b c : ℝ} {n : ℕ}
    (hb : b ≠ 0) (hc : 0 < c) (hn : 1 ≤ n)
    (hmatch : Tendsto
      (fun ξ : ℝ ↦
        ((tsBoundaryLayerHomogeneous α₁ α₂ b c ξ - α₁) *
            ((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ n)) /
          (((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ (n - 1)) *
            Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c)) / (ξ : ℂ)))
      atTop (𝓝 (tsStokesMultiplier₁ b c / (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)))) :
    α₂ = -(Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) := by
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb hc
  have hgam_ne : (Real.Gamma n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).ne'
  have hpow : tsSingulant₀ b c ^ n = tsSingulant₀ b c ^ (n - 1) * tsSingulant₀ b c := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hlim_bl := (tendsto_tsBoundaryLayerHomogeneous_atTop α₁ α₂ hb hc).div_const
    (tsSingulant₀ b c)
  have hcongr : Tendsto
      (fun ξ : ℝ ↦
        ((tsBoundaryLayerHomogeneous α₁ α₂ b c ξ - α₁) *
            ((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ n)) /
          (((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ (n - 1)) *
            Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c)) / (ξ : ℂ)))
      atTop (𝓝 ((-α₂ * tsSingulant₀ b c) / tsSingulant₀ b c)) := by
    refine hlim_bl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    have hξ_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    have hexp_ne : Complex.exp (-((ξ : ℂ) / tsSingulant₀ b c)) ≠ 0 := Complex.exp_ne_zero _
    have hp1_ne : tsSingulant₀ b c ^ (n - 1) ≠ 0 := pow_ne_zero _ hχ_ne
    rw [hpow]
    field_simp [hξ_ne, hχ_ne, hgam_ne, hexp_ne, hp1_ne]
  have heq := tendsto_nhds_unique hcongr hmatch
  rw [mul_div_cancel_right₀ (-α₂) hχ_ne] at heq
  have hα₂ : α₂ = -tsStokesMultiplier₁ b c / (Real.sqrt (b ^ 2 + c ^ 2) : ℂ) := by
    linear_combination -heq
  exact hα₂.trans (tsStokesMatching_alpha₂ hc)

/-- Equivalence between `tsOscillatoryAsymptoticTerm` and the matched boundary-layer amplitude
representation `-α_2 Γ(n) / χ_0^n - \bar{α}_2 Γ(n) / \bar{χ}_0^n` with
`α_2 = -Λ_1 / √(b^2 + c^2)` (lines 1427 and 1441–1445). -/
theorem tsOscillatoryAsymptoticTerm_eq_matched {b c : ℝ} (hc : 0 < c) (n : ℕ) :
    let α₂ : ℂ := -tsStokesMultiplier₁ b c / (Real.sqrt (b ^ 2 + c ^ 2) : ℂ)
    tsOscillatoryAsymptoticTerm b c n =
      -α₂ * ((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ n) -
        starRingEnd ℂ α₂ * ((Real.Gamma n : ℂ) / starRingEnd ℂ (tsSingulant₀ b c) ^ n) := by
  intro α₂
  have hα₂ : α₂ =
      -(Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) :=
    tsStokesMatching_alpha₂ hc
  have hα₂_conj : starRingEnd ℂ α₂ =
      Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) - Complex.I * (b : ℂ))) := by
    rw [hα₂]
    simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_add,
      sub_eq_add_neg]
    ring
  rw [hα₂_conj, hα₂]
  simp only [tsOscillatoryAsymptoticTerm]
  ring


/-! ### Unfolding helpers, fourth-quadrant singulant bounds, and `b ↦ -b` symmetry -/

theorem tsSingulant₁_def (b c : ℝ) (X : ℂ) :
    tsSingulant₁ b c X =
      (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) +
        ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) *
          Complex.log (((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) /
            ((b : ℂ) ^ 2 + Complex.I * (b : ℂ) * (c : ℂ))) := by
  rw [tsSingulant₁]

theorem tsSingulant₀_def (b c : ℝ) :
    tsSingulant₀ b c =
      (2 * Complex.I * (b : ℂ) ^ 3 - (b : ℂ) ^ 2 * (c : ℂ) + (c : ℂ) ^ 3) / (2 * (c : ℂ) ^ 2) +
        ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) *
          Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ)) := by
  rw [tsSingulant₀]

theorem tsStokesMultiplier₁_def (b c : ℝ) :
    tsStokesMultiplier₁ b c =
      (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) /
        (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)) := by
  rw [tsStokesMultiplier₁]

theorem tsOscillatoryAsymptoticTerm_def (b c : ℝ) (n : ℕ) :
    tsOscillatoryAsymptoticTerm b c n =
      (Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) *
          ((Real.Gamma n : ℂ) / tsSingulant₀ b c ^ n) -
        (Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) - Complex.I * (b : ℂ)))) *
          ((Real.Gamma n : ℂ) / starRingEnd ℂ (tsSingulant₀ b c) ^ n) := by
  rw [tsOscillatoryAsymptoticTerm]

/-- Fourth-quadrant imaginary-part bounds for `tsSingulant₀ b c` when `0 < b` and `0 < c`:
`-(π / 2) (b^2 (b^2 + c^2) / c^3) < (tsSingulant₀ b c).im < 0`. -/
theorem tsSingulant₀_im_bounds {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    -(Real.pi / 2) * (b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3) < (tsSingulant₀ b c).im ∧
      (tsSingulant₀ b c).im < 0 := by
  set τ : ℝ := c / b
  have hτ_pos : 0 < τ := div_pos hc hb
  set z : ℂ := (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)
  have hz_eq : z = ((1 : ℝ) : ℂ) + (-τ : ℝ) * Complex.I := by
    dsimp only [z, τ]
    push_cast
    ring
  have hz_re : z.re = 1 := by simp [hz_eq]
  have hz_im : z.im = -τ := by simp [hz_eq]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hz_re; norm_num at hz_re
  have hz_norm : ‖z‖ = Real.sqrt (1 + τ ^ 2) := by
    rw [hz_eq, Complex.norm_def, Complex.normSq_add_mul_I]
    congr 1; ring
  have h1τ_gt : 1 < 1 + τ ^ 2 := by
    have : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsin_arg : Real.sin z.arg = -τ / Real.sqrt (1 + τ ^ 2) := by
    rw [Complex.sin_arg, hz_im, hz_norm]
  have hcos_arg : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hz_ne, hz_re, hz_norm]
    exact div_pos zero_lt_one hsqrt_pos
  have harg_neg : z.arg < 0 := by
    by_contra hge
    have h0 : 0 ≤ z.arg := le_of_not_gt hge
    have hsin_nonneg : 0 ≤ Real.sin z.arg :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (Complex.arg_le_pi z)
    have hsin_lt : Real.sin z.arg < 0 := by
      rw [hsin_arg]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hτ_pos) hsqrt_pos
    linarith
  have harg_gt : -(Real.pi / 2) < z.arg := by
    by_contra hle
    have hge : Real.pi / 2 ≤ -z.arg := by linarith
    have hlt_pi : -z.arg < Real.pi := by linarith [Complex.neg_pi_lt_arg z]
    have hcos_le : Real.cos (-z.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at hcos_le
    linarith
  have hsqrt_lt : Real.sqrt (1 + τ ^ 2) < 1 + τ ^ 2 := by
    have h1 : Real.sqrt 1 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_lt_sqrt zero_le_one h1τ_gt
    rw [Real.sqrt_one] at h1
    have hmul := mul_lt_mul_of_pos_right h1 hsqrt_pos
    rwa [one_mul, Real.mul_self_sqrt (by positivity)] at hmul
  have hsin_lt_neg_arg : τ / (1 + τ ^ 2) < -z.arg := by
    have h1 : τ / (1 + τ ^ 2) < τ / Real.sqrt (1 + τ ^ 2) :=
      div_lt_div_of_pos_left hτ_pos hsqrt_pos hsqrt_lt
    have h2 : τ / Real.sqrt (1 + τ ^ 2) = Real.sin (-z.arg) := by
      rw [Real.sin_neg, hsin_arg, neg_div, neg_neg]
    exact (h1.trans_eq h2).trans (Real.sin_lt (neg_pos.mpr harg_neg))
  have him_eq : (tsSingulant₀ b c).im =
      (b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3) * (τ / (1 + τ ^ 2) + z.arg) := by
    have h1 : (2 * Complex.I * (b : ℂ) ^ 3 - (b : ℂ) ^ 2 * (c : ℂ) + (c : ℂ) ^ 3) /
        (2 * (c : ℂ) ^ 2) =
        (((-b ^ 2 * c + c ^ 3) / (2 * c ^ 2) : ℝ) : ℂ) +
          ((b ^ 3 / c ^ 2 : ℝ) : ℂ) * Complex.I := by
      have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast; field_simp [hc_c]; ring
    have h2 : ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) =
        ((b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [tsSingulant₀, show (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) = z from rfl, h1, h2,
      Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, Complex.im_ofReal_mul, Complex.log_im]
    dsimp only [τ]
    field_simp [hb.ne', hc.ne']
  set L : ℝ := b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  rw [him_eq]
  refine ⟨?_, ?_⟩
  · have hgt : -(Real.pi / 2) < τ / (1 + τ ^ 2) + z.arg := by
      have : 0 < τ / (1 + τ ^ 2) := by positivity
      linarith
    exact (mul_lt_mul_of_pos_left hgt hL_pos).trans_eq' (mul_comm _ _)
  · exact mul_neg_of_pos_of_neg hL_pos (by linarith)

/-- Conjugation parity `tsSingulant₀ (-b) c = conj (tsSingulant₀ b c)` for `b ≠ 0`. -/
theorem tsSingulant₀_neg {b c : ℝ} (hb : b ≠ 0) :
    tsSingulant₀ (-b) c = starRingEnd ℂ (tsSingulant₀ b c) := by
  set z : ℂ := (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)
  have hz_re : z.re = 1 := by
    have hz_eq : z = ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    simp [hz_eq]
  have hz_arg : z.arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    linarith [hpi.1, hz_re]
  have hz_neg : (1 : ℂ) - Complex.I * (c : ℂ) / ((-b : ℝ) : ℂ) = starRingEnd ℂ z := by
    dsimp only [z]
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    simp only [Complex.ofReal_neg, map_sub, map_one, map_div₀, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    field_simp [hb_ne]
  rw [tsSingulant₀_def (-b) c, hz_neg, Complex.log_conj z hz_arg, tsSingulant₀_def b c]
  simp only [Complex.ofReal_neg, map_add, map_div₀, map_sub, map_mul, map_pow, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Even parity `tsOscillatoryAsymptoticTerm (-b) c n = tsOscillatoryAsymptoticTerm b c n`
for `b ≠ 0`. -/
theorem tsOscillatoryAsymptoticTerm_neg {b c : ℝ} (hb : b ≠ 0) (n : ℕ) :
    tsOscillatoryAsymptoticTerm (-b) c n = tsOscillatoryAsymptoticTerm b c n := by
  rw [tsOscillatoryAsymptoticTerm_def (-b) c n, tsSingulant₀_neg hb, RingHomCompTriple.comp_apply,
    RingHom.id_apply, tsOscillatoryAsymptoticTerm_def b c n]
  simp only [Complex.ofReal_neg]
  ring

end Papers.arxiv_2509_14763
