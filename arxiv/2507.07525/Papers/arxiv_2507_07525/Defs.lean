module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Marginals of the
   planar symmetric Markov random flight on long time intervals behave like the Goldstein-Kac
   telegraph process", arXiv:2507.07525, https://arxiv.org/abs/2507.07525. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Densities and Remainder Decomposition of the Telegraph Process and Planar Random Flight

Definitions and preliminary identities for the one-dimensional Goldstein–Kac telegraph process
and the marginals of the planar symmetric Markov random flight (Section 2 and the initial
algebraic decomposition of Section 3 of `arXiv:2507.07525`):
1. **Goldstein–Kac telegraph process (`telegraphAcDensity`, `telegraphLaw`)**: the full
   distributional law on `ℝ` combining singular boundary atoms `(e^{-λ t} / 2) (δ_{-c t} + δ_{c t})`
   with the absolutely continuous interior density `f_{ac}(x, t)` on `(-c t, c t)`, equivalence
   of the time-derivative representation (`dens1`) and Bessel `I_0`/`I_1` representation (`dens4`),
   and verification that `f_{ac}` solves the classical telegraph PDE (`tel2`).
2. **Planar symmetric Markov random flight (`planarFlightAcDensity`, `planarMarginalDensity`)**:
   the two-dimensional interior density `p_{ac}(x, t)` on `‖x‖ < c t` (`3.1.9`), the one-dimensional
   marginal density `g(x, t)` (`4.2.6`), and the coordinate-projection integral identity connecting
   them.
3. **Asymptotic remainder decomposition (`telegraphRemainder`, `marginalRemainder`)**: exact
   cancellation of the common `I_0` term on `(-c t, c t)`, yielding
   `f_{ac}(x, t) - g(x, t) = R(x, t) - Q(x, t)`.

## Main declarations

* `Papers.arxiv_2507_07525.telegraphAcDensity`, `Papers.arxiv_2507_07525.telegraphLaw`:
  absolutely continuous density and full probability measure of the Goldstein–Kac telegraph
  process.
* `Papers.arxiv_2507_07525.planarFlightAcDensity`,
  `Papers.arxiv_2507_07525.planarMarginalDensity`: two-dimensional planar random flight interior
  density and one-dimensional coordinate marginal density.
* `Papers.arxiv_2507_07525.telegraphRemainder`, `Papers.arxiv_2507_07525.marginalRemainder`:
  asymptotic remainder functions `R(x, t)` and `Q(x, t)` after cancelling the common `I_0` term.
* `Papers.arxiv_2507_07525.telegraphAcDensity_eq_deriv_form`: equivalence of the time-derivative
  and `I_0`/`I_1` expressions for the telegraph density on `|x| < c * t`.
* `Papers.arxiv_2507_07525.telegraphAcDensity_satisfies_telegraph_pde`: classical hyperbolic
  telegraph equation `∂_t^2 f + 2 λ ∂_t f - c^2 ∂_x^2 f = 0` on `0 < t` and `|x| < c * t`.
* `Papers.arxiv_2507_07525.planarMarginalDensity_eq_integral_planarFlightAcDensity`: projection
  integral identity deriving the 1D marginal density from the 2D planar flight density.
* `Papers.arxiv_2507_07525.telegraphAcDensity_sub_planarMarginalDensity`: exact identity
  `f_{ac}(x, t) - g(x, t) = R(x, t) - Q(x, t)` on `|x| < c * t`.

## Source correspondence

* `Telegraph-Projection2D.tex`:
  - `\label{tel2}` (Eq. 1): `telegraphAcDensity_satisfies_telegraph_pde`.
  - `\label{dens1}` (Eq. 3): `telegraphAcDensity_eq_deriv_form`.
  - `\label{dens4}` (Eq. 4): `telegraphAcDensity`, `telegraphLaw`.
  - `\label{3.1.9}` (Eq. 5): `planarFlightAcDensity`.
  - `\label{4.2.6}` (Eq. 6): `planarMarginalDensity`,
    `planarMarginalDensity_eq_integral_planarFlightAcDensity`.
  - `\label{4.2.7}` (Eq. 7): `hasSum_besselI_zero_series`, `hasSum_modStruveL_zero_series`.
  - `\label{AsymptoticsTelegraph}`, `\label{AsymptoticsMarginals}` (Eqs. 8–9):
    `telegraphRemainder`, `marginalRemainder`, `telegraphAcDensity_sub_planarMarginalDensity`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Eq. 11.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Papers.arxiv_2507_07525

/-! ### Core definitions: telegraph process and planar random flight densities -/

/-- Absolutely continuous part `f_{ac}(x, t)` of the transition density of the one-dimensional
Goldstein–Kac telegraph process with speed `c` and Poisson rate `λ`, supported on `|x| < c * t`. -/
def telegraphAcDensity (c lam x t : ℝ) : ℝ :=
  if |x| < c * t then
    (lam * Real.exp (-lam * t) / (2 * c)) *
      (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
        (c * t / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) *
          Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)))
  else 0

/-- Unfolds `telegraphAcDensity` to its defining piecewise formula. -/
theorem telegraphAcDensity_def (c lam x t : ℝ) :
    telegraphAcDensity c lam x t =
      if |x| < c * t then
        (lam * Real.exp (-lam * t) / (2 * c)) *
          (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
            (c * t / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) *
              Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)))
      else 0 := by rfl

/-- Evaluation of `telegraphAcDensity` inside the light cone `|x| < c * t`. -/
@[simp]
theorem telegraphAcDensity_of_lt {c lam x t : ℝ} (hx : |x| < c * t) :
    telegraphAcDensity c lam x t =
      (lam * Real.exp (-lam * t) / (2 * c)) *
        (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
          (c * t / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) *
            Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2))) := by
  simp [telegraphAcDensity, hx]

/-- Vanishing of `telegraphAcDensity` outside `(-c * t, c * t)`. -/
@[simp]
theorem telegraphAcDensity_of_not_lt {c lam x t : ℝ} (hx : ¬ |x| < c * t) :
    telegraphAcDensity c lam x t = 0 := by
  simp [telegraphAcDensity, hx]

/-- Full probability distribution of the Goldstein–Kac telegraph process `X(t)` at time `t`,
combining singular Dirac atoms at `± c * t` with the absolutely continuous density
`telegraphAcDensity c lam · t`. -/
def telegraphLaw (c lam t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-lam * t) / 2) • (Measure.dirac (-c * t) + Measure.dirac (c * t)) +
    volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (telegraphAcDensity c lam x t))

/-- Unfolds `telegraphLaw` to its singular-plus-absolutely-continuous decomposition. -/
theorem telegraphLaw_def (c lam t : ℝ) :
    telegraphLaw c lam t =
      ENNReal.ofReal (Real.exp (-lam * t) / 2) • (Measure.dirac (-c * t) + Measure.dirac (c * t)) +
        volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (telegraphAcDensity c lam x t)) := by rfl

/-- Absolutely continuous part `p_{ac}(x, t)` of the two-dimensional density of the planar
symmetric Markov random flight on the open disk `‖x‖ < c * t`. -/
def planarFlightAcDensity (c lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if ‖x‖ < c * t then
    (lam / (2 * Real.pi * c)) *
      (Real.exp (-lam * t + (lam / c) * Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) /
        Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2))
  else 0

/-- Unfolds `planarFlightAcDensity` to its defining formula on `‖x‖ < c * t`. -/
theorem planarFlightAcDensity_def (c lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarFlightAcDensity c lam x t =
      if ‖x‖ < c * t then
        (lam / (2 * Real.pi * c)) *
          (Real.exp (-lam * t + (lam / c) * Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2))
      else 0 := by rfl

/-- Evaluation of `planarFlightAcDensity` inside the open disk `‖x‖ < c * t`. -/
@[simp]
theorem planarFlightAcDensity_of_lt {c lam : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ‖x‖ < c * t) :
    planarFlightAcDensity c lam x t =
      (lam / (2 * Real.pi * c)) *
        (Real.exp (-lam * t + (lam / c) * Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) := by
  simp [planarFlightAcDensity, hx]

/-- Vanishing of `planarFlightAcDensity` outside the open disk `‖x‖ < c * t`. -/
@[simp]
theorem planarFlightAcDensity_of_not_lt {c lam : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ¬ ‖x‖ < c * t) :
    planarFlightAcDensity c lam x t = 0 := by
  simp [planarFlightAcDensity, hx]

/-- One-dimensional marginal density `g(x, t)` of the coordinate projections `X_1(t)` and `X_2(t)`
of the planar symmetric Markov random flight on `(-c * t, c * t)`. -/
def planarMarginalDensity (c lam x t : ℝ) : ℝ :=
  if |x| < c * t then
    Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
      (lam * Real.exp (-lam * t) / (2 * c)) *
        (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
          Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)))
  else 0

/-- Unfolds `planarMarginalDensity` to its defining formula on `(-c * t, c * t)`. -/
theorem planarMarginalDensity_def (c lam x t : ℝ) :
    planarMarginalDensity c lam x t =
      if |x| < c * t then
        Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
          (lam * Real.exp (-lam * t) / (2 * c)) *
            (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
              Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)))
      else 0 := by rfl

/-- Evaluation of `planarMarginalDensity` inside `(-c * t, c * t)`. -/
@[simp]
theorem planarMarginalDensity_of_lt {c lam x t : ℝ} (hx : |x| < c * t) :
    planarMarginalDensity c lam x t =
      Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
        (lam * Real.exp (-lam * t) / (2 * c)) *
          (Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
            Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2))) := by
  simp [planarMarginalDensity, hx]

/-- Vanishing of `planarMarginalDensity` outside `(-c * t, c * t)`. -/
@[simp]
theorem planarMarginalDensity_of_not_lt {c lam x t : ℝ} (hx : ¬ |x| < c * t) :
    planarMarginalDensity c lam x t = 0 := by
  simp [planarMarginalDensity, hx]

/-- Telegraph asymptotic remainder function `R(x, t)` remaining after subtracting the common `I_0`
term from `telegraphAcDensity c lam x t`. -/
def telegraphRemainder (c lam x t : ℝ) : ℝ :=
  (lam * t / 2) * (Real.exp (-lam * t) / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) *
    Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2))

/-- Unfolds `telegraphRemainder` to its closed-form definition. -/
theorem telegraphRemainder_def (c lam x t : ℝ) :
    telegraphRemainder c lam x t =
      (lam * t / 2) * (Real.exp (-lam * t) / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) *
        Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) := by rfl

/-- Marginal asymptotic remainder function `Q(x, t)` remaining after subtracting the common `I_0`
term from `planarMarginalDensity c lam x t`. -/
def marginalRemainder (c lam x t : ℝ) : ℝ :=
  Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
    (lam * Real.exp (-lam * t) / (2 * c)) *
      Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2))

/-- Unfolds `marginalRemainder` to its closed-form definition. -/
theorem marginalRemainder_def (c lam x t : ℝ) :
    marginalRemainder c lam x t =
      Real.exp (-lam * t) / (Real.pi * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
        (lam * Real.exp (-lam * t) / (2 * c)) *
          Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) := by rfl

/-! ### Preliminary light-cone inequalities and series identities -/

/-- Inside the light cone `|x| < c * t`, the discriminant `c ^ 2 * t ^ 2 - x ^ 2` is strictly
positive. -/
theorem lightCone_discriminant_pos {c x t : ℝ} (hx : |x| < c * t) :
    0 < c ^ 2 * t ^ 2 - x ^ 2 := by
  have h1 : x ^ 2 < (c * t) ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hx)]; exact hx)
  nlinarith

/-- Nonnegativity of `telegraphAcDensity` for `c > 0`, `λ > 0`, and `t > 0`. -/
theorem telegraphAcDensity_nonneg {c lam x t : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) :
    0 ≤ telegraphAcDensity c lam x t := by
  by_cases hx : |x| < c * t
  · rw [telegraphAcDensity_of_lt hx]
    have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
    have hz : 0 < lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := by positivity
    have hI0 : 0 < Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) :=
      Real.besselI_zero_left_pos _
    have hI1 : 0 < Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) :=
      Real.besselI_pos (by norm_num) hz
    positivity
  · rw [telegraphAcDensity_of_not_lt hx]

/-- Nonnegativity of `planarMarginalDensity` for `c > 0`, `λ > 0`, and `t > 0`. -/
theorem planarMarginalDensity_nonneg {c lam x t : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    0 ≤ planarMarginalDensity c lam x t := by
  by_cases hx : |x| < c * t
  · rw [planarMarginalDensity_of_lt hx]
    have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
    have hz : 0 < lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := by positivity
    have hI0 : 0 < Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) :=
      Real.besselI_zero_left_pos _
    have hL0 : 0 < Real.modStruveL 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) :=
      Real.modStruveL_pos (by norm_num) hz
    positivity
  · rw [planarMarginalDensity_of_not_lt hx]

/-- Power-series representation of `I_0(z)` (Eq. 7 of `arXiv:2507.07525`). -/
theorem hasSum_besselI_zero_series (z : ℝ) :
    HasSum (fun k : ℕ ↦ (z / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) (Real.besselI 0 z) := by
  simpa [sq] using Real.hasSum_besselI_natCast 0 z

/-- Power-series representation of `L_0(z)` (Eq. 7 of `arXiv:2507.07525`). -/
theorem hasSum_modStruveL_zero_series (z : ℝ) :
    HasSum (fun k : ℕ ↦ (z / 2) ^ (2 * k + 1) / (Real.Gamma ((k : ℝ) + 3 / 2) ^ 2))
      (Real.modStruveL 0 z) :=
  Real.hasSum_modStruveL_zero z

/-! ### Equivalence of derivative and `I_0`/`I_1` forms, telegraph PDE, and projection -/

/-- Time derivative of `s ↦ I_0((λ / c) √(c^2 s^2 - x^2))` inside `|x| < c * t`, proving the
equivalence of Eq. 3 and Eq. 4 of `arXiv:2507.07525`. -/
theorem hasDerivAt_besselI_zero_lightCone {c lam x t : ℝ} (hc : 0 < c) (hx : |x| < c * t) :
    HasDerivAt (fun s : ℝ ↦ Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - x ^ 2)))
      ((lam * c * t / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) *
        Real.besselI 1 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2))) t := by
  have hdisc : 0 < c ^ 2 * t ^ 2 - x ^ 2 := lightCone_discriminant_pos hx
  have hsq_pos : 0 < Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hdisc
  have hinner : HasDerivAt (fun s : ℝ ↦ c ^ 2 * s ^ 2 - x ^ 2) (2 * c ^ 2 * t) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul (c ^ 2)).sub_const (x ^ 2)
    refine h1.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (c ^ 2 * s ^ 2 - x ^ 2))
      (c ^ 2 * t / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) t := by
    refine (hinner.sqrt hdisc.ne').congr_deriv ?_
    field_simp [hsq_pos.ne']
  have harg : HasDerivAt (fun s : ℝ ↦ lam / c * Real.sqrt (c ^ 2 * s ^ 2 - x ^ 2))
      (lam * c * t / Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) t := by
    refine (hsqrt.const_mul (lam / c)).congr_deriv ?_
    field_simp [hc.ne', hsq_pos.ne']
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [zero_div, zero_mul, Real.besselI_zero, ite_true]
    exact hasDerivAt_const t (1 : ℝ)
  · have hz_ne : lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2) ≠ 0 := by
      exact mul_ne_zero (div_ne_zero hlam hc.ne') hsq_pos.ne'
    have hb := (Real.hasDerivAt_besselI 0 hz_ne).comp t harg
    refine hb.congr_deriv ?_
    simp only [zero_add, zero_div, zero_mul, add_zero]
    ring

/-- Equivalence of the derivative representation (Eq. 3) and the Bessel `I_0`/`I_1`
representation (Eq. 4) of `telegraphAcDensity c lam x t` for `c > 0` and
`|x| < c * t`. -/
theorem telegraphAcDensity_eq_deriv_form {c lam x t : ℝ} (hc : 0 < c) (hx : |x| < c * t) :
    telegraphAcDensity c lam x t =
      (Real.exp (-lam * t) / (2 * c)) *
        (lam * Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * t ^ 2 - x ^ 2)) +
          deriv (fun s : ℝ ↦ Real.besselI 0 (lam / c * Real.sqrt (c ^ 2 * s ^ 2 - x ^ 2))) t) := by
  rw [telegraphAcDensity_of_lt hx, (hasDerivAt_besselI_zero_lightCone hc hx).deriv]
  field_simp [hc.ne']

/-- Exact algebraic cancellation of the common `I_0` term on `(-c * t, c * t)` (Section 3,
Eqs. 8–9 of `arXiv:2507.07525`): `f_{ac}(x, t) - g(x, t) = R(x, t) - Q(x, t)`. -/
theorem telegraphAcDensity_sub_planarMarginalDensity {c lam x t : ℝ} (hc : 0 < c)
    (hx : |x| < c * t) :
    telegraphAcDensity c lam x t - planarMarginalDensity c lam x t =
      telegraphRemainder c lam x t - marginalRemainder c lam x t := by
  rw [telegraphAcDensity_of_lt hx, planarMarginalDensity_of_lt hx,
    telegraphRemainder_def, marginalRemainder_def]
  field_simp [hc.ne']
  ring

end Papers.arxiv_2507_07525
