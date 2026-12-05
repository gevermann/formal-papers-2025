module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.ODE.SecondOrder
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Autonomous Phase-Plane Analysis for the Moore–Nehari Problem

Phase-plane, energy-conservation, linear connection, and nonlinear time-map infrastructure for the
autonomous planar systems `u' = v`, `v' = -λ u - u ^ p` and `u' = v`, `v' = -λ u` underlying
`arXiv:2505.00431`.

## Main declarations

- **Autonomous energies & characteristic scales**: `nonlinearEnergy`,
  `linearEnergy`, `nonlinearCenter`,
  `homoclinicPeak`, and energy-conservation identities along solutions of
  `-u'' = λ u + u ^ p` and `-u'' = λ u`.
- **Linear time maps & hyperbolic/trigonometric flows**: `linearNegTime`,
  `linearNegAxisTime`, `linearPosOrbit`,
  `linearNegSymmOrbit`, `linearNegAxisLineSlope`,
  `linearNegSymmSlope`, and exact connection-time theorems (`(2.6)`, `(c.7)`,
  `(c.8)`).
- **Nonlinear time maps**: `nonlinearKernel`, `nonlinearHalfTime`,
  `nonlinearArcTime`, `nonlinearVelTime`,
  `nonlinearAngleTime`, monotonicity, continuity, and exact endpoint limits
  (`(2.5)`, `(2.10)`, `(2.11)`, `(ii.16)`). (Global shooting orbits `nonlinearOrbit` /
  `nonlinearOrbitByPeak` and symmetric shooting solutions live in
  `Papers.arxiv_2505_00431.PhasePlaneShooting`.)

## Source correspondence

- `LGMHZ_25.tex`:
  - Section 2.1 (`\label{sec2.1}`, eqs. `(2.3)`–`(2.8)`): `nonlinearEnergy`, `linearEnergy`,
    `homoclinicPeak`, `nonlinearHalfTime`, `nonlinearArcTime`, `linearNegTime`.
  - Section 2.2 (`\label{sec2.2}`, eqs. `(2.10)`–`(ii.16)`): `nonlinearAngleTime`,
    `linearPosOrbit`.
  - Section 3 (`\label{c.7}`–`\label{c.8}`): `linearNegAxisTime`, `linearNegAxisLineSlope`.
  - Section 4 (`\label{d.5}`–`\label{d.9}`): `nonlinearVelTime`, homoclinic-axis split `(d.9)`.
  - Section 5: `nonlinearAngleTime` rescaled representation.

## Formalization Notes

- In `LGMHZ_25.tex` eq. `(c.7)`, the text writes the linear energy level as
  `\mathscr{E}_{\mathscr{L}}(u, v) = v_-^2` (missing the factor `1/2`), whereas the integral
  formula immediately below (`-∫ du / √(v_-^2 - λ u^2)`) uses `v^2 - λ u^2 = v_-^2`, i.e.,
  `linearEnergy lam u v = v_-^2 / 2`. We use the genuine `linearEnergy` throughout.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Autonomous Energies, Equilibria, and Conservation Laws -/

/-- Total energy `v ^ 2 / 2 + lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1)` of the autonomous nonlinear
Moore–Nehari planar system `-u'' = lam * u + u ^ p`. -/
def nonlinearEnergy (p lam u v : ℝ) : ℝ :=
  v ^ 2 / 2 + lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1)

theorem nonlinearEnergy_def (p lam u v : ℝ) :
    nonlinearEnergy p lam u v = v ^ 2 / 2 + lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1) := rfl

@[simp, grind =]
theorem nonlinearEnergy_apply (p lam u v : ℝ) :
    nonlinearEnergy p lam u v = v ^ 2 / 2 + lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1) := rfl

/-- Total energy `v ^ 2 / 2 + lam * u ^ 2 / 2` of the autonomous linear planar system
`-u'' = lam * u`. -/
def linearEnergy (lam u v : ℝ) : ℝ :=
  v ^ 2 / 2 + lam * u ^ 2 / 2

theorem linearEnergy_def (lam u v : ℝ) :
    linearEnergy lam u v = v ^ 2 / 2 + lam * u ^ 2 / 2 := rfl

@[simp, grind =]
theorem linearEnergy_apply (lam u v : ℝ) :
    linearEnergy lam u v = v ^ 2 / 2 + lam * u ^ 2 / 2 := rfl

/-- Positive center equilibrium `ω = (-lam) ^ (1 / (p - 1))` of `-u'' = lam * u + u ^ p` when
`lam < 0` and `1 < p`. -/
def nonlinearCenter (p lam : ℝ) : ℝ :=
  (-lam) ^ (1 / (p - 1))

theorem nonlinearCenter_def (p lam : ℝ) :
    nonlinearCenter p lam = (-lam) ^ (1 / (p - 1)) := rfl

@[simp, grind =]
theorem nonlinearCenter_apply (p lam : ℝ) :
    nonlinearCenter p lam = (-lam) ^ (1 / (p - 1)) := rfl

/-- Homoclinic peak `u_ho = (-lam * (p + 1) / 2) ^ (1 / (p - 1))`, where the zero-energy
homoclinic orbit of `(0, 0)` crosses the positive `u`-axis for `lam < 0` and `1 < p`. -/
def homoclinicPeak (p lam : ℝ) : ℝ :=
  (-lam * (p + 1) / 2) ^ (1 / (p - 1))

theorem homoclinicPeak_def (p lam : ℝ) :
    homoclinicPeak p lam = (-lam * (p + 1) / 2) ^ (1 / (p - 1)) := rfl

@[simp, grind =]
theorem homoclinicPeak_apply (p lam : ℝ) :
    homoclinicPeak p lam = (-lam * (p + 1) / 2) ^ (1 / (p - 1)) := rfl

theorem nonlinearCenter_pos {p lam : ℝ} (hlam : lam < 0) : 0 < nonlinearCenter p lam := by
  rw [nonlinearCenter_apply]
  exact Real.rpow_pos_of_pos (neg_pos.mpr hlam) _

theorem homoclinicPeak_pos {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    0 < homoclinicPeak p lam := by
  rw [homoclinicPeak_apply]
  have hbase : 0 < -lam * (p + 1) / 2 := by nlinarith
  exact Real.rpow_pos_of_pos hbase _

theorem nonlinearCenter_rpow_sub_one {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    nonlinearCenter p lam ^ (p - 1) = -lam := by
  rw [nonlinearCenter_apply, ← Real.rpow_mul (neg_pos.mpr hlam).le,
    one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one]

theorem homoclinicPeak_rpow_sub_one {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    homoclinicPeak p lam ^ (p - 1) = -lam * (p + 1) / 2 := by
  rw [homoclinicPeak_apply, ← Real.rpow_mul (by nlinarith : 0 ≤ -lam * (p + 1) / 2),
    one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one]

theorem nonlinearEnergy_homoclinicPeak_zero {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    nonlinearEnergy p lam (homoclinicPeak p lam) 0 = 0 := by
  have hu : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hp1 : p + 1 ≠ 0 := by linarith
  have hpow : homoclinicPeak p lam ^ (p + 1) =
      homoclinicPeak p lam ^ 2 * homoclinicPeak p lam ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hu, Real.rpow_two]
  rw [nonlinearEnergy_apply, hpow, homoclinicPeak_rpow_sub_one hp hlam]
  field_simp [hp1]
  ring

theorem nonlinearCenter_lt_homoclinicPeak {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    nonlinearCenter p lam < homoclinicPeak p lam := by
  rw [nonlinearCenter_apply, homoclinicPeak_apply]
  refine Real.rpow_lt_rpow (neg_pos.mpr hlam).le ?_ (div_pos one_pos (sub_pos.mpr hp))
  nlinarith

private lemma is_const_on_Icc_of_hasDerivAt_zero {E : ℝ → ℝ} {a b : ℝ}
    (hE_cont : ContinuousOn E (Icc a b)) (hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) : E t₁ = E t₂ := by
  have hle_eq : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → E x = E y := by
    intro x y hx hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hlt
        (hE_cont.mono (Icc_subset_Icc hx.1 hy.2))
        (fun t ⟨ht1, ht2⟩ ↦ hE_deriv t ⟨lt_of_le_of_lt hx.1 ht1, lt_of_lt_of_le ht2 hy.2⟩)
      have hsub : E y - E x = 0 := by
        simpa using (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ.symm
      linarith
  rcases le_total t₁ t₂ with hle | hle
  · exact hle_eq ht₁ ht₂ hle
  · exact (hle_eq ht₂ ht₁ hle).symm

theorem nonlinearEnergy_eq_const_of_ode {p lam : ℝ} (hp : 1 < p) {a b : ℝ} {u v : ℝ → ℝ}
    (huv : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t ∧ HasDerivAt v (-lam * u t - u t ^ p) t)
    (hcont_u : ContinuousOn u (Icc a b)) (hcont_v : ContinuousOn v (Icc a b)) :
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      nonlinearEnergy p lam (u t₁) (v t₁) = nonlinearEnergy p lam (u t₂) (v t₂) := by
  let E : ℝ → ℝ := fun t ↦ nonlinearEnergy p lam (u t) (v t)
  have hp1 : p + 1 ≠ 0 := by linarith
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hrpow : ContinuousOn (fun t ↦ u t ^ (p + 1)) (Icc a b) :=
      hcont_u.rpow_const fun t _ ↦ Or.inr (by linarith)
    have h1 : ContinuousOn (fun t ↦ v t ^ 2 / 2) (Icc a b) := (hcont_v.pow 2).div_const 2
    have h2 : ContinuousOn (fun t ↦ lam * u t ^ 2 / 2) (Icc a b) :=
      (continuousOn_const.mul (hcont_u.pow 2)).div_const 2
    have h3 : ContinuousOn (fun t ↦ u t ^ (p + 1) / (p + 1)) (Icc a b) := hrpow.div_const (p + 1)
    exact h1.add h2 |>.add h3
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := fun t ht ↦ by
    obtain ⟨hdu, hdv⟩ := huv t ht
    have hrpow : HasDerivAt (fun s ↦ u s ^ (p + 1)) ((p + 1) * u t ^ p * v t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) ((p + 1) * u t ^ ((p + 1) - 1)) (u t) :=
        Real.hasDerivAt_rpow_const (Or.inr (by linarith))
      rw [show (p + 1) - 1 = p by ring] at h1
      exact h1.comp t hdu
    have hv2 : HasDerivAt (fun s ↦ v s ^ 2 / 2) (v t * (-lam * u t - u t ^ p)) t := by
      convert ((hdv.pow 2).div_const 2) using 1
      ring
    have hu2 : HasDerivAt (fun s ↦ lam * u s ^ 2 / 2) (lam * u t * v t) t := by
      convert (((hdu.pow 2).const_mul lam).div_const 2) using 1
      ring
    have hup : HasDerivAt (fun s ↦ u s ^ (p + 1) / (p + 1)) (u t ^ p * v t) t := by
      convert (hrpow.div_const (p + 1)) using 1
      field_simp [hp1]
    exact ((hv2.add hu2).add hup).congr_deriv (by ring)
  exact fun t₁ ht₁ t₂ ht₂ ↦ is_const_on_Icc_of_hasDerivAt_zero hE_cont hE_deriv ht₁ ht₂

theorem linearEnergy_eq_const_of_ode {lam a b : ℝ} {u v : ℝ → ℝ}
    (huv : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t ∧ HasDerivAt v (-lam * u t) t)
    (hcont_u : ContinuousOn u (Icc a b)) (hcont_v : ContinuousOn v (Icc a b)) :
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      linearEnergy lam (u t₁) (v t₁) = linearEnergy lam (u t₂) (v t₂) := by
  let E : ℝ → ℝ := fun t ↦ linearEnergy lam (u t) (v t)
  have hE_cont : ContinuousOn E (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ v t ^ 2 / 2) (Icc a b) := (hcont_v.pow 2).div_const 2
    have h2 : ContinuousOn (fun t ↦ lam * u t ^ 2 / 2) (Icc a b) :=
      (continuousOn_const.mul (hcont_u.pow 2)).div_const 2
    exact h1.add h2
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := fun t ht ↦ by
    obtain ⟨hdu, hdv⟩ := huv t ht
    have hv2 : HasDerivAt (fun s ↦ v s ^ 2 / 2) (v t * (-lam * u t)) t := by
      convert ((hdv.pow 2).div_const 2) using 1
      ring
    have hu2 : HasDerivAt (fun s ↦ lam * u s ^ 2 / 2) (lam * u t * v t) t := by
      convert (((hdu.pow 2).const_mul lam).div_const 2) using 1
      ring
    exact (hv2.add hu2).congr_deriv (by ring)
  exact fun t₁ ht₁ t₂ ht₂ ↦ is_const_on_Icc_of_hasDerivAt_zero hE_cont hE_deriv ht₁ ht₂

/-! ### 2. Linear Phase-Plane Flows, Time Maps, and Exact Connection Laws -/

/-- Linear transit time `T_ℒ(λ, u₊, u_ℓ) = ∫ u in u₊..u_ℓ, 1 / √(λ (u₊² - u²))` (`(2.6)`) along
the symmetric hyperbolic branch `linearEnergy lam u v = lam * u₊² / 2` for `λ < 0` and
`0 < u₊ ≤ u_ℓ`. -/
def linearNegTime (lam uPlus uEll : ℝ) : ℝ :=
  ∫ u in uPlus..uEll, (Real.sqrt (lam * (uPlus ^ 2 - u ^ 2)))⁻¹

theorem linearNegTime_def (lam uPlus uEll : ℝ) :
    linearNegTime lam uPlus uEll =
      ∫ u in uPlus..uEll, (Real.sqrt (lam * (uPlus ^ 2 - u ^ 2)))⁻¹ := rfl

/-- Exact logarithmic / `arcosh` closed form for `linearNegTime` (`LGMHZ_25` eq. `(2.6)`):
for `lam < 0` and `0 < u₊ ≤ u_ℓ`,
`linearNegTime lam u₊ u_ℓ = log (u_ℓ / u₊ + √((u_ℓ / u₊)^2 - 1)) / √(-lam)`. -/
theorem linearNegTime_eq_log {lam uPlus uEll : ℝ} (hlam : lam < 0) (huPlus : 0 < uPlus)
    (hle : uPlus ≤ uEll) :
    linearNegTime lam uPlus uEll =
      Real.log (uEll / uPlus + Real.sqrt ((uEll / uPlus) ^ 2 - 1)) / Real.sqrt (-lam) := by
  have hsq_lam : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  rw [linearNegTime_def]
  have hf : (fun u ↦ (Real.sqrt (lam * (uPlus ^ 2 - u ^ 2)))⁻¹) =
      fun u ↦ (Real.sqrt (-lam) * uPlus)⁻¹ * (Real.sqrt ((u / uPlus) ^ 2 - 1))⁻¹ := by
    ext u
    have hnn : 0 ≤ (-lam) * uPlus ^ 2 := mul_nonneg (neg_pos.mpr hlam).le (sq_nonneg uPlus)
    have heq : lam * (uPlus ^ 2 - u ^ 2) = (-lam) * uPlus ^ 2 * ((u / uPlus) ^ 2 - 1) := by
      field_simp [huPlus.ne']
      ring
    rw [heq, Real.sqrt_mul hnn, Real.sqrt_mul (neg_pos.mpr hlam).le,
      Real.sqrt_sq huPlus.le, mul_inv]
  rw [hf, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun u ↦ Real.arcosh (u / uPlus)
  have hG_cont : ContinuousOn G (Icc uPlus uEll) := by
    refine Real.continuousOn_arcosh.comp (continuousOn_id.div_const uPlus) fun u hu ↦ ?_
    rw [mem_Ici, one_le_div huPlus]
    exact hu.1
  have hG_deriv : ∀ u ∈ Ioo uPlus uEll,
      HasDerivAt G (uPlus⁻¹ * (Real.sqrt ((u / uPlus) ^ 2 - 1))⁻¹) u := fun u hu ↦ by
    have hgt1 : 1 < u / uPlus := (one_lt_div huPlus).mpr hu.1
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / uPlus) uPlus⁻¹ u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).div_const uPlus
    refine ((Real.hasDerivAt_arcosh hgt1).comp u hdiv).congr_deriv ?_
    rw [mul_comm]
  have hint :
      IntervalIntegrable (fun u ↦ (Real.sqrt ((u / uPlus) ^ 2 - 1))⁻¹) volume uPlus uEll := by
    have hintG : IntervalIntegrable (fun u ↦ uPlus⁻¹ * (Real.sqrt ((u / uPlus) ^ 2 - 1))⁻¹)
        volume uPlus uEll := by
      rw [intervalIntegrable_iff, uIoc_of_le hle]
      exact intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv
        fun _ _ ↦ by positivity
    simpa [huPlus.ne'] using hintG.const_mul uPlus
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hG_cont hG_deriv
    (hint.const_mul uPlus⁻¹)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hG_int : ∫ u in uPlus..uEll, (Real.sqrt ((u / uPlus) ^ 2 - 1))⁻¹ =
      uPlus * (G uEll - G uPlus) := by
    have hmul := congrArg (uPlus * ·) hftc
    rwa [← mul_assoc, mul_inv_cancel₀ huPlus.ne', one_mul] at hmul
  rw [hG_int]
  have hG0 : G uPlus = 0 := by simp [G, div_self huPlus.ne']
  rw [hG0, sub_zero]
  dsimp [G]
  rw [Real.arcosh]
  field_simp [hsq_lam.ne', huPlus.ne']

theorem linearNegTime_eq_arcosh {lam uPlus uEll : ℝ} (hlam : lam < 0) (huPlus : 0 < uPlus)
    (hle : uPlus ≤ uEll) :
    linearNegTime lam uPlus uEll = Real.arcosh (uEll / uPlus) / Real.sqrt (-lam) := by
  rw [linearNegTime_eq_log hlam huPlus hle, Real.arcosh]

theorem linearNegTime_self (lam uPlus : ℝ) : linearNegTime lam uPlus uPlus = 0 := by
  simp [linearNegTime_def]

theorem linearNegTime_cosh {lam uPlus h : ℝ} (hlam : lam < 0) (huPlus : 0 < uPlus) (hh : 0 ≤ h) :
    linearNegTime lam uPlus (uPlus * Real.cosh (h / 2 * Real.sqrt (-lam))) = h / 2 := by
  have hsq : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have harg : 0 ≤ h / 2 * Real.sqrt (-lam) := by positivity
  have hle : uPlus ≤ uPlus * Real.cosh (h / 2 * Real.sqrt (-lam)) :=
    le_mul_of_one_le_right huPlus.le (Real.one_le_cosh _)
  rw [linearNegTime_eq_arcosh hlam huPlus hle, mul_div_cancel_left₀ _ huPlus.ne',
    Real.arcosh_cosh harg, mul_div_cancel_right₀ _ hsq.ne']

/-- Matching slope `linearNegSymmSlope lam h = √(-lam * (1 - C⁻²))` with
`C = cosh (h * √(-lam) / 2)` (`LGMHZ_25` Section 2.1 Step 1). -/
def linearNegSymmSlope (lam h : ℝ) : ℝ :=
  Real.sqrt (-lam * (1 - (Real.cosh (h / 2 * Real.sqrt (-lam)))⁻¹ ^ 2))

theorem linearNegSymmSlope_def (lam h : ℝ) :
    linearNegSymmSlope lam h =
      Real.sqrt (-lam * (1 - (Real.cosh (h / 2 * Real.sqrt (-lam)))⁻¹ ^ 2)) := rfl

theorem linearNegSymmSlope_eq_sqrt_neg_mul_tanh {lam h : ℝ} (hlam : lam < 0) (hh : 0 ≤ h) :
    linearNegSymmSlope lam h = Real.sqrt (-lam) * Real.tanh (h / 2 * Real.sqrt (-lam)) := by
  have hsq : 0 ≤ Real.sqrt (-lam) := Real.sqrt_nonneg _
  have harg : 0 ≤ h / 2 * Real.sqrt (-lam) := by positivity
  have hcosh_pos : 0 < Real.cosh (h / 2 * Real.sqrt (-lam)) := Real.cosh_pos _
  have hid : 1 - (Real.cosh (h / 2 * Real.sqrt (-lam)))⁻¹ ^ 2 =
      Real.tanh (h / 2 * Real.sqrt (-lam)) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow,
      show 1 - (Real.cosh (h / 2 * Real.sqrt (-lam)) ^ 2)⁻¹ =
        (Real.cosh (h / 2 * Real.sqrt (-lam)) ^ 2 - 1) /
          Real.cosh (h / 2 * Real.sqrt (-lam)) ^ 2 by field_simp [hcosh_pos.ne']]
    congr 1
    linarith [Real.cosh_sq_sub_sinh_sq (h / 2 * Real.sqrt (-lam))]
  rw [linearNegSymmSlope_def, hid, Real.sqrt_mul (neg_pos.mpr hlam).le,
    Real.sqrt_sq (Real.tanh_nonneg harg)]

/-- Symmetric linear orbit for `lam < 0` on `[0, 1]` centered at `x = 1 / 2`:
`u(x) = u₊ * cosh (√(-lam) * (x - 1 / 2))`. -/
def linearNegSymmOrbit (lam uPlus x : ℝ) : ℝ :=
  uPlus * Real.cosh (Real.sqrt (-lam) * (x - 1 / 2))

theorem linearNegSymmOrbit_def (lam uPlus x : ℝ) :
    linearNegSymmOrbit lam uPlus x = uPlus * Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) := rfl

@[simp, grind =]
theorem linearNegSymmOrbit_apply (lam uPlus x : ℝ) :
    linearNegSymmOrbit lam uPlus x = uPlus * Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) := rfl

theorem linearNegSymmOrbit_hasDerivAt (lam uPlus x : ℝ) :
    HasDerivAt (linearNegSymmOrbit lam uPlus)
      (uPlus * Real.sqrt (-lam) * Real.sinh (Real.sqrt (-lam) * (x - 1 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-lam) * (t - 1 / 2)) (Real.sqrt (-lam)) x := by
    simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (Real.sqrt (-lam))
  exact ((Real.hasDerivAt_cosh _).comp x h1).const_mul uPlus |>.congr_deriv (by ring)

theorem linearNegSymmOrbit_second_hasDerivAt {lam : ℝ} (hlam : lam < 0) (uPlus x : ℝ) :
    HasDerivAt (deriv (linearNegSymmOrbit lam uPlus))
      (-lam * linearNegSymmOrbit lam uPlus x) x := by
  have hd : deriv (linearNegSymmOrbit lam uPlus) =
      fun t ↦ uPlus * Real.sqrt (-lam) * Real.sinh (Real.sqrt (-lam) * (t - 1 / 2)) :=
    funext fun t ↦ (linearNegSymmOrbit_hasDerivAt lam uPlus t).deriv
  rw [hd]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-lam) * (t - 1 / 2)) (Real.sqrt (-lam)) x := by
    simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (Real.sqrt (-lam))
  have h2 := ((Real.hasDerivAt_sinh _).comp x h1).const_mul (uPlus * Real.sqrt (-lam))
  refine h2.congr_deriv ?_
  calc uPlus * Real.sqrt (-lam) * (Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) * Real.sqrt (-lam))
      = uPlus * (Real.sqrt (-lam) ^ 2) * Real.cosh (Real.sqrt (-lam) * (x - 1 / 2)) := by ring
    _ = -lam * (uPlus * Real.cosh (Real.sqrt (-lam) * (x - 1 / 2))) := by
        rw [Real.sq_sqrt (neg_pos.mpr hlam).le]; ring

theorem linearNegSymmOrbit_midpoint (lam uPlus : ℝ) :
    linearNegSymmOrbit lam uPlus (1 / 2) = uPlus := by
  simp

theorem linearNegSymmOrbit_deriv_midpoint (lam uPlus : ℝ) :
    deriv (linearNegSymmOrbit lam uPlus) (1 / 2) = 0 := by
  rw [(linearNegSymmOrbit_hasDerivAt lam uPlus (1 / 2)).deriv]
  simp

theorem linearNegSymmOrbit_one_sub (lam uPlus x : ℝ) :
    linearNegSymmOrbit lam uPlus (1 - x) = linearNegSymmOrbit lam uPlus x := by
  simp only [linearNegSymmOrbit_apply]
  rw [show Real.sqrt (-lam) * (1 - x - 1 / 2) = -(Real.sqrt (-lam) * (x - 1 / 2)) by ring,
    Real.cosh_neg]

theorem linearNegSymmOrbit_endpoints {lam uPlus h : ℝ} (hlam : lam < 0) (hh : 0 ≤ h) :
    let uEll := uPlus * Real.cosh (h / 2 * Real.sqrt (-lam))
    linearNegSymmOrbit lam uPlus ((1 - h) / 2) = uEll ∧
      linearNegSymmOrbit lam uPlus ((1 + h) / 2) = uEll ∧
      deriv (linearNegSymmOrbit lam uPlus) ((1 - h) / 2) = -(linearNegSymmSlope lam h * uEll) ∧
      deriv (linearNegSymmOrbit lam uPlus) ((1 + h) / 2) = linearNegSymmSlope lam h * uEll := by
  dsimp only
  have h1 : Real.sqrt (-lam) * ((1 - h) / 2 - 1 / 2) = -(h / 2 * Real.sqrt (-lam)) := by ring
  have h2 : Real.sqrt (-lam) * ((1 + h) / 2 - 1 / 2) = h / 2 * Real.sqrt (-lam) := by ring
  have hdL : deriv (linearNegSymmOrbit lam uPlus) ((1 - h) / 2) =
      -(uPlus * Real.sqrt (-lam) * Real.sinh (h / 2 * Real.sqrt (-lam))) := by
    rw [(linearNegSymmOrbit_hasDerivAt lam uPlus ((1 - h) / 2)).deriv, h1, Real.sinh_neg]
    ring
  have hdR : deriv (linearNegSymmOrbit lam uPlus) ((1 + h) / 2) =
      uPlus * Real.sqrt (-lam) * Real.sinh (h / 2 * Real.sqrt (-lam)) := by
    rw [(linearNegSymmOrbit_hasDerivAt lam uPlus ((1 + h) / 2)).deriv, h2]
  have hslope := linearNegSymmSlope_eq_sqrt_neg_mul_tanh hlam hh
  have hmul : linearNegSymmSlope lam h * (uPlus * Real.cosh (h / 2 * Real.sqrt (-lam))) =
      uPlus * Real.sqrt (-lam) * Real.sinh (h / 2 * Real.sqrt (-lam)) := by
    rw [hslope, Real.tanh_eq_sinh_div_cosh]
    have hcp : Real.cosh (h / 2 * Real.sqrt (-lam)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hcp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearNegSymmOrbit_apply, h1, Real.cosh_neg]
  · rw [linearNegSymmOrbit_apply, h2]
  · rw [hdL, hmul]
  · rw [hdR, hmul]

/-- Linear axis-crossing time `T_ℒ(λ, u_r, 0) = -∫_{u_r}^0 du / √(v_-^2 - λ u^2)` (`(c.7)`)
for `lam < 0`, `v_- < 0`, and `u_r > 0` along the orbit `v^2 - (-lam) u^2 = v_-^2`. -/
def linearNegAxisTime (lam vMinus uR : ℝ) : ℝ :=
  -∫ u in uR..0, (Real.sqrt (vMinus ^ 2 - lam * u ^ 2))⁻¹

theorem linearNegAxisTime_def (lam vMinus uR : ℝ) :
    linearNegAxisTime lam vMinus uR =
      -∫ u in uR..0, (Real.sqrt (vMinus ^ 2 - lam * u ^ 2))⁻¹ := rfl

theorem linearNegAxisTime_eq_arsinh {lam vMinus uR : ℝ} (hlam : lam < 0) (hv : vMinus < 0) :
    linearNegAxisTime lam vMinus uR =
      Real.arsinh (Real.sqrt (-lam) * uR / (-vMinus)) / Real.sqrt (-lam) := by
  have hsq : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hvp : 0 < -vMinus := neg_pos.mpr hv
  let k : ℝ := Real.sqrt (-lam) / (-vMinus)
  have hk_pos : 0 < k := div_pos hsq hvp
  have hf : (fun u ↦ (Real.sqrt (vMinus ^ 2 - lam * u ^ 2))⁻¹) =
      fun u ↦ (-vMinus)⁻¹ * (Real.sqrt (1 + (k * u) ^ 2))⁻¹ := by
    ext u
    have hsq_lam : Real.sqrt (-lam) ^ 2 = -lam := Real.sq_sqrt (neg_pos.mpr hlam).le
    have heq : vMinus ^ 2 - lam * u ^ 2 = (-vMinus) ^ 2 * (1 + (k * u) ^ 2) := by
      dsimp [k]
      rw [mul_pow, div_pow, hsq_lam, neg_sq]
      field_simp [hv.ne]
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvp.le, mul_inv]
  rw [linearNegAxisTime_def, ← intervalIntegral.integral_symm, hf,
    intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun u ↦ Real.arsinh (k * u)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (k * (Real.sqrt (1 + (k * u) ^ 2))⁻¹) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ k * x) k u := by
      simpa using (hasDerivAt_id u).const_mul k
    exact ((Real.hasDerivAt_arsinh (k * u)).comp u h1).congr_deriv (by ring)
  have hcont : Continuous (fun u ↦ (Real.sqrt (1 + (k * u) ^ 2))⁻¹) :=
    (Continuous.sqrt (continuous_const.add ((continuous_const.mul continuous_id).pow 2))).inv₀
      fun u ↦ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (k * u) ^ 2)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := uR)
    (fun u _ ↦ hG_deriv u) ((hcont.const_mul k).intervalIntegrable 0 uR)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hG0 : G 0 = 0 := by simp [G]
  have hG_int : ∫ u in (0 : ℝ)..uR, (Real.sqrt (1 + (k * u) ^ 2))⁻¹ = G uR / k := by
    rw [hG0, sub_zero] at hftc
    field_simp [hk_pos.ne'] at hftc ⊢
    linarith
  rw [hG_int]
  simp only [G, k]
  field_simp [hvp.ne', hsq.ne', hv.ne]

theorem linearNegAxisTime_eq_log {lam vMinus uR : ℝ} (hlam : lam < 0) (hv : vMinus < 0) :
    linearNegAxisTime lam vMinus uR =
      Real.log (Real.sqrt (-lam) * uR / (-vMinus) +
        Real.sqrt ((Real.sqrt (-lam) * uR / (-vMinus)) ^ 2 + 1)) / Real.sqrt (-lam) := by
  rw [linearNegAxisTime_eq_arsinh hlam hv, Real.arsinh]
  simp only [add_comm (1 : ℝ)]

/-- Boundary slope `m_h = √(|lam| (sinh(√|lam| h)⁻² + 1))` from `LGMHZ_25` eq. `(c.8)`,
describing the set `𝒜_h` of points taking time `h` under the linear flow `(ℒ)` to reach `u = 0`. -/
def linearNegAxisLineSlope (lam h : ℝ) : ℝ :=
  Real.sqrt (-lam * ((Real.sinh (Real.sqrt (-lam) * h))⁻¹ ^ 2 + 1))

theorem linearNegAxisLineSlope_def (lam h : ℝ) :
    linearNegAxisLineSlope lam h =
      Real.sqrt (-lam * ((Real.sinh (Real.sqrt (-lam) * h))⁻¹ ^ 2 + 1)) := rfl

theorem linearNegAxisLineSlope_eq_sqrt_neg_div_tanh {lam h : ℝ} (hlam : lam < 0) (hh : 0 < h) :
    linearNegAxisLineSlope lam h = Real.sqrt (-lam) / Real.tanh (Real.sqrt (-lam) * h) := by
  have hsq : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have harg : 0 < Real.sqrt (-lam) * h := mul_pos hsq hh
  have hs_pos : 0 < Real.sinh (Real.sqrt (-lam) * h) := Real.sinh_pos_iff.mpr harg
  have hid : (Real.sinh (Real.sqrt (-lam) * h))⁻¹ ^ 2 + 1 =
      (Real.tanh (Real.sqrt (-lam) * h))⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_pow, inv_pow]
    have hch : Real.cosh (Real.sqrt (-lam) * h) ^ 2 =
        Real.sinh (Real.sqrt (-lam) * h) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-lam) * h)]
    rw [hch]
    field_simp [hs_pos.ne']
    ring
  rw [linearNegAxisLineSlope_def, hid, Real.sqrt_mul (neg_pos.mpr hlam).le,
    Real.sqrt_sq (inv_nonneg.mpr (Real.tanh_nonneg harg.le)), div_eq_mul_inv]

theorem linearNegAxisLineSlope_strictAnti {lam : ℝ} (hlam : lam < 0) :
    StrictAntiOn (linearNegAxisLineSlope lam) (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  rw [linearNegAxisLineSlope_eq_sqrt_neg_div_tanh hlam hh₁,
    linearNegAxisLineSlope_eq_sqrt_neg_div_tanh hlam hh₂]
  have hsq : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hth : Real.tanh (Real.sqrt (-lam) * h₁) < Real.tanh (Real.sqrt (-lam) * h₂) := by
    exact Real.tanh_strictMono (mul_lt_mul_of_pos_left hlt hsq)
  have ht1 : 0 < Real.tanh (Real.sqrt (-lam) * h₁) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hsq hh₁)) (Real.cosh_pos _)
  exact div_lt_div_of_pos_left hsq ht1 hth

theorem linearNegAxisTime_eq_h_iff {lam h uR vR : ℝ} (hlam : lam < 0) (hh : 0 < h)
    (hu : 0 < uR) (hv : vR < 0) :
    let vMinus := -Real.sqrt (vR ^ 2 + lam * uR ^ 2)
    0 < vR ^ 2 + lam * uR ^ 2 →
      (linearNegAxisTime lam vMinus uR = h ↔ vR = -linearNegAxisLineSlope lam h * uR) := by
  intro vMinus hpos
  have hv_neg : vMinus < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr hpos)
  have hsq : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have harg : 0 < Real.sqrt (-lam) * h := mul_pos hsq hh
  have hs_pos : 0 < Real.sinh (Real.sqrt (-lam) * h) := Real.sinh_pos_iff.mpr harg
  have hch_pos : 0 < Real.cosh (Real.sqrt (-lam) * h) := Real.cosh_pos _
  rw [linearNegAxisTime_eq_arsinh hlam hv_neg, div_eq_iff hsq.ne', mul_comm h (Real.sqrt (-lam))]
  have h_arsinh_iff :
      Real.arsinh (Real.sqrt (-lam) * uR / (-vMinus)) = Real.sqrt (-lam) * h ↔
        Real.sqrt (-lam) * uR / (-vMinus) = Real.sinh (Real.sqrt (-lam) * h) := by
    rw [← Real.arsinh_sinh (Real.sqrt (-lam) * h), Real.arsinh_inj,
      Real.arsinh_sinh (Real.sqrt (-lam) * h)]
  rw [h_arsinh_iff]
  have hv_sq : vMinus ^ 2 = vR ^ 2 + lam * uR ^ 2 := by
    dsimp [vMinus]; rw [neg_sq, Real.sq_sqrt hpos.le]
  have h_abs_v : -vMinus = Real.sqrt (vR ^ 2 + lam * uR ^ 2) := by
    dsimp [vMinus]; ring
  rw [linearNegAxisLineSlope_eq_sqrt_neg_div_tanh hlam hh, Real.tanh_eq_sinh_div_cosh]
  constructor
  · intro heq
    have hvm : Real.sqrt (-lam) * uR / Real.sinh (Real.sqrt (-lam) * h) = -vMinus := by
      rw [← heq]
      field_simp [hs_pos.ne', (neg_pos.mpr hv_neg).ne']
    have hsq_eq : (-lam) * uR ^ 2 / Real.sinh (Real.sqrt (-lam) * h) ^ 2 =
        vR ^ 2 + lam * uR ^ 2 := by
      rw [← hv_sq, show vMinus ^ 2 = (-vMinus) ^ 2 by ring, ← hvm, div_pow, mul_pow,
        Real.sq_sqrt (neg_pos.mpr hlam).le]
    have hvR_sq : vR ^ 2 = (-lam) * uR ^ 2 *
        (1 / Real.sinh (Real.sqrt (-lam) * h) ^ 2 + 1) := by
      have hsub : vR ^ 2 = -lam * uR ^ 2 / Real.sinh (Real.sqrt (-lam) * h) ^ 2 - lam * uR ^ 2 := by
        linarith [hsq_eq]
      rw [hsub]
      ring
    have hch_id : 1 / Real.sinh (Real.sqrt (-lam) * h) ^ 2 + 1 =
        (Real.cosh (Real.sqrt (-lam) * h) / Real.sinh (Real.sqrt (-lam) * h)) ^ 2 := by
      have h1 : Real.cosh (Real.sqrt (-lam) * h) ^ 2 =
          Real.sinh (Real.sqrt (-lam) * h) ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-lam) * h)]
      rw [div_pow, h1]
      field_simp [hs_pos.ne']
      ring
    rw [hch_id] at hvR_sq
    have h_abs_eq : (-vR) ^ 2 =
        (Real.sqrt (-lam) / (Real.sinh (Real.sqrt (-lam) * h) /
          Real.cosh (Real.sqrt (-lam) * h)) * uR) ^ 2 := by
      rw [neg_sq, hvR_sq, mul_pow, div_pow, div_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
      field_simp [hs_pos.ne', hch_pos.ne']
    have hposR : 0 ≤ Real.sqrt (-lam) / (Real.sinh (Real.sqrt (-lam) * h) /
        Real.cosh (Real.sqrt (-lam) * h)) * uR := by positivity
    have heq_neg := (sq_eq_sq₀ (neg_pos.mpr hv).le hposR).mp h_abs_eq
    linarith
  · intro hvR
    have hvR_sq : vR ^ 2 =
        (-lam) * uR ^ 2 / (Real.sinh (Real.sqrt (-lam) * h) /
          Real.cosh (Real.sqrt (-lam) * h)) ^ 2 := by
      rw [hvR, neg_mul, neg_sq, mul_pow, div_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
      ring
    have hv_val : vR ^ 2 + lam * uR ^ 2 =
        ((-lam) * uR ^ 2) / Real.sinh (Real.sqrt (-lam) * h) ^ 2 := by
      rw [hvR_sq, div_pow]
      have h1 : Real.cosh (Real.sqrt (-lam) * h) ^ 2 =
          Real.sinh (Real.sqrt (-lam) * h) ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-lam) * h)]
      field_simp [hs_pos.ne', hch_pos.ne']
      rw [h1]
      ring
    have hnn_num : 0 ≤ (-lam) * uR ^ 2 := mul_nonneg (neg_pos.mpr hlam).le (sq_nonneg uR)
    rw [h_abs_v, hv_val, Real.sqrt_div hnn_num, Real.sqrt_mul (neg_pos.mpr hlam).le,
      Real.sqrt_sq hu.le, Real.sqrt_sq hs_pos.le]
    field_simp [hs_pos.ne', hsq.ne', hu.ne']

/-- Trigonometric linear orbit for `lam > 0` with peak `R > 0` and midpoint/peak time `x_m`:
`u(x) = R * cos (√lam * (x - x_m))`. -/
def linearPosOrbit (lam R xm x : ℝ) : ℝ :=
  R * Real.cos (Real.sqrt lam * (x - xm))

theorem linearPosOrbit_def (lam R xm x : ℝ) :
    linearPosOrbit lam R xm x = R * Real.cos (Real.sqrt lam * (x - xm)) := rfl

@[simp, grind =]
theorem linearPosOrbit_apply (lam R xm x : ℝ) :
    linearPosOrbit lam R xm x = R * Real.cos (Real.sqrt lam * (x - xm)) := rfl

theorem linearPosOrbit_hasDerivAt (lam R xm x : ℝ) :
    HasDerivAt (linearPosOrbit lam R xm)
      (-R * Real.sqrt lam * Real.sin (Real.sqrt lam * (x - xm))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * (t - xm)) (Real.sqrt lam) x := by
    simpa using ((hasDerivAt_id x).sub_const xm).const_mul (Real.sqrt lam)
  exact ((Real.hasDerivAt_cos _).comp x h1).const_mul R |>.congr_deriv (by ring)

theorem linearPosOrbit_second_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (R xm x : ℝ) :
    HasDerivAt (deriv (linearPosOrbit lam R xm)) (-lam * linearPosOrbit lam R xm x) x := by
  have hd : deriv (linearPosOrbit lam R xm) =
      fun t ↦ -R * Real.sqrt lam * Real.sin (Real.sqrt lam * (t - xm)) :=
    funext fun t ↦ (linearPosOrbit_hasDerivAt lam R xm t).deriv
  rw [hd]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * (t - xm)) (Real.sqrt lam) x := by
    simpa using ((hasDerivAt_id x).sub_const xm).const_mul (Real.sqrt lam)
  have h2 := ((Real.hasDerivAt_sin _).comp x h1).const_mul (-R * Real.sqrt lam)
  refine h2.congr_deriv ?_
  calc -R * Real.sqrt lam * (Real.cos (Real.sqrt lam * (x - xm)) * Real.sqrt lam)
      = -R * (Real.sqrt lam ^ 2) * Real.cos (Real.sqrt lam * (x - xm)) := by ring
    _ = -lam * (R * Real.cos (Real.sqrt lam * (x - xm))) := by
        rw [Real.sq_sqrt hlam.le]; ring

theorem linearPosOrbit_energy {lam : ℝ} (hlam : 0 < lam) (R xm x : ℝ) :
    linearEnergy lam (linearPosOrbit lam R xm x)
      (deriv (linearPosOrbit lam R xm) x) = lam * R ^ 2 / 2 := by
  rw [linearEnergy_apply, (linearPosOrbit_hasDerivAt lam R xm x).deriv, linearPosOrbit_apply]
  have h1 : (-R * Real.sqrt lam * Real.sin (Real.sqrt lam * (x - xm))) ^ 2 +
      lam * (R * Real.cos (Real.sqrt lam * (x - xm))) ^ 2 =
      lam * R ^ 2 * (Real.sin (Real.sqrt lam * (x - xm)) ^ 2 +
        Real.cos (Real.sqrt lam * (x - xm)) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlam.le]
    ring
  rw [show (-R * Real.sqrt lam * Real.sin (Real.sqrt lam * (x - xm))) ^ 2 / 2 +
      lam * (R * Real.cos (Real.sqrt lam * (x - xm))) ^ 2 / 2 =
      ((-R * Real.sqrt lam * Real.sin (Real.sqrt lam * (x - xm))) ^ 2 +
        lam * (R * Real.cos (Real.sqrt lam * (x - xm))) ^ 2) / 2 by ring,
    h1, Real.sin_sq_add_cos_sq, mul_one]

/-- Exact angle-matching connection along the linear trigonometric orbit for `lam > 0`
(`LGMHZ_25` Sections 2.2 & 5, eqs. `(ii.14)`, `(5.4)`, `(5.5)`): placing the peak at
`xm = (1 - h) / 2 + θ₀ / √lam` where `θ₀ + θ₁ = h √lam` matches `u((1 - h)/2) = R cos θ₀`,
`u'((1 - h)/2) / √lam = R sin θ₀ = tan θ₀ * u((1 - h)/2)`, `u((1 + h)/2) = R cos θ₁`, and
`u'((1 + h)/2) / √lam = -R sin θ₁ = -tan θ₁ * u((1 + h)/2)`. -/
theorem linearPosOrbit_connection {lam h R theta0 theta1 : ℝ} (hlam : 0 < lam)
    (hsum : theta0 + theta1 = h * Real.sqrt lam) :
    let xm := (1 - h) / 2 + theta0 / Real.sqrt lam
    linearPosOrbit lam R xm ((1 - h) / 2) = R * Real.cos theta0 ∧
      deriv (linearPosOrbit lam R xm) ((1 - h) / 2) = Real.sqrt lam * (R * Real.sin theta0) ∧
      linearPosOrbit lam R xm ((1 + h) / 2) = R * Real.cos theta1 ∧
      deriv (linearPosOrbit lam R xm) ((1 + h) / 2) = -(Real.sqrt lam * (R * Real.sin theta1)) := by
  dsimp only
  have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hargL :
      Real.sqrt lam * ((1 - h) / 2 - ((1 - h) / 2 + theta0 / Real.sqrt lam)) = -theta0 := by
    field_simp [hsq]; ring
  have hargR :
      Real.sqrt lam * ((1 + h) / 2 - ((1 - h) / 2 + theta0 / Real.sqrt lam)) = theta1 := by
    have heq : (1 + h) / 2 - ((1 - h) / 2 + theta0 / Real.sqrt lam) =
        (h * Real.sqrt lam - theta0) / Real.sqrt lam := by
      field_simp [hsq]; ring
    rw [heq, mul_div_cancel₀ _ hsq]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearPosOrbit_apply, hargL, Real.cos_neg]
  · rw [(linearPosOrbit_hasDerivAt lam R _ ((1 - h) / 2)).deriv, hargL, Real.sin_neg]
    ring
  · rw [linearPosOrbit_apply, hargR]
  · rw [(linearPosOrbit_hasDerivAt lam R _ ((1 + h) / 2)).deriv, hargR]
    ring

/-! ### 3. Nonlinear Time Maps, Monotonicity, Continuity, and Endpoint Limits -/

/-- Rescaled nonlinear kernel `lam * (1 - s^2) + 2 * u₀^(p - 1) / (p + 1) * (1 - s^(p + 1))`
for the quarter-orbit transit time `(2.4)` from `(u₀, 0)` to `(0, -v₀)` along
`nonlinearEnergy p lam u v = nonlinearEnergy p lam u₀ 0`. -/
def nonlinearKernel (p lam u₀ s : ℝ) : ℝ :=
  lam * (1 - s ^ 2) + 2 / (p + 1) * u₀ ^ (p - 1) * (1 - s ^ (p + 1))

theorem nonlinearKernel_def (p lam u₀ s : ℝ) :
    nonlinearKernel p lam u₀ s =
      lam * (1 - s ^ 2) + 2 / (p + 1) * u₀ ^ (p - 1) * (1 - s ^ (p + 1)) := rfl

@[simp, grind =]
theorem nonlinearKernel_apply (p lam u₀ s : ℝ) :
    nonlinearKernel p lam u₀ s =
      lam * (1 - s ^ 2) + 2 / (p + 1) * u₀ ^ (p - 1) * (1 - s ^ (p + 1)) := rfl

/-- Nonlinear transit time `T_𝒩(λ, u₀, u_ℓ) = ∫_{u_ℓ/u₀}^1 (√(nonlinearKernel p lam u₀ s))⁻¹ ds`
(`(2.8)`, `(d.8)`) along the energy level `nonlinearEnergy p lam u v = nonlinearEnergy p lam u₀ 0`.
When `u_ℓ = 0`, this equals `nonlinearHalfTime p lam u₀`. -/
def nonlinearArcTime (p lam u₀ uEll : ℝ) : ℝ :=
  ∫ s in (uEll / u₀)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹

theorem nonlinearArcTime_def (p lam u₀ uEll : ℝ) :
    nonlinearArcTime p lam u₀ uEll =
      ∫ s in (uEll / u₀)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹ := rfl

/-- Nonlinear quarter-period time `T_𝒩(λ, u₀)` (`(2.4)`) from `(0, v₀)` to `(u₀, 0)` (or from
`(u₀, 0)` to `(0, -v₀)`) along `nonlinearEnergy p lam u v = lam * u₀^2 / 2 + u₀^(p+1)/(p+1)`. -/
def nonlinearHalfTime (p lam u₀ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹

theorem nonlinearHalfTime_def (p lam u₀ : ℝ) :
    nonlinearHalfTime p lam u₀ =
      ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹ := rfl

@[simp, grind =]
theorem nonlinearArcTime_zero_right (p lam u₀ : ℝ) :
    nonlinearArcTime p lam u₀ 0 = nonlinearHalfTime p lam u₀ := by
  simp [nonlinearArcTime_def, nonlinearHalfTime_def]

/-- Nonlinear forward transit time `T_𝒩(λ, 0, u_ℓ)` from `(0, v₀)` to `(u_ℓ, v_ℓ)` (`v_ℓ > 0`)
parametrized by the endpoint `(u_ℓ, v_ℓ)` (`(d.6)`):
`∫_0^1 (√(v_ℓ^2 / u_ℓ^2 + lam * (1 - s^2) + 2 u_ℓ^(p-1)/(p+1) * (1 - s^(p+1))))⁻¹ ds`. -/
def nonlinearVelTime (p lam uEll vEll : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (Real.sqrt (vEll ^ 2 / uEll ^ 2 + nonlinearKernel p lam uEll s))⁻¹

theorem nonlinearVelTime_def (p lam uEll vEll : ℝ) :
    nonlinearVelTime p lam uEll vEll =
      ∫ s in (0 : ℝ)..1, (Real.sqrt (vEll ^ 2 / uEll ^ 2 + nonlinearKernel p lam uEll s))⁻¹ := rfl

/-- Nonlinear forward transit time `T_𝒩(λ, 0, u_ℓ)` along the angle ray `v_ℓ = √lam * tan θ * u_ℓ`
(`LGMHZ_25` eq. `(ii.15)` and `(5.7)` for `λ > 0`):
`1 / √lam * ∫_0^1 (√(tan² θ + 1 - s² + 2 u_ℓ^(p - 1) / (lam * (p + 1)) * (1 - s^(p + 1))))⁻¹ ds`. -/
def nonlinearAngleTime (p lam theta uEll : ℝ) : ℝ :=
  (Real.sqrt lam)⁻¹ * ∫ s in (0 : ℝ)..1,
    (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
      2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹

theorem nonlinearAngleTime_def (p lam theta uEll : ℝ) :
    nonlinearAngleTime p lam theta uEll =
      (Real.sqrt lam)⁻¹ * ∫ s in (0 : ℝ)..1,
        (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹ := rfl

/-- On the ray `v_ℓ = √lam * tan θ * u_ℓ` (`λ > 0`, `u_ℓ > 0`), `nonlinearVelTime` agrees
identically with `nonlinearAngleTime`. -/
theorem nonlinearVelTime_eq_nonlinearAngleTime {p lam theta uEll : ℝ} (hlam : 0 < lam)
    (hu : 0 < uEll) :
    nonlinearVelTime p lam uEll (Real.sqrt lam * Real.tan theta * uEll) =
      nonlinearAngleTime p lam theta uEll := by
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  rw [nonlinearVelTime_def, nonlinearAngleTime_def]
  have hf : (fun s ↦ (Real.sqrt ((Real.sqrt lam * Real.tan theta * uEll) ^ 2 / uEll ^ 2 +
      nonlinearKernel p lam uEll s))⁻¹) =
      fun s ↦ (Real.sqrt lam)⁻¹ *
        (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹ := by
    ext s
    have h1 : (Real.sqrt lam * Real.tan theta * uEll) ^ 2 / uEll ^ 2 =
        lam * Real.tan theta ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]
      field_simp [hu.ne']
    have heq : (Real.sqrt lam * Real.tan theta * uEll) ^ 2 / uEll ^ 2 +
        nonlinearKernel p lam uEll s =
        lam * (Real.tan theta ^ 2 + 1 - s ^ 2 +
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
      rw [h1, nonlinearKernel_apply]
      field_simp [hlam.ne']
      ring
    rw [heq, Real.sqrt_mul hlam.le, mul_inv]
  rw [hf, intervalIntegral.integral_const_mul]

/-- When `v_ℓ = √(-lam) * u_ℓ` lies on the unstable manifold `W^u` (`λ < 0`), `nonlinearVelTime`
equals `(d.6)`: `∫_0^1 (√(-lam * s^2 + 2 u_ω^(p-1)/(p+1) * (1 - s^(p+1))))⁻¹ ds`. -/
theorem nonlinearVelTime_on_unstable {p lam uOmega : ℝ} (hlam : lam < 0) (hu : 0 < uOmega) :
    nonlinearVelTime p lam uOmega (Real.sqrt (-lam) * uOmega) =
      ∫ s in (0 : ℝ)..1,
        (Real.sqrt (-lam * s ^ 2 + 2 / (p + 1) * uOmega ^ (p - 1) * (1 - s ^ (p + 1))))⁻¹ := by
  rw [nonlinearVelTime_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 : (Real.sqrt (-lam) * uOmega) ^ 2 / uOmega ^ 2 = -lam := by
    rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
    field_simp [hu.ne']
  rw [h1, nonlinearKernel_apply]
  congr 2
  ring

private lemma one_sub_sq_le_one_sub_rpow {p s : ℝ} (hp : 1 < p) (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - s ^ 2 ≤ 1 - s ^ (p + 1) := by
  have : s ^ (p + 1) ≤ s ^ 2 := Real.rpow_two s ▸
    Real.rpow_le_rpow_of_exponent_ge' hs.1 hs.2 (by norm_num) (by linarith)
  linarith

theorem intervalIntegrable_inv_sqrt_one_sub_sq_01 :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹) volume 0 1 := by
  let F : ℝ → ℝ := fun s ↦ Real.arcsin s
  have hF_cont : ContinuousOn F (Icc 0 1) := Real.continuous_arcsin.continuousOn
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (Real.sqrt (1 - s ^ 2))⁻¹ s := fun s hs ↦ by
    simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hs.1]) hs.2.ne
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv
    fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)

private lemma integral_inv_sqrt_one_sub_sq_01 :
    ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ = Real.pi / 2 := by
  have hF_cont : ContinuousOn Real.arcsin (Icc 0 1) := Real.continuous_arcsin.continuousOn
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Real.arcsin (Real.sqrt (1 - s ^ 2))⁻¹ s :=
    fun s hs ↦ by simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hs.1]) hs.2.ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
    intervalIntegrable_inv_sqrt_one_sub_sq_01
  simpa using hftc

theorem intervalIntegrable_inv_sqrt_of_lb {f : ℝ → ℝ} {a b C : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hC : 0 < C)
    (hf_cont : ContinuousOn f (Ioo a b))
    (hlb : ∀ s ∈ Ioo a b, C * (1 - s ^ 2) ≤ f s) :
    IntervalIntegrable (fun s ↦ (Real.sqrt (f s))⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hab]
    exact Icc_subset_Icc ha hb
  have hdom : IntervalIntegrable (fun s ↦ (Real.sqrt C)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹)
      volume a b :=
    (intervalIntegrable_inv_sqrt_one_sub_sq_01.mono_set hsub).const_mul _
  have hcont : ContinuousOn (fun s ↦ (Real.sqrt (f s))⁻¹) (Ioo a b) :=
    ContinuousOn.inv₀ (ContinuousOn.sqrt hf_cont) fun s hs ↦
      (Real.sqrt_pos.mpr ((mul_pos hC (by nlinarith [ha.trans hs.1.le, hs.2.trans_le hb])).trans_le
        (hlb s hs))).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hdom ⊢
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith [ha.trans hs.1.le, hs.2.trans_le hb]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← mul_inv, ← Real.sqrt_mul hC.le]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC hs1)) (Real.sqrt_le_sqrt (hlb s hs))

theorem nonlinearKernel_lb_of_one_lt {p lam u₀ s : ℝ} (hp : 1 < p) (hu : 0 < u₀)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (lam + 2 / (p + 1) * u₀ ^ (p - 1)) * (1 - s ^ 2) ≤ nonlinearKernel p lam u₀ s := by
  have hq1 : 0 < p + 1 := by linarith
  have hcoef : 0 ≤ 2 / (p + 1) * u₀ ^ (p - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (one_sub_sq_le_one_sub_rpow hp hs) hcoef
  rw [nonlinearKernel_apply]
  linarith

/-- Positivity of the peak coefficient `lam + 2 / (p + 1) * u₀ ^ (p - 1)` when either
`0 ≤ lam` (with `u₀ > 0`) or `lam < 0` and `u₀ > homoclinicPeak p lam`. -/
theorem nonlinearKernel_peak_coeff_pos {p lam u₀ : ℝ} (hp : 1 < p) (hu : 0 < u₀)
    (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) :
    0 < lam + 2 / (p + 1) * u₀ ^ (p - 1) := by
  have hq1 : 0 < p + 1 := by linarith
  rcases hdom with hlam | hho
  · linarith [show (0 : ℝ) < 2 / (p + 1) * u₀ ^ (p - 1) by positivity]
  · rcases le_or_gt 0 lam with hlam | hlam
    · linarith [show (0 : ℝ) < 2 / (p + 1) * u₀ ^ (p - 1) by positivity]
    · have hho_pos : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
      have hlt := Real.rpow_lt_rpow hho_pos.le hho (sub_pos.mpr hp)
      rw [homoclinicPeak_rpow_sub_one hp hlam] at hlt
      have hmul : 2 / (p + 1) * (-lam * (p + 1) / 2) < 2 / (p + 1) * u₀ ^ (p - 1) :=
        mul_lt_mul_of_pos_left hlt (div_pos (by norm_num) hq1)
      have heq : 2 / (p + 1) * (-lam * (p + 1) / 2) = -lam := by
        field_simp [hq1.ne']
      linarith

theorem intervalIntegrable_inv_sqrt_nonlinearKernel {p lam u₀ a : ℝ} (hp : 1 < p)
    (hu : 0 < u₀) (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun s ↦ (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹) volume a 1 :=
  intervalIntegrable_inv_sqrt_of_lb ha0 ha1 le_rfl
    (nonlinearKernel_peak_coeff_pos hp hu hdom)
    ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).add
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
    fun _ hs ↦ nonlinearKernel_lb_of_one_lt hp hu ⟨ha0.trans hs.1.le, hs.2.le⟩

/-- In the sub-homoclinic regime `lam < 0` with `u_ℓ ∈ (0, u₊]` and `u₊ > homoclinicPeak p lam`,
the arc time `nonlinearArcTime p lam u₀ u_ℓ` splits as `u_ℓ` moves across `W^u`:
`nonlinearHalfTime p lam u₀ = nonlinearVelTime p lam u_ℓ v_ℓ + nonlinearArcTime p lam u₀ u_ℓ`. -/
theorem nonlinearHalfTime_eq_add_nonlinearArcTime {p lam u₀ uEll : ℝ} (hp : 1 < p)
    (hu₀ : 0 < u₀) (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀)
    (huEll0 : 0 ≤ uEll) (huEll : uEll ≤ u₀) :
    nonlinearHalfTime p lam u₀ =
      (∫ s in (0 : ℝ)..(uEll / u₀), (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹) +
        nonlinearArcTime p lam u₀ uEll := by
  have hint := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀ hdom le_rfl zero_le_one
  have hr0 : 0 ≤ uEll / u₀ := div_nonneg huEll0 hu₀.le
  have hr1 : uEll / u₀ ≤ 1 := (div_le_one hu₀).mpr huEll
  have hsub1 : uIcc 0 (uEll / u₀) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hr0]; exact Icc_subset_Icc le_rfl hr1
  have hsub2 : uIcc (uEll / u₀) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hr1]; exact Icc_subset_Icc hr0 le_rfl
  rw [nonlinearHalfTime_def, nonlinearArcTime_def]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)).symm

/-- Exact rescaling identity on `(d.6)` + `(d.8)` = `(d.9)` along a fixed energy surface
`nonlinearEnergy p lam uEll vEll = nonlinearEnergy p lam u₀ 0`:
for `0 < u_ℓ ≤ u₀`, `nonlinearVelTime p lam u_ℓ v_ℓ + nonlinearArcTime p lam u₀ u_ℓ =
nonlinearHalfTime p lam u₀`. -/
theorem nonlinearVelTime_add_nonlinearArcTime_eq_nonlinearHalfTime {p lam u₀ uEll vEll : ℝ}
    (hp : 1 < p) (hu₀ : 0 < u₀) (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀)
    (huEll : 0 < uEll) (hle : uEll ≤ u₀)
    (hE : nonlinearEnergy p lam uEll vEll = nonlinearEnergy p lam u₀ 0) :
    nonlinearVelTime p lam uEll vEll + nonlinearArcTime p lam u₀ uEll =
      nonlinearHalfTime p lam u₀ := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have h_eq : ∫ t in (0 : ℝ)..(uEll / u₀), (Real.sqrt (nonlinearKernel p lam u₀ t))⁻¹ =
      nonlinearVelTime p lam uEll vEll := by
    rw [nonlinearVelTime_def]
    have hq_pos : 0 < uEll / u₀ := div_pos huEll hu₀
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t ↦ (Real.sqrt (nonlinearKernel p lam u₀ t))⁻¹) (a := (0 : ℝ)) (b := 1)
      (c := uEll / u₀) hq_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hmul_comp : (∫ t in (0 : ℝ)..(uEll / u₀), (Real.sqrt (nonlinearKernel p lam u₀ t))⁻¹) =
        ∫ s in (0 : ℝ)..1, (uEll / u₀) *
          (Real.sqrt (nonlinearKernel p lam u₀ ((uEll / u₀) * s)))⁻¹ := by
      have hm := congrArg ((uEll / u₀) * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hm
      rw [← hm, ← intervalIntegral.integral_const_mul]
    rw [hmul_comp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hk : (u₀ / uEll) ^ 2 * nonlinearKernel p lam u₀ ((uEll / u₀) * s) =
        vEll ^ 2 / uEll ^ 2 + nonlinearKernel p lam uEll s := by
      have hu₀_pow : u₀ ^ (p + 1) = u₀ ^ 2 * u₀ ^ (p - 1) := by
        conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
        rw [Real.rpow_add hu₀, Real.rpow_two]
      have huEll_pow : uEll ^ (p + 1) = uEll ^ 2 * uEll ^ (p - 1) := by
        conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
        rw [Real.rpow_add huEll, Real.rpow_two]
      have h_energy : vEll ^ 2 / uEll ^ 2 =
          lam * (u₀ ^ 2 / uEll ^ 2 - 1) +
            2 / (p + 1) * (u₀ ^ (p + 1) / uEll ^ 2 - uEll ^ (p - 1)) := by
        have hE' := hE
        simp only [nonlinearEnergy_apply, zero_pow two_ne_zero, zero_div, zero_add] at hE'
        have hv : vEll ^ 2 = lam * (u₀ ^ 2 - uEll ^ 2) +
            2 / (p + 1) * (u₀ ^ (p + 1) - uEll ^ (p + 1)) := by
          have := congrArg (2 * ·) hE'
          field_simp [hp1] at this ⊢
          linarith
        rw [hv, huEll_pow]
        field_simp [huEll.ne', hp1]
      have h_mul_rpow : ((uEll / u₀) * s) ^ (p + 1) = (uEll / u₀) ^ (p + 1) * s ^ (p + 1) :=
        Real.mul_rpow hq_pos.le hs.1
      have h_div_rpow : (uEll / u₀) ^ (p + 1) = uEll ^ (p + 1) / u₀ ^ (p + 1) :=
        Real.div_rpow huEll.le hu₀.le (p + 1)
      rw [h_energy, nonlinearKernel_apply, nonlinearKernel_apply, h_mul_rpow, h_div_rpow,
        hu₀_pow, huEll_pow]
      field_simp [hu₀.ne', huEll.ne', hp1]
      ring
    have hinv_pos : 0 < u₀ / uEll := div_pos hu₀ huEll
    have hmul_id : (uEll / u₀) *
        (Real.sqrt (nonlinearKernel p lam u₀ ((uEll / u₀) * s)))⁻¹ =
        (Real.sqrt ((u₀ / uEll) ^ 2 * nonlinearKernel p lam u₀ ((uEll / u₀) * s)))⁻¹ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hinv_pos.le, mul_inv, inv_div]
    rw [hmul_id, hk]
  rw [nonlinearHalfTime_eq_add_nonlinearArcTime hp hu₀ hdom huEll.le hle, h_eq]

/-- Strict decrease of `nonlinearHalfTime p lam` in `u₀` (`LGMHZ_25` (2.5), (2.10), (2.11)):
for `1 < p`, `nonlinearHalfTime p lam` is strictly decreasing on
`{u₀ > 0 | 0 ≤ lam ∨ u_ho < u₀}`. -/
theorem strictAntiOn_nonlinearHalfTime {p lam : ℝ} (hp : 1 < p) :
    StrictAntiOn (nonlinearHalfTime p lam)
      {u₀ : ℝ | 0 < u₀ ∧ (0 ≤ lam ∨ homoclinicPeak p lam < u₀)} := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hi₁ := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₁.1 hu₁.2 le_rfl zero_le_one
  have hi₂ := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₂.1 hu₂.2 le_rfl zero_le_one
  rw [nonlinearHalfTime_def, nonlinearHalfTime_def, ← sub_pos,
    ← intervalIntegral.integral_sub hi₁ hi₂]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi₁.sub hi₂) (fun s hs ↦ ?_) zero_lt_one
  have hK₁ : 0 < nonlinearKernel p lam u₁ s :=
    (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₁.1 hu₁.2) (by nlinarith [hs.1, hs.2])).trans_le
      (nonlinearKernel_lb_of_one_lt hp hu₁.1 (Ioo_subset_Icc_self hs))
  have hK_lt : nonlinearKernel p lam u₁ s < nonlinearKernel p lam u₂ s := by
    rw [nonlinearKernel_apply, nonlinearKernel_apply]
    have hpow : u₁ ^ (p - 1) < u₂ ^ (p - 1) := Real.rpow_lt_rpow hu₁.1.le hlt (sub_pos.mpr hp)
    have h1s : 0 < 1 - s ^ (p + 1) :=
      sub_pos.mpr (Real.rpow_lt_one hs.1.le hs.2 (by linarith))
    have hq1 : 0 < (2 : ℝ) / (p + 1) := div_pos (by norm_num) (by linarith)
    have hmul : 2 / (p + 1) * u₁ ^ (p - 1) * (1 - s ^ (p + 1)) <
        2 / (p + 1) * u₂ ^ (p - 1) * (1 - s ^ (p + 1)) := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hq1) h1s
    linarith
  exact sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr hK₁) (Real.sqrt_lt_sqrt hK₁.le hK_lt))

/-- Continuity of `nonlinearHalfTime p lam` on `{u₀ > 0 | 0 ≤ lam ∨ u_ho < u₀}`. -/
theorem continuousOn_nonlinearHalfTime {p lam : ℝ} (hp : 1 < p) :
    ContinuousOn (nonlinearHalfTime p lam)
      {u₀ : ℝ | 0 < u₀ ∧ (0 ≤ lam ∨ homoclinicPeak p lam < u₀)} := by
  let S : Set ℝ := {u₀ : ℝ | 0 < u₀ ∧ (0 ≤ lam ∨ homoclinicPeak p lam < u₀)}
  intro u₀ hu₀
  let C₀ : ℝ := (lam + 2 / (p + 1) * u₀ ^ (p - 1)) / 2
  have hC₀ : 0 < C₀ := half_pos (nonlinearKernel_peak_coeff_pos hp hu₀.1 hu₀.2)
  have hC_cont : ContinuousAt (fun u : ℝ ↦ lam + 2 / (p + 1) * u ^ (p - 1)) u₀ :=
    continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const u₀ (p - 1) (Or.inl hu₀.1.ne')))
  have hev : ∀ᶠ u in 𝓝[S] u₀, C₀ < lam + 2 / (p + 1) * u ^ (p - 1) :=
    (hC_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (half_lt_self (nonlinearKernel_peak_coeff_pos hp hu₀.1 hu₀.2)))
  rw [ContinuousWithinAt, nonlinearHalfTime_def]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ (Real.sqrt C₀)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹) ?_ ?_
    (intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu.1 hu.2 le_rfl zero_le_one
    rw [intervalIntegrable_iff] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hev] with u hu hCu
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hK_ge : C₀ * (1 - s ^ 2) ≤ nonlinearKernel p lam u s :=
      (mul_le_mul_of_nonneg_right hCu.le hs1.le).trans
        (nonlinearKernel_lb_of_one_lt hp hu.1 (Ioo_subset_Icc_self hs))
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← mul_inv, ← Real.sqrt_mul hC₀.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC₀ hs1)) (Real.sqrt_le_sqrt hK_ge)
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hK₀ : 0 < nonlinearKernel p lam u₀ s :=
      (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀.1 hu₀.2)
        (by nlinarith [hs.1, hs.2])).trans_le
        (nonlinearKernel_lb_of_one_lt hp hu₀.1 (Ioo_subset_Icc_self hs))
    have hcontK : ContinuousAt (fun u : ℝ ↦ nonlinearKernel p lam u s) u₀ := by
      simp only [nonlinearKernel_apply]
      exact continuousAt_const.add ((continuousAt_const.mul
        (Real.continuousAt_rpow_const u₀ (p - 1) (Or.inl hu₀.1.ne'))).mul continuousAt_const)
    exact ((hcontK.sqrt.inv₀ (Real.sqrt_pos.mpr hK₀).ne').tendsto).mono_left nhdsWithin_le_nhds

/-- Limit as `u₀ → +∞`: `nonlinearHalfTime p lam u₀ → 0` for all `lam : ℝ` (`(2.5)`, `(2.10)`,
`(2.11)`). -/
theorem tendsto_nonlinearHalfTime_atTop {p lam : ℝ} (hp : 1 < p) :
    Tendsto (nonlinearHalfTime p lam) atTop (𝓝 0) := by
  let C : ℝ → ℝ := fun u₀ ↦ lam + 2 / (p + 1) * u₀ ^ (p - 1)
  have hCt : Tendsto C atTop atTop :=
    tendsto_atTop_add_const_left _ lam <|
      (tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop (div_pos (by norm_num) (by linarith))
  have hupper : Tendsto (fun u₀ ↦ Real.pi / (2 * Real.sqrt (C u₀))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun u₀ ↦ Real.sqrt (C u₀)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp hCt
    have h2sq : Tendsto (fun u₀ ↦ 2 * Real.sqrt (C u₀)) atTop atTop :=
      hsq.const_mul_atTop (by norm_num)
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.pi)).mul (tendsto_inv_atTop_zero.comp h2sq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (max 0 (homoclinicPeak p lam))] with u₀ hu₀
    have hu : 0 < u₀ := (le_max_left _ _).trans_lt hu₀
    have hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀ :=
      Or.inr ((le_max_right _ _).trans_lt hu₀)
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu hdom le_rfl zero_le_one
    rw [nonlinearHalfTime_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop (max 0 (homoclinicPeak p lam)),
        hCt.eventually_gt_atTop 0] with u₀ hu₀ hCu
    have hu : 0 < u₀ := (le_max_left _ _).trans_lt hu₀
    have hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀ :=
      Or.inr ((le_max_right _ _).trans_lt hu₀)
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu hdom le_rfl zero_le_one
    have hdom_i : IntervalIntegrable (fun s ↦ (Real.sqrt (C u₀))⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹)
        volume 0 1 := intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _
    rw [nonlinearHalfTime_def]
    calc ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹
        ≤ ∫ s in (0 : ℝ)..1, (Real.sqrt (C u₀))⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹ := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi hdom_i ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs hmem
          have hlt : s < 1 := lt_of_le_of_ne hmem.2 hs
          have h1 : 0 < 1 - s ^ 2 := by nlinarith [hmem.1, hlt]
          rw [← mul_inv, ← Real.sqrt_mul hCu.le]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hCu h1))
            (Real.sqrt_le_sqrt (nonlinearKernel_lb_of_one_lt hp hu ⟨hmem.1, hlt.le⟩))
      _ = Real.pi / (2 * Real.sqrt (C u₀)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_sq_01]
          ring

/-- Limit `T_𝒩(λ, u₀) → π / (2 √λ)` as `u₀ → 0⁺` when `λ > 0` (`(2.10)`). -/
theorem tendsto_nonlinearHalfTime_nhdsGT_zero {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    Tendsto (nonlinearHalfTime p lam) (𝓝[>] 0) (𝓝 (Real.pi / (2 * Real.sqrt lam))) := by
  have hval : ∫ s in (0 : ℝ)..1, (Real.sqrt (lam * (1 - s ^ 2)))⁻¹ =
      Real.pi / (2 * Real.sqrt lam) := by
    have heq : (∫ s in (0 : ℝ)..1, (Real.sqrt (lam * (1 - s ^ 2)))⁻¹) =
        (Real.sqrt lam)⁻¹ * ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [Real.sqrt_mul hlam.le, mul_inv]
    rw [heq, integral_inv_sqrt_one_sub_sq_01]
    ring
  rw [← hval]
  change Tendsto (fun u₀ ↦ ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹)
    (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, (Real.sqrt (lam * (1 - s ^ 2)))⁻¹))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ (Real.sqrt lam)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹) ?_ ?_
    (intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u₀ hu₀
    have hi :=
      intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀ (Or.inl hlam.le) le_rfl zero_le_one
    rw [intervalIntegrable_iff] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u₀ hu₀
    have hs1_nonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ 2 / (p + 1) * u₀ ^ (p - 1) := fun _ _ ↦ by
      have : 0 < p + 1 := by linarith
      have : 0 ≤ u₀ ^ (p - 1) := Real.rpow_nonneg hu₀.le _
      positivity
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hK_ge : lam * (1 - s ^ 2) ≤ nonlinearKernel p lam u₀ s :=
      (mul_le_mul_of_nonneg_right (by linarith [hs1_nonneg s hs]) hs1.le).trans
        (nonlinearKernel_lb_of_one_lt hp hu₀ (Ioo_subset_Icc_self hs))
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← mul_inv, ← Real.sqrt_mul hlam.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hlam hs1)) (Real.sqrt_le_sqrt hK_ge)
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hpow : Tendsto (fun u₀ : ℝ ↦ u₀ ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hK : Tendsto (fun u₀ ↦ nonlinearKernel p lam u₀ s) (𝓝[>] 0) (𝓝 (lam * (1 - s ^ 2))) := by
      simpa [nonlinearKernel_apply] using
        tendsto_const_nhds.add ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
    exact (hK.sqrt).inv₀ (Real.sqrt_pos.mpr (mul_pos hlam hs1)).ne'

/-- Limit `T_𝒩(0, u₀) → +∞` as `u₀ → 0⁺` (`(2.11)`). -/
theorem tendsto_nonlinearHalfTime_zero_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (nonlinearHalfTime p 0) (𝓝[>] 0) atTop := by
  have h1_pos : 0 < nonlinearHalfTime p 0 1 := by
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp zero_lt_one (Or.inl le_rfl)
      le_rfl zero_le_one
    rw [nonlinearHalfTime_def]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun s hs ↦ by
      have hK : 0 < nonlinearKernel p 0 1 s :=
        (mul_pos (nonlinearKernel_peak_coeff_pos hp zero_lt_one (Or.inl le_rfl))
          (by nlinarith [hs.1, hs.2])).trans_le
          (nonlinearKernel_lb_of_one_lt hp zero_lt_one (Ioo_subset_Icc_self hs))
      exact inv_pos.mpr (Real.sqrt_pos.mpr hK)) zero_lt_one
  have hscal : ∀ u₀ > 0, nonlinearHalfTime p 0 u₀ =
      (Real.sqrt (u₀ ^ (p - 1)))⁻¹ * nonlinearHalfTime p 0 1 := fun u₀ hu₀ ↦ by
    rw [nonlinearHalfTime_def, nonlinearHalfTime_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [nonlinearKernel_apply, zero_mul, zero_add, Real.one_rpow, mul_one]
    have hq_nn : 0 ≤ u₀ ^ (p - 1) := Real.rpow_nonneg hu₀.le _
    rw [show 2 / (p + 1) * u₀ ^ (p - 1) * (1 - s ^ (p + 1)) =
        u₀ ^ (p - 1) * (2 / (p + 1) * (1 - s ^ (p + 1))) by ring,
      Real.sqrt_mul hq_nn, mul_inv]
  have hpow : Tendsto (fun u₀ : ℝ ↦ (Real.sqrt (u₀ ^ (p - 1)))⁻¹) (𝓝[>] 0) atTop := by
    have hcont : Tendsto (fun u₀ : ℝ ↦ Real.sqrt (u₀ ^ (p - 1))) (𝓝[>] 0) (𝓝 0) := by
      have h0' :=
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (sub_pos.mpr hp).le)).sqrt.tendsto
      simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using h0'.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun u₀ : ℝ ↦ Real.sqrt (u₀ ^ (p - 1))) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem self_mem_nhdsWithin fun _ hu₀ ↦
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hu₀ _)⟩
    exact tendsto_inv_nhdsGT_zero.comp h0
  exact (Tendsto.atTop_mul_const h1_pos hpow).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hu₀ ↦ (hscal _ hu₀).symm)

/-- Blowup `T_𝒩(λ, u₀) → +∞` as `u₀ → u_ho⁺` when `λ < 0` (`(2.5)`). -/
theorem tendsto_nonlinearHalfTime_nhdsGT_homoclinicPeak {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    Tendsto (nonlinearHalfTime p lam) (𝓝[>] (homoclinicPeak p lam)) atTop := by
  have hho : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hq1 : 0 < p + 1 := by linarith
  have hA : 0 < -lam := neg_pos.mpr hlam
  rw [tendsto_atTop]
  intro M
  let α : ℝ := 1 / Real.sqrt (2 * (-lam))
  have hα : 0 < α := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  let r : ℝ := Real.exp (-(max M 0 / α + 1))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hlog : M ≤ α * (-Real.log r) := by
    rw [show -Real.log r = max M 0 / α + 1 by simp [r]]
    field_simp [hα.ne']; linarith [le_max_left M 0]
  let δ : ℝ → ℝ := fun u₀ ↦ lam + 2 / (p + 1) * u₀ ^ (p - 1)
  have hδ0 : δ (homoclinicPeak p lam) = 0 := by
    change lam + 2 / (p + 1) * homoclinicPeak p lam ^ (p - 1) = 0
    rw [homoclinicPeak_rpow_sub_one hp hlam]
    field_simp [hq1.ne']; ring
  have hδ_tend : Tendsto δ (𝓝[>] (homoclinicPeak p lam)) (𝓝 0) := by
    rw [← hδ0]
    exact (continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hho.ne')))).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hδ_tend.eventually (gt_mem_nhds (mul_pos hA (sq_pos_of_pos hr_pos)))]
    with u₀ hu₀ hδ_lt
  have hu₀_pos : 0 < u₀ := hho.trans hu₀
  have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀_pos (Or.inr hu₀) le_rfl zero_le_one
  have hr_mem : r ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hr_pos.le, hr_lt.le⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hr_mem))
    (hi.mono_set (uIcc_subset_uIcc hr_mem right_mem_uIcc))).symm
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..r, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹ :=
    intervalIntegral.integral_nonneg hr_pos.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hi_inv : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (2 * (-lam)))⁻¹ * s⁻¹) volume r 1 :=
    (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun s hs ↦ by
      rw [uIcc_of_le hr_lt.le] at hs; exact (hr_pos.trans_le hs.1).ne')).const_mul _
  have hmono : (∫ s in r..1, (Real.sqrt (2 * (-lam)))⁻¹ * s⁻¹) ≤
      ∫ s in r..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹ := by
    refine intervalIntegral.integral_mono_ae_restrict hr_lt.le hi_inv
      (hi.mono_set (uIcc_subset_uIcc hr_mem right_mem_uIcc)) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs hmem
    have hsoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos.trans_le hmem.1, lt_of_le_of_ne hmem.2 hs⟩
    have hKp : 0 < nonlinearKernel p lam u₀ s :=
      (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀))
        (by nlinarith [hsoo.1, hsoo.2])).trans_le
        (nonlinearKernel_lb_of_one_lt hp hu₀_pos (Ioo_subset_Icc_self hsoo))
    have hKub : nonlinearKernel p lam u₀ s ≤ δ u₀ + (-lam) * s ^ 2 := by
      rw [nonlinearKernel_apply]
      dsimp [δ]
      have hcoef : 0 ≤ 2 / (p + 1) * u₀ ^ (p - 1) := by positivity
      linarith [mul_nonneg hcoef (Real.rpow_nonneg hsoo.1.le (p + 1))]
    have hsr : Real.sqrt (2 * (-lam) * s ^ 2) = Real.sqrt (2 * (-lam)) * s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hsoo.1.le]
    rw [← mul_inv, ← hsr]
    exact inv_anti₀ (Real.sqrt_pos.mpr hKp) (Real.sqrt_le_sqrt <| by
      linarith [mul_le_mul_of_nonneg_left (show r ^ 2 ≤ s ^ 2 by nlinarith [hmem.1]) hA.le])
  have heval : ∫ s in r..1, (Real.sqrt (2 * (-lam)))⁻¹ * s⁻¹ =
      (Real.sqrt (2 * (-lam)))⁻¹ * (-Real.log r) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr_pos zero_lt_one,
      one_div, Real.log_inv]
  rw [nonlinearHalfTime_def]
  calc M ≤ α * (-Real.log r) := hlog
    _ = ∫ s in r..1, (Real.sqrt (2 * (-lam)))⁻¹ * s⁻¹ := by rw [heval]; dsimp [α]; ring
    _ ≤ ∫ s in r..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹ := hmono
    _ ≤ ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹ := by rw [hsplit]; linarith

/-- Exact limit `lim_{u_ℓ → 0⁺} T_𝒩(λ, 0, u_ℓ) = (π / √λ - h) / 2` for `λ > 0` and
`θ = h * √λ / 2 ∈ [0, π/2)` (`LGMHZ_25` eq. `(ii.16)`). -/
theorem tendsto_nonlinearAngleTime_nhdsGT_zero {p lam theta : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (htheta : theta ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    Tendsto (nonlinearAngleTime p lam theta) (𝓝[>] 0)
      (𝓝 ((Real.pi / 2 - theta) / Real.sqrt lam)) := by
  have hcos : 0 < Real.cos theta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, htheta.1], htheta.2⟩
  have htan_sq : Real.tan theta ^ 2 + 1 = (Real.cos theta ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have h1 := Real.sin_sq_add_cos_sq theta
    field_simp [hcos.ne']
    linarith
  have hval : (Real.sqrt lam)⁻¹ *
      ∫ s in (0 : ℝ)..1, (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2))⁻¹ =
      (Real.pi / 2 - theta) / Real.sqrt lam := by
    have heq_int : ∫ s in (0 : ℝ)..1, (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2))⁻¹ =
        Real.pi / 2 - theta := by
      let F : ℝ → ℝ := fun s ↦ Real.arcsin (Real.cos theta * s)
      have hF_cont : ContinuousOn F (Icc 0 1) :=
        (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)).continuousOn
      have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
          HasDerivAt F (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2))⁻¹ s := fun s hs ↦ by
        have hlt1 : Real.cos theta * s < 1 := by
          have := Real.cos_le_one theta; nlinarith [hs.1, hs.2]
        have hgt_neg1 : -1 < Real.cos theta * s := by nlinarith [hcos, hs.1]
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos theta * t) (Real.cos theta) s := by
          simpa using (hasDerivAt_id s).const_mul (Real.cos theta)
        refine ((Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne).comp s h1).congr_deriv ?_
        have harg : (Real.cos theta) ^ 2 * (Real.tan theta ^ 2 + 1 - s ^ 2) =
            1 - (Real.cos theta * s) ^ 2 := by
          rw [htan_sq]; field_simp [hcos.ne']
        have hsq : Real.cos theta * Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2) =
            Real.sqrt (1 - (Real.cos theta * s) ^ 2) := by
          calc Real.cos theta * Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2)
              = Real.sqrt (Real.cos theta ^ 2) * Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2) := by
                  rw [Real.sqrt_sq hcos.le]
            _ = Real.sqrt (Real.cos theta ^ 2 * (Real.tan theta ^ 2 + 1 - s ^ 2)) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
            _ = Real.sqrt (1 - (Real.cos theta * s) ^ 2) := by rw [harg]
        rw [mul_comm, one_div]
        have hpos : 0 < Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2) :=
          Real.sqrt_pos.mpr (by rw [htan_sq]; nlinarith [Real.cos_le_one theta, hs.1, hs.2])
        rw [← hsq]
        field_simp [hcos.ne', hpos.ne']
      have hint_base : IntervalIntegrable
          (fun s ↦ (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2))⁻¹) volume 0 1 := by
        refine intervalIntegrable_inv_sqrt_of_lb le_rfl zero_le_one le_rfl one_pos ?_ ?_
        · exact (continuousOn_const.add continuousOn_const).sub (continuousOn_id.pow 2)
        · intro s hs
          have h1 : 1 ≤ Real.tan theta ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
          nlinarith [hs.1, hs.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
        hF_deriv hint_base
      rw [hftc]
      simp only [F, mul_zero, Real.arcsin_zero, sub_zero, mul_one]
      have h1 : -(Real.pi / 2) ≤ Real.pi / 2 - theta := by linarith [htheta.2, Real.pi_pos]
      have h2 : Real.pi / 2 - theta ≤ Real.pi / 2 := by linarith [htheta.1]
      rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin h1 h2]
    rw [heq_int, inv_mul_eq_div]
  rw [← hval]
  have hF : nonlinearAngleTime p lam theta =
      fun uEll ↦ ∫ s in (0 : ℝ)..1, (Real.sqrt lam)⁻¹ *
        (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹ := by
    ext uEll
    rw [nonlinearAngleTime_def, ← intervalIntegral.integral_const_mul]
  rw [hF, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ (Real.sqrt lam)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹) ?_ ?_
    (intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with uEll huEll
    have hint_g : IntervalIntegrable (fun s ↦ (Real.sqrt lam)⁻¹ *
        (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹) volume 0 1 := by
      refine (intervalIntegrable_inv_sqrt_of_lb le_rfl zero_le_one le_rfl one_pos ?_ ?_).const_mul _
      · exact (continuousOn_const.sub (continuousOn_id.pow 2)).add
          (continuousOn_const.mul (continuousOn_const.sub
            (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))))
      · intro s hs
        have h1 : 0 ≤ Real.tan theta ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
          have hp1 : 0 < p + 1 := by linarith
          have hrp : 0 ≤ uEll ^ (p - 1) := Real.rpow_nonneg huEll.le _
          have hs1 : 0 ≤ 1 - s ^ (p + 1) :=
            sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2.le (by linarith))
          positivity
        linarith
    rw [intervalIntegrable_iff] at hint_g
    exact hint_g.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with uEll huEll
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hnonneg : 0 ≤ (Real.sqrt lam)⁻¹ * (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
        2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹ := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr hs1) (Real.sqrt_le_sqrt ?_))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have h1 : 0 ≤ Real.tan theta ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
      have hp1 : 0 < p + 1 := by linarith
      have hrp : 0 ≤ uEll ^ (p - 1) := Real.rpow_nonneg huEll.le _
      have hs1' : 0 ≤ 1 - s ^ (p + 1) :=
        sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2.le (by linarith))
      positivity
    linarith
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hpos : 0 < Real.tan theta ^ 2 + 1 - s ^ 2 := by
      have : 0 ≤ Real.tan theta ^ 2 := sq_nonneg _
      nlinarith [hs.1, hs.2]
    have hpow : Tendsto (fun uEll : ℝ ↦ uEll ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hden : Tendsto (fun uEll ↦ Real.tan theta ^ 2 + 1 - s ^ 2 +
        2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) (𝓝[>] 0)
        (𝓝 (Real.tan theta ^ 2 + 1 - s ^ 2)) := by
      simpa using tendsto_const_nhds.add (((tendsto_const_nhds.mul hpow).div_const _).mul
        tendsto_const_nhds)
    exact tendsto_const_nhds.mul ((hden.sqrt).inv₀ (Real.sqrt_pos.mpr hpos).ne')

theorem strictAntiOn_nonlinearAngleTime {p lam theta : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    StrictAntiOn (nonlinearAngleTime p lam theta) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hi : ∀ u ∈ Ioi (0 : ℝ), IntervalIntegrable
      (fun s ↦ (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
        2 * u ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹) volume 0 1 := fun u hu ↦ by
    refine intervalIntegrable_inv_sqrt_of_lb le_rfl zero_le_one le_rfl one_pos ?_ ?_
    · exact (continuousOn_const.sub (continuousOn_id.pow 2)).add
        (continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))))
    · intro s hs
      have h1 : 0 ≤ Real.tan theta ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 2 * u ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
        have hp1 : 0 < p + 1 := by linarith
        have hrp : 0 ≤ u ^ (p - 1) := Real.rpow_nonneg (mem_Ioi.mp hu).le _
        have hs1 : 0 ≤ 1 - s ^ (p + 1) :=
          sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2.le (by linarith))
        positivity
      linarith
  rw [nonlinearAngleTime_def, nonlinearAngleTime_def, ← sub_pos, ← mul_sub]
  refine mul_pos (inv_pos.mpr hsq) ?_
  rw [← intervalIntegral.integral_sub (hi u₁ hu₁) (hi u₂ hu₂)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hi u₁ hu₁).sub (hi u₂ hu₂))
    (fun s hs ↦ ?_) zero_lt_one
  have hD₁ : 0 < Real.tan theta ^ 2 + 1 - s ^ 2 +
      2 * u₁ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
    have h1 : 0 ≤ Real.tan theta ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * u₁ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
      have hp1 : 0 < p + 1 := by linarith
      have hrp : 0 ≤ u₁ ^ (p - 1) := Real.rpow_nonneg (mem_Ioi.mp hu₁).le _
      have hs1 : 0 ≤ 1 - s ^ (p + 1) :=
        sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2.le (by linarith))
      positivity
    nlinarith [hs.1, hs.2]
  have hD_lt : Real.tan theta ^ 2 + 1 - s ^ 2 +
      2 * u₁ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) <
      Real.tan theta ^ 2 + 1 - s ^ 2 +
      2 * u₂ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
    have hpow : u₁ ^ (p - 1) < u₂ ^ (p - 1) :=
      Real.rpow_lt_rpow (mem_Ioi.mp hu₁).le hlt (sub_pos.mpr hp)
    have hs1 : 0 < 1 - s ^ (p + 1) := sub_pos.mpr (Real.rpow_lt_one hs.1.le hs.2 (by linarith))
    have hc : 0 < 2 / (lam * (p + 1)) := div_pos (by norm_num) (mul_pos hlam (by linarith))
    have hmul : 2 * u₁ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) <
        2 * u₂ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hc) hs1
    linarith
  exact sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr hD₁) (Real.sqrt_lt_sqrt hD₁.le hD_lt))

theorem tendsto_nonlinearAngleTime_atTop {p lam theta : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    Tendsto (nonlinearAngleTime p lam theta) atTop (𝓝 0) := by
  let C : ℝ → ℝ := fun uEll ↦ 2 * uEll ^ (p - 1) / (lam * (p + 1))
  have hCt : Tendsto C atTop atTop := by
    have : C = fun uEll ↦ (2 / (lam * (p + 1))) * uEll ^ (p - 1) := by ext u; dsimp [C]; ring
    rw [this]
    exact (tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop
      (div_pos (by norm_num) (mul_pos hlam (by linarith)))
  have hupper : Tendsto (fun uEll ↦ (Real.sqrt lam)⁻¹ * (Real.pi / (2 * Real.sqrt (C uEll))))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun uEll ↦ Real.sqrt (C uEll)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp hCt
    have h2sq : Tendsto (fun uEll ↦ 2 * Real.sqrt (C uEll)) atTop atTop :=
      hsq.const_mul_atTop (by norm_num)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      ((tendsto_const_nhds (x := Real.pi)).mul (tendsto_inv_atTop_zero.comp h2sq))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with uEll _
    rw [nonlinearAngleTime_def]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  · filter_upwards [eventually_gt_atTop 0, hCt.eventually_gt_atTop 0] with uEll hu hCu
    have hden_ge : ∀ s ∈ Ico (0 : ℝ) 1,
        C uEll * (1 - s ^ 2) ≤ Real.tan theta ^ 2 + 1 - s ^ 2 +
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := fun s hs ↦ by
      have h1 : C uEll * (1 - s ^ 2) ≤
          2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left (one_sub_sq_le_one_sub_rpow hp ⟨hs.1, hs.2.le⟩) hCu.le
      have h2 : 0 ≤ Real.tan theta ^ 2 := sq_nonneg _
      have h3 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      linarith
    have hi : IntervalIntegrable (fun s ↦ (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
        2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹) volume 0 1 :=
      intervalIntegrable_inv_sqrt_of_lb le_rfl zero_le_one le_rfl hCu
        ((continuousOn_const.sub (continuousOn_id.pow 2)).add
          (continuousOn_const.mul (continuousOn_const.sub
            (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
        (fun s hs ↦ hden_ge s ⟨hs.1.le, hs.2⟩)
    have hdom_i : IntervalIntegrable (fun s ↦ (Real.sqrt (C uEll))⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹)
        volume 0 1 := intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _
    rw [nonlinearAngleTime_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    calc ∫ s in (0 : ℝ)..1, (Real.sqrt (Real.tan theta ^ 2 + 1 - s ^ 2 +
            2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹
        ≤ ∫ s in (0 : ℝ)..1, (Real.sqrt (C uEll))⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹ := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi hdom_i ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs hmem
          have hlt : s < 1 := lt_of_le_of_ne hmem.2 hs
          have h1 : 0 < 1 - s ^ 2 := by nlinarith [hmem.1, hlt]
          rw [← mul_inv, ← Real.sqrt_mul hCu.le]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hCu h1))
            (Real.sqrt_le_sqrt (hden_ge s ⟨hmem.1, hlt⟩))
      _ = Real.pi / (2 * Real.sqrt (C uEll)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_sq_01]
          ring

end Papers.arxiv_2505_00431
