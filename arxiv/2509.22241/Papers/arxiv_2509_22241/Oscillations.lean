module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22241.Precession
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillatory Domain-Wall Motion Under Mixed Spin-Orbit Torque

Formalization of `DWcurrent.tex` (`arXiv:2509.22241v2`),
Section 5 (`\label{sec:oscillations}`, lines 590–703) of G. Theodorou and S. Komineas,
*Antiferromagnetic domain walls under spin-orbit torque*, under standard Lean axioms.

## Main declarations

- `hasDerivAt_neelSpherical_{tau,x}`, `hasDerivAt_deriv_neelSpherical_{tau,x}`,
  `isContinuumSigmaModelSOT_spherical_p2_p3_hasDerivAt_iff`,
  `isContinuumSigmaModelSOT_polarized_p2_p3_{iff,nonvacuity}`: `C²` chain-rule equivalence for
  `\label{eq:ThetaPhi_p2_p3}` (`DWcurrent.tex:604-605`) and tilted equilibrium witness.
- `polarized_p2_p3_tan_{iff,sq_eq}`, `strictMonoOn_polarizedCubicRhs`,
  `existsUnique_polarizedCubicRoot`, `existsUnique_polarizedCubicRoot_of_sq_lt_abs`,
  `polarized_p2_p3_antipodal_iff`: polarized-state classification, unique cubic
  root for `1 / 27 < β₃²` and `β₂² < |β₃|`, and antipodal pairing (`DWcurrent.tex:608-627`).
- `neelSpherical_add_pi_azimuth`, `isContinuumSigmaModelSOT_p2_p3_neg_beta2_{iff,hasDerivAt_iff}`:
  two-flavor sign-flip symmetry `β₂ ↦ -β₂`, `Φ ↦ Φ + π` (`DWcurrent.tex:665-670`).
- `eq28a_traveling_precessing_iff`, `isContinuumSigmaModelSOT_p2_p3_traveling_precessing_*`,
  `eq28b_residual_bound_of_precessionFreq`: reduced Eqs. `(28a)`–`(28b)` / `(31)`
  (`\label{eq:oscillating_force}`, `DWcurrent.tex:604-605, 684`) and azimuthal residual bound under
  `α ω - β₃ = 0`.
- `oscillatingEffectiveVelocity`, `oscillatingVelocity`, `oscillatingPosition`,
  `virial_identity_eq31`, `virial_identity_eq31_neg_one`, `oscillatingEffectiveVelocity_of_virial`,
  `rescaled_eq31_ode_iff`, `abs_oscillatingEffectiveVelocity_sub_oscillatingVelocity_le`,
  `tendsto_oscillatingEffectiveVelocity_sub_oscillatingVelocity_atZero`: virial/rescaling
  derivation, `O(ω²)` bound, excursion endpoints, and periodicity
  (`Eq. (32)`, `DWcurrent.tex:689`).
- `isContinuumSigmaModelSOT_spherical_p2_p3_dm_iff`,
  `not_forall_isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing`: DM-coupled mixed-SOT
  spherical PDE and no-go for traveling-precessing waves under `λ ≠ 0` (`DWcurrent.tex:700-701`).
-/

public section

namespace Papers.arxiv_2509_22241

open Filter MeasureTheory Topology

/-! ### Coupled spherical PDE and `HasDerivAt` chain rule -/

/-- First-order time chain rule for `τ ↦ neelSpherical (Θ x τ) (Φ x τ)`. -/
theorem hasDerivAt_neelSpherical_tau {Θ Φ : ℝ → ℝ → ℝ} {Θ_t Φ_t x τ : ℝ}
    (hΘ : HasDerivAt (fun s ↦ Θ x s) Θ_t τ) (hΦ : HasDerivAt (fun s ↦ Φ x s) Φ_t τ) :
    HasDerivAt (fun s ↦ neelSpherical (Θ x s) (Φ x s))
      (nDotSpherical (Θ x τ) (Φ x τ) Θ_t Φ_t) τ := hasDerivAt_neelSpherical hΘ hΦ

/-- Second-order time chain rule for `τ ↦ deriv (fun s ↦ neelSpherical (Θ x s) (Φ x s)) τ`. -/
theorem hasDerivAt_deriv_neelSpherical_tau {Θ Φ : ℝ → ℝ → ℝ} {Θ_t Φ_t : ℝ → ℝ}
    {Θ_tt Φ_tt x τ : ℝ} (hΘ : ∀ t, HasDerivAt (fun s ↦ Θ x s) (Θ_t t) t)
    (hΘ' : HasDerivAt Θ_t Θ_tt τ) (hΦ : ∀ t, HasDerivAt (fun s ↦ Φ x s) (Φ_t t) t)
    (hΦ' : HasDerivAt Φ_t Φ_tt τ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ neelSpherical (Θ x s) (Φ x s)) t)
      (nDDotSpherical (Θ x τ) (Φ x τ) (Θ_t τ) Θ_tt (Φ_t τ) Φ_tt) τ := by
  rw [show (fun t ↦ deriv (fun s ↦ neelSpherical (Θ x s) (Φ x s)) t) =
      fun t ↦ nDotSpherical (Θ x t) (Φ x t) (Θ_t t) (Φ_t t) from
    funext fun t ↦ (hasDerivAt_neelSpherical (hΘ t) (hΦ t)).deriv]
  exact hasDerivAt_nDotSpherical (hΘ τ) hΘ' (hΦ τ) hΦ'

/-- First-order spatial chain rule for `x ↦ neelSpherical (Θ x τ) (Φ x τ)`. -/
theorem hasDerivAt_neelSpherical_x {Θ Φ : ℝ → ℝ → ℝ} {Θ_x Φ_x x τ : ℝ}
    (hΘ : HasDerivAt (fun z ↦ Θ z τ) Θ_x x) (hΦ : HasDerivAt (fun z ↦ Φ z τ) Φ_x x) :
    HasDerivAt (fun z ↦ neelSpherical (Θ z τ) (Φ z τ))
      (nDotSpherical (Θ x τ) (Φ x τ) Θ_x Φ_x) x := hasDerivAt_neelSpherical hΘ hΦ

/-- Second-order spatial chain rule for `x ↦ deriv (fun z ↦ neelSpherical (Θ z τ) (Φ z τ)) x`. -/
theorem hasDerivAt_deriv_neelSpherical_x {Θ Φ : ℝ → ℝ → ℝ} {Θ_x Φ_x : ℝ → ℝ}
    {Θ_xx Φ_xx x τ : ℝ} (hΘ : ∀ y, HasDerivAt (fun z ↦ Θ z τ) (Θ_x y) y)
    (hΘ' : HasDerivAt Θ_x Θ_xx x) (hΦ : ∀ y, HasDerivAt (fun z ↦ Φ z τ) (Φ_x y) y)
    (hΦ' : HasDerivAt Φ_x Φ_xx x) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ neelSpherical (Θ z τ) (Φ z τ)) y)
      (nDDotSpherical (Θ x τ) (Φ x τ) (Θ_x x) Θ_xx (Φ_x x) Φ_xx) x := by
  rw [show (fun y ↦ deriv (fun z ↦ neelSpherical (Θ z τ) (Φ z τ)) y) =
      fun y ↦ nDotSpherical (Θ y τ) (Φ y τ) (Θ_x y) (Φ_x y) from
    funext fun y ↦ (hasDerivAt_neelSpherical (hΘ y) (hΦ y)).deriv]
  exact hasDerivAt_nDotSpherical (hΘ x) hΘ' (hΦ x) hΦ'

/-- Exact `HasDerivAt` chain-rule equivalence between the continuum `σ`-model PDE with
`β p̂ = β₂ ê₂ + β₃ ê₃` and the coupled spherical angle PDE system. -/
theorem isContinuumSigmaModelSOT_spherical_p2_p3_hasDerivAt_iff
    {α β₂ β₃ x τ Θ_tt Φ_tt Θ_xx Φ_xx : ℝ} {Θ Φ : ℝ → ℝ → ℝ} {Θ_t Φ_t Θ_x Φ_x : ℝ → ℝ}
    (hΘ_t : ∀ t, HasDerivAt (fun s ↦ Θ x s) (Θ_t t) t) (hΘ_tt : HasDerivAt Θ_t Θ_tt τ)
    (hΦ_t : ∀ t, HasDerivAt (fun s ↦ Φ x s) (Φ_t t) t) (hΦ_tt : HasDerivAt Φ_t Φ_tt τ)
    (hΘ_x : ∀ y, HasDerivAt (fun z ↦ Θ z τ) (Θ_x y) y) (hΘ_xx : HasDerivAt Θ_x Θ_xx x)
    (hΦ_x : ∀ y, HasDerivAt (fun z ↦ Φ z τ) (Φ_x y) y) (hΦ_xx : HasDerivAt Φ_x Φ_xx x) :
    let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ y t) (Φ y t)
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3) (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) ↔
    (Θ_tt - Θ_xx + α * Θ_t τ +
        (1 + Φ_x x ^ 2 - Φ_t τ ^ 2) * Real.sin (Θ x τ) * Real.cos (Θ x τ) =
      β₂ * Real.cos (Φ x τ)) ∧
    (Real.sin (Θ x τ) * (Φ_tt - Φ_xx + α * Φ_t τ - β₃) +
        2 * Real.cos (Θ x τ) * (Θ_t τ * Φ_t τ - Θ_x x * Φ_x x) =
      -β₂ * Real.cos (Θ x τ) * Real.sin (Φ x τ)) := by
  intro n
  rw [(hasDerivAt_neelSpherical_tau (hΘ_t τ) (hΦ_t τ)).deriv,
    (hasDerivAt_deriv_neelSpherical_tau hΘ_t hΘ_tt hΦ_t hΦ_tt).deriv,
    (hasDerivAt_neelSpherical_x (hΘ_x x) (hΦ_x x)).deriv,
    (hasDerivAt_deriv_neelSpherical_x hΘ_x hΘ_xx hΦ_x hΦ_xx).deriv]
  exact isContinuumSigmaModelSOT_spherical_p2_p3_iff α β₂ β₃ (Θ x τ) (Φ x τ) (Θ_t τ) Θ_tt
    (Φ_t τ) Φ_tt (Θ_x x) Θ_xx (Φ_x x) Φ_xx

/-- Characterization of uniform equilibria of the coupled spherical PDE. -/
theorem isContinuumSigmaModelSOT_polarized_p2_p3_iff (α β₂ β₃ Θ₀ Φ₀ : ℝ) :
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3) (neelSpherical Θ₀ Φ₀) 0 0 0 0 ↔
      Real.sin Θ₀ * Real.cos Θ₀ = β₂ * Real.cos Φ₀ ∧
        Real.sin Θ₀ * β₃ = β₂ * Real.cos Θ₀ * Real.sin Φ₀ := by
  have h := isContinuumSigmaModelSOT_spherical_p2_p3_iff α β₂ β₃ Θ₀ Φ₀ 0 0 0 0 0 0 0 0
  rw [show nDotSpherical Θ₀ Φ₀ 0 0 = 0 by simp [nDotSpherical_def],
    show nDDotSpherical Θ₀ Φ₀ 0 0 0 0 = 0 by simp [nDDotSpherical_def]] at h
  rw [h]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Non-vacuity witness for the coupled `(β₂ ê₂ + β₃ ê₃)` PDE: `α = 1`, `β₂ = 1 / √2`,
`β₃ = 1 / 2`, `Θ₀ = π / 4`, `Φ₀ = π / 4`. -/
theorem isContinuumSigmaModelSOT_polarized_p2_p3_nonvacuity :
    ∃ (α β₂ β₃ Θ₀ Φ₀ : ℝ),
      0 < α ∧ 0 < β₂ ∧ 0 < β₃ ∧ Real.sin Θ₀ ≠ 0 ∧ Real.cos Θ₀ ≠ 0 ∧
      let n : ℝ → ℝ → Vec3 := fun _ _ ↦ neelSpherical Θ₀ Φ₀
      (∀ x τ, dot3 (n x τ) (n x τ) = 1) ∧
      (∀ x τ, IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3) (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x)) ∧
      (0 - 0 + α * 0 + (1 + 0 ^ 2 - 0 ^ 2) * Real.sin Θ₀ * Real.cos Θ₀ = β₂ * Real.cos Φ₀) ∧
      (Real.sin Θ₀ * (0 - 0 + α * 0 - β₃) + 2 * Real.cos Θ₀ * (0 * 0 - 0 * 0) =
        -β₂ * Real.cos Θ₀ * Real.sin Φ₀) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have heq1 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) =
      (1 / Real.sqrt 2) * Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; field_simp [hne]; nlinarith
  have heq2 : Real.sin (Real.pi / 4) * (-(1 / 2 : ℝ)) =
      -(1 / Real.sqrt 2) * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; field_simp [hne]
  refine ⟨1, 1 / Real.sqrt 2, 1 / 2, Real.pi / 4, Real.pi / 4, one_pos, by positivity,
    by positivity, by rw [Real.sin_pi_div_four]; positivity,
    by rw [Real.cos_pi_div_four]; positivity, fun _ _ ↦ dot3_neelSpherical_self _ _,
    fun x τ ↦ (isContinuumSigmaModelSOT_spherical_p2_p3_hasDerivAt_iff
      (fun t ↦ hasDerivAt_const t _) (hasDerivAt_const τ 0) (fun t ↦ hasDerivAt_const t _)
      (hasDerivAt_const τ 0) (fun y ↦ hasDerivAt_const y _) (hasDerivAt_const x 0)
      (fun y ↦ hasDerivAt_const y _) (hasDerivAt_const x 0)).mpr
        ⟨by simpa using heq1, by simpa using heq2⟩,
    by simpa using heq1, by simpa using heq2⟩

/-! ### Polarized-state classification (`\label{eq:oscillating_polarized}` and
`\label{eq:oscillating_polarized_theta}`) -/

/-- Equivalence between uniform equilibrium equations and `\label{eq:oscillating_polarized}`
when `cos Θ ≠ 0`. -/
theorem polarized_p2_p3_tan_iff {β₂ β₃ Θ Φ : ℝ} (hcos : Real.cos Θ ≠ 0) :
    (Real.sin Θ * Real.cos Θ = β₂ * Real.cos Φ ∧
        Real.sin Θ * β₃ = β₂ * Real.cos Θ * Real.sin Φ) ↔
      (β₂ * Real.cos Φ = (1 / 2) * Real.sin (2 * Θ) ∧
        β₂ * Real.sin Φ = β₃ * Real.tan Θ) := by
  rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, mul_left_cancel₀ hcos (by field_simp [hcos]; linarith)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by
      have h := congrArg (Real.cos Θ * ·) h2; field_simp [hcos] at h; linarith⟩⟩

private lemma sin_two_mul_eq_two_tan_div (Θ : ℝ) :
    Real.sin (2 * Θ) = 2 * Real.tan Θ / (1 + Real.tan Θ ^ 2) := by
  by_cases hcos : Real.cos Θ = 0
  · rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos, hcos]; simp
  · have hden : 1 + Real.tan Θ ^ 2 = 1 / Real.cos Θ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
        Real.cos_sq_add_sin_sq]
    rw [Real.sin_two_mul, hden, Real.tan_eq_sin_div_cos]; field_simp [hcos]

/-- Eliminating `Φ` from `\label{eq:oscillating_polarized}` yields
`\label{eq:oscillating_polarized_theta}` and the cubic polynomial in `u = tan² Θ`. -/
theorem polarized_p2_p3_tan_sq_eq {β₂ β₃ Θ Φ : ℝ}
    (h1 : β₂ * Real.cos Φ = (1 / 2) * Real.sin (2 * Θ))
    (h2 : β₂ * Real.sin Φ = β₃ * Real.tan Θ) :
    (β₃ ^ 2 * Real.tan Θ ^ 2 + Real.tan Θ ^ 2 / (1 + Real.tan Θ ^ 2) ^ 2 = β₂ ^ 2) ∧
      (let u := Real.tan Θ ^ 2
       β₃ ^ 2 * u * (1 + u) ^ 2 + u = β₂ ^ 2 * (1 + u) ^ 2) := by
  have hhalf : (1 / 2) * Real.sin (2 * Θ) = Real.tan Θ / (1 + Real.tan Θ ^ 2) := by
    rw [sin_two_mul_eq_two_tan_div]; ring
  have hmain : β₃ ^ 2 * Real.tan Θ ^ 2 + Real.tan Θ ^ 2 / (1 + Real.tan Θ ^ 2) ^ 2 = β₂ ^ 2 := by
    have hsq : (β₂ * Real.cos Φ) ^ 2 + (β₂ * Real.sin Φ) ^ 2 = β₂ ^ 2 := by
      linear_combination β₂ ^ 2 * Real.cos_sq_add_sin_sq Φ
    rw [h1, h2, hhalf, div_pow] at hsq; linarith
  refine ⟨hmain, ?_⟩
  have hmul := congrArg (· * (1 + Real.tan Θ ^ 2) ^ 2) hmain
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (by positivity))] at hmul
  exact hmul

/-- For `1 / 27 < β₃²`, `u ↦ β₃² u + u / (1 + u)²` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_polarizedCubicRhs {β₃ : ℝ} (hβ₃ : 1 / 27 < β₃ ^ 2) :
    StrictMonoOn (fun u : ℝ ↦ β₃ ^ 2 * u + u / (1 + u) ^ 2) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha1 : (0 : ℝ) < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : (0 : ℝ) < 1 + b := by linarith [Set.mem_Ici.mp hb]
  have hden : 0 < (1 + a) ^ 2 * (1 + b) ^ 2 := by positivity
  have hdiff : (β₃ ^ 2 * b + b / (1 + b) ^ 2) - (β₃ ^ 2 * a + a / (1 + a) ^ 2) =
      (b - a) * (β₃ ^ 2 + (1 - a * b) / ((1 + a) ^ 2 * (1 + b) ^ 2)) := by
    field_simp [ha1.ne', hb1.ne']; ring
  have hbound : 27 * (a * b - 1) ≤ (1 + a) ^ 2 * (1 + b) ^ 2 := by
    by_cases h1 : a * b ≤ 1
    · linarith [hden]
    · push Not at h1
      set s := Real.sqrt (a * b)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = a * b := Real.sq_sqrt (by linarith)
      have h2s : 2 * s ≤ a + b := by
        have hsq : (2 * s) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b), hs2]
        nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
      have hpow4 : (1 + s) ^ 4 ≤ (1 + a) ^ 2 * (1 + b) ^ 2 := by
        have hsq' := pow_le_pow_left₀ (by positivity)
          (show (1 + s) ^ 2 ≤ (1 + a) * (1 + b) by nlinarith [hs2, h2s]) 2
        linarith [show ((1 + s) ^ 2) ^ 2 = (1 + s) ^ 4 by ring,
          show ((1 + a) * (1 + b)) ^ 2 = (1 + a) ^ 2 * (1 + b) ^ 2 by ring]
      have hpoly : 0 ≤ (1 + s) * (s - 2) ^ 2 * (s + 7) := by positivity
      have hid : (1 + s) ^ 4 - 27 * (s ^ 2 - 1) = (1 + s) * (s - 2) ^ 2 * (s + 7) := by ring
      nlinarith [hpow4, hpoly, hid, hs2]
  have hdiv : -(1 / 27 : ℝ) ≤ (1 - a * b) / ((1 + a) ^ 2 * (1 + b) ^ 2) := by
    rw [le_div_iff₀ hden]; linarith
  have hpos : 0 < (b - a) * (β₃ ^ 2 + (1 - a * b) / ((1 + a) ^ 2 * (1 + b) ^ 2)) :=
    mul_pos (sub_pos.mpr hab) (by linarith)
  linarith

/-- For `1 / 27 < β₃²`, Eq. `\label{eq:oscillating_polarized_theta}` has a unique nonnegative root
`u = tan² Θ`. -/
theorem existsUnique_polarizedCubicRoot {β₂ β₃ : ℝ} (hβ₃ : 1 / 27 < β₃ ^ 2) :
    ∃! u : ℝ, 0 ≤ u ∧ β₃ ^ 2 * u + u / (1 + u) ^ 2 = β₂ ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ β₃ ^ 2 * u + u / (1 + u) ^ 2
  have hβ₃pos : 0 < β₃ ^ 2 := by linarith
  let M : ℝ := β₂ ^ 2 / β₃ ^ 2
  have hM0 : 0 ≤ M := div_nonneg (sq_nonneg β₂) hβ₃pos.le
  have hfM : β₂ ^ 2 ≤ f M := by
    have h1 : β₃ ^ 2 * M = β₂ ^ 2 := mul_div_cancel₀ _ hβ₃pos.ne'
    have h2 : 0 ≤ M / (1 + M) ^ 2 := div_nonneg hM0 (sq_nonneg _)
    dsimp only [f]; linarith
  have hcont : ContinuousOn f (Set.Icc 0 M) :=
    (continuous_const.mul continuous_id).continuousOn.add <|
      continuousOn_id.div ((continuous_const.add continuous_id).pow 2).continuousOn fun u hu ↦
        pow_ne_zero 2 (by linarith [hu.1])
  obtain ⟨u, huIcc, hfu⟩ := intermediate_value_Icc hM0 hcont
    ⟨by simpa [f] using sq_nonneg β₂, hfM⟩
  exact ⟨u, ⟨huIcc.1, hfu⟩, fun v ⟨hv0, hfv⟩ ↦
    (strictMonoOn_polarizedCubicRhs hβ₃).injOn hv0 huIcc.1 (hfv.trans hfu.symm)⟩

/-- Small-current complement to `existsUnique_polarizedCubicRoot`: whenever `β₂² < |β₃|`,
Eq. `\label{eq:oscillating_polarized_theta}` still has a unique nonnegative root `u = tan² Θ`
(lying in `[0, 1]`). -/
theorem existsUnique_polarizedCubicRoot_of_sq_lt_abs {β₂ β₃ : ℝ} (hβ : β₂ ^ 2 < |β₃|) :
    ∃! u : ℝ, 0 ≤ u ∧ β₃ ^ 2 * u + u / (1 + u) ^ 2 = β₂ ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ β₃ ^ 2 * u + u / (1 + u) ^ 2
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    intro a ha b hb hab
    have ha1 : (0 : ℝ) < 1 + a := by linarith [ha.1]
    have hb1 : (0 : ℝ) < 1 + b := by linarith [hb.1]
    have hden : 0 < (1 + a) ^ 2 * (1 + b) ^ 2 := by positivity
    have hdiff : f b - f a =
        (b - a) * (β₃ ^ 2 + (1 - a * b) / ((1 + a) ^ 2 * (1 + b) ^ 2)) := by
      dsimp only [f]; field_simp [ha1.ne', hb1.ne']; ring
    have hab_lt : a * b < 1 := by
      have hmul : a * b ≤ a := mul_le_of_le_one_right ha.1 hb.2
      linarith [hb.2]
    have hpos : 0 < (b - a) * (β₃ ^ 2 + (1 - a * b) / ((1 + a) ^ 2 * (1 + b) ^ 2)) :=
      mul_pos (sub_pos.mpr hab) (add_pos_of_nonneg_of_pos (sq_nonneg β₃)
        (div_pos (sub_pos.mpr hab_lt) hden))
    linarith
  have hf1 : β₂ ^ 2 < f 1 := by
    have hsq : |β₃| ^ 2 = β₃ ^ 2 := sq_abs β₃
    have hnn : 0 ≤ (|β₃| - 1 / 2) ^ 2 := sq_nonneg _
    dsimp only [f]
    linarith [show (|β₃| - 1 / 2) ^ 2 = |β₃| ^ 2 - |β₃| + 1 / 4 by ring,
      show β₃ ^ 2 * 1 + 1 / (1 + 1 : ℝ) ^ 2 = β₃ ^ 2 + 1 / 4 by norm_num]
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_const.mul continuous_id).continuousOn.add <|
      continuousOn_id.div ((continuous_const.add continuous_id).pow 2).continuousOn fun u hu ↦
        pow_ne_zero 2 (by linarith [hu.1])
  obtain ⟨u, huIcc, hfu⟩ := intermediate_value_Icc zero_le_one hcont
    ⟨by simpa [f] using sq_nonneg β₂, hf1.le⟩
  refine ⟨u, ⟨huIcc.1, hfu⟩, fun v ⟨hv0, hfv⟩ ↦ ?_⟩
  have hv_le : v ≤ 1 := by
    by_contra hv1
    push Not at hv1
    have h4v : 0 < 4 * v := by linarith
    have hdenv : 0 < (1 + v) ^ 2 := sq_pos_of_pos (by linarith)
    have hfrac : 1 / (4 * v) ≤ v / (1 + v) ^ 2 := by
      rw [div_le_div_iff₀ h4v hdenv]
      linarith [show v * (4 * v) - 1 * (1 + v) ^ 2 = (v - 1) * (3 * v + 1) by ring,
        mul_nonneg (by linarith : 0 ≤ v - 1) (by linarith : 0 ≤ 3 * v + 1)]
    have hsq : |β₃| ^ 2 = β₃ ^ 2 := sq_abs β₃
    have hmul : 4 * v * (β₃ ^ 2 * v + 1 / (4 * v) - |β₃|) = (2 * |β₃| * v - 1) ^ 2 := by
      rw [mul_sub, mul_add, one_div, mul_inv_cancel₀ h4v.ne', ← hsq]
      ring
    have hneg : 4 * v * (β₃ ^ 2 * v + 1 / (4 * v) - |β₃|) < 0 :=
      mul_neg_of_pos_of_neg h4v (by linarith)
    linarith [sq_nonneg (2 * |β₃| * v - 1)]
  exact hmono.injOn ⟨hv0, hv_le⟩ huIcc (hfv.trans hfu.symm)

/-- Polarized equilibria occur in antipodal pairs `(Θ_P, Φ_P)` and `(π - Θ_P, π + Φ_P)`. -/
theorem polarized_p2_p3_antipodal_iff (α β₂ β₃ Θ_P Φ_P : ℝ) :
    (IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3)
        (neelSpherical (Real.pi - Θ_P) (Real.pi + Φ_P)) 0 0 0 0 ↔
      IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3)
        (neelSpherical Θ_P Φ_P) 0 0 0 0) ∧
    neelSpherical (Real.pi - Θ_P) (Real.pi + Φ_P) = -neelSpherical Θ_P Φ_P :=
  ⟨by rw [isContinuumSigmaModelSOT_polarized_p2_p3_iff,
        isContinuumSigmaModelSOT_polarized_p2_p3_iff, add_comm Real.pi Φ_P, Real.sin_pi_sub,
        Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩,
    by rw [add_comm Real.pi Φ_P]; exact neelSpherical_pi_sub_add_pi Θ_P Φ_P⟩

/-! ### Two-flavor sign-flip symmetry `β₂ ↦ -β₂`, `Φ ↦ Φ + π` -/

/-- Rotating `Φ` by `π` negates the in-plane components of `neelSpherical` and preserves `n₃`. -/
theorem neelSpherical_add_pi_azimuth (Θ Φ : ℝ) :
    neelSpherical Θ (Φ + Real.pi) =
      ![-(neelSpherical Θ Φ 0), -(neelSpherical Θ Φ 1), neelSpherical Θ Φ 2] := by
  apply vec3_ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Two-flavor symmetry: `β₂ ↦ -β₂` transforms solutions by `(Θ, Φ) ↦ (Θ, Φ + π)`. -/
theorem isContinuumSigmaModelSOT_p2_p3_neg_beta2_iff
    (α β₂ β₃ Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx : ℝ) :
    IsContinuumSigmaModelSOT 0 α 1 ((-β₂) • e2 + β₃ • e3)
      (neelSpherical Θ (Φ + Real.pi)) (nDotSpherical Θ (Φ + Real.pi) Θ_t Φ_t)
      (nDDotSpherical Θ (Φ + Real.pi) Θ_t Θ_tt Φ_t Φ_tt)
      (nDotSpherical Θ (Φ + Real.pi) Θ_x Φ_x)
      (nDDotSpherical Θ (Φ + Real.pi) Θ_x Θ_xx Φ_x Φ_xx) ↔
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3)
      (neelSpherical Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t)
      (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt)
      (nDotSpherical Θ Φ Θ_x Φ_x) (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx) := by
  rw [isContinuumSigmaModelSOT_spherical_p2_p3_iff, isContinuumSigmaModelSOT_spherical_p2_p3_iff,
    Real.cos_add_pi, Real.sin_add_pi]; simp

/-- `HasDerivAt` version of the two-flavor sign-flip symmetry `β₂ ↦ -β₂`, `Φ ↦ Φ + π`. -/
theorem isContinuumSigmaModelSOT_p2_p3_neg_beta2_hasDerivAt_iff
    {α β₂ β₃ x τ Θ_tt Φ_tt Θ_xx Φ_xx : ℝ} {Θ Φ : ℝ → ℝ → ℝ} {Θ_t Φ_t Θ_x Φ_x : ℝ → ℝ}
    (hΘ_t : ∀ t, HasDerivAt (fun s ↦ Θ x s) (Θ_t t) t) (hΘ_tt : HasDerivAt Θ_t Θ_tt τ)
    (hΦ_t : ∀ t, HasDerivAt (fun s ↦ Φ x s) (Φ_t t) t) (hΦ_tt : HasDerivAt Φ_t Φ_tt τ)
    (hΘ_x : ∀ y, HasDerivAt (fun z ↦ Θ z τ) (Θ_x y) y) (hΘ_xx : HasDerivAt Θ_x Θ_xx x)
    (hΦ_x : ∀ y, HasDerivAt (fun z ↦ Φ z τ) (Φ_x y) y) (hΦ_xx : HasDerivAt Φ_x Φ_xx x) :
    let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ y t) (Φ y t)
    let n' : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ y t) (Φ y t + Real.pi)
    IsContinuumSigmaModelSOT 0 α 1 ((-β₂) • e2 + β₃ • e3) (n' x τ)
      (deriv (fun t ↦ n' x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n' x s) t) τ)
      (deriv (fun y ↦ n' y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n' z τ) y) x) ↔
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3) (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  intro n n'
  have h1 := isContinuumSigmaModelSOT_spherical_p2_p3_hasDerivAt_iff
    (α := α) (β₂ := -β₂) (β₃ := β₃) (x := x) (τ := τ) (Θ := Θ) (Φ := fun y t ↦ Φ y t + Real.pi)
    hΘ_t hΘ_tt (fun t ↦ (hΦ_t t).add_const Real.pi) hΦ_tt
    hΘ_x hΘ_xx (fun y ↦ (hΦ_x y).add_const Real.pi) hΦ_xx
  have h2 := isContinuumSigmaModelSOT_spherical_p2_p3_hasDerivAt_iff
    (α := α) (β₂ := β₂) (β₃ := β₃) (x := x) (τ := τ)
    (Θ := Θ) (Φ := Φ) hΘ_t hΘ_tt hΦ_t hΦ_tt hΘ_x hΘ_xx hΦ_x hΦ_xx
  dsimp only [n, n']; dsimp only at h1 h2; rw [h1, h2, Real.cos_add_pi, Real.sin_add_pi]; simp

/-! ### Reduced ODE under `Φ = ω τ` and `Θ = Θ_w(x - v τ)` -/

/-- Equivalence between `\label{eq:Theta_p2_p3}` under `Φ = ω τ`, `Θ = Θ_w(x - v τ)` and
`\label{eq:oscillating_force}`. -/
theorem eq28a_traveling_precessing_iff (α β₂ v ω τ Θ_w Θ_w' Θ_w'' : ℝ) :
    (v ^ 2 * Θ_w'' - Θ_w'' + α * (-v * Θ_w') +
        (1 + 0 ^ 2 - ω ^ 2) * Real.sin Θ_w * Real.cos Θ_w = β₂ * Real.cos (ω * τ)) ↔
      (1 - v ^ 2) * Θ_w'' + α * v * Θ_w' - (1 - ω ^ 2) * Real.sin Θ_w * Real.cos Θ_w =
        -(β₂ * Real.cos (ω * τ)) := by
  constructor <;> intro h <;> linarith

/-- Algebraic reduction of the coupled `σ`-model PDE under `Φ = ω τ` and `Θ = Θ_w(x - v τ)`. -/
theorem isContinuumSigmaModelSOT_p2_p3_traveling_precessing_iff
    (α β₂ β₃ v ω τ Θ_w Θ_w' Θ_w'' : ℝ) :
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3)
      (neelSpherical Θ_w (ω * τ)) (nDotSpherical Θ_w (ω * τ) (-v * Θ_w') ω)
      (nDDotSpherical Θ_w (ω * τ) (-v * Θ_w') (v ^ 2 * Θ_w'') ω 0)
      (nDotSpherical Θ_w (ω * τ) Θ_w' 0) (nDDotSpherical Θ_w (ω * τ) Θ_w' Θ_w'' 0 0) ↔
    ((1 - v ^ 2) * Θ_w'' + α * v * Θ_w' - (1 - ω ^ 2) * Real.sin Θ_w * Real.cos Θ_w =
      -(β₂ * Real.cos (ω * τ))) ∧
    (Real.sin Θ_w * (α * ω - β₃) + 2 * Real.cos Θ_w * (-v * Θ_w' * ω) =
      -β₂ * Real.cos Θ_w * Real.sin (ω * τ)) := by
  rw [isContinuumSigmaModelSOT_spherical_p2_p3_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Full `HasDerivAt` chain-rule reduction of the coupled `σ`-model PDE for
`n(x, τ) = neelSpherical (Θ_w (x - v τ)) (ω τ)`. -/
theorem isContinuumSigmaModelSOT_p2_p3_traveling_precessing_hasDerivAt_iff
    {α β₂ β₃ v ω x τ : ℝ} {Θ_w Θ_w' Θ_w'' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ_w (Θ_w' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ_w' (Θ_w'' ξ) ξ) :
    let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ_w (y - v * t)) (ω * t)
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3) (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) ↔
    ((1 - v ^ 2) * Θ_w'' (x - v * τ) + α * v * Θ_w' (x - v * τ) -
        (1 - ω ^ 2) * Real.sin (Θ_w (x - v * τ)) * Real.cos (Θ_w (x - v * τ)) =
      -(β₂ * Real.cos (ω * τ))) ∧
    (Real.sin (Θ_w (x - v * τ)) * (α * ω - β₃) +
        2 * Real.cos (Θ_w (x - v * τ)) * (-v * Θ_w' (x - v * τ) * ω) =
      -β₂ * Real.cos (Θ_w (x - v * τ)) * Real.sin (ω * τ)) := by
  intro n
  have hΘ_t : ∀ t, HasDerivAt (fun s ↦ Θ_w (x - v * s)) (-v * Θ_w' (x - v * t)) t := fun t ↦
    ((hΘ (x - v * t)).comp t
      (by simpa using ((hasDerivAt_id t).const_mul v).const_sub x)).congr_deriv (by ring)
  have hΘ_tt : HasDerivAt (fun t ↦ -v * Θ_w' (x - v * t)) (v ^ 2 * Θ_w'' (x - v * τ)) τ :=
    (((hΘ' (x - v * τ)).comp τ
      (by simpa using ((hasDerivAt_id τ).const_mul v).const_sub x)).const_mul (-v)).congr_deriv
      (by ring)
  have hΘ_x : ∀ y, HasDerivAt (fun z ↦ Θ_w (z - v * τ)) (Θ_w' (y - v * τ)) y := fun y ↦ by
    convert (hΘ (y - v * τ)).comp y ((hasDerivAt_id y).sub_const (v * τ)) using 1 <;> [rfl; ring]
  have hΘ_xx : HasDerivAt (fun y ↦ Θ_w' (y - v * τ)) (Θ_w'' (x - v * τ)) x := by
    convert (hΘ' (x - v * τ)).comp x ((hasDerivAt_id x).sub_const (v * τ)) using 1 <;> [rfl; ring]
  have hΦ_t : ∀ t, HasDerivAt (fun s ↦ ω * s) ω t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ω
  have h := isContinuumSigmaModelSOT_spherical_p2_p3_hasDerivAt_iff
    (α := α) (β₂ := β₂) (β₃ := β₃) (x := x) (τ := τ)
    (Θ := fun y t ↦ Θ_w (y - v * t)) (Φ := fun _ t ↦ ω * t)
    hΘ_t hΘ_tt hΦ_t (hasDerivAt_const τ ω) hΘ_x hΘ_xx
    (fun y ↦ hasDerivAt_const y _) (hasDerivAt_const x 0)
  dsimp only [n]; dsimp only at h; rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Residual bound for `\label{eq:Phi_p2_p3}` under `α ω - β₃ = 0`. -/
theorem eq28b_residual_bound_of_precessionFreq {α β₂ β₃ v ω τ Θ_w Θ_w' : ℝ}
    (hbal : α * ω - β₃ = 0) :
    |(Real.sin Θ_w * (α * ω - β₃) + 2 * Real.cos Θ_w * (-v * Θ_w' * ω)) -
        (-β₂ * Real.cos Θ_w * Real.sin (ω * τ))| ≤
      2 * |v| * |Θ_w'| * |ω| + |β₂| * |ω| * |τ| := by
  rw [hbal, mul_zero, zero_add]
  have hcos : |Real.cos Θ_w| ≤ 1 := Real.abs_cos_le_one Θ_w
  have hsin : |Real.sin (ω * τ)| ≤ |ω * τ| := Real.abs_sin_le_abs
  have h1 : |2 * Real.cos Θ_w * (-v * Θ_w' * ω)| ≤ 2 * |v| * |Θ_w'| * |ω| := by
    rw [abs_mul, abs_mul, abs_two, abs_mul, abs_mul, abs_neg]
    have h1m : 2 * |Real.cos Θ_w| * (|v| * |Θ_w'| * |ω|) ≤ 2 * 1 * (|v| * |Θ_w'| * |ω|) := by
      gcongr
    linarith
  have h2 : |-β₂ * Real.cos Θ_w * Real.sin (ω * τ)| ≤ |β₂| * |ω| * |τ| := by
    rw [abs_mul, abs_mul, abs_neg]
    have hmul : |β₂| * |Real.cos Θ_w| * |Real.sin (ω * τ)| ≤ |β₂| * 1 * |ω * τ| := by gcongr
    rwa [mul_one, abs_mul, ← mul_assoc] at hmul
  linarith [abs_sub (2 * Real.cos Θ_w * (-v * Θ_w' * ω)) (-β₂ * Real.cos Θ_w * Real.sin (ω * τ))]

/-! ### Rescaled quasi-static velocity, oscillating velocity, and position -/

/-- Rescaled quasi-static velocity `v_eff(τ) = (π / (2 √(1 - ω²))) (β₂ / α) cos (ω τ)`. -/
noncomputable def oscillatingEffectiveVelocity (α β₂ ω τ : ℝ) : ℝ :=
  (Real.pi / (2 * Real.sqrt (1 - ω ^ 2))) * (β₂ / α) * Real.cos (ω * τ)

/-- Oscillating velocity `v(τ) = (π / 2) (β₂ / α) cos ((β₃ / α) τ)`. -/
noncomputable def oscillatingVelocity (α β₂ β₃ τ : ℝ) : ℝ :=
  (Real.pi / 2) * (β₂ / α) * Real.cos ((β₃ / α) * τ)

/-- Oscillating position `x(τ) = x₀ + (π β₂ / (2 β₃)) sin ((β₃ / α) τ)`. -/
noncomputable def oscillatingPosition (x0 α β₂ β₃ τ : ℝ) : ℝ :=
  x0 + (Real.pi * β₂ / (2 * β₃)) * Real.sin ((β₃ / α) * τ)

lemma oscillatingEffectiveVelocity_apply (α β₂ ω τ : ℝ) : oscillatingEffectiveVelocity α β₂ ω τ =
    (Real.pi / (2 * Real.sqrt (1 - ω ^ 2))) * (β₂ / α) * Real.cos (ω * τ) := by
  rw [oscillatingEffectiveVelocity]
lemma oscillatingEffectiveVelocity_def : oscillatingEffectiveVelocity = fun α β₂ ω τ : ℝ ↦
    (Real.pi / (2 * Real.sqrt (1 - ω ^ 2))) * (β₂ / α) * Real.cos (ω * τ) := by
  ext α β₂ ω τ; exact oscillatingEffectiveVelocity_apply α β₂ ω τ
lemma oscillatingVelocity_apply (α β₂ β₃ τ : ℝ) : oscillatingVelocity α β₂ β₃ τ =
    (Real.pi / 2) * (β₂ / α) * Real.cos ((β₃ / α) * τ) := by rw [oscillatingVelocity]
lemma oscillatingVelocity_def : oscillatingVelocity = fun α β₂ β₃ τ : ℝ ↦
    (Real.pi / 2) * (β₂ / α) * Real.cos ((β₃ / α) * τ) := by
  ext α β₂ β₃ τ; exact oscillatingVelocity_apply α β₂ β₃ τ
lemma oscillatingPosition_apply (x0 α β₂ β₃ τ : ℝ) : oscillatingPosition x0 α β₂ β₃ τ =
    x0 + (Real.pi * β₂ / (2 * β₃)) * Real.sin ((β₃ / α) * τ) := by rw [oscillatingPosition]
lemma oscillatingPosition_def : oscillatingPosition = fun x0 α β₂ β₃ τ : ℝ ↦
    x0 + (Real.pi * β₂ / (2 * β₃)) * Real.sin ((β₃ / α) * τ) := by
  ext x0 α β₂ β₃ τ; exact oscillatingPosition_apply x0 α β₂ β₃ τ

@[simp] lemma oscillatingEffectiveVelocity_zero_freq {α : ℝ} (_hα : α ≠ 0) (β₂ τ : ℝ) :
    oscillatingEffectiveVelocity α β₂ 0 τ = (Real.pi / 2) * (β₂ / α) := by
  rw [oscillatingEffectiveVelocity_apply]; norm_num
@[simp] lemma oscillatingVelocity_zero {α : ℝ} (_hα : α ≠ 0) (β₂ β₃ : ℝ) :
    oscillatingVelocity α β₂ β₃ 0 = (Real.pi / 2) * (β₂ / α) := by
  rw [oscillatingVelocity_apply, mul_zero, Real.cos_zero, mul_one]
@[simp] lemma oscillatingPosition_zero {α β₃ : ℝ} (_hα : α ≠ 0) (_hβ₃ : β₃ ≠ 0) (x0 β₂ : ℝ) :
    oscillatingPosition x0 α β₂ β₃ 0 = x0 := by
  rw [oscillatingPosition_apply, mul_zero, Real.sin_zero, mul_zero, add_zero]
lemma oscillatingVelocity_mul {α : ℝ} (hα : α ≠ 0) (β₂ ω τ : ℝ) :
    oscillatingVelocity α β₂ (α * ω) τ = (Real.pi / 2) * (β₂ / α) * Real.cos (ω * τ) := by
  rw [oscillatingVelocity_apply, show (α * ω) / α * τ = ω * τ by field_simp [hα]]

/-- Exact virial identity for `\label{eq:oscillating_force}` at fixed `(ω, τ)`. -/
theorem virial_identity_eq31 {α β₂ v ω τ σ Θ_minus Θ_plus : ℝ}
    {Θ Θ' Θ'' : ℝ → ℝ} (hσ : σ ^ 2 = 1)
    (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hode : ∀ ξ, (1 - v ^ 2) * Θ'' ξ + α * v * Θ' ξ -
      (1 - ω ^ 2) * Real.sin (Θ ξ) * Real.cos (Θ ξ) = -β₂ * Real.cos (ω * τ))
    (hint : Integrable (fun ξ ↦ Θ' ξ ^ 2))
    (hbot_d : Tendsto Θ' atBot (𝓝 0)) (htop_d : Tendsto Θ' atTop (𝓝 0))
    (hbot : Tendsto Θ atBot (𝓝 Θ_minus)) (htop : Tendsto Θ atTop (𝓝 Θ_plus))
    (hdiff : Θ_plus - Θ_minus = σ * Real.pi) :
    α * v * ∫ ξ : ℝ, Θ' ξ ^ 2 = -β₂ * Real.cos (ω * τ) * (σ * Real.pi) := by
  let b := -β₂ * Real.cos (ω * τ)
  let G : ℝ → ℝ := fun ξ ↦
    (1 / 2) * (1 - v ^ 2) * Θ' ξ ^ 2 - (1 / 2) * (1 - ω ^ 2) * Real.sin (Θ ξ) ^ 2 - b * Θ ξ
  have hG : ∀ ξ, HasDerivAt G (-(α * v) * Θ' ξ ^ 2) ξ := fun ξ ↦ by
    have h2 : HasDerivAt (fun x ↦ (1 / 2) * (1 - ω ^ 2) * Real.sin (Θ x) ^ 2)
        ((1 - ω ^ 2) * Real.sin (Θ ξ) * Real.cos (Θ ξ) * Θ' ξ) ξ := by
      convert (((hΘ ξ).sin).fun_pow 2).const_mul ((1 / 2) * (1 - ω ^ 2)) using 1; ring
    convert ((((hΘ' ξ).fun_pow 2).const_mul ((1 / 2) * (1 - v ^ 2))).fun_sub h2).fun_sub
      ((hΘ ξ).const_mul b) using 1
    linear_combination -Θ' ξ * hode ξ
  have hlim (L : ℝ) (f : Filter ℝ) (hd : Tendsto Θ' f (𝓝 0)) (hL : Tendsto Θ f (𝓝 L)) :
      Tendsto G f (𝓝 (-(1 / 2) * (1 - ω ^ 2) * Real.sin L ^ 2 - b * L)) := by
    simpa [G] using (((hd.pow 2).const_mul ((1 / 2) * (1 - v ^ 2))).sub
      (((Real.continuous_sin.continuousAt.tendsto.comp hL).pow 2).const_mul
        ((1 / 2) * (1 - ω ^ 2)))).sub (hL.const_mul b)
  have hsin_sq : Real.sin Θ_plus ^ 2 = Real.sin Θ_minus ^ 2 := by
    rw [show Θ_plus = Θ_minus + σ * Real.pi by linarith]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp [Real.sin_add]
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hG (hint.const_mul (-(α * v)))
    (hlim Θ_minus atBot hbot_d hbot) (hlim Θ_plus atTop htop_d htop)
  rw [MeasureTheory.integral_const_mul, hsin_sq] at hftc
  linear_combination -hftc + b * hdiff

/-- Specialization of `virial_identity_eq31` to `σ = -1`, giving
`α v ∫ Θ'² = β₂ cos (ω τ) π`. -/
theorem virial_identity_eq31_neg_one {α β₂ v ω τ Θ_minus Θ_plus : ℝ} {Θ Θ' Θ'' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hode : ∀ ξ, (1 - v ^ 2) * Θ'' ξ + α * v * Θ' ξ -
      (1 - ω ^ 2) * Real.sin (Θ ξ) * Real.cos (Θ ξ) = -β₂ * Real.cos (ω * τ))
    (hint : Integrable (fun ξ ↦ Θ' ξ ^ 2))
    (hbot_d : Tendsto Θ' atBot (𝓝 0)) (htop_d : Tendsto Θ' atTop (𝓝 0))
    (hbot : Tendsto Θ atBot (𝓝 Θ_minus)) (htop : Tendsto Θ atTop (𝓝 Θ_plus))
    (hdiff : Θ_plus - Θ_minus = -Real.pi) :
    α * v * ∫ ξ : ℝ, Θ' ξ ^ 2 = β₂ * Real.cos (ω * τ) * Real.pi := by
  linarith [virial_identity_eq31 (σ := -1) (by norm_num) hΘ hΘ' hode hint
    hbot_d htop_d hbot htop (by simpa using hdiff)]

/-- Scaling relation `dwTheta σ 0 (precessingWallWidth ω) ξ = dwTheta σ 0 1 (√(1 - ω²) ξ)`. -/
theorem dwTheta_precessingWallWidth_eq_rescaled (σ ω ξ : ℝ) :
    dwTheta σ 0 (precessingWallWidth ω) ξ = dwTheta σ 0 1 (Real.sqrt (1 - ω ^ 2) * ξ) := by
  rw [dwTheta_def, dwTheta_def, precessingWallWidth_def]
  simp [sub_zero, one_div, mul_comm, mul_assoc]

/-- Exact `L²` norm `∫ (dwTheta σ 0 (precessingWallWidth ω))'² dξ = 2 √(1 - ω²)`
for `σ² = 1` and `ω² < 1`. -/
theorem integral_deriv_dwTheta_precessingWallWidth_sq {σ ω : ℝ}
    (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) :
    ∫ ξ : ℝ, deriv (dwTheta σ 0 (precessingWallWidth ω)) ξ ^ 2 = 2 * Real.sqrt (1 - ω ^ 2) := by
  have hpos : 0 < Real.sqrt (1 - ω ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hω)
  have hderiv_sq : (fun ξ : ℝ ↦ deriv (dwTheta σ 0 (precessingWallWidth ω)) ξ ^ 2) =
      fun ξ ↦ (1 / precessingWallWidth ω ^ 2) *
        (Real.cosh (ξ / precessingWallWidth ω))⁻¹ ^ 2 := funext fun ξ ↦ by
    rw [deriv_dwTheta (precessingWallWidth_ne_zero hω), sub_zero, mul_pow, div_pow, hσ, one_div]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp [neg_div]
  rw [hderiv_sq, MeasureTheory.integral_const_mul,
    integral_inv_cosh_sq_div (precessingWallWidth_ne_zero hω),
    abs_of_pos (precessingWallWidth_pos hω), precessingWallWidth_def]
  field_simp [hpos.ne']

/-- Quasi-static virial derivation of `oscillatingEffectiveVelocity` for `σ = -1` (`ω² < 1`). -/
theorem oscillatingEffectiveVelocity_of_virial {α β₂ v ω τ : ℝ} (hα : α ≠ 0) (hω : ω ^ 2 < 1)
    (hvir : α * v * ∫ ξ : ℝ, deriv (dwTheta (-1) 0 (precessingWallWidth ω)) ξ ^ 2 =
      β₂ * Real.cos (ω * τ) * Real.pi) :
    v = oscillatingEffectiveVelocity α β₂ ω τ := by
  rw [integral_deriv_dwTheta_precessingWallWidth_sq (by norm_num : (-1 : ℝ) ^ 2 = 1) hω] at hvir
  rw [oscillatingEffectiveVelocity_apply]
  field_simp [hα, (Real.sqrt_pos.mpr (sub_pos.mpr hω)).ne']; linarith

/-- Rescaling `Θ_w(ξ) = Θ_tilde(√(1 - ω²) ξ)` normalizes `\label{eq:oscillating_force}` and
yields `oscillatingEffectiveVelocity`. -/
theorem rescaled_eq31_ode_iff {α β₂ v ω τ Θ_tilde Θ_tilde' Θ_tilde'' : ℝ} (hω : ω ^ 2 < 1)
    (hα : α ≠ 0) :
    let s := Real.sqrt (1 - ω ^ 2)
    ((1 - v ^ 2) * ((1 - ω ^ 2) * Θ_tilde'') + α * v * (s * Θ_tilde') -
        (1 - ω ^ 2) * Real.sin Θ_tilde * Real.cos Θ_tilde = -β₂ * Real.cos (ω * τ) ↔
      (1 - v ^ 2) * Θ_tilde'' + (α / s) * v * Θ_tilde' - Real.sin Θ_tilde * Real.cos Θ_tilde =
        -(β₂ * Real.cos (ω * τ)) / (1 - ω ^ 2)) ∧
      ((Real.pi / 2) * (((β₂ * Real.cos (ω * τ)) / (1 - ω ^ 2)) / (α / s)) =
        oscillatingEffectiveVelocity α β₂ ω τ) := by
  intro s
  have h1ω : 0 < 1 - ω ^ 2 := sub_pos.mpr hω
  have hs : 0 < s := Real.sqrt_pos.mpr h1ω
  have hss : s ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt h1ω.le
  have hscaled : (1 - ω ^ 2) * ((1 - v ^ 2) * Θ_tilde'' + (α / s) * v * Θ_tilde' -
      Real.sin Θ_tilde * Real.cos Θ_tilde) = (1 - v ^ 2) * ((1 - ω ^ 2) * Θ_tilde'') +
      α * v * (s * Θ_tilde') - (1 - ω ^ 2) * Real.sin Θ_tilde * Real.cos Θ_tilde := by
    rw [← hss]; field_simp [hs.ne']
  refine ⟨⟨fun h ↦ mul_left_cancel₀ h1ω.ne' (by rw [hscaled, h]; field_simp [h1ω.ne']),
    fun h ↦ by have hm := congrArg ((1 - ω ^ 2) * ·) h; rw [hscaled] at hm
               rw [hm]; field_simp [h1ω.ne']⟩, ?_⟩
  rw [oscillatingEffectiveVelocity_apply, show Real.sqrt (1 - ω ^ 2) = s from rfl, ← hss]
  field_simp [hα, hs.ne']

/-- Exact agreement of `oscillatingEffectiveVelocity` and `oscillatingVelocity` at `ω = 0`. -/
theorem oscillatingEffectiveVelocity_eq_oscillatingVelocity_at_zero {α : ℝ} (hα : α ≠ 0)
    (β₂ τ : ℝ) :
    oscillatingEffectiveVelocity α β₂ 0 τ = oscillatingVelocity α β₂ 0 τ := by
  rw [oscillatingEffectiveVelocity_zero_freq hα, oscillatingVelocity_apply, zero_div, zero_mul,
    Real.cos_zero, mul_one]

/-- Explicit `O(ω²)` bound between `oscillatingEffectiveVelocity α β₂ ω τ` and
`oscillatingVelocity α β₂ (α * ω) τ` (`ω = β₃ / α`) for `ω² ≤ 1 / 2` and `α ≠ 0`. -/
theorem abs_oscillatingEffectiveVelocity_sub_oscillatingVelocity_le
    {α ω : ℝ} (hα : α ≠ 0) (hω : ω ^ 2 ≤ 1 / 2) (β₂ τ : ℝ) :
    |oscillatingEffectiveVelocity α β₂ ω τ - oscillatingVelocity α β₂ (α * ω) τ| ≤
      (Real.pi / 2) * |β₂ / α| * ω ^ 2 := by
  let r := Real.sqrt (1 - ω ^ 2)
  have hr_sq : r ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ge : (7 / 10 : ℝ) ≤ r := by
    by_contra hlt; have hlt' : r < 7 / 10 := not_le.mp hlt; nlinarith
  have hinv_le : |1 / r - 1| ≤ ω ^ 2 := by
    have hr1 : 1 + r ≠ 0 := by linarith
    rw [show 1 / r - 1 = ω ^ 2 / (r * (1 + r)) by field_simp [hr_pos.ne', hr1]; linarith [hr_sq],
      abs_of_nonneg (div_nonneg (sq_nonneg ω) (by linarith))]
    exact div_le_self (sq_nonneg ω) (by nlinarith)
  rw [oscillatingEffectiveVelocity_apply, oscillatingVelocity_mul hα,
    show (Real.pi / (2 * r)) * (β₂ / α) * Real.cos (ω * τ) -
      (Real.pi / 2) * (β₂ / α) * Real.cos (ω * τ) =
      (1 / r - 1) * ((Real.pi / 2) * (β₂ / α) * Real.cos (ω * τ)) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos two_pos)]
  have hmain : |1 / r - 1| * ((Real.pi / 2) * |β₂ / α| * |Real.cos (ω * τ)|) ≤
      ω ^ 2 * ((Real.pi / 2) * |β₂ / α| * 1) :=
    mul_le_mul hinv_le (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
      (by positivity) (sq_nonneg ω)
  linarith

/-- Continuity limit `oscillatingEffectiveVelocity α β₂ ω τ → oscillatingVelocity α β₂ 0 τ`
as `ω → 0` (`α ≠ 0`). -/
theorem tendsto_oscillatingEffectiveVelocity_atZero {α : ℝ} (hα : α ≠ 0) (β₂ τ : ℝ) :
    Tendsto (fun ω : ℝ ↦ oscillatingEffectiveVelocity α β₂ ω τ) (𝓝 0)
      (𝓝 (oscillatingVelocity α β₂ 0 τ)) := by
  rw [← oscillatingEffectiveVelocity_eq_oscillatingVelocity_at_zero hα]
  have hcont : ContinuousAt (fun ω : ℝ ↦
      (Real.pi / (2 * Real.sqrt (1 - ω ^ 2))) * (β₂ / α) * Real.cos (ω * τ)) 0 :=
    ((continuousAt_const.div (continuousAt_const.mul
      (continuous_const.sub (continuous_id.pow 2)).continuousAt.sqrt) (by norm_num)).mul
      continuousAt_const).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt
  simpa [oscillatingEffectiveVelocity_def] using hcont.tendsto

/-- Quadratic convergence
`oscillatingEffectiveVelocity α β₂ ω τ - oscillatingVelocity α β₂ (α * ω) τ → 0` as `ω → 0`. -/
theorem tendsto_oscillatingEffectiveVelocity_sub_oscillatingVelocity_atZero
    {α : ℝ} (hα : α ≠ 0) (β₂ τ : ℝ) :
    Tendsto (fun ω : ℝ ↦
        oscillatingEffectiveVelocity α β₂ ω τ - oscillatingVelocity α β₂ (α * ω) τ)
      (𝓝 0) (𝓝 0) := by
  have hlim : Tendsto (fun ω : ℝ ↦ (Real.pi / 2) * |β₂ / α| * ω ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x := (0 : ℝ))).pow 2).const_mul
      ((Real.pi / 2) * |β₂ / α|)).tendsto
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
    with ω hω
  simpa [Real.norm_eq_abs] using abs_oscillatingEffectiveVelocity_sub_oscillatingVelocity_le
    hα (by nlinarith [hω.1, hω.2]) β₂ τ

/-- Exact time derivative of `oscillatingPosition`. -/
theorem hasDerivAt_oscillatingPosition {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) (x0 β₂ τ : ℝ) :
    HasDerivAt (oscillatingPosition x0 α β₂ β₃) (oscillatingVelocity α β₂ β₃ τ) τ := by
  rw [oscillatingPosition_def, oscillatingVelocity_apply]
  have harg : HasDerivAt (fun t : ℝ ↦ (β₃ / α) * t) (β₃ / α) τ := by
    simpa using (hasDerivAt_id τ).const_mul (β₃ / α)
  exact (((Real.hasDerivAt_sin ((β₃ / α) * τ)).comp τ harg).const_mul
    (Real.pi * β₂ / (2 * β₃))).const_add x0 |>.congr_deriv (by field_simp [hα, hβ₃])

/-- Derivative form `deriv (oscillatingPosition x0 α β₂ β₃) τ = oscillatingVelocity α β₂ β₃ τ`. -/
theorem deriv_oscillatingPosition {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) (x0 β₂ τ : ℝ) :
    deriv (oscillatingPosition x0 α β₂ β₃) τ = oscillatingVelocity α β₂ β₃ τ :=
  (hasDerivAt_oscillatingPosition hα hβ₃ x0 β₂ τ).deriv

/-- Bounded excursion `|x(τ) - x₀| ≤ π |β₂| / (2 |β₃|)` for `α ≠ 0, β₃ ≠ 0`. -/
theorem abs_oscillatingPosition_sub_le {α β₃ : ℝ} (_hα : α ≠ 0) (_hβ₃ : β₃ ≠ 0) (x0 β₂ τ : ℝ) :
    |oscillatingPosition x0 α β₂ β₃ τ - x0| ≤ Real.pi * |β₂| / (2 * |β₃|) := by
  rw [oscillatingPosition_apply, add_sub_cancel_left, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_pos Real.pi_pos, show |(2 : ℝ)| = 2 by norm_num]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Interval confinement `x(τ) ∈ [x₀ - A, x₀ + A]` with `A = π |β₂| / (2 |β₃|)`. -/
theorem oscillatingPosition_mem_Icc {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) (x0 β₂ τ : ℝ) :
    oscillatingPosition x0 α β₂ β₃ τ ∈
      Set.Icc (x0 - Real.pi * |β₂| / (2 * |β₃|)) (x0 + Real.pi * |β₂| / (2 * |β₃|)) := by
  have h := abs_le.mp (abs_oscillatingPosition_sub_le hα hβ₃ x0 β₂ τ)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Uniform velocity bound `|v(τ)| ≤ (π / 2) |β₂ / α|` (`α ≠ 0`). -/
theorem abs_oscillatingVelocity_le {α : ℝ} (_hα : α ≠ 0) (β₂ β₃ τ : ℝ) :
    |oscillatingVelocity α β₂ β₃ τ| ≤ (Real.pi / 2) * |β₂ / α| := by
  rw [oscillatingVelocity_apply, abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos two_pos)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Exact attainment of extremal endpoints `x₀ ± π |β₂| / (2 |β₃|)` for `α ≠ 0, β₃ ≠ 0`. -/
theorem oscillatingPosition_attains_endpoints {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0)
    (x0 β₂ : ℝ) :
    (∃ τ_min : ℝ, oscillatingPosition x0 α β₂ β₃ τ_min = x0 - Real.pi * |β₂| / (2 * |β₃|)) ∧
    (∃ τ_max : ℝ, oscillatingPosition x0 α β₂ β₃ τ_max = x0 + Real.pi * |β₂| / (2 * |β₃|)) := by
  let a := Real.pi * β₂ / (2 * β₃)
  let τp := (Real.pi / 2) * (α / β₃)
  let τm := -(Real.pi / 2) * (α / β₃)
  have hp : oscillatingPosition x0 α β₂ β₃ τp = x0 + a := by
    rw [oscillatingPosition_apply,
      show (β₃ / α) * τp = Real.pi / 2 by dsimp [τp]; field_simp [hα, hβ₃],
      Real.sin_pi_div_two, mul_one]
  have hm : oscillatingPosition x0 α β₂ β₃ τm = x0 - a := by
    rw [oscillatingPosition_apply,
      show (β₃ / α) * τm = -(Real.pi / 2) by dsimp [τm]; field_simp [hα, hβ₃],
      Real.sin_neg, Real.sin_pi_div_two, mul_neg_one]; ring
  have hA : |a| = Real.pi * |β₂| / (2 * |β₃|) := by
    dsimp [a]; rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, show |(2 : ℝ)| =
      2 by norm_num]
  rcases le_total 0 a with ha | ha
  · exact ⟨⟨τm, by rw [hm, ← hA, abs_of_nonneg ha]⟩, ⟨τp, by rw [hp, ← hA, abs_of_nonneg ha]⟩⟩
  · exact ⟨⟨τp, by rw [hp, ← hA, abs_of_nonpos ha]; ring⟩,
      ⟨τm, by rw [hm, ← hA, abs_of_nonpos ha]; ring⟩⟩

/-- Strict positivity of the oscillation period `2 π |α / β₃|` for `α ≠ 0, β₃ ≠ 0`. -/
theorem oscillatingPeriod_pos {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) :
    0 < 2 * Real.pi * |α / β₃| :=
  mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr (div_ne_zero hα hβ₃))

private lemma mul_oscillatingPeriod {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) :
    (β₃ / α) * (2 * Real.pi * |α / β₃|) = 2 * Real.pi ∨
      (β₃ / α) * (2 * Real.pi * |α / β₃|) = -(2 * Real.pi) := by
  rcases le_total 0 (α / β₃) with h | h
  · left; rw [abs_of_nonneg h]; field_simp [hα, hβ₃]
  · right; rw [abs_of_nonpos h]; field_simp [hα, hβ₃]

/-- Periodicity of `oscillatingVelocity` with period `2 π |α / β₃|`. -/
theorem oscillatingVelocity_periodic {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) (β₂ : ℝ) :
    Function.Periodic (oscillatingVelocity α β₂ β₃) (2 * Real.pi * |α / β₃|) := fun τ ↦ by
  rw [oscillatingVelocity_apply, oscillatingVelocity_apply, mul_add]
  rcases mul_oscillatingPeriod hα hβ₃ with hp | hp
  · rw [hp, Real.cos_add_two_pi]
  · rw [hp, ← sub_eq_add_neg, Real.cos_sub_two_pi]

/-- Periodicity of `oscillatingPosition` with period `2 π |α / β₃|`. -/
theorem oscillatingPosition_periodic {α β₃ : ℝ} (hα : α ≠ 0) (hβ₃ : β₃ ≠ 0) (x0 β₂ : ℝ) :
    Function.Periodic (oscillatingPosition x0 α β₂ β₃) (2 * Real.pi * |α / β₃|) := fun τ ↦ by
  rw [oscillatingPosition_apply, oscillatingPosition_apply, mul_add]
  rcases mul_oscillatingPeriod hα hβ₃ with hp | hp
  · rw [hp, Real.sin_add_two_pi]
  · rw [hp, ← sub_eq_add_neg, Real.sin_sub_two_pi]

/-! ### DM-interaction breaking of mixed-SOT oscillating waves (`DWcurrent.tex:700-701`) -/

/-- Coupled spherical PDE equivalence with interfacial Dzyaloshinskii-Moriya coupling `lam` for
`β p̂ = β₂ ê₂ + β₃ ê₃`: the DM interaction adds `-2 λ Φ_x sin² Θ sin Φ` to Eq. `(28a)` and
`2 λ Θ_x sin Φ` inside the azimuthal bracket of Eq. `(28b)`. -/
theorem isContinuumSigmaModelSOT_spherical_p2_p3_dm_iff
    (lam α β₂ β₃ Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx : ℝ) :
    IsContinuumSigmaModelSOT lam α 1 (β₂ • e2 + β₃ • e3)
      (neelSpherical Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t)
      (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt)
      (nDotSpherical Θ Φ Θ_x Φ_x) (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx) ↔
    (Θ_tt - Θ_xx + α * Θ_t + (1 + Φ_x ^ 2 - Φ_t ^ 2) * Real.sin Θ * Real.cos Θ -
        2 * lam * Φ_x * Real.sin Θ ^ 2 * Real.sin Φ =
      β₂ * Real.cos Φ) ∧
    (Real.sin Θ * (Φ_tt - Φ_xx + α * Φ_t - β₃ + 2 * lam * Θ_x * Real.sin Φ) +
        2 * Real.cos Θ * (Θ_t * Φ_t - Θ_x * Φ_x) =
      -β₂ * Real.cos Θ * Real.sin Φ) := by
  rw [isContinuumSigmaModelSOT_iff, continuumEffectiveField_def, one_smul,
    cross3_neelSpherical_eq_zero_iff]
  have hcross23 : cross3 (neelSpherical Θ Φ) (β₂ • e2 + β₃ • e3) =
      (-β₂ * Real.cos Φ) • eTheta Θ Φ +
        (β₂ * Real.cos Θ * Real.sin Φ - β₃ * Real.sin Θ) • ePhi Φ := by
    have hsplit : cross3 (neelSpherical Θ Φ) (β₂ • e2 + β₃ • e3) =
        β₂ • cross3 (neelSpherical Θ Φ) e2 + β₃ • cross3 (neelSpherical Θ Φ) e3 := by
      apply vec3_ext <;> simp <;> ring
    rw [hsplit, cross3_neelSpherical_e2, cross3_neelSpherical_e3]
    apply vec3_ext <;> simp <;> ring
  have hd1 : dot3 (eTheta Θ Φ) (cross3 e2 (nDotSpherical Θ Φ Θ_x Φ_x)) =
      -Φ_x * Real.sin Θ ^ 2 * Real.sin Φ := by
    simp [dot3_def, nDotSpherical_def]; ring
  have hd2 : dot3 (ePhi Φ) (cross3 e2 (nDotSpherical Θ Φ Θ_x Φ_x)) =
      Θ_x * Real.sin Θ * Real.sin Φ := by
    simp [dot3_def, nDotSpherical_def]; ring
  rw [hcross23]
  simp only [dot3_add_right, dot3_sub_right, dot3_smul_right, neelSpherical_two, hd1, hd2,
    dot3_eTheta_nDDotSpherical, dot3_eTheta_e3, dot3_eTheta_self, dot3_eTheta_ePhi,
    dot3_eTheta_nDotSpherical, dot3_ePhi_nDDotSpherical, dot3_ePhi_e3, dot3_ePhi_eTheta,
    dot3_ePhi_self, dot3_ePhi_nDotSpherical]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing_hasDerivAt_iff
    {lam α β₂ β₃ v ω x τ : ℝ} {Θ_w Θ_w' Θ_w'' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ_w (Θ_w' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ_w' (Θ_w'' ξ) ξ) :
    let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ_w (y - v * t)) (ω * t)
    IsContinuumSigmaModelSOT lam α 1 (β₂ • e2 + β₃ • e3) (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) ↔
    ((1 - v ^ 2) * Θ_w'' (x - v * τ) + α * v * Θ_w' (x - v * τ) -
        (1 - ω ^ 2) * Real.sin (Θ_w (x - v * τ)) * Real.cos (Θ_w (x - v * τ)) =
      -(β₂ * Real.cos (ω * τ))) ∧
    (Real.sin (Θ_w (x - v * τ)) *
        (α * ω - β₃ + 2 * lam * Θ_w' (x - v * τ) * Real.sin (ω * τ)) +
        2 * Real.cos (Θ_w (x - v * τ)) * (-v * Θ_w' (x - v * τ) * ω) =
      -β₂ * Real.cos (Θ_w (x - v * τ)) * Real.sin (ω * τ)) := by
  intro n
  have hΘ_t : ∀ t, HasDerivAt (fun s ↦ Θ_w (x - v * s)) (-v * Θ_w' (x - v * t)) t := fun t ↦
    ((hΘ (x - v * t)).comp t
      (by simpa using ((hasDerivAt_id t).const_mul v).const_sub x)).congr_deriv (by ring)
  have hΘ_tt : HasDerivAt (fun t ↦ -v * Θ_w' (x - v * t)) (v ^ 2 * Θ_w'' (x - v * τ)) τ :=
    (((hΘ' (x - v * τ)).comp τ
      (by simpa using ((hasDerivAt_id τ).const_mul v).const_sub x)).const_mul (-v)).congr_deriv
      (by ring)
  have hΘ_x : ∀ y, HasDerivAt (fun z ↦ Θ_w (z - v * τ)) (Θ_w' (y - v * τ)) y := fun y ↦ by
    convert (hΘ (y - v * τ)).comp y ((hasDerivAt_id y).sub_const (v * τ)) using 1 <;> [rfl; ring]
  have hΘ_xx : HasDerivAt (fun y ↦ Θ_w' (y - v * τ)) (Θ_w'' (x - v * τ)) x := by
    convert (hΘ' (x - v * τ)).comp x ((hasDerivAt_id x).sub_const (v * τ)) using 1 <;> [rfl; ring]
  have hΦ_t : ∀ t, HasDerivAt (fun s ↦ ω * s) ω t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd_t : deriv (fun t ↦ n x t) τ = nDotSpherical (Θ_w (x - v * τ)) (ω * τ)
      (-v * Θ_w' (x - v * τ)) ω :=
    (hasDerivAt_neelSpherical_tau (Θ := fun y t ↦ Θ_w (y - v * t)) (Φ := fun _ t ↦ ω * t)
      (hΘ_t τ) (hΦ_t τ)).deriv
  have hd_tt : deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ =
      nDDotSpherical (Θ_w (x - v * τ)) (ω * τ) (-v * Θ_w' (x - v * τ))
        (v ^ 2 * Θ_w'' (x - v * τ)) ω 0 :=
    (hasDerivAt_deriv_neelSpherical_tau (Θ := fun y t ↦ Θ_w (y - v * t))
      (Φ := fun _ t ↦ ω * t) hΘ_t hΘ_tt hΦ_t (hasDerivAt_const τ ω)).deriv
  have hd_x : deriv (fun y ↦ n y τ) x =
      nDotSpherical (Θ_w (x - v * τ)) (ω * τ) (Θ_w' (x - v * τ)) 0 :=
    (hasDerivAt_neelSpherical_x (Θ := fun y t ↦ Θ_w (y - v * t)) (Φ := fun _ t ↦ ω * t)
      (hΘ_x x) (hasDerivAt_const x (ω * τ))).deriv
  have hd_xx : deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x =
      nDDotSpherical (Θ_w (x - v * τ)) (ω * τ) (Θ_w' (x - v * τ)) (Θ_w'' (x - v * τ)) 0 0 :=
    (hasDerivAt_deriv_neelSpherical_x (Θ := fun y t ↦ Θ_w (y - v * t)) (Φ := fun _ t ↦ ω * t)
      hΘ_x hΘ_xx (fun y ↦ hasDerivAt_const y (ω * τ)) (hasDerivAt_const x 0)).deriv
  dsimp only [n] at hd_t hd_tt hd_x hd_xx ⊢
  rw [hd_t, hd_tt, hd_x, hd_xx, isContinuumSigmaModelSOT_spherical_p2_p3_dm_iff]
  have h0_1 : v ^ 2 * Θ_w'' (x - v * τ) - Θ_w'' (x - v * τ) + α * (-v * Θ_w' (x - v * τ)) +
      (1 + 0 ^ 2 - ω ^ 2) * Real.sin (Θ_w (x - v * τ)) * Real.cos (Θ_w (x - v * τ)) -
      2 * lam * 0 * Real.sin (Θ_w (x - v * τ)) ^ 2 * Real.sin (ω * τ) =
      -((1 - v ^ 2) * Θ_w'' (x - v * τ) + α * v * Θ_w' (x - v * τ) -
        (1 - ω ^ 2) * Real.sin (Θ_w (x - v * τ)) * Real.cos (Θ_w (x - v * τ))) := by ring
  have h0_2 : Real.sin (Θ_w (x - v * τ)) *
        (0 - 0 + α * ω - β₃ + 2 * lam * Θ_w' (x - v * τ) * Real.sin (ω * τ)) +
      2 * Real.cos (Θ_w (x - v * τ)) * (-v * Θ_w' (x - v * τ) * ω - Θ_w' (x - v * τ) * 0) =
      Real.sin (Θ_w (x - v * τ)) *
        (α * ω - β₃ + 2 * lam * Θ_w' (x - v * τ) * Real.sin (ω * τ)) +
      2 * Real.cos (Θ_w (x - v * τ)) * (-v * Θ_w' (x - v * τ) * ω) := by ring
  rw [h0_1, h0_2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- With nonzero interfacial DM coupling `lam ≠ 0`, no nontrivial (`Θ_w' 0 ≠ 0`)
traveling-precessing ansatz `n(x, τ) = neelSpherical (Θ_w (x - v τ)) (ω τ)` with `ω ≠ 0` can
solve `IsContinuumSigmaModelSOT lam α 1 (β₂ • e2 + β₃ • e3)` for all `(x, τ)`
(`DWcurrent.tex:700-701`). -/
theorem not_forall_isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing
    {lam α β₂ β₃ v ω : ℝ} (hlam : lam ≠ 0) (hω : ω ≠ 0) {Θ_w Θ_w' Θ_w'' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ_w (Θ_w' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ_w' (Θ_w'' ξ) ξ)
    (hΘ0 : Θ_w' 0 ≠ 0) :
    ¬ ∀ x τ : ℝ,
      let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ_w (y - v * t)) (ω * t)
      IsContinuumSigmaModelSOT lam α 1 (β₂ • e2 + β₃ • e3) (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  intro hall
  have h1_0 : (1 - v ^ 2) * Θ_w'' 0 + α * v * Θ_w' 0 -
      (1 - ω ^ 2) * Real.sin (Θ_w 0) * Real.cos (Θ_w 0) = -β₂ := by
    have h := ((isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing_hasDerivAt_iff
      (lam := lam) (α := α) (β₂ := β₂) (β₃ := β₃) (v := v) (ω := ω) (x := 0) (τ := 0)
      hΘ hΘ').mp (hall 0 0)).1
    have h0v : (0 : ℝ) - v * 0 = 0 := by ring
    have h0w : ω * 0 = 0 := mul_zero ω
    rw [h0v, h0w, Real.cos_zero, mul_one] at h
    exact h
  let τπ := Real.pi / ω
  have h1_pi : (1 - v ^ 2) * Θ_w'' 0 + α * v * Θ_w' 0 -
      (1 - ω ^ 2) * Real.sin (Θ_w 0) * Real.cos (Θ_w 0) = β₂ := by
    have h := ((isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing_hasDerivAt_iff
      (lam := lam) (α := α) (β₂ := β₂) (β₃ := β₃) (v := v) (ω := ω) (x := v * τπ) (τ := τπ)
      hΘ hΘ').mp (hall (v * τπ) τπ)).1
    have hπv : v * τπ - v * τπ = 0 := sub_self (v * τπ)
    have hπw : ω * τπ = Real.pi := mul_div_cancel₀ Real.pi hω
    rw [hπv, hπw, Real.cos_pi] at h
    linarith
  have hβ₂ : β₂ = 0 := by linarith
  have hsin_mul : ∀ ξ : ℝ, Real.sin (Θ_w ξ) * Θ_w' ξ = 0 := fun ξ ↦ by
    have h2_0 := ((isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing_hasDerivAt_iff
      (lam := lam) (α := α) (β₂ := β₂) (β₃ := β₃) (v := v) (ω := ω) (x := ξ) (τ := 0)
      hΘ hΘ').mp (hall ξ 0)).2
    have hξ0 : ξ - v * 0 = ξ := by ring
    have h0w : ω * 0 = 0 := mul_zero ω
    rw [hξ0, h0w, Real.sin_zero, hβ₂] at h2_0
    let τhalf := Real.pi / (2 * ω)
    have h2_half := ((isContinuumSigmaModelSOT_p2_p3_dm_traveling_precessing_hasDerivAt_iff
      (lam := lam) (α := α) (β₂ := β₂) (β₃ := β₃) (v := v) (ω := ω)
      (x := ξ + v * τhalf) (τ := τhalf) hΘ hΘ').mp (hall (ξ + v * τhalf) τhalf)).2
    have hξh : ξ + v * τhalf - v * τhalf = ξ := add_sub_cancel_right ξ (v * τhalf)
    have hhw : ω * τhalf = Real.pi / 2 := (eq_div_iff two_ne_zero).mpr (by
      dsimp [τhalf]
      rw [show ω * (Real.pi / (2 * ω)) * 2 = (2 * ω) * (Real.pi / (2 * ω)) by ring,
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hω)])
    rw [hξh, hhw, Real.sin_pi_div_two, hβ₂] at h2_half
    have hprod : 2 * lam * (Real.sin (Θ_w ξ) * Θ_w' ξ) = 0 := by linear_combination h2_half - h2_0
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hlam)
  have hne : ∀ᶠ ξ in 𝓝 (0 : ℝ), Θ_w' ξ ≠ 0 := (hΘ' 0).continuousAt.eventually_ne hΘ0
  have hsin_ev : (fun ξ : ℝ ↦ Real.sin (Θ_w ξ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hne.mono fun ξ hξ ↦ (mul_eq_zero.mp (hsin_mul ξ)).resolve_right hξ
  have hsin_deriv : HasDerivAt (fun ξ : ℝ ↦ Real.sin (Θ_w ξ)) (Real.cos (Θ_w 0) * Θ_w' 0) 0 :=
    (Real.hasDerivAt_sin (Θ_w 0)).comp 0 (hΘ 0)
  have hzero_deriv : HasDerivAt (fun ξ : ℝ ↦ Real.sin (Θ_w ξ)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hsin_ev
  have hcos_mul : Real.cos (Θ_w 0) * Θ_w' 0 = 0 := hsin_deriv.unique hzero_deriv
  have hsin0 : Real.sin (Θ_w 0) = 0 := (mul_eq_zero.mp (hsin_mul 0)).resolve_right hΘ0
  have hcos0 : Real.cos (Θ_w 0) = 0 := (mul_eq_zero.mp hcos_mul).resolve_right hΘ0
  have hpyth := Real.sin_sq_add_cos_sq (Θ_w 0)
  rw [hsin0, hcos0] at hpyth
  norm_num at hpyth

end Papers.arxiv_2509_22241
