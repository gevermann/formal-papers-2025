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

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2509_22241.SphericalAndHyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Precessional Domain-Wall Dynamics under Perpendicular Spin-Orbit Torque

Formalization of `DWcurrent.tex` (`arXiv:2509.22241v2`),
Section 4 (`\label{sec:precession}`, lines 509–587) of G. Theodorou and S. Komineas,
*Antiferromagnetic domain walls under spin-orbit torque*.

## Main declarations

- `isContinuumSigmaModelSOT_spherical_e3_separated_iff`,
  `isContinuumSigmaModelSOT_spherical_e3_separated_iff_of_sin_ne_zero`: separated spherical PDE
  (`\label{eq:ThetaPhi_eqs_oscillations}`, `DWcurrent.tex:519, 528`).
- `precessionFreq`, `alpha_mul_precessionFreq`, `alpha_mul_precessionFreq_sub_beta`,
  `precessionPhi`, `precessionPhi_ode`, `tendsto_deriv_precessionPhi`: steady-state precession
  frequency `ω = β / α` and transient phase decay (`\label{eq:pressesion_frequency}`,
  `DWcurrent.tex:532`).
- `precessingWallWidth`, `precessionFreq_sq_lt_one_iff`, `precessionFreq_sq_lt_one_iff_div`,
  `tan_dwTheta_precessingWallWidth_div_two`, `tan_dwTheta_precessingWallWidth_neg_one_div_two`,
  `dwTheta_precessing_ode`, `precessingNeel`, `isContinuumSigmaModelSOT_precessingNeel_deriv`,
  `nonvacuity_isContinuumSigmaModelSOT`: precessing domain-wall profile, full PDE solution,
  and non-vacuity.
- `polarized_solves_precessing_ode`, `equatorial_solves_precessing_ode`,
  `isContinuumSigmaModelSOT_polarized`, `isContinuumSigmaModelSOT_equatorial`,
  `isContinuumSigmaModelSOT_spherical_e3_dm_separated_iff`,
  `not_forall_isContinuumSigmaModelSOT_dm_precessingNeel`,
  `isContinuumSigmaModelSOT_lorentzBoost_conservative_precessingNeel`,
  `lorentzBoost_precessingNeel_not_isContinuumSigmaModelSOT`: polarized, equatorial, DM-broken,
  and Lorentz-boosted solutions (`DWcurrent.tex:560–568`).
- `cross3_precessingNeel_t_zero_neg`, `cross3_precessingNeel_t_one_neg`,
  `totalMagnetization_precessingNeel_two`, `totalMagnetization_precessingNeel_zero`,
  `totalMagnetization_precessingNeel_one`, `rightHalfMagnetization_precessingNeel_complex`,
  `rightHalfMagnetization_precessingNeel_neg_one_complex`,
  `leftHalfMagnetization_precessingNeel_complex`,
  `leftHalfMagnetization_precessingNeel_neg_one_complex`,
  `tendsto_totalMagnetization_precessingNeel_atOne_left`: total and half-line magnetization,
  in-plane oddness (`DWcurrent.tex:574–585`), `σ = -1` specializations, and `ω → 1⁻` divergence.
-/

public section

namespace Papers.arxiv_2509_22241

open Filter MeasureTheory
open scoped Topology

/-! ### Separated spherical equations -/

/-- Separated spherical PDE equivalence for `p̂ = ê₃` when `Θ = Θ(x)` and `Φ = Φ(τ)`
(`\label{eq:ThetaPhi_eqs_oscillations}`, `DWcurrent.tex:519, 528`). -/
theorem isContinuumSigmaModelSOT_spherical_e3_separated_iff (α β Θ Φ Θ_x Θ_xx Φ_t Φ_tt : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e3 (neelSpherical Θ Φ) (nDotSpherical Θ Φ 0 Φ_t)
      (nDDotSpherical Θ Φ 0 0 Φ_t Φ_tt) (nDotSpherical Θ Φ Θ_x 0)
      (nDDotSpherical Θ Φ Θ_x Θ_xx 0 0) ↔
    (Θ_xx + (Φ_t ^ 2 - 1) * Real.sin Θ * Real.cos Θ = 0) ∧
    (Real.sin Θ * (Φ_tt + α * Φ_t - β) = 0) := by
  rw [isContinuumSigmaModelSOT_spherical_e3_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Separated spherical PDE equivalence when `sin Θ ≠ 0`, yielding
`\label{eq:ThetaPhi_eqs_oscillations}` (`DWcurrent.tex:528`) literally. -/
theorem isContinuumSigmaModelSOT_spherical_e3_separated_iff_of_sin_ne_zero
    {α β Θ Φ Θ_x Θ_xx Φ_t Φ_tt : ℝ} (hsin : Real.sin Θ ≠ 0) :
    IsContinuumSigmaModelSOT 0 α β e3 (neelSpherical Θ Φ) (nDotSpherical Θ Φ 0 Φ_t)
      (nDDotSpherical Θ Φ 0 0 Φ_t Φ_tt) (nDotSpherical Θ Φ Θ_x 0)
      (nDDotSpherical Θ Φ Θ_x Θ_xx 0 0) ↔
    (Θ_xx + (Φ_t ^ 2 - 1) * Real.sin Θ * Real.cos Θ = 0) ∧ (Φ_tt + α * Φ_t - β = 0) := by
  rw [isContinuumSigmaModelSOT_spherical_e3_separated_iff, mul_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left hsin⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩

/-! ### Precession frequency and transient phase solution -/

/-- Steady-state precession angular frequency `ω = β / α`
(`\label{eq:pressesion_frequency}`, `DWcurrent.tex:532`). -/
noncomputable def precessionFreq (α β : ℝ) : ℝ := β / α

lemma precessionFreq_def (α β : ℝ) : precessionFreq α β = β / α := by rw [precessionFreq]

theorem alpha_mul_precessionFreq {α β : ℝ} (hα : α ≠ 0) :
    α * precessionFreq α β = β := by rw [precessionFreq_def]; exact mul_div_cancel₀ β hα

theorem alpha_mul_precessionFreq_sub_beta {α β : ℝ} (hα : α ≠ 0) :
    α * precessionFreq α β - β = 0 := by rw [alpha_mul_precessionFreq hα, sub_self]

/-- Azimuthal precession solution `Φ(τ) = (c / α) e^{-α τ} + ω τ`
(`\label{eq:pressesion_frequency}`, `DWcurrent.tex:532`). -/
noncomputable def precessionPhi (c ω α τ : ℝ) : ℝ := (c / α) * Real.exp (-α * τ) + ω * τ

lemma precessionPhi_def (c ω α τ : ℝ) :
    precessionPhi c ω α τ = (c / α) * Real.exp (-α * τ) + ω * τ := by rw [precessionPhi]

private lemma hasDerivAt_exp_neg_mul (α τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α * Real.exp (-α * τ)) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-α)
  exact ((Real.hasDerivAt_exp (-α * τ)).comp τ hlin).congr_deriv (by ring)

theorem hasDerivAt_precessionPhi {c ω α : ℝ} (hα : α ≠ 0) (τ : ℝ) :
    HasDerivAt (precessionPhi c ω α) (-c * Real.exp (-α * τ) + ω) τ := by
  rw [funext (precessionPhi_def c ω α)]
  exact (((hasDerivAt_exp_neg_mul α τ).const_mul (c / α)).add
    ((hasDerivAt_id τ).const_mul ω)).congr_deriv (by field_simp [hα])

theorem deriv_precessionPhi {c ω α : ℝ} (hα : α ≠ 0) (τ : ℝ) :
    deriv (precessionPhi c ω α) τ = -c * Real.exp (-α * τ) + ω :=
  (hasDerivAt_precessionPhi hα τ).deriv

theorem hasDerivAt_deriv_precessionPhi {c ω α : ℝ} (hα : α ≠ 0) (τ : ℝ) :
    HasDerivAt (deriv (precessionPhi c ω α)) (c * α * Real.exp (-α * τ)) τ := by
  rw [funext (deriv_precessionPhi hα)]
  exact (((hasDerivAt_exp_neg_mul α τ).const_mul (-c)).add_const ω).congr_deriv (by ring)

theorem deriv_deriv_precessionPhi {c ω α : ℝ} (hα : α ≠ 0) (τ : ℝ) :
    deriv (deriv (precessionPhi c ω α)) τ = c * α * Real.exp (-α * τ) :=
  (hasDerivAt_deriv_precessionPhi hα τ).deriv

/-- `precessionPhi c (precessionFreq α β) α` solves `Φ'' + α Φ' - β = 0` for all `τ` (`α ≠ 0`). -/
theorem precessionPhi_ode {c α β : ℝ} (hα : α ≠ 0) (τ : ℝ) :
    deriv (deriv (precessionPhi c (precessionFreq α β) α)) τ +
      α * deriv (precessionPhi c (precessionFreq α β) α) τ - β = 0 := by
  rw [deriv_deriv_precessionPhi hα, deriv_precessionPhi hα, precessionFreq_def]
  field_simp [hα]; ring

/-- For `0 < α`, the transient phase `(c / α) e^{-α τ}` decays to `0` and `Φ'(τ) → ω`. -/
theorem tendsto_precessionPhi_transient {c α : ℝ} (hα : 0 < α) :
    Tendsto (fun τ : ℝ ↦ (c / α) * Real.exp (-α * τ)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (c / α)

theorem tendsto_deriv_precessionPhi {c ω α : ℝ} (hα : 0 < α) :
    Tendsto (fun τ : ℝ ↦ deriv (precessionPhi c ω α) τ) atTop (𝓝 ω) := by
  simpa only [deriv_precessionPhi hα.ne'] using (by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (-c)).add_const ω :
    Tendsto (fun τ : ℝ ↦ -c * Real.exp (-α * τ) + ω) atTop (𝓝 ω))

/-! ### Precessing domain-wall width, ODE, and full PDE solution (`DWcurrent.tex:538–552`) -/

/-- Width parameter `ℓ = 1 / √(1 - ω²)` (`\label{eq:ThetaDW_oscillatory}`, `DWcurrent.tex:543`). -/
noncomputable def precessingWallWidth (ω : ℝ) : ℝ := 1 / Real.sqrt (1 - ω ^ 2)

lemma precessingWallWidth_def (ω : ℝ) :
    precessingWallWidth ω = 1 / Real.sqrt (1 - ω ^ 2) := by rw [precessingWallWidth]

theorem precessingWallWidth_pos {ω : ℝ} (hω : ω ^ 2 < 1) : 0 < precessingWallWidth ω := by
  rw [precessingWallWidth_def]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hω))

theorem precessingWallWidth_ne_zero {ω : ℝ} (hω : ω ^ 2 < 1) : precessingWallWidth ω ≠ 0 :=
  (precessingWallWidth_pos hω).ne'

theorem inv_sq_precessingWallWidth {ω : ℝ} (hω : ω ^ 2 < 1) :
    1 / precessingWallWidth ω ^ 2 = 1 - ω ^ 2 := by
  rw [precessingWallWidth_def, one_div_pow, one_div_div, div_one,
    Real.sq_sqrt (sub_pos.mpr hω).le]

/-- Existence bound `ω² < 1 ↔ -1 < ω ∧ ω < 1` for `ω = precessionFreq α β` (`α ≠ 0`,
`DWcurrent.tex:551`). -/
theorem precessionFreq_sq_lt_one_iff {α : ℝ} (_hα : α ≠ 0) (β : ℝ) :
    precessionFreq α β ^ 2 < 1 ↔ -1 < precessionFreq α β ∧ precessionFreq α β < 1 := by
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]

/-- Equivalent form `ω² < 1 ↔ -1 < β / α ∧ β / α < 1` matching `DWcurrent.tex:551` (`α ≠ 0`). -/
theorem precessionFreq_sq_lt_one_iff_div {α : ℝ} (_hα : α ≠ 0) (β : ℝ) :
    precessionFreq α β ^ 2 < 1 ↔ -1 < β / α ∧ β / α < 1 := by
  rw [precessionFreq_def, sq_lt_one_iff_abs_lt_one, abs_lt]

/-- Half-angle formula `tan(Θ / 2) = exp(σ (x - x₀) / ℓ)` (`ω² < 1`). -/
theorem tan_dwTheta_precessingWallWidth_div_two {ω : ℝ} (hω : ω ^ 2 < 1) (σ x0 x : ℝ) :
    Real.tan (dwTheta σ x0 (precessingWallWidth ω) x / 2) =
      Real.exp (σ * (x - x0) / precessingWallWidth ω) :=
  tan_dwTheta_div_two (precessingWallWidth_ne_zero hω) σ x0 x

/-- Explicit `σ = -1` half-angle formula `tan(Θ / 2) = exp(-(x - x₀) / ℓ)` (`ω² < 1`,
`DWcurrent.tex:543`). -/
theorem tan_dwTheta_precessingWallWidth_neg_one_div_two {ω : ℝ} (hω : ω ^ 2 < 1) (x0 x : ℝ) :
    Real.tan (dwTheta (-1) x0 (precessingWallWidth ω) x / 2) =
      Real.exp (-(x - x0) / precessingWallWidth ω) := by
  simpa [neg_one_mul] using tan_dwTheta_precessingWallWidth_div_two hω (-1) x0 x

/-- Second derivative and ODE `Θ'' - (1 - ω²) sin Θ cos Θ = 0`
(`\label{eq:Theta_eq_oscillations_DW}`, `DWcurrent.tex:539`). -/
theorem hasDerivAt_deriv_dwTheta_precessing {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (x0 x : ℝ) :
    HasDerivAt (deriv (dwTheta σ x0 (precessingWallWidth ω)))
      ((1 - ω ^ 2) * Real.sin (dwTheta σ x0 (precessingWallWidth ω) x) *
        Real.cos (dwTheta σ x0 (precessingWallWidth ω) x)) x := by
  simpa [inv_sq_precessingWallWidth hω] using
    hasDerivAt_deriv_dwTheta_of_sq_eq_one hσ (precessingWallWidth_ne_zero hω) x0 x

theorem dwTheta_precessing_ode {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (x0 x : ℝ) :
    deriv (deriv (dwTheta σ x0 (precessingWallWidth ω))) x -
      (1 - ω ^ 2) * Real.sin (dwTheta σ x0 (precessingWallWidth ω) x) *
        Real.cos (dwTheta σ x0 (precessingWallWidth ω) x) = 0 := by
  rw [(hasDerivAt_deriv_dwTheta_precessing hσ hω x0 x).deriv, sub_self]

/-- Steady-state precessing Néel domain wall `n(x, τ)`. -/
noncomputable def precessingNeel (σ x0 ω Φ0 x τ : ℝ) : Vec3 :=
  neelSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0)

/-- Time-derivative profile `n_τ` of `precessingNeel`. -/
noncomputable def precessingNeel_t (σ x0 ω Φ0 x τ : ℝ) : Vec3 :=
  nDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0) 0 ω

/-- Second time-derivative profile `n_ττ` of `precessingNeel`. -/
noncomputable def precessingNeel_tt (σ x0 ω Φ0 x τ : ℝ) : Vec3 :=
  nDDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0) 0 0 ω 0

/-- Spatial-derivative profile `n_x` of `precessingNeel`. -/
noncomputable def precessingNeel_x (σ x0 ω Φ0 x τ : ℝ) : Vec3 :=
  nDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0)
    (deriv (dwTheta σ x0 (precessingWallWidth ω)) x) 0

/-- Second spatial-derivative profile `n_xx` of `precessingNeel`. -/
noncomputable def precessingNeel_xx (σ x0 ω Φ0 x τ : ℝ) : Vec3 :=
  nDDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0)
    (deriv (dwTheta σ x0 (precessingWallWidth ω)) x)
    (deriv (deriv (dwTheta σ x0 (precessingWallWidth ω))) x) 0 0

lemma precessingNeel_def (σ x0 ω Φ0 x τ : ℝ) : precessingNeel σ x0 ω Φ0 x τ =
    neelSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0) := by rw [precessingNeel]
lemma precessingNeel_t_def (σ x0 ω Φ0 x τ : ℝ) : precessingNeel_t σ x0 ω Φ0 x τ =
    nDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0) 0 ω := by
  rw [precessingNeel_t]
lemma precessingNeel_tt_def (σ x0 ω Φ0 x τ : ℝ) : precessingNeel_tt σ x0 ω Φ0 x τ =
    nDDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0) 0 0 ω 0 := by
  rw [precessingNeel_tt]
lemma precessingNeel_x_def (σ x0 ω Φ0 x τ : ℝ) : precessingNeel_x σ x0 ω Φ0 x τ =
    nDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0)
      (deriv (dwTheta σ x0 (precessingWallWidth ω)) x) 0 := by rw [precessingNeel_x]
lemma precessingNeel_xx_def (σ x0 ω Φ0 x τ : ℝ) : precessingNeel_xx σ x0 ω Φ0 x τ =
    nDDotSpherical (dwTheta σ x0 (precessingWallWidth ω) x) (ω * τ + Φ0)
      (deriv (dwTheta σ x0 (precessingWallWidth ω)) x)
      (deriv (deriv (dwTheta σ x0 (precessingWallWidth ω))) x) 0 0 := by rw [precessingNeel_xx]

@[simp] lemma precessingNeel_zero (σ x0 ω Φ0 x τ : ℝ) : precessingNeel σ x0 ω Φ0 x τ 0 =
    Real.sin (dwTheta σ x0 (precessingWallWidth ω) x) * Real.cos (ω * τ + Φ0) := by
  rw [precessingNeel_def, neelSpherical_zero]
@[simp] lemma precessingNeel_one (σ x0 ω Φ0 x τ : ℝ) : precessingNeel σ x0 ω Φ0 x τ 1 =
    Real.sin (dwTheta σ x0 (precessingWallWidth ω) x) * Real.sin (ω * τ + Φ0) := by
  rw [precessingNeel_def, neelSpherical_one]
@[simp] lemma precessingNeel_two (σ x0 ω Φ0 x τ : ℝ) :
    precessingNeel σ x0 ω Φ0 x τ 2 = Real.cos (dwTheta σ x0 (precessingWallWidth ω) x) := by
  rw [precessingNeel_def, neelSpherical_two]
@[simp] theorem dot3_precessingNeel_self (σ x0 ω Φ0 x τ : ℝ) :
    dot3 (precessingNeel σ x0 ω Φ0 x τ) (precessingNeel σ x0 ω Φ0 x τ) = 1 := by
  rw [precessingNeel_def, dot3_neelSpherical_self]

theorem hasDerivAt_precessingNeel_tau (σ x0 ω Φ0 x τ : ℝ) :
    HasDerivAt (fun t ↦ precessingNeel σ x0 ω Φ0 x t) (precessingNeel_t σ x0 ω Φ0 x τ) τ := by
  simpa only [precessingNeel_def, precessingNeel_t_def] using hasDerivAt_neelSpherical
    (hasDerivAt_const τ _) (by simpa using ((hasDerivAt_id τ).const_mul ω).add_const Φ0)
theorem deriv_precessingNeel_tau (σ x0 ω Φ0 x τ : ℝ) :
    deriv (fun t ↦ precessingNeel σ x0 ω Φ0 x t) τ = precessingNeel_t σ x0 ω Φ0 x τ :=
  (hasDerivAt_precessingNeel_tau σ x0 ω Φ0 x τ).deriv

theorem deriv_precessingNeel_t_tau (σ x0 ω Φ0 x τ : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ precessingNeel σ x0 ω Φ0 x s) t) τ =
      precessingNeel_tt σ x0 ω Φ0 x τ := by
  simp_rw [fun t ↦ deriv_precessingNeel_tau σ x0 ω Φ0 x t]
  have hΦ : HasDerivAt (fun t ↦ ω * t + Φ0) ω τ := by
    simpa using ((hasDerivAt_id τ).const_mul ω).add_const Φ0
  have hd : HasDerivAt (fun t ↦ precessingNeel_t σ x0 ω Φ0 x t)
      (precessingNeel_tt σ x0 ω Φ0 x τ) τ := by
    simpa only [precessingNeel_t_def, precessingNeel_tt_def] using hasDerivAt_nDotSpherical
      (hasDerivAt_const τ _) (hasDerivAt_const τ 0) hΦ (hasDerivAt_const τ ω)
  exact hd.deriv

theorem hasDerivAt_precessingNeel_x {ω : ℝ} (hω : ω ^ 2 < 1) (σ x0 Φ0 x τ : ℝ) :
    HasDerivAt (fun y ↦ precessingNeel σ x0 ω Φ0 y τ) (precessingNeel_x σ x0 ω Φ0 x τ) x := by
  have hΘ := hasDerivAt_dwTheta (precessingWallWidth_ne_zero hω) σ x0 x
  rw [← hΘ.deriv] at hΘ
  simpa only [precessingNeel_def, precessingNeel_x_def] using
    hasDerivAt_neelSpherical hΘ (hasDerivAt_const x _)
theorem deriv_precessingNeel_x {ω : ℝ} (hω : ω ^ 2 < 1) (σ x0 Φ0 x τ : ℝ) :
    deriv (fun y ↦ precessingNeel σ x0 ω Φ0 y τ) x = precessingNeel_x σ x0 ω Φ0 x τ :=
  (hasDerivAt_precessingNeel_x hω σ x0 Φ0 x τ).deriv

theorem deriv_precessingNeel_x_x {ω : ℝ} (hω : ω ^ 2 < 1) (σ x0 Φ0 x τ : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ precessingNeel σ x0 ω Φ0 z τ) y) x =
      precessingNeel_xx σ x0 ω Φ0 x τ := by
  simp_rw [fun y ↦ deriv_precessingNeel_x hω σ x0 Φ0 y τ]
  have hΘ := hasDerivAt_dwTheta (precessingWallWidth_ne_zero hω) σ x0 x
  rw [← hΘ.deriv] at hΘ
  have hΘ' := hasDerivAt_deriv_dwTheta (precessingWallWidth_ne_zero hω) σ x0 x
  rw [← hΘ'.deriv] at hΘ'
  have hd : HasDerivAt (fun y ↦ precessingNeel_x σ x0 ω Φ0 y τ)
      (precessingNeel_xx σ x0 ω Φ0 x τ) x := by
    simpa only [precessingNeel_x_def, precessingNeel_xx_def] using
      hasDerivAt_nDotSpherical hΘ hΘ' (hasDerivAt_const x _) (hasDerivAt_const x 0)
  exact hd.deriv

/-- `precessingNeel` satisfies `IsContinuumSigmaModelSOT 0 α β e3` for all `x, τ` (`α ≠ 0`,
`ω = precessionFreq α β`, `ω² < 1`, `σ² = 1`). -/
theorem isContinuumSigmaModelSOT_precessingNeel {α β σ ω : ℝ} (hα : α ≠ 0)
    (hω_eq : ω = precessionFreq α β) (hω : ω ^ 2 < 1) (hσ : σ ^ 2 = 1) (x0 Φ0 x τ : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e3 (precessingNeel σ x0 ω Φ0 x τ)
      (precessingNeel_t σ x0 ω Φ0 x τ) (precessingNeel_tt σ x0 ω Φ0 x τ)
      (precessingNeel_x σ x0 ω Φ0 x τ) (precessingNeel_xx σ x0 ω Φ0 x τ) := by
  rw [precessingNeel_def, precessingNeel_t_def, precessingNeel_tt_def, precessingNeel_x_def,
    precessingNeel_xx_def, isContinuumSigmaModelSOT_spherical_e3_separated_iff]
  exact ⟨by have hode := dwTheta_precessing_ode hσ hω x0 x; linarith,
    by rw [zero_add, hω_eq, alpha_mul_precessionFreq_sub_beta hα, mul_zero]⟩

/-- Derivative form of `isContinuumSigmaModelSOT_precessingNeel` using literal `deriv`s. -/
theorem isContinuumSigmaModelSOT_precessingNeel_deriv {α β σ ω : ℝ} (hα : α ≠ 0)
    (hω_eq : ω = precessionFreq α β) (hω : ω ^ 2 < 1) (hσ : σ ^ 2 = 1) (x0 Φ0 x τ : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e3 (precessingNeel σ x0 ω Φ0 x τ)
      (deriv (fun t ↦ precessingNeel σ x0 ω Φ0 x t) τ)
      (deriv (fun t ↦ deriv (fun s ↦ precessingNeel σ x0 ω Φ0 x s) t) τ)
      (deriv (fun y ↦ precessingNeel σ x0 ω Φ0 y τ) x)
      (deriv (fun y ↦ deriv (fun z ↦ precessingNeel σ x0 ω Φ0 z τ) y) x) := by
  rw [deriv_precessingNeel_tau, deriv_precessingNeel_t_tau, deriv_precessingNeel_x hω,
    deriv_precessingNeel_x_x hω]
  exact isContinuumSigmaModelSOT_precessingNeel hα hω_eq hω hσ x0 Φ0 x τ

/-- Non-vacuity witness for `IsContinuumSigmaModelSOT` (`α = 2`, `β = 1`, `ω = 1 / 2`,
`p̂ = ê₃`). -/
theorem nonvacuity_isContinuumSigmaModelSOT :
    ∃ (α β : ℝ) (n : ℝ → ℝ → Vec3),
      0 < α ∧ β ≠ 0 ∧ (∀ x τ, dot3 (n x τ) (n x τ) = 1) ∧
      n 0 0 ≠ n 1 0 ∧ n 0 0 ≠ n 0 Real.pi ∧
      ∀ x τ, IsContinuumSigmaModelSOT 0 α β e3 (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  refine ⟨2, 1, precessingNeel 1 0 (1 / 2) 0, by norm_num, by norm_num,
    fun x τ ↦ dot3_precessingNeel_self 1 0 (1 / 2) 0 x τ, ?_, ?_, fun x τ ↦
      isContinuumSigmaModelSOT_precessingNeel_deriv (by norm_num)
        (precessionFreq_def 2 1).symm (by norm_num) (by norm_num) 0 0 x τ⟩
  · intro h; have h2 := congrFun h 2
    simp only [precessingNeel_two, cos_dwTheta_of_sq_eq_one (by norm_num : (1 : ℝ) ^ 2 = 1),
      sub_zero, zero_div, Real.tanh_zero, mul_zero] at h2
    have hlt : 0 < Real.tanh (1 / precessingWallWidth (1 / 2)) := by
      simpa [Real.tanh_zero] using
        Real.tanh_lt_tanh_iff.mpr (one_div_pos.mpr (precessingWallWidth_pos (by norm_num)))
    linarith
  · intro h; have h0 := congrFun h 0
    simp only [precessingNeel_zero, dwTheta_at_center, Real.sin_pi_div_two, one_mul, mul_zero,
      add_zero, Real.cos_zero, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two] at h0; norm_num at h0

/-- Complex in-plane Néel vector identity `n₁ + i n₂ = sech(x / ℓ) e^{i ω τ}` (`ω² < 1`). -/
theorem precessingNeel_complex_inPlane {σ ω : ℝ} (hσ : σ ^ 2 = 1) (_hω : ω ^ 2 < 1) (x τ : ℝ) :
    (precessingNeel σ 0 ω 0 x τ 0 : ℂ) + Complex.I * (precessingNeel σ 0 ω 0 x τ 1 : ℂ) =
      ((Real.cosh (x / precessingWallWidth ω))⁻¹ : ℝ) *
        Complex.exp (Complex.I * (ω * τ : ℝ)) := by
  simp only [precessingNeel_zero, precessingNeel_one, add_zero,
    sin_dwTheta_of_sq_eq_one hσ, sub_zero]
  rw [mul_comm Complex.I ((ω * τ : ℝ) : ℂ), Complex.exp_mul_I]; push_cast; ring

/-- Third Néel vector component `n₃ = -σ tanh(x / ℓ)` (`ω² < 1`). -/
theorem precessingNeel_third {σ ω : ℝ} (hσ : σ ^ 2 = 1) (_hω : ω ^ 2 < 1) (x τ : ℝ) :
    precessingNeel σ 0 ω 0 x τ 2 = -σ * Real.tanh (x / precessingWallWidth ω) := by
  simp only [precessingNeel_two, cos_dwTheta_of_sq_eq_one hσ, sub_zero]

/-! ### Polarized, equatorial, DM-broken, and Lorentz-boosted solutions (`DWcurrent.tex:560–568`) -/

/-- Polarized states `Θ = 0, π` solve the steady-state ODE `\label{eq:Theta_eq_oscillations_DW}`
(`DWcurrent.tex:561`). -/
theorem polarized_solves_precessing_ode {Θ0 : ℝ} (hΘ : Θ0 = 0 ∨ Θ0 = Real.pi) (ω x : ℝ) :
    deriv (deriv (fun _ : ℝ ↦ Θ0)) x - (1 - ω ^ 2) * Real.sin Θ0 * Real.cos Θ0 = 0 := by
  rcases hΘ with rfl | rfl <;> simp

/-- Equatorial states `Θ = ±π/2` solve the steady-state ODE `\label{eq:Theta_eq_oscillations_DW}`
(`DWcurrent.tex:562`). -/
theorem equatorial_solves_precessing_ode {Θ0 : ℝ}
    (hΘ : Θ0 = Real.pi / 2 ∨ Θ0 = -(Real.pi / 2)) (ω x : ℝ) :
    deriv (deriv (fun _ : ℝ ↦ Θ0)) x - (1 - ω ^ 2) * Real.sin Θ0 * Real.cos Θ0 = 0 := by
  rcases hΘ with rfl | rfl <;> simp

/-- Polarized states `Θ = 0` and `Θ = π` equal `±ê₃` independently of `Φ` (no precession). -/
theorem neelSpherical_zero_eq_e3 (Φ : ℝ) : neelSpherical 0 Φ = e3 := by apply vec3_ext <;> simp
theorem neelSpherical_pi_eq_neg_e3 (Φ : ℝ) : neelSpherical Real.pi Φ = -e3 := by
  apply vec3_ext <;> simp

/-- Polarized states `Θ = 0, π` solve the full PDE for arbitrary `Φ`, giving `±ê₃`. -/
theorem isContinuumSigmaModelSOT_polarized {α β Θ0 Φ Φ_t Φ_tt : ℝ}
    (hΘ : Θ0 = 0 ∨ Θ0 = Real.pi) :
    (neelSpherical Θ0 Φ = e3 ∨ neelSpherical Θ0 Φ = -e3) ∧
      IsContinuumSigmaModelSOT 0 α β e3 (neelSpherical Θ0 Φ) (nDotSpherical Θ0 Φ 0 Φ_t)
        (nDDotSpherical Θ0 Φ 0 0 Φ_t Φ_tt) (nDotSpherical Θ0 Φ 0 0)
        (nDDotSpherical Θ0 Φ 0 0 0 0) := by
  rcases hΘ with rfl | rfl <;>
    exact ⟨by simp [neelSpherical_zero_eq_e3, neelSpherical_pi_eq_neg_e3], by
      rw [isContinuumSigmaModelSOT_spherical_e3_separated_iff]; simp⟩

/-- Equatorial states `Θ = ±π/2` lie orthogonal to `ê₃` and solve the full PDE with
`Φ(τ) = ω τ + Φ₀` (`DWcurrent.tex:562`). -/
theorem isContinuumSigmaModelSOT_equatorial {α β ω Φ0 τ : ℝ} (hα : α ≠ 0)
    (hω : ω = precessionFreq α β) {Θ0 : ℝ} (hΘ : Θ0 = Real.pi / 2 ∨ Θ0 = -(Real.pi / 2)) :
    dot3 (neelSpherical Θ0 (ω * τ + Φ0)) e3 = 0 ∧
      IsContinuumSigmaModelSOT 0 α β e3 (neelSpherical Θ0 (ω * τ + Φ0))
        (nDotSpherical Θ0 (ω * τ + Φ0) 0 ω) (nDDotSpherical Θ0 (ω * τ + Φ0) 0 0 ω 0)
        (nDotSpherical Θ0 (ω * τ + Φ0) 0 0) (nDDotSpherical Θ0 (ω * τ + Φ0) 0 0 0 0) := by
  have hcos : Real.cos Θ0 = 0 := by rcases hΘ with rfl | rfl <;> simp
  refine ⟨by simp [dot3_def, hcos], ?_⟩
  rw [isContinuumSigmaModelSOT_spherical_e3_separated_iff, hcos, mul_zero, zero_add]
  exact ⟨rfl, by rw [zero_add, hω, alpha_mul_precessionFreq_sub_beta hα, mul_zero]⟩

/-- Separated spherical PDE equivalence with DM coupling `λ` for `p̂ = ê₃`: the DM term adds
`2 λ Θ_x sin Φ` to the azimuthal equation. -/
theorem isContinuumSigmaModelSOT_spherical_e3_dm_separated_iff
    (lam α β Θ Φ Θ_x Θ_xx Φ_t Φ_tt : ℝ) :
    IsContinuumSigmaModelSOT lam α β e3 (neelSpherical Θ Φ) (nDotSpherical Θ Φ 0 Φ_t)
      (nDDotSpherical Θ Φ 0 0 Φ_t Φ_tt) (nDotSpherical Θ Φ Θ_x 0)
      (nDDotSpherical Θ Φ Θ_x Θ_xx 0 0) ↔
    (Θ_xx + (Φ_t ^ 2 - 1) * Real.sin Θ * Real.cos Θ = 0) ∧
    (Real.sin Θ * (Φ_tt + α * Φ_t - β + 2 * lam * Θ_x * Real.sin Φ) = 0) := by
  rw [isContinuumSigmaModelSOT_iff, continuumEffectiveField_def, cross3_neelSpherical_eq_zero_iff]
  have hd1 : dot3 (eTheta Θ Φ) (cross3 e2 (nDotSpherical Θ Φ Θ_x 0)) = 0 := by
    simp [dot3_def, nDotSpherical_def]; ring
  have hd2 : dot3 (ePhi Φ) (cross3 e2 (nDotSpherical Θ Φ Θ_x 0)) =
      Θ_x * Real.sin Θ * Real.sin Φ := by simp [dot3_def, nDotSpherical_def]; ring
  simp only [dot3_add_right, dot3_sub_right, dot3_smul_right, neelSpherical_two,
    cross3_neelSpherical_e3, hd1, hd2, dot3_eTheta_nDDotSpherical, dot3_eTheta_e3,
    dot3_eTheta_ePhi, dot3_eTheta_nDotSpherical, dot3_ePhi_nDDotSpherical, dot3_ePhi_e3,
    dot3_ePhi_self, dot3_ePhi_nDotSpherical]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma deriv_dwTheta_at_center {l : ℝ} (hl : l ≠ 0) (σ x0 : ℝ) :
    deriv (dwTheta σ x0 l) x0 = σ / l := by
  simp [deriv_dwTheta hl]

/-- Under `λ ≠ 0` and torque balance `α ω - β = 0`, `precessingNeel` fails the PDE at `x = x₀`
whenever `sin (ω τ + Φ₀) ≠ 0` (`DWcurrent.tex:567–568`). -/
theorem not_isContinuumSigmaModelSOT_dm_precessingNeel_at_center {lam α β σ ω : ℝ}
    (hlam : lam ≠ 0) (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (hbal : α * ω - β = 0)
    (x0 Φ0 τ : ℝ) (hsin : Real.sin (ω * τ + Φ0) ≠ 0) :
    ¬ IsContinuumSigmaModelSOT lam α β e3 (precessingNeel σ x0 ω Φ0 x0 τ)
        (precessingNeel_t σ x0 ω Φ0 x0 τ) (precessingNeel_tt σ x0 ω Φ0 x0 τ)
        (precessingNeel_x σ x0 ω Φ0 x0 τ) (precessingNeel_xx σ x0 ω Φ0 x0 τ) := by
  intro hsol
  rw [precessingNeel_def, precessingNeel_t_def, precessingNeel_tt_def, precessingNeel_x_def,
    precessingNeel_xx_def, isContinuumSigmaModelSOT_spherical_e3_dm_separated_iff,
    dwTheta_at_center, Real.sin_pi_div_two, one_mul,
    deriv_dwTheta_at_center (precessingWallWidth_ne_zero hω)] at hsol
  have h2 : 2 * lam * (σ / precessingWallWidth ω) * Real.sin (ω * τ + Φ0) = 0 := by
    linarith [hsol.2]
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  simp [hlam, hσ0, precessingWallWidth_ne_zero hω, hsin] at h2

/-- Under `λ ≠ 0` and `ω ≠ 0`, `precessingNeel` never solves `IsContinuumSigmaModelSOT lam α β e3`
for all `x, τ` (regardless of `α, β`). -/
theorem not_forall_isContinuumSigmaModelSOT_dm_precessingNeel {lam α β σ ω : ℝ}
    (hlam : lam ≠ 0) (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (hω0 : ω ≠ 0) (x0 Φ0 : ℝ) :
    ¬ ∀ x τ, IsContinuumSigmaModelSOT lam α β e3 (precessingNeel σ x0 ω Φ0 x τ)
        (precessingNeel_t σ x0 ω Φ0 x τ) (precessingNeel_tt σ x0 ω Φ0 x τ)
        (precessingNeel_x σ x0 ω Φ0 x τ) (precessingNeel_xx σ x0 ω Φ0 x τ) := by
  intro hall
  let τ1 := (Real.pi / 2 - Φ0) / ω; let τ2 := (-(Real.pi / 2) - Φ0) / ω
  have hsol1 := hall x0 τ1; have hsol2 := hall x0 τ2
  rw [precessingNeel_def, precessingNeel_t_def, precessingNeel_tt_def, precessingNeel_x_def,
    precessingNeel_xx_def, isContinuumSigmaModelSOT_spherical_e3_dm_separated_iff] at hsol1 hsol2
  have h2_1 := hsol1.2; have h2_2 := hsol2.2
  rw [dwTheta_at_center, Real.sin_pi_div_two, one_mul,
    deriv_dwTheta_at_center (precessingWallWidth_ne_zero hω),
    show ω * τ1 + Φ0 = Real.pi / 2 by simp only [τ1]; field_simp [hω0]; ring,
    Real.sin_pi_div_two, mul_one] at h2_1
  rw [dwTheta_at_center, Real.sin_pi_div_two, one_mul,
    deriv_dwTheta_at_center (precessingWallWidth_ne_zero hω),
    show ω * τ2 + Φ0 = -(Real.pi / 2) by simp only [τ2]; field_simp [hω0]; ring,
    Real.sin_neg, Real.sin_pi_div_two] at h2_2
  exact (mul_eq_zero.mp (show 4 * lam * (σ / precessingWallWidth ω) = 0 by linarith)).elim
    (fun h ↦ hlam (by linarith)) fun h ↦ (by rintro rfl; norm_num at hσ : σ ≠ 0)
      ((div_eq_zero_iff.mp h).resolve_right (precessingWallWidth_ne_zero hω))

/-- For `ω = 0`, `β = 0`, `Φ₀ = 0`, the static Néel domain wall still solves the PDE for all
`λ`. -/
theorem isContinuumSigmaModelSOT_dm_static_dwTheta {lam α σ : ℝ} (hσ : σ ^ 2 = 1) (x0 x τ : ℝ) :
    IsContinuumSigmaModelSOT lam α 0 e3 (precessingNeel σ x0 0 0 x τ)
      (precessingNeel_t σ x0 0 0 x τ) (precessingNeel_tt σ x0 0 0 x τ)
      (precessingNeel_x σ x0 0 0 x τ) (precessingNeel_xx σ x0 0 0 x τ) := by
  rw [precessingNeel_def, precessingNeel_t_def, precessingNeel_tt_def, precessingNeel_x_def,
    precessingNeel_xx_def, isContinuumSigmaModelSOT_spherical_e3_dm_separated_iff]
  exact ⟨by have hode := dwTheta_precessing_ode hσ (by norm_num : (0 : ℝ) ^ 2 < 1) x0 x; linarith,
    by simp⟩

/-- Lorentz-boost invariance of the undamped model `IsContinuumSigmaModelSOT 0 0 β phat` under
`(ξ, τ̃) = (γ (x - v τ), γ (τ - v x))` with `γ² (1 - v²) = 1` (`DWcurrent.tex:564`). -/
theorem isContinuumSigmaModelSOT_lorentzBoost_undamped {β v γ : ℝ}
    (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (phat n n_s n_ss n_ξ n_ξξ n_ξs : Vec3) :
    IsContinuumSigmaModelSOT 0 0 β phat n n_s n_ss n_ξ n_ξξ ↔
      IsContinuumSigmaModelSOT 0 0 β phat n
        (γ • (n_s - v • n_ξ)) (γ ^ 2 • (n_ss - (2 * v) • n_ξs + v ^ 2 • n_ξξ))
        (γ • (n_ξ - v • n_s)) (γ ^ 2 • (n_ξξ - (2 * v) • n_ξs + v ^ 2 • n_ss)) := by
  simp only [isContinuumSigmaModelSOT_iff, continuumEffectiveField_def, mul_zero, zero_smul,
    sub_zero, add_zero]
  rw [show γ ^ 2 • (n_ss - (2 * v) • n_ξs + v ^ 2 • n_ξξ) -
      (γ ^ 2 • (n_ξξ - (2 * v) • n_ξs + v ^ 2 • n_ss) + n 2 • e3) + β • cross3 n phat =
      n_ss - (n_ξξ + n 2 • e3) + β • cross3 n phat from by
    apply vec3_ext <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      [linear_combination (n_ss 0 - n_ξξ 0) * hγ; linear_combination (n_ss 1 - n_ξξ 1) * hγ;
       linear_combination (n_ss 2 - n_ξξ 2) * hγ]]

/-- Lorentz-boosted precessing Néel wall `(x, τ) ↦ precessingNeel (γ(x - vτ), γ(τ - vx))`. -/
noncomputable def lorentzBoostPrecessingNeel (σ x0 ω Φ0 v γ x τ : ℝ) : Vec3 :=
  precessingNeel σ x0 ω Φ0 (γ * (x - v * τ)) (γ * (τ - v * x))

lemma lorentzBoostPrecessingNeel_def (σ x0 ω Φ0 v γ x τ : ℝ) :
    lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ x τ =
      neelSpherical (dwTheta σ x0 (precessingWallWidth ω) (γ * (x - v * τ)))
        (ω * (γ * (τ - v * x)) + Φ0) := by
  rw [lorentzBoostPrecessingNeel, precessingNeel_def]

private lemma hasDerivAt_linear (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).add_const b
private lemma hasDerivAt_dwTheta_linear {l : ℝ} (hl : l ≠ 0) (σ x0 u c t : ℝ) :
    HasDerivAt (fun s ↦ dwTheta σ x0 l (u * s + c))
      (u * deriv (dwTheta σ x0 l) (u * t + c)) t := by
  have h0 := hasDerivAt_dwTheta hl σ x0 (u * t + c); rw [← h0.deriv] at h0
  exact (h0.comp t (hasDerivAt_linear u c t)).congr_deriv (by ring)
private lemma hasDerivAt_deriv_dwTheta_linear {l : ℝ} (hl : l ≠ 0) (σ x0 u c t : ℝ) :
    HasDerivAt (fun s ↦ deriv (dwTheta σ x0 l) (u * s + c))
      (u * deriv (deriv (dwTheta σ x0 l)) (u * t + c)) t := by
  have h0 := hasDerivAt_deriv_dwTheta hl σ x0 (u * t + c); rw [← h0.deriv] at h0
  have h1 := h0.comp t (hasDerivAt_linear u c t)
  exact h1.congr_deriv (mul_comm _ _)
private lemma deriv_neel_linear {l : ℝ} (hl : l ≠ 0) (σ x0 u c w d s : ℝ) :
    deriv (fun t ↦ neelSpherical (dwTheta σ x0 l (u * t + c)) (w * t + d)) s =
      nDotSpherical (dwTheta σ x0 l (u * s + c)) (w * s + d)
        (u * deriv (dwTheta σ x0 l) (u * s + c)) w :=
  (hasDerivAt_neelSpherical (hasDerivAt_dwTheta_linear hl σ x0 u c s)
    (hasDerivAt_linear w d s)).deriv
private lemma deriv2_neel_linear {l : ℝ} (hl : l ≠ 0) (σ x0 u c w d s : ℝ) :
    deriv (fun t ↦ deriv (fun r ↦
      neelSpherical (dwTheta σ x0 l (u * r + c)) (w * r + d)) t) s =
      nDDotSpherical (dwTheta σ x0 l (u * s + c)) (w * s + d)
        (u * deriv (dwTheta σ x0 l) (u * s + c))
        (u ^ 2 * deriv (deriv (dwTheta σ x0 l)) (u * s + c)) w 0 := by
  simp_rw [deriv_neel_linear hl]
  exact (hasDerivAt_nDotSpherical (hasDerivAt_dwTheta_linear hl σ x0 u c s)
    (((hasDerivAt_deriv_dwTheta_linear hl σ x0 u c s).const_mul u).congr_deriv (by ring))
    (hasDerivAt_linear w d s) (hasDerivAt_const s w)).deriv
private lemma lorentzBoost_precessing_derivs {ω : ℝ} (hω : ω ^ 2 < 1)
    (σ x0 Φ0 v γ x τ : ℝ) :
    let ξ := γ * (x - v * τ); let θ := dwTheta σ x0 (precessingWallWidth ω) ξ
    let θ' := deriv (dwTheta σ x0 (precessingWallWidth ω)) ξ
    let θ'' := deriv (deriv (dwTheta σ x0 (precessingWallWidth ω))) ξ
    let φ := ω * (γ * (τ - v * x)) + Φ0
    deriv (fun t ↦ lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ x t) τ =
      nDotSpherical θ φ (-γ * v * θ') (γ * ω) ∧
    deriv (fun t ↦ deriv (fun s ↦ lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ x s) t) τ =
      nDDotSpherical θ φ (-γ * v * θ') ((γ * v) ^ 2 * θ'') (γ * ω) 0 ∧
    deriv (fun y ↦ lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ y τ) x =
      nDotSpherical θ φ (γ * θ') (-γ * v * ω) ∧
    deriv (fun y ↦ deriv (fun z ↦ lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ z τ) y) x =
      nDDotSpherical θ φ (γ * θ') (γ ^ 2 * θ'') (-γ * v * ω) 0 := by
  dsimp only
  have hl := precessingWallWidth_ne_zero hω
  have htau : (fun t ↦ lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ x t) =
      fun t ↦ neelSpherical (dwTheta σ x0 (precessingWallWidth ω) ((-γ * v) * t + γ * x))
        ((γ * ω) * t + (Φ0 - γ * v * ω * x)) := by
    funext t; rw [lorentzBoostPrecessingNeel_def]; ring_nf
  have hx : (fun y ↦ lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ y τ) =
      fun y ↦ neelSpherical (dwTheta σ x0 (precessingWallWidth ω) (γ * y + (-γ * v * τ)))
        ((-γ * v * ω) * y + (γ * ω * τ + Φ0)) := by
    funext y; rw [lorentzBoostPrecessingNeel_def]; ring_nf
  simp_rw [htau, hx, deriv2_neel_linear hl, deriv_neel_linear hl]
  rw [show (-γ * v) * τ + γ * x = γ * (x - v * τ) by ring,
    show (γ * ω) * τ + (Φ0 - γ * v * ω * x) = ω * (γ * (τ - v * x)) + Φ0 by ring,
    show γ * x + (-γ * v * τ) = γ * (x - v * τ) by ring,
    show (-γ * v * ω) * x + (γ * ω * τ + Φ0) = ω * (γ * (τ - v * x)) + Φ0 by ring,
    show (-γ * v) ^ 2 = (γ * v) ^ 2 by ring]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- In the conservative case (`α = 0, β = 0`), boosting `precessingNeel` solves the PDE
(`DWcurrent.tex:564`). -/
theorem isContinuumSigmaModelSOT_lorentzBoost_conservative_precessingNeel {σ ω v γ : ℝ}
    (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (x0 Φ0 x τ : ℝ) :
    let n := lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ
    IsContinuumSigmaModelSOT 0 0 0 e3 (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  rcases lorentzBoost_precessing_derivs hω σ x0 Φ0 v γ x τ with ⟨ht1, ht2, hx1, hx2⟩
  dsimp only; rw [ht1, ht2, hx1, hx2, lorentzBoostPrecessingNeel_def,
    isContinuumSigmaModelSOT_spherical_e3_iff,
    (hasDerivAt_deriv_dwTheta_precessing hσ hω x0 (γ * (x - v * τ))).deriv]
  refine ⟨?_, by ring⟩
  linear_combination -Real.sin (dwTheta σ x0 (precessingWallWidth ω) (γ * (x - v * τ))) *
    Real.cos (dwTheta σ x0 (precessingWallWidth ω) (γ * (x - v * τ))) * hγ

/-- For nonzero damping `α ≠ 0` and `v ≠ 0` (`γ² (1 - v²) = 1`), the Lorentz boost of
`precessingNeel` fails `IsContinuumSigmaModelSOT 0 α β e3` at `x = v τ + x₀ / γ`
(`DWcurrent.tex:565`). -/
theorem lorentzBoost_precessingNeel_not_isContinuumSigmaModelSOT {α β σ ω v γ : ℝ}
    (hα : α ≠ 0) (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (hv : v ≠ 0)
    (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (x0 Φ0 τ : ℝ) :
    let x := v * τ + x0 / γ; let n := lorentzBoostPrecessingNeel σ x0 ω Φ0 v γ
    ¬ IsContinuumSigmaModelSOT 0 α β e3 (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  intro x n hsol
  have hγ0 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  rcases lorentzBoost_precessing_derivs hω σ x0 Φ0 v γ x τ with ⟨ht1, ht2, hx1, hx2⟩
  dsimp only [n] at hsol; rw [ht1, ht2, hx1, hx2, lorentzBoostPrecessingNeel_def,
    show γ * (x - v * τ) = x0 by simp only [x]; field_simp [hγ0]; ring,
    isContinuumSigmaModelSOT_spherical_e3_iff] at hsol
  have h1 := hsol.1; rw [(hasDerivAt_deriv_dwTheta_precessing hσ hω x0 x0).deriv] at h1
  have hlin : α * γ * v * (σ / precessingWallWidth ω) = 0 := by
    rw [← deriv_dwTheta_at_center (precessingWallWidth_ne_zero hω) σ x0]
    linear_combination -h1 - Real.sin (dwTheta σ x0 (precessingWallWidth ω) x0) *
      Real.cos (dwTheta σ x0 (precessingWallWidth ω) x0) * hγ
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  simp [hα, hγ0, hv, hσ0, precessingWallWidth_ne_zero hω] at hlin

/-! ### Total and half-line magnetization and `ω → 1⁻` divergence (`DWcurrent.tex:573–585`) -/

theorem cross3_precessingNeel_t_zero {σ ω : ℝ} (hσ : σ ^ 2 = 1) (_hω : ω ^ 2 < 1) (x τ : ℝ) :
    cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 =
      σ * ω * Real.cos (ω * τ) *
        (Real.tanh (x / precessingWallWidth ω) * (Real.cosh (x / precessingWallWidth ω))⁻¹) := by
  simp [precessingNeel_def, precessingNeel_t_def, nDotSpherical_def, cross3_zero_apply,
    sin_dwTheta_of_sq_eq_one hσ, cos_dwTheta_of_sq_eq_one hσ]; ring

theorem cross3_precessingNeel_t_one {σ ω : ℝ} (hσ : σ ^ 2 = 1) (_hω : ω ^ 2 < 1) (x τ : ℝ) :
    cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1 =
      σ * ω * Real.sin (ω * τ) *
        (Real.tanh (x / precessingWallWidth ω) * (Real.cosh (x / precessingWallWidth ω))⁻¹) := by
  simp [precessingNeel_def, precessingNeel_t_def, nDotSpherical_def, cross3_one_apply,
    sin_dwTheta_of_sq_eq_one hσ, cos_dwTheta_of_sq_eq_one hσ]; ring

theorem cross3_precessingNeel_t_two {σ ω : ℝ} (hσ : σ ^ 2 = 1) (_hω : ω ^ 2 < 1) (x τ : ℝ) :
    cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 2 =
      ω * (Real.cosh (x / precessingWallWidth ω))⁻¹ ^ 2 := by
  simp [precessingNeel_def, precessingNeel_t_def, nDotSpherical_def, cross3_two_apply,
    sin_dwTheta_of_sq_eq_one hσ]
  linear_combination (ω * (Real.cosh (x / precessingWallWidth ω))⁻¹ ^ 2) *
    Real.cos_sq_add_sin_sq (ω * τ)

/-- Spatial oddness of the first magnetization density component `m₁(-x, τ) = -m₁(x, τ)`
(`DWcurrent.tex:578`). -/
theorem cross3_precessingNeel_t_zero_neg {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (x τ : ℝ) :
    cross3 (precessingNeel σ 0 ω 0 (-x) τ) (precessingNeel_t σ 0 ω 0 (-x) τ) 0 =
      -cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 := by
  rw [cross3_precessingNeel_t_zero hσ hω, cross3_precessingNeel_t_zero hσ hω,
    neg_div, Real.tanh_neg, Real.cosh_neg]
  ring

/-- Spatial oddness of the second magnetization density component `m₂(-x, τ) = -m₂(x, τ)`
(`DWcurrent.tex:578`). -/
theorem cross3_precessingNeel_t_one_neg {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1) (x τ : ℝ) :
    cross3 (precessingNeel σ 0 ω 0 (-x) τ) (precessingNeel_t σ 0 ω 0 (-x) τ) 1 =
      -cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1 := by
  rw [cross3_precessingNeel_t_one hσ hω, cross3_precessingNeel_t_one hσ hω,
    neg_div, Real.tanh_neg, Real.cosh_neg]
  ring

/-- Perpendicular total magnetization `ℳ₃ = √2 s ω ℓ` (`DWcurrent.tex:575`). -/
theorem totalMagnetization_precessingNeel_two {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    totalMagnetization s (fun x ↦ precessingNeel σ 0 ω 0 x τ)
      (fun x ↦ precessingNeel_t σ 0 ω 0 x τ) 2 = Real.sqrt 2 * s * ω * precessingWallWidth ω := by
  rw [totalMagnetization_apply]; simp_rw [cross3_precessingNeel_t_two hσ hω]
  rw [MeasureTheory.integral_const_mul, integral_inv_cosh_sq_div (precessingWallWidth_ne_zero hω),
    abs_of_pos (precessingWallWidth_pos hω), show (s / Real.sqrt 2) *
      (ω * (2 * precessingWallWidth ω)) = ((2 : ℝ) / Real.sqrt 2) * s * ω *
      precessingWallWidth ω by ring, show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 by
      rw [div_eq_iff (Real.sqrt_pos.mpr two_pos).ne', Real.mul_self_sqrt two_pos.le]]

theorem totalMagnetization_precessingNeel_two_eq_div {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    totalMagnetization s (fun x ↦ precessingNeel σ 0 ω 0 x τ)
      (fun x ↦ precessingNeel_t σ 0 ω 0 x τ) 2 =
        Real.sqrt 2 * s * (ω / Real.sqrt (1 - ω ^ 2)) := by
  rw [totalMagnetization_precessingNeel_two hσ hω, precessingWallWidth_def]; ring

/-- In-plane total magnetization vanishes (`ℳ₁ = 0` and `ℳ₂ = 0`, `DWcurrent.tex:578`). -/
theorem totalMagnetization_precessingNeel_zero {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    totalMagnetization s (fun x ↦ precessingNeel σ 0 ω 0 x τ)
      (fun x ↦ precessingNeel_t σ 0 ω 0 x τ) 0 = 0 := by
  rw [totalMagnetization_apply]; simp_rw [cross3_precessingNeel_t_zero hσ hω]
  rw [MeasureTheory.integral_const_mul,
    integral_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω), mul_zero, mul_zero]
theorem totalMagnetization_precessingNeel_one {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    totalMagnetization s (fun x ↦ precessingNeel σ 0 ω 0 x τ)
      (fun x ↦ precessingNeel_t σ 0 ω 0 x τ) 1 = 0 := by
  rw [totalMagnetization_apply]; simp_rw [cross3_precessingNeel_t_one hσ hω]
  rw [MeasureTheory.integral_const_mul,
    integral_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω), mul_zero, mul_zero]

/-- Real and imaginary parts of the right half-line magnetization for general `σ² = 1`
(`DWcurrent.tex:582`). -/
theorem rightHalfMagnetization_precessingNeel_zero {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    (s / Real.sqrt 2) * ∫ x in Set.Ioi (0 : ℝ),
        cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 =
      σ * (s / Real.sqrt 2) * (ω / Real.sqrt (1 - ω ^ 2)) * Real.cos (ω * τ) := by
  simp_rw [cross3_precessingNeel_t_zero hσ hω]; rw [MeasureTheory.integral_const_mul,
    integral_Ioi_tanh_mul_inv_cosh_div (precessingWallWidth_pos hω), precessingWallWidth_def]
  ring
theorem rightHalfMagnetization_precessingNeel_one {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    (s / Real.sqrt 2) * ∫ x in Set.Ioi (0 : ℝ),
        cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1 =
      σ * (s / Real.sqrt 2) * (ω / Real.sqrt (1 - ω ^ 2)) * Real.sin (ω * τ) := by
  simp_rw [cross3_precessingNeel_t_one hσ hω]; rw [MeasureTheory.integral_const_mul,
    integral_Ioi_tanh_mul_inv_cosh_div (precessingWallWidth_pos hω), precessingWallWidth_def]
  ring

/-- Right half-line complex magnetization for general `σ² = 1` (`tan(Θ / 2) = exp(σ x / ℓ)`). -/
theorem rightHalfMagnetization_precessingNeel_complex {σ ω : ℝ} (hσ : σ ^ 2 = 1)
    (hω : ω ^ 2 < 1) (s τ : ℝ) :
    ((s / Real.sqrt 2 : ℝ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        ((cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 : ℂ) +
          Complex.I * (cross3 (precessingNeel σ 0 ω 0 x τ)
            (precessingNeel_t σ 0 ω 0 x τ) 1 : ℂ)) =
      (σ : ℂ) * ((s / Real.sqrt 2 : ℝ) : ℂ) * ((ω / Real.sqrt (1 - ω ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω * τ : ℝ)) := by
  have hint_eq :
      (fun x : ℝ ↦ (cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 : ℂ) +
        Complex.I * (cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1 : ℂ)) =
      fun x : ℝ ↦ (((σ * ω * Real.cos (ω * τ) : ℝ) : ℂ) +
        Complex.I * ((σ * ω * Real.sin (ω * τ) : ℝ) : ℂ)) * Complex.ofRealCLM
          (Real.tanh (x / precessingWallWidth ω) *
            (Real.cosh (x / precessingWallWidth ω))⁻¹) := by
    funext x; rw [cross3_precessingNeel_t_zero hσ hω, cross3_precessingNeel_t_one hσ hω]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  rw [hint_eq, MeasureTheory.integral_const_mul, Complex.ofRealCLM.integral_comp_comm
    (integrableOn_tanh_mul_inv_cosh_div_Ioi (precessingWallWidth_ne_zero hω))]
  simp only [Complex.ofRealCLM_apply]
  rw [integral_Ioi_tanh_mul_inv_cosh_div (precessingWallWidth_pos hω), precessingWallWidth_def,
    mul_comm Complex.I ((ω * τ : ℝ) : ℂ), Complex.exp_mul_I]; push_cast; ring

/-- Right half-line complex magnetization for the `σ = -1` wall profile (`tan(Θ / 2) = e^{-x/ℓ}`),
yielding `ℳ₁ + i ℳ₂ = -(s / √2) (ω / √(1 - ω²)) e^{i ω τ}` (`DWcurrent.tex:582`). -/
theorem rightHalfMagnetization_precessingNeel_neg_one_complex {ω : ℝ} (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    ((s / Real.sqrt 2 : ℝ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        ((cross3 (precessingNeel (-1) 0 ω 0 x τ) (precessingNeel_t (-1) 0 ω 0 x τ) 0 : ℂ) +
          Complex.I * (cross3 (precessingNeel (-1) 0 ω 0 x τ)
            (precessingNeel_t (-1) 0 ω 0 x τ) 1 : ℂ)) =
      -((s / Real.sqrt 2 : ℝ) : ℂ) * ((ω / Real.sqrt (1 - ω ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω * τ : ℝ)) := by
  simpa using rightHalfMagnetization_precessingNeel_complex (by norm_num : (-1 : ℝ) ^ 2 = 1)
    hω s τ

/-- Real and imaginary parts of the left half-line magnetization (`x ∈ (-∞, 0)`,
`DWcurrent.tex:584`). -/
theorem leftHalfMagnetization_precessingNeel_zero {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    (s / Real.sqrt 2) * ∫ x in Set.Iio (0 : ℝ),
        cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 =
      -σ * (s / Real.sqrt 2) * (ω / Real.sqrt (1 - ω ^ 2)) * Real.cos (ω * τ) := by
  have hint : Integrable
      (fun x : ℝ ↦ cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0) := by
    simp_rw [cross3_precessingNeel_t_zero hσ hω]
    exact (integrable_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω)).const_mul _
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [Set.compl_Iic, MeasureTheory.integral_Iic_eq_integral_Iio] at hsplit
  have htot := totalMagnetization_precessingNeel_zero hσ hω s τ
  rw [totalMagnetization_apply, ← hsplit, mul_add] at htot
  have hright := rightHalfMagnetization_precessingNeel_zero hσ hω s τ
  linarith

theorem leftHalfMagnetization_precessingNeel_one {σ ω : ℝ} (hσ : σ ^ 2 = 1) (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    (s / Real.sqrt 2) * ∫ x in Set.Iio (0 : ℝ),
        cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1 =
      -σ * (s / Real.sqrt 2) * (ω / Real.sqrt (1 - ω ^ 2)) * Real.sin (ω * τ) := by
  have hint : Integrable
      (fun x : ℝ ↦ cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1) := by
    simp_rw [cross3_precessingNeel_t_one hσ hω]
    exact (integrable_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω)).const_mul _
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [Set.compl_Iic, MeasureTheory.integral_Iic_eq_integral_Iio] at hsplit
  have htot := totalMagnetization_precessingNeel_one hσ hω s τ
  rw [totalMagnetization_apply, ← hsplit, mul_add] at htot
  have hright := rightHalfMagnetization_precessingNeel_one hσ hω s τ
  linarith

/-- Left half-line complex magnetization (`x ∈ (-∞, 0)`, `DWcurrent.tex:584`), opposite in sign
to the right half-line magnetization. -/
theorem leftHalfMagnetization_precessingNeel_complex {σ ω : ℝ} (hσ : σ ^ 2 = 1)
    (hω : ω ^ 2 < 1) (s τ : ℝ) :
    ((s / Real.sqrt 2 : ℝ) : ℂ) * ∫ x in Set.Iio (0 : ℝ),
        ((cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 : ℂ) +
          Complex.I * (cross3 (precessingNeel σ 0 ω 0 x τ)
            (precessingNeel_t σ 0 ω 0 x τ) 1 : ℂ)) =
      -(σ : ℂ) * ((s / Real.sqrt 2 : ℝ) : ℂ) * ((ω / Real.sqrt (1 - ω ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω * τ : ℝ)) := by
  have hint_eq :
      (fun x : ℝ ↦ (cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 0 : ℂ) +
        Complex.I * (cross3 (precessingNeel σ 0 ω 0 x τ) (precessingNeel_t σ 0 ω 0 x τ) 1 : ℂ)) =
      fun x : ℝ ↦ (((σ * ω * Real.cos (ω * τ) : ℝ) : ℂ) +
        Complex.I * ((σ * ω * Real.sin (ω * τ) : ℝ) : ℂ)) * Complex.ofRealCLM
          (Real.tanh (x / precessingWallWidth ω) *
            (Real.cosh (x / precessingWallWidth ω))⁻¹) := by
    funext x; rw [cross3_precessingNeel_t_zero hσ hω, cross3_precessingNeel_t_one hσ hω]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hint_ioi := integral_Ioi_tanh_mul_inv_cosh_div (precessingWallWidth_pos hω)
  have hint_tot := integral_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω)
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ)))
    (integrable_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω))
  rw [Set.compl_Iic, MeasureTheory.integral_Iic_eq_integral_Iio, hint_tot, hint_ioi] at hsplit
  rw [hint_eq, MeasureTheory.integral_const_mul, Complex.ofRealCLM.integral_comp_comm
    (integrable_tanh_mul_inv_cosh_div (precessingWallWidth_ne_zero hω)).integrableOn]
  simp only [Complex.ofRealCLM_apply]
  rw [show ∫ x in Set.Iio (0 : ℝ), Real.tanh (x / precessingWallWidth ω) *
      (Real.cosh (x / precessingWallWidth ω))⁻¹ = -precessingWallWidth ω by linarith,
    precessingWallWidth_def, mul_comm Complex.I ((ω * τ : ℝ) : ℂ), Complex.exp_mul_I]
  push_cast; ring

/-- Left half-line complex magnetization for the `σ = -1` wall profile (`tan(Θ / 2) = e^{-x/ℓ}`),
yielding `ℳ₁ + i ℳ₂ = (s / √2) (ω / √(1 - ω²)) e^{i ω τ}` (`DWcurrent.tex:584`). -/
theorem leftHalfMagnetization_precessingNeel_neg_one_complex {ω : ℝ} (hω : ω ^ 2 < 1)
    (s τ : ℝ) :
    ((s / Real.sqrt 2 : ℝ) : ℂ) * ∫ x in Set.Iio (0 : ℝ),
        ((cross3 (precessingNeel (-1) 0 ω 0 x τ) (precessingNeel_t (-1) 0 ω 0 x τ) 0 : ℂ) +
          Complex.I * (cross3 (precessingNeel (-1) 0 ω 0 x τ)
            (precessingNeel_t (-1) 0 ω 0 x τ) 1 : ℂ)) =
      ((s / Real.sqrt 2 : ℝ) : ℂ) * ((ω / Real.sqrt (1 - ω ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω * τ : ℝ)) := by
  simpa using leftHalfMagnetization_precessingNeel_complex (by norm_num : (-1 : ℝ) ^ 2 = 1)
    hω s τ

/-- Divergence of `ℓ(ω) → +∞` and perpendicular magnetization as `ω → 1⁻`
(`DWcurrent.tex:585`). -/
theorem tendsto_precessingWallWidth_atOne_left :
    Tendsto precessingWallWidth (𝓝[<] (1 : ℝ)) atTop := by
  have hsub0 : Tendsto (fun ω : ℝ ↦ 1 - ω ^ 2) (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).pow 2)
  have hsqrt_gt : Tendsto (fun ω : ℝ ↦ Real.sqrt (1 - ω ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (hsub0.mono_left nhdsWithin_le_nhds), by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin] with ω h0 h1
      exact Real.sqrt_pos.mpr (by nlinarith [Set.mem_Ioi.mp h0, Set.mem_Iio.mp h1])⟩
  exact (tendsto_inv_nhdsGT_zero.comp hsqrt_gt).congr fun ω ↦ by
    rw [Function.comp_apply, precessingWallWidth_def, one_div]
theorem tendsto_precessingMagnetization_atOne_left {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ω : ℝ ↦ Real.sqrt 2 * s * (ω / Real.sqrt (1 - ω ^ 2)))
      (𝓝[<] (1 : ℝ)) atTop := by
  have hpref0 : Tendsto (fun ω : ℝ ↦ Real.sqrt 2 * s * ω) (𝓝 (1 : ℝ)) (𝓝 (Real.sqrt 2 * s * 1)) :=
    (tendsto_const_nhds (x := Real.sqrt 2 * s)).mul tendsto_id
  exact ((hpref0.mono_left nhdsWithin_le_nhds).pos_mul_atTop
    (by simpa using mul_pos (Real.sqrt_pos.mpr two_pos) hs)
    tendsto_precessingWallWidth_atOne_left).congr fun ω ↦ by rw [precessingWallWidth_def]; ring
theorem tendsto_totalMagnetization_precessingNeel_atOne_left {σ s : ℝ} (hσ : σ ^ 2 = 1)
    (hs : 0 < s) (τ : ℝ) :
    Tendsto (fun ω ↦ totalMagnetization s (fun x ↦ precessingNeel σ 0 ω 0 x τ)
      (fun x ↦ precessingNeel_t σ 0 ω 0 x τ) 2) (𝓝[<] (1 : ℝ)) atTop := by
  refine (tendsto_precessingMagnetization_atOne_left hs).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
    self_mem_nhdsWithin] with ω h0 h1
  exact (totalMagnetization_precessingNeel_two_eq_div hσ
    (by nlinarith [Set.mem_Ioi.mp h0, Set.mem_Iio.mp h1]) s τ).symm

end Papers.arxiv_2509_22241
