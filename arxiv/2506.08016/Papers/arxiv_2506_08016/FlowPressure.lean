/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08016.Characteristics
public import Papers.arxiv_2506_08016.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Transport Integration and Exact Stratified Azimuthal Flow Synthesis

This module synthesizes the cylindrical Euler reduction (`Kinematics`) and the hyperbolic
characteristic curves and exact velocity-pressure formulas (`Characteristics`) to formalize the
characteristic transport integration, forward solution synthesis, full 3D rotating boundary-value
lifting, converse characterization and uniqueness, and genuinely stratified non-vacuity in Section 3
(lines 225–324) of *Stratified equatorial flows in cylindrical coordinates with surface tension*
(`arXiv:2506.08016v1`):

1. **Characteristic ODE and equatorial transport integration**: proves
   `hasDerivAt_vorticityFlux_char` along characteristic curves `(charR r θ s, charTheta s)` inside
   an open set `O ⊆ ℝ × ℝ` and integrates it from `0` to `charTime θ`
   (`vorticityFlux_sub_zero_eq_mul_integral`).
2. **Modified velocity and equatorial vorticity flux identities**: proves the exact algebraic
   relation `mul_modifiedVel_azimuthalVelocity` for `azimuthalVelocity` and the `@[simp]` equatorial
   evaluation `vorticityFlux_azimuthalVelocity_zero` recovering `F(r)` at `θ = 0`.
3. **Forward synthesis and full 3D cylindrical Euler lifting**: proves
   `satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure` on `(0, ∞) × (-π / 2, π / 2)` for
   `C¹` nonvanishing density `ρ` and continuous equatorial flux `F`, and lifts the exact pair to a
   steady `z`-independent purely azimuthal 3D solution satisfying `SatisfiesUnsteadyEuler`,
   `SatisfiesMassConservation`, `SatisfiesBottomKinematicBC`, and `SatisfiesSurfaceKinematicBC`
   (`satisfiesUnsteadyEuler_azimuthalVelocity_azimuthalPressure`).
4. **Converse characterization, uniqueness, and stratified witness**: proves that every smooth
   solution `(w, p)` of `SatisfiesAzimuthalEuler` on `(0, ∞) × (-π / 2, π / 2)` is uniquely given
   by `azimuthalVelocity` and `azimuthalPressure`
   (`eq_azimuthalVelocity_and_pressure_of_satisfiesAzimuthalEuler`), and exhibits the concrete
   genuinely stratified density `ρ(r, θ) = 1 + r sin² θ` and equatorial flux `F(y) = y²`
   (`exists_stratified_azimuthalEuler_solution`).

## Main declarations

- `Papers.arxiv_2506_08016.hasDerivAt_vorticityFlux_char`,
  `Papers.arxiv_2506_08016.vorticityFlux_sub_zero_eq_mul_integral`
- `Papers.arxiv_2506_08016.mul_modifiedVel_azimuthalVelocity`,
  `Papers.arxiv_2506_08016.vorticityFlux_azimuthalVelocity_zero`
- `Papers.arxiv_2506_08016.satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure`,
  `Papers.arxiv_2506_08016.satisfiesUnsteadyEuler_azimuthalVelocity_azimuthalPressure`
- `Papers.arxiv_2506_08016.eq_azimuthalVelocity_and_pressure_of_satisfiesAzimuthalEuler`,
  `Papers.arxiv_2506_08016.exists_stratified_azimuthalEuler_solution`

## Source correspondence

Corresponds to `formatul_revistei.tex` (lines 225–324):
- `\label{eq:16}` (lines 225–228): `hasDerivAt_vorticityFlux_char`
- Characteristic integration from `0` to `s_0(θ)` (lines 264–265):
  `vorticityFlux_sub_zero_eq_mul_integral`
- `\label{eq:21}` (lines 266–270): `mul_modifiedVel_azimuthalVelocity`,
  `vorticityFlux_azimuthalVelocity_zero`
- `\label{eq:22}`, and full 3D lifting to `\label{eq:5}`, `\label{eq:6}` (lines 272–324):
  `satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure`,
  `satisfiesUnsteadyEuler_azimuthalVelocity_azimuthalPressure`,
  `eq_azimuthalVelocity_and_pressure_of_satisfiesAzimuthalEuler`,
  `exists_stratified_azimuthalEuler_solution`

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2506_08016

/-! ### Section 1: Characteristic Transport ODE and Equatorial Integration -/

/-- Along characteristic trajectories `(charR r θ s, charTheta s)` inside an open set `O ⊆ ℝ × ℝ`,
any `C¹` density `ρ` and `C¹` azimuthal velocity `w` solving the compatibility transport PDE
`(r' sin θ') ∂_r \mathcal{Z} + (cos θ') ∂_θ \mathcal{Z} = (r' cos θ') g ∂_θ ρ` on `O` satisfy the
characteristic ODE `(d / ds) \mathcal{Z}(\widetilde{r}(s), \widetilde{θ}(s)) =
(\widetilde{r}(s) \cos \widetilde{θ}(s)) g ∂_θ ρ(\widetilde{r}(s), \widetilde{θ}(s))`. -/
theorem hasDerivAt_vorticityFlux_char {Ω g : ℝ} {ρ w : ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) O)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) O)
    (hpde : ∀ r' θ', (r', θ') ∈ O →
      (r' * Real.sin θ') * deriv (fun ξ ↦ vorticityFlux Ω ρ w ξ θ') r' +
        Real.cos θ' * deriv (vorticityFlux Ω ρ w r') θ' =
          (r' * Real.cos θ') * g * deriv (ρ r') θ')
    {r θ s : ℝ} (hmem : (charR r θ s, charTheta s) ∈ O) :
    HasDerivAt (fun s' ↦ vorticityFlux Ω ρ w (charR r θ s') (charTheta s'))
      ((charR r θ s * Real.cos (charTheta s)) * g *
        deriv (ρ (charR r θ s)) (charTheta s)) s := by
  set Z := vorticityFlux Ω ρ w
  have hZ : ContDiffOn ℝ 1 (Function.uncurry Z) O := contDiffOn_vorticityFlux hρ hw
  have hdZ : HasFDerivAt (Function.uncurry Z)
      (fderiv ℝ (Function.uncurry Z) (charR r θ s, charTheta s)) (charR r θ s, charTheta s) :=
    ((hZ.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
  have hZr := (hasDerivAt_partial_fst_of_contDiffOn hO hZ hmem).deriv
  have hZθ := (hasDerivAt_partial_snd_of_contDiffOn hO hZ hmem).deriv
  have hchain := hdZ.comp_hasDerivAt s ((hasDerivAt_charR r θ s).prodMk (hasDerivAt_charTheta s))
  refine hchain.congr_deriv ?_
  set D := fderiv ℝ (Function.uncurry Z) (charR r θ s, charTheta s)
  have hlin : (charR r θ s * Real.sin (charTheta s), Real.cos (charTheta s)) =
      (charR r θ s * Real.sin (charTheta s)) • ((1 : ℝ), (0 : ℝ)) +
        Real.cos (charTheta s) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add]
  rw [hlin, D.map_add, D.map_smul, D.map_smul, smul_eq_mul, smul_eq_mul, ← hZr, ← hZθ,
    hpde (charR r θ s) (charTheta s) hmem]

/-- Integrating the characteristic ODE from `0` to `charTime θ` for any solution `(w, p)` of
`SatisfiesAzimuthalEuler` on `(0, ∞) × (-π / 2, π / 2)` with `C¹` density `ρ`, `C¹` velocity `w`,
and `C²` pressure `p` yields `\mathcal{Z}(r, θ) - \mathcal{Z}(r \cos θ, 0) =
g r \cos θ ∫_0^{s_0(θ)} ∂_θ ρ(\widetilde{r}(s), \widetilde{θ}(s)) ds`. -/
theorem vorticityFlux_sub_zero_eq_mul_integral {Ω g : ℝ} {ρ w p : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hw : ContDiffOn ℝ 1 (Function.uncurry w)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hp : ContDiffOn ℝ 2 (Function.uncurry p)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hsol : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      SatisfiesAzimuthalEuler Ω g ρ w p r' θ')
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    vorticityFlux Ω ρ w r θ - vorticityFlux Ω ρ w (r * Real.cos θ) 0 =
      g * r * Real.cos θ *
        ∫ s in (0 : ℝ)..charTime θ, deriv (ρ (charR r θ s)) (charTheta s) := by
  set U := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hUopen : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hmod : ∀ r' θ', (r', θ') ∈ U → SatisfiesModifiedAzimuthalEuler Ω g ρ w p r' θ' :=
    fun r' θ' hmem ↦ (satisfiesAzimuthalEuler_iff_modified hmem.1.ne').mp
      (hsol r' hmem.1 θ' hmem.2)
  have hchar_deriv : ∀ s ∈ Set.uIcc 0 (charTime θ),
      HasDerivAt (fun s' ↦ vorticityFlux Ω ρ w (charR r θ s') (charTheta s'))
        ((r * Real.cos θ * g) * deriv (ρ (charR r θ s)) (charTheta s)) s := by
    intro s _
    have hmem : (charR r θ s, charTheta s) ∈ U := ⟨charR_pos hr hθ s, charTheta_mem_Ioo s⟩
    have hd := hasDerivAt_vorticityFlux_char hUopen hρ hw
      (fun ξ η hξη ↦ vorticityFlux_transport_pde hUopen hp hρ hmod hξη) hmem
    simpa only [charR_mul_cos_charTheta] using hd
  have hint_char : IntervalIntegrable
      (fun s ↦ (r * Real.cos θ * g) * deriv (ρ (charR r θ s)) (charTheta s))
      volume 0 (charTime θ) := by
    have hcont : Continuous
        (fun s ↦ (r * Real.cos θ * g) * deriv (ρ (charR r θ s)) (charTheta s)) :=
      continuous_const.mul ((continuousOn_deriv_rho_theta hρ).comp_continuous
        ((continuous_charR r θ).prodMk continuous_charTheta)
        fun s ↦ ⟨charR_pos hr hθ s, charTheta_mem_Ioo s⟩)
    exact hcont.intervalIntegrable 0 (charTime θ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hchar_deriv hint_char
  rw [charR_charTime r hθ, charTheta_charTime hθ, charR_zero, charTheta_zero,
    intervalIntegral.integral_const_mul] at hftc
  linarith [hftc]

/-! ### Section 2: Modified Velocity and Equatorial Vorticity Flux Identities -/

/-- Algebraic identity `ρ(r, θ) Ω \mathcal{U}(w)(r, θ) = F(r \cos θ) / (r \cos θ) + H(r \cos θ, θ)`
for `w = azimuthalVelocity Ω g ρ F` whenever `Ω ≠ 0` and `ρ r θ ≠ 0`. -/
theorem mul_modifiedVel_azimuthalVelocity {Ω g : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {r θ : ℝ}
    (hΩ : Ω ≠ 0) (hρ : ρ r θ ≠ 0) :
    ρ r θ * Ω * modifiedVel Ω (azimuthalVelocity Ω g ρ F) r θ =
      F (r * Real.cos θ) / (r * Real.cos θ) + stratifiedH g ρ (r * Real.cos θ) θ := by
  rw [modifiedVel_def, azimuthalVelocity_eq_add_stratifiedH]
  field_simp
  ring

/-- Evaluating `vorticityFlux` on `azimuthalVelocity Ω g ρ F` along the equator `θ = 0` recovers the
prescribed equatorial flux profile `F(r)` whenever `Ω ≠ 0`, `r ≠ 0`, and `ρ r 0 ≠ 0`. -/
@[simp, grind =]
theorem vorticityFlux_azimuthalVelocity_zero {Ω g : ℝ} {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {r : ℝ}
    (hΩ : Ω ≠ 0) (hr : r ≠ 0) (hρ : ρ r 0 ≠ 0) :
    vorticityFlux Ω ρ (azimuthalVelocity Ω g ρ F) r 0 = F r := by
  have h := mul_modifiedVel_azimuthalVelocity (g := g) (F := F) (θ := 0) hΩ hρ
  simp only [Real.cos_zero, mul_one, stratifiedH_zero_right, add_zero] at h
  calc vorticityFlux Ω ρ (azimuthalVelocity Ω g ρ F) r 0
      = r * (ρ r 0 * Ω * modifiedVel Ω (azimuthalVelocity Ω g ρ F) r 0) := by
          rw [vorticityFlux_def, Real.cos_zero]; ring
    _ = r * (F r / r) := by rw [h]
    _ = F r := mul_div_cancel₀ (F r) hr

/-! ### Section 3: Forward Synthesis and Full 3D Cylindrical Euler Lifting -/

/-- Forward synthesis of exact steady stratified azimuthal flows: for `Ω ≠ 0`, `0 < a`, `C¹`
nonvanishing density `ρ` on `(0, ∞) × (-π / 2, π / 2)`, and continuous equatorial flux profile `F`
on `(0, ∞)`, `(azimuthalVelocity Ω g ρ F, azimuthalPressure g a p₀ ρ F)` solves
`SatisfiesAzimuthalEuler` at every `(r, θ) ∈ (0, ∞) × (-π / 2, π / 2)`. -/
theorem satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure {Ω g a p₀ : ℝ}
    {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} (hΩ : Ω ≠ 0) (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    SatisfiesAzimuthalEuler Ω g ρ (azimuthalVelocity Ω g ρ F)
      (azimuthalPressure g a p₀ ρ F) r θ := by
  rw [satisfiesAzimuthalEuler_iff_modified hr.ne', satisfiesModifiedAzimuthalEuler_def]
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hU := mul_modifiedVel_azimuthalVelocity (g := g) (F := F) hΩ (hρ_ne r hr θ hθ)
  have hdr := (hasDerivAt_azimuthalPressure_r g p₀ ha hρ hF hr hθ).deriv
  have hdθ := (hasDerivAt_azimuthalPressure_theta g p₀ ha hρ hF hr hθ).deriv
  refine ⟨?_, ?_⟩
  · calc ρ r θ * Ω * Real.cos θ * modifiedVel Ω (azimuthalVelocity Ω g ρ F) r θ
        = Real.cos θ * (ρ r θ * Ω * modifiedVel Ω (azimuthalVelocity Ω g ρ F) r θ) := by ring
      _ = Real.cos θ * (F (r * Real.cos θ) / (r * Real.cos θ) +
            stratifiedH g ρ (r * Real.cos θ) θ) := by rw [hU]
      _ = F (r * Real.cos θ) / r + Real.cos θ * stratifiedH g ρ (r * Real.cos θ) θ := by
            field_simp
      _ = deriv (fun r' ↦ azimuthalPressure g a p₀ ρ F r' θ) r + g * ρ r θ := by
            rw [hdr]; ring
  · calc ρ r θ * r * Ω * Real.sin θ * modifiedVel Ω (azimuthalVelocity Ω g ρ F) r θ
        = r * Real.sin θ * (ρ r θ * Ω * modifiedVel Ω (azimuthalVelocity Ω g ρ F) r θ) := by ring
      _ = r * Real.sin θ * (F (r * Real.cos θ) / (r * Real.cos θ) +
            stratifiedH g ρ (r * Real.cos θ) θ) := by rw [hU]
      _ = Real.tan θ * (F (r * Real.cos θ) +
            r * Real.cos θ * stratifiedH g ρ (r * Real.cos θ) θ) := by
            rw [Real.tan_eq_sin_div_cos]
            field_simp
      _ = -deriv (azimuthalPressure g a p₀ ρ F r) θ := by rw [hdθ]; ring

/-- Full 3D cylindrical Euler lifting: for `Ω ≠ 0`, `0 < a`, `C¹` nonvanishing density `ρ` on
`(0, ∞) × (-π / 2, π / 2)`, and continuous equatorial flux profile `F` on `(0, ∞)`, the steady
`z`-independent purely azimuthal fields `(0, 0, fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ')`
and `(fun _ r' θ' _ ↦ azimuthalPressure g a p₀ ρ F r' θ')` simultaneously satisfy
`SatisfiesUnsteadyEuler`, `SatisfiesMassConservation`, `SatisfiesBottomKinematicBC` for any bed
profile `d : ℝ → ℝ`, and `SatisfiesSurfaceKinematicBC` for any mean radius `R : ℝ` and surface
profile `h : ℝ → ℝ` at every `(t, r, θ, z)` with `r > 0` and `θ ∈ (-π / 2, π / 2)`. -/
theorem satisfiesUnsteadyEuler_azimuthalVelocity_azimuthalPressure {Ω g a p₀ : ℝ}
    {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} (hΩ : Ω ≠ 0) (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) (d : ℝ → ℝ) (R : ℝ) (h : ℝ → ℝ) (t z : ℝ)
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    SatisfiesUnsteadyEuler Ω g (fun _ r' θ' _ ↦ ρ r' θ') 0 0
        (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ')
        (fun _ r' θ' _ ↦ azimuthalPressure g a p₀ ρ F r' θ') t r θ z ∧
      SatisfiesMassConservation (fun _ r' θ' _ ↦ ρ r' θ') 0 0
        (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ') t r θ z ∧
      SatisfiesBottomKinematicBC 0 0
        (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ') (fun θ' _ ↦ d θ') t θ z ∧
      SatisfiesSurfaceKinematicBC R 0 0
        (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ') (fun _ θ' _ ↦ h θ') t θ z :=
  ⟨(satisfiesUnsteadyEuler_azimuthal_iff (hρ_ne r hr θ hθ)).mpr
      (satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure hΩ ha hρ hρ_ne hF hr hθ),
    satisfiesMassConservation_azimuthal ρ (azimuthalVelocity Ω g ρ F) t r θ z,
    satisfiesBottomKinematicBC_azimuthal (azimuthalVelocity Ω g ρ F) d t θ z,
    satisfiesSurfaceKinematicBC_azimuthal R (azimuthalVelocity Ω g ρ F) h t θ z⟩

/-! ### Section 4: Converse Characterization, Uniqueness, and Stratified Witness -/

private lemma eq_zero_of_hasDerivAt_zero_on_strip {q : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hqr : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun ξ ↦ q ξ θ') 0 r')
    (hqθ : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (q r') 0 θ')
    (hqa : q a 0 = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    q r θ = 0 := by
  set V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have h0V : (0 : ℝ) ∈ V := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsubV : Set.uIcc 0 θ ⊆ V := (convex_Ioo _ _).ordConnected.uIcc_subset h0V hθ
  have hftcθ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ' hθ' ↦ hqθ r hr θ' (hsubV hθ')) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftcθ
  have hsubR : Set.uIcc a r ⊆ Set.Ioi 0 := (convex_Ioi 0).ordConnected.uIcc_subset ha hr
  have hftcr := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r' hr' ↦ hqr r' (hsubR hr') 0 h0V) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftcr
  linarith [hftcθ, hftcr, hqa]

/-- Converse characterization and uniqueness of steady stratified azimuthal flows: every solution
`(w, p)` of `SatisfiesAzimuthalEuler` on `(0, ∞) × (-π / 2, π / 2)` with `C¹` velocity `w` and `C²`
pressure `p` (under `Ω ≠ 0`, `0 < a`, and `C¹` nonvanishing density `ρ`) is uniquely determined by
its equatorial vorticity flux `F(x) = \mathcal{Z}(x, 0)` and reference pressure `p(a, 0)` via
`azimuthalVelocity` and `azimuthalPressure`. -/
theorem eq_azimuthalVelocity_and_pressure_of_satisfiesAzimuthalEuler {Ω g a : ℝ}
    {ρ w p : ℝ → ℝ → ℝ} (hΩ : Ω ≠ 0) (ha : 0 < a)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hp : ContDiffOn ℝ 2 (Function.uncurry p)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hsol : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      SatisfiesAzimuthalEuler Ω g ρ w p r' θ')
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    w r θ = azimuthalVelocity Ω g ρ (fun x ↦ vorticityFlux Ω ρ w x 0) r θ ∧
      p r θ = azimuthalPressure g a (p a 0) ρ (fun x ↦ vorticityFlux Ω ρ w x 0) r θ := by
  set V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  set U := Set.Ioi (0 : ℝ) ×ˢ V
  have hUopen : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have h0V : (0 : ℝ) ∈ V := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set F : ℝ → ℝ := fun x ↦ vorticityFlux Ω ρ w x 0
  have hZcont : ContDiffOn ℝ 1 (Function.uncurry (vorticityFlux Ω ρ w)) U :=
    contDiffOn_vorticityFlux hρ hw
  have hFcont : ContinuousOn F (Set.Ioi 0) :=
    (hZcont.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, h0V⟩).congr fun _ _ ↦ by
        simp only [F, Function.comp_apply, Function.uncurry_apply_pair, id_eq]
  have hw_eq : ∀ r' > 0, ∀ θ' ∈ V, w r' θ' = azimuthalVelocity Ω g ρ F r' θ' := by
    intro r' hr' θ' hθ'
    have hcos' : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo hθ'
    have hZsub := vorticityFlux_sub_zero_eq_mul_integral hρ hw hp hsol hr' hθ'
    have hZdef : vorticityFlux Ω ρ w r' θ' =
        ρ r' θ' * r' * Ω * (2 * w r' θ' + r' * Ω * Real.cos θ') * Real.cos θ' := by
      rw [vorticityFlux_def, modifiedVel_def]
    have hρ' : ρ r' θ' ≠ 0 := hρ_ne r' hr' θ' hθ'
    have hr'_ne : r' ≠ 0 := hr'.ne'
    have hcos'_ne : Real.cos θ' ≠ 0 := hcos'.ne'
    have hsolve : 2 * ρ r' θ' * Ω * r' * Real.cos θ' * w r' θ' =
        -(Ω ^ 2 * ρ r' θ' * r' ^ 2 * Real.cos θ' ^ 2) + F (r' * Real.cos θ') +
          (g * r' * Real.cos θ') *
            ∫ s in (0 : ℝ)..charTime θ', deriv (ρ (charR r' θ' s)) (charTheta s) := by
      dsimp only [F]
      linarith [hZsub, hZdef]
    rw [azimuthalVelocity_def]
    calc w r' θ'
        = (2 * ρ r' θ' * Ω * r' * Real.cos θ' * w r' θ') /
            (2 * ρ r' θ' * Ω * r' * Real.cos θ') := by field_simp
      _ = -(Ω * r' * Real.cos θ') / 2 +
            1 / (2 * ρ r' θ' * Ω) * (F (r' * Real.cos θ') / (r' * Real.cos θ') +
              g * ∫ s in (0 : ℝ)..charTime θ', deriv (ρ (charR r' θ' s)) (charTheta s)) := by
            rw [hsolve]
            field_simp
            ring
  refine ⟨hw_eq r hr θ hθ, ?_⟩
  set P := azimuthalPressure g a (p a 0) ρ F
  set q : ℝ → ℝ → ℝ := fun r' θ' ↦ p r' θ' - P r' θ'
  have hp1 : ContDiffOn ℝ 1 (Function.uncurry p) U := hp.of_le one_le_two
  have hq_r : ∀ r' > 0, ∀ θ' ∈ V, HasDerivAt (fun ξ ↦ q ξ θ') 0 r' := by
    intro r' hr' θ' hθ'
    have hmem : (r', θ') ∈ U := ⟨hr', hθ'⟩
    have hpr := hasDerivAt_partial_fst_of_contDiffOn hUopen hp1 hmem
    have hPr := hasDerivAt_azimuthalPressure_r g (p a 0) ha hρ hFcont hr' hθ'
    have hE1 := ((satisfiesAzimuthalEuler_def _ _ _ _ _ _ _).mp (hsol r' hr' θ' hθ')).1
    have hE2 := ((satisfiesAzimuthalEuler_def _ _ _ _ _ _ _).mp
      (satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure (g := g) (p₀ := p a 0)
        hΩ ha hρ hρ_ne hFcont hr' hθ')).1
    rw [← hw_eq r' hr' θ' hθ'] at hE2
    have heq : fderiv ℝ (Function.uncurry p) (r', θ') (1, 0) =
        -g * ρ r' θ' + F (r' * Real.cos θ') / r' +
          Real.cos θ' * stratifiedH g ρ (r' * Real.cos θ') θ' := by
      rw [← hpr.deriv, hE1, ← hE2, hPr.deriv]
    simpa only [q, P, heq, sub_self] using hpr.fun_sub hPr
  have hq_θ : ∀ r' > 0, ∀ θ' ∈ V, HasDerivAt (q r') 0 θ' := by
    intro r' hr' θ' hθ'
    have hmem : (r', θ') ∈ U := ⟨hr', hθ'⟩
    have hpθ := hasDerivAt_partial_snd_of_contDiffOn hUopen hp1 hmem
    have hPθ := hasDerivAt_azimuthalPressure_theta g (p a 0) ha hρ hFcont hr' hθ'
    have hE1 := ((satisfiesAzimuthalEuler_def _ _ _ _ _ _ _).mp (hsol r' hr' θ' hθ')).2
    have hE2 := ((satisfiesAzimuthalEuler_def _ _ _ _ _ _ _).mp
      (satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure (g := g) (p₀ := p a 0)
        hΩ ha hρ hρ_ne hFcont hr' hθ')).2
    rw [← hw_eq r' hr' θ' hθ'] at hE2
    have h1r : 1 / r' ≠ 0 := one_div_ne_zero hr'.ne'
    have hd_eq : deriv (p r') θ' = deriv (P r') θ' :=
      mul_left_cancel₀ h1r (hE1.trans hE2.symm)
    have heq : fderiv ℝ (Function.uncurry p) (r', θ') (0, 1) =
        -Real.tan θ' * (F (r' * Real.cos θ') +
          r' * Real.cos θ' * stratifiedH g ρ (r' * Real.cos θ') θ') := by
      rw [← hpθ.deriv, hd_eq, hPθ.deriv]
    simpa only [q, P, heq, sub_self] using hpθ.fun_sub hPθ
  have hq_a0 : q a 0 = 0 := by
    simp only [q, P, azimuthalPressure_at_bottom_equator, sub_self]
  have hq0 := eq_zero_of_hasDerivAt_zero_on_strip ha hq_r hq_θ hq_a0 hr hθ
  linarith [hq0]

/-- Concrete stratified non-vacuity witness: for any `Ω ≠ 0` and `0 < a`, the genuinely stratified
smooth density `ρ(r, θ) = 1 + r \sin^2 θ` and smooth equatorial flux `F(y) = y^2` satisfy all
hypotheses of `satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure` with nonvanishing polar
density gradient `∂_θ ρ(r, θ) ≠ 0` on `(0, ∞) × (-π / 2, π / 2)`. -/
theorem exists_stratified_azimuthalEuler_solution (Ω g a p₀ : ℝ) (hΩ : Ω ≠ 0) (ha : 0 < a) :
    ∃ (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ),
      ContDiffOn ℝ 1 (Function.uncurry ρ)
        (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ r > 0, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < ρ r θ) ∧
      ContinuousOn F (Set.Ioi 0) ∧
      (∃ r > 0, ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), deriv (ρ r) θ ≠ 0) ∧
      (∀ r > 0, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        SatisfiesAzimuthalEuler Ω g ρ (azimuthalVelocity Ω g ρ F)
          (azimuthalPressure g a p₀ ρ F) r θ) := by
  have hρ : ContDiffOn ℝ 1 (Function.uncurry fun r' θ' ↦ 1 + r' * Real.sin θ' ^ 2)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    contDiffOn_const.add
      (contDiffOn_fst.mul ((Real.contDiff_sin.comp contDiff_snd).pow 2).contDiffOn)
  have hF : ContinuousOn (fun y : ℝ ↦ y ^ 2) (Set.Ioi 0) := (continuous_pow 2).continuousOn
  have hρ_pos : ∀ r > 0, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      0 < 1 + r * Real.sin θ ^ 2 := fun r hr θ _ ↦ by positivity
  refine ⟨fun r θ ↦ 1 + r * Real.sin θ ^ 2, fun y ↦ y ^ 2, hρ, hρ_pos, hF, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, Real.pi / 4,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hd : HasDerivAt (fun θ ↦ 1 + 1 * Real.sin θ ^ 2)
        (2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) (Real.pi / 4) :=
      (((Real.hasDerivAt_sin (Real.pi / 4)).fun_pow 2).const_add 1).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun θ ↦ by ring)) |>.congr_deriv (by ring)
    rw [hd.deriv, Real.sin_pi_div_four, Real.cos_pi_div_four]
    positivity
  · intro r hr θ hθ
    exact satisfiesAzimuthalEuler_azimuthalVelocity_azimuthalPressure hΩ ha hρ
      (fun r' hr' θ' hθ' ↦ (hρ_pos r' hr' θ' hθ').ne') hF hr hθ

end Papers.arxiv_2506_08016
