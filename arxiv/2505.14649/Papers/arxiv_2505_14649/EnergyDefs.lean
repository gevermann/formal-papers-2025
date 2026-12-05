module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2505_14649.BesselInteractions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reduced Multilayer and Bilayer Skyrmion Energy Functions

Formalization of the reduced energy functions, admissible configuration domains, and bilayer
radial energy and optimal radius from N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, and
C. B. Muratov, *Skyrmion stacking in stray field-coupled ultrathin ferromagnetic multilayers*
(`arXiv:2505.14649`), together with partial minimization in the truncation lengths `L_n`, angle
periodicity, derivatives and strict convexity of the self-anisotropy term on `(0, L0Bar⁻¹)`, and
specialization to the zero-DMI bilayer energy. All results are proved under standard Lean axioms.

## Main declarations

* `L0Bar`, `L0Bar_def`, `L0Bar_pos`, `admissibleSet`, `mem_admissibleSet_iff`: threshold cutoff
  constant and admissible domain of radii and rotation angles.
* `pairInteraction`, `pairInteraction_def`, `pairInteraction_zero_left`,
  `pairInteraction_zero_right`, `pairInteraction_periodic_left`, `pairInteraction_periodic_right`:
  pairwise stray-field interaction between two skyrmion layers.
* `selfAnisotropyTerm`, `selfAnisotropyTerm_def`, `selfAnisotropyTerm_zero`,
  `continuousOn_selfAnisotropyTerm`, `hasDerivAt_selfAnisotropyTerm`,
  `hasDerivAt_deriv_selfAnisotropyTerm`, `strictConvexOn_selfAnisotropyTerm`: single-layer
  effective anisotropy energy and its regularity and strict convexity.
* `energyFNFull`, `energyFNFull_def`, `energyFN`, `energyFN_def`, `energyFNFull_ge_energyFN`,
  `energyFNFull_eq_energyFN_iff`, `energyFN_periodic`, `energyFN_angle_mod_two_pi`: full and
  `L_n`-minimized `N`-skyrmion reduced energies, exact `L_n = ρ_n⁻¹` minimization, and angle
  periodicity.
* `energyF2`, `energyF2_def`, `energyF2_eq_energyFN`, `bilayerRadialEnergy`,
  `bilayerRadialEnergy_def`, `bilayerOptimalRadius`, `bilayerOptimalRadius_def`: zero-DMI bilayer
  energy, radial profile function, and closed-form Lambert `W` optimal radius.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{s:Nskyr}` (reduced $N$-skyrmion energy): `energyFNFull`, `pairInteraction`.
  - `\label{energy01}`, `\label{energy02}`: `energyFN`, `energyFNFull_ge_energyFN`,
    `energyFNFull_eq_energyFN_iff`.
  - `\label{eq:ANrn}`, `\label{eq:L0bar}`: `admissibleSet`, `L0Bar`,
    `strictConvexOn_selfAnisotropyTerm`.
  - `\label{energy022}`, `\label{eq:rho2}`: `energyF2`, `energyF2_eq_energyFN`,
    `bilayerRadialEnergy`, `bilayerOptimalRadius`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2505_14649

/-! ### Threshold cutoff constant and admissible domain -/

/-- Threshold cutoff constant `\bar L_0 = \frac{1}{2} e^{2 + \gamma}` ensuring strict convexity
of the single-layer effective anisotropy energy on `(0, L0Bar⁻¹)`. -/
def L0Bar : ℝ :=
  (1 / 2 : ℝ) * Real.exp (2 + Real.eulerMascheroniConstant)

/-- Definitional unfolding of `L0Bar`. -/
theorem L0Bar_def :
    L0Bar = (1 / 2 : ℝ) * Real.exp (2 + Real.eulerMascheroniConstant) := by rfl

/-- Positivity of the threshold cutoff constant `L0Bar`. -/
theorem L0Bar_pos : 0 < L0Bar := by
  rw [L0Bar_def]
  positivity

/-- Admissible domain of skyrmion radii `ρ_n ∈ (0, L0⁻¹)` and rotation angles
`θ_n ∈ [-π, π)` for an `N`-layer stack. -/
def admissibleSet (N : ℕ) (L0 : ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {p | (∀ n, p.1 n ∈ Set.Ioo 0 L0⁻¹) ∧ (∀ n, p.2 n ∈ Set.Ico (-Real.pi) Real.pi)}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (N : ℕ) (L0 : ℝ) :
    admissibleSet N L0 =
      {p | (∀ n, p.1 n ∈ Set.Ioo 0 L0⁻¹) ∧ (∀ n, p.2 n ∈ Set.Ico (-Real.pi) Real.pi)} := by rfl

/-- Membership characterization for `admissibleSet`. -/
@[simp, grind =]
theorem mem_admissibleSet_iff {N : ℕ} {L0 : ℝ} {p : (Fin N → ℝ) × (Fin N → ℝ)} :
    p ∈ admissibleSet N L0 ↔
      (∀ n, 0 < p.1 n ∧ p.1 n < L0⁻¹) ∧ (∀ n, -Real.pi ≤ p.2 n ∧ p.2 n < Real.pi) := by rfl

/-! ### Pairwise stray-field interaction -/

/-- Pairwise dipolar stray-field interaction energy between two skyrmion layers with radii
`ρ₁, ρ₂`, rotation angles `θ₁, θ₂`, and centers `r₁, r₂`. -/
def pairInteraction (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) *
    (3 * Real.cos θ₁ * Real.cos θ₂ *
        Fvv (Real.sqrt (ρ₂ / ρ₁)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂)) -
      Fss (Real.sqrt (ρ₂ / ρ₁)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂))) -
  4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂) *
    (Real.cos θ₁ * Fvs (Real.sqrt (ρ₂ / ρ₁)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂)) -
      Real.cos θ₂ * Fvs (Real.sqrt (ρ₁ / ρ₂)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂)))

/-- Definitional unfolding of `pairInteraction`. -/
theorem pairInteraction_def (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ =
      dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) *
        (3 * Real.cos θ₁ * Real.cos θ₂ *
            Fvv (Real.sqrt (ρ₂ / ρ₁)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂)) -
          Fss (Real.sqrt (ρ₂ / ρ₁)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂))) -
      4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂) *
        (Real.cos θ₁ * Fvs (Real.sqrt (ρ₂ / ρ₁)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂)) -
          Real.cos θ₂ * Fvs (Real.sqrt (ρ₁ / ρ₂)) (‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂))) := by rfl

/-- The pairwise interaction vanishes when the first skyrmion radius is zero. -/
@[simp]
theorem pairInteraction_zero_left (dbar ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    pairInteraction dbar 0 ρ₂ θ₁ θ₂ r₁ r₂ = 0 := by
  rw [pairInteraction_def]
  simp

/-- The pairwise interaction vanishes when the second skyrmion radius is zero. -/
@[simp]
theorem pairInteraction_zero_right (dbar ρ₁ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    pairInteraction dbar ρ₁ 0 θ₁ θ₂ r₁ r₂ = 0 := by
  rw [pairInteraction_def]
  simp

/-- Congruence of `pairInteraction` in the rotation angles via their cosines. -/
theorem pairInteraction_congr_cos {dbar ρ₁ ρ₂ θ₁ θ₂ θ₁' θ₂' : ℝ}
    {r₁ r₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : Real.cos θ₁' = Real.cos θ₁) (h₂ : Real.cos θ₂' = Real.cos θ₂) :
    pairInteraction dbar ρ₁ ρ₂ θ₁' θ₂' r₁ r₂ = pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ := by
  rw [pairInteraction_def, pairInteraction_def, h₁, h₂]

/-- Periodicity of `pairInteraction` in the first rotation angle with period `2π`. -/
theorem pairInteraction_periodic_left (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    pairInteraction dbar ρ₁ ρ₂ (θ₁ + 2 * Real.pi) θ₂ r₁ r₂ =
      pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ :=
  pairInteraction_congr_cos (Real.cos_add_two_pi θ₁) rfl

/-- Periodicity of `pairInteraction` in the second rotation angle with period `2π`. -/
theorem pairInteraction_periodic_right (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    pairInteraction dbar ρ₁ ρ₂ θ₁ (θ₂ + 2 * Real.pi) r₁ r₂ =
      pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ :=
  pairInteraction_congr_cos rfl (Real.cos_add_two_pi θ₂)

/-- The pairwise interaction depends on `r₁, r₂` only through the distance `‖r₁ - r₂‖`. -/
theorem pairInteraction_swap_r (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₂ r₁ = pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ := by
  rw [pairInteraction_def, pairInteraction_def, norm_sub_rev r₂ r₁]

/-! ### Single-layer self-anisotropy term -/

/-- Effective single-layer exchange-anisotropy energy after eliminating the cutoff length
`L_n = ρ_n⁻¹`: `-4π ρ² log((e^{1 + 2γ} / 4) ρ²)`. -/
def selfAnisotropyTerm (ρ : ℝ) : ℝ :=
  -4 * Real.pi * ρ ^ 2 *
    Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2)

/-- Definitional unfolding of `selfAnisotropyTerm`. -/
theorem selfAnisotropyTerm_def (ρ : ℝ) :
    selfAnisotropyTerm ρ =
      -4 * Real.pi * ρ ^ 2 *
        Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) := by rfl

/-- The self-anisotropy energy vanishes at `ρ = 0`. -/
@[simp]
theorem selfAnisotropyTerm_zero : selfAnisotropyTerm 0 = 0 := by
  rw [selfAnisotropyTerm_def]
  simp

/-- Global continuity of `selfAnisotropyTerm` on `ℝ`, including the removable singularity
at `0`. -/
theorem continuous_selfAnisotropyTerm : Continuous selfAnisotropyTerm := by
  set c : ℝ := Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4
  have hc : c ≠ 0 := by
    dsimp only [c]
    positivity
  have hcont : Continuous fun ρ : ℝ ↦ (-4 * Real.pi / c) * ((c * ρ ^ 2) * Real.log (c * ρ ^ 2)) :=
    continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.mul (continuous_pow 2)))
  refine hcont.congr fun ρ ↦ ?_
  rw [selfAnisotropyTerm_def]
  dsimp only [c]
  field_simp [hc]

/-- Continuity of `selfAnisotropyTerm` on `[0, ∞)`. -/
theorem continuousOn_selfAnisotropyTerm : ContinuousOn selfAnisotropyTerm (Set.Ici 0) :=
  continuous_selfAnisotropyTerm.continuousOn

/-- First derivative of `selfAnisotropyTerm` for `ρ > 0`. -/
theorem hasDerivAt_selfAnisotropyTerm {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt selfAnisotropyTerm
      (-8 * Real.pi * ρ *
        (Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) + 1)) ρ := by
  set c : ℝ := Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have harg : c * ρ ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  have h1 : HasDerivAt (fun x : ℝ ↦ -4 * Real.pi * x ^ 2) (-4 * Real.pi * (2 * ρ)) ρ :=
    hsq.const_mul (-4 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (c * x ^ 2)) (c * (2 * ρ) / (c * ρ ^ 2)) ρ :=
    (hsq.const_mul c).log harg
  have hmul := h1.mul h2
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [selfAnisotropyTerm_def]
    rfl
  · field_simp [hc.ne', hρ.ne']
    ring

/-- Explicit formula for `deriv selfAnisotropyTerm ρ` at `ρ > 0`. -/
theorem deriv_selfAnisotropyTerm {ρ : ℝ} (hρ : 0 < ρ) :
    deriv selfAnisotropyTerm ρ =
      -8 * Real.pi * ρ *
        (Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) + 1) :=
  (hasDerivAt_selfAnisotropyTerm hρ).deriv

private lemma log_anisotropy_add_three {ρ : ℝ} (hρ : 0 < ρ) :
    Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) + 3 =
      2 * Real.log (L0Bar * ρ) := by
  have hL0 : 0 < L0Bar := L0Bar_pos
  have hsq : Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2 * Real.exp 3 =
      (L0Bar * ρ) ^ 2 := by
    rw [L0Bar_def]
    have hexp : Real.exp (1 + 2 * Real.eulerMascheroniConstant) * Real.exp 3 =
        Real.exp (2 + Real.eulerMascheroniConstant) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2 * Real.exp 3
        = (Real.exp (1 + 2 * Real.eulerMascheroniConstant) * Real.exp 3) / 4 * ρ ^ 2 := by ring
      _ = Real.exp (2 + Real.eulerMascheroniConstant) ^ 2 / 4 * ρ ^ 2 := by rw [hexp]
      _ = ((1 / 2 : ℝ) * Real.exp (2 + Real.eulerMascheroniConstant) * ρ) ^ 2 := by ring
  have hpos : 0 < Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2 := by positivity
  calc Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) + 3
      = Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) +
          Real.log (Real.exp 3) := by rw [Real.log_exp]
    _ = Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2 * Real.exp 3) := by
        rw [← Real.log_mul hpos.ne' (Real.exp_pos 3).ne']
    _ = Real.log ((L0Bar * ρ) ^ 2) := by rw [hsq]
    _ = 2 * Real.log (L0Bar * ρ) := by rw [Real.log_pow]; norm_num

/-- Second derivative of `selfAnisotropyTerm` for `ρ > 0`, expressed in terms of `L0Bar`. -/
theorem hasDerivAt_deriv_selfAnisotropyTerm {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (deriv selfAnisotropyTerm) (-16 * Real.pi * Real.log (L0Bar * ρ)) ρ := by
  set c : ℝ := Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have harg : c * ρ ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  have h1 : HasDerivAt (fun x : ℝ ↦ -8 * Real.pi * x) (-8 * Real.pi) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (-8 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (c * x ^ 2) + 1)
      (c * (2 * ρ) / (c * ρ ^ 2)) ρ :=
    ((hsq.const_mul c).log harg).add_const 1
  have hmul := h1.mul h2
  have heq : deriv selfAnisotropyTerm =ᶠ[𝓝 ρ]
      fun x : ℝ ↦ -8 * Real.pi * x * (Real.log (c * x ^ 2) + 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with x hx
    exact deriv_selfAnisotropyTerm hx
  refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
  have h3 := log_anisotropy_add_three hρ
  dsimp only [c] at *
  have hsimp : -8 * Real.pi * (Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 *
        ρ ^ 2) + 1) +
      -8 * Real.pi * ρ * (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * (2 * ρ) /
        (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2)) =
      -8 * Real.pi * (Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) +
        3) := by
    field_simp [hc.ne', hρ.ne']
    ring
  rw [hsimp, h3]
  ring

private lemma secondDeriv_anisotropy_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < L0Bar⁻¹) :
    0 < -16 * Real.pi * Real.log (L0Bar * ρ) := by
  have hprod_pos : 0 < L0Bar * ρ := mul_pos L0Bar_pos hρ0
  have hprod_lt : L0Bar * ρ < 1 := by
    have h := mul_lt_mul_of_pos_left hρ1 L0Bar_pos
    rwa [mul_inv_cancel₀ L0Bar_pos.ne'] at h
  have hlog_neg : Real.log (L0Bar * ρ) < 0 := Real.log_neg hprod_pos hprod_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Strict convexity of `selfAnisotropyTerm` on `[0, L0Bar⁻¹]`. -/
theorem strictConvexOn_selfAnisotropyTerm_Icc :
    StrictConvexOn ℝ (Set.Icc 0 L0Bar⁻¹) selfAnisotropyTerm := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 L0Bar⁻¹)
    continuous_selfAnisotropyTerm.continuousOn fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  change 0 < deriv (deriv selfAnisotropyTerm) ρ
  rw [(hasDerivAt_deriv_selfAnisotropyTerm hρ.1).deriv]
  exact secondDeriv_anisotropy_pos hρ.1 hρ.2

/-- Strict convexity of `selfAnisotropyTerm` on `(0, L0Bar⁻¹)`. -/
theorem strictConvexOn_selfAnisotropyTerm :
    StrictConvexOn ℝ (Set.Ioo 0 L0Bar⁻¹) selfAnisotropyTerm :=
  strictConvexOn_selfAnisotropyTerm_Icc.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 L0Bar⁻¹)

/-! ### Full and `L_n`-minimized `N`-skyrmion reduced energies -/

/-- Full reduced `N`-skyrmion stack energy `F_N({ρ_n, θ_n, L_n, r_n})` including external
magnetic field `hbar`, DMI strength `kbar`, and dipolar coupling `dbar`. -/
def energyFNFull (N : ℕ) (hbar kbar dbar : ℝ) (ρ θ L : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ n : Fin N,
    (4 * Real.pi / (L n) ^ 2 +
      4 * Real.pi * (ρ n) ^ 2 *
        Real.log (4 * (L n) ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) -
      4 * Real.pi * hbar * (ρ n) ^ 2 *
        Real.log (4 * (L n) ^ 2 / Real.exp (1 + 2 * Real.eulerMascheroniConstant)) -
      8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
      dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1))) +
  ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
    pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k)

/-- Definitional unfolding of `energyFNFull`. -/
theorem energyFNFull_def (N : ℕ) (hbar kbar dbar : ℝ) (ρ θ L : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    energyFNFull N hbar kbar dbar ρ θ L r =
      (∑ n : Fin N,
        (4 * Real.pi / (L n) ^ 2 +
          4 * Real.pi * (ρ n) ^ 2 *
            Real.log (4 * (L n) ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) -
          4 * Real.pi * hbar * (ρ n) ^ 2 *
            Real.log (4 * (L n) ^ 2 / Real.exp (1 + 2 * Real.eulerMascheroniConstant)) -
          8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
          dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1))) +
      ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
        pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k) := by rfl

/-- Reduced `N`-skyrmion stack energy `F_N({ρ_n, θ_n, r_n})` at zero external field obtained by
minimizing `energyFNFull` over all cutoff lengths `L_n > 0`. -/
def energyFN (N : ℕ) (kbar dbar : ℝ) (ρ θ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ n : Fin N,
    (selfAnisotropyTerm (ρ n) - 8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
      dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1))) +
  ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
    pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k)

/-- Definitional unfolding of `energyFN`. -/
theorem energyFN_def (N : ℕ) (kbar dbar : ℝ) (ρ θ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    energyFN N kbar dbar ρ θ r =
      (∑ n : Fin N,
        (selfAnisotropyTerm (ρ n) - 8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
          dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1))) +
      ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
        pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k) := by rfl

private lemma layerAnisotropy_sub_selfAnisotropyTerm {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) :
    4 * Real.pi / L ^ 2 +
      4 * Real.pi * ρ ^ 2 *
        Real.log (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) -
      selfAnisotropyTerm ρ =
      4 * Real.pi * ρ ^ 2 * ((ρ * L)⁻¹ ^ 2 - 1 - Real.log ((ρ * L)⁻¹ ^ 2)) := by
  rw [selfAnisotropyTerm_def]
  have ha : 0 < 4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant)) := by positivity
  have hb : 0 < Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2 := by positivity
  have hprod :
      (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) *
        (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) =
        ((ρ * L)⁻¹ ^ 2)⁻¹ * Real.exp (-1) := by
    have hexp :
        Real.exp (1 + 2 * Real.eulerMascheroniConstant) /
          Real.exp (2 * (1 + Real.eulerMascheroniConstant)) = Real.exp (-1) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hmul :
        (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) *
          (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) =
          (Real.exp (1 + 2 * Real.eulerMascheroniConstant) /
            Real.exp (2 * (1 + Real.eulerMascheroniConstant))) * (ρ * L) ^ 2 := by
      field_simp [(Real.exp_pos _).ne']
    rw [hmul, hexp, inv_pow, inv_inv, mul_comm]
  have hlog :
      Real.log (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) +
        Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) =
        -1 - Real.log ((ρ * L)⁻¹ ^ 2) := by
    rw [← Real.log_mul ha.ne' hb.ne', hprod,
      Real.log_mul (by positivity) (Real.exp_pos (-1)).ne', Real.log_inv, Real.log_exp]
    ring
  have hinv : 4 * Real.pi / L ^ 2 = 4 * Real.pi * ρ ^ 2 * (ρ * L)⁻¹ ^ 2 := by
    field_simp [hρ.ne', hL.ne']
  calc 4 * Real.pi / L ^ 2 +
        4 * Real.pi * ρ ^ 2 *
          Real.log (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) -
        -4 * Real.pi * ρ ^ 2 *
          Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2)
      = 4 * Real.pi * ρ ^ 2 * ((ρ * L)⁻¹ ^ 2 +
          (Real.log (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) +
            Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2))) := by
        rw [hinv]
        ring
    _ = 4 * Real.pi * ρ ^ 2 * ((ρ * L)⁻¹ ^ 2 - 1 - Real.log ((ρ * L)⁻¹ ^ 2)) := by
        rw [hlog]
        ring

private lemma layerAnisotropy_ge_selfAnisotropyTerm {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) :
    selfAnisotropyTerm ρ ≤
      4 * Real.pi / L ^ 2 +
        4 * Real.pi * ρ ^ 2 *
          Real.log (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) := by
  have hdiff := layerAnisotropy_sub_selfAnisotropyTerm hρ hL
  have hx : 0 < (ρ * L)⁻¹ ^ 2 := by positivity
  have hlog : Real.log ((ρ * L)⁻¹ ^ 2) ≤ (ρ * L)⁻¹ ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos hx
  have hnonneg : 0 ≤ 4 * Real.pi * ρ ^ 2 * ((ρ * L)⁻¹ ^ 2 - 1 - Real.log ((ρ * L)⁻¹ ^ 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hlog)
  linarith

private lemma layerAnisotropy_eq_selfAnisotropyTerm_iff {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) :
    4 * Real.pi / L ^ 2 +
      4 * Real.pi * ρ ^ 2 *
        Real.log (4 * L ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) =
      selfAnisotropyTerm ρ ↔ L = ρ⁻¹ := by
  have hdiff := layerAnisotropy_sub_selfAnisotropyTerm hρ hL
  have hx : 0 < (ρ * L)⁻¹ ^ 2 := by positivity
  have hpref : 0 < 4 * Real.pi * ρ ^ 2 := by positivity
  constructor
  · intro heq
    have hzero : (ρ * L)⁻¹ ^ 2 - 1 - Real.log ((ρ * L)⁻¹ ^ 2) = 0 := by
      have h0 : 4 * Real.pi * ρ ^ 2 * ((ρ * L)⁻¹ ^ 2 - 1 - Real.log ((ρ * L)⁻¹ ^ 2)) = 0 := by
        linarith
      exact (mul_eq_zero.mp h0).resolve_left hpref.ne'
    have hsq1 : (ρ * L)⁻¹ ^ 2 = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hx hne
      linarith
    have hinv1 : (ρ * L)⁻¹ = 1 := by
      have hpos : 0 < (ρ * L)⁻¹ := by positivity
      nlinarith
    have hmul1 : ρ * L = 1 := by
      simpa using congr_arg Inv.inv hinv1
    exact eq_inv_of_mul_eq_one_right hmul1
  · intro hLρ
    have hmul1 : ρ * L = 1 := by rw [hLρ, mul_inv_cancel₀ hρ.ne']
    have hsub0 : 4 * Real.pi * ρ ^ 2 * ((ρ * L)⁻¹ ^ 2 - 1 - Real.log ((ρ * L)⁻¹ ^ 2)) = 0 := by
      rw [hmul1]
      simp
    linarith

/-- At zero external field (`hbar = 0`), minimizing over the cutoff lengths `L_n > 0` yields the
lower bound `energyFN N kbar dbar ρ θ r ≤ energyFNFull N 0 kbar dbar ρ θ L r`. -/
theorem energyFNFull_ge_energyFN {N : ℕ} {kbar dbar : ℝ} {ρ θ L : Fin N → ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hρ : ∀ n, 0 < ρ n) (hL : ∀ n, 0 < L n) :
    energyFN N kbar dbar ρ θ r ≤ energyFNFull N 0 kbar dbar ρ θ L r := by
  rw [energyFN_def, energyFNFull_def]
  gcongr with n _
  simp only [mul_zero, zero_mul, sub_zero]
  linarith [layerAnisotropy_ge_selfAnisotropyTerm (hρ n) (hL n)]

/-- At zero external field (`hbar = 0`), equality `energyFNFull N 0 kbar dbar ρ θ L r =
energyFN N kbar dbar ρ θ r` holds if and only if `L n = (ρ n)⁻¹` for every layer `n`. -/
theorem energyFNFull_eq_energyFN_iff {N : ℕ} {kbar dbar : ℝ} {ρ θ L : Fin N → ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hρ : ∀ n, 0 < ρ n) (hL : ∀ n, 0 < L n) :
    energyFNFull N 0 kbar dbar ρ θ L r = energyFN N kbar dbar ρ θ r ↔ ∀ n, L n = (ρ n)⁻¹ := by
  rw [energyFNFull_def, energyFN_def, add_left_inj]
  have hle : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      selfAnisotropyTerm (ρ n) - 8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
          dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1) ≤
        4 * Real.pi / (L n) ^ 2 +
          4 * Real.pi * (ρ n) ^ 2 *
            Real.log (4 * (L n) ^ 2 / Real.exp (2 * (1 + Real.eulerMascheroniConstant))) -
          4 * Real.pi * 0 * (ρ n) ^ 2 *
            Real.log (4 * (L n) ^ 2 / Real.exp (1 + 2 * Real.eulerMascheroniConstant)) -
          8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
          dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1) := by
    intro n _
    simp only [mul_zero, zero_mul, sub_zero]
    linarith [layerAnisotropy_ge_selfAnisotropyTerm (hρ n) (hL n)]
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h n
    have hn := h n (Finset.mem_univ n)
    simp only [mul_zero, zero_mul, sub_zero] at hn
    exact (layerAnisotropy_eq_selfAnisotropyTerm_iff (hρ n) (hL n)).mp (by linarith)
  · intro h n _
    simp only [mul_zero, zero_mul, sub_zero]
    have hn := (layerAnisotropy_eq_selfAnisotropyTerm_iff (hρ n) (hL n)).mpr (h n)
    linarith

/-- Congruence of `energyFN` in the rotation angles via their cosines. -/
theorem energyFN_congr_cos {N : ℕ} {kbar dbar : ℝ} {ρ θ θ' : Fin N → ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hcos : ∀ n, Real.cos (θ' n) = Real.cos (θ n)) :
    energyFN N kbar dbar ρ θ' r = energyFN N kbar dbar ρ θ r := by
  rw [energyFN_def, energyFN_def]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hcos n]
  · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    exact pairInteraction_congr_cos (hcos n) (hcos k)

/-- Periodicity of `energyFN` under integer multiples of `2π` in each layer angle. -/
theorem energyFN_periodic (N : ℕ) (kbar dbar : ℝ) (ρ θ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (m : Fin N → ℤ) :
    energyFN N kbar dbar ρ (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) r =
      energyFN N kbar dbar ρ θ r := by
  refine energyFN_congr_cos fun n ↦ ?_
  rw [mul_comm (2 * Real.pi) (m n : ℝ)]
  exact Real.cos_add_int_mul_two_pi (θ n) (m n)

/-- Reduction of arbitrary rotation angles `θ` to `[-π, π)^N` preserving cosines and
`energyFN`. -/
theorem energyFN_angle_mod_two_pi (N : ℕ) (kbar dbar : ℝ) (ρ θ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃ θ' : Fin N → ℝ,
      (∀ n, θ' n ∈ Set.Ico (-Real.pi) Real.pi) ∧
      (∀ n, Real.cos (θ' n) = Real.cos (θ n)) ∧
      energyFN N kbar dbar ρ θ' r = energyFN N kbar dbar ρ θ r := by
  let m : Fin N → ℤ := fun n ↦ ⌊(θ n + Real.pi) / (2 * Real.pi)⌋
  let θ' : Fin N → ℝ := fun n ↦ θ n - (m n : ℝ) * (2 * Real.pi)
  have hcos : ∀ n, Real.cos (θ' n) = Real.cos (θ n) := by
    intro n
    have hrew : θ' n = θ n + ((-m n : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [θ']
      push_cast
      ring
    rw [hrew]
    exact Real.cos_add_int_mul_two_pi (θ n) (-m n)
  refine ⟨θ', fun n ↦ ?_, hcos, energyFN_congr_cos hcos⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo : (m n : ℝ) ≤ (θ n + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hhi : (θ n + Real.pi) / (2 * Real.pi) < (m n : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo' : (m n : ℝ) * (2 * Real.pi) ≤ θ n + Real.pi := (le_div_iff₀ h2pi).mp hlo
  have hhi' : θ n + Real.pi < ((m n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hhi
  exact ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩

/-! ### Bilayer energy, radial profile, and optimal radius -/

/-- Reduced energy `F_2` for a zero-DMI (`kbar = 0`) ferromagnetic bilayer. -/
def energyF2 (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  selfAnisotropyTerm ρ₁ + dbar * (Real.pi ^ 3 / 8) * ρ₁ * (3 * Real.cos θ₁ ^ 2 - 1) +
    (selfAnisotropyTerm ρ₂ + dbar * (Real.pi ^ 3 / 8) * ρ₂ * (3 * Real.cos θ₂ ^ 2 - 1)) +
    (dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) *
      (3 * Real.cos θ₁ * Real.cos θ₂ *
          Fvv (Real.sqrt (ρ₂ / ρ₁)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)) -
        Fss (Real.sqrt (ρ₂ / ρ₁)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂))) -
    4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂) *
      (Real.cos θ₁ * Fvs (Real.sqrt (ρ₂ / ρ₁)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)) -
        Real.cos θ₂ * Fvs (Real.sqrt (ρ₁ / ρ₂)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂))))

/-- Definitional unfolding of `energyF2`. -/
theorem energyF2_def (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ =
      selfAnisotropyTerm ρ₁ + dbar * (Real.pi ^ 3 / 8) * ρ₁ * (3 * Real.cos θ₁ ^ 2 - 1) +
        (selfAnisotropyTerm ρ₂ + dbar * (Real.pi ^ 3 / 8) * ρ₂ * (3 * Real.cos θ₂ ^ 2 - 1)) +
        (dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) *
          (3 * Real.cos θ₁ * Real.cos θ₂ *
              Fvv (Real.sqrt (ρ₂ / ρ₁)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)) -
            Fss (Real.sqrt (ρ₂ / ρ₁)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂))) -
        4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂) *
          (Real.cos θ₁ * Fvs (Real.sqrt (ρ₂ / ρ₁)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)) -
            Real.cos θ₂ * Fvs (Real.sqrt (ρ₁ / ρ₂)) (‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)))) := by
  rfl

/-- Identification of the bilayer energy `energyF2` with the `N = 2`, `kbar = 0` specialization of
`energyFN`. -/
theorem energyF2_eq_energyFN (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ = energyFN 2 0 dbar ![ρ₁, ρ₂] ![θ₁, θ₂] ![r₁, r₂] := by
  rw [energyF2_def, energyFN_def]
  have hfilter0 : Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = {1} := by decide
  have hfilter1 : Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hfilter0, hfilter1]
  simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_mul, sub_zero]
  rw [pairInteraction_def, norm_sub_rev r₂ r₁]

/-- Reduced single-skyrmion radial energy profile `F(ρ)` for an aligned antiparallel bilayer
pair. -/
def bilayerRadialEnergy (dbar ρ : ℝ) : ℝ :=
  selfAnisotropyTerm ρ - dbar * (Real.pi ^ 3 / 4) * ρ - 4 * Real.pi * dbar * ρ

/-- Definitional unfolding of `bilayerRadialEnergy`. -/
theorem bilayerRadialEnergy_def (dbar ρ : ℝ) :
    bilayerRadialEnergy dbar ρ =
      selfAnisotropyTerm ρ - dbar * (Real.pi ^ 3 / 4) * ρ - 4 * Real.pi * dbar * ρ := by rfl

/-- The bilayer radial energy vanishes at `ρ = 0`. -/
@[simp]
theorem bilayerRadialEnergy_zero (dbar : ℝ) : bilayerRadialEnergy dbar 0 = 0 := by
  rw [bilayerRadialEnergy_def]
  simp

/-- Continuity of `bilayerRadialEnergy dbar` on `ℝ`. -/
theorem continuous_bilayerRadialEnergy (dbar : ℝ) : Continuous (bilayerRadialEnergy dbar) := by
  have hcont : Continuous fun ρ : ℝ ↦
      selfAnisotropyTerm ρ - dbar * (Real.pi ^ 3 / 4) * ρ - 4 * Real.pi * dbar * ρ :=
    (continuous_selfAnisotropyTerm.sub (continuous_const.mul continuous_id)).sub
      (continuous_const.mul continuous_id)
  exact hcont.congr fun ρ ↦ (bilayerRadialEnergy_def dbar ρ).symm

/-- First derivative of `bilayerRadialEnergy dbar` at `ρ > 0`. -/
theorem hasDerivAt_bilayerRadialEnergy {dbar ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (bilayerRadialEnergy dbar)
      (-8 * Real.pi * ρ *
        (Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * ρ ^ 2) + 1) -
        dbar * (Real.pi ^ 3 / 4) - 4 * Real.pi * dbar) ρ := by
  have h1 := hasDerivAt_selfAnisotropyTerm hρ
  have h2 :
      HasDerivAt (fun x : ℝ ↦ dbar * (Real.pi ^ 3 / 4) * x) (dbar * (Real.pi ^ 3 / 4)) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (dbar * (Real.pi ^ 3 / 4))
  have h3 : HasDerivAt (fun x : ℝ ↦ 4 * Real.pi * dbar * x) (4 * Real.pi * dbar) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (4 * Real.pi * dbar)
  exact ((h1.sub h2).sub h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (bilayerRadialEnergy_def dbar x).symm)

/-- Strict convexity of `bilayerRadialEnergy dbar` on `(0, L0Bar⁻¹)`. -/
theorem strictConvexOn_bilayerRadialEnergy (dbar : ℝ) :
    StrictConvexOn ℝ (Set.Ioo 0 L0Bar⁻¹) (bilayerRadialEnergy dbar) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 L0Bar⁻¹)
    (continuous_bilayerRadialEnergy dbar).continuousOn fun ρ hρ ↦ ?_
  rw [interior_Ioo] at hρ
  change 0 < deriv (deriv (bilayerRadialEnergy dbar)) ρ
  have heq : deriv (bilayerRadialEnergy dbar) =ᶠ[𝓝 ρ]
      fun x : ℝ ↦ deriv selfAnisotropyTerm x - dbar * (Real.pi ^ 3 / 4) - 4 * Real.pi * dbar := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ.1] with x hx
    rw [(hasDerivAt_bilayerRadialEnergy hx).deriv, deriv_selfAnisotropyTerm hx]
  have hder2 : HasDerivAt (deriv (bilayerRadialEnergy dbar))
      (-16 * Real.pi * Real.log (L0Bar * ρ)) ρ :=
    (((hasDerivAt_deriv_selfAnisotropyTerm hρ.1).sub_const _).sub_const _).congr_of_eventuallyEq
      heq
  rw [hder2.deriv]
  exact secondDeriv_anisotropy_pos hρ.1 hρ.2

/-- Closed-form optimal bilayer skyrmion radius expressed via the lower real branch `W_{-1}` of
the Lambert `W` function. -/
def bilayerOptimalRadius (dbar : ℝ) : ℝ :=
  (16 + Real.pi ^ 2) * dbar /
    (-64 * Real.lambertWLower
      (-((16 + Real.pi ^ 2) / 128) * Real.exp (1 + Real.eulerMascheroniConstant) * dbar))

/-- Definitional unfolding of `bilayerOptimalRadius`. -/
theorem bilayerOptimalRadius_def (dbar : ℝ) :
    bilayerOptimalRadius dbar =
      (16 + Real.pi ^ 2) * dbar /
        (-64 * Real.lambertWLower
          (-((16 + Real.pi ^ 2) / 128) *
            Real.exp (1 + Real.eulerMascheroniConstant) * dbar)) := by
  rfl

end Papers.arxiv_2505_14649
