module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili and Samad Noeiaghdam,
   "A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite
   Beams", arXiv:2509.11946 (v1), https://arxiv.org/abs/2509.11946v1. Original paper copyright (c)
   2025 Maryam Jalili and Samad Noeiaghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and derivations formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Variational Formulation and Governing Equations for Nonlinear Composite Beams

Continuum mechanics, static axial condensation, Hamilton's principle, mechanical energy
conservation, and non-dimensionalization for slender Euler--Bernoulli composite beams with
von Kármán geometric nonlinearity (`arXiv:2509.11946v1`, Sections 2.1, 2.4--2.7, and 2.9).

## Main declarations

- `vonKarmanStrain`, `IsWithinVonKarmanRegime`,
  `strainEnergy`, `condensedStrainEnergy`,
  `fullKineticEnergy`, `transverseKineticEnergy`,
  `axialTension`, `IsClampedClamped`, `IsSimplySupported`.
- `condensedAxialDisp`, `vonKarmanStrain_condensedAxialDisp`,
  `strainEnergy_condensedAxialDisp`,
  `strainEnergy_eq_condensedStrainEnergy_add_sq`,
  `condensedStrainEnergy_le_strainEnergy`,
  `strainEnergy_eq_condensedStrainEnergy_iff`,
  `eqOn_condensedAxialDisp_of_strainEnergy_eq`.
- `beamResidual`, `spatial_weak_form_eq_integral_mul`,
  `condensedAction`, `hasDerivAt_condensedAction`,
  `first_variation_condensedAction_eq_zero_iff`, `beamMechanicalEnergy`,
  `hasDerivAt_beamMechanicalEnergy_of_isClampedClamped`,
  `hasDerivAt_beamMechanicalEnergy_of_isSimplySupported`.
- `nonlinearityAlpha`, `nonlinearityAlpha_homogeneous_rect`,
  `dimlessBeamResidual`,
  `fromDimlessDisp`, `beamResidual_fromDimlessDisp`,
  `forall_beamResidual_fromDimlessDisp_eq_zero_iff`,
  `isClampedClamped_fromDimlessDisp_iff`,
  `isSimplySupported_fromDimlessDisp_iff`.

## Source correspondence

- `\label{sec:assumptions}`, `\label{sec:limitations_formulation}`:
  `IsWithinVonKarmanRegime`, `fullKineticEnergy_zero_left`.
- `\label{sec:kinematics}`, `\label{eq:strain_vk}`: `vonKarmanStrain`.
- `\label{sec:energy}`, `\label{eq:gov_nonlin}`:
  `strainEnergy`, `condensedStrainEnergy`,
  `fullKineticEnergy`, `transverseKineticEnergy`,
  `axialTension`, `condensedAxialDisp`,
  `strainEnergy_eq_condensedStrainEnergy_add_sq`,
  `strainEnergy_eq_condensedStrainEnergy_iff`, `beamResidual`,
  `condensedAction`, `hasDerivAt_condensedAction`,
  `first_variation_condensedAction_eq_zero_iff`, `beamMechanicalEnergy`,
  `hasDerivAt_beamMechanicalEnergy_of_isClampedClamped`,
  `hasDerivAt_beamMechanicalEnergy_of_isSimplySupported`.
- `\label{sec:boundary}`, `\label{eq:bc_ss}`:
  `IsClampedClamped`, `IsSimplySupported`.
- `\label{sec:nondim}`, `\label{eq:alpha}`:
  `nonlinearityAlpha`, `nonlinearityAlpha_homogeneous_rect`,
  `dimlessBeamResidual`,
  `fromDimlessDisp`, `beamResidual_fromDimlessDisp`,
  `forall_beamResidual_fromDimlessDisp_eq_zero_iff`,
  `isClampedClamped_fromDimlessDisp_iff`,
  `isSimplySupported_fromDimlessDisp_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2509_11946

/-! ### Kinematics, von Kármán strain, and energy functionals -/

/-- The von Kármán axial strain $\varepsilon_{xx}(x) = u'(x) + \frac{1}{2}(w'(x))^2$ for axial
displacement $u$ and transverse deflection $w$. -/
def vonKarmanStrain (u w : ℝ → ℝ) (x : ℝ) : ℝ := deriv u x + (1 / 2) * (deriv w x) ^ 2
lemma vonKarmanStrain_def (u w : ℝ → ℝ) :
    vonKarmanStrain u w = fun x ↦ deriv u x + (1 / 2) * (deriv w x) ^ 2 := by rfl
@[simp, grind =] lemma vonKarmanStrain_apply (u w : ℝ → ℝ) (x : ℝ) :
    vonKarmanStrain u w x = deriv u x + (1 / 2) * (deriv w x) ^ 2 := by rfl

/-- Validity regime of the von Kármán kinematic model on $[0, L]$: axial strain bounded by $0.5\%$
($5 / 1000$) and transverse slope bounded by $0.3$ ($3 / 10$). -/
def IsWithinVonKarmanRegime (L : ℝ) (u w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 L, |vonKarmanStrain u w x| ≤ 5 / 1000 ∧ |deriv w x| ≤ 3 / 10
lemma isWithinVonKarmanRegime_def (L : ℝ) (u w : ℝ → ℝ) :
    IsWithinVonKarmanRegime L u w =
      (∀ x ∈ Set.Icc 0 L, |vonKarmanStrain u w x| ≤ 5 / 1000 ∧ |deriv w x| ≤ 3 / 10) := by rfl
@[simp, grind =] lemma isWithinVonKarmanRegime_iff (L : ℝ) (u w : ℝ → ℝ) :
    IsWithinVonKarmanRegime L u w ↔
      ∀ x ∈ Set.Icc 0 L, |vonKarmanStrain u w x| ≤ 5 / 1000 ∧ |deriv w x| ≤ 3 / 10 := by rfl

/-- The undeformed reference configuration $(u, w) = (0, 0)$ lies within the von Kármán validity
regime on $[0, L]$. -/
theorem isWithinVonKarmanRegime_zero (L : ℝ) : IsWithinVonKarmanRegime L 0 0 := by
  intro x _; simp; constructor <;> norm_num

/-- Total Euler--Bernoulli von Kármán strain energy
$U(u, w) = \frac{1}{2}\int_0^L EA\,\varepsilon_{xx}(x)^2\,dx
+ \frac{1}{2}\int_0^L EI\,(w''(x))^2\,dx$. -/
def strainEnergy (L EA EI : ℝ) (u w : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ x in (0 : ℝ)..L, EA * (vonKarmanStrain u w x) ^ 2) +
    (1 / 2) * (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 w x) ^ 2)
lemma strainEnergy_def (L EA EI : ℝ) (u w : ℝ → ℝ) :
    strainEnergy L EA EI u w =
      (1 / 2) * (∫ x in (0 : ℝ)..L, EA * (vonKarmanStrain u w x) ^ 2) +
        (1 / 2) * (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 w x) ^ 2) := by rfl
@[simp, grind =] lemma strainEnergy_zero (L EA EI : ℝ) : strainEnergy L EA EI 0 0 = 0 := by
  simp [strainEnergy_def]

/-- Nonnegativity of the total strain energy for nonnegative span and stiffnesses. -/
theorem strainEnergy_nonneg {L EA EI : ℝ} (hL : 0 ≤ L) (hEA : 0 ≤ EA) (hEI : 0 ≤ EI)
    (u w : ℝ → ℝ) : 0 ≤ strainEnergy L EA EI u w := by
  rw [strainEnergy_def]
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hL fun x _ ↦
    mul_nonneg hEA (sq_nonneg (vonKarmanStrain u w x))
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hL fun x _ ↦
    mul_nonneg hEI (sq_nonneg (iteratedDeriv 2 w x))
  positivity

/-- Statically condensed strain energy functional
$U_{\mathrm{cond}}(w) = \frac{EA}{8L}\left(\int_0^L (w'(x))^2\,dx\right)^2
+ \frac{1}{2}\int_0^L EI\,(w''(x))^2\,dx$. -/
def condensedStrainEnergy (L EA EI : ℝ) (w : ℝ → ℝ) : ℝ :=
  (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (deriv w x) ^ 2) ^ 2 +
    (1 / 2) * (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 w x) ^ 2)
lemma condensedStrainEnergy_def (L EA EI : ℝ) (w : ℝ → ℝ) :
    condensedStrainEnergy L EA EI w =
      (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (deriv w x) ^ 2) ^ 2 +
        (1 / 2) * (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 w x) ^ 2) := by rfl
@[simp, grind =] lemma condensedStrainEnergy_zero (L EA EI : ℝ) :
    condensedStrainEnergy L EA EI 0 = 0 := by simp [condensedStrainEnergy_def]

/-- Nonnegativity of the condensed strain energy for nonnegative span and stiffnesses. -/
theorem condensedStrainEnergy_nonneg {L EA EI : ℝ} (hL : 0 ≤ L) (hEA : 0 ≤ EA) (hEI : 0 ≤ EI)
    (w : ℝ → ℝ) : 0 ≤ condensedStrainEnergy L EA EI w := by
  rw [condensedStrainEnergy_def]
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hL fun x _ ↦
    mul_nonneg hEI (sq_nonneg (iteratedDeriv 2 w x))
  positivity

/-- Full axial-plus-transverse kinetic energy
$T(u_t, w_t) = \frac{1}{2}\int_0^L \rho A\,(u_t(x)^2 + w_t(x)^2)\,dx$. -/
def fullKineticEnergy (L ρA : ℝ) (u_t w_t : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..L, ρA * ((u_t x) ^ 2 + (w_t x) ^ 2)
lemma fullKineticEnergy_def (L ρA : ℝ) (u_t w_t : ℝ → ℝ) :
    fullKineticEnergy L ρA u_t w_t =
      (1 / 2) * ∫ x in (0 : ℝ)..L, ρA * ((u_t x) ^ 2 + (w_t x) ^ 2) := by rfl

/-- Nonnegativity of the full kinetic energy for nonnegative span and linear mass density. -/
theorem fullKineticEnergy_nonneg {L ρA : ℝ} (hL : 0 ≤ L) (hρA : 0 ≤ ρA) (u_t w_t : ℝ → ℝ) :
    0 ≤ fullKineticEnergy L ρA u_t w_t := by
  rw [fullKineticEnergy_def]
  have hint := intervalIntegral.integral_nonneg (μ := volume) hL fun x _ ↦
    mul_nonneg hρA (add_nonneg (sq_nonneg (u_t x)) (sq_nonneg (w_t x)))
  positivity

/-- Transverse kinetic energy $T_w(w_t) = \frac{1}{2}\int_0^L \rho A\,w_t(x)^2\,dx$ obtained under
the quasi-static axial assumption. -/
def transverseKineticEnergy (L ρA : ℝ) (w_t : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..L, ρA * (w_t x) ^ 2
lemma transverseKineticEnergy_def (L ρA : ℝ) (w_t : ℝ → ℝ) :
    transverseKineticEnergy L ρA w_t = (1 / 2) * ∫ x in (0 : ℝ)..L, ρA * (w_t x) ^ 2 := by rfl
@[simp, grind =] lemma transverseKineticEnergy_zero (L ρA : ℝ) :
    transverseKineticEnergy L ρA 0 = 0 := by simp [transverseKineticEnergy_def]

/-- Nonnegativity of the transverse kinetic energy for nonnegative span and linear mass density. -/
theorem transverseKineticEnergy_nonneg {L ρA : ℝ} (hL : 0 ≤ L) (hρA : 0 ≤ ρA) (w_t : ℝ → ℝ) :
    0 ≤ transverseKineticEnergy L ρA w_t := by
  rw [transverseKineticEnergy_def]
  have hint := intervalIntegral.integral_nonneg (μ := volume) hL fun x _ ↦
    mul_nonneg hρA (sq_nonneg (w_t x))
  positivity

/-- Quasi-static axial reduction: neglecting axial velocity ($u_t = 0$) reduces the full kinetic
energy to the transverse kinetic energy. -/
@[simp, grind =] theorem fullKineticEnergy_zero_left (L ρA : ℝ) (w_t : ℝ → ℝ) :
    fullKineticEnergy L ρA 0 w_t = transverseKineticEnergy L ρA w_t := by
  simp [fullKineticEnergy_def, transverseKineticEnergy_def]

/-- Transverse kinetic energy is bounded above by the full kinetic energy whenever the squared
velocity fields are interval integrable on $[0, L]$. -/
theorem transverseKineticEnergy_le_fullKineticEnergy {L ρA : ℝ} (hL : 0 ≤ L) (hρA : 0 ≤ ρA)
    {u_t w_t : ℝ → ℝ} (hu : IntervalIntegrable (fun x ↦ (u_t x) ^ 2) volume 0 L)
    (hw : IntervalIntegrable (fun x ↦ (w_t x) ^ 2) volume 0 L) :
    transverseKineticEnergy L ρA w_t ≤ fullKineticEnergy L ρA u_t w_t := by
  rw [transverseKineticEnergy_def, fullKineticEnergy_def]; gcongr
  refine intervalIntegral.integral_mono_on hL (hw.const_mul ρA) ((hu.add hw).const_mul ρA) ?_
  intro x _; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg (u_t x))) hρA

/-- Induced nonlocal mid-plane stretching axial tension
$N[w] = \frac{EA}{2L}\int_0^L (w'(x))^2\,dx$. -/
def axialTension (L EA : ℝ) (w : ℝ → ℝ) : ℝ :=
  (EA / (2 * L)) * ∫ x in (0 : ℝ)..L, (deriv w x) ^ 2
lemma axialTension_def (L EA : ℝ) (w : ℝ → ℝ) :
    axialTension L EA w = (EA / (2 * L)) * ∫ x in (0 : ℝ)..L, (deriv w x) ^ 2 := by rfl
@[simp, grind =] lemma axialTension_zero (L EA : ℝ) : axialTension L EA 0 = 0 := by
  simp [axialTension_def]

/-- Nonnegativity of the induced axial tension for nonnegative span and axial stiffness. -/
theorem axialTension_nonneg {L EA : ℝ} (hL : 0 ≤ L) (hEA : 0 ≤ EA) (w : ℝ → ℝ) :
    0 ≤ axialTension L EA w := by
  rw [axialTension_def]
  have hint := intervalIntegral.integral_nonneg (μ := volume) hL fun x _ ↦ sq_nonneg (deriv w x)
  positivity

/-! ### Classical boundary conditions -/

/-- Clamped--clamped (C--C) boundary conditions on $[0, L]$: zero deflection and zero slope at both
ends. -/
def IsClampedClamped (L : ℝ) (w : ℝ → ℝ) : Prop :=
  w 0 = 0 ∧ w L = 0 ∧ deriv w 0 = 0 ∧ deriv w L = 0
lemma isClampedClamped_def (L : ℝ) (w : ℝ → ℝ) :
    IsClampedClamped L w = (w 0 = 0 ∧ w L = 0 ∧ deriv w 0 = 0 ∧ deriv w L = 0) := by rfl
@[simp, grind =] lemma isClampedClamped_iff (L : ℝ) (w : ℝ → ℝ) :
    IsClampedClamped L w ↔ w 0 = 0 ∧ w L = 0 ∧ deriv w 0 = 0 ∧ deriv w L = 0 := by rfl

/-- Simply supported (S--S) boundary conditions on $[0, L]$: zero deflection and zero bending
curvature at both ends. -/
def IsSimplySupported (L : ℝ) (w : ℝ → ℝ) : Prop :=
  w 0 = 0 ∧ w L = 0 ∧ iteratedDeriv 2 w 0 = 0 ∧ iteratedDeriv 2 w L = 0
lemma isSimplySupported_def (L : ℝ) (w : ℝ → ℝ) :
    IsSimplySupported L w =
      (w 0 = 0 ∧ w L = 0 ∧ iteratedDeriv 2 w 0 = 0 ∧ iteratedDeriv 2 w L = 0) := by rfl
@[simp, grind =] lemma isSimplySupported_iff (L : ℝ) (w : ℝ → ℝ) :
    IsSimplySupported L w ↔
      w 0 = 0 ∧ w L = 0 ∧ iteratedDeriv 2 w 0 = 0 ∧ iteratedDeriv 2 w L = 0 := by rfl

/-! ### Static condensation of the axial displacement field -/

private lemma _root_.Continuous.int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-- Statically condensed axial displacement field for immovable ends ($u(0) = u(L) = 0$):
$u_{\mathrm{cond}}(x) = \frac{x}{2L}\int_0^L (w'(y))^2\,dy - \frac{1}{2}\int_0^x (w'(y))^2\,dy$. -/
def condensedAxialDisp (L : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x / (2 * L)) * (∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) -
    (1 / 2) * (∫ y in (0 : ℝ)..x, (deriv w y) ^ 2)
lemma condensedAxialDisp_def (L : ℝ) (w : ℝ → ℝ) :
    condensedAxialDisp L w = fun x ↦ (x / (2 * L)) * (∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) -
      (1 / 2) * (∫ y in (0 : ℝ)..x, (deriv w y) ^ 2) := by rfl
lemma condensedAxialDisp_apply (L : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    condensedAxialDisp L w x = (x / (2 * L)) * (∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) -
      (1 / 2) * (∫ y in (0 : ℝ)..x, (deriv w y) ^ 2) := by rfl
@[simp, grind =] theorem condensedAxialDisp_zero_right (L : ℝ) (w : ℝ → ℝ) :
    condensedAxialDisp L w 0 = 0 := by simp [condensedAxialDisp]
@[simp, grind =] theorem condensedAxialDisp_self (L : ℝ) (w : ℝ → ℝ) :
    condensedAxialDisp L w L = 0 := by
  by_cases hL : L = 0
  · subst hL; simp [condensedAxialDisp]
  · simp only [condensedAxialDisp]; field_simp [hL]; ring

/-- Pointwise derivative of `condensedAxialDisp` for $w \in C^1(\mathbb{R})$. -/
theorem hasDerivAt_condensedAxialDisp (L : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x : ℝ) :
    HasDerivAt (condensedAxialDisp L w)
      ((1 / (2 * L)) * (∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) - (1 / 2) * (deriv w x) ^ 2) x := by
  have hcont : Continuous fun y ↦ (deriv w y) ^ 2 := (hw.continuous_deriv le_rfl).pow 2
  have hprim := intervalIntegral.integral_hasDerivAt_right (hcont.int 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  have hlin : HasDerivAt (fun z ↦ (z / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2)
      ((1 / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) x :=
    (((hasDerivAt_id' x).div_const (2 * L)).mul_const _).congr_deriv (by ring)
  exact hlin.sub (hprim.const_mul (1 / 2))

/-- For $w \in C^2(\mathbb{R})$, the statically condensed axial displacement field is
continuously differentiable ($C^1(\mathbb{R})$). -/
theorem contDiff_condensedAxialDisp (L : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (condensedAxialDisp L w) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hderiv_eq : deriv (condensedAxialDisp L w) = fun x ↦
      (1 / (2 * L)) * (∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) - (1 / 2) * (deriv w x) ^ 2 :=
    funext fun x ↦ (hasDerivAt_condensedAxialDisp L hw1 x).deriv
  refine contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_condensedAxialDisp L hw1 x).differentiableAt, ?_⟩
  rw [hderiv_eq]
  exact continuous_const.sub (continuous_const.mul ((hw1.continuous_deriv le_rfl).pow 2))

/-- Evaluating the von Kármán axial strain on `condensedAxialDisp` eliminates the
pointwise $(w'(x))^2$ variation and leaves the spatial mean $\frac{1}{2L}\int_0^L (w'(y))^2\,dy$. -/
theorem vonKarmanStrain_condensedAxialDisp (L : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (x : ℝ) :
    vonKarmanStrain (condensedAxialDisp L w) w x =
      (1 / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2 := by
  rw [vonKarmanStrain_apply,
    (hasDerivAt_condensedAxialDisp L (hw.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)) x).deriv]; ring

/-- Under static axial condensation, the axial force resultant $EA\,\varepsilon_{xx}(x)$ is
spatially constant and equal to `axialTension`. -/
theorem mul_vonKarmanStrain_condensedAxialDisp (L EA : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (x : ℝ) :
    EA * vonKarmanStrain (condensedAxialDisp L w) w x = axialTension L EA w := by
  rw [vonKarmanStrain_condensedAxialDisp L hw x, axialTension_def]; ring

/-- Evaluating the full strain energy at `condensedAxialDisp` recovers the condensed
strain energy functional. -/
theorem strainEnergy_condensedAxialDisp {L : ℝ} (hL : 0 < L) (EA EI : ℝ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) :
    strainEnergy L EA EI (condensedAxialDisp L w) w = condensedStrainEnergy L EA EI w := by
  rw [strainEnergy_def, condensedStrainEnergy_def]; congr 1
  simp_rw [vonKarmanStrain_condensedAxialDisp L hw, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  have hne : L ≠ 0 := hL.ne'; field_simp [hne]; ring

/-- Orthogonal square decomposition of the total strain energy around the statically condensed
strain energy for any $C^1$ axial displacement $u$ satisfying $u(0) = u(L)$. -/
theorem strainEnergy_eq_condensedStrainEnergy_add_sq {L : ℝ} (hL : 0 < L) (EA EI : ℝ)
    {u w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 2 w) (hu_bc : u 0 = u L) :
    strainEnergy L EA EI u w =
      condensedStrainEnergy L EA EI w +
        (EA / 2) * ∫ x in (0 : ℝ)..L,
          (vonKarmanStrain u w x - (1 / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) ^ 2 := by
  set c : ℝ := (1 / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2
  have hw1 : ContDiff ℝ 1 w := hw.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hu_cont : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hw_cont : Continuous (deriv w) := hw1.continuous_deriv le_rfl
  have hε_cont : Continuous (vonKarmanStrain u w) := by
    rw [vonKarmanStrain_def]; exact hu_cont.add (continuous_const.mul (hw_cont.pow 2))
  have hint_u : ∫ x in (0 : ℝ)..L, deriv u x = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hu.differentiable (by simp) x)
      (hu_cont.int 0 L), hu_bc, sub_self]
  have hint_ε : ∫ x in (0 : ℝ)..L, vonKarmanStrain u w x = L * c := by
    have h2 : IntervalIntegrable (fun x ↦ (1 / 2) * (deriv w x) ^ 2) volume 0 L :=
      ((hw_cont.pow 2).const_mul (1 / 2)).int 0 L
    simp_rw [vonKarmanStrain_apply]
    rw [intervalIntegral.integral_add (hu_cont.int 0 L) h2, hint_u, zero_add,
      intervalIntegral.integral_const_mul]
    have hne : L ≠ 0 := hL.ne'
    dsimp [c]; field_simp [hne]
  have hsq_int : ∫ x in (0 : ℝ)..L, (vonKarmanStrain u w x - c) ^ 2 =
      (∫ x in (0 : ℝ)..L, (vonKarmanStrain u w x) ^ 2) - L * c ^ 2 := by
    have h_eq : (fun x ↦ (vonKarmanStrain u w x - c) ^ 2) =
        fun x ↦ ((vonKarmanStrain u w x) ^ 2 - 2 * c * vonKarmanStrain u w x) + c ^ 2 := by
      ext x; ring
    have hi2 : IntervalIntegrable (fun x ↦ (vonKarmanStrain u w x) ^ 2) volume 0 L :=
      (hε_cont.pow 2).int 0 L
    have hi1 : IntervalIntegrable (fun x ↦ 2 * c * vonKarmanStrain u w x) volume 0 L :=
      (hε_cont.const_mul (2 * c)).int 0 L
    rw [h_eq, intervalIntegral.integral_add (hi2.sub hi1) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hint_ε, smul_eq_mul, sub_zero]
    ring
  rw [strainEnergy_def, condensedStrainEnergy_def, hsq_int, intervalIntegral.integral_const_mul]
  have hLc : (EA / 2) * (L * c ^ 2) =
      (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (deriv w x) ^ 2) ^ 2 := by
    have hne : L ≠ 0 := hL.ne'
    dsimp [c]; field_simp [hne]; ring
  linarith

/-- Variational optimality of static condensation: for $L > 0$ and $EA \ge 0$, the condensed strain
energy is a global lower bound for `strainEnergy` over all $u \in C^1(\mathbb{R})$
with $u(0) = u(L)$. -/
theorem condensedStrainEnergy_le_strainEnergy {L EA : ℝ} (hL : 0 < L) (hEA : 0 ≤ EA) (EI : ℝ)
    {u w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 2 w) (hu_bc : u 0 = u L) :
    condensedStrainEnergy L EA EI w ≤ strainEnergy L EA EI u w := by
  rw [strainEnergy_eq_condensedStrainEnergy_add_sq hL EA EI hu hw hu_bc]
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L,
      (vonKarmanStrain u w x - (1 / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  linarith [mul_nonneg (div_nonneg hEA zero_le_two) hnonneg]

/-- Characterization of equality in static condensation: for $L > 0$ and $EA > 0$, a $C^1$ axial
field $u$ with $u(0) = u(L)$ attains `condensedStrainEnergy` if and only if its axial
force resultant $EA\,\varepsilon_{xx}(x)$ equals `axialTension` everywhere on
$[0, L]$. -/
theorem strainEnergy_eq_condensedStrainEnergy_iff {L EA : ℝ} (hL : 0 < L) (hEA : 0 < EA) (EI : ℝ)
    {u w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 2 w) (hu_bc : u 0 = u L) :
    strainEnergy L EA EI u w = condensedStrainEnergy L EA EI w ↔
      ∀ x ∈ Set.Icc 0 L, EA * vonKarmanStrain u w x = axialTension L EA w := by
  set c : ℝ := (1 / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv w y) ^ 2
  rw [strainEnergy_eq_condensedStrainEnergy_add_sq hL EA EI hu hw hu_bc]
  have hEA2 : EA / 2 ≠ 0 := div_ne_zero hEA.ne' two_ne_zero
  constructor
  · intro heq x hx
    have hint_zero : ∫ z in (0 : ℝ)..L, (vonKarmanStrain u w z - c) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (EA / 2) * ∫ z in (0 : ℝ)..L,
        (vonKarmanStrain u w z - c) ^ 2 = 0)).resolve_left hEA2
    have hg_cont : Continuous fun z ↦ (vonKarmanStrain u w z - c) ^ 2 := by
      have hw1 : ContDiff ℝ 1 w := hw.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
      have hε : Continuous (vonKarmanStrain u w) := by
        rw [vonKarmanStrain_def]
        exact (hu.continuous_deriv le_rfl).add
          (continuous_const.mul ((hw1.continuous_deriv le_rfl).pow 2))
      exact (hε.sub continuous_const).pow 2
    have hpt : vonKarmanStrain u w x = c := by
      by_contra hne
      have hpos : 0 < (vonKarmanStrain u w x - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hint_pos : 0 < ∫ z in (0 : ℝ)..L, (vonKarmanStrain u w z - c) ^ 2 := by
        simpa only [intervalIntegral.integral_zero] using
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
            continuousOn_const hg_cont.continuousOn (fun _ _ ↦ sq_nonneg _) ⟨x, hx, hpos⟩
      linarith
    rw [hpt, axialTension_def]; dsimp [c]; ring
  · intro hpt
    have hzero : ∫ z in (0 : ℝ)..L, (vonKarmanStrain u w z - c) ^ 2 = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hL.le] at hz
      have hEA_z := hpt z hz
      rw [axialTension_def] at hEA_z
      have hz_eq : vonKarmanStrain u w z = c :=
        mul_left_cancel₀ hEA.ne' (hEA_z.trans (by dsimp [c]; ring))
      rw [hz_eq, sub_self, sq, mul_zero]
    rw [hzero, mul_zero, add_zero]

/-- Pointwise uniqueness of static axial condensation under immovable ends ($u(0) = 0$ and
$u(L) = 0$): `condensedAxialDisp` is the unique $C^1$ minimizer of
`strainEnergy` on $[0, L]$. -/
theorem eqOn_condensedAxialDisp_of_strainEnergy_eq {L EA : ℝ} (hL : 0 < L) (hEA : 0 < EA) (EI : ℝ)
    {u w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 2 w) (hu0 : u 0 = 0) (huL : u L = 0)
    (heq : strainEnergy L EA EI u w = condensedStrainEnergy L EA EI w) :
    ∀ x ∈ Set.Icc 0 L, u x = condensedAxialDisp L w x := by
  have hstrain := (strainEnergy_eq_condensedStrainEnergy_iff hL hEA EI hu hw
    (hu0.trans huL.symm)).mp heq
  have hc : ContDiff ℝ 1 (condensedAxialDisp L w) := contDiff_condensedAxialDisp L hw
  have hdiff_cd : ContDiff ℝ 1 (u - condensedAxialDisp L w) := hu.sub hc
  intro x hx
  have hdiff_deriv : ∀ y ∈ Set.uIcc 0 x, deriv (u - condensedAxialDisp L w) y = 0 := by
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    have h1 := hstrain y ⟨hy.1, hy.2.trans hx.2⟩
    rw [← mul_vonKarmanStrain_condensedAxialDisp L EA hw y] at h1
    have hvk := mul_left_cancel₀ hEA.ne' h1
    simp only [vonKarmanStrain_apply] at hvk
    rw [deriv_sub (hu.differentiable (by simp) y) (hc.differentiable (by simp) y)]
    linarith
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun y _ ↦ hdiff_cd.differentiable (by simp) y) ((hdiff_cd.continuous_deriv le_rfl).int 0 x)
  have hint0 : ∫ y in (0 : ℝ)..x, deriv (u - condensedAxialDisp L w) y = 0 :=
    (intervalIntegral.integral_congr hdiff_deriv).trans intervalIntegral.integral_zero
  simp only [Pi.sub_apply, hint0, hu0, condensedAxialDisp_zero_right, sub_self, sub_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-! ### Hamilton's principle, governing nonlinear PDE, and energy conservation -/

/-- Pointwise residual of the statically condensed nonlinear Euler--Bernoulli beam equation
$\rho A\,w_{tt}(x,t) + EI\,w_{xxxx}(x,t) - N[w(\cdot, t)]\,w_{xx}(x,t)$. -/
def beamResidual (L ρA EA EI : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ρA * iteratedDeriv 2 (fun s ↦ w x s) t + EI * iteratedDeriv 4 (fun y ↦ w y t) x -
    axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x
lemma beamResidual_def (L ρA EA EI : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    beamResidual L ρA EA EI w x t =
      ρA * iteratedDeriv 2 (fun s ↦ w x s) t + EI * iteratedDeriv 4 (fun y ↦ w y t) x -
        axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x := by rfl
@[simp, grind =] lemma beamResidual_zero (L ρA EA EI : ℝ) (x t : ℝ) :
    beamResidual L ρA EA EI 0 x t = 0 := by simp [beamResidual_def]

private lemma hasDerivAt_iteratedDeriv (m : ℕ) {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hm : (m : ℕ∞ω) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  rw [iteratedDeriv_succ]; exact (hf.differentiable_iteratedDeriv m hm x).hasDerivAt
private lemma hasDerivAt_deriv_to_two {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : (2 : ℕ∞ω) ≤ n) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  rw [← iteratedDeriv_one]
  exact hasDerivAt_iteratedDeriv 1 hf (lt_of_lt_of_le (by decide : (1 : ℕ∞ω) < 2) hn) x

/-- Spatial integration-by-parts weak-form identity on $[0, L]$: under either clamped--clamped
test variations or simply supported $w$ with endpoint-vanishing test variations, the bending and
axial-tension bilinear forms integrate by parts to the strong fourth-order spatial operator. -/
theorem spatial_weak_form_eq_integral_mul (L EA EI : ℝ) {w η : ℝ → ℝ}
    (hw : ContDiff ℝ 4 w) (hη : ContDiff ℝ 2 η)
    (hbc : IsClampedClamped L η ∨ (IsSimplySupported L w ∧ η 0 = 0 ∧ η L = 0)) :
    ∫ x in (0 : ℝ)..L,
        (EI * iteratedDeriv 2 w x * iteratedDeriv 2 η x +
          axialTension L EA w * deriv w x * deriv η x) =
      ∫ x in (0 : ℝ)..L,
        (EI * iteratedDeriv 4 w x - axialTension L EA w * iteratedDeriv 2 w x) * η x := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (show (1 : ℕ∞ω) ≤ 4 by decide)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hη0 : η 0 = 0 := hbc.elim (fun h ↦ h.1) (fun h ↦ h.2.1)
  have hηL : η L = 0 := hbc.elim (fun h ↦ h.2.1) (fun h ↦ h.2.2)
  have h_bnd2 :
      EI * iteratedDeriv 2 w L * deriv η L - EI * iteratedDeriv 2 w 0 * deriv η 0 = 0 := by
    rcases hbc with ⟨_, _, hη'0, hη'L⟩ | ⟨⟨_, _, hw''0, hw''L⟩, _, _⟩
    · simp [hη'0, hη'L]
    · simp [hw''0, hw''L]
  have hw2_d (x : ℝ) := (hasDerivAt_iteratedDeriv 2 hw (by decide) x).const_mul EI
  have hw3_d (x : ℝ) := (hasDerivAt_iteratedDeriv 3 hw (by decide) x).const_mul EI
  have hw1_d (x : ℝ) :=
    (hasDerivAt_deriv_to_two hw (by decide) x).const_mul (axialTension L EA w)
  have hη1_d (x : ℝ) := hasDerivAt_deriv_to_two hη le_rfl x
  have hη0_d (x : ℝ) : HasDerivAt η (deriv η x) x := (hη1.differentiable (by simp) x).hasDerivAt
  have hw3_c : Continuous fun x ↦ EI * iteratedDeriv 3 w x :=
    continuous_const.mul (hw.continuous_iteratedDeriv 3 (by norm_num))
  have hw4_c : Continuous fun x ↦ EI * iteratedDeriv 4 w x :=
    continuous_const.mul (hw.continuous_iteratedDeriv 4 (by norm_num))
  have hw2N_c : Continuous fun x ↦ axialTension L EA w * iteratedDeriv 2 w x :=
    continuous_const.mul (hw.continuous_iteratedDeriv 2 (by norm_num))
  have hη2_c : Continuous (iteratedDeriv 2 η) := hη.continuous_iteratedDeriv 2 le_rfl
  have hη1_c : Continuous (deriv η) := hη1.continuous_deriv le_rfl
  have hη0_c : Continuous η := hη.continuous
  have hibp_b1 : ∫ x in (0 : ℝ)..L, EI * iteratedDeriv 2 w x * iteratedDeriv 2 η x =
      -∫ x in (0 : ℝ)..L, EI * iteratedDeriv 3 w x * deriv η x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hw2_d x)
      (fun x _ ↦ hη1_d x) (hw3_c.int 0 L) (hη2_c.int 0 L), h_bnd2, zero_sub]
  have hibp_b2 : ∫ x in (0 : ℝ)..L, EI * iteratedDeriv 3 w x * deriv η x =
      -∫ x in (0 : ℝ)..L, EI * iteratedDeriv 4 w x * η x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hw3_d x)
      (fun x _ ↦ hη0_d x) (hw4_c.int 0 L) (hη1_c.int 0 L), hη0, hηL]; ring
  have hibp_t : ∫ x in (0 : ℝ)..L, axialTension L EA w * deriv w x * deriv η x =
      -∫ x in (0 : ℝ)..L, axialTension L EA w * iteratedDeriv 2 w x * η x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hw1_d x)
      (fun x _ ↦ hη0_d x) (hw2N_c.int 0 L) (hη1_c.int 0 L), hη0, hηL]; ring
  have hi_b : IntervalIntegrable (fun x ↦ EI * iteratedDeriv 2 w x * iteratedDeriv 2 η x)
      volume 0 L :=
    (((hw.continuous_iteratedDeriv 2 (by norm_num)).const_mul EI).mul hη2_c).int 0 L
  have hi_t : IntervalIntegrable (fun x ↦ axialTension L EA w * deriv w x * deriv η x)
      volume 0 L :=
    (((hw1.continuous_deriv le_rfl).const_mul (axialTension L EA w)).mul hη1_c).int 0 L
  rw [intervalIntegral.integral_add hi_b hi_t, hibp_b1, hibp_b2, neg_neg, hibp_t,
    ← sub_eq_add_neg, ← intervalIntegral.integral_sub
      ((show Continuous fun x ↦ EI * iteratedDeriv 4 w x * η x from hw4_c.mul hη0_c).int 0 L)
      ((show Continuous fun x ↦ axialTension L EA w * iteratedDeriv 2 w x * η x from
        hw2N_c.mul hη0_c).int 0 L)]
  congr 1 with x; ring

/-- Statically condensed Hamilton action functional
$\mathcal{S}(w) = \int_{t_1}^{t_2}
\bigl(T_w(w_t(\cdot, t)) - U_{\mathrm{cond}}(w(\cdot, t))\bigr)\,dt$. -/
def condensedAction (L ρA EA EI t₁ t₂ : ℝ) (w : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in t₁..t₂, (transverseKineticEnergy L ρA (fun x ↦ deriv (fun s ↦ w x s) t) -
    condensedStrainEnergy L EA EI (fun x ↦ w x t))
lemma condensedAction_def (L ρA EA EI t₁ t₂ : ℝ) (w : ℝ → ℝ → ℝ) :
    condensedAction L ρA EA EI t₁ t₂ w = ∫ t in t₁..t₂,
      (transverseKineticEnergy L ρA (fun x ↦ deriv (fun s ↦ w x s) t) -
        condensedStrainEnergy L EA EI (fun x ↦ w x t)) := by rfl

private lemma contDiff_slice_fst {n : ℕ∞ω} {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ n (Function.uncurry w)) (t : ℝ) : ContDiff ℝ n (fun x ↦ w x t) :=
  hw.comp (contDiff_id.prodMk contDiff_const)
private lemma contDiff_slice_snd {n : ℕ∞ω} {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ n (Function.uncurry w)) (x : ℝ) : ContDiff ℝ n (fun t ↦ w x t) :=
  hw.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_deriv_fst {n : ℕ} {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry w)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) := by
  have hw' : ContDiff ℝ ((n : ℕ∞ω) + 1) (Function.uncurry w) := by simpa using hw
  have hDiff := (contDiff_succ_iff_fderiv.mp hw').1
  have heq : (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) p (1, 0) := by
    ext ⟨x, t⟩
    exact (((hDiff (x, t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt).deriv
  rw [heq]; exact (contDiff_succ_iff_fderiv.mp hw').2.2.clm_apply contDiff_const

private lemma contDiff_deriv_snd {n : ℕ} {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry w)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ deriv (fun s ↦ w x s) t) := by
  have hw' : ContDiff ℝ ((n : ℕ∞ω) + 1) (Function.uncurry w) := by simpa using hw
  have hDiff := (contDiff_succ_iff_fderiv.mp hw').1
  have heq : (Function.uncurry fun x t ↦ deriv (fun s ↦ w x s) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) p (0, 1) := by
    ext ⟨x, t⟩
    exact (((hDiff (x, t)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).hasDerivAt).deriv
  rw [heq]; exact (contDiff_succ_iff_fderiv.mp hw').2.2.clm_apply contDiff_const

private lemma contDiff_iteratedDeriv_fst :
    ∀ (k n : ℕ) {w : ℝ → ℝ → ℝ}, ContDiff ℝ (n + k : ℕ) (Function.uncurry w) →
      ContDiff ℝ n (Function.uncurry fun x t ↦ iteratedDeriv k (fun y ↦ w y t) x)
  | 0, _, _, hw => by simpa using hw
  | k + 1, n, w, hw => by
    have hstep := contDiff_iteratedDeriv_fst k (n + 1) (w := w)
      (by simpa [Nat.add_right_comm, Nat.add_assoc] using hw)
    simpa [iteratedDeriv_succ] using contDiff_deriv_fst hstep

private lemma contDiff_iteratedDeriv_snd :
    ∀ (k n : ℕ) {w : ℝ → ℝ → ℝ}, ContDiff ℝ (n + k : ℕ) (Function.uncurry w) →
      ContDiff ℝ n (Function.uncurry fun x t ↦ iteratedDeriv k (fun s ↦ w x s) t)
  | 0, _, _, hw => by simpa using hw
  | k + 1, n, w, hw => by
    have hstep := contDiff_iteratedDeriv_snd k (n + 1) (w := w)
      (by simpa [Nat.add_right_comm, Nat.add_assoc] using hw)
    simpa [iteratedDeriv_succ] using contDiff_deriv_snd hstep

private lemma continuous_parametric_int (L : ℝ) {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) :
    Continuous fun t ↦ ∫ x in (0 : ℝ)..L, F x t := by
  have hswap : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ F p.2 p.1) :=
    contDiff_zero.mpr (hF.comp (continuous_snd.prodMk continuous_fst))
  exact contDiff_zero.mp (hswap.parametric_intervalIntegral (μ := volume))

private lemma continuous_beamResidual (L ρA EA EI : ℝ) {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ 4 (Function.uncurry w)) :
    Continuous (Function.uncurry (beamResidual L ρA EA EI w)) := by
  have hw_tt := (contDiff_iteratedDeriv_snd 2 2 hw).continuous
  have hw_xxxx := (contDiff_iteratedDeriv_fst 4 0 (by simpa using hw)).continuous
  have hw_xx := (contDiff_iteratedDeriv_fst 2 2 hw).continuous
  have hw_x := (contDiff_deriv_fst (n := 3) (by simpa using hw)).continuous
  have h_tens : Continuous fun t ↦ axialTension L EA (fun y ↦ w y t) := by
    simpa only [axialTension_def] using
      (continuous_parametric_int (F := fun x t ↦ (deriv (fun y ↦ w y t) x) ^ 2) L
        (hw_x.pow 2)).const_mul (EA / (2 * L))
  exact (((hw_tt.const_mul ρA).add (hw_xxxx.const_mul EI)).sub
    ((h_tens.comp continuous_snd).mul hw_xx))

private lemma hasDerivAt_intervalIntegral_contDiff {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (a b t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in a..b, G t x) (∫ x in a..b, deriv (fun t ↦ G t x) t₀) t₀ := by
  have h1 := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hG.contDiffOn (x₀ := t₀) (a := a) (b := b) (Set.subset_univ _)).2
  have hDiff := (contDiff_one_iff_fderiv.mp hG).1
  have heq : (fun x ↦ fderiv ℝ (Function.uncurry G) (t₀, x) (1, 0)) =
      fun x ↦ deriv (fun t ↦ G t x) t₀ := by
    ext x; exact (((hDiff (t₀, x)).hasFDerivAt.comp t₀
      ((hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀))).hasDerivAt).deriv.symm
  simpa only [Function.uncurry_apply_pair, heq] using h1

private lemma deriv_deriv_fst_snd_comm {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ 4 (Function.uncurry w)) (x t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ w y s) x) t = deriv (fun y ↦ deriv (fun s ↦ w y s) t) x := by
  have hw2 : ContDiff ℝ (minSmoothness ℝ 2) (fun p : ℝ × ℝ ↦ w p.2 p.1) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (hw.of_le (show (2 : ℕ∞ω) ≤ 4 by decide)).comp (contDiff_snd.prodMk contDiff_fst)
  exact deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ w p.2 p.1) hw2.contDiffAt

private lemma deriv_iteratedDeriv_two_comm {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ 4 (Function.uncurry w)) (x t : ℝ) :
    deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ w y s) x) t =
      iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ w y s) t) x := by
  have hw_x := contDiff_deriv_fst (n := 3) (by simpa using hw)
  have hw_x2 : ContDiff ℝ (minSmoothness ℝ 2) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ w y p.1) p.2) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (hw_x.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)).comp (contDiff_snd.prodMk contDiff_fst)
  have hcomm := deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ deriv (fun y ↦ w y p.1) p.2)
    hw_x2.contDiffAt (t := t) (x := x)
  have hinner : (fun r ↦ deriv (fun s ↦ deriv (fun z ↦ w z s) r) t) =
      deriv (fun z ↦ deriv (fun s ↦ w z s) t) := funext fun r ↦ deriv_deriv_fst_snd_comm hw r t
  have h1 : (fun s ↦ iteratedDeriv 2 (fun y ↦ w y s) x) =
      fun s ↦ deriv (fun r ↦ deriv (fun y ↦ w y s) r) x :=
    funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ w y s) t) x =
      deriv (deriv (fun y ↦ deriv (fun s ↦ w y s) t)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1, h2, ← hinner]; exact hcomm

private lemma hasDerivAt_poly2_zero (a₀ a₁ a₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂) a₁ 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * a₁) a₁ 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const a₁).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * a₂) 0 0 :=
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const a₂).congr_deriv (by ring)
  exact ((hasDerivAt_const (0 : ℝ) a₀).add h1 |>.add h2).congr_deriv (by ring)
private lemma hasDerivAt_poly4_zero (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄) a₁ 0 := by
  have h3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 3 * a₃) 0 0 :=
    (((hasDerivAt_id' (0 : ℝ)).pow 3).mul_const a₃).congr_deriv (by ring)
  have h4 : HasDerivAt (fun ε : ℝ ↦ ε ^ 4 * a₄) 0 0 :=
    (((hasDerivAt_id' (0 : ℝ)).pow 4).mul_const a₄).congr_deriv (by ring)
  exact (((hasDerivAt_poly2_zero a₀ a₁ a₂).add h3).add h4).congr_deriv (by ring)

private lemma hasDerivAt_double_integral_quad (L t₁ t₂ c : ℝ) {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in t₁..t₂, (1 / 2) * ∫ x in (0 : ℝ)..L, c * (f x t + ε * g x t) ^ 2)
      (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, c * f x t * g x t) 0 := by
  have hf_t (t : ℝ) : Continuous fun x ↦ f x t := hf.comp (continuous_id.prodMk continuous_const)
  have hg_t (t : ℝ) : Continuous fun x ↦ g x t := hg.comp (continuous_id.prodMk continuous_const)
  have h_inner (ε t : ℝ) : (1 / 2) * (∫ x in (0 : ℝ)..L, c * (f x t + ε * g x t) ^ 2) =
      ((1 / 2) * ∫ x in (0 : ℝ)..L, c * (f x t) ^ 2) +
        ε * (∫ x in (0 : ℝ)..L, c * f x t * g x t) +
        ε ^ 2 * ((1 / 2) * ∫ x in (0 : ℝ)..L, c * (g x t) ^ 2) := by
    have hpt : (fun x ↦ c * (f x t + ε * g x t) ^ 2) = fun x ↦
        (c * (f x t) ^ 2 + (2 * ε) * (c * f x t * g x t)) + (ε ^ 2) * (c * (g x t) ^ 2) := by
      ext x; ring
    have hi0 : IntervalIntegrable (fun x ↦ c * (f x t) ^ 2) volume 0 L :=
      (((hf_t t).pow 2).const_mul c).int 0 L
    have hi1 : IntervalIntegrable (fun x ↦ (2 * ε) * (c * f x t * g x t)) volume 0 L :=
      ((((hf_t t).const_mul c).mul (hg_t t)).const_mul (2 * ε)).int 0 L
    have hi2 : IntervalIntegrable (fun x ↦ (ε ^ 2) * (c * (g x t) ^ 2)) volume 0 L :=
      ((((hg_t t).pow 2).const_mul c).const_mul (ε ^ 2)).int 0 L
    rw [hpt, intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]; ring
  have hc0 : Continuous fun t ↦ (1 / 2) * ∫ x in (0 : ℝ)..L, c * (f x t) ^ 2 :=
    (continuous_parametric_int (F := fun x t ↦ c * (f x t) ^ 2) L
      ((hf.pow 2).const_mul c)).const_mul (1 / 2)
  have hc1 : Continuous fun t ↦ ∫ x in (0 : ℝ)..L, c * f x t * g x t :=
    continuous_parametric_int (F := fun x t ↦ c * f x t * g x t) L ((hf.const_mul c).mul hg)
  have hc2 : Continuous fun t ↦ (1 / 2) * ∫ x in (0 : ℝ)..L, c * (g x t) ^ 2 :=
    (continuous_parametric_int (F := fun x t ↦ c * (g x t) ^ 2) L
      ((hg.pow 2).const_mul c)).const_mul (1 / 2)
  have h_outer : (fun ε : ℝ ↦ ∫ t in t₁..t₂,
      (1 / 2) * ∫ x in (0 : ℝ)..L, c * (f x t + ε * g x t) ^ 2) = fun ε : ℝ ↦
        (∫ t in t₁..t₂, (1 / 2) * ∫ x in (0 : ℝ)..L, c * (f x t) ^ 2) +
          ε * (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, c * f x t * g x t) +
          ε ^ 2 * (∫ t in t₁..t₂, (1 / 2) * ∫ x in (0 : ℝ)..L, c * (g x t) ^ 2) := by
    ext ε; simp_rw [h_inner ε]
    rw [intervalIntegral.integral_add ((hc0.int t₁ t₂).add ((hc1.const_mul ε).int t₁ t₂))
        ((hc2.const_mul (ε ^ 2)).int t₁ t₂),
      intervalIntegral.integral_add (hc0.int t₁ t₂) ((hc1.const_mul ε).int t₁ t₂),
      intervalIntegral.integral_const_mul (ε ^ 2), intervalIntegral.integral_const_mul ε]
  rw [h_outer]; exact hasDerivAt_poly2_zero _ _ _

private lemma hasDerivAt_axial_quartic (L EA t₁ t₂ : ℝ) {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in t₁..t₂,
        (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (f x t + ε * g x t) ^ 2) ^ 2)
      (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
        ((EA / (2 * L)) * ∫ y in (0 : ℝ)..L, (f y t) ^ 2) * f x t * g x t) 0 := by
  let I₀ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, (f x t) ^ 2
  let I₁ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, f x t * g x t
  let I₂ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, (g x t) ^ 2
  have hf_t (t : ℝ) : Continuous fun x ↦ f x t := hf.comp (continuous_id.prodMk continuous_const)
  have hg_t (t : ℝ) : Continuous fun x ↦ g x t := hg.comp (continuous_id.prodMk continuous_const)
  have hI_exp (ε t : ℝ) :
      ∫ x in (0 : ℝ)..L, (f x t + ε * g x t) ^ 2 = I₀ t + 2 * ε * I₁ t + ε ^ 2 * I₂ t := by
    have hpt : (fun x ↦ (f x t + ε * g x t) ^ 2) = fun x ↦
        ((f x t) ^ 2 + (2 * ε) * (f x t * g x t)) + (ε ^ 2) * (g x t) ^ 2 := by ext x; ring
    have hi0 : IntervalIntegrable (fun x ↦ (f x t) ^ 2) volume 0 L := ((hf_t t).pow 2).int 0 L
    have hi1 : IntervalIntegrable (fun x ↦ (2 * ε) * (f x t * g x t)) volume 0 L :=
      (((hf_t t).mul (hg_t t)).const_mul (2 * ε)).int 0 L
    have hi2 : IntervalIntegrable (fun x ↦ (ε ^ 2) * (g x t) ^ 2) volume 0 L :=
      (((hg_t t).pow 2).const_mul (ε ^ 2)).int 0 L
    rw [hpt, intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul (2 * ε), intervalIntegral.integral_const_mul (ε ^ 2)]
  have hc0 : Continuous I₀ := continuous_parametric_int (F := fun x t ↦ (f x t) ^ 2) L (hf.pow 2)
  have hc1 : Continuous I₁ := continuous_parametric_int (F := fun x t ↦ f x t * g x t) L
    (hf.mul hg)
  have hc2 : Continuous I₂ := continuous_parametric_int (F := fun x t ↦ (g x t) ^ 2) L (hg.pow 2)
  let q₀ : ℝ → ℝ := fun t ↦ (EA / (8 * L)) * (I₀ t) ^ 2
  let q₁ : ℝ → ℝ := fun t ↦ (EA / (2 * L)) * I₀ t * I₁ t
  let q₂ : ℝ → ℝ := fun t ↦ (EA / (8 * L)) * (4 * (I₁ t) ^ 2 + 2 * I₀ t * I₂ t)
  let q₃ : ℝ → ℝ := fun t ↦ (EA / (2 * L)) * I₁ t * I₂ t
  let q₄ : ℝ → ℝ := fun t ↦ (EA / (8 * L)) * (I₂ t) ^ 2
  have hq0 : Continuous q₀ := (hc0.pow 2).const_mul _
  have hq1 : Continuous q₁ := (hc0.const_mul _).mul hc1
  have hq2 : Continuous q₂ :=
    (((hc1.pow 2).const_mul 4).add ((hc0.const_mul 2).mul hc2)).const_mul _
  have hq3 : Continuous q₃ := (hc1.const_mul _).mul hc2
  have hq4 : Continuous q₄ := (hc2.pow 2).const_mul _
  have h_outer : (fun ε : ℝ ↦ ∫ t in t₁..t₂,
      (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (f x t + ε * g x t) ^ 2) ^ 2) = fun ε : ℝ ↦
        (∫ t in t₁..t₂, q₀ t) + ε * (∫ t in t₁..t₂, q₁ t) + ε ^ 2 * (∫ t in t₁..t₂, q₂ t) +
          ε ^ 3 * (∫ t in t₁..t₂, q₃ t) + ε ^ 4 * (∫ t in t₁..t₂, q₄ t) := by
    ext ε
    have hpt : (fun t ↦ (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (f x t + ε * g x t) ^ 2) ^ 2) =
        fun t ↦ (((q₀ t + ε * q₁ t) + ε ^ 2 * q₂ t) + ε ^ 3 * q₃ t) + ε ^ 4 * q₄ t := by
      ext t; rw [hI_exp ε t]; dsimp [q₀, q₁, q₂, q₃, q₄]; ring
    have i0 := hq0.int t₁ t₂; have i1 := (hq1.const_mul ε).int t₁ t₂
    have i2 := (hq2.const_mul (ε ^ 2)).int t₁ t₂; have i3 := (hq3.const_mul (ε ^ 3)).int t₁ t₂
    have i4 := (hq4.const_mul (ε ^ 4)).int t₁ t₂
    rw [hpt, intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
      intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const_mul ε, intervalIntegral.integral_const_mul (ε ^ 2),
      intervalIntegral.integral_const_mul (ε ^ 3), intervalIntegral.integral_const_mul (ε ^ 4)]
  rw [h_outer]; refine (hasDerivAt_poly4_zero _ _ _ _ _).congr_deriv ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp [q₁, I₀, I₁]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

/-- **Hamilton's Principle First-Variation Theorem**: for smooth $w, \eta \in C^4(\mathbb{R}^2)$
with $\eta(\cdot, t_1) = \eta(\cdot, t_2) = 0$ on $[0, L]$ and admissible spatial boundary
conditions on $[t_1, t_2]$, the first variation of `condensedAction` at
$\varepsilon = 0$ equals $-\int_{t_1}^{t_2}\int_0^L R[w](x, t)\,\eta(x, t)\,dx\,dt$. -/
theorem hasDerivAt_condensedAction {L t₁ t₂ : ℝ} (hL : 0 < L) (ht : t₁ < t₂)
    (ρA EA EI : ℝ) {w η : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ 4 (Function.uncurry w)) (hη : ContDiff ℝ 4 (Function.uncurry η))
    (ht_bc : ∀ x ∈ Set.Icc 0 L, η x t₁ = 0 ∧ η x t₂ = 0)
    (hx_bc : (∀ t ∈ Set.Icc t₁ t₂, IsClampedClamped L (fun x ↦ η x t)) ∨
      (∀ t ∈ Set.Icc t₁ t₂, IsSimplySupported L (fun x ↦ w x t) ∧ η 0 t = 0 ∧ η L t = 0)) :
    HasDerivAt
      (fun ε : ℝ ↦ condensedAction L ρA EA EI t₁ t₂ (fun x t ↦ w x t + ε * η x t))
      (-∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, beamResidual L ρA EA EI w x t * η x t) 0 := by
  have hw_t := (contDiff_deriv_snd (n := 3) (by simpa using hw)).continuous
  have hη_t := (contDiff_deriv_snd (n := 3) (by simpa using hη)).continuous
  have hw_x := (contDiff_deriv_fst (n := 3) (by simpa using hw)).continuous
  have hη_x := (contDiff_deriv_fst (n := 3) (by simpa using hη)).continuous
  have hw_xx := (contDiff_iteratedDeriv_fst 2 2 hw).continuous
  have hη_xx := (contDiff_iteratedDeriv_fst 2 2 hη).continuous
  have hlin_t (ε x t : ℝ) :
      deriv (fun s ↦ w x s + ε * η x s) t =
        deriv (fun s ↦ w x s) t + ε * deriv (fun s ↦ η x s) t := by
    have dw := (((contDiff_slice_snd hw x).of_le
      (show (1 : ℕ∞ω) ≤ 4 by decide)).differentiable (by simp) t).hasDerivAt
    have dη := (((contDiff_slice_snd hη x).of_le
      (show (1 : ℕ∞ω) ≤ 4 by decide)).differentiable (by simp) t).hasDerivAt
    exact (dw.add (dη.const_mul ε)).deriv
  have hlin_x (ε x t : ℝ) :
      deriv (fun y ↦ w y t + ε * η y t) x =
        deriv (fun y ↦ w y t) x + ε * deriv (fun y ↦ η y t) x := by
    have dw := (((contDiff_slice_fst hw t).of_le
      (show (1 : ℕ∞ω) ≤ 4 by decide)).differentiable (by simp) x).hasDerivAt
    have dη := (((contDiff_slice_fst hη t).of_le
      (show (1 : ℕ∞ω) ≤ 4 by decide)).differentiable (by simp) x).hasDerivAt
    exact (dw.add (dη.const_mul ε)).deriv
  have hlin_xx (ε x t : ℝ) :
      iteratedDeriv 2 (fun y ↦ w y t + ε * η y t) x =
        iteratedDeriv 2 (fun y ↦ w y t) x + ε * iteratedDeriv 2 (fun y ↦ η y t) x := by
    have hcw : ContDiffAt ℝ 2 (fun y ↦ w y t) x :=
      ((contDiff_slice_fst hw t).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)).contDiffAt
    have hcη : ContDiffAt ℝ 2 (fun y ↦ η y t) x :=
      ((contDiff_slice_fst hη t).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)).contDiffAt
    simpa only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_const_mul_field] using
      iteratedDeriv_fun_add hcw (hcη.const_smul ε)
  have hact_eq : (fun ε : ℝ ↦ condensedAction L ρA EA EI t₁ t₂ (fun x t ↦ w x t + ε * η x t)) =
      fun ε : ℝ ↦
        (∫ t in t₁..t₂, (1 / 2) * ∫ x in (0 : ℝ)..L,
            ρA * (deriv (fun s ↦ w x s) t + ε * deriv (fun s ↦ η x s) t) ^ 2) -
          ((∫ t in t₁..t₂, (EA / (8 * L)) * (∫ x in (0 : ℝ)..L,
              (deriv (fun y ↦ w y t) x + ε * deriv (fun y ↦ η y t) x) ^ 2) ^ 2) +
            ∫ t in t₁..t₂, (1 / 2) * ∫ x in (0 : ℝ)..L,
              EI * (iteratedDeriv 2 (fun y ↦ w y t) x +
                ε * iteratedDeriv 2 (fun y ↦ η y t) x) ^ 2) := by
    ext ε
    simp only [condensedAction_def, transverseKineticEnergy_def, condensedStrainEnergy_def,
      hlin_t, hlin_x, hlin_xx]
    have h1 : Continuous fun t ↦ (1 / 2) * ∫ x in (0 : ℝ)..L,
        ρA * (deriv (fun s ↦ w x s) t + ε * deriv (fun s ↦ η x s) t) ^ 2 :=
      (continuous_parametric_int (F := fun x t ↦
          ρA * (deriv (fun s ↦ w x s) t + ε * deriv (fun s ↦ η x s) t) ^ 2) L
        (((hw_t.add (hη_t.const_mul ε)).pow 2).const_mul ρA)).const_mul (1 / 2)
    have h2 : Continuous fun t ↦ (EA / (8 * L)) * (∫ x in (0 : ℝ)..L,
        (deriv (fun y ↦ w y t) x + ε * deriv (fun y ↦ η y t) x) ^ 2) ^ 2 :=
      ((continuous_parametric_int (F := fun x t ↦
          (deriv (fun y ↦ w y t) x + ε * deriv (fun y ↦ η y t) x) ^ 2) L
        ((hw_x.add (hη_x.const_mul ε)).pow 2)).pow 2).const_mul (EA / (8 * L))
    have h3 : Continuous fun t ↦ (1 / 2) * ∫ x in (0 : ℝ)..L,
        EI * (iteratedDeriv 2 (fun y ↦ w y t) x + ε * iteratedDeriv 2 (fun y ↦ η y t) x) ^ 2 :=
      (continuous_parametric_int (F := fun x t ↦ EI *
          (iteratedDeriv 2 (fun y ↦ w y t) x + ε * iteratedDeriv 2 (fun y ↦ η y t) x) ^ 2) L
        (((hw_xx.add (hη_xx.const_mul ε)).pow 2).const_mul EI)).const_mul (1 / 2)
    have h23 : Continuous fun t ↦
        (EA / (8 * L)) * (∫ x in (0 : ℝ)..L,
          (deriv (fun y ↦ w y t) x + ε * deriv (fun y ↦ η y t) x) ^ 2) ^ 2 +
        (1 / 2) * ∫ x in (0 : ℝ)..L,
          EI * (iteratedDeriv 2 (fun y ↦ w y t) x + ε * iteratedDeriv 2 (fun y ↦ η y t) x) ^ 2 :=
      h2.add h3
    rw [intervalIntegral.integral_sub (h1.int t₁ t₂) (h23.int t₁ t₂),
      intervalIntegral.integral_add (h2.int t₁ t₂) (h3.int t₁ t₂)]
  have hd_kin := hasDerivAt_double_integral_quad L t₁ t₂ ρA hw_t hη_t
  have hd_ax := hasDerivAt_axial_quartic L EA t₁ t₂ hw_x hη_x
  have hd_bd := hasDerivAt_double_integral_quad L t₁ t₂ EI hw_xx hη_xx
  rw [hact_eq]; refine (hd_kin.sub (hd_ax.add hd_bd)).congr_deriv ?_
  have hkin_swap1 : Continuous (Function.uncurry fun t x ↦
      ρA * deriv (fun s ↦ w x s) t * deriv (fun s ↦ η x s) t) :=
    ((hw_t.comp (continuous_snd.prodMk continuous_fst)).const_mul ρA).mul
      (hη_t.comp (continuous_snd.prodMk continuous_fst))
  have hkin_after_cont : Continuous (Function.uncurry fun x t ↦
      ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t) :=
    ((contDiff_iteratedDeriv_snd 2 2 hw).continuous.const_mul ρA).mul hη.continuous
  have hkin_ibp : (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
        ρA * deriv (fun s ↦ w x s) t * deriv (fun s ↦ η x s) t) =
      -∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      ((hkin_swap1.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
    have hinner_t : ∀ x ∈ Set.uIcc 0 L,
        (∫ t in t₁..t₂, ρA * deriv (fun s ↦ w x s) t * deriv (fun s ↦ η x s) t) =
          -∫ t in t₁..t₂, ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t := by
      intro x hx; rw [Set.uIcc_of_le hL.le] at hx; obtain ⟨hηt1, hηt2⟩ := ht_bc x hx
      have hu_d (t : ℝ) :=
        (hasDerivAt_deriv_to_two (contDiff_slice_snd hw x) (by decide) t).const_mul ρA
      have hv_d (t : ℝ) : HasDerivAt (fun s ↦ η x s) (deriv (fun s ↦ η x s) t) t :=
        (((contDiff_slice_snd hη x).of_le
          (show (1 : ℕ∞ω) ≤ 4 by decide)).differentiable (by simp) t).hasDerivAt
      have hu'_int : IntervalIntegrable (fun t ↦ ρA * iteratedDeriv 2 (fun r ↦ w x r) t)
          volume t₁ t₂ :=
        (((contDiff_slice_snd hw x).continuous_iteratedDeriv 2 (by norm_num)).const_mul ρA).int
          t₁ t₂
      have hv'_int := (((contDiff_slice_snd hη x).of_le
        (show (1 : ℕ∞ω) ≤ 4 by decide)).continuous_deriv le_rfl).int t₁ t₂
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ ↦ hu_d t)
        (fun t _ ↦ hv_d t) hu'_int hv'_int, hηt1, hηt2]; ring
    rw [intervalIntegral.integral_congr hinner_t, intervalIntegral.integral_neg,
      MeasureTheory.intervalIntegral_intervalIntegral_swap
        ((hkin_after_cont.continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
  have h_tens_cont : Continuous fun t ↦ axialTension L EA (fun y ↦ w y t) := by
    simpa only [axialTension_def] using
      (continuous_parametric_int (F := fun x t ↦ (deriv (fun y ↦ w y t) x) ^ 2) L
        (hw_x.pow 2)).const_mul (EA / (2 * L))
  have hax_outer_int := (continuous_parametric_int (F := fun x t ↦
      axialTension L EA (fun y ↦ w y t) * deriv (fun y ↦ w y t) x * deriv (fun y ↦ η y t) x) L
    (((h_tens_cont.comp continuous_snd).mul hw_x).mul hη_x)).int t₁ t₂
  have hbd_outer_int := (continuous_parametric_int (F := fun x t ↦
      EI * iteratedDeriv 2 (fun y ↦ w y t) x * iteratedDeriv 2 (fun y ↦ η y t) x) L
    ((hw_xx.const_mul EI).mul hη_xx)).int t₁ t₂
  have hstrain_sum :
      (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
          ((EA / (2 * L)) * ∫ y in (0 : ℝ)..L, (deriv (fun z ↦ w z t) y) ^ 2) *
            deriv (fun y ↦ w y t) x * deriv (fun y ↦ η y t) x) +
        (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
          EI * iteratedDeriv 2 (fun y ↦ w y t) x * iteratedDeriv 2 (fun y ↦ η y t) x) =
      ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
        (EI * iteratedDeriv 4 (fun y ↦ w y t) x -
          axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x) * η x t := by
    simp_rw [← axialTension_def]
    rw [← intervalIntegral.integral_add hax_outer_int hbd_outer_int]
    refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
    rw [Set.uIcc_of_le ht.le] at ht_mem
    have hi1 : IntervalIntegrable (fun x ↦
        axialTension L EA (fun y ↦ w y t) * deriv (fun y ↦ w y t) x * deriv (fun y ↦ η y t) x)
        volume 0 L :=
      (((hw_x.comp (continuous_id.prodMk continuous_const)).const_mul
        (axialTension L EA (fun y ↦ w y t))).mul
        (hη_x.comp (continuous_id.prodMk continuous_const))).int 0 L
    have hi2 : IntervalIntegrable (fun x ↦
        EI * iteratedDeriv 2 (fun y ↦ w y t) x * iteratedDeriv 2 (fun y ↦ η y t) x) volume 0 L :=
      (((hw_xx.comp (continuous_id.prodMk continuous_const)).const_mul EI).mul
        (hη_xx.comp (continuous_id.prodMk continuous_const))).int 0 L
    rw [← intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_congr (fun x _ ↦ add_comm _ _)]
    refine spatial_weak_form_eq_integral_mul L EA EI (contDiff_slice_fst hw t)
      ((contDiff_slice_fst hη t).of_le (show (2 : ℕ∞ω) ≤ 4 by decide)) ?_
    exact hx_bc.elim (fun hcc ↦ Or.inl (hcc t ht_mem)) (fun hss ↦ Or.inr (hss t ht_mem))
  rw [hkin_ibp, hstrain_sum]
  have hst2_cont : Continuous fun p : ℝ × ℝ ↦
      (EI * iteratedDeriv 4 (fun y ↦ w y p.2) p.1 -
        axialTension L EA (fun y ↦ w y p.2) * iteratedDeriv 2 (fun y ↦ w y p.2) p.1) *
        η p.1 p.2 :=
    (((contDiff_iteratedDeriv_fst 4 0 (by simpa using hw)).continuous.const_mul EI).sub
      ((h_tens_cont.comp continuous_snd).mul hw_xx)).mul hη.continuous
  have hi_k_out : IntervalIntegrable
      (fun t ↦ ∫ x in (0 : ℝ)..L, ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t) volume t₁ t₂ :=
    (continuous_parametric_int (F := fun x t ↦ ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t) L
      hkin_after_cont).int t₁ t₂
  have hi_s_out : IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L,
      (EI * iteratedDeriv 4 (fun y ↦ w y t) x -
        axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x) * η x t)
      volume t₁ t₂ :=
    (continuous_parametric_int L hst2_cont).int t₁ t₂
  rw [show (-∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t) -
      ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
        (EI * iteratedDeriv 4 (fun y ↦ w y t) x -
          axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x) * η x t =
      -((∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t) +
        ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L,
          (EI * iteratedDeriv 4 (fun y ↦ w y t) x -
            axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x) * η x t) by ring,
    ← intervalIntegral.integral_add hi_k_out hi_s_out]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hi_kx : IntervalIntegrable
      (fun x ↦ ρA * iteratedDeriv 2 (fun s ↦ w x s) t * η x t) volume 0 L :=
    (hkin_after_cont.comp (continuous_id.prodMk continuous_const)).int 0 L
  have hi_sx : IntervalIntegrable (fun x ↦
      (EI * iteratedDeriv 4 (fun y ↦ w y t) x -
        axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x) * η x t)
      volume 0 L :=
    (hst2_cont.comp (continuous_id.prodMk continuous_const)).int 0 L
  rw [← intervalIntegral.integral_add hi_kx hi_sx]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [beamResidual_def]; ring

private def smoothCutoff (a b x : ℝ) : ℝ := expNegInvGlue (x - a) * expNegInvGlue (b - x)
private lemma contDiff_smoothCutoff (a b : ℝ) : ContDiff ℝ ∞ (smoothCutoff a b) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
private lemma smoothCutoff_nonneg (a b x : ℝ) : 0 ≤ smoothCutoff a b x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
private lemma smoothCutoff_eq_zero_of_le {a b x : ℝ} (hx : x ≤ a) : smoothCutoff a b x = 0 := by
  simp [smoothCutoff, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)]
private lemma smoothCutoff_eq_zero_of_ge {a b x : ℝ} (hx : b ≤ x) : smoothCutoff a b x = 0 := by
  simp [smoothCutoff, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)]
private lemma smoothCutoff_midpoint_pos {a b : ℝ} (hab : a < b) :
    0 < smoothCutoff a b ((a + b) / 2) :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))

private lemma isClampedClamped_smoothCutoff {L a b : ℝ} (ha : 0 < a) (hb : b < L) :
    IsClampedClamped L (smoothCutoff a b) := by
  have h0_ev : smoothCutoff a b =ᶠ[𝓝 0] 0 := by
    filter_upwards [Iio_mem_nhds ha] with x hx using smoothCutoff_eq_zero_of_le hx.le
  have hL_ev : smoothCutoff a b =ᶠ[𝓝 L] 0 := by
    filter_upwards [Ioi_mem_nhds hb] with x hx using smoothCutoff_eq_zero_of_ge hx.le
  exact ⟨smoothCutoff_eq_zero_of_le ha.le, smoothCutoff_eq_zero_of_ge hb.le,
    by simpa using h0_ev.deriv_eq, by simpa using hL_ev.deriv_eq⟩

private lemma exists_interior_subinterval {u v z₀ δ : ℝ} (huv : u < v)
    (hz : z₀ ∈ Set.Icc u v) (hδ : 0 < δ) :
    ∃ a b : ℝ, u < a ∧ a < b ∧ b < v ∧ ∀ z ∈ Set.Icc a b, |z - z₀| < δ := by
  let ε := min (δ / 2) ((v - u) / 4)
  have hε : 0 < ε := lt_min (half_pos hδ) (by linarith)
  have hε_δ : ε ≤ δ / 2 := min_le_left _ _; have hε_uv : ε ≤ (v - u) / 4 := min_le_right _ _
  rcases le_or_gt z₀ ((u + v) / 2) with hmid | hmid
  · refine ⟨z₀ + ε / 2, z₀ + ε, by linarith [hz.1], by linarith, by linarith, fun z hzab ↦ ?_⟩
    rw [abs_lt]; exact ⟨by linarith [hzab.1], by linarith [hzab.2]⟩
  · refine ⟨z₀ - ε, z₀ - ε / 2, by linarith, by linarith, by linarith [hz.2], fun z hzab ↦ ?_⟩
    rw [abs_lt]; exact ⟨by linarith [hzab.1], by linarith [hzab.2]⟩

private lemma exists_test_variation_of_ne_zero {L t₁ t₂ : ℝ} (hL : 0 < L) (ht : t₁ < t₂)
    {R : ℝ → ℝ → ℝ} (hR : Continuous (Function.uncurry R))
    {x₀ t₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 L) (ht₀ : t₀ ∈ Set.Icc t₁ t₂) (hne : R x₀ t₀ ≠ 0) :
    ∃ η : ℝ → ℝ → ℝ,
      ContDiff ℝ 4 (Function.uncurry η) ∧
      (∀ x ∈ Set.Icc 0 L, η x t₁ = 0 ∧ η x t₂ = 0) ∧
      (∀ t, IsClampedClamped L (fun x ↦ η x t)) ∧
      0 < ∫ s in t₁..t₂, ∫ x in (0 : ℝ)..L, R x s * η x s := by
  have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ R p.1 p.2 * R x₀ t₀) (x₀, t₀) :=
    hR.continuousAt.mul continuousAt_const
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.eventually (lt_mem_nhds (mul_self_pos.mpr hne)))
  obtain ⟨a, b, ha, hab, hb, hab_δ⟩ := exists_interior_subinterval hL hx₀ hδ
  obtain ⟨c, d, hc, hcd, hd, hcd_δ⟩ := exists_interior_subinterval ht ht₀ hδ
  let η : ℝ → ℝ → ℝ := fun x s ↦ R x₀ t₀ * smoothCutoff a b x * smoothCutoff c d s
  have hη_cd : ContDiff ℝ 4 (Function.uncurry η) := by
    have h1 : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ smoothCutoff a b p.1) :=
      ((contDiff_smoothCutoff a b).of_le (show (4 : ℕ∞ω) ≤ ∞ by simp)).comp contDiff_fst
    have h2 : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ smoothCutoff c d p.2) :=
      ((contDiff_smoothCutoff c d).of_le (show (4 : ℕ∞ω) ≤ ∞ by simp)).comp contDiff_snd
    exact (contDiff_const.mul h1).mul h2
  have hη_tbc : ∀ x ∈ Set.Icc 0 L, η x t₁ = 0 ∧ η x t₂ = 0 := fun x _ ↦ by
    simp [η, smoothCutoff_eq_zero_of_le hc.le, smoothCutoff_eq_zero_of_ge hd.le]
  have hη_xbc : ∀ s, IsClampedClamped L (fun x ↦ η x s) := fun s ↦ by
    obtain ⟨h0, hL0, hd0, hdL⟩ := isClampedClamped_smoothCutoff ha hb
    have heq : (fun x ↦ η x s) = fun x ↦ (R x₀ t₀ * smoothCutoff c d s) * smoothCutoff a b x := by
      ext x; dsimp [η]; ring
    refine ⟨by simp [η, h0], by simp [η, hL0], ?_, ?_⟩
    · rw [heq, deriv_const_mul_field, hd0, mul_zero]
    · rw [heq, deriv_const_mul_field, hdL, mul_zero]
  have hpt_nonneg : ∀ x s, 0 ≤ R x s * η x s := by
    intro x s
    have h_alg : R x s * η x s =
        (R x s * R x₀ t₀) * (smoothCutoff a b x * smoothCutoff c d s) := by dsimp [η]; ring
    rw [h_alg]
    rcases le_or_gt x a with hxa | hxa
    · simp [smoothCutoff_eq_zero_of_le hxa]
    rcases le_or_gt b x with hbx | hbx
    · simp [smoothCutoff_eq_zero_of_ge hbx]
    rcases le_or_gt s c with hsc | hsc
    · simp [smoothCutoff_eq_zero_of_le hsc]
    rcases le_or_gt d s with hds | hds
    · simp [smoothCutoff_eq_zero_of_ge hds]
    have hdist : dist (x, s) (x₀, t₀) < δ := by
      rw [Prod.dist_eq]; exact max_lt (hab_δ x ⟨hxa.le, hbx.le⟩) (hcd_δ s ⟨hsc.le, hds.le⟩)
    exact mul_nonneg (hball hdist).le
      (mul_nonneg (smoothCutoff_nonneg a b x) (smoothCutoff_nonneg c d s))
  have hx_ab : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hs_cd : (c + d) / 2 ∈ Set.Icc c d := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < R ((a + b) / 2) ((c + d) / 2) * η ((a + b) / 2) ((c + d) / 2) := by
    have hdist : dist ((a + b) / 2, (c + d) / 2) (x₀, t₀) < δ := by
      rw [Prod.dist_eq]; exact max_lt (hab_δ _ hx_ab) (hcd_δ _ hs_cd)
    have h_alg : R ((a + b) / 2) ((c + d) / 2) * η ((a + b) / 2) ((c + d) / 2) =
        (R ((a + b) / 2) ((c + d) / 2) * R x₀ t₀) *
          (smoothCutoff a b ((a + b) / 2) * smoothCutoff c d ((c + d) / 2)) := by dsimp [η]; ring
    rw [h_alg]
    exact mul_pos (hball hdist)
      (mul_pos (smoothCutoff_midpoint_pos hab) (smoothCutoff_midpoint_pos hcd))
  have hprod_cont : Continuous fun p : ℝ × ℝ ↦ R p.1 p.2 * η p.1 p.2 :=
    hR.mul hη_cd.continuous
  have hF_cont := continuous_parametric_int (F := fun x s ↦ R x s * η x s) L hprod_cont
  have hF_mid_pos : 0 < ∫ x in (0 : ℝ)..L, R x ((c + d) / 2) * η x ((c + d) / 2) := by
    have hx_cont : Continuous fun x ↦ R x ((c + d) / 2) * η x ((c + d) / 2) :=
      hprod_cont.comp (continuous_id.prodMk continuous_const)
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
        continuousOn_const hx_cont.continuousOn (fun x _ ↦ hpt_nonneg x ((c + d) / 2))
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hmid_pos⟩
  have hint_pos : 0 < ∫ s in t₁..t₂, ∫ x in (0 : ℝ)..L, R x s * η x s := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
        continuousOn_const hF_cont.continuousOn
        (fun s _ ↦ intervalIntegral.integral_nonneg hL.le fun x _ ↦ hpt_nonneg x s)
        ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, hF_mid_pos⟩
  exact ⟨η, hη_cd, hη_tbc, hη_xbc, hint_pos⟩

/-- **Fundamental Variational Equivalence (Euler--Lagrange Principle)**: for $L > 0$,
$t_1 < t_2$, and $w \in C^4(\mathbb{R}^2)$, the first variation of `condensedAction`
vanishes for all smooth variations $\eta \in C^4(\mathbb{R}^2)$ vanishing at $t_1, t_2$ and
satisfying clamped--clamped spatial boundary conditions if and only if `beamResidual`
vanishes identically on $[0, L] \times [t_1, t_2]$. -/
theorem first_variation_condensedAction_eq_zero_iff {L t₁ t₂ : ℝ} (hL : 0 < L) (ht : t₁ < t₂)
    (ρA EA EI : ℝ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 4 (Function.uncurry w)) :
    (∀ η : ℝ → ℝ → ℝ,
        ContDiff ℝ 4 (Function.uncurry η) →
        (∀ x ∈ Set.Icc 0 L, η x t₁ = 0 ∧ η x t₂ = 0) →
        (∀ t, IsClampedClamped L (fun x ↦ η x t)) →
        HasDerivAt (fun ε : ℝ ↦
          condensedAction L ρA EA EI t₁ t₂ (fun x t ↦ w x t + ε * η x t)) 0 0) ↔
      ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc t₁ t₂, beamResidual L ρA EA EI w x t = 0 := by
  constructor
  · intro hvar x₀ hx₀ t₀ ht₀
    by_contra hne
    obtain ⟨η, hη_cd, hη_tbc, hη_xbc, hint_pos⟩ := exists_test_variation_of_ne_zero hL ht
      (continuous_beamResidual L ρA EA EI hw) hx₀ ht₀ hne
    have hd1 := hvar η hη_cd hη_tbc hη_xbc
    have hd2 := hasDerivAt_condensedAction hL ht ρA EA EI hw hη_cd hη_tbc
      (Or.inl fun s _ ↦ hη_xbc s)
    linarith [hd1.unique hd2]
  · intro hpde η hη hη_tbc hη_xbc
    have hd := hasDerivAt_condensedAction hL ht ρA EA EI hw hη hη_tbc (Or.inl fun s _ ↦ hη_xbc s)
    have hzero : -∫ t in t₁..t₂, ∫ x in (0 : ℝ)..L, beamResidual L ρA EA EI w x t * η x t = 0 := by
      rw [neg_eq_zero]
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht_mem ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le ht.le] at ht_mem
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx_mem ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hL.le] at hx_mem; simp [hpde x hx_mem t ht_mem]
    rwa [hzero] at hd

/-- Total condensed mechanical energy $E(t) = T_w(w_t(\cdot, t)) + U_{\mathrm{cond}}(w(\cdot, t))$
of the vibrating beam at time $t$. -/
def beamMechanicalEnergy (L ρA EA EI : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  transverseKineticEnergy L ρA (fun x ↦ deriv (fun s ↦ w x s) t) +
    condensedStrainEnergy L EA EI (fun x ↦ w x t)
lemma beamMechanicalEnergy_def (L ρA EA EI : ℝ) (w : ℝ → ℝ → ℝ) :
    beamMechanicalEnergy L ρA EA EI w = fun t ↦
      transverseKineticEnergy L ρA (fun x ↦ deriv (fun s ↦ w x s) t) +
        condensedStrainEnergy L EA EI (fun x ↦ w x t) := by rfl
lemma beamMechanicalEnergy_apply (L ρA EA EI : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    beamMechanicalEnergy L ρA EA EI w t =
      transverseKineticEnergy L ρA (fun x ↦ deriv (fun s ↦ w x s) t) +
        condensedStrainEnergy L EA EI (fun x ↦ w x t) := by rfl

/-- Nonnegativity of the beam mechanical energy for nonnegative span, mass density, and
stiffnesses. -/
theorem beamMechanicalEnergy_nonneg {L ρA EA EI : ℝ} (hL : 0 ≤ L) (hρA : 0 ≤ ρA)
    (hEA : 0 ≤ EA) (hEI : 0 ≤ EI) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ beamMechanicalEnergy L ρA EA EI w t :=
  add_nonneg (transverseKineticEnergy_nonneg hL hρA _) (condensedStrainEnergy_nonneg hL hEA hEI _)

private lemma deriv_const_mul_sq {f : ℝ → ℝ} {t f' : ℝ} (c : ℝ) (hf : HasDerivAt f f' t) :
    deriv (fun s ↦ c * (f s) ^ 2) t = 2 * (c * f t * f') := by
  have hd : HasDerivAt (fun s ↦ c * (f s * f s)) (2 * (c * f t * f')) t :=
    ((hf.mul hf).const_mul c).congr_deriv (by ring)
  simpa only [sq] using hd.deriv

private lemma hasDerivAt_beamMechanicalEnergy_aux {L : ℝ} (hL : 0 < L) (ρA EA EI : ℝ)
    {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 4 (Function.uncurry w))
    (hpde : ∀ x ∈ Set.Icc 0 L, ∀ t, beamResidual L ρA EA EI w x t = 0) (t : ℝ)
    (hbc : IsClampedClamped L (fun x ↦ deriv (fun s ↦ w x s) t) ∨
      (IsSimplySupported L (fun x ↦ w x t) ∧
        deriv (fun s ↦ w 0 s) t = 0 ∧ deriv (fun s ↦ w L s) t = 0)) :
    HasDerivAt (beamMechanicalEnergy L ρA EA EI w) 0 t := by
  have hw_t := contDiff_deriv_snd (n := 3) (by simpa using hw)
  have hw_x := contDiff_deriv_fst (n := 3) (by simpa using hw)
  have hw_xx := contDiff_iteratedDeriv_fst 2 2 hw
  have hkin_sub : ContDiff ℝ 1 (Function.uncurry fun s x ↦ ρA * (deriv (fun r ↦ w x r) s) ^ 2) :=
    contDiff_const.mul
      (((hw_t.of_le (show (1 : ℕ∞ω) ≤ 3 by decide)).comp (contDiff_snd.prodMk contDiff_fst)).pow 2)
  have hd_kin' : HasDerivAt
      (fun s ↦ transverseKineticEnergy L ρA (fun x ↦ deriv (fun r ↦ w x r) s))
      (∫ x in (0 : ℝ)..L, ρA * iteratedDeriv 2 (fun r ↦ w x r) t * deriv (fun r ↦ w x r) t) t := by
    simp only [transverseKineticEnergy_def]
    refine ((hasDerivAt_intervalIntegral_contDiff hkin_sub 0 L t).const_mul (1 / 2)).congr_deriv ?_
    have hpt (x : ℝ) : deriv (fun s ↦ ρA * (deriv (fun r ↦ w x r) s) ^ 2) t =
        2 * (ρA * iteratedDeriv 2 (fun r ↦ w x r) t * deriv (fun r ↦ w x r) t) := by
      rw [deriv_const_mul_sq ρA (hasDerivAt_deriv_to_two (contDiff_slice_snd hw x) (by decide) t)]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
  have hax_sub : ContDiff ℝ 1 (Function.uncurry fun s x ↦ (deriv (fun y ↦ w y s) x) ^ 2) :=
    (((hw_x.of_le (show (1 : ℕ∞ω) ≤ 3 by decide)).comp (contDiff_snd.prodMk contDiff_fst)).pow 2)
  have hd_ax' : HasDerivAt
      (fun s ↦ (EA / (8 * L)) * (∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y s) x) ^ 2) ^ 2)
      (∫ x in (0 : ℝ)..L, axialTension L EA (fun y ↦ w y t) *
        deriv (fun y ↦ w y t) x * deriv (fun y ↦ deriv (fun r ↦ w y r) t) x) t := by
    have hd_in : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y s) x) ^ 2)
        (2 * ∫ x in (0 : ℝ)..L,
          deriv (fun y ↦ w y t) x * deriv (fun y ↦ deriv (fun r ↦ w y r) t) x) t := by
      refine (hasDerivAt_intervalIntegral_contDiff hax_sub 0 L t).congr_deriv ?_
      have hpt (x : ℝ) : deriv (fun s ↦ (deriv (fun y ↦ w y s) x) ^ 2) t =
          2 * (deriv (fun y ↦ w y t) x * deriv (fun y ↦ deriv (fun r ↦ w y r) t) x) := by
        have hd1 := (((contDiff_slice_snd hw_x x).of_le
          (show (1 : ℕ∞ω) ≤ 3 by decide)).differentiable (by simp) t).hasDerivAt
        simpa only [one_mul, deriv_deriv_fst_snd_comm hw x t] using deriv_const_mul_sq 1 hd1
      simp_rw [hpt, intervalIntegral.integral_const_mul]
    refine ((hd_in.pow 2).const_mul (EA / (8 * L))).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, axialTension_def]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  have hbd_sub : ContDiff ℝ 1
      (Function.uncurry fun s x ↦ EI * (iteratedDeriv 2 (fun y ↦ w y s) x) ^ 2) :=
    contDiff_const.mul
      (((hw_xx.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).comp (contDiff_snd.prodMk contDiff_fst)).pow 2)
  have hd_bd' : HasDerivAt
      (fun s ↦ (1 / 2) * ∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 (fun y ↦ w y s) x) ^ 2)
      (∫ x in (0 : ℝ)..L, EI * iteratedDeriv 2 (fun y ↦ w y t) x *
        iteratedDeriv 2 (fun y ↦ deriv (fun r ↦ w y r) t) x) t := by
    refine ((hasDerivAt_intervalIntegral_contDiff hbd_sub 0 L t).const_mul (1 / 2)).congr_deriv ?_
    have hpt (x : ℝ) : deriv (fun s ↦ EI * (iteratedDeriv 2 (fun y ↦ w y s) x) ^ 2) t =
        2 * (EI * iteratedDeriv 2 (fun y ↦ w y t) x *
          iteratedDeriv 2 (fun y ↦ deriv (fun r ↦ w y r) t) x) := by
      have hd1 := (((contDiff_slice_snd hw_xx x).of_le
        (show (1 : ℕ∞ω) ≤ 2 by decide)).differentiable (by simp) t).hasDerivAt
      rw [deriv_const_mul_sq EI hd1, deriv_iteratedDeriv_two_comm hw x t]
    simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
  rw [beamMechanicalEnergy_def]; refine (hd_kin'.add (hd_ax'.add hd_bd')).congr_deriv ?_
  have hwt_cd : ContDiff ℝ 2 (fun x ↦ deriv (fun r ↦ w x r) t) :=
    (contDiff_slice_fst hw_t t).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have hi_ax : IntervalIntegrable (fun x ↦ axialTension L EA (fun y ↦ w y t) *
      deriv (fun y ↦ w y t) x * deriv (fun y ↦ deriv (fun r ↦ w y r) t) x) volume 0 L :=
    (((((contDiff_slice_fst hw t).of_le (show (1 : ℕ∞ω) ≤ 4 by decide)).continuous_deriv
      le_rfl).const_mul (axialTension L EA (fun y ↦ w y t))).mul
      ((hwt_cd.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).continuous_deriv le_rfl)).int 0 L
  have hi_bd : IntervalIntegrable (fun x ↦ EI * iteratedDeriv 2 (fun y ↦ w y t) x *
      iteratedDeriv 2 (fun y ↦ deriv (fun r ↦ w y r) t) x) volume 0 L :=
    ((((contDiff_slice_fst hw t).continuous_iteratedDeriv 2 (by norm_num)).const_mul EI).mul
      (hwt_cd.continuous_iteratedDeriv 2 le_rfl)).int 0 L
  have hi_kin : IntervalIntegrable
      (fun x ↦ ρA * iteratedDeriv 2 (fun r ↦ w x r) t * deriv (fun r ↦ w x r) t) volume 0 L :=
    (((contDiff_slice_fst (contDiff_iteratedDeriv_snd 2 2 hw) t).continuous.const_mul ρA).mul
      hwt_cd.continuous).int 0 L
  have hi_op : IntervalIntegrable (fun x ↦ (EI * iteratedDeriv 4 (fun y ↦ w y t) x -
      axialTension L EA (fun y ↦ w y t) * iteratedDeriv 2 (fun y ↦ w y t) x) *
      deriv (fun r ↦ w x r) t) volume 0 L :=
    (((((contDiff_slice_fst hw t).continuous_iteratedDeriv 4 le_rfl).const_mul EI).sub
      (((contDiff_slice_fst hw t).continuous_iteratedDeriv 2 (by norm_num)).const_mul
        (axialTension L EA (fun y ↦ w y t)))).mul hwt_cd.continuous).int 0 L
  rw [← intervalIntegral.integral_add hi_ax hi_bd,
    intervalIntegral.integral_congr (fun x _ ↦ add_comm _ _),
    spatial_weak_form_eq_integral_mul L EA EI (contDiff_slice_fst hw t) hwt_cd hbc,
    ← intervalIntegral.integral_add hi_kin hi_op]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans
    intervalIntegral.integral_zero
  rw [Set.uIcc_of_le hL.le] at hx
  have hp := hpde x hx t; rw [beamResidual_def] at hp
  linarith [congrArg (· * deriv (fun r ↦ w x r) t) hp]

/-- **Autonomous Mechanical Energy Conservation (Clamped--Clamped)**: every smooth clamped--clamped
solution of the nonlinear Euler--Bernoulli equation has zero instantaneous rate of change of
`beamMechanicalEnergy`. -/
theorem hasDerivAt_beamMechanicalEnergy_of_isClampedClamped {L : ℝ} (hL : 0 < L)
    (ρA EA EI : ℝ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 4 (Function.uncurry w))
    (hpde : ∀ x ∈ Set.Icc 0 L, ∀ t, beamResidual L ρA EA EI w x t = 0)
    (hbc : ∀ t, IsClampedClamped L (fun x ↦ w x t)) (t : ℝ) :
    HasDerivAt (beamMechanicalEnergy L ρA EA EI w) 0 t := by
  refine hasDerivAt_beamMechanicalEnergy_aux hL ρA EA EI hw hpde t (Or.inl ?_)
  have h0 : (fun s ↦ w 0 s) = 0 := funext fun s ↦ (hbc s).1
  have hL0 : (fun s ↦ w L s) = 0 := funext fun s ↦ (hbc s).2.1
  have hd0 : (fun s ↦ deriv (fun x ↦ w x s) 0) = 0 := funext fun s ↦ (hbc s).2.2.1
  have hdL : (fun s ↦ deriv (fun x ↦ w x s) L) = 0 := funext fun s ↦ (hbc s).2.2.2
  refine ⟨by simp [h0], by simp [hL0], ?_, ?_⟩
  · rw [← deriv_deriv_fst_snd_comm hw 0 t, hd0]; simp
  · rw [← deriv_deriv_fst_snd_comm hw L t, hdL]; simp

/-- **Autonomous Mechanical Energy Conservation (Simply Supported)**: every smooth simply supported
solution of the nonlinear Euler--Bernoulli equation has zero instantaneous rate of change of
`beamMechanicalEnergy`. -/
theorem hasDerivAt_beamMechanicalEnergy_of_isSimplySupported {L : ℝ} (hL : 0 < L)
    (ρA EA EI : ℝ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 4 (Function.uncurry w))
    (hpde : ∀ x ∈ Set.Icc 0 L, ∀ t, beamResidual L ρA EA EI w x t = 0)
    (hbc : ∀ t, IsSimplySupported L (fun x ↦ w x t)) (t : ℝ) :
    HasDerivAt (beamMechanicalEnergy L ρA EA EI w) 0 t := by
  refine hasDerivAt_beamMechanicalEnergy_aux hL ρA EA EI hw hpde t (Or.inr ⟨hbc t, ?_, ?_⟩)
  · simp [show (fun s ↦ w 0 s) = 0 from funext fun s ↦ (hbc s).1]
  · simp [show (fun s ↦ w L s) = 0 from funext fun s ↦ (hbc s).2.1]

/-- Constancy in time of `beamMechanicalEnergy` for smooth clamped--clamped solutions
of the governing equation. -/
theorem beamMechanicalEnergy_eq_of_isClampedClamped {L : ℝ} (hL : 0 < L)
    (ρA EA EI : ℝ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 4 (Function.uncurry w))
    (hpde : ∀ x ∈ Set.Icc 0 L, ∀ t, beamResidual L ρA EA EI w x t = 0)
    (hbc : ∀ t, IsClampedClamped L (fun x ↦ w x t)) (t₁ t₂ : ℝ) :
    beamMechanicalEnergy L ρA EA EI w t₁ = beamMechanicalEnergy L ρA EA EI w t₂ := by
  have hd := hasDerivAt_beamMechanicalEnergy_of_isClampedClamped hL ρA EA EI hw hpde hbc
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

/-- Constancy in time of `beamMechanicalEnergy` for smooth simply supported solutions
of the governing equation. -/
theorem beamMechanicalEnergy_eq_of_isSimplySupported {L : ℝ} (hL : 0 < L)
    (ρA EA EI : ℝ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 4 (Function.uncurry w))
    (hpde : ∀ x ∈ Set.Icc 0 L, ∀ t, beamResidual L ρA EA EI w x t = 0)
    (hbc : ∀ t, IsSimplySupported L (fun x ↦ w x t)) (t₁ t₂ : ℝ) :
    beamMechanicalEnergy L ρA EA EI w t₁ = beamMechanicalEnergy L ρA EA EI w t₂ := by
  have hd := hasDerivAt_beamMechanicalEnergy_of_isSimplySupported hL ρA EA EI hw hpde hbc
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

/-! ### Non-dimensionalization and scaling equivalences -/

/-- Dimensionless geometric nonlinearity parameter $\alpha = \frac{EA\,h^2}{2\,EI}$. -/
def nonlinearityAlpha (EA EI h : ℝ) : ℝ := EA * h ^ 2 / (2 * EI)
lemma nonlinearityAlpha_def (EA EI h : ℝ) :
    nonlinearityAlpha EA EI h = EA * h ^ 2 / (2 * EI) := by rfl

/-- For a homogeneous rectangular cross-section of modulus $E$, width $b$, and thickness $h$
($A = b h$ and $I = b h^3 / 12$), the dimensionless nonlinearity parameter equals $6$. -/
theorem nonlinearityAlpha_homogeneous_rect {E b h : ℝ} (hE : E ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) :
    nonlinearityAlpha (E * (b * h)) (E * (b * h ^ 3 / 12)) h = 6 := by
  rw [nonlinearityAlpha_def]; field_simp [hE, hb, hh]; ring

/-- Pointwise residual of the dimensionless nonlinear Euler--Bernoulli equation
$\bar{w}_{\tau\tau} + \bar{w}_{\bar{x}\bar{x}\bar{x}\bar{x}}
- \alpha\left(\int_0^1 (\bar{w}_{\bar{x}})^2\,d\bar{x}\right)\bar{w}_{\bar{x}\bar{x}}$. -/
def dimlessBeamResidual (α : ℝ) (wBar : ℝ → ℝ → ℝ) (xBar τ : ℝ) : ℝ :=
  iteratedDeriv 2 (fun s ↦ wBar xBar s) τ + iteratedDeriv 4 (fun y ↦ wBar y τ) xBar -
    α * (∫ s in (0 : ℝ)..1, (deriv (fun y ↦ wBar y τ) s) ^ 2) *
      iteratedDeriv 2 (fun y ↦ wBar y τ) xBar
lemma dimlessBeamResidual_def (α : ℝ) (wBar : ℝ → ℝ → ℝ) (xBar τ : ℝ) :
    dimlessBeamResidual α wBar xBar τ =
      iteratedDeriv 2 (fun s ↦ wBar xBar s) τ + iteratedDeriv 4 (fun y ↦ wBar y τ) xBar -
        α * (∫ s in (0 : ℝ)..1, (deriv (fun y ↦ wBar y τ) s) ^ 2) *
          iteratedDeriv 2 (fun y ↦ wBar y τ) xBar := by rfl
@[simp, grind =] lemma dimlessBeamResidual_zero (α : ℝ) (xBar τ : ℝ) :
    dimlessBeamResidual α 0 xBar τ = 0 := by simp [dimlessBeamResidual_def]

/-- Physical transverse displacement $w(x, t) = h\,\bar{w}(x/L, t\sqrt{EI/(\rho A\,L^4)})$
reconstructed from a dimensionless transverse deflection $\bar{w}(\bar{x}, \tau)$. -/
def fromDimlessDisp (L h EI ρA : ℝ) (wBar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  h * wBar (x / L) (t * Real.sqrt (EI / (ρA * L ^ 4)))
lemma fromDimlessDisp_def (L h EI ρA : ℝ) (wBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    fromDimlessDisp L h EI ρA wBar x t =
      h * wBar (x / L) (t * Real.sqrt (EI / (ρA * L ^ 4))) := by rfl
@[simp, grind =] lemma fromDimlessDisp_zero (L h EI ρA : ℝ) (x t : ℝ) :
    fromDimlessDisp L h EI ρA 0 x t = 0 := by simp [fromDimlessDisp_def]

/-- Smoothness preservation under `fromDimlessDisp`. -/
theorem contDiff_fromDimlessDisp (L h EI ρA : ℝ) {n : ℕ∞ω} {wBar : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ n (Function.uncurry wBar)) :
    ContDiff ℝ n (Function.uncurry (fromDimlessDisp L h EI ρA wBar)) :=
  contDiff_const.mul
    (hw.comp ((contDiff_fst.div_const L).prodMk (contDiff_snd.mul contDiff_const)))

private lemma iteratedDeriv_comp_mul_left_real :
    ∀ (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ),
      iteratedDeriv n (fun z ↦ f (c * z)) x = c ^ n * iteratedDeriv n f (c * x)
  | 0, _, _, _ => by simp
  | n + 1, c, f, x => by
    have hfun : iteratedDeriv n (fun z ↦ f (c * z)) = fun z ↦ c ^ n * iteratedDeriv n f (c * z) :=
      funext (iteratedDeriv_comp_mul_left_real n c f)
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
      iteratedDeriv_succ, pow_succ]
    ring

private lemma iteratedDeriv_fromDimless_x (n : ℕ) (L h EI ρA : ℝ)
    (wBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv n (fun y ↦ fromDimlessDisp L h EI ρA wBar y t) x =
      h * (L⁻¹) ^ n *
        iteratedDeriv n (fun y ↦ wBar y (t * Real.sqrt (EI / (ρA * L ^ 4)))) (x / L) := by
  have heq : (fun y ↦ fromDimlessDisp L h EI ρA wBar y t) =
      fun y ↦ h * wBar (L⁻¹ * y) (t * Real.sqrt (EI / (ρA * L ^ 4))) := by
    ext y; simp [fromDimlessDisp_def, div_eq_mul_inv, mul_comm]
  rw [heq, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_mul_left_real n L⁻¹
      (fun y ↦ wBar y (t * Real.sqrt (EI / (ρA * L ^ 4)))) x]
  simp only [div_eq_mul_inv, mul_comm x L⁻¹]; ring

/-- **Exact Non-Dimensional Residual Scaling Identity**: for $L > 0$, $EI > 0$, and $\rho A > 0$,
evaluating `beamResidual` on `fromDimlessDisp` factors out $(EI\,h / L^4)$
times `dimlessBeamResidual` at $\alpha = \text{nonlinearityAlpha } EA\ EI\ h$. -/
theorem beamResidual_fromDimlessDisp {L EI ρA : ℝ} (hL : 0 < L) (hEI : 0 < EI) (hρA : 0 < ρA)
    (EA h : ℝ) (wBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    beamResidual L ρA EA EI (fromDimlessDisp L h EI ρA wBar) x t =
      (EI * h / L ^ 4) * dimlessBeamResidual (nonlinearityAlpha EA EI h) wBar
        (x / L) (t * Real.sqrt (EI / (ρA * L ^ 4))) := by
  set xBar : ℝ := x / L
  set ω₀ : ℝ := Real.sqrt (EI / (ρA * L ^ 4))
  set τ : ℝ := t * ω₀
  have hω_sq : ω₀ ^ 2 = EI / (ρA * L ^ 4) := Real.sq_sqrt (by positivity)
  have ht_iter : iteratedDeriv 2 (fun s ↦ fromDimlessDisp L h EI ρA wBar x s) t =
      h * ω₀ ^ 2 * iteratedDeriv 2 (fun s ↦ wBar xBar s) τ := by
    have heq : (fun s ↦ fromDimlessDisp L h EI ρA wBar x s) = fun s ↦ h * wBar xBar (ω₀ * s) := by
      ext s; simp [fromDimlessDisp_def, xBar, ω₀, mul_comm]
    rw [heq, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_mul_left_real 2 ω₀ (fun s ↦ wBar xBar s) t]
    simp only [τ, mul_comm t ω₀]; ring
  have hx1_sq (y : ℝ) : (deriv (fun z ↦ fromDimlessDisp L h EI ρA wBar z t) y) ^ 2 =
      (h / L) ^ 2 * (deriv (fun z ↦ wBar z τ) (y / L)) ^ 2 := by
    have h1 := iteratedDeriv_fromDimless_x 1 L h EI ρA wBar y t
    simp only [iteratedDeriv_one, pow_one] at h1
    rw [h1]; ring
  have htens : axialTension L EA (fun y ↦ fromDimlessDisp L h EI ρA wBar y t) =
      (EA * h ^ 2 / (2 * L ^ 2)) * ∫ s in (0 : ℝ)..1, (deriv (fun z ↦ wBar z τ) s) ^ 2 := by
    rw [axialTension_def]
    simp_rw [hx1_sq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (f := fun s ↦ (deriv (fun z ↦ wBar z τ) s) ^ 2) hL.ne',
      zero_div, div_self hL.ne', smul_eq_mul]
    have hne : L ≠ 0 := hL.ne'; field_simp [hne]
  rw [beamResidual_def, dimlessBeamResidual_def, nonlinearityAlpha_def, ht_iter, hω_sq,
    iteratedDeriv_fromDimless_x 4 L h EI ρA wBar x t,
    iteratedDeriv_fromDimless_x 2 L h EI ρA wBar x t, htens]
  dsimp only [xBar, τ, ω₀]
  have hL_ne : L ≠ 0 := hL.ne'; have hEI_ne : EI ≠ 0 := hEI.ne'; have hρ_ne : ρA ≠ 0 := hρA.ne'
  field_simp [hL_ne, hEI_ne, hρ_ne]

/-- Pointwise equivalence between vanishing of `beamResidual` and vanishing of
`dimlessBeamResidual` for $L > 0$, $h > 0$, $EI > 0$, and $\rho A > 0$. -/
theorem beamResidual_fromDimlessDisp_eq_zero_iff {L h EI ρA : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hEI : 0 < EI) (hρA : 0 < ρA) (EA : ℝ)
    (wBar : ℝ → ℝ → ℝ) (x t : ℝ) :
    beamResidual L ρA EA EI (fromDimlessDisp L h EI ρA wBar) x t = 0 ↔
      dimlessBeamResidual (nonlinearityAlpha EA EI h) wBar
        (x / L) (t * Real.sqrt (EI / (ρA * L ^ 4))) = 0 := by
  rw [beamResidual_fromDimlessDisp hL hEI hρA EA h wBar x t]
  exact mul_eq_zero_iff_left (by positivity)

/-- Spatial interval equivalence at fixed time $t$: `beamResidual` vanishes across
$x \in [0, L]$ if and only if `dimlessBeamResidual` vanishes across
$\bar{x} \in [0, 1]$ at $\tau = t\sqrt{EI / (\rho A\,L^4)}$. -/
theorem forall_Icc_beamResidual_fromDimlessDisp_eq_zero_iff {L h EI ρA : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hEI : 0 < EI) (hρA : 0 < ρA) (EA : ℝ)
    (wBar : ℝ → ℝ → ℝ) (t : ℝ) :
    (∀ x ∈ Set.Icc 0 L, beamResidual L ρA EA EI (fromDimlessDisp L h EI ρA wBar) x t = 0) ↔
      ∀ xBar ∈ Set.Icc 0 1, dimlessBeamResidual (nonlinearityAlpha EA EI h) wBar
        xBar (t * Real.sqrt (EI / (ρA * L ^ 4))) = 0 := by
  refine ⟨fun hp xBar hxBar ↦ ?_, fun hd x hx ↦ ?_⟩
  · have hx : xBar * L ∈ Set.Icc 0 L :=
      ⟨mul_nonneg hxBar.1 hL.le, by simpa using mul_le_mul_of_nonneg_right hxBar.2 hL.le⟩
    have h0 := (beamResidual_fromDimlessDisp_eq_zero_iff hL hh hEI hρA EA wBar (xBar * L) t).mp
      (hp (xBar * L) hx)
    rwa [mul_div_cancel_right₀ xBar hL.ne'] at h0
  · rw [beamResidual_fromDimlessDisp_eq_zero_iff hL hh hEI hρA EA wBar x t]
    exact hd (x / L) ⟨div_nonneg hx.1 hL.le, (div_le_one hL).mpr hx.2⟩

/-- Global space-time PDE equivalence: `fromDimlessDisp` satisfies the dimensional
governing PDE on $[0, L] \times \mathbb{R}$ if and only if $\bar{w}$ satisfies the dimensionless
governing PDE on $[0, 1] \times \mathbb{R}$. -/
theorem forall_beamResidual_fromDimlessDisp_eq_zero_iff {L h EI ρA : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hEI : 0 < EI) (hρA : 0 < ρA) (EA : ℝ) (wBar : ℝ → ℝ → ℝ) :
    (∀ x ∈ Set.Icc 0 L, ∀ t : ℝ,
        beamResidual L ρA EA EI (fromDimlessDisp L h EI ρA wBar) x t = 0) ↔
      ∀ xBar ∈ Set.Icc 0 1, ∀ τ : ℝ,
        dimlessBeamResidual (nonlinearityAlpha EA EI h) wBar xBar τ = 0 := by
  set ω₀ : ℝ := Real.sqrt (EI / (ρA * L ^ 4))
  have hω₀ : ω₀ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨fun hp xBar hxBar τ ↦ ?_, fun hd x hx t ↦ ?_⟩
  · simpa only [ω₀, div_mul_cancel₀ τ hω₀] using
      (forall_Icc_beamResidual_fromDimlessDisp_eq_zero_iff hL hh hEI hρA EA wBar (τ / ω₀)).mp
        (fun x hx ↦ hp x hx (τ / ω₀)) xBar hxBar
  · exact (forall_Icc_beamResidual_fromDimlessDisp_eq_zero_iff hL hh hEI hρA EA wBar t).mpr
      (fun xBar hxBar ↦ hd xBar hxBar (t * ω₀)) x hx

/-- Equivalence of clamped--clamped boundary conditions on $[0, L]$ for
`fromDimlessDisp` and clamped--clamped boundary conditions on $[0, 1]$ for
$\bar{w}$. -/
theorem isClampedClamped_fromDimlessDisp_iff {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (EI ρA : ℝ) (wBar : ℝ → ℝ → ℝ) (t : ℝ) :
    IsClampedClamped L (fun x ↦ fromDimlessDisp L h EI ρA wBar x t) ↔
      IsClampedClamped 1 (fun xBar ↦ wBar xBar (t * Real.sqrt (EI / (ρA * L ^ 4)))) := by
  let φ : ℝ → ℝ := fun xBar ↦ wBar xBar (t * Real.sqrt (EI / (ρA * L ^ 4)))
  have hderiv (x : ℝ) :
      deriv (fun z ↦ fromDimlessDisp L h EI ρA wBar z t) x = (h / L) * deriv φ (x / L) := by
    have h1 := iteratedDeriv_fromDimless_x 1 L h EI ρA wBar x t
    simp only [iteratedDeriv_one, pow_one] at h1; dsimp [φ]; rw [h1]; ring
  have hval (x : ℝ) : fromDimlessDisp L h EI ρA wBar x t = h * φ (x / L) := rfl
  rw [isClampedClamped_iff, isClampedClamped_iff, hval 0, hval L, hderiv 0, hderiv L,
    zero_div, div_self hL.ne']
  change (h * φ 0 = 0 ∧ h * φ 1 = 0 ∧ (h / L) * deriv φ 0 = 0 ∧ (h / L) * deriv φ 1 = 0) ↔
    (φ 0 = 0 ∧ φ 1 = 0 ∧ deriv φ 0 = 0 ∧ deriv φ 1 = 0)
  simp [mul_eq_zero_iff_left hh.ne', mul_eq_zero_iff_left (div_ne_zero hh.ne' hL.ne')]

/-- Equivalence of simply supported boundary conditions on $[0, L]$ for
`fromDimlessDisp` and simply supported boundary conditions on $[0, 1]$ for
$\bar{w}$. -/
theorem isSimplySupported_fromDimlessDisp_iff {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (EI ρA : ℝ) (wBar : ℝ → ℝ → ℝ) (t : ℝ) :
    IsSimplySupported L (fun x ↦ fromDimlessDisp L h EI ρA wBar x t) ↔
      IsSimplySupported 1 (fun xBar ↦ wBar xBar (t * Real.sqrt (EI / (ρA * L ^ 4)))) := by
  let φ : ℝ → ℝ := fun xBar ↦ wBar xBar (t * Real.sqrt (EI / (ρA * L ^ 4)))
  have hiter2 (x : ℝ) : iteratedDeriv 2 (fun z ↦ fromDimlessDisp L h EI ρA wBar z t) x =
      (h / L ^ 2) * iteratedDeriv 2 φ (x / L) := by
    dsimp [φ]; rw [iteratedDeriv_fromDimless_x 2 L h EI ρA wBar x t]; ring
  have hval (x : ℝ) : fromDimlessDisp L h EI ρA wBar x t = h * φ (x / L) := rfl
  rw [isSimplySupported_iff, isSimplySupported_iff, hval 0, hval L, hiter2 0, hiter2 L,
    zero_div, div_self hL.ne']
  change (h * φ 0 = 0 ∧ h * φ 1 = 0 ∧
      (h / L ^ 2) * iteratedDeriv 2 φ 0 = 0 ∧ (h / L ^ 2) * iteratedDeriv 2 φ 1 = 0) ↔
    (φ 0 = 0 ∧ φ 1 = 0 ∧ iteratedDeriv 2 φ 0 = 0 ∧ iteratedDeriv 2 φ 1 = 0)
  simp [mul_eq_zero_iff_left hh.ne',
    mul_eq_zero_iff_left (div_ne_zero hh.ne' (pow_ne_zero 2 hL.ne'))]

end Papers.arxiv_2509_11946
