module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "Kinetic Theory and the
   Mechanics of Isothermal Gas Spheres: Derivation of the Classical Emden--Chandrasekhar
   Equation via the Vlasov--Poisson Formalism", arXiv:2511.08814 (v1),
   https://arxiv.org/abs/2511.08814v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2511_08814.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform-Density Stars, Polytropic Thermodynamics, and Relativistic Isothermal Spheres

Formalizes Section 5 (Theorem 5.3, Lemma 5.4, Lemma 5.5) and Section 6 (relativistic Jüttner
isothermal spheres, Tolman relation, angular and radial reductions of the Einstein--Vlasov
energy--momentum moments, enclosed-mass ODE, and Newtonian weak-field limit of the TOV equation)
of `arXiv:2511.08814v1` (`ISOTHERMALFINAL.tex:1534-1739`), using only standard Lean axioms.
-/

open MeasureTheory Real Set Filter Topology

namespace Papers.arxiv_2511_08814

public section

/-! ### Theorem 5.3: Uniform-Density Stars and Isothermality -/

/-- Enclosed mass within radius `r` for a spherically symmetric density profile `ρ`,
`M(r) = 4 π ∫_0^r ρ(s) s^2 ds`. -/
noncomputable def enclosedMass (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2

theorem enclosedMass_def (ρ : ℝ → ℝ) :
    enclosedMass ρ = fun r ↦ 4 * Real.pi * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2 := by rfl

@[simp]
theorem enclosedMass_apply (ρ : ℝ → ℝ) (r : ℝ) :
    enclosedMass ρ r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2 := by rfl

/-- Enclosed mass of a uniform-density sphere: `M(r) = (4 π / 3) ρ₀ r^3`. -/
theorem enclosedMass_const (ρ₀ r : ℝ) :
    enclosedMass (fun _ ↦ ρ₀) r = (4 * Real.pi / 3) * ρ₀ * r ^ 3 := by
  simp only [enclosedMass_apply, intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- Differential enclosed-mass relation `dM/dr = 4 π r^2 ρ(r)` for a continuous density profile. -/
theorem hasDerivAt_enclosedMass {ρ : ℝ → ℝ} (hρ : Continuous ρ) (r : ℝ) :
    HasDerivAt (enclosedMass ρ) (4 * Real.pi * r ^ 2 * ρ r) r := by
  rw [enclosedMass_def]
  have hcont : Continuous (fun s : ℝ ↦ ρ s * s ^ 2) := hρ.mul (continuous_pow 2)
  have hint : IntervalIntegrable (fun s : ℝ ↦ ρ s * s ^ 2) volume 0 r :=
    hcont.intervalIntegrable 0 r
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ ρ s * s ^ 2) (nhds r) volume :=
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter
  have hftc := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
  have hmul := hftc.const_mul (4 * Real.pi)
  have hmul_eq : 4 * Real.pi * (ρ r * r ^ 2) = 4 * Real.pi * r ^ 2 * ρ r := by ring
  rwa [hmul_eq] at hmul

/-- Right-hand side of the Newtonian hydrostatic equilibrium equation
`dP/dr = -ρ(r) G M(r) / r^2`. -/
noncomputable def newtonianHydrostaticRHS (G : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -ρ r * (G * enclosedMass ρ r / r ^ 2)

theorem newtonianHydrostaticRHS_def (G : ℝ) (ρ : ℝ → ℝ) :
    newtonianHydrostaticRHS G ρ = fun r ↦ -ρ r * (G * enclosedMass ρ r / r ^ 2) := by rfl

@[simp]
theorem newtonianHydrostaticRHS_apply (G : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    newtonianHydrostaticRHS G ρ r = -ρ r * (G * enclosedMass ρ r / r ^ 2) := by rfl

/-- Right-hand side of the relativistic Tolman--Oppenheimer--Volkoff (TOV) equation. -/
noncomputable def tovRHS (G c : ℝ) (ρ P : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(G * (ρ r + P r / c ^ 2) * (enclosedMass ρ r + 4 * Real.pi * r ^ 3 * P r / c ^ 2)) /
    (r ^ 2 * (1 - 2 * G * enclosedMass ρ r / (c ^ 2 * r)))

theorem tovRHS_def (G c : ℝ) (ρ P : ℝ → ℝ) :
    tovRHS G c ρ P = fun r ↦
      -(G * (ρ r + P r / c ^ 2) * (enclosedMass ρ r + 4 * Real.pi * r ^ 3 * P r / c ^ 2)) /
        (r ^ 2 * (1 - 2 * G * enclosedMass ρ r / (c ^ 2 * r))) := by rfl

@[simp]
theorem tovRHS_apply (G c : ℝ) (ρ P : ℝ → ℝ) (r : ℝ) :
    tovRHS G c ρ P r =
      -(G * (ρ r + P r / c ^ 2) * (enclosedMass ρ r + 4 * Real.pi * r ^ 3 * P r / c ^ 2)) /
        (r ^ 2 * (1 - 2 * G * enclosedMass ρ r / (c ^ 2 * r))) := by rfl

/-- Newtonian uniform-density star impossibility for any constant pressure profile. -/
theorem uniformDensity_newtonian_const_pressure_impossible {G ρ₀ P₀ r : ℝ}
    (hG : 0 < G) (hρ₀ : 0 < ρ₀) (hr : 0 < r) :
    ¬ HasDerivAt (fun _ : ℝ ↦ P₀) (newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r) r := by
  intro hderiv
  have hzero : newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r = 0 :=
    hderiv.unique (hasDerivAt_const r P₀)
  simp only [newtonianHydrostaticRHS_apply, enclosedMass_const] at hzero
  have hr0 : r ≠ 0 := hr.ne'
  have hneg : -ρ₀ * (G * (4 * Real.pi / 3 * ρ₀ * r ^ 3) / r ^ 2) < 0 := by
    have hval : -ρ₀ * (G * (4 * Real.pi / 3 * ρ₀ * r ^ 3) / r ^ 2) =
        -(4 * Real.pi / 3 * G * ρ₀ ^ 2 * r) := by
      field_simp [hr0]
    rw [hval]
    have hpos : 0 < 4 * Real.pi / 3 * G * ρ₀ ^ 2 * r := by positivity
    linarith
  linarith

/-- Newtonian uniform-density isothermal star impossibility (ideal-gas law `P = (k_B T / m) ρ`). -/
theorem uniformDensity_newtonian_isothermal_impossible {G ρ₀ kB T m r : ℝ}
    (hG : 0 < G) (hρ₀ : 0 < ρ₀) (hr : 0 < r) :
    ¬ HasDerivAt (fun _ : ℝ ↦ (kB * T / m) * ρ₀)
      (newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r) r :=
  uniformDensity_newtonian_const_pressure_impossible hG hρ₀ hr

/-- Parabolic pressure profile `P(r) = P_c - (2 π G / 3) ρ₀^2 r^2` of a uniform-density Newtonian
star. -/
noncomputable def newtonianUniformPressure (G ρ₀ P_c r : ℝ) : ℝ :=
  P_c - (2 * Real.pi * G / 3) * ρ₀ ^ 2 * r ^ 2

theorem newtonianUniformPressure_def (G ρ₀ P_c : ℝ) :
    newtonianUniformPressure G ρ₀ P_c = fun r ↦ P_c - (2 * Real.pi * G / 3) * ρ₀ ^ 2 * r ^ 2 := by
  rfl

@[simp]
theorem newtonianUniformPressure_apply (G ρ₀ P_c r : ℝ) :
    newtonianUniformPressure G ρ₀ P_c r = P_c - (2 * Real.pi * G / 3) * ρ₀ ^ 2 * r ^ 2 := by rfl

/-- Existence of a non-isothermal uniform-density Newtonian star with radially decreasing pressure
and temperature profiles satisfying hydrostatic equilibrium. -/
theorem uniformDensity_newtonian_nonisothermal_exists {G ρ₀ P_c kB m : ℝ}
    (hG : 0 < G) (hρ₀ : 0 < ρ₀) (hkB : 0 < kB) (hm : 0 < m) :
    let P := newtonianUniformPressure G ρ₀ P_c
    let T := fun r ↦ (m / (kB * ρ₀)) * P r
    P 0 = P_c ∧
      (∀ r > 0, HasDerivAt P (newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r) r) ∧
      (∀ r > 0, deriv P r < 0) ∧
      (∀ r, P r = (kB * T r / m) * ρ₀) ∧
      (∀ r > 0, deriv T r < 0) := by
  intro P T
  have hP_deriv : ∀ r > 0, HasDerivAt P (newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r) r := by
    intro r hr
    have h1 : HasDerivAt (fun s : ℝ ↦ P_c - (2 * Real.pi * G / 3) * ρ₀ ^ 2 * s ^ 2)
        (0 - (2 * Real.pi * G / 3) * ρ₀ ^ 2 * (2 * r)) r := by
      refine (hasDerivAt_const r P_c).sub ?_
      simpa using (hasDerivAt_pow 2 r).const_mul ((2 * Real.pi * G / 3) * ρ₀ ^ 2)
    have hEq : (0 - (2 * Real.pi * G / 3) * ρ₀ ^ 2 * (2 * r)) =
        newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r := by
      simp only [newtonianHydrostaticRHS_apply, enclosedMass_const]
      have hr0 : r ≠ 0 := hr.ne'
      field_simp [hr0]
      ring
    rw [← hEq]
    simpa only [P, newtonianUniformPressure_def] using h1
  have hP_neg : ∀ r > 0, deriv P r < 0 := by
    intro r hr
    rw [(hP_deriv r hr).deriv]
    simp only [newtonianHydrostaticRHS_apply, enclosedMass_const]
    have hr0 : r ≠ 0 := hr.ne'
    have hval : -ρ₀ * (G * (4 * Real.pi / 3 * ρ₀ * r ^ 3) / r ^ 2) =
        -(4 * Real.pi / 3 * G * ρ₀ ^ 2 * r) := by
      field_simp [hr0]
    rw [hval]
    have hpos : 0 < 4 * Real.pi / 3 * G * ρ₀ ^ 2 * r := by positivity
    linarith
  refine ⟨by simp [P], hP_deriv, hP_neg, ?_, ?_⟩
  · intro r
    simp only [T]
    field_simp [hkB.ne', hm.ne', hρ₀.ne']
  · intro r hr
    have hT_deriv : HasDerivAt T ((m / (kB * ρ₀)) * newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r) r :=
      (hP_deriv r hr).const_mul (m / (kB * ρ₀))
    rw [hT_deriv.deriv]
    have hcoeff : 0 < m / (kB * ρ₀) := by positivity
    have hneg : newtonianHydrostaticRHS G (fun _ ↦ ρ₀) r < 0 := by
      rw [← (hP_deriv r hr).deriv]
      exact hP_neg r hr
    exact mul_neg_of_pos_of_neg hcoeff hneg

/-- Relativistic TOV impossibility for a uniform-density star with constant nonnegative pressure. -/
theorem uniformDensity_tov_const_pressure_impossible {G c ρ₀ P₀ r : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hP₀ : 0 ≤ P₀) (hr : 0 < r)
    (hmetric : 1 - 2 * G * enclosedMass (fun _ ↦ ρ₀) r / (c ^ 2 * r) ≠ 0) :
    ¬ HasDerivAt (fun _ : ℝ ↦ P₀) (tovRHS G c (fun _ ↦ ρ₀) (fun _ ↦ P₀) r) r := by
  intro hderiv
  have hzero : tovRHS G c (fun _ ↦ ρ₀) (fun _ ↦ P₀) r = 0 :=
    hderiv.unique (hasDerivAt_const r P₀)
  simp only [tovRHS_apply] at hzero
  have hM : 0 < enclosedMass (fun _ ↦ ρ₀) r := by
    rw [enclosedMass_const]
    positivity
  have h1 : 0 < ρ₀ + P₀ / c ^ 2 := by positivity
  have h2 : 0 < enclosedMass (fun _ ↦ ρ₀) r + 4 * Real.pi * r ^ 3 * P₀ / c ^ 2 := by positivity
  have hnum : -(G * (ρ₀ + P₀ / c ^ 2) *
      (enclosedMass (fun _ ↦ ρ₀) r + 4 * Real.pi * r ^ 3 * P₀ / c ^ 2)) ≠ 0 := by
    have hpos : 0 < G * (ρ₀ + P₀ / c ^ 2) *
        (enclosedMass (fun _ ↦ ρ₀) r + 4 * Real.pi * r ^ 3 * P₀ / c ^ 2) := by positivity
    linarith
  have hden : r ^ 2 * (1 - 2 * G * enclosedMass (fun _ ↦ ρ₀) r / (c ^ 2 * r)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr.ne') hmetric
  exact div_ne_zero hnum hden hzero

/-- Relativistic TOV impossibility for a uniform-density isothermal star. -/
theorem uniformDensity_tov_isothermal_impossible {G c ρ₀ kB T m r : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hr : 0 < r)
    (hmetric : 1 - 2 * G * enclosedMass (fun _ ↦ ρ₀) r / (c ^ 2 * r) ≠ 0) :
    ¬ HasDerivAt (fun _ : ℝ ↦ (kB * T / m) * ρ₀)
      (tovRHS G c (fun _ ↦ ρ₀) (fun _ ↦ (kB * T / m) * ρ₀) r) r :=
  uniformDensity_tov_const_pressure_impossible hG hc hρ₀ (by positivity) hr hmetric

/-- Compactness parameter `a = 8 π G ρ₀ / (3 c^2)` in the Schwarzschild interior solution. -/
noncomputable def schwarzschildInteriorParam (G c ρ₀ : ℝ) : ℝ :=
  8 * Real.pi * G * ρ₀ / (3 * c ^ 2)

theorem schwarzschildInteriorParam_def (G c ρ₀ : ℝ) :
    schwarzschildInteriorParam G c ρ₀ = 8 * Real.pi * G * ρ₀ / (3 * c ^ 2) := by rfl

/-- Exact Schwarzschild interior pressure profile for a uniform-density relativistic star of
radius `R`. -/
noncomputable def schwarzschildInteriorPressure (G c ρ₀ R r : ℝ) : ℝ :=
  let a := schwarzschildInteriorParam G c ρ₀
  ρ₀ * c ^ 2 * (Real.sqrt (1 - a * r ^ 2) - Real.sqrt (1 - a * R ^ 2)) /
    (3 * Real.sqrt (1 - a * R ^ 2) - Real.sqrt (1 - a * r ^ 2))

theorem schwarzschildInteriorPressure_def (G c ρ₀ R : ℝ) :
    schwarzschildInteriorPressure G c ρ₀ R = fun r ↦
      let a := schwarzschildInteriorParam G c ρ₀
      ρ₀ * c ^ 2 * (Real.sqrt (1 - a * r ^ 2) - Real.sqrt (1 - a * R ^ 2)) /
        (3 * Real.sqrt (1 - a * R ^ 2) - Real.sqrt (1 - a * r ^ 2)) := by rfl

@[simp]
theorem schwarzschildInteriorPressure_apply (G c ρ₀ R r : ℝ) :
    schwarzschildInteriorPressure G c ρ₀ R r =
      ρ₀ * c ^ 2 *
        (Real.sqrt (1 - schwarzschildInteriorParam G c ρ₀ * r ^ 2) -
          Real.sqrt (1 - schwarzschildInteriorParam G c ρ₀ * R ^ 2)) /
        (3 * Real.sqrt (1 - schwarzschildInteriorParam G c ρ₀ * R ^ 2) -
          Real.sqrt (1 - schwarzschildInteriorParam G c ρ₀ * r ^ 2)) := by rfl

/-- Existence of a non-isothermal uniform-density relativistic star via the exact Schwarzschild
interior solution under the Buchdahl compactness bound `8 π G ρ₀ R^2 / (3 c^2) < 8 / 9`. -/
theorem uniformDensity_tov_nonisothermal_exists {G c ρ₀ R : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hR : 0 < R)
    (hbuchdahl : 8 * Real.pi * G * ρ₀ * R ^ 2 / (3 * c ^ 2) < 8 / 9) :
    let P := schwarzschildInteriorPressure G c ρ₀ R
    P R = 0 ∧
      (∀ r ∈ Set.Ico 0 R, 0 < P r) ∧
      (∀ r ∈ Set.Ioo 0 R,
        HasDerivAt P (tovRHS G c (fun _ ↦ ρ₀) P r) r ∧ deriv P r < 0) := by
  intro P
  set a := schwarzschildInteriorParam G c ρ₀
  have ha_pos : 0 < a := by
    simp only [a, schwarzschildInteriorParam_def]
    positivity
  have haR2 : a * R ^ 2 < 8 / 9 := by
    simpa only [a, schwarzschildInteriorParam_def, div_mul_eq_mul_div] using hbuchdahl
  have h1aR2 : (1 : ℝ) / 9 < 1 - a * R ^ 2 := by linarith
  have huR_gt : (1 : ℝ) / 3 < Real.sqrt (1 - a * R ^ 2) := by
    have hthird : (1 : ℝ) / 3 = Real.sqrt ((1 : ℝ) / 9) := by
      rw [show (1 : ℝ) / 9 = ((1 : ℝ) / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hthird]
    exact Real.sqrt_lt_sqrt (by norm_num) h1aR2
  have huR_pos : 0 < Real.sqrt (1 - a * R ^ 2) := by linarith
  have hPR : P R = 0 := by
    simp only [P, schwarzschildInteriorPressure_apply, sub_self, mul_zero, zero_div]
  have hP_pos : ∀ r ∈ Set.Ico 0 R, 0 < P r := by
    rintro r ⟨hr0, hrR⟩
    have hr2_lt : r ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hrR
    have h1ar2_gt : 1 - a * R ^ 2 < 1 - a * r ^ 2 := by nlinarith
    have hu_gt_uR : Real.sqrt (1 - a * R ^ 2) < Real.sqrt (1 - a * r ^ 2) :=
      Real.sqrt_lt_sqrt (by linarith) h1ar2_gt
    have hu_le_one : Real.sqrt (1 - a * r ^ 2) ≤ 1 :=
      calc Real.sqrt (1 - a * r ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
        _ = 1 := Real.sqrt_one
    have hnum_pos : 0 < ρ₀ * c ^ 2 *
        (Real.sqrt (1 - a * r ^ 2) - Real.sqrt (1 - a * R ^ 2)) := by
      have hdiff : 0 < Real.sqrt (1 - a * r ^ 2) - Real.sqrt (1 - a * R ^ 2) := by linarith
      positivity
    have hden_pos : 0 < 3 * Real.sqrt (1 - a * R ^ 2) - Real.sqrt (1 - a * r ^ 2) := by linarith
    simpa only [P, schwarzschildInteriorPressure_apply] using div_pos hnum_pos hden_pos
  have hP_ode : ∀ r ∈ Set.Ioo 0 R,
      HasDerivAt P (tovRHS G c (fun _ ↦ ρ₀) P r) r ∧ deriv P r < 0 := by
    rintro r ⟨hr0, hrR⟩
    have hr2_lt : r ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hrR
    have h1ar2_pos : 0 < 1 - a * r ^ 2 := by nlinarith
    set u := Real.sqrt (1 - a * r ^ 2)
    set uR := Real.sqrt (1 - a * R ^ 2)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr h1ar2_pos
    have hu_sq : u ^ 2 = 1 - a * r ^ 2 := Real.sq_sqrt h1ar2_pos.le
    have hu_le_one : u ≤ 1 :=
      calc u ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
        _ = 1 := Real.sqrt_one
    have hden_pos : 0 < 3 * uR - u := by linarith
    have hden_ne : 3 * uR - u ≠ 0 := hden_pos.ne'
    have hu_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - a * s ^ 2))
        ((-a * (2 * r)) / (2 * u)) r := by
      have hinner : HasDerivAt (fun s : ℝ ↦ 1 - a * s ^ 2) (0 - a * (2 * r)) r := by
        refine (hasDerivAt_const r 1).sub ?_
        simpa using (hasDerivAt_pow 2 r).const_mul a
      have hsqrt := hinner.sqrt h1ar2_pos.ne'
      convert hsqrt using 1
      ring
    have hnum_deriv : HasDerivAt
        (fun s : ℝ ↦ ρ₀ * c ^ 2 * (Real.sqrt (1 - a * s ^ 2) - uR))
        (ρ₀ * c ^ 2 * ((-a * (2 * r)) / (2 * u))) r := by
      simpa using (hu_deriv.sub_const uR).const_mul (ρ₀ * c ^ 2)
    have hden_deriv : HasDerivAt
        (fun s : ℝ ↦ 3 * uR - Real.sqrt (1 - a * s ^ 2))
        (-((-a * (2 * r)) / (2 * u))) r := by
      simpa using hu_deriv.const_sub (3 * uR)
    have hquot : HasDerivAt
        (fun s : ℝ ↦ ρ₀ * c ^ 2 * (Real.sqrt (1 - a * s ^ 2) - uR) /
          (3 * uR - Real.sqrt (1 - a * s ^ 2)))
        ((ρ₀ * c ^ 2 * (-a * (2 * r) / (2 * u)) * (3 * uR - u) -
          ρ₀ * c ^ 2 * (u - uR) * -(-a * (2 * r) / (2 * u))) / (3 * uR - u) ^ 2) r :=
      hnum_deriv.div hden_deriv hden_ne
    have hderiv_eq :
        ((ρ₀ * c ^ 2 * (-a * (2 * r) / (2 * u)) * (3 * uR - u) -
          ρ₀ * c ^ 2 * (u - uR) * -(-a * (2 * r) / (2 * u))) / (3 * uR - u) ^ 2) =
        -(2 * ρ₀ * c ^ 2 * a * r * uR) / (u * (3 * uR - u) ^ 2) := by
      field_simp [hu_pos.ne', hden_ne]
      ring
    have htov_eq : tovRHS G c (fun _ ↦ ρ₀) P r =
        -(2 * ρ₀ * c ^ 2 * a * r * uR) / (u * (3 * uR - u) ^ 2) := by
      simp only [tovRHS_apply, enclosedMass_const, P, schwarzschildInteriorPressure_apply]
      change -(G * (ρ₀ + ρ₀ * c ^ 2 * (u - uR) / (3 * uR - u) / c ^ 2) *
          (4 * Real.pi / 3 * ρ₀ * r ^ 3 +
            4 * Real.pi * r ^ 3 * (ρ₀ * c ^ 2 * (u - uR) / (3 * uR - u)) / c ^ 2)) /
        (r ^ 2 * (1 - 2 * G * (4 * Real.pi / 3 * ρ₀ * r ^ 3) / (c ^ 2 * r))) =
        -(2 * ρ₀ * c ^ 2 * a * r * uR) / (u * (3 * uR - u) ^ 2)
      have hterm1 : ρ₀ + ρ₀ * c ^ 2 * (u - uR) / (3 * uR - u) / c ^ 2 =
          ρ₀ * (2 * uR) / (3 * uR - u) := by
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
        have hsimpl : ρ₀ * c ^ 2 * (u - uR) / (3 * uR - u) / c ^ 2 =
            ρ₀ * (u - uR) / (3 * uR - u) := by
          field_simp [hc2, hden_ne]
        rw [hsimpl, eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne]
        ring
      have hterm2 : 4 * Real.pi / 3 * ρ₀ * r ^ 3 +
          4 * Real.pi * r ^ 3 * (ρ₀ * c ^ 2 * (u - uR) / (3 * uR - u)) / c ^ 2 =
          (4 * Real.pi / 3 * ρ₀ * r ^ 3) * (2 * u) / (3 * uR - u) := by
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
        have hsimpl : 4 * Real.pi * r ^ 3 * (ρ₀ * c ^ 2 * (u - uR) / (3 * uR - u)) / c ^ 2 =
            4 * Real.pi * r ^ 3 * ρ₀ * (u - uR) / (3 * uR - u) := by
          field_simp [hc2, hden_ne]
        rw [hsimpl]
        field_simp [hden_ne]
        ring
      have hmetric_eq : 1 - 2 * G * (4 * Real.pi / 3 * ρ₀ * r ^ 3) / (c ^ 2 * r) = u ^ 2 := by
        rw [hu_sq]
        simp only [a, schwarzschildInteriorParam_def]
        field_simp [hc.ne', hr0.ne']
        ring
      rw [hterm1, hterm2, hmetric_eq]
      simp only [a, schwarzschildInteriorParam_def]
      field_simp [hc.ne', hr0.ne', hu_pos.ne', hden_ne]
      ring
    have hderiv_P : HasDerivAt P (tovRHS G c (fun _ ↦ ρ₀) P r) r := by
      rw [htov_eq, ← hderiv_eq]
      exact hquot
    have hneg : deriv P r < 0 := by
      rw [hderiv_P.deriv, htov_eq]
      have hnum_pos : 0 < 2 * ρ₀ * c ^ 2 * a * r * uR := by positivity
      have hd_pos : 0 < u * (3 * uR - u) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hd_pos
    exact ⟨hderiv_P, hneg⟩
  exact ⟨hPR, hP_pos, hP_ode⟩

/-- Non-vacuity witness for the Schwarzschild interior TOV star (`G = c = ρ₀ = 1`, `R = 1/4`). -/
theorem uniformDensity_tov_nonisothermal_nonvacuity :
    ∃ G c ρ₀ R : ℝ, 0 < G ∧ 0 < c ∧ 0 < ρ₀ ∧ 0 < R ∧
      8 * Real.pi * G * ρ₀ * R ^ 2 / (3 * c ^ 2) < 8 / 9 ∧
      (let P := schwarzschildInteriorPressure G c ρ₀ R
       P R = 0 ∧
         (∀ r ∈ Set.Ico 0 R, 0 < P r) ∧
         (∀ r ∈ Set.Ioo 0 R,
           HasDerivAt P (tovRHS G c (fun _ ↦ ρ₀) P r) r ∧ deriv P r < 0)) := by
  have hb : 8 * Real.pi * 1 * 1 * ((1 : ℝ) / 4) ^ 2 / (3 * 1 ^ 2) < 8 / 9 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith
  exact ⟨1, 1, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, hb,
    uniformDensity_tov_nonisothermal_exists (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hb⟩

/-! ### Lemma 5.4: Energy of an Isothermal Polytrope -/

/-- Polytropic equation of state `P(x) = K ρ(x)^γ`. -/
noncomputable def polytropicPressure (K γ : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  K * ρ x ^ γ

theorem polytropicPressure_def (K γ : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    polytropicPressure K γ ρ = fun x ↦ K * ρ x ^ γ := by rfl

@[simp]
theorem polytropicPressure_apply (K γ : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    polytropicPressure K γ ρ x = K * ρ x ^ γ := by rfl

/-- Total energy of a self-gravitating polytrope:
`E = ∫_Ω P(x) / (γ - 1) d^3x + (1/2) ∫_Ω ρ(x) Φ(x) d^3x`. -/
noncomputable def polytropicTotalEnergy (K γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ x in Ω, polytropicPressure K γ ρ x / (γ - 1)) + gravitationalPotentialEnergy Ω ρ Φ

theorem polytropicTotalEnergy_def (K γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    polytropicTotalEnergy K γ Ω ρ Φ =
      (∫ x in Ω, polytropicPressure K γ ρ x / (γ - 1)) +
        gravitationalPotentialEnergy Ω ρ Φ := by rfl

/-- Polytropic internal energy density identity for adiabatic index `γ = 1 + 1 / n`. -/
theorem polytropicInternalEnergyDensity_eq {K ρ n γ : ℝ} (hn : n ≠ 0) (hγ : γ = 1 + 1 / n) :
    K * ρ ^ γ / (γ - 1) = n * K * ρ ^ (1 + 1 / n) := by
  rw [hγ]
  have hsub : 1 + 1 / n - 1 = 1 / n := by ring
  rw [hsub]
  field_simp [hn]

/-- Divergence of the polytropic internal energy density as the polytropic index `n → ∞`. -/
theorem polytropicInternalEnergyDensity_tendsto_atTop_of_index {K ρ : ℝ}
    (hK : 0 < K) (hρ : 0 < ρ) :
    Filter.Tendsto (fun n : ℝ ↦ K * ρ ^ (1 + 1 / n) / ((1 + 1 / n) - 1))
      Filter.atTop Filter.atTop := by
  have hinv : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) / n) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id
  have hexp : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) + 1 / n) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rwa [add_zero] at h
  have hpow : Filter.Tendsto (fun n : ℝ ↦ K * ρ ^ ((1 : ℝ) + 1 / n)) Filter.atTop
      (nhds (K * ρ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ K * ρ ^ t) 1 :=
      continuousAt_const.mul (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hρ.ne'))
    have hcomp := hcont.tendsto.comp hexp
    simpa only [Function.comp_def, Real.rpow_one] using hcomp
  have hmul : Filter.Tendsto (fun n : ℝ ↦ n * (K * ρ ^ ((1 : ℝ) + 1 / n)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos (mul_pos hK hρ) Filter.tendsto_id hpow
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with n hn
  have hsub : 1 + 1 / n - 1 = 1 / n := by ring
  rw [hsub]
  field_simp [hn.ne']

/-- Divergence of the polytropic internal energy density as the adiabatic index `γ → 1⁺`. -/
theorem polytropicInternalEnergyDensity_tendsto_atTop_of_gamma {K ρ : ℝ}
    (hK : 0 < K) (hρ : 0 < ρ) :
    Filter.Tendsto (fun γ : ℝ ↦ K * ρ ^ γ / (γ - 1))
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  have hpow : Filter.Tendsto (fun γ : ℝ ↦ K * ρ ^ γ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (K * ρ)) := by
    have hcont : ContinuousAt (fun γ : ℝ ↦ K * ρ ^ γ) 1 :=
      continuousAt_const.mul (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hρ.ne'))
    simpa using hcont.continuousWithinAt.tendsto
  have hsub : Filter.Tendsto (fun γ : ℝ ↦ γ - 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun γ : ℝ ↦ γ - 1) 1 := continuousAt_id.sub continuousAt_const
      simpa using hc.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact sub_pos.mpr hγ
  have hinv : Filter.Tendsto (fun γ : ℝ ↦ (γ - 1)⁻¹)
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hmul : Filter.Tendsto (fun γ : ℝ ↦ (K * ρ ^ γ) * (γ - 1)⁻¹)
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop (mul_pos hK hρ) hpow hinv
  exact hmul.congr fun γ ↦ (div_eq_mul_inv _ _).symm

/-- Divergence of the total polytropic energy as `γ → 1⁺` on any finite positive-volume domain
with uniformly bounded positive density. -/
theorem polytropicTotalEnergy_tendsto_atTop {K ρ_min ρ_max : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : 0 < K) (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hρ_meas : Measurable ρ) (hρ_min : 0 < ρ_min)
    (hρ_lower : ∀ x ∈ Ω, ρ_min ≤ ρ x) (hρ_upper : ∀ x ∈ Ω, ρ x ≤ ρ_max) :
    Filter.Tendsto (fun γ : ℝ ↦ polytropicTotalEnergy K γ Ω ρ Φ)
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  have hV_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  have hbase : Filter.Tendsto
      (fun γ : ℝ ↦ volume.real Ω * (K * ρ_min ^ γ / (γ - 1)) +
        gravitationalPotentialEnergy Ω ρ Φ)
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
    have h1 := Filter.Tendsto.const_mul_atTop hV_pos
      (polytropicInternalEnergyDensity_tendsto_atTop_of_gamma hK hρ_min)
    exact Filter.Tendsto.atTop_add h1 tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ_pos : 0 < γ := by linarith [Set.mem_Ioi.mp hγ]
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      K * ρ_min ^ γ / (γ - 1)) Ω volume :=
    integrableOn_const hΩ_fin
  have hfun_int : IntegrableOn (fun x ↦ polytropicPressure K γ ρ x / (γ - 1)) Ω volume := by
    refine IntegrableOn.of_bound hΩ_fin.lt_top ?_ (K * ρ_max ^ γ / (γ - 1)) ?_
    · exact ((hρ_meas.pow_const γ).const_mul K |>.div_const (γ - 1)).aestronglyMeasurable
    · refine (ae_restrict_iff' hΩ_meas).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have hρx_pos : 0 < ρ x := lt_of_lt_of_le hρ_min (hρ_lower x hx)
      have hnonneg : 0 ≤ K * ρ x ^ γ / (γ - 1) := by
        exact div_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hρx_pos.le γ)) hγ_sub.le
      simp only [polytropicPressure_apply, Real.norm_of_nonneg hnonneg]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρx_pos.le (hρ_upper x hx) hγ_pos.le) hK.le)
        hγ_sub.le
  have hmono : ∫ x in Ω, K * ρ_min ^ γ / (γ - 1) ≤
      ∫ x in Ω, polytropicPressure K γ ρ x / (γ - 1) := by
    refine setIntegral_mono_on hconst_int hfun_int hΩ_meas fun x hx ↦ ?_
    simp only [polytropicPressure_apply]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ_min.le (hρ_lower x hx) hγ_pos.le) hK.le)
      hγ_sub.le
  rw [setIntegral_const, smul_eq_mul] at hmono
  simp only [polytropicTotalEnergy_def]
  linarith

/-- Finite-cutoff regularization on a ball `B_R(0) ⊂ ℝ^3`: any continuous density has finite mass
and finite isothermal internal energy on `Metric.ball 0 R`. -/
theorem finite_cutoff_ball_integrable {R kB T m : ℝ} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : Continuous ρ) :
    IntegrableOn ρ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume ∧
      IntegrableOn (fun x ↦ (3 / 2 : ℝ) * (kB * T / m) * ρ x)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume := by
  have hρ_int : IntegrableOn ρ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    (hρ.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  exact ⟨hρ_int, hρ_int.const_mul _⟩

/-! ### Lemma 5.5: Negative Specific Heat of a Bound Isothermal Gas -/

private lemma restrict_prod_univ_eq (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).restrict
        (Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) =
      (volume.restrict Ω).prod volume := by
  rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]

private lemma maxwellBoltzmann_factor (A β m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann A β m Φ x p =
      (A * Real.exp (-β * m * Φ x)) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) := by
  simp only [maxwellBoltzmann_apply, singleParticleEnergy_apply]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Particle number of a Maxwell--Boltzmann distribution on `Ω × ℝ^3` factored into spatial and
Gaussian momentum integrals. -/
theorem maxwellBoltzmann_particleNumber_eq {A β m : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hβ : 0 < β) (hm : 0 < m) :
    particleNumber Ω (maxwellBoltzmann A β m Φ) =
      A * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2) * ∫ x in Ω, Real.exp (-β * m * Φ x) := by
  simp only [particleNumber_def]
  rw [restrict_prod_univ_eq]
  have hrew : (∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        maxwellBoltzmann A β m Φ z.1 z.2 ∂((volume.restrict Ω).prod volume)) =
      ∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (A * Real.exp (-β * m * Φ z.1)) * Real.exp (-(β / (2 * m)) * ‖z.2‖ ^ 2)
        ∂((volume.restrict Ω).prod volume) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    exact maxwellBoltzmann_factor A β m Φ z.1 z.2
  rw [hrew, MeasureTheory.integral_prod_mul
    (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ A * Real.exp (-β * m * Φ x))
    (g := fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2))]
  have ha : 0 < β / (2 * m) := by positivity
  rw [integral_exp_neg_mul_norm_sq_R3 ha, integral_const_mul]
  have hpi : Real.pi / (β / (2 * m)) = 2 * Real.pi * m / β := by
    field_simp [hβ.ne', hm.ne']
  rw [hpi]
  ring

/-- Equipartition identity `⟨K⟩ = (3 / 2) N k_B T` for a stationary Maxwell--Boltzmann
distribution via 3D Gaussian momentum integrals and Fubini's theorem. -/
theorem maxwellBoltzmann_meanKineticEnergy_eq_three_halves {A β m kB T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hβ_eq : β = 1 / (kB * T))
    (hInt : IntegrableOn (fun x ↦ Real.exp (-β * m * Φ x)) Ω volume) :
    meanKineticEnergy m Ω (maxwellBoltzmann A β m Φ) =
      (3 / 2 : ℝ) * particleNumber Ω (maxwellBoltzmann A β m Φ) * kB * T := by
  have ha : 0 < β / (2 * m) := by positivity
  have hspatial : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ A * Real.exp (-β * m * Φ x))
      (volume.restrict Ω) := hInt.const_mul A
  have hmom_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ 2 / (2 * m)) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2)) volume := by
    have h2 := (integrable_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha).const_mul (1 / (2 * m))
    refine h2.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    ring
  have hF_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (A * Real.exp (-β * m * Φ z.1)) *
          ((‖z.2‖ ^ 2 / (2 * m)) * Real.exp (-(β / (2 * m)) * ‖z.2‖ ^ 2)))
      ((volume.restrict Ω).prod volume) :=
    hspatial.mul_prod hmom_int
  have hK : meanKineticEnergy m Ω (maxwellBoltzmann A β m Φ) =
      (∫ x in Ω, A * Real.exp (-β * m * Φ x)) *
        ∫ p : EuclideanSpace ℝ (Fin 3),
          (‖p‖ ^ 2 / (2 * m)) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) := by
    simp only [meanKineticEnergy_def]
    rw [restrict_prod_univ_eq]
    have hrew : (∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (‖z.2‖ ^ 2 / (2 * m)) * maxwellBoltzmann A β m Φ z.1 z.2
          ∂((volume.restrict Ω).prod volume)) =
        ∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (A * Real.exp (-β * m * Φ z.1)) *
            ((‖z.2‖ ^ 2 / (2 * m)) * Real.exp (-(β / (2 * m)) * ‖z.2‖ ^ 2))
          ∂((volume.restrict Ω).prod volume) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [maxwellBoltzmann_factor]
      ring
    rw [hrew, MeasureTheory.integral_prod _ hF_int]
    simp only [integral_const_mul, integral_mul_const]
  rw [hK, maxwellBoltzmann_particleNumber_eq hβ hm, integral_const_mul]
  have hmom : ∫ p : EuclideanSpace ℝ (Fin 3),
      (‖p‖ ^ 2 / (2 * m)) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) =
      (1 / (2 * m)) * ∫ p : EuclideanSpace ℝ (Fin 3),
        ‖p‖ ^ 2 * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    ring
  rw [hmom, integral_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha]
  have hpi : Real.pi / (β / (2 * m)) = 2 * Real.pi * m / β := by
    field_simp [hβ.ne', hm.ne']
  rw [hpi, hβ_eq]
  field_simp [hm.ne', hkB.ne', hT.ne', hA.ne']

/-- Total energy of a virialized bound isothermal gas: `E = ⟨K⟩ + ⟨W⟩ = -⟨K⟩ = -(3/2) N k_B T`. -/
theorem bound_isothermal_totalEnergy_eq {A m kB T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA : 0 < A) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hInt : IntegrableOn (fun x ↦ Real.exp (-(1 / (kB * T)) * m * Φ x)) Ω volume)
    (hvir : 2 * meanKineticEnergy m Ω (maxwellBoltzmann A (1 / (kB * T)) m Φ) +
      gravitationalPotentialEnergy Ω
        (spatialMassDensity m (maxwellBoltzmann A (1 / (kB * T)) m Φ)) Φ = 0) :
    let F := maxwellBoltzmann A (1 / (kB * T)) m Φ
    meanKineticEnergy m Ω F + gravitationalPotentialEnergy Ω (spatialMassDensity m F) Φ =
        -meanKineticEnergy m Ω F ∧
      -meanKineticEnergy m Ω F = -(3 / 2 : ℝ) * particleNumber Ω F * kB * T := by
  intro F
  have hβ : 0 < 1 / (kB * T) := by positivity
  have hK := maxwellBoltzmann_meanKineticEnergy_eq_three_halves hA hβ hm hkB hT rfl hInt
  constructor
  · linarith
  · linarith

/-- Negative specific heat `C_V = dE/dT = -(3/2) N k_B < 0` along a one-parameter family of
virialized Maxwell--Boltzmann equilibria with fixed particle number `N > 0`. -/
theorem bound_isothermal_negative_specificHeat {N m kB T₀ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {A : ℝ → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hN : 0 < N) (hm : 0 < m) (hkB : 0 < kB) (hT₀ : 0 < T₀)
    (hfamily : ∀ᶠ T in nhds T₀,
      0 < A T ∧
      IntegrableOn (fun x ↦ Real.exp (-(1 / (kB * T)) * m * Φ T x)) Ω volume ∧
      particleNumber Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) = N ∧
      2 * meanKineticEnergy m Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) +
        gravitationalPotentialEnergy Ω
          (spatialMassDensity m (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T))) (Φ T) = 0) :
    let E : ℝ → ℝ := fun T ↦
      let F := maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)
      meanKineticEnergy m Ω F + gravitationalPotentialEnergy Ω (spatialMassDensity m F) (Φ T)
    HasDerivAt E (-(3 / 2 : ℝ) * N * kB) T₀ ∧ deriv E T₀ < 0 := by
  intro E
  have hlin : HasDerivAt (fun T : ℝ ↦ -(3 / 2 : ℝ) * N * kB * T) (-(3 / 2 : ℝ) * N * kB) T₀ := by
    simpa using (hasDerivAt_id T₀).const_mul (-(3 / 2 : ℝ) * N * kB)
  have hEv : E =ᶠ[nhds T₀] fun T : ℝ ↦ -(3 / 2 : ℝ) * N * kB * T := by
    filter_upwards [hfamily, Ioi_mem_nhds hT₀] with T hT_fam hT_pos
    rcases hT_fam with ⟨hA, hInt, hpart, hvir⟩
    have hE := bound_isothermal_totalEnergy_eq hA hm hkB hT_pos hInt hvir
    dsimp only [E]
    rw [hE.1, hE.2, hpart]
  have hderiv : HasDerivAt E (-(3 / 2 : ℝ) * N * kB) T₀ := hlin.congr_of_eventuallyEq hEv
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv]
  have hpos : 0 < (3 / 2 : ℝ) * N * kB := by positivity
  linarith

/-- Non-vacuity witness for Lemma 5.5 on `Ω = Metric.ball 0 1`: an explicit one-parameter family
of virialized Maxwell--Boltzmann equilibria with fixed particle number `N > 0` and negative
specific heat `C_V = -(3/2) N k_B < 0`. -/
theorem bound_isothermal_negative_specificHeat_nonvacuity {N m kB T₀ : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hkB : 0 < kB) (hT₀ : 0 < T₀) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    ∃ (A : ℝ → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ᶠ T in nhds T₀,
        0 < A T ∧
        IntegrableOn (fun x ↦ Real.exp (-(1 / (kB * T)) * m * Φ T x)) Ω volume ∧
        particleNumber Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) = N ∧
        2 * meanKineticEnergy m Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) +
          gravitationalPotentialEnergy Ω
            (spatialMassDensity m (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T))) (Φ T) = 0) ∧
      (let E : ℝ → ℝ := fun T ↦
        let F := maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)
        meanKineticEnergy m Ω F + gravitationalPotentialEnergy Ω (spatialMassDensity m F) (Φ T)
       HasDerivAt E (-(3 / 2 : ℝ) * N * kB) T₀ ∧ deriv E T₀ < 0) := by
  intro Ω
  set V : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).real Ω
  have hvol_eq : volume Ω = ENNReal.ofReal (Real.pi * 4 / 3) := by
    simp only [Ω, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul]
  have hvol_fin : volume Ω ≠ ⊤ := by
    rw [hvol_eq]
    exact ENNReal.ofReal_ne_top
  have hV_eq : V = Real.pi * 4 / 3 := by
    have hnn : 0 ≤ Real.pi * 4 / 3 := by positivity
    simp only [V, Measure.real, hvol_eq, ENNReal.toReal_ofReal hnn]
  have hV_pos : 0 < V := by
    rw [hV_eq]
    positivity
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun T _ ↦ -6 * kB * T / m
  let A : ℝ → ℝ := fun T ↦ N / ((2 * Real.pi * m * kB * T) ^ ((3 : ℝ) / 2) * V * Real.exp 6)
  have hfam : ∀ᶠ T in nhds T₀,
      0 < A T ∧
      IntegrableOn (fun x ↦ Real.exp (-(1 / (kB * T)) * m * Φ T x)) Ω volume ∧
      particleNumber Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) = N ∧
      2 * meanKineticEnergy m Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) +
        gravitationalPotentialEnergy Ω
          (spatialMassDensity m (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T))) (Φ T) = 0 := by
    filter_upwards [Ioi_mem_nhds hT₀] with T hT_mem
    have hT : 0 < T := Set.mem_Ioi.mp hT_mem
    have hβ : 0 < 1 / (kB * T) := by positivity
    have hpow_pos : 0 < (2 * Real.pi * m * kB * T) ^ ((3 : ℝ) / 2) := by positivity
    have hA_pos : 0 < A T := by
      simp only [A]
      positivity
    have hexp_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
        -(1 / (kB * T)) * m * Φ T x = 6 := fun _ ↦ by
      simp only [Φ]
      field_simp [hkB.ne', hT.ne', hm.ne']
    have hInt : IntegrableOn (fun x ↦ Real.exp (-(1 / (kB * T)) * m * Φ T x)) Ω volume := by
      have hcon : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(1 / (kB * T)) * m * Φ T x)) =
          fun _ ↦ Real.exp 6 := funext fun x ↦ by rw [hexp_eq x]
      rw [hcon]
      exact integrableOn_const hvol_fin
    have hpow_eq : (2 * Real.pi * m / (1 / (kB * T))) ^ ((3 : ℝ) / 2) =
        (2 * Real.pi * m * kB * T) ^ ((3 : ℝ) / 2) := by
      congr 1
      field_simp [hkB.ne', hT.ne']
    have hpart : particleNumber Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) = N := by
      rw [maxwellBoltzmann_particleNumber_eq hβ hm, hpow_eq]
      have hsp : ∫ x in Ω, Real.exp (-(1 / (kB * T)) * m * Φ T x) = V * Real.exp 6 := by
        have hcon : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(1 / (kB * T)) * m * Φ T x)) =
            fun _ ↦ Real.exp 6 := funext fun x ↦ by rw [hexp_eq x]
        rw [hcon, setIntegral_const, smul_eq_mul]
      rw [hsp]
      simp only [A]
      set P3 := (2 * Real.pi * m * kB * T) ^ ((3 : ℝ) / 2)
      field_simp [hpow_pos.ne', hV_pos.ne', (Real.exp_pos 6).ne']
    have hK : meanKineticEnergy m Ω (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) =
        (3 / 2 : ℝ) * N * kB * T := by
      rw [maxwellBoltzmann_meanKineticEnergy_eq_three_halves hA_pos hβ hm hkB hT rfl hInt, hpart]
    have hρ : ∀ x : EuclideanSpace ℝ (Fin 3),
        spatialMassDensity m (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) x = m * N / V := by
      intro x
      simp only [spatialMassDensity_apply]
      have hrew : (fun p : EuclideanSpace ℝ (Fin 3) ↦
          m * maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T) x p) =
          fun p ↦ (m * A T * Real.exp 6) *
            Real.exp (-((1 / (kB * T)) / (2 * m)) * ‖p‖ ^ 2) := by
        funext p
        rw [maxwellBoltzmann_factor, hexp_eq x]
        ring
      rw [hrew, integral_const_mul, integral_exp_neg_mul_norm_sq_R3 (by positivity)]
      have hpi : Real.pi / (1 / (kB * T) / (2 * m)) = 2 * Real.pi * m * kB * T := by
        field_simp [hkB.ne', hT.ne', hm.ne']
      rw [hpi]
      simp only [A]
      set P3 := (2 * Real.pi * m * kB * T) ^ ((3 : ℝ) / 2)
      field_simp [hpow_pos.ne', hV_pos.ne', (Real.exp_pos 6).ne']
    have hW : gravitationalPotentialEnergy Ω
        (spatialMassDensity m (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T))) (Φ T) =
        -3 * N * kB * T := by
      simp only [gravitationalPotentialEnergy_def]
      have hcon : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          spatialMassDensity m (maxwellBoltzmann (A T) (1 / (kB * T)) m (Φ T)) x * Φ T x) =
          fun _ ↦ (m * N / V) * (-6 * kB * T / m) := funext fun x ↦ by rw [hρ x]
      rw [hcon, setIntegral_const, smul_eq_mul]
      field_simp [hV_pos.ne', hm.ne']
      ring
    refine ⟨hA_pos, hInt, hpart, ?_⟩
    rw [hK, hW]
    ring
  exact ⟨A, Φ, hfam, bound_isothermal_negative_specificHeat hN hm hkB hT₀ hfam⟩

/-! ### Section 6: Relativistic Isothermal Spheres and the Einstein--Vlasov System -/

/-- Relativistic particle energy at infinity `E = e^{Φ(r)} √(m^2 + ‖p‖^2)` in orthonormal spatial
momentum coordinates. -/
noncomputable def juttnerEnergy (m Φr : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr

theorem juttnerEnergy_def (m Φr : ℝ) :
    juttnerEnergy m Φr = fun p ↦ Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr := by rfl

@[simp]
theorem juttnerEnergy_apply (m Φr : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    juttnerEnergy m Φr p = Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr := by rfl

/-- Derivation of particle energy at infinity `E = -p_t = e^{Φ(r)} √(m^2 + ‖p‖^2)` from the
static spherically symmetric mass-shell condition `-e^{2Φ(r)} (p^t)^2 + ‖p‖^2 = -m^2` with
future-directed `0 ≤ p_t_up` and covariant component `p_t_down = -e^{2Φ(r)} p_t_up`
(`ISOTHERMALFINAL.tex:1624,1644,1649,1691`). -/
theorem juttnerEnergy_of_massShell {m Φr p_t_up p_t_down : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hpt_nn : 0 ≤ p_t_up)
    (hmass : -Real.exp (2 * Φr) * p_t_up ^ 2 + ‖p‖ ^ 2 = -m ^ 2)
    (hcov : p_t_down = -Real.exp (2 * Φr) * p_t_up) :
    -p_t_down = juttnerEnergy m Φr p := by
  have hexp2 : Real.exp (2 * Φr) = Real.exp Φr ^ 2 := by
    rw [show 2 * Φr = Φr + Φr by ring, Real.exp_add, sq]
  have hsq : (Real.exp Φr * p_t_up) ^ 2 = m ^ 2 + ‖p‖ ^ 2 := by
    have h1 : Real.exp (2 * Φr) * p_t_up ^ 2 = m ^ 2 + ‖p‖ ^ 2 := by linarith
    rw [hexp2] at h1
    nlinarith
  have hsqrt : Real.sqrt (m ^ 2 + ‖p‖ ^ 2) = Real.exp Φr * p_t_up := by
    rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.exp_pos Φr).le hpt_nn)]
  rw [hcov, juttnerEnergy_apply, hsqrt, hexp2]
  ring

/-- Relativistic isothermal Jüttner distribution `F(p) = A exp(-E(p) / (k_B T_∞))`. -/
noncomputable def juttnerDistribution (A m kB T_inf Φr : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A * Real.exp (-juttnerEnergy m Φr p / (kB * T_inf))

theorem juttnerDistribution_def (A m kB T_inf Φr : ℝ) :
    juttnerDistribution A m kB T_inf Φr =
      fun p ↦ A * Real.exp (-juttnerEnergy m Φr p / (kB * T_inf)) := by rfl

@[simp]
theorem juttnerDistribution_apply (A m kB T_inf Φr : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    juttnerDistribution A m kB T_inf Φr p =
      A * Real.exp (-juttnerEnergy m Φr p / (kB * T_inf)) := by rfl

/-- Tolman relation equivalence: when `T_loc e^{Φ(r)} = T_∞`, the Jüttner distribution takes the
local thermal form `A exp(-√(m^2 + ‖p‖^2) / (k_B T_loc))`. -/
theorem tolman_juttner_eq {A m kB T_inf T_loc Φr : ℝ}
    (hkB : kB ≠ 0) (hT_loc : T_loc ≠ 0) (hTolman : T_loc * Real.exp Φr = T_inf)
    (p : EuclideanSpace ℝ (Fin 3)) :
    juttnerDistribution A m kB T_inf Φr p =
      A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) / (kB * T_loc)) := by
  simp only [juttnerDistribution_apply, juttnerEnergy_apply]
  congr 2
  rw [← hTolman]
  field_simp [hkB, hT_loc, Real.exp_ne_zero Φr]

/-- Relativistic local energy density `ρ(r) = ∫_{ℝ^3} F(p) √(m^2 + ‖p‖^2) d^3p`. -/
noncomputable def relativisticEnergyDensity (A m kB T_inf Φr : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3),
    juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)

theorem relativisticEnergyDensity_def (A m kB T_inf Φr : ℝ) :
    relativisticEnergyDensity A m kB T_inf Φr =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := by rfl

/-- Relativistic radial pressure `P_r(r) = ∫_{ℝ^3} F(p) ((p^0)^2 / √(m^2 + ‖p‖^2)) d^3p`. -/
noncomputable def relativisticRadialPressure (A m kB T_inf Φr : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3),
    juttnerDistribution A m kB T_inf Φr p * ((p.ofLp 0) ^ 2 / Real.sqrt (m ^ 2 + ‖p‖ ^ 2))

theorem relativisticRadialPressure_def (A m kB T_inf Φr : ℝ) :
    relativisticRadialPressure A m kB T_inf Φr =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        juttnerDistribution A m kB T_inf Φr p *
          ((p.ofLp 0) ^ 2 / Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) := by rfl

/-- Relativistic tangential pressure
`P_t(r) = ∫_{ℝ^3} F(p) (((p^1)^2 + (p^2)^2) / (2 √(m^2 + ‖p‖^2))) d^3p`. -/
noncomputable def relativisticTangentialPressure (A m kB T_inf Φr : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3),
    juttnerDistribution A m kB T_inf Φr p *
      (((p.ofLp 1) ^ 2 + (p.ofLp 2) ^ 2) / (2 * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)))

theorem relativisticTangentialPressure_def (A m kB T_inf Φr : ℝ) :
    relativisticTangentialPressure A m kB T_inf Φr =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        juttnerDistribution A m kB T_inf Φr p *
          (((p.ofLp 1) ^ 2 + (p.ofLp 2) ^ 2) / (2 * Real.sqrt (m ^ 2 + ‖p‖ ^ 2))) := by rfl

/-- Elementary polar angular integral `∫_0^π sin α dα = 2`. -/
theorem integral_sin_zero_pi : ∫ α in (0 : ℝ)..Real.pi, Real.sin α = 2 := by
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin α) α := by
    intro α _
    convert (Real.hasDerivAt_cos α).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Real.continuous_sin.intervalIntegrable 0 Real.pi)]
  norm_num [Real.cos_pi, Real.cos_zero]

/-- Polar angular integral `∫_0^π cos^2 α sin α dα = 2 / 3`. -/
theorem integral_cos_sq_mul_sin_zero_pi :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos α ^ 2 * Real.sin α = 2 / 3 := by
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ -(Real.cos t ^ 3 / 3)) (Real.cos α ^ 2 * Real.sin α) α := by
    intro α _
    have h1 := ((Real.hasDerivAt_cos α).pow 3).div_const 3 |>.neg
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun α : ℝ ↦ Real.cos α ^ 2 * Real.sin α) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [Real.cos_pi, Real.cos_zero]

/-- Polar angular integral `∫_0^π sin^2 α sin α dα = 4 / 3`. -/
theorem integral_sin_sq_mul_sin_zero_pi :
    ∫ α in (0 : ℝ)..Real.pi, Real.sin α ^ 2 * Real.sin α = 4 / 3 := by
  have hrew : (fun α : ℝ ↦ Real.sin α ^ 2 * Real.sin α) =
      fun α ↦ Real.sin α - Real.cos α ^ 2 * Real.sin α := by
    funext α
    rw [Real.sin_sq]
    ring
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.sin) (g := fun α ↦ Real.cos α ^ 2 * Real.sin α)
    (Real.continuous_sin.intervalIntegrable 0 Real.pi)
    (((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable 0 Real.pi)
  rw [hrew, hsub, integral_sin_zero_pi, integral_cos_sq_mul_sin_zero_pi]
  norm_num

/-- Radial integration formula on `ℝ^3`:
`∫_{ℝ^3} f(‖p‖) d^3p = 4 π ∫_0^∞ r^2 f(r) dr`. -/
theorem integral_fun_norm_R3 (f : ℝ → ℝ) :
    ∫ p : EuclideanSpace ℝ (Fin 3), f ‖p‖ =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [MeasureTheory.integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) f]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      4 * Real.pi / 3 := by
    simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  rw [hdim, hvol]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hsub : (3 : ℕ) - 1 = 2 := rfl
  rw [hsub]
  ring

private lemma norm_sq_eq_sum_sq_R3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ∑ i : Fin 3, (p.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ Real.exp (-b * |x|)) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * |x|)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * |x|)) (Set.Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hb 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hx), mul_neg, neg_mul, neg_neg]
  have hunion := hneg.union hpos
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

private lemma integrable_exp_neg_mul_norm_R3 {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-b * ‖p‖)) volume := by
  have hb3 : 0 < b / 3 := by positivity
  have hpi : Integrable (fun q : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-(b / 3) * |q i|)) volume :=
    Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_abs hb3)
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      ∏ i : Fin 3, Real.exp (-(b / 3) * |p.ofLp i|)) volume :=
    (hmp.integrable_comp_emb
      (g := fun q : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-(b / 3) * |q i|))
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr hpi
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hcoord : ∀ i : Fin 3, |p.ofLp i| ≤ ‖p‖ := fun i ↦ by
    have hsq : (p.ofLp i) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq_R3]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg p)] at h1
  rw [Fin.sum_univ_three]
  nlinarith [hcoord 0, hcoord 1, hcoord 2]

private lemma integrable_norm_mul_exp_neg_mul_norm_R3 {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * Real.exp (-b * ‖p‖)) volume := by
  have hb2 : 0 < b / 2 := by positivity
  refine ((integrable_exp_neg_mul_norm_R3 hb2).const_mul (2 / b)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  have hlin : (b / 2) * ‖p‖ ≤ Real.exp ((b / 2) * ‖p‖) := by
    linarith [Real.add_one_le_exp ((b / 2) * ‖p‖)]
  have hmul : (b / 2) * ‖p‖ * Real.exp (-b * ‖p‖) ≤
      Real.exp ((b / 2) * ‖p‖) * Real.exp (-b * ‖p‖) :=
    mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
  rw [← Real.exp_add] at hmul
  have hexp_eq : (b / 2) * ‖p‖ + -b * ‖p‖ = -(b / 2) * ‖p‖ := by ring
  rw [hexp_eq] at hmul
  have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 / b by positivity)
  have hsimp : (2 / b) * ((b / 2) * ‖p‖ * Real.exp (-b * ‖p‖)) = ‖p‖ * Real.exp (-b * ‖p‖) := by
    field_simp [hb.ne']
  rwa [hsimp] at h2

private lemma integral_radial_mul_coord_sq_eq (g : ℝ → ℝ) (i j : Fin 3) :
    ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp i) ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp j) ^ 2 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i j
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' σ (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  let normFn : (Fin 3 → ℝ) → ℝ := fun q ↦ Real.sqrt (∑ k : Fin 3, (q k) ^ 2)
  have hnorm_eq : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = normFn p.ofLp := fun p ↦ by
    simp only [normFn, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hrew : ∀ k : Fin 3,
      ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp k) ^ 2 =
        ∫ q : Fin 3 → ℝ, g (normFn q) * (q k) ^ 2 := fun k ↦ by
    rw [← hmp1.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change g ‖p‖ * (p.ofLp k) ^ 2 = g (normFn p.ofLp) * (p.ofLp k) ^ 2
    rw [hnorm_eq p]
  rw [hrew i, hrew j]
  rw [← hmp2.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  have he_apply : ∀ (q : Fin 3 → ℝ) (k : Fin 3), e q k = q (σ.symm k) := fun _ _ ↦ rfl
  have hcongr_val : e q i = q j := by
    rw [he_apply]
    simp [σ]
  have hnorm_perm : normFn (e q) = normFn q := by
    simp only [normFn]
    congr 1
    have hsum := Equiv.sum_comp σ.symm (fun k : Fin 3 ↦ (q k) ^ 2)
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [he_apply]
  rw [hcongr_val, hnorm_perm]

/-- Coordinate symmetry of radial integrals on `ℝ^3`:
`∫_{ℝ^3} g(‖p‖) (p^i)^2 d^3p = (1/3) ∫_{ℝ^3} g(‖p‖) ‖p‖^2 d^3p`. -/
theorem integral_radial_mul_coord_sq {g : ℝ → ℝ}
    (hg : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖ * ‖p‖ ^ 2))
    (hgm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖) volume)
    (i : Fin 3) :
    ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp i) ^ 2 =
      (1 / 3 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * ‖p‖ ^ 2 := by
  have hterm : ∀ k : Fin 3,
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖ * (p.ofLp k) ^ 2) := by
    intro k
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖ * (p.ofLp k) ^ 2) volume :=
      hgm.mul (by fun_prop)
    refine hg.mono hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_sq_eq_sum_sq_R3]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h01 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      g ‖p‖ * (p.ofLp 0) ^ 2 + g ‖p‖ * (p.ofLp 1) ^ 2) := (hterm 0).add (hterm 1)
  have hsum : ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * ‖p‖ ^ 2 =
      (∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp 0) ^ 2) +
      (∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp 1) ^ 2) +
      (∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp 2) ^ 2) := by
    rw [← integral_add (hterm 0) (hterm 1), ← integral_add h01 (hterm 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [norm_sq_eq_sum_sq_R3, Fin.sum_univ_three]
    ring
  rw [hsum, integral_radial_mul_coord_sq_eq g 0 i, integral_radial_mul_coord_sq_eq g 1 i,
    integral_radial_mul_coord_sq_eq g 2 i]
  ring

private lemma continuous_juttner_radial_weight {A m kB T_inf Φr : ℝ} (hm : 0 < m) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
        Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) := by
  refine Continuous.div ?_ ?_ (fun p ↦ ?_)
  · fun_prop
  · fun_prop
  · exact (Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + ‖p‖ ^ 2)).ne'

private lemma integrable_juttner_radial_pressure_total {A m kB T_inf Φr : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
        Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) * ‖p‖ ^ 2) volume := by
  set b : ℝ := Real.exp Φr / (kB * T_inf)
  have hb : 0 < b := by positivity
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
        Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) * ‖p‖ ^ 2) volume :=
    ((continuous_juttner_radial_weight (A := A) (kB := kB) (T_inf := T_inf) (Φr := Φr) hm).mul
      (continuous_norm.pow 2)).aestronglyMeasurable
  refine ((integrable_norm_mul_exp_neg_mul_norm_R3 hb).const_mul |A|).mono' hmeas
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hs_pos : 0 < Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_le : ‖p‖ ≤ Real.sqrt (m ^ 2 + ‖p‖ ^ 2) :=
    calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
      _ ≤ Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
  have hexp_le : Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) ≤
      Real.exp (-b * ‖p‖) := by
    apply Real.exp_le_exp.mpr
    have h1 : -Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf) =
        -b * Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := by
      simp only [b]; ring
    rw [h1]
    nlinarith
  have hdiv_le : ‖p‖ ^ 2 / Real.sqrt (m ^ 2 + ‖p‖ ^ 2) ≤ ‖p‖ := by
    rw [div_le_iff₀ hs_pos]
    nlinarith [norm_nonneg p]
  have hrew : ‖(A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
      Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) * ‖p‖ ^ 2‖ =
      |A| * (‖p‖ ^ 2 / Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) *
        Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos hs_pos, abs_of_nonneg (sq_nonneg ‖p‖)]
    ring
  rw [hrew]
  calc |A| * (‖p‖ ^ 2 / Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) *
        Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf))
      ≤ |A| * ‖p‖ * Real.exp (-b * ‖p‖) := by
        have h1 : |A| * (‖p‖ ^ 2 / Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) ≤ |A| * ‖p‖ :=
          mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg A)
        exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (mul_nonneg (abs_nonneg A) (norm_nonneg p))
    _ = |A| * (‖p‖ * Real.exp (-b * ‖p‖)) := by ring

/-- The 3D momentum-space Jüttner energy-density integrand is integrable for `m, kB, T_inf > 0`. -/
theorem integrable_juttner_energyDensity {A m kB T_inf Φr : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) volume := by
  set b : ℝ := Real.exp Φr / (kB * T_inf)
  have hb : 0 < b := by positivity
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) volume := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        A * Real.exp (-(Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr) / (kB * T_inf)) *
          Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) := by fun_prop
    simpa only [juttnerDistribution_apply, juttnerEnergy_apply] using hcont.aestronglyMeasurable
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      |A| * m * Real.exp (-b * ‖p‖) + |A| * (‖p‖ * Real.exp (-b * ‖p‖))) volume :=
    ((integrable_exp_neg_mul_norm_R3 hb).const_mul (|A| * m)).add
      ((integrable_norm_mul_exp_neg_mul_norm_R3 hb).const_mul |A|)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  have hs_nn : 0 ≤ Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := Real.sqrt_nonneg _
  have hnorm_le : ‖p‖ ≤ Real.sqrt (m ^ 2 + ‖p‖ ^ 2) :=
    calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
      _ ≤ Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
  have hs_le : Real.sqrt (m ^ 2 + ‖p‖ ^ 2) ≤ m + ‖p‖ := by
    have hsq : m ^ 2 + ‖p‖ ^ 2 ≤ (m + ‖p‖) ^ 2 := by nlinarith [hm.le, norm_nonneg p]
    calc Real.sqrt (m ^ 2 + ‖p‖ ^ 2) ≤ Real.sqrt ((m + ‖p‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = m + ‖p‖ := Real.sqrt_sq (by linarith [hm.le, norm_nonneg p])
  have hexp_le : Real.exp (-(Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr) / (kB * T_inf)) ≤
      Real.exp (-b * ‖p‖) := by
    apply Real.exp_le_exp.mpr
    have h1 : -(Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr) / (kB * T_inf) =
        -b * Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := by
      simp only [b]; ring
    rw [h1]
    nlinarith
  simp only [juttnerDistribution_apply, juttnerEnergy_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hs_nn]
  have hstep : |A| * Real.exp (-(Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr) / (kB * T_inf)) *
      Real.sqrt (m ^ 2 + ‖p‖ ^ 2) ≤ |A| * Real.exp (-b * ‖p‖) * (m + ‖p‖) := by
    have h1 : |A| * Real.exp (-(Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr) / (kB * T_inf)) ≤
        |A| * Real.exp (-b * ‖p‖) := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg A)
    exact mul_le_mul h1 hs_le hs_nn (mul_nonneg (abs_nonneg A) (Real.exp_nonneg _))
  linarith

/-- Exact 1D radial reduction of the relativistic energy density for the Jüttner ansatz
(`ISOTHERMALFINAL.tex:1715-1717`). -/
theorem relativisticEnergyDensity_eq_oneDim {A m kB T_inf Φr : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) volume ∧
    relativisticEnergyDensity A m kB T_inf Φr =
      4 * Real.pi * A * ∫ p in Set.Ioi (0 : ℝ),
        p ^ 2 * Real.sqrt (m ^ 2 + p ^ 2) *
          Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * Real.exp Φr / (kB * T_inf)) := by
  refine ⟨integrable_juttner_energyDensity hm hkB hT, ?_⟩
  let f : ℝ → ℝ := fun r ↦
    A * Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf)) *
      Real.sqrt (m ^ 2 + r ^ 2)
  have h1 : relativisticEnergyDensity A m kB T_inf Φr =
      ∫ p : EuclideanSpace ℝ (Fin 3), f ‖p‖ := by
    simp only [relativisticEnergyDensity_def, juttnerDistribution_apply, juttnerEnergy_apply, f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← neg_mul]
  rw [h1, integral_fun_norm_R3 f]
  have hrew : (fun r : ℝ ↦ r ^ 2 * f r) = fun r ↦
      A * (r ^ 2 * Real.sqrt (m ^ 2 + r ^ 2) *
        Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf))) := by
    funext r
    simp only [f]
    ring
  rw [hrew, integral_const_mul]
  ring

/-- For `A, m, kB, T_inf > 0`, the relativistic Jüttner energy density is strictly positive
(ruling out totalized-integral degeneracy). -/
theorem relativisticEnergyDensity_pos {A m kB T_inf Φr : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    0 < relativisticEnergyDensity A m kB T_inf Φr := by
  rw [relativisticEnergyDensity_def]
  have hint := integrable_juttner_energyDensity (A := A) (Φr := Φr) hm hkB hT
  have hnn : 0 ≤ fun p : EuclideanSpace ℝ (Fin 3) ↦
      juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := fun p ↦ by
    simp only [Pi.zero_apply, juttnerDistribution_apply]
    exact mul_nonneg (mul_nonneg hA.le (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (fun p : EuclideanSpace ℝ (Fin 3) ↦
      juttnerDistribution A m kB T_inf Φr p * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) = Set.univ := by
    ext p
    simp only [Function.mem_support, Set.mem_univ, iff_true, juttnerDistribution_apply]
    exact mul_ne_zero (mul_ne_zero hA.ne' (Real.exp_ne_zero _))
      (Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + ‖p‖ ^ 2)).ne'
  rw [hsupp]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) one_pos)
    (measure_mono (Set.subset_univ _))

private lemma relativisticRadialPressure_eq_third_total {A m kB T_inf Φr : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    relativisticRadialPressure A m kB T_inf Φr =
      (1 / 3 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin 3),
        (A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
          Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) * ‖p‖ ^ 2 := by
  let g : ℝ → ℝ := fun r ↦
    A * Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf)) /
      Real.sqrt (m ^ 2 + r ^ 2)
  have hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖ * ‖p‖ ^ 2) volume :=
    integrable_juttner_radial_pressure_total hm hkB hT
  have hg_meas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖) volume :=
    (continuous_juttner_radial_weight (A := A) (kB := kB) (T_inf := T_inf) (Φr := Φr)
      hm).aestronglyMeasurable
  have h1 : relativisticRadialPressure A m kB T_inf Φr =
      ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp 0) ^ 2 := by
    simp only [relativisticRadialPressure_def, juttnerDistribution_apply, juttnerEnergy_apply, g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← neg_mul]
    ring
  rw [h1, integral_radial_mul_coord_sq hg_int hg_meas 0]

/-- Isotropy of relativistic pressure for the Jüttner equilibrium: `P_r = P_t`. -/
theorem relativisticPressure_isotropic {A m kB T_inf Φr : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    relativisticRadialPressure A m kB T_inf Φr =
      relativisticTangentialPressure A m kB T_inf Φr := by
  rw [relativisticRadialPressure_eq_third_total hm hkB hT]
  let g : ℝ → ℝ := fun r ↦
    A * Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf)) /
      Real.sqrt (m ^ 2 + r ^ 2)
  have hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖ * ‖p‖ ^ 2) volume :=
    integrable_juttner_radial_pressure_total hm hkB hT
  have hg_meas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖) volume :=
    (continuous_juttner_radial_weight (A := A) (kB := kB) (T_inf := T_inf) (Φr := Φr)
      hm).aestronglyMeasurable
  have hcoord : ∀ i : Fin 3,
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ g ‖p‖ * (p.ofLp i) ^ 2) volume := by
    intro i
    refine hg_int.mono (hg_meas.mul (by fun_prop)) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_sq_eq_sum_sq_R3]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hPt : relativisticTangentialPressure A m kB T_inf Φr =
      (1 / 2 : ℝ) *
        ((∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp 1) ^ 2) +
          (∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * (p.ofLp 2) ^ 2)) := by
    simp only [relativisticTangentialPressure_def, juttnerDistribution_apply,
      juttnerEnergy_apply]
    rw [← integral_add (hcoord 1) (hcoord 2), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [g, neg_mul]
    ring
  rw [hPt, integral_radial_mul_coord_sq hg_int hg_meas 1,
    integral_radial_mul_coord_sq hg_int hg_meas 2]
  change (1 / 3 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin 3), g ‖p‖ * ‖p‖ ^ 2 = _
  ring

/-- Exact 1D radial reduction of the relativistic pressure for the Jüttner ansatz. -/
theorem relativisticRadialPressure_eq_oneDim {A m kB T_inf Φr : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    relativisticRadialPressure A m kB T_inf Φr =
      (4 * Real.pi * A / 3) * ∫ p in Set.Ioi (0 : ℝ),
        (p ^ 4 / Real.sqrt (m ^ 2 + p ^ 2)) *
          Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * Real.exp Φr / (kB * T_inf)) := by
  rw [relativisticRadialPressure_eq_third_total hm hkB hT]
  rw [integral_fun_norm_R3 (fun r ↦
    (A * Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf)) /
      Real.sqrt (m ^ 2 + r ^ 2)) * r ^ 2)]
  have hrew : (fun r : ℝ ↦ r ^ 2 *
      ((A * Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf)) /
        Real.sqrt (m ^ 2 + r ^ 2)) * r ^ 2)) = fun r ↦
      A * ((r ^ 4 / Real.sqrt (m ^ 2 + r ^ 2)) *
        Real.exp (-Real.sqrt (m ^ 2 + r ^ 2) * Real.exp Φr / (kB * T_inf))) := by
    funext r
    ring
  rw [hrew, integral_const_mul]
  ring

/-- For `A, m, kB, T_inf > 0`, the relativistic Jüttner radial pressure is strictly positive
(ruling out totalized-integral degeneracy). -/
theorem relativisticRadialPressure_pos {A m kB T_inf Φr : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T_inf) :
    0 < relativisticRadialPressure A m kB T_inf Φr := by
  rw [relativisticRadialPressure_eq_third_total hm hkB hT]
  refine mul_pos (by norm_num) ?_
  have hg_int := integrable_juttner_radial_pressure_total (A := A) (Φr := Φr) hm hkB hT
  have hnn : 0 ≤ fun p : EuclideanSpace ℝ (Fin 3) ↦
      (A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
        Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) * ‖p‖ ^ 2 := fun p ↦ by
    simp only [Pi.zero_apply]
    exact mul_nonneg (div_nonneg (mul_nonneg hA.le (Real.exp_nonneg _)) (Real.sqrt_nonneg _))
      (sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg hnn hg_int]
  have hsub : (Set.univ \ {(0 : EuclideanSpace ℝ (Fin 3))}) ⊆
      Function.support (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (A * Real.exp (-Real.sqrt (m ^ 2 + ‖p‖ ^ 2) * Real.exp Φr / (kB * T_inf)) /
          Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) * ‖p‖ ^ 2) := by
    intro p hp
    have hp0 : p ≠ 0 := by simpa using hp
    simp only [Function.mem_support]
    have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hden_pos : 0 < Real.sqrt (m ^ 2 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hA.ne' (Real.exp_ne_zero _)) hden_pos.ne')
      (pow_ne_zero 2 hnorm_pos.ne')
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hvol_pos : 0 < volume (Metric.ball (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) 1) :=
    Metric.measure_ball_pos volume _ one_pos
  refine lt_of_lt_of_le hvol_pos (measure_mono fun p hp ↦ ?_)
  refine ⟨Set.mem_univ p, ?_⟩
  intro hp0
  rw [Set.mem_singleton_iff.mp hp0, Metric.mem_ball, dist_zero_left] at hp
  have hnorm2 : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Newtonian weak-field limit `c → ∞` of the Tolman--Oppenheimer--Volkoff equation. -/
theorem tov_tendsto_newtonian_weakField {G r ρ P M : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun c : ℝ ↦
        -(G * (ρ + P / c ^ 2) * (M + 4 * Real.pi * r ^ 3 * P / c ^ 2)) /
          (r ^ 2 * (1 - 2 * G * M / (r * c ^ 2))))
      Filter.atTop (nhds (-ρ * (G * M / r ^ 2))) := by
  have hsq : Filter.Tendsto (fun c : ℝ ↦ c ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have hP0 : Filter.Tendsto (fun c : ℝ ↦ P / c ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have h4P0 : Filter.Tendsto (fun c : ℝ ↦ 4 * Real.pi * r ^ 3 * P / c ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hrc2 : Filter.Tendsto (fun c : ℝ ↦ r * c ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hr hsq
  have hM0 : Filter.Tendsto (fun c : ℝ ↦ 2 * G * M / (r * c ^ 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hrc2
  have hnum : Filter.Tendsto
      (fun c : ℝ ↦ -(G * (ρ + P / c ^ 2) * (M + 4 * Real.pi * r ^ 3 * P / c ^ 2)))
      Filter.atTop (nhds (-(G * (ρ + 0) * (M + 0)))) :=
    (((tendsto_const_nhds.add hP0).const_mul G).mul (tendsto_const_nhds.add h4P0)).neg
  have hden : Filter.Tendsto
      (fun c : ℝ ↦ r ^ 2 * (1 - 2 * G * M / (r * c ^ 2)))
      Filter.atTop (nhds (r ^ 2 * (1 - 0))) :=
    (tendsto_const_nhds.sub hM0).const_mul (r ^ 2)
  have hden_ne : r ^ 2 * (1 - (0 : ℝ)) ≠ 0 := by
    have : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    simpa using this
  have hlim := hnum.div hden hden_ne
  convert hlim using 1
  field_simp [hr.ne']
  ring

/-- Newtonian weak-field limit `c → ∞` of `tovRHS` recovering `newtonianHydrostaticRHS`. -/
theorem tovRHS_tendsto_newtonianHydrostaticRHS {G r : ℝ} {ρ P : ℝ → ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun c : ℝ ↦ tovRHS G c ρ P r) Filter.atTop
      (nhds (newtonianHydrostaticRHS G ρ r)) := by
  have h := tov_tendsto_newtonian_weakField (G := G) (r := r) (ρ := ρ r) (P := P r)
    (M := enclosedMass ρ r) hr
  refine h.congr fun c ↦ ?_
  simp only [tovRHS_apply]
  congr 2
  ring

end

end Papers.arxiv_2511_08814
