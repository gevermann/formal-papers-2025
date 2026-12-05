module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Conservative, pressure-equilibrium-preserving discontinuous Galerkin method for
   compressible, multicomponent flows", arXiv:2501.12532, https://arxiv.org/abs/2501.12532.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12532/README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Thermally Perfect Multicomponent Euler Thermodynamics and State Calculus

Formalization of the multicomponent thermally perfect gas thermodynamics, conservative and
pressure-based Euler state vectors, convective fluxes, nonconservative pressure-evolution tensor,
and Appendix B total-energy state derivatives from Section 2, Section 3, and Appendix B of
`arXiv:2501.12532`.

## Main declarations

* `ThermallyPerfectMixture`, `ThermallyPerfectMixture.IsValid`: mixture molar masses, universal
  gas constant, reference temperature, formation enthalpies, and polynomial isobaric heat
  capacities.
* `momIdx`, `thermoIdx`, `specIdx`, `mkState`, `state_ext_iff`, `dotProduct_split`: canonical
  indexing and component splitting for `Fin (d + 1 + ns) → ℝ`.
* `densityOfConc`, `totalMolarConc`, `velocityOfState`, `tempOfPressState`,
  `internalEnergyOfPress`, `totalEnergyOfPress`, `pressToCons`, `consToPress`.
* `consConvectiveFluxOfP`, `consConvectiveFlux`, `pressConvectiveFlux`, `nonconsTensorP`,
  `nonconsTensorP_contract_eq`, `nonconsJumpP`, `nonconsJumpP_eq_zero_of_const_vel`.
* `dRhoUdP`, `dRhoUdC`, `dRhoUdRho`, `totalEnergyW`, `modifiedCorrZ`,
  `hasFDerivAt_internalEnergyOfPress`, `hasFDerivAt_totalEnergyOfPress`,
  `hasDerivAt_pressure_of_consDeriv`.
* `cpgMixture`, `gaussianWaveMixture`: monocomponent calorically perfect gas reduction and
  Section 4.1 two-species non-vacuity witness.

## Source correspondence

* Section 2, Section 3, and Appendix B of `PEP_journal_paper.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_12532

open MeasureTheory Polynomial

/-! ### Molar concentrations and thermally perfect multicomponent mixtures -/

/-- Total molar concentration `∑_i C_i`. -/
def totalMolarConc {ns : ℕ} (C : Fin ns → ℝ) : ℝ :=
  ∑ i : Fin ns, C i

theorem totalMolarConc_def {ns : ℕ} :
    totalMolarConc (ns := ns) = fun C ↦ ∑ i : Fin ns, C i := by rfl

@[simp, grind =]
theorem totalMolarConc_apply {ns : ℕ} (C : Fin ns → ℝ) :
    totalMolarConc C = ∑ i : Fin ns, C i := by rfl

/-- Mole fraction `X_i = C_i / ∑_j C_j`. -/
noncomputable def moleFractionOfConc {ns : ℕ} (C : Fin ns → ℝ) (i : Fin ns) : ℝ :=
  C i / totalMolarConc C

@[simp, grind =]
theorem moleFractionOfConc_apply {ns : ℕ} (C : Fin ns → ℝ) (i : Fin ns) :
    moleFractionOfConc C i = C i / totalMolarConc C := by rfl

/-- Parameter record for an `ns`-species thermally perfect ideal-gas mixture: species molar masses
`W_i`, universal gas constant `R^0`, reference temperature `T_ref`, species reference formation
enthalpies `h_{ref,i}`, and polynomial mass-specific isobaric heat capacities `c_{p,i}(T)`. -/
@[ext]
structure ThermallyPerfectMixture (ns : ℕ) where
  /-- Species molar masses `W_i`. -/
  molarMass : Fin ns → ℝ
  /-- Universal gas constant `R^0`. -/
  gasConst : ℝ
  /-- Thermodynamic reference temperature `T_ref`. -/
  refTemp : ℝ
  /-- Reference-state species formation enthalpies `h_{ref,i}`. -/
  refEnthalpy : Fin ns → ℝ
  /-- Polynomial mass-specific isobaric heat capacities `c_{p,i}(T)`. -/
  cpPoly : Fin ns → Polynomial ℝ

namespace ThermallyPerfectMixture

variable {ns : ℕ} (mix : ThermallyPerfectMixture ns)

/-- Physical validity of a thermally perfect mixture: strictly positive gas constant `R^0 > 0`
and strictly positive species molar masses `W_i > 0`. -/
def IsValid : Prop :=
  0 < mix.gasConst ∧ ∀ i : Fin ns, 0 < mix.molarMass i

@[simp, grind =]
theorem isValid_iff :
    mix.IsValid ↔ 0 < mix.gasConst ∧ ∀ i : Fin ns, 0 < mix.molarMass i := by rfl

/-- Species-specific gas constant `R_i = R^0 / W_i`. -/
noncomputable def speciesGasConst (i : Fin ns) : ℝ :=
  mix.gasConst / mix.molarMass i

theorem speciesGasConst_def (i : Fin ns) :
    mix.speciesGasConst i = mix.gasConst / mix.molarMass i := by rfl

@[simp, grind =]
theorem speciesGasConst_apply (i : Fin ns) :
    mix.speciesGasConst i = mix.gasConst / mix.molarMass i := by rfl

/-- Mass-specific isobaric heat capacity `c_{p,i}(T)` evaluated at temperature `T`. -/
noncomputable def speciesCp (i : Fin ns) (T : ℝ) : ℝ :=
  (mix.cpPoly i).eval T

theorem speciesCp_def (i : Fin ns) :
    mix.speciesCp i = fun T ↦ (mix.cpPoly i).eval T := by rfl

@[simp, grind =]
theorem speciesCp_apply (i : Fin ns) (T : ℝ) :
    mix.speciesCp i T = (mix.cpPoly i).eval T := by rfl

/-- Mass-specific isochoric heat capacity `c_{v,i}(T) = c_{p,i}(T) - R_i`. -/
noncomputable def speciesCv (i : Fin ns) (T : ℝ) : ℝ :=
  mix.speciesCp i T - mix.speciesGasConst i

theorem speciesCv_def (i : Fin ns) :
    mix.speciesCv i = fun T ↦ mix.speciesCp i T - mix.speciesGasConst i := by rfl

@[simp, grind =]
theorem speciesCv_apply (i : Fin ns) (T : ℝ) :
    mix.speciesCv i T = mix.speciesCp i T - mix.speciesGasConst i := by rfl

/-- Mass-specific enthalpy `h_i(T) = h_{ref,i} + ∫ τ in T_ref..T, c_{p,i}(τ) dτ`. -/
noncomputable def speciesEnthalpy (i : Fin ns) (T : ℝ) : ℝ :=
  mix.refEnthalpy i + ∫ τ in mix.refTemp..T, mix.speciesCp i τ

theorem speciesEnthalpy_def (i : Fin ns) :
    mix.speciesEnthalpy i =
      fun T ↦ mix.refEnthalpy i + ∫ τ in mix.refTemp..T, mix.speciesCp i τ := by rfl

@[simp, grind =]
theorem speciesEnthalpy_apply (i : Fin ns) (T : ℝ) :
    mix.speciesEnthalpy i T =
      mix.refEnthalpy i + ∫ τ in mix.refTemp..T, mix.speciesCp i τ := by rfl

/-- Mass-specific internal energy `u_i(T) = h_i(T) - R_i T` of the `i`-th species. -/
noncomputable def speciesInternalEnergy (i : Fin ns) (T : ℝ) : ℝ :=
  mix.speciesEnthalpy i T - mix.speciesGasConst i * T

theorem speciesInternalEnergy_def (i : Fin ns) :
    mix.speciesInternalEnergy i =
      fun T ↦ mix.speciesEnthalpy i T - mix.speciesGasConst i * T := by rfl

@[simp, grind =]
theorem speciesInternalEnergy_apply (i : Fin ns) (T : ℝ) :
    mix.speciesInternalEnergy i T = mix.speciesEnthalpy i T - mix.speciesGasConst i * T := by rfl

/-- Exact derivative of species enthalpy: `d h_i / dT = c_{p,i}(T)` for all `T : ℝ`. -/
theorem hasDerivAt_speciesEnthalpy (i : Fin ns) (T : ℝ) :
    HasDerivAt (mix.speciesEnthalpy i) (mix.speciesCp i T) T := by
  have hcont : Continuous (mix.speciesCp i) := by
    rw [speciesCp_def]
    exact (mix.cpPoly i).continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable (mix.speciesCp i) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hd : HasDerivAt (fun t ↦ ∫ τ in mix.refTemp..t, mix.speciesCp i τ)
      (mix.speciesCp i T) T :=
    intervalIntegral.integral_hasDerivAt_right (hint mix.refTemp T)
      (hcont.stronglyMeasurableAtFilter volume (nhds T)) hcont.continuousAt
  simpa only [speciesEnthalpy_def] using hd.const_add (mix.refEnthalpy i)

/-- Exact derivative of species internal energy: `d u_i / dT = c_{v,i}(T)` for all `T : ℝ`. -/
theorem hasDerivAt_speciesInternalEnergy (i : Fin ns) (T : ℝ) :
    HasDerivAt (mix.speciesInternalEnergy i) (mix.speciesCv i T) T := by
  have h1 := mix.hasDerivAt_speciesEnthalpy i T
  have h2 : HasDerivAt (fun t ↦ mix.speciesGasConst i * t) (mix.speciesGasConst i) T := by
    simpa using (hasDerivAt_id T).const_mul (mix.speciesGasConst i)
  simpa only [speciesInternalEnergy_def, speciesCv_apply] using h1.fun_sub h2

/-- Partial mass density `ρ_i = W_i C_i`. -/
def partialDensityOfConc (C : Fin ns → ℝ) (i : Fin ns) : ℝ :=
  mix.molarMass i * C i

@[simp, grind =]
theorem partialDensityOfConc_apply (C : Fin ns → ℝ) (i : Fin ns) :
    mix.partialDensityOfConc C i = mix.molarMass i * C i := by rfl

/-- Mixture mass density `ρ = ∑_i W_i C_i`. -/
def densityOfConc (C : Fin ns → ℝ) : ℝ :=
  ∑ i : Fin ns, mix.molarMass i * C i

theorem densityOfConc_def :
    mix.densityOfConc = fun C ↦ ∑ i : Fin ns, mix.molarMass i * C i := by rfl

@[simp, grind =]
theorem densityOfConc_apply (C : Fin ns → ℝ) :
    mix.densityOfConc C = ∑ i : Fin ns, mix.molarMass i * C i := by rfl

/-- Mass fraction `Y_i = ρ_i / ρ`. -/
noncomputable def massFractionOfConc (C : Fin ns → ℝ) (i : Fin ns) : ℝ :=
  mix.partialDensityOfConc C i / mix.densityOfConc C

@[simp, grind =]
theorem massFractionOfConc_apply (C : Fin ns → ℝ) (i : Fin ns) :
    mix.massFractionOfConc C i = mix.partialDensityOfConc C i / mix.densityOfConc C := by rfl

/-- Mixture molar mass `W̄ = ρ / ∑_i C_i`. -/
noncomputable def molarMassOfConc (C : Fin ns → ℝ) : ℝ :=
  mix.densityOfConc C / totalMolarConc C

@[simp, grind =]
theorem molarMassOfConc_apply (C : Fin ns → ℝ) :
    mix.molarMassOfConc C = mix.densityOfConc C / totalMolarConc C := by rfl

/-- Mixture specific gas constant `R = R^0 / W̄`. -/
noncomputable def specificGasConst (C : Fin ns → ℝ) : ℝ :=
  mix.gasConst / mix.molarMassOfConc C

@[simp, grind =]
theorem specificGasConst_apply (C : Fin ns → ℝ) :
    mix.specificGasConst C = mix.gasConst / mix.molarMassOfConc C := by rfl

/-- Ideal-gas equation of state `P = R^0 T ∑_i C_i`. -/
def idealGasPressure (C : Fin ns → ℝ) (T : ℝ) : ℝ :=
  mix.gasConst * T * totalMolarConc C

@[simp, grind =]
theorem idealGasPressure_apply (C : Fin ns → ℝ) (T : ℝ) :
    mix.idealGasPressure C T = mix.gasConst * T * totalMolarConc C := by rfl

/-- Ideal-gas equivalence `R^0 T ∑_i C_i = ρ R T` when `ρ ≠ 0` and `∑_i C_i ≠ 0`. -/
theorem idealGasPressure_eq_rho_mul_R_mul_T {C : Fin ns → ℝ} (hρ : mix.densityOfConc C ≠ 0)
    (hC : totalMolarConc C ≠ 0) (T : ℝ) :
    mix.idealGasPressure C T = mix.densityOfConc C * mix.specificGasConst C * T := by
  simp only [idealGasPressure_apply, specificGasConst_apply, molarMassOfConc_apply]
  field_simp [hρ, hC]

/-- Temperature recovered from pressure and species concentrations:
`T(P, C) = P / (R^0 ∑_i C_i)`. -/
noncomputable def tempFromPressure (C : Fin ns → ℝ) (P : ℝ) : ℝ :=
  P / (mix.gasConst * totalMolarConc C)

theorem tempFromPressure_def :
    mix.tempFromPressure = fun C P ↦ P / (mix.gasConst * totalMolarConc C) := by rfl

@[simp, grind =]
theorem tempFromPressure_apply (C : Fin ns → ℝ) (P : ℝ) :
    mix.tempFromPressure C P = P / (mix.gasConst * totalMolarConc C) := by rfl

/-- Mixture volumetric internal energy `ρ u = ∑_i W_i C_i u_i(T)`. -/
noncomputable def mixtureInternalEnergyDensity (C : Fin ns → ℝ) (T : ℝ) : ℝ :=
  ∑ i : Fin ns, mix.molarMass i * C i * mix.speciesInternalEnergy i T

theorem mixtureInternalEnergyDensity_def :
    mix.mixtureInternalEnergyDensity =
      fun C T ↦ ∑ i : Fin ns, mix.molarMass i * C i * mix.speciesInternalEnergy i T := by rfl

@[simp, grind =]
theorem mixtureInternalEnergyDensity_apply (C : Fin ns → ℝ) (T : ℝ) :
    mix.mixtureInternalEnergyDensity C T =
      ∑ i : Fin ns, mix.molarMass i * C i * mix.speciesInternalEnergy i T := by rfl

/-- Mixture volumetric isochoric heat capacity `ρ c_v = ∑_i W_i C_i c_{v,i}(T)`. -/
noncomputable def mixtureCvDensity (C : Fin ns → ℝ) (T : ℝ) : ℝ :=
  ∑ i : Fin ns, mix.molarMass i * C i * mix.speciesCv i T

theorem mixtureCvDensity_def :
    mix.mixtureCvDensity =
      fun C T ↦ ∑ i : Fin ns, mix.molarMass i * C i * mix.speciesCv i T := by rfl

@[simp, grind =]
theorem mixtureCvDensity_apply (C : Fin ns → ℝ) (T : ℝ) :
    mix.mixtureCvDensity C T =
      ∑ i : Fin ns, mix.molarMass i * C i * mix.speciesCv i T := by rfl

/-- Mixture volumetric internal energy as a function of `(C, P)`:
`ρ u(P, C) = ∑_i W_i C_i u_i(T(P, C))`. -/
noncomputable def internalEnergyOfPress (C : Fin ns → ℝ) (P : ℝ) : ℝ :=
  mix.mixtureInternalEnergyDensity C (mix.tempFromPressure C P)

theorem internalEnergyOfPress_def :
    mix.internalEnergyOfPress =
      fun C P ↦ mix.mixtureInternalEnergyDensity C (mix.tempFromPressure C P) := by rfl

@[simp, grind =]
theorem internalEnergyOfPress_apply (C : Fin ns → ℝ) (P : ℝ) :
    mix.internalEnergyOfPress C P =
      mix.mixtureInternalEnergyDensity C (mix.tempFromPressure C P) := by rfl

end ThermallyPerfectMixture

/-! ### State vector indexing `Fin (d + 1 + ns) → ℝ` -/

section StateIndexing

variable {d ns : ℕ}

/-- Embedding of spatial momentum component index `k : Fin d` into `Fin (d + 1 + ns)`. -/
def momIdx (k : Fin d) : Fin (d + 1 + ns) :=
  ⟨k.1, by omega⟩

/-- Index of the thermodynamic variable (`ρ e_t` or `P`) in `Fin (d + 1 + ns)`. -/
def thermoIdx : Fin (d + 1 + ns) :=
  ⟨d, by omega⟩

/-- Embedding of species concentration index `i : Fin ns` into `Fin (d + 1 + ns)`. -/
def specIdx (i : Fin ns) : Fin (d + 1 + ns) :=
  ⟨d + 1 + i.1, by omega⟩

@[simp]
theorem momIdx_inj {k₁ k₂ : Fin d} : momIdx (ns := ns) k₁ = momIdx k₂ ↔ k₁ = k₂ := by
  simp [momIdx, Fin.ext_iff]

@[simp]
theorem specIdx_inj {i₁ i₂ : Fin ns} : specIdx (d := d) i₁ = specIdx i₂ ↔ i₁ = i₂ := by
  simp [specIdx, Fin.ext_iff]

@[simp]
theorem momIdx_ne_thermoIdx (k : Fin d) : momIdx (ns := ns) k ≠ thermoIdx := by
  simp [momIdx, thermoIdx, Fin.ext_iff]; omega

@[simp]
theorem thermoIdx_ne_momIdx (k : Fin d) : thermoIdx (d := d) (ns := ns) ≠ momIdx k :=
  (momIdx_ne_thermoIdx k).symm

@[simp]
theorem momIdx_ne_specIdx (k : Fin d) (i : Fin ns) : momIdx k ≠ specIdx i := by
  simp [momIdx, specIdx, Fin.ext_iff]; omega

@[simp]
theorem specIdx_ne_momIdx (i : Fin ns) (k : Fin d) : specIdx i ≠ momIdx k :=
  (momIdx_ne_specIdx k i).symm

@[simp]
theorem thermoIdx_ne_specIdx (i : Fin ns) : thermoIdx (d := d) ≠ specIdx i := by
  simp [thermoIdx, specIdx, Fin.ext_iff]; omega

@[simp]
theorem specIdx_ne_thermoIdx (i : Fin ns) : specIdx (d := d) i ≠ thermoIdx :=
  (thermoIdx_ne_specIdx i).symm

/-- Construct a state vector `y : Fin (d + 1 + ns) → ℝ` from momentum, thermodynamic variable,
and species concentrations. -/
def mkState (d ns : ℕ) (mom : Fin d → ℝ) (th : ℝ) (conc : Fin ns → ℝ) :
    Fin (d + 1 + ns) → ℝ :=
  fun a ↦
    if h1 : a.1 < d then mom ⟨a.1, h1⟩
    else if h2 : a.1 = d then th
    else conc ⟨a.1 - (d + 1), by omega⟩

theorem mkState_def (d ns : ℕ) (mom : Fin d → ℝ) (th : ℝ) (conc : Fin ns → ℝ) :
    mkState d ns mom th conc = fun a ↦
      if h1 : a.1 < d then mom ⟨a.1, h1⟩
      else if h2 : a.1 = d then th
      else conc ⟨a.1 - (d + 1), by omega⟩ := by rfl

@[simp, grind =]
theorem mkState_momIdx (mom : Fin d → ℝ) (th : ℝ) (conc : Fin ns → ℝ) (k : Fin d) :
    mkState d ns mom th conc (momIdx k) = mom k := by
  simp [mkState_def, momIdx, k.isLt]

@[simp, grind =]
theorem mkState_thermoIdx (mom : Fin d → ℝ) (th : ℝ) (conc : Fin ns → ℝ) :
    mkState d ns mom th conc thermoIdx = th := by
  simp [mkState_def, thermoIdx]

@[simp, grind =]
theorem mkState_specIdx (mom : Fin d → ℝ) (th : ℝ) (conc : Fin ns → ℝ) (i : Fin ns) :
    mkState d ns mom th conc (specIdx i) = conc i := by
  have h1 : ¬ (d + 1 + i.1 < d) := by omega
  have h2 : d + 1 + i.1 ≠ d := by omega
  simp [mkState_def, specIdx, h1, h2]

/-- Componentwise extensionality for `Fin (d + 1 + ns) → ℝ`. -/
theorem state_ext_iff (y₁ y₂ : Fin (d + 1 + ns) → ℝ) :
    y₁ = y₂ ↔
      (∀ k : Fin d, y₁ (momIdx k) = y₂ (momIdx k)) ∧
        y₁ thermoIdx = y₂ thermoIdx ∧
        (∀ i : Fin ns, y₁ (specIdx i) = y₂ (specIdx i)) := by
  constructor
  · rintro rfl; exact ⟨fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩
  · rintro ⟨hm, hth, hs⟩
    ext a
    by_cases h1 : a.1 < d
    · exact hm ⟨a.1, h1⟩
    · by_cases h2 : a.1 = d
      · have ha : a = thermoIdx := Fin.ext h2
        rw [ha]; exact hth
      · have ha : a = specIdx ⟨a.1 - (d + 1), by omega⟩ := by
          ext; simp [specIdx]; omega
        rw [ha]; exact hs ⟨a.1 - (d + 1), by omega⟩

/-- Sum splitting over `Fin (d + 1 + ns)` into momentum, thermodynamic, and species parts. -/
theorem fin_sum_split (f : Fin (d + 1 + ns) → ℝ) :
    ∑ a : Fin (d + 1 + ns), f a =
      (∑ k : Fin d, f (momIdx k)) + f thermoIdx + ∑ i : Fin ns, f (specIdx i) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext rfl)
  · exact congrArg f (Fin.ext (by simp [thermoIdx]))
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg f (Fin.ext (by simp [specIdx]))

/-- Dot-product splitting on `Fin (d + 1 + ns) → ℝ`. -/
theorem dotProduct_split (u v : Fin (d + 1 + ns) → ℝ) :
    u ⬝ᵥ v =
      (∑ k : Fin d, u (momIdx k) * v (momIdx k)) +
        u thermoIdx * v thermoIdx +
        ∑ i : Fin ns, u (specIdx i) * v (specIdx i) :=
  fin_sum_split fun a ↦ u a * v a

/-- Momentum slice `ρ v : Fin d → ℝ` of a state vector. -/
def momentumVec (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) : ℝ :=
  y (momIdx k)

@[simp, grind =]
theorem momentumVec_apply (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    momentumVec y k = y (momIdx k) := by rfl

/-- Thermodynamic entry (`ρ e_t` or `P`) of a state vector. -/
def thermoComp (y : Fin (d + 1 + ns) → ℝ) : ℝ :=
  y thermoIdx

@[simp, grind =]
theorem thermoComp_apply (y : Fin (d + 1 + ns) → ℝ) :
    thermoComp y = y thermoIdx := by rfl

/-- Species molar concentration slice `C : Fin ns → ℝ` of a state vector. -/
def speciesConc (y : Fin (d + 1 + ns) → ℝ) (i : Fin ns) : ℝ :=
  y (specIdx i)

@[simp, grind =]
theorem speciesConc_apply (y : Fin (d + 1 + ns) → ℝ) (i : Fin ns) :
    speciesConc y i = y (specIdx i) := by rfl

theorem state_eq_mkState (y : Fin (d + 1 + ns) → ℝ) :
    y = mkState d ns (momentumVec y) (thermoComp y) (speciesConc y) := by
  rw [state_ext_iff]
  simp

/-- Mixture density `ρ(y) = ∑_i W_i C_i(y)` extracted from a state vector. -/
def densityOfState (mix : ThermallyPerfectMixture ns) (y : Fin (d + 1 + ns) → ℝ) : ℝ :=
  mix.densityOfConc (speciesConc y)

@[simp, grind =]
theorem densityOfState_apply (mix : ThermallyPerfectMixture ns) (y : Fin (d + 1 + ns) → ℝ) :
    densityOfState mix y = ∑ i : Fin ns, mix.molarMass i * y (specIdx i) := by rfl

/-- Fluid velocity `v_k = (ρ v_k) / ρ` extracted from a state vector. -/
noncomputable def velocityOfState (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) : ℝ :=
  y (momIdx k) / densityOfState mix y

@[simp, grind =]
theorem velocityOfState_apply (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    velocityOfState mix y k = y (momIdx k) / densityOfState mix y := by rfl

/-- Temperature `T(P, C) = P / (R^0 ∑_i C_i)` extracted from a pressure-based state vector. -/
noncomputable def tempOfPressState (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : ℝ :=
  mix.tempFromPressure (speciesConc y) (y thermoIdx)

@[simp, grind =]
theorem tempOfPressState_apply (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) :
    tempOfPressState mix y =
      y thermoIdx / (mix.gasConst * ∑ i : Fin ns, y (specIdx i)) := by rfl

/-- Kinetic energy density `(1 / (2 ρ)) ∑_k (ρ v_k)^2`. -/
noncomputable def kineticEnergyOfState (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : ℝ :=
  (1 / (2 * densityOfState mix y)) * ∑ k : Fin d, y (momIdx k) ^ 2

@[simp, grind =]
theorem kineticEnergyOfState_apply (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) :
    kineticEnergyOfState mix y =
      (1 / (2 * densityOfState mix y)) * ∑ k : Fin d, y (momIdx k) ^ 2 := by rfl

/-- Total energy `ρ e_t(y) = ρ u(P, C) + (1 / (2 ρ)) ∑_k (ρ v_k)^2` of a pressure-based state
vector `y = (ρ v, P, C)`. -/
noncomputable def totalEnergyOfPress (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : ℝ :=
  mix.internalEnergyOfPress (speciesConc y) (y thermoIdx) + kineticEnergyOfState mix y

theorem totalEnergyOfPress_def (mix : ThermallyPerfectMixture ns) :
    totalEnergyOfPress (d := d) mix = fun y ↦
      mix.internalEnergyOfPress (speciesConc y) (y thermoIdx) +
        kineticEnergyOfState mix y := by rfl

@[simp, grind =]
theorem totalEnergyOfPress_apply (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) :
    totalEnergyOfPress mix y =
      mix.internalEnergyOfPress (speciesConc y) (y thermoIdx) +
        kineticEnergyOfState mix y := by rfl

/-- Map from pressure-based state `y = (ρ v, P, C)` to conservative state `(ρ v, ρ e_t, C)`. -/
noncomputable def pressToCons (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : Fin (d + 1 + ns) → ℝ :=
  mkState d ns (momentumVec y) (totalEnergyOfPress mix y) (speciesConc y)

@[simp, grind =]
theorem pressToCons_apply (mix : ThermallyPerfectMixture ns) (y : Fin (d + 1 + ns) → ℝ) :
    pressToCons mix y =
      mkState d ns (momentumVec y) (totalEnergyOfPress mix y) (speciesConc y) := by rfl

/-- Map from conservative state `(ρ v, ρ e_t, C)` and pressure `P` to pressure-based state. -/
def consToPress (P : ℝ) (y : Fin (d + 1 + ns) → ℝ) : Fin (d + 1 + ns) → ℝ :=
  mkState d ns (momentumVec y) P (speciesConc y)

@[simp, grind =]
theorem consToPress_apply (P : ℝ) (y : Fin (d + 1 + ns) → ℝ) :
    consToPress (d := d) (ns := ns) P y =
      mkState d ns (momentumVec y) P (speciesConc y) := by rfl

/-- Admissibility of a pressure-based state: `ρ > 0`, `∑_i C_i > 0`, `C_i ≥ 0`, `P > 0`,
and `ρ c_v > 0`. -/
noncomputable def IsPhysicalPressState (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : Prop :=
  0 < densityOfState mix y ∧
    0 < totalMolarConc (speciesConc y) ∧
    (∀ i : Fin ns, 0 ≤ y (specIdx i)) ∧
    0 < y thermoIdx ∧
    0 < mix.mixtureCvDensity (speciesConc y) (tempOfPressState mix y)

@[simp, grind =]
theorem isPhysicalPressState_iff (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) :
    IsPhysicalPressState mix y ↔
      0 < densityOfState mix y ∧
        0 < totalMolarConc (speciesConc y) ∧
        (∀ i : Fin ns, 0 ≤ y (specIdx i)) ∧
        0 < y thermoIdx ∧
        0 < mix.mixtureCvDensity (speciesConc y) (tempOfPressState mix y) := by rfl

/-- Kinetic energy equals `(ρ / 2) ∑_k v_k^2` whenever `ρ ≠ 0`. -/
theorem kineticEnergyOfState_eq_half_rho_sum_vel_sq {mix : ThermallyPerfectMixture ns}
    {y : Fin (d + 1 + ns) → ℝ} (hρ : densityOfState mix y ≠ 0) :
    kineticEnergyOfState mix y =
      (densityOfState mix y / 2) * ∑ k : Fin d, velocityOfState mix y k ^ 2 := by
  simp only [kineticEnergyOfState_apply, velocityOfState_apply, div_pow, ← Finset.sum_div]
  field_simp [hρ]

/-- Linearity of `densityOfState` in the state vector. -/
theorem densityOfState_add (mix : ThermallyPerfectMixture ns) (y₁ y₂ : Fin (d + 1 + ns) → ℝ) :
    densityOfState mix (y₁ + y₂) = densityOfState mix y₁ + densityOfState mix y₂ := by
  simp only [densityOfState_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem densityOfState_smul (mix : ThermallyPerfectMixture ns) (a : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) :
    densityOfState mix (a • y) = a * densityOfState mix y := by
  simp only [densityOfState_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem densityOfState_sub (mix : ThermallyPerfectMixture ns) (y₁ y₂ : Fin (d + 1 + ns) → ℝ) :
    densityOfState mix (y₁ - y₂) = densityOfState mix y₁ - densityOfState mix y₂ := by
  simp only [densityOfState_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem densityOfState_mkState (mix : ThermallyPerfectMixture ns) (mom : Fin d → ℝ) (th : ℝ)
    (conc : Fin ns → ℝ) :
    densityOfState mix (mkState d ns mom th conc) = mix.densityOfConc conc := by
  simp [densityOfState]

/-- Velocity equality on a linear combination of states with equal velocity `v₀`. -/
theorem velocityOfState_const_eq {mix : ThermallyPerfectMixture ns} {y : Fin (d + 1 + ns) → ℝ}
    {v₀ : Fin d → ℝ} (hρ : densityOfState mix y ≠ 0) :
    velocityOfState mix y = v₀ ↔ ∀ k : Fin d, y (momIdx k) = densityOfState mix y * v₀ k := by
  constructor
  · intro hv k
    have hvk := congrFun hv k
    rw [velocityOfState_apply, div_eq_iff hρ] at hvk
    simpa [mul_comm] using hvk
  · intro hm
    ext k
    rw [velocityOfState_apply, hm k, mul_div_cancel_left₀ _ hρ]

end StateIndexing

/-! ### Convective fluxes and nonconservative pressure tensor -/

section FluxesAndTensor

variable {d ns : ℕ}

/-- `k`-th spatial convective flux for the conservative multicomponent Euler system given any
pressure `P` (model-independent form used in Lemma 1 and Remark L505–508):
`F_k(y) = (ρ v_k v_1 + P δ_{k1}, ..., v_k (ρ e_t + P), v_k C_1, ..., v_k C_{n_s})`. -/
noncomputable def consConvectiveFluxOfP (mix : ThermallyPerfectMixture ns) (P : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) : Fin (d + 1 + ns) → ℝ :=
  let v := velocityOfState mix y
  mkState d ns
    (fun j ↦ y (momIdx k) * v j + if k = j then P else 0)
    (v k * (y thermoIdx + P))
    (fun i ↦ v k * y (specIdx i))

@[simp, grind =]
theorem consConvectiveFluxOfP_momIdx (mix : ThermallyPerfectMixture ns) (P : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k j : Fin d) :
    consConvectiveFluxOfP mix P y k (momIdx j) =
      y (momIdx k) * velocityOfState mix y j + if k = j then P else 0 := by
  simp [consConvectiveFluxOfP]

@[simp, grind =]
theorem consConvectiveFluxOfP_thermoIdx (mix : ThermallyPerfectMixture ns) (P : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    consConvectiveFluxOfP mix P y k thermoIdx =
      velocityOfState mix y k * (y thermoIdx + P) := by
  simp [consConvectiveFluxOfP]

@[simp, grind =]
theorem consConvectiveFluxOfP_specIdx (mix : ThermallyPerfectMixture ns) (P : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) (i : Fin ns) :
    consConvectiveFluxOfP mix P y k (specIdx i) =
      velocityOfState mix y k * y (specIdx i) := by
  simp [consConvectiveFluxOfP]

/-- `k`-th spatial convective flux for the pressure-based multicomponent Euler system:
`F_k(y) = (ρ v_k v_1 + P δ_{k1}, ..., P v_k, v_k C_1, ..., v_k C_{n_s})`. -/
noncomputable def pressConvectiveFlux (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) : Fin (d + 1 + ns) → ℝ :=
  let v := velocityOfState mix y
  mkState d ns
    (fun j ↦ y (momIdx k) * v j + if k = j then y thermoIdx else 0)
    (y thermoIdx * v k)
    (fun i ↦ v k * y (specIdx i))

@[simp, grind =]
theorem pressConvectiveFlux_momIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k j : Fin d) :
    pressConvectiveFlux mix y k (momIdx j) =
      y (momIdx k) * velocityOfState mix y j + if k = j then y thermoIdx else 0 := by
  simp [pressConvectiveFlux]

@[simp, grind =]
theorem pressConvectiveFlux_thermoIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    pressConvectiveFlux mix y k thermoIdx = y thermoIdx * velocityOfState mix y k := by
  simp [pressConvectiveFlux]

@[simp, grind =]
theorem pressConvectiveFlux_specIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) (i : Fin ns) :
    pressConvectiveFlux mix y k (specIdx i) = velocityOfState mix y k * y (specIdx i) := by
  simp [pressConvectiveFlux]

/-- Total-energy convective flux component `F_{ρ e_t, k} = v_k (ρ e_t(y) + P)` evaluated from a
pressure-based state `y`. -/
noncomputable def pressTotalEnergyFlux (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) : ℝ :=
  velocityOfState mix y k * (totalEnergyOfPress mix y + y thermoIdx)

@[simp, grind =]
theorem pressTotalEnergyFlux_apply (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    pressTotalEnergyFlux mix y k =
      velocityOfState mix y k * (totalEnergyOfPress mix y + y thermoIdx) := by rfl

/-- `k`-th spatial component of the nonzero pressure row `B_{P,k}(y)` of the nonconservative
tensor `B(y)`:
`B_{P,k}(y) = ((ρ c^2 - P) / ρ) (δ_{k1}, ..., δ_{kd}, 0, -W_1 v_k, ..., -W_{n_s} v_k)^T`. -/
noncomputable def nonconsTensorP (mix : ThermallyPerfectMixture ns) (cSq : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) : Fin (d + 1 + ns) → ℝ :=
  let ρ := densityOfState mix y
  let v := velocityOfState mix y
  let coeff := (ρ * cSq - y thermoIdx) / ρ
  mkState d ns
    (fun j ↦ coeff * if k = j then 1 else 0)
    0
    (fun i ↦ coeff * (-mix.molarMass i * v k))

@[simp, grind =]
theorem nonconsTensorP_momIdx (mix : ThermallyPerfectMixture ns) (cSq : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k j : Fin d) :
    nonconsTensorP mix cSq y k (momIdx j) =
      ((densityOfState mix y * cSq - y thermoIdx) / densityOfState mix y) *
        if k = j then 1 else 0 := by
  simp [nonconsTensorP]

@[simp, grind =]
theorem nonconsTensorP_thermoIdx (mix : ThermallyPerfectMixture ns) (cSq : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    nonconsTensorP mix cSq y k thermoIdx = 0 := by
  simp [nonconsTensorP]

@[simp, grind =]
theorem nonconsTensorP_specIdx (mix : ThermallyPerfectMixture ns) (cSq : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) (i : Fin ns) :
    nonconsTensorP mix cSq y k (specIdx i) =
      ((densityOfState mix y * cSq - y thermoIdx) / densityOfState mix y) *
        (-mix.molarMass i * velocityOfState mix y k) := by
  simp [nonconsTensorP]

/-- Exact contraction identity `B_P(y) : ∇y = (ρ c^2 - P) ∇·v` (Section 3, eq. L641). -/
theorem nonconsTensorP_contract_eq (mix : ThermallyPerfectMixture ns) (cSq : ℝ)
    {y : Fin (d + 1 + ns) → ℝ} (hρ : densityOfState mix y ≠ 0)
    {dy : Fin d → Fin (d + 1 + ns) → ℝ} {dv : Fin d → Fin d → ℝ}
    (hmom : ∀ k j : Fin d,
      dy k (momIdx j) =
        (∑ i : Fin ns, mix.molarMass i * dy k (specIdx i)) * velocityOfState mix y j +
          densityOfState mix y * dv k j) :
    (∑ k : Fin d, nonconsTensorP mix cSq y k ⬝ᵥ dy k) =
      (densityOfState mix y * cSq - y thermoIdx) * ∑ k : Fin d, dv k k := by
  have hterm : ∀ k : Fin d,
      nonconsTensorP mix cSq y k ⬝ᵥ dy k =
        (densityOfState mix y * cSq - y thermoIdx) * dv k k := by
    intro k
    rw [dotProduct_split]
    simp only [nonconsTensorP_momIdx, nonconsTensorP_thermoIdx, nonconsTensorP_specIdx,
      zero_mul, add_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [hmom k k]
    set ρ := densityOfState mix y
    set coeff := (ρ * cSq - y thermoIdx) / ρ
    set dρ := ∑ i : Fin ns, mix.molarMass i * dy k (specIdx i)
    have hspec : (∑ i : Fin ns, coeff * (-mix.molarMass i * velocityOfState mix y k) *
        dy k (specIdx i)) = -coeff * velocityOfState mix y k * dρ := by
      simp only [dρ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hspec]
    have hc : coeff * (dρ * velocityOfState mix y k + ρ * dv k k) +
        (-coeff * velocityOfState mix y k * dρ) = (coeff * ρ) * dv k k := by ring
    rw [hc, div_mul_cancel₀ _ hρ]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Differential version of `B_P(y) : ∇y = (ρ c^2 - P) ∇·v` for a differentiable field
`y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ`. -/
theorem nonconsTensorP_fderiv_contract_eq (mix : ThermallyPerfectMixture ns) (cSq : ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hy : DifferentiableAt ℝ y x)
    (hρ : densityOfState mix (y x) ≠ 0) :
    (∑ k : Fin d,
      nonconsTensorP mix cSq (y x) k ⬝ᵥ fderiv ℝ y x (EuclideanSpace.single k 1)) =
      (densityOfState mix (y x) * cSq - y x thermoIdx) *
        ∑ k : Fin d, fderiv ℝ (fun z ↦ velocityOfState mix (y z) k) x
          (EuclideanSpace.single k 1) := by
  let dy : Fin d → Fin (d + 1 + ns) → ℝ :=
    fun k ↦ fderiv ℝ y x (EuclideanSpace.single k 1)
  let dv : Fin d → Fin d → ℝ :=
    fun k j ↦ fderiv ℝ (fun z ↦ velocityOfState mix (y z) j) x (EuclideanSpace.single k 1)
  have hmom : ∀ k j : Fin d,
      dy k (momIdx j) =
        (∑ i : Fin ns, mix.molarMass i * dy k (specIdx i)) * velocityOfState mix (y x) j +
          densityOfState mix (y x) * dv k j := by
    intro k j
    have hyc : ∀ a : Fin (d + 1 + ns), DifferentiableAt ℝ (fun z ↦ y z a) x :=
      fun a ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).differentiableAt.comp x hy
    have hdρ : HasFDerivAt (fun z ↦ densityOfState mix (y z))
        (∑ i : Fin ns, mix.molarMass i • fderiv ℝ (fun z ↦ y z (specIdx i)) x) x := by
      have hs : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin ns, mix.molarMass i • y z (specIdx i))
          (∑ i : Fin ns, mix.molarMass i • fderiv ℝ (fun z ↦ y z (specIdx i)) x) x :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((hyc (specIdx i)).hasFDerivAt).const_smul (mix.molarMass i)
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [densityOfState_apply])
    have hdv : DifferentiableAt ℝ (fun z ↦ velocityOfState mix (y z) j) x := by
      have hinv : DifferentiableAt ℝ (fun z ↦ (densityOfState mix (y z))⁻¹) x :=
        hdρ.differentiableAt.fun_inv hρ
      simpa only [velocityOfState_apply, div_eq_mul_inv] using (hyc (momIdx j)).fun_mul hinv
    have hprod := hdρ.fun_mul hdv.hasFDerivAt
    have hev : (fun z ↦ densityOfState mix (y z) * velocityOfState mix (y z) j) =ᶠ[nhds x]
        fun z ↦ y z (momIdx j) := by
      have hne : ∀ᶠ z in nhds x, densityOfState mix (y z) ≠ 0 :=
        hdρ.continuousAt.eventually_ne hρ
      filter_upwards [hne] with z hz
      exact mul_div_cancel₀ _ hz
    have hmomF := hprod.congr_of_eventuallyEq hev.symm
    have heqF := hmomF.unique (hyc (momIdx j)).hasFDerivAt
    have happ := DFunLike.congr_fun heqF (EuclideanSpace.single k 1)
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul] at happ
    have hdy_mom : dy k (momIdx j) =
        fderiv ℝ (fun z ↦ y z (momIdx j)) x (EuclideanSpace.single k 1) := by
      have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (momIdx j)).hasFDerivAt.comp x hy.hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦ y z (momIdx j)) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (momIdx j) ∘SL fderiv ℝ y x at hc
      rw [hc]
      rfl
    have hdy_spec : ∀ i : Fin ns, dy k (specIdx i) =
        fderiv ℝ (fun z ↦ y z (specIdx i)) x (EuclideanSpace.single k 1) := by
      intro i
      have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (specIdx i)).hasFDerivAt.comp x hy.hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦ y z (specIdx i)) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i) ∘SL fderiv ℝ y x at hc
      rw [hc]
      rfl
    rw [hdy_mom, ← happ]
    simp_rw [hdy_spec]
    ring
  exact nonconsTensorP_contract_eq mix cSq hρ hmom

/-- Nonconservative pressure jump term
`D_P(y^+, y^-, n) = (1/2) (B_P · n)|_{{{y}}} · (y^- - y^+)`. -/
noncomputable def nonconsJumpP (mix : ThermallyPerfectMixture ns) (cSqAvg : ℝ)
    (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let yAvg := (1 / 2 : ℝ) • (yPlus + yMinus)
  (1 / 2 : ℝ) * ∑ k : Fin d, n k * (nonconsTensorP mix cSqAvg yAvg k ⬝ᵥ (yMinus - yPlus))

theorem nonconsJumpP_def (mix : ThermallyPerfectMixture ns) (cSqAvg : ℝ)
    (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    nonconsJumpP mix cSqAvg yPlus yMinus n =
      (1 / 2 : ℝ) *
        ∑ k : Fin d, n k *
          (nonconsTensorP mix cSqAvg ((1 / 2 : ℝ) • (yPlus + yMinus)) k ⬝ᵥ
            (yMinus - yPlus)) := by rfl

/-- Under constant velocity `v^+ = v^- = v₀`, the averaged state satisfies `v({{y}}) = v₀` and the
nonconservative jump `D_P(y^+, y^-, n)` vanishes identically (Section 3.1, eq. L694–703). -/
theorem nonconsJumpP_eq_zero_of_const_vel (mix : ThermallyPerfectMixture ns) (cSqAvg : ℝ)
    {yPlus yMinus : Fin (d + 1 + ns) → ℝ} {v₀ : Fin d → ℝ}
    (hvPlus : ∀ k : Fin d, yPlus (momIdx k) = densityOfState mix yPlus * v₀ k)
    (hvMinus : ∀ k : Fin d, yMinus (momIdx k) = densityOfState mix yMinus * v₀ k)
    (hρAvg : densityOfState mix ((1 / 2 : ℝ) • (yPlus + yMinus)) ≠ 0)
    (n : EuclideanSpace ℝ (Fin d)) :
    nonconsJumpP mix cSqAvg yPlus yMinus n = 0 := by
  rw [nonconsJumpP_def]
  set yAvg := (1 / 2 : ℝ) • (yPlus + yMinus)
  have hvAvg : ∀ k : Fin d, velocityOfState mix yAvg k = v₀ k := by
    intro k
    have hm : yAvg (momIdx k) = densityOfState mix yAvg * v₀ k := by
      simp only [yAvg, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hvPlus k, hvMinus k,
        densityOfState_smul, densityOfState_add]
      ring
    rw [velocityOfState_apply, hm, mul_div_cancel_left₀ _ hρAvg]
  have hterm : ∀ k : Fin d,
      nonconsTensorP mix cSqAvg yAvg k ⬝ᵥ (yMinus - yPlus) = 0 := by
    intro k
    rw [dotProduct_split]
    simp only [nonconsTensorP_momIdx, nonconsTensorP_thermoIdx, nonconsTensorP_specIdx,
      hvAvg k, zero_mul, add_zero, Pi.sub_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hvMinus k, hvPlus k]
    set coeff := (densityOfState mix yAvg * cSqAvg - yAvg thermoIdx) / densityOfState mix yAvg
    have hspec : (∑ i : Fin ns, coeff * (-mix.molarMass i * v₀ k) *
        (yMinus (specIdx i) - yPlus (specIdx i))) =
        -coeff * v₀ k * (densityOfState mix yMinus - densityOfState mix yPlus) := by
      simp only [densityOfState_apply]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hspec]
    ring
  simp [hterm]

end FluxesAndTensor

/-! ### Appendix B: Derivatives of total energy and pressure evolution -/

section TotalEnergyDerivatives

variable {d ns : ℕ}

/-- Partial derivative `(∂(ρ u)/∂P)_{C_i} = ρ c_v / (R^0 ∑_i C_i)`. -/
noncomputable def dRhoUdP (mix : ThermallyPerfectMixture ns)
    (C : Fin ns → ℝ) (P : ℝ) : ℝ :=
  mix.mixtureCvDensity C (mix.tempFromPressure C P) / (mix.gasConst * totalMolarConc C)

@[simp, grind =]
theorem dRhoUdP_apply (mix : ThermallyPerfectMixture ns) (C : Fin ns → ℝ) (P : ℝ) :
    dRhoUdP mix C P =
      mix.mixtureCvDensity C (mix.tempFromPressure C P) / (mix.gasConst * totalMolarConc C) := by
  rfl

/-- Partial derivative
`(∂(ρ u)/∂C_i)_{P, C_{j≠i}} = W_i u_i - ρ c_v P / (R^0 (∑_j C_j)^2)`. -/
noncomputable def dRhoUdC (mix : ThermallyPerfectMixture ns)
    (C : Fin ns → ℝ) (P : ℝ) (i : Fin ns) : ℝ :=
  mix.molarMass i * mix.speciesInternalEnergy i (mix.tempFromPressure C P) -
    mix.mixtureCvDensity C (mix.tempFromPressure C P) * P /
      (mix.gasConst * totalMolarConc C ^ 2)

@[simp, grind =]
theorem dRhoUdC_apply (mix : ThermallyPerfectMixture ns) (C : Fin ns → ℝ) (P : ℝ) (i : Fin ns) :
    dRhoUdC mix C P i =
      mix.molarMass i * mix.speciesInternalEnergy i (mix.tempFromPressure C P) -
        mix.mixtureCvDensity C (mix.tempFromPressure C P) * P /
          (mix.gasConst * totalMolarConc C ^ 2) := by rfl

/-- Partial derivative with respect to partial density:
`(∂(ρ u)/∂ρ_i)_{P, ρ_{j≠i}} = (1 / W_i) (∂(ρ u)/∂C_i)_{P, C_{j≠i}}`. -/
noncomputable def dRhoUdRho (mix : ThermallyPerfectMixture ns)
    (C : Fin ns → ℝ) (P : ℝ) (i : Fin ns) : ℝ :=
  dRhoUdC mix C P i / mix.molarMass i

@[simp, grind =]
theorem dRhoUdRho_apply (mix : ThermallyPerfectMixture ns) (C : Fin ns → ℝ) (P : ℝ)
    (i : Fin ns) :
    dRhoUdRho mix C P i = dRhoUdC mix C P i / mix.molarMass i := by rfl

/-- `w = ∂(ρ e_t)/∂y` in pressure-based variables `y = (ρ v, P, C)`
(eq. `eq:total-energy-derivative`, L752 and Appendix B L1864). -/
noncomputable def totalEnergyW (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : Fin (d + 1 + ns) → ℝ :=
  let v := velocityOfState mix y
  let C := speciesConc y
  let P := y thermoIdx
  let vSq := ∑ k : Fin d, v k ^ 2
  mkState d ns
    v
    (dRhoUdP mix C P)
    (fun i ↦ dRhoUdC mix C P i - (mix.molarMass i / 2) * vSq)

theorem totalEnergyW_def (mix : ThermallyPerfectMixture ns) :
    totalEnergyW (d := d) mix = fun y ↦
      let v := velocityOfState mix y
      let C := speciesConc y
      let P := y thermoIdx
      let vSq := ∑ k : Fin d, v k ^ 2
      mkState d ns
        v
        (dRhoUdP mix C P)
        (fun i ↦ dRhoUdC mix C P i - (mix.molarMass i / 2) * vSq) := by rfl

@[simp, grind =]
theorem totalEnergyW_momIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    totalEnergyW mix y (momIdx k) = velocityOfState mix y k := by
  simp [totalEnergyW_def]

@[simp, grind =]
theorem totalEnergyW_thermoIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) :
    totalEnergyW mix y thermoIdx = dRhoUdP mix (speciesConc y) (y thermoIdx) := by
  simp [totalEnergyW_def]

@[simp, grind =]
theorem totalEnergyW_specIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (i : Fin ns) :
    totalEnergyW mix y (specIdx i) =
      dRhoUdC mix (speciesConc y) (y thermoIdx) i -
        (mix.molarMass i / 2) * ∑ k : Fin d, velocityOfState mix y k ^ 2 := by
  simp [totalEnergyW_def]

/-- Modified correction variable vector `z` (eq. `eq:correction-variables-new`, L981–983):
`z = (v_1 ∑_i W_i ∂(ρe_t)/∂C_i, ..., v_d ∑_i W_i ∂(ρe_t)/∂C_i, P,
∂(ρe_t)/∂C_1, ..., ∂(ρe_t)/∂C_{n_s})`. -/
noncomputable def modifiedCorrZ (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) : Fin (d + 1 + ns) → ℝ :=
  let w := totalEnergyW mix y
  let wC := fun i : Fin ns ↦ w (specIdx i)
  let weightSum := ∑ i : Fin ns, mix.molarMass i * wC i
  mkState d ns
    (fun k ↦ velocityOfState mix y k * weightSum)
    (y thermoIdx)
    wC

theorem modifiedCorrZ_def (mix : ThermallyPerfectMixture ns) :
    modifiedCorrZ (d := d) mix = fun y ↦
      let w := totalEnergyW mix y
      let wC := fun i : Fin ns ↦ w (specIdx i)
      let weightSum := ∑ i : Fin ns, mix.molarMass i * wC i
      mkState d ns
        (fun k ↦ velocityOfState mix y k * weightSum)
        (y thermoIdx)
        wC := by rfl

@[simp, grind =]
theorem modifiedCorrZ_momIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (k : Fin d) :
    modifiedCorrZ mix y (momIdx k) =
      velocityOfState mix y k *
        ∑ i : Fin ns, mix.molarMass i * totalEnergyW mix y (specIdx i) := by
  simp [modifiedCorrZ_def]

@[simp, grind =]
theorem modifiedCorrZ_thermoIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) :
    modifiedCorrZ mix y thermoIdx = y thermoIdx := by
  simp [modifiedCorrZ_def]

@[simp, grind =]
theorem modifiedCorrZ_specIdx (mix : ThermallyPerfectMixture ns)
    (y : Fin (d + 1 + ns) → ℝ) (i : Fin ns) :
    modifiedCorrZ mix y (specIdx i) = totalEnergyW mix y (specIdx i) := by
  simp [modifiedCorrZ_def]

/-- Continuous linear map `(Fin m → ℝ) →L[ℝ] ℝ` given by dot product `dy ↦ w ⬝ᵥ dy`. -/
def dotProductCLM {m : ℕ} (w : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ a : Fin m, w a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a

@[simp, grind =]
theorem dotProductCLM_apply {m : ℕ} (w dy : Fin m → ℝ) :
    dotProductCLM w dy = w ⬝ᵥ dy := by
  simp [dotProductCLM, dotProduct]

/-- Appendix B temperature Fréchet derivative: `T(y) = P / (R^0 ∑_j C_j)` has Fréchet derivative
`δT = (1 / (R^0 ∑ C)) δP - (P / (R^0 (∑ C)^2)) ∑_i δC_i`. -/
theorem hasFDerivAt_tempOfPressState {mix : ThermallyPerfectMixture ns}
    {y : Fin (d + 1 + ns) → ℝ} (hR : mix.gasConst ≠ 0)
    (hC : totalMolarConc (speciesConc y) ≠ 0) :
    HasFDerivAt (tempOfPressState (d := d) mix)
      (dotProductCLM (mkState d ns 0
        (1 / (mix.gasConst * totalMolarConc (speciesConc y)))
        (fun _ ↦ -(y thermoIdx) / (mix.gasConst * totalMolarConc (speciesConc y) ^ 2)))) y := by
  have hp : HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦ z thermoIdx)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) thermoIdx) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) thermoIdx).hasFDerivAt
  have hsum : HasFDerivAt
      (fun z : Fin (d + 1 + ns) → ℝ ↦ mix.gasConst * ∑ i : Fin ns, z (specIdx i))
      (mix.gasConst • ∑ i : Fin ns,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i)) y := by
    have hs : HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦ ∑ i : Fin ns, z (specIdx i))
        (∑ i : Fin ns, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i)) y :=
      HasFDerivAt.fun_sum fun i _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i)).hasFDerivAt
    exact (hs.const_smul mix.gasConst).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp)
  have hden : mix.gasConst * ∑ i : Fin ns, y (specIdx i) ≠ 0 :=
    mul_ne_zero hR (by simpa [totalMolarConc_apply, speciesConc_apply] using hC)
  have hinv := (hasFDerivAt_inv hden).comp y hsum
  refine ((hp.fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp only [Function.comp_def, tempOfPressState_apply, div_eq_mul_inv])).congr_fderiv ?_
  ext dy
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, dotProductCLM_apply, dotProduct_split, mkState_momIdx, mkState_thermoIdx,
    mkState_specIdx, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    totalMolarConc_apply, speciesConc_apply, Function.comp_def]
  simp only [mul_neg, ← Finset.mul_sum]
  field_simp [hR, hC]
  ring

/-- Appendix B internal energy Fréchet derivative: `ρ u(P, C)` has exact Fréchet derivative
`(∂(ρu)/∂P)_C δP + ∑_i (∂(ρu)/∂C_i)_{P,C_{j≠i}} δC_i`. -/
theorem hasFDerivAt_internalEnergyOfPress {mix : ThermallyPerfectMixture ns}
    {y : Fin (d + 1 + ns) → ℝ} (hR : mix.gasConst ≠ 0)
    (hC : totalMolarConc (speciesConc y) ≠ 0) :
    HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦
        mix.internalEnergyOfPress (speciesConc z) (z thermoIdx))
      (dotProductCLM (mkState d ns 0
        (dRhoUdP mix (speciesConc y) (y thermoIdx))
        (dRhoUdC mix (speciesConc y) (y thermoIdx)))) y := by
  have hT := hasFDerivAt_tempOfPressState (d := d) hR hC (y := y)
  have hterm : ∀ i : Fin ns, HasFDerivAt
      (fun z : Fin (d + 1 + ns) → ℝ ↦
        mix.molarMass i * z (specIdx i) * mix.speciesInternalEnergy i (tempOfPressState mix z))
      ((mix.molarMass i * mix.speciesInternalEnergy i (tempOfPressState mix y)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i) +
        (mix.molarMass i * y (specIdx i) * mix.speciesCv i (tempOfPressState mix y)) •
          (dotProductCLM (mkState d ns 0
            (1 / (mix.gasConst * totalMolarConc (speciesConc y)))
            (fun _ ↦
              -(y thermoIdx) / (mix.gasConst * totalMolarConc (speciesConc y) ^ 2))))) y := by
    intro i
    have hci : HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦ mix.molarMass i * z (specIdx i))
        (mix.molarMass i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (specIdx i)).hasFDerivAt.const_smul
        (mix.molarMass i)
    have hui : HasFDerivAt
        (fun z : Fin (d + 1 + ns) → ℝ ↦ mix.speciesInternalEnergy i (tempOfPressState mix z))
        (mix.speciesCv i (tempOfPressState mix y) •
          (dotProductCLM (mkState d ns 0
            (1 / (mix.gasConst * totalMolarConc (speciesConc y)))
            (fun _ ↦ -(y thermoIdx) / (mix.gasConst * totalMolarConc (speciesConc y) ^ 2))))) y :=
      (mix.hasDerivAt_speciesInternalEnergy i (tempOfPressState mix y)).comp_hasFDerivAt y hT
    convert hci.fun_mul hui using 1
    ext dy
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin ns) _ ↦ hterm i
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp [ThermallyPerfectMixture.internalEnergyOfPress_apply,
      ThermallyPerfectMixture.mixtureInternalEnergyDensity_apply,
      tempOfPressState_apply])).congr_fderiv ?_
  ext dy
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProductCLM_apply, dotProduct_split,
    mkState_momIdx, mkState_thermoIdx, mkState_specIdx, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, dRhoUdP_apply, dRhoUdC_apply,
    ThermallyPerfectMixture.mixtureCvDensity_apply, tempOfPressState_apply,
    totalMolarConc_apply, speciesConc_apply, Finset.sum_add_distrib]
  set S := ∑ i : Fin ns, mix.molarMass i * mix.speciesCv i
    (y thermoIdx / (mix.gasConst * ∑ j : Fin ns, y (specIdx j))) * y (specIdx i)
  have hS : S = ∑ i : Fin ns, mix.molarMass i * y (specIdx i) *
      mix.speciesCv i (y thermoIdx / (mix.gasConst * ∑ j : Fin ns, y (specIdx j))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hCv : (∑ i : Fin ns, mix.molarMass i * y (specIdx i) *
      mix.speciesCv i (mix.tempFromPressure (speciesConc y) (y thermoIdx))) = S := by
    rw [hS]
    simp [ThermallyPerfectMixture.tempFromPressure_apply]
  have hL1 : (∑ x : Fin ns, mix.molarMass x * y (specIdx x) *
      mix.speciesCv x (y thermoIdx / (mix.gasConst * ∑ i : Fin ns, y (specIdx i))) *
      (1 / (mix.gasConst * ∑ i : Fin ns, y (specIdx i)) * dy thermoIdx +
        ∑ i : Fin ns, -(y thermoIdx) / (mix.gasConst * (∑ j : Fin ns, y (specIdx j)) ^ 2) *
          dy (specIdx i))) =
      S / (mix.gasConst * ∑ i : Fin ns, y (specIdx i)) * dy thermoIdx -
        ∑ i : Fin ns, S * y thermoIdx / (mix.gasConst * (∑ j : Fin ns, y (specIdx j)) ^ 2) *
          dy (specIdx i) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hS, sub_eq_add_neg]
    congr 1
    · ring
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hL2 : (∑ x : Fin ns, mix.molarMass x *
      mix.speciesInternalEnergy x (y thermoIdx / (mix.gasConst * ∑ i : Fin ns, y (specIdx i))) *
      dy (specIdx x)) +
      (S / (mix.gasConst * ∑ i : Fin ns, y (specIdx i)) * dy thermoIdx -
        ∑ i : Fin ns, S * y thermoIdx / (mix.gasConst * (∑ j : Fin ns, y (specIdx j)) ^ 2) *
          dy (specIdx i)) =
      (∑ i : Fin ns, mix.molarMass i * y (specIdx i) *
        mix.speciesCv i (mix.tempFromPressure (speciesConc y) (y thermoIdx))) /
          (mix.gasConst * ∑ i : Fin ns, y (specIdx i)) * dy thermoIdx +
        ∑ i : Fin ns, (mix.molarMass i *
          mix.speciesInternalEnergy i (mix.tempFromPressure (speciesConc y) (y thermoIdx)) -
          (∑ x : Fin ns, mix.molarMass x * y (specIdx x) *
            mix.speciesCv x (mix.tempFromPressure (speciesConc y) (y thermoIdx))) *
              y thermoIdx / (mix.gasConst * (∑ j : Fin ns, y (specIdx j)) ^ 2)) *
          dy (specIdx i) := by
    rw [hCv]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    simp only [ThermallyPerfectMixture.tempFromPressure_apply, totalMolarConc_apply,
      speciesConc_apply]
    ring
  rw [hL1, hL2]

/-- **Appendix B Theorem (`sec:appendix-derivative-total-energy`, L1820–1866)**:
The total energy `ρ e_t(y)` as a function of the pressure-based state vector `y = (ρ v, P, C)` is
Fréchet differentiable at every state with `ρ ≠ 0` and `∑ C_i ≠ 0` (`R^0 ≠ 0`), with exact
derivative given by `totalEnergyW mix y`. -/
theorem hasFDerivAt_totalEnergyOfPress {mix : ThermallyPerfectMixture ns}
    {y : Fin (d + 1 + ns) → ℝ} (hR : mix.gasConst ≠ 0)
    (hρ : densityOfState mix y ≠ 0) (hC : totalMolarConc (speciesConc y) ≠ 0) :
    HasFDerivAt (totalEnergyOfPress (d := d) mix) (dotProductCLM (totalEnergyW mix y)) y := by
  have hu := hasFDerivAt_internalEnergyOfPress (d := d) hR hC (y := y)
  have hdρ : HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦ 2 * densityOfState mix z)
      ((2 : ℝ) • ∑ i : Fin ns, mix.molarMass i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ) (specIdx i)) y := by
    have hs : HasFDerivAt
        (fun z : Fin (d + 1 + ns) → ℝ ↦ ∑ i : Fin ns, mix.molarMass i • z (specIdx i))
        (∑ i : Fin ns, mix.molarMass i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ) (specIdx i)) y :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ)
          (specIdx i)).hasFDerivAt).const_smul (mix.molarMass i)
    exact (hs.const_smul 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp [densityOfState_apply])
  have hmomSq : HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦ ∑ k : Fin d, z (momIdx k) ^ 2)
      (∑ k : Fin d, (2 * y (momIdx k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ) (momIdx k)) y := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasFDerivAt (fun z : Fin (d + 1 + ns) → ℝ ↦ z (momIdx k))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ) (momIdx k)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ)
        (momIdx k)).hasFDerivAt
    simpa using hk.pow 2
  have hinv := (hasFDerivAt_inv (mul_ne_zero two_ne_zero hρ)).comp y hdρ
  have hkin : HasFDerivAt (kineticEnergyOfState (d := d) mix)
      ((∑ k : Fin d, y (momIdx k) ^ 2) •
          (ContinuousLinearMap.toSpanSingleton ℝ (-((2 * densityOfState mix y) ^ 2)⁻¹) ∘SL
            ((2 : ℝ) • ∑ i : Fin ns, mix.molarMass i •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ)
                (specIdx i))) +
        ((fun x : ℝ ↦ x⁻¹) ∘ fun z : Fin (d + 1 + ns) → ℝ ↦ 2 * densityOfState mix z) y •
          ∑ k : Fin d, (2 * y (momIdx k)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ)
              (momIdx k)) y :=
    (hmomSq.fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp only [Function.comp_def, kineticEnergyOfState_apply, one_div]
      rw [mul_comm])
  refine ((hu.fun_add hkin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp [totalEnergyOfPress_apply])).congr_fderiv ?_
  ext dy
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, dotProductCLM_apply, dotProduct_split, mkState_momIdx, mkState_thermoIdx,
    mkState_specIdx, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    totalEnergyW_momIdx, totalEnergyW_thermoIdx, totalEnergyW_specIdx, velocityOfState_apply,
    Function.comp_def]
  have hmomTerm : (2 * densityOfState mix y)⁻¹ *
      ∑ c : Fin d, 2 * y (momIdx c) * dy (momIdx c) =
      ∑ c : Fin d, y (momIdx c) / densityOfState mix y * dy (momIdx c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    field_simp [hρ]
  have hspecTerm : (∑ k : Fin d, y (momIdx k) ^ 2) *
      ((2 * ∑ c : Fin ns, mix.molarMass c * dy (specIdx c)) *
        -((2 * densityOfState mix y) ^ 2)⁻¹) =
      -∑ c : Fin ns, (mix.molarMass c / 2 *
        ∑ k : Fin d, (y (momIdx k) / densityOfState mix y) ^ 2) * dy (specIdx c) := by
    have hrearr : (∑ k : Fin d, y (momIdx k) ^ 2) *
        ((2 * ∑ c : Fin ns, mix.molarMass c * dy (specIdx c)) *
          -((2 * densityOfState mix y) ^ 2)⁻¹) =
        (2 * (∑ k : Fin d, y (momIdx k) ^ 2) * -((2 * densityOfState mix y) ^ 2)⁻¹) *
          ∑ c : Fin ns, mix.molarMass c * dy (specIdx c) := by ring
    rw [hrearr, Finset.mul_sum]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    field_simp [hρ]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hmomTerm, hspecTerm]
  ring

/-- **Total energy time-derivative chain rule (`eq:total-energy-integral-quadrature`, L810)**:
Along any differentiable curve `t ↦ y t`, `d(ρ e_t(y t))/dt = totalEnergyW mix (y t) ⬝ᵥ y'(t)`. -/
theorem hasDerivAt_totalEnergyOfPress_comp {mix : ThermallyPerfectMixture ns}
    {y : ℝ → Fin (d + 1 + ns) → ℝ} {dy : Fin (d + 1 + ns) → ℝ} {t : ℝ}
    (hy : HasDerivAt y dy t) (hR : mix.gasConst ≠ 0)
    (hρ : densityOfState mix (y t) ≠ 0) (hC : totalMolarConc (speciesConc (y t)) ≠ 0) :
    HasDerivAt (fun s ↦ totalEnergyOfPress mix (y s)) (totalEnergyW mix (y t) ⬝ᵥ dy) t := by
  have hF := hasFDerivAt_totalEnergyOfPress (d := d) hR hρ hC (y := y t)
  simpa only [Function.comp_def, dotProductCLM_apply] using hF.comp_hasDerivAt t hy

/-- Algebraic pressure-evolution time derivative induced by a conservative state time derivative
`dyCons = (∂_t(ρ v), ∂_t(ρ e_t), ∂_t C)` at pressure state `y = (ρ v, P, C)`
(eq. `eq:pressure-evolution-equation-conservative-variables`, L520). -/
noncomputable def consToPressTimeDeriv (mix : ThermallyPerfectMixture ns)
    (y dyCons : Fin (d + 1 + ns) → ℝ) : ℝ :=
  let v := velocityOfState mix y
  let C := speciesConc y
  let P := y thermoIdx
  let dρ := ∑ i : Fin ns, mix.molarMass i * dyCons (specIdx i)
  (dRhoUdP mix C P)⁻¹ *
    (dyCons thermoIdx - (∑ k : Fin d, v k * dyCons (momIdx k)) +
      ((1 / 2 : ℝ) * ∑ k : Fin d, v k ^ 2) * dρ -
      ∑ i : Fin ns, dRhoUdC mix C P i * dyCons (specIdx i))

theorem consToPressTimeDeriv_apply (mix : ThermallyPerfectMixture ns)
    (y dyCons : Fin (d + 1 + ns) → ℝ) :
    consToPressTimeDeriv mix y dyCons =
      (dRhoUdP mix (speciesConc y) (y thermoIdx))⁻¹ *
        (dyCons thermoIdx - (∑ k : Fin d, velocityOfState mix y k * dyCons (momIdx k)) +
          ((1 / 2 : ℝ) * ∑ k : Fin d, velocityOfState mix y k ^ 2) *
            (∑ i : Fin ns, mix.molarMass i * dyCons (specIdx i)) -
          ∑ i : Fin ns, dRhoUdC mix (speciesConc y) (y thermoIdx) i * dyCons (specIdx i)) := by
  rfl

/-- **Pressure-evolution equation in conservative variables (`L520`)**:
For any differentiable curve `t ↦ y t` with `ρ ≠ 0`, `∑ C_i ≠ 0`, `R^0 ≠ 0`, `∂(ρ u)/∂P ≠ 0`,
and total-energy derivative `dEt`, `P'(t)` equals
`consToPressTimeDeriv mix (y t) (mkState d ns (momentumVec dy) dEt (speciesConc dy))`. -/
theorem hasDerivAt_pressure_of_consDeriv {mix : ThermallyPerfectMixture ns}
    {y : ℝ → Fin (d + 1 + ns) → ℝ} {dy : Fin (d + 1 + ns) → ℝ} {dEt t : ℝ}
    (hy : HasDerivAt y dy t)
    (hEt : HasDerivAt (fun s ↦ totalEnergyOfPress mix (y s)) dEt t)
    (hR : mix.gasConst ≠ 0) (hρ : densityOfState mix (y t) ≠ 0)
    (hC : totalMolarConc (speciesConc (y t)) ≠ 0)
    (hdP : dRhoUdP mix (speciesConc (y t)) (y t thermoIdx) ≠ 0) :
    let dyCons := mkState d ns (momentumVec dy) dEt (speciesConc dy)
    dy thermoIdx = consToPressTimeDeriv mix (y t) dyCons := by
  have hdEt : dEt = totalEnergyW mix (y t) ⬝ᵥ dy :=
    hEt.unique (hasDerivAt_totalEnergyOfPress_comp hy hR hρ hC)
  dsimp only
  rw [consToPressTimeDeriv_apply, mkState_thermoIdx, hdEt]
  simp only [mkState_momIdx, mkState_specIdx, momentumVec_apply, speciesConc_apply]
  have hsplit : totalEnergyW mix (y t) ⬝ᵥ dy =
      (∑ k : Fin d, velocityOfState mix (y t) k * dy (momIdx k)) +
        dRhoUdP mix (speciesConc (y t)) (y t thermoIdx) * dy thermoIdx +
        ∑ i : Fin ns, (dRhoUdC mix (speciesConc (y t)) (y t thermoIdx) i -
          (mix.molarMass i / 2) * ∑ k : Fin d, velocityOfState mix (y t) k ^ 2) *
            dy (specIdx i) := by
    rw [dotProduct_split]
    simp only [totalEnergyW_momIdx, totalEnergyW_thermoIdx, totalEnergyW_specIdx]
  rw [hsplit]
  have hspec : (∑ i : Fin ns, (dRhoUdC mix (speciesConc (y t)) (y t thermoIdx) i -
      (mix.molarMass i / 2) * ∑ k : Fin d, velocityOfState mix (y t) k ^ 2) *
        dy (specIdx i)) =
      (∑ i : Fin ns, dRhoUdC mix (speciesConc (y t)) (y t thermoIdx) i * dy (specIdx i)) -
        ((1 / 2 : ℝ) * ∑ k : Fin d, velocityOfState mix (y t) k ^ 2) *
          ∑ i : Fin ns, mix.molarMass i * dy (specIdx i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hspec]
  field_simp [hdP]
  ring

end TotalEnergyDerivatives

/-! ### Monocomponent calorically perfect gas and Section 4.1 witness -/

section SpecializationsAndWitnesses

/-- Monocomponent calorically perfect gas (`ns = 1`, constant `c_p`, `T_ref = 0`, `h_ref = 0`). -/
noncomputable def cpgMixture (W R0 cpVal : ℝ) : ThermallyPerfectMixture 1 where
  molarMass := fun _ ↦ W
  gasConst := R0
  refTemp := 0
  refEnthalpy := fun _ ↦ 0
  cpPoly := fun _ ↦ Polynomial.C cpVal

theorem cpgMixture_speciesInternalEnergy (W R0 cpVal T : ℝ) :
    (cpgMixture W R0 cpVal).speciesInternalEnergy 0 T = (cpVal - R0 / W) * T := by
  simp only [ThermallyPerfectMixture.speciesInternalEnergy_apply,
    ThermallyPerfectMixture.speciesEnthalpy_apply,
    ThermallyPerfectMixture.speciesCp_def,
    ThermallyPerfectMixture.speciesGasConst_apply, cpgMixture, Polynomial.eval_C,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_add]
  ring

/-- Remark L567–571: for a monocomponent calorically perfect gas with `γ = c_p / c_v > 1`
(`c_v = c_p - R/W`), `ρ u = P / (γ - 1)`, `(∂(ρ u)/∂P)_C = 1 / (γ - 1)`, and
`(∂(ρ u)/∂C)_P = 0`. -/
theorem cpgMixture_thermo_identities {W R0 cpVal C P : ℝ}
    (hW : W ≠ 0) (hR0 : R0 ≠ 0) (hC : C ≠ 0)
    (hcv : cpVal - R0 / W ≠ 0) :
    let mix := cpgMixture W R0 cpVal
    let γ := cpVal / (cpVal - R0 / W)
    γ - 1 ≠ 0 ∧
      mix.internalEnergyOfPress (fun _ ↦ C) P = P / (γ - 1) ∧
      dRhoUdP mix (fun _ ↦ C) P = 1 / (γ - 1) ∧
      dRhoUdC mix (fun _ ↦ C) P 0 = 0 := by
  dsimp only
  have hcv' : cpVal * W - R0 ≠ 0 := by
    intro h
    apply hcv
    rw [sub_eq_zero, eq_div_iff hW]
    linarith
  have hγ1 : cpVal / (cpVal - R0 / W) - 1 = (R0 / W) / (cpVal - R0 / W) := by
    field_simp [hcv', hW]; ring
  have hγ1_ne : cpVal / (cpVal - R0 / W) - 1 ≠ 0 := by
    rw [hγ1]
    exact div_ne_zero (div_ne_zero hR0 hW) hcv
  refine ⟨hγ1_ne, ?_, ?_, ?_⟩
  · simp only [ThermallyPerfectMixture.internalEnergyOfPress_apply,
      ThermallyPerfectMixture.mixtureInternalEnergyDensity_apply,
      ThermallyPerfectMixture.tempFromPressure_apply, totalMolarConc_apply,
      Fin.sum_univ_one]
    rw [cpgMixture_speciesInternalEnergy]
    simp only [cpgMixture]
    rw [hγ1]
    field_simp [hW, hR0, hC, hcv']
  · simp only [dRhoUdP_apply, ThermallyPerfectMixture.mixtureCvDensity_apply,
      ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
      ThermallyPerfectMixture.speciesGasConst_apply, ThermallyPerfectMixture.tempFromPressure_apply,
      totalMolarConc_apply, Fin.sum_univ_one, cpgMixture, Polynomial.eval_C]
    rw [hγ1]
    field_simp [hW, hR0, hC, hcv']
  · simp only [dRhoUdC_apply, ThermallyPerfectMixture.mixtureCvDensity_apply,
      ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
      ThermallyPerfectMixture.speciesGasConst_apply, ThermallyPerfectMixture.tempFromPressure_apply,
      totalMolarConc_apply, Fin.sum_univ_one]
    rw [cpgMixture_speciesInternalEnergy]
    simp only [cpgMixture, Polynomial.eval_C]
    field_simp [hW, hR0, hC]
    ring

/-- Remark L567–588 / §3.3 insight: for a monocomponent calorically perfect gas,
`w_C = ∂(ρ e_t)/∂C = -(W/2) ‖v‖^2` depends only on `v` (independent of `C` and `P`). -/
theorem cpgMixture_totalEnergyW_specIdx {d : ℕ} {W R0 cpVal : ℝ} (hW : W ≠ 0) (hR0 : R0 ≠ 0)
    {y : Fin (d + 1 + 1) → ℝ} (hC : y (specIdx 0) ≠ 0) (hcv : cpVal - R0 / W ≠ 0) :
    totalEnergyW (cpgMixture W R0 cpVal) y (specIdx 0) =
      -(W / 2) * ∑ k : Fin d, velocityOfState (cpgMixture W R0 cpVal) y k ^ 2 := by
  have hCfun : speciesConc y = fun _ ↦ y (specIdx 0) := by ext i; fin_cases i; rfl
  rw [totalEnergyW_specIdx, hCfun]
  have hid := (cpgMixture_thermo_identities (W := W) (R0 := R0) (cpVal := cpVal)
    (C := y (specIdx 0)) (P := y thermoIdx) hW hR0 hC hcv).2.2.2
  rw [hid]
  simp only [cpgMixture]
  ring

/-- Section 4.1 (`subsec:gaussian-density-wave`, L1247–1248) nondimensional two-species mixture
with `W₁ = W₂ = 1`, `R⁰ = 1`, `c_{p,1} = 3.5`, `c_{p,2} = 2.491`, `T_ref = 0`, `h_ref = 0`. -/
noncomputable def gaussianWaveMixture : ThermallyPerfectMixture 2 where
  molarMass := ![1, 1]
  gasConst := 1
  refTemp := 0
  refEnthalpy := ![0, 0]
  cpPoly := ![Polynomial.C (7 / 2), Polynomial.C (2491 / 1000)]

@[simp]
theorem gaussianWaveMixture_molarMass (i : Fin 2) :
    gaussianWaveMixture.molarMass i = 1 := by
  fin_cases i <;> rfl

@[simp]
theorem gaussianWaveMixture_gasConst : gaussianWaveMixture.gasConst = 1 := by rfl

@[simp]
theorem gaussianWaveMixture_refTemp : gaussianWaveMixture.refTemp = 0 := by rfl

@[simp]
theorem gaussianWaveMixture_refEnthalpy (i : Fin 2) :
    gaussianWaveMixture.refEnthalpy i = 0 := by
  fin_cases i <;> rfl

@[simp]
theorem gaussianWaveMixture_cpPoly (i : Fin 2) :
    gaussianWaveMixture.cpPoly i =
      ![Polynomial.C (7 / 2), Polynomial.C (2491 / 1000)] i := by rfl

/-- Concrete non-vacuity witness: `gaussianWaveMixture` is valid and its state at `v = 5, P = 2,
C₁ = 3, C₂ = 2` is physically admissible with strictly positive `(∂(ρ u)/∂P)_C`. -/
theorem gaussianWaveMixture_physical_witness :
    gaussianWaveMixture.IsValid ∧
      IsPhysicalPressState gaussianWaveMixture (mkState 1 2 ![25] 2 ![3, 2]) ∧
      0 < dRhoUdP gaussianWaveMixture ![3, 2] 2 := by
  refine ⟨⟨by norm_num [gaussianWaveMixture],
    fun i ↦ by fin_cases i <;> norm_num [gaussianWaveMixture]⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [densityOfState_apply, gaussianWaveMixture, Fin.sum_univ_two]; norm_num
    · simp [totalMolarConc_apply, Fin.sum_univ_two]; norm_num
    · intro i; fin_cases i <;> simp
    · simp
    · simp [ThermallyPerfectMixture.mixtureCvDensity_apply,
        ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
        ThermallyPerfectMixture.speciesGasConst_apply, gaussianWaveMixture, Fin.sum_univ_two]
      norm_num
  · simp [dRhoUdP_apply, ThermallyPerfectMixture.mixtureCvDensity_apply,
      ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
      ThermallyPerfectMixture.speciesGasConst_apply, totalMolarConc_apply,
      gaussianWaveMixture, Fin.sum_univ_two]
    norm_num

end SpecializationsAndWitnesses

end Papers.arxiv_2501_12532
