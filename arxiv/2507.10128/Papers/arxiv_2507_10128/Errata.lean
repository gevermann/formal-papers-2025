module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita L. Ziegler, Marc-Daniel Stumm, Tim
   Prömper, Thomas Steimann, Jørgen Magnus, Alexander Mitsos, "Simultaneous Design of Microbe
   and Bioreactor", arXiv:2507.10128, https://arxiv.org/abs/2507.10128. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10128.BioreactorPhysics
public import Papers.arxiv_2507_10128.BioreactorScaling
public import Papers.arxiv_2507_10128.BioreactorWitnesses

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancies for Cooling, Strong-Ion pH, and Aeration in `SimulKnockReactor`

Formalizes the compiled-source statement discrepancies for cooling heat balance, strong-ion pH
balance, and aeration/agitation correlations in Section 2.2 and Table A.2 of
`main.tex` on top of `Papers.arxiv_2507_10128.BioreactorPhysics`,
`Papers.arxiv_2507_10128.BioreactorScaling`, and
`Papers.arxiv_2507_10128.BioreactorWitnesses`. Reactor hourly-floor, LMTD cooling-water mean
temperature, Table A.2 enthalpy-sign, and numbering-up cost discrepancies (Section 2.2,
Section 3.1, and Table A.2) are formalized in `Papers.arxiv_2507_10128.ErrataCostAndTableA2`.
Every counterexample and comparison uses genuine intended-domain structures (`MetabolicNetwork`,
`StrainParams`, `BioreactorParams`, and `BioreactorVars`) satisfying `IsPhysicalStrainParams` and
`IsPhysicalBioreactorParams`.

## Main declarations

- **Cooling heat balance sign and unit scaling**:
  `Papers.arxiv_2507_10128.erratum_cooling_heat_sign_counterexample`,
  `Papers.arxiv_2507_10128.erratum_cooling_literal_infeasible`,
  `Papers.arxiv_2507_10128.erratum_cooling_repaired_unique`.
- **Strong-ion pH balance (`mmol/L` vs. `mol/L`)**:
  `Papers.arxiv_2507_10128.erratum_strongIon_pH_counterexample`.
- **Aeration, holdup, and compressor literal comparison formulas**:
  `Papers.arxiv_2507_10128.literalSuperficialVel`, `Papers.arxiv_2507_10128.literalKLa`,
  `Papers.arxiv_2507_10128.literalOTR`, `Papers.arxiv_2507_10128.literalEpsGas`,
  `Papers.arxiv_2507_10128.literalCompressorPower` (with `_def` and `@[simp, grind =] _apply`),
  `Papers.arxiv_2507_10128.erratum_aeration_unit_ratios`,
  `Papers.arxiv_2507_10128.erratum_aeration_joint_operating_point_discrepancy`.

## Source correspondence

`main.tex`:
- Section 2.2, Cooling (`\label{eq:heat_transfer_cooling_fluid}`, ll. 685, 689–690) and
  Table A.2 (`\label{tab:bioreactor_parameter_values}`, ll. 1311, 1337–1338).
- Section 2.2, pH control (`\label{eq:strong_ion_balance}`, l. 547), Nomenclature (ll. 1182, 1197),
  and Table A.2 (ll. 1321–1323).
- Section 2.2, Oxygen supply via aeration and agitation (`\label{eq:OTR_kLa}`, ll. 602–646),
  Nomenclature (ll. 1177–1200), and Table A.2
  (ll. 1304–1340).

## Formalization Notes

Compiled-source statement discrepancies formalized below (`arXiv:2507.10128`):
1. Eq. (34) (`\label{eq:heat_transfer_cooling_fluid}`, l. 685) writes
   `T_{cooling}^{in} - T_{cooling}^{out}` instead of `T_{cooling}^{out} - T_{cooling}^{in}` and
   omits the `3600000` `J/h` to `kW` factor, yielding negative cooling heat under Table A.2
   temperatures.
2. Eq. (17) (`\label{eq:strong_ion_balance}`, l. 547) sums the strong-ion term in `mmol/L`
   directly with `cAcid - cBase` in `mol/L` without scaling by `1 / 1000`, shifting broth pH by
   `3` units on the strong-acid example below.
3. Eqs. (24)–(26), (28), and (30) omit unit-conversion constants (`3600`, `1000^(7/10)`,
   `1000^(29/100)`, `36`) required under the paper's tabulated units, causing the composed literal
   OTR to fall strictly below OUR on the coherent joint operating point.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

/-! ### 1. Cooling heat balance sign and scaling discrepancy -/

section CoolingErrata

/-- On `sampleBioreactorParams`, every `IsCoolingEquations` solution with `0 ≤ vars.pAgitation`,
`0 < vars.our`, and `0 < vars.vCulture` satisfies `0 < vars.qTotal` and `0 < vars.mDotCooling`,
while the literal source expression `literalCoolingHeat sampleBioreactorParams vars` is strictly
negative and satisfies `literalCoolingHeat sampleBioreactorParams vars / 3600000 = -vars.qTotal`.
-/
theorem erratum_cooling_heat_sign_counterexample {R KO : Type*} {vars : BioreactorVars R KO}
    (hCool : IsCoolingEquations sampleBioreactorParams vars)
    (hpAg : 0 ≤ vars.pAgitation) (hOur : 0 < vars.our) (hVC : 0 < vars.vCulture) :
    0 < vars.qTotal ∧ 0 < vars.mDotCooling ∧
      literalCoolingHeat sampleBioreactorParams vars < 0 ∧
      literalCoolingHeat sampleBioreactorParams vars / 3600000 = -vars.qTotal := by
  have hbp := isPhysicalBioreactorParams_sample
  have hQPos := qTotal_pos_of_isCoolingEquations hCool hbp hpAg hOur hVC
  have hmPos := mDotCooling_pos_of_isCoolingEquations hCool hbp hpAg hOur hVC
  exact ⟨hQPos, hmPos,
    literalCoolingHeat_neg_of_pos hmPos hbp.cPHeat_pos hbp.tCoolingIn_lt_tCoolingOut,
    literalCoolingHeat_div_eq_neg_qTotal hCool⟩

/-- Under `sampleBioreactorParams`, no `vars` with `0 ≤ vars.mDotCooling`, `0 ≤ vars.pAgitation`,
`0 < vars.our`, `0 < vars.vCulture`, and the heat generation equations can satisfy either the
literal source cooling balance `vars.qTotal = literalCoolingHeat sampleBioreactorParams vars` or its
`kW`-scaled form `vars.qTotal = literalCoolingHeat sampleBioreactorParams vars / 3600000`. -/
theorem erratum_cooling_literal_infeasible {R KO : Type*} (vars : BioreactorVars R KO)
    (hm : 0 ≤ vars.mDotCooling) (hpAg : 0 ≤ vars.pAgitation)
    (hOur : 0 < vars.our) (hVC : 0 < vars.vCulture)
    (hTot : vars.qTotal = vars.qAgitation + vars.qMet)
    (hAg : vars.qAgitation = vars.pAgitation)
    (hMet : vars.qMet = 1000 * sampleBioreactorParams.delta *
      (vars.our * vars.vCulture / sampleBioreactorParams.molarMassO2)) :
    vars.qTotal ≠ literalCoolingHeat sampleBioreactorParams vars ∧
      vars.qTotal ≠ literalCoolingHeat sampleBioreactorParams vars / 3600000 := by
  have hbp := isPhysicalBioreactorParams_sample
  have hMetPos : 0 < vars.qMet := by
    rw [hMet]
    exact mul_pos (mul_pos (by norm_num) hbp.delta_pos)
      (div_pos (mul_pos hOur hVC) hbp.molarMassO2_pos)
  have hQPos : 0 < vars.qTotal := by linarith
  have hdTNeg : sampleBioreactorParams.tCoolingIn - sampleBioreactorParams.tCoolingOut < 0 :=
    sub_neg.mpr hbp.tCoolingIn_lt_tCoolingOut
  have hLitNonpos : literalCoolingHeat sampleBioreactorParams vars ≤ 0 := by
    rw [literalCoolingHeat_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm hbp.cPHeat_pos.le) hdTNeg.le
  have hLitDivNonpos : literalCoolingHeat sampleBioreactorParams vars / 3600000 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hLitNonpos (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- In contrast to `erratum_cooling_literal_infeasible`, the repaired cooling heat balance in
`IsCoolingEquations` admits a unique positive cooling-water mass flow `m > 0` for any physical
heat generation load, and `exists_joint_physical_bioreactor_solution` provides an inhabited joint
physical operating point with `0 < vars.mDotCooling` and `literalCoolingHeat < 0`. -/
theorem erratum_cooling_repaired_unique :
    (∃ vars : BioreactorVars (Fin 3) (Fin 2),
      IsCapexEquations sampleBioreactorParams vars ∧
        IsReactorSizingEquations sampleNetwork sampleBioreactorParams vars ∧
        IsPHControlEquations sampleNetwork sampleStrainParams sampleBioreactorParams vars ∧
        IsAerationEquations sampleNetwork sampleBioreactorParams vars ∧
        IsCoolingEquations sampleBioreactorParams vars ∧
        0 < vars.vCulture ∧ 0 < vars.qTotal ∧ 0 < vars.mDotCooling ∧
        literalCoolingHeat sampleBioreactorParams vars < 0 ∧
        literalCoolingHeat sampleBioreactorParams vars / 3600000 = -vars.qTotal) ∧
      (∀ {R KO : Type*} (vars : BioreactorVars R KO),
        0 ≤ vars.pAgitation → 0 < vars.our → 0 < vars.vCulture →
        vars.qTotal = vars.qAgitation + vars.qMet →
        vars.qAgitation = vars.pAgitation →
        vars.qMet = 1000 * sampleBioreactorParams.delta *
          (vars.our * vars.vCulture / sampleBioreactorParams.molarMassO2) →
        ∃! m : ℝ, 0 < m ∧
          vars.qTotal = m * sampleBioreactorParams.cPHeat *
            (sampleBioreactorParams.tCoolingOut - sampleBioreactorParams.tCoolingIn) /
            3600000) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨vars, hCap, hSize, hPH, hAer, hCool, hVC, hQ, hm, _, _, _, _⟩ :=
      exists_joint_physical_bioreactor_solution
    have hbp := isPhysicalBioreactorParams_sample
    exact ⟨vars, hCap, hSize, hPH, hAer, hCool, hVC, hQ, hm,
      literalCoolingHeat_neg_of_pos hm hbp.cPHeat_pos hbp.tCoolingIn_lt_tCoolingOut,
      literalCoolingHeat_div_eq_neg_qTotal hCool⟩
  · intro R KO vars hpAg hOur hVC hTot hAg hMet
    have hbp := isPhysicalBioreactorParams_sample
    have hMetPos : 0 < vars.qMet := by
      rw [hMet]
      exact mul_pos (mul_pos (by norm_num) hbp.delta_pos)
        (div_pos (mul_pos hOur hVC) hbp.molarMassO2_pos)
    have hQPos : 0 < vars.qTotal := by linarith
    have hDenPos : 0 < sampleBioreactorParams.cPHeat *
        (sampleBioreactorParams.tCoolingOut - sampleBioreactorParams.tCoolingIn) :=
      mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos
    let m0 : ℝ := vars.qTotal * 3600000 / (sampleBioreactorParams.cPHeat *
      (sampleBioreactorParams.tCoolingOut - sampleBioreactorParams.tCoolingIn))
    refine ⟨m0, ⟨div_pos (mul_pos hQPos (by norm_num)) hDenPos, ?_⟩, ?_⟩
    · dsimp [m0]
      have hCp : sampleBioreactorParams.cPHeat ≠ 0 := hbp.cPHeat_pos.ne'
      have hdT : sampleBioreactorParams.tCoolingOut - sampleBioreactorParams.tCoolingIn ≠ 0 :=
        hbp.tCoolingOut_sub_tCoolingIn_pos.ne'
      field_simp [hCp, hdT]
    · intro m ⟨_, hmEq⟩
      dsimp [m0]
      have hmMul : vars.qTotal * 3600000 = m * (sampleBioreactorParams.cPHeat *
          (sampleBioreactorParams.tCoolingOut - sampleBioreactorParams.tCoolingIn)) := by
        linarith [(eq_div_iff (by norm_num : (3600000 : ℝ) ≠ 0)).mp hmEq]
      exact (eq_div_iff hDenPos.ne').mpr hmMul.symm

end CoolingErrata

/-! ### 2. Strong-ion pH balance `mmol/L` vs. `mol/L` discrepancy -/

section StrongIonErrata

/-- On a stoichiometrically balanced, FBA-feasible `Fin 2 × Fin 3 × Fin 2` metabolic network with
`strongAcids = {2}`, `strongBases = ∅`, `vars.flux = v`, `vars.pH = 5`, `0 < vars.cBio`
(`cBio = 1`), `0 < v net.bioIdx` (`vBio = 1 / 5 < vars.vBioMax = 73 / 200`), `v 2 = 1 / 500`, and
`cAcid = cBase = 0`, the unit-coherent balance `coherentCHPlusBalance` equals `1 / 10 ^ 5`
(`pH = 5` inside `[sampleBioreactorParams.pHLower, sampleBioreactorParams.pHUpper]`, satisfying
`IsPHControlEquations`), whereas the literal unscaled `literalStrongIonCHPlus` equals `1 / 100`
(`pH = 2 < sampleBioreactorParams.pHMin = 4`, outside the growth vital zone). -/
theorem erratum_strongIon_pH_counterexample :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2)) (v : Fin 3 → ℝ)
      (vars : BioreactorVars (Fin 3) (Fin 2)),
      net.strongAcids = {2} ∧ net.strongBases = ∅ ∧
        vars.flux = v ∧ vars.pH = 5 ∧
        net.stoich *ᵥ v = 0 ∧
        (∀ j : Fin 3, lowerFluxBound net (fun _ ↦ 1) j ≤ v j ∧
          v j ≤ upperFluxBound net (fun _ ↦ 1) j) ∧
        sampleStrainParams.biomassFraction * net.vBioWT ≤ v net.bioIdx ∧
        0 < v net.bioIdx ∧ v net.bioIdx < vars.vBioMax ∧ 0 < vars.cBio ∧
        vars.cBio = 1 ∧ v net.bioIdx = 1 / 5 ∧ v 2 = 1 / 500 ∧
        vars.cAcid = 0 ∧ vars.cBase = 0 ∧
        coherentCHPlusBalance net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v = 1 / 10 ^ 5 ∧
        pHDefEq (coherentCHPlusBalance net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v) 5 ∧
        (5 : ℝ) ∈ Set.Icc sampleBioreactorParams.pHLower sampleBioreactorParams.pHUpper ∧
        IsPHControlEquations net sampleStrainParams sampleBioreactorParams vars ∧
        literalStrongIonCHPlus net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v = 1 / 100 ∧
        pHDefEq (literalStrongIonCHPlus net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v) 2 ∧
        (2 : ℝ) < sampleBioreactorParams.pHMin ∧ sampleBioreactorParams.pHMin = 4 ∧
        (2 : ℝ) ∉ Set.Icc sampleBioreactorParams.pHLower sampleBioreactorParams.pHUpper := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { stoich := Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => -1
        | 0, 2 => -1
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => -100
      knockoutMap := sampleNetwork.knockoutMap
      vLower := sampleNetwork.vLower
      vUpper := sampleNetwork.vUpper
      bioIdx := 1
      substrateIdx := 0
      productIdx := 2
      oxygenIdx := 0
      strongAcids := {2}
      strongBases := ∅
      vBioWT := sampleNetwork.vBioWT }
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 101 / 500 | 1 => 1 / 5 | 2 => 1 / 500
  let gammaVal : ℝ := cpmFactor sampleBioreactorParams.pHMin sampleBioreactorParams.pHMax
    sampleBioreactorParams.pHOpt 5
  let vars : BioreactorVars (Fin 3) (Fin 2) :=
    { knockouts := fun _ ↦ 1, cSFeed := 1, cP := 1, cBio := 1, flux := v,
      cAcid := 0, cBase := 0, cHPlus := 1 / 10 ^ 5, pH := 5, gamma := gammaVal,
      vBioMax := sampleStrainParams.vBioOpt * gammaVal,
      vFlowOut := 1, vCulture := 1, vGas := 1 / 5, vReactor := 36 / 25,
      diameter := 1, heightCulture := 5 / 2, heightGas := 1 / 2, numReactors := 1,
      our := 1, otr := 1, vFlowO2 := 1, vFlowAir := 5, kLa := 1, superficialVel := 1,
      crossArea := 1, epsGas := 1 / 6, pAgitation := 1, pCompress := 1,
      qTotal := 1, qAgitation := 1 / 2, qMet := 1 / 2, mDotCooling := 1, pCooling := 1,
      costReactor := 40000, costCompress := 5840 }
  have hStoich : net.stoich *ᵥ v = 0 := by
    ext i
    fin_cases i <;>
      simp [net, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hBOnes : ∀ j : Fin 3, (net.knockoutMap *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) j = 1 := by
    intro j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases j
    · change (1 : ℝ) * 1 + 0 * 1 = 1; norm_num
    · change (0 : ℝ) * 1 + 1 * 1 = 1; norm_num
    · change (0 : ℝ) * 1 + 1 * 1 = 1; norm_num
  have hBounds : ∀ j : Fin 3, lowerFluxBound net (fun _ ↦ 1) j ≤ v j ∧
      v j ≤ upperFluxBound net (fun _ ↦ 1) j := by
    intro j
    rw [lowerFluxBound_apply, upperFluxBound_apply, hBOnes j, mul_one, mul_one]
    fin_cases j
    · refine ⟨by change (0 : ℝ) ≤ 101 / 500; norm_num, by change (101 / 500 : ℝ) ≤ 10; norm_num⟩
    · refine ⟨by change (0 : ℝ) ≤ 1 / 5; norm_num, by change (1 / 5 : ℝ) ≤ 1; norm_num⟩
    · refine ⟨by change (0 : ℝ) ≤ 1 / 500; norm_num, by change (1 / 500 : ℝ) ≤ 10; norm_num⟩
  have hBioThresh : sampleStrainParams.biomassFraction * net.vBioWT ≤ v net.bioIdx := by
    change (1 / 10 : ℝ) * 1 ≤ 1 / 5; norm_num
  have hGamma : gammaVal = 1 / 2 := by
    dsimp [gammaVal]
    change ((5 - 4) * (5 - 9) : ℝ) / ((5 - 4) * (5 - 9) - (5 - 7) ^ 2) = 1 / 2
    norm_num
  have hvBioLtMax : v net.bioIdx < vars.vBioMax := by
    change (1 / 5 : ℝ) < sampleStrainParams.vBioOpt * gammaVal
    rw [hGamma]
    change (1 / 5 : ℝ) < (73 / 100) * (1 / 2)
    norm_num
  have hStrong : strongIonBalance net (v net.bioIdx) vars.cBio v = 1 / 100 := by
    rw [strongIonBalance_apply]
    have hAc : (∑ i ∈ net.strongAcids, v i) = 1 / 500 := by
      change (∑ i ∈ ({2} : Finset (Fin 3)), v i) = 1 / 500; simp [v]
    have hBa : (∑ i ∈ net.strongBases, v i) = 0 := by
      change (∑ i ∈ (∅ : Finset (Fin 3)), v i) = 0; simp
    rw [hAc, hBa, show vars.cBio = 1 from rfl, show v net.bioIdx = 1 / 5 from rfl]; norm_num
  have hcA : vars.cAcid = 0 := rfl
  have hcB : vars.cBase = 0 := rfl
  have hCoh : coherentCHPlusBalance net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v =
      1 / 10 ^ 5 := by
    rw [coherentCHPlusBalance_apply, hStrong, hcA, hcB]; norm_num
  have hLit : literalStrongIonCHPlus net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v =
      1 / 100 := by
    rw [literalStrongIonCHPlus_apply, hStrong, hcA, hcB]; norm_num
  have hpHCoh : pHDefEq
      (coherentCHPlusBalance net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v) 5 := by
    rw [hCoh, pHDefEq_iff_rpow]
    norm_num [show (-5 : ℝ) = -(5 : ℤ) by norm_num, Real.rpow_intCast]
  have hpHLit : pHDefEq
      (literalStrongIonCHPlus net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v) 2 := by
    rw [hLit, pHDefEq_iff_rpow]
    norm_num [show (-2 : ℝ) = -(2 : ℤ) by norm_num, Real.rpow_intCast]
  have hPH : IsPHControlEquations net sampleStrainParams sampleBioreactorParams vars := by
    refine ⟨?_, ?_, rfl, rfl, by change (9 / 2 : ℝ) ≤ 5; norm_num,
      by change (5 : ℝ) ≤ 15 / 2; norm_num⟩
    · change pHDefEq (1 / 10 ^ 5) 5
      rw [← hCoh]; exact hpHCoh
    · change (1 / 10 ^ 5 : ℝ) =
        coherentCHPlusBalance net (v net.bioIdx) vars.cBio vars.cAcid vars.cBase v
      exact hCoh.symm
  refine ⟨net, v, vars, rfl, rfl, rfl, rfl, hStoich, hBounds, hBioThresh,
    by change (0 : ℝ) < 1 / 5; norm_num, hvBioLtMax, by change (0 : ℝ) < 1; norm_num,
    rfl, rfl, rfl, rfl, rfl,
    hCoh, hpHCoh, ⟨by change (9 / 2 : ℝ) ≤ 5; norm_num, by change (5 : ℝ) ≤ 15 / 2; norm_num⟩,
    hPH, hLit, hpHLit, by change (2 : ℝ) < 4; norm_num, rfl, ?_⟩
  intro hMem
  have hLow : sampleBioreactorParams.pHLower ≤ 2 := hMem.1
  have hLowVal : sampleBioreactorParams.pHLower = 9 / 2 := rfl
  linarith

end StrongIonErrata

/-! ### 3. Aeration, gas holdup, and compressor unit-conversion discrepancies -/

section AerationErrata

/-- Literal superficial gas velocity `vFlowAir / crossArea` (in `m/h` when `vFlowAir` is in `m³/h`
and `crossArea` is in `m²`), omitting the `3600` `h -> s` conversion factor. -/
noncomputable def literalSuperficialVel (vFlowAir crossArea : ℝ) : ℝ :=
  vFlowAir / crossArea

lemma literalSuperficialVel_def (vFlowAir crossArea : ℝ) :
    literalSuperficialVel vFlowAir crossArea = vFlowAir / crossArea := rfl
@[simp, grind =] lemma literalSuperficialVel_apply (vFlowAir crossArea : ℝ) :
    literalSuperficialVel vFlowAir crossArea = vFlowAir / crossArea := rfl

/-- Literal van't Riet mass-transfer correlation `(1 / 500) * (pAgitation / vCulture)^(7/10) *
uS^(1/5)`, omitting the `1000` `kW -> W` factor inside `pAgitation / vCulture`. -/
noncomputable def literalKLa (pAgitation vCulture uS : ℝ) : ℝ :=
  (1 / 500 : ℝ) * (pAgitation / vCulture) ^ (7 / 10 : ℝ) * uS ^ (1 / 5 : ℝ)

lemma literalKLa_def (pAgitation vCulture uS : ℝ) :
    literalKLa pAgitation vCulture uS =
      (1 / 500 : ℝ) * (pAgitation / vCulture) ^ (7 / 10 : ℝ) * uS ^ (1 / 5 : ℝ) := rfl
@[simp, grind =] lemma literalKLa_apply (pAgitation vCulture uS : ℝ) :
    literalKLa pAgitation vCulture uS =
      (1 / 500 : ℝ) * (pAgitation / vCulture) ^ (7 / 10 : ℝ) * uS ^ (1 / 5 : ℝ) := rfl

/-- Literal oxygen transfer rate `kLa * (1 - bp.phi) * bp.cO2Equil` (in `g/(L·s)` when `kLa` is
in `s⁻¹`), omitting the `3600` `s⁻¹ -> h⁻¹` conversion factor. -/
noncomputable def literalOTR (bp : BioreactorParams) (kLa : ℝ) : ℝ :=
  kLa * (1 - bp.phi) * bp.cO2Equil

lemma literalOTR_def (bp : BioreactorParams) (kLa : ℝ) :
    literalOTR bp kLa = kLa * (1 - bp.phi) * bp.cO2Equil := rfl
@[simp, grind =] lemma literalOTR_apply (bp : BioreactorParams) (kLa : ℝ) :
    literalOTR bp kLa = kLa * (1 - bp.phi) * bp.cO2Equil := rfl

/-- Literal gas holdup correlation `(28 / 25) * (pAgitation / (vCulture * bp.rhoCulture))^(29/100)
* uS^(3/5)`, omitting the `1000` `kW -> W` factor inside `pAgitation`. -/
noncomputable def literalEpsGas (bp : BioreactorParams) (pAgitation vCulture uS : ℝ) : ℝ :=
  (28 / 25 : ℝ) * (pAgitation / (vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
    uS ^ (3 / 5 : ℝ)

lemma literalEpsGas_def (bp : BioreactorParams) (pAgitation vCulture uS : ℝ) :
    literalEpsGas bp pAgitation vCulture uS =
      (28 / 25 : ℝ) * (pAgitation / (vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
        uS ^ (3 / 5 : ℝ) := rfl
@[simp, grind =] lemma literalEpsGas_apply (bp : BioreactorParams)
    (pAgitation vCulture uS : ℝ) :
    literalEpsGas bp pAgitation vCulture uS =
      (28 / 25 : ℝ) * (pAgitation / (vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
        uS ^ (3 / 5 : ℝ) := rfl

/-- Literal adiabatic compressor power without the `100000 / 3600000` (`bar·m³/h -> kW`)
conversion factor. -/
noncomputable def literalCompressorPower (bp : BioreactorParams) (vFlowAir : ℝ) : ℝ :=
  bp.p0 * vFlowAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
    ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1)

lemma literalCompressorPower_def (bp : BioreactorParams) (vFlowAir : ℝ) :
    literalCompressorPower bp vFlowAir =
      bp.p0 * vFlowAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) := rfl
@[simp, grind =] lemma literalCompressorPower_apply (bp : BioreactorParams) (vFlowAir : ℝ) :
    literalCompressorPower bp vFlowAir =
      bp.p0 * vFlowAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) := rfl

/-- Quantitative unit-conversion ratios and composed OTR/OUR mismatch for `IsAerationEquations`
on `sampleBioreactorParams` when `vFlowAir`, `crossArea`, `pAgitation`, and `vCulture` are
positive. -/
theorem erratum_aeration_unit_ratios {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {vars : BioreactorVars R KO}
    (hAer : IsAerationEquations net sampleBioreactorParams vars)
    (hvAir : 0 < vars.vFlowAir) (hArea : 0 < vars.crossArea)
    (hpAg : 0 < vars.pAgitation) (hVC : 0 < vars.vCulture) :
    0 < vars.superficialVel ∧ 0 < vars.kLa ∧ 0 < vars.otr ∧ 0 < vars.our ∧
      literalSuperficialVel vars.vFlowAir vars.crossArea = 3600 * vars.superficialVel ∧
      (1000 : ℝ) ^ (7 / 10 : ℝ) *
          literalKLa vars.pAgitation vars.vCulture vars.superficialVel = vars.kLa ∧
      3600 * literalOTR sampleBioreactorParams vars.kLa = vars.otr ∧
      (1000 : ℝ) ^ (29 / 100 : ℝ) *
          literalEpsGas sampleBioreactorParams vars.pAgitation vars.vCulture vars.superficialVel =
        vars.epsGas ∧
      literalCompressorPower sampleBioreactorParams vars.vFlowAir = 36 * vars.pCompress ∧
      (1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) *
          literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
            (literalSuperficialVel vars.vFlowAir vars.crossArea)) = vars.otr ∧
      literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
        (literalSuperficialVel vars.vFlowAir vars.crossArea)) < vars.our ∧
      literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
        (literalSuperficialVel vars.vFlowAir vars.crossArea)) ≠ vars.our := by
  have hbp := isPhysicalBioreactorParams_sample
  have huSPos : 0 < vars.superficialVel := by rw [hAer.superficialVel_eq]; positivity
  have hkLaPos : 0 < vars.kLa := by
    rw [hAer.kLa_eq]
    have hPow1 : 0 < (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hPow2 : 0 < vars.superficialVel ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos huSPos _
    positivity
  have hOtrPos : 0 < vars.otr := by
    rw [hAer.otr_eq_kLa]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hkLaPos) hbp.one_sub_phi_pos) hbp.cO2Equil_pos
  have hOurPos : 0 < vars.our := by rw [← hAer.otr_eq_our]; exact hOtrPos
  have hVelRatio : literalSuperficialVel vars.vFlowAir vars.crossArea =
      3600 * vars.superficialVel := by
    rw [literalSuperficialVel_apply, hAer.superficialVel_eq]; ring
  have hKLaRatio : (1000 : ℝ) ^ (7 / 10 : ℝ) *
      literalKLa vars.pAgitation vars.vCulture vars.superficialVel = vars.kLa := by
    rw [literalKLa_apply, hAer.kLa_eq]
    have hSplit : (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) =
        (1000 : ℝ) ^ (7 / 10 : ℝ) * (vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) := by
      rw [show 1000 * vars.pAgitation / vars.vCulture =
          1000 * (vars.pAgitation / vars.vCulture) by ring,
        Real.mul_rpow (by norm_num) (div_nonneg hpAg.le hVC.le)]
    rw [hSplit]; ring
  have hOTRRatio : 3600 * literalOTR sampleBioreactorParams vars.kLa = vars.otr := by
    rw [literalOTR_apply, hAer.otr_eq_kLa]; ring
  have hEpsRatio : (1000 : ℝ) ^ (29 / 100 : ℝ) *
      literalEpsGas sampleBioreactorParams vars.pAgitation vars.vCulture vars.superficialVel =
      vars.epsGas := by
    have hRho := hbp.rhoCulture_pos
    rw [literalEpsGas_apply, hAer.epsGas_corr_eq]
    have hSplit : (1000 * vars.pAgitation / (vars.vCulture * sampleBioreactorParams.rhoCulture)) ^
          (29 / 100 : ℝ) =
        (1000 : ℝ) ^ (29 / 100 : ℝ) *
          (vars.pAgitation / (vars.vCulture * sampleBioreactorParams.rhoCulture)) ^
            (29 / 100 : ℝ) := by
      rw [show 1000 * vars.pAgitation / (vars.vCulture * sampleBioreactorParams.rhoCulture) =
          1000 * (vars.pAgitation / (vars.vCulture * sampleBioreactorParams.rhoCulture)) by ring,
        Real.mul_rpow (by norm_num) (div_nonneg hpAg.le (mul_nonneg hVC.le hRho.le))]
    rw [hSplit]; ring
  have hCompRatio : literalCompressorPower sampleBioreactorParams vars.vFlowAir =
      36 * vars.pCompress := by
    rw [literalCompressorPower_apply, hAer.pCompress_eq]; ring
  have hComposedKLa : (1000 : ℝ) ^ (7 / 10 : ℝ) *
      literalKLa vars.pAgitation vars.vCulture
        (literalSuperficialVel vars.vFlowAir vars.crossArea) =
      (3600 : ℝ) ^ (1 / 5 : ℝ) * vars.kLa := by
    rw [hVelRatio, literalKLa_apply, Real.mul_rpow (by norm_num) huSPos.le]
    have hEq : (1000 : ℝ) ^ (7 / 10 : ℝ) * ((1 / 500 : ℝ) *
        (vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) *
        ((3600 : ℝ) ^ (1 / 5 : ℝ) * vars.superficialVel ^ (1 / 5 : ℝ))) =
        (3600 : ℝ) ^ (1 / 5 : ℝ) * ((1000 : ℝ) ^ (7 / 10 : ℝ) *
          literalKLa vars.pAgitation vars.vCulture vars.superficialVel) := by
      rw [literalKLa_apply]; ring
    rw [hEq, hKLaRatio]
  have hComposedOTR : (1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) *
      literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
        (literalSuperficialVel vars.vFlowAir vars.crossArea)) = vars.otr := by
    have hPow15Pos : (0 : ℝ) < (3600 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h3600Split : (3600 : ℝ) ^ (1 / 5 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) = 3600 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3600)]; norm_num
    have hStep : (3600 : ℝ) ^ (1 / 5 : ℝ) *
        ((1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) *
          literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
            (literalSuperficialVel vars.vFlowAir vars.crossArea))) =
        (3600 : ℝ) ^ (1 / 5 : ℝ) * vars.otr := by
      calc
        (3600 : ℝ) ^ (1 / 5 : ℝ) *
            ((1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) *
              literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
                (literalSuperficialVel vars.vFlowAir vars.crossArea)))
          = ((3600 : ℝ) ^ (1 / 5 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ)) *
              ((1000 : ℝ) ^ (7 / 10 : ℝ) * literalKLa vars.pAgitation vars.vCulture
                (literalSuperficialVel vars.vFlowAir vars.crossArea)) *
              (1 - sampleBioreactorParams.phi) * sampleBioreactorParams.cO2Equil := by
                rw [literalOTR_apply]; ring
        _ = 3600 * ((3600 : ℝ) ^ (1 / 5 : ℝ) * vars.kLa) *
              (1 - sampleBioreactorParams.phi) * sampleBioreactorParams.cO2Equil := by
              rw [h3600Split, hComposedKLa]
        _ = (3600 : ℝ) ^ (1 / 5 : ℝ) *
              (3600 * literalOTR sampleBioreactorParams vars.kLa) := by
              rw [literalOTR_apply]; ring
        _ = (3600 : ℝ) ^ (1 / 5 : ℝ) * vars.otr := by rw [hOTRRatio]
    exact mul_left_cancel₀ hPow15Pos.ne' hStep
  have hComposedLt : literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
      (literalSuperficialVel vars.vFlowAir vars.crossArea)) < vars.our := by
    let oLit := literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
      (literalSuperficialVel vars.vFlowAir vars.crossArea))
    have hFactorGt : 1 < (1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) := by
      have h1 : (1 : ℝ) < (1000 : ℝ) ^ (7 / 10 : ℝ) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) < (3600 : ℝ) ^ (4 / 5 : ℝ) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      nlinarith
    have hoLitPos : 0 < oLit := by
      have hFactorPos : 0 < (1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) := by positivity
      exact pos_of_mul_pos_right (hComposedOTR.symm ▸ hOtrPos) hFactorPos.le
    have hoLtOtr : oLit < vars.otr := by
      calc oLit = 1 * oLit := (one_mul oLit).symm
        _ < ((1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ)) * oLit :=
            mul_lt_mul_of_pos_right hFactorGt hoLitPos
        _ = vars.otr := hComposedOTR
    rwa [← hAer.otr_eq_our]
  exact ⟨huSPos, hkLaPos, hOtrPos, hOurPos, hVelRatio, hKLaRatio, hOTRRatio, hEpsRatio,
    hCompRatio, hComposedOTR, hComposedLt, hComposedLt.ne⟩

/-- Coherent joint operating-point witness matching `exists_joint_physical_bioreactor_solution`
where all five bioreactor subsystems hold, `0 < vars.pAgitation`, `0 < vars.vCulture`,
`0 < vars.vFlowAir`, `0 < vars.crossArea`, and plugging `literalSuperficialVel` into
`literalKLa` and `literalOTR` violates `vars.otr = vars.our` by the exact factor
`1000 ^ (7 / 10) * 3600 ^ (4 / 5)`. -/
theorem erratum_aeration_joint_operating_point_discrepancy :
    ∃ vars : BioreactorVars (Fin 3) (Fin 2),
      IsCapexEquations sampleBioreactorParams vars ∧
        IsReactorSizingEquations sampleNetwork sampleBioreactorParams vars ∧
        IsPHControlEquations sampleNetwork sampleStrainParams sampleBioreactorParams vars ∧
        IsAerationEquations sampleNetwork sampleBioreactorParams vars ∧
        IsCoolingEquations sampleBioreactorParams vars ∧
        0 < vars.vCulture ∧ 0 < vars.qTotal ∧ 0 < vars.mDotCooling ∧
        0 ≤ vars.pCooling ∧ 1 ≤ vars.numReactors ∧
        vars.numReactors ≤ sampleBioreactorParams.nRUpper ∧
        vars.vReactor ≤ sampleBioreactorParams.vRUpper ∧
        literalSuperficialVel vars.vFlowAir vars.crossArea = 3600 * vars.superficialVel ∧
        (1000 : ℝ) ^ (7 / 10 : ℝ) *
            literalKLa vars.pAgitation vars.vCulture vars.superficialVel = vars.kLa ∧
        3600 * literalOTR sampleBioreactorParams vars.kLa = vars.otr ∧
        (1000 : ℝ) ^ (29 / 100 : ℝ) *
            literalEpsGas sampleBioreactorParams vars.pAgitation vars.vCulture vars.superficialVel =
          vars.epsGas ∧
        literalCompressorPower sampleBioreactorParams vars.vFlowAir = 36 * vars.pCompress ∧
        (1000 : ℝ) ^ (7 / 10 : ℝ) * (3600 : ℝ) ^ (4 / 5 : ℝ) *
            literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
              (literalSuperficialVel vars.vFlowAir vars.crossArea)) = vars.otr ∧
        literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
          (literalSuperficialVel vars.vFlowAir vars.crossArea)) < vars.our ∧
        literalOTR sampleBioreactorParams (literalKLa vars.pAgitation vars.vCulture
          (literalSuperficialVel vars.vFlowAir vars.crossArea)) ≠ vars.our := by
  obtain ⟨hCap, hSize, hPH, hAer, hCool, hVC, hQ, hm, hPCool, hn1, hnU, hvR⟩ :=
    samplePhysicalBioreactorVars_spec
  obtain ⟨hpAg, _, hvAir, hArea⟩ := samplePhysicalBioreactorVars_positive_flows
  obtain ⟨_, _, _, _, hVel, hKLa, hOTR, hEps, hComp, hCompOTR, hLt, hNe⟩ :=
    erratum_aeration_unit_ratios hAer hvAir hArea hpAg hVC
  exact ⟨samplePhysicalBioreactorVars, hCap, hSize, hPH, hAer, hCool, hVC, hQ, hm, hPCool, hn1,
    hnU, hvR, hVel, hKLa, hOTR, hEps, hComp, hCompOTR, hLt, hNe⟩

end AerationErrata

end Papers.arxiv_2507_10128
