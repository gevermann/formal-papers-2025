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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reactor Floor, Table A.2, and Numbering-Up Cost Discrepancies for `SimulKnockReactor`

Formalizes the compiled-source discrepancies in the reactor reference-volume floor sentence,
logarithmic mean cooling-water temperature, Table A.2 combustion enthalpies, and parallel
numbering-up hourly cost multiplier from `main.tex` (Section 2.2,
Section 3.1, and Appendix Table A.2) on top of `Papers.arxiv_2507_10128.BioreactorPhysics`,
`Papers.arxiv_2507_10128.BioreactorScaling`, and `Papers.arxiv_2507_10128.BioreactorWitnesses`.
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Main declarations

- **Reactor reference-volume floor, LMTD cooling mean temperature, and Table A.2 enthalpies**:
  `Papers.arxiv_2507_10128.erratum_reactor_hourly_floor_discontinuity`,
  `Papers.arxiv_2507_10128.erratum_reactor_hourly_floor_witness`,
  `Papers.arxiv_2507_10128.lmtdCoolingMeanTemp`,
  `Papers.arxiv_2507_10128.erratum_tableA2_tMean_lt_lmtd`,
  `Papers.arxiv_2507_10128.tableA2EnthalpyCombGlucose`,
  `Papers.arxiv_2507_10128.tableA2EnthalpyCombNH3`,
  `Papers.arxiv_2507_10128.tableA2EnthalpyBiomass`,
  `Papers.arxiv_2507_10128.erratum_tableA2_combustion_sign`.
- **Numbering-up cost multiplier omission (`Eq. (7)` vs. `Eq. (15)`)**:
  `Papers.arxiv_2507_10128.literalSingleUnitHourlyCost` (with `_def` and
  `@[simp, grind =] _apply`),
  `Papers.arxiv_2507_10128.erratum_numberingUp_cost_omission_witness`.

## Source correspondence

`main.tex`:
- Section 2.2, CAPEX prose (ll. 494–495), LMTD cooling-water mean temperature prose (l. 691 vs.
  Table A.2 l. 1339), and Table A.2 combustion enthalpies
  (`\label{tab:bioreactor_parameter_values}`, ll. 1301–1303).
- Section 2.2, Hourly cost objective (`\label{eq:cost}`, l. 473), numbering-up constraint
  (`\label{eq:numbering_up}`, l. 520), and Section 3.1 3-parallel-reactor operating point (l. 846).

## Formalization Notes

Compiled-source statement discrepancies formalized below (`arXiv:2507.10128`):
1. Sentence l. 495 sets the hourly cost below `V_{R,ref}` to `C_{R,ref}` rather than amortizing
   the floored capital cost (a jump of `126000` at `V_{R,ref} = 0.5 m³`); Table A.2 lists the
   arithmetic mean `293.15 K` (`20.0 °C`) instead of the LMTD mean `≈ 294.05 K` (`20.9 °C`) from
   l. 691; and Table A.2 writes `+2805.7` for glucose combustion opposite in sign to `-382.6` and
   `-552` for ammonia and biomass.
2. Eq. (7) (`\label{eq:cost}`, l. 473) omits the parallel-reactor multiplier `n_R` on per-reactor
   investment, cooling-water, and electrical power terms when Eq. (15) (`\label{eq:numbering_up}`,
   l. 520) is active; on a 3-parallel-reactor operating point matching l. 846, `hourlyCost`
   strictly exceeds `literalSingleUnitHourlyCost` by twice the per-reactor unit cost.
-/

public section

namespace Papers.arxiv_2507_10128

/-! ### Reactor hourly-floor prose, LMTD `T_mean`, and Table A.2 enthalpy signs -/

section ReactorFloorAndTableA2

/-- On `sampleBioreactorParams`, the literal hourly-floor sentence from Section 2.2 jumps from
`40000` (for `varsSmall.vReactor < sampleBioreactorParams.vRRef = 0.5`) to `20 / 63` (at
`varsRef.vReactor = 0.5`), a discontinuous jump by factor `126000`. -/
theorem erratum_reactor_hourly_floor_discontinuity {R KO : Type*}
    {varsSmall varsRef : BioreactorVars R KO}
    (hSmall : varsSmall.vReactor < sampleBioreactorParams.vRRef)
    (hRef : varsRef.vReactor = sampleBioreactorParams.vRRef) :
    literalReactorHourlyFloor sampleBioreactorParams varsSmall = 40000 ∧
      literalReactorHourlyFloor sampleBioreactorParams varsRef = 20 / 63 ∧
      literalReactorHourlyFloor sampleBioreactorParams varsSmall /
        literalReactorHourlyFloor sampleBioreactorParams varsRef = 126000 := by
  have hRefPos : 0 < sampleBioreactorParams.vRRef := isPhysicalBioreactorParams_sample.vRRef_pos
  have hSmallVal : literalReactorHourlyFloor sampleBioreactorParams varsSmall = 40000 := by
    rw [literalReactorHourlyFloor_apply, ite_eq_left_iff.mpr fun h ↦ absurd hSmall h]; rfl
  have hRefVal : literalReactorHourlyFloor sampleBioreactorParams varsRef = 20 / 63 := by
    have hNotLt : ¬ varsRef.vReactor < sampleBioreactorParams.vRRef := by
      rw [hRef]; exact lt_irrefl _
    rw [literalReactorHourlyFloor_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hNotLt, hRef,
      div_self hRefPos.ne', Real.one_rpow, mul_one]
    change (40000 : ℝ) / (8400 * 15) = 20 / 63
    norm_num
  refine ⟨hSmallVal, hRefVal, ?_⟩
  rw [hSmallVal, hRefVal]
  norm_num

/-- Concrete `IsCapexEquations` witness comparing `vReactor = 1 / 4 < vRRef` and
`vReactor = 1 / 2 = vRRef`: the amortized hourly cost from `IsCapexEquations` stays continuous at
`20 / 63`, whereas `literalReactorHourlyFloor` jumps from `40000` to `20 / 63` (ratio `126000`). -/
theorem erratum_reactor_hourly_floor_witness :
    ∃ varsSmall varsRef : BioreactorVars (Fin 3) (Fin 2),
      0 < varsSmall.vReactor ∧ varsSmall.vReactor < sampleBioreactorParams.vRRef ∧
        varsRef.vReactor = sampleBioreactorParams.vRRef ∧
        IsCapexEquations sampleBioreactorParams varsSmall ∧
        IsCapexEquations sampleBioreactorParams varsRef ∧
        varsSmall.costReactor /
            (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) = 20 / 63 ∧
        varsRef.costReactor /
            (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) = 20 / 63 ∧
        literalReactorHourlyFloor sampleBioreactorParams varsSmall = 40000 ∧
        literalReactorHourlyFloor sampleBioreactorParams varsRef = 20 / 63 ∧
        literalReactorHourlyFloor sampleBioreactorParams varsSmall /
          literalReactorHourlyFloor sampleBioreactorParams varsRef = 126000 := by
  let varsSmall : BioreactorVars (Fin 3) (Fin 2) :=
    { sampleBioreactorVars with
      vReactor := 1 / 4
      costReactor := sampleBioreactorParams.costReactorRef *
        (max (1 / 4 : ℝ) sampleBioreactorParams.vRRef / sampleBioreactorParams.vRRef) ^
          (3 / 5 : ℝ)
      costCompress := 5840 * sampleBioreactorVars.pCompress ^ (41 / 50 : ℝ) }
  let varsRef : BioreactorVars (Fin 3) (Fin 2) :=
    { sampleBioreactorVars with
      vReactor := 1 / 2
      costReactor := sampleBioreactorParams.costReactorRef *
        (max (1 / 2 : ℝ) sampleBioreactorParams.vRRef / sampleBioreactorParams.vRRef) ^
          (3 / 5 : ℝ)
      costCompress := 5840 * sampleBioreactorVars.pCompress ^ (41 / 50 : ℝ) }
  have hCapSmall : IsCapexEquations sampleBioreactorParams varsSmall := ⟨rfl, rfl⟩
  have hCapRef : IsCapexEquations sampleBioreactorParams varsRef := ⟨rfl, rfl⟩
  have hSmallLt : varsSmall.vReactor < sampleBioreactorParams.vRRef := by
    change (1 / 4 : ℝ) < 1 / 2; norm_num
  have hRefEq : varsRef.vReactor = sampleBioreactorParams.vRRef := rfl
  obtain ⟨_, hAmortSmall⟩ := literalReactorHourlyFloor_discrepancy_sample hCapSmall hSmallLt
  have hAmortRef : varsRef.costReactor /
      (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) = 20 / 63 := by
    have hCR := hCapRef.costReactor_eq_ref_of_le isPhysicalBioreactorParams_sample.vRRef_pos
      hRefEq.le
    rw [hCR]
    change (40000 : ℝ) / (8400 * 15) = 20 / 63
    norm_num
  obtain ⟨hLitSmall, hLitRef, hLitRatio⟩ :=
    erratum_reactor_hourly_floor_discontinuity hSmallLt hRefEq
  exact ⟨varsSmall, varsRef, by change (0 : ℝ) < 1 / 4; norm_num, hSmallLt, hRefEq,
    hCapSmall, hCapRef, hAmortSmall, hAmortRef, hLitSmall, hLitRef, hLitRatio⟩

/-- Logarithmic mean temperature `tCulture - ΔT_lm` of the cooling fluid in a constant-temperature
culture vessel (`tIn < tOut < tCulture`). -/
@[expose] noncomputable def lmtdCoolingMeanTemp (tCulture tIn tOut : ℝ) : ℝ :=
  tCulture - ((tCulture - tIn) - (tCulture - tOut)) /
    Real.log ((tCulture - tIn) / (tCulture - tOut))

lemma lmtdCoolingMeanTemp_def (tCulture tIn tOut : ℝ) :
    lmtdCoolingMeanTemp tCulture tIn tOut =
      tCulture - ((tCulture - tIn) - (tCulture - tOut)) /
        Real.log ((tCulture - tIn) / (tCulture - tOut)) := rfl

@[simp, grind =] lemma lmtdCoolingMeanTemp_apply (tCulture tIn tOut : ℝ) :
    lmtdCoolingMeanTemp tCulture tIn tOut =
      tCulture - ((tCulture - tIn) - (tCulture - tOut)) /
        Real.log ((tCulture - tIn) / (tCulture - tOut)) := rfl

private lemma one_lt_log_three_and_lt_eleven_tenths :
    (1 : ℝ) < Real.log 3 ∧ Real.log 3 < 11 / 10 := by
  have hOneLt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hLtElevenTenths : Real.log 3 < 11 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hSum := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
    have hThreeLtSum :
        (3 : ℝ) < ∑ i ∈ Finset.range 6, (11 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le hThreeLtSum hSum
  exact ⟨hOneLt, hLtElevenTenths⟩

/-- Comparison between the logarithmic mean cooling-water temperature (`≈ 294.05 K`, i.e.
`20.9 °C` as stated at `main.tex:691`) and Table A.2's tabulated `sampleBioreactorParams.tMean =
293.15 K` (`20.0 °C`, equal to the arithmetic mean `(tCoolingIn + tCoolingOut) / 2`). -/
theorem erratum_tableA2_tMean_lt_lmtd :
    sampleBioreactorParams.tMean =
        (sampleBioreactorParams.tCoolingIn + sampleBioreactorParams.tCoolingOut) / 2 ∧
      sampleBioreactorParams.tMean = 29315 / 100 ∧
      1 < Real.log 3 ∧ Real.log 3 < 11 / 10 ∧
      29404 / 100 < lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
        sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut ∧
      294 < lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
        sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut ∧
      lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
        sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut < 29406 / 100 ∧
      sampleBioreactorParams.tMean < lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
        sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut := by
  have hArith : sampleBioreactorParams.tMean =
      (sampleBioreactorParams.tCoolingIn + sampleBioreactorParams.tCoolingOut) / 2 := by
    change (29315 / 100 : ℝ) = (28815 / 100 + 29815 / 100) / 2
    norm_num
  have htMeanEq : sampleBioreactorParams.tMean = 29315 / 100 := rfl
  have hLmtdEq : lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
      sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut =
      30315 / 100 - 10 / Real.log 3 := by
    rw [lmtdCoolingMeanTemp_apply]
    have hTC : sampleBioreactorParams.tCulture = 30315 / 100 := rfl
    have hTI : sampleBioreactorParams.tCoolingIn = 28815 / 100 := rfl
    have hTO : sampleBioreactorParams.tCoolingOut = 29815 / 100 := rfl
    rw [hTC, hTI, hTO]
    norm_num
  obtain ⟨hOneLt, hLtEleven⟩ := one_lt_log_three_and_lt_eleven_tenths
  have hLogPos : 0 < Real.log 3 := lt_trans zero_lt_one hOneLt
  have hLogGt : (10986122885 / 10000000000 : ℝ) < Real.log 3 := by
    have h := Real.log_three_gt_d9
    norm_num at h ⊢
    exact h
  have hDivLt : 10 / Real.log 3 < 911 / 100 := by
    rw [div_lt_iff₀ hLogPos]
    linarith
  have hDivGt : 100 / 11 < 10 / Real.log 3 := by
    rw [lt_div_iff₀ hLogPos]
    linarith
  have hGt29404 : (29404 / 100 : ℝ) < lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
      sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut := by
    rw [hLmtdEq]; linarith
  have hGt294 : (294 : ℝ) < lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
      sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut := by
    linarith
  have hLt29406 : lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
      sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut < 29406 / 100 := by
    rw [hLmtdEq]; linarith
  have hTMeanLt : sampleBioreactorParams.tMean < lmtdCoolingMeanTemp sampleBioreactorParams.tCulture
      sampleBioreactorParams.tCoolingIn sampleBioreactorParams.tCoolingOut := by
    rw [htMeanEq]; linarith
  exact ⟨hArith, htMeanEq, hOneLt, hLtEleven, hGt29404, hGt294, hLt29406, hTMeanLt⟩

/-- Tabulated enthalpy of combustion of glucose in Table A.2 (`main.tex:1301`), in `J/mmol`. -/
@[expose] def tableA2EnthalpyCombGlucose : ℝ := 2805.7

lemma tableA2EnthalpyCombGlucose_def : tableA2EnthalpyCombGlucose = 2805.7 := rfl

@[simp, grind =] lemma tableA2EnthalpyCombGlucose_eq :
    tableA2EnthalpyCombGlucose = 2805.7 := rfl

/-- Tabulated heat of combustion of ammonia in Table A.2 (`main.tex:1302`), in `J/mmol`. -/
@[expose] def tableA2EnthalpyCombNH3 : ℝ := -382.6

lemma tableA2EnthalpyCombNH3_def : tableA2EnthalpyCombNH3 = -382.6 := rfl

@[simp, grind =] lemma tableA2EnthalpyCombNH3_eq :
    tableA2EnthalpyCombNH3 = -382.6 := rfl

/-- Tabulated heat of combustion of biomass in Table A.2 (`main.tex:1303`), in `J/mmol`. -/
@[expose] def tableA2EnthalpyBiomass : ℝ := -552

lemma tableA2EnthalpyBiomass_def : tableA2EnthalpyBiomass = -552 := rfl

@[simp, grind =] lemma tableA2EnthalpyBiomass_eq :
    tableA2EnthalpyBiomass = -552 := rfl

/-- Table A.2 (`main.tex:1301–1303`) records `tableA2EnthalpyCombGlucose > 0` alongside
`tableA2EnthalpyCombNH3 < 0` and `tableA2EnthalpyBiomass < 0`, mixing opposite exothermic sign
conventions within the same combustion-enthalpy block. -/
theorem erratum_tableA2_combustion_sign :
    0 < tableA2EnthalpyCombGlucose ∧
      tableA2EnthalpyCombNH3 < 0 ∧
      tableA2EnthalpyBiomass < 0 ∧
      tableA2EnthalpyCombGlucose * tableA2EnthalpyCombNH3 < 0 ∧
      tableA2EnthalpyCombGlucose * tableA2EnthalpyBiomass < 0 := by
  rw [tableA2EnthalpyCombGlucose_eq, tableA2EnthalpyCombNH3_eq, tableA2EnthalpyBiomass_eq]
  norm_num

end ReactorFloorAndTableA2

/-! ### Numbering-up cost multiplier omission (`Eq. (7)` vs. `Eq. (15)`) -/

section NumberingUpErrata

variable {R KO : Type*}

/-- Literal single-unit hourly production cost omitting the parallel-reactor multiplier
`vars.numReactors` on per-reactor investment, cooling-water, and electrical power terms when
parallel numbering-up is active. -/
@[expose] noncomputable def literalSingleUnitHourlyCost (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : ℝ :=
  (vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
    (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
    bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling) +
    vars.vFlowOut *
      (bp.costS * vars.cSFeed +
        bp.costAcid * bp.molarMassAcid * vars.cAcid +
        bp.costBase * bp.molarMassBase * vars.cBase)

lemma literalSingleUnitHourlyCost_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    literalSingleUnitHourlyCost bp vars =
      (vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
        (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
        bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling) +
        vars.vFlowOut *
          (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
            bp.costBase * bp.molarMassBase * vars.cBase) := rfl

@[simp, grind =] lemma literalSingleUnitHourlyCost_apply (bp : BioreactorParams)
    (vars : BioreactorVars R KO) :
    literalSingleUnitHourlyCost bp vars =
      (vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
        (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
        bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling) +
        vars.vFlowOut *
          (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
            bp.costBase * bp.molarMassBase * vars.cBase) := rfl

/-- Concrete 3-parallel-reactor physical operating point on `sampleNetwork`, `sampleStrainParams`,
and `sampleBioreactorParams` where all five bioreactor equation bundles hold with
`vars.numReactors = 3`, while the numbering-up-consistent `hourlyCost` exceeds
`literalSingleUnitHourlyCost` by twice the per-reactor investment, cooling, and power cost. -/
theorem erratum_numberingUp_cost_omission_witness :
    ∃ vars : BioreactorVars (Fin 3) (Fin 2),
      IsCapexEquations sampleBioreactorParams vars ∧
        IsReactorSizingEquations sampleNetwork sampleBioreactorParams vars ∧
        IsPHControlEquations sampleNetwork sampleStrainParams sampleBioreactorParams vars ∧
        IsAerationEquations sampleNetwork sampleBioreactorParams vars ∧
        IsCoolingEquations sampleBioreactorParams vars ∧
        0 < vars.vCulture ∧ 0 < vars.diameter ∧ 0 < vars.cP ∧ 0 < vars.vFlowOut ∧
        0 < vars.flux sampleNetwork.bioIdx ∧ vars.flux sampleNetwork.bioIdx < vars.vBioMax ∧
        0 ≤ vars.pAgitation ∧ 0 < vars.our ∧ 0 < vars.qTotal ∧ 0 < vars.mDotCooling ∧
        0 ≤ vars.pCooling ∧ 0 ≤ vars.cSFeed ∧ 0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧
        0 ≤ vars.cBase ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧
        vars.numReactors = 3 ∧
        1 ≤ vars.numReactors ∧ vars.numReactors ≤ sampleBioreactorParams.nRUpper ∧
        vars.vReactor ≤ sampleBioreactorParams.vRUpper ∧
        hourlyCost sampleBioreactorParams vars -
            literalSingleUnitHourlyCost sampleBioreactorParams vars =
          2 * ((vars.costReactor + vars.costCompress) /
                (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) +
              (vars.mDotCooling / sampleBioreactorParams.rhoCooling) *
                sampleBioreactorParams.costCooling +
              sampleBioreactorParams.costPower *
                (vars.pCompress + vars.pAgitation + vars.pCooling)) ∧
        literalSingleUnitHourlyCost sampleBioreactorParams vars <
          hourlyCost sampleBioreactorParams vars := by
  obtain ⟨hCap, hSize, hPH, hAer, hCool, hVC, hQPos, hmPos, hPCool, hn1, _, hvR⟩ :=
    samplePhysicalBioreactorVars_spec
  obtain ⟨hpAgPos, hOurPos, hvAirPos, hAreaPos⟩ := samplePhysicalBioreactorVars_positive_flows
  have hbp := isPhysicalBioreactorParams_sample
  have hnPos : (0 : ℝ) < (samplePhysicalBioreactorVars.numReactors : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnNe : (samplePhysicalBioreactorVars.numReactors : ℝ) ≠ 0 := hnPos.ne'
  let vars : BioreactorVars (Fin 3) (Fin 2) :=
    { samplePhysicalBioreactorVars with
      numReactors := 3
      vFlowOut := (3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
        samplePhysicalBioreactorVars.vFlowOut
      cP := ((samplePhysicalBioreactorVars.numReactors : ℝ) / 3) *
        samplePhysicalBioreactorVars.cP }
  have hSize3 : IsReactorSizingEquations sampleNetwork sampleBioreactorParams vars := by
    refine ⟨hSize.vReactor_eq, ?_, ?_, hSize.vCulture_eq, hSize.heightCulture_eq, hSize.vGas_eq⟩
    · have h1 := hSize.vCulture_mul_numReactors_eq
      change samplePhysicalBioreactorVars.vCulture * ((3 : ℕ) : ℝ) =
        ((3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
          samplePhysicalBioreactorVars.vFlowOut) /
          samplePhysicalBioreactorVars.flux sampleNetwork.bioIdx
      calc
        samplePhysicalBioreactorVars.vCulture * ((3 : ℕ) : ℝ)
            = (3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
                (samplePhysicalBioreactorVars.vCulture *
                  (samplePhysicalBioreactorVars.numReactors : ℝ)) := by
                field_simp [hnNe]; norm_num
        _ = (3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
              (samplePhysicalBioreactorVars.vFlowOut /
                samplePhysicalBioreactorVars.flux sampleNetwork.bioIdx) := by rw [h1]
        _ = ((3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
              samplePhysicalBioreactorVars.vFlowOut) /
              samplePhysicalBioreactorVars.flux sampleNetwork.bioIdx := by ring
    · have h2 := hSize.vFlowOut_eq
      change (3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
          samplePhysicalBioreactorVars.vFlowOut =
        sampleBioreactorParams.annualProdCapacity /
          (sampleBioreactorParams.tAnnual *
            (((samplePhysicalBioreactorVars.numReactors : ℝ) / 3) *
              samplePhysicalBioreactorVars.cP))
      rw [h2]
      calc (3 / (samplePhysicalBioreactorVars.numReactors : ℝ)) *
              (sampleBioreactorParams.annualProdCapacity /
                (sampleBioreactorParams.tAnnual * samplePhysicalBioreactorVars.cP))
          = (sampleBioreactorParams.annualProdCapacity /
              (sampleBioreactorParams.tAnnual * samplePhysicalBioreactorVars.cP)) /
              ((samplePhysicalBioreactorVars.numReactors : ℝ) / 3) := by ring
        _ = sampleBioreactorParams.annualProdCapacity /
              ((sampleBioreactorParams.tAnnual * samplePhysicalBioreactorVars.cP) *
                ((samplePhysicalBioreactorVars.numReactors : ℝ) / 3)) := div_div _ _ _
        _ = _ := by ring
  have hcP0Pos : 0 < samplePhysicalBioreactorVars.cP :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos (mul_pos hVC (by norm_num)))
  have hcPPos : 0 < vars.cP := mul_pos (div_pos hnPos (by norm_num)) hcP0Pos
  have hvFlow0Pos : 0 < samplePhysicalBioreactorVars.vFlowOut := mul_pos hVC (by norm_num)
  have hvFlowPos : 0 < vars.vFlowOut := mul_pos (div_pos (by norm_num) hnPos) hvFlow0Pos
  have hcBioNn : 0 ≤ vars.cBio :=
    div_nonneg (mul_nonneg (by norm_num) hOurPos.le)
      (mul_nonneg (by norm_num) hbp.molarMassO2_pos.le)
  have huSPos : 0 < vars.superficialVel := by
    change 0 < samplePhysicalBioreactorVars.superficialVel
    rw [hAer.superficialVel_eq]
    exact div_pos hvAirPos (mul_pos (by norm_num) hAreaPos)
  have hEpsPos : 0 < vars.epsGas := by
    change 0 < samplePhysicalBioreactorVars.epsGas
    rw [hAer.epsGas_corr_eq]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos
      (div_pos (mul_pos (by norm_num) hpAgPos) (mul_pos hVC hbp.rhoCulture_pos)) _))
      (Real.rpow_pos_of_pos huSPos _)
  have hSumHeightNn : 0 ≤ vars.heightCulture + vars.heightGas := by
    have hNumNn : 0 ≤ vars.mDotCooling * sampleBioreactorParams.gravity *
        (vars.heightCulture + vars.heightGas) := by
      have hDenPos : 0 < (3600000 : ℝ) * sampleBioreactorParams.etaPump :=
        mul_pos (by norm_num) hbp.etaPump_pos
      have hMul := mul_nonneg hPCool hDenPos.le
      rwa [hCool.pCooling_eq, div_mul_cancel₀ _ hDenPos.ne'] at hMul
    exact nonneg_of_mul_nonneg_right hNumNn (mul_pos hmPos hbp.gravity_pos)
  have hSumVolEq : vars.vGas + vars.vCulture =
      vars.crossArea * (vars.heightCulture + vars.heightGas) := by
    rw [hSize3.vGas_eq, hSize3.vCulture_eq, hAer.crossArea_eq]; ring
  have hSumVolNn : 0 ≤ vars.vGas + vars.vCulture := by
    rw [hSumVolEq]; exact mul_nonneg hAreaPos.le hSumHeightNn
  have hSumVolPos : 0 < vars.vGas + vars.vCulture := by
    refine lt_of_le_of_ne hSumVolNn ?_
    intro hZero
    have hEpsZero : vars.epsGas = 0 := by
      rw [hAer.epsGas_vol_eq, ← hZero, div_zero]
    exact hEpsPos.ne' hEpsZero
  have hVGasPos : 0 < vars.vGas := by
    have hMul : vars.epsGas * (vars.vGas + vars.vCulture) = vars.vGas := by
      rw [hAer.epsGas_vol_eq, div_mul_cancel₀ _ hSumVolPos.ne']
    rw [← hMul]
    exact mul_pos hEpsPos hSumVolPos
  have hEpsLt : vars.epsGas < 1 := by
    rw [hAer.epsGas_vol_eq, div_lt_one hSumVolPos]
    linarith
  have hDiff : hourlyCost sampleBioreactorParams vars -
      literalSingleUnitHourlyCost sampleBioreactorParams vars =
      2 * ((vars.costReactor + vars.costCompress) /
            (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) +
          (vars.mDotCooling / sampleBioreactorParams.rhoCooling) *
            sampleBioreactorParams.costCooling +
          sampleBioreactorParams.costPower *
            (vars.pCompress + vars.pAgitation + vars.pCooling)) := by
    rw [hourlyCost_apply, literalSingleUnitHourlyCost_apply]
    have hn3 : (vars.numReactors : ℝ) = 3 := by change ((3 : ℕ) : ℝ) = 3; norm_num
    rw [hn3]; ring
  have hpCompNn : 0 ≤ vars.pCompress := by
    change 0 ≤ samplePhysicalBioreactorVars.pCompress
    rw [hAer.pCompress_eq_fromVolFlow]
    exact compressorPowerFromVolFlow_nonneg hbp hvAirPos.le
  have hCRPos : 0 < vars.costReactor := by
    change 0 < samplePhysicalBioreactorVars.costReactor
    rw [hCap.costReactor_eq]
    exact mul_pos hbp.costReactorRef_pos (Real.rpow_pos_of_pos
      (div_pos (lt_of_lt_of_le hbp.vRRef_pos (le_max_right _ _)) hbp.vRRef_pos) _)
  have hCCNonneg : 0 ≤ vars.costCompress := hCap.costCompress_nonneg hpCompNn
  have hInvPos : 0 < (vars.costReactor + vars.costCompress) /
      (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) :=
    div_pos (add_pos_of_pos_of_nonneg hCRPos hCCNonneg)
      (mul_pos hbp.tAnnual_pos hbp.tAmortization_pos)
  have hCoolNn : 0 ≤ (vars.mDotCooling / sampleBioreactorParams.rhoCooling) *
      sampleBioreactorParams.costCooling :=
    mul_nonneg (div_nonneg hmPos.le hbp.rhoCooling_pos.le) hbp.costCooling_nonneg
  have hPowNn : 0 ≤ sampleBioreactorParams.costPower *
      (vars.pCompress + vars.pAgitation + vars.pCooling) :=
    mul_nonneg hbp.costPower_nonneg (add_nonneg (add_nonneg hpCompNn hpAgPos.le) hPCool)
  have hLt : literalSingleUnitHourlyCost sampleBioreactorParams vars <
      hourlyCost sampleBioreactorParams vars := by linarith
  exact ⟨vars, hCap, hSize3, hPH, hAer, hCool, hVC, by change (0 : ℝ) < 1; norm_num, hcPPos,
    hvFlowPos, by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 73 / 100; norm_num,
    hpAgPos.le, hOurPos, hQPos, hmPos, hPCool, by change (0 : ℝ) ≤ 1; norm_num, hcBioNn,
    by change (0 : ℝ) ≤ 1 / 10 ^ 7; norm_num, by change (0 : ℝ) ≤ 0; norm_num, hVGasPos.le, hEpsLt,
    rfl, by change 1 ≤ 3; decide, by change 3 ≤ 10; decide, hvR, hDiff, hLt⟩

end NumberingUpErrata

end Papers.arxiv_2507_10128
