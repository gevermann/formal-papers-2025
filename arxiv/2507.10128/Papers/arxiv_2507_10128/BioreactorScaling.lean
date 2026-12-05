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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bioreactor Conservation Laws and Capacity Scaling

Physical conservation laws, thermodynamic and hydraulic identities, and sublinear power-law
economies-of-scale theorems (including below-reference-volume floor scaling and coupled
gas-holdup capacity scaling from `main.tex`, Section 3.2,
ll. 889–901) for `SimulKnockReactor`. Errata comparison lemmas and the constructive joint
non-vacuity witnesses live in `Papers.arxiv_2507_10128.BioreactorWitnesses`.

## Main declarations

- **Physical and hydraulic conservation laws**:
  `Papers.arxiv_2507_10128.IsPHControlEquations.pH_mem_Ioo`,
  `Papers.arxiv_2507_10128.IsPHControlEquations.gamma_pos_and_le_one`,
  `Papers.arxiv_2507_10128.IsPHControlEquations.vBioMax_eq_cpmMaxGrowth`,
  `Papers.arxiv_2507_10128.IsPHControlEquations.vBioMax_pos_and_le_vBioOpt`,
  `Papers.arxiv_2507_10128.qTotal_pos_of_isCoolingEquations`,
  `Papers.arxiv_2507_10128.mDotCooling_pos_of_isCoolingEquations`,
  `Papers.arxiv_2507_10128.pCooling_nonneg_of_isCoolingEquations`,
  `Papers.arxiv_2507_10128.pCooling_nonneg_of_isReactorSizingEquations`,
  `Papers.arxiv_2507_10128.compressorPower_idealGas_equiv`,
  `Papers.arxiv_2507_10128.compressorPowerFromMoleFlow_eq_compressorPowerFromVolFlow`,
  `Papers.arxiv_2507_10128.compressorPowerFromVolFlow_nonneg`,
  `Papers.arxiv_2507_10128.residenceTime_eq_inv_growthRate`,
  `Papers.arxiv_2507_10128.spaceTimeProductivity_eq_cP_mul_vBio`,
  `Papers.arxiv_2507_10128.specificCost_eq_hourlyCost_div_massFlow`,
  `Papers.arxiv_2507_10128.hourlyCost_nonneg`.
- **Economies of scale and capacity scaling**:
  `Papers.arxiv_2507_10128.rpow_sub_one_strictAntiOn`,
  `Papers.arxiv_2507_10128.rpow_sub_one_tendsto_zero`,
  `Papers.arxiv_2507_10128.reactorRawCostPerVolume_strictAntiOn`,
  `Papers.arxiv_2507_10128.reactorRawCostPerVolume_tendsto_zero`,
  `Papers.arxiv_2507_10128.reactorCostPerVolume_strictAntiOn`,
  `Papers.arxiv_2507_10128.reactorCostPerVolume_tendsto_zero`,
  `Papers.arxiv_2507_10128.compressorCostPerPower_strictAntiOn`,
  `Papers.arxiv_2507_10128.compressorCostPerPower_tendsto_zero`,
  `Papers.arxiv_2507_10128.specificReactorCapex`,
  `Papers.arxiv_2507_10128.specificMaterialOpex`,
  `Papers.arxiv_2507_10128.specificReactorCapex_eq_rpow`,
  `Papers.arxiv_2507_10128.specificReactorCapex_strictAnti_capacity`,
  `Papers.arxiv_2507_10128.specificMaterialOpex_eq_inv_cP`,
  `Papers.arxiv_2507_10128.specificReactorCapex_eq_inv_capacity_of_le_vRRef`,
  `Papers.arxiv_2507_10128.specificReactorCapex_strictAnti_of_le_vRRef`,
  `Papers.arxiv_2507_10128.epsGas_strictMono_capacity_of_same_strain`,
  `Papers.arxiv_2507_10128.specificReactorCapex_strictAnti_capacity_coupled`.

## Source correspondence

`main.tex`:
- Section 2.2: Eqs. (7)–(35), `\label{eq:cost}`–`\label{eq:power_cooling}` (ll. 472–692),
  including reference-volume capital floor (`vReactor ≤ vRRef`, ll. 494–495).
- Section 3.2: economies-of-scale behavior with increasing annual production capacity and
  coupled superficial-velocity / gas-holdup variation (ll. 889–901, 1056).
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open Filter
open scoped Topology

/-! ### Physical, thermodynamic, and process-engineering theorems -/

section PhysicalTheorems

variable {M R KO : Type*}

/-- Under `IsPHControlEquations` and `IsPhysicalBioreactorParams`, `vars.pH` lies strictly inside
`(bp.pHMin, bp.pHMax)`. -/
theorem IsPHControlEquations.pH_mem_Ioo {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hPH : IsPHControlEquations net sp bp vars) (hbp : IsPhysicalBioreactorParams bp) :
    vars.pH ∈ Set.Ioo bp.pHMin bp.pHMax :=
  ⟨lt_of_lt_of_le hbp.pHMin_lt_pHLower hPH.pHLower_le_pH,
    lt_of_le_of_lt hPH.pH_le_pHUpper hbp.pHUpper_lt_pHMax⟩

/-- Under `IsPHControlEquations` and `IsPhysicalBioreactorParams`, `0 < vars.gamma ≤ 1`. -/
theorem IsPHControlEquations.gamma_pos_and_le_one {net : MetabolicNetwork M R KO}
    {sp : StrainParams} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hPH : IsPHControlEquations net sp bp vars) (hbp : IsPhysicalBioreactorParams bp) :
    0 < vars.gamma ∧ vars.gamma ≤ 1 := by
  have hpH := hPH.pH_mem_Ioo hbp
  rw [hPH.gamma_eq]
  exact ⟨cpmFactor_pos_of_mem_Ioo hpH, cpmFactor_le_one_of_mem_Ioo hpH⟩

/-- Under `IsPHControlEquations`, `vars.vBioMax` equals `cpmMaxGrowth`. -/
theorem IsPHControlEquations.vBioMax_eq_cpmMaxGrowth {net : MetabolicNetwork M R KO}
    {sp : StrainParams} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hPH : IsPHControlEquations net sp bp vars) :
    vars.vBioMax = cpmMaxGrowth sp.vBioOpt bp.pHMin bp.pHMax bp.pHOpt vars.pH := by
  rw [hPH.vBioMax_eq, hPH.gamma_eq, cpmMaxGrowth_apply]

/-- Under `IsPHControlEquations` and physical parameters, `0 < vars.vBioMax ≤ sp.vBioOpt`. -/
theorem IsPHControlEquations.vBioMax_pos_and_le_vBioOpt {net : MetabolicNetwork M R KO}
    {sp : StrainParams} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hPH : IsPHControlEquations net sp bp vars) (hsp : IsPhysicalStrainParams sp)
    (hbp : IsPhysicalBioreactorParams bp) : 0 < vars.vBioMax ∧ vars.vBioMax ≤ sp.vBioOpt := by
  have hpH := hPH.pH_mem_Ioo hbp
  rw [hPH.vBioMax_eq_cpmMaxGrowth]
  exact ⟨cpmMaxGrowth_pos_of_mem_Ioo hsp.vBioOpt_pos hpH,
    cpmMaxGrowth_le_vBioOpt_of_mem_Ioo hsp.vBioOpt_pos.le hpH⟩

/-- Under `IsCoolingEquations` and physical bioreactor parameters, nonnegative agitation power and
positive oxygen uptake and culture volume yield strictly positive total heat generation. -/
theorem qTotal_pos_of_isCoolingEquations {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hCool : IsCoolingEquations bp vars) (hbp : IsPhysicalBioreactorParams bp)
    (hpAg : 0 ≤ vars.pAgitation) (hOur : 0 < vars.our) (hVC : 0 < vars.vCulture) :
    0 < vars.qTotal := by
  have hMetPos : 0 < vars.qMet := by
    rw [hCool.qMet_eq]
    exact mul_pos (mul_pos (by norm_num) hbp.delta_pos)
      (div_pos (mul_pos hOur hVC) hbp.molarMassO2_pos)
  have hAgNonneg : 0 ≤ vars.qAgitation := by rw [hCool.qAgitation_eq]; exact hpAg
  rw [hCool.qTotal_eq]; linarith

/-- Under `IsCoolingEquations` and physical bioreactor parameters, nonnegative agitation power and
positive oxygen uptake and culture volume require a strictly positive cooling-water mass flow. -/
theorem mDotCooling_pos_of_isCoolingEquations {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hCool : IsCoolingEquations bp vars) (hbp : IsPhysicalBioreactorParams bp)
    (hpAg : 0 ≤ vars.pAgitation) (hOur : 0 < vars.our) (hVC : 0 < vars.vCulture) :
    0 < vars.mDotCooling := by
  have hQPos : 0 < vars.qTotal := qTotal_pos_of_isCoolingEquations hCool hbp hpAg hOur hVC
  have hDenPos : 0 < bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) :=
    mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos
  rw [hCool.qTotal_cooling_eq] at hQPos
  have hNumPos : 0 < vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) :=
    (div_pos_iff_of_pos_right (by norm_num)).mp hQPos
  have hMul : 0 < vars.mDotCooling * (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) := by
    linarith [show vars.mDotCooling * (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) =
      vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) by ring]
  exact pos_of_mul_pos_left hMul hDenPos.le

/-- Under `IsCoolingEquations` and physical parameters, nonnegative total reactor height
`vars.heightCulture + vars.heightGas` guarantees nonnegative cooling pumping power. -/
theorem pCooling_nonneg_of_isCoolingEquations {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hCool : IsCoolingEquations bp vars) (hbp : IsPhysicalBioreactorParams bp)
    (hpAg : 0 ≤ vars.pAgitation) (hOur : 0 < vars.our) (hVC : 0 < vars.vCulture)
    (hHeight : 0 ≤ vars.heightCulture + vars.heightGas) : 0 ≤ vars.pCooling := by
  have hmPos := mDotCooling_pos_of_isCoolingEquations hCool hbp hpAg hOur hVC
  rw [hCool.pCooling_eq]
  exact div_nonneg (mul_nonneg (mul_nonneg hmPos.le hbp.gravity_pos.le) hHeight)
    (mul_nonneg (by norm_num) hbp.etaPump_pos.le)

/-- When reactor sizing equations also hold with positive diameter and nonnegative gas holdup
volume, cooling positivity follows directly without assuming height signs separately. -/
theorem pCooling_nonneg_of_isReactorSizingEquations {net : MetabolicNetwork M R KO}
    {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hSize : IsReactorSizingEquations net bp vars) (hCool : IsCoolingEquations bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hDiam : 0 < vars.diameter) (hVGas : 0 ≤ vars.vGas)
    (hpAg : 0 ≤ vars.pAgitation) (hOur : 0 < vars.our) (hVC : 0 < vars.vCulture) :
    0 ≤ vars.pCooling := by
  have hHC : 0 ≤ vars.heightCulture := by
    rw [hSize.heightCulture_eq]; exact mul_nonneg hbp.aspectRatio_pos.le hDiam.le
  have hAreaPos : 0 < Real.pi / 4 * vars.diameter ^ 2 :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos hDiam)
  have hHG : 0 ≤ vars.heightGas := by
    have hEq := hSize.vGas_eq
    exact nonneg_of_mul_nonneg_right (by linarith) hAreaPos
  exact pCooling_nonneg_of_isCoolingEquations hCool hbp hpAg hOur hVC (add_nonneg hHC hHG)

/-- Pure algebraic ideal-gas equivalence equating the molar-flow and volumetric-flow forms of
adiabatic isentropic compression power whenever `p0 * vFlowAir = nDotAir * R * T`. -/
theorem compressorPower_idealGas_equiv {p0 pAir vFlowAir nDotAir R T eta alpha : ℝ}
    (hGas : p0 * vFlowAir = nDotAir * R * T) :
    nDotAir * (1 / eta) * (alpha / (alpha - 1)) * R * T *
        ((pAir / p0) ^ ((alpha - 1) / alpha) - 1) =
      p0 * vFlowAir * (1 / eta) * (alpha / (alpha - 1)) *
        ((pAir / p0) ^ ((alpha - 1) / alpha) - 1) := by
  calc
    nDotAir * (1 / eta) * (alpha / (alpha - 1)) * R * T *
        ((pAir / p0) ^ ((alpha - 1) / alpha) - 1)
      = (nDotAir * R * T) * (1 / eta) * (alpha / (alpha - 1)) *
          ((pAir / p0) ^ ((alpha - 1) / alpha) - 1) := by ring
    _ = (p0 * vFlowAir) * (1 / eta) * (alpha / (alpha - 1)) *
          ((pAir / p0) ^ ((alpha - 1) / alpha) - 1) := by rw [← hGas]
    _ = p0 * vFlowAir * (1 / eta) * (alpha / (alpha - 1)) *
          ((pAir / p0) ^ ((alpha - 1) / alpha) - 1) := by ring

/-- SI-coherent ideal-gas equivalence in `kW`: under
`100000 * bp.p0 * vFlowAir = nDotAir * bp.idealGasConst * T` (converting `bp.p0` from `bar` to
`Pa`), `compressorPowerFromMoleFlow` equals `compressorPowerFromVolFlow`. -/
theorem compressorPowerFromMoleFlow_eq_compressorPowerFromVolFlow (bp : BioreactorParams)
    {vFlowAir nDotAir T : ℝ}
    (hGas : 100000 * bp.p0 * vFlowAir = nDotAir * bp.idealGasConst * T) :
    compressorPowerFromMoleFlow bp nDotAir T = compressorPowerFromVolFlow bp vFlowAir := by
  rw [compressorPowerFromMoleFlow_apply, compressorPowerFromVolFlow_apply]
  calc
    nDotAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) * bp.idealGasConst * T *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) / 3600000
      = (nDotAir * bp.idealGasConst * T) * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
          ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) / 3600000 := by ring
    _ = (100000 * bp.p0 * vFlowAir) * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
          ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) / 3600000 := by rw [← hGas]
    _ = (100000 / 3600000 : ℝ) * bp.p0 * vFlowAir * (1 / bp.etaCompress) *
          (bp.alpha / (bp.alpha - 1)) * ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) := by
          ring

/-- Under physical bioreactor parameters and nonnegative volumetric air flow, adiabatic
compression power is nonnegative. -/
theorem compressorPowerFromVolFlow_nonneg {bp : BioreactorParams} {vFlowAir : ℝ}
    (hbp : IsPhysicalBioreactorParams bp) (hvAir : 0 ≤ vFlowAir) :
    0 ≤ compressorPowerFromVolFlow bp vFlowAir := by
  rw [compressorPowerFromVolFlow_apply]
  have hAlphaSub : 0 < bp.alpha - 1 := sub_pos.mpr hbp.one_lt_alpha
  have hAlphaPos : 0 < bp.alpha := lt_trans zero_lt_one hbp.one_lt_alpha
  have hPowGeOne : 1 ≤ (bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) :=
    Real.one_le_rpow ((one_le_div hbp.p0_pos).mpr hbp.p0_le_pAir)
      (div_nonneg hAlphaSub.le hAlphaPos.le)
  have hLead : 0 ≤ (100000 / 3600000 : ℝ) * bp.p0 * vFlowAir * (1 / bp.etaCompress) *
      (bp.alpha / (bp.alpha - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hbp.p0_pos.le) hvAir)
      (one_div_nonneg.mpr hbp.etaCompress_pos.le)) (div_nonneg hAlphaPos.le hAlphaSub.le)
  exact mul_nonneg hLead (sub_nonneg.mpr hPowGeOne)

/-- Under `IsReactorSizingEquations` with nonzero outflow `vars.vFlowOut` and nonzero growth rate
`vars.flux net.bioIdx`, the total hydraulic residence time across all `vars.numReactors` parallel
tanks equals `1 / vars.flux net.bioIdx`. -/
theorem residenceTime_eq_inv_growthRate {net : MetabolicNetwork M R KO} {bp : BioreactorParams}
    {vars : BioreactorVars R KO} (hSize : IsReactorSizingEquations net bp vars)
    (hFlow : vars.vFlowOut ≠ 0) (hBio : vars.flux net.bioIdx ≠ 0) :
    (vars.numReactors : ℝ) * vars.vCulture / vars.vFlowOut = 1 / vars.flux net.bioIdx := by
  have hEq := hSize.vCulture_mul_numReactors_eq
  calc
    (vars.numReactors : ℝ) * vars.vCulture / vars.vFlowOut
      = (vars.vCulture * (vars.numReactors : ℝ)) / vars.vFlowOut := by ring
    _ = (vars.vFlowOut / vars.flux net.bioIdx) / vars.vFlowOut := by rw [hEq]
    _ = 1 / vars.flux net.bioIdx := by field_simp [hFlow, hBio]

/-- Space-time productivity identity: total hourly product mass flow per total culture volume
equals `vars.cP * vars.flux net.bioIdx`. -/
theorem spaceTimeProductivity_eq_cP_mul_vBio {net : MetabolicNetwork M R KO}
    {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hSize : IsReactorSizingEquations net bp vars) (hAnnual : bp.tAnnual ≠ 0)
    (hCap : bp.annualProdCapacity ≠ 0) (hcP : vars.cP ≠ 0) (hBio : vars.flux net.bioIdx ≠ 0) :
    (bp.annualProdCapacity / bp.tAnnual) / ((vars.numReactors : ℝ) * vars.vCulture) =
      vars.cP * vars.flux net.bioIdx := by
  have hFlowPos : vars.vFlowOut ≠ 0 := by
    rw [hSize.vFlowOut_eq]; exact div_ne_zero hCap (mul_ne_zero hAnnual hcP)
  have hMassFlow : bp.annualProdCapacity / bp.tAnnual = vars.vFlowOut * vars.cP := by
    rw [hSize.vFlowOut_eq]; field_simp [hAnnual, hcP]
  have hVol : (vars.numReactors : ℝ) * vars.vCulture = vars.vFlowOut / vars.flux net.bioIdx := by
    linarith [hSize.vCulture_mul_numReactors_eq]
  rw [hMassFlow, hVol]; field_simp [hFlowPos, hBio]

/-- Under `IsReactorSizingEquations`, `specificCost` equals `hourlyCost` divided by the hourly
product mass outflow `vars.vFlowOut * vars.cP`. -/
theorem specificCost_eq_hourlyCost_div_massFlow {net : MetabolicNetwork M R KO}
    {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hSize : IsReactorSizingEquations net bp vars) (hAnnual : bp.tAnnual ≠ 0)
    (hCap : bp.annualProdCapacity ≠ 0) (hcP : vars.cP ≠ 0) :
    specificCost bp vars = hourlyCost bp vars / (vars.vFlowOut * vars.cP) := by
  rw [specificCost_apply, hSize.vFlowOut_eq]; field_simp [hAnnual, hCap, hcP]

/-- Under physical bioreactor parameters and nonnegative operating quantities, `hourlyCost` is
nonnegative. -/
theorem hourlyCost_nonneg {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hbp : IsPhysicalBioreactorParams bp) (hCR : 0 ≤ vars.costReactor)
    (hCC : 0 ≤ vars.costCompress) (hm : 0 ≤ vars.mDotCooling) (hpComp : 0 ≤ vars.pCompress)
    (hpAg : 0 ≤ vars.pAgitation) (hpCool : 0 ≤ vars.pCooling) (hvOut : 0 ≤ vars.vFlowOut)
    (hcS : 0 ≤ vars.cSFeed) (hcAcid : 0 ≤ vars.cAcid) (hcBase : 0 ≤ vars.cBase) :
    0 ≤ hourlyCost bp vars := by
  rw [hourlyCost_apply]
  have hInv : 0 ≤ (vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) :=
    div_nonneg (add_nonneg hCR hCC) (mul_pos hbp.tAnnual_pos hbp.tAmortization_pos).le
  have hCoolAgent : 0 ≤ (vars.mDotCooling / bp.rhoCooling) * bp.costCooling :=
    mul_nonneg (div_nonneg hm hbp.rhoCooling_pos.le) hbp.costCooling_nonneg
  have hPow : 0 ≤ bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling) :=
    mul_nonneg hbp.costPower_nonneg (add_nonneg (add_nonneg hpComp hpAg) hpCool)
  have hUnit : 0 ≤ (vars.numReactors : ℝ) *
      ((vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
        (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
        bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling)) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg hInv hCoolAgent) hPow)
  have hMat : 0 ≤ vars.vFlowOut * (bp.costS * vars.cSFeed +
      bp.costAcid * bp.molarMassAcid * vars.cAcid +
      bp.costBase * bp.molarMassBase * vars.cBase) :=
    mul_nonneg hvOut (add_nonneg
      (add_nonneg (mul_nonneg hbp.costS_nonneg hcS)
        (mul_nonneg (mul_nonneg hbp.costAcid_nonneg hbp.molarMassAcid_pos.le) hcAcid))
      (mul_nonneg (mul_nonneg hbp.costBase_nonneg hbp.molarMassBase_pos.le) hcBase))
  exact add_nonneg hUnit hMat

end PhysicalTheorems

/-! ### Sublinear power-law economies of scale and capacity scaling -/

section EconomiesOfScale

variable {M R KO : Type*}

private lemma rpow_div_self_eq {C p x : ℝ} (hx : 0 < x) :
    (C * x ^ p) / x = C * x ^ (p - 1) := by
  calc
    (C * x ^ p) / x = C * (x ^ p / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = C * x ^ (p - 1) := by rw [← Real.rpow_sub hx]

/-- Sublinear power-law economies of scale: for `0 < C` and `p < 1`, `x ↦ (C * x ^ p) / x` is
strictly decreasing on `(0, ∞)`. -/
theorem rpow_sub_one_strictAntiOn {C p : ℝ} (hC : 0 < C) (hp : p < 1) :
    StrictAntiOn (fun x : ℝ ↦ (C * x ^ p) / x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [rpow_div_self_eq hx, rpow_div_self_eq hy]
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hp) hx hy hxy) hC

/-- Sublinear power-law asymptotics: for `p < 1`, `x ↦ (C * x ^ p) / x` tends to `0` as
`x → +∞`. -/
theorem rpow_sub_one_tendsto_zero (C : ℝ) {p : ℝ} (hp : p < 1) :
    Tendsto (fun x : ℝ ↦ (C * x ^ p) / x) atTop (𝓝 0) := by
  have hPos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hEq : (fun x : ℝ ↦ C * x ^ (p - 1)) =ᶠ[atTop] (fun x : ℝ ↦ (C * x ^ p) / x) :=
    hPos.mono fun _ hx ↦ (rpow_div_self_eq hx).symm
  have hTend : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 - p))) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul C
  simp only [mul_zero, neg_sub] at hTend
  exact hTend.congr' hEq

/-- Raw reactor capital cost per unit reactor volume (`p = 3 / 5`) is strictly decreasing on
`(0, ∞)` whenever `0 < bp.costReactorRef` and `0 < bp.vRRef`. -/
theorem reactorRawCostPerVolume_strictAntiOn {bp : BioreactorParams}
    (hCR : 0 < bp.costReactorRef) (hvR : 0 < bp.vRRef) :
    StrictAntiOn
      (fun vR : ℝ ↦ (bp.costReactorRef * (vR / bp.vRRef) ^ (3 / 5 : ℝ)) / vR)
      (Set.Ioi 0) := by
  let C : ℝ := bp.costReactorRef / bp.vRRef ^ (3 / 5 : ℝ)
  have hC : 0 < C := div_pos hCR (Real.rpow_pos_of_pos hvR _)
  have hAnti := rpow_sub_one_strictAntiOn hC (p := (3 / 5 : ℝ)) (by norm_num)
  intro x hx y hy hxy
  dsimp only
  rw [Real.div_rpow (Set.mem_Ioi.mp hx).le hvR.le, Real.div_rpow (Set.mem_Ioi.mp hy).le hvR.le]
  have hxEq : bp.costReactorRef * (x ^ (3 / 5 : ℝ) / bp.vRRef ^ (3 / 5 : ℝ)) / x =
      (C * x ^ (3 / 5 : ℝ)) / x := by dsimp [C]; ring
  have hyEq : bp.costReactorRef * (y ^ (3 / 5 : ℝ) / bp.vRRef ^ (3 / 5 : ℝ)) / y =
      (C * y ^ (3 / 5 : ℝ)) / y := by dsimp [C]; ring
  rw [hxEq, hyEq]
  exact hAnti hx hy hxy

/-- Raw reactor capital cost per unit reactor volume (`p = 3 / 5`) tends to `0` as `vR → +∞`. -/
theorem reactorRawCostPerVolume_tendsto_zero {bp : BioreactorParams} (hvR : 0 < bp.vRRef) :
    Tendsto (fun vR : ℝ ↦ (bp.costReactorRef * (vR / bp.vRRef) ^ (3 / 5 : ℝ)) / vR)
      atTop (𝓝 0) := by
  let C : ℝ := bp.costReactorRef / bp.vRRef ^ (3 / 5 : ℝ)
  have hEq : (fun vR : ℝ ↦ (C * vR ^ (3 / 5 : ℝ)) / vR) =ᶠ[atTop]
      (fun vR : ℝ ↦ (bp.costReactorRef * (vR / bp.vRRef) ^ (3 / 5 : ℝ)) / vR) :=
    (eventually_gt_atTop 0).mono fun vR hv ↦ by
      dsimp only; rw [Real.div_rpow hv.le hvR.le]; dsimp [C]; ring
  exact (rpow_sub_one_tendsto_zero C (p := (3 / 5 : ℝ)) (by norm_num)).congr' hEq

/-- Floored reactor capital cost per unit reactor volume (including `max vR bp.vRRef`) is
strictly decreasing across all `vR ∈ (0, ∞)`. -/
theorem reactorCostPerVolume_strictAntiOn {bp : BioreactorParams}
    (hCR : 0 < bp.costReactorRef) (hvR : 0 < bp.vRRef) :
    StrictAntiOn
      (fun vR : ℝ ↦ (bp.costReactorRef * (max vR bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ)) / vR)
      (Set.Ioi 0) := by
  have hRaw := reactorRawCostPerVolume_strictAntiOn hCR hvR
  intro x hx y hy hxy
  dsimp only
  rcases le_or_gt x bp.vRRef with hxr | hrx
  · rcases le_or_gt y bp.vRRef with hyr | hry
    · simp only [max_eq_right hxr, max_eq_right hyr, div_self hvR.ne', Real.one_rpow, mul_one]
      exact div_lt_div_of_pos_left hCR hx hxy
    · rw [max_eq_left hry.le, max_eq_right hxr, div_self hvR.ne', Real.one_rpow, mul_one]
      have hStep1 : (bp.costReactorRef * (y / bp.vRRef) ^ (3 / 5 : ℝ)) / y <
          bp.costReactorRef / bp.vRRef := by
        have hrEq : bp.costReactorRef / bp.vRRef =
            (bp.costReactorRef * (bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ)) / bp.vRRef := by
          rw [div_self hvR.ne', Real.one_rpow, mul_one]
        rw [hrEq]; exact hRaw hvR hy hry
      exact lt_of_lt_of_le hStep1 (div_le_div_of_nonneg_left hCR.le hx hxr)
  · simp only [max_eq_left hrx.le, max_eq_left (lt_trans hrx hxy).le]
    exact hRaw hx hy hxy

/-- Floored reactor capital cost per unit reactor volume tends to `0` as `vR → +∞`. -/
theorem reactorCostPerVolume_tendsto_zero {bp : BioreactorParams} (hvR : 0 < bp.vRRef) :
    Tendsto
      (fun vR : ℝ ↦ (bp.costReactorRef * (max vR bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ)) / vR)
      atTop (𝓝 0) := by
  have hEq : (fun vR : ℝ ↦ (bp.costReactorRef * (vR / bp.vRRef) ^ (3 / 5 : ℝ)) / vR) =ᶠ[atTop]
      (fun vR : ℝ ↦ (bp.costReactorRef * (max vR bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ)) / vR) :=
    (eventually_ge_atTop bp.vRRef).mono fun vR hv ↦ by dsimp only; rw [max_eq_left hv]
  exact (reactorRawCostPerVolume_tendsto_zero hvR).congr' hEq

/-- Compressor capital cost per unit compressor power (`p = 41 / 50`) is strictly decreasing on
`(0, ∞)`. -/
theorem compressorCostPerPower_strictAntiOn :
    StrictAntiOn (fun pCompress : ℝ ↦ (5840 * pCompress ^ (41 / 50 : ℝ)) / pCompress)
      (Set.Ioi 0) :=
  rpow_sub_one_strictAntiOn (by norm_num) (p := (41 / 50 : ℝ)) (by norm_num)

/-- Compressor capital cost per unit compressor power (`p = 41 / 50`) tends to `0` as
`pCompress → +∞`. -/
theorem compressorCostPerPower_tendsto_zero :
    Tendsto (fun pCompress : ℝ ↦ (5840 * pCompress ^ (41 / 50 : ℝ)) / pCompress) atTop (𝓝 0) :=
  rpow_sub_one_tendsto_zero 5840 (p := (41 / 50 : ℝ)) (by norm_num)

/-- Specific reactor CAPEX per kilogram of product:
`(numReactors * costReactor / (tAnnual * tAmortization)) * tAnnual / annualProdCapacity`. -/
noncomputable def specificReactorCapex (bp : BioreactorParams) (vars : BioreactorVars R KO) : ℝ :=
  ((vars.numReactors : ℝ) * (vars.costReactor / (bp.tAnnual * bp.tAmortization))) * bp.tAnnual /
    bp.annualProdCapacity
lemma specificReactorCapex_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    specificReactorCapex bp vars =
      ((vars.numReactors : ℝ) * (vars.costReactor / (bp.tAnnual * bp.tAmortization))) *
        bp.tAnnual / bp.annualProdCapacity := rfl
@[simp, grind =] lemma specificReactorCapex_apply (bp : BioreactorParams)
    (vars : BioreactorVars R KO) :
    specificReactorCapex bp vars =
      ((vars.numReactors : ℝ) * (vars.costReactor / (bp.tAnnual * bp.tAmortization))) *
        bp.tAnnual / bp.annualProdCapacity := rfl

/-- Specific raw-material OPEX (substrate plus acid/base pH-control agents) per kilogram of
product. -/
noncomputable def specificMaterialOpex (bp : BioreactorParams) (vars : BioreactorVars R KO) : ℝ :=
  (vars.vFlowOut *
      (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
        bp.costBase * bp.molarMassBase * vars.cBase)) * bp.tAnnual / bp.annualProdCapacity
lemma specificMaterialOpex_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    specificMaterialOpex bp vars =
      (vars.vFlowOut *
          (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
            bp.costBase * bp.molarMassBase * vars.cBase)) * bp.tAnnual /
        bp.annualProdCapacity := rfl
@[simp, grind =] lemma specificMaterialOpex_apply (bp : BioreactorParams)
    (vars : BioreactorVars R KO) :
    specificMaterialOpex bp vars =
      (vars.vFlowOut *
          (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
            bp.costBase * bp.molarMassBase * vars.cBase)) * bp.tAnnual /
        bp.annualProdCapacity := rfl

/-- Closed-form power-law formula for `specificReactorCapex` in the single-reactor scaling regime
(`vars.numReactors = 1`, `bp.vRRef ≤ vars.vReactor`): specific reactor CAPEX scales as
`annualProdCapacity ^ (3 / 5 - 1)` for fixed `(cP, vBio, epsGas)`. -/
theorem specificReactorCapex_eq_rpow {net : MetabolicNetwork M R KO} {bp : BioreactorParams}
    {vars : BioreactorVars R KO} (hbp : IsPhysicalBioreactorParams bp)
    (hCap : IsCapexEquations bp vars) (hSize : IsReactorSizingEquations net bp vars)
    (hAer : IsAerationEquations net bp vars) (hNum : vars.numReactors = 1)
    (hRef : bp.vRRef ≤ vars.vReactor) (hcP : 0 < vars.cP) (hBio : 0 < vars.flux net.bioIdx)
    (hVGas : 0 ≤ vars.vGas) (hEps : vars.epsGas < 1) :
    specificReactorCapex bp vars =
      (bp.costReactorRef / bp.tAmortization) *
        (bp.beta / (bp.vRRef * bp.tAnnual * vars.cP * vars.flux net.bioIdx *
          (1 - vars.epsGas))) ^ (3 / 5 : ℝ) *
        bp.annualProdCapacity ^ ((3 / 5 : ℝ) - 1) := by
  have htA := hbp.tAnnual_pos.ne'; have hCapPos := hbp.annualProdCapacity_pos
  have hvFlowPos : 0 < vars.vFlowOut := by
    rw [hSize.vFlowOut_eq]; exact div_pos hCapPos (mul_pos hbp.tAnnual_pos hcP)
  have hvCult : vars.vCulture = vars.vFlowOut / vars.flux net.bioIdx := by
    have h := hSize.vCulture_mul_numReactors_eq; rw [hNum, Nat.cast_one, mul_one] at h; exact h
  have hvCultPos : 0 < vars.vCulture := by rw [hvCult]; exact div_pos hvFlowPos hBio
  have hOneSubEpsPos : 0 < 1 - vars.epsGas := sub_pos.mpr hEps
  have hSumEq : vars.vCulture + vars.vGas = vars.vCulture / (1 - vars.epsGas) := by
    have he := hAer.epsGas_vol_eq
    rw [eq_div_iff (add_pos_of_nonneg_of_pos hVGas hvCultPos).ne'] at he
    rw [eq_div_iff hOneSubEpsPos.ne']; linarith
  let k : ℝ := bp.beta / (bp.vRRef * bp.tAnnual * vars.cP * vars.flux net.bioIdx *
    (1 - vars.epsGas))
  have hkPos : 0 < k := div_pos hbp.beta_pos
    (mul_pos (mul_pos (mul_pos (mul_pos hbp.vRRef_pos hbp.tAnnual_pos) hcP) hBio) hOneSubEpsPos)
  have hRatio : vars.vReactor / bp.vRRef = k * bp.annualProdCapacity := by
    rw [hSize.vReactor_eq, hSumEq, hvCult, hSize.vFlowOut_eq]; dsimp [k]
    field_simp [hbp.vRRef_pos.ne', htA, hcP.ne', hBio.ne', hOneSubEpsPos.ne']
  have hPowSub : bp.annualProdCapacity ^ (3 / 5 : ℝ) / bp.annualProdCapacity =
      bp.annualProdCapacity ^ ((3 / 5 : ℝ) - 1) := by
    rw [Real.rpow_sub hCapPos, Real.rpow_one]
  rw [specificReactorCapex_apply, hNum, Nat.cast_one, one_mul, hCap.costReactor_eq,
    max_eq_left hRef, hRatio, Real.mul_rpow hkPos.le hCapPos.le]
  calc bp.costReactorRef * (k ^ (3 / 5 : ℝ) * bp.annualProdCapacity ^ (3 / 5 : ℝ)) /
        (bp.tAnnual * bp.tAmortization) * bp.tAnnual / bp.annualProdCapacity
      = (bp.costReactorRef / bp.tAmortization) * k ^ (3 / 5 : ℝ) *
          (bp.annualProdCapacity ^ (3 / 5 : ℝ) / bp.annualProdCapacity) := by
        field_simp [htA, hbp.tAmortization_pos.ne', hCapPos.ne']
    _ = (bp.costReactorRef / bp.tAmortization) * k ^ (3 / 5 : ℝ) *
          bp.annualProdCapacity ^ ((3 / 5 : ℝ) - 1) := by rw [hPowSub]

/-- **Economies of scale in reactor CAPEX**: comparing two single-reactor operating points above
`vRRef` that share `(cP, v_bio, epsGas)` at capacities `cap₁ < cap₂`, the larger-capacity plant has
strictly lower specific reactor CAPEX per kilogram of product. -/
theorem specificReactorCapex_strictAnti_capacity {net : MetabolicNetwork M R KO}
    {bp : BioreactorParams} {vars₁ vars₂ : BioreactorVars R KO} {cap₁ cap₂ : ℝ}
    (hbp₁ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₁ })
    (hbp₂ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₂ })
    (hCapLt : cap₁ < cap₂)
    (hCap₁ : IsCapexEquations { bp with annualProdCapacity := cap₁ } vars₁)
    (hSize₁ : IsReactorSizingEquations net { bp with annualProdCapacity := cap₁ } vars₁)
    (hAer₁ : IsAerationEquations net { bp with annualProdCapacity := cap₁ } vars₁)
    (hCap₂ : IsCapexEquations { bp with annualProdCapacity := cap₂ } vars₂)
    (hSize₂ : IsReactorSizingEquations net { bp with annualProdCapacity := cap₂ } vars₂)
    (hAer₂ : IsAerationEquations net { bp with annualProdCapacity := cap₂ } vars₂)
    (hNum₁ : vars₁.numReactors = 1) (hNum₂ : vars₂.numReactors = 1)
    (hRef₁ : bp.vRRef ≤ vars₁.vReactor) (hRef₂ : bp.vRRef ≤ vars₂.vReactor)
    (hcP : 0 < vars₁.cP) (hBio : 0 < vars₁.flux net.bioIdx)
    (hVGas₁ : 0 ≤ vars₁.vGas) (hVGas₂ : 0 ≤ vars₂.vGas) (hEps : vars₁.epsGas < 1)
    (hcPEq : vars₁.cP = vars₂.cP) (hBioEq : vars₁.flux net.bioIdx = vars₂.flux net.bioIdx)
    (hEpsEq : vars₁.epsGas = vars₂.epsGas) :
    specificReactorCapex { bp with annualProdCapacity := cap₂ } vars₂ <
      specificReactorCapex { bp with annualProdCapacity := cap₁ } vars₁ := by
  have hEq1 := specificReactorCapex_eq_rpow hbp₁ hCap₁ hSize₁ hAer₁ hNum₁ hRef₁ hcP hBio hVGas₁
    hEps
  have hEq2 := specificReactorCapex_eq_rpow hbp₂ hCap₂ hSize₂ hAer₂ hNum₂ hRef₂
    (hcPEq ▸ hcP) (hBioEq ▸ hBio) hVGas₂ (hEpsEq ▸ hEps)
  rw [hEq1, hEq2, ← hcPEq, ← hBioEq, ← hEpsEq]
  have hkPos : 0 < bp.beta / (bp.vRRef * bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx *
      (1 - vars₁.epsGas)) :=
    div_pos hbp₁.beta_pos (mul_pos (mul_pos (mul_pos (mul_pos hbp₁.vRRef_pos hbp₁.tAnnual_pos) hcP)
      hBio) (sub_pos.mpr hEps))
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by norm_num) hbp₁.annualProdCapacity_pos
      hbp₂.annualProdCapacity_pos hCapLt)
    (mul_pos (div_pos hbp₁.costReactorRef_pos hbp₁.tAmortization_pos)
      (Real.rpow_pos_of_pos hkPos _))

/-- Specific raw-material OPEX (substrate plus acid/base pH-control agents) per kilogram of product
depends only on `(cP, cSFeed, cAcid, cBase)` and is invariant under `annualProdCapacity` and
`tAnnual`. -/
theorem specificMaterialOpex_eq_inv_cP {net : MetabolicNetwork M R KO} {bp : BioreactorParams}
    {vars : BioreactorVars R KO} (hSize : IsReactorSizingEquations net bp vars)
    (htA : bp.tAnnual ≠ 0) (hCap : bp.annualProdCapacity ≠ 0) (hcP : vars.cP ≠ 0) :
    specificMaterialOpex bp vars =
      (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
        bp.costBase * bp.molarMassBase * vars.cBase) / vars.cP := by
  rw [specificMaterialOpex_apply, hSize.vFlowOut_eq]; field_simp [htA, hCap, hcP]

/-- Below the reference volume `bp.vRRef` (`main.tex:495, 1056`), the capital cost floor
`bp.costReactorRef` fixes annualized vessel investment, so `specificReactorCapex` scales
inversely with `bp.annualProdCapacity`. -/
theorem specificReactorCapex_eq_inv_capacity_of_le_vRRef {bp : BioreactorParams}
    {vars : BioreactorVars R KO} (hbp : IsPhysicalBioreactorParams bp)
    (hCap : IsCapexEquations bp vars) (hle : vars.vReactor ≤ bp.vRRef) :
    specificReactorCapex bp vars =
      (bp.costReactorRef / bp.tAmortization) * (vars.numReactors : ℝ) *
        bp.annualProdCapacity⁻¹ := by
  rw [specificReactorCapex_apply, hCap.costReactor_eq_ref_of_le hbp.vRRef_pos hle]
  have htA : bp.tAnnual ≠ 0 := hbp.tAnnual_pos.ne'
  field_simp [htA]

/-- Below the reference volume `bp.vRRef`, `specificReactorCapex` strictly decreases with
`annualProdCapacity` whenever `1 ≤ vars₂.numReactors` and `vars₂.numReactors ≤ vars₁.numReactors`,
without any `epsGas` equality assumption. -/
theorem specificReactorCapex_strictAnti_of_le_vRRef {bp : BioreactorParams}
    {vars₁ vars₂ : BioreactorVars R KO} {cap₁ cap₂ : ℝ}
    (hbp₁ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₁ })
    (hbp₂ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₂ })
    (hCapLt : cap₁ < cap₂)
    (hCap₁ : IsCapexEquations { bp with annualProdCapacity := cap₁ } vars₁)
    (hCap₂ : IsCapexEquations { bp with annualProdCapacity := cap₂ } vars₂)
    (hle₁ : vars₁.vReactor ≤ bp.vRRef) (hle₂ : vars₂.vReactor ≤ bp.vRRef)
    (hNum₂ : 1 ≤ vars₂.numReactors) (hNumLe : vars₂.numReactors ≤ vars₁.numReactors) :
    specificReactorCapex { bp with annualProdCapacity := cap₂ } vars₂ <
      specificReactorCapex { bp with annualProdCapacity := cap₁ } vars₁ := by
  rw [specificReactorCapex_eq_inv_capacity_of_le_vRRef hbp₁ hCap₁ hle₁,
    specificReactorCapex_eq_inv_capacity_of_le_vRRef hbp₂ hCap₂ hle₂]
  dsimp only
  rw [mul_assoc, mul_assoc]
  have hPre : 0 < bp.costReactorRef / bp.tAmortization :=
    div_pos hbp₁.costReactorRef_pos hbp₁.tAmortization_pos
  have hInv : cap₂⁻¹ < cap₁⁻¹ := inv_strictAnti₀ hbp₁.annualProdCapacity_pos hCapLt
  have hNumPos : (0 : ℝ) < (vars₂.numReactors : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNumCast : (vars₂.numReactors : ℝ) ≤ (vars₁.numReactors : ℝ) := Nat.cast_le.mpr hNumLe
  have hMul : (vars₂.numReactors : ℝ) * cap₂⁻¹ < (vars₁.numReactors : ℝ) * cap₁⁻¹ :=
    (mul_lt_mul_of_pos_left hInv hNumPos).trans_le
      (mul_le_mul_of_nonneg_right hNumCast (inv_pos.mpr hbp₁.annualProdCapacity_pos).le)
  exact mul_lt_mul_of_pos_left hMul hPre

/-- **Coupled gas-holdup monotonicity with capacity** (`main.tex:889–901`): when two single-reactor
operating points share `(flux, cBio, cP)` with `0 < vars₁.our`, increasing `annualProdCapacity`
(`cap₁ < cap₂`) enlarges culture volume and diameter, raising superficial gas velocity `u_s` and
strictly increasing fractional gas holdup `epsGas`. -/
theorem epsGas_strictMono_capacity_of_same_strain {net : MetabolicNetwork M R KO}
    {bp : BioreactorParams} {vars₁ vars₂ : BioreactorVars R KO} {cap₁ cap₂ : ℝ}
    (hbp₁ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₁ })
    (hbp₂ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₂ })
    (hCapLt : cap₁ < cap₂)
    (hSize₁ : IsReactorSizingEquations net { bp with annualProdCapacity := cap₁ } vars₁)
    (hAer₁ : IsAerationEquations net { bp with annualProdCapacity := cap₁ } vars₁)
    (hSize₂ : IsReactorSizingEquations net { bp with annualProdCapacity := cap₂ } vars₂)
    (hAer₂ : IsAerationEquations net { bp with annualProdCapacity := cap₂ } vars₂)
    (hNum₁ : vars₁.numReactors = 1) (hNum₂ : vars₂.numReactors = 1)
    (hcP : 0 < vars₁.cP) (hBio : 0 < vars₁.flux net.bioIdx) (hOur : 0 < vars₁.our)
    (hDiam₁ : 0 < vars₁.diameter) (hDiam₂ : 0 < vars₂.diameter)
    (hpAg₁ : 0 < vars₁.pAgitation) (hpAg₂ : 0 < vars₂.pAgitation)
    (hFluxEq : vars₁.flux = vars₂.flux) (hcBioEq : vars₁.cBio = vars₂.cBio)
    (hcPEq : vars₁.cP = vars₂.cP) :
    vars₁.epsGas < vars₂.epsGas := by
  have hBioEq : vars₁.flux net.bioIdx = vars₂.flux net.bioIdx := congrFun hFluxEq net.bioIdx
  have hO2Eq : vars₁.flux net.oxygenIdx = vars₂.flux net.oxygenIdx := congrFun hFluxEq net.oxygenIdx
  have hDenCult : 0 < bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx :=
    mul_pos (mul_pos hbp₁.tAnnual_pos hcP) hBio
  have hvCult₁ : vars₁.vCulture = cap₁ / (bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx) := by
    have h := hSize₁.vCulture_mul_numReactors_eq
    rw [hNum₁, Nat.cast_one, mul_one, hSize₁.vFlowOut_eq] at h; rw [h]; ring
  have hvCult₂ : vars₂.vCulture = cap₂ / (bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx) := by
    have h := hSize₂.vCulture_mul_numReactors_eq
    rw [hNum₂, Nat.cast_one, mul_one, hSize₂.vFlowOut_eq, ← hcPEq, ← hBioEq] at h; rw [h]; ring
  have hvCult₁Pos : 0 < vars₁.vCulture := by
    rw [hvCult₁]; exact div_pos hbp₁.annualProdCapacity_pos hDenCult
  have hvCult₂Pos : 0 < vars₂.vCulture := by
    rw [hvCult₂]; exact div_pos hbp₂.annualProdCapacity_pos hDenCult
  have hvCultLt : vars₁.vCulture < vars₂.vCulture := by
    rw [hvCult₁, hvCult₂]; exact div_lt_div_of_pos_right hCapLt hDenCult
  have hcGeomPos : 0 < Real.pi / 4 * bp.aspectRatio :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) hbp₁.aspectRatio_pos
  have hvCGeom₁ : vars₁.vCulture = (Real.pi / 4 * bp.aspectRatio) * vars₁.diameter ^ 3 := by
    rw [hSize₁.vCulture_eq, hSize₁.heightCulture_eq]; ring
  have hvCGeom₂ : vars₂.vCulture = (Real.pi / 4 * bp.aspectRatio) * vars₂.diameter ^ 3 := by
    rw [hSize₂.vCulture_eq, hSize₂.heightCulture_eq]; ring
  have hDiamLt : vars₁.diameter < vars₂.diameter := by
    have hCubeLt : vars₁.diameter ^ 3 < vars₂.diameter ^ 3 := by nlinarith
    by_contra hNot; push Not at hNot
    exact not_lt_of_ge (pow_le_pow_left₀ hDiam₂.le hNot 3) hCubeLt
  have hOurEq : vars₁.our = vars₂.our := by
    rw [hAer₁.our_eq, hAer₂.our_eq, hO2Eq, hcBioEq]
  have huS₁Eq : vars₁.superficialVel =
      (vars₁.our * bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600)) * vars₁.diameter := by
    have hAreaNe : vars₁.crossArea ≠ 0 := by rw [hAer₁.crossArea_eq]; positivity
    rw [hAer₁.superficialVel_eq, hAer₁.vFlowAir_eq, hAer₁.vFlowO2_eq, hSize₁.vCulture_eq,
      hSize₁.heightCulture_eq, ← hAer₁.crossArea_eq]
    field_simp [hAreaNe]
  have huS₂Eq : vars₂.superficialVel =
      (vars₁.our * bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600)) * vars₂.diameter := by
    have hAreaNe : vars₂.crossArea ≠ 0 := by rw [hAer₂.crossArea_eq]; positivity
    rw [hAer₂.superficialVel_eq, hAer₂.vFlowAir_eq, hAer₂.vFlowO2_eq, hSize₂.vCulture_eq,
      hSize₂.heightCulture_eq, ← hAer₂.crossArea_eq, ← hOurEq]
    field_simp [hAreaNe]
  have huSCoeffPos : 0 < vars₁.our * bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600) :=
    div_pos (mul_pos hOur hbp₁.aspectRatio_pos) (mul_pos (mul_pos hbp₁.rhoO2_pos (by norm_num))
      (by norm_num))
  have hu₁Pos : 0 < vars₁.superficialVel := by rw [huS₁Eq]; exact mul_pos huSCoeffPos hDiam₁
  have hu₂Pos : 0 < vars₂.superficialVel := by rw [huS₂Eq]; exact mul_pos huSCoeffPos hDiam₂
  have huLt : vars₁.superficialVel < vars₂.superficialVel := by
    rw [huS₁Eq, huS₂Eq]; exact mul_lt_mul_of_pos_left hDiamLt huSCoeffPos
  have hkLaEq : vars₁.kLa = vars₂.kLa := by
    have h1 := hAer₁.otr_eq_kLa; have h2 := hAer₂.otr_eq_kLa
    rw [hAer₁.otr_eq_our, hOurEq] at h1
    rw [hAer₂.otr_eq_our] at h2
    dsimp only at h1 h2
    have hEq : 3600 * vars₁.kLa * (1 - bp.phi) * bp.cO2Equil =
        3600 * vars₂.kLa * (1 - bp.phi) * bp.cO2Equil := h1.symm.trans h2
    have hEq' : vars₁.kLa * (3600 * (1 - bp.phi) * bp.cO2Equil) =
        vars₂.kLa * (3600 * (1 - bp.phi) * bp.cO2Equil) := by linarith
    have hC : 0 < 3600 * (1 - bp.phi) * bp.cO2Equil :=
      mul_pos (mul_pos (by norm_num) hbp₁.one_sub_phi_pos) hbp₁.cO2Equil_pos
    exact mul_right_cancel₀ hC.ne' hEq'
  let pv₁ : ℝ := 1000 * vars₁.pAgitation / vars₁.vCulture
  let pv₂ : ℝ := 1000 * vars₂.pAgitation / vars₂.vCulture
  have hpv₁Pos : 0 < pv₁ := div_pos (mul_pos (by norm_num) hpAg₁) hvCult₁Pos
  have hpv₂Pos : 0 < pv₂ := div_pos (mul_pos (by norm_num) hpAg₂) hvCult₂Pos
  have hkLaBaseEq : pv₁ ^ (7 / 10 : ℝ) * vars₁.superficialVel ^ (1 / 5 : ℝ) =
      pv₂ ^ (7 / 10 : ℝ) * vars₂.superficialVel ^ (1 / 5 : ℝ) := by
    have h := hkLaEq; rw [hAer₁.kLa_eq, hAer₂.kLa_eq] at h
    exact mul_left_cancel₀ (by norm_num : (1 / 500 : ℝ) ≠ 0) (by linarith)
  have hCoupledPow : pv₁ ^ (29 / 100 : ℝ) * vars₁.superficialVel ^ (29 / 350 : ℝ) =
      pv₂ ^ (29 / 100 : ℝ) * vars₂.superficialVel ^ (29 / 350 : ℝ) := by
    have h := congrArg (fun x : ℝ ↦ x ^ (29 / 70 : ℝ)) hkLaBaseEq
    rw [Real.mul_rpow (Real.rpow_nonneg hpv₁Pos.le _) (Real.rpow_nonneg hu₁Pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hpv₂Pos.le _) (Real.rpow_nonneg hu₂Pos.le _),
      ← Real.rpow_mul hpv₁Pos.le, ← Real.rpow_mul hu₁Pos.le,
      ← Real.rpow_mul hpv₂Pos.le, ← Real.rpow_mul hu₂Pos.le] at h
    norm_num at h; exact h
  have hFactor : ∀ (pv u : ℝ), 0 < pv → 0 < u →
      (28 / 25 : ℝ) * (pv / bp.rhoCulture) ^ (29 / 100 : ℝ) * u ^ (3 / 5 : ℝ) =
        ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ)) *
          (pv ^ (29 / 100 : ℝ) * u ^ (29 / 350 : ℝ)) * u ^ (181 / 350 : ℝ) := by
    intro pv u hpv hu
    rw [Real.div_rpow hpv.le hbp₁.rhoCulture_pos.le,
      show (3 / 5 : ℝ) = 29 / 350 + 181 / 350 by norm_num, Real.rpow_add hu]
    ring
  have hDiv1 : 1000 * vars₁.pAgitation / (vars₁.vCulture * bp.rhoCulture) =
      pv₁ / bp.rhoCulture := by dsimp [pv₁]; rw [div_div]
  have hDiv2 : 1000 * vars₂.pAgitation / (vars₂.vCulture * bp.rhoCulture) =
      pv₂ / bp.rhoCulture := by dsimp [pv₂]; rw [div_div]
  rw [hAer₁.epsGas_corr_eq, hAer₂.epsGas_corr_eq]
  dsimp only
  rw [hDiv1, hDiv2, hFactor pv₁ vars₁.superficialVel hpv₁Pos hu₁Pos,
    hFactor pv₂ vars₂.superficialVel hpv₂Pos hu₂Pos, hCoupledPow]
  have hLeadPos : 0 < ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ)) *
      (pv₂ ^ (29 / 100 : ℝ) * vars₂.superficialVel ^ (29 / 350 : ℝ)) :=
    mul_pos (div_pos (by norm_num) (Real.rpow_pos_of_pos hbp₁.rhoCulture_pos _))
      (mul_pos (Real.rpow_pos_of_pos hpv₂Pos _) (Real.rpow_pos_of_pos hu₂Pos _))
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu₁Pos.le huLt (by norm_num)) hLeadPos

/-- **Coupled economies of scale in reactor CAPEX**: even when fractional gas holdup `epsGas`
increases with scale, `specificReactorCapex` strictly decreases from `cap₁` to `cap₂` whenever
`(1 - vars₁.epsGas) / (1 - vars₂.epsGas) < (cap₂ / cap₁) ^ (2 / 3 : ℝ)`. -/
theorem specificReactorCapex_strictAnti_capacity_coupled {net : MetabolicNetwork M R KO}
    {bp : BioreactorParams} {vars₁ vars₂ : BioreactorVars R KO} {cap₁ cap₂ : ℝ}
    (hbp₁ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₁ })
    (hbp₂ : IsPhysicalBioreactorParams { bp with annualProdCapacity := cap₂ })
    (hCap₁ : IsCapexEquations { bp with annualProdCapacity := cap₁ } vars₁)
    (hSize₁ : IsReactorSizingEquations net { bp with annualProdCapacity := cap₁ } vars₁)
    (hAer₁ : IsAerationEquations net { bp with annualProdCapacity := cap₁ } vars₁)
    (hCap₂ : IsCapexEquations { bp with annualProdCapacity := cap₂ } vars₂)
    (hSize₂ : IsReactorSizingEquations net { bp with annualProdCapacity := cap₂ } vars₂)
    (hAer₂ : IsAerationEquations net { bp with annualProdCapacity := cap₂ } vars₂)
    (hNum₁ : vars₁.numReactors = 1) (hNum₂ : vars₂.numReactors = 1)
    (hRef₁ : bp.vRRef ≤ vars₁.vReactor) (hRef₂ : bp.vRRef ≤ vars₂.vReactor)
    (hcP : 0 < vars₁.cP) (hBio : 0 < vars₁.flux net.bioIdx)
    (hVGas₁ : 0 ≤ vars₁.vGas) (hVGas₂ : 0 ≤ vars₂.vGas)
    (hEps₁ : vars₁.epsGas < 1) (hEps₂ : vars₂.epsGas < 1)
    (hcPEq : vars₁.cP = vars₂.cP) (hBioEq : vars₁.flux net.bioIdx = vars₂.flux net.bioIdx)
    (hCoupled : (1 - vars₁.epsGas) / (1 - vars₂.epsGas) < (cap₂ / cap₁) ^ (2 / 3 : ℝ)) :
    specificReactorCapex { bp with annualProdCapacity := cap₂ } vars₂ <
      specificReactorCapex { bp with annualProdCapacity := cap₁ } vars₁ := by
  have hEq1 := specificReactorCapex_eq_rpow hbp₁ hCap₁ hSize₁ hAer₁ hNum₁ hRef₁ hcP hBio hVGas₁
    hEps₁
  have hEq2 := specificReactorCapex_eq_rpow hbp₂ hCap₂ hSize₂ hAer₂ hNum₂ hRef₂
    (hcPEq ▸ hcP) (hBioEq ▸ hBio) hVGas₂ hEps₂
  rw [hEq1, hEq2, ← hcPEq, ← hBioEq]
  change (bp.costReactorRef / bp.tAmortization) *
      (bp.beta / (bp.vRRef * bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx *
        (1 - vars₂.epsGas))) ^ (3 / 5 : ℝ) * cap₂ ^ ((3 / 5 : ℝ) - 1) <
    (bp.costReactorRef / bp.tAmortization) *
      (bp.beta / (bp.vRRef * bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx *
        (1 - vars₁.epsGas))) ^ (3 / 5 : ℝ) * cap₁ ^ ((3 / 5 : ℝ) - 1)
  conv_lhs => rw [mul_assoc]
  conv_rhs => rw [mul_assoc]
  have h1Pos : 0 < 1 - vars₁.epsGas := sub_pos.mpr hEps₁
  have h2Pos : 0 < 1 - vars₂.epsGas := sub_pos.mpr hEps₂
  have hc1Pos : 0 < cap₁ := hbp₁.annualProdCapacity_pos
  have hc2Pos : 0 < cap₂ := hbp₂.annualProdCapacity_pos
  let c₀ : ℝ := bp.beta / (bp.vRRef * bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx)
  have hc₀Pos : 0 < c₀ := div_pos hbp₁.beta_pos
    (mul_pos (mul_pos (mul_pos hbp₁.vRRef_pos hbp₁.tAnnual_pos) hcP) hBio)
  have hRewrite : ∀ (u cap : ℝ), 0 < u → 0 < cap →
      (bp.beta / (bp.vRRef * bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx * u)) ^ (3 / 5 : ℝ) *
        cap ^ ((3 / 5 : ℝ) - 1) =
      c₀ ^ (3 / 5 : ℝ) * (u ^ (3 / 5 : ℝ) * cap ^ (2 / 5 : ℝ))⁻¹ := by
    intro u cap hu hcap
    have hDiv : bp.beta / (bp.vRRef * bp.tAnnual * vars₁.cP * vars₁.flux net.bioIdx * u) =
        c₀ / u := by dsimp [c₀]; ring
    rw [hDiv, Real.div_rpow hc₀Pos.le hu.le, show (3 / 5 : ℝ) - 1 = -(2 / 5 : ℝ) by norm_num,
      Real.rpow_neg hcap.le, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hRewrite (1 - vars₁.epsGas) cap₁ h1Pos hc1Pos, hRewrite (1 - vars₂.epsGas) cap₂ h2Pos hc2Pos]
  have hPowLt : ((1 - vars₁.epsGas) / (1 - vars₂.epsGas)) ^ (3 / 5 : ℝ) <
      (cap₂ / cap₁) ^ (2 / 5 : ℝ) := by
    have h := Real.rpow_lt_rpow (div_nonneg h1Pos.le h2Pos.le) hCoupled
      (by norm_num : (0 : ℝ) < 3 / 5)
    rw [← Real.rpow_mul (div_nonneg hc2Pos.le hc1Pos.le)] at h
    norm_num at h; exact h
  rw [Real.div_rpow h1Pos.le h2Pos.le, Real.div_rpow hc2Pos.le hc1Pos.le,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos h2Pos _) (Real.rpow_pos_of_pos hc1Pos _)] at hPowLt
  have hDenPos : 0 < (1 - vars₁.epsGas) ^ (3 / 5 : ℝ) * cap₁ ^ (2 / 5 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos h1Pos _) (Real.rpow_pos_of_pos hc1Pos _)
  have hInvLt : ((1 - vars₂.epsGas) ^ (3 / 5 : ℝ) * cap₂ ^ (2 / 5 : ℝ))⁻¹ <
      ((1 - vars₁.epsGas) ^ (3 / 5 : ℝ) * cap₁ ^ (2 / 5 : ℝ))⁻¹ :=
    inv_strictAnti₀ hDenPos (by rwa [mul_comm (cap₂ ^ (2 / 5 : ℝ))] at hPowLt)
  have hPrePos : 0 < (bp.costReactorRef / bp.tAmortization) * c₀ ^ (3 / 5 : ℝ) :=
    mul_pos (div_pos hbp₁.costReactorRef_pos hbp₁.tAmortization_pos) (Real.rpow_pos_of_pos hc₀Pos _)
  calc (bp.costReactorRef / bp.tAmortization) *
        (c₀ ^ (3 / 5 : ℝ) * ((1 - vars₂.epsGas) ^ (3 / 5 : ℝ) * cap₂ ^ (2 / 5 : ℝ))⁻¹)
      = ((bp.costReactorRef / bp.tAmortization) * c₀ ^ (3 / 5 : ℝ)) *
          ((1 - vars₂.epsGas) ^ (3 / 5 : ℝ) * cap₂ ^ (2 / 5 : ℝ))⁻¹ := by ring
    _ < ((bp.costReactorRef / bp.tAmortization) * c₀ ^ (3 / 5 : ℝ)) *
          ((1 - vars₁.epsGas) ^ (3 / 5 : ℝ) * cap₁ ^ (2 / 5 : ℝ))⁻¹ :=
        mul_lt_mul_of_pos_left hInvLt hPrePos
    _ = (bp.costReactorRef / bp.tAmortization) *
          (c₀ ^ (3 / 5 : ℝ) * ((1 - vars₁.epsGas) ^ (3 / 5 : ℝ) * cap₁ ^ (2 / 5 : ℝ))⁻¹) := by
        ring

end EconomiesOfScale

end Papers.arxiv_2507_10128
