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

public import Papers.arxiv_2507_10128.SimulKnockReactorProperties

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Non-Vacuity and Negative Witnesses for `SimulKnockReactor`

Constructive non-vacuity and sharpness witnesses for `SimulKnockReactor` and
`IsCoreToGEMEmbedding.ofMatrixExtension` on concrete `Fin 2 × Fin 3 × Fin 2` and
`Fin 3 × Fin 5 × Fin 2` metabolic networks under `sampleStrainParams` and
`sampleBioreactorParams` (`main.tex`, Sections 2.3–2.4 and 3.1).

## Main declarations

- `Papers.arxiv_2507_10128.exists_isSimulKnockReactorSingleLevelFeasible`
- `Papers.arxiv_2507_10128.exists_isSimulKnockReactorSingleLevelFeasible_numberingUp`
- `Papers.arxiv_2507_10128.exists_coreToGEMEmbedding_strict_improvement`
- `Papers.arxiv_2507_10128.exists_not_isSimulKnockReactorFeasible_vReactor`
- `Papers.arxiv_2507_10128.exists_not_isSimulKnockReactorFeasible_vBioMax`
- `Papers.arxiv_2507_10128.exists_not_isSimulKnockReactorFeasible_pH`

## Source correspondence

`main.tex`:
- Section 2.3 (ll. 693–765, Table 1) and Section 2.4 (ll. 767–774): joint bilevel and single-level
  feasibility and domain/operating-bound sharpness.
- Section 3.1 (ll. 816–825): core-to-GEM network expansion reducing pH-neutralization base cost.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2507_10128

section Witnesses

/-! ### Joint non-vacuity witness for bilevel and single-level `SimulKnockReactor` -/

private noncomputable def witnessNet : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
  { sampleNetwork with
    vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }

private lemma witnessNet_stoich (i : Fin 2) (j : Fin 3) : witnessNet.stoich i j =
    match i, j with | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1 :=
  by fin_cases i <;> fin_cases j <;> rfl
private lemma witnessNet_knockoutMap (j : Fin 3) (k : Fin 2) : witnessNet.knockoutMap j k =
    match j, k with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, 0 => 0 | 2, 1 => 1 :=
  by fin_cases j <;> fin_cases k <;> rfl
private lemma witnessNet_vLower (j : Fin 3) : witnessNet.vLower j = 0 := rfl
private lemma witnessNet_vUpper (j : Fin 3) :
    witnessNet.vUpper j = match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10 := rfl
private lemma witnessNet_bioIdx : witnessNet.bioIdx = 1 := rfl
private lemma witnessNet_knockoutMap_ones :
    (witnessNet.knockoutMap *ᵥ fun _ : Fin 2 ↦ (1 : ℝ)) 0 = 1 ∧
      (witnessNet.knockoutMap *ᵥ fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 1 ∧
      (witnessNet.knockoutMap *ᵥ fun _ : Fin 2 ↦ (1 : ℝ)) 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessNet_knockoutMap]

private def witnessDual : FBADuals (Fin 2) (Fin 3) :=
  { muStoich := 0, lambdaBio := 0, alphaLower := 0, alphaUpper := fun j ↦ if j = 1 then 1 else 0 }

private lemma witness_fba_singleLevel :
    IsFBASingleLevelOptimal witnessNet sampleStrainParams (fun _ ↦ 1)
      (fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2) witnessDual := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2
  obtain ⟨h0, h1, h2⟩ := witnessNet_knockoutMap_ones
  refine ⟨?_, ?_, ?_⟩
  · rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ by fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessNet_stoich, v],
      by change (1 / 10 : ℝ) * (1 / 2) ≤ 1 / 2; norm_num, fun j ↦ ?_⟩
    rw [lowerFluxBound_apply, upperFluxBound_apply, witnessNet_vLower, witnessNet_vUpper]
    fin_cases j <;> simp [h0, h1, h2]; norm_num
  · rw [isFBADualFeasible_iff]
    refine ⟨le_rfl, fun _ ↦ le_rfl, fun j ↦ by fin_cases j <;> norm_num [witnessDual], fun j ↦ ?_⟩
    rw [witnessNet_bioIdx]
    fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      witnessNet_stoich, witnessDual] <;> norm_num
  · rw [fbaDualObj_apply, fbaPrimalObj_apply, witnessNet_bioIdx, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [upperFluxBound_apply, lowerFluxBound_apply, witnessNet_vLower, witnessNet_vUpper,
      h0, h1, h2, witnessDual]

private lemma witness_eps_le_half {vCult area ourVal uSVal kLaVal qBase pAgVal : ℝ}
    (hVCultPos : 0 < vCult) (hVCultGe : (5 / 4 : ℝ) ≤ vCult) (hVCultLe : vCult ≤ 5 / 2)
    (hCultDivArea : vCult / area = 5 / 2)
    (hcProdEq : 1000 / (8400 * (vCult * (1 / 2))) * (1 / 2) / ((1 / 2) * (23 / 500)) * 32 / 1000 =
      ourVal)
    (huSEq : uSVal = ourVal * ((vCult / area) / ((127 / 100 : ℝ) * (21 / 100 : ℝ) * 3600)))
    (hkLaEq : kLaVal = ourVal / (3600 * (1 - 3 / 10 : ℝ) * (17 / 2500 : ℝ)))
    (hqBaseEq : qBase = kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ)))
    (hpAgEq : pAgVal = vCult * qBase ^ (10 / 7 : ℝ) / 1000)
    (huSPos : 0 < uSVal) (hqBasePos : 0 < qBase) :
    (28 / 25 : ℝ) * (1000 * pAgVal / (vCult * 1000)) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ) ≤
      1 / 2 := by
  let cProd : ℝ := 1000 / (8400 * (vCult * (1 / 2)))
  have hcProdLe : cProd ≤ 1 / 5 := by dsimp [cProd]; rw [div_le_iff₀ (by linarith)]; linarith
  have hcProdGe : (1 / 11 : ℝ) ≤ cProd := by dsimp [cProd]; rw [le_div_iff₀ (by linarith)]; linarith
  have hOurEq : ourVal = cProd * (32 / 46 : ℝ) := by rw [← hcProdEq]; dsimp [cProd]; ring
  have hOurLe : ourVal ≤ 1 / 6 := by rw [hOurEq]; linarith
  have hOurGe : (3 / 100 : ℝ) ≤ ourVal := by rw [hOurEq]; linarith
  have huSLe : uSVal ≤ 1 / 1000 := by rw [huSEq, hCultDivArea]; nlinarith
  have huSGe : (1 / 16000 : ℝ) ≤ uSVal := by rw [huSEq, hCultDivArea]; nlinarith
  have hkLaLe : kLaVal ≤ 1 / 100 := by rw [hkLaEq, div_le_iff₀ (by norm_num)]; linarith
  have huSPowGe : (1 / 10 : ℝ) ≤ uSVal ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) (show (1 / 100000 : ℝ) ≤ uSVal by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have h2 : (1 / 100000 : ℝ) ^ (1 / 5 : ℝ) = 1 / 10 := by
      rw [show (1 / 100000 : ℝ) = (1 / 10 : ℝ) ^ (5 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hqBaseLe : qBase ≤ 50 := by
    rw [hqBaseEq, div_le_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _))]; nlinarith
  have hqPowLe : qBase ^ (10 / 7 : ℝ) ≤ 1000 := by
    have h1 := Real.rpow_le_rpow hqBasePos.le hqBaseLe (by norm_num : (0 : ℝ) ≤ 10 / 7)
    have h2 : (50 : ℝ) ^ (10 / 7 : ℝ) ≤ (50 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 100)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h4 : (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hpRatioEq : 1000 * pAgVal / (vCult * 1000) = qBase ^ (10 / 7 : ℝ) / 1000 := by
    rw [hpAgEq]; field_simp [hVCultPos.ne']
  have hTerm1 : (qBase ^ (10 / 7 : ℝ) / 1000) ^ (29 / 100 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Real.rpow_nonneg hqBasePos.le _) (by norm_num))
      (by rw [div_le_one (by norm_num)]; exact hqPowLe) (by norm_num)
  have hTerm2 : uSVal ^ (3 / 5 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow huSPos.le huSLe (by norm_num : (0 : ℝ) ≤ 3 / 5)
    have h2 : (1 / 1000 : ℝ) ^ (3 / 5 : ℝ) ≤ (1 / 1000 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 1000 : ℝ) ^ (1 / 3 : ℝ) = 1 / 10 := by
      rw [show (1 / 1000 : ℝ) = (1 / 10 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  rw [hpRatioEq]
  calc (28 / 25 : ℝ) * (qBase ^ (10 / 7 : ℝ) / 1000) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ)
      ≤ (28 / 25 : ℝ) * 1 * (1 / 4 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTerm1 (by norm_num)) hTerm2
          (Real.rpow_nonneg huSPos.le _) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

private noncomputable def mkWitnessBioreactorVars {M R KO : Type*}
    (net : MetabolicNetwork M R KO) (y : KO → ℝ) (v : R → ℝ) (cBaseVal : ℝ) :
    BioreactorVars R KO :=
  let sp := sampleStrainParams; let bp := sampleBioreactorParams
  let diam : ℝ := 1; let hCult : ℝ := bp.aspectRatio * diam
  let area : ℝ := Real.pi / 4 * diam ^ 2; let vCult : ℝ := area * hCult
  let vBio : ℝ := 1 / 2; let vFlow : ℝ := vCult * vBio
  let cProd : ℝ := bp.annualProdCapacity / (bp.tAnnual * vFlow)
  let cBioVal : ℝ := cProd * vBio / ((1 / 2 : ℝ) * sp.molarMassProduct)
  let cSFeedVal : ℝ := monodSubstrateConc sp.monodConstant sp.vBioOpt vBio +
    1 * sp.molarMassSubstrate * cBioVal / vBio
  let ourVal : ℝ := 1 * bp.molarMassO2 * cBioVal / 1000
  let vFlowO2Val : ℝ := ourVal * vCult / bp.rhoO2
  let vFlowAirVal : ℝ := vFlowO2Val / (21 / 100 : ℝ)
  let uSVal : ℝ := vFlowAirVal / (3600 * area)
  let kLaVal : ℝ := ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil)
  let qBase : ℝ := kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ))
  let pAgVal : ℝ := vCult * qBase ^ (10 / 7 : ℝ) / 1000
  let epsVal : ℝ := (28 / 25 : ℝ) *
    (1000 * pAgVal / (vCult * bp.rhoCulture)) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ)
  let vGasVal : ℝ := vCult * epsVal / (1 - epsVal); let hGasVal : ℝ := vGasVal / area
  let vReactVal : ℝ := bp.beta * (vCult + vGasVal)
  let pCompVal : ℝ := compressorPowerFromVolFlow bp vFlowAirVal
  let qMetVal : ℝ := 1000 * bp.delta * (ourVal * vCult / bp.molarMassO2)
  let qTotVal : ℝ := pAgVal + qMetVal
  let mDotVal : ℝ := qTotVal * 3600000 / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))
  let pCoolVal : ℝ := mDotVal * bp.gravity * (hCult + hGasVal) / (3600000 * bp.etaPump)
  { knockouts := y, cSFeed := cSFeedVal, cP := cProd, cBio := cBioVal, flux := v,
    cAcid := 1 / 10 ^ 7 - strongIonBalance net vBio cBioVal v / 1000 + cBaseVal,
    cBase := cBaseVal, cHPlus := 1 / 10 ^ 7, pH := 7, gamma := 1,
    vBioMax := sp.vBioOpt, vFlowOut := vFlow, vCulture := vCult, vGas := vGasVal,
    vReactor := vReactVal, diameter := diam, heightCulture := hCult, heightGas := hGasVal,
    numReactors := 1, our := ourVal, otr := ourVal, vFlowO2 := vFlowO2Val,
    vFlowAir := vFlowAirVal, kLa := kLaVal, superficialVel := uSVal, crossArea := area,
    epsGas := epsVal, pAgitation := pAgVal, pCompress := pCompVal, qTotal := qTotVal,
    qAgitation := pAgVal, qMet := qMetVal, mDotCooling := mDotVal, pCooling := pCoolVal,
    costReactor := bp.costReactorRef * (max vReactVal bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ),
    costCompress := 5840 * pCompVal ^ (41 / 50 : ℝ) }

private noncomputable def witnessCBioRef : ℝ :=
  let sp := sampleStrainParams; let bp := sampleBioreactorParams
  let vCult : ℝ := (Real.pi / 4 * (1 : ℝ) ^ 2) * (bp.aspectRatio * (1 : ℝ))
  let cProd : ℝ := bp.annualProdCapacity / (bp.tAnnual * (vCult * (1 / 2 : ℝ)))
  cProd * (1 / 2 : ℝ) / ((1 / 2 : ℝ) * sp.molarMassProduct)

private lemma witnessCBioRef_pos : 0 < witnessCBioRef := by
  have hbp := isPhysicalBioreactorParams_sample
  have hA : 0 < Real.pi / 4 * (1 : ℝ) ^ 2 := by positivity
  have hVC : 0 < Real.pi / 4 * (1 : ℝ) ^ 2 * (sampleBioreactorParams.aspectRatio * (1 : ℝ)) :=
    mul_pos hA (mul_pos hbp.aspectRatio_pos zero_lt_one)
  have hF : 0 < (Real.pi / 4 * (1 : ℝ) ^ 2 * (sampleBioreactorParams.aspectRatio * (1 : ℝ))) *
      (1 / 2 : ℝ) :=
    mul_pos hVC (by norm_num)
  have hCP : 0 < sampleBioreactorParams.annualProdCapacity / (sampleBioreactorParams.tAnnual *
      ((Real.pi / 4 * (1 : ℝ) ^ 2 * (sampleBioreactorParams.aspectRatio * (1 : ℝ))) *
        (1 / 2 : ℝ))) :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hF)
  exact div_pos (mul_pos hCP (by norm_num))
    (mul_pos (by norm_num) isPhysicalStrainParams_sample.molarMassProduct_pos)

private lemma mkWitnessBioreactorVars_cAcid {M R KO : Type*}
    (net : MetabolicNetwork M R KO) (y : KO → ℝ) (v : R → ℝ) (cBaseVal : ℝ) :
    (mkWitnessBioreactorVars net y v cBaseVal).cAcid =
      1 / 10 ^ 7 - strongIonBalance net (1 / 2) witnessCBioRef v / 1000 + cBaseVal := rfl

private lemma mkWitnessBioreactorVars_feasible {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (y : KO → ℝ) (v : R → ℝ) (cBaseVal : ℝ)
    (hcBase : 0 ≤ cBaseVal)
    (hcAcid : 0 ≤ (mkWitnessBioreactorVars net y v cBaseVal).cAcid)
    (hyBin : Optimization.IsBinaryVec y)
    (hyCount : knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ))
    (hBio : v net.bioIdx = 1 / 2) (hSub : v net.substrateIdx = 1)
    (hProd : v net.productIdx = 1 / 2) (hO2 : v net.oxygenIdx = 1)
    (hFBA : IsFBAPrimalOptimal net sampleStrainParams y v) :
    let vars := mkWitnessBioreactorVars net y v cBaseVal
    0 < vars.our ∧ 0 < hourlyCost sampleBioreactorParams vars ∧
      IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars := by
  let sp := sampleStrainParams; let bp := sampleBioreactorParams
  have hbp := isPhysicalBioreactorParams_sample
  let diam : ℝ := 1; let hCult : ℝ := bp.aspectRatio * diam
  let area : ℝ := Real.pi / 4 * diam ^ 2; let vCult : ℝ := area * hCult
  let vBio : ℝ := 1 / 2; let vFlow : ℝ := vCult * vBio
  let cProd : ℝ := bp.annualProdCapacity / (bp.tAnnual * vFlow)
  have hAreaPos : 0 < area := by dsimp [area, diam]; linarith [Real.pi_pos]
  have hVCultPos : 0 < vCult := mul_pos hAreaPos (mul_pos hbp.aspectRatio_pos zero_lt_one)
  have hVCultGe : (5 / 4 : ℝ) ≤ vCult := by
    have hPi := Real.two_le_pi; have hAsp : bp.aspectRatio = 5 / 2 := rfl
    dsimp [vCult, area, hCult, diam]; rw [hAsp]; linarith
  have hVCultLe : vCult ≤ 5 / 2 := by
    have hPi := Real.pi_le_four; have hAsp : bp.aspectRatio = 5 / 2 := rfl
    dsimp [vCult, area, hCult, diam]; rw [hAsp]; linarith
  have hFlowPos : 0 < vFlow := mul_pos hVCultPos (by dsimp [vBio]; norm_num)
  have hcProdPos : 0 < cProd :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hFlowPos)
  let cBioVal : ℝ := cProd * vBio / ((1 / 2 : ℝ) * sp.molarMassProduct)
  have hmPPos : 0 < sp.molarMassProduct := isPhysicalStrainParams_sample.molarMassProduct_pos
  have hcBioPos : 0 < cBioVal :=
    div_pos (mul_pos hcProdPos (by dsimp [vBio]; norm_num)) (mul_pos (by norm_num) hmPPos)
  let cSFeedVal : ℝ := monodSubstrateConc sp.monodConstant sp.vBioOpt vBio +
    1 * sp.molarMassSubstrate * cBioVal / vBio
  have hcSFeedNonneg : 0 ≤ cSFeedVal := by
    have hsp := isPhysicalStrainParams_sample
    exact add_nonneg (monodSubstrateConc_nonneg hsp.monodConstant_pos.le (by dsimp [vBio]; norm_num)
      (by change (1 / 2 : ℝ) < 73 / 100; norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_one hsp.molarMassSubstrate_pos.le) hcBioPos.le)
        (by dsimp [vBio]; norm_num))
  let ourVal : ℝ := 1 * bp.molarMassO2 * cBioVal / 1000
  have hOurPos : 0 < ourVal :=
    div_pos (mul_pos (mul_pos zero_lt_one hbp.molarMassO2_pos) hcBioPos) (by norm_num)
  let vFlowO2Val : ℝ := ourVal * vCult / bp.rhoO2
  let vFlowAirVal : ℝ := vFlowO2Val / (21 / 100 : ℝ)
  let uSVal : ℝ := vFlowAirVal / (3600 * area)
  let kLaVal : ℝ := ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil)
  have huSPos : 0 < uSVal := by
    dsimp [uSVal, vFlowAirVal, vFlowO2Val]
    exact div_pos (div_pos (div_pos (mul_pos hOurPos hVCultPos) hbp.rhoO2_pos) (by norm_num))
      (mul_pos (by norm_num) hAreaPos)
  have hkLaPos : 0 < kLaVal :=
    div_pos hOurPos (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos)
  let qBase : ℝ := kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ))
  have hqBasePos : 0 < qBase :=
    div_pos hkLaPos (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _))
  let pAgVal : ℝ := vCult * qBase ^ (10 / 7 : ℝ) / 1000
  have hpAgPos : 0 < pAgVal :=
    div_pos (mul_pos hVCultPos (Real.rpow_pos_of_pos hqBasePos _)) (by norm_num)
  let epsVal : ℝ := (28 / 25 : ℝ) *
    (1000 * pAgVal / (vCult * bp.rhoCulture)) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ)
  have hEpsNonneg : 0 ≤ epsVal :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hpAgPos.le)
        (mul_pos hVCultPos hbp.rhoCulture_pos).le) _)) (Real.rpow_nonneg huSPos.le _)
  have hCultDivArea : vCult / area = 5 / 2 := by
    have hAsp : bp.aspectRatio = 5 / 2 := rfl
    dsimp [vCult, hCult, diam]; rw [hAsp, mul_one, mul_div_cancel_left₀ _ hAreaPos.ne']
  have hEpsLe : epsVal ≤ 1 / 2 :=
    witness_eps_le_half hVCultPos hVCultGe hVCultLe hCultDivArea
      (by
        dsimp [ourVal, cBioVal, cProd, vFlow, vBio]
        change _ = 1 * (32 : ℝ) * ((1000 : ℝ) / ((8400 : ℝ) * (vCult * (1 / 2))) * (1 / 2) /
          ((1 / 2) * (23 / 500))) / 1000
        ring)
      (by dsimp [uSVal, vFlowAirVal, vFlowO2Val]; change (ourVal * vCult / (127 / 100 : ℝ)) /
        (21 / 100 : ℝ) / (3600 * area) = _; ring) rfl rfl rfl huSPos hqBasePos
  have hOneSubEpsPos : 0 < 1 - epsVal := by linarith
  let vGasVal : ℝ := vCult * epsVal / (1 - epsVal); let hGasVal : ℝ := vGasVal / area
  let vReactVal : ℝ := bp.beta * (vCult + vGasVal)
  let pCompVal : ℝ := compressorPowerFromVolFlow bp vFlowAirVal
  let qMetVal : ℝ := 1000 * bp.delta * (ourVal * vCult / bp.molarMassO2)
  let qTotVal : ℝ := pAgVal + qMetVal
  let mDotVal : ℝ := qTotVal * 3600000 / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))
  let pCoolVal : ℝ := mDotVal * bp.gravity * (hCult + hGasVal) / (3600000 * bp.etaPump)
  let vars := mkWitnessBioreactorVars net y v cBaseVal
  have hBalS : -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio +
      vars.flux net.bioIdx * (vars.cSFeed -
        monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux net.bioIdx)) = 0 := by
    dsimp [vars, mkWitnessBioreactorVars]
    rw [hSub, hBio]
    change -1 * sp.molarMassSubstrate * cBioVal + vBio *
      (cSFeedVal - monodSubstrateConc sp.monodConstant sp.vBioOpt vBio) = 0
    dsimp [cSFeedVal]; field_simp [show vBio ≠ 0 by dsimp [vBio]; norm_num]; ring
  have hBalP : vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 := by
    dsimp [vars, mkWitnessBioreactorVars]
    rw [hProd, hBio]
    change (1 / 2 : ℝ) * sp.molarMassProduct * cBioVal - cProd * vBio = 0
    dsimp [cBioVal]; field_simp [hmPPos.ne']; ring
  have hSize : IsReactorSizingEquations net bp vars := by
    refine ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
    · dsimp [vars, mkWitnessBioreactorVars]; rw [hBio]
      change vCult * ((1 : ℕ) : ℝ) = vFlow / vBio
      rw [Nat.cast_one, mul_one]; dsimp [vFlow]
      field_simp [show vBio ≠ 0 by dsimp [vBio]; norm_num]
    · change vFlow = bp.annualProdCapacity / (bp.tAnnual * cProd); dsimp [cProd]
      rw [mul_div_assoc', mul_div_mul_left _ _ hbp.tAnnual_pos.ne',
        div_div_cancel₀ hbp.annualProdCapacity_pos.ne']
    · change vGasVal = area * hGasVal; dsimp [hGasVal]; field_simp [hAreaPos.ne']
  have hPH : IsPHControlEquations net sp bp vars := by
    refine ⟨?_, ?_, by change sp.vBioOpt = sp.vBioOpt * 1; ring, ?_,
      by change (9 / 2 : ℝ) ≤ 7; norm_num, by change (7 : ℝ) ≤ 15 / 2; norm_num⟩
    · rw [pHDefEq_iff_rpow]; change (1 / 10 ^ 7 : ℝ) = (10 : ℝ) ^ (-(7 : ℝ))
      norm_num [show (-7 : ℝ) = -(7 : ℤ) by norm_num, Real.rpow_intCast]
    · rw [coherentCHPlusBalance_apply, show vars.flux net.bioIdx = 1 / 2 from hBio,
        show vars.cBio = cBioVal from rfl,
        show vars.cAcid = 1 / 10 ^ 7 - strongIonBalance net (1 / 2) cBioVal v / 1000 +
          cBaseVal from rfl,
        show vars.cHPlus = 1 / 10 ^ 7 from rfl, show vars.cBase = cBaseVal from rfl,
        show (vars.flux : R → ℝ) = v from rfl]
      ring
    · rw [cpmFactor_apply, cpmDenom_apply]
      change (1 : ℝ) = ((7 - 4) * (7 - 9)) / ((7 - 4) * (7 - 9) - (7 - 7) ^ 2); norm_num
  have hAer : IsAerationEquations net bp vars := by
    refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl⟩
    · dsimp [vars, mkWitnessBioreactorVars]; rw [hO2]
    · change ourVal = 3600 * kLaVal * (1 - bp.phi) * bp.cO2Equil; dsimp [kLaVal]
      have hKNe : 3600 * (1 - bp.phi) * bp.cO2Equil ≠ 0 :=
        (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos).ne'
      rw [show 3600 * (ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil)) * (1 - bp.phi) * bp.cO2Equil =
        ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil) * (3600 * (1 - bp.phi) * bp.cO2Equil) by ring,
        div_mul_cancel₀ _ hKNe]
    · change kLaVal = (1 / 500 : ℝ) * (1000 * pAgVal / vCult) ^ (7 / 10 : ℝ) * uSVal ^ (1 / 5 : ℝ)
      have hInner : 1000 * pAgVal / vCult = qBase ^ (10 / 7 : ℝ) := by
        dsimp [pAgVal]; field_simp [hVCultPos.ne']
      rw [hInner, ← Real.rpow_mul hqBasePos.le,
        show (10 / 7 : ℝ) * (7 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]; dsimp [qBase]
      have hDNe : (1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ) ≠ 0 :=
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _)).ne'
      rw [show (1 / 500 : ℝ) * (kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ))) *
        uSVal ^ (1 / 5 : ℝ) = kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ)) *
        ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ)) by ring, div_mul_cancel₀ _ hDNe]
    · change epsVal = vGasVal / (vGasVal + vCult); dsimp [vGasVal]
      have hDen : vCult * epsVal / (1 - epsVal) + vCult = vCult / (1 - epsVal) := by
        field_simp [hOneSubEpsPos.ne']; ring
      rw [hDen]; field_simp [hOneSubEpsPos.ne', hVCultPos.ne']
  have hCool : IsCoolingEquations bp vars := by
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    change qTotVal = mDotVal * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000
    dsimp [mDotVal]
    have hDNe : bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) ≠ 0 :=
      (mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos).ne'
    rw [show qTotVal * 3600000 / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) * bp.cPHeat *
      (bp.tCoolingOut - bp.tCoolingIn) / 3600000 = qTotVal * (bp.cPHeat *
      (bp.tCoolingOut - bp.tCoolingIn)) / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) by ring,
      mul_div_cancel_right₀ _ hDNe]
  have hvReactLe : vars.vReactor ≤ bp.vRUpper := by
    change vReactVal ≤ 10
    have hVGasLe : vGasVal ≤ vCult := by
      dsimp [vGasVal]; rw [div_le_iff₀ hOneSubEpsPos]; nlinarith [hVCultPos]
    have hBeta : bp.beta = 6 / 5 := rfl
    dsimp [vReactVal]; rw [hBeta]; linarith
  have hFeas : IsSimulKnockReactorFeasible net sp bp vars :=
    ⟨hyBin, hyCount, hcSFeedNonneg, hcProdPos, hcBioPos.le, hcAcid, hcBase,
      by dsimp [vars, mkWitnessBioreactorVars]; rw [hBio]; norm_num,
      by dsimp [vars, mkWitnessBioreactorVars]; rw [hBio]; change (1 / 2 : ℝ) < 73 / 100; norm_num,
      hpAgPos.le, by change (0 : ℝ) < 1; norm_num,
      div_nonneg (mul_nonneg hVCultPos.le hEpsNonneg) hOneSubEpsPos.le,
      by change epsVal < 1; linarith,
      le_rfl, by change 1 ≤ 10; decide, hvReactLe, hBalS, hBalP, ⟨rfl, rfl⟩, hSize, hPH, hAer,
      hCool, hFBA⟩
  have hCostPos : 0 < hourlyCost bp vars := by
    have hCRPos : 0 < vars.costReactor := by
      rw [hFeas.isCapexEquations.costReactor_eq]
      exact mul_pos hbp.costReactorRef_pos (Real.rpow_pos_of_pos
        (div_pos (lt_of_lt_of_le hbp.vRRef_pos (le_max_right _ _)) hbp.vRRef_pos) _)
    have hInvPos : 0 < (vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) :=
      div_pos (add_pos_of_pos_of_nonneg hCRPos (hFeas.isCapexEquations.costCompress_nonneg
        (hFeas.pCompress_nonneg hbp hOurPos.le))) (mul_pos hbp.tAnnual_pos hbp.tAmortization_pos)
    have hCoolNn : 0 ≤ (vars.mDotCooling / bp.rhoCooling) * bp.costCooling :=
      mul_nonneg (div_nonneg (hFeas.mDotCooling_pos hbp hOurPos).le hbp.rhoCooling_pos.le)
        hbp.costCooling_nonneg
    have hPowNn : 0 ≤ bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling) :=
      mul_nonneg hbp.costPower_nonneg
        (add_nonneg (add_nonneg (hFeas.pCompress_nonneg hbp hOurPos.le) hFeas.pAgitation_nonneg)
          (hFeas.pCooling_nonneg hbp hOurPos))
    have hMatNn : 0 ≤ vars.vFlowOut * (bp.costS * vars.cSFeed +
        bp.costAcid * bp.molarMassAcid * vars.cAcid +
        bp.costBase * bp.molarMassBase * vars.cBase) :=
      mul_nonneg (hFeas.vFlowOut_pos hbp).le
        (add_nonneg (add_nonneg (mul_nonneg hbp.costS_nonneg hFeas.cSFeed_nonneg)
          (mul_nonneg (mul_nonneg hbp.costAcid_nonneg hbp.molarMassAcid_pos.le)
            hFeas.cAcid_nonneg))
          (mul_nonneg (mul_nonneg hbp.costBase_nonneg hbp.molarMassBase_pos.le)
            hFeas.cBase_nonneg))
    rw [hourlyCost_apply, show (vars.numReactors : ℝ) = 1 by change ((1 : ℕ) : ℝ) = 1; norm_num,
      one_mul]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hInvPos hCoolNn) hPowNn) hMatNn
  exact ⟨hOurPos, hCostPos, hFeas⟩

/-- Constructive joint non-vacuity witness for the complete `SimulKnockReactor` bilevel and
single-level formulation on a `Fin 2 × Fin 3 × Fin 2` metabolic network under `sampleStrainParams`
and `sampleBioreactorParams`: simultaneously enforces binary knockouts, lower-level FBA strong
duality (`v_bio = 1/2 < 73/100`), Monod substrate and product mass balances, and all five
bioreactor subsystem equation bundles with positive `our` and `hourlyCost`. -/
theorem exists_isSimulKnockReactorSingleLevelFeasible :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ (vars : BioreactorVars (Fin 3) (Fin 2)) (d : FBADuals (Fin 2) (Fin 3)),
      0 < vars.our ∧ 0 < hourlyCost sampleBioreactorParams vars ∧
        IsSimulKnockReactorSingleLevelFeasible net sampleStrainParams sampleBioreactorParams
          vars d ∧
        IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars := by
  change ∃ (vars : BioreactorVars (Fin 3) (Fin 2)) (d : FBADuals (Fin 2) (Fin 3)),
    0 < vars.our ∧ 0 < hourlyCost sampleBioreactorParams vars ∧
      IsSimulKnockReactorSingleLevelFeasible witnessNet sampleStrainParams sampleBioreactorParams
        vars d ∧
      IsSimulKnockReactorFeasible witnessNet sampleStrainParams sampleBioreactorParams vars
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2
  have hcAcidNn : 0 ≤ (mkWitnessBioreactorVars witnessNet y v 0).cAcid := by
    rw [mkWitnessBioreactorVars_cAcid, strongIonBalance_of_empty witnessNet _ _ _ rfl rfl]
    norm_num
  obtain ⟨hOurPos, hCostPos, hFeas⟩ :=
    mkWitnessBioreactorVars_feasible witnessNet y v 0 le_rfl hcAcidNn
      (by rw [Optimization.isBinaryVec_iff]; intro _; exact Optimization.isBinary_one)
      (by rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num)
      rfl rfl rfl rfl witness_fba_singleLevel.isFBAPrimalOptimal
  let vars := mkWitnessBioreactorVars witnessNet y v 0
  have hSingle : IsSimulKnockReactorSingleLevelFeasible witnessNet sampleStrainParams
      sampleBioreactorParams vars witnessDual :=
    ⟨hFeas.isBinaryVec, hFeas.knockoutCount_le, hFeas.cSFeed_nonneg, hFeas.cP_pos,
      hFeas.cBio_nonneg, hFeas.cAcid_nonneg, hFeas.cBase_nonneg, hFeas.bio_pos,
      hFeas.bio_lt_vBioMax, hFeas.pAgitation_nonneg, hFeas.diameter_pos, hFeas.vGas_nonneg,
      hFeas.epsGas_lt_one, hFeas.one_le_numReactors, hFeas.numReactors_le, hFeas.vReactor_le,
      hFeas.substrate_mass_balance, hFeas.product_mass_balance, hFeas.isCapexEquations,
      hFeas.isReactorSizingEquations, hFeas.isPHControlEquations, hFeas.isAerationEquations,
      hFeas.isCoolingEquations, witness_fba_singleLevel⟩
  exact ⟨vars, witnessDual, hOurPos, hCostPos, hSingle, hFeas⟩

/-! ### Core-to-GEM matrix-extension embedding and strict cost-reduction witness -/

private noncomputable def coreAcidNet : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
  { witnessNet with strongAcids := {2} }

private noncomputable def gemBufferNet : MetabolicNetwork (Fin 3) (Fin 5) (Fin 2) where
  stoich := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 0 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 0  | 2, 3 => 1 | 2, 4 => -1
  knockoutMap := Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 0 | 2, 1 => 1
    | 3, 0 => 0 | 3, 1 => 1
    | 4, 0 => 0 | 4, 1 => 1
  vLower := fun _ ↦ 0
  vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10 | 3 => 1 | 4 => 1
  bioIdx := 1
  substrateIdx := 0
  productIdx := 2
  oxygenIdx := 0
  strongAcids := {2}
  strongBases := {3}
  vBioWT := 1 / 2

private lemma gemBufferNet_stoich (i : Fin 3) (j : Fin 5) : gemBufferNet.stoich i j =
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 0 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 0  | 2, 3 => 1 | 2, 4 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma gemBufferNet_knockoutMap (j : Fin 5) (k : Fin 2) : gemBufferNet.knockoutMap j k =
    match j, k with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 0 | 2, 1 => 1
    | 3, 0 => 0 | 3, 1 => 1
    | 4, 0 => 0 | 4, 1 => 1 := by
  fin_cases j <;> fin_cases k <;> rfl

private lemma gemBufferNet_knockoutMap_ones :
    ∀ j : Fin 5, (gemBufferNet.knockoutMap *ᵥ fun _ : Fin 2 ↦ (1 : ℝ)) j = 1 := fun j ↦ by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gemBufferNet_knockoutMap]

private noncomputable def coreToGemBufferEmbedding :
    IsCoreToGEMEmbedding coreAcidNet gemBufferNet sampleStrainParams :=
  IsCoreToGEMEmbedding.ofMatrixExtension
    (Fin.castAdd 1) (Fin.castAdd 2) id
    (fun _ _ h ↦ @Fin.castAdd_injective _ 2 _ _ h)
    Function.injective_id
    rfl rfl rfl rfl rfl
    (fun m₁ r₁ ↦ by fin_cases m₁ <;> fin_cases r₁ <;> rfl)
    (fun m₂ r₁ hm ↦ by
      fin_cases m₂
      · exact False.elim (hm ⟨0, rfl⟩)
      · exact False.elim (hm ⟨1, rfl⟩)
      · fin_cases r₁ <;> rfl)
    (fun m₁ r₂ hr ↦ by
      fin_cases r₂
      · exact False.elim (hr ⟨0, rfl⟩)
      · exact False.elim (hr ⟨1, rfl⟩)
      · exact False.elim (hr ⟨2, rfl⟩)
      · fin_cases m₁ <;> rfl
      · fin_cases m₁ <;> rfl)
    (fun r₁ k₁ ↦ by fin_cases r₁ <;> fin_cases k₁ <;> rfl)
    (fun _ k₂ hk ↦ False.elim (hk ⟨k₂, rfl⟩))
    (fun r₁ ↦ by fin_cases r₁ <;> rfl)
    (fun r₁ ↦ by fin_cases r₁ <;> rfl)
    (fun y hy r₂ hr ↦ by
      have hy1 : 0 ≤ liftKOByOne id y 1 :=
        ((isBinaryVec_liftKOByOne hy).isUnitIntervalVec 1).1
      fin_cases r₂
      · exact False.elim (hr ⟨0, rfl⟩)
      · exact False.elim (hr ⟨1, rfl⟩)
      · exact False.elim (hr ⟨2, rfl⟩)
      · rw [lowerFluxBound_apply, upperFluxBound_apply]
        have hkm : (gemBufferNet.knockoutMap *ᵥ liftKOByOne id y) ⟨3, by decide⟩ =
            liftKOByOne id y 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gemBufferNet_knockoutMap]
        rw [hkm, show gemBufferNet.vLower ⟨3, by decide⟩ = 0 from rfl,
          show gemBufferNet.vUpper ⟨3, by decide⟩ = 1 from rfl]
        exact ⟨by linarith, by linarith⟩
      · rw [lowerFluxBound_apply, upperFluxBound_apply]
        have hkm : (gemBufferNet.knockoutMap *ᵥ liftKOByOne id y) ⟨4, by decide⟩ =
            liftKOByOne id y 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gemBufferNet_knockoutMap]
        rw [hkm, show gemBufferNet.vLower ⟨4, by decide⟩ = 0 from rfl,
          show gemBufferNet.vUpper ⟨4, by decide⟩ = 1 from rfl]
        exact ⟨by linarith, by linarith⟩)
    (fun r₁ ↦ by fin_cases r₁ <;> decide)
    (fun r₁ ↦ by fin_cases r₁ <;> decide)

private lemma gemBuffer_fba_optimal :
    IsFBAPrimalOptimal gemBufferNet sampleStrainParams (fun _ ↦ 1)
      (fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 2 | 4 => 1 / 2) := by
  let v : Fin 5 → ℝ := fun j ↦
    match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 2 | 4 => 1 / 2
  have hKM := gemBufferNet_knockoutMap_ones
  have hvFeas : IsFBAPrimalFeasible gemBufferNet sampleStrainParams (fun _ ↦ 1) v := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ by fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, gemBufferNet_stoich, v],
      by change (1 / 10 : ℝ) * (1 / 2) ≤ 1 / 2; norm_num, fun j ↦ ?_⟩
    rw [lowerFluxBound_apply, upperFluxBound_apply, hKM j,
      show ∀ j, gemBufferNet.vLower j = 0 from fun _ ↦ rfl]
    fin_cases j <;> simp [gemBufferNet, v] <;> norm_num
  refine ⟨hvFeas, fun v' hv' ↦ ?_⟩
  have hUp := hv'.le_upper 1
  rw [upperFluxBound_apply, hKM 1, show gemBufferNet.vUpper 1 = 1 / 2 from rfl, mul_one] at hUp
  rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show gemBufferNet.bioIdx = 1 from rfl]
  exact hUp

/-- Constructive core-to-GEM matrix-extension non-vacuity and strict cost-reduction witness:
embedding `coreAcidNet` (`Fin 2 × Fin 3 × Fin 2`) into `gemBufferNet` (`Fin 3 × Fin 5 × Fin 2`)
via `IsCoreToGEMEmbedding.ofMatrixExtension` introduces a base-balancing buffer reaction (`3`) that
eliminates the positive pH-neutralization base cost required on `coreAcidNet`, strictly lowering
`hourlyCost` and `specificCost`. -/
theorem exists_coreToGEMEmbedding_strict_improvement :
    let core : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10
        strongAcids := {2}
        vBioWT := 1 / 2 }
    let gem : MetabolicNetwork (Fin 3) (Fin 5) (Fin 2) :=
      { stoich := Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0 | 0, 4 => 0
          | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 0 | 1, 4 => 0
          | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 0  | 2, 3 => 1 | 2, 4 => -1
        knockoutMap := Matrix.of fun j k ↦
          match j, k with
          | 0, 0 => 1 | 0, 1 => 0
          | 1, 0 => 0 | 1, 1 => 1
          | 2, 0 => 0 | 2, 1 => 1
          | 3, 0 => 0 | 3, 1 => 1
          | 4, 0 => 0 | 4, 1 => 1
        vLower := fun _ ↦ 0
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10 | 3 => 1 | 4 => 1
        bioIdx := 1
        substrateIdx := 0
        productIdx := 2
        oxygenIdx := 0
        strongAcids := {2}
        strongBases := {3}
        vBioWT := 1 / 2 }
    ∃ (_ : IsCoreToGEMEmbedding core gem sampleStrainParams)
      (varsCore : BioreactorVars (Fin 3) (Fin 2))
      (varsGEM : BioreactorVars (Fin 5) (Fin 2)),
      IsSimulKnockReactorFeasible core sampleStrainParams sampleBioreactorParams varsCore ∧
      IsSimulKnockReactorFeasible gem sampleStrainParams sampleBioreactorParams varsGEM ∧
      0 < varsCore.cBase ∧ varsGEM.cBase = 0 ∧
      hourlyCost sampleBioreactorParams varsGEM < hourlyCost sampleBioreactorParams varsCore ∧
      specificCost sampleBioreactorParams varsGEM <
        specificCost sampleBioreactorParams varsCore := by
  change ∃ (emb : IsCoreToGEMEmbedding coreAcidNet gemBufferNet sampleStrainParams)
      (varsCore : BioreactorVars (Fin 3) (Fin 2))
      (varsGEM : BioreactorVars (Fin 5) (Fin 2)),
      IsSimulKnockReactorFeasible coreAcidNet sampleStrainParams sampleBioreactorParams varsCore ∧
      IsSimulKnockReactorFeasible gemBufferNet sampleStrainParams sampleBioreactorParams varsGEM ∧
      0 < varsCore.cBase ∧ varsGEM.cBase = 0 ∧
      hourlyCost sampleBioreactorParams varsGEM < hourlyCost sampleBioreactorParams varsCore ∧
      specificCost sampleBioreactorParams varsGEM < specificCost sampleBioreactorParams varsCore
  let bp := sampleBioreactorParams
  have hbp := isPhysicalBioreactorParams_sample
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let vCore : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2
  let vGEM : Fin 5 → ℝ := fun j ↦
    match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 2 | 4 => 1 / 2
  let cBioRef := witnessCBioRef
  have hcBioRefPos : 0 < cBioRef := witnessCBioRef_pos
  have hIonCore : strongIonBalance coreAcidNet (1 / 2) cBioRef vCore = cBioRef := by
    rw [strongIonBalance_apply]
    have hS1 : (∑ i ∈ coreAcidNet.strongAcids, vCore i) = 1 / 2 := by
      rw [show coreAcidNet.strongAcids = ({2} : Finset (Fin 3)) from rfl, Finset.sum_singleton]
    have hS2 : (∑ i ∈ coreAcidNet.strongBases, vCore i) = 0 := by
      rw [show coreAcidNet.strongBases = (∅ : Finset (Fin 3)) from rfl, Finset.sum_empty]
    rw [hS1, hS2]; ring
  have hCoreFBA : IsFBAPrimalOptimal coreAcidNet sampleStrainParams y vCore :=
    witness_fba_singleLevel.isFBAPrimalOptimal
  have hcBaseCorePos : 0 < cBioRef / 1000 := div_pos hcBioRefPos (by norm_num)
  have hcAcidCoreNn : 0 ≤ (mkWitnessBioreactorVars coreAcidNet y vCore (cBioRef / 1000)).cAcid := by
    rw [mkWitnessBioreactorVars_cAcid, hIonCore]
    norm_num
  obtain ⟨_, _, hCoreFeas⟩ := mkWitnessBioreactorVars_feasible coreAcidNet y vCore (cBioRef / 1000)
    hcBaseCorePos.le hcAcidCoreNn
    (by rw [Optimization.isBinaryVec_iff]; intro _; exact Optimization.isBinary_one)
    (by rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num)
    rfl rfl rfl rfl hCoreFBA
  have hIonGEM : strongIonBalance gemBufferNet (1 / 2) cBioRef vGEM = 0 := by
    rw [strongIonBalance_apply]
    have hS1 : (∑ i ∈ gemBufferNet.strongAcids, vGEM i) = 1 / 2 := by
      rw [show gemBufferNet.strongAcids = ({2} : Finset (Fin 5)) from rfl, Finset.sum_singleton]
    have hS2 : (∑ i ∈ gemBufferNet.strongBases, vGEM i) = 1 / 2 := by
      rw [show gemBufferNet.strongBases = ({3} : Finset (Fin 5)) from rfl, Finset.sum_singleton]
    rw [hS1, hS2]; ring
  have hcAcidGEMNn : 0 ≤ (mkWitnessBioreactorVars gemBufferNet y vGEM 0).cAcid := by
    rw [mkWitnessBioreactorVars_cAcid, hIonGEM]
    norm_num
  obtain ⟨_, _, hGEMFeas⟩ := mkWitnessBioreactorVars_feasible gemBufferNet y vGEM 0
    le_rfl hcAcidGEMNn
    (by rw [Optimization.isBinaryVec_iff]; intro _; exact Optimization.isBinary_one)
    (by rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num)
    rfl rfl rfl rfl gemBuffer_fba_optimal
  let varsCore := mkWitnessBioreactorVars coreAcidNet y vCore (cBioRef / 1000)
  let varsGEM := mkWitnessBioreactorVars gemBufferNet y vGEM 0
  have hcAcidEq : varsCore.cAcid = varsGEM.cAcid := by
    dsimp [varsCore, varsGEM]
    rw [mkWitnessBioreactorVars_cAcid, mkWitnessBioreactorVars_cAcid, hIonCore, hIonGEM]
    ring
  have hCostLt : hourlyCost bp varsGEM < hourlyCost bp varsCore := by
    have hVFlowEq : varsCore.vFlowOut = varsGEM.vFlowOut := rfl
    have hVFlowPos := hGEMFeas.vFlowOut_pos hbp
    have hCostBasePos : 0 < bp.costBase := by change (0 : ℝ) < 29 / 100; norm_num
    have hDiff : hourlyCost bp varsCore - hourlyCost bp varsGEM =
        varsGEM.vFlowOut * (bp.costBase * bp.molarMassBase * (cBioRef / 1000)) := by
      rw [hourlyCost_apply, hourlyCost_apply, ← hVFlowEq]
      have h1 : (varsCore.numReactors : ℝ) = (varsGEM.numReactors : ℝ) := rfl
      have h2 : varsCore.costReactor = varsGEM.costReactor := rfl
      have h3 : varsCore.costCompress = varsGEM.costCompress := rfl
      have h4 : varsCore.mDotCooling = varsGEM.mDotCooling := rfl
      have h5 : varsCore.pCompress = varsGEM.pCompress := rfl
      have h6 : varsCore.pAgitation = varsGEM.pAgitation := rfl
      have h7 : varsCore.pCooling = varsGEM.pCooling := rfl
      have h8 : varsCore.cSFeed = varsGEM.cSFeed := rfl
      have h9 : varsCore.cBase = cBioRef / 1000 := rfl
      have h10 : varsGEM.cBase = 0 := rfl
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hcAcidEq]
      ring
    have hTermPos : 0 < varsGEM.vFlowOut *
        (bp.costBase * bp.molarMassBase * (cBioRef / 1000)) :=
      mul_pos hVFlowPos (mul_pos (mul_pos hCostBasePos hbp.molarMassBase_pos) hcBaseCorePos)
    linarith
  have hSpecLt : specificCost bp varsGEM < specificCost bp varsCore := by
    rw [specificCost_apply, specificCost_apply,
      div_lt_div_iff_of_pos_right hbp.annualProdCapacity_pos,
      mul_lt_mul_iff_left₀ hbp.tAnnual_pos]
    exact hCostLt
  exact ⟨coreToGemBufferEmbedding, varsCore, varsGEM, hCoreFeas, hGEMFeas,
    hcBaseCorePos, rfl, hCostLt, hSpecLt⟩

/-! ### Negative sharpness witnesses for `SimulKnockReactor` feasibility guards -/

/-- Negative witness: exceeding the upper reactor volume bound (`vReactor = 11 > 10 = vRUpper`)
violates `IsSimulKnockReactorFeasible`. -/
theorem exists_not_isSimulKnockReactorFeasible_vReactor :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ vars : BioreactorVars (Fin 3) (Fin 2),
      vars.vReactor = 11 ∧
        ¬ IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars := by
  let vars : BioreactorVars (Fin 3) (Fin 2) := { sampleBioreactorVars with vReactor := 11 }
  refine ⟨vars, rfl, fun h ↦ ?_⟩
  have hle := h.vReactor_le
  change (11 : ℝ) ≤ 10 at hle
  linarith

/-- Negative witness: operating at biomass growth rate equal to `vBioMax` (`73 / 100`) violates
the strict Monod washout bound `vars.flux net.bioIdx < vars.vBioMax`. -/
theorem exists_not_isSimulKnockReactorFeasible_vBioMax :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ vars : BioreactorVars (Fin 3) (Fin 2),
      vars.flux net.bioIdx = vars.vBioMax ∧
        ¬ IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars := by
  let vars : BioreactorVars (Fin 3) (Fin 2) :=
    { sampleBioreactorVars with flux := fun _ ↦ 73 / 100, vBioMax := 73 / 100 }
  refine ⟨vars, rfl, fun h ↦ ?_⟩
  exact lt_irrefl _ h.bio_lt_vBioMax

/-- Negative witness: operating outside the vital pH interval (`pH = 4 < 9 / 2 = pHLower`)
violates `IsSimulKnockReactorFeasible`. -/
theorem exists_not_isSimulKnockReactorFeasible_pH :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ vars : BioreactorVars (Fin 3) (Fin 2),
      vars.pH = 4 ∧
        ¬ IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars := by
  let vars : BioreactorVars (Fin 3) (Fin 2) := { sampleBioreactorVars with pH := 4 }
  refine ⟨vars, rfl, fun h ↦ ?_⟩
  have hlo := h.isPHControlEquations.pHLower_le_pH
  change (9 / 2 : ℝ) ≤ 4 at hlo
  linarith

/-! ### Constructive numbering-up (`numReactors > 1`) witness for `SimulKnockReactor` -/

private lemma witness_eps_le_half_numberingUp {vCult area ourVal uSVal kLaVal qBase pAgVal : ℝ}
    (hVCultPos : 0 < vCult) (hVCultGe : (5 / 4 : ℝ) ≤ 8 * vCult) (hVCultLe : 8 * vCult ≤ 5 / 2)
    (hCultDivArea : vCult / area = 5 / 4)
    (hcProdEq : 1000 / (8400 * (8 * vCult * (1 / 2))) * (1 / 2) / ((1 / 2) * (23 / 500)) * 32 /
      1000 = ourVal)
    (huSEq : uSVal = ourVal * ((vCult / area) / ((127 / 100 : ℝ) * (21 / 100 : ℝ) * 3600)))
    (hkLaEq : kLaVal = ourVal / (3600 * (1 - 3 / 10 : ℝ) * (17 / 2500 : ℝ)))
    (hqBaseEq : qBase = kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ)))
    (hpAgEq : pAgVal = vCult * qBase ^ (10 / 7 : ℝ) / 1000)
    (huSPos : 0 < uSVal) (hqBasePos : 0 < qBase) :
    (28 / 25 : ℝ) * (1000 * pAgVal / (vCult * 1000)) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ) ≤
      1 / 2 := by
  let cProd : ℝ := 1000 / (8400 * (8 * vCult * (1 / 2)))
  have hcProdLe : cProd ≤ 1 / 5 := by dsimp [cProd]; rw [div_le_iff₀ (by linarith)]; linarith
  have hcProdGe : (1 / 11 : ℝ) ≤ cProd := by dsimp [cProd]; rw [le_div_iff₀ (by linarith)]; linarith
  have hOurEq : ourVal = cProd * (32 / 46 : ℝ) := by rw [← hcProdEq]; dsimp [cProd]; ring
  have hOurLe : ourVal ≤ 1 / 6 := by rw [hOurEq]; linarith
  have hOurGe : (3 / 100 : ℝ) ≤ ourVal := by rw [hOurEq]; linarith
  have huSLe : uSVal ≤ 1 / 1000 := by rw [huSEq, hCultDivArea]; nlinarith
  have huSGe : (1 / 100000 : ℝ) ≤ uSVal := by rw [huSEq, hCultDivArea]; nlinarith
  have hkLaLe : kLaVal ≤ 1 / 100 := by rw [hkLaEq, div_le_iff₀ (by norm_num)]; linarith
  have huSPowGe : (1 / 10 : ℝ) ≤ uSVal ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) huSGe (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have h2 : (1 / 100000 : ℝ) ^ (1 / 5 : ℝ) = 1 / 10 := by
      rw [show (1 / 100000 : ℝ) = (1 / 10 : ℝ) ^ (5 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hqBaseLe : qBase ≤ 50 := by
    rw [hqBaseEq, div_le_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _))]; nlinarith
  have hqPowLe : qBase ^ (10 / 7 : ℝ) ≤ 1000 := by
    have h1 := Real.rpow_le_rpow hqBasePos.le hqBaseLe (by norm_num : (0 : ℝ) ≤ 10 / 7)
    have h2 : (50 : ℝ) ^ (10 / 7 : ℝ) ≤ (50 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 100)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h4 : (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hpRatioEq : 1000 * pAgVal / (vCult * 1000) = qBase ^ (10 / 7 : ℝ) / 1000 := by
    rw [hpAgEq]; field_simp [hVCultPos.ne']
  have hTerm1 : (qBase ^ (10 / 7 : ℝ) / 1000) ^ (29 / 100 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Real.rpow_nonneg hqBasePos.le _) (by norm_num))
      (by rw [div_le_one (by norm_num)]; exact hqPowLe) (by norm_num)
  have hTerm2 : uSVal ^ (3 / 5 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow huSPos.le huSLe (by norm_num : (0 : ℝ) ≤ 3 / 5)
    have h2 : (1 / 1000 : ℝ) ^ (3 / 5 : ℝ) ≤ (1 / 1000 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 1000 : ℝ) ^ (1 / 3 : ℝ) = 1 / 10 := by
      rw [show (1 / 1000 : ℝ) = (1 / 10 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  rw [hpRatioEq]
  calc (28 / 25 : ℝ) * (qBase ^ (10 / 7 : ℝ) / 1000) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ)
      ≤ (28 / 25 : ℝ) * 1 * (1 / 4 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTerm1 (by norm_num)) hTerm2
          (Real.rpow_nonneg huSPos.le _) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-- Constructive numbering-up (`numReactors = 8`) joint non-vacuity witness for the complete
`SimulKnockReactor` bilevel and single-level formulation on a `Fin 2 × Fin 3 × Fin 2` metabolic
network under `sampleStrainParams` and `sampleBioreactorParams`: halving the reactor diameter to
`1 / 2` across `8` parallel vessels preserves total culture volume, outflow, concentrations,
oxygen uptake rate, and `kLa` while maintaining `epsGas ≤ 1 / 2`, `vReactor ≤ vRUpper`, and
positive `our` and `hourlyCost`. -/
theorem exists_isSimulKnockReactorSingleLevelFeasible_numberingUp :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ (vars : BioreactorVars (Fin 3) (Fin 2)) (d : FBADuals (Fin 2) (Fin 3)),
      vars.numReactors = 8 ∧ 1 < vars.numReactors ∧
        vars.numReactors ≤ sampleBioreactorParams.nRUpper ∧
        0 < vars.our ∧ 0 < hourlyCost sampleBioreactorParams vars ∧
        IsSimulKnockReactorSingleLevelFeasible net sampleStrainParams sampleBioreactorParams
          vars d ∧
        IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars := by
  change ∃ (vars : BioreactorVars (Fin 3) (Fin 2)) (d : FBADuals (Fin 2) (Fin 3)),
    vars.numReactors = 8 ∧ 1 < vars.numReactors ∧
      vars.numReactors ≤ sampleBioreactorParams.nRUpper ∧
      0 < vars.our ∧ 0 < hourlyCost sampleBioreactorParams vars ∧
      IsSimulKnockReactorSingleLevelFeasible witnessNet sampleStrainParams sampleBioreactorParams
        vars d ∧
      IsSimulKnockReactorFeasible witnessNet sampleStrainParams sampleBioreactorParams vars
  let sp := sampleStrainParams; let bp := sampleBioreactorParams
  have hbp := isPhysicalBioreactorParams_sample
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2
  let diam : ℝ := 1 / 2; let hCult : ℝ := bp.aspectRatio * diam
  let area : ℝ := Real.pi / 4 * diam ^ 2; let vCult : ℝ := area * hCult
  let vBio : ℝ := 1 / 2; let vFlow : ℝ := vCult * (8 : ℝ) * vBio
  let cProd : ℝ := bp.annualProdCapacity / (bp.tAnnual * vFlow)
  have hAreaPos : 0 < area := by dsimp [area, diam]; linarith [Real.pi_pos]
  have hVCultPos : 0 < vCult :=
    mul_pos hAreaPos (mul_pos hbp.aspectRatio_pos (by dsimp [diam]; norm_num))
  have hVCultGe : (5 / 4 : ℝ) ≤ 8 * vCult := by
    have hPi := Real.two_le_pi; have hAsp : bp.aspectRatio = 5 / 2 := rfl
    dsimp [vCult, area, hCult, diam]; rw [hAsp]; linarith
  have hVCultLe : 8 * vCult ≤ 5 / 2 := by
    have hPi := Real.pi_le_four; have hAsp : bp.aspectRatio = 5 / 2 := rfl
    dsimp [vCult, area, hCult, diam]; rw [hAsp]; linarith
  have hFlowPos : 0 < vFlow :=
    mul_pos (mul_pos hVCultPos (by norm_num)) (by dsimp [vBio]; norm_num)
  have hcProdPos : 0 < cProd :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hFlowPos)
  let cBioVal : ℝ := cProd * vBio / ((1 / 2 : ℝ) * sp.molarMassProduct)
  have hmPPos : 0 < sp.molarMassProduct := isPhysicalStrainParams_sample.molarMassProduct_pos
  have hcBioPos : 0 < cBioVal :=
    div_pos (mul_pos hcProdPos (by dsimp [vBio]; norm_num)) (mul_pos (by norm_num) hmPPos)
  let cSFeedVal : ℝ := monodSubstrateConc sp.monodConstant sp.vBioOpt vBio +
    1 * sp.molarMassSubstrate * cBioVal / vBio
  have hcSFeedNonneg : 0 ≤ cSFeedVal := by
    have hsp := isPhysicalStrainParams_sample
    exact add_nonneg (monodSubstrateConc_nonneg hsp.monodConstant_pos.le (by dsimp [vBio]; norm_num)
      (by change (1 / 2 : ℝ) < 73 / 100; norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_one hsp.molarMassSubstrate_pos.le) hcBioPos.le)
        (by dsimp [vBio]; norm_num))
  let ourVal : ℝ := 1 * bp.molarMassO2 * cBioVal / 1000
  have hOurPos : 0 < ourVal :=
    div_pos (mul_pos (mul_pos zero_lt_one hbp.molarMassO2_pos) hcBioPos) (by norm_num)
  let vFlowO2Val : ℝ := ourVal * vCult / bp.rhoO2
  let vFlowAirVal : ℝ := vFlowO2Val / (21 / 100 : ℝ)
  let uSVal : ℝ := vFlowAirVal / (3600 * area)
  let kLaVal : ℝ := ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil)
  have huSPos : 0 < uSVal := by
    dsimp [uSVal, vFlowAirVal, vFlowO2Val]
    exact div_pos (div_pos (div_pos (mul_pos hOurPos hVCultPos) hbp.rhoO2_pos) (by norm_num))
      (mul_pos (by norm_num) hAreaPos)
  have hkLaPos : 0 < kLaVal :=
    div_pos hOurPos (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos)
  let qBase : ℝ := kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ))
  have hqBasePos : 0 < qBase :=
    div_pos hkLaPos (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _))
  let pAgVal : ℝ := vCult * qBase ^ (10 / 7 : ℝ) / 1000
  have hpAgPos : 0 < pAgVal :=
    div_pos (mul_pos hVCultPos (Real.rpow_pos_of_pos hqBasePos _)) (by norm_num)
  let epsVal : ℝ := (28 / 25 : ℝ) *
    (1000 * pAgVal / (vCult * bp.rhoCulture)) ^ (29 / 100 : ℝ) * uSVal ^ (3 / 5 : ℝ)
  have hEpsNonneg : 0 ≤ epsVal :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hpAgPos.le)
        (mul_pos hVCultPos hbp.rhoCulture_pos).le) _)) (Real.rpow_nonneg huSPos.le _)
  have hCultDivArea : vCult / area = 5 / 4 := by
    have hAsp : bp.aspectRatio = 5 / 2 := rfl
    dsimp [vCult, hCult, diam]
    rw [hAsp, mul_div_cancel_left₀ _ hAreaPos.ne']
    norm_num
  have hEpsLe : epsVal ≤ 1 / 2 :=
    witness_eps_le_half_numberingUp hVCultPos hVCultGe hVCultLe hCultDivArea
      (by
        dsimp [ourVal, cBioVal, cProd, vFlow, vBio]
        change _ = 1 * (32 : ℝ) * ((1000 : ℝ) / ((8400 : ℝ) * (vCult * (8 : ℝ) * (1 / 2))) *
          (1 / 2) / ((1 / 2) * (23 / 500))) / 1000
        ring)
      (by
        dsimp [uSVal, vFlowAirVal, vFlowO2Val]
        change (ourVal * vCult / (127 / 100 : ℝ)) / (21 / 100 : ℝ) / (3600 * area) = _
        ring)
      rfl rfl rfl huSPos hqBasePos
  have hOneSubEpsPos : 0 < 1 - epsVal := by linarith
  let vGasVal : ℝ := vCult * epsVal / (1 - epsVal); let hGasVal : ℝ := vGasVal / area
  let vReactVal : ℝ := bp.beta * (vCult + vGasVal)
  let pCompVal : ℝ := compressorPowerFromVolFlow bp vFlowAirVal
  let qMetVal : ℝ := 1000 * bp.delta * (ourVal * vCult / bp.molarMassO2)
  let qTotVal : ℝ := pAgVal + qMetVal
  let mDotVal : ℝ := qTotVal * 3600000 / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))
  let pCoolVal : ℝ := mDotVal * bp.gravity * (hCult + hGasVal) / (3600000 * bp.etaPump)
  let vars : BioreactorVars (Fin 3) (Fin 2) :=
    { knockouts := y, cSFeed := cSFeedVal, cP := cProd, cBio := cBioVal, flux := v,
      cAcid := 1 / 10 ^ 7, cBase := 0, cHPlus := 1 / 10 ^ 7, pH := 7, gamma := 1,
      vBioMax := sp.vBioOpt, vFlowOut := vFlow, vCulture := vCult, vGas := vGasVal,
      vReactor := vReactVal, diameter := diam, heightCulture := hCult, heightGas := hGasVal,
      numReactors := 8, our := ourVal, otr := ourVal, vFlowO2 := vFlowO2Val,
      vFlowAir := vFlowAirVal, kLa := kLaVal, superficialVel := uSVal, crossArea := area,
      epsGas := epsVal, pAgitation := pAgVal, pCompress := pCompVal, qTotal := qTotVal,
      qAgitation := pAgVal, qMet := qMetVal, mDotCooling := mDotVal, pCooling := pCoolVal,
      costReactor := bp.costReactorRef * (max vReactVal bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ),
      costCompress := 5840 * pCompVal ^ (41 / 50 : ℝ) }
  have hBalS : -vars.flux witnessNet.substrateIdx * sp.molarMassSubstrate * vars.cBio +
      vars.flux witnessNet.bioIdx * (vars.cSFeed -
        monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux witnessNet.bioIdx)) = 0 := by
    change -1 * sp.molarMassSubstrate * cBioVal + vBio *
      (cSFeedVal - monodSubstrateConc sp.monodConstant sp.vBioOpt vBio) = 0
    dsimp [cSFeedVal]; field_simp [show vBio ≠ 0 by dsimp [vBio]; norm_num]; ring
  have hBalP : vars.flux witnessNet.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux witnessNet.bioIdx = 0 := by
    change (1 / 2 : ℝ) * sp.molarMassProduct * cBioVal - cProd * vBio = 0
    dsimp [cBioVal]; field_simp [hmPPos.ne']; ring
  have hSize : IsReactorSizingEquations witnessNet bp vars := by
    refine ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
    · change vCult * ((8 : ℕ) : ℝ) = vFlow / vBio
      norm_num [vFlow, vBio]
    · change vFlow = bp.annualProdCapacity / (bp.tAnnual * cProd); dsimp [cProd]
      rw [mul_div_assoc', mul_div_mul_left _ _ hbp.tAnnual_pos.ne',
        div_div_cancel₀ hbp.annualProdCapacity_pos.ne']
    · change vGasVal = area * hGasVal; dsimp [hGasVal]; field_simp [hAreaPos.ne']
  have hPH : IsPHControlEquations witnessNet sp bp vars := by
    refine ⟨?_, ?_, by change sp.vBioOpt = sp.vBioOpt * 1; ring, ?_,
      by change (9 / 2 : ℝ) ≤ 7; norm_num, by change (7 : ℝ) ≤ 15 / 2; norm_num⟩
    · rw [pHDefEq_iff_rpow]; change (1 / 10 ^ 7 : ℝ) = (10 : ℝ) ^ (-(7 : ℝ))
      norm_num [show (-7 : ℝ) = -(7 : ℤ) by norm_num, Real.rpow_intCast]
    · rw [coherentCHPlusBalance_apply,
        show vars.flux witnessNet.bioIdx = 1 / 2 from rfl,
        show vars.cBio = cBioVal from rfl, show vars.cAcid = 1 / 10 ^ 7 from rfl,
        show vars.cHPlus = 1 / 10 ^ 7 from rfl, show vars.cBase = 0 from rfl,
        show (vars.flux : Fin 3 → ℝ) = v from rfl,
        strongIonBalance_of_empty witnessNet _ _ _ rfl rfl]
      ring
    · rw [cpmFactor_apply, cpmDenom_apply]
      change (1 : ℝ) = ((7 - 4) * (7 - 9)) / ((7 - 4) * (7 - 9) - (7 - 7) ^ 2); norm_num
  have hAer : IsAerationEquations witnessNet bp vars := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl⟩
    · change ourVal = 3600 * kLaVal * (1 - bp.phi) * bp.cO2Equil; dsimp [kLaVal]
      have hKNe : 3600 * (1 - bp.phi) * bp.cO2Equil ≠ 0 :=
        (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos).ne'
      rw [show 3600 * (ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil)) * (1 - bp.phi) * bp.cO2Equil =
        ourVal / (3600 * (1 - bp.phi) * bp.cO2Equil) * (3600 * (1 - bp.phi) * bp.cO2Equil) by ring,
        div_mul_cancel₀ _ hKNe]
    · change kLaVal = (1 / 500 : ℝ) * (1000 * pAgVal / vCult) ^ (7 / 10 : ℝ) * uSVal ^ (1 / 5 : ℝ)
      have hInner : 1000 * pAgVal / vCult = qBase ^ (10 / 7 : ℝ) := by
        dsimp [pAgVal]; field_simp [hVCultPos.ne']
      rw [hInner, ← Real.rpow_mul hqBasePos.le,
        show (10 / 7 : ℝ) * (7 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]; dsimp [qBase]
      have hDNe : (1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ) ≠ 0 :=
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _)).ne'
      rw [show (1 / 500 : ℝ) * (kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ))) *
        uSVal ^ (1 / 5 : ℝ) = kLaVal / ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ)) *
        ((1 / 500 : ℝ) * uSVal ^ (1 / 5 : ℝ)) by ring, div_mul_cancel₀ _ hDNe]
    · change epsVal = vGasVal / (vGasVal + vCult); dsimp [vGasVal]
      have hDen : vCult * epsVal / (1 - epsVal) + vCult = vCult / (1 - epsVal) := by
        field_simp [hOneSubEpsPos.ne']; ring
      rw [hDen]; field_simp [hOneSubEpsPos.ne', hVCultPos.ne']
  have hCool : IsCoolingEquations bp vars := by
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    change qTotVal = mDotVal * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000
    dsimp [mDotVal]
    have hDNe : bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) ≠ 0 :=
      (mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos).ne'
    rw [show qTotVal * 3600000 / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) * bp.cPHeat *
      (bp.tCoolingOut - bp.tCoolingIn) / 3600000 = qTotVal * (bp.cPHeat *
      (bp.tCoolingOut - bp.tCoolingIn)) / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) by ring,
      mul_div_cancel_right₀ _ hDNe]
  have hvReactLe : vars.vReactor ≤ bp.vRUpper := by
    change vReactVal ≤ 10
    have hVGasLe : vGasVal ≤ vCult := by
      dsimp [vGasVal]; rw [div_le_iff₀ hOneSubEpsPos]; nlinarith [hVCultPos]
    have hBeta : bp.beta = 6 / 5 := rfl
    dsimp [vReactVal]; rw [hBeta]; linarith
  have hyBin : Optimization.IsBinaryVec vars.knockouts := by
    rw [Optimization.isBinaryVec_iff]; intro _; exact Optimization.isBinary_one
  have hyCount : knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) := by
    change knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ)
    rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num
  have hFeas : IsSimulKnockReactorFeasible witnessNet sp bp vars :=
    ⟨hyBin, hyCount, hcSFeedNonneg, hcProdPos, hcBioPos.le,
      by change (0 : ℝ) ≤ 1 / 10 ^ 7; norm_num, le_rfl,
      by change (0 : ℝ) < 1 / 2; norm_num,
      by change (1 / 2 : ℝ) < 73 / 100; norm_num,
      hpAgPos.le, by change (0 : ℝ) < 1 / 2; norm_num,
      div_nonneg (mul_nonneg hVCultPos.le hEpsNonneg) hOneSubEpsPos.le,
      by change epsVal < 1; linarith,
      by change 1 ≤ 8; decide, by change 8 ≤ 10; decide, hvReactLe,
      hBalS, hBalP, ⟨rfl, rfl⟩, hSize, hPH, hAer, hCool,
      witness_fba_singleLevel.isFBAPrimalOptimal⟩
  have hSingle : IsSimulKnockReactorSingleLevelFeasible witnessNet sp bp vars witnessDual :=
    ⟨hFeas.isBinaryVec, hFeas.knockoutCount_le, hFeas.cSFeed_nonneg, hFeas.cP_pos,
      hFeas.cBio_nonneg, hFeas.cAcid_nonneg, hFeas.cBase_nonneg, hFeas.bio_pos,
      hFeas.bio_lt_vBioMax, hFeas.pAgitation_nonneg, hFeas.diameter_pos, hFeas.vGas_nonneg,
      hFeas.epsGas_lt_one, hFeas.one_le_numReactors, hFeas.numReactors_le, hFeas.vReactor_le,
      hFeas.substrate_mass_balance, hFeas.product_mass_balance, hFeas.isCapexEquations,
      hFeas.isReactorSizingEquations, hFeas.isPHControlEquations, hFeas.isAerationEquations,
      hFeas.isCoolingEquations, witness_fba_singleLevel⟩
  have hCostPos : 0 < hourlyCost bp vars := by
    have hCRPos : 0 < vars.costReactor := by
      rw [hFeas.isCapexEquations.costReactor_eq]
      exact mul_pos hbp.costReactorRef_pos (Real.rpow_pos_of_pos
        (div_pos (lt_of_lt_of_le hbp.vRRef_pos (le_max_right _ _)) hbp.vRRef_pos) _)
    have hInvPos : 0 < (vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) :=
      div_pos (add_pos_of_pos_of_nonneg hCRPos (hFeas.isCapexEquations.costCompress_nonneg
        (hFeas.pCompress_nonneg hbp hOurPos.le))) (mul_pos hbp.tAnnual_pos hbp.tAmortization_pos)
    have hCoolNn : 0 ≤ (vars.mDotCooling / bp.rhoCooling) * bp.costCooling :=
      mul_nonneg (div_nonneg (hFeas.mDotCooling_pos hbp hOurPos).le hbp.rhoCooling_pos.le)
        hbp.costCooling_nonneg
    have hPowNn : 0 ≤ bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling) :=
      mul_nonneg hbp.costPower_nonneg
        (add_nonneg (add_nonneg (hFeas.pCompress_nonneg hbp hOurPos.le) hFeas.pAgitation_nonneg)
          (hFeas.pCooling_nonneg hbp hOurPos))
    have hMatNn : 0 ≤ vars.vFlowOut * (bp.costS * vars.cSFeed +
        bp.costAcid * bp.molarMassAcid * vars.cAcid +
        bp.costBase * bp.molarMassBase * vars.cBase) :=
      mul_nonneg (hFeas.vFlowOut_pos hbp).le
        (add_nonneg (add_nonneg (mul_nonneg hbp.costS_nonneg hFeas.cSFeed_nonneg)
          (mul_nonneg (mul_nonneg hbp.costAcid_nonneg hbp.molarMassAcid_pos.le)
            hFeas.cAcid_nonneg))
          (mul_nonneg (mul_nonneg hbp.costBase_nonneg hbp.molarMassBase_pos.le)
            hFeas.cBase_nonneg))
    rw [hourlyCost_apply]
    have hNRPos : (0 : ℝ) < (vars.numReactors : ℝ) := by change (0 : ℝ) < ((8 : ℕ) : ℝ); norm_num
    exact add_pos_of_pos_of_nonneg
      (mul_pos hNRPos
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hInvPos hCoolNn) hPowNn))
      hMatNn
  exact ⟨vars, witnessDual, rfl, by decide, by change 8 ≤ 10; decide, hOurPos, hCostPos,
    hSingle, hFeas⟩

end Witnesses

end Papers.arxiv_2507_10128
