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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bioreactor Errata Comparisons and Joint Physical Non-Vacuity Witnesses

Errata comparison lemmas and constructive `Fin 3 × Fin 2` joint physical witnesses from
`main.tex` (Sections 2.2 and 3.2, Table A.2).

## Main declarations (in `Papers.arxiv_2507_10128`)

`literalCoolingHeat_neg_of_pos`, `literalCoolingHeat_div_eq_neg_qTotal`,
`literalReactorHourlyFloor_discrepancy_sample`, `exists_strongIon_pH_discrepancy`,
`mkSampleBioreactorVars`, `samplePhysicalBioreactorVars`, `samplePhysicalBioreactorVars_spec`,
`samplePhysicalBioreactorVars_positive_flows`, `exists_joint_physical_bioreactor_solution`,
`exists_specificReactorCapex_strictAnti_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

/-! ### Source discrepancies comparison lemmas and joint physical non-vacuity witnesses -/

section ErrataAndWitnesses

variable {R KO : Type*}

/-- With positive cooling-water flow, positive heat capacity, and `tCoolingIn < tCoolingOut`,
the literal unflipped temperature difference in `literalCoolingHeat` is strictly negative. -/
theorem literalCoolingHeat_neg_of_pos {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hm : 0 < vars.mDotCooling) (hc : 0 < bp.cPHeat) (hT : bp.tCoolingIn < bp.tCoolingOut) :
    literalCoolingHeat bp vars < 0 := by
  rw [literalCoolingHeat_apply]
  exact mul_neg_of_pos_of_neg (mul_pos hm hc) (sub_neg.mpr hT)

/-- Even after dividing by `3600000`, `literalCoolingHeat` gives `-vars.qTotal` when
`IsCoolingEquations` holds. -/
theorem literalCoolingHeat_div_eq_neg_qTotal {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hCool : IsCoolingEquations bp vars) :
    literalCoolingHeat bp vars / 3600000 = -vars.qTotal := by
  rw [literalCoolingHeat_apply, hCool.qTotal_cooling_eq]; ring

/-- Below `bp.vRRef`, `literalReactorHourlyFloor` evaluates to `40000`, whereas the amortized
hourly reactor cost under `IsCapexEquations` is `20 / 63` on `sampleBioreactorParams`. -/
theorem literalReactorHourlyFloor_discrepancy_sample {vars : BioreactorVars R KO}
    (hCap : IsCapexEquations sampleBioreactorParams vars)
    (hSmall : vars.vReactor < sampleBioreactorParams.vRRef) :
    literalReactorHourlyFloor sampleBioreactorParams vars = 40000 ∧
      vars.costReactor /
          (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) =
        20 / 63 := by
  have hRefPos := isPhysicalBioreactorParams_sample.vRRef_pos
  have hCR := hCap.costReactor_eq_ref_of_le hRefPos hSmall.le
  rw [literalReactorHourlyFloor_apply, ite_eq_left_iff.mpr fun h ↦ absurd hSmall h, hCR]
  exact ⟨rfl, by change (40000 : ℝ) / (8400 * 15) = 20 / 63; norm_num⟩

/-- Concrete strong-ion pH discrepancy on a `Fin 2 × Fin 3 × Fin 2` metabolic network with one
active strong-acid exchange reaction (`2`): `coherentCHPlusBalance` yields `cHPlus = 1 / 1000`
(`pH = 3`), whereas `literalStrongIonCHPlus` yields `cHPlus = 1` (`pH = 0`). -/
theorem exists_strongIon_pH_discrepancy :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2)) (v : Fin 3 → ℝ),
      coherentCHPlusBalance net (v net.bioIdx) 1 0 0 v = 1 / 1000 ∧
        pHDefEq (coherentCHPlusBalance net (v net.bioIdx) 1 0 0 v) 3 ∧
        literalStrongIonCHPlus net (v net.bioIdx) 1 0 0 v = 1 ∧
        pHDefEq (literalStrongIonCHPlus net (v net.bioIdx) 1 0 0 v) 0 := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { stoich := sampleNetwork.stoich, knockoutMap := sampleNetwork.knockoutMap,
      vLower := sampleNetwork.vLower, vUpper := sampleNetwork.vUpper,
      bioIdx := sampleNetwork.bioIdx, substrateIdx := sampleNetwork.substrateIdx,
      productIdx := sampleNetwork.productIdx, oxygenIdx := sampleNetwork.oxygenIdx,
      strongAcids := {2}, strongBases := ∅, vBioWT := sampleNetwork.vBioWT }
  let v : Fin 3 → ℝ := fun _ ↦ 1
  have hStrong : strongIonBalance net (v net.bioIdx) 1 v = 1 := by
    simp [strongIonBalance_apply, net, v]
  refine ⟨net, v, ?_, ?_, ?_, ?_⟩
  · rw [coherentCHPlusBalance_apply, hStrong]; norm_num
  · rw [coherentCHPlusBalance_apply, hStrong, pHDefEq_iff_rpow]
    norm_num [show (-3 : ℝ) = -(3 : ℤ) by norm_num, Real.rpow_intCast]
  · rw [literalStrongIonCHPlus_apply, hStrong]; norm_num
  · rw [literalStrongIonCHPlus_apply, hStrong, pHDefEq_iff_rpow]; norm_num

/-- Parametric constructive `Fin 3 × Fin 2` operating point for `SimulKnockReactor` at reactor
diameter `diam` and agitation power `pAg`. -/
noncomputable def mkSampleBioreactorVars (diam pAg : ℝ) :
    BioreactorVars (Fin 3) (Fin 2) :=
  let bp := sampleBioreactorParams
  let sp := sampleStrainParams
  let hCult := bp.aspectRatio * diam
  let area := Real.pi / 4 * diam ^ 2
  let vCult := area * hCult
  let diam₁ : ℝ := 1
  let vCult₁ := (Real.pi / 4 * diam₁ ^ 2) * (bp.aspectRatio * diam₁)
  let cProd := bp.annualProdCapacity / (bp.tAnnual * (vCult₁ * (1 / 2)))
  let vBio : ℝ := 1 / 2
  let vFlow := vCult * vBio
  let pAg₁ : ℝ := 1 / 1000
  let area₁ := Real.pi / 4 * diam₁ ^ 2
  let cMass := 3600 * (1 / 500 : ℝ) * (1000 * pAg₁ / vCult₁) ^ (7 / 10 : ℝ) *
    (vCult₁ / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area₁))) ^ (1 / 5 : ℝ) *
    (1 - bp.phi) * bp.cO2Equil
  let ourVal := cMass ^ (5 / 4 : ℝ)
  let cBioVal := 1000 * ourVal / (1 * bp.molarMassO2)
  let vFlowO2Val := ourVal * vCult / bp.rhoO2
  let vFlowAirVal := vFlowO2Val / (21 / 100 : ℝ)
  let uSVal := vFlowAirVal / (3600 * area)
  let kLaVal := (1 / 500 : ℝ) * (1000 * pAg / vCult) ^ (7 / 10 : ℝ) * uSVal ^ (1 / 5 : ℝ)
  let epsVal := (28 / 25 : ℝ) * (1000 * pAg / (vCult * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
    uSVal ^ (3 / 5 : ℝ)
  let vGasVal := vCult * epsVal / (1 - epsVal)
  let hGasVal := vGasVal / area
  let vReactVal := bp.beta * (vCult + vGasVal)
  let pCompVal := compressorPowerFromVolFlow bp vFlowAirVal
  let qMetVal := 1000 * bp.delta * (ourVal * vCult / bp.molarMassO2)
  let qTotVal := pAg + qMetVal
  let mDotVal := qTotVal * 3600000 / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))
  let pCoolVal := mDotVal * bp.gravity * (hCult + hGasVal) / (3600000 * bp.etaPump)
  { knockouts := fun _ ↦ 1, cSFeed := 1, cP := cProd, cBio := cBioVal,
    flux := fun j ↦ match j with | 0 => 1 | 1 => vBio | 2 => 1,
    cAcid := 1 / 10 ^ 7, cBase := 0, cHPlus := 1 / 10 ^ 7, pH := 7, gamma := 1,
    vBioMax := sp.vBioOpt, vFlowOut := vFlow, vCulture := vCult, vGas := vGasVal,
    vReactor := vReactVal, diameter := diam, heightCulture := hCult, heightGas := hGasVal,
    numReactors := 1, our := ourVal, otr := 3600 * kLaVal * (1 - bp.phi) * bp.cO2Equil,
    vFlowO2 := vFlowO2Val, vFlowAir := vFlowAirVal, kLa := kLaVal, superficialVel := uSVal,
    crossArea := area, epsGas := epsVal, pAgitation := pAg, pCompress := pCompVal,
    qTotal := qTotVal, qAgitation := pAg, qMet := qMetVal, mDotCooling := mDotVal,
    pCooling := pCoolVal,
    costReactor := bp.costReactorRef * (max vReactVal bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ),
    costCompress := 5840 * pCompVal ^ (41 / 50 : ℝ) }

/-- Explicit constructive `Fin 3 × Fin 2` operating point for `SimulKnockReactor` on
`sampleNetwork`, `sampleStrainParams`, and `sampleBioreactorParams`. -/
noncomputable def samplePhysicalBioreactorVars : BioreactorVars (Fin 3) (Fin 2) :=
  mkSampleBioreactorVars 1 (1 / 1000)

private lemma sample_base_bounds :
    let v := samplePhysicalBioreactorVars
    0 < v.our ∧ v.our ≤ 1 ∧ 0 ≤ v.epsGas ∧ v.epsGas ≤ 7 / 25 ∧
      (5 / 4 : ℝ) ≤ v.vCulture ∧ v.vCulture ≤ 5 / 2 := by
  let bp := sampleBioreactorParams
  have hbp := isPhysicalBioreactorParams_sample
  dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]
  set area := Real.pi / 4 * (1 : ℝ) ^ 2
  set vCult := area * (bp.aspectRatio * (1 : ℝ))
  have hAreaPos : 0 < area := by dsimp [area]; linarith [Real.pi_pos]
  have hAsp : bp.aspectRatio = 5 / 2 := rfl
  have hVCGe : (5 / 4 : ℝ) ≤ vCult := by
    have := Real.two_le_pi; dsimp [vCult, area]; rw [hAsp]; linarith
  have hVCLe : vCult ≤ 5 / 2 := by
    have := Real.pi_le_four; dsimp [vCult, area]; rw [hAsp]; linarith
  have hVCPos : 0 < vCult := by linarith
  have hDivArea : vCult / area = 5 / 2 := by
    dsimp [vCult]; rw [hAsp, mul_one, mul_div_cancel_left₀ _ hAreaPos.ne']
  have hR2Eq : vCult / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area)) =
      (5 / 2 : ℝ) / ((127 / 100 : ℝ) * (21 / 100 : ℝ) * 3600) := by
    rw [show vCult / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area)) =
      (vCult / area) / (bp.rhoO2 * (21 / 100 : ℝ) * 3600) by ring, hDivArea]; rfl
  have hR2Pos : 0 < vCult / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area)) := by
    rw [hR2Eq]; norm_num
  have hR2Le : vCult / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area)) ≤ 1 := by
    rw [hR2Eq]; norm_num
  have hR1Pos : 0 < 1000 * (1 / 1000 : ℝ) / vCult := div_pos (by norm_num) hVCPos
  have hR1Le : 1000 * (1 / 1000 : ℝ) / vCult ≤ 1 := by rw [div_le_one hVCPos]; linarith
  set cMass := 3600 * (1 / 500 : ℝ) * (1000 * (1 / 1000 : ℝ) / vCult) ^ (7 / 10 : ℝ) *
    (vCult / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area))) ^ (1 / 5 : ℝ) *
    (1 - bp.phi) * bp.cO2Equil
  have hCPos : 0 < cMass := by
    have h1 := hbp.one_sub_phi_pos; have h2 := hbp.cO2Equil_pos; dsimp [cMass]; positivity
  have hCLe : cMass ≤ 1 := by
    dsimp [cMass]
    have hp1 := Real.rpow_le_one hR1Pos.le hR1Le (by norm_num : (0 : ℝ) ≤ 7 / 10)
    have hp2 := Real.rpow_le_one hR2Pos.le hR2Le (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hp2nn := Real.rpow_nonneg hR2Pos.le (1 / 5 : ℝ)
    have hPre : 3600 * (1 / 500 : ℝ) * (1 - bp.phi) * bp.cO2Equil ≤ 1 := by
      change 3600 * (1 / 500 : ℝ) * (1 - (3 / 10 : ℝ)) * (17 / 2500 : ℝ) ≤ 1; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hp1 hp2nn, mul_pos hbp.one_sub_phi_pos hbp.cO2Equil_pos]
  have hOurPos : 0 < cMass ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hCPos _
  have hOurLe : cMass ^ (5 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hCPos.le hCLe (by norm_num)
  set uS := cMass ^ (5 / 4 : ℝ) * vCult / bp.rhoO2 / (21 / 100 : ℝ) / (3600 * area)
  have huSPos : 0 < uS := by
    dsimp [uS]
    exact div_pos (div_pos (div_pos (mul_pos hOurPos hVCPos) hbp.rhoO2_pos) (by norm_num))
      (mul_pos (by norm_num) hAreaPos)
  have huSLe : uS ≤ 1 := by
    have hEq : uS = cMass ^ (5 / 4 : ℝ) *
        (vCult / (bp.rhoO2 * (21 / 100 : ℝ) * (3600 * area))) := by dsimp [uS]; ring
    rw [hEq]; exact (mul_le_mul_of_nonneg_right hOurLe hR2Pos.le).trans (by linarith)
  have hR3Pos : 0 < 1000 * (1 / 1000 : ℝ) / (vCult * bp.rhoCulture) :=
    div_pos (by norm_num) (mul_pos hVCPos hbp.rhoCulture_pos)
  have hR3Le : 1000 * (1 / 1000 : ℝ) / (vCult * bp.rhoCulture) ≤ 1 / 256 := by
    have hRC : bp.rhoCulture = 1000 := rfl
    rw [hRC, div_le_iff₀ (mul_pos hVCPos (by norm_num))]; linarith
  have hPow3 : (1000 * (1 / 1000 : ℝ) / (vCult * bp.rhoCulture)) ^ (29 / 100 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow hR3Pos.le hR3Le (by norm_num : (0 : ℝ) ≤ 29 / 100)
    have h2 : (1 / 256 : ℝ) ^ (29 / 100 : ℝ) ≤ (1 / 256 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 256 : ℝ) ^ (1 / 4 : ℝ) = 1 / 4 := by
      rw [show (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hEpsLe : (28 / 25 : ℝ) * (1000 * (1 / 1000 : ℝ) / (vCult * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
      uS ^ (3 / 5 : ℝ) ≤ 7 / 25 := by
    have huPow : uS ^ (3 / 5 : ℝ) ≤ 1 := Real.rpow_le_one huSPos.le huSLe (by norm_num)
    calc _ ≤ (28 / 25 : ℝ) * (1 / 4 : ℝ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPow3 (by norm_num)) huPow
            (Real.rpow_nonneg huSPos.le _) (by norm_num)
      _ = 7 / 25 := by norm_num
  refine ⟨hOurPos, hOurLe, by positivity, hEpsLe, hVCGe, hVCLe⟩

private lemma mkSample_equations {diam pAg cap : ℝ} (hDiam : 0 < diam)
    (hEpsLt : (mkSampleBioreactorVars diam pAg).epsGas < 1)
    (hKLaBal : (1000 * pAg / (mkSampleBioreactorVars diam pAg).vCulture) ^ (7 / 10 : ℝ) *
        (mkSampleBioreactorVars diam pAg).superficialVel ^ (1 / 5 : ℝ) =
      (1000 * (1 / 1000 : ℝ) / samplePhysicalBioreactorVars.vCulture) ^ (7 / 10 : ℝ) *
        samplePhysicalBioreactorVars.superficialVel ^ (1 / 5 : ℝ))
    (hFlowCap : (mkSampleBioreactorVars diam pAg).vFlowOut =
      cap / (sampleBioreactorParams.tAnnual * (mkSampleBioreactorVars diam pAg).cP)) :
    let bp := { sampleBioreactorParams with annualProdCapacity := cap }
    IsCapexEquations bp (mkSampleBioreactorVars diam pAg) ∧
      IsReactorSizingEquations sampleNetwork bp (mkSampleBioreactorVars diam pAg) ∧
      IsPHControlEquations sampleNetwork sampleStrainParams bp (mkSampleBioreactorVars diam pAg) ∧
      IsAerationEquations sampleNetwork bp (mkSampleBioreactorVars diam pAg) ∧
      IsCoolingEquations bp (mkSampleBioreactorVars diam pAg) := by
  have hbp := isPhysicalBioreactorParams_sample
  have hAreaPos : 0 < (mkSampleBioreactorVars diam pAg).crossArea := by
    dsimp [mkSampleBioreactorVars]; positivity
  have hVCPos : 0 < (mkSampleBioreactorVars diam pAg).vCulture := by
    dsimp [mkSampleBioreactorVars]
    exact mul_pos (mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos hDiam))
      (mul_pos hbp.aspectRatio_pos hDiam)
  have hOneSubEps : 0 < 1 - (mkSampleBioreactorVars diam pAg).epsGas := sub_pos.mpr hEpsLt
  have hOtrOur : (mkSampleBioreactorVars diam pAg).otr = (mkSampleBioreactorVars diam pAg).our := by
    have hkLaEq : (mkSampleBioreactorVars diam pAg).kLa =
        (1 / 500 : ℝ) * ((1000 * pAg / (mkSampleBioreactorVars diam pAg).vCulture) ^ (7 / 10 : ℝ) *
          (mkSampleBioreactorVars diam pAg).superficialVel ^ (1 / 5 : ℝ)) := by
      dsimp [mkSampleBioreactorVars]; ring
    rw [show (mkSampleBioreactorVars diam pAg).otr =
      3600 * (mkSampleBioreactorVars diam pAg).kLa * (1 - sampleBioreactorParams.phi) *
        sampleBioreactorParams.cO2Equil from rfl, hkLaEq, hKLaBal]
    dsimp [mkSampleBioreactorVars, samplePhysicalBioreactorVars]
    set area₁ := Real.pi / 4 * (1 : ℝ) ^ 2
    set vCult₁ := area₁ * (sampleBioreactorParams.aspectRatio * (1 : ℝ))
    set r₂ := vCult₁ / (sampleBioreactorParams.rhoO2 * (21 / 100 : ℝ) * (3600 * area₁))
    set cMass := 3600 * (1 / 500 : ℝ) * (1000 * (1 / 1000 : ℝ) / vCult₁) ^ (7 / 10 : ℝ) *
      r₂ ^ (1 / 5 : ℝ) * (1 - sampleBioreactorParams.phi) * sampleBioreactorParams.cO2Equil
    have hA1Pos : 0 < area₁ := by dsimp [area₁]; linarith [Real.pi_pos]
    have hVC1Pos : 0 < vCult₁ := mul_pos hA1Pos (mul_pos hbp.aspectRatio_pos zero_lt_one)
    have hR2Pos : 0 < r₂ := div_pos hVC1Pos (mul_pos (mul_pos hbp.rhoO2_pos (by norm_num))
      (mul_pos (by norm_num) hA1Pos))
    have hCPos : 0 < cMass := by
      have h1 := hbp.one_sub_phi_pos; have h2 := hbp.cO2Equil_pos; dsimp [cMass]; positivity
    have hOurPos : 0 < cMass ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hCPos _
    have huSEq : cMass ^ (5 / 4 : ℝ) * vCult₁ / sampleBioreactorParams.rhoO2 /
        (21 / 100 : ℝ) / (3600 * area₁) = cMass ^ (5 / 4 : ℝ) * r₂ := by dsimp [r₂]; ring
    rw [huSEq, Real.mul_rpow hOurPos.le hR2Pos.le]
    have hMul : 3600 * ((1 / 500 : ℝ) * ((1000 * (1 / 1000 : ℝ) / vCult₁) ^ (7 / 10 : ℝ) *
        ((cMass ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ) * r₂ ^ (1 / 5 : ℝ)))) *
        (1 - sampleBioreactorParams.phi) * sampleBioreactorParams.cO2Equil =
        cMass * (cMass ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ) := by dsimp [cMass]; ring
    rw [hMul, ← Real.rpow_mul hCPos.le, show (5 / 4 : ℝ) * (1 / 5 : ℝ) = 1 / 4 by norm_num]
    nth_rw 1 [← Real.rpow_one cMass]; rw [← Real.rpow_add hCPos]; norm_num
  have hOurEq : (mkSampleBioreactorVars diam pAg).our =
      (mkSampleBioreactorVars diam pAg).flux sampleNetwork.oxygenIdx *
        sampleBioreactorParams.molarMassO2 * (mkSampleBioreactorVars diam pAg).cBio / 1000 := by
    have hO2Idx : sampleNetwork.oxygenIdx = 0 := rfl
    have hM := hbp.molarMassO2_pos.ne'
    dsimp [mkSampleBioreactorVars]; rw [hO2Idx]; field_simp [hM]
  have hEpsVol : (mkSampleBioreactorVars diam pAg).epsGas =
      (mkSampleBioreactorVars diam pAg).vGas /
        ((mkSampleBioreactorVars diam pAg).vGas + (mkSampleBioreactorVars diam pAg).vCulture) := by
    set vC := (mkSampleBioreactorVars diam pAg).vCulture
    set eps := (mkSampleBioreactorVars diam pAg).epsGas
    have h1 : 0 < 1 - eps := hOneSubEps
    have hvC : 0 < vC := hVCPos
    have hVGasEq : (mkSampleBioreactorVars diam pAg).vGas = vC * eps / (1 - eps) := rfl
    rw [hVGasEq]
    field_simp [h1.ne', hvC.ne']; ring
  have hSize : IsReactorSizingEquations sampleNetwork
      { sampleBioreactorParams with annualProdCapacity := cap }
      (mkSampleBioreactorVars diam pAg) := by
    refine ⟨rfl, ?_, hFlowCap, rfl, rfl, ?_⟩
    · have hBioIdx : sampleNetwork.bioIdx = 1 := rfl
      dsimp [mkSampleBioreactorVars]
      rw [hBioIdx]
      norm_num
    · dsimp [mkSampleBioreactorVars] at hAreaPos ⊢; field_simp [hAreaPos.ne']
  have hPH : IsPHControlEquations sampleNetwork sampleStrainParams
      { sampleBioreactorParams with annualProdCapacity := cap }
      (mkSampleBioreactorVars diam pAg) := by
    refine ⟨?_, ?_, by dsimp [mkSampleBioreactorVars]; ring, ?_,
      by dsimp [mkSampleBioreactorVars]; change (9 / 2 : ℝ) ≤ 7; norm_num,
      by dsimp [mkSampleBioreactorVars]; change (7 : ℝ) ≤ 15 / 2; norm_num⟩
    · rw [pHDefEq_iff_rpow]; dsimp [mkSampleBioreactorVars]
      norm_num [show (-7 : ℝ) = -(7 : ℤ) by norm_num, Real.rpow_intCast]
    · rw [coherentCHPlusBalance_apply, strongIonBalance_of_empty sampleNetwork _ _ _ rfl rfl]
      dsimp [mkSampleBioreactorVars]; ring
    · rw [cpmFactor_apply, cpmDenom_apply]; dsimp [mkSampleBioreactorVars]
      change (1 : ℝ) = ((7 - 4) * (7 - 9)) / ((7 - 4) * (7 - 9) - (7 - 7) ^ 2); norm_num
  have hCool : IsCoolingEquations { sampleBioreactorParams with annualProdCapacity := cap }
      (mkSampleBioreactorVars diam pAg) := by
    have hCp := hbp.cPHeat_pos.ne'
    have hdT := hbp.tCoolingOut_sub_tCoolingIn_pos.ne'
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    dsimp [mkSampleBioreactorVars]; field_simp [hCp, hdT]
  exact ⟨⟨rfl, rfl⟩, hSize, hPH,
    ⟨hOtrOur, hOurEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hEpsVol, rfl⟩, hCool⟩

/-- `samplePhysicalBioreactorVars` simultaneously satisfies all five `SimulKnockReactor`
subsystem equation predicates on `sampleNetwork`, `sampleStrainParams`, and
`sampleBioreactorParams` with strictly positive heat generation, cooling flow, culture volume,
and reactor volume/count bounds. -/
theorem samplePhysicalBioreactorVars_spec :
    IsCapexEquations sampleBioreactorParams samplePhysicalBioreactorVars ∧
      IsReactorSizingEquations sampleNetwork sampleBioreactorParams samplePhysicalBioreactorVars ∧
      IsPHControlEquations sampleNetwork sampleStrainParams sampleBioreactorParams
        samplePhysicalBioreactorVars ∧
      IsAerationEquations sampleNetwork sampleBioreactorParams samplePhysicalBioreactorVars ∧
      IsCoolingEquations sampleBioreactorParams samplePhysicalBioreactorVars ∧
      0 < samplePhysicalBioreactorVars.vCulture ∧ 0 < samplePhysicalBioreactorVars.qTotal ∧
      0 < samplePhysicalBioreactorVars.mDotCooling ∧ 0 ≤ samplePhysicalBioreactorVars.pCooling ∧
      1 ≤ samplePhysicalBioreactorVars.numReactors ∧
      samplePhysicalBioreactorVars.numReactors ≤ sampleBioreactorParams.nRUpper ∧
      samplePhysicalBioreactorVars.vReactor ≤ sampleBioreactorParams.vRUpper := by
  have hbp := isPhysicalBioreactorParams_sample
  obtain ⟨hOurPos, _, hEpsNn, hEpsLe, hVCGe, hVCLe⟩ := sample_base_bounds
  have hVCPos : 0 < samplePhysicalBioreactorVars.vCulture := by linarith
  have hEpsLt : samplePhysicalBioreactorVars.epsGas < 1 := by linarith
  have hFlowCap : samplePhysicalBioreactorVars.vFlowOut =
      (1000 : ℝ) / (sampleBioreactorParams.tAnnual * samplePhysicalBioreactorVars.cP) := by
    have htA := hbp.tAnnual_pos.ne'
    have hCapEq : sampleBioreactorParams.annualProdCapacity = 1000 := rfl
    have hFlowNe : samplePhysicalBioreactorVars.vFlowOut ≠ 0 := by
      rw [show samplePhysicalBioreactorVars.vFlowOut = samplePhysicalBioreactorVars.vCulture *
        (1 / 2) from rfl]
      positivity
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars] at hFlowNe ⊢
    rw [hCapEq]
    field_simp [htA, hFlowNe]
  have hEqs := mkSample_equations zero_lt_one hEpsLt rfl hFlowCap
  have hBpEq : ({ sampleBioreactorParams with annualProdCapacity := 1000 } : BioreactorParams) =
      sampleBioreactorParams := rfl
  have hVarsEq : mkSampleBioreactorVars 1 (1 / 1000) = samplePhysicalBioreactorVars := rfl
  rw [hBpEq, hVarsEq] at hEqs
  obtain ⟨hCap, hSize, hPH, hAer, hCool⟩ := hEqs
  have hOneSub : 0 < 1 - samplePhysicalBioreactorVars.epsGas := sub_pos.mpr hEpsLt
  have hvReactLe : samplePhysicalBioreactorVars.vReactor ≤ sampleBioreactorParams.vRUpper := by
    have hBeta : sampleBioreactorParams.beta = 6 / 5 := rfl
    have hVGas : samplePhysicalBioreactorVars.vGas =
        samplePhysicalBioreactorVars.vCulture * samplePhysicalBioreactorVars.epsGas /
          (1 - samplePhysicalBioreactorVars.epsGas) := rfl
    rw [hSize.vReactor_eq, hVGas, hBeta]
    have hGasLe : samplePhysicalBioreactorVars.vCulture * samplePhysicalBioreactorVars.epsGas /
        (1 - samplePhysicalBioreactorVars.epsGas) ≤ (7 / 18 : ℝ) *
          samplePhysicalBioreactorVars.vCulture := by
      rw [div_le_iff₀ hOneSub]
      nlinarith [mul_le_mul_of_nonneg_left hEpsLe hVCPos.le]
    change (6 / 5 : ℝ) * (samplePhysicalBioreactorVars.vCulture +
      samplePhysicalBioreactorVars.vCulture * samplePhysicalBioreactorVars.epsGas /
        (1 - samplePhysicalBioreactorVars.epsGas)) ≤ 10
    linarith
  have hpAgNn : 0 ≤ samplePhysicalBioreactorVars.pAgitation := by
    change (0 : ℝ) ≤ 1 / 1000; norm_num
  have hDiamPos : 0 < samplePhysicalBioreactorVars.diameter := by
    change (0 : ℝ) < 1; norm_num
  have hVGasNn : 0 ≤ samplePhysicalBioreactorVars.vGas := by
    rw [show samplePhysicalBioreactorVars.vGas = samplePhysicalBioreactorVars.vCulture *
      samplePhysicalBioreactorVars.epsGas / (1 - samplePhysicalBioreactorVars.epsGas) from rfl]
    exact div_nonneg (mul_nonneg hVCPos.le hEpsNn) hOneSub.le
  exact ⟨hCap, hSize, hPH, hAer, hCool, hVCPos,
    qTotal_pos_of_isCoolingEquations hCool hbp hpAgNn hOurPos hVCPos,
    mDotCooling_pos_of_isCoolingEquations hCool hbp hpAgNn hOurPos hVCPos,
    pCooling_nonneg_of_isReactorSizingEquations hSize hCool hbp hDiamPos hVGasNn hpAgNn hOurPos
      hVCPos,
    by decide, by change 1 ≤ 10; decide, hvReactLe⟩

/-- `samplePhysicalBioreactorVars` has strictly positive agitation power, oxygen uptake rate,
air volumetric flow rate, and reactor cross-sectional area. -/
theorem samplePhysicalBioreactorVars_positive_flows :
    0 < samplePhysicalBioreactorVars.pAgitation ∧ 0 < samplePhysicalBioreactorVars.our ∧
      0 < samplePhysicalBioreactorVars.vFlowAir ∧ 0 < samplePhysicalBioreactorVars.crossArea := by
  obtain ⟨hOurPos, _, _, _, _, _⟩ := sample_base_bounds
  obtain ⟨_, _, _, hAer, _, hVCPos, _, _, _, _, _, _⟩ := samplePhysicalBioreactorVars_spec
  have hRho := isPhysicalBioreactorParams_sample.rhoO2_pos
  refine ⟨?_, hOurPos, ?_, ?_⟩
  · dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; norm_num
  · rw [hAer.vFlowAir_eq, hAer.vFlowO2_eq]; positivity
  · dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; positivity

/-- Constructive joint non-vacuity witness: there exists a physical operating point
`vars : BioreactorVars (Fin 3) (Fin 2)` on `sampleNetwork`, `sampleStrainParams`, and
`sampleBioreactorParams` simultaneously satisfying `IsCapexEquations`,
`IsReactorSizingEquations`, `IsPHControlEquations`, `IsAerationEquations`, and
`IsCoolingEquations` with positive heat generation, cooling flow, culture volume, and
volume/reactor bounds. -/
theorem exists_joint_physical_bioreactor_solution :
    ∃ vars : BioreactorVars (Fin 3) (Fin 2),
      IsCapexEquations sampleBioreactorParams vars ∧
        IsReactorSizingEquations sampleNetwork sampleBioreactorParams vars ∧
        IsPHControlEquations sampleNetwork sampleStrainParams sampleBioreactorParams vars ∧
        IsAerationEquations sampleNetwork sampleBioreactorParams vars ∧
        IsCoolingEquations sampleBioreactorParams vars ∧
        0 < vars.vCulture ∧ 0 < vars.qTotal ∧ 0 < vars.mDotCooling ∧
        0 ≤ vars.pCooling ∧ 1 ≤ vars.numReactors ∧
        vars.numReactors ≤ sampleBioreactorParams.nRUpper ∧
        vars.vReactor ≤ sampleBioreactorParams.vRUpper :=
  ⟨samplePhysicalBioreactorVars, samplePhysicalBioreactorVars_spec⟩

/-- Concrete coupled economies-of-scale witness on `sampleBioreactorParams` at
`cap₁ = 1000 < cap₂ = 2000` (`vRRef ≤ vReactor ≤ vRUpper`): both single-reactor operating points
satisfy all five subsystem equation sets on `sampleNetwork` and `sampleStrainParams` together with
all comparability, positivity, domain, and gas-holdup coupling hypotheses of
`specificReactorCapex_strictAnti_capacity_coupled`, gas holdup strictly increases
(`vars₁.epsGas < vars₂.epsGas`), and specific reactor CAPEX strictly decreases. -/
theorem exists_specificReactorCapex_strictAnti_witness :
    ∃ vars₁ vars₂ : BioreactorVars (Fin 3) (Fin 2),
      let bp₁ := { sampleBioreactorParams with annualProdCapacity := 1000 }
      let bp₂ := { sampleBioreactorParams with annualProdCapacity := 2000 }
      IsCapexEquations bp₁ vars₁ ∧
        IsReactorSizingEquations sampleNetwork bp₁ vars₁ ∧
        IsPHControlEquations sampleNetwork sampleStrainParams bp₁ vars₁ ∧
        IsAerationEquations sampleNetwork bp₁ vars₁ ∧
        IsCoolingEquations bp₁ vars₁ ∧
        IsCapexEquations bp₂ vars₂ ∧
        IsReactorSizingEquations sampleNetwork bp₂ vars₂ ∧
        IsPHControlEquations sampleNetwork sampleStrainParams bp₂ vars₂ ∧
        IsAerationEquations sampleNetwork bp₂ vars₂ ∧
        IsCoolingEquations bp₂ vars₂ ∧
        vars₁.numReactors = 1 ∧ vars₂.numReactors = 1 ∧
        sampleBioreactorParams.vRRef ≤ vars₁.vReactor ∧
        vars₁.vReactor ≤ sampleBioreactorParams.vRUpper ∧
        sampleBioreactorParams.vRRef ≤ vars₂.vReactor ∧
        vars₂.vReactor ≤ sampleBioreactorParams.vRUpper ∧
        vars₁.cP = vars₂.cP ∧
        vars₁.flux sampleNetwork.bioIdx = vars₂.flux sampleNetwork.bioIdx ∧
        0 < vars₁.vCulture ∧ 0 < vars₂.vCulture ∧
        0 < vars₁.cP ∧ 0 < vars₁.flux sampleNetwork.bioIdx ∧
        vars₁.flux sampleNetwork.bioIdx < vars₁.vBioMax ∧
        vars₂.flux sampleNetwork.bioIdx < vars₂.vBioMax ∧
        0 ≤ vars₁.vGas ∧ 0 ≤ vars₂.vGas ∧
        vars₁.epsGas < 1 ∧ vars₂.epsGas < 1 ∧
        (1 - vars₁.epsGas) / (1 - vars₂.epsGas) < (2000 / 1000 : ℝ) ^ (2 / 3 : ℝ) ∧
        vars₁.epsGas < vars₂.epsGas ∧
        specificReactorCapex bp₂ vars₂ < specificReactorCapex bp₁ vars₁ := by
  have hbp := isPhysicalBioreactorParams_sample
  have hbp₂ : IsPhysicalBioreactorParams
      { sampleBioreactorParams with annualProdCapacity := 2000 } := by
    rw [isPhysicalBioreactorParams_iff, sampleBioreactorParams_def]; norm_num
  obtain ⟨hCap₁, hSize₁, hPH₁, hAer₁, hCool₁, _, _, _, _, _, _, hvReact₁Le⟩ :=
    samplePhysicalBioreactorVars_spec
  obtain ⟨hOurPos, _, hEps₁Nn, hEps₁Le, hVC₁Ge, hVC₁Le⟩ := sample_base_bounds
  have hVC₁Pos : 0 < samplePhysicalBioreactorVars.vCulture := by linarith
  have hEps₁Lt : samplePhysicalBioreactorVars.epsGas < 1 := by linarith
  let diam₂ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let pAg₂ : ℝ := (2 : ℝ) * (2 : ℝ) ^ (-(2 / 21 : ℝ)) * (1 / 1000 : ℝ)
  let vars₂ := mkSampleBioreactorVars diam₂ pAg₂
  have hDiam₂Pos : 0 < diam₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hpAg₂Pos : 0 < pAg₂ := by dsimp [pAg₂]; positivity
  have hDiam₂Cube : diam₂ ^ 3 = 2 := by
    dsimp [diam₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hVC₂Eq : vars₂.vCulture = 2 * samplePhysicalBioreactorVars.vCulture := by
    dsimp [vars₂, samplePhysicalBioreactorVars, mkSampleBioreactorVars]
    calc Real.pi / 4 * diam₂ ^ 2 * (sampleBioreactorParams.aspectRatio * diam₂)
        = (Real.pi / 4 * sampleBioreactorParams.aspectRatio) * diam₂ ^ 3 := by ring
      _ = 2 * (Real.pi / 4 * (1 : ℝ) ^ 2 * (sampleBioreactorParams.aspectRatio * (1 : ℝ))) := by
          rw [hDiam₂Cube]; ring
  have hArea₂Eq : vars₂.crossArea =
      (2 : ℝ) ^ (2 / 3 : ℝ) * samplePhysicalBioreactorVars.crossArea := by
    dsimp [vars₂, samplePhysicalBioreactorVars, mkSampleBioreactorVars, diam₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num; ring
  have huS₂Eq : vars₂.superficialVel =
      (2 : ℝ) ^ (1 / 3 : ℝ) * samplePhysicalBioreactorVars.superficialVel := by
    have hA1Ne : samplePhysicalBioreactorVars.crossArea ≠ 0 := by
      dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; positivity
    have h2PowNe : ((2 : ℝ) ^ (2 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hV2 : vars₂.vFlowAir = 2 * samplePhysicalBioreactorVars.vFlowAir := by
      dsimp [vars₂, samplePhysicalBioreactorVars, mkSampleBioreactorVars] at hVC₂Eq ⊢
      rw [hVC₂Eq]; ring
    rw [show vars₂.superficialVel = vars₂.vFlowAir / (3600 * vars₂.crossArea) from rfl, hV2,
      hArea₂Eq, show samplePhysicalBioreactorVars.superficialVel =
        samplePhysicalBioreactorVars.vFlowAir /
          (3600 * samplePhysicalBioreactorVars.crossArea) from rfl]
    have hPowSub : (2 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_sub (by norm_num)]; norm_num
    rw [← hPowSub]; field_simp [hA1Ne, h2PowNe]
  have hKLaBal : (1000 * pAg₂ / vars₂.vCulture) ^ (7 / 10 : ℝ) *
      vars₂.superficialVel ^ (1 / 5 : ℝ) =
      (1000 * (1 / 1000 : ℝ) / samplePhysicalBioreactorVars.vCulture) ^ (7 / 10 : ℝ) *
        samplePhysicalBioreactorVars.superficialVel ^ (1 / 5 : ℝ) := by
    have hPv : 1000 * pAg₂ / vars₂.vCulture = (2 : ℝ) ^ (-(2 / 21 : ℝ)) *
        (1000 * (1 / 1000 : ℝ) / samplePhysicalBioreactorVars.vCulture) := by
      rw [hVC₂Eq]; dsimp [pAg₂]; ring
    have hu1Nn : 0 ≤ samplePhysicalBioreactorVars.superficialVel := by
      have _ := hbp.rhoO2_pos; have _ := hbp.one_sub_phi_pos; have _ := hbp.cO2Equil_pos
      have _ := hbp.aspectRatio_pos
      dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; positivity
    have hpv1Nn : 0 ≤ 1000 * (1 / 1000 : ℝ) / samplePhysicalBioreactorVars.vCulture := by
      positivity
    rw [hPv, huS₂Eq, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hpv1Nn,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hu1Nn,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    have hProd : (2 : ℝ) ^ (-(2 / 21 : ℝ) * (7 / 10 : ℝ)) *
        (2 : ℝ) ^ ((1 / 3 : ℝ) * (1 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc _ = ((2 : ℝ) ^ (-(2 / 21 : ℝ) * (7 / 10 : ℝ)) *
            (2 : ℝ) ^ ((1 / 3 : ℝ) * (1 / 5 : ℝ))) *
          ((1000 * (1 / 1000 : ℝ) / samplePhysicalBioreactorVars.vCulture) ^ (7 / 10 : ℝ) *
            samplePhysicalBioreactorVars.superficialVel ^ (1 / 5 : ℝ)) := by ring
      _ = _ := by rw [hProd, one_mul]
  have hEps₂Eq : vars₂.epsGas =
      (2 : ℝ) ^ (181 / 1050 : ℝ) * samplePhysicalBioreactorVars.epsGas := by
    have hPv : 1000 * pAg₂ / (vars₂.vCulture * sampleBioreactorParams.rhoCulture) =
        (2 : ℝ) ^ (-(2 / 21 : ℝ)) *
          (1000 * (1 / 1000 : ℝ) /
            (samplePhysicalBioreactorVars.vCulture * sampleBioreactorParams.rhoCulture)) := by
      rw [hVC₂Eq]; dsimp [pAg₂]; ring
    have hu1Nn : 0 ≤ samplePhysicalBioreactorVars.superficialVel := by
      have _ := hbp.rhoO2_pos; have _ := hbp.one_sub_phi_pos; have _ := hbp.cO2Equil_pos
      have _ := hbp.aspectRatio_pos
      dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; positivity
    have hpv1Nn : 0 ≤ 1000 * (1 / 1000 : ℝ) /
        (samplePhysicalBioreactorVars.vCulture * sampleBioreactorParams.rhoCulture) := by
      have _ := hbp.rhoCulture_pos
      positivity
    change (28 / 25 : ℝ) *
      (1000 * pAg₂ / (vars₂.vCulture * sampleBioreactorParams.rhoCulture)) ^ (29 / 100 : ℝ) *
      vars₂.superficialVel ^ (3 / 5 : ℝ) =
      (2 : ℝ) ^ (181 / 1050 : ℝ) *
        ((28 / 25 : ℝ) *
          (1000 * (1 / 1000 : ℝ) /
            (samplePhysicalBioreactorVars.vCulture * sampleBioreactorParams.rhoCulture)) ^
              (29 / 100 : ℝ) *
          samplePhysicalBioreactorVars.superficialVel ^ (3 / 5 : ℝ))
    rw [hPv, huS₂Eq, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hpv1Nn,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hu1Nn,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    have hExp : (2 : ℝ) ^ (-(2 / 21 : ℝ) * (29 / 100 : ℝ)) *
        (2 : ℝ) ^ ((1 / 3 : ℝ) * (3 / 5 : ℝ)) = (2 : ℝ) ^ (181 / 1050 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc _ = ((2 : ℝ) ^ (-(2 / 21 : ℝ) * (29 / 100 : ℝ)) *
            (2 : ℝ) ^ ((1 / 3 : ℝ) * (3 / 5 : ℝ))) *
          ((28 / 25 : ℝ) *
            (1000 * (1 / 1000 : ℝ) /
              (samplePhysicalBioreactorVars.vCulture * sampleBioreactorParams.rhoCulture)) ^
                (29 / 100 : ℝ) *
            samplePhysicalBioreactorVars.superficialVel ^ (3 / 5 : ℝ)) := by ring
      _ = _ := by rw [hExp]
  have hPow2Bound : (2 : ℝ) ^ (181 / 1050 : ℝ) ≤ 5 / 4 := by
    have h1 : (2 : ℝ) ^ (181 / 1050 : ℝ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 5 / 4 := by
      by_contra hNot; push Not at hNot
      have : (5 / 4 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hNot.le 5
      rw [h2] at this; norm_num at this
    linarith
  have hEps₂Le : vars₂.epsGas ≤ 7 / 20 := by
    rw [hEps₂Eq]; nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (181 / 1050 : ℝ)]
  have hEps₂Lt : vars₂.epsGas < 1 := by linarith
  have hFlowCap₂ : vars₂.vFlowOut =
      (2000 : ℝ) / (sampleBioreactorParams.tAnnual * vars₂.cP) := by
    have htA := hbp.tAnnual_pos.ne'
    have hCapEq : sampleBioreactorParams.annualProdCapacity = 1000 := rfl
    have hFlow1Ne : samplePhysicalBioreactorVars.vFlowOut ≠ 0 := by
      rw [show samplePhysicalBioreactorVars.vFlowOut = samplePhysicalBioreactorVars.vCulture *
        (1 / 2) from rfl]
      positivity
    have hV2 : vars₂.vFlowOut = 2 * samplePhysicalBioreactorVars.vFlowOut := by
      dsimp [vars₂, samplePhysicalBioreactorVars, mkSampleBioreactorVars] at hVC₂Eq ⊢
      rw [hVC₂Eq]; ring
    rw [hV2]; dsimp [vars₂, samplePhysicalBioreactorVars, mkSampleBioreactorVars] at hFlow1Ne ⊢
    rw [hCapEq]
    field_simp [htA, hFlow1Ne]; ring
  obtain ⟨hCap₂, hSize₂, hPH₂, hAer₂, hCool₂⟩ :=
    mkSample_equations hDiam₂Pos hEps₂Lt hKLaBal hFlowCap₂
  have hBp₁Eq : ({ sampleBioreactorParams with annualProdCapacity := 1000 } : BioreactorParams) =
      sampleBioreactorParams := rfl
  have hRef₁ : sampleBioreactorParams.vRRef ≤ samplePhysicalBioreactorVars.vReactor := by
    have hVGasNn : 0 ≤ samplePhysicalBioreactorVars.vGas :=
      div_nonneg (mul_nonneg hVC₁Pos.le hEps₁Nn) (sub_pos.mpr hEps₁Lt).le
    rw [hSize₁.vReactor_eq]
    change (1 / 2 : ℝ) ≤ (6 / 5 : ℝ) *
      (samplePhysicalBioreactorVars.vCulture + samplePhysicalBioreactorVars.vGas)
    linarith
  have hEps₂Nn : 0 ≤ vars₂.epsGas := by
    rw [hEps₂Eq]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hEps₁Nn
  have hVGas₂Eq : vars₂.vGas = vars₂.vCulture * vars₂.epsGas / (1 - vars₂.epsGas) := by
    dsimp [vars₂, mkSampleBioreactorVars]
  have hVGas₂Nn : 0 ≤ vars₂.vGas := by
    have hVC₂Nn : 0 ≤ vars₂.vCulture := by rw [hVC₂Eq]; linarith
    rw [hVGas₂Eq]
    exact div_nonneg (mul_nonneg hVC₂Nn hEps₂Nn) (sub_pos.mpr hEps₂Lt).le
  have hRef₂ : sampleBioreactorParams.vRRef ≤ vars₂.vReactor := by
    rw [hSize₂.vReactor_eq]
    change (1 / 2 : ℝ) ≤ (6 / 5 : ℝ) * (vars₂.vCulture + vars₂.vGas)
    linarith
  have hvReact₂Le : vars₂.vReactor ≤ sampleBioreactorParams.vRUpper := by
    have hOneSub₂ : 0 < 1 - vars₂.epsGas := sub_pos.mpr hEps₂Lt
    rw [hSize₂.vReactor_eq, hVGas₂Eq]
    have hGas₂Le : vars₂.vCulture * vars₂.epsGas / (1 - vars₂.epsGas) ≤
        (7 / 13 : ℝ) * vars₂.vCulture := by
      rw [div_le_iff₀ hOneSub₂]
      nlinarith [mul_le_mul_of_nonneg_left hEps₂Le (by linarith : 0 ≤ vars₂.vCulture)]
    change (6 / 5 : ℝ) * (vars₂.vCulture + vars₂.vCulture * vars₂.epsGas / (1 - vars₂.epsGas)) ≤ 10
    linarith
  have hbp₁ : IsPhysicalBioreactorParams { sampleBioreactorParams with annualProdCapacity :=
    1000 } :=
    hBp₁Eq.symm ▸ hbp
  have hCap₁' : IsCapexEquations { sampleBioreactorParams with annualProdCapacity := 1000 }
      samplePhysicalBioreactorVars := hBp₁Eq.symm ▸ hCap₁
  have hSize₁' : IsReactorSizingEquations sampleNetwork
      { sampleBioreactorParams with annualProdCapacity := 1000 } samplePhysicalBioreactorVars :=
    hBp₁Eq.symm ▸ hSize₁
  have hPH₁' : IsPHControlEquations sampleNetwork sampleStrainParams
      { sampleBioreactorParams with annualProdCapacity := 1000 } samplePhysicalBioreactorVars :=
    hBp₁Eq.symm ▸ hPH₁
  have hAer₁' : IsAerationEquations sampleNetwork
      { sampleBioreactorParams with annualProdCapacity := 1000 } samplePhysicalBioreactorVars :=
    hBp₁Eq.symm ▸ hAer₁
  have hCool₁' : IsCoolingEquations { sampleBioreactorParams with annualProdCapacity := 1000 }
      samplePhysicalBioreactorVars := hBp₁Eq.symm ▸ hCool₁
  have hcP₁Pos : 0 < samplePhysicalBioreactorVars.cP := by
    have _ := hbp.annualProdCapacity_pos
    have _ := hbp.tAnnual_pos
    have _ := hbp.aspectRatio_pos
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; positivity
  have hBio₁Pos : 0 < samplePhysicalBioreactorVars.flux sampleNetwork.bioIdx := by
    have hBioIdx : sampleNetwork.bioIdx = 1 := rfl
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]
    rw [hBioIdx]
    norm_num
  have hDiam₁Pos : 0 < samplePhysicalBioreactorVars.diameter := by
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; norm_num
  have hpAg₁Pos : 0 < samplePhysicalBioreactorVars.pAgitation := by
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]; norm_num
  have hNum₁ : samplePhysicalBioreactorVars.numReactors = 1 := by
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]
  have hNum₂ : vars₂.numReactors = 1 := by dsimp [vars₂, mkSampleBioreactorVars]
  have hFluxEq : samplePhysicalBioreactorVars.flux = vars₂.flux := by
    dsimp [samplePhysicalBioreactorVars, vars₂, mkSampleBioreactorVars]
  have hcBioEq : samplePhysicalBioreactorVars.cBio = vars₂.cBio := by
    dsimp [samplePhysicalBioreactorVars, vars₂, mkSampleBioreactorVars]
  have hcPEq : samplePhysicalBioreactorVars.cP = vars₂.cP := by
    dsimp [samplePhysicalBioreactorVars, vars₂, mkSampleBioreactorVars]
  have hEpsMono : samplePhysicalBioreactorVars.epsGas < vars₂.epsGas :=
    epsGas_strictMono_capacity_of_same_strain (bp := sampleBioreactorParams)
      (vars₁ := samplePhysicalBioreactorVars) (vars₂ := vars₂) (cap₁ := 1000) (cap₂ := 2000)
      hbp₁ hbp₂ (by norm_num) hSize₁' hAer₁' hSize₂ hAer₂ hNum₁ hNum₂
      hcP₁Pos hBio₁Pos hOurPos hDiam₁Pos hDiam₂Pos hpAg₁Pos hpAg₂Pos hFluxEq hcBioEq hcPEq
  have hCoupled : (1 - samplePhysicalBioreactorVars.epsGas) / (1 - vars₂.epsGas) <
      ((2000 : ℝ) / 1000) ^ (2 / 3 : ℝ) := by
    have hRatioLe : (1 - samplePhysicalBioreactorVars.epsGas) / (1 - vars₂.epsGas) ≤ 20 / 13 := by
      rw [div_le_iff₀ (sub_pos.mpr hEps₂Lt)]; linarith
    have hTwoPow : (20 / 13 : ℝ) < ((2000 : ℝ) / 1000) ^ (2 / 3 : ℝ) := by
      rw [show (2000 : ℝ) / 1000 = 2 by norm_num]
      by_contra hNot; push Not at hNot
      have hCube : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (20 / 13 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hNot 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hCube
      norm_num at hCube
    linarith
  have hVGas₁Eq : samplePhysicalBioreactorVars.vGas =
      samplePhysicalBioreactorVars.vCulture * samplePhysicalBioreactorVars.epsGas /
        (1 - samplePhysicalBioreactorVars.epsGas) := by
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]
  have hVGas₁Nn : 0 ≤ samplePhysicalBioreactorVars.vGas := by
    rw [hVGas₁Eq]
    exact div_nonneg (mul_nonneg hVC₁Pos.le hEps₁Nn) (sub_pos.mpr hEps₁Lt).le
  have hVC₂Pos : 0 < vars₂.vCulture := by rw [hVC₂Eq]; linarith
  have hBio₁LtMax :
      samplePhysicalBioreactorVars.flux sampleNetwork.bioIdx <
        samplePhysicalBioreactorVars.vBioMax := by
    have hBioIdx : sampleNetwork.bioIdx = 1 := rfl
    have hOpt : sampleStrainParams.vBioOpt = 73 / 100 := rfl
    dsimp [samplePhysicalBioreactorVars, mkSampleBioreactorVars]
    rw [hBioIdx, hOpt]
    norm_num
  have hBio₂LtMax : vars₂.flux sampleNetwork.bioIdx < vars₂.vBioMax := by
    have hBioIdx : sampleNetwork.bioIdx = 1 := rfl
    have hOpt : sampleStrainParams.vBioOpt = 73 / 100 := rfl
    dsimp [vars₂, mkSampleBioreactorVars]
    rw [hBioIdx, hOpt]
    norm_num
  have hCapexLt := specificReactorCapex_strictAnti_capacity_coupled (bp := sampleBioreactorParams)
    (vars₁ := samplePhysicalBioreactorVars) (vars₂ := vars₂) (cap₁ := 1000) (cap₂ := 2000)
    hbp₁ hbp₂ hCap₁' hSize₁' hAer₁' hCap₂ hSize₂ hAer₂ hNum₁ hNum₂
    hRef₁ hRef₂ hcP₁Pos hBio₁Pos hVGas₁Nn hVGas₂Nn
    hEps₁Lt hEps₂Lt hcPEq (congrFun hFluxEq sampleNetwork.bioIdx) hCoupled
  exact ⟨samplePhysicalBioreactorVars, vars₂, hCap₁', hSize₁', hPH₁', hAer₁', hCool₁', hCap₂,
    hSize₂, hPH₂, hAer₂, hCool₂, hNum₁, hNum₂, hRef₁, hvReact₁Le, hRef₂, hvReact₂Le, hcPEq,
    congrFun hFluxEq sampleNetwork.bioIdx, hVC₁Pos, hVC₂Pos, hcP₁Pos, hBio₁Pos, hBio₁LtMax,
    hBio₂LtMax, hVGas₁Nn, hVGas₂Nn, hEps₁Lt, hEps₂Lt, hCoupled, hEpsMono, hCapexLt⟩

end ErrataAndWitnesses

end Papers.arxiv_2507_10128
