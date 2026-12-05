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

public import Papers.arxiv_2507_10128.SequentialComparison
public import Papers.arxiv_2507_10128.SimulKnockReactorWitnesses

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Non-Vacuity and Unconditional Table 2 Witnesses for `SequentialComparison`

Constructive non-vacuity and Table 2 `(A)`–`(E)` outcome witnesses for the two-stage sequential
(`OptKnock` + `SimulKnockReactor`) versus simultaneous `SimulKnockReactor` comparison
(`main.tex`, Section 3.3, ll. 923–999).
All witnesses are proved unconditionally under standard Lean axioms using compactness-based
optimal existence (`SequentialOptimality` / `SequentialComparison`) and genuine `{0, 1}`
knockout incidence matrices.

## Main declarations

- `Papers.arxiv_2507_10128.exists_isSequentialSingleLevelFeasible`
- `Papers.arxiv_2507_10128.witnessNet_outcomeA_of_exists_optimal`
- `Papers.arxiv_2507_10128.exists_outcomeA_unconditional`
- `Papers.arxiv_2507_10128.exists_outcomeB_unconditional`
- `Papers.arxiv_2507_10128.exists_outcomeC_unconditional`
- `Papers.arxiv_2507_10128.exists_outcomeD_unconditional`
- `Papers.arxiv_2507_10128.exists_outcomeE_sampleNetwork`
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2507_10128

section SequentialWitnesses

/-! ### Shared `sampleNetwork`, compactness wrappers, and bioreactor witness helpers -/

private lemma sampleStoich_entry (i : Fin 2) (j : Fin 3) : sampleNetwork.stoich i j =
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma sampleKM_entry (j : Fin 3) (k : Fin 2) : sampleNetwork.knockoutMap j k =
    match j, k with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, 0 => 0 | 2, 1 => 1 := by
  fin_cases j <;> fin_cases k <;> rfl

private lemma sampleKM_mulVec (w : Fin 2 → ℝ) (j : Fin 3) :
    (sampleNetwork.knockoutMap *ᵥ w) j = match j with | 0 => w 0 | 1 => w 1 | 2 => w 1 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sampleKM_entry]

private lemma sampleStoich_eq_rows {v : Fin 3 → ℝ} (h : sampleNetwork.stoich *ᵥ v = 0) :
    v 0 - v 1 - v 2 = 0 ∧ v 1 - v 2 = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sampleStoich_entry,
    Pi.zero_apply] at h0 h1
  exact ⟨by linarith, by linarith⟩

private lemma sampleStoich_knockouts_eq_ones
    {net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2)} {bp : BioreactorParams}
    {vars : BioreactorVars (Fin 3) (Fin 2)}
    (h : IsSimulKnockReactorFeasible net sampleStrainParams bp vars)
    (hstoich : net.stoich = sampleNetwork.stoich)
    (hkm : net.knockoutMap = sampleNetwork.knockoutMap) (hbio : net.bioIdx = 1) :
    vars.knockouts = fun _ ↦ 1 := by
  have hf := h.isFBAPrimalOptimal.isFBAPrimalFeasible
  have h1up := hf.le_upper 1; have h0up := hf.le_upper 0
  have ⟨_, _⟩ := sampleStoich_eq_rows (hstoich ▸ hf.stoich_eq)
  have hBioPos : 0 < vars.flux 1 := hbio ▸ h.bio_pos
  have hy1 := (h.isBinaryVec 1).eq_one_of_ne_zero fun hz ↦ by
    rw [upperFluxBound_apply, hkm, sampleKM_mulVec, hz, mul_zero] at h1up; linarith
  have hy0 := (h.isBinaryVec 0).eq_one_of_ne_zero fun hz ↦ by
    rw [upperFluxBound_apply, hkm, sampleKM_mulVec, hz, mul_zero] at h0up; linarith
  funext k; fin_cases k <;> [exact hy0; exact hy1]

private lemma sample_optKnockOptimal {vUp1 vWT : ℝ} (hvUpPos : 0 ≤ vUp1)
    (hvUpLe : vUp1 ≤ 5) (hWT : 1 / 10 * vWT ≤ vUp1) :
    IsOptKnockOptimal
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => vUp1 | 2 => 10, vBioWT := vWT }
      sampleStrainParams (fun _ ↦ 1)
      (fun j ↦ match j with | 0 => 2 * vUp1 | 1 => vUp1 | 2 => vUp1) := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { sampleNetwork with
      vUpper := fun j ↦ match j with | 0 => 10 | 1 => vUp1 | 2 => 10, vBioWT := vWT }
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 2 * vUp1 | 1 => vUp1 | 2 => vUp1
  have hvFeas : IsFBAPrimalFeasible net sampleStrainParams (fun _ ↦ 1) v := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ by fin_cases i <;>
        (simp only [net, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sampleStoich_entry,
          Pi.zero_apply, v]; ring),
      by simpa [net, show sampleNetwork.bioIdx = 1 from rfl,
        show sampleStrainParams.biomassFraction = 1 / 10 from rfl, v] using hWT, fun j ↦ ?_⟩
    rw [lowerFluxBound_apply, upperFluxBound_apply,
      show net.knockoutMap = sampleNetwork.knockoutMap from rfl, sampleKM_mulVec,
      show ∀ j : Fin 3, net.vLower j = 0 from fun _ ↦ rfl]
    fin_cases j <;> dsimp only [net, v] <;> constructor <;> linarith
  refine ⟨⟨fun _ ↦ Optimization.isBinary_one,
      by rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num,
      hvFeas, fun v' hv' ↦ ?_⟩, fun y' v' hv' ↦ ?_⟩
  · have h1 := hv'.le_upper 1
    rw [upperFluxBound_apply, show net.knockoutMap = sampleNetwork.knockoutMap from rfl,
      sampleKM_mulVec, show net.vUpper 1 = vUp1 from rfl] at h1
    rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show net.bioIdx = 1 from rfl]; dsimp [v]; linarith
  · have hf := hv'.isFBAPrimalOptimal.isFBAPrimalFeasible
    have h1 := hf.le_upper 1; have ⟨_, hst1⟩ := sampleStoich_eq_rows hf.stoich_eq
    have hy1 := (hv'.isBinaryVec.isUnitIntervalVec 1).2
    rw [upperFluxBound_apply, show net.knockoutMap = sampleNetwork.knockoutMap from rfl,
      sampleKM_mulVec, show net.vUpper 1 = vUp1 from rfl] at h1
    rw [optKnockObj_apply, optKnockObj_apply, show net.productIdx = 2 from rfl]
    dsimp [v]; nlinarith

private lemma sample_stage2Opt {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {y : KO → ℝ} (hvWT : net.vBioWT = 1 / 2)
    (hO2 : ∀ v : R → ℝ, IsFBAPrimalOptimal net sampleStrainParams y v → 0 < v net.oxygenIdx)
    (hne : ∃ vars,
      IsSequentialStage2Feasible net sampleStrainParams sampleBioreactorParams y vars) :
    ∃ varsOpt, IsSequentialStage2Optimal net sampleStrainParams sampleBioreactorParams y varsOpt :=
  exists_isSequentialStage2Optimal_of_feasible isPhysicalStrainParams_sample
    isPhysicalBioreactorParams_sample (by rw [hvWT]; change (0 : ℝ) < 1 / 10 * (1 / 2); norm_num)
    (by change (0 : ℝ) < 79 / 100; norm_num) (by change (0 : ℝ) < 8 / 125; norm_num)
    (by change (0 : ℝ) < 29 / 100; norm_num) hO2 hne

private lemma sample_simOpt {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} (hvWT : net.vBioWT = 1 / 2)
    (hO2 : ∀ (y : KO → ℝ) (v : R → ℝ), Optimization.IsBinaryVec y →
      knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal net sampleStrainParams y v → 0 < v net.oxygenIdx)
    (hne : ∃ vars, IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars) :
    ∃ varsOpt, IsSimulKnockReactorOptimal net sampleStrainParams sampleBioreactorParams varsOpt :=
  exists_isSimulKnockReactorOptimal_of_feasible isPhysicalStrainParams_sample
    isPhysicalBioreactorParams_sample (by rw [hvWT]; change (0 : ℝ) < 1 / 10 * (1 / 2); norm_num)
    (by change (0 : ℝ) < 79 / 100; norm_num) (by change (0 : ℝ) < 8 / 125; norm_num)
    (by change (0 : ℝ) < 29 / 100; norm_num) hO2 hne

private noncomputable def wArea : ℝ := Real.pi / 4 * 1 ^ 2
private noncomputable def wVCult : ℝ := wArea * (sampleBioreactorParams.aspectRatio * 1)
private noncomputable def wVFlow (vBio : ℝ) : ℝ := wVCult * vBio
private noncomputable def wCProd (vBio : ℝ) : ℝ :=
  sampleBioreactorParams.annualProdCapacity / (sampleBioreactorParams.tAnnual * wVFlow vBio)
private noncomputable def wCBio (vBio vP : ℝ) : ℝ :=
  wCProd vBio * vBio / (vP * sampleStrainParams.molarMassProduct)
private noncomputable def wCSFeed (vBio vP vS : ℝ) : ℝ :=
  monodSubstrateConc sampleStrainParams.monodConstant sampleStrainParams.vBioOpt vBio +
    vS * sampleStrainParams.molarMassSubstrate * wCBio vBio vP / vBio
private noncomputable def wOur (vBio vP vO2 : ℝ) : ℝ :=
  vO2 * sampleBioreactorParams.molarMassO2 * wCBio vBio vP / 1000
private noncomputable def wVFlowO2 (vBio vP vO2 : ℝ) : ℝ :=
  wOur vBio vP vO2 * wVCult / sampleBioreactorParams.rhoO2
private noncomputable def wVFlowAir (vBio vP vO2 : ℝ) : ℝ :=
  wVFlowO2 vBio vP vO2 / (21 / 100 : ℝ)
private noncomputable def wUS (vBio vP vO2 : ℝ) : ℝ :=
  wVFlowAir vBio vP vO2 / (3600 * wArea)
private noncomputable def wKLa (vBio vP vO2 : ℝ) : ℝ :=
  wOur vBio vP vO2 / (3600 * (1 - sampleBioreactorParams.phi) * sampleBioreactorParams.cO2Equil)
private noncomputable def wQBase (vBio vP vO2 : ℝ) : ℝ :=
  wKLa vBio vP vO2 / ((1 / 500 : ℝ) * (wUS vBio vP vO2) ^ (1 / 5 : ℝ))
private noncomputable def wPAg (vBio vP vO2 : ℝ) : ℝ :=
  wVCult * (wQBase vBio vP vO2) ^ (10 / 7 : ℝ) / 1000
private noncomputable def wEps (vBio vP vO2 : ℝ) : ℝ :=
  (28 / 25 : ℝ) *
    (1000 * wPAg vBio vP vO2 / (wVCult * sampleBioreactorParams.rhoCulture)) ^ (29 / 100 : ℝ) *
    (wUS vBio vP vO2) ^ (3 / 5 : ℝ)
private noncomputable def wVGas (vBio vP vO2 : ℝ) : ℝ :=
  wVCult * wEps vBio vP vO2 / (1 - wEps vBio vP vO2)
private noncomputable def wHGas (vBio vP vO2 : ℝ) : ℝ := wVGas vBio vP vO2 / wArea
private noncomputable def wVReact (vBio vP vO2 : ℝ) : ℝ :=
  sampleBioreactorParams.beta * (wVCult + wVGas vBio vP vO2)
private noncomputable def wPComp (vBio vP vO2 : ℝ) : ℝ :=
  compressorPowerFromVolFlow sampleBioreactorParams (wVFlowAir vBio vP vO2)
private noncomputable def wQMet (vBio vP vO2 : ℝ) : ℝ :=
  1000 * sampleBioreactorParams.delta *
    (wOur vBio vP vO2 * wVCult / sampleBioreactorParams.molarMassO2)
private noncomputable def wMDot (vBio vP vO2 : ℝ) : ℝ :=
  (wPAg vBio vP vO2 + wQMet vBio vP vO2) * 3600000 /
    (sampleBioreactorParams.cPHeat *
      (sampleBioreactorParams.tCoolingOut - sampleBioreactorParams.tCoolingIn))
private noncomputable def wPCool (vBio vP vO2 : ℝ) : ℝ :=
  wMDot vBio vP vO2 * sampleBioreactorParams.gravity *
    (sampleBioreactorParams.aspectRatio * 1 + wHGas vBio vP vO2) /
    (3600000 * sampleBioreactorParams.etaPump)

private noncomputable def mkVars {M R KO : Type*} (net : MetabolicNetwork M R KO) (y : KO → ℝ)
    (v : R → ℝ) (vBio vP vO2 vS : ℝ) : BioreactorVars R KO :=
  { knockouts := y, cSFeed := wCSFeed vBio vP vS, cP := wCProd vBio, cBio := wCBio vBio vP,
    flux := v, cAcid := 1 / 10 ^ 7 - strongIonBalance net vBio (wCBio vBio vP) v / 1000,
    cBase := 0, cHPlus := 1 / 10 ^ 7, pH := 7, gamma := 1,
    vBioMax := sampleStrainParams.vBioOpt, vFlowOut := wVFlow vBio, vCulture := wVCult,
    vGas := wVGas vBio vP vO2, vReactor := wVReact vBio vP vO2, diameter := 1,
    heightCulture := sampleBioreactorParams.aspectRatio * 1, heightGas := wHGas vBio vP vO2,
    numReactors := 1, our := wOur vBio vP vO2, otr := wOur vBio vP vO2,
    vFlowO2 := wVFlowO2 vBio vP vO2, vFlowAir := wVFlowAir vBio vP vO2,
    kLa := wKLa vBio vP vO2, superficialVel := wUS vBio vP vO2, crossArea := wArea,
    epsGas := wEps vBio vP vO2, pAgitation := wPAg vBio vP vO2, pCompress := wPComp vBio vP vO2,
    qTotal := wPAg vBio vP vO2 + wQMet vBio vP vO2, qAgitation := wPAg vBio vP vO2,
    qMet := wQMet vBio vP vO2, mDotCooling := wMDot vBio vP vO2, pCooling := wPCool vBio vP vO2,
    costReactor := sampleBioreactorParams.costReactorRef *
      (max (wVReact vBio vP vO2) sampleBioreactorParams.vRRef /
        sampleBioreactorParams.vRRef) ^ (3 / 5 : ℝ),
    costCompress := 5840 * (wPComp vBio vP vO2) ^ (41 / 50 : ℝ) }

private lemma witnessGen_eps_le_half {vCult area ourV uSV kLaV qBase pAgV : ℝ}
    (hVC : 0 < vCult) (hDiv : vCult / area = 5 / 2) (hLo : (1 / 32 : ℝ) ≤ ourV) (hHi : ourV ≤ 4)
    (huSEq : uSV = ourV * ((vCult / area) / ((127 / 100 : ℝ) * (21 / 100 : ℝ) * 3600)))
    (hkLaEq : kLaV = ourV / (3600 * (1 - 3 / 10 : ℝ) * (17 / 2500 : ℝ)))
    (hqBaseEq : qBase = kLaV / ((1 / 500 : ℝ) * uSV ^ (1 / 5 : ℝ)))
    (hpAgEq : pAgV = vCult * qBase ^ (10 / 7 : ℝ) / 1000) (huSP : 0 < uSV) (hqBP : 0 < qBase) :
    (28 / 25 : ℝ) * (1000 * pAgV / (vCult * 1000)) ^ (29 / 100 : ℝ) * uSV ^ (3 / 5 : ℝ) ≤
      1 / 2 := by
  have huSLe : uSV ≤ 1 / 81 := by rw [huSEq, hDiv]; nlinarith
  have huSGe : (1 / 100000 : ℝ) ≤ uSV := by rw [huSEq, hDiv]; nlinarith
  have hkLaLe : kLaV ≤ 1 / 4 := by rw [hkLaEq, div_le_iff₀ (by norm_num)]; linarith
  have huSPow : (1 / 10 : ℝ) ≤ uSV ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) huSGe (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [show (1 / 100000 : ℝ) = (1 / 10 : ℝ) ^ (5 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
  have hqLe : qBase ≤ 1600 := by
    rw [hqBaseEq, div_le_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSP _))]; nlinarith
  have hqPow : qBase ^ (10 / 7 : ℝ) ≤ 64000 := by
    have h1 := Real.rpow_le_rpow hqBP.le hqLe (by norm_num : (0 : ℝ) ≤ 10 / 7)
    have h2 : (1600 : ℝ) ^ (10 / 7 : ℝ) ≤ (1600 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (1600 : ℝ) ^ (3 / 2 : ℝ) = 64000 := by
      rw [show (1600 : ℝ) = (40 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hT1 : (qBase ^ (10 / 7 : ℝ) / 1000) ^ (29 / 100 : ℝ) ≤ 4 := by
    have h1 := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hqBP.le _) (by norm_num))
      (show qBase ^ (10 / 7 : ℝ) / 1000 ≤ 64 by linarith) (by norm_num : (0 : ℝ) ≤ 29 / 100)
    have h2 : (64 : ℝ) ^ (29 / 100 : ℝ) ≤ (64 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hT2 : uSV ^ (3 / 5 : ℝ) ≤ 1 / 9 := by
    have h1 := Real.rpow_le_rpow huSP.le huSLe (by norm_num : (0 : ℝ) ≤ 3 / 5)
    have h2 : (1 / 81 : ℝ) ^ (3 / 5 : ℝ) ≤ (1 / 81 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 81 : ℝ) ^ (1 / 2 : ℝ) = 1 / 9 := by
      rw [show (1 / 81 : ℝ) = (1 / 9 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  rw [show 1000 * pAgV / (vCult * 1000) = qBase ^ (10 / 7 : ℝ) / 1000 by
    rw [hpAgEq]; field_simp [hVC.ne']]
  calc (28 / 25 : ℝ) * (qBase ^ (10 / 7 : ℝ) / 1000) ^ (29 / 100 : ℝ) * uSV ^ (3 / 5 : ℝ)
      ≤ (28 / 25 : ℝ) * 4 * (1 / 9 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT1 (by norm_num)) hT2 (Real.rpow_nonneg huSP.le _)
          (by norm_num)
    _ ≤ 1 / 2 := by norm_num

private lemma witnessHourlyCost_lt_ten_aux {cR cC mDot pC pAg pCool vFlow cSF : ℝ}
    (hcR : cR ≤ 320000) (hcC : cC ≤ 5840) (hmDot : mDot ≤ 600) (hpC : pC ≤ 1)
    (hpAg : pAg ≤ 5 / 2) (hpCool : pCool ≤ 1) (_hvF0 : 0 ≤ vFlow) (hvF : vFlow ≤ 5 / 4)
    (hcSF0 : 0 ≤ cSF) (hcSF : cSF ≤ 2) :
    (1 : ℝ) * ((cR + cC) / (8400 * 15) + (mDot / 1000) * (17 / 100) +
      (3 / 50) * (pC + pAg + pCool)) +
      vFlow * ((79 / 100) * cSF + (8 / 125) * (981 / 10) * (1 / 10 ^ 7) +
        (29 / 100) * 40 * 0) < 10 := by
  have hMat : vFlow * ((79 / 100 : ℝ) * cSF + (8 / 125) * (981 / 10) * (1 / 10 ^ 7) +
      (29 / 100) * 40 * 0) ≤
      (5 / 4) * ((79 / 100) * 2 + (8 / 125) * (981 / 10) * (1 / 10 ^ 7)) :=
    mul_le_mul hvF (by linarith) (by positivity) (by norm_num)
  have hBase : (1 : ℝ) * ((cR + cC) / (8400 * 15) + (mDot / 1000) * (17 / 100) +
      (3 / 50) * (pC + pAg + pCool)) ≤
      (320000 + 5840) / (8400 * 15) + (600 / 1000) * (17 / 100) +
        (3 / 50) * (1 + 5 / 2 + 1) := by linarith
  have hSum : (320000 + 5840) / (8400 * 15) + (600 / 1000) * (17 / 100) +
      (3 / 50) * (1 + 5 / 2 + 1) +
      (5 / 4 : ℝ) * ((79 / 100) * 2 + (8 / 125) * (981 / 10) * (1 / 10 ^ 7)) < 10 := by norm_num
  linarith [hcSF0]

private lemma wArea_ge : (1 / 2 : ℝ) ≤ wArea := by
  have := Real.two_le_pi; rw [wArea]; linarith

private lemma wArea_pos : 0 < wArea := by linarith [wArea_ge]

private lemma wVCult_bounds :
    0 < wVCult ∧ (5 / 4 : ℝ) ≤ wVCult ∧ wVCult ≤ 5 / 2 ∧ wVCult / wArea = 5 / 2 := by
  have hPi1 := Real.two_le_pi; have hPi2 := Real.pi_le_four
  have hAsp : sampleBioreactorParams.aspectRatio = 5 / 2 := rfl
  have hGe : (5 / 4 : ℝ) ≤ wVCult := by rw [wVCult, hAsp, wArea]; linarith
  have hLe : wVCult ≤ 5 / 2 := by rw [wVCult, hAsp, wArea]; linarith
  have hDiv : wVCult / wArea = 5 / 2 := by
    rw [wVCult, hAsp, mul_one, mul_div_cancel_left₀ _ wArea_pos.ne']
  exact ⟨by linarith, hGe, hLe, hDiv⟩

private lemma wVFlow_bounds {vBio : ℝ} (hLo : 1 / 2 ≤ vBio) (hHi : vBio ≤ 3 / 5) :
    0 < wVFlow vBio ∧ (5 / 8 : ℝ) ≤ wVFlow vBio ∧ wVFlow vBio ≤ 3 / 2 := by
  have ⟨hVCPos, hVCGe, hVCLe, _⟩ := wVCult_bounds
  have hvPos : 0 < vBio := by linarith
  have hGe : (5 / 8 : ℝ) ≤ wVFlow vBio := by rw [wVFlow]; nlinarith
  have hLe : wVFlow vBio ≤ 3 / 2 := by rw [wVFlow]; nlinarith
  exact ⟨mul_pos hVCPos hvPos, hGe, hLe⟩

private lemma wCProd_bounds {vBio : ℝ} (hLo : 1 / 2 ≤ vBio) (hHi : vBio ≤ 3 / 5) :
    0 < wCProd vBio ∧ (1 / 13 : ℝ) ≤ wCProd vBio ∧ wCProd vBio ≤ 1 / 5 := by
  have hbp := isPhysicalBioreactorParams_sample
  have ⟨hFPos, hFGe, hFLe⟩ := wVFlow_bounds hLo hHi
  have hPos : 0 < wCProd vBio := by
    rw [wCProd]; exact div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hFPos)
  have hGe : (1 / 13 : ℝ) ≤ wCProd vBio := by
    rw [wCProd, le_div_iff₀ (mul_pos hbp.tAnnual_pos hFPos)]
    change 1 / 13 * (8400 * wVFlow vBio) ≤ 1000; linarith
  have hLe : wCProd vBio ≤ 1 / 5 := by
    rw [wCProd, div_le_iff₀ (mul_pos hbp.tAnnual_pos hFPos)]
    change 1000 ≤ 1 / 5 * (8400 * wVFlow vBio); linarith
  exact ⟨hPos, hGe, hLe⟩

private lemma wCBio_eq {vBio vP : ℝ} (hvPos : 0 < vBio) (hvP : vP = vBio) :
    wCBio vBio vP = wCProd vBio * (500 / 23) := by
  rw [wCBio, hvP]; change wCProd vBio * vBio / (vBio * (23 / 500)) = _
  field_simp [hvPos.ne']

private lemma wCBio_bounds {vBio vP : ℝ} (hLo : 1 / 2 ≤ vBio) (hHi : vBio ≤ 3 / 5)
    (hvP : vP = vBio) : 0 < wCBio vBio vP ∧ (1 : ℝ) ≤ wCBio vBio vP ∧ wCBio vBio vP ≤ 5 := by
  have hvPos : 0 < vBio := by linarith
  have ⟨_, hCPGe, hCPLe⟩ := wCProd_bounds hLo hHi
  rw [wCBio_eq hvPos hvP]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma wOur_bounds {vBio vP vO2 : ℝ} (hLo : 1 / 2 ≤ vBio) (hHi : vBio ≤ 3 / 5)
    (hvP : vP = vBio) (hO2Lo : 1 ≤ vO2) (hO2Hi : vO2 ≤ 22) :
    0 < wOur vBio vP vO2 ∧ (1 / 32 : ℝ) ≤ wOur vBio vP vO2 ∧ wOur vBio vP vO2 ≤ 4 := by
  have ⟨_, hCBGe, hCBLe⟩ := wCBio_bounds hLo hHi hvP
  have hGe : (1 / 32 : ℝ) ≤ wOur vBio vP vO2 := by
    rw [wOur]; change (1 / 32 : ℝ) ≤ vO2 * 32 * wCBio vBio vP / 1000; nlinarith
  have hLe : wOur vBio vP vO2 ≤ 4 := by
    rw [wOur]; change vO2 * 32 * wCBio vBio vP / 1000 ≤ 4; nlinarith
  exact ⟨by linarith, hGe, hLe⟩

private lemma wAero_bounds {vBio vP vO2 : ℝ}
    (hOurPos : 0 < wOur vBio vP vO2)
    (hOurGe : (1 / 32 : ℝ) ≤ wOur vBio vP vO2) (hOurLe : wOur vBio vP vO2 ≤ 4) :
    0 < wUS vBio vP vO2 ∧ 0 < wKLa vBio vP vO2 ∧ 0 < wQBase vBio vP vO2 ∧
      0 < wPAg vBio vP vO2 ∧ 0 ≤ wEps vBio vP vO2 ∧ wEps vBio vP vO2 ≤ 1 / 2 ∧
      0 < 1 - wEps vBio vP vO2 := by
  have hbp := isPhysicalBioreactorParams_sample
  have ⟨hVCPos, _, _, hDiv⟩ := wVCult_bounds
  have huSPos : 0 < wUS vBio vP vO2 := by
    rw [wUS, wVFlowAir, wVFlowO2]
    exact div_pos (div_pos (div_pos (mul_pos hOurPos hVCPos) hbp.rhoO2_pos) (by norm_num))
      (mul_pos (by norm_num) wArea_pos)
  have hkLaPos : 0 < wKLa vBio vP vO2 := by
    rw [wKLa]; exact div_pos hOurPos (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos)
      hbp.cO2Equil_pos)
  have hqBasePos : 0 < wQBase vBio vP vO2 := by
    rw [wQBase]; exact div_pos hkLaPos (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _))
  have hpAgPos : 0 < wPAg vBio vP vO2 := by
    rw [wPAg]; exact div_pos (mul_pos hVCPos (Real.rpow_pos_of_pos hqBasePos _)) (by norm_num)
  have hEpsNn : 0 ≤ wEps vBio vP vO2 := by
    rw [wEps]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg
      (mul_nonneg (by norm_num) hpAgPos.le) (mul_pos hVCPos hbp.rhoCulture_pos).le) _))
      (Real.rpow_nonneg huSPos.le _)
  have hEpsLe : wEps vBio vP vO2 ≤ 1 / 2 := by
    rw [wEps, show sampleBioreactorParams.rhoCulture = 1000 from rfl]
    exact witnessGen_eps_le_half hVCPos hDiv hOurGe hOurLe
      (by rw [wUS, wVFlowAir, wVFlowO2, show sampleBioreactorParams.rhoO2 = 127 / 100 from rfl]
          ring)
      (by rw [wKLa, show sampleBioreactorParams.phi = 3 / 10 from rfl,
          show sampleBioreactorParams.cO2Equil = 17 / 2500 from rfl])
      rfl rfl huSPos hqBasePos
  exact ⟨huSPos, hkLaPos, hqBasePos, hpAgPos, hEpsNn, hEpsLe, by linarith⟩

private lemma mkVars_feasible {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (y : KO → ℝ) (v : R → ℝ) (vBio vP vO2 vS : ℝ)
    (hyBin : Optimization.IsBinaryVec y)
    (hyCnt : knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ))
    (hBio : v net.bioIdx = vBio) (hSub : v net.substrateIdx = vS)
    (hProd : v net.productIdx = vP) (hO2 : v net.oxygenIdx = vO2)
    (hvBioLo : 1 / 2 ≤ vBio) (hvBioHi : vBio ≤ 3 / 5) (hvP : vP = vBio)
    (hvS : 0 ≤ vS) (hvO2Lo : 1 ≤ vO2) (hvO2Hi : vO2 ≤ 22)
    (hA : net.strongAcids = ∅) (hB : net.strongBases = ∅)
    (hFBA : IsFBAPrimalOptimal net sampleStrainParams y v) :
    IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams
      (mkVars net y v vBio vP vO2 vS) := by
  let sp := sampleStrainParams; let bp := sampleBioreactorParams
  have hbp := isPhysicalBioreactorParams_sample; have hsp := isPhysicalStrainParams_sample
  have ⟨hVCPos, _, hVCLe, _⟩ := wVCult_bounds
  have ⟨hCPPos, _, _⟩ := wCProd_bounds hvBioLo hvBioHi
  have ⟨hCBPos, _, _⟩ := wCBio_bounds hvBioLo hvBioHi hvP
  have ⟨hOurPos, hOurGe, hOurLe⟩ := wOur_bounds hvBioLo hvBioHi hvP hvO2Lo hvO2Hi
  have ⟨huSPos, _, hqBasePos, hpAgPos, hEpsNn, hEpsLe, h1SEPos⟩ :=
    wAero_bounds hOurPos hOurGe hOurLe
  have hvBioPos : 0 < vBio := by linarith
  have hVGasLe : wVGas vBio vP vO2 ≤ wVCult := by
    rw [wVGas, div_le_iff₀ h1SEPos]; nlinarith [hVCPos]
  have hcSFeedNn : 0 ≤ wCSFeed vBio vP vS := by
    rw [wCSFeed]
    exact add_nonneg (monodSubstrateConc_nonneg hsp.monodConstant_pos.le
      hvBioPos.le (by change vBio < 73 / 100; linarith)) (div_nonneg (mul_nonneg (mul_nonneg hvS
      hsp.molarMassSubstrate_pos.le) hCBPos.le) hvBioPos.le)
  have hcAcidNn : 0 ≤ (mkVars net y v vBio vP vO2 vS).cAcid := by
    change 0 ≤ 1 / 10 ^ 7 - strongIonBalance net vBio (wCBio vBio vP) v / 1000
    rw [strongIonBalance_of_empty net _ _ _ hA hB]; norm_num
  have hBalS : -v net.substrateIdx * sp.molarMassSubstrate * wCBio vBio vP + v net.bioIdx *
      (wCSFeed vBio vP vS - monodSubstrateConc sp.monodConstant sp.vBioOpt (v net.bioIdx)) = 0 := by
    rw [hSub, hBio, wCSFeed]; field_simp [hvBioPos.ne']; ring
  have hBalP : v net.productIdx * sp.molarMassProduct * wCBio vBio vP -
      wCProd vBio * v net.bioIdx = 0 := by
    rw [hProd, hBio, wCBio, hvP]; field_simp [hsp.molarMassProduct_pos.ne', hvBioPos.ne']; ring
  have hSize : IsReactorSizingEquations net bp (mkVars net y v vBio vP vO2 vS) := by
    refine ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
    · change wVCult * ((1 : ℕ) : ℝ) = wVFlow vBio / v net.bioIdx
      rw [hBio, Nat.cast_one, mul_one, wVFlow]; field_simp [hvBioPos.ne']
    · change wVFlow vBio = bp.annualProdCapacity / (bp.tAnnual * wCProd vBio)
      rw [wCProd, mul_div_assoc', mul_div_mul_left _ _ hbp.tAnnual_pos.ne',
        div_div_cancel₀ hbp.annualProdCapacity_pos.ne']
    · change wVGas vBio vP vO2 = wArea * wHGas vBio vP vO2
      rw [wHGas]; field_simp [wArea_pos.ne']
  have hPH : IsPHControlEquations net sp bp (mkVars net y v vBio vP vO2 vS) := by
    refine ⟨?_, ?_, by change sp.vBioOpt = sp.vBioOpt * 1; ring, ?_,
      by change (9 / 2 : ℝ) ≤ 7; norm_num, by change (7 : ℝ) ≤ 15 / 2; norm_num⟩
    · rw [pHDefEq_iff_rpow]; change (1 / 10 ^ 7 : ℝ) = (10 : ℝ) ^ (-(7 : ℝ))
      norm_num [show (-7 : ℝ) = -(7 : ℤ) by norm_num, Real.rpow_intCast]
    · rw [coherentCHPlusBalance_apply]; change (1 / 10 ^ 7 : ℝ) = strongIonBalance net
        (v net.bioIdx) (wCBio vBio vP) v / 1000 +
        (1 / 10 ^ 7 - strongIonBalance net vBio (wCBio vBio vP) v / 1000) - 0
      rw [hBio]; ring
    · rw [cpmFactor_apply, cpmDenom_apply]
      change (1 : ℝ) = ((7 - 4) * (7 - 9)) / ((7 - 4) * (7 - 9) - (7 - 7) ^ 2); norm_num
  have hAer : IsAerationEquations net bp (mkVars net y v vBio vP vO2 vS) := by
    refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl⟩
    · change wOur vBio vP vO2 = v net.oxygenIdx * bp.molarMassO2 * wCBio vBio vP / 1000
      rw [hO2, wOur]
    · change wOur vBio vP vO2 = 3600 * wKLa vBio vP vO2 * (1 - bp.phi) * bp.cO2Equil
      rw [wKLa]
      have hKNe : 3600 * (1 - bp.phi) * bp.cO2Equil ≠ 0 :=
        (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos).ne'
      rw [show 3600 * (wOur vBio vP vO2 / (3600 * (1 - bp.phi) * bp.cO2Equil)) *
          (1 - bp.phi) * bp.cO2Equil =
          wOur vBio vP vO2 / (3600 * (1 - bp.phi) * bp.cO2Equil) *
            (3600 * (1 - bp.phi) * bp.cO2Equil) by ring,
        div_mul_cancel₀ _ hKNe]
    · change wKLa vBio vP vO2 = (1 / 500 : ℝ) * (1000 * wPAg vBio vP vO2 / wVCult) ^ (7 / 10 : ℝ) *
        (wUS vBio vP vO2) ^ (1 / 5 : ℝ)
      rw [show 1000 * wPAg vBio vP vO2 / wVCult = (wQBase vBio vP vO2) ^ (10 / 7 : ℝ) by
          rw [wPAg]; field_simp [hVCPos.ne'],
        ← Real.rpow_mul hqBasePos.le, show (10 / 7 : ℝ) * (7 / 10 : ℝ) = 1 by norm_num,
        Real.rpow_one, wQBase]
      have huP : (1 / 500 : ℝ) * (wUS vBio vP vO2) ^ (1 / 5 : ℝ) ≠ 0 :=
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _)).ne'
      have hDiv : (1 / 500 : ℝ) *
          (wKLa vBio vP vO2 / ((1 / 500 : ℝ) * (wUS vBio vP vO2) ^ (1 / 5 : ℝ))) *
          (wUS vBio vP vO2) ^ (1 / 5 : ℝ) =
          wKLa vBio vP vO2 / ((1 / 500 : ℝ) * (wUS vBio vP vO2) ^ (1 / 5 : ℝ)) *
            ((1 / 500 : ℝ) * (wUS vBio vP vO2) ^ (1 / 5 : ℝ)) := by ring
      rw [hDiv, div_mul_cancel₀ _ huP]
    · change wEps vBio vP vO2 = wVGas vBio vP vO2 / (wVGas vBio vP vO2 + wVCult)
      rw [wVGas, show wVCult * wEps vBio vP vO2 / (1 - wEps vBio vP vO2) + wVCult =
        wVCult / (1 - wEps vBio vP vO2) by field_simp [h1SEPos.ne']; ring]
      field_simp [h1SEPos.ne', hVCPos.ne']
  have hCool : IsCoolingEquations bp (mkVars net y v vBio vP vO2 vS) := by
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    change wPAg vBio vP vO2 + wQMet vBio vP vO2 =
      wMDot vBio vP vO2 * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000
    rw [wMDot]
    have hD : bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) ≠ 0 :=
      (mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos).ne'
    rw [show (wPAg vBio vP vO2 + wQMet vBio vP vO2) * 3600000 /
          (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) * bp.cPHeat *
          (bp.tCoolingOut - bp.tCoolingIn) / 3600000 =
          (wPAg vBio vP vO2 + wQMet vBio vP vO2) * (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) /
            (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) by ring,
      mul_div_cancel_right₀ _ hD]
  have hvReactLe6 : wVReact vBio vP vO2 ≤ 6 := by
    rw [wVReact, show bp.beta = 6 / 5 from rfl]; linarith
  exact ⟨hyBin, hyCnt, hcSFeedNn, hCPPos, hCBPos.le, hcAcidNn, le_rfl,
    by change 0 < v net.bioIdx; rw [hBio]; exact hvBioPos,
    by change v net.bioIdx < sp.vBioOpt; rw [hBio]; change vBio < 73 / 100; linarith, hpAgPos.le,
    by change (0 : ℝ) < 1; norm_num, div_nonneg (mul_nonneg hVCPos.le hEpsNn) h1SEPos.le,
    by change wEps vBio vP vO2 < 1; linarith, le_rfl, by change 1 ≤ 10; decide,
    show wVReact vBio vP vO2 ≤ bp.vRUpper by change wVReact vBio vP vO2 ≤ 10; linarith,
    hBalS, hBalP, ⟨rfl, rfl⟩, hSize, hPH, hAer, hCool, hFBA⟩

private lemma mkVars_cost_lt_ten {M R KO : Type*}
    (net : MetabolicNetwork M R KO) (y : KO → ℝ) (v : R → ℝ)
    (hA : net.strongAcids = ∅) (hB : net.strongBases = ∅) :
    hourlyCost sampleBioreactorParams (mkVars net y v (1 / 2) (1 / 2) 1 1) < 10 := by
  let sp := sampleStrainParams; let bp := sampleBioreactorParams
  have hbp := isPhysicalBioreactorParams_sample; have hsp := isPhysicalStrainParams_sample
  have ⟨hVCPos, _, hVCLe, hDiv⟩ := wVCult_bounds
  have ⟨hFPos, _, _⟩ := wVFlow_bounds (vBio := 1 / 2) le_rfl (by norm_num)
  have ⟨hCBPos, _, hCBLe⟩ := wCBio_bounds (vBio := 1 / 2) (vP := 1 / 2) le_rfl (by norm_num) rfl
  have ⟨hOurPos, hOurGe, hOurLe⟩ :=
    wOur_bounds (vBio := 1 / 2) (vP := 1 / 2) (vO2 := 1) le_rfl (by norm_num) rfl le_rfl
      (by norm_num)
  have ⟨huSPos, _, hqBasePos, hpAgPos, hEpsNn, hEpsLe, h1SEPos⟩ :=
    wAero_bounds hOurPos hOurGe hOurLe
  have hvFlow12 : wVFlow (1 / 2) ≤ 5 / 4 := by rw [wVFlow]; linarith
  have hOur15 : wOur (1 / 2) (1 / 2) 1 ≤ 1 / 5 := by
    rw [wOur]; change 1 * 32 * wCBio (1 / 2) (1 / 2) / 1000 ≤ 1 / 5; linarith
  have hvAirLe : wVFlowAir (1 / 2) (1 / 2) 1 ≤ 2 := by
    rw [wVFlowAir, wVFlowO2, div_div, show bp.rhoO2 * (21 / 100 : ℝ) = 2667 / 10000 by
      rw [show bp.rhoO2 = 127 / 100 from rfl]; norm_num, div_le_iff₀ (by norm_num)]
    have hProd : wOur (1 / 2) (1 / 2) 1 * wVCult ≤ (1 / 5) * (5 / 2) :=
      mul_le_mul hOur15 hVCLe hVCPos.le (by norm_num)
    linarith
  have hvAirNn : 0 ≤ wVFlowAir (1 / 2) (1 / 2) 1 := by
    rw [wVFlowAir, wVFlowO2]
    exact div_nonneg (div_nonneg (mul_nonneg hOurPos.le hVCPos.le) hbp.rhoO2_pos.le) (by norm_num)
  have huSGe : (1 / 100000 : ℝ) ≤ wUS (1 / 2) (1 / 2) 1 := by
    rw [show wUS (1 / 2) (1 / 2) 1 =
        wOur (1 / 2) (1 / 2) 1 * (wVCult / wArea) / (bp.rhoO2 * (21 / 100) * 3600) by
      rw [wUS, wVFlowAir, wVFlowO2]; ring, hDiv, show bp.rhoO2 = 127 / 100 from rfl,
      le_div_iff₀ (by norm_num)]
    linarith
  have huSPowGe : (1 / 10 : ℝ) ≤ (wUS (1 / 2) (1 / 2) 1) ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) huSGe (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [show (1 / 100000 : ℝ) = (1 / 10 : ℝ) ^ (5 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hkLaLe : wKLa (1 / 2) (1 / 2) 1 ≤ 1 / 80 := by
    rw [wKLa, div_le_iff₀ (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos),
      show bp.phi = 3 / 10 from rfl, show bp.cO2Equil = 17 / 2500 from rfl]
    linarith
  have hqLe : wQBase (1 / 2) (1 / 2) 1 ≤ 100 := by
    rw [wQBase, div_le_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _))]
    linarith
  have hpAgLe : wPAg (1 / 2) (1 / 2) 1 ≤ 5 / 2 := by
    have h1 := Real.rpow_le_rpow hqBasePos.le hqLe (by norm_num : (0 : ℝ) ≤ 10 / 7)
    have h2 : (100 : ℝ) ^ (10 / 7 : ℝ) ≤ (100 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hqPow : (wQBase (1 / 2) (1 / 2) 1) ^ (10 / 7 : ℝ) ≤ 1000 := by linarith
    have hpBound : wVCult * (wQBase (1 / 2) (1 / 2) 1) ^ (10 / 7 : ℝ) ≤ (5 / 2) * 1000 :=
      mul_le_mul hVCLe hqPow (Real.rpow_nonneg hqBasePos.le _) (by norm_num)
    rw [wPAg]; linarith
  have hVGasLe : wVGas (1 / 2) (1 / 2) 1 ≤ wVCult := by
    rw [wVGas, div_le_iff₀ h1SEPos]; nlinarith [hVCPos]
  have hvReactLe6 : wVReact (1 / 2) (1 / 2) 1 ≤ 6 := by
    rw [wVReact, show bp.beta = 6 / 5 from rfl]; linarith
  have hcRLe : (mkVars net y v (1 / 2) (1 / 2) 1 1).costReactor ≤ 320000 := by
    have hMax : max (wVReact (1 / 2) (1 / 2) 1) bp.vRRef / bp.vRRef ≤ 16 := by
      rw [show bp.vRRef = 1 / 2 from rfl]
      have := max_le hvReactLe6 (by norm_num : (1 / 2 : ℝ) ≤ 6); linarith
    have h1 := Real.rpow_le_rpow (div_nonneg (le_trans hbp.vRRef_pos.le (le_max_right _ _))
      hbp.vRRef_pos.le) hMax (by norm_num : (0 : ℝ) ≤ 3 / 5)
    have h2 : (16 : ℝ) ^ (3 / 5 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    change bp.costReactorRef * (max (wVReact (1 / 2) (1 / 2) 1) bp.vRRef / bp.vRRef) ^
      (3 / 5 : ℝ) ≤ 320000
    rw [show bp.costReactorRef = 40000 from rfl]; linarith
  have hpCLe : wPComp (1 / 2) (1 / 2) 1 ≤ 1 := by
    rw [wPComp, compressorPowerFromVolFlow_apply]
    have hPow : (bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) ≤ 5 / 2 := by
      have h1 : (bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) ≤ (5 / 2 : ℝ) ^ (1 : ℝ) := by
        rw [show bp.pAir = 5 / 2 from rfl, show bp.p0 = 1 from rfl, show bp.alpha = 7 / 5 from rfl,
          div_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h1
    have h1 : (bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1 ≤ 3 / 2 := by linarith
    have h2 : 0 ≤ (bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1 := by
      refine sub_nonneg.mpr (Real.one_le_rpow ?_ ?_)
      · rw [le_div_iff₀ hbp.p0_pos, one_mul]; exact hbp.p0_le_pAir
      · exact div_nonneg (sub_nonneg.mpr hbp.one_lt_alpha.le) (by linarith [hbp.one_lt_alpha])
    have h3 : (100000 / 3600000 : ℝ) * bp.p0 * wVFlowAir (1 / 2) (1 / 2) 1 *
        (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) ≤ 1 / 2 := by
      rw [show bp.p0 = 1 from rfl, show bp.etaCompress = 7 / 10 from rfl,
        show bp.alpha = 7 / 5 from rfl]; linarith
    have h4 : (100000 / 3600000 : ℝ) * bp.p0 * wVFlowAir (1 / 2) (1 / 2) 1 *
        (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) ≤ (1 / 2 : ℝ) * (3 / 2) :=
      mul_le_mul h3 h1 h2 (by norm_num)
    linarith
  have hcCLe : (mkVars net y v (1 / 2) (1 / 2) 1 1).costCompress ≤ 5840 := by
    have h1 : (wPComp (1 / 2) (1 / 2) 1) ^ (41 / 50 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by rw [wPComp]; exact compressorPowerFromVolFlow_nonneg hbp hvAirNn) hpCLe
        (by norm_num : (0 : ℝ) ≤ 41 / 50)
    change 5840 * (wPComp (1 / 2) (1 / 2) 1) ^ (41 / 50 : ℝ) ≤ 5840; linarith
  have hqMetLe : wQMet (1 / 2) (1 / 2) 1 ≤ 3 := by
    have hProd : wOur (1 / 2) (1 / 2) 1 * wVCult ≤ (1 / 5) * (5 / 2) :=
      mul_le_mul hOur15 hVCLe hVCPos.le (by norm_num)
    rw [wQMet, show bp.delta = 13 / 100 from rfl, show bp.molarMassO2 = 32 from rfl]; linarith
  have hmDotLe : wMDot (1 / 2) (1 / 2) 1 ≤ 600 := by
    rw [wMDot, div_le_iff₀ (mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos),
      show bp.cPHeat = 4184 from rfl, show bp.tCoolingOut = 29815 / 100 from rfl,
      show bp.tCoolingIn = 28815 / 100 from rfl]
    linarith
  have hpCoolLe : wPCool (1 / 2) (1 / 2) 1 ≤ 1 := by
    have hGasNn : 0 ≤ wHGas (1 / 2) (1 / 2) 1 := by
      rw [wHGas, wVGas]; exact div_nonneg (div_nonneg (mul_nonneg hVCPos.le hEpsNn) h1SEPos.le)
        wArea_pos.le
    have hGasDiv : wHGas (1 / 2) (1 / 2) 1 ≤ 5 := by
      rw [wHGas, div_le_iff₀ wArea_pos]; linarith [wArea_ge]
    have hNum : wMDot (1 / 2) (1 / 2) 1 * (bp.aspectRatio * 1 + wHGas (1 / 2) (1 / 2) 1) ≤
        600 * (5 / 2 + 5) :=
      mul_le_mul hmDotLe (by rw [show bp.aspectRatio = 5 / 2 from rfl]; linarith)
        (by rw [show bp.aspectRatio = 5 / 2 from rfl]; linarith) (by norm_num)
    rw [wPCool, div_le_iff₀ (mul_pos (by norm_num) hbp.etaPump_pos),
      show bp.gravity = 981 / 100 from rfl, show bp.etaPump = 7 / 10 from rfl]
    have hMul : wMDot (1 / 2) (1 / 2) 1 * (981 / 100) *
        (bp.aspectRatio * 1 + wHGas (1 / 2) (1 / 2) 1) =
        (981 / 100) * (wMDot (1 / 2) (1 / 2) 1 *
          (bp.aspectRatio * 1 + wHGas (1 / 2) (1 / 2) 1)) := by ring
    rw [hMul]; linarith
  have hcSFeedNn : 0 ≤ wCSFeed (1 / 2) (1 / 2) 1 := by
    rw [wCSFeed]
    exact add_nonneg (monodSubstrateConc_nonneg hsp.monodConstant_pos.le (by norm_num)
      (by change (1 / 2 : ℝ) < 73 / 100; norm_num)) (div_nonneg (mul_nonneg (mul_nonneg
      zero_le_one hsp.molarMassSubstrate_pos.le) hCBPos.le) (by norm_num))
  have hcSFeedLe : wCSFeed (1 / 2) (1 / 2) 1 ≤ 2 := by
    rw [wCSFeed]
    change (11 / 250 : ℝ) * (1 / 2) / (73 / 100 - 1 / 2) +
      1 * (9 / 50) * wCBio (1 / 2) (1 / 2) / (1 / 2) ≤ 2
    linarith
  have hcAcidEq : (mkVars net y v (1 / 2) (1 / 2) 1 1).cAcid = 1 / 10 ^ 7 := by
    change 1 / 10 ^ 7 - strongIonBalance net (1 / 2) (wCBio (1 / 2) (1 / 2)) v / 1000 = 1 / 10 ^ 7
    rw [strongIonBalance_of_empty net _ _ _ hA hB, zero_div, sub_zero]
  have hnReact : ((mkVars net y v (1 / 2) (1 / 2) 1 1).numReactors : ℝ) = 1 := by
    change ((1 : ℕ) : ℝ) = 1; norm_num
  rw [hourlyCost_apply, hnReact, hcAcidEq,
    show (mkVars net y v (1 / 2) (1 / 2) 1 1).cBase = 0 from rfl,
    show bp.tAnnual = 8400 from rfl, show bp.tAmortization = 15 from rfl,
    show bp.rhoCooling = 1000 from rfl, show bp.costCooling = 17 / 100 from rfl,
    show bp.costPower = 3 / 50 from rfl, show bp.costS = 79 / 100 from rfl,
    show bp.costAcid = 8 / 125 from rfl, show bp.molarMassAcid = 981 / 10 from rfl,
    show bp.costBase = 29 / 100 from rfl, show bp.molarMassBase = 40 from rfl]
  exact witnessHourlyCost_lt_ten_aux hcRLe hcCLe hmDotLe hpCLe hpAgLe hpCoolLe
    hFPos.le hvFlow12 hcSFeedNn hcSFeedLe

private lemma transport_feas_zeroIon {M₁ R₁ KO₁ M₂ R₂ KO₂ : Type*}
    [Fintype R₁] [Fintype KO₁] [Fintype R₂] [Fintype KO₂]
    {net₁ : MetabolicNetwork M₁ R₁ KO₁} {net₂ : MetabolicNetwork M₂ R₂ KO₂}
    {sp : StrainParams} {bp : BioreactorParams} {vars₁ : BioreactorVars R₁ KO₁}
    (h₁ : IsSimulKnockReactorFeasible net₁ sp bp vars₁)
    (hA₁ : net₁.strongAcids = ∅) (hB₁ : net₁.strongBases = ∅)
    (hA₂ : net₂.strongAcids = ∅) (hB₂ : net₂.strongBases = ∅)
    {y₂ : KO₂ → ℝ} {v₂ : R₂ → ℝ}
    (hyBin : Optimization.IsBinaryVec y₂) (hyCnt : knockoutCount y₂ ≤ (sp.maxKnockouts : ℝ))
    (hvBio : v₂ net₂.bioIdx = vars₁.flux net₁.bioIdx)
    (hvSub : v₂ net₂.substrateIdx = vars₁.flux net₁.substrateIdx)
    (hvProd : v₂ net₂.productIdx = vars₁.flux net₁.productIdx)
    (hvO2 : v₂ net₂.oxygenIdx = vars₁.flux net₁.oxygenIdx)
    (hFBA : IsFBAPrimalOptimal net₂ sp y₂ v₂) :
    IsSimulKnockReactorFeasible net₂ sp bp { vars₁ with knockouts := y₂, flux := v₂ } := by
  let vars₂ : BioreactorVars R₂ KO₂ := { vars₁ with knockouts := y₂, flux := v₂ }
  have hS := h₁.isReactorSizingEquations; have hPH := h₁.isPHControlEquations
  have hAe := h₁.isAerationEquations
  have hBioPos : 0 < vars₂.flux net₂.bioIdx := by dsimp only [vars₂]; rw [hvBio]; exact h₁.bio_pos
  have hBioLt : vars₂.flux net₂.bioIdx < vars₂.vBioMax := by
    dsimp only [vars₂]; rw [hvBio]; exact h₁.bio_lt_vBioMax
  have hBalS : -vars₂.flux net₂.substrateIdx * sp.molarMassSubstrate * vars₂.cBio +
      vars₂.flux net₂.bioIdx * (vars₂.cSFeed - monodSubstrateConc sp.monodConstant vars₂.vBioMax
        (vars₂.flux net₂.bioIdx)) = 0 := by
    dsimp only [vars₂]; rw [hvSub, hvBio]; exact h₁.substrate_mass_balance
  have hBalP : vars₂.flux net₂.productIdx * sp.molarMassProduct * vars₂.cBio -
      vars₂.cP * vars₂.flux net₂.bioIdx = 0 := by
    dsimp only [vars₂]; rw [hvProd, hvBio]; exact h₁.product_mass_balance
  have hSize : IsReactorSizingEquations net₂ bp vars₂ := by
    refine ⟨hS.vReactor_eq, ?_, hS.vFlowOut_eq, hS.vCulture_eq, hS.heightCulture_eq, hS.vGas_eq⟩
    dsimp only [vars₂]; rw [hvBio]; exact hS.vCulture_mul_numReactors_eq
  have hCHPlus : vars₂.cHPlus = coherentCHPlusBalance net₂ (vars₂.flux net₂.bioIdx)
      vars₂.cBio vars₂.cAcid vars₂.cBase vars₂.flux := by
    dsimp only [vars₂]
    rw [hPH.cHPlus_eq, coherentCHPlusBalance_apply, coherentCHPlusBalance_apply,
      strongIonBalance_of_empty net₁ _ _ _ hA₁ hB₁, strongIonBalance_of_empty net₂ _ _ _ hA₂ hB₂]
  have hPH2 : IsPHControlEquations net₂ sp bp vars₂ :=
    ⟨hPH.pHDefEq, hCHPlus, hPH.vBioMax_eq, hPH.gamma_eq, hPH.pHLower_le_pH, hPH.pH_le_pHUpper⟩
  have hOur : vars₂.our = vars₂.flux net₂.oxygenIdx * bp.molarMassO2 * vars₂.cBio / 1000 := by
    dsimp only [vars₂]; rw [hvO2]; exact hAe.our_eq
  have hAe2 : IsAerationEquations net₂ bp vars₂ :=
    ⟨hAe.otr_eq_our, hOur, hAe.vFlowO2_eq, hAe.vFlowAir_eq, hAe.otr_eq_kLa, hAe.kLa_eq,
      hAe.superficialVel_eq, hAe.crossArea_eq, hAe.epsGas_corr_eq, hAe.epsGas_vol_eq,
      hAe.pCompress_eq⟩
  exact ⟨hyBin, hyCnt, h₁.cSFeed_nonneg, h₁.cP_pos, h₁.cBio_nonneg, h₁.cAcid_nonneg,
    h₁.cBase_nonneg, hBioPos, hBioLt, h₁.pAgitation_nonneg, h₁.diameter_pos, h₁.vGas_nonneg,
    h₁.epsGas_lt_one, h₁.one_le_numReactors, h₁.numReactors_le, h₁.vReactor_le, hBalS, hBalP,
    h₁.isCapexEquations, hSize, hPH2, hAe2, h₁.isCoolingEquations, hFBA⟩

/-! ### Sequential non-vacuity and Table 2 `(A)`–`(E)` witnesses -/

/-- Non-vacuity witness for sequential design (both bilevel and single-level with duals
`(d₁, d₂)`): on `witnessNet` under `sampleStrainParams` and `sampleBioreactorParams`, there
exists a sequentially feasible assignment with positive `our` and `hourlyCost`. -/
theorem exists_isSequentialSingleLevelFeasible :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ vars v₁ d₁ d₂, 0 < vars.our ∧ 0 < hourlyCost sampleBioreactorParams vars ∧
      IsSequentialSingleLevelFeasible net sampleStrainParams sampleBioreactorParams vars v₁ d₁ d₂ ∧
      IsSequentialFeasible net sampleStrainParams sampleBioreactorParams vars := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { sampleNetwork with
      vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
  obtain ⟨vars, _, hOur, hCost, _, hFeas⟩ := exists_isSimulKnockReactorSingleLevelFeasible
  have hOK := sample_optKnockOptimal (vUp1 := 1 / 2) (vWT :=
    1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hSeq : IsSequentialFeasible net sampleStrainParams sampleBioreactorParams vars :=
    ⟨⟨_, (sampleStoich_knockouts_eq_ones hFeas rfl rfl rfl).symm ▸ hOK⟩, hFeas⟩
  obtain ⟨v₁, d₁, d₂, hSingle⟩ := isSequentialFeasible_iff_exists_singleLevel.mp hSeq
  exact ⟨vars, v₁, d₁, d₂, hOur, hCost, hSingle, hSeq⟩

/-- On `witnessNet` (where all reactions are forced active in any feasible design), assuming a
`SimulKnockReactor` optimum is attained places `y = fun _ ↦ 1` in Table 2 outcome `(A)`. -/
theorem witnessNet_outcomeA_of_exists_optimal
    (hAtt : ∃ varsOpt, IsSimulKnockReactorOptimal
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
      sampleStrainParams sampleBioreactorParams varsOpt) :
    HasSequentialComparisonOutcome
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
      sampleStrainParams sampleBioreactorParams (fun _ ↦ 1) .outcomeA := by
  obtain ⟨varsOpt, hOpt⟩ := hAtt
  have hOK := sample_optKnockOptimal (vUp1 := 1 / 2) (vWT :=
    1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hAll : ∀ varsSim, IsSimulKnockReactorOptimal
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
      sampleStrainParams sampleBioreactorParams varsSim → varsSim.knockouts = fun _ ↦ 1 :=
    fun _ hSim ↦ sampleStoich_knockouts_eq_ones hSim.isSimulKnockReactorFeasible rfl rfl rfl
  exact ⟨⟨_, hOK⟩, ⟨varsOpt, ⟨hAll varsOpt hOpt, hOpt.isSimulKnockReactorFeasible⟩,
    fun _ h' ↦ hOpt.le_hourlyCost h'.isSimulKnockReactorFeasible⟩, ⟨varsOpt, hOpt⟩, hAll⟩

/-- **Table 2 Outcome `(A)` unconditional constructive witness**: on `witnessNet` under
`sampleStrainParams` and `sampleBioreactorParams`, simultaneous and Stage-2 optima exist
unconditionally and exhibit Table 2 outcome `(A)` at `y = fun _ ↦ 1`. -/
theorem exists_outcomeA_unconditional :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2)) (sp : StrainParams)
      (bp : BioreactorParams) (y : Fin 2 → ℝ),
      IsPhysicalStrainParams sp ∧ IsPhysicalBioreactorParams bp ∧
        (∀ j k, Optimization.IsBinary (net.knockoutMap j k)) ∧
        (∀ j, 0 ≤ net.vLower j ∧ net.vLower j ≤ net.vUpper j) ∧ 0 < net.vBioWT ∧
        HasSequentialComparisonOutcome net sp bp y .outcomeA := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { sampleNetwork with
      vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
  obtain ⟨_, _, _, _, _, hFeas⟩ := exists_isSimulKnockReactorSingleLevelFeasible
  have hAtt := sample_simOpt (net := net) rfl (fun _ v _ _ hvOpt ↦ by
    have hf := hvOpt.isFBAPrimalFeasible; have ⟨hst0, _⟩ := sampleStoich_eq_rows hf.stoich_eq
    have hBio := hf.bio_ge; have hv2 := hf.lower_le 2
    rw [lowerFluxBound_apply, show net.vLower 2 = 0 from rfl, zero_mul] at hv2
    change (1 / 10 : ℝ) * (1 / 2) ≤ v 1 at hBio; change 0 < v 0; linarith) ⟨_, hFeas⟩
  exact ⟨net, sampleStrainParams, sampleBioreactorParams, fun _ ↦ 1,
    isPhysicalStrainParams_sample, isPhysicalBioreactorParams_sample,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [net, sampleKM_entry,
      Optimization.isBinary_iff],
    fun j ↦ by
      fin_cases j <;>
        exact ⟨by rw [show net.vLower _ = 0 from rfl],
          by rw [show net.vLower _ = 0 from rfl]; dsimp [net]; norm_num⟩,
    by norm_num [net], witnessNet_outcomeA_of_exists_optimal hAtt⟩

/-- Non-degenerate 3-metabolite, 5-reaction, 3-knockout network with two symmetric parallel
precursor pathways (`r = 3, 4`) exhibiting Table 2 Outcome `(B)`. -/
noncomputable def outcomeBNet : MetabolicNetwork (Fin 3) (Fin 5) (Fin 3) where
  stoich := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0  | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 0  | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 1  | 2, 2 => 0  | 2, 3 => -1 | 2, 4 => -1
  knockoutMap := Matrix.of fun j k ↦ match j, k with
    | 0, 0 => 1 | 1, 0 => 1 | 2, 0 => 1 | 3, 1 => 1 | 4, 2 => 1 | _, _ => 0
  vLower := fun _ ↦ 0
  vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10 | 3 => 1 / 2 | 4 => 1 / 2
  bioIdx := 1; substrateIdx := 0; productIdx := 2; oxygenIdx := 0
  strongAcids := ∅; strongBases := ∅; vBioWT := 1 / 2

private lemma outcomeBNet_stoich_rows {v : Fin 5 → ℝ} (h : outcomeBNet.stoich *ᵥ v = 0) :
    v 0 - v 1 - v 2 = 0 ∧ v 1 - v 2 = 0 ∧ v 1 - v 3 - v 4 = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeBNet, Pi.zero_apply,
    Matrix.of_apply] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma outcomeBNet_km (w : Fin 3 → ℝ) (j : Fin 5) :
    (outcomeBNet.knockoutMap *ᵥ w) j =
      match j with | 0 => w 0 | 1 => w 0 | 2 => w 0 | 3 => w 1 | 4 => w 2 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, outcomeBNet]

private lemma outcomeBNet_fbaOptimal (y : Fin 3 → ℝ) (hy0 : y 0 = 1) (hy34 : y 1 = 1 ∨ y 2 = 1)
    (v : Fin 5 → ℝ) (hv0 : v 0 = 1) (hv1 : v 1 = 1 / 2) (hv2 : v 2 = 1 / 2)
    (hv3 : v 3 = if y 1 = 1 then 1 / 2 else 0) (hv4 : v 4 = if y 1 = 1 then 0 else 1 / 2)
    (hyBin : Optimization.IsBinaryVec y)
      : IsFBAPrimalOptimal outcomeBNet sampleStrainParams y v := by
  have hvFeas : IsFBAPrimalFeasible outcomeBNet sampleStrainParams y v := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, by change (1 / 10 : ℝ) * (1 / 2) ≤ v 1; linarith, fun j ↦ ?_⟩
    · fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeBNet,
        Pi.zero_apply, Matrix.of_apply]
      · linarith [hv0, hv1, hv2]
      · linarith [hv1, hv2]
      · rcases eq_or_ne (y 1) 1 with h1 | h1 <;> simp [hv1, hv3, hv4, h1]
    · rw [lowerFluxBound_apply, upperFluxBound_apply, outcomeBNet_km,
        show outcomeBNet.vLower j = 0 from rfl]
      fin_cases j
      · change 0 * y 0 ≤ v 0 ∧ v 0 ≤ 10 * y 0; exact ⟨by linarith [hv0], by linarith [hv0, hy0]⟩
      · change 0 * y 0 ≤ v 1 ∧ v 1 ≤ (1 / 2) * y 0
        exact ⟨by linarith [hv1], by linarith [hv1, hy0]⟩
      · change 0 * y 0 ≤ v 2 ∧ v 2 ≤ 10 * y 0; exact ⟨by linarith [hv2], by linarith [hv2, hy0]⟩
      · change 0 * y 1 ≤ v 3 ∧ v 3 ≤ (1 / 2) * y 1
        rcases hyBin 1 with h1 | h1 <;> simp [hv3, h1]
      · change 0 * y 2 ≤ v 4 ∧ v 4 ≤ (1 / 2) * y 2
        rcases hyBin 1 with h1 | h1
        · have hy2nn := (hyBin.isUnitIntervalVec 2).1
          have hy2 : y 2 = 1 := hy34.resolve_left (by linarith)
          simp [hv4, h1, hy2]
        · have hy2nn := (hyBin.isUnitIntervalVec 2).1
          simp [hv4, h1, hy2nn]
  refine ⟨hvFeas, fun v' hv' ↦ ?_⟩
  have h1 := hv'.le_upper 1
  rw [upperFluxBound_apply, outcomeBNet_km, hy0, show outcomeBNet.vUpper 1 = 1 / 2 from rfl,
    mul_one] at h1
  rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeBNet.bioIdx = 1 from rfl]; linarith

/-- **Table 2 Outcome `(B)` unconditional constructive witness**: on `outcomeBNet` with two
symmetric parallel precursor pathways (`r = 3, 4`), `y = ![1, 1, 0]` is `OptKnock`-optimal and
both Stage 2 and `SimulKnockReactor` attain the identical optimal hourly cost, while
`![1, 0, 1] ≠ ![1, 1, 0]` also achieves `SimulKnockReactor` optimality. -/
theorem exists_outcomeB_unconditional :
    ∃ (net : MetabolicNetwork (Fin 3) (Fin 5) (Fin 3)) (sp : StrainParams)
      (bp : BioreactorParams) (y : Fin 3 → ℝ),
      IsPhysicalStrainParams sp ∧ IsPhysicalBioreactorParams bp ∧
        (∀ j k, Optimization.IsBinary (net.knockoutMap j k)) ∧
        (∀ j, 0 ≤ net.vLower j ∧ net.vLower j ≤ net.vUpper j) ∧ 0 < net.vBioWT ∧
        HasSequentialComparisonOutcome net sp bp y .outcomeB := by
  let yB : Fin 3 → ℝ := ![1, 1, 0]; let yBAlt : Fin 3 → ℝ := ![1, 0, 1]
  let vB : Fin 5 → ℝ := ![1, 1 / 2, 1 / 2, 1 / 2, 0]
  let vBAlt : Fin 5 → ℝ := ![1, 1 / 2, 1 / 2, 0, 1 / 2]
  have hyBBin : Optimization.IsBinaryVec yB :=
    fun k ↦ by fin_cases k <;> simp [yB, Optimization.isBinary_iff]
  have hyBAltBin : Optimization.IsBinaryVec yBAlt :=
    fun k ↦ by fin_cases k <;> simp [yBAlt, Optimization.isBinary_iff]
  have hyBCnt : knockoutCount yB ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_apply, Fin.sum_univ_three, show sampleStrainParams.maxKnockouts = 1 from rfl]
    norm_num [yB]
  have hyBAltCnt : knockoutCount yBAlt ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_apply, Fin.sum_univ_three, show sampleStrainParams.maxKnockouts = 1 from rfl]
    norm_num [yBAlt]
  have hvBFBA := outcomeBNet_fbaOptimal yB rfl (.inl rfl) vB rfl rfl rfl (by simp [yB, vB])
    (by simp [yB, vB]) hyBBin
  have hvBAltFBA := outcomeBNet_fbaOptimal yBAlt rfl (.inr rfl) vBAlt rfl rfl rfl
    (by simp [yBAlt, vBAlt]) (by simp [yBAlt, vBAlt]) hyBAltBin
  have hOK : IsOptKnockOptimal outcomeBNet sampleStrainParams yB vB := by
    refine ⟨⟨hyBBin, hyBCnt, hvBFBA⟩, fun y' v' hv' ↦ ?_⟩
    have hf := hv'.isFBAPrimalOptimal.isFBAPrimalFeasible
    have h1 := hf.le_upper 1; have ⟨_, hst1, _⟩ := outcomeBNet_stoich_rows hf.stoich_eq
    have hy0 := (hv'.isBinaryVec.isUnitIntervalVec 0).2
    rw [upperFluxBound_apply, outcomeBNet_km, show outcomeBNet.vUpper 1 = 1 / 2 from rfl] at h1
    rw [optKnockObj_apply, optKnockObj_apply, show outcomeBNet.productIdx = 2 from rfl]
    change v' 2 ≤ 1 / 2; nlinarith
  have hO2Pos : ∀ (y' : Fin 3 → ℝ) (v' : Fin 5 → ℝ), Optimization.IsBinaryVec y' →
      knockoutCount y' ≤ (sampleStrainParams.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal outcomeBNet sampleStrainParams y' v' → 0 < v' outcomeBNet.oxygenIdx := by
    intro y' v' _ _ hvOpt
    have hf := hvOpt.isFBAPrimalFeasible; have ⟨hst0, _⟩ := outcomeBNet_stoich_rows hf.stoich_eq
    have hBio := hf.bio_ge; have hv2 := hf.lower_le 2
    rw [lowerFluxBound_apply, show outcomeBNet.vLower 2 = 0 from rfl, zero_mul] at hv2
    change (1 / 10 : ℝ) * (1 / 2) ≤ v' 1 at hBio; change 0 < v' 0; linarith
  have hFeas₀ := mkVars_feasible outcomeBNet yB vB (1 / 2) (1 / 2) 1 1 hyBBin hyBCnt
    rfl rfl rfl rfl le_rfl (by norm_num) rfl (by norm_num) le_rfl (by norm_num) rfl rfl hvBFBA
  obtain ⟨vS, hvS⟩ :=
    sample_stage2Opt rfl (fun v hv ↦ hO2Pos yB v hyBBin hyBCnt hv) ⟨_, rfl, hFeas₀⟩
  obtain ⟨vM, hvM⟩ := sample_simOpt rfl hO2Pos ⟨_, hFeas₀⟩
  have hMFlux : vM.flux 0 = 1 ∧ vM.flux 1 = 1 / 2 ∧ vM.flux 2 = 1 / 2 := by
    have hf := hvM.isSimulKnockReactorFeasible.isFBAPrimalOptimal.isFBAPrimalFeasible
    have h0up := hf.le_upper 0; rw [upperFluxBound_apply, outcomeBNet_km] at h0up
    have ⟨hst0, hst1, _⟩ := outcomeBNet_stoich_rows hf.stoich_eq
    have hv2 := hf.lower_le 2
    rw [lowerFluxBound_apply, show outcomeBNet.vLower 2 = 0 from rfl, zero_mul] at hv2
    have hBioPos : 0 < vM.flux 1 := hvM.isSimulKnockReactorFeasible.bio_pos
    have hy0 : vM.knockouts 0 = 1 :=
      (hvM.isSimulKnockReactorFeasible.isBinaryVec 0).eq_one_of_ne_zero fun hz ↦ by
        rw [hz, mul_zero] at h0up; linarith
    have hyCnt := hvM.isSimulKnockReactorFeasible.knockoutCount_le
    rw [knockoutCount_apply, Fin.sum_univ_three, hy0,
      show sampleStrainParams.maxKnockouts = 1 from rfl] at hyCnt
    have hy12 : vM.knockouts 1 = 1 ∨ vM.knockouts 2 = 1 := by
      rcases hvM.isSimulKnockReactorFeasible.isBinaryVec 1 with h1 | h1
      · right
        exact (hvM.isSimulKnockReactorFeasible.isBinaryVec 2).eq_one_of_ne_zero fun h2 ↦ by
          rw [h1, h2] at hyCnt; norm_num at hyCnt
      · exact .inl h1
    let vCmp : Fin 5 → ℝ := ![1, 1 / 2, 1 / 2,
      if vM.knockouts 1 = 1 then 1 / 2 else 0, if vM.knockouts 1 = 1 then 0 else 1 / 2]
    have hGe := hvM.isSimulKnockReactorFeasible.isFBAPrimalOptimal.le_fbaPrimalObj
      (outcomeBNet_fbaOptimal vM.knockouts hy0 hy12 vCmp rfl rfl rfl (by simp [vCmp])
        (by simp [vCmp]) hvM.isSimulKnockReactorFeasible.isBinaryVec).isFBAPrimalFeasible
    have h1up := hf.le_upper 1
    rw [upperFluxBound_apply, outcomeBNet_km, hy0, show outcomeBNet.vUpper 1 = 1 / 2 from rfl,
      mul_one] at h1up
    rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeBNet.bioIdx = 1 from rfl] at hGe
    have h1eq : vM.flux 1 = 1 / 2 := le_antisymm h1up (by simpa [vCmp] using hGe)
    exact ⟨by linarith, h1eq, by linarith⟩
  let vM_S : BioreactorVars (Fin 5) (Fin 3) := { vM with knockouts := yB, flux := vB }
  let vM_Alt : BioreactorVars (Fin 5) (Fin 3) := { vM with knockouts := yBAlt, flux := vBAlt }
  have hvB1 : vB outcomeBNet.bioIdx = vM.flux outcomeBNet.bioIdx := by
    change (1 / 2 : ℝ) = vM.flux 1; exact hMFlux.2.1.symm
  have hvB0 : vB outcomeBNet.substrateIdx = vM.flux outcomeBNet.substrateIdx := by
    change (1 : ℝ) = vM.flux 0; exact hMFlux.1.symm
  have hvB2 : vB outcomeBNet.productIdx = vM.flux outcomeBNet.productIdx := by
    change (1 / 2 : ℝ) = vM.flux 2; exact hMFlux.2.2.symm
  have hvBO2 : vB outcomeBNet.oxygenIdx = vM.flux outcomeBNet.oxygenIdx := by
    change (1 : ℝ) = vM.flux 0; exact hMFlux.1.symm
  have hvA1 : vBAlt outcomeBNet.bioIdx = vM.flux outcomeBNet.bioIdx := by
    change (1 / 2 : ℝ) = vM.flux 1; exact hMFlux.2.1.symm
  have hvA0 : vBAlt outcomeBNet.substrateIdx = vM.flux outcomeBNet.substrateIdx := by
    change (1 : ℝ) = vM.flux 0; exact hMFlux.1.symm
  have hvA2 : vBAlt outcomeBNet.productIdx = vM.flux outcomeBNet.productIdx := by
    change (1 / 2 : ℝ) = vM.flux 2; exact hMFlux.2.2.symm
  have hvAO2 : vBAlt outcomeBNet.oxygenIdx = vM.flux outcomeBNet.oxygenIdx := by
    change (1 : ℝ) = vM.flux 0; exact hMFlux.1.symm
  have hMSFeas :
      IsSequentialStage2Feasible outcomeBNet sampleStrainParams sampleBioreactorParams yB vM_S :=
    ⟨rfl, transport_feas_zeroIon hvM.isSimulKnockReactorFeasible rfl rfl rfl rfl hyBBin hyBCnt
      hvB1 hvB0 hvB2 hvBO2 hvBFBA⟩
  have hMAltFeas := transport_feas_zeroIon hvM.isSimulKnockReactorFeasible rfl rfl rfl rfl hyBAltBin
    hyBAltCnt hvA1 hvA0 hvA2 hvAO2 hvBAltFBA
  have hCostEq : hourlyCost sampleBioreactorParams vM_Alt =
    hourlyCost sampleBioreactorParams vS := by
    have h1 : hourlyCost sampleBioreactorParams vM_Alt = hourlyCost sampleBioreactorParams vM := rfl
    have h2 : hourlyCost sampleBioreactorParams vM_S = hourlyCost sampleBioreactorParams vM := rfl
    linarith [hvS.le_hourlyCost hMSFeas, hvM.le_hourlyCost hvS.isSimulKnockReactorFeasible]
  have hMAltOpt :
      IsSimulKnockReactorOptimal outcomeBNet sampleStrainParams sampleBioreactorParams vM_Alt :=
    ⟨hMAltFeas, fun vars' h' ↦ by
      have h1 : hourlyCost sampleBioreactorParams vM_Alt = hourlyCost sampleBioreactorParams vM :=
        rfl
      rw [h1]
      exact hvM.le_hourlyCost h'⟩
  have hNe : vM_Alt.knockouts ≠ yB := fun h ↦ by
    have h1 := congrFun h 1
    simp [vM_Alt, yBAlt, yB] at h1
  exact ⟨outcomeBNet, sampleStrainParams, sampleBioreactorParams, yB,
    isPhysicalStrainParams_sample, isPhysicalBioreactorParams_sample,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [outcomeBNet, Optimization.isBinary_iff],
    fun j ↦ by fin_cases j <;> norm_num [outcomeBNet],
    by norm_num [outcomeBNet],
    ⟨_, hOK⟩, vS, vM_Alt, hvS, hMAltOpt, hNe, hCostEq⟩

/-- Non-degenerate 3-metabolite, 5-reaction, 2-knockout network with a high-substrate/aeration
auxiliary pathway (`r = 3`) exhibiting Table 2 Outcome `(C)`. -/
noncomputable def outcomeCNet : MetabolicNetwork (Fin 3) (Fin 5) (Fin 2) where
  stoich := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => -200 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 0    | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 1  | 2, 2 => 0  | 2, 3 => -1   | 2, 4 => -1
  knockoutMap := Matrix.of fun j k ↦ match j, k with
    | 0, 0 => 1 | 1, 0 => 1 | 2, 0 => 1 | 3, 1 => 1 | 4, 0 => 1 | _, _ => 0
  vLower := fun _ ↦ 0
  vUpper := fun j ↦ match j with | 0 => 100 | 1 => 1 | 2 => 1 | 3 => 1 / 10 | 4 => 1 / 2
  bioIdx := 1; substrateIdx := 0; productIdx := 2; oxygenIdx := 0
  strongAcids := ∅; strongBases := ∅; vBioWT := 1 / 2

private lemma outcomeCNet_stoich_rows {v : Fin 5 → ℝ} (h : outcomeCNet.stoich *ᵥ v = 0) :
    v 0 - v 1 - v 2 - 200 * v 3 = 0 ∧ v 1 - v 2 = 0 ∧ v 1 - v 3 - v 4 = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeCNet, Pi.zero_apply,
    Matrix.of_apply] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma outcomeCNet_km (w : Fin 2 → ℝ) (j : Fin 5) :
    (outcomeCNet.knockoutMap *ᵥ w) j =
      match j with | 0 => w 0 | 1 => w 0 | 2 => w 0 | 3 => w 1 | 4 => w 0 := by
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, outcomeCNet]

/-- **Table 2 Outcome `(C)` unconditional constructive witness**: on `outcomeCNet` with a
high-substrate/aeration auxiliary pathway (`r = 3`), `OptKnock` uniquely keeps `r = 3` active
(`y = fun _ ↦ 1`, `v_P = 3/5 > 1/2`), whereas `SimulKnockReactor` knocks out `r = 3`
(`![1, 0]`) for strictly lower hourly cost (`< 10 < 12`). -/
theorem exists_outcomeC_unconditional :
    ∃ (net : MetabolicNetwork (Fin 3) (Fin 5) (Fin 2)) (sp : StrainParams)
      (bp : BioreactorParams) (y : Fin 2 → ℝ),
      IsPhysicalStrainParams sp ∧ IsPhysicalBioreactorParams bp ∧
        (∀ j k, Optimization.IsBinary (net.knockoutMap j k)) ∧
        (∀ j, 0 ≤ net.vLower j ∧ net.vLower j ≤ net.vUpper j) ∧ 0 < net.vBioWT ∧
        HasSequentialComparisonOutcome net sp bp y .outcomeC := by
  let yOK : Fin 2 → ℝ := fun _ ↦ 1; let vOK : Fin 5 → ℝ := ![106 / 5, 3 / 5, 3 / 5, 1 / 10, 1 / 2]
  let ySim : Fin 2 → ℝ := ![1, 0]; let vSim : Fin 5 → ℝ := ![1, 1 / 2, 1 / 2, 0, 1 / 2]
  have hyOKBin : Optimization.IsBinaryVec yOK := fun _ ↦ Optimization.isBinary_one
  have hyOKCnt : knockoutCount yOK ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num
  have hySimBin : Optimization.IsBinaryVec ySim :=
    fun k ↦ by fin_cases k <;> simp [ySim, Optimization.isBinary_iff]
  have hySimCnt : knockoutCount ySim ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_apply, Fin.sum_univ_two, show sampleStrainParams.maxKnockouts = 1 from rfl]
    norm_num [ySim]
  have hvOKFeas : IsFBAPrimalFeasible outcomeCNet sampleStrainParams yOK vOK := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ by fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeCNet, vOK],
      by change (1 / 10 : ℝ) * (1 / 2) ≤ 3 / 5; norm_num, fun j ↦ ?_⟩
    rw [lowerFluxBound_apply, upperFluxBound_apply, outcomeCNet_km,
      show outcomeCNet.vLower j = 0 from rfl]
    fin_cases j <;> norm_num [outcomeCNet, yOK, vOK]
  have hvOKFBA : IsFBAPrimalOptimal outcomeCNet sampleStrainParams yOK vOK := by
    refine ⟨hvOKFeas, fun v' hv' ↦ ?_⟩
    have ⟨_, _, hst2⟩ := outcomeCNet_stoich_rows hv'.stoich_eq
    have h3 := hv'.le_upper 3; have h4 := hv'.le_upper 4
    rw [upperFluxBound_apply, outcomeCNet_km] at h3 h4
    change v' 3 ≤ (1 / 10 : ℝ) * 1 at h3; change v' 4 ≤ (1 / 2 : ℝ) * 1 at h4
    rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeCNet.bioIdx = 1 from rfl]
    change v' 1 ≤ 3 / 5; linarith
  have hOK : IsOptKnockOptimal outcomeCNet sampleStrainParams yOK vOK := by
    refine ⟨⟨hyOKBin, hyOKCnt, hvOKFBA⟩, fun y' v' hv' ↦ ?_⟩
    have hf := hv'.isFBAPrimalOptimal.isFBAPrimalFeasible
    have ⟨_, hst1, hst2⟩ := outcomeCNet_stoich_rows hf.stoich_eq
    have h3 := hf.le_upper 3; have h4 := hf.le_upper 4
    rw [upperFluxBound_apply, outcomeCNet_km] at h3 h4
    have hy0 := (hv'.isBinaryVec.isUnitIntervalVec 0).2
    have hy1 := (hv'.isBinaryVec.isUnitIntervalVec 1).2
    change v' 3 ≤ (1 / 10 : ℝ) * y' 1 at h3; change v' 4 ≤ (1 / 2 : ℝ) * y' 0 at h4
    rw [optKnockObj_apply, optKnockObj_apply, show outcomeCNet.productIdx = 2 from rfl]
    change v' 2 ≤ 3 / 5; nlinarith
  have hvSimFBA : IsFBAPrimalOptimal outcomeCNet sampleStrainParams ySim vSim := by
    refine ⟨?_, fun v' hv' ↦ ?_⟩
    · rw [isFBAPrimalFeasible_iff]
      refine ⟨funext fun i ↦ by fin_cases i <;>
          norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeCNet, vSim],
        by change (1 / 10 : ℝ) * (1 / 2) ≤ 1 / 2; norm_num, fun j ↦ ?_⟩
      rw [lowerFluxBound_apply, upperFluxBound_apply, outcomeCNet_km,
        show outcomeCNet.vLower j = 0 from rfl]
      fin_cases j <;> norm_num [outcomeCNet, ySim, vSim]
    · have ⟨_, _, hst2⟩ := outcomeCNet_stoich_rows hv'.stoich_eq
      have h3 := hv'.le_upper 3; have h4 := hv'.le_upper 4
      rw [upperFluxBound_apply, outcomeCNet_km] at h3 h4
      have h3' : v' 3 ≤ 0 := by simpa [outcomeCNet, ySim] using h3
      have h4' : v' 4 ≤ 1 / 2 := by simpa [outcomeCNet, ySim] using h4
      rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeCNet.bioIdx = 1 from rfl]
      change v' 1 ≤ 1 / 2; linarith
  have hO2Pos : ∀ (y' : Fin 2 → ℝ) (v' : Fin 5 → ℝ), Optimization.IsBinaryVec y' →
      knockoutCount y' ≤ (sampleStrainParams.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal outcomeCNet sampleStrainParams y' v' → 0 < v' outcomeCNet.oxygenIdx := by
    intro y' v' _ _ hvOpt
    have hf := hvOpt.isFBAPrimalFeasible; have ⟨hst0, _⟩ := outcomeCNet_stoich_rows hf.stoich_eq
    have hBio := hf.bio_ge; have hv2 := hf.lower_le 2; have hv3 := hf.lower_le 3
    rw [lowerFluxBound_apply, show outcomeCNet.vLower 2 = 0 from rfl, zero_mul] at hv2
    rw [lowerFluxBound_apply, show outcomeCNet.vLower 3 = 0 from rfl, zero_mul] at hv3
    change (1 / 10 : ℝ) * (1 / 2) ≤ v' 1 at hBio; change 0 < v' 0; linarith
  have hFeasOK := mkVars_feasible outcomeCNet yOK vOK (3 / 5) (3 / 5) (106 / 5) (106 / 5)
    hyOKBin hyOKCnt rfl rfl rfl rfl (by norm_num) le_rfl rfl (by norm_num) (by norm_num)
      (by norm_num)
    rfl rfl hvOKFBA
  have hFeasSim := mkVars_feasible outcomeCNet ySim vSim (1 / 2) (1 / 2) 1 1
    hySimBin hySimCnt rfl rfl rfl rfl le_rfl (by norm_num) rfl (by norm_num) le_rfl (by norm_num)
    rfl rfl hvSimFBA
  have hCostSimLt := mkVars_cost_lt_ten outcomeCNet ySim vSim rfl rfl
  obtain ⟨vS, hvS⟩ :=
    sample_stage2Opt rfl (fun v hv ↦ hO2Pos yOK v hyOKBin hyOKCnt hv) ⟨_, rfl, hFeasOK⟩
  obtain ⟨vM, hvM⟩ := sample_simOpt rfl hO2Pos ⟨_, hFeasSim⟩
  have hSFlux : vS.flux 0 = 106 / 5 ∧ vS.flux 1 = 3 / 5 ∧ vS.flux 2 = 3 / 5 := by
    have hfm := hvS.isSimulKnockReactorFeasible; have hf :=
      hfm.isFBAPrimalOptimal.isFBAPrimalFeasible
    have hGe := hfm.isFBAPrimalOptimal.le_fbaPrimalObj (hvS.knockouts_eq ▸ hvOKFeas)
    rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeCNet.bioIdx = 1 from rfl] at hGe
    have ⟨hst0, hst1, hst2⟩ := outcomeCNet_stoich_rows hf.stoich_eq
    have h3 := hf.le_upper 3; have h4 := hf.le_upper 4
    rw [upperFluxBound_apply, outcomeCNet_km, hvS.knockouts_eq] at h3 h4
    change vS.flux 3 ≤ (1 / 10 : ℝ) * 1 at h3; change vS.flux 4 ≤ (1 / 2 : ℝ) * 1 at h4
    change (3 / 5 : ℝ) ≤ vS.flux 1 at hGe; exact ⟨by linarith, by linarith, by linarith⟩
  have hCostSGe : 12 ≤ hourlyCost sampleBioreactorParams vS := by
    let bp := sampleBioreactorParams
    have hbp := isPhysicalBioreactorParams_sample; have hsp := isPhysicalStrainParams_sample
    have hfm := hvS.isSimulKnockReactorFeasible
    have hcBioPos : 0 < vS.cBio := by
      have hbalP := hfm.product_mass_balance
      change vS.flux 2 * (23 / 500 : ℝ) * vS.cBio - vS.cP * vS.flux 1 = 0 at hbalP
      rw [hSFlux.2.1, hSFlux.2.2] at hbalP; nlinarith [hfm.cP_pos]
    have hcPEq : vS.cP = (23 / 500 : ℝ) * vS.cBio := by
      have hbalP := hfm.product_mass_balance
      change vS.flux 2 * (23 / 500 : ℝ) * vS.cBio - vS.cP * vS.flux 1 = 0 at hbalP
      rw [hSFlux.2.1, hSFlux.2.2] at hbalP; linarith
    have hOurPos : 0 < vS.our := by
      rw [hfm.isAerationEquations.our_eq]; change 0 < vS.flux 0 * 32 * vS.cBio / 1000
      rw [hSFlux.1]; positivity
    have hMonod := monodSubstrateConc_nonneg hsp.monodConstant_pos.le hfm.bio_pos.le
      hfm.bio_lt_vBioMax
    have hcSFeedGe : (106 / 3 : ℝ) * (9 / 50 : ℝ) * vS.cBio ≤ vS.cSFeed := by
      have hbalS := hfm.substrate_mass_balance
      change -vS.flux 0 * (9 / 50 : ℝ) * vS.cBio + vS.flux 1 * (vS.cSFeed -
        monodSubstrateConc sampleStrainParams.monodConstant vS.vBioMax
          (vS.flux outcomeCNet.bioIdx)) = 0 at hbalS
      rw [hSFlux.1, hSFlux.2.1] at hbalS; nlinarith
    have hMatS : 12 ≤ vS.vFlowOut * (bp.costS * vS.cSFeed) := by
      have hvFlowEq : vS.vFlowOut = 1000 / (8400 * ((23 / 500 : ℝ) * vS.cBio)) := by
        rw [hfm.isReactorSizingEquations.vFlowOut_eq, hcPEq]; rfl
      have h1 : (1000 / (8400 * ((23 / 500 : ℝ) * vS.cBio))) *
          ((79 / 100 : ℝ) * ((106 / 3 : ℝ) * (9 / 50 : ℝ) * vS.cBio)) ≤
          vS.vFlowOut * (bp.costS * vS.cSFeed) := by
        rw [hvFlowEq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcSFeedGe
          hbp.costS_nonneg) (by positivity)
      have h2 : (1000 / (8400 * ((23 / 500 : ℝ) * vS.cBio))) *
          ((79 / 100 : ℝ) * ((106 / 3 : ℝ) * (9 / 50 : ℝ) * vS.cBio)) = 4187 / 322 := by
        field_simp [hcBioPos.ne']; ring
      linarith
    have hPCNn := hfm.pCompress_nonneg hbp hOurPos.le
    have hRest1 : 0 ≤ (vS.numReactors : ℝ) *
        ((vS.costReactor + vS.costCompress) / (bp.tAnnual * bp.tAmortization) +
          (vS.mDotCooling / bp.rhoCooling) * bp.costCooling +
          bp.costPower * (vS.pCompress + vS.pAgitation + vS.pCooling)) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (div_nonneg (add_nonneg
        (hfm.isCapexEquations.costReactor_nonneg hbp.costReactorRef_pos.le hbp.vRRef_pos)
        (hfm.isCapexEquations.costCompress_nonneg hPCNn))
        (mul_pos hbp.tAnnual_pos hbp.tAmortization_pos).le) (mul_nonneg (div_nonneg
        (hfm.mDotCooling_pos hbp hOurPos).le hbp.rhoCooling_pos.le) hbp.costCooling_nonneg))
        (mul_nonneg hbp.costPower_nonneg (add_nonneg (add_nonneg hPCNn hfm.pAgitation_nonneg)
          (hfm.pCooling_nonneg hbp hOurPos))))
    have hRest2 : 0 ≤ vS.vFlowOut *
        (bp.costAcid * bp.molarMassAcid * vS.cAcid + bp.costBase * bp.molarMassBase * vS.cBase) :=
      mul_nonneg (hfm.vFlowOut_pos hbp).le (add_nonneg (mul_nonneg (mul_nonneg hbp.costAcid_nonneg
        hbp.molarMassAcid_pos.le) hfm.cAcid_nonneg) (mul_nonneg (mul_nonneg hbp.costBase_nonneg
        hbp.molarMassBase_pos.le) hfm.cBase_nonneg))
    rw [hourlyCost_apply]; linarith
  have hCostLt : hourlyCost sampleBioreactorParams vM < hourlyCost sampleBioreactorParams vS :=
    lt_of_le_of_lt (hvM.le_hourlyCost hFeasSim) (by linarith)
  exact ⟨outcomeCNet, sampleStrainParams, sampleBioreactorParams, yOK,
    isPhysicalStrainParams_sample, isPhysicalBioreactorParams_sample,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [outcomeCNet, Optimization.isBinary_iff],
    fun j ↦ by fin_cases j <;> norm_num [outcomeCNet],
    by norm_num [outcomeCNet],
    ⟨_, hOK⟩, vS, vM, hvS, hvM,
    not_same_knockouts_of_strict_cost_improvement hvM.isSimulKnockReactorFeasible hvS hCostLt,
      hCostLt⟩

private lemma growth_exceeds_vBioOpt_contradiction {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {vars : BioreactorVars R KO} {vRef : R → ℝ}
    (hFeas : IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars)
    (hvRef : IsFBAPrimalFeasible net sampleStrainParams vars.knockouts vRef)
    (hge1 : 1 ≤ vRef net.bioIdx) : False := by
  have hGe := hFeas.isFBAPrimalOptimal.le_fbaPrimalObj hvRef
  rw [fbaPrimalObj_apply, fbaPrimalObj_apply] at hGe
  have hvMax := (hFeas.isPHControlEquations.vBioMax_pos_and_le_vBioOpt
    isPhysicalStrainParams_sample isPhysicalBioreactorParams_sample).2
  linarith [hFeas.bio_lt_vBioMax, show sampleStrainParams.vBioOpt = 73 / 100 from rfl]

/-- Non-degenerate 3-metabolite, 5-reaction, 2-knockout network with a growth-boosting pathway
whose `OptKnock` optimum exceeds `vBioOpt` while knockout makes `SimulKnockReactor` feasible
(Table 2 Outcome `(D)`). -/
noncomputable def outcomeDNet : MetabolicNetwork (Fin 3) (Fin 5) (Fin 2) :=
  { outcomeCNet with
    stoich := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0  | 0, 4 => 0
      | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 0  | 1, 4 => 0
      | 2, 0 => 0 | 2, 1 => 1  | 2, 2 => 0  | 2, 3 => -1 | 2, 4 => -1
    vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 | 2 => 10 | 3 => 1 / 2 | 4 => 1 / 2
    vBioWT := 1 }

private lemma outcomeDNet_stoich_rows {v : Fin 5 → ℝ} (h : outcomeDNet.stoich *ᵥ v = 0) :
    v 0 - v 1 - v 2 = 0 ∧ v 1 - v 2 = 0 ∧ v 1 - v 3 - v 4 = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeDNet, Pi.zero_apply,
    Matrix.of_apply] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Table 2 Outcome `(D)` unconditional constructive witness with binary `{0, 1}`
`knockoutMap`**: on `outcomeDNet`, `OptKnock` selects `fun _ ↦ 1` (`v_bio = 1 > 73/100`, making
Stage 2 infeasible), while `SimulKnockReactor` knocks out the growth-boosting pathway (`![1, 0]`,
`v_bio = 1/2`) and is feasible. -/
theorem exists_outcomeD_unconditional :
    ∃ (net : MetabolicNetwork (Fin 3) (Fin 5) (Fin 2)) (sp : StrainParams)
      (bp : BioreactorParams) (y : Fin 2 → ℝ),
      IsPhysicalStrainParams sp ∧ IsPhysicalBioreactorParams bp ∧
        (∀ j k, Optimization.IsBinary (net.knockoutMap j k)) ∧
        (∀ j, 0 ≤ net.vLower j ∧ net.vLower j ≤ net.vUpper j) ∧ 0 < net.vBioWT ∧
        HasSequentialComparisonOutcome net sp bp y .outcomeD := by
  let yOK : Fin 2 → ℝ := fun _ ↦ 1; let vOK : Fin 5 → ℝ := ![2, 1, 1, 1 / 2, 1 / 2]
  let ySim : Fin 2 → ℝ := ![1, 0]; let vSim : Fin 5 → ℝ := ![1, 1 / 2, 1 / 2, 0, 1 / 2]
  have hBinKM : ∀ j k, Optimization.IsBinary (outcomeDNet.knockoutMap j k) := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [outcomeDNet, outcomeCNet, Optimization.isBinary_iff]
  have hyOKBin : Optimization.IsBinaryVec yOK := fun _ ↦ Optimization.isBinary_one
  have hyOKCnt : knockoutCount yOK ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_ones, show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num
  have hySimBin : Optimization.IsBinaryVec ySim :=
    fun k ↦ by fin_cases k <;> simp [ySim, Optimization.isBinary_iff]
  have hySimCnt : knockoutCount ySim ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_apply, Fin.sum_univ_two, show sampleStrainParams.maxKnockouts = 1 from rfl]
    norm_num [ySim]
  have hvOKFeas : IsFBAPrimalFeasible outcomeDNet sampleStrainParams yOK vOK := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ by fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeDNet, vOK],
      by change (1 / 10 : ℝ) * 1 ≤ 1; norm_num, fun j ↦ ?_⟩
    rw [lowerFluxBound_apply, upperFluxBound_apply,
      show outcomeDNet.knockoutMap = outcomeCNet.knockoutMap from rfl, outcomeCNet_km,
      show outcomeDNet.vLower j = 0 from rfl]
    fin_cases j <;> norm_num [outcomeDNet, yOK, vOK]
  have hOK : IsOptKnockOptimal outcomeDNet sampleStrainParams yOK vOK := by
    refine ⟨⟨hyOKBin, hyOKCnt, hvOKFeas, fun v' hv' ↦ ?_⟩, fun y' v' hv' ↦ ?_⟩
    · have ⟨_, _, hst2⟩ := outcomeDNet_stoich_rows hv'.stoich_eq
      have h3 := hv'.le_upper 3; have h4 := hv'.le_upper 4
      rw [upperFluxBound_apply, show outcomeDNet.knockoutMap = outcomeCNet.knockoutMap from rfl,
        outcomeCNet_km] at h3 h4
      change v' 3 ≤ (1 / 2 : ℝ) * 1 at h3; change v' 4 ≤ (1 / 2 : ℝ) * 1 at h4
      rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeDNet.bioIdx = 1 from rfl]
      change v' 1 ≤ 1; linarith
    · have hf := hv'.isFBAPrimalOptimal.isFBAPrimalFeasible
      have ⟨_, hst1, hst2⟩ := outcomeDNet_stoich_rows hf.stoich_eq
      have h3 := hf.le_upper 3; have h4 := hf.le_upper 4
      rw [upperFluxBound_apply, show outcomeDNet.knockoutMap = outcomeCNet.knockoutMap from rfl,
        outcomeCNet_km] at h3 h4
      have hy0 := (hv'.isBinaryVec.isUnitIntervalVec 0).2
      have hy1 := (hv'.isBinaryVec.isUnitIntervalVec 1).2
      change v' 3 ≤ (1 / 2 : ℝ) * y' 1 at h3; change v' 4 ≤ (1 / 2 : ℝ) * y' 0 at h4
      rw [optKnockObj_apply, optKnockObj_apply, show outcomeDNet.productIdx = 2 from rfl]
      change v' 2 ≤ 1; nlinarith
  have hvSimFBA : IsFBAPrimalOptimal outcomeDNet sampleStrainParams ySim vSim := by
    refine ⟨?_, fun v' hv' ↦ ?_⟩
    · rw [isFBAPrimalFeasible_iff]
      refine ⟨funext fun i ↦ by fin_cases i <;>
          norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, outcomeDNet, vSim],
        by change (1 / 10 : ℝ) * 1 ≤ 1 / 2; norm_num, fun j ↦ ?_⟩
      rw [lowerFluxBound_apply, upperFluxBound_apply,
        show outcomeDNet.knockoutMap = outcomeCNet.knockoutMap from rfl, outcomeCNet_km,
        show outcomeDNet.vLower j = 0 from rfl]
      fin_cases j <;> norm_num [outcomeDNet, ySim, vSim]
    · have ⟨_, _, hst2⟩ := outcomeDNet_stoich_rows hv'.stoich_eq
      have h3 := hv'.le_upper 3; have h4 := hv'.le_upper 4
      rw [upperFluxBound_apply, show outcomeDNet.knockoutMap = outcomeCNet.knockoutMap from rfl,
        outcomeCNet_km] at h3 h4
      have h3' : v' 3 ≤ 0 := by simpa [outcomeDNet, ySim] using h3
      have h4' : v' 4 ≤ 1 / 2 := by simpa [outcomeDNet, ySim] using h4
      rw [fbaPrimalObj_apply, fbaPrimalObj_apply, show outcomeDNet.bioIdx = 1 from rfl]
      change v' 1 ≤ 1 / 2; linarith
  have hFeasSim := mkVars_feasible outcomeDNet ySim vSim (1 / 2) (1 / 2) 1 1 hySimBin
    hySimCnt rfl rfl rfl rfl le_rfl (by norm_num) rfl (by norm_num) le_rfl (by norm_num)
    rfl rfl hvSimFBA
  exact ⟨outcomeDNet, sampleStrainParams, sampleBioreactorParams, yOK,
    isPhysicalStrainParams_sample, isPhysicalBioreactorParams_sample, hBinKM,
    fun j ↦ by fin_cases j <;> norm_num [outcomeDNet, outcomeCNet],
    by norm_num [outcomeDNet],
    ⟨_, hOK⟩,
    fun ⟨_, hko, hF⟩ ↦ growth_exceeds_vBioOpt_contradiction hF (by rwa [hko]) le_rfl, _, hFeasSim⟩

/-- **Table 2 Outcome `(E)` constructive witness**: on unmodified `sampleNetwork` under
`sampleStrainParams` and `sampleBioreactorParams`, `OptKnock` selects `fun _ ↦ 1`, while both
Stage 2 of the sequential approach and `SimulKnockReactor` are infeasible. -/
theorem exists_outcomeE_sampleNetwork :
    HasSequentialComparisonOutcome sampleNetwork sampleStrainParams sampleBioreactorParams
      (fun _ ↦ 1) .outcomeE := by
  have hOK :=
    sample_optKnockOptimal (vUp1 := 1) (vWT := 1) (by norm_num) (by norm_num) (by norm_num)
  have hNoSim : ¬ ∃ varsSim, IsSimulKnockReactorFeasible sampleNetwork sampleStrainParams
      sampleBioreactorParams varsSim := fun ⟨_, h⟩ ↦
    growth_exceeds_vBioOpt_contradiction h
      (sampleStoich_knockouts_eq_ones h rfl rfl rfl ▸
        hOK.isOptKnockFeasible.isFBAPrimalOptimal.isFBAPrimalFeasible) le_rfl
  exact ⟨⟨_, hOK⟩, fun ⟨_, _, hFeas⟩ ↦ hNoSim ⟨_, hFeas⟩, hNoSim⟩

end SequentialWitnesses

end Papers.arxiv_2507_10128
