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

public import Papers.arxiv_2507_10128.SimulKnockReactor

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Optimality of `SimulKnockReactor` and Fixed-Knockout Subproblems

Compactness-based global existence of optimal operating points for the combined bilevel
`SimulKnockReactor` formulation, its Stage-2 continuous-integer subproblem at fixed strain
knockouts, and its single-level strong-duality reformulation under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_10128.exists_isSimulKnockReactorOptimal_fixed_knockouts_of_feasible`
- `Papers.arxiv_2507_10128.exists_isSimulKnockReactorOptimal_of_feasible`
- `Papers.arxiv_2507_10128.exists_isSimulKnockReactorSingleLevelOptimal_of_feasible`
-/

@[expose] public section

open Filter

open scoped Matrix Topology

namespace Papers.arxiv_2507_10128

section CompactnessHelpers

private lemma vRRef_le_vRUpper {bp : BioreactorParams} (h : IsPhysicalBioreactorParams bp) :
    bp.vRRef ≤ bp.vRUpper :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_sep_and {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) {P Q : X → Prop}
    (hP : IsClosed {x ∈ s | P x}) (hQ : IsClosed {x ∈ s | Q x}) :
    IsCompact {x ∈ s | P x ∧ Q x} := by
  have hEq : {x ∈ s | P x ∧ Q x} = {x ∈ s | P x} ∩ {x ∈ s | Q x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hEq]
  exact hs.of_isClosed_subset (hP.inter hQ) fun _ hx ↦ hx.1.1

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma cube_rpow_one_third {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

private lemma diameter_eq_rpow_vCulture {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hSize : IsReactorSizingEquations net bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hDiam : 0 < vars.diameter) :
    vars.diameter = (vars.vCulture / (Real.pi / 4 * bp.aspectRatio)) ^ (1 / 3 : ℝ) := by
  have hvC : vars.vCulture / (Real.pi / 4 * bp.aspectRatio) = vars.diameter ^ 3 := by
    rw [hSize.vCulture_eq, hSize.heightCulture_eq]
    field_simp [Real.pi_pos.ne', hbp.aspectRatio_pos.ne']
  rw [hvC, cube_rpow_one_third hDiam.le]

private lemma superficialVel_eq_mul_diameter {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hSize : IsReactorSizingEquations net bp vars)
    (hAer : IsAerationEquations net bp vars) (hDiam : 0 < vars.diameter) :
    vars.superficialVel =
      (vars.our * bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600)) * vars.diameter := by
  have hAreaNe : vars.crossArea ≠ 0 := by rw [hAer.crossArea_eq]; positivity
  rw [hAer.superficialVel_eq, hAer.vFlowAir_eq, hAer.vFlowO2_eq, hSize.vCulture_eq,
    hSize.heightCulture_eq, ← hAer.crossArea_eq]
  field_simp [hAreaNe]

private lemma epsGas_eq_of_isAerationEquations {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hAer : IsAerationEquations net bp vars) (hbp : IsPhysicalBioreactorParams bp)
    (hpAg : 0 ≤ vars.pAgitation) (hvCult : 0 < vars.vCulture)
    (hkLa : 0 < vars.kLa) (huS : 0 < vars.superficialVel) :
    vars.epsGas =
      ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ) * 500 ^ (29 / 70 : ℝ)) *
        vars.kLa ^ (29 / 70 : ℝ) * vars.superficialVel ^ (181 / 350 : ℝ) := by
  let pv : ℝ := 1000 * vars.pAgitation / vars.vCulture
  have hpv : 0 ≤ pv := div_nonneg (mul_nonneg (by norm_num) hpAg) hvCult.le
  have h500 : 500 * vars.kLa = pv ^ (7 / 10 : ℝ) * vars.superficialVel ^ (1 / 5 : ℝ) := by
    rw [hAer.kLa_eq]; dsimp [pv]; ring
  have hCoupled : pv ^ (29 / 100 : ℝ) * vars.superficialVel ^ (29 / 350 : ℝ) =
      500 ^ (29 / 70 : ℝ) * vars.kLa ^ (29 / 70 : ℝ) := by
    have h := congrArg (fun x : ℝ ↦ x ^ (29 / 70 : ℝ)) h500
    rw [Real.mul_rpow (by norm_num) hkLa.le,
      Real.mul_rpow (Real.rpow_nonneg hpv _) (Real.rpow_nonneg huS.le _),
      ← Real.rpow_mul hpv, ← Real.rpow_mul huS.le] at h
    norm_num at h
    exact h.symm
  have hDiv : 1000 * vars.pAgitation / (vars.vCulture * bp.rhoCulture) = pv / bp.rhoCulture := by
    dsimp [pv]; rw [div_div]
  rw [hAer.epsGas_corr_eq, hDiv, Real.div_rpow hpv hbp.rhoCulture_pos.le,
    show (3 / 5 : ℝ) = 29 / 350 + 181 / 350 by norm_num, Real.rpow_add huS]
  calc (28 / 25 : ℝ) * (pv ^ (29 / 100 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ)) *
        (vars.superficialVel ^ (29 / 350 : ℝ) * vars.superficialVel ^ (181 / 350 : ℝ))
      = ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ)) *
          (pv ^ (29 / 100 : ℝ) * vars.superficialVel ^ (29 / 350 : ℝ)) *
          vars.superficialVel ^ (181 / 350 : ℝ) := by ring
    _ = ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ)) *
          (500 ^ (29 / 70 : ℝ) * vars.kLa ^ (29 / 70 : ℝ)) *
          vars.superficialVel ^ (181 / 350 : ℝ) := by rw [hCoupled]
    _ = ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ) * 500 ^ (29 / 70 : ℝ)) *
          vars.kLa ^ (29 / 70 : ℝ) * vars.superficialVel ^ (181 / 350 : ℝ) := by ring

private lemma one_sub_epsGas_eq {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (hSize : IsReactorSizingEquations net bp vars)
    (hAer : IsAerationEquations net bp vars)
    (hvCult : 0 < vars.vCulture) (hvGas : 0 ≤ vars.vGas) (hBeta : bp.beta ≠ 0) :
    1 - vars.epsGas = bp.beta * vars.vCulture / vars.vReactor := by
  have hDen : vars.vGas + vars.vCulture ≠ 0 := (add_pos_of_nonneg_of_pos hvGas hvCult).ne'
  rw [hAer.epsGas_vol_eq, hSize.vReactor_eq]
  field_simp [hDen, hBeta]
  ring

private lemma cBio_pos_and_product_pos {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {vars : BioreactorVars R KO}
    (h : IsSimulKnockReactorFeasible net sp bp vars) (hsp : IsPhysicalStrainParams sp) :
    0 < vars.cBio ∧ 0 < vars.flux net.productIdx := by
  have hProd : 0 < vars.flux net.productIdx * sp.molarMassProduct * vars.cBio := by
    have hb := h.product_mass_balance
    have hPos : 0 < vars.cP * vars.flux net.bioIdx := mul_pos h.cP_pos h.bio_pos
    linarith
  have hcBio : 0 < vars.cBio := by
    rcases eq_or_lt_of_le h.cBio_nonneg with h0 | hPos
    · rw [← h0, mul_zero] at hProd; exact False.elim (lt_irrefl 0 hProd)
    · exact hPos
  have hvP : 0 < vars.flux net.productIdx :=
    pos_of_mul_pos_left (pos_of_mul_pos_left hProd hcBio.le) hsp.molarMassProduct_pos.le
  exact ⟨hcBio, hvP⟩

private lemma fbaOptimalSet_isCompact {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v₀ : R → ℝ}
    (hv₀ : IsFBAPrimalOptimal net sp y v₀) :
    IsCompact {v : R → ℝ | IsFBAPrimalOptimal net sp y v} := by
  classical
  let box : Set (R → ℝ) :=
    Set.univ.pi (fun j : R ↦ Set.Icc (lowerFluxBound net y j) (upperFluxBound net y j))
  have hBox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hStoich : IsClosed (⋂ i : M, {v : R → ℝ | (net.stoich *ᵥ v) i = 0}) := by
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    simpa [Matrix.mulVec, dotProduct] using
      continuous_finset_sum' Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hBio : IsClosed {v : R → ℝ | v net.bioIdx = v₀ net.bioIdx} :=
    isClosed_eq (continuous_apply net.bioIdx) continuous_const
  have hEq : {v : R → ℝ | IsFBAPrimalOptimal net sp y v} =
      box ∩ ((⋂ i : M, {v : R → ℝ | (net.stoich *ᵥ v) i = 0}) ∩
        {v : R → ℝ | v net.bioIdx = v₀ net.bioIdx}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, box, Set.mem_univ_pi,
      Set.mem_Icc]
    refine ⟨fun hv ↦ ⟨fun j ↦ ⟨hv.isFBAPrimalFeasible.lower_le j,
        hv.isFBAPrimalFeasible.le_upper j⟩,
      fun i ↦ congrFun hv.isFBAPrimalFeasible.stoich_eq i,
      le_antisymm (hv₀.le_fbaPrimalObj hv.isFBAPrimalFeasible)
        (hv.le_fbaPrimalObj hv₀.isFBAPrimalFeasible)⟩, ?_⟩
    rintro ⟨hBounds, hSt, hBioEq⟩
    have hvFeas : IsFBAPrimalFeasible net sp y v :=
      ⟨funext hSt, hBioEq ▸ hv₀.isFBAPrimalFeasible.bio_ge, hBounds⟩
    refine ⟨hvFeas, fun v' hv' ↦ ?_⟩
    have hLe := hv₀.le_fbaPrimalObj hv'
    rwa [fbaPrimalObj_apply, fbaPrimalObj_apply, hBioEq]
  rw [hEq]
  exact hBox.inter_right (hStoich.inter hBio)

private lemma exists_vO2Min_of_fbaOptimal {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v₀ : R → ℝ}
    (hv₀ : IsFBAPrimalOptimal net sp y v₀)
    (hO2Pos : ∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx) :
    ∃ vO2Min : ℝ, 0 < vO2Min ∧
      ∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v → vO2Min ≤ v net.oxygenIdx := by
  let F : Set (R → ℝ) := {v : R → ℝ | IsFBAPrimalOptimal net sp y v}
  obtain ⟨vMin, hvMin, hIsMin⟩ := (fbaOptimalSet_isCompact hv₀).exists_isMinOn ⟨v₀, hv₀⟩
    (continuous_apply net.oxygenIdx).continuousOn
  exact ⟨vMin net.oxygenIdx, hO2Pos vMin hvMin, fun v hv ↦ hIsMin hv⟩

end CompactnessHelpers

section Parameterization

private noncomputable def buildBioreactorVars {M R KO : Type*}
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (bp : BioreactorParams)
    (y : KO → ℝ) (nR : ℕ) (x : (R → ℝ) × ℝ × ℝ × ℝ) : BioreactorVars R KO :=
  let v := x.1
  let cBio := x.2.1
  let cAcid := x.2.2.1
  let cBase := x.2.2.2
  let vBio := v net.bioIdx
  let cHPlus := coherentCHPlusBalance net vBio cBio cAcid cBase v
  let pH := -Real.logb 10 cHPlus
  let gamma := cpmFactor bp.pHMin bp.pHMax bp.pHOpt pH
  let vBioMax := sp.vBioOpt * gamma
  let cP := v net.productIdx * sp.molarMassProduct * cBio / vBio
  let cSFeed := monodSubstrateConc sp.monodConstant vBioMax vBio +
    v net.substrateIdx * sp.molarMassSubstrate * cBio / vBio
  let vFlowOut := bp.annualProdCapacity / (bp.tAnnual * cP)
  let vCulture := vFlowOut / ((nR : ℝ) * vBio)
  let diameter := (vCulture / (Real.pi / 4 * bp.aspectRatio)) ^ (1 / 3 : ℝ)
  let heightCulture := bp.aspectRatio * diameter
  let crossArea := Real.pi / 4 * diameter ^ 2
  let our := v net.oxygenIdx * bp.molarMassO2 * cBio / 1000
  let otr := our
  let vFlowO2 := our * vCulture / bp.rhoO2
  let vFlowAir := vFlowO2 / (21 / 100 : ℝ)
  let superficialVel := vFlowAir / (3600 * crossArea)
  let kLa := our / (3600 * (1 - bp.phi) * bp.cO2Equil)
  let pAgitation := (vCulture / 1000) *
    (500 * kLa / superficialVel ^ (1 / 5 : ℝ)) ^ (10 / 7 : ℝ)
  let pCompress := compressorPowerFromVolFlow bp vFlowAir
  let epsGas := (28 / 25 : ℝ) *
    (1000 * pAgitation / (vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
    superficialVel ^ (3 / 5 : ℝ)
  let vGas := epsGas * vCulture / (1 - epsGas)
  let heightGas := vGas / crossArea
  let vReactor := bp.beta * (vCulture + vGas)
  let qAgitation := pAgitation
  let qMet := 1000 * bp.delta * (our * vCulture / bp.molarMassO2)
  let qTotal := qAgitation + qMet
  let mDotCooling := 3600000 * qTotal / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))
  let pCooling := mDotCooling * bp.gravity * (heightCulture + heightGas) /
    (3600000 * bp.etaPump)
  let costReactor := bp.costReactorRef * (max vReactor bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ)
  let costCompress := 5840 * pCompress ^ (41 / 50 : ℝ)
  { knockouts := y
    cSFeed := cSFeed
    cP := cP
    cBio := cBio
    flux := v
    cAcid := cAcid
    cBase := cBase
    cHPlus := cHPlus
    pH := pH
    gamma := gamma
    vBioMax := vBioMax
    vFlowOut := vFlowOut
    vCulture := vCulture
    vGas := vGas
    vReactor := vReactor
    diameter := diameter
    heightCulture := heightCulture
    heightGas := heightGas
    numReactors := nR
    our := our
    otr := otr
    vFlowO2 := vFlowO2
    vFlowAir := vFlowAir
    kLa := kLa
    superficialVel := superficialVel
    crossArea := crossArea
    epsGas := epsGas
    pAgitation := pAgitation
    pCompress := pCompress
    qTotal := qTotal
    qAgitation := qAgitation
    qMet := qMet
    mDotCooling := mDotCooling
    pCooling := pCooling
    costReactor := costReactor
    costCompress := costCompress }

private lemma buildBioreactorVars_pH_bounds {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {y : KO → ℝ} {nR : ℕ} {x : (R → ℝ) × ℝ × ℝ × ℝ}
    (hcHPlusLower : (10 : ℝ) ^ (-bp.pHUpper) ≤ (buildBioreactorVars net sp bp y nR x).cHPlus)
    (hcHPlusUpper : (buildBioreactorVars net sp bp y nR x).cHPlus ≤ (10 : ℝ) ^ (-bp.pHLower)) :
    0 < (buildBioreactorVars net sp bp y nR x).cHPlus ∧
      bp.pHLower ≤ (buildBioreactorVars net sp bp y nR x).pH ∧
      (buildBioreactorVars net sp bp y nR x).pH ≤ bp.pHUpper := by
  let vars := buildBioreactorVars net sp bp y nR x
  have h10Pos : (0 : ℝ) < 10 := by norm_num
  have hLog10Pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hcHPlusPos : 0 < vars.cHPlus :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h10Pos (-bp.pHUpper)) hcHPlusLower
  have hpHLower : bp.pHLower ≤ vars.pH := by
    have hLogLe : Real.log vars.cHPlus ≤ (-bp.pHLower) * Real.log 10 := by
      rw [← Real.log_rpow h10Pos (-bp.pHLower)]
      exact Real.log_le_log hcHPlusPos hcHPlusUpper
    have hDiv : Real.logb 10 vars.cHPlus ≤ -bp.pHLower := by
      rw [Real.logb, div_le_iff₀ hLog10Pos]
      exact hLogLe
    change bp.pHLower ≤ -Real.logb 10 vars.cHPlus
    linarith
  have hpHUpper : vars.pH ≤ bp.pHUpper := by
    have hLogLe : (-bp.pHUpper) * Real.log 10 ≤ Real.log vars.cHPlus := by
      rw [← Real.log_rpow h10Pos (-bp.pHUpper)]
      exact Real.log_le_log (Real.rpow_pos_of_pos h10Pos (-bp.pHUpper)) hcHPlusLower
    have hDiv : -bp.pHUpper ≤ Real.logb 10 vars.cHPlus := by
      rw [Real.logb, le_div_iff₀ hLog10Pos]
      exact hLogLe
    change -Real.logb 10 vars.cHPlus ≤ bp.pHUpper
    linarith
  exact ⟨hcHPlusPos, hpHLower, hpHUpper⟩

private lemma buildBioreactorVars_feasible {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {y : KO → ℝ} {nR : ℕ} {x : (R → ℝ) × ℝ × ℝ × ℝ}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hyBin : Optimization.IsBinaryVec y)
    (hyCount : knockoutCount y ≤ (sp.maxKnockouts : ℝ))
    (hnR1 : 1 ≤ nR) (hnR2 : nR ≤ bp.nRUpper)
    (hvOpt : IsFBAPrimalOptimal net sp y x.1)
    (hvBioPos : 0 < x.1 net.bioIdx) (hvProdPos : 0 < x.1 net.productIdx)
    (hvO2Pos : 0 < x.1 net.oxygenIdx) (hcBioPos : 0 < x.2.1)
    (hcAcidNonneg : 0 ≤ x.2.2.1) (hcBaseNonneg : 0 ≤ x.2.2.2)
    (hcHPlusLower : (10 : ℝ) ^ (-bp.pHUpper) ≤ (buildBioreactorVars net sp bp y nR x).cHPlus)
    (hcHPlusUpper : (buildBioreactorVars net sp bp y nR x).cHPlus ≤ (10 : ℝ) ^ (-bp.pHLower))
    (hvBioLt : x.1 net.bioIdx < (buildBioreactorVars net sp bp y nR x).vBioMax)
    (hcSFeedNonneg : 0 ≤ (buildBioreactorVars net sp bp y nR x).cSFeed)
    (hEpsLt : (buildBioreactorVars net sp bp y nR x).epsGas < 1)
    (hvReactorLe : (buildBioreactorVars net sp bp y nR x).vReactor ≤ bp.vRUpper) :
    IsSimulKnockReactorFeasible net sp bp (buildBioreactorVars net sp bp y nR x) ∧
      0 < (buildBioreactorVars net sp bp y nR x).our := by
  let vars := buildBioreactorVars net sp bp y nR x
  obtain ⟨hcHPlusPos, hpHLower, hpHUpper⟩ :=
    buildBioreactorVars_pH_bounds hcHPlusLower hcHPlusUpper
  have hcPPos : 0 < vars.cP :=
    div_pos (mul_pos (mul_pos hvProdPos hsp.molarMassProduct_pos) hcBioPos) hvBioPos
  have hvFlowOutPos : 0 < vars.vFlowOut :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hcPPos)
  have hnRPos : (0 : ℝ) < (nR : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hnR1)
  have hvCulturePos : 0 < vars.vCulture :=
    div_pos hvFlowOutPos (mul_pos hnRPos hvBioPos)
  have hcGeomPos : 0 < Real.pi / 4 * bp.aspectRatio :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) hbp.aspectRatio_pos
  have hDiamPos : 0 < vars.diameter :=
    Real.rpow_pos_of_pos (div_pos hvCulturePos hcGeomPos) _
  have hAreaPos : 0 < vars.crossArea :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos hDiamPos)
  have hOurPos : 0 < vars.our :=
    div_pos (mul_pos (mul_pos hvO2Pos hbp.molarMassO2_pos) hcBioPos) (by norm_num)
  have hvFlowO2Pos : 0 < vars.vFlowO2 := div_pos (mul_pos hOurPos hvCulturePos) hbp.rhoO2_pos
  have hvFlowAirPos : 0 < vars.vFlowAir := div_pos hvFlowO2Pos (by norm_num)
  have huSPos : 0 < vars.superficialVel :=
    div_pos hvFlowAirPos (mul_pos (by norm_num) hAreaPos)
  have hkLaPos : 0 < vars.kLa :=
    div_pos hOurPos (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos)
  have hBasePos : 0 < 500 * vars.kLa / vars.superficialVel ^ (1 / 5 : ℝ) :=
    div_pos (mul_pos (by norm_num) hkLaPos) (Real.rpow_pos_of_pos huSPos _)
  have hpAgPos : 0 < vars.pAgitation :=
    mul_pos (div_pos hvCulturePos (by norm_num)) (Real.rpow_pos_of_pos hBasePos _)
  have hEpsNonneg : 0 ≤ vars.epsGas := by
    change 0 ≤ (28 / 25 : ℝ) *
      (1000 * vars.pAgitation / (vars.vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
      vars.superficialVel ^ (3 / 5 : ℝ)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hpAgPos.le)
        (mul_pos hvCulturePos hbp.rhoCulture_pos).le) _))
      (Real.rpow_nonneg huSPos.le _)
  have hOneSubEpsPos : 0 < 1 - vars.epsGas := sub_pos.mpr hEpsLt
  have hvGasNonneg : 0 ≤ vars.vGas :=
    div_nonneg (mul_nonneg hEpsNonneg hvCulturePos.le) hOneSubEpsPos.le
  have hSubBal : -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio +
      vars.flux net.bioIdx *
        (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux net.bioIdx)) =
      0 := by
    change -x.1 net.substrateIdx * sp.molarMassSubstrate * x.2.1 + x.1 net.bioIdx *
      (monodSubstrateConc sp.monodConstant vars.vBioMax (x.1 net.bioIdx) +
        x.1 net.substrateIdx * sp.molarMassSubstrate * x.2.1 / x.1 net.bioIdx -
        monodSubstrateConc sp.monodConstant vars.vBioMax (x.1 net.bioIdx)) = 0
    field_simp [hvBioPos.ne']
    ring
  have hProdBal : vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 := by
    change x.1 net.productIdx * sp.molarMassProduct * x.2.1 -
      (x.1 net.productIdx * sp.molarMassProduct * x.2.1 / x.1 net.bioIdx) * x.1 net.bioIdx = 0
    field_simp [hvBioPos.ne']
    ring
  have hCapex : IsCapexEquations bp vars := ⟨rfl, rfl⟩
  have hSizing : IsReactorSizingEquations net bp vars := by
    refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
    · change (vars.vFlowOut / ((nR : ℝ) * x.1 net.bioIdx)) * (nR : ℝ) =
        vars.vFlowOut / x.1 net.bioIdx
      field_simp [hnRPos.ne', hvBioPos.ne']
    · change vars.vCulture = Real.pi / 4 * vars.diameter ^ 2 * (bp.aspectRatio * vars.diameter)
      have hCube : vars.diameter ^ 3 = vars.vCulture / (Real.pi / 4 * bp.aspectRatio) :=
        rpow_one_third_cube (div_pos hvCulturePos hcGeomPos).le
      calc vars.vCulture
          = (Real.pi / 4 * bp.aspectRatio) * (vars.vCulture / (Real.pi / 4 * bp.aspectRatio)) := by
            field_simp [Real.pi_pos.ne', hbp.aspectRatio_pos.ne']
        _ = (Real.pi / 4 * bp.aspectRatio) * vars.diameter ^ 3 := by rw [hCube]
        _ = Real.pi / 4 * vars.diameter ^ 2 * (bp.aspectRatio * vars.diameter) := by ring
    · change vars.vGas = vars.crossArea * (vars.vGas / vars.crossArea)
      field_simp [hAreaPos.ne']
  have hPH : IsPHControlEquations net sp bp vars :=
    ⟨⟨hcHPlusPos, rfl⟩, rfl, rfl, rfl, hpHLower, hpHUpper⟩
  have hAer : IsAerationEquations net bp vars := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl⟩
    · change vars.our =
        3600 * (vars.our / (3600 * (1 - bp.phi) * bp.cO2Equil)) * (1 - bp.phi) * bp.cO2Equil
      field_simp [hbp.one_sub_phi_pos.ne', hbp.cO2Equil_pos.ne']
    · have hRatio : 1000 * vars.pAgitation / vars.vCulture =
          (500 * vars.kLa / vars.superficialVel ^ (1 / 5 : ℝ)) ^ (10 / 7 : ℝ) := by
        change 1000 * ((vars.vCulture / 1000) *
          (500 * vars.kLa / vars.superficialVel ^ (1 / 5 : ℝ)) ^ (10 / 7 : ℝ)) / vars.vCulture = _
        field_simp [hvCulturePos.ne']
      rw [hRatio, ← Real.rpow_mul hBasePos.le]
      norm_num
      field_simp [huSPos.ne']
    · have hDenPos : 0 < vars.vGas + vars.vCulture :=
        add_pos_of_nonneg_of_pos hvGasNonneg hvCulturePos
      change vars.epsGas = (vars.epsGas * vars.vCulture / (1 - vars.epsGas)) /
        ((vars.epsGas * vars.vCulture / (1 - vars.epsGas)) + vars.vCulture)
      field_simp [hOneSubEpsPos.ne', hDenPos.ne']
      ring
  have hCool : IsCoolingEquations bp vars := by
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    change vars.qTotal =
      (3600000 * vars.qTotal / (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))) *
        bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000
    field_simp [hbp.cPHeat_pos.ne', hbp.tCoolingOut_sub_tCoolingIn_pos.ne']
  exact ⟨⟨hyBin, hyCount, hcSFeedNonneg, hcPPos, hcBioPos.le, hcAcidNonneg, hcBaseNonneg,
      hvBioPos, hvBioLt, hpAgPos.le, hDiamPos, hvGasNonneg, hEpsLt, hnR1, hnR2, hvReactorLe,
      hSubBal, hProdBal, hCapex, hSizing, hPH, hAer, hCool, hvOpt⟩, hOurPos⟩

private lemma eq_buildBioreactorVars_of_feasible {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {vars : BioreactorVars R KO}
    (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hOurPos : 0 < vars.our) :
    let x : (R → ℝ) × ℝ × ℝ × ℝ := (vars.flux, vars.cBio, vars.cAcid, vars.cBase)
    let vars' := buildBioreactorVars net sp bp vars.knockouts vars.numReactors x
    vars'.cHPlus = vars.cHPlus ∧
      vars'.vBioMax = vars.vBioMax ∧
      vars'.cSFeed = vars.cSFeed ∧
      vars'.epsGas = vars.epsGas ∧
      vars'.vReactor = vars.vReactor := by
  intro x vars'
  have ph := h.isPHControlEquations
  have rs := h.isReactorSizingEquations
  have ae := h.isAerationEquations
  obtain ⟨_, _⟩ := cBio_pos_and_product_pos h hsp
  have hnRPos : (0 : ℝ) < (vars.numReactors : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h.one_le_numReactors)
  have hcHPlus : vars'.cHPlus = vars.cHPlus := ph.cHPlus_eq.symm
  have hpH : vars'.pH = vars.pH := by
    change -Real.logb 10 vars'.cHPlus = vars.pH
    rw [hcHPlus, ph.pHDefEq.pH_eq]
  have hGamma : vars'.gamma = vars.gamma := by
    change cpmFactor bp.pHMin bp.pHMax bp.pHOpt vars'.pH = vars.gamma
    rw [hpH, ph.gamma_eq]
  have hvBioMax : vars'.vBioMax = vars.vBioMax := by
    change sp.vBioOpt * vars'.gamma = vars.vBioMax
    rw [hGamma, ph.vBioMax_eq]
  have hcP : vars'.cP = vars.cP := by
    change vars.flux net.productIdx * sp.molarMassProduct * vars.cBio / vars.flux net.bioIdx =
      vars.cP
    rw [div_eq_iff h.bio_pos.ne']
    linarith [h.product_mass_balance]
  have hcSFeed : vars'.cSFeed = vars.cSFeed := by
    change monodSubstrateConc sp.monodConstant vars'.vBioMax (vars.flux net.bioIdx) +
      vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio / vars.flux net.bioIdx =
      vars.cSFeed
    have hbal := monod_substrate_mass_balance_eq_effluent h.bio_pos h.substrate_mass_balance
    rw [hvBioMax, ← hbal]
    ring
  have hvFlowOut : vars'.vFlowOut = vars.vFlowOut := by
    change bp.annualProdCapacity / (bp.tAnnual * vars'.cP) = vars.vFlowOut
    rw [hcP, rs.vFlowOut_eq]
  have hvCulture : vars'.vCulture = vars.vCulture := by
    change vars'.vFlowOut / ((vars.numReactors : ℝ) * vars.flux net.bioIdx) = vars.vCulture
    have h1 : vars.vFlowOut = vars.vCulture * (vars.numReactors : ℝ) * vars.flux net.bioIdx := by
      rw [rs.vCulture_mul_numReactors_eq, div_mul_cancel₀ _ h.bio_pos.ne']
    rw [hvFlowOut, h1]
    field_simp [hnRPos.ne', h.bio_pos.ne']
  have hDiam : vars'.diameter = vars.diameter := by
    change (vars'.vCulture / (Real.pi / 4 * bp.aspectRatio)) ^ (1 / 3 : ℝ) = vars.diameter
    rw [hvCulture, ← diameter_eq_rpow_vCulture rs hbp h.diameter_pos]
  have hArea : vars'.crossArea = vars.crossArea := by
    change Real.pi / 4 * vars'.diameter ^ 2 = vars.crossArea
    rw [hDiam, ae.crossArea_eq]
  have hOur : vars'.our = vars.our := ae.our_eq.symm
  have hvFlowO2 : vars'.vFlowO2 = vars.vFlowO2 := by
    change vars'.our * vars'.vCulture / bp.rhoO2 = vars.vFlowO2
    rw [hOur, hvCulture, ae.vFlowO2_eq]
  have hvFlowAir : vars'.vFlowAir = vars.vFlowAir := by
    change vars'.vFlowO2 / (21 / 100 : ℝ) = vars.vFlowAir
    rw [hvFlowO2, ae.vFlowAir_eq]
  have huS : vars'.superficialVel = vars.superficialVel := by
    change vars'.vFlowAir / (3600 * vars'.crossArea) = vars.superficialVel
    rw [hvFlowAir, hArea, ae.superficialVel_eq]
  have hkLa : vars'.kLa = vars.kLa := by
    change vars'.our / (3600 * (1 - bp.phi) * bp.cO2Equil) = vars.kLa
    rw [hOur, ← ae.otr_eq_our, ae.otr_eq_kLa]
    field_simp [hbp.one_sub_phi_pos.ne', hbp.cO2Equil_pos.ne']
  have hvCultPos : 0 < vars.vCulture := h.vCulture_pos hbp
  have huSPos : 0 < vars.superficialVel := by
    rw [superficialVel_eq_mul_diameter rs ae h.diameter_pos]
    exact mul_pos (div_pos (mul_pos hOurPos hbp.aspectRatio_pos)
      (mul_pos (mul_pos hbp.rhoO2_pos (by norm_num)) (by norm_num))) h.diameter_pos
  have hpAg : vars'.pAgitation = vars.pAgitation := by
    change (vars'.vCulture / 1000) *
      (500 * vars'.kLa / vars'.superficialVel ^ (1 / 5 : ℝ)) ^ (10 / 7 : ℝ) = vars.pAgitation
    rw [hvCulture, hkLa, huS, ae.kLa_eq]
    have h500 : 500 * ((1 / 500 : ℝ) * (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) *
        vars.superficialVel ^ (1 / 5 : ℝ)) / vars.superficialVel ^ (1 / 5 : ℝ) =
        (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) := by
      field_simp [huSPos.ne']
    rw [h500, ← Real.rpow_mul (div_nonneg (mul_nonneg (by norm_num) h.pAgitation_nonneg)
      hvCultPos.le)]
    norm_num
    field_simp [hvCultPos.ne']
  have hEps : vars'.epsGas = vars.epsGas := by
    change (28 / 25 : ℝ) *
      (1000 * vars'.pAgitation / (vars'.vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
      vars'.superficialVel ^ (3 / 5 : ℝ) = vars.epsGas
    rw [hpAg, hvCulture, huS, ae.epsGas_corr_eq]
  have hvGas : vars'.vGas = vars.vGas := by
    have hOneSubPos : 0 < 1 - vars.epsGas := sub_pos.mpr h.epsGas_lt_one
    have hDenPos : 0 < vars.vGas + vars.vCulture :=
      add_pos_of_nonneg_of_pos h.vGas_nonneg hvCultPos
    change vars'.epsGas * vars'.vCulture / (1 - vars'.epsGas) = vars.vGas
    rw [hEps, hvCulture, ae.epsGas_vol_eq]
    field_simp [hOneSubPos.ne', hDenPos.ne', hvCultPos.ne']
    ring
  have hvReact : vars'.vReactor = vars.vReactor := by
    change bp.beta * (vars'.vCulture + vars'.vGas) = vars.vReactor
    rw [hvCulture, hvGas, rs.vReactor_eq]
  exact ⟨hcHPlus, hvBioMax, hcSFeed, hEps, hvReact⟩

end Parameterization

section ContinuityAndBounds

private lemma buildBioreactorVars_continuous_and_compact {M R KO : Type*}
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {y : KO → ℝ} {nR : ℕ}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hnR1 : 1 ≤ nR)
    {S₀ : Set ((R → ℝ) × ℝ × ℝ × ℝ)} (hS₀Compact : IsCompact S₀)
    (hvBioPos : ∀ x ∈ S₀, 0 < x.1 net.bioIdx)
    (hvProdPos : ∀ x ∈ S₀, 0 < x.1 net.productIdx)
    (hvO2Pos : ∀ x ∈ S₀, 0 < x.1 net.oxygenIdx)
    (hcBioPos : ∀ x ∈ S₀, 0 < x.2.1)
    {vBioGap epsMargin C : ℝ} (hvBioGapPos : 0 < vBioGap) (hepsMarginPos : 0 < epsMargin) :
    let vars := buildBioreactorVars net sp bp y nR
    let S₁ := {x ∈ S₀ | (10 : ℝ) ^ (-bp.pHUpper) ≤ (vars x).cHPlus ∧
      (vars x).cHPlus ≤ (10 : ℝ) ^ (-bp.pHLower)}
    let S₂ := {x ∈ S₁ | x.1 net.bioIdx + vBioGap ≤ (vars x).vBioMax}
    let S₃ := {x ∈ S₂ | 0 ≤ (vars x).cSFeed ∧ (vars x).epsGas ≤ 1 - epsMargin}
    let K := {x ∈ S₃ | (vars x).vReactor ≤ bp.vRUpper ∧ hourlyCost bp (vars x) ≤ C}
    IsCompact K ∧ ContinuousOn (fun x ↦ hourlyCost bp (vars x)) K := by
  intro vars S₁ S₂ S₃ K
  have hFst : Continuous (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦ x.1) := continuous_fst
  have hcBioCont : Continuous (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦ x.2.1) :=
    continuous_fst.comp continuous_snd
  have hcAcidCont : Continuous (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦ x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hcBaseCont : Continuous (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦ x.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hvAt : ∀ j : R, Continuous (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦ x.1 j) :=
    fun j ↦ (continuous_apply j).comp hFst
  have hcHPlusCont : ContinuousOn (fun x ↦ (vars x).cHPlus) S₀ := by
    classical
    have hIon : Continuous (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦
        (∑ i ∈ net.strongAcids, x.1 i) - ∑ i ∈ net.strongBases, x.1 i) :=
      (continuous_finset_sum' _ _ fun i _ ↦ hvAt i).sub
        (continuous_finset_sum' _ _ fun i _ ↦ hvAt i)
    have hDiv : ContinuousOn (fun x : (R → ℝ) × ℝ × ℝ × ℝ ↦ x.2.1 / x.1 net.bioIdx) S₀ :=
      hcBioCont.continuousOn.div (hvAt net.bioIdx).continuousOn
        fun x hx ↦ (hvBioPos x hx).ne'
    change ContinuousOn (fun x ↦
      (x.2.1 / x.1 net.bioIdx) *
        ((∑ i ∈ net.strongAcids, x.1 i) - ∑ i ∈ net.strongBases, x.1 i) / 1000 +
        x.2.2.1 - x.2.2.2) S₀
    exact (((hDiv.mul hIon.continuousOn).div_const 1000).add hcAcidCont.continuousOn).sub
      hcBaseCont.continuousOn
  have hS₁Compact : IsCompact S₁ := isCompact_sep_and hS₀Compact
    (hS₀Compact.isClosed.isClosed_le continuousOn_const hcHPlusCont)
    (hS₀Compact.isClosed.isClosed_le hcHPlusCont continuousOn_const)
  have hS₁Sub : S₁ ⊆ S₀ := fun _ hx ↦ hx.1
  have hpHCont : ContinuousOn (fun x ↦ (vars x).pH) S₁ := by
    have hcHPlusNe : ∀ x ∈ S₁, (vars x).cHPlus ≠ 0 := fun x hx ↦
      (buildBioreactorVars_pH_bounds hx.2.1 hx.2.2).1.ne'
    exact (hcHPlusCont.mono hS₁Sub).logb hcHPlusNe |>.neg
  have hGammaCont : ContinuousOn (fun x ↦ (vars x).gamma) S₁ := by
    have hDenNe : ∀ x ∈ S₁,
        cpmDenom bp.pHMin bp.pHMax bp.pHOpt ((vars x).pH) ≠ 0 := by
      intro x hx
      obtain ⟨_, hpHL, hpHU⟩ := buildBioreactorVars_pH_bounds hx.2.1 hx.2.2
      exact cpmDenom_ne_zero_of_mem_Ioo
        ⟨lt_of_lt_of_le hbp.pHMin_lt_pHLower hpHL, lt_of_le_of_lt hpHU hbp.pHUpper_lt_pHMax⟩
    exact ((hpHCont.sub continuousOn_const).mul (hpHCont.sub continuousOn_const)).div
      (((hpHCont.sub continuousOn_const).mul (hpHCont.sub continuousOn_const)).sub
        ((hpHCont.sub continuousOn_const).pow 2)) hDenNe
  have hvBioMaxCont : ContinuousOn (fun x ↦ (vars x).vBioMax) S₁ :=
    continuousOn_const.mul hGammaCont
  have hS₂Compact : IsCompact S₂ := by
    have hClosed : IsClosed S₂ :=
      hS₁Compact.isClosed.isClosed_le ((hvAt net.bioIdx).continuousOn.add continuousOn_const)
        hvBioMaxCont
    exact hS₁Compact.of_isClosed_subset hClosed fun _ hx ↦ hx.1
  have hS₂Sub : S₂ ⊆ S₀ := fun _ hx ↦ hx.1.1
  have hcPCont : ContinuousOn (fun x ↦ (vars x).cP) S₂ :=
    (((hvAt net.productIdx).continuousOn.mul continuousOn_const).mul
      hcBioCont.continuousOn).div (hvAt net.bioIdx).continuousOn
      fun x hx ↦ (hvBioPos x (hS₂Sub hx)).ne'
  have hcSFeedCont : ContinuousOn (fun x ↦ (vars x).cSFeed) S₂ := by
    have hDenNe : ∀ x ∈ S₂, (vars x).vBioMax - x.1 net.bioIdx ≠ 0 := fun x hx ↦ by
      linarith [hx.2, hvBioGapPos]
    have hMonod : ContinuousOn
        (fun x ↦ monodSubstrateConc sp.monodConstant ((vars x).vBioMax) (x.1 net.bioIdx)) S₂ :=
      (continuousOn_const.mul (hvAt net.bioIdx).continuousOn).div
        ((hvBioMaxCont.mono fun _ (hx : _ ∈ S₂) ↦ hx.1).sub (hvAt net.bioIdx).continuousOn)
        hDenNe
    have hTerm2 : ContinuousOn
        (fun x ↦ x.1 net.substrateIdx * sp.molarMassSubstrate * x.2.1 / x.1 net.bioIdx) S₂ :=
      (((hvAt net.substrateIdx).continuousOn.mul continuousOn_const).mul
        hcBioCont.continuousOn).div (hvAt net.bioIdx).continuousOn
        fun x hx ↦ (hvBioPos x (hS₂Sub hx)).ne'
    exact hMonod.add hTerm2
  have hcPPosS₂ : ∀ x ∈ S₂, 0 < (vars x).cP := fun x hx ↦
    div_pos (mul_pos (mul_pos (hvProdPos x (hS₂Sub hx)) hsp.molarMassProduct_pos)
      (hcBioPos x (hS₂Sub hx))) (hvBioPos x (hS₂Sub hx))
  have hvFlowOutCont : ContinuousOn (fun x ↦ (vars x).vFlowOut) S₂ :=
    continuousOn_const.div (continuousOn_const.mul hcPCont)
      fun x hx ↦ (mul_pos hbp.tAnnual_pos (hcPPosS₂ x hx)).ne'
  have hvFlowOutPosS₂ : ∀ x ∈ S₂, 0 < (vars x).vFlowOut := fun x hx ↦
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos (hcPPosS₂ x hx))
  have hnRPos : (0 : ℝ) < (nR : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hnR1)
  have hvCultureCont : ContinuousOn (fun x ↦ (vars x).vCulture) S₂ :=
    hvFlowOutCont.div (continuousOn_const.mul (hvAt net.bioIdx).continuousOn)
      fun x hx ↦ (mul_pos hnRPos (hvBioPos x (hS₂Sub hx))).ne'
  have hvCulturePosS₂ : ∀ x ∈ S₂, 0 < (vars x).vCulture := fun x hx ↦
    div_pos (hvFlowOutPosS₂ x hx) (mul_pos hnRPos (hvBioPos x (hS₂Sub hx)))
  have hDiamCont : ContinuousOn (fun x ↦ (vars x).diameter) S₂ :=
    (hvCultureCont.div_const _).rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hcGeomPos : 0 < Real.pi / 4 * bp.aspectRatio :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) hbp.aspectRatio_pos
  have hDiamPosS₂ : ∀ x ∈ S₂, 0 < (vars x).diameter := fun x hx ↦
    Real.rpow_pos_of_pos (div_pos (hvCulturePosS₂ x hx) hcGeomPos) _
  have hHCCont : ContinuousOn (fun x ↦ (vars x).heightCulture) S₂ :=
    continuousOn_const.mul hDiamCont
  have hAreaCont : ContinuousOn (fun x ↦ (vars x).crossArea) S₂ :=
    continuousOn_const.mul (hDiamCont.pow 2)
  have hAreaPosS₂ : ∀ x ∈ S₂, 0 < (vars x).crossArea := fun x hx ↦
    mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos (hDiamPosS₂ x hx))
  have hOurCont : ContinuousOn (fun x ↦ (vars x).our) S₂ :=
    (((hvAt net.oxygenIdx).continuousOn.mul continuousOn_const).mul
      hcBioCont.continuousOn).div_const 1000
  have hOurPosS₂ : ∀ x ∈ S₂, 0 < (vars x).our := fun x hx ↦
    div_pos (mul_pos (mul_pos (hvO2Pos x (hS₂Sub hx)) hbp.molarMassO2_pos)
      (hcBioPos x (hS₂Sub hx))) (by norm_num)
  have hvFlowO2Cont : ContinuousOn (fun x ↦ (vars x).vFlowO2) S₂ :=
    (hOurCont.mul hvCultureCont).div_const bp.rhoO2
  have hvFlowAirCont : ContinuousOn (fun x ↦ (vars x).vFlowAir) S₂ :=
    hvFlowO2Cont.div_const (21 / 100 : ℝ)
  have huSCont : ContinuousOn (fun x ↦ (vars x).superficialVel) S₂ :=
    hvFlowAirCont.div (continuousOn_const.mul hAreaCont)
      fun x hx ↦ (mul_pos (by norm_num) (hAreaPosS₂ x hx)).ne'
  have huSPosS₂ : ∀ x ∈ S₂, 0 < (vars x).superficialVel := fun x hx ↦
    div_pos (div_pos (div_pos (mul_pos (hOurPosS₂ x hx) (hvCulturePosS₂ x hx)) hbp.rhoO2_pos)
      (by norm_num)) (mul_pos (by norm_num) (hAreaPosS₂ x hx))
  have hkLaCont : ContinuousOn (fun x ↦ (vars x).kLa) S₂ :=
    hOurCont.div_const (3600 * (1 - bp.phi) * bp.cO2Equil)
  have hpAgCont : ContinuousOn (fun x ↦ (vars x).pAgitation) S₂ := by
    have hBase : ContinuousOn
        (fun x ↦ 500 * (vars x).kLa / (vars x).superficialVel ^ (1 / 5 : ℝ)) S₂ :=
      (continuousOn_const.mul hkLaCont).div
        (huSCont.rpow_const fun _ _ ↦ Or.inr (by norm_num))
        fun x hx ↦ (Real.rpow_pos_of_pos (huSPosS₂ x hx) _).ne'
    exact (hvCultureCont.div_const 1000).mul (hBase.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hpCompCont : ContinuousOn (fun x ↦ (vars x).pCompress) S₂ := by
    change ContinuousOn (fun x ↦
      (100000 / 3600000 : ℝ) * bp.p0 * (vars x).vFlowAir * (1 / bp.etaCompress) *
        (bp.alpha / (bp.alpha - 1)) *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1)) S₂
    exact ((((continuousOn_const.mul hvFlowAirCont).mul continuousOn_const).mul
      continuousOn_const).mul continuousOn_const)
  have hEpsCont : ContinuousOn (fun x ↦ (vars x).epsGas) S₂ := by
    have hRatio : ContinuousOn
        (fun x ↦ 1000 * (vars x).pAgitation / ((vars x).vCulture * bp.rhoCulture)) S₂ :=
      (continuousOn_const.mul hpAgCont).div (hvCultureCont.mul continuousOn_const)
        fun x hx ↦ (mul_pos (hvCulturePosS₂ x hx) hbp.rhoCulture_pos).ne'
    exact (continuousOn_const.mul (hRatio.rpow_const fun _ _ ↦ Or.inr (by norm_num))).mul
      (huSCont.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hS₃Compact : IsCompact S₃ := isCompact_sep_and hS₂Compact
    (hS₂Compact.isClosed.isClosed_le continuousOn_const hcSFeedCont)
    (hS₂Compact.isClosed.isClosed_le hEpsCont continuousOn_const)
  have hS₃Sub : S₃ ⊆ S₂ := fun _ hx ↦ hx.1
  have hvGasCont : ContinuousOn (fun x ↦ (vars x).vGas) S₃ := by
    have hDenNe : ∀ x ∈ S₃, 1 - (vars x).epsGas ≠ 0 := fun x hx ↦ by
      linarith [hx.2.2, hepsMarginPos]
    exact ((hEpsCont.mono hS₃Sub).mul (hvCultureCont.mono hS₃Sub)).div
      (continuousOn_const.sub (hEpsCont.mono hS₃Sub)) hDenNe
  have hHGCont : ContinuousOn (fun x ↦ (vars x).heightGas) S₃ :=
    hvGasCont.div (hAreaCont.mono hS₃Sub) fun x hx ↦ (hAreaPosS₂ x (hS₃Sub hx)).ne'
  have hvReactCont : ContinuousOn (fun x ↦ (vars x).vReactor) S₃ :=
    continuousOn_const.mul ((hvCultureCont.mono hS₃Sub).add hvGasCont)
  have hQMetCont : ContinuousOn (fun x ↦ (vars x).qMet) S₃ :=
    continuousOn_const.mul
      (((hOurCont.mono hS₃Sub).mul (hvCultureCont.mono hS₃Sub)).div_const bp.molarMassO2)
  have hQTotalCont : ContinuousOn (fun x ↦ (vars x).qTotal) S₃ :=
    (hpAgCont.mono hS₃Sub).add hQMetCont
  have hmDotCont : ContinuousOn (fun x ↦ (vars x).mDotCooling) S₃ :=
    (continuousOn_const.mul hQTotalCont).div_const (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn))
  have hpCoolCont : ContinuousOn (fun x ↦ (vars x).pCooling) S₃ :=
    ((hmDotCont.mul continuousOn_const).mul
      ((hHCCont.mono hS₃Sub).add hHGCont)).div_const (3600000 * bp.etaPump)
  have hcReactCont : ContinuousOn (fun x ↦ (vars x).costReactor) S₃ :=
    continuousOn_const.mul
      (((hvReactCont.sup continuousOn_const).div_const bp.vRRef).rpow_const
        fun _ _ ↦ Or.inr (by norm_num))
  have hcCompCont : ContinuousOn (fun x ↦ (vars x).costCompress) S₃ :=
    continuousOn_const.mul ((hpCompCont.mono hS₃Sub).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hCostCont : ContinuousOn (fun x ↦ hourlyCost bp (vars x)) S₃ := by
    simp only [hourlyCost_apply]
    have hUnit : ContinuousOn (fun x ↦ ((nR : ℝ)) *
        (((vars x).costReactor + (vars x).costCompress) / (bp.tAnnual * bp.tAmortization) +
          ((vars x).mDotCooling / bp.rhoCooling) * bp.costCooling +
          bp.costPower * ((vars x).pCompress + (vars x).pAgitation + (vars x).pCooling))) S₃ :=
      continuousOn_const.mul
        ((((hcReactCont.add hcCompCont).div_const _).add
          ((hmDotCont.div_const _).mul continuousOn_const)).add
          (continuousOn_const.mul
            (((hpCompCont.mono hS₃Sub).add (hpAgCont.mono hS₃Sub)).add hpCoolCont)))
    have hMat : ContinuousOn (fun x ↦ (vars x).vFlowOut *
        (bp.costS * (vars x).cSFeed + bp.costAcid * bp.molarMassAcid * (vars x).cAcid +
          bp.costBase * bp.molarMassBase * (vars x).cBase)) S₃ :=
      (hvFlowOutCont.mono hS₃Sub).mul
        (((continuousOn_const.mul (hcSFeedCont.mono hS₃Sub)).add
          (continuousOn_const.mul (hcAcidCont.continuousOn.mono (fun _ hx ↦ hS₃Sub hx)))).add
          (continuousOn_const.mul (hcBaseCont.continuousOn.mono (fun _ hx ↦ hS₃Sub hx))))
    exact hUnit.add hMat
  have hKCompact : IsCompact K := isCompact_sep_and hS₃Compact
    (hS₃Compact.isClosed.isClosed_le hvReactCont continuousOn_const)
    (hS₃Compact.isClosed.isClosed_le hCostCont continuousOn_const)
  exact ⟨hKCompact, hCostCont.mono fun _ hx ↦ hx.1⟩

private structure SliceBounds where
  (vBio₀ vO2Min vPMax vCultMax vFlowOutMax cPMin cBioMax cPMax vPMin vFlowOutMin vCultMin : ℝ)
  (epsMargin cBioMin C cSFeedMax cAcidMax cBaseMax vSAbsMax rhsMax vBioGap : ℝ)
  hvBio₀Pos : 0 < vBio₀
  hvO2MinPos : 0 < vO2Min
  hvPMaxPos : 0 < vPMax
  hcBioMaxPos : 0 < cBioMax
  hvPMinPos : 0 < vPMin
  hvFlowOutMinPos : 0 < vFlowOutMin
  hepsMarginPos : 0 < epsMargin
  hcBioMinPos : 0 < cBioMin
  hvSAbsMaxNonneg : 0 ≤ vSAbsMax
  hrhsMaxPos : 0 < rhsMax
  hvBioGapPos : 0 < vBioGap

private lemma exists_sliceBounds {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {y : KO → ℝ} {nR : ℕ}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS)
    (hO2Pos : ∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx)
    {vars₀ : BioreactorVars R KO}
    (hy₀ : vars₀.knockouts = y) (hnR₀ : vars₀.numReactors = nR)
    (hvars₀ : IsSimulKnockReactorFeasible net sp bp vars₀) :
    ∃ sb : SliceBounds,
      sb.C = hourlyCost bp vars₀ ∧
      sb.cSFeedMax = sb.C / (sb.vFlowOutMin * bp.costS) ∧
      sb.cAcidMax = sb.C / (sb.vFlowOutMin * bp.costAcid * bp.molarMassAcid) ∧
      sb.cBaseMax = sb.C / (sb.vFlowOutMin * bp.costBase * bp.molarMassBase) ∧
      sb.vSAbsMax =
        max |lowerFluxBound net y net.substrateIdx| |upperFluxBound net y net.substrateIdx| ∧
      sb.rhsMax = sb.vBio₀ * sb.cSFeedMax + sb.vSAbsMax * sp.molarMassSubstrate * sb.cBioMax + 1 ∧
      sb.vBioGap = sp.monodConstant * sb.vBio₀ ^ 2 / sb.rhsMax ∧
      (∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v →
        v net.bioIdx = sb.vBio₀ ∧ sb.vO2Min ≤ v net.oxygenIdx) ∧
      (∀ vars : BioreactorVars R KO,
        vars.knockouts = y → vars.numReactors = nR →
        IsSimulKnockReactorFeasible net sp bp vars →
        sb.vPMin ≤ vars.flux net.productIdx ∧
          sb.cBioMin ≤ vars.cBio ∧ vars.cBio ≤ sb.cBioMax ∧
          sb.cPMin ≤ vars.cP ∧ vars.cP ≤ sb.cPMax ∧
          sb.vFlowOutMin ≤ vars.vFlowOut ∧ vars.vFlowOut ≤ sb.vFlowOutMax ∧
          sb.vCultMin ≤ vars.vCulture ∧ vars.vCulture ≤ sb.vCultMax ∧
          vars.epsGas ≤ 1 - sb.epsMargin ∧ 0 < vars.our) := by
  have hnR1 : 1 ≤ nR := hnR₀ ▸ hvars₀.one_le_numReactors
  have hnRPos : (0 : ℝ) < (nR : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hnR1)
  have hvOpt₀ : IsFBAPrimalOptimal net sp y vars₀.flux := hy₀ ▸ hvars₀.isFBAPrimalOptimal
  obtain ⟨vO2Min, hvO2MinPos, hvO2MinLe⟩ := exists_vO2Min_of_fbaOptimal hvOpt₀ hO2Pos
  obtain ⟨_, hvProd₀Pos⟩ := cBio_pos_and_product_pos hvars₀ hsp
  let vBio₀ : ℝ := vars₀.flux net.bioIdx
  have hvBio₀Pos : 0 < vBio₀ := lt_of_lt_of_le hBioMin hvOpt₀.isFBAPrimalFeasible.bio_ge
  let vPMax : ℝ := upperFluxBound net y net.productIdx
  have hvPMaxPos : 0 < vPMax :=
    lt_of_lt_of_le hvProd₀Pos (hvOpt₀.isFBAPrimalFeasible.le_upper net.productIdx)
  let vCultMax : ℝ := bp.vRUpper / bp.beta
  have hvRUpperPos : 0 < bp.vRUpper := lt_of_lt_of_le hbp.vRRef_pos (vRRef_le_vRUpper hbp)
  have hvCultMaxPos : 0 < vCultMax := div_pos hvRUpperPos hbp.beta_pos
  let vFlowOutMax : ℝ := vCultMax * (nR : ℝ) * vBio₀
  have hvFlowOutMaxPos : 0 < vFlowOutMax := mul_pos (mul_pos hvCultMaxPos hnRPos) hvBio₀Pos
  let cPMin : ℝ := bp.annualProdCapacity / (bp.tAnnual * vFlowOutMax)
  have hcPMinPos : 0 < cPMin :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hvFlowOutMaxPos)
  let C_vc : ℝ :=
    bp.annualProdCapacity / (bp.tAnnual * (nR : ℝ) * vPMax * sp.molarMassProduct)
  have hCvcPos : 0 < C_vc := div_pos hbp.annualProdCapacity_pos
    (mul_pos (mul_pos (mul_pos hbp.tAnnual_pos hnRPos) hvPMaxPos) hsp.molarMassProduct_pos)
  let C_our : ℝ := vO2Min * bp.molarMassO2 / 1000
  have hCourPos : 0 < C_our := div_pos (mul_pos hvO2MinPos hbp.molarMassO2_pos) (by norm_num)
  let C_k : ℝ := C_our / (3600 * (1 - bp.phi) * bp.cO2Equil)
  have hCkPos : 0 < C_k :=
    div_pos hCourPos (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos)
  let cGeom : ℝ := Real.pi / 4 * bp.aspectRatio
  have hcGeomPos : 0 < cGeom := mul_pos (div_pos Real.pi_pos (by norm_num)) hbp.aspectRatio_pos
  let C_D : ℝ := (C_vc / cGeom) ^ (1 / 3 : ℝ)
  have hCDPos : 0 < C_D := Real.rpow_pos_of_pos (div_pos hCvcPos hcGeomPos) _
  let C_u : ℝ := (bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600)) * C_our * C_D
  have hCuPos : 0 < C_u := mul_pos (mul_pos (div_pos hbp.aspectRatio_pos
    (mul_pos (mul_pos hbp.rhoO2_pos (by norm_num)) (by norm_num))) hCourPos) hCDPos
  let C_eps : ℝ := ((28 / 25 : ℝ) / bp.rhoCulture ^ (29 / 100 : ℝ)) * 500 ^ (29 / 70 : ℝ)
  have hCepsPos : 0 < C_eps := mul_pos
    (div_pos (by norm_num) (Real.rpow_pos_of_pos hbp.rhoCulture_pos _))
    (Real.rpow_pos_of_pos (by norm_num) _)
  let C_comb : ℝ := C_eps * C_k ^ (29 / 70 : ℝ) * C_u ^ (181 / 350 : ℝ)
  have hCcombPos : 0 < C_comb := mul_pos
    (mul_pos hCepsPos (Real.rpow_pos_of_pos hCkPos _)) (Real.rpow_pos_of_pos hCuPos _)
  let cBioMax : ℝ := (C_comb⁻¹) ^ (1050 / 797 : ℝ)
  have hcBioMaxPos : 0 < cBioMax := Real.rpow_pos_of_pos (inv_pos.mpr hCcombPos) _
  let cPMax : ℝ := vPMax * sp.molarMassProduct * cBioMax / vBio₀
  have hcPMaxPos : 0 < cPMax :=
    div_pos (mul_pos (mul_pos hvPMaxPos hsp.molarMassProduct_pos) hcBioMaxPos) hvBio₀Pos
  let vPMin : ℝ := cPMin * vBio₀ / (sp.molarMassProduct * cBioMax)
  have hvPMinPos : 0 < vPMin :=
    div_pos (mul_pos hcPMinPos hvBio₀Pos) (mul_pos hsp.molarMassProduct_pos hcBioMaxPos)
  let vFlowOutMin : ℝ := bp.annualProdCapacity / (bp.tAnnual * cPMax)
  have hvFlowOutMinPos : 0 < vFlowOutMin :=
    div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos hcPMaxPos)
  let vCultMin : ℝ := vFlowOutMin / ((nR : ℝ) * vBio₀)
  have hvCultMinPos : 0 < vCultMin := div_pos hvFlowOutMinPos (mul_pos hnRPos hvBio₀Pos)
  let epsMargin : ℝ := (bp.beta * vCultMin) / bp.vRUpper
  have hepsMarginPos : 0 < epsMargin :=
    div_pos (mul_pos hbp.beta_pos hvCultMinPos) hvRUpperPos
  let cBioMin : ℝ := cPMin * vBio₀ / (vPMax * sp.molarMassProduct)
  have hcBioMinPos : 0 < cBioMin :=
    div_pos (mul_pos hcPMinPos hvBio₀Pos) (mul_pos hvPMaxPos hsp.molarMassProduct_pos)
  let C : ℝ := hourlyCost bp vars₀
  let cSFeedMax : ℝ := C / (vFlowOutMin * bp.costS)
  let cAcidMax : ℝ := C / (vFlowOutMin * bp.costAcid * bp.molarMassAcid)
  let cBaseMax : ℝ := C / (vFlowOutMin * bp.costBase * bp.molarMassBase)
  let vSAbsMax : ℝ :=
    max |lowerFluxBound net y net.substrateIdx| |upperFluxBound net y net.substrateIdx|
  have hvSAbsMaxNonneg : 0 ≤ vSAbsMax := le_trans (abs_nonneg _) (le_max_left _ _)
  let rhsMax : ℝ := vBio₀ * cSFeedMax + vSAbsMax * sp.molarMassSubstrate * cBioMax + 1
  have hUniform : ∀ vars : BioreactorVars R KO,
      vars.knockouts = y → vars.numReactors = nR →
      IsSimulKnockReactorFeasible net sp bp vars →
      vPMin ≤ vars.flux net.productIdx ∧
        cBioMin ≤ vars.cBio ∧ vars.cBio ≤ cBioMax ∧
        cPMin ≤ vars.cP ∧ vars.cP ≤ cPMax ∧
        vFlowOutMin ≤ vars.vFlowOut ∧ vars.vFlowOut ≤ vFlowOutMax ∧
        vCultMin ≤ vars.vCulture ∧ vars.vCulture ≤ vCultMax ∧
        vars.epsGas ≤ 1 - epsMargin ∧
        0 < vars.our := by
    intro vars hy hnR h
    have hvOpt : IsFBAPrimalOptimal net sp y vars.flux := hy ▸ h.isFBAPrimalOptimal
    have hvBioEq : vars.flux net.bioIdx = vBio₀ := le_antisymm
      (hvOpt₀.le_fbaPrimalObj hvOpt.isFBAPrimalFeasible)
      (hvOpt.le_fbaPrimalObj hvOpt₀.isFBAPrimalFeasible)
    obtain ⟨hcBioPos, hvProdPos⟩ := cBio_pos_and_product_pos h hsp
    have hvProdLe : vars.flux net.productIdx ≤ vPMax := by
      simpa [vPMax, hy] using h.isFBAPrimalOptimal.isFBAPrimalFeasible.le_upper net.productIdx
    have hvO2Le : vO2Min ≤ vars.flux net.oxygenIdx := hvO2MinLe vars.flux hvOpt
    have rs := h.isReactorSizingEquations
    have ae := h.isAerationEquations
    have hvCultPos : 0 < vars.vCulture := h.vCulture_pos hbp
    have hvCultLe : vars.vCulture ≤ vCultMax := by
      rw [le_div_iff₀ hbp.beta_pos, mul_comm]
      have h1 : bp.beta * vars.vCulture ≤ bp.beta * (vars.vCulture + vars.vGas) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.vGas_nonneg) hbp.beta_pos.le
      linarith [rs.vReactor_eq, h.vReactor_le]
    have hvFlowOutPos : 0 < vars.vFlowOut := h.vFlowOut_pos hbp
    have hvFlowOutEq : vars.vFlowOut = vars.vCulture * (nR : ℝ) * vBio₀ := by
      have h1 := rs.vCulture_mul_numReactors_eq
      rw [hnR, hvBioEq, eq_div_iff hvBio₀Pos.ne'] at h1
      exact h1.symm
    have hvFlowOutLe : vars.vFlowOut ≤ vFlowOutMax := by
      rw [hvFlowOutEq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvCultLe hnRPos.le) hvBio₀Pos.le
    have hcPMinLe : cPMin ≤ vars.cP := by
      have hcPEq : vars.cP = bp.annualProdCapacity / (bp.tAnnual * vars.vFlowOut) := by
        rw [rs.vFlowOut_eq]
        field_simp [hbp.tAnnual_pos.ne', h.cP_pos.ne', hbp.annualProdCapacity_pos.ne']
      rw [hcPEq]
      exact div_le_div_of_nonneg_left hbp.annualProdCapacity_pos.le
        (mul_pos hbp.tAnnual_pos hvFlowOutPos)
        (mul_le_mul_of_nonneg_left hvFlowOutLe hbp.tAnnual_pos.le)
    have hcPVBioEq : vars.cP * vBio₀ =
        vars.flux net.productIdx * sp.molarMassProduct * vars.cBio := by
      rw [← hvBioEq]
      linarith [h.product_mass_balance]
    have hcPVBioLe : vars.cP * vBio₀ ≤ vPMax * sp.molarMassProduct * vars.cBio :=
      hcPVBioEq ▸ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvProdLe hsp.molarMassProduct_pos.le) hcBioPos.le
    have hvCultLower : C_vc / vars.cBio ≤ vars.vCulture := by
      have hDenPos : 0 < bp.tAnnual * (nR : ℝ) * (vars.cP * vBio₀) :=
        mul_pos (mul_pos hbp.tAnnual_pos hnRPos) (mul_pos h.cP_pos hvBio₀Pos)
      have hvCultEq : vars.vCulture =
          bp.annualProdCapacity / (bp.tAnnual * (nR : ℝ) * (vars.cP * vBio₀)) := by
        have h1 := rs.vFlowOut_eq
        rw [hvFlowOutEq] at h1
        have h2 : vars.vCulture * (nR : ℝ) * vBio₀ * (bp.tAnnual * vars.cP) =
            bp.annualProdCapacity := by
          rw [h1, div_mul_cancel₀ _ (mul_pos hbp.tAnnual_pos h.cP_pos).ne']
        rw [eq_div_iff hDenPos.ne']
        linarith
      have hCvcEq : C_vc / vars.cBio =
          bp.annualProdCapacity /
            (bp.tAnnual * (nR : ℝ) * (vPMax * sp.molarMassProduct * vars.cBio)) := by
        dsimp [C_vc]
        field_simp [hbp.tAnnual_pos.ne', hnRPos.ne', hvPMaxPos.ne', hsp.molarMassProduct_pos.ne',
          hcBioPos.ne', hbp.annualProdCapacity_pos.ne']
      rw [hvCultEq, hCvcEq]
      exact div_le_div_of_nonneg_left hbp.annualProdCapacity_pos.le hDenPos
        (mul_le_mul_of_nonneg_left hcPVBioLe (mul_pos hbp.tAnnual_pos hnRPos).le)
    have hOurLower : C_our * vars.cBio ≤ vars.our := by
      rw [ae.our_eq]
      have h1 : (vO2Min * bp.molarMassO2 / 1000) * vars.cBio =
          vO2Min * bp.molarMassO2 * vars.cBio / 1000 := by ring
      rw [show C_our = vO2Min * bp.molarMassO2 / 1000 from rfl, h1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvO2Le hbp.molarMassO2_pos.le)
          hcBioPos.le) (by norm_num)
    have hOurPos : 0 < vars.our := lt_of_lt_of_le (mul_pos hCourPos hcBioPos) hOurLower
    have hkLaLower : C_k * vars.cBio ≤ vars.kLa := by
      have hkLaEq : vars.kLa = vars.our / (3600 * (1 - bp.phi) * bp.cO2Equil) := by
        rw [← ae.otr_eq_our, ae.otr_eq_kLa]
        field_simp [hbp.one_sub_phi_pos.ne', hbp.cO2Equil_pos.ne']
      rw [hkLaEq, show C_k = C_our / (3600 * (1 - bp.phi) * bp.cO2Equil) from rfl,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hOurLower
        (mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos).le
    have hkLaPos : 0 < vars.kLa := lt_of_lt_of_le (mul_pos hCkPos hcBioPos) hkLaLower
    have hDiamLower : C_D * vars.cBio ^ (-1 / 3 : ℝ) ≤ vars.diameter := by
      rw [diameter_eq_rpow_vCulture rs hbp h.diameter_pos]
      have hDiv : (C_vc / cGeom) * vars.cBio⁻¹ ≤ vars.vCulture / cGeom := by
        rw [show (C_vc / cGeom) * vars.cBio⁻¹ = (C_vc / vars.cBio) / cGeom by ring]
        exact div_le_div_of_nonneg_right hvCultLower hcGeomPos.le
      have hPow := Real.rpow_le_rpow
        (mul_nonneg (div_nonneg hCvcPos.le hcGeomPos.le) (inv_nonneg.mpr hcBioPos.le))
        hDiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (div_nonneg hCvcPos.le hcGeomPos.le) (inv_nonneg.mpr hcBioPos.le),
        ← Real.rpow_neg_one vars.cBio, ← Real.rpow_mul hcBioPos.le] at hPow
      norm_num at hPow
      rw [show (-(1 / 3 : ℝ)) = -1 / 3 by norm_num] at hPow
      exact hPow
    have huSLower : C_u * vars.cBio ^ (2 / 3 : ℝ) ≤ vars.superficialVel := by
      rw [superficialVel_eq_mul_diameter rs ae h.diameter_pos]
      let cVel : ℝ := bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600)
      have hcVelPos : 0 < cVel := div_pos hbp.aspectRatio_pos
        (mul_pos (mul_pos hbp.rhoO2_pos (by norm_num)) (by norm_num))
      have hMul := mul_le_mul hOurLower hDiamLower
        (mul_pos hCDPos (Real.rpow_pos_of_pos hcBioPos _)).le hOurPos.le
      have hMul2 := mul_le_mul_of_nonneg_left hMul hcVelPos.le
      have hPowAdd : vars.cBio * vars.cBio ^ (-1 / 3 : ℝ) = vars.cBio ^ (2 / 3 : ℝ) := by
        calc vars.cBio * vars.cBio ^ (-1 / 3 : ℝ)
            = vars.cBio ^ (1 : ℝ) * vars.cBio ^ (-1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = vars.cBio ^ ((1 : ℝ) + (-1 / 3 : ℝ)) := (Real.rpow_add hcBioPos _ _).symm
          _ = vars.cBio ^ (2 / 3 : ℝ) := by norm_num
      have hEq1 : cVel * (vars.our * vars.diameter) =
          (vars.our * bp.aspectRatio / (bp.rhoO2 * (21 / 100 : ℝ) * 3600)) * vars.diameter := by
        dsimp [cVel]; ring
      have hEq2 : cVel * (C_our * vars.cBio * (C_D * vars.cBio ^ (-1 / 3 : ℝ))) =
          C_u * (vars.cBio * vars.cBio ^ (-1 / 3 : ℝ)) := by
        dsimp [cVel, C_u]; ring
      rw [← hEq1]
      calc C_u * vars.cBio ^ (2 / 3 : ℝ)
          = C_u * (vars.cBio * vars.cBio ^ (-1 / 3 : ℝ)) := by rw [hPowAdd]
        _ = cVel * (C_our * vars.cBio * (C_D * vars.cBio ^ (-1 / 3 : ℝ))) := hEq2.symm
        _ ≤ cVel * (vars.our * vars.diameter) := hMul2
    have huSPos : 0 < vars.superficialVel :=
      lt_of_lt_of_le (mul_pos hCuPos (Real.rpow_pos_of_pos hcBioPos _)) huSLower
    have hcBioLeMax : vars.cBio ≤ cBioMax := by
      have hEpsEq := epsGas_eq_of_isAerationEquations ae hbp h.pAgitation_nonneg hvCultPos hkLaPos
        huSPos
      have hkPow : C_k ^ (29 / 70 : ℝ) * vars.cBio ^ (29 / 70 : ℝ) ≤
          vars.kLa ^ (29 / 70 : ℝ) := by
        rw [← Real.mul_rpow hCkPos.le hcBioPos.le]
        exact Real.rpow_le_rpow (mul_pos hCkPos hcBioPos).le hkLaLower (by norm_num)
      have huPow : C_u ^ (181 / 350 : ℝ) * vars.cBio ^ (181 / 525 : ℝ) ≤
          vars.superficialVel ^ (181 / 350 : ℝ) := by
        have h1 := Real.rpow_le_rpow
          (mul_pos hCuPos (Real.rpow_pos_of_pos hcBioPos _)).le huSLower
          (by norm_num : (0 : ℝ) ≤ 181 / 350)
        rw [Real.mul_rpow hCuPos.le (Real.rpow_pos_of_pos hcBioPos _).le,
          ← Real.rpow_mul hcBioPos.le] at h1
        norm_num at h1
        exact h1
      have hProdPow := mul_le_mul hkPow huPow
        (mul_pos (Real.rpow_pos_of_pos hCuPos _) (Real.rpow_pos_of_pos hcBioPos _)).le
        (Real.rpow_pos_of_pos hkLaPos _).le
      have hMulCeps := mul_le_mul_of_nonneg_left hProdPow hCepsPos.le
      have hCombPow : vars.cBio ^ (29 / 70 : ℝ) * vars.cBio ^ (181 / 525 : ℝ) =
          vars.cBio ^ (797 / 1050 : ℝ) := by
        rw [← Real.rpow_add hcBioPos]
        norm_num
      have hCombLt : C_comb * vars.cBio ^ (797 / 1050 : ℝ) < 1 := by
        have hEqL : C_eps * (vars.kLa ^ (29 / 70 : ℝ) * vars.superficialVel ^ (181 / 350 : ℝ)) =
            vars.epsGas := by rw [hEpsEq]; ring
        have hEqR : C_eps * (C_k ^ (29 / 70 : ℝ) * vars.cBio ^ (29 / 70 : ℝ) *
            (C_u ^ (181 / 350 : ℝ) * vars.cBio ^ (181 / 525 : ℝ))) =
            C_comb * vars.cBio ^ (797 / 1050 : ℝ) := by
          rw [← hCombPow]; dsimp [C_comb]; ring
        linarith [h.epsGas_lt_one]
      have hPowLt : vars.cBio ^ (797 / 1050 : ℝ) < C_comb⁻¹ := by
        rw [← one_div, lt_div_iff₀ hCcombPos]
        linarith
      have hFinal := Real.rpow_le_rpow (Real.rpow_pos_of_pos hcBioPos _).le hPowLt.le
        (by norm_num : (0 : ℝ) ≤ 1050 / 797)
      rw [← Real.rpow_mul hcBioPos.le] at hFinal
      norm_num at hFinal
      exact hFinal
    have hcPLeMax : vars.cP ≤ cPMax := by
      have hcPEq : vars.cP =
          vars.flux net.productIdx * sp.molarMassProduct * vars.cBio / vBio₀ := by
        rw [eq_div_iff hvBio₀Pos.ne']
        exact hcPVBioEq
      rw [hcPEq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hvProdLe hsp.molarMassProduct_pos.le)
          hcBioLeMax hcBioPos.le (mul_pos hvPMaxPos hsp.molarMassProduct_pos).le) hvBio₀Pos.le
    have hvProdMinLe : vPMin ≤ vars.flux net.productIdx := by
      have h1 : cPMin * vBio₀ ≤ vars.flux net.productIdx * (sp.molarMassProduct * cBioMax) := by
        calc cPMin * vBio₀
            ≤ vars.cP * vBio₀ := mul_le_mul_of_nonneg_right hcPMinLe hvBio₀Pos.le
          _ = vars.flux net.productIdx * (sp.molarMassProduct * vars.cBio) := by linarith
          _ ≤ vars.flux net.productIdx * (sp.molarMassProduct * cBioMax) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcBioLeMax hsp.molarMassProduct_pos.le) hvProdPos.le
      dsimp [vPMin]
      rw [div_le_iff₀ (mul_pos hsp.molarMassProduct_pos hcBioMaxPos)]
      exact h1
    have hvFlowOutMinLe : vFlowOutMin ≤ vars.vFlowOut := by
      rw [rs.vFlowOut_eq]
      exact div_le_div_of_nonneg_left hbp.annualProdCapacity_pos.le
        (mul_pos hbp.tAnnual_pos h.cP_pos)
        (mul_le_mul_of_nonneg_left hcPLeMax hbp.tAnnual_pos.le)
    have hvCultMinLe : vCultMin ≤ vars.vCulture := by
      have h1 : vars.vCulture = vars.vFlowOut / ((nR : ℝ) * vBio₀) := by
        rw [hvFlowOutEq]
        field_simp [hnRPos.ne', hvBio₀Pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right hvFlowOutMinLe (mul_pos hnRPos hvBio₀Pos).le
    have hEpsLe : vars.epsGas ≤ 1 - epsMargin := by
      have h1Sub := one_sub_epsGas_eq rs ae hvCultPos h.vGas_nonneg hbp.beta_pos.ne'
      have hReactPos : 0 < vars.vReactor := by
        rw [rs.vReactor_eq]
        exact mul_pos hbp.beta_pos (add_pos_of_pos_of_nonneg hvCultPos h.vGas_nonneg)
      have hMarginLe : epsMargin ≤ 1 - vars.epsGas := by
        rw [h1Sub]
        exact div_le_div₀ (mul_pos hbp.beta_pos hvCultPos).le
          (mul_le_mul_of_nonneg_left hvCultMinLe hbp.beta_pos.le) hReactPos h.vReactor_le
      linarith
    have hcBioMinLe : cBioMin ≤ vars.cBio := by
      have h1 : cPMin * vBio₀ ≤ (vPMax * sp.molarMassProduct) * vars.cBio := by
        calc cPMin * vBio₀
            ≤ vars.cP * vBio₀ := mul_le_mul_of_nonneg_right hcPMinLe hvBio₀Pos.le
          _ = (vars.flux net.productIdx * sp.molarMassProduct) * vars.cBio := hcPVBioEq
          _ ≤ (vPMax * sp.molarMassProduct) * vars.cBio :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hvProdLe hsp.molarMassProduct_pos.le) hcBioPos.le
      dsimp [cBioMin]
      rw [div_le_iff₀ (mul_pos hvPMaxPos hsp.molarMassProduct_pos)]
      linarith
    exact ⟨hvProdMinLe, hcBioMinLe, hcBioLeMax, hcPMinLe, hcPLeMax, hvFlowOutMinLe, hvFlowOutLe,
      hvCultMinLe, hvCultLe, hEpsLe, hOurPos⟩
  have hCNonneg : 0 ≤ C := hvars₀.hourlyCost_nonneg hbp
    (hUniform vars₀ hy₀ hnR₀ hvars₀).2.2.2.2.2.2.2.2.2.2
  have hcSFeedMaxNonneg : 0 ≤ cSFeedMax :=
    div_nonneg hCNonneg (mul_pos hvFlowOutMinPos hCostS).le
  have hrhsMaxPos : 0 < rhsMax :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hvBio₀Pos.le hcSFeedMaxNonneg)
      (mul_nonneg (mul_nonneg hvSAbsMaxNonneg hsp.molarMassSubstrate_pos.le) hcBioMaxPos.le))
      zero_lt_one
  let vBioGap : ℝ := sp.monodConstant * vBio₀ ^ 2 / rhsMax
  have hvBioGapPos : 0 < vBioGap :=
    div_pos (mul_pos hsp.monodConstant_pos (sq_pos_of_pos hvBio₀Pos)) hrhsMaxPos
  let sb : SliceBounds :=
    { vBio₀ := vBio₀, hvBio₀Pos := hvBio₀Pos, vO2Min := vO2Min, hvO2MinPos := hvO2MinPos,
      vPMax := vPMax, hvPMaxPos := hvPMaxPos, vCultMax := vCultMax, vFlowOutMax := vFlowOutMax,
      cPMin := cPMin, cBioMax := cBioMax, hcBioMaxPos := hcBioMaxPos, cPMax := cPMax,
      vPMin := vPMin, hvPMinPos := hvPMinPos, vFlowOutMin := vFlowOutMin,
      hvFlowOutMinPos := hvFlowOutMinPos, vCultMin := vCultMin, epsMargin := epsMargin,
      hepsMarginPos := hepsMarginPos, cBioMin := cBioMin, hcBioMinPos := hcBioMinPos, C := C,
      cSFeedMax := cSFeedMax, cAcidMax := cAcidMax, cBaseMax := cBaseMax, vSAbsMax := vSAbsMax,
      hvSAbsMaxNonneg := hvSAbsMaxNonneg, rhsMax := rhsMax, hrhsMaxPos := hrhsMaxPos,
      vBioGap := vBioGap, hvBioGapPos := hvBioGapPos }
  refine ⟨sb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun v hv ↦ ⟨?_, hvO2MinLe v hv⟩, hUniform⟩
  exact le_antisymm (hvOpt₀.le_fbaPrimalObj hv.isFBAPrimalFeasible)
    (hv.le_fbaPrimalObj hvOpt₀.isFBAPrimalFeasible)

private lemma exists_isSimulKnockReactorOptimal_slice {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {y : KO → ℝ} {nR : ℕ}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx)
    (hne : ∃ vars : BioreactorVars R KO,
      vars.knockouts = y ∧ vars.numReactors = nR ∧ IsSimulKnockReactorFeasible net sp bp vars) :
    ∃ varsOpt : BioreactorVars R KO,
      varsOpt.knockouts = y ∧ varsOpt.numReactors = nR ∧
        IsSimulKnockReactorFeasible net sp bp varsOpt ∧
        ∀ vars' : BioreactorVars R KO,
          vars'.knockouts = y → vars'.numReactors = nR →
            IsSimulKnockReactorFeasible net sp bp vars' →
              hourlyCost bp varsOpt ≤ hourlyCost bp vars' := by
  obtain ⟨vars₀, hy₀, hnR₀, hvars₀⟩ := hne
  have hyBin : Optimization.IsBinaryVec y := hy₀ ▸ hvars₀.isBinaryVec
  have hyCount : knockoutCount y ≤ (sp.maxKnockouts : ℝ) := hy₀ ▸ hvars₀.knockoutCount_le
  have hnR1 : 1 ≤ nR := hnR₀ ▸ hvars₀.one_le_numReactors
  have hnR2 : nR ≤ bp.nRUpper := hnR₀ ▸ hvars₀.numReactors_le
  have hvOpt₀ : IsFBAPrimalOptimal net sp y vars₀.flux := hy₀ ▸ hvars₀.isFBAPrimalOptimal
  obtain ⟨sb, hCEq, hcSFeedMaxEq, hcAcidMaxEq, hcBaseMaxEq, hvSAbsMaxEq, hrhsMaxEq,
    hvBioGapEq, hFBA, hUniform⟩ :=
    exists_sliceBounds hsp hbp hBioMin hCostS hO2Pos hy₀ hnR₀ hvars₀
  let S₀ : Set ((R → ℝ) × ℝ × ℝ × ℝ) :=
    ({v : R → ℝ | IsFBAPrimalOptimal net sp y v} ∩
      {v : R → ℝ | sb.vPMin ≤ v net.productIdx}) ×ˢ
      Set.Icc sb.cBioMin sb.cBioMax ×ˢ Set.Icc 0 sb.cAcidMax ×ˢ Set.Icc 0 sb.cBaseMax
  have hS₀Compact : IsCompact S₀ := by
    have hVClosed : IsClosed {v : R → ℝ | sb.vPMin ≤ v net.productIdx} :=
      isClosed_le continuous_const (continuous_apply net.productIdx)
    have hVCompact : IsCompact
        ({v : R → ℝ | IsFBAPrimalOptimal net sp y v} ∩
          {v : R → ℝ | sb.vPMin ≤ v net.productIdx}) :=
      (fbaOptimalSet_isCompact hvOpt₀).inter_right hVClosed
    exact hVCompact.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hvBioPosS₀ : ∀ x ∈ S₀, 0 < x.1 net.bioIdx := fun x hx ↦
    (hFBA x.1 hx.1.1).1 ▸ sb.hvBio₀Pos
  have hvProdPosS₀ : ∀ x ∈ S₀, 0 < x.1 net.productIdx := fun x hx ↦
    lt_of_lt_of_le sb.hvPMinPos hx.1.2
  have hvO2PosS₀ : ∀ x ∈ S₀, 0 < x.1 net.oxygenIdx := fun x hx ↦
    lt_of_lt_of_le sb.hvO2MinPos (hFBA x.1 hx.1.1).2
  have hcBioPosS₀ : ∀ x ∈ S₀, 0 < x.2.1 := fun x hx ↦
    lt_of_lt_of_le sb.hcBioMinPos hx.2.1.1
  let varsFn := buildBioreactorVars net sp bp y nR
  let S₁ := {x ∈ S₀ | (10 : ℝ) ^ (-bp.pHUpper) ≤ (varsFn x).cHPlus ∧
    (varsFn x).cHPlus ≤ (10 : ℝ) ^ (-bp.pHLower)}
  let S₂ := {x ∈ S₁ | x.1 net.bioIdx + sb.vBioGap ≤ (varsFn x).vBioMax}
  let S₃ := {x ∈ S₂ | 0 ≤ (varsFn x).cSFeed ∧ (varsFn x).epsGas ≤ 1 - sb.epsMargin}
  let K := {x ∈ S₃ | (varsFn x).vReactor ≤ bp.vRUpper ∧ hourlyCost bp (varsFn x) ≤ sb.C}
  obtain ⟨hKCompact, hCostCont⟩ := buildBioreactorVars_continuous_and_compact
    hsp hbp hnR1 hS₀Compact hvBioPosS₀ hvProdPosS₀ hvO2PosS₀ hcBioPosS₀
    sb.hvBioGapPos sb.hepsMarginPos (C := sb.C)
  have hMemK : ∀ vars : BioreactorVars R KO,
      vars.knockouts = y → vars.numReactors = nR →
      IsSimulKnockReactorFeasible net sp bp vars → hourlyCost bp vars ≤ sb.C →
      (vars.flux, vars.cBio, vars.cAcid, vars.cBase) ∈ K ∧
        varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase) = vars := by
    intro vars hy hnR h hCostLe
    obtain ⟨hvProdMinLe, hcBioMinLe, hcBioLeMax, _, _, hvFlowOutMinLe, _, _, _, hEpsLe, hOurPos⟩ :=
      hUniform vars hy hnR h
    have hvOpt : IsFBAPrimalOptimal net sp y vars.flux := hy ▸ h.isFBAPrimalOptimal
    obtain ⟨hvBioEq, hvO2Le⟩ := hFBA vars.flux hvOpt
    have hCR := h.isCapexEquations.costReactor_nonneg hbp.costReactorRef_pos.le hbp.vRRef_pos
    have hpComp := h.pCompress_nonneg hbp hOurPos.le
    have hCC := h.isCapexEquations.costCompress_nonneg hpComp
    have hmDot := (h.mDotCooling_pos hbp hOurPos).le
    have hpCool := h.pCooling_nonneg hbp hOurPos
    have hvOut := (h.vFlowOut_pos hbp).le
    have hUnitNonneg : 0 ≤ (vars.numReactors : ℝ) *
        ((vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
          (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
          bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling)) := by
      have := hbp.tAnnual_pos; have := hbp.tAmortization_pos; have := hbp.rhoCooling_pos
      have := hbp.costCooling_nonneg; have := hbp.costPower_nonneg; have := h.pAgitation_nonneg
      positivity
    have htS : 0 ≤ vars.vFlowOut * (bp.costS * vars.cSFeed) := by
      have := h.cSFeed_nonneg; positivity
    have htAcid : 0 ≤ vars.vFlowOut * (bp.costAcid * bp.molarMassAcid * vars.cAcid) := by
      have := hbp.molarMassAcid_pos; have := h.cAcid_nonneg; positivity
    have htBase : 0 ≤ vars.vFlowOut * (bp.costBase * bp.molarMassBase * vars.cBase) := by
      have := hbp.molarMassBase_pos; have := h.cBase_nonneg; positivity
    have hCostExpand : hourlyCost bp vars = (vars.numReactors : ℝ) *
        ((vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
          (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
          bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling)) +
        vars.vFlowOut * (bp.costS * vars.cSFeed) +
        vars.vFlowOut * (bp.costAcid * bp.molarMassAcid * vars.cAcid) +
        vars.vFlowOut * (bp.costBase * bp.molarMassBase * vars.cBase) := by
      rw [hourlyCost_apply]; ring
    have hcSFeedLe : vars.cSFeed ≤ sb.cSFeedMax := by
      rw [hcSFeedMaxEq, le_div_iff₀ (mul_pos sb.hvFlowOutMinPos hCostS)]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvFlowOutMinLe hCostS.le) h.cSFeed_nonneg]
    have hcAcidLe : vars.cAcid ≤ sb.cAcidMax := by
      rw [hcAcidMaxEq,
        le_div_iff₀ (mul_pos (mul_pos sb.hvFlowOutMinPos hCostAcid) hbp.molarMassAcid_pos)]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvFlowOutMinLe hCostAcid.le) hbp.molarMassAcid_pos.le)
        h.cAcid_nonneg]
    have hcBaseLe : vars.cBase ≤ sb.cBaseMax := by
      rw [hcBaseMaxEq,
        le_div_iff₀ (mul_pos (mul_pos sb.hvFlowOutMinPos hCostBase) hbp.molarMassBase_pos)]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvFlowOutMinLe hCostBase.le) hbp.molarMassBase_pos.le)
        h.cBase_nonneg]
    have hxS₀ : (vars.flux, vars.cBio, vars.cAcid, vars.cBase) ∈ S₀ :=
      ⟨⟨hvOpt, hvProdMinLe⟩, ⟨hcBioMinLe, hcBioLeMax⟩, ⟨h.cAcid_nonneg, hcAcidLe⟩,
        ⟨h.cBase_nonneg, hcBaseLe⟩⟩
    obtain ⟨hcHPlusEq', hvBioMaxEq', hcSFeedEq', hEpsEq', hvReactEq'⟩ :
        (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).cHPlus = vars.cHPlus ∧
        (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).vBioMax = vars.vBioMax ∧
        (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).cSFeed = vars.cSFeed ∧
        (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).epsGas = vars.epsGas ∧
        (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).vReactor = vars.vReactor := by
      simpa [varsFn, hy, hnR] using eq_buildBioreactorVars_of_feasible h hsp hbp hOurPos
    have hcHPlusBnds : (10 : ℝ) ^ (-bp.pHUpper) ≤ vars.cHPlus ∧
        vars.cHPlus ≤ (10 : ℝ) ^ (-bp.pHLower) := by
      have ph := h.isPHControlEquations
      rw [(pHDefEq_iff_rpow _ _).mp ph.pHDefEq]
      exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ph.pH_le_pHUpper),
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ph.pHLower_le_pH)⟩
    have hxS₁ : (vars.flux, vars.cBio, vars.cAcid, vars.cBase) ∈ S₁ :=
      ⟨hxS₀, hcHPlusEq'.symm ▸ hcHPlusBnds⟩
    have hvBioGapLe : sb.vBio₀ + sb.vBioGap ≤ vars.vBioMax := by
      have hvSLe : -vars.flux net.substrateIdx ≤ sb.vSAbsMax := by
        have hb := hvOpt.isFBAPrimalFeasible
        have hLo : lowerFluxBound net y net.substrateIdx ≤ vars.flux net.substrateIdx := by
          simpa [hy] using hb.lower_le net.substrateIdx
        have h1 : -sb.vSAbsMax ≤ vars.flux net.substrateIdx := by
          rw [hvSAbsMaxEq]
          linarith [neg_abs_le (lowerFluxBound net y net.substrateIdx),
            le_max_left |lowerFluxBound net y net.substrateIdx|
              |upperFluxBound net y net.substrateIdx|]
        linarith
      have hSubPos : 0 < vars.vBioMax - sb.vBio₀ := sub_pos.mpr (hvBioEq ▸ h.bio_lt_vBioMax)
      have hBal : sb.vBio₀ * (sp.monodConstant * sb.vBio₀ / (vars.vBioMax - sb.vBio₀)) =
          sb.vBio₀ * vars.cSFeed +
            (-vars.flux net.substrateIdx) * sp.molarMassSubstrate * vars.cBio := by
        have hb := h.substrate_mass_balance
        rw [hvBioEq, monodSubstrateConc_apply] at hb
        linarith
      have hRhsLe :
          sb.vBio₀ * (sp.monodConstant * sb.vBio₀ / (vars.vBioMax - sb.vBio₀)) ≤ sb.rhsMax := by
        rw [hBal, hrhsMaxEq]
        have h1 : sb.vBio₀ * vars.cSFeed ≤ sb.vBio₀ * sb.cSFeedMax :=
          mul_le_mul_of_nonneg_left hcSFeedLe sb.hvBio₀Pos.le
        have h2 : (-vars.flux net.substrateIdx) * sp.molarMassSubstrate * vars.cBio ≤
            sb.vSAbsMax * sp.molarMassSubstrate * sb.cBioMax :=
          mul_le_mul (mul_le_mul_of_nonneg_right hvSLe hsp.molarMassSubstrate_pos.le)
            hcBioLeMax h.cBio_nonneg (mul_nonneg sb.hvSAbsMaxNonneg hsp.molarMassSubstrate_pos.le)
        linarith
      have hDivLe : sp.monodConstant * sb.vBio₀ ^ 2 / (vars.vBioMax - sb.vBio₀) ≤ sb.rhsMax := by
        calc sp.monodConstant * sb.vBio₀ ^ 2 / (vars.vBioMax - sb.vBio₀)
            = sb.vBio₀ * (sp.monodConstant * sb.vBio₀ / (vars.vBioMax - sb.vBio₀)) := by ring
          _ ≤ sb.rhsMax := hRhsLe
      have hGapLe : sb.vBioGap ≤ vars.vBioMax - sb.vBio₀ := by
        rw [hvBioGapEq, div_le_iff₀ sb.hrhsMaxPos]
        rw [div_le_iff₀ hSubPos] at hDivLe
        linarith
      linarith
    have hxS₂ : (vars.flux, vars.cBio, vars.cAcid, vars.cBase) ∈ S₂ :=
      ⟨hxS₁, by
        change vars.flux net.bioIdx + sb.vBioGap ≤
          (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).vBioMax
        rw [hvBioEq, hvBioMaxEq']
        exact hvBioGapLe⟩
    have hxS₃ : (vars.flux, vars.cBio, vars.cAcid, vars.cBase) ∈ S₃ :=
      ⟨hxS₂, hcSFeedEq'.symm ▸ h.cSFeed_nonneg, hEpsEq'.symm ▸ hEpsLe⟩
    have hxFeas : IsSimulKnockReactorFeasible net sp bp
        (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)) ∧
        0 < (varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase)).our :=
      buildBioreactorVars_feasible hsp hbp hyBin hyCount hnR1 hnR2 hvOpt
        (by change 0 < vars.flux net.bioIdx; rw [hvBioEq]; exact sb.hvBio₀Pos)
        (lt_of_lt_of_le sb.hvPMinPos hvProdMinLe)
        (lt_of_lt_of_le sb.hvO2MinPos hvO2Le)
        (lt_of_lt_of_le sb.hcBioMinPos hcBioMinLe)
        h.cAcid_nonneg h.cBase_nonneg hxS₁.2.1 hxS₁.2.2 (by linarith [hxS₂.2, sb.hvBioGapPos])
        hxS₃.2.1 (by linarith [hxS₃.2.2, sb.hepsMarginPos]) (hvReactEq'.symm ▸ h.vReactor_le)
    have hAll := eq_of_isSimulKnockReactorFeasible hxFeas.1 h hbp hxFeas.2
      rfl rfl hnR.symm rfl rfl
    have hxK : (vars.flux, vars.cBio, vars.cAcid, vars.cBase) ∈ K := by
      refine ⟨hxS₃, hvReactEq'.symm ▸ h.vReactor_le, ?_⟩
      rw [hAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact hCostLe
    have hEqVars : varsFn (vars.flux, vars.cBio, vars.cAcid, vars.cBase) = vars := by
      rcases hAll with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, _⟩
      ext <;> first | exact congrFun hy.symm _ | exact hnR.symm | rfl | assumption
    exact ⟨hxK, hEqVars⟩
  obtain ⟨hx₀K, _⟩ := hMemK vars₀ hy₀ hnR₀ hvars₀ (by rw [hCEq])
  obtain ⟨xOpt, hxOptK, hxOptMin⟩ :=
    hKCompact.exists_isMinOn ⟨(vars₀.flux, vars₀.cBio, vars₀.cAcid, vars₀.cBase), hx₀K⟩ hCostCont
  let varsOpt := varsFn xOpt
  have hxOptS₃ := hxOptK.1
  have hxOptS₂ := hxOptS₃.1
  have hxOptS₁ := hxOptS₂.1
  have hxOptS₀ := hxOptS₁.1
  have hxOptFeas : IsSimulKnockReactorFeasible net sp bp varsOpt :=
    (buildBioreactorVars_feasible hsp hbp hyBin hyCount hnR1 hnR2 hxOptS₀.1.1
      (hvBioPosS₀ xOpt hxOptS₀) (hvProdPosS₀ xOpt hxOptS₀) (hvO2PosS₀ xOpt hxOptS₀)
      (hcBioPosS₀ xOpt hxOptS₀) hxOptS₀.2.2.1.1 hxOptS₀.2.2.2.1
      hxOptS₁.2.1 hxOptS₁.2.2 (by linarith [hxOptS₂.2, sb.hvBioGapPos])
      hxOptS₃.2.1 (by linarith [hxOptS₃.2.2, sb.hepsMarginPos]) hxOptK.2.1).1
  refine ⟨varsOpt, rfl, rfl, hxOptFeas, fun vars' hy' hnR' h' ↦ ?_⟩
  by_cases hCostLe : hourlyCost bp vars' ≤ sb.C
  · obtain ⟨hx'K, hEq'⟩ := hMemK vars' hy' hnR' h' hCostLe
    have hMin : hourlyCost bp varsOpt ≤
        hourlyCost bp (varsFn (vars'.flux, vars'.cBio, vars'.cAcid, vars'.cBase)) :=
      hxOptMin hx'K
    rwa [hEq'] at hMin
  · push Not at hCostLe
    exact le_trans hxOptK.2.2 hCostLe.le

end ContinuityAndBounds

section GlobalOptimality

private def decodeBinaryVec {KO : Type*} (b : KO → Bool) : KO → ℝ :=
  fun k ↦ if b k then 1 else 0

private lemma exists_decodeBinaryVec_eq {KO : Type*} {y : KO → ℝ}
    (hy : Optimization.IsBinaryVec y) :
    ∃ b : KO → Bool, decodeBinaryVec b = y := by
  classical
  refine ⟨fun k ↦ decide (y k = 1), funext fun k ↦ ?_⟩
  rcases hy k with h0 | h1
  · simp [decodeBinaryVec, h0]
  · simp [decodeBinaryVec, h1]

/-- **Stage-2 global optimal existence for fixed strain knockouts**: for any fixed binary
knockout vector `y`, if the fixed-knockout `SimulKnockReactor` problem is feasible and every
FBA-optimal flux has positive oxygen uptake, then a global minimum of `hourlyCost bp` exists. -/
theorem exists_isSimulKnockReactorOptimal_fixed_knockouts_of_feasible
    {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {y : KO → ℝ}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx)
    (hne : ∃ vars : BioreactorVars R KO,
      vars.knockouts = y ∧ IsSimulKnockReactorFeasible net sp bp vars) :
    ∃ varsOpt : BioreactorVars R KO,
      varsOpt.knockouts = y ∧ IsSimulKnockReactorFeasible net sp bp varsOpt ∧
        ∀ vars' : BioreactorVars R KO,
          vars'.knockouts = y → IsSimulKnockReactorFeasible net sp bp vars' →
            hourlyCost bp varsOpt ≤ hourlyCost bp vars' := by
  classical
  let P : ℕ → Prop := fun nR ↦ ∃ vars : BioreactorVars R KO,
    vars.knockouts = y ∧ vars.numReactors = nR ∧ IsSimulKnockReactorFeasible net sp bp vars
  let S : Finset ℕ := (Finset.Icc 1 bp.nRUpper).filter P
  obtain ⟨vars₀, hy₀, hvars₀⟩ := hne
  have hSNonempty : S.Nonempty := ⟨vars₀.numReactors, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hvars₀.one_le_numReactors, hvars₀.numReactors_le⟩,
      vars₀, hy₀, rfl, hvars₀⟩⟩
  let optFor : S → BioreactorVars R KO := fun nR ↦ Classical.choose
    (exists_isSimulKnockReactorOptimal_slice hsp hbp hBioMin hCostS hCostAcid hCostBase hO2Pos
      (Finset.mem_filter.mp nR.2).2)
  have hOptSpec : ∀ nR : S, (optFor nR).knockouts = y ∧ (optFor nR).numReactors = nR.1 ∧
      IsSimulKnockReactorFeasible net sp bp (optFor nR) ∧
      ∀ vars' : BioreactorVars R KO, vars'.knockouts = y → vars'.numReactors = nR.1 →
        IsSimulKnockReactorFeasible net sp bp vars' →
          hourlyCost bp (optFor nR) ≤ hourlyCost bp vars' := fun nR ↦
    Classical.choose_spec (exists_isSimulKnockReactorOptimal_slice
      hsp hbp hBioMin hCostS hCostAcid hCostBase hO2Pos (Finset.mem_filter.mp nR.2).2)
  obtain ⟨nROpt, _, hnROptMin⟩ :=
    Finset.exists_min_image S.attach (fun nR ↦ hourlyCost bp (optFor nR)) hSNonempty.attach
  refine ⟨optFor nROpt, (hOptSpec nROpt).1, (hOptSpec nROpt).2.2.1, fun vars' hy' hvars' ↦ ?_⟩
  have hnR'Mem : vars'.numReactors ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hvars'.one_le_numReactors, hvars'.numReactors_le⟩,
      vars', hy', rfl, hvars'⟩
  exact le_trans (hnROptMin ⟨vars'.numReactors, hnR'Mem⟩ (Finset.mem_attach S _))
    ((hOptSpec ⟨vars'.numReactors, hnR'Mem⟩).2.2.2 vars' hy' rfl hvars')

/-- **Global existence of bilevel optimal `SimulKnockReactor` solutions**: under physical strain and
bioreactor parameters, positive minimum biomass growth, positive substrate/acid/base prices, and
positive oxygen uptake on all FBA-optimal fluxes, any feasible `SimulKnockReactor` problem admits a
globally optimal solution. -/
theorem exists_isSimulKnockReactorOptimal_of_feasible
    {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ (y : KO → ℝ) (v : R → ℝ),
      Optimization.IsBinaryVec y → knockoutCount y ≤ (sp.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx)
    (hne : ∃ vars : BioreactorVars R KO, IsSimulKnockReactorFeasible net sp bp vars) :
    ∃ varsOpt : BioreactorVars R KO, IsSimulKnockReactorOptimal net sp bp varsOpt := by
  classical
  let Q : (KO → Bool) → Prop := fun b ↦ ∃ vars : BioreactorVars R KO,
    vars.knockouts = decodeBinaryVec b ∧ IsSimulKnockReactorFeasible net sp bp vars
  let Y : Finset (KO → Bool) := Finset.univ.filter Q
  obtain ⟨vars₀, hvars₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := exists_decodeBinaryVec_eq hvars₀.isBinaryVec
  have hYNonempty : Y.Nonempty := ⟨b₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ b₀, vars₀, hb₀.symm, hvars₀⟩⟩
  have hExY : ∀ b : Y, ∃ varsOpt : BioreactorVars R KO,
      varsOpt.knockouts = decodeBinaryVec b.1 ∧
        IsSimulKnockReactorFeasible net sp bp varsOpt ∧
        ∀ vars' : BioreactorVars R KO, vars'.knockouts = decodeBinaryVec b.1 →
          IsSimulKnockReactorFeasible net sp bp vars' →
            hourlyCost bp varsOpt ≤ hourlyCost bp vars' := by
    rintro ⟨b, hb⟩
    rcases (Finset.mem_filter.mp hb).2 with ⟨vars₁, hy₁, hvars₁⟩
    exact exists_isSimulKnockReactorOptimal_fixed_knockouts_of_feasible
      hsp hbp hBioMin hCostS hCostAcid hCostBase
      (fun flux hFlux ↦ hO2Pos (decodeBinaryVec b) flux
        (hy₁ ▸ hvars₁.isBinaryVec) (hy₁ ▸ hvars₁.knockoutCount_le) hFlux)
      ⟨vars₁, hy₁, hvars₁⟩
  let optForY : Y → BioreactorVars R KO := fun b ↦ Classical.choose (hExY b)
  have hOptSpec : ∀ b : Y, (optForY b).knockouts = decodeBinaryVec b.1 ∧
      IsSimulKnockReactorFeasible net sp bp (optForY b) ∧
      ∀ vars' : BioreactorVars R KO, vars'.knockouts = decodeBinaryVec b.1 →
        IsSimulKnockReactorFeasible net sp bp vars' →
          hourlyCost bp (optForY b) ≤ hourlyCost bp vars' :=
    fun b ↦ Classical.choose_spec (hExY b)
  obtain ⟨bOpt, _, hbOptMin⟩ :=
    Finset.exists_min_image Y.attach (fun b ↦ hourlyCost bp (optForY b)) hYNonempty.attach
  refine ⟨optForY bOpt, (hOptSpec bOpt).2.1, fun vars' hvars' ↦ ?_⟩
  obtain ⟨b', hb'⟩ := exists_decodeBinaryVec_eq hvars'.isBinaryVec
  have hb'Mem : b' ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ b', vars', hb'.symm, hvars'⟩
  exact le_trans (hbOptMin ⟨b', hb'Mem⟩ (Finset.mem_attach Y _))
    ((hOptSpec ⟨b', hb'Mem⟩).2.2 vars' hb'.symm hvars')

/-- **Global existence of single-level optimal `SimulKnockReactor` solutions**: under physical
strain and bioreactor parameters, positive minimum biomass growth, positive substrate/acid/base
prices, and positive oxygen uptake on all FBA-optimal fluxes, any feasible single-level
`SimulKnockReactor` problem admits a globally optimal solution `(varsOpt, dOpt)`. -/
theorem exists_isSimulKnockReactorSingleLevelOptimal_of_feasible
    {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ (y : KO → ℝ) (v : R → ℝ),
      Optimization.IsBinaryVec y → knockoutCount y ≤ (sp.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx)
    (hne : ∃ (vars : BioreactorVars R KO) (d : FBADuals M R),
      IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    ∃ (varsOpt : BioreactorVars R KO) (dOpt : FBADuals M R),
      IsSimulKnockReactorSingleLevelOptimal net sp bp varsOpt dOpt := by
  obtain ⟨vars₀, _, hvars₀⟩ := hne
  obtain ⟨varsOpt, hOpt⟩ := exists_isSimulKnockReactorOptimal_of_feasible
    hsp hbp hBioMin hCostS hCostAcid hCostBase hO2Pos ⟨vars₀, hvars₀.isSimulKnockReactorFeasible⟩
  obtain ⟨dOpt, hdOpt⟩ := isSimulKnockReactorOptimal_iff_exists_singleLevel.mp hOpt
  exact ⟨varsOpt, dOpt, hdOpt⟩

end GlobalOptimality

end Papers.arxiv_2507_10128
