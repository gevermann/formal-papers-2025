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

public import Papers.arxiv_2507_10128.Defs

import Mathlib.Tactic.Linarith

/-!
# Physical Parameter Validity Regimes for `SimulKnockReactor`

Positivity, ordering, and thermodynamic validity predicates for strain and bioreactor parameter
records (`StrainParams` and `BioreactorParams`), together with sample and large-capacity
parameter regimes from `main.tex` (Section 2.2, l. 524, and
Appendix Tables A.1–A.2, ll. 1267–1347). All results use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_10128.IsPhysicalStrainParams`: physical positivity and fraction bounds for
  `StrainParams`.
- `Papers.arxiv_2507_10128.IsPhysicalBioreactorParams`: positivity, ordering, and thermal bounds
  for `BioreactorParams`.
- `Papers.arxiv_2507_10128.isPhysicalStrainParams_sample`,
  `Papers.arxiv_2507_10128.isPhysicalBioreactorParams_sample`: validity of the baseline
  parameter records `sampleStrainParams` and `sampleBioreactorParams`.
- `Papers.arxiv_2507_10128.largeCapacityBioreactorParams`,
  `Papers.arxiv_2507_10128.isPhysicalBioreactorParams_largeCapacity`: $10^6\,\mathrm{kg/a}$
  large-capacity numbering-up regime (`nRUpper = 100`, `vRUpper = 100 m³`) and its physical
  validity.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

/-- Physical positivity and domain validity conditions for `StrainParams`. -/
def IsPhysicalStrainParams (sp : StrainParams) : Prop :=
  0 ≤ sp.biomassFraction ∧ sp.biomassFraction ≤ 1 ∧ 0 < sp.monodConstant ∧
    0 < sp.molarMassSubstrate ∧ 0 < sp.molarMassProduct ∧ 0 < sp.vBioOpt ∧
    0 < sp.carbonSubstrate ∧ 0 < sp.carbonProduct

lemma isPhysicalStrainParams_def (sp : StrainParams) : IsPhysicalStrainParams sp =
      (0 ≤ sp.biomassFraction ∧ sp.biomassFraction ≤ 1 ∧ 0 < sp.monodConstant ∧
        0 < sp.molarMassSubstrate ∧ 0 < sp.molarMassProduct ∧ 0 < sp.vBioOpt ∧
        0 < sp.carbonSubstrate ∧ 0 < sp.carbonProduct) := rfl
@[simp, grind =] lemma isPhysicalStrainParams_iff (sp : StrainParams) :
    IsPhysicalStrainParams sp ↔
      0 ≤ sp.biomassFraction ∧ sp.biomassFraction ≤ 1 ∧ 0 < sp.monodConstant ∧
        0 < sp.molarMassSubstrate ∧ 0 < sp.molarMassProduct ∧ 0 < sp.vBioOpt ∧
        0 < sp.carbonSubstrate ∧ 0 < sp.carbonProduct := Iff.rfl
namespace IsPhysicalStrainParams
variable {sp : StrainParams}
lemma biomassFraction_nonneg (h : IsPhysicalStrainParams sp) : 0 ≤ sp.biomassFraction := h.1
lemma biomassFraction_le_one (h : IsPhysicalStrainParams sp) : sp.biomassFraction ≤ 1 := h.2.1
lemma monodConstant_pos (h : IsPhysicalStrainParams sp) : 0 < sp.monodConstant := h.2.2.1
lemma molarMassSubstrate_pos (h : IsPhysicalStrainParams sp) : 0 < sp.molarMassSubstrate :=
  h.2.2.2.1
lemma molarMassProduct_pos (h : IsPhysicalStrainParams sp) : 0 < sp.molarMassProduct := h.2.2.2.2.1
lemma vBioOpt_pos (h : IsPhysicalStrainParams sp) : 0 < sp.vBioOpt := h.2.2.2.2.2.1
lemma carbonSubstrate_pos (h : IsPhysicalStrainParams sp) : 0 < sp.carbonSubstrate :=
    h.2.2.2.2.2.2.1
lemma carbonProduct_pos (h : IsPhysicalStrainParams sp) : 0 < sp.carbonProduct := h.2.2.2.2.2.2.2
end IsPhysicalStrainParams

/-- Physical positivity, ordering, and thermodynamic validity conditions for
`BioreactorParams`. -/
def IsPhysicalBioreactorParams (bp : BioreactorParams) : Prop :=
  1 < bp.alpha ∧ 1 ≤ bp.beta ∧ 0 < bp.delta ∧ 0 < bp.etaCompress ∧ bp.etaCompress ≤ 1 ∧
    0 < bp.etaPump ∧ bp.etaPump ≤ 1 ∧ 0 < bp.rhoCooling ∧ 0 < bp.rhoCulture ∧ 0 < bp.rhoO2 ∧
    0 ≤ bp.phi ∧ bp.phi < 1 ∧ 0 < bp.cO2Equil ∧ 0 < bp.cPHeat ∧ 0 ≤ bp.costAcid ∧
    0 ≤ bp.costBase ∧ 0 ≤ bp.costCooling ∧ 0 ≤ bp.costPower ∧ 0 < bp.costReactorRef ∧
    0 ≤ bp.costS ∧ 0 < bp.gravity ∧ 0 < bp.molarMassAcid ∧ 0 < bp.molarMassBase ∧
    0 < bp.molarMassO2 ∧ 1 ≤ bp.nRUpper ∧ 0 < bp.p0 ∧ bp.p0 ≤ bp.pAir ∧
    bp.pHMin < bp.pHLower ∧ bp.pHLower ≤ bp.pHOpt ∧ bp.pHOpt ≤ bp.pHUpper ∧
    bp.pHUpper < bp.pHMax ∧ 0 < bp.aspectRatio ∧ 0 < bp.tAmortization ∧ 0 < bp.tAnnual ∧
    0 < bp.tCoolingIn ∧ bp.tCoolingIn < bp.tMean ∧ bp.tMean < bp.tCoolingOut ∧
    bp.tCoolingOut < bp.tCulture ∧ 0 < bp.idealGasConst ∧ 0 < bp.vRRef ∧
    bp.vRRef ≤ bp.vRUpper ∧ 0 < bp.annualProdCapacity

lemma isPhysicalBioreactorParams_def (bp : BioreactorParams) :
    IsPhysicalBioreactorParams bp = (1 < bp.alpha ∧ 1 ≤ bp.beta ∧ 0 < bp.delta ∧
      0 < bp.etaCompress ∧ bp.etaCompress ≤ 1 ∧ 0 < bp.etaPump ∧ bp.etaPump ≤ 1 ∧
      0 < bp.rhoCooling ∧ 0 < bp.rhoCulture ∧ 0 < bp.rhoO2 ∧ 0 ≤ bp.phi ∧ bp.phi < 1 ∧
      0 < bp.cO2Equil ∧ 0 < bp.cPHeat ∧ 0 ≤ bp.costAcid ∧ 0 ≤ bp.costBase ∧
      0 ≤ bp.costCooling ∧ 0 ≤ bp.costPower ∧ 0 < bp.costReactorRef ∧ 0 ≤ bp.costS ∧
      0 < bp.gravity ∧ 0 < bp.molarMassAcid ∧ 0 < bp.molarMassBase ∧ 0 < bp.molarMassO2 ∧
      1 ≤ bp.nRUpper ∧ 0 < bp.p0 ∧ bp.p0 ≤ bp.pAir ∧ bp.pHMin < bp.pHLower ∧
      bp.pHLower ≤ bp.pHOpt ∧ bp.pHOpt ≤ bp.pHUpper ∧ bp.pHUpper < bp.pHMax ∧
      0 < bp.aspectRatio ∧ 0 < bp.tAmortization ∧ 0 < bp.tAnnual ∧ 0 < bp.tCoolingIn ∧
      bp.tCoolingIn < bp.tMean ∧ bp.tMean < bp.tCoolingOut ∧ bp.tCoolingOut < bp.tCulture ∧
      0 < bp.idealGasConst ∧ 0 < bp.vRRef ∧ bp.vRRef ≤ bp.vRUpper ∧
      0 < bp.annualProdCapacity) := rfl
@[simp, grind =] lemma isPhysicalBioreactorParams_iff (bp : BioreactorParams) :
    IsPhysicalBioreactorParams bp ↔ 1 < bp.alpha ∧ 1 ≤ bp.beta ∧ 0 < bp.delta ∧
      0 < bp.etaCompress ∧ bp.etaCompress ≤ 1 ∧ 0 < bp.etaPump ∧ bp.etaPump ≤ 1 ∧
      0 < bp.rhoCooling ∧ 0 < bp.rhoCulture ∧ 0 < bp.rhoO2 ∧ 0 ≤ bp.phi ∧ bp.phi < 1 ∧
      0 < bp.cO2Equil ∧ 0 < bp.cPHeat ∧ 0 ≤ bp.costAcid ∧ 0 ≤ bp.costBase ∧
      0 ≤ bp.costCooling ∧ 0 ≤ bp.costPower ∧ 0 < bp.costReactorRef ∧ 0 ≤ bp.costS ∧
      0 < bp.gravity ∧ 0 < bp.molarMassAcid ∧ 0 < bp.molarMassBase ∧ 0 < bp.molarMassO2 ∧
      1 ≤ bp.nRUpper ∧ 0 < bp.p0 ∧ bp.p0 ≤ bp.pAir ∧ bp.pHMin < bp.pHLower ∧
      bp.pHLower ≤ bp.pHOpt ∧ bp.pHOpt ≤ bp.pHUpper ∧ bp.pHUpper < bp.pHMax ∧
      0 < bp.aspectRatio ∧ 0 < bp.tAmortization ∧ 0 < bp.tAnnual ∧ 0 < bp.tCoolingIn ∧
      bp.tCoolingIn < bp.tMean ∧ bp.tMean < bp.tCoolingOut ∧ bp.tCoolingOut < bp.tCulture ∧
      0 < bp.idealGasConst ∧ 0 < bp.vRRef ∧ bp.vRRef ≤ bp.vRUpper ∧
      0 < bp.annualProdCapacity := Iff.rfl
namespace IsPhysicalBioreactorParams
variable {bp : BioreactorParams}
lemma one_lt_alpha (h : IsPhysicalBioreactorParams bp) : 1 < bp.alpha := h.1
lemma one_le_beta (h : IsPhysicalBioreactorParams bp) : 1 ≤ bp.beta := h.2.1
lemma beta_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.beta := lt_of_lt_of_le zero_lt_one h.2.1
lemma delta_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.delta := h.2.2.1
lemma etaCompress_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.etaCompress := h.2.2.2.1
lemma etaPump_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.etaPump := h.2.2.2.2.2.1
lemma rhoCooling_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.rhoCooling := h.2.2.2.2.2.2.2.1
lemma rhoCulture_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.rhoCulture := h.2.2.2.2.2.2.2.2.1
lemma rhoO2_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.rhoO2 := h.2.2.2.2.2.2.2.2.2.1
lemma one_sub_phi_pos (h : IsPhysicalBioreactorParams bp) : 0 < 1 - bp.phi :=
  sub_pos.mpr h.2.2.2.2.2.2.2.2.2.2.2.1
lemma cO2Equil_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.cO2Equil :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma cPHeat_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.cPHeat :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma costAcid_nonneg (h : IsPhysicalBioreactorParams bp) : 0 ≤ bp.costAcid :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma costBase_nonneg (h : IsPhysicalBioreactorParams bp) : 0 ≤ bp.costBase :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma costCooling_nonneg (h : IsPhysicalBioreactorParams bp) : 0 ≤ bp.costCooling :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma costPower_nonneg (h : IsPhysicalBioreactorParams bp) : 0 ≤ bp.costPower :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma costReactorRef_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.costReactorRef :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma costS_nonneg (h : IsPhysicalBioreactorParams bp) : 0 ≤ bp.costS :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma gravity_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.gravity :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma molarMassAcid_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.molarMassAcid :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma molarMassBase_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.molarMassBase :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma molarMassO2_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.molarMassO2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma p0_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.p0 :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma p0_le_pAir (h : IsPhysicalBioreactorParams bp) : bp.p0 ≤ bp.pAir :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma pHMin_lt_pHLower (h : IsPhysicalBioreactorParams bp) : bp.pHMin < bp.pHLower :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma pHUpper_lt_pHMax (h : IsPhysicalBioreactorParams bp) : bp.pHUpper < bp.pHMax :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma aspectRatio_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.aspectRatio :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma tAmortization_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.tAmortization :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma tAnnual_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.tAnnual :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma tCoolingIn_lt_tCoolingOut (h : IsPhysicalBioreactorParams bp) :
    bp.tCoolingIn < bp.tCoolingOut := by rw [isPhysicalBioreactorParams_iff] at h; linarith
lemma tCoolingOut_sub_tCoolingIn_pos (h : IsPhysicalBioreactorParams bp) :
    0 < bp.tCoolingOut - bp.tCoolingIn := sub_pos.mpr h.tCoolingIn_lt_tCoolingOut
lemma idealGasConst_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.idealGasConst :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma vRRef_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.vRRef :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma annualProdCapacity_pos (h : IsPhysicalBioreactorParams bp) : 0 < bp.annualProdCapacity :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end IsPhysicalBioreactorParams

/-- The baseline strain parameter record `sampleStrainParams` is physically valid. -/
theorem isPhysicalStrainParams_sample : IsPhysicalStrainParams sampleStrainParams := by
  rw [isPhysicalStrainParams_iff, sampleStrainParams_def]; norm_num

/-- The baseline bioreactor parameter record `sampleBioreactorParams` is physically valid. -/
theorem isPhysicalBioreactorParams_sample :
    IsPhysicalBioreactorParams sampleBioreactorParams := by
  rw [isPhysicalBioreactorParams_iff, sampleBioreactorParams_def]; norm_num

/-- Large-capacity bioreactor parameter regime (`10^6 kg/a` annual production capacity with
numbering-up upper bounds `nRUpper = 100` and `vRUpper = 100 m³`). -/
noncomputable def largeCapacityBioreactorParams : BioreactorParams :=
  { sampleBioreactorParams with
    nRUpper := 100
    vRUpper := 100
    annualProdCapacity := 1000000 }

/-- Unfolding equality for `largeCapacityBioreactorParams`. -/
lemma largeCapacityBioreactorParams_def :
    largeCapacityBioreactorParams =
      { sampleBioreactorParams with
        nRUpper := 100
        vRUpper := 100
        annualProdCapacity := 1000000 } := rfl

/-- The large-capacity bioreactor parameter regime `largeCapacityBioreactorParams` is physically
valid. -/
theorem isPhysicalBioreactorParams_largeCapacity :
    IsPhysicalBioreactorParams largeCapacityBioreactorParams := by
  rw [isPhysicalBioreactorParams_iff, largeCapacityBioreactorParams_def,
    sampleBioreactorParams_def]
  norm_num

end Papers.arxiv_2507_10128
