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

public import PaperLib.Optimization.Bilevel.Classical
public import Papers.arxiv_2507_10128.SimulKnock

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Non-Vacuity Witnesses and Canonical Mixed-Integer Bilevel Bridge

Constructive non-vacuity and counterexample witnesses on `sampleNetwork`, `competingNetwork`, and
`sampleStrainParams` for `SimulKnock` and `OptKnock`, together with the canonical
`Optimization.Bilevel.MixedIntBilevelProgram` encoding `optKnockBilevelProgram` and its exact
reaction-set, inducible-region, and optimistic-optimum bridge theorems.

## Main declarations

- **Networks**: `Papers.arxiv_2507_10128.competingNetwork`.
- **Canonical `MixedIntBilevelProgram` bridge**:
  `Papers.arxiv_2507_10128.optKnockBilevelProgram`,
  `Papers.arxiv_2507_10128.mem_mixedIntReactionSet_optKnockBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.mem_mixedIntInducibleRegion_optKnockBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.isMixedIntOptimisticOptimum_optKnockBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.exists_isMixedIntOptimisticOptimum_sampleNetwork`.
- **Positive non-vacuity witnesses**:
  `Papers.arxiv_2507_10128.exists_isSimulKnockSingleLevelFeasible_sampleNetwork`,
  `Papers.arxiv_2507_10128.exists_isSimulKnockOptimal_competingNetwork`,
  `Papers.arxiv_2507_10128.exists_isOptKnockSingleLevelOptimal_sampleNetwork`,
  `Papers.arxiv_2507_10128.exists_isOptKnockOptimal_sampleNetwork`,
  `Papers.arxiv_2507_10128.carbonMolarYield_glucose_formate_benchmark`.
- **Negative witnesses**:
  `Papers.arxiv_2507_10128.not_isSimulKnockFeasible_sampleNetwork_of_allActive`,
  `Papers.arxiv_2507_10128.exists_not_isSimulKnockFeasible_massBalance`,
  `Papers.arxiv_2507_10128.exists_not_isOptKnockFeasible_zeroMaxKnockouts`.

## Source correspondence

`main.tex`:
- Section 2.1, Eqs. (1)–(6) (`ll. 386–423`) and Section 3.3 (`ll. 923–999`): non-vacuity and
  infeasibility witnesses for `SimulKnock` and `OptKnock`, and mixed-integer bilevel bridge.
- Section 3.4 (`ll. 1043–1047`): 56% glucose-to-formate carbon molar yield benchmark.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

/-! ### Non-vacuity and negative witnesses on `sampleNetwork` and `sampleStrainParams` -/

section Witnesses

private lemma sampleNetwork_bioIdx : sampleNetwork.bioIdx = 1 := rfl
private lemma sampleNetwork_substrateIdx : sampleNetwork.substrateIdx = 0 := rfl
private lemma sampleNetwork_productIdx : sampleNetwork.productIdx = 2 := rfl
private lemma sampleNetwork_vLower (j : Fin 3) : sampleNetwork.vLower j = 0 := rfl
private lemma sampleNetwork_vUpper (j : Fin 3) :
    sampleNetwork.vUpper j = match j with | 0 => 10 | 1 => 1 | 2 => 10 := rfl
private lemma sampleNetwork_stoich (i : Fin 2) (j : Fin 3) : sampleNetwork.stoich i j =
    match i, j with | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1 :=
  by fin_cases i <;> fin_cases j <;> rfl
private lemma sampleNetwork_knockoutMap (j : Fin 3) (k : Fin 2) : sampleNetwork.knockoutMap j k =
    match j, k with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, 0 => 0 | 2, 1 => 1 :=
  by fin_cases j <;> fin_cases k <;> rfl
private lemma sampleStrainParams_biomassFraction :
    sampleStrainParams.biomassFraction = 1 / 10 := rfl
private lemma sampleStrainParams_monodConstant : sampleStrainParams.monodConstant = 11 / 250 := rfl
private lemma sampleStrainParams_molarMassSubstrate :
    sampleStrainParams.molarMassSubstrate = 9 / 50 := rfl
private lemma sampleStrainParams_molarMassProduct :
    sampleStrainParams.molarMassProduct = 23 / 500 := rfl
private lemma sampleStrainParams_vBioOpt : sampleStrainParams.vBioOpt = 73 / 100 := rfl

private lemma sample_knockoutMap_mulVec (y : Fin 2 → ℝ) :
    (sampleNetwork.knockoutMap *ᵥ y) 0 = y 0 ∧ (sampleNetwork.knockoutMap *ᵥ y) 1 = y 1 ∧
      (sampleNetwork.knockoutMap *ᵥ y) 2 = y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sampleNetwork_knockoutMap]
private def sampleDualE1 : FBADuals (Fin 2) (Fin 3) :=
  { muStoich := 0, lambdaBio := 0, alphaLower := 0, alphaUpper := fun j ↦ if j = 1 then 1 else 0 }
private lemma sampleDualE1_feasible (net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2))
    (hstoich : net.stoich = sampleNetwork.stoich) (hbio : net.bioIdx = 1) :
    IsFBADualFeasible net sampleDualE1 := by
  rw [isFBADualFeasible_iff]
  refine ⟨le_rfl, fun _ ↦ le_rfl, fun j ↦ by fin_cases j <;> norm_num [sampleDualE1], fun j ↦ ?_⟩
  rw [hbio, hstoich]; fin_cases j <;> simp only [Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_two, sampleNetwork_stoich, sampleDualE1] <;> norm_num
private lemma isBinaryVec_ones_fin2 : Optimization.IsBinaryVec (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [Optimization.isBinaryVec_iff]; intro _; exact Optimization.isBinary_one
private lemma isFBAPrimalFeasible_fin2_fin3
    {net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2)} {v : Fin 3 → ℝ}
    (hbioIdx : net.bioIdx = 1) (hkm : net.knockoutMap = sampleNetwork.knockoutMap)
    (hvLo : ∀ j, net.vLower j = 0) (hst : net.stoich *ᵥ v = 0)
    (hbounds : ∀ j : Fin 3, 0 ≤ v j ∧ v j ≤ net.vUpper j)
    (hwt : sampleStrainParams.biomassFraction * net.vBioWT ≤ v 1) :
    IsFBAPrimalFeasible net sampleStrainParams (fun _ ↦ 1) v := by
  rw [isFBAPrimalFeasible_iff]
  refine ⟨hst, by rw [hbioIdx]; exact hwt, fun j ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := sample_knockoutMap_mulVec (fun _ ↦ 1)
  rw [lowerFluxBound_apply, upperFluxBound_apply, hkm, hvLo]
  fin_cases j <;> simp [h0, h1, h2, hbounds 0, hbounds 1, hbounds 2]

private lemma isOptKnockOptimal_sampleNetwork_aux :
    IsOptKnockOptimal sampleNetwork sampleStrainParams (fun _ ↦ 1)
      (fun j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 1) := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 1
  have hv_feas := isFBAPrimalFeasible_fin2_fin3 (net := sampleNetwork) (v := v) rfl rfl
    sampleNetwork_vLower (funext fun i ↦ by fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sampleNetwork_stoich, v])
    (fun j ↦ by fin_cases j <;> norm_num [sampleNetwork_vUpper, v])
    (by rw [sampleStrainParams_biomassFraction, show sampleNetwork.vBioWT = 1 from rfl]
        norm_num [v])
  have hgap : fbaDualObj sampleNetwork sampleStrainParams y sampleDualE1 =
      fbaPrimalObj sampleNetwork v := by
    rw [fbaDualObj_apply, fbaPrimalObj_apply, sampleNetwork_bioIdx, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [upperFluxBound_apply, lowerFluxBound_apply, (sample_knockoutMap_mulVec y).1,
      (sample_knockoutMap_mulVec y).2.1, (sample_knockoutMap_mulVec y).2.2,
      sampleNetwork_vLower, sampleNetwork_vUpper, sampleDualE1, y, v]
  refine ⟨⟨isBinaryVec_ones_fin2, by rw [knockoutCount_ones,
      show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num,
    isFBAPrimalOptimal_of_duality_gap_eq hv_feas
      (sampleDualE1_feasible sampleNetwork rfl rfl) hgap⟩, fun y' v' hv' ↦ ?_⟩
  have hf := hv'.isFBAPrimalOptimal.isFBAPrimalFeasible
  have hst := congrFun hf.stoich_eq 1; have hup := hf.le_upper 1
  have hy'1 : y' 1 ≤ 1 := (hv'.isBinaryVec.isUnitIntervalVec 1).2
  rw [upperFluxBound_apply, sampleNetwork_vUpper, (sample_knockoutMap_mulVec y').2.1] at hup
  dsimp only at hup; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    sampleNetwork_stoich, Pi.zero_apply, zero_mul, one_mul, neg_mul, zero_add] at hst
  rw [optKnockObj_apply, optKnockObj_apply, sampleNetwork_productIdx]; dsimp only [v]; linarith

/-- Non-degenerate `SimulKnock` single-level and bilevel feasibility witness under
`sampleStrainParams` (`vBioOpt = 73/100`) on `sampleNetwork` with biomass cap `1/2 < 73/100`,
attaining strictly positive concentrations, fluxes, and space-time yield. -/
theorem exists_isSimulKnockSingleLevelFeasible_sampleNetwork :
    let net := { sampleNetwork with
      vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ (vars : SimulKnockVars (Fin 3) (Fin 2)) (d : FBADuals (Fin 2) (Fin 3)),
      0 < vars.cBio ∧ 0 < vars.cP ∧ 0 < vars.cSFeed ∧ 0 < spaceTimeYield net vars ∧
        IsSimulKnockSingleLevelFeasible net sampleStrainParams vars d ∧
        IsSimulKnockFeasible net sampleStrainParams vars := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) := { sampleNetwork with
    vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2
  let vars : SimulKnockVars (Fin 3) (Fin 2) :=
    { knockouts := y, cSFeed := 262 / 575, cP := 23 / 500, cBio := 1, flux := v }
  have hv_feas := isFBAPrimalFeasible_fin2_fin3 (net := net) (v := v) rfl rfl
    sampleNetwork_vLower (funext fun i ↦ by fin_cases i <;>
      norm_num [net, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sampleNetwork_stoich, v])
    (fun j ↦ by fin_cases j <;> norm_num [net, v])
    (by rw [sampleStrainParams_biomassFraction]; norm_num [net, v])
  have hgap : fbaDualObj net sampleStrainParams y sampleDualE1 = fbaPrimalObj net v := by
    rw [fbaDualObj_apply, fbaPrimalObj_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [net, upperFluxBound_apply, lowerFluxBound_apply, (sample_knockoutMap_mulVec y).1,
      (sample_knockoutMap_mulVec y).2.1, (sample_knockoutMap_mulVec y).2.2,
      sampleNetwork_vLower, sampleNetwork_bioIdx, sampleDualE1, y, v]
  have hsingle : IsSimulKnockSingleLevelFeasible net sampleStrainParams vars sampleDualE1 := by
    rw [isSimulKnockSingleLevelFeasible_iff]
    refine ⟨isBinaryVec_ones_fin2, by rw [knockoutCount_ones,
        show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num,
      by norm_num [vars], by norm_num [vars], by norm_num [vars],
      by norm_num [net, sampleNetwork_bioIdx, vars, v],
      by rw [sampleStrainParams_vBioOpt]; norm_num [net, sampleNetwork_bioIdx, vars, v],
      by rw [monodSubstrateConc_apply, sampleStrainParams_monodConstant, sampleStrainParams_vBioOpt,
          sampleStrainParams_molarMassSubstrate]
         norm_num [net, sampleNetwork_substrateIdx, sampleNetwork_bioIdx, vars, v],
      by rw [sampleStrainParams_molarMassProduct]
         norm_num [net, sampleNetwork_productIdx, sampleNetwork_bioIdx, vars, v],
      ⟨hv_feas, sampleDualE1_feasible net rfl rfl, hgap⟩⟩
  refine ⟨vars, sampleDualE1, by norm_num [vars], by norm_num [vars], by norm_num [vars], ?_,
    hsingle, hsingle.isSimulKnockFeasible⟩
  rw [spaceTimeYield_apply]; norm_num [net, sampleNetwork_bioIdx, vars, v]

/-- Competing-pathway 3-reaction metabolic network with substrate uptake capped at `1/2`, forcing
zero byproduct flux at maximal growth. -/
noncomputable def competingNetwork : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
  { sampleNetwork with
    stoich := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => -1
    vUpper := fun j ↦ match j with | 0 => 1 / 2 | 1 => 1 | 2 => 1
    vBioWT := 1 / 2 }

private lemma competingNetwork_stoich (i : Fin 2) (j : Fin 3) :
    competingNetwork.stoich i j = match j with | 0 => 1 | 1 => -1 | 2 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl
private lemma competingNetwork_vUpper (j : Fin 3) :
    competingNetwork.vUpper j = match j with | 0 => 1 / 2 | 1 => 1 | 2 => 1 := rfl

/-- Non-degenerate `IsSimulKnockOptimal` and `IsSimulKnockSingleLevelOptimal` witness on
`competingNetwork` under `sampleStrainParams`, attaining positive growth and biomass concentration
with optimal zero byproduct secretion. -/
theorem exists_isSimulKnockOptimal_competingNetwork :
    ∃ (vars : SimulKnockVars (Fin 3) (Fin 2)) (d : FBADuals (Fin 2) (Fin 3)),
      0 < vars.cBio ∧ 0 < vars.cSFeed ∧ 0 < vars.flux competingNetwork.bioIdx ∧
        IsSimulKnockSingleLevelOptimal competingNetwork sampleStrainParams vars d ∧
        IsSimulKnockOptimal competingNetwork sampleStrainParams vars := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0
  let vars : SimulKnockVars (Fin 3) (Fin 2) :=
    { knockouts := y, cSFeed := 11 / 115 + 9 / 50, cP := 0, cBio := 1, flux := v }
  let d : FBADuals (Fin 2) (Fin 3) :=
    { muStoich := fun i ↦ if i = 0 then -1 else 0, lambdaBio := 0
      alphaLower := fun j ↦ if j = 2 then 1 else 0
      alphaUpper := fun j ↦ if j = 0 then 1 else 0 }
  have hkm : competingNetwork.knockoutMap = sampleNetwork.knockoutMap := rfl
  have hbio : competingNetwork.bioIdx = 1 := rfl
  have hvLo : ∀ j : Fin 3, competingNetwork.vLower j = 0 := fun _ ↦ rfl
  have hmap : ∀ w : Fin 2 → ℝ, (competingNetwork.knockoutMap *ᵥ w) 0 = w 0 ∧
      (competingNetwork.knockoutMap *ᵥ w) 1 = w 1 ∧
      (competingNetwork.knockoutMap *ᵥ w) 2 = w 1 := fun w ↦ hkm ▸ sample_knockoutMap_mulVec w
  have hv_feas := isFBAPrimalFeasible_fin2_fin3 (net := competingNetwork) (v := v) rfl rfl hvLo
    (funext fun i ↦ by fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, competingNetwork_stoich, v])
    (fun j ↦ by fin_cases j <;> norm_num [competingNetwork_vUpper, v])
    (by rw [show competingNetwork.vBioWT = 1 / 2 from rfl, sampleStrainParams_biomassFraction]
        norm_num [v])
  have hd_feas : IsFBADualFeasible competingNetwork d := by
    rw [isFBADualFeasible_iff]
    refine ⟨le_rfl, fun j ↦ by fin_cases j <;> norm_num [d],
      fun j ↦ by fin_cases j <;> norm_num [d], fun j ↦ ?_⟩
    rw [hbio]; fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two, competingNetwork_stoich, d] <;> norm_num
  have hgap :
      fbaDualObj competingNetwork sampleStrainParams y d = fbaPrimalObj competingNetwork v := by
    rw [fbaDualObj_apply, fbaPrimalObj_apply, hbio, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [upperFluxBound_apply, lowerFluxBound_apply, hvLo, competingNetwork_vUpper,
      (hmap y).1, (hmap y).2.1, (hmap y).2.2, y, v, d]
  have hsingle : IsSimulKnockSingleLevelFeasible competingNetwork sampleStrainParams vars d := by
    rw [isSimulKnockSingleLevelFeasible_iff]
    refine ⟨isBinaryVec_ones_fin2, by rw [knockoutCount_ones,
        show sampleStrainParams.maxKnockouts = 1 from rfl]; norm_num,
      by norm_num [vars], by norm_num [vars], by norm_num [vars], by rw [hbio]; norm_num [vars, v],
      by rw [hbio, sampleStrainParams_vBioOpt]; norm_num [vars, v],
      by rw [monodSubstrateConc_apply, sampleStrainParams_monodConstant, sampleStrainParams_vBioOpt,
          sampleStrainParams_molarMassSubstrate, hbio,
          show competingNetwork.substrateIdx = 0 from rfl]; norm_num [vars, v],
      by rw [sampleStrainParams_molarMassProduct, show competingNetwork.productIdx = 2 from rfl,
          hbio]; norm_num [vars, v],
      ⟨hv_feas, hd_feas, hgap⟩⟩
  have hsingle_opt : IsSimulKnockSingleLevelOptimal competingNetwork sampleStrainParams vars d :=
    ⟨hsingle, fun vars' _ h' ↦ ?_⟩
  · exact ⟨vars, d, by norm_num [vars], by norm_num [vars],
      by rw [hbio]; norm_num [vars, v], hsingle_opt, hsingle_opt.isSimulKnockOptimal⟩
  · have h'f := h'.isSimulKnockFeasible; have hf := h'f.isFBAPrimalOptimal.isFBAPrimalFeasible
    have h0_up := hf.le_upper 0; have h1_up := hf.le_upper 1
    have h2_lo := hf.lower_le 2; have hst := congrFun hf.stoich_eq 0; have hbio_ge := hf.bio_ge
    rw [upperFluxBound_apply, competingNetwork_vUpper, (hmap vars'.knockouts).1] at h0_up
    rw [upperFluxBound_apply, competingNetwork_vUpper, (hmap vars'.knockouts).2.1] at h1_up
    rw [lowerFluxBound_apply, hvLo, (hmap vars'.knockouts).2.2, zero_mul] at h2_lo
    rw [hbio, show competingNetwork.vBioWT = 1 / 2 from rfl,
      sampleStrainParams_biomassFraction] at hbio_ge
    dsimp only at h0_up h1_up; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      competingNetwork_stoich, Pi.zero_apply, one_mul, neg_mul] at hst
    have hy0 : vars'.knockouts 0 = 1 :=
      (h'f.isBinaryVec 0).eq_one_of_ne_zero fun hz ↦ by rw [hz] at h0_up; linarith
    have hy1 : vars'.knockouts 1 = 1 :=
      (h'f.isBinaryVec 1).eq_one_of_ne_zero fun hz ↦ by rw [hz] at h1_up; linarith
    have hy_eq : vars'.knockouts = fun _ ↦ 1 :=
      funext fun k ↦ by fin_cases k <;> [exact hy0; exact hy1]
    have hopt_bio := h'f.isFBAPrimalOptimal.le_fbaPrimalObj (hy_eq ▸ hv_feas)
    rw [fbaPrimalObj_apply, fbaPrimalObj_apply, hbio] at hopt_bio; dsimp only [v] at hopt_bio
    have hv0_le : vars'.flux 0 ≤ 1 / 2 := by rw [hy0] at h0_up; linarith
    have hv2_eq : vars'.flux 2 = 0 := by linarith
    rw [spaceTimeYield_eq_productFlux_mul h'f, show competingNetwork.productIdx = 2 from rfl,
      hv2_eq, spaceTimeYield_apply, hbio]; norm_num [vars, v]

/-- Non-vacuity witness for `IsOptKnockSingleLevelOptimal` on unmodified `sampleNetwork` and
`sampleStrainParams`: all-active `(y = 1, v = ![2, 1, 1])` with dual certificate `sampleDualE1`
attains single-level and bilevel `OptKnock` optimality with positive product flux `1`. -/
theorem exists_isOptKnockSingleLevelOptimal_sampleNetwork :
    ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ) (d : FBADuals (Fin 2) (Fin 3)),
      0 < optKnockObj sampleNetwork v ∧
        IsOptKnockSingleLevelOptimal sampleNetwork sampleStrainParams y v d ∧
        IsOptKnockOptimal sampleNetwork sampleStrainParams y v := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 1
  have hopt := isOptKnockOptimal_sampleNetwork_aux
  obtain ⟨d, hd⟩ := isOptKnockOptimal_iff_exists_singleLevel.mp hopt
  refine ⟨y, v, d, ?_, hd, hopt⟩
  rw [optKnockObj_apply, sampleNetwork_productIdx]; norm_num [v]

/-- Non-vacuity witness for `OptKnock` on unmodified `sampleNetwork` and `sampleStrainParams`:
all-active `(y = 1, v = ![2, 1, 1])` is both `IsOptKnockOptimal` and
`IsOptKnockSingleLevelFeasible`, with `carbonMolarYield = 1 / 12`. -/
theorem exists_isOptKnockOptimal_sampleNetwork :
    ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ) (d : FBADuals (Fin 2) (Fin 3)),
      0 < optKnockObj sampleNetwork v ∧
        carbonMolarYield sampleNetwork sampleStrainParams v = 1 / 12 ∧
        IsOptKnockSingleLevelFeasible sampleNetwork sampleStrainParams y v d ∧
        IsOptKnockOptimal sampleNetwork sampleStrainParams y v := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 1
  have hopt := isOptKnockOptimal_sampleNetwork_aux
  obtain ⟨d', hd'⟩ := isOptKnockFeasible_iff_exists_singleLevel.mp hopt.isOptKnockFeasible
  refine ⟨y, v, d', ?_, ?_, hd', hopt⟩
  · rw [optKnockObj_apply, sampleNetwork_productIdx]; norm_num [v]
  · rw [carbonMolarYield_eq_of_glucose_formate
        (show sampleStrainParams.carbonSubstrate = 6 from rfl)
        (show sampleStrainParams.carbonProduct = 1 from rfl),
      sampleNetwork_productIdx, sampleNetwork_substrateIdx]; norm_num [v]

/-- Exact carbon molar yield benchmark for glucose-to-formate conversion (`carbonSubstrate = 6`,
`carbonProduct = 1`) attaining `56%` at product-to-substrate flux ratio `84 / 25`. -/
theorem carbonMolarYield_glucose_formate_benchmark :
    let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 25 | 1 => 1 | 2 => 84
    carbonMolarYield sampleNetwork sampleStrainParams v = 56 / 100 := by
  dsimp only
  rw [carbonMolarYield_eq_of_glucose_formate (show sampleStrainParams.carbonSubstrate = 6 from rfl)
    (show sampleStrainParams.carbonProduct = 1 from rfl), sampleNetwork_productIdx,
    sampleNetwork_substrateIdx]; norm_num

/-- Negative `SimulKnock` witness on unmodified `sampleNetwork` and `sampleStrainParams`: under
all-active knockouts, lower-level FBA optimality forces `v_bio = 1 ≥ 73/100 = vBioOpt`,
violating the Monod domain bound `v_bio < vBioOpt`. -/
theorem not_isSimulKnockFeasible_sampleNetwork_of_allActive
    {vars : SimulKnockVars (Fin 3) (Fin 2)} (hy : vars.knockouts = fun _ ↦ 1) :
    ¬ IsSimulKnockFeasible sampleNetwork sampleStrainParams vars := by
  intro h
  have hvWT :=
    isOptKnockOptimal_sampleNetwork_aux.isOptKnockFeasible.isFBAPrimalOptimal.isFBAPrimalFeasible
  have hge := h.isFBAPrimalOptimal.le_fbaPrimalObj (hy ▸ hvWT); have hlt := h.bio_lt_vBioOpt
  rw [fbaPrimalObj_apply, fbaPrimalObj_apply, sampleNetwork_bioIdx] at hge
  rw [sampleStrainParams_vBioOpt, sampleNetwork_bioIdx] at hlt; linarith

/-- Negative `SimulKnock` mass-balance witness: setting substrate feed concentration to `0` at
positive biomass and uptake violates the Monod substrate mass balance. -/
theorem exists_not_isSimulKnockFeasible_massBalance :
    let net := { sampleNetwork with
      vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ vars : SimulKnockVars (Fin 3) (Fin 2),
      ¬ IsSimulKnockFeasible net sampleStrainParams vars := by
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) := { sampleNetwork with
    vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
  let vars : SimulKnockVars (Fin 3) (Fin 2) :=
    { knockouts := fun _ ↦ 1, cSFeed := 0, cP := 23 / 500, cBio := 1
      flux := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 2 }
  refine ⟨vars, fun h ↦ ?_⟩; have hbal := h.substrate_mass_balance
  rw [monodSubstrateConc_apply, sampleStrainParams_monodConstant, sampleStrainParams_vBioOpt,
    sampleStrainParams_molarMassSubstrate] at hbal
  norm_num [net, sampleNetwork_substrateIdx, sampleNetwork_bioIdx, vars] at hbal

/-- Negative `OptKnock` budget witness: knocking out reaction group `1` violates the zero
knockout-count budget `sp.maxKnockouts = 0`. -/
theorem exists_not_isOptKnockFeasible_zeroMaxKnockouts :
    let sp := { sampleStrainParams with maxKnockouts := 0 }
    ∃ y : Fin 2 → ℝ, Optimization.IsBinaryVec y ∧
      ∀ v : Fin 3 → ℝ, ¬ IsOptKnockFeasible sampleNetwork sp y v := by
  let sp := { sampleStrainParams with maxKnockouts := 0 }
  let y : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨y, ?_, fun v hv ↦ ?_⟩
  · rw [Optimization.isBinaryVec_iff]; intro k; fin_cases k <;> simp [Optimization.isBinary_iff, y]
  · have h1 := congrFun (isOptKnockFeasible_zero_knockouts_eq_one (sp := sp) rfl hv) 1
    norm_num [y] at h1

end Witnesses

/-! ### Canonical `MixedIntBilevelProgram` bridge for `OptKnock` -/

section MixedIntBilevelBridge

/-- Canonical `Optimization.Bilevel.MixedIntBilevelProgram` encoding the bilevel `OptKnock`
problem: upper integer variables `y : KO → ℝ` (`upperInt := Set.univ`, `0 ≤ y i ≤ 1`,
`knockoutCount y ≤ sp.maxKnockouts`) maximizing `optKnockObj net v` (minimizing `-optKnockObj net
v`) over lower-level continuous fluxes `v : R → ℝ` (`lowerInt := ∅`) maximizing `fbaPrimalObj net v`
(minimizing `-fbaPrimalObj net v`) subject to stoichiometric balance, biomass threshold, and
knockout-scaled flux bounds. -/
def optKnockBilevelProgram {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) :
    Optimization.Bilevel.MixedIntBilevelProgram KO R ((KO ⊕ KO) ⊕ Unit)
      ((M ⊕ M) ⊕ (Unit ⊕ (R ⊕ R))) where
  base :=
    { upperObj := fun _ v ↦ -optKnockObj net v
      lowerObj := fun _ v ↦ -fbaPrimalObj net v
      upperCon := fun p y _ ↦ match p with
        | .inl (.inl i) => -y i
        | .inl (.inr i) => y i - 1
        | .inr () => knockoutCount y - (sp.maxKnockouts : ℝ)
      lowerCon := fun q y v ↦ match q with
        | .inl (.inl m) => (net.stoich *ᵥ v) m
        | .inl (.inr m) => -(net.stoich *ᵥ v) m
        | .inr (.inl ()) => sp.biomassFraction * net.vBioWT - v net.bioIdx
        | .inr (.inr (.inl j)) => lowerFluxBound net y j - v j
        | .inr (.inr (.inr j)) => v j - upperFluxBound net y j }
  upperInt := Set.univ
  lowerInt := ∅

lemma optKnockBilevelProgram_def {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) :
    optKnockBilevelProgram net sp =
      { base :=
          { upperObj := fun _ v ↦ -optKnockObj net v
            lowerObj := fun _ v ↦ -fbaPrimalObj net v
            upperCon := fun p y _ ↦ match p with
              | .inl (.inl i) => -y i
              | .inl (.inr i) => y i - 1
              | .inr () => knockoutCount y - (sp.maxKnockouts : ℝ)
            lowerCon := fun q y v ↦ match q with
              | .inl (.inl m) => (net.stoich *ᵥ v) m
              | .inl (.inr m) => -(net.stoich *ᵥ v) m
              | .inr (.inl ()) => sp.biomassFraction * net.vBioWT - v net.bioIdx
              | .inr (.inr (.inl j)) => lowerFluxBound net y j - v j
              | .inr (.inr (.inr j)) => v j - upperFluxBound net y j }
        upperInt := Set.univ
        lowerInt := ∅ } := rfl

private lemma mem_lowerFeasibleSet_optKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) :
    v ∈ (optKnockBilevelProgram net sp).base.lowerFeasibleSet y ↔
      IsFBAPrimalFeasible net sp y v := by
  rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff, isFBAPrimalFeasible_iff]
  constructor
  · intro h
    refine ⟨funext fun m ↦ ?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · have h1 : (net.stoich *ᵥ v) m ≤ 0 := h (.inl (.inl m))
      have h2 : -(net.stoich *ᵥ v) m ≤ 0 := h (.inl (.inr m))
      rw [Pi.zero_apply]; linarith
    · have h3 : sp.biomassFraction * net.vBioWT - v net.bioIdx ≤ 0 := h (.inr (.inl ()))
      linarith
    · have h4 : lowerFluxBound net y j - v j ≤ 0 := h (.inr (.inr (.inl j)))
      linarith
    · have h5 : v j - upperFluxBound net y j ≤ 0 := h (.inr (.inr (.inr j)))
      linarith
  · rintro ⟨hst, hbio, hbounds⟩ q
    rcases q with (m | m) | (_ | (j | j))
    · change (net.stoich *ᵥ v) m ≤ 0; rw [hst, Pi.zero_apply]
    · change -(net.stoich *ᵥ v) m ≤ 0; rw [hst, Pi.zero_apply, neg_zero]
    · change sp.biomassFraction * net.vBioWT - v net.bioIdx ≤ 0; linarith
    · change lowerFluxBound net y j - v j ≤ 0; linarith [(hbounds j).1]
    · change v j - upperFluxBound net y j ≤ 0; linarith [(hbounds j).2]

private lemma upperCon_optKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) :
    (∀ p, (optKnockBilevelProgram net sp).base.upperCon p y v ≤ 0) ↔
      Optimization.IsUnitIntervalVec y ∧ knockoutCount y ≤ (sp.maxKnockouts : ℝ) := by
  rw [Optimization.isUnitIntervalVec_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have h0 : -y i ≤ 0 := h (.inl (.inl i))
      linarith
    · have h1 : y i - 1 ≤ 0 := h (.inl (.inr i))
      linarith
    · have h2 : knockoutCount y - (sp.maxKnockouts : ℝ) ≤ 0 := h (.inr ())
      linarith
  · rintro ⟨hunit, hcount⟩ p
    rcases p with (i | i) | _
    · change -y i ≤ 0; linarith [(hunit i).1]
    · change y i - 1 ≤ 0; linarith [(hunit i).2]
    · change knockoutCount y - (sp.maxKnockouts : ℝ) ≤ 0; linarith

private lemma isBinaryVec_iff_unitInterval_and_intPoints {KO : Type*} (y : KO → ℝ) :
    Optimization.IsBinaryVec y ↔ Optimization.IsUnitIntervalVec y ∧ y ∈ intPoints KO := by
  rw [Optimization.isBinaryVec_iff, Optimization.isUnitIntervalVec_iff, mem_intPoints_iff]
  constructor
  · intro hy
    refine ⟨fun i ↦ (hy i).mem_Icc, fun i ↦ ?_⟩
    rcases hy i with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  · rintro ⟨hunit, hint⟩ i
    obtain ⟨z, hz⟩ := hint i
    have hz0 : (0 : ℝ) ≤ (z : ℝ) := hz ▸ (hunit i).1
    have hz1 : (z : ℝ) ≤ 1 := hz ▸ (hunit i).2
    have hzi0 : 0 ≤ z := by exact_mod_cast hz0
    have hzi1 : z ≤ 1 := by exact_mod_cast hz1
    have hcases : z = 0 ∨ z = 1 := by omega
    rw [Optimization.isBinary_iff, ← hz]
    rcases hcases with rfl | rfl <;> simp

/-- Exact reaction-set equivalence for `optKnockBilevelProgram`: `v` lies in the mixed-integer
lower reaction set at `y` if and only if `v` is lower-level FBA primal optimal at `y`. -/
theorem mem_mixedIntReactionSet_optKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {y : KO → ℝ} {v : R → ℝ} :
    v ∈ Optimization.Bilevel.mixedIntReactionSet (optKnockBilevelProgram net sp) y ↔
      IsFBAPrimalOptimal net sp y v := by
  rw [Optimization.Bilevel.mem_mixedIntReactionSet_iff, isFBAPrimalOptimal_iff,
    mem_lowerFeasibleSet_optKnockBilevelProgram_iff]
  have hbot : (optKnockBilevelProgram net sp).lowerInt = ∅ := rfl
  have hobj : ∀ v' : R → ℝ,
      (optKnockBilevelProgram net sp).base.lowerObj y v ≤
        (optKnockBilevelProgram net sp).base.lowerObj y v' ↔
      fbaPrimalObj net v' ≤ fbaPrimalObj net v := fun v' ↦ by
    change -fbaPrimalObj net v ≤ -fbaPrimalObj net v' ↔ fbaPrimalObj net v' ≤ fbaPrimalObj net v
    exact neg_le_neg_iff
  simp only [hbot, mixedIntPoints_empty, Set.mem_univ, true_and, forall_const, hobj,
    mem_lowerFeasibleSet_optKnockBilevelProgram_iff]

/-- Exact inducible-region equivalence for `optKnockBilevelProgram`: `(y, v)` belongs to the
mixed-integer inducible region if and only if `(y, v)` is `OptKnock`-feasible. -/
theorem mem_mixedIntInducibleRegion_optKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {y : KO → ℝ} {v : R → ℝ} :
    (y, v) ∈ Optimization.Bilevel.mixedIntInducibleRegion (optKnockBilevelProgram net sp) ↔
      IsOptKnockFeasible net sp y v := by
  rw [Optimization.Bilevel.mem_mixedIntInducibleRegion_iff,
    Optimization.Bilevel.BilevelProgram.mem_constraintSet_iff, isOptKnockFeasible_iff,
    mem_mixedIntReactionSet_optKnockBilevelProgram_iff]
  dsimp only
  rw [upperCon_optKnockBilevelProgram_iff,
    ← Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff,
    mem_lowerFeasibleSet_optKnockBilevelProgram_iff]
  change ((Optimization.IsUnitIntervalVec y ∧ knockoutCount y ≤ (sp.maxKnockouts : ℝ)) ∧
      IsFBAPrimalFeasible net sp y v) ∧
      y ∈ mixedIntPoints Set.univ ∧ IsFBAPrimalOptimal net sp y v ↔
    Optimization.IsBinaryVec y ∧ knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧
      IsFBAPrimalOptimal net sp y v
  rw [mixedIntPoints_univ, isBinaryVec_iff_unitInterval_and_intPoints]
  exact ⟨fun ⟨⟨⟨hunit, hcount⟩, _⟩, hint, hopt⟩ ↦ ⟨⟨hunit, hint⟩, hcount, hopt⟩,
    fun ⟨⟨hunit, hint⟩, hcount, hopt⟩ ↦ ⟨⟨⟨hunit, hcount⟩, hopt.isFBAPrimalFeasible⟩, hint, hopt⟩⟩

/-- Exact optimistic-optimum equivalence for `optKnockBilevelProgram`: `(y, v)` is an optimistic
mixed-integer bilevel optimum of `optKnockBilevelProgram net sp` if and only if `(y, v)` is
`OptKnock`-optimal. -/
theorem isMixedIntOptimisticOptimum_optKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {y : KO → ℝ} {v : R → ℝ} :
    Optimization.Bilevel.IsMixedIntOptimisticOptimum (optKnockBilevelProgram net sp) (y, v) ↔
      IsOptKnockOptimal net sp y v := by
  rw [Optimization.Bilevel.isMixedIntOptimisticOptimum_iff, isOptKnockOptimal_iff,
    mem_mixedIntInducibleRegion_optKnockBilevelProgram_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h y' v' hy'
    have hle := h (y', v') (mem_mixedIntInducibleRegion_optKnockBilevelProgram_iff.mpr hy')
    change -optKnockObj net v ≤ -optKnockObj net v' at hle
    linarith
  · rintro h ⟨y', v'⟩ hy'
    have hle := h y' v' (mem_mixedIntInducibleRegion_optKnockBilevelProgram_iff.mp hy')
    change -optKnockObj net v ≤ -optKnockObj net v'
    linarith

/-- Non-vacuity witness instantiating the canonical `Optimization.Bilevel.MixedIntBilevelProgram`
bridge on `sampleNetwork` and `sampleStrainParams`. -/
theorem exists_isMixedIntOptimisticOptimum_sampleNetwork :
    ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ),
      0 < optKnockObj sampleNetwork v ∧
        Optimization.Bilevel.IsMixedIntOptimisticOptimum
          (optKnockBilevelProgram sampleNetwork sampleStrainParams) (y, v) ∧
        IsOptKnockOptimal sampleNetwork sampleStrainParams y v := by
  obtain ⟨y, v, _, hpos, _, _, hopt⟩ := exists_isOptKnockOptimal_sampleNetwork
  exact ⟨y, v, hpos, isMixedIntOptimisticOptimum_optKnockBilevelProgram_iff.mpr hopt, hopt⟩

end MixedIntBilevelBridge

end Papers.arxiv_2507_10128
