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
public import Papers.arxiv_2507_10128.SimulKnockReactor
public import Papers.arxiv_2507_10128.SimulKnockWitnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_10128.SequentialOptimality
import Papers.arxiv_2507_10128.SimulKnockReactorWitnesses

/-!
# Canonical Mixed-Integer Bilevel Bridges for `SimulKnock` and `SimulKnockReactor`

Bridges the antecedent `SimulKnock` and combined `SimulKnockReactor` formulations directly to the
canonical `Optimization.Bilevel.MixedIntBilevelProgram` carrier in
`PaperLib.Optimization.Bilevel.Classical`, together with constructive optimality/inducibility
witnesses and nonnegativity of `our` (from nonnegative oxygen uptake), `hourlyCost`, and
`specificCost` (from nonnegative `our`) under `IsSimulKnockReactorFeasible`.

## Main declarations

- **Aerobic/nonnegative-`our` nonnegativity**:
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.our_nonneg_of_oxygen_nonneg`,
  `Papers.arxiv_2507_10128.hourlyCost_nonneg_of_feasible`,
  `Papers.arxiv_2507_10128.specificCost_nonneg_of_feasible`.
- **`SimulKnock` canonical bilevel bridge**:
  `Papers.arxiv_2507_10128.simulKnockVarsOfPair`,
  `Papers.arxiv_2507_10128.pairOfSimulKnockVars`,
  `Papers.arxiv_2507_10128.simulKnockBilevelProgram`,
  `Papers.arxiv_2507_10128.mem_mixedIntReactionSet_simulKnockBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.mem_mixedIntInducibleRegion_simulKnockBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.isMixedIntOptimisticOptimum_simulKnockBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.exists_isMixedIntOptimisticOptimum_simulKnock_competingNetwork`.
- **`SimulKnockReactor` canonical bilevel bridge**:
  `Papers.arxiv_2507_10128.reactorVarsOfPair`,
  `Papers.arxiv_2507_10128.pairOfReactorVars`,
  `Papers.arxiv_2507_10128.simulKnockReactorBilevelProgram`,
  `Papers.arxiv_2507_10128.mem_mixedIntReactionSet_simulKnockReactorBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.isMixedIntOptimisticOptimum_simulKnockReactorBilevelProgram_iff`,
  `Papers.arxiv_2507_10128.exists_mem_mixedIntInducibleRegion_simulKnockReactor`,
  `Papers.arxiv_2507_10128.exists_isMixedIntOptimisticOptimum_simulKnockReactor`.

## Source correspondence

`main.tex`:
- Section 2.1, Eqs. (1)–(6): antecedent `SimulKnock` formulation.
- Section 2.2–2.3, Table 1 and Eqs. (7)–(35): combined `SimulKnockReactor` formulation.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_10128

/-! ### Nonnegativity of `our`, `hourlyCost`, and `specificCost` under aerobic/nonnegative `our` -/

section AerobicNonnegativity

/-- Under physical bioreactor parameters and nonnegative oxygen uptake flux
`0 ≤ vars.flux net.oxygenIdx`, any `SimulKnockReactor`-feasible operating point has nonnegative
oxygen uptake rate `vars.our`. -/
theorem IsSimulKnockReactorFeasible.our_nonneg_of_oxygen_nonneg {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} {vars : BioreactorVars R KO}
    (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hO2 : 0 ≤ vars.flux net.oxygenIdx) :
    0 ≤ vars.our := by
  rw [h.isAerationEquations.our_eq]
  exact div_nonneg (mul_nonneg (mul_nonneg hO2 hbp.molarMassO2_pos.le) h.cBio_nonneg)
    (by norm_num)

/-- Under physical bioreactor parameters and nonnegative `vars.our`, every
`SimulKnockReactor`-feasible operating point has nonnegative hourly production cost (extending
`IsSimulKnockReactorFeasible.hourlyCost_nonneg` to `vars.our = 0`). -/
theorem hourlyCost_nonneg_of_feasible {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {vars : BioreactorVars R KO} (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 ≤ vars.our) : 0 ≤ hourlyCost bp vars := by
  have hvCultPos := h.vCulture_pos hbp
  have hCool := h.isCoolingEquations
  have hSize := h.isReactorSizingEquations
  have hQMet : 0 ≤ vars.qMet := by
    rw [hCool.qMet_eq]
    exact mul_nonneg (mul_nonneg (by norm_num) hbp.delta_pos.le)
      (div_nonneg (mul_nonneg hOur hvCultPos.le) hbp.molarMassO2_pos.le)
  have hQAg : 0 ≤ vars.qAgitation := by rw [hCool.qAgitation_eq]; exact h.pAgitation_nonneg
  have hQTotal : 0 ≤ vars.qTotal := by rw [hCool.qTotal_eq]; exact add_nonneg hQAg hQMet
  have hmDot : 0 ≤ vars.mDotCooling := by
    have hDenPos : 0 < bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) :=
      mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos
    have hEq := hCool.qTotal_cooling_eq
    have hNum : 0 ≤ vars.mDotCooling * (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) := by
      linarith [show vars.mDotCooling * (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn)) =
        vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) by ring]
    exact nonneg_of_mul_nonneg_left hNum hDenPos
  have hHC : 0 ≤ vars.heightCulture := by
    rw [hSize.heightCulture_eq]; exact mul_nonneg hbp.aspectRatio_pos.le h.diameter_pos.le
  have hAreaPos : 0 < Real.pi / 4 * vars.diameter ^ 2 :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos h.diameter_pos)
  have hHG : 0 ≤ vars.heightGas := by
    have hEq := hSize.vGas_eq
    have hVG := h.vGas_nonneg
    exact nonneg_of_mul_nonneg_right (by linarith) hAreaPos
  have hpCool : 0 ≤ vars.pCooling := by
    rw [hCool.pCooling_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg hmDot hbp.gravity_pos.le) (add_nonneg hHC hHG))
      (mul_nonneg (by norm_num) hbp.etaPump_pos.le)
  have hpComp : 0 ≤ vars.pCompress := h.pCompress_nonneg hbp hOur
  exact Papers.arxiv_2507_10128.hourlyCost_nonneg hbp
    (h.isCapexEquations.costReactor_nonneg hbp.costReactorRef_pos.le hbp.vRRef_pos)
    (h.isCapexEquations.costCompress_nonneg hpComp) hmDot hpComp h.pAgitation_nonneg hpCool
    (h.vFlowOut_pos hbp).le h.cSFeed_nonneg h.cAcid_nonneg h.cBase_nonneg

/-- Under physical bioreactor parameters and nonnegative `vars.our`, every
`SimulKnockReactor`-feasible operating point has nonnegative specific production cost. -/
theorem specificCost_nonneg_of_feasible {M R KO : Type*} [Fintype R] [Fintype KO]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
    {vars : BioreactorVars R KO} (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 ≤ vars.our) : 0 ≤ specificCost bp vars := by
  rw [specificCost_apply]
  exact div_nonneg (mul_nonneg (hourlyCost_nonneg_of_feasible h hbp hOur) hbp.tAnnual_pos.le)
    hbp.annualProdCapacity_pos.le

end AerobicNonnegativity

/-! ### Shared FBA lower-level helper and binary coordinate characterization -/

section SharedHelpers

private def fbaLowerCon {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ) (v : R → ℝ)
    (q : (M ⊕ M) ⊕ (Unit ⊕ (R ⊕ R))) : ℝ :=
  match q with
  | .inl (.inl m) => (net.stoich *ᵥ v) m
  | .inl (.inr m) => -(net.stoich *ᵥ v) m
  | .inr (.inl ()) => sp.biomassFraction * net.vBioWT - v net.bioIdx
  | .inr (.inr (.inl j)) => lowerFluxBound net y j - v j
  | .inr (.inr (.inr j)) => v j - upperFluxBound net y j

private lemma forall_fbaLowerCon_le_zero_iff {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ) (v : R → ℝ) :
    (∀ q, fbaLowerCon net sp y v q ≤ 0) ↔ IsFBAPrimalFeasible net sp y v := by
  rw [isFBAPrimalFeasible_iff]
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

private lemma mem_mixedIntPoints_inl_iff {α β : Type*} (x : (α ⊕ β) → ℝ) :
    x ∈ mixedIntPoints (Sum.inl '' Set.univ) ↔ ∀ a : α, ∃ z : ℤ, (z : ℝ) = x (.inl a) := by
  rw [mem_mixedIntPoints_iff]
  exact ⟨fun h a ↦ h (.inl a) ⟨a, Set.mem_univ a, rfl⟩,
    fun h _ ⟨a, _, ha⟩ ↦ ha ▸ h a⟩

private lemma isBinaryVec_iff_unit_and_int {KO : Type*} (y : KO → ℝ) :
    Optimization.IsBinaryVec y ↔
      (∀ k, 0 ≤ y k ∧ y k ≤ 1) ∧ ∀ k, ∃ z : ℤ, (z : ℝ) = y k := by
  rw [Optimization.isBinaryVec_iff]
  constructor
  · intro hy
    refine ⟨fun k ↦ (hy k).mem_Icc, fun k ↦ ?_⟩
    rcases hy k with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  · rintro ⟨hunit, hint⟩ k
    obtain ⟨z, hz⟩ := hint k
    have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ (hunit k).1 : (0 : ℝ) ≤ z)
    have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ (hunit k).2 : (z : ℝ) ≤ 1)
    have hcases : z = 0 ∨ z = 1 := by omega
    rw [Optimization.isBinary_iff, ← hz]
    rcases hcases with rfl | rfl <;> simp

end SharedHelpers

/-! ### Canonical `MixedIntBilevelProgram` bridge for `SimulKnock` -/

section SimulKnockBridge

/-- Decode a canonical `MixedIntBilevelProgram` coordinate pair `(x, v)` over `(KO ⊕ Fin 3) → ℝ`
and `R → ℝ` into a `SimulKnockVars R KO` record. -/
@[expose] def simulKnockVarsOfPair {R KO : Type*} (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    SimulKnockVars R KO where
  knockouts := fun k ↦ x (.inl k)
  cSFeed := x (.inr 0)
  cP := x (.inr 1)
  cBio := x (.inr 2)
  flux := v

lemma simulKnockVarsOfPair_def {R KO : Type*} (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    simulKnockVarsOfPair x v =
      { knockouts := fun k ↦ x (.inl k), cSFeed := x (.inr 0), cP := x (.inr 1),
        cBio := x (.inr 2), flux := v } := rfl

@[simp, grind =] lemma simulKnockVarsOfPair_knockouts {R KO : Type*}
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockVarsOfPair x v).knockouts = fun k ↦ x (.inl k) := rfl

@[simp, grind =] lemma simulKnockVarsOfPair_cSFeed {R KO : Type*}
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockVarsOfPair x v).cSFeed = x (.inr 0) := rfl

@[simp, grind =] lemma simulKnockVarsOfPair_cP {R KO : Type*}
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockVarsOfPair x v).cP = x (.inr 1) := rfl

@[simp, grind =] lemma simulKnockVarsOfPair_cBio {R KO : Type*}
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockVarsOfPair x v).cBio = x (.inr 2) := rfl

@[simp, grind =] lemma simulKnockVarsOfPair_flux {R KO : Type*}
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockVarsOfPair x v).flux = v := rfl

/-- Encode a `SimulKnockVars R KO` record into a canonical `MixedIntBilevelProgram` coordinate
pair `((KO ⊕ Fin 3) → ℝ) × (R → ℝ)`. -/
@[expose] def pairOfSimulKnockVars {R KO : Type*} (vars : SimulKnockVars R KO) :
    ((KO ⊕ Fin 3) → ℝ) × (R → ℝ) :=
  (fun i ↦ match i with
    | .inl k => vars.knockouts k
    | .inr j => match j.1 with
      | 0 => vars.cSFeed
      | 1 => vars.cP
      | _ => vars.cBio,
   vars.flux)

lemma pairOfSimulKnockVars_def {R KO : Type*} (vars : SimulKnockVars R KO) :
    pairOfSimulKnockVars vars =
      (fun i ↦ match i with
        | .inl k => vars.knockouts k
        | .inr j => match j.1 with
          | 0 => vars.cSFeed
          | 1 => vars.cP
          | _ => vars.cBio,
       vars.flux) := rfl

@[simp, grind =] lemma pairOfSimulKnockVars_snd {R KO : Type*} (vars : SimulKnockVars R KO) :
    (pairOfSimulKnockVars vars).2 = vars.flux := rfl

@[simp] lemma pairOfSimulKnockVars_fst_inl {R KO : Type*} (vars : SimulKnockVars R KO)
    (k : KO) : (pairOfSimulKnockVars vars).1 (.inl k) = vars.knockouts k := rfl

@[simp] lemma pairOfSimulKnockVars_fst_inr_zero {R KO : Type*} (vars : SimulKnockVars R KO) :
    (pairOfSimulKnockVars vars).1 (.inr 0) = vars.cSFeed := rfl

@[simp] lemma pairOfSimulKnockVars_fst_inr_one {R KO : Type*} (vars : SimulKnockVars R KO) :
    (pairOfSimulKnockVars vars).1 (.inr 1) = vars.cP := rfl

@[simp] lemma pairOfSimulKnockVars_fst_inr_two {R KO : Type*} (vars : SimulKnockVars R KO) :
    (pairOfSimulKnockVars vars).1 (.inr 2) = vars.cBio := rfl

lemma simulKnockVarsOfPair_pairOfSimulKnockVars {R KO : Type*}
    (vars : SimulKnockVars R KO) :
    simulKnockVarsOfPair (pairOfSimulKnockVars vars).1 (pairOfSimulKnockVars vars).2 = vars := by
  ext <;> rfl

@[simp] lemma pairOfSimulKnockVars_simulKnockVarsOfPair {R KO : Type*}
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    pairOfSimulKnockVars (simulKnockVarsOfPair x v) = (x, v) := by
  refine Prod.ext (funext fun i ↦ ?_) rfl
  rcases i with k | j
  · rfl
  · fin_cases j <;> rfl

/-- Canonical `Optimization.Bilevel.MixedIntBilevelProgram` encoding the antecedent bilevel
`SimulKnock` problem: upper integer binary variables `y : KO → ℝ` (`upperInt := Sum.inl ''
Set.univ`, `0 ≤ y k ≤ 1`, `knockoutCount y ≤ sp.maxKnockouts`), upper continuous concentrations
`(cSFeed, cP, cBio) ≥ 0`, growth domain `0 ≤ v_bio ≤ sp.vBioOpt`, cleared-denominator Monod
substrate balance `(sp.vBioOpt - v_bio) * (v_bio * cSFeed - v_S * M_S * cBio) = K_S * v_bio ^ 2`,
product mass balance, and lower-level FBA primal maximization (`lowerInt := ∅`). -/
def simulKnockBilevelProgram {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) :
    Optimization.Bilevel.MixedIntBilevelProgram (KO ⊕ Fin 3) R ((KO ⊕ KO) ⊕ Fin 10)
      ((M ⊕ M) ⊕ (Unit ⊕ (R ⊕ R))) where
  base :=
    { upperObj := fun x v ↦ -spaceTimeYield net (simulKnockVarsOfPair x v)
      lowerObj := fun _ v ↦ -fbaPrimalObj net v
      upperCon := fun p x v ↦
        let y := fun k ↦ x (.inl k)
        let cSFeed := x (.inr 0)
        let cP := x (.inr 1)
        let cBio := x (.inr 2)
        let vBio := v net.bioIdx
        let monodRes :=
          (sp.vBioOpt - vBio) *
              (vBio * cSFeed - v net.substrateIdx * sp.molarMassSubstrate * cBio) -
            sp.monodConstant * vBio ^ 2
        let prodRes := v net.productIdx * sp.molarMassProduct * cBio - cP * vBio
        match p with
        | .inl (.inl k) => -y k
        | .inl (.inr k) => y k - 1
        | .inr j => match j.1 with
          | 0 => knockoutCount y - (sp.maxKnockouts : ℝ)
          | 1 => -cSFeed
          | 2 => -cP
          | 3 => -cBio
          | 4 => -vBio
          | 5 => vBio - sp.vBioOpt
          | 6 => monodRes
          | 7 => -monodRes
          | 8 => prodRes
          | _ => -prodRes
      lowerCon := fun q x v ↦ fbaLowerCon net sp (fun k ↦ x (.inl k)) v q }
  upperInt := Sum.inl '' Set.univ
  lowerInt := ∅

lemma simulKnockBilevelProgram_def {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) :
    simulKnockBilevelProgram net sp =
      { base :=
          { upperObj := fun x v ↦ -spaceTimeYield net (simulKnockVarsOfPair x v)
            lowerObj := fun _ v ↦ -fbaPrimalObj net v
            upperCon := fun p x v ↦
              let y := fun k ↦ x (.inl k)
              let cSFeed := x (.inr 0)
              let cP := x (.inr 1)
              let cBio := x (.inr 2)
              let vBio := v net.bioIdx
              let monodRes :=
                (sp.vBioOpt - vBio) *
                    (vBio * cSFeed - v net.substrateIdx * sp.molarMassSubstrate * cBio) -
                  sp.monodConstant * vBio ^ 2
              let prodRes := v net.productIdx * sp.molarMassProduct * cBio - cP * vBio
              match p with
              | .inl (.inl k) => -y k
              | .inl (.inr k) => y k - 1
              | .inr j => match j.1 with
                | 0 => knockoutCount y - (sp.maxKnockouts : ℝ)
                | 1 => -cSFeed
                | 2 => -cP
                | 3 => -cBio
                | 4 => -vBio
                | 5 => vBio - sp.vBioOpt
                | 6 => monodRes
                | 7 => -monodRes
                | 8 => prodRes
                | _ => -prodRes
            lowerCon := fun q x v ↦ match q with
              | .inl (.inl m) => (net.stoich *ᵥ v) m
              | .inl (.inr m) => -(net.stoich *ᵥ v) m
              | .inr (.inl ()) => sp.biomassFraction * net.vBioWT - v net.bioIdx
              | .inr (.inr (.inl j)) => lowerFluxBound net (fun k ↦ x (.inl k)) j - v j
              | .inr (.inr (.inr j)) => v j - upperFluxBound net (fun k ↦ x (.inl k)) j }
        upperInt := Sum.inl '' Set.univ
        lowerInt := ∅ } := by rfl

@[simp, grind =] lemma simulKnockBilevelProgram_upperObj {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockBilevelProgram net sp).base.upperObj x v =
      -spaceTimeYield net (simulKnockVarsOfPair x v) := by rfl

@[simp, grind =] lemma simulKnockBilevelProgram_lowerObj {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (simulKnockBilevelProgram net sp).base.lowerObj x v = -fbaPrimalObj net v := by rfl

@[simp, grind =] lemma simulKnockBilevelProgram_upperInt {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams) :
    (simulKnockBilevelProgram net sp).upperInt = Sum.inl '' Set.univ := by rfl

@[simp, grind =] lemma simulKnockBilevelProgram_lowerInt {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams) :
    (simulKnockBilevelProgram net sp).lowerInt = ∅ := by rfl

private lemma mem_lowerFeasibleSet_simulKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    v ∈ (simulKnockBilevelProgram net sp).base.lowerFeasibleSet x ↔
      IsFBAPrimalFeasible net sp (fun k ↦ x (.inl k)) v := by
  rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff]
  exact forall_fbaLowerCon_le_zero_iff net sp (fun k ↦ x (.inl k)) v

/-- Exact reaction-set equivalence for `simulKnockBilevelProgram`: `v` lies in the mixed-integer
lower reaction set at `x` if and only if `v` is lower-level FBA primal optimal at
`fun k ↦ x (.inl k)`. -/
theorem mem_mixedIntReactionSet_simulKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {x : (KO ⊕ Fin 3) → ℝ} {v : R → ℝ} :
    v ∈ Optimization.Bilevel.mixedIntReactionSet (simulKnockBilevelProgram net sp) x ↔
      IsFBAPrimalOptimal net sp (fun k ↦ x (.inl k)) v := by
  rw [Optimization.Bilevel.mem_mixedIntReactionSet_iff, isFBAPrimalOptimal_iff,
    mem_lowerFeasibleSet_simulKnockBilevelProgram_iff]
  have hbot : (simulKnockBilevelProgram net sp).lowerInt = ∅ := by rfl
  have hobj : ∀ v' : R → ℝ,
      (simulKnockBilevelProgram net sp).base.lowerObj x v ≤
        (simulKnockBilevelProgram net sp).base.lowerObj x v' ↔
      fbaPrimalObj net v' ≤ fbaPrimalObj net v := fun v' ↦ by
    change -fbaPrimalObj net v ≤ -fbaPrimalObj net v' ↔ fbaPrimalObj net v' ≤ fbaPrimalObj net v
    exact neg_le_neg_iff
  simp only [hbot, mixedIntPoints_empty, Set.mem_univ, true_and, forall_const, hobj,
    mem_lowerFeasibleSet_simulKnockBilevelProgram_iff]

private lemma upperCon_simulKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (x : (KO ⊕ Fin 3) → ℝ) (v : R → ℝ) :
    (∀ p, (simulKnockBilevelProgram net sp).base.upperCon p x v ≤ 0) ↔
      (∀ k, 0 ≤ x (.inl k) ∧ x (.inl k) ≤ 1) ∧
      knockoutCount (fun k ↦ x (.inl k)) ≤ (sp.maxKnockouts : ℝ) ∧
      0 ≤ x (.inr 0) ∧ 0 ≤ x (.inr 1) ∧ 0 ≤ x (.inr 2) ∧
      0 ≤ v net.bioIdx ∧ v net.bioIdx ≤ sp.vBioOpt ∧
      (sp.vBioOpt - v net.bioIdx) *
          (v net.bioIdx * x (.inr 0) -
            v net.substrateIdx * sp.molarMassSubstrate * x (.inr 2)) =
        sp.monodConstant * (v net.bioIdx) ^ 2 ∧
      v net.productIdx * sp.molarMassProduct * x (.inr 2) - x (.inr 1) * v net.bioIdx = 0 := by
  constructor
  · intro h
    refine ⟨fun k ↦ ⟨neg_nonpos.mp (h (.inl (.inl k))), sub_nonpos.mp (h (.inl (.inr k)))⟩,
      sub_nonpos.mp (h (.inr 0)), neg_nonpos.mp (h (.inr 1)), neg_nonpos.mp (h (.inr 2)),
      neg_nonpos.mp (h (.inr 3)), neg_nonpos.mp (h (.inr 4)), sub_nonpos.mp (h (.inr 5)),
      sub_eq_zero.mp (le_antisymm (h (.inr 6)) (neg_nonpos.mp (h (.inr 7)))),
      le_antisymm (h (.inr 8)) (neg_nonpos.mp (h (.inr 9)))⟩
  · rintro ⟨hy, hcnt, hcS, hcP, hcB, hbio0, hbioU, hMonod, hProd⟩ p
    rcases p with (k | k) | j
    · exact neg_nonpos.mpr (hy k).1
    · exact sub_nonpos.mpr (hy k).2
    · fin_cases j
      · exact sub_nonpos.mpr hcnt
      · exact neg_nonpos.mpr hcS
      · exact neg_nonpos.mpr hcP
      · exact neg_nonpos.mpr hcB
      · exact neg_nonpos.mpr hbio0
      · exact sub_nonpos.mpr hbioU
      · exact (sub_eq_zero.mpr hMonod).le
      · exact (neg_eq_zero.mpr (sub_eq_zero.mpr hMonod)).le
      · exact le_of_eq hProd
      · exact (neg_eq_zero.mpr hProd).le

/-- Exact inducible-region equivalence for `simulKnockBilevelProgram`: under `0 < sp.monodConstant`
and `0 < sp.vBioOpt`, `(x, v)` belongs to the mixed-integer inducible region if and only if
`simulKnockVarsOfPair x v` is `SimulKnock`-feasible (the closed bound `v_bio ≤ sp.vBioOpt` together
with the cleared-denominator Monod equation automatically forces `v_bio < sp.vBioOpt`). -/
theorem mem_mixedIntInducibleRegion_simulKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {x : (KO ⊕ Fin 3) → ℝ} {v : R → ℝ}
    (hks : 0 < sp.monodConstant) (hvOpt : 0 < sp.vBioOpt) :
    (x, v) ∈ Optimization.Bilevel.mixedIntInducibleRegion (simulKnockBilevelProgram net sp) ↔
      IsSimulKnockFeasible net sp (simulKnockVarsOfPair x v) := by
  rw [Optimization.Bilevel.mem_mixedIntInducibleRegion_iff,
    Optimization.Bilevel.BilevelProgram.mem_constraintSet_iff,
    ← Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff,
    mem_lowerFeasibleSet_simulKnockBilevelProgram_iff,
    mem_mixedIntReactionSet_simulKnockBilevelProgram_iff,
    upperCon_simulKnockBilevelProgram_iff, simulKnockBilevelProgram_upperInt,
    mem_mixedIntPoints_inl_iff, isSimulKnockFeasible_iff]
  constructor
  · rintro ⟨⟨⟨hyUnit, hcnt, hcS, hcP, hcB, hbio0, hbioLe, hMonod, hProd⟩, _⟩, hyInt, hFBA⟩
    have hyBin : Optimization.IsBinaryVec (fun k ↦ x (.inl k)) :=
      (isBinaryVec_iff_unit_and_int _).mpr ⟨hyUnit, hyInt⟩
    have hbioLt : v net.bioIdx < sp.vBioOpt := by
      refine lt_of_le_of_ne hbioLe fun heq ↦ ?_
      have hLHS : (sp.vBioOpt - v net.bioIdx) *
          (v net.bioIdx * x (.inr 0) -
            v net.substrateIdx * sp.molarMassSubstrate * x (.inr 2)) = 0 := by
        rw [heq, sub_self, zero_mul]
      have hRHS : 0 < sp.monodConstant * (v net.bioIdx) ^ 2 := by
        rw [heq]
        exact mul_pos hks (sq_pos_of_pos hvOpt)
      linarith only [hMonod, hLHS, hRHS]
    have hBalS := (monod_mass_balance_quad_reform_iff hbioLt).mpr hMonod
    exact ⟨hyBin, hcnt, hcS, hcP, hcB, hbio0, hbioLt, hBalS, hProd, hFBA⟩
  · rintro ⟨hyBin, hcnt, hcS, hcP, hcB, hbio0, hbioLt, hBalS, hProd, hFBA⟩
    obtain ⟨hyUnit, hyInt⟩ := (isBinaryVec_iff_unit_and_int _).mp hyBin
    have hMonod := (monod_mass_balance_quad_reform_iff hbioLt).mp hBalS
    exact ⟨⟨⟨hyUnit, hcnt, hcS, hcP, hcB, hbio0, hbioLt.le, hMonod, hProd⟩,
      hFBA.isFBAPrimalFeasible⟩, hyInt, hFBA⟩

/-- Exact optimistic-optimum equivalence for `simulKnockBilevelProgram` under `0 < sp.monodConstant`
and `0 < sp.vBioOpt`. -/
theorem isMixedIntOptimisticOptimum_simulKnockBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {x : (KO ⊕ Fin 3) → ℝ} {v : R → ℝ}
    (hks : 0 < sp.monodConstant) (hvOpt : 0 < sp.vBioOpt) :
    Optimization.Bilevel.IsMixedIntOptimisticOptimum (simulKnockBilevelProgram net sp) (x, v) ↔
      IsSimulKnockOptimal net sp (simulKnockVarsOfPair x v) := by
  rw [Optimization.Bilevel.isMixedIntOptimisticOptimum_iff, isSimulKnockOptimal_iff,
    mem_mixedIntInducibleRegion_simulKnockBilevelProgram_iff hks hvOpt]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h vars' hvars'
    have hmem : pairOfSimulKnockVars vars' ∈
        Optimization.Bilevel.mixedIntInducibleRegion (simulKnockBilevelProgram net sp) := by
      rw [mem_mixedIntInducibleRegion_simulKnockBilevelProgram_iff hks hvOpt,
        simulKnockVarsOfPair_pairOfSimulKnockVars]
      exact hvars'
    have hle := h (pairOfSimulKnockVars vars') hmem
    simp only [simulKnockBilevelProgram_upperObj, simulKnockVarsOfPair_pairOfSimulKnockVars] at hle
    linarith only [hle]
  · rintro h ⟨x', v'⟩ hmem
    have hfeas' := (mem_mixedIntInducibleRegion_simulKnockBilevelProgram_iff hks hvOpt).mp hmem
    have hle := h (simulKnockVarsOfPair x' v') hfeas'
    simp only [simulKnockBilevelProgram_upperObj]
    linarith only [hle]

/-- Non-vacuity witness instantiating the canonical `Optimization.Bilevel.MixedIntBilevelProgram`
bridge for `SimulKnock` on `competingNetwork` and `sampleStrainParams`. -/
theorem exists_isMixedIntOptimisticOptimum_simulKnock_competingNetwork :
    ∃ (x : (Fin 2 ⊕ Fin 3) → ℝ) (v : Fin 3 → ℝ),
      0 < (simulKnockVarsOfPair x v).cBio ∧
      0 < (simulKnockVarsOfPair x v).cSFeed ∧
      0 < v competingNetwork.bioIdx ∧
      Optimization.Bilevel.IsMixedIntOptimisticOptimum
        (simulKnockBilevelProgram competingNetwork sampleStrainParams) (x, v) ∧
      IsSimulKnockOptimal competingNetwork sampleStrainParams (simulKnockVarsOfPair x v) := by
  obtain ⟨vars, _, hcBio, hcSFeed, hbio, _, hOpt⟩ := exists_isSimulKnockOptimal_competingNetwork
  have hsp := isPhysicalStrainParams_sample
  refine ⟨(pairOfSimulKnockVars vars).1, (pairOfSimulKnockVars vars).2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [simulKnockVarsOfPair_cBio, pairOfSimulKnockVars_fst_inr_two] using hcBio
  · simpa only [simulKnockVarsOfPair_cSFeed, pairOfSimulKnockVars_fst_inr_zero] using hcSFeed
  · simpa only [pairOfSimulKnockVars_snd] using hbio
  · exact (isMixedIntOptimisticOptimum_simulKnockBilevelProgram_iff
      hsp.monodConstant_pos hsp.vBioOpt_pos).mpr
      (by rwa [simulKnockVarsOfPair_pairOfSimulKnockVars])
  · rwa [simulKnockVarsOfPair_pairOfSimulKnockVars]

end SimulKnockBridge

/-! ### Canonical `MixedIntBilevelProgram` bridge for `SimulKnockReactor` -/

section SimulKnockReactorBridge

/-- Decode a canonical `MixedIntBilevelProgram` coordinate pair `(x, v)` over
`((KO ⊕ Unit) ⊕ Fin 33) → ℝ` and `R → ℝ` into a `BioreactorVars R KO` record, recovering
`numReactors := Int.toNat ⌊x (.inl (.inr ()))⌋`. -/
@[expose] noncomputable def reactorVarsOfPair {R KO : Type*}
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) : BioreactorVars R KO where
  knockouts := fun k ↦ x (.inl (.inl k))
  cSFeed := x (.inr 0)
  cP := x (.inr 1)
  cBio := x (.inr 2)
  flux := v
  cAcid := x (.inr 3)
  cBase := x (.inr 4)
  cHPlus := x (.inr 5)
  pH := x (.inr 6)
  gamma := x (.inr 7)
  vBioMax := x (.inr 8)
  vFlowOut := x (.inr 9)
  vCulture := x (.inr 10)
  vGas := x (.inr 11)
  vReactor := x (.inr 12)
  diameter := x (.inr 13)
  heightCulture := x (.inr 14)
  heightGas := x (.inr 15)
  numReactors := Int.toNat ⌊x (.inl (.inr ()))⌋
  our := x (.inr 16)
  otr := x (.inr 17)
  vFlowO2 := x (.inr 18)
  vFlowAir := x (.inr 19)
  kLa := x (.inr 20)
  superficialVel := x (.inr 21)
  crossArea := x (.inr 22)
  epsGas := x (.inr 23)
  pAgitation := x (.inr 24)
  pCompress := x (.inr 25)
  qTotal := x (.inr 26)
  qAgitation := x (.inr 27)
  qMet := x (.inr 28)
  mDotCooling := x (.inr 29)
  pCooling := x (.inr 30)
  costReactor := x (.inr 31)
  costCompress := x (.inr 32)

lemma reactorVarsOfPair_def {R KO : Type*} (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    reactorVarsOfPair x v =
      { knockouts := fun k ↦ x (.inl (.inl k)), cSFeed := x (.inr 0), cP := x (.inr 1),
        cBio := x (.inr 2), flux := v, cAcid := x (.inr 3), cBase := x (.inr 4),
        cHPlus := x (.inr 5), pH := x (.inr 6), gamma := x (.inr 7), vBioMax := x (.inr 8),
        vFlowOut := x (.inr 9), vCulture := x (.inr 10), vGas := x (.inr 11),
        vReactor := x (.inr 12), diameter := x (.inr 13), heightCulture := x (.inr 14),
        heightGas := x (.inr 15), numReactors := Int.toNat ⌊x (.inl (.inr ()))⌋,
        our := x (.inr 16), otr := x (.inr 17), vFlowO2 := x (.inr 18), vFlowAir := x (.inr 19),
        kLa := x (.inr 20), superficialVel := x (.inr 21), crossArea := x (.inr 22),
        epsGas := x (.inr 23), pAgitation := x (.inr 24), pCompress := x (.inr 25),
        qTotal := x (.inr 26), qAgitation := x (.inr 27), qMet := x (.inr 28),
        mDotCooling := x (.inr 29), pCooling := x (.inr 30), costReactor := x (.inr 31),
        costCompress := x (.inr 32) } := rfl

@[simp, grind =] lemma reactorVarsOfPair_knockouts {R KO : Type*}
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (reactorVarsOfPair x v).knockouts = fun k ↦ x (.inl (.inl k)) := rfl

@[simp, grind =] lemma reactorVarsOfPair_flux {R KO : Type*}
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (reactorVarsOfPair x v).flux = v := rfl

@[simp, grind =] lemma reactorVarsOfPair_numReactors {R KO : Type*}
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (reactorVarsOfPair x v).numReactors = Int.toNat ⌊x (.inl (.inr ()))⌋ := rfl

/-- Encode a `BioreactorVars R KO` record into a canonical `MixedIntBilevelProgram` coordinate
pair `(((KO ⊕ Unit) ⊕ Fin 33) → ℝ) × (R → ℝ)`. -/
@[expose] def pairOfReactorVars {R KO : Type*} (vars : BioreactorVars R KO) :
    (((KO ⊕ Unit) ⊕ Fin 33) → ℝ) × (R → ℝ) :=
  (fun i ↦ match i with
    | .inl (.inl k) => vars.knockouts k
    | .inl (.inr ()) => (vars.numReactors : ℝ)
    | .inr j => match j.1 with
      | 0 => vars.cSFeed
      | 1 => vars.cP
      | 2 => vars.cBio
      | 3 => vars.cAcid
      | 4 => vars.cBase
      | 5 => vars.cHPlus
      | 6 => vars.pH
      | 7 => vars.gamma
      | 8 => vars.vBioMax
      | 9 => vars.vFlowOut
      | 10 => vars.vCulture
      | 11 => vars.vGas
      | 12 => vars.vReactor
      | 13 => vars.diameter
      | 14 => vars.heightCulture
      | 15 => vars.heightGas
      | 16 => vars.our
      | 17 => vars.otr
      | 18 => vars.vFlowO2
      | 19 => vars.vFlowAir
      | 20 => vars.kLa
      | 21 => vars.superficialVel
      | 22 => vars.crossArea
      | 23 => vars.epsGas
      | 24 => vars.pAgitation
      | 25 => vars.pCompress
      | 26 => vars.qTotal
      | 27 => vars.qAgitation
      | 28 => vars.qMet
      | 29 => vars.mDotCooling
      | 30 => vars.pCooling
      | 31 => vars.costReactor
      | _ => vars.costCompress,
   vars.flux)

lemma pairOfReactorVars_def {R KO : Type*} (vars : BioreactorVars R KO) :
    pairOfReactorVars vars =
      (fun i ↦ match i with
        | .inl (.inl k) => vars.knockouts k
        | .inl (.inr ()) => (vars.numReactors : ℝ)
        | .inr j => match j.1 with
          | 0 => vars.cSFeed
          | 1 => vars.cP
          | 2 => vars.cBio
          | 3 => vars.cAcid
          | 4 => vars.cBase
          | 5 => vars.cHPlus
          | 6 => vars.pH
          | 7 => vars.gamma
          | 8 => vars.vBioMax
          | 9 => vars.vFlowOut
          | 10 => vars.vCulture
          | 11 => vars.vGas
          | 12 => vars.vReactor
          | 13 => vars.diameter
          | 14 => vars.heightCulture
          | 15 => vars.heightGas
          | 16 => vars.our
          | 17 => vars.otr
          | 18 => vars.vFlowO2
          | 19 => vars.vFlowAir
          | 20 => vars.kLa
          | 21 => vars.superficialVel
          | 22 => vars.crossArea
          | 23 => vars.epsGas
          | 24 => vars.pAgitation
          | 25 => vars.pCompress
          | 26 => vars.qTotal
          | 27 => vars.qAgitation
          | 28 => vars.qMet
          | 29 => vars.mDotCooling
          | 30 => vars.pCooling
          | 31 => vars.costReactor
          | _ => vars.costCompress,
       vars.flux) := rfl

@[simp, grind =] lemma pairOfReactorVars_snd {R KO : Type*} (vars : BioreactorVars R KO) :
    (pairOfReactorVars vars).2 = vars.flux := rfl

@[simp] lemma pairOfReactorVars_fst_inl_inl {R KO : Type*} (vars : BioreactorVars R KO)
    (k : KO) : (pairOfReactorVars vars).1 (.inl (.inl k)) = vars.knockouts k := rfl

@[simp] lemma pairOfReactorVars_fst_inl_inr {R KO : Type*} (vars : BioreactorVars R KO) :
    (pairOfReactorVars vars).1 (.inl (.inr ())) = (vars.numReactors : ℝ) := rfl

lemma reactorVarsOfPair_pairOfReactorVars {R KO : Type*} (vars : BioreactorVars R KO) :
    reactorVarsOfPair (pairOfReactorVars vars).1 (pairOfReactorVars vars).2 = vars := by
  ext <;> first | rfl | exact (by simp [Int.floor_natCast, Int.toNat_natCast])

lemma pairOfReactorVars_reactorVarsOfPair_of_eq {R KO : Type*}
    {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ}
    (hnR : ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ()))) :
    pairOfReactorVars (reactorVarsOfPair x v) = (x, v) := by
  refine Prod.ext (funext fun i ↦ ?_) rfl
  rcases i with (k | ⟨⟩) | j
  · rfl
  · exact hnR
  · fin_cases j <;> rfl

private noncomputable def reactorIneq {M R KO : Type*} [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (bp : BioreactorParams)
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) (i : Fin 17) : ℝ :=
  match i.1 with
  | 0 => knockoutCount (fun k ↦ x (.inl (.inl k))) - (sp.maxKnockouts : ℝ)
  | 1 => -x (.inr 0)
  | 2 => -x (.inr 1)
  | 3 => -x (.inr 2)
  | 4 => -x (.inr 3)
  | 5 => -x (.inr 4)
  | 6 => -v net.bioIdx
  | 7 => v net.bioIdx - x (.inr 8)
  | 8 => -x (.inr 24)
  | 9 => -x (.inr 13)
  | 10 => -x (.inr 11)
  | 11 => x (.inr 23) - 1
  | 12 => 1 - x (.inl (.inr ()))
  | 13 => x (.inl (.inr ())) - (bp.nRUpper : ℝ)
  | 14 => x (.inr 12) - bp.vRUpper
  | 15 => bp.pHLower - x (.inr 6)
  | _ => x (.inr 6) - bp.pHUpper

private noncomputable def reactorEqRes {M R KO : Type*}
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (bp : BioreactorParams)
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) (i : Fin 30) : ℝ :=
  match i.1 with
  | 0 =>
    (x (.inr 8) - v net.bioIdx) *
        (v net.bioIdx * x (.inr 0) - v net.substrateIdx * sp.molarMassSubstrate * x (.inr 2)) -
      sp.monodConstant * (v net.bioIdx) ^ 2
  | 1 => v net.productIdx * sp.molarMassProduct * x (.inr 2) - x (.inr 1) * v net.bioIdx
  | 2 =>
    x (.inr 31) - bp.costReactorRef * (max (x (.inr 12)) bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ)
  | 3 => x (.inr 32) - 5840 * (x (.inr 25)) ^ (41 / 50 : ℝ)
  | 4 => x (.inr 12) - bp.beta * (x (.inr 10) + x (.inr 11))
  | 5 => x (.inr 10) * x (.inl (.inr ())) * v net.bioIdx - x (.inr 9)
  | 6 => x (.inr 9) * (bp.tAnnual * x (.inr 1)) - bp.annualProdCapacity
  | 7 => x (.inr 10) - Real.pi / 4 * (x (.inr 13)) ^ 2 * x (.inr 14)
  | 8 => x (.inr 14) - bp.aspectRatio * x (.inr 13)
  | 9 => x (.inr 11) - Real.pi / 4 * (x (.inr 13)) ^ 2 * x (.inr 15)
  | 10 => x (.inr 5) - (10 : ℝ) ^ (-x (.inr 6))
  | 11 =>
    x (.inr 5) -
      coherentCHPlusBalance net (v net.bioIdx) (x (.inr 2)) (x (.inr 3)) (x (.inr 4)) v
  | 12 => x (.inr 8) - sp.vBioOpt * x (.inr 7)
  | 13 => x (.inr 7) - cpmFactor bp.pHMin bp.pHMax bp.pHOpt (x (.inr 6))
  | 14 => x (.inr 17) - x (.inr 16)
  | 15 => x (.inr 16) - v net.oxygenIdx * bp.molarMassO2 * x (.inr 2) / 1000
  | 16 => x (.inr 18) - x (.inr 16) * x (.inr 10) / bp.rhoO2
  | 17 => x (.inr 19) - x (.inr 18) / (21 / 100 : ℝ)
  | 18 => x (.inr 17) - 3600 * x (.inr 20) * (1 - bp.phi) * bp.cO2Equil
  | 19 =>
    x (.inr 20) -
      (1 / 500 : ℝ) * (1000 * x (.inr 24) / x (.inr 10)) ^ (7 / 10 : ℝ) *
        (x (.inr 21)) ^ (1 / 5 : ℝ)
  | 20 => x (.inr 21) - x (.inr 19) / (3600 * x (.inr 22))
  | 21 => x (.inr 22) - Real.pi / 4 * (x (.inr 13)) ^ 2
  | 22 =>
    x (.inr 23) -
      (28 / 25 : ℝ) * (1000 * x (.inr 24) / (x (.inr 10) * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
        (x (.inr 21)) ^ (3 / 5 : ℝ)
  | 23 => x (.inr 23) * (x (.inr 11) + x (.inr 10)) - x (.inr 11)
  | 24 => x (.inr 25) - compressorPowerFromVolFlow bp (x (.inr 19))
  | 25 => x (.inr 26) - (x (.inr 27) + x (.inr 28))
  | 26 => x (.inr 27) - x (.inr 24)
  | 27 => x (.inr 28) - 1000 * bp.delta * (x (.inr 16) * x (.inr 10) / bp.molarMassO2)
  | 28 =>
    x (.inr 26) - x (.inr 29) * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000
  | _ =>
    x (.inr 30) -
      x (.inr 29) * bp.gravity * (x (.inr 14) + x (.inr 15)) / (3600000 * bp.etaPump)

private noncomputable def reactorFinCon {M R KO : Type*} [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (bp : BioreactorParams)
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) (j : Fin 77) : ℝ :=
  if hj1 : j.1 < 17 then reactorIneq net sp bp x v ⟨j.1, hj1⟩
  else if hj2 : j.1 < 47 then reactorEqRes net sp bp x v ⟨j.1 - 17, by omega⟩
  else -reactorEqRes net sp bp x v ⟨j.1 - 47, by omega⟩

private lemma forall_reactorFinCon_le_zero_iff {M R KO : Type*} [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (bp : BioreactorParams)
    (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (∀ j : Fin 77, reactorFinCon net sp bp x v j ≤ 0) ↔
      (∀ i : Fin 17, reactorIneq net sp bp x v i ≤ 0) ∧
      (∀ i : Fin 30, reactorEqRes net sp bp x v i = 0) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := h ⟨i.1, by omega⟩
      dsimp only [reactorFinCon] at hi
      split_ifs at hi
      · exact hi
      · omega
      · omega
    · have h1 := h ⟨17 + i.1, by omega⟩
      have h2 := h ⟨47 + i.1, by omega⟩
      dsimp only [reactorFinCon] at h1 h2
      split_ifs at h1 <;> try omega
      split_ifs at h2 <;> try omega
      have hidx1 : (⟨17 + i.1 - 17, by omega⟩ : Fin 30) = i := by
        ext; dsimp; omega
      have hidx2 : (⟨47 + i.1 - 47, by omega⟩ : Fin 30) = i := by
        ext; dsimp; omega
      rw [hidx1] at h1
      rw [hidx2] at h2
      linarith only [h1, h2]
  · rintro ⟨hIneq, hEq⟩ j
    dsimp only [reactorFinCon]
    split_ifs
    · exact hIneq _
    · exact le_of_eq (hEq _)
    · rw [hEq _, neg_zero]

/-- Canonical `Optimization.Bilevel.MixedIntBilevelProgram` encoding the combined bilevel
`SimulKnockReactor` formulation: upper integer coordinates `y : KO → ℝ` (`0 ≤ y k ≤ 1`,
`knockoutCount y ≤ sp.maxKnockouts`) and parallel reactor count `n_R ∈ [1, n_R^{upper}] ∩ ℤ`
(`upperInt := Sum.inl '' Set.univ`), all 33 continuous bioreactor and strain process variables in
`Fin 33` with closed domain inequalities and cleared-denominator sizing, gas-holdup, pH, and
Monod equations whose strict positivity (`0 < cP`, `0 < v_bio`, `0 < D`, `v_bio < v_bio^{max}`,
`epsGas < 1`, `0 < c_{H^+}`) follows automatically under `IsPhysicalStrainParams sp` and
`IsPhysicalBioreactorParams bp`, minimizing `hourlyCost` over lower-level FBA primal maximization
(`lowerInt := ∅`). -/
noncomputable def simulKnockReactorBilevelProgram {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (bp : BioreactorParams) :
    Optimization.Bilevel.MixedIntBilevelProgram ((KO ⊕ Unit) ⊕ Fin 33) R ((KO ⊕ KO) ⊕ Fin 77)
      ((M ⊕ M) ⊕ (Unit ⊕ (R ⊕ R))) where
  base :=
    { upperObj := fun x _ ↦
        x (.inl (.inr ())) *
            ((x (.inr 31) + x (.inr 32)) / (bp.tAnnual * bp.tAmortization) +
              (x (.inr 29) / bp.rhoCooling) * bp.costCooling +
              bp.costPower * (x (.inr 25) + x (.inr 24) + x (.inr 30))) +
          x (.inr 9) *
            (bp.costS * x (.inr 0) +
              bp.costAcid * bp.molarMassAcid * x (.inr 3) +
              bp.costBase * bp.molarMassBase * x (.inr 4))
      lowerObj := fun _ v ↦ -fbaPrimalObj net v
      upperCon := fun p x v ↦
        match p with
        | .inl (.inl k) => -x (.inl (.inl k))
        | .inl (.inr k) => x (.inl (.inl k)) - 1
        | .inr j => reactorFinCon net sp bp x v j
      lowerCon := fun q x v ↦ fbaLowerCon net sp (fun k ↦ x (.inl (.inl k))) v q }
  upperInt := Sum.inl '' Set.univ
  lowerInt := ∅

@[simp, grind =] lemma simulKnockReactorBilevelProgram_upperObj {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (simulKnockReactorBilevelProgram net sp bp).base.upperObj x v =
      x (.inl (.inr ())) *
          ((x (.inr 31) + x (.inr 32)) / (bp.tAnnual * bp.tAmortization) +
            (x (.inr 29) / bp.rhoCooling) * bp.costCooling +
            bp.costPower * (x (.inr 25) + x (.inr 24) + x (.inr 30))) +
        x (.inr 9) *
          (bp.costS * x (.inr 0) +
            bp.costAcid * bp.molarMassAcid * x (.inr 3) +
            bp.costBase * bp.molarMassBase * x (.inr 4)) := by rfl

@[simp, grind =] lemma simulKnockReactorBilevelProgram_lowerObj {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (simulKnockReactorBilevelProgram net sp bp).base.lowerObj x v = -fbaPrimalObj net v := by rfl

@[simp, grind =] lemma simulKnockReactorBilevelProgram_upperInt {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) :
    (simulKnockReactorBilevelProgram net sp bp).upperInt = Sum.inl '' Set.univ := by rfl

@[simp, grind =] lemma simulKnockReactorBilevelProgram_lowerInt {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) :
    (simulKnockReactorBilevelProgram net sp bp).lowerInt = ∅ := by rfl

lemma upperObj_simulKnockReactorBilevelProgram_eq_hourlyCost {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ}
    (hnR : ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ()))) :
    (simulKnockReactorBilevelProgram net sp bp).base.upperObj x v =
      hourlyCost bp (reactorVarsOfPair x v) := by
  rw [simulKnockReactorBilevelProgram_upperObj, hourlyCost_apply, ← hnR]
  rfl

private lemma mem_lowerFeasibleSet_simulKnockReactorBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    v ∈ (simulKnockReactorBilevelProgram net sp bp).base.lowerFeasibleSet x ↔
      IsFBAPrimalFeasible net sp (fun k ↦ x (.inl (.inl k))) v := by
  rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff]
  exact forall_fbaLowerCon_le_zero_iff net sp (fun k ↦ x (.inl (.inl k))) v

/-- Exact reaction-set equivalence for `simulKnockReactorBilevelProgram`: `v` lies in the
mixed-integer lower reaction set at `x` if and only if `v` is lower-level FBA primal optimal at
`fun k ↦ x (.inl (.inl k))`. -/
theorem mem_mixedIntReactionSet_simulKnockReactorBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ} :
    v ∈ Optimization.Bilevel.mixedIntReactionSet
        (simulKnockReactorBilevelProgram net sp bp) x ↔
      IsFBAPrimalOptimal net sp (fun k ↦ x (.inl (.inl k))) v := by
  rw [Optimization.Bilevel.mem_mixedIntReactionSet_iff, isFBAPrimalOptimal_iff,
    mem_lowerFeasibleSet_simulKnockReactorBilevelProgram_iff]
  have hbot : (simulKnockReactorBilevelProgram net sp bp).lowerInt = ∅ := by rfl
  have hobj : ∀ v' : R → ℝ,
      (simulKnockReactorBilevelProgram net sp bp).base.lowerObj x v ≤
        (simulKnockReactorBilevelProgram net sp bp).base.lowerObj x v' ↔
      fbaPrimalObj net v' ≤ fbaPrimalObj net v := fun v' ↦ by
    change -fbaPrimalObj net v ≤ -fbaPrimalObj net v' ↔ fbaPrimalObj net v' ≤ fbaPrimalObj net v
    exact neg_le_neg_iff
  simp only [hbot, mixedIntPoints_empty, Set.mem_univ, true_and, forall_const, hobj,
    mem_lowerFeasibleSet_simulKnockReactorBilevelProgram_iff]

private lemma upperCon_simulKnockReactorBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ) (v : R → ℝ) :
    (∀ p, (simulKnockReactorBilevelProgram net sp bp).base.upperCon p x v ≤ 0) ↔
      (∀ k, 0 ≤ x (.inl (.inl k)) ∧ x (.inl (.inl k)) ≤ 1) ∧
      (∀ i : Fin 17, reactorIneq net sp bp x v i ≤ 0) ∧
      (∀ i : Fin 30, reactorEqRes net sp bp x v i = 0) := by
  constructor
  · intro h
    have hlo : ∀ k, -x (.inl (.inl k)) ≤ 0 := fun k ↦ h (.inl (.inl k))
    have hhi : ∀ k, x (.inl (.inl k)) - 1 ≤ 0 := fun k ↦ h (.inl (.inr k))
    refine ⟨fun k ↦ ⟨by linarith only [hlo k], by linarith only [hhi k]⟩, ?_⟩
    exact (forall_reactorFinCon_le_zero_iff net sp bp x v).mp fun j ↦ h (.inr j)
  · rintro ⟨hy, hIneq, hEq⟩ p
    rcases p with (k | k) | j
    · change -x (.inl (.inl k)) ≤ 0; linarith only [(hy k).1]
    · change x (.inl (.inl k)) - 1 ≤ 0; linarith only [(hy k).2]
    · exact (forall_reactorFinCon_le_zero_iff net sp bp x v).mpr ⟨hIneq, hEq⟩ j

private lemma numReactors_cast_eq_of_int_and_one_le {xNR : ℝ}
    (hz : ∃ z : ℤ, (z : ℝ) = xNR) (h1 : 1 ≤ xNR) :
    ((Int.toNat ⌊xNR⌋ : ℕ) : ℝ) = xNR := by
  obtain ⟨z, rfl⟩ := hz
  have hz0 : 0 ≤ z := by exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by linarith only [h1])
  rw [Int.floor_intCast]
  exact_mod_cast Int.toNat_of_nonneg hz0

private lemma isSimulKnockReactorFeasible_of_reactorCon {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ}
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hyBin : Optimization.IsBinaryVec (fun k ↦ x (.inl (.inl k))))
    (hnR : ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ())))
    (hIneq : ∀ i : Fin 17, reactorIneq net sp bp x v i ≤ 0)
    (hEq : ∀ i : Fin 30, reactorEqRes net sp bp x v i = 0)
    (hFBA : IsFBAPrimalOptimal net sp (fun k ↦ x (.inl (.inl k))) v) :
    IsSimulKnockReactorFeasible net sp bp (reactorVarsOfPair x v) := by
  have hi0 : knockoutCount (fun k ↦ x (.inl (.inl k))) - (sp.maxKnockouts : ℝ) ≤ 0 := hIneq 0
  have hi2 : -x (.inr 1) ≤ 0 := hIneq 2
  have hi6 : -v net.bioIdx ≤ 0 := hIneq 6
  have hi7 : v net.bioIdx - x (.inr 8) ≤ 0 := hIneq 7
  have hi9 : -x (.inr 13) ≤ 0 := hIneq 9
  have hi10 : -x (.inr 11) ≤ 0 := hIneq 10
  have hi11 : x (.inr 23) - 1 ≤ 0 := hIneq 11
  have hi12 : 1 - x (.inl (.inr ())) ≤ 0 := hIneq 12
  have hi13 : x (.inl (.inr ())) - (bp.nRUpper : ℝ) ≤ 0 := hIneq 13
  have he0 :
      (x (.inr 8) - v net.bioIdx) *
          (v net.bioIdx * x (.inr 0) - v net.substrateIdx * sp.molarMassSubstrate * x (.inr 2)) -
        sp.monodConstant * (v net.bioIdx) ^ 2 = 0 := hEq 0
  have he5 : x (.inr 10) * x (.inl (.inr ())) * v net.bioIdx - x (.inr 9) = 0 := hEq 5
  have he6 : x (.inr 9) * (bp.tAnnual * x (.inr 1)) - bp.annualProdCapacity = 0 := hEq 6
  have he7 : x (.inr 10) - Real.pi / 4 * (x (.inr 13)) ^ 2 * x (.inr 14) = 0 := hEq 7
  have he23 : x (.inr 23) * (x (.inr 11) + x (.inr 10)) - x (.inr 11) = 0 := hEq 23
  have hcPPos : 0 < x (.inr 1) := by
    refine lt_of_le_of_ne (by linarith only [hi2]) fun h0 ↦ ?_
    rw [← h0, mul_zero, mul_zero, zero_sub] at he6
    linarith only [he6, hbp.annualProdCapacity_pos]
  have hvFlowPos : 0 < x (.inr 9) := by
    have hDenPos : 0 < bp.tAnnual * x (.inr 1) := mul_pos hbp.tAnnual_pos hcPPos
    have hEqFlow : x (.inr 9) = bp.annualProdCapacity / (bp.tAnnual * x (.inr 1)) :=
      (eq_div_iff hDenPos.ne').mpr (by linarith only [he6])
    rw [hEqFlow]
    exact div_pos hbp.annualProdCapacity_pos hDenPos
  have hvBioPos : 0 < v net.bioIdx := by
    refine lt_of_le_of_ne (by linarith only [hi6]) fun h0 ↦ ?_
    rw [← h0, mul_zero, zero_sub] at he5
    linarith only [he5, hvFlowPos]
  have hvCultPos : 0 < x (.inr 10) := by
    have hnRPos : 0 < x (.inl (.inr ())) := by linarith only [hi12]
    have hEqCult : x (.inr 10) = x (.inr 9) / (x (.inl (.inr ())) * v net.bioIdx) :=
      (eq_div_iff (mul_pos hnRPos hvBioPos).ne').mpr (by linarith only [he5])
    rw [hEqCult]
    exact div_pos hvFlowPos (mul_pos hnRPos hvBioPos)
  have hDiamPos : 0 < x (.inr 13) := by
    refine lt_of_le_of_ne (by linarith only [hi9]) fun h0 ↦ ?_
    rw [← h0] at he7
    norm_num at he7
    linarith only [he7, hvCultPos]
  have hvBioLt : v net.bioIdx < x (.inr 8) := by
    refine lt_of_le_of_ne (by linarith only [hi7]) fun h0 ↦ ?_
    rw [← h0, sub_self, zero_mul, zero_sub] at he0
    have hPos : 0 < sp.monodConstant * (v net.bioIdx) ^ 2 :=
      mul_pos hsp.monodConstant_pos (sq_pos_of_pos hvBioPos)
    linarith only [he0, hPos]
  have hEpsLt : x (.inr 23) < 1 := by
    refine lt_of_le_of_ne (by linarith only [hi11]) fun h1 ↦ ?_
    rw [h1, one_mul] at he23
    linarith only [he23, hvCultPos]
  have hNumGe1 : 1 ≤ (reactorVarsOfPair x v).numReactors := by
    exact_mod_cast (show (1 : ℝ) ≤ ((reactorVarsOfPair x v).numReactors : ℝ) by
      linarith only [hnR, hi12])
  have hNumLe : (reactorVarsOfPair x v).numReactors ≤ bp.nRUpper := by
    exact_mod_cast (show ((reactorVarsOfPair x v).numReactors : ℝ) ≤ (bp.nRUpper : ℝ) by
      linarith only [hnR, hi13])
  have hBalS : -v net.substrateIdx * sp.molarMassSubstrate * x (.inr 2) + v net.bioIdx *
      (x (.inr 0) - monodSubstrateConc sp.monodConstant (x (.inr 8)) (v net.bioIdx)) = 0 :=
    (monod_mass_balance_quad_reform_iff hvBioLt).mpr (by linarith only [he0])
  have hCapex : IsCapexEquations bp (reactorVarsOfPair x v) :=
    ⟨sub_eq_zero.mp (hEq 2), sub_eq_zero.mp (hEq 3)⟩
  have hSizing : IsReactorSizingEquations net bp (reactorVarsOfPair x v) := by
    refine ⟨sub_eq_zero.mp (hEq 4), ?_, ?_, sub_eq_zero.mp (hEq 7), sub_eq_zero.mp (hEq 8),
      sub_eq_zero.mp (hEq 9)⟩
    · change x (.inr 10) * ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inr 9) / v net.bioIdx
      rw [hnR, eq_div_iff hvBioPos.ne']
      linarith only [he5]
    · change x (.inr 9) = bp.annualProdCapacity / (bp.tAnnual * x (.inr 1))
      rw [eq_div_iff (mul_pos hbp.tAnnual_pos hcPPos).ne']
      linarith only [he6]
  have hPH : IsPHControlEquations net sp bp (reactorVarsOfPair x v) :=
    ⟨(pHDefEq_iff_rpow _ _).mpr (sub_eq_zero.mp (hEq 10)), sub_eq_zero.mp (hEq 11),
      sub_eq_zero.mp (hEq 12), sub_eq_zero.mp (hEq 13),
      sub_nonpos.mp (hIneq 15), sub_nonpos.mp (hIneq 16)⟩
  have hAer : IsAerationEquations net bp (reactorVarsOfPair x v) := by
    refine ⟨sub_eq_zero.mp (hEq 14), sub_eq_zero.mp (hEq 15), sub_eq_zero.mp (hEq 16),
      sub_eq_zero.mp (hEq 17), sub_eq_zero.mp (hEq 18), sub_eq_zero.mp (hEq 19),
      sub_eq_zero.mp (hEq 20), sub_eq_zero.mp (hEq 21), sub_eq_zero.mp (hEq 22), ?_,
      by rw [← compressorPowerFromVolFlow_apply]; exact sub_eq_zero.mp (hEq 24)⟩
    change x (.inr 23) = x (.inr 11) / (x (.inr 11) + x (.inr 10))
    rw [eq_div_iff (add_pos_of_nonneg_of_pos (by linarith only [hi10]) hvCultPos).ne']
    linarith only [he23]
  have hCool : IsCoolingEquations bp (reactorVarsOfPair x v) :=
    ⟨sub_eq_zero.mp (hEq 25), sub_eq_zero.mp (hEq 26), sub_eq_zero.mp (hEq 27),
      sub_eq_zero.mp (hEq 28), sub_eq_zero.mp (hEq 29)⟩
  exact ⟨hyBin, sub_nonpos.mp hi0, neg_nonpos.mp (hIneq 1), hcPPos, neg_nonpos.mp (hIneq 3),
    neg_nonpos.mp (hIneq 4), neg_nonpos.mp (hIneq 5), hvBioPos, hvBioLt,
    neg_nonpos.mp (hIneq 8), hDiamPos, neg_nonpos.mp hi10, hEpsLt, hNumGe1, hNumLe,
    sub_nonpos.mp (hIneq 14), hBalS, hEq 1, hCapex, hSizing, hPH, hAer, hCool, hFBA⟩

private lemma reactorCon_of_isSimulKnockReactorFeasible {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ}
    (hbp : IsPhysicalBioreactorParams bp)
    (hnR : ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ())))
    (hFeas : IsSimulKnockReactorFeasible net sp bp (reactorVarsOfPair x v)) :
    (∀ i : Fin 17, reactorIneq net sp bp x v i ≤ 0) ∧
    (∀ i : Fin 30, reactorEqRes net sp bp x v i = 0) := by
  have hCnt := hFeas.knockoutCount_le
  have hcS := hFeas.cSFeed_nonneg; have hcP := hFeas.cP_pos; have hcB := hFeas.cBio_nonneg
  have hcA := hFeas.cAcid_nonneg; have hcBa := hFeas.cBase_nonneg; have hBio0 := hFeas.bio_pos
  have hBioLt := hFeas.bio_lt_vBioMax; have hpAg := hFeas.pAgitation_nonneg
  have hDiam := hFeas.diameter_pos; have hvGas := hFeas.vGas_nonneg
  have hEps := hFeas.epsGas_lt_one; have hvR := hFeas.vReactor_le
  have hBalP := hFeas.product_mass_balance
  have hCap := hFeas.isCapexEquations; have hSize := hFeas.isReactorSizingEquations
  have hPH := hFeas.isPHControlEquations; have hAer := hFeas.isAerationEquations
  have hCool := hFeas.isCoolingEquations; have hVCultPos := hFeas.vCulture_pos hbp
  have hMonod : (x (.inr 8) - v net.bioIdx) *
      (v net.bioIdx * x (.inr 0) - v net.substrateIdx * sp.molarMassSubstrate * x (.inr 2)) =
      sp.monodConstant * (v net.bioIdx) ^ 2 :=
    (monod_mass_balance_quad_reform_iff hBioLt).mp hFeas.substrate_mass_balance
  have hpHLow := hPH.pHLower_le_pH; have hpHUp := hPH.pH_le_pHUpper
  have hpHExp := (pHDefEq_iff_rpow _ _).mp hPH.pHDefEq
  have hcH := hPH.cHPlus_eq; have hvBM := hPH.vBioMax_eq; have hGam := hPH.gamma_eq
  have hCR := hCap.costReactor_eq; have hCC := hCap.costCompress_eq
  have hvRe := hSize.vReactor_eq; have hvCu := hSize.vCulture_eq
  have hHC := hSize.heightCulture_eq; have hvGa := hSize.vGas_eq
  have hSizeNR := hSize.vCulture_mul_numReactors_eq; have hvFl := hSize.vFlowOut_eq
  have hOtrOur := hAer.otr_eq_our; have hOur := hAer.our_eq; have hvO2 := hAer.vFlowO2_eq
  have hvAir := hAer.vFlowAir_eq; have hOtrK := hAer.otr_eq_kLa; have hkLa := hAer.kLa_eq
  have huS := hAer.superficialVel_eq; have hArea := hAer.crossArea_eq
  have hEpsC := hAer.epsGas_corr_eq; have hEpsV := hAer.epsGas_vol_eq
  have hpComp := hAer.pCompress_eq_fromVolFlow
  have hQTot := hCool.qTotal_eq; have hQAg := hCool.qAgitation_eq; have hQMet := hCool.qMet_eq
  have hQCool := hCool.qTotal_cooling_eq; have hpCool := hCool.pCooling_eq
  have hNumGe : (1 : ℝ) ≤ x (.inl (.inr ())) := by
    rw [← hnR]; exact_mod_cast hFeas.one_le_numReactors
  have hNumLe : x (.inl (.inr ())) ≤ (bp.nRUpper : ℝ) := by
    rw [← hnR]; exact_mod_cast hFeas.numReactors_le
  dsimp only [reactorVarsOfPair] at hCnt hcS hcP hcB hcA hcBa hBio0 hBioLt hpAg hDiam hvGas
  dsimp only [reactorVarsOfPair] at hEps hvR hBalP hpHLow hpHUp hpHExp hcH hvBM hGam hCR hCC
  dsimp only [reactorVarsOfPair] at hvRe hvCu hHC hvGa hvFl hOtrOur hOur hvO2 hvAir hOtrK
  dsimp only [reactorVarsOfPair] at hkLa huS hArea hEpsC hEpsV hpComp hQTot hQAg hQMet hQCool
  dsimp only [reactorVarsOfPair] at hpCool hVCultPos
  constructor
  · intro i
    fin_cases i
    · exact sub_nonpos.mpr hCnt
    · exact neg_nonpos.mpr hcS
    · exact neg_nonpos.mpr hcP.le
    · exact neg_nonpos.mpr hcB
    · exact neg_nonpos.mpr hcA
    · exact neg_nonpos.mpr hcBa
    · exact neg_nonpos.mpr hBio0.le
    · exact sub_nonpos.mpr hBioLt.le
    · exact neg_nonpos.mpr hpAg
    · exact neg_nonpos.mpr hDiam.le
    · exact neg_nonpos.mpr hvGas
    · exact sub_nonpos.mpr hEps.le
    · exact sub_nonpos.mpr hNumGe
    · exact sub_nonpos.mpr hNumLe
    · exact sub_nonpos.mpr hvR
    · exact sub_nonpos.mpr hpHLow
    · exact sub_nonpos.mpr hpHUp
  · intro i
    fin_cases i
    · exact sub_eq_zero.mpr hMonod
    · exact hBalP
    · exact sub_eq_zero.mpr hCR
    · exact sub_eq_zero.mpr hCC
    · exact sub_eq_zero.mpr hvRe
    · change x (.inr 10) * ((reactorVarsOfPair x v).numReactors : ℝ) =
        x (.inr 9) / v net.bioIdx at hSizeNR
      rw [hnR, eq_div_iff hBio0.ne'] at hSizeNR
      exact sub_eq_zero.mpr hSizeNR
    · rw [eq_div_iff (mul_pos hbp.tAnnual_pos hcP).ne'] at hvFl
      exact sub_eq_zero.mpr hvFl
    · exact sub_eq_zero.mpr hvCu
    · exact sub_eq_zero.mpr hHC
    · exact sub_eq_zero.mpr hvGa
    · exact sub_eq_zero.mpr hpHExp
    · exact sub_eq_zero.mpr hcH
    · exact sub_eq_zero.mpr hvBM
    · exact sub_eq_zero.mpr hGam
    · exact sub_eq_zero.mpr hOtrOur
    · exact sub_eq_zero.mpr hOur
    · exact sub_eq_zero.mpr hvO2
    · exact sub_eq_zero.mpr hvAir
    · exact sub_eq_zero.mpr hOtrK
    · exact sub_eq_zero.mpr hkLa
    · exact sub_eq_zero.mpr huS
    · exact sub_eq_zero.mpr hArea
    · exact sub_eq_zero.mpr hEpsC
    · rw [eq_div_iff (add_pos_of_nonneg_of_pos hvGas hVCultPos).ne'] at hEpsV
      exact sub_eq_zero.mpr hEpsV
    · exact sub_eq_zero.mpr hpComp
    · exact sub_eq_zero.mpr hQTot
    · exact sub_eq_zero.mpr hQAg
    · exact sub_eq_zero.mpr hQMet
    · exact sub_eq_zero.mpr hQCool
    · exact sub_eq_zero.mpr hpCool

/-- Exact inducible-region equivalence for `simulKnockReactorBilevelProgram`: under physical strain
and bioreactor parameters, `(x, v)` belongs to `mixedIntInducibleRegion` if and only if
`x (.inl (.inr ()))` matches `((reactorVarsOfPair x v).numReactors : ℝ)` and `reactorVarsOfPair x v`
is `SimulKnockReactor`-feasible. All strict positivities (`0 < cP`, `0 < v_bio`, `0 < diameter`,
`v_bio < vBioMax`, `epsGas < 1`, `0 < cHPlus`) follow automatically from closed `≤ 0`
constraints. -/
theorem mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} (hsp : IsPhysicalStrainParams sp)
    (hbp : IsPhysicalBioreactorParams bp) {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ} :
    (x, v) ∈ Optimization.Bilevel.mixedIntInducibleRegion
        (simulKnockReactorBilevelProgram net sp bp) ↔
      ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ())) ∧
        IsSimulKnockReactorFeasible net sp bp (reactorVarsOfPair x v) := by
  rw [Optimization.Bilevel.mem_mixedIntInducibleRegion_iff,
    Optimization.Bilevel.BilevelProgram.mem_constraintSet_iff,
    ← Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff,
    mem_lowerFeasibleSet_simulKnockReactorBilevelProgram_iff,
    mem_mixedIntReactionSet_simulKnockReactorBilevelProgram_iff,
    upperCon_simulKnockReactorBilevelProgram_iff,
    simulKnockReactorBilevelProgram_upperInt, mem_mixedIntPoints_inl_iff]
  constructor
  · rintro ⟨⟨⟨hyUnit, hIneq, hEq⟩, _⟩, hxInt, hFBA⟩
    have hyInt : ∀ k : KO, ∃ z : ℤ, (z : ℝ) = x (.inl (.inl k)) := fun k ↦ hxInt (.inl k)
    have hnRInt : ∃ z : ℤ, (z : ℝ) = x (.inl (.inr ())) := hxInt (.inr ())
    have hyBin : Optimization.IsBinaryVec (fun k ↦ x (.inl (.inl k))) :=
      (isBinaryVec_iff_unit_and_int _).mpr ⟨hyUnit, hyInt⟩
    have h1 : 1 ≤ x (.inl (.inr ())) := sub_nonpos.mp (hIneq 12)
    have hnR : ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ())) :=
      numReactors_cast_eq_of_int_and_one_le hnRInt h1
    exact ⟨hnR, isSimulKnockReactorFeasible_of_reactorCon hsp hbp hyBin hnR hIneq hEq hFBA⟩
  · rintro ⟨hnR, hFeas⟩
    obtain ⟨hyUnit, hyInt⟩ := (isBinaryVec_iff_unit_and_int _).mp hFeas.isBinaryVec
    obtain ⟨hIneq, hEq⟩ := reactorCon_of_isSimulKnockReactorFeasible hbp hnR hFeas
    refine ⟨⟨⟨hyUnit, hIneq, hEq⟩, hFeas.isFBAPrimalOptimal.isFBAPrimalFeasible⟩, ?_,
      hFeas.isFBAPrimalOptimal⟩
    intro u
    rcases u with k | ⟨⟩
    · exact hyInt k
    · exact ⟨((reactorVarsOfPair x v).numReactors : ℤ), by exact_mod_cast hnR⟩

/-- Specialization of `mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff` to an
encoded `BioreactorVars R KO` record `pairOfReactorVars vars`. -/
theorem pairOfReactorVars_mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff
    {M R KO : Type*} [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO}
    {sp : StrainParams} {bp : BioreactorParams} (hsp : IsPhysicalStrainParams sp)
    (hbp : IsPhysicalBioreactorParams bp) {vars : BioreactorVars R KO} :
    pairOfReactorVars vars ∈ Optimization.Bilevel.mixedIntInducibleRegion
        (simulKnockReactorBilevelProgram net sp bp) ↔
      IsSimulKnockReactorFeasible net sp bp vars := by
  have hPair : pairOfReactorVars vars =
      ((pairOfReactorVars vars).1, (pairOfReactorVars vars).2) := rfl
  rw [hPair, mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff hsp hbp,
    reactorVarsOfPair_pairOfReactorVars]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- Exact optimistic-optimum equivalence for `simulKnockReactorBilevelProgram` under physical strain
and bioreactor parameters. -/
theorem isMixedIntOptimisticOptimum_simulKnockReactorBilevelProgram_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {bp : BioreactorParams} (hsp : IsPhysicalStrainParams sp)
    (hbp : IsPhysicalBioreactorParams bp) {x : ((KO ⊕ Unit) ⊕ Fin 33) → ℝ} {v : R → ℝ} :
    Optimization.Bilevel.IsMixedIntOptimisticOptimum
        (simulKnockReactorBilevelProgram net sp bp) (x, v) ↔
      ((reactorVarsOfPair x v).numReactors : ℝ) = x (.inl (.inr ())) ∧
        IsSimulKnockReactorOptimal net sp bp (reactorVarsOfPair x v) := by
  rw [Optimization.Bilevel.isMixedIntOptimisticOptimum_iff,
    mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff hsp hbp,
    isSimulKnockReactorOptimal_iff]
  constructor
  · rintro ⟨⟨hnR, hFeas⟩, hmin⟩
    refine ⟨hnR, hFeas, fun vars' hvars' ↦ ?_⟩
    have hmem : pairOfReactorVars vars' ∈
        Optimization.Bilevel.mixedIntInducibleRegion
          (simulKnockReactorBilevelProgram net sp bp) :=
      (pairOfReactorVars_mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff
        hsp hbp).mpr hvars'
    have hle := hmin (pairOfReactorVars vars') hmem
    rw [upperObj_simulKnockReactorBilevelProgram_eq_hourlyCost net sp bp hnR] at hle
    have hnR' : ((reactorVarsOfPair (pairOfReactorVars vars').1
        (pairOfReactorVars vars').2).numReactors : ℝ) =
        (pairOfReactorVars vars').1 (.inl (.inr ())) := by
      simp
    rw [upperObj_simulKnockReactorBilevelProgram_eq_hourlyCost net sp bp hnR',
      reactorVarsOfPair_pairOfReactorVars] at hle
    exact hle
  · rintro ⟨hnR, hFeas, hopt⟩
    refine ⟨⟨hnR, hFeas⟩, ?_⟩
    rintro ⟨x', v'⟩ hmem
    obtain ⟨hnR', hFeas'⟩ :=
      (mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff hsp hbp).mp hmem
    rw [upperObj_simulKnockReactorBilevelProgram_eq_hourlyCost net sp bp hnR,
      upperObj_simulKnockReactorBilevelProgram_eq_hourlyCost net sp bp hnR']
    exact hopt (reactorVarsOfPair x' v') hFeas'

/-- Specialization of `isMixedIntOptimisticOptimum_simulKnockReactorBilevelProgram_iff` to an
encoded `BioreactorVars R KO` record `pairOfReactorVars vars`. -/
theorem isMixedIntOptimisticOptimum_pairOfReactorVars_simulKnockReactorBilevelProgram_iff
    {M R KO : Type*} [Fintype R] [Fintype KO] {net : MetabolicNetwork M R KO}
    {sp : StrainParams} {bp : BioreactorParams} (hsp : IsPhysicalStrainParams sp)
    (hbp : IsPhysicalBioreactorParams bp) {vars : BioreactorVars R KO} :
    Optimization.Bilevel.IsMixedIntOptimisticOptimum
        (simulKnockReactorBilevelProgram net sp bp) (pairOfReactorVars vars) ↔
      IsSimulKnockReactorOptimal net sp bp vars := by
  have hPair : pairOfReactorVars vars =
      ((pairOfReactorVars vars).1, (pairOfReactorVars vars).2) := rfl
  rw [hPair, isMixedIntOptimisticOptimum_simulKnockReactorBilevelProgram_iff hsp hbp,
    reactorVarsOfPair_pairOfReactorVars]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- Constructive inducible-region witness for `simulKnockReactorBilevelProgram`, lifting
`exists_isSimulKnockReactorSingleLevelFeasible` onto the canonical `MixedIntBilevelProgram`
bridge. -/
theorem exists_mem_mixedIntInducibleRegion_simulKnockReactor :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ (x : ((Fin 2 ⊕ Unit) ⊕ Fin 33) → ℝ) (v : Fin 3 → ℝ),
      0 < (reactorVarsOfPair x v).our ∧
      0 < hourlyCost sampleBioreactorParams (reactorVarsOfPair x v) ∧
      (x, v) ∈ Optimization.Bilevel.mixedIntInducibleRegion
        (simulKnockReactorBilevelProgram net sampleStrainParams sampleBioreactorParams) ∧
      IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams
        (reactorVarsOfPair x v) := by
  dsimp only
  obtain ⟨vars, _, hOur, hCost, _, hFeas⟩ := exists_isSimulKnockReactorSingleLevelFeasible
  have hsp := isPhysicalStrainParams_sample
  have hbp := isPhysicalBioreactorParams_sample
  refine ⟨(pairOfReactorVars vars).1, (pairOfReactorVars vars).2, ?_, ?_, ?_, ?_⟩
  · rwa [reactorVarsOfPair_pairOfReactorVars]
  · rwa [reactorVarsOfPair_pairOfReactorVars]
  · exact (pairOfReactorVars_mem_mixedIntInducibleRegion_simulKnockReactorBilevelProgram_iff
      hsp hbp).mpr hFeas
  · rwa [reactorVarsOfPair_pairOfReactorVars]

/-- Constructive mixed-integer optimistic-optimum witness for `simulKnockReactorBilevelProgram`,
combining `exists_isSimulKnockReactorSingleLevelFeasible` with global compactness existence
`exists_isSimulKnockReactorOptimal_of_feasible`. -/
theorem exists_isMixedIntOptimisticOptimum_simulKnockReactor :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with
        vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
    ∃ (x : ((Fin 2 ⊕ Unit) ⊕ Fin 33) → ℝ) (v : Fin 3 → ℝ),
      0 < (reactorVarsOfPair x v).our ∧
      0 < hourlyCost sampleBioreactorParams (reactorVarsOfPair x v) ∧
      Optimization.Bilevel.IsMixedIntOptimisticOptimum
        (simulKnockReactorBilevelProgram net sampleStrainParams sampleBioreactorParams) (x, v) ∧
      IsSimulKnockReactorOptimal net sampleStrainParams sampleBioreactorParams
        (reactorVarsOfPair x v) := by
  dsimp only
  let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { sampleNetwork with
      vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 / 2 | 2 => 10, vBioWT := 1 / 2 }
  obtain ⟨vars₀, _, _, _, _, hFeas₀⟩ := exists_isSimulKnockReactorSingleLevelFeasible
  have hsp := isPhysicalStrainParams_sample
  have hbp := isPhysicalBioreactorParams_sample
  have hBioMin : 0 < sampleStrainParams.biomassFraction * net.vBioWT := by
    change (0 : ℝ) < (1 / 10 : ℝ) * (1 / 2 : ℝ)
    norm_num
  have hO2Pos : ∀ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ), Optimization.IsBinaryVec y →
      knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal net sampleStrainParams y v → 0 < v net.oxygenIdx := by
    intro y v _ _ hvOpt
    have hf := hvOpt.isFBAPrimalFeasible
    have h0 := congrFun hf.stoich_eq 0
    have h1 := congrFun hf.stoich_eq 1
    have hStoich : ∀ i : Fin 2, ∀ j : Fin 3, net.stoich i j =
        match i, j with
        | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1 := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hStoich, Pi.zero_apply] at h0 h1
    have hBioGe : (1 / 20 : ℝ) ≤ v 1 := by
      have hb := hf.bio_ge
      change (1 / 10 : ℝ) * (1 / 2 : ℝ) ≤ v 1 at hb
      linarith
    change 0 < v 0
    linarith
  obtain ⟨varsOpt, hOpt⟩ := exists_isSimulKnockReactorOptimal_of_feasible hsp hbp hBioMin
    (by change (0 : ℝ) < 79 / 100; norm_num)
    (by change (0 : ℝ) < 8 / 125; norm_num)
    (by change (0 : ℝ) < 29 / 100; norm_num)
    hO2Pos ⟨vars₀, hFeas₀⟩
  have hFeas := hOpt.isSimulKnockReactorFeasible
  have hvO2Pos : 0 < varsOpt.flux net.oxygenIdx :=
    hO2Pos varsOpt.knockouts varsOpt.flux hFeas.isBinaryVec hFeas.knockoutCount_le
      hFeas.isFBAPrimalOptimal
  have hcBioPos : 0 < varsOpt.cBio := by
    have hProdPos : 0 < varsOpt.flux net.productIdx * sampleStrainParams.molarMassProduct := by
      have hf := hFeas.isFBAPrimalOptimal.isFBAPrimalFeasible
      have h1 := congrFun hf.stoich_eq 1
      have hStoich1 : ∀ j : Fin 3, net.stoich 1 j = match j with | 0 => 0 | 1 => 1 | 2 => -1 := by
        intro j; fin_cases j <;> rfl
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hStoich1, Pi.zero_apply] at h1
      have hv1 : 0 < varsOpt.flux 1 := hFeas.bio_pos
      have hv2 : 0 < varsOpt.flux net.productIdx := by
        change 0 < varsOpt.flux 2
        linarith
      exact mul_pos hv2 hsp.molarMassProduct_pos
    have hBal : varsOpt.flux net.productIdx * sampleStrainParams.molarMassProduct * varsOpt.cBio =
        varsOpt.cP * varsOpt.flux net.bioIdx := by linarith [hFeas.product_mass_balance]
    have hRhs : 0 < varsOpt.cP * varsOpt.flux net.bioIdx := mul_pos hFeas.cP_pos hFeas.bio_pos
    exact pos_of_mul_pos_right (hBal ▸ hRhs) hProdPos.le
  have hOurPos : 0 < varsOpt.our := by
    rw [hFeas.isAerationEquations.our_eq]
    exact div_pos (mul_pos (mul_pos hvO2Pos hbp.molarMassO2_pos) hcBioPos) (by norm_num)
  have hCostPos : 0 < hourlyCost sampleBioreactorParams varsOpt := by
    have hCRPos : 0 < varsOpt.costReactor := by
      rw [hFeas.isCapexEquations.costReactor_eq]
      exact mul_pos hbp.costReactorRef_pos (Real.rpow_pos_of_pos
        (div_pos (lt_of_lt_of_le hbp.vRRef_pos (le_max_right _ _)) hbp.vRRef_pos) _)
    have hpComp := hFeas.pCompress_nonneg hbp hOurPos.le
    have hInvPos : 0 < (varsOpt.costReactor + varsOpt.costCompress) /
        (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) :=
      div_pos (add_pos_of_pos_of_nonneg hCRPos (hFeas.isCapexEquations.costCompress_nonneg hpComp))
        (mul_pos hbp.tAnnual_pos hbp.tAmortization_pos)
    have hCoolNn : 0 ≤ (varsOpt.mDotCooling / sampleBioreactorParams.rhoCooling) *
        sampleBioreactorParams.costCooling :=
      mul_nonneg (div_nonneg (hFeas.mDotCooling_pos hbp hOurPos).le hbp.rhoCooling_pos.le)
        hbp.costCooling_nonneg
    have hPowNn : 0 ≤ sampleBioreactorParams.costPower *
        (varsOpt.pCompress + varsOpt.pAgitation + varsOpt.pCooling) :=
      mul_nonneg hbp.costPower_nonneg
        (add_nonneg (add_nonneg hpComp hFeas.pAgitation_nonneg) (hFeas.pCooling_nonneg hbp hOurPos))
    have hnRGe : (1 : ℝ) ≤ (varsOpt.numReactors : ℝ) := by
      exact_mod_cast hFeas.one_le_numReactors
    have hUnitPos : 0 < (varsOpt.numReactors : ℝ) *
        ((varsOpt.costReactor + varsOpt.costCompress) /
          (sampleBioreactorParams.tAnnual * sampleBioreactorParams.tAmortization) +
          (varsOpt.mDotCooling / sampleBioreactorParams.rhoCooling) *
            sampleBioreactorParams.costCooling +
          sampleBioreactorParams.costPower *
            (varsOpt.pCompress + varsOpt.pAgitation + varsOpt.pCooling)) :=
      mul_pos (lt_of_lt_of_le zero_lt_one hnRGe)
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hInvPos hCoolNn) hPowNn)
    have hMatNn : 0 ≤ varsOpt.vFlowOut *
        (sampleBioreactorParams.costS * varsOpt.cSFeed +
          sampleBioreactorParams.costAcid * sampleBioreactorParams.molarMassAcid * varsOpt.cAcid +
          sampleBioreactorParams.costBase * sampleBioreactorParams.molarMassBase * varsOpt.cBase) :=
      mul_nonneg (hFeas.vFlowOut_pos hbp).le
        (add_nonneg (add_nonneg (mul_nonneg hbp.costS_nonneg hFeas.cSFeed_nonneg)
          (mul_nonneg (mul_nonneg hbp.costAcid_nonneg hbp.molarMassAcid_pos.le)
            hFeas.cAcid_nonneg))
          (mul_nonneg (mul_nonneg hbp.costBase_nonneg hbp.molarMassBase_pos.le)
            hFeas.cBase_nonneg))
    rw [hourlyCost_apply]
    exact add_pos_of_pos_of_nonneg hUnitPos hMatNn
  refine ⟨(pairOfReactorVars varsOpt).1, (pairOfReactorVars varsOpt).2, ?_, ?_, ?_, ?_⟩
  · rwa [reactorVarsOfPair_pairOfReactorVars]
  · rwa [reactorVarsOfPair_pairOfReactorVars]
  · exact (isMixedIntOptimisticOptimum_pairOfReactorVars_simulKnockReactorBilevelProgram_iff
      hsp hbp).mpr hOpt
  · rwa [reactorVarsOfPair_pairOfReactorVars]

end SimulKnockReactorBridge

end Papers.arxiv_2507_10128
