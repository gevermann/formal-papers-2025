module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin,
   "Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint
   Dispatch of Cascaded Hydropower and Renewables", arXiv:2510.11998,
   https://arxiv.org/abs/2510.11998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11998.ControlAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower Rhône River Cascade Case Study and Proposition 1 Counterexample

Constructs 3-plant, 2-scenario, 4-period instances from the lower Rhône cascade parameters in
Table 1 (`\label{tab:parameters}`, `arXiv:2510.11998`) and proves under standard Lean axioms:

1. **Proposition 1 strict separation**: `rhoneStrictDispatch` and
   `rhoneStrictFullDecision` satisfy `IsPhysicalDispatch` and `IsFullScaleFeasible`, map via
   `aggregateDecision` to a TSA-feasible solution on `rhoneClusters = ![{0}, {1, 2}, {3}]`, and
   achieve strict gap `tsaObj < fullScaleObj`.
2. **Verbatim `\min_{k \in K_r}` erratum**:
   on the same feasible Rhône instance, `aggregateDecisionMin` violates `IsTsaWaterLevelDyn`
   and `IsTsaFeasible`.
3. **Joint `AdmmSequence` and `ControlOuterStep` non-vacuity**: `rhoneControlDispatch` and
   `rhoneControlStep` satisfy `AdmmSequence` and `IsControlOuterStep` at
   `(τ = 2, μ = 10, ρ₀ = 2)`, instantiating `controlOuterStep_performance_guarantee`,
   `controlOuterStep_bounds`, and `controlOuterStep_certified_eps` (`εThr = 1`).
-/

public section

namespace Papers.arxiv_2510_11998

open Optimization

/-! ### 1. Table 1 Rhône Cascade Plants and Chronological Clustering -/

section CascadeAndClustering

/-- Upstream lower-Rhône hydropower plant HPP 0. -/
def rhonePlant0 : HydroPlant :=
  { surfaceArea := 1500000, initLevel := 120, minLevel := 120, maxLevel := 123,
    tailraceLevel := 111, minDischarge := 110, maxDischarge := 2200, rampLimit := 220,
    minPower := 10, maxPower := 221, minBarrage := 50, efficiency := 0.9 }

/-- Middle lower-Rhône hydropower plant HPP 1. -/
def rhonePlant1 : HydroPlant :=
  { surfaceArea := 1200000, initLevel := 110, minLevel := 110, maxLevel := 112,
    tailraceLevel := 101, minDischarge := 60, maxDischarge := 1200, rampLimit := 120,
    minPower := 5, maxPower := 93, minBarrage := 50, efficiency := 0.8 }

/-- Downstream lower-Rhône hydropower plant HPP 2. -/
def rhonePlant2 : HydroPlant :=
  { surfaceArea := 1800000, initLevel := 95, minLevel := 95, maxLevel := 98,
    tailraceLevel := 86, minDischarge := 140, maxDischarge := 1600, rampLimit := 160,
    minPower := 11, maxPower := 136, minBarrage := 50, efficiency := 0.8 }

/-- Three-plant lower Rhône hydropower cascade `[HPP 0, HPP 1, HPP 2]`. -/
def rhonePlants : Fin 3 → HydroPlant := ![rhonePlant0, rhonePlant1, rhonePlant2]

lemma rhonePlants_def : rhonePlants = ![rhonePlant0, rhonePlant1, rhonePlant2] := by rfl

@[simp, grind =] lemma rhonePlants_zero : rhonePlants 0 = rhonePlant0 := by rfl
@[simp, grind =] lemma rhonePlants_one : rhonePlants 1 = rhonePlant1 := by rfl
@[simp, grind =] lemma rhonePlants_two : rhonePlants 2 = rhonePlant2 := by rfl

/-- Chronological 3-cluster partition `![{0}, {1, 2}, {3}]` of a 4-period horizon `Fin 4`. -/
def rhoneClusters : Fin 3 → Finset (Fin 4) := ![{0}, {1, 2}, {3}]

lemma rhoneClusters_def : rhoneClusters = ![{0}, {1, 2}, {3}] := by rfl

@[simp, grind =] lemma rhoneClusters_zero : rhoneClusters 0 = {0} := by rfl
@[simp, grind =] lemma rhoneClusters_one : rhoneClusters 1 = {1, 2} := by rfl
@[simp, grind =] lemma rhoneClusters_two : rhoneClusters 2 = {3} := by rfl

/-- `rhoneClusters` satisfies the chronological partition condition (`A1`). -/
theorem isChronologicalPartition_rhoneClusters : IsChronologicalPartition rhoneClusters := by
  rw [isChronologicalPartition_iff]
  refine ⟨fun r ↦ ?_, fun r₁ r₂ hNe ↦ ?_, fun k ↦ ?_, fun r₁ r₂ hr k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  · fin_cases r <;> simp
  · fin_cases r₁ <;> fin_cases r₂ <;> simp at hNe ⊢
  · fin_cases k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]
  · fin_cases r₁ <;> fin_cases r₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all

/-- `rhoneClusters` has singleton initial and terminal boundary clusters (`A2`). -/
theorem hasSingletonEndpoints_rhoneClusters : HasSingletonEndpoints rhoneClusters := by
  rw [hasSingletonEndpoints_iff]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;> fin_cases r <;> simp at hr ⊢

end CascadeAndClustering

/-! ### 2. Shared Rhône Cascade Hydropower Trajectory and Feasibility Helpers -/

section SharedRhoneTrajectories

/-- Forecast external water inflows `Q̂^{ext}_{n,ω,k}` (m³/s) for the 3-plant cascade. -/
def rhoneExtInflow : Fin 3 → Fin 2 → Fin 4 → ℝ := fun n _ ↦
  (![ ![250, 500, 500, 50], ![50, 50, 50, 50], ![50, 50, 50, 50] ] : Fin 3 → Fin 4 → ℝ) n

/-- Reservoir forebay water levels `l_{n,k}` (m), varying strictly on HPP 0 (`120.1, 120.2`). -/
def rhoneHydroLevel : Fin 3 → Fin 4 → ℝ :=
  ![ ![120, 120.1, 120.2, 120], ![110, 110, 110, 110], ![95, 95, 95, 95] ]

/-- Turbine discharge schedule `q^{tr}_{n,k}` (m³/s) across the 3-plant cascade. -/
def rhoneTurbineDischarge : Fin 3 → Fin 4 → ℝ :=
  ![ ![0, 200, 200, 0], ![0, 100, 100, 0], ![0, 160, 160, 0] ]

/-- Barrage discharge schedule `q^{br}_{n,k}` (m³/s), meeting `minBarrage = 50` at `k = 0`. -/
def rhoneBarrageDischarge : Fin 3 → Fin 4 → ℝ :=
  ![ ![50, 50, 50, 550], ![50, 200, 200, 600], ![50, 190, 190, 650] ]

/-- Binary turbine commitment schedule `b_{n,k} ∈ {0, 1}`. -/
def rhoneCommitment : Fin 3 → Fin 4 → ℝ :=
  ![ ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0] ]

/-- Total reservoir inflows `q^{in}_{n,k}` (m³/s) balanced across the cascade. -/
def rhoneInflow : Fin 3 → Fin 4 → ℝ :=
  ![ ![250, 500, 500, 50], ![100, 300, 300, 600], ![100, 350, 350, 650] ]

/-- Total reservoir outflows `q^{out}_{n,k} = q^{br}_{n,k} + q^{tr}_{n,k}` (m³/s). -/
def rhoneOutflow : Fin 3 → Fin 4 → ℝ :=
  ![ ![50, 250, 250, 550], ![50, 300, 300, 600], ![50, 350, 350, 650] ]

/-- Net hydraulic head `h_{n,k} = l_{n,k} - L^{tlr}_n` (m). -/
def rhoneHead (n : Fin 3) (k : Fin 4) : ℝ := rhoneHydroLevel n k - (rhonePlants n).tailraceLevel

/-- Exact bilinear hydropower generation `p^h_{n,k} = 10^{-6} w g η_n q^{tr}_{n,k} h_{n,k}`
(MW). -/
noncomputable def rhoneHydroPower (n : Fin 3) (k : Fin 4) : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) * 1000 * 9.81 * (rhonePlants n).efficiency *
    rhoneTurbineDischarge n k * rhoneHead n k

/-- Scenario trajectory combining the shared Rhône hydropower schedule with `pW`, `pS`. -/
noncomputable def rhoneScenarioOfVres (pW pS : Fin 4 → ℝ) :
    FullScaleScenarioDecision 3 4 :=
  { p := fun k ↦ (∑ n : Fin 3, rhoneHydroPower n k) + pW k + pS k, pH := rhoneHydroPower,
    pW := pW, pS := pS, l := rhoneHydroLevel, qIn := rhoneInflow, qOut := rhoneOutflow,
    qTr := rhoneTurbineDischarge, qBr := rhoneBarrageDischarge, h := rhoneHead,
    b := rhoneCommitment }

private lemma isPhysicalDispatch_of_rhone {d : CascadeDispatch 3 2 4}
    (hPi : d.pi = ![1 / 2, 1 / 2]) (hDelta : d.delta = 600) (hDens : d.waterDensity = 1000)
    (hGrav : d.gravity = 9.81) (hPlants : d.plants = rhonePlants) :
    IsPhysicalDispatch d := by
  rw [isPhysicalDispatch_iff]
  refine ⟨by decide, by decide, ?_, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [isProbWeights_iff, hPi]
    exact ⟨fun ω ↦ by fin_cases ω <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  all_goals intro n; fin_cases n <;>
    norm_num [hPlants, rhonePlant0, rhonePlant1, rhonePlant2]

private lemma isFullScaleScenarioFeasible_rhoneScenarioOfVres {d : CascadeDispatch 3 2 4}
    {ω : Fin 2} {pW pS : Fin 4 → ℝ} (hDelta : d.delta = 600) (hDens : d.waterDensity = 1000)
    (hGrav : d.gravity = 9.81) (hXW : d.windCapacity = 100) (hXS : d.solarCapacity = 100)
    (hPlants : d.plants = rhonePlants) (hExt : d.extInflow = rhoneExtInflow)
    (hPW : ∀ k : Fin 4, 0 ≤ pW k ∧ pW k ≤ d.windFactor ω k * 100)
    (hPS : ∀ k : Fin 4, 0 ≤ pS k ∧ pS k ≤ d.solarFactor ω k * 100) :
    IsFullScaleScenarioFeasible d ω (rhoneScenarioOfVres pW pS) := by
  let s := rhoneScenarioOfVres pW pS
  have hDyn : IsFullScaleWaterLevelDyn d s := by
    rw [isFullScaleWaterLevelDyn_def]; intro n k hk
    fin_cases n <;> fin_cases k <;>
      first | exact absurd hk (by decide) |
        norm_num [s, rhoneScenarioOfVres, hDelta, hPlants, rhonePlant0, rhonePlant1,
          rhonePlant2, rhoneHydroLevel, rhoneInflow, rhoneOutflow]
  have hBdry : IsFullScaleWaterLevelBoundary d s := by
    rw [isFullScaleWaterLevelBoundary_def]; intro _ n; fin_cases n <;>
      norm_num [s, rhoneScenarioOfVres, hPlants, rhonePlant0, rhonePlant1, rhonePlant2,
        rhoneHydroLevel]
  have hIn : IsFullScaleInflow d ω s := by
    rw [isFullScaleInflow_def]; intro n k; fin_cases n <;> fin_cases k <;>
      simp [s, rhoneScenarioOfVres, hExt, rhoneExtInflow, rhoneInflow, rhoneBarrageDischarge,
        rhoneTurbineDischarge] <;> norm_num
  have hOut : IsFullScaleOutflow s := by
    rw [isFullScaleOutflow_def]; intro n k; fin_cases n <;> fin_cases k <;>
      norm_num [s, rhoneScenarioOfVres, rhoneOutflow, rhoneBarrageDischarge,
        rhoneTurbineDischarge]
  have hRamp : IsFullScaleRamping d s := by
    rw [isFullScaleRamping_def]; intro n k hk; fin_cases n <;> fin_cases k <;>
      first | exact absurd hk (by decide) |
        norm_num [s, rhoneScenarioOfVres, hPlants, rhonePlant0, rhonePlant1, rhonePlant2,
          rhoneTurbineDischarge]
  have hOp : IsFullScaleOperationalBounds d s := by
    rw [isFullScaleOperationalBounds_def]; intro n k; fin_cases n <;> fin_cases k <;>
      norm_num [s, rhoneScenarioOfVres, hPlants, rhonePlant0, rhonePlant1, rhonePlant2,
        rhoneCommitment, rhoneTurbineDischarge, rhoneHydroPower, rhoneHead, rhoneHydroLevel,
        rhoneBarrageDischarge]
  have hHead : IsFullScaleHead d s := by
    rw [isFullScaleHead_def]; intro n k; simp [s, rhoneScenarioOfVres, hPlants, rhoneHead]
  have hMc : IsFullScaleMcCormick d s := by
    refine isFullScaleMcCormick_of_exactBilinear ?_ ?_ ?_ ?_
    · intro n; rw [CascadeDispatch.hydroFactor_apply]
      fin_cases n <;> norm_num [hDens, hGrav, hPlants, rhonePlant0, rhonePlant1, rhonePlant2]
    · rw [isExactBilinearHydroGen_def]; intro n k; rw [CascadeDispatch.hydroFactor_apply]
      simp [s, rhoneScenarioOfVres, hDens, hGrav, hPlants, rhoneHydroPower]
    · intro n k; fin_cases n <;> fin_cases k <;> norm_num [s, rhoneScenarioOfVres, hPlants,
        rhonePlant0, rhonePlant1, rhonePlant2, rhoneTurbineDischarge]
    · intro n k; rw [HydroPlant.minHead_apply, HydroPlant.maxHead_apply]
      fin_cases n <;> fin_cases k <;> norm_num [s, rhoneScenarioOfVres, hPlants,
        rhonePlant0, rhonePlant1, rhonePlant2, rhoneHead, rhoneHydroLevel]
  have hVB : IsFullScaleVRESAndBalance d ω s := by
    rw [isFullScaleVRESAndBalance_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ rfl⟩
    · simpa [s, rhoneScenarioOfVres, hXW] using hPW k
    · simpa [s, rhoneScenarioOfVres, hXS] using hPS k
  rw [isFullScaleScenarioFeasible_iff]
  exact ⟨hDyn, hBdry, hIn, hOut, hRamp, hOp, hHead, hMc, hVB⟩

private lemma isFullScaleFeasible_rhoneOfVres {d : CascadeDispatch 3 2 4}
    {z : FullScaleDecision 3 2 4} {pW pS : Fin 2 → Fin 4 → ℝ}
    (hDelta : d.delta = 600) (hDens : d.waterDensity = 1000) (hGrav : d.gravity = 9.81)
    (hXW : d.windCapacity = 100) (hXS : d.solarCapacity = 100)
    (hPlants : d.plants = rhonePlants) (hExt : d.extInflow = rhoneExtInflow)
    (hUH : z.uH = fun _ ↦ (50, 0)) (hUV : z.uVRES = (0, 0))
    (hScen : ∀ ω, z.scen ω = rhoneScenarioOfVres (pW ω) (pS ω))
    (hPW0 : ∀ ω, pW ω 0 = 0) (hPS0 : ∀ ω, pS ω 0 = 0)
    (hPW : ∀ ω k, 0 ≤ pW ω k ∧ pW ω k ≤ d.windFactor ω k * 100)
    (hPS : ∀ ω k, 0 ≤ pS ω k ∧ pS ω k ≤ d.solarFactor ω k * 100) :
    IsFullScaleFeasible d z := by
  rw [isFullScaleFeasible_iff]
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [hScen ω]
    exact isFullScaleScenarioFeasible_rhoneScenarioOfVres hDelta hDens hGrav hXW hXS hPlants
      hExt (hPW ω) (hPS ω)
  · rw [isFullScaleNonAnticipative_def]; intro _
    refine ⟨fun n ω ↦ ?_, fun ω ↦ ?_⟩
    · rw [hUH, hScen ω]; fin_cases n <;>
        norm_num [rhoneScenarioOfVres, rhoneBarrageDischarge, rhoneTurbineDischarge]
    · rw [hUV, hScen ω]; simp [rhoneScenarioOfVres, hPW0 ω, hPS0 ω]

end SharedRhoneTrajectories

/-! ### 3. Strict Proposition 1 Separation and `\min_{k \in K_r}` Erratum Counterexample -/

section StrictSeparationAndErratum

/-- Table 1 Rhône cascade dispatch instance exhibiting strict Proposition 1 objective
separation and the verbatim `\min_{k \in K_r}` erratum counterexample. -/
noncomputable def rhoneStrictDispatch : CascadeDispatch 3 2 4 :=
  { pi := ![1 / 2, 1 / 2], delta := 600, waterDensity := 1000, gravity := 9.81,
    windCapacity := 100, solarCapacity := 100, plants := rhonePlants, extInflow := rhoneExtInflow,
    windFactor := ![ ![0, 0.2, 0.6, 0], ![0, 0.4, 0.8, 0] ],
    solarFactor := ![ ![0, 0.1, 0.2, 0], ![0, 0.1, 0.2, 0] ], powerRef := ![0, 90, 90, 0] }

/-- Scenario trajectories for `rhoneStrictFullDecision` with scenario-distinct wind power. -/
noncomputable def rhoneStrictScen : Fin 2 → FullScaleScenarioDecision 3 4 :=
  ![rhoneScenarioOfVres ![0, 20, 60, 0] ![0, 10, 20, 0],
    rhoneScenarioOfVres ![0, 40, 80, 0] ![0, 10, 20, 0]]

/-- Feasible full-scale decision vector on `rhoneStrictDispatch` with non-constant
forebay level on HPP 0 (`[120, 120.1, 120.2, 120]`) and scenario-distinct wind power. -/
noncomputable def rhoneStrictFullDecision : FullScaleDecision 3 2 4 :=
  { uH := fun _ ↦ (50, 0), uVRES := (0, 0), scen := rhoneStrictScen }

/-- `rhoneStrictDispatch` satisfies all standing physical assumptions. -/
theorem isPhysicalDispatch_rhoneStrictDispatch : IsPhysicalDispatch rhoneStrictDispatch :=
  isPhysicalDispatch_of_rhone rfl rfl rfl rfl rfl

/-- `rhoneStrictFullDecision` is feasible for the full-scale MPC model on
`rhoneStrictDispatch`. -/
theorem isFullScaleFeasible_rhoneStrict :
    IsFullScaleFeasible rhoneStrictDispatch rhoneStrictFullDecision :=
  isFullScaleFeasible_rhoneOfVres rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (pW := ![ ![0, 20, 60, 0], ![0, 40, 80, 0] ])
    (pS := ![ ![0, 10, 20, 0], ![0, 10, 20, 0] ])
    (fun ω ↦ by fin_cases ω <;> rfl) (fun ω ↦ by fin_cases ω <;> norm_num)
    (fun ω ↦ by fin_cases ω <;> norm_num)
    (fun ω k ↦ by fin_cases ω <;> fin_cases k <;> norm_num [rhoneStrictDispatch])
    (fun ω k ↦ by fin_cases ω <;> fin_cases k <;> norm_num [rhoneStrictDispatch])

/-- **Strict Proposition 1 separation on the Table 1 Rhône cascade**:
`aggregateDecision rhoneClusters _ rhoneStrictFullDecision` is TSA-feasible and achieves
strictly smaller expected tracking objective than `fullScaleObj`. -/
theorem rhoneStrict_prop1_strict_inequality :
    let hPart := isChronologicalPartition_rhoneClusters
    let zBar := aggregateDecision rhoneClusters hPart.nonempty rhoneStrictFullDecision
    IsTsaFeasible rhoneStrictDispatch rhoneClusters zBar ∧
      tsaObj rhoneStrictDispatch rhoneClusters zBar <
        fullScaleObj rhoneStrictDispatch rhoneStrictFullDecision := by
  intro hPart zBar
  have hMain := proposition_main_result isPhysicalDispatch_rhoneStrictDispatch
    hPart hasSingletonEndpoints_rhoneClusters isFullScaleFeasible_rhoneStrict
  refine ⟨hMain.1, ?_⟩
  have hScenLt : ∀ ω : Fin 2,
      tsaScenarioObj rhoneStrictDispatch rhoneClusters (zBar.scen ω) <
        fullScaleScenarioObj rhoneStrictDispatch (rhoneStrictFullDecision.scen ω) := by
    intro ω; let s := rhoneStrictFullDecision.scen ω
    have hDiff : fullScaleScenarioObj rhoneStrictDispatch s -
        tsaScenarioObj rhoneStrictDispatch rhoneClusters (zBar.scen ω) =
        ((s.p 1 - rhoneStrictDispatch.powerRef 1) -
          (s.p 2 - rhoneStrictDispatch.powerRef 2)) ^ 2 / 2 := by
      rw [fullScaleScenarioObj_apply, tsaScenarioObj_apply, Fin.sum_univ_four,
        Fin.sum_univ_three]
      simp only [zBar, aggregateDecision_scen, aggregateScenarioDecision_p,
        clusterRefMean_apply, rhoneClusters_zero, rhoneClusters_one, rhoneClusters_two,
        Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, div_one, one_mul,
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.card_pair (by decide : (1 : Fin 4) ≠ 2)]
      ring
    have hNe : (s.p 1 - rhoneStrictDispatch.powerRef 1) -
        (s.p 2 - rhoneStrictDispatch.powerRef 2) ≠ 0 := by
      fin_cases ω <;>
        norm_num [s, rhoneStrictFullDecision, rhoneStrictScen, rhoneScenarioOfVres,
          Fin.sum_univ_three, rhoneHydroPower, rhoneTurbineDischarge, rhoneHead,
          rhoneHydroLevel, rhonePlant0, rhonePlant1, rhonePlant2, rhoneStrictDispatch]
    have hPos : 0 < ((s.p 1 - rhoneStrictDispatch.powerRef 1) -
        (s.p 2 - rhoneStrictDispatch.powerRef 2)) ^ 2 / 2 := by positivity
    linarith
  rw [tsaObj_apply, fullScaleObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : rhoneStrictDispatch.pi 0 = 1 / 2 := by norm_num [rhoneStrictDispatch]
  have h1 : rhoneStrictDispatch.pi 1 = 1 / 2 := by norm_num [rhoneStrictDispatch]
  rw [h0, h1]; linarith [hScenLt 0, hScenLt 1]

private lemma rhoneClusterMin_zero (hC : ∀ r, (rhoneClusters r).Nonempty) :
    clusterMinIdx rhoneClusters hC 0 = 0 := by
  have hm := clusterMinIdx_mem rhoneClusters hC 0
  rwa [rhoneClusters_zero, Finset.mem_singleton] at hm

private lemma rhoneClusterMin_one (hC : ∀ r, (rhoneClusters r).Nonempty) :
    clusterMinIdx rhoneClusters hC 1 = 1 := by
  have hm := clusterMinIdx_mem rhoneClusters hC 1
  have hle := clusterMinIdx_le_of_mem hC (by simp : (1 : Fin 4) ∈ rhoneClusters 1)
  rw [rhoneClusters_one, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact h
  · exact absurd hle (by rw [h]; decide)

/-- **Compiling counterexample to the verbatim `\min_{k \in K_r}` formula**: under all standing
assumptions
(`IsPhysicalDispatch`, `IsChronologicalPartition`, `HasSingletonEndpoints`,
`IsFullScaleFeasible`), `aggregateDecisionMin` violates `IsTsaWaterLevelDyn` at plant 0,
cluster 1 (`120.1 ≠ 120.2`), and hence violates `IsTsaFeasible`. -/
theorem rhoneStrict_min_counterexample :
    let hC := isChronologicalPartition_rhoneClusters.nonempty
    let zMin := aggregateDecisionMin rhoneClusters hC rhoneStrictFullDecision
    ¬ IsTsaWaterLevelDyn rhoneStrictDispatch rhoneClusters (zMin.scen 0) ∧
      ¬ IsTsaFeasible rhoneStrictDispatch rhoneClusters zMin := by
  intro hC zMin
  have hNotDyn : ¬ IsTsaWaterLevelDyn rhoneStrictDispatch rhoneClusters (zMin.scen 0) := by
    intro hDyn; rw [isTsaWaterLevelDyn_def] at hDyn
    have hEq := hDyn 0 1 (by decide)
    simp only [zMin, aggregateDecisionMin_scen, aggregateScenarioDecisionMin_l,
      aggregateScenarioDecisionMin_qIn, aggregateScenarioDecisionMin_qOut] at hEq
    have hMin0 : clusterMinIdx rhoneClusters hC ⟨(1 : Fin 3).1 - 1, by decide⟩ = 0 :=
      rhoneClusterMin_zero hC
    rw [hMin0, rhoneClusterMin_one hC, rhoneClusters_one,
      Finset.card_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] at hEq
    norm_num [rhoneStrictFullDecision, rhoneStrictScen, rhoneScenarioOfVres,
      rhoneHydroLevel, rhoneInflow, rhoneOutflow, rhoneStrictDispatch, rhonePlant0] at hEq
  refine ⟨hNotDyn, fun hFeas ↦ hNotDyn (hFeas.scen 0).waterLevelDyn⟩

end StrictSeparationAndErratum

/-! ### 4. Joint Non-Vacuity of ADMM Sequence and Algorithm 1 Outer Step -/

section ControlOuterStepInstance

/-- Exact-tracking Table 1 Rhône cascade dispatch instance for instantiating `AdmmSequence`
and `ControlOuterStep` with parameters `(τ = 2, μ = 10, ρ₀ = 2)`. -/
noncomputable def rhoneControlDispatch : CascadeDispatch 3 2 4 :=
  { pi := ![1 / 2, 1 / 2], delta := 600, waterDensity := 1000, gravity := 9.81,
    windCapacity := 100, solarCapacity := 100, plants := rhonePlants, extInflow := rhoneExtInflow,
    windFactor := ![ ![0, 0.2, 0.6, 0], ![0, 0.3, 0.5, 0] ],
    solarFactor := ![ ![0, 0.3, 0.1, 0], ![0, 0.2, 0.2, 0] ],
    powerRef := fun k ↦ (∑ n : Fin 3, rhoneHydroPower n k) + ![0, 50, 70, 0] k }

/-- Scenario trajectories for `rhoneControlFullDecision` with distinct wind/solar mixes
matching `powerRef`. -/
noncomputable def rhoneControlScen : Fin 2 → FullScaleScenarioDecision 3 4 :=
  ![rhoneScenarioOfVres ![0, 20, 60, 0] ![0, 30, 10, 0],
    rhoneScenarioOfVres ![0, 30, 50, 0] ![0, 20, 20, 0]]

/-- Feasible full-scale decision vector on `rhoneControlDispatch` matching `powerRef` across
both distinct wind/solar scenarios. -/
noncomputable def rhoneControlFullDecision : FullScaleDecision 3 2 4 :=
  { uH := fun _ ↦ (50, 0), uVRES := (0, 0), scen := rhoneControlScen }

/-- `rhoneControlDispatch` satisfies all standing physical assumptions. -/
theorem isPhysicalDispatch_rhoneControlDispatch : IsPhysicalDispatch rhoneControlDispatch :=
  isPhysicalDispatch_of_rhone rfl rfl rfl rfl rfl

/-- `rhoneControlFullDecision` is feasible for the full-scale MPC model on
`rhoneControlDispatch`. -/
theorem isFullScaleFeasible_rhoneControl :
    IsFullScaleFeasible rhoneControlDispatch rhoneControlFullDecision :=
  isFullScaleFeasible_rhoneOfVres rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (pW := ![ ![0, 20, 60, 0], ![0, 30, 50, 0] ])
    (pS := ![ ![0, 30, 10, 0], ![0, 20, 20, 0] ])
    (fun ω ↦ by fin_cases ω <;> rfl) (fun ω ↦ by fin_cases ω <;> norm_num)
    (fun ω ↦ by fin_cases ω <;> norm_num)
    (fun ω k ↦ by fin_cases ω <;> fin_cases k <;> norm_num [rhoneControlDispatch])
    (fun ω k ↦ by fin_cases ω <;> fin_cases k <;> norm_num [rhoneControlDispatch])

/-- Consensus ADMM iterate trajectory on `rhoneControlDispatch`, starting at `AdmmIterate.init`
with `ρ₀ = 2` and stabilizing from `i = 1` onward at `(uH = (50, 0), uVRES = 0, λ = 0, ρ = 1)`. -/
def rhoneAdmmSeq : ℕ → AdmmIterate 3 2
  | 0 => AdmmIterate.init 3 2 2
  | _ + 1 => ⟨fun _ ↦ (50, 0), (0, 0), 0, 0, 1⟩

lemma rhoneAdmmSeq_zero : rhoneAdmmSeq 0 = AdmmIterate.init 3 2 2 := by rfl

lemma rhoneAdmmSeq_succ (i : ℕ) :
    rhoneAdmmSeq (i + 1) = ⟨fun _ ↦ (50, 0), (0, 0), 0, 0, 1⟩ := by rfl

/-- Constant-across-iterations scenario subproblem minimizer sequence obtained by aggregating
`rhoneControlFullDecision`. -/
noncomputable def rhoneAdmmScens : ℕ → Fin 2 → AggregatedScenarioDecision 3 3 :=
  fun _ ω ↦ aggregateScenarioDecision rhoneClusters
    isChronologicalPartition_rhoneClusters.nonempty (rhoneControlFullDecision.scen ω)

lemma rhoneAdmmScens_apply (i : ℕ) (ω : Fin 2) :
    rhoneAdmmScens i ω = aggregateScenarioDecision rhoneClusters
      isChronologicalPartition_rhoneClusters.nonempty (rhoneControlFullDecision.scen ω) := by rfl

private lemma rhoneControlScen_p_eq (ω : Fin 2) (k : Fin 4) :
    (rhoneControlFullDecision.scen ω).p k = rhoneControlDispatch.powerRef k := by
  fin_cases ω <;> fin_cases k <;>
    simp [rhoneControlFullDecision, rhoneControlScen, rhoneScenarioOfVres,
      rhoneControlDispatch] <;> ring

private lemma tsaScenarioObj_rhoneAdmmScens_eq_zero (i : ℕ) (ω : Fin 2) :
    tsaScenarioObj rhoneControlDispatch rhoneClusters (rhoneAdmmScens i ω) = 0 := by
  rw [tsaScenarioObj_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [rhoneAdmmScens_apply, aggregateScenarioDecision_p, clusterRefMean_apply]
  have hSum : ∑ k ∈ rhoneClusters r, (rhoneControlFullDecision.scen ω).p k =
      ∑ k ∈ rhoneClusters r, rhoneControlDispatch.powerRef k :=
    Finset.sum_congr rfl fun k _ ↦ rhoneControlScen_p_eq ω k
  rw [hSum, sub_self]; simp

private lemma rhoneAdmmScens_firstStage (i : ℕ) (ω : Fin 2) (hr : 0 < 3) :
    (∀ n : Fin 3, (rhoneAdmmScens i ω).qBr n ⟨0, hr⟩ = 50 ∧
      (rhoneAdmmScens i ω).qTr n ⟨0, hr⟩ = 0) ∧
      (rhoneAdmmScens i ω).pW ⟨0, hr⟩ = 0 ∧ (rhoneAdmmScens i ω).pS ⟨0, hr⟩ = 0 := by
  have hC0 : rhoneClusters ⟨0, hr⟩ = {0} := rhoneClusters_zero
  simp only [rhoneAdmmScens_apply, aggregateScenarioDecision_qBr, aggregateScenarioDecision_qTr,
    aggregateScenarioDecision_pW, aggregateScenarioDecision_pS, hC0, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, div_one]
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · fin_cases n <;> fin_cases ω <;> norm_num [rhoneControlFullDecision, rhoneControlScen,
      rhoneScenarioOfVres, rhoneBarrageDischarge, rhoneTurbineDischarge]
  · fin_cases ω <;> norm_num [rhoneControlFullDecision, rhoneControlScen, rhoneScenarioOfVres]
  · fin_cases ω <;> norm_num [rhoneControlFullDecision, rhoneControlScen, rhoneScenarioOfVres]

private lemma rhoneAdmmScens_mem (i : ℕ) (ω : Fin 2) :
    rhoneAdmmScens i ω ∈ tsaScenarioFeasibleSet rhoneControlDispatch rhoneClusters ω := by
  rw [mem_tsaScenarioFeasibleSet_iff, rhoneAdmmScens_apply]
  exact isTsaScenarioFeasible_aggregateScenarioDecision isPhysicalDispatch_rhoneControlDispatch
    isChronologicalPartition_rhoneClusters hasSingletonEndpoints_rhoneClusters
    ((isFullScaleFeasible_iff.mp isFullScaleFeasible_rhoneControl).1 ω)

private lemma isAdmmStep1Minimizer_rhone_init (ω : Fin 2) (hr : 0 < 3) :
    IsAdmmStep1Minimizer rhoneControlDispatch rhoneClusters hr ω
      (AdmmIterate.init 3 2 2).uH (AdmmIterate.init 3 2 2).uVRES
      ((AdmmIterate.init 3 2 2).lamH ω) ((AdmmIterate.init 3 2 2).lamVRES ω)
      (AdmmIterate.init 3 2 2).rho (rhoneAdmmScens 0 ω) := by
  rw [isAdmmStep1Minimizer_iff]
  refine ⟨rhoneAdmmScens_mem 0 ω, fun s' hs' ↦ ?_⟩
  rw [mem_tsaScenarioFeasibleSet_iff] at hs'
  have hOp := hs'.operationalBounds; rw [isTsaOperationalBounds_def] at hOp
  change admmSubproblemObj rhoneControlDispatch rhoneClusters hr ω
      (AdmmIterate.init 3 2 2).uH (AdmmIterate.init 3 2 2).uVRES
      ((AdmmIterate.init 3 2 2).lamH ω) ((AdmmIterate.init 3 2 2).lamVRES ω)
      (AdmmIterate.init 3 2 2).rho (rhoneAdmmScens 0 ω) ≤
    admmSubproblemObj rhoneControlDispatch rhoneClusters hr ω
      (AdmmIterate.init 3 2 2).uH (AdmmIterate.init 3 2 2).uVRES
      ((AdmmIterate.init 3 2 2).lamH ω) ((AdmmIterate.init 3 2 2).lamVRES ω)
      (AdmmIterate.init 3 2 2).rho s'
  rw [admmSubproblemObj_apply, admmSubproblemObj_apply]
  simp only [AdmmIterate.init_uH, AdmmIterate.init_uVRES, AdmmIterate.init_lamH,
    AdmmIterate.init_lamVRES, AdmmIterate.init_rho, Pi.zero_apply, Prod.fst_zero,
    Prod.snd_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]
  have hObjS' : 0 ≤ rhoneControlDispatch.pi ω *
      tsaScenarioObj rhoneControlDispatch rhoneClusters s' :=
    mul_nonneg (isPhysicalDispatch_rhoneControlDispatch.pi_nonneg ω)
      (tsaScenarioObj_nonneg rhoneControlDispatch rhoneClusters s')
  obtain ⟨hH0, hW0, hS0⟩ := rhoneAdmmScens_firstStage 0 ω hr
  have hSumLe : ∑ n : Fin 3, ((rhoneAdmmScens 0 ω).qBr n ⟨0, hr⟩ ^ 2 +
        (rhoneAdmmScens 0 ω).qTr n ⟨0, hr⟩ ^ 2) ≤
      ∑ n : Fin 3, (s'.qBr n ⟨0, hr⟩ ^ 2 + s'.qTr n ⟨0, hr⟩ ^ 2) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    obtain ⟨hqBr0, hqTr0⟩ := hH0 n
    have hMinBr : 50 ≤ s'.qBr n ⟨0, hr⟩ := by
      have hb := (hOp n ⟨0, hr⟩).2.2.2
      have h50 : (rhoneControlDispatch.plants n).minBarrage = 50 := by
        fin_cases n <;> norm_num [rhoneControlDispatch, rhonePlant0, rhonePlant1, rhonePlant2]
      linarith
    have hSqBr : 50 ^ 2 ≤ s'.qBr n ⟨0, hr⟩ ^ 2 := by nlinarith
    have hSqTr : 0 ≤ s'.qTr n ⟨0, hr⟩ ^ 2 := sq_nonneg _
    rw [hqBr0, hqTr0]; linarith
  have hVresLe : (rhoneAdmmScens 0 ω).pW ⟨0, hr⟩ ^ 2 + (rhoneAdmmScens 0 ω).pS ⟨0, hr⟩ ^ 2 ≤
      s'.pW ⟨0, hr⟩ ^ 2 + s'.pS ⟨0, hr⟩ ^ 2 := by
    rw [hW0, hS0]; norm_num; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [tsaScenarioObj_rhoneAdmmScens_eq_zero 0 ω]; linarith

private lemma isAdmmStep1Minimizer_rhone_succ (i : ℕ) (ω : Fin 2) (hr : 0 < 3) :
    IsAdmmStep1Minimizer rhoneControlDispatch rhoneClusters hr ω
      (fun _ ↦ (50, 0)) (0, 0) 0 0 1 (rhoneAdmmScens (i + 1) ω) := by
  rw [isAdmmStep1Minimizer_iff]
  refine ⟨rhoneAdmmScens_mem (i + 1) ω, fun s' _ ↦ ?_⟩
  change admmSubproblemObj rhoneControlDispatch rhoneClusters hr ω (fun _ ↦ (50, 0)) (0, 0) 0 0 1
      (rhoneAdmmScens (i + 1) ω) ≤
    admmSubproblemObj rhoneControlDispatch rhoneClusters hr ω (fun _ ↦ (50, 0)) (0, 0) 0 0 1 s'
  rw [admmSubproblemObj_apply, admmSubproblemObj_apply]
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero,
    Finset.sum_const_zero]
  obtain ⟨hH, hW, hS⟩ := rhoneAdmmScens_firstStage (i + 1) ω hr
  have hSum0 : ∑ n : Fin 3, (((rhoneAdmmScens (i + 1) ω).qBr n ⟨0, hr⟩ - 50) ^ 2 +
      (rhoneAdmmScens (i + 1) ω).qTr n ⟨0, hr⟩ ^ 2) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [(hH n).1, (hH n).2]; norm_num
  have hLhsZero : rhoneControlDispatch.pi ω *
      tsaScenarioObj rhoneControlDispatch rhoneClusters (rhoneAdmmScens (i + 1) ω) +
      (1 / 2 : ℝ) * ((∑ n : Fin 3, (((rhoneAdmmScens (i + 1) ω).qBr n ⟨0, hr⟩ - 50) ^ 2 +
        (rhoneAdmmScens (i + 1) ω).qTr n ⟨0, hr⟩ ^ 2)) +
        ((rhoneAdmmScens (i + 1) ω).pW ⟨0, hr⟩ ^ 2 +
          (rhoneAdmmScens (i + 1) ω).pS ⟨0, hr⟩ ^ 2)) = 0 := by
    rw [tsaScenarioObj_rhoneAdmmScens_eq_zero (i + 1) ω, hSum0, hW, hS]; norm_num
  have hObjS' : 0 ≤ rhoneControlDispatch.pi ω *
      tsaScenarioObj rhoneControlDispatch rhoneClusters s' :=
    mul_nonneg (isPhysicalDispatch_rhoneControlDispatch.pi_nonneg ω)
      (tsaScenarioObj_nonneg rhoneControlDispatch rhoneClusters s')
  have hSqSum : 0 ≤ ∑ n : Fin 3, ((s'.qBr n ⟨0, hr⟩ - 50) ^ 2 + s'.qTr n ⟨0, hr⟩ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSqV : 0 ≤ s'.pW ⟨0, hr⟩ ^ 2 + s'.pS ⟨0, hr⟩ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [hLhsZero, add_nonneg hObjS' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (add_nonneg hSqSum hSqV))]

private lemma admmUpdates_rhone (i : ℕ) (hr : 0 < 3) (ρ : ℝ) :
    admmGlobalUpdateH hr (rhoneAdmmScens i) = (fun _ ↦ (50, 0)) ∧
      admmGlobalUpdateVRES hr (rhoneAdmmScens i) = (0, 0) ∧
      admmDualUpdateH hr 0 (rhoneAdmmScens i) (fun _ ↦ (50, 0)) ρ = 0 ∧
      admmDualUpdateVRES hr 0 (rhoneAdmmScens i) (0, 0) ρ = 0 ∧
      admmPrimalResidualSq hr (fun _ ↦ (50, 0)) (0, 0) (rhoneAdmmScens i) = 0 := by
  refine ⟨funext fun n ↦ ?_, ?_, funext fun ω ↦ funext fun n ↦ ?_, funext fun ω ↦ ?_, ?_⟩
  · rw [admmGlobalUpdateH_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨hH0, _, _⟩ := rhoneAdmmScens_firstStage i 0 hr
    obtain ⟨hH1, _, _⟩ := rhoneAdmmScens_firstStage i 1 hr
    rw [(hH0 n).1, (hH1 n).1, (hH0 n).2, (hH1 n).2]; norm_num
  · rw [admmGlobalUpdateVRES_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨_, hW0, hS0⟩ := rhoneAdmmScens_firstStage i 0 hr
    obtain ⟨_, hW1, hS1⟩ := rhoneAdmmScens_firstStage i 1 hr
    rw [hW0, hW1, hS0, hS1]; norm_num
  · obtain ⟨hH, _, _⟩ := rhoneAdmmScens_firstStage i ω hr
    rw [admmDualUpdateH_apply, Pi.zero_apply, Pi.zero_apply, (hH n).1, (hH n).2]
    ext <;> norm_num
  · obtain ⟨_, hW, hS⟩ := rhoneAdmmScens_firstStage i ω hr
    rw [admmDualUpdateVRES_apply, Pi.zero_apply, hW, hS]; ext <;> norm_num
  · rw [admmPrimalResidualSq_apply]
    have h0 : ∑ n : Fin 3, ∑ ω : Fin 2, (((50 : ℝ) - (rhoneAdmmScens i ω).qBr n ⟨0, hr⟩) ^ 2 +
        ((0 : ℝ) - (rhoneAdmmScens i ω).qTr n ⟨0, hr⟩) ^ 2) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun ω _ ↦ by
        obtain ⟨hH, _, _⟩ := rhoneAdmmScens_firstStage i ω hr; rw [(hH n).1, (hH n).2]; norm_num
    have h1 : ∑ ω : Fin 2, (((0 : ℝ) - (rhoneAdmmScens i ω).pW ⟨0, hr⟩) ^ 2 +
        ((0 : ℝ) - (rhoneAdmmScens i ω).pS ⟨0, hr⟩) ^ 2) = 0 :=
      Finset.sum_eq_zero fun ω _ ↦ by
        obtain ⟨_, hW, hS⟩ := rhoneAdmmScens_firstStage i ω hr; rw [hW, hS]; norm_num
    rw [h0, h1, add_zero]

/-- `rhoneAdmmSeq` and `rhoneAdmmScens` satisfy the full `AdmmSequence` transition relation
with Algorithm 1 parameters `(τ = 2, μ = 10, ρ₀ = 2)`. -/
theorem admmSequence_rhoneControl :
    AdmmSequence rhoneControlDispatch rhoneClusters (by decide) 2 10 2
      rhoneAdmmSeq rhoneAdmmScens := by
  rw [admmSequence_iff]; refine ⟨rfl, fun i ↦ ?_⟩; rw [admmStepRelation_iff]
  cases i with
  | zero =>
    obtain ⟨huH, huV, hlH, hlV, hrP⟩ := admmUpdates_rhone 0 (by decide) 2
    have hrD : admmDualResidualSq 2 (fun _ : Fin 3 ↦ (50, 0)) 0 (0, 0) 0 = 30000 := by
      rw [admmDualResidualSq_apply, Fin.sum_univ_three]; norm_num
    refine ⟨fun ω ↦ isAdmmStep1Minimizer_rhone_init ω (by decide),
      by rw [rhoneAdmmSeq_succ, huH], by rw [rhoneAdmmSeq_succ, huV],
      by rw [rhoneAdmmSeq_succ, rhoneAdmmSeq_zero, AdmmIterate.init_lamH, AdmmIterate.init_rho,
        hlH],
      by rw [rhoneAdmmSeq_succ, rhoneAdmmSeq_zero, AdmmIterate.init_lamVRES,
        AdmmIterate.init_rho, hlV], ?_⟩
    rw [rhoneAdmmSeq_succ, rhoneAdmmSeq_zero, AdmmIterate.init_uH, AdmmIterate.init_uVRES,
      AdmmIterate.init_rho, hrP, hrD, admmPenaltyUpdate_apply]; norm_num
  | succ i =>
    obtain ⟨huH, huV, hlH, hlV, hrP⟩ := admmUpdates_rhone (i + 1) (by decide) 1
    have hrD : admmDualResidualSq 1 (fun _ : Fin 3 ↦ (50, 0)) (fun _ ↦ (50, 0)) (0, 0) (0, 0) =
        0 := by rw [admmDualResidualSq_apply, Fin.sum_univ_three]; norm_num
    refine ⟨fun ω ↦ isAdmmStep1Minimizer_rhone_succ i ω (by decide),
      by rw [rhoneAdmmSeq_succ, huH], by rw [rhoneAdmmSeq_succ, huV],
      by rw [rhoneAdmmSeq_succ, rhoneAdmmSeq_succ, hlH],
      by rw [rhoneAdmmSeq_succ, rhoneAdmmSeq_succ, hlV], ?_⟩
    rw [rhoneAdmmSeq_succ, rhoneAdmmSeq_succ, hrP, hrD, admmPenaltyUpdate_apply]; norm_num

/-- Complete Algorithm 1 outer step record for `rhoneControlDispatch` at `R = 3`,
`rhoneClusters`, and ADMM termination index `innerI = 1`. -/
noncomputable def rhoneControlStep : ControlOuterStep 3 2 4 :=
  { R := 3, hr := by decide, clusters := rhoneClusters, admmSeq := rhoneAdmmSeq,
    admmScens := rhoneAdmmScens, innerI := 1, zFeas := rhoneControlFullDecision }

lemma rhoneControlStep_def : rhoneControlStep =
    { R := 3, hr := by decide, clusters := rhoneClusters, admmSeq := rhoneAdmmSeq,
      admmScens := rhoneAdmmScens, innerI := 1, zFeas := rhoneControlFullDecision } := by rfl

/-- `rhoneControlStep` satisfies `IsControlOuterStep` on `rhoneControlDispatch` with
Algorithm 1 parameters `(τ = 2, μ = 10, ρ₀ = 2)`. -/
theorem isControlOuterStep_rhone :
    IsControlOuterStep rhoneControlDispatch 2 10 2 rhoneControlStep := by
  rw [isControlOuterStep_iff]
  refine ⟨isChronologicalPartition_rhoneClusters, hasSingletonEndpoints_rhoneClusters,
    admmSequence_rhoneControl, ?_⟩
  rw [isFixedFirstStageFeasible_iff, ControlOuterStep.uH_apply, ControlOuterStep.uVRES_apply]
  exact ⟨isFullScaleFeasible_rhoneControl, rfl, rfl⟩

/-- Exact zero objective values and zero optimality gap for `rhoneControlStep`. -/
theorem rhoneControlStep_bounds_eq_zero :
    rhoneControlStep.lowerBound rhoneControlDispatch = 0 ∧
      rhoneControlStep.upperBound rhoneControlDispatch = 0 ∧
      rhoneControlStep.gap rhoneControlDispatch = 0 := by
  have hLB : rhoneControlStep.lowerBound rhoneControlDispatch = 0 := by
    rw [ControlOuterStep.lowerBound_apply]
    change admmLagrangianLB rhoneControlDispatch rhoneClusters (by decide)
        (rhoneAdmmSeq 1).lamH (rhoneAdmmSeq 1).lamVRES = 0
    rw [admmLagrangianLB_apply]; refine Finset.sum_eq_zero fun ω _ ↦ ?_
    rw [admmLagrangianSubproblemVal_apply]
    have hMem := rhoneAdmmScens_mem 1 ω
    have hVal0 : admmLagrangianSubproblemObj rhoneControlDispatch rhoneClusters
        (by decide : 0 < 3) ω ((rhoneAdmmSeq 1).lamH ω) ((rhoneAdmmSeq 1).lamVRES ω)
        (rhoneAdmmScens 1 ω) = 0 := by
      rw [admmLagrangianSubproblemObj_apply, rhoneAdmmSeq_succ,
        tsaScenarioObj_rhoneAdmmScens_eq_zero 1 ω]; simp
    have hBdd : BddBelow (admmLagrangianSubproblemObj rhoneControlDispatch rhoneClusters
        (by decide : 0 < 3) ω ((rhoneAdmmSeq 1).lamH ω) ((rhoneAdmmSeq 1).lamVRES ω) ''
        tsaScenarioFeasibleSet rhoneControlDispatch rhoneClusters ω) :=
      bddBelow_admmLagrangianSubproblem_of_admmSequence (by norm_num) (by norm_num)
        isPhysicalDispatch_rhoneControlDispatch.pi_nonneg admmSequence_rhoneControl 1 ω
    refine le_antisymm (csInf_le hBdd ⟨rhoneAdmmScens 1 ω, hMem, hVal0⟩)
      (le_csInf ⟨0, rhoneAdmmScens 1 ω, hMem, hVal0⟩ ?_)
    rintro _ ⟨s', _, rfl⟩
    rw [admmLagrangianSubproblemObj_apply, rhoneAdmmSeq_succ]
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
      Finset.sum_const_zero]
    exact mul_nonneg (isPhysicalDispatch_rhoneControlDispatch.pi_nonneg ω)
      (tsaScenarioObj_nonneg rhoneControlDispatch rhoneClusters s')
  have hUB : rhoneControlStep.upperBound rhoneControlDispatch = 0 := by
    rw [ControlOuterStep.upperBound_apply]
    change fullScaleObj rhoneControlDispatch rhoneControlFullDecision = 0
    rw [fullScaleObj_apply]; refine Finset.sum_eq_zero fun ω _ ↦ ?_
    rw [fullScaleScenarioObj_apply, Finset.sum_eq_zero fun k _ ↦ by
      rw [rhoneControlScen_p_eq ω k]; norm_num, mul_zero]
  have hGap : rhoneControlStep.gap rhoneControlDispatch = 0 := by
    rw [ControlOuterStep.gap_apply, hLB, hUB, optimalityGap_apply]; norm_num
  exact ⟨hLB, hUB, hGap⟩

/-- Instantiation of `controlOuterStep_performance_guarantee` on the Table 1 Rhône cascade. -/
theorem rhoneControlStep_performance_guarantee :
    IsFullScaleFeasible rhoneControlDispatch rhoneControlStep.zFeas ∧
      rhoneControlStep.lowerBound rhoneControlDispatch ≤ fullScaleOptVal rhoneControlDispatch ∧
      fullScaleOptVal rhoneControlDispatch ≤ rhoneControlStep.upperBound rhoneControlDispatch ∧
      0 ≤ rhoneControlStep.gap rhoneControlDispatch ∧
      fullScaleObj rhoneControlDispatch rhoneControlStep.zFeas -
        fullScaleOptVal rhoneControlDispatch ≤
        (rhoneControlStep.gap rhoneControlDispatch / 100) *
          max (rhoneControlStep.upperBound rhoneControlDispatch) 1 :=
  controlOuterStep_performance_guarantee isPhysicalDispatch_rhoneControlDispatch
    (by norm_num) (by norm_num) isControlOuterStep_rhone

/-- Instantiation of `controlOuterStep_bounds` on the Table 1 Rhône cascade. -/
theorem rhoneControlStep_bounds :
    rhoneControlStep.lowerBound rhoneControlDispatch ≤
        tsaOptVal rhoneControlDispatch rhoneClusters ∧
      tsaOptVal rhoneControlDispatch rhoneClusters ≤ fullScaleOptVal rhoneControlDispatch ∧
      fullScaleOptVal rhoneControlDispatch ≤ rhoneControlStep.upperBound rhoneControlDispatch :=
  controlOuterStep_bounds isPhysicalDispatch_rhoneControlDispatch
    (by norm_num) (by norm_num) isControlOuterStep_rhone

/-- Instantiation of `controlOuterStep_certified_eps` with `ε^{\mathrm{thr}} = 1` (`1%`). -/
theorem rhoneControlStep_certified_eps :
    fullScaleObj rhoneControlDispatch rhoneControlStep.zFeas -
        fullScaleOptVal rhoneControlDispatch ≤
        (1 / 100 : ℝ) * max (rhoneControlStep.upperBound rhoneControlDispatch) 1 ∧
      (1 ≤ rhoneControlStep.upperBound rhoneControlDispatch →
        (fullScaleObj rhoneControlDispatch rhoneControlStep.zFeas -
          fullScaleOptVal rhoneControlDispatch) /
          rhoneControlStep.upperBound rhoneControlDispatch ≤ (1 / 100 : ℝ)) :=
  controlOuterStep_certified_eps isPhysicalDispatch_rhoneControlDispatch
    (by norm_num) (by norm_num) isControlOuterStep_rhone
    (by rw [rhoneControlStep_bounds_eq_zero.2.2]; norm_num)

end ControlOuterStepInstance

end Papers.arxiv_2510_11998
