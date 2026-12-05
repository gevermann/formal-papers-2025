module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanrui Gong, James C. Spall,
   "Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids",
   arXiv:2502.11359, https://arxiv.org/abs/2502.11359. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2502_11359.ConstrainedMspsa
public import Papers.arxiv_2502_11359.MicrogridModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Markov Component Availability, Net Present Cost Objective, and Planning Constraints

This module formalizes the two-state continuous-time Markov component availability model, the
Net Present Cost (NPC) objective function, the coordinate-box and lost-load planning constraints,
and the Popova Island planning configurations from Nanrui Gong and James C. Spall,
*"Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids"*
(`arXiv:2502.11359`):

1. **Two-state Markov availability model**: `TwoStateRates`, `availProb`, `unavailProb`,
   `twoStateGenerator`, and `twoStateTransitionMatrix`, proving probability normalization,
   `[0, 1]` bounds, stationarity `π Q = 0`, uniqueness of the stationary distribution, and
   invariance `π (I + Δt Q) = π` under first-order transition steps.
2. **Decision variables and Net Present Cost objective**: `MicrogridVars` equipped with an
   explicit equivalence `microgridVarsEquivEuclidean : MicrogridVars ≃ EuclideanSpace ℝ (Fin 6)`,
   and `MicrogridCostTerms` with `netPresentCost`, exact subsidy-offset decomposition
   `netPresentCost_sub_unsubsidized`, and antitonicity in policy subsidies
   `netPresentCost_anti_subsidy`.
3. **Box and lost-load planning feasibility**: `MicrogridBounds`, `IsBoxFeasible`, and
   `IsPlanningFeasible`, bridging box feasibility to `BoxProjection.extendedBox`, proving
   box-projection feasibility `boxProject_toEuclidean_mem_isBoxFeasible`, and connecting
   `netPresentCost` with `quadraticPenaltyLoss`.
4. **Popova Island planning configurations**: `popovaInitVars`, `popovaWithoutIncentivesVars`,
   `popovaWithIncentivesVars`, and `popovaPlanningBounds`, verifying agreement with
   `popovaInitPoint` and the component specifications of `MicrogridModel`, as well as joint
   planning feasibility across all three configurations.

## Main declarations

- `Papers.arxiv_2502_11359.TwoStateRates`, `Papers.arxiv_2502_11359.availProb`,
  `Papers.arxiv_2502_11359.unavailProb`, `Papers.arxiv_2502_11359.twoStateGenerator`,
  `Papers.arxiv_2502_11359.twoStateTransitionMatrix`: Two-state continuous-time Markov
  component availability model.
- `Papers.arxiv_2502_11359.stationary_vecMul_twoStateGenerator`,
  `Papers.arxiv_2502_11359.stationary_unique_twoStateGenerator`,
  `Papers.arxiv_2502_11359.stationary_vecMul_twoStateTransitionMatrix`: Stationarity, uniqueness,
  and transition invariance of `(P_A, P_U)`.
- `Papers.arxiv_2502_11359.MicrogridVars`, `Papers.arxiv_2502_11359.toEuclidean`,
  `Papers.arxiv_2502_11359.ofEuclidean`,
  `Papers.arxiv_2502_11359.microgridVarsEquivEuclidean`: Six-dimensional microgrid sizing and
  policy incentive decision variables and Euclidean isomorphism.
- `Papers.arxiv_2502_11359.MicrogridCostTerms`, `Papers.arxiv_2502_11359.netPresentCost`,
  `Papers.arxiv_2502_11359.netPresentCost_sub_unsubsidized`,
  `Papers.arxiv_2502_11359.netPresentCost_anti_subsidy`: Net Present Cost objective and subsidy
  comparative statics.
- `Papers.arxiv_2502_11359.MicrogridBounds`, `Papers.arxiv_2502_11359.IsBoxFeasible`,
  `Papers.arxiv_2502_11359.IsPlanningFeasible`,
  `Papers.arxiv_2502_11359.isBoxFeasible_iff_mem_extendedBox`,
  `Papers.arxiv_2502_11359.boxProject_toEuclidean_mem_isBoxFeasible`,
  `Papers.arxiv_2502_11359.quadraticPenaltyLoss_eq_netPresentCost_iff`: Box and lost-load
  feasibility characterizations.
- `Papers.arxiv_2502_11359.popovaInitVars`,
  `Papers.arxiv_2502_11359.popovaWithoutIncentivesVars`,
  `Papers.arxiv_2502_11359.popovaWithIncentivesVars`,
  `Papers.arxiv_2502_11359.popovaPlanningBounds`,
  `Papers.arxiv_2502_11359.popova_all_configs_isPlanningFeasible`: Popova Island planning
  vectors and joint feasibility verification.

## Source correspondence

Anchored to `raymondpaper.tex`:

- Section II.F, Equations (3)–(4): `TwoStateRates`, `availProb`, `unavailProb`,
  `twoStateGenerator`, `twoStateTransitionMatrix`, `availProb_add_unavailProb_eq_one`,
  `availProb_mem_Icc_zero_one`, `unavailProb_mem_Icc_zero_one`,
  `stationary_vecMul_twoStateGenerator`, `stationary_unique_twoStateGenerator`,
  `stationary_vecMul_twoStateTransitionMatrix`.
- Section II.G, Equations (5)–(10): `MicrogridVars`, `MicrogridCostTerms`, `netPresentCost`,
  `netPresentCost_sub_unsubsidized`, `netPresentCost_anti_subsidy`, `MicrogridBounds`,
  `IsBoxFeasible`, `IsPlanningFeasible`, `isBoxFeasible_iff_mem_extendedBox`,
  `boxProject_toEuclidean_mem_isBoxFeasible`, `quadraticPenaltyLoss_eq_netPresentCost_iff`.
- Section IV and Section V, Table 1: `popovaInitVars`, `popovaWithoutIncentivesVars`,
  `popovaWithIncentivesVars`, `popovaPlanningBounds`, `popova_all_configs_isPlanningFeasible`.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2502_11359

/-! ### Two-State Continuous-Time Markov Reliability Model -/

/-- Transition rates of a two-state continuous-time Markov component reliability model:
failure rate $\lambda$ (transitions from available state `0` to unavailable state `1`) and
repair rate $\mu$ (transitions from unavailable state `1` to available state `0`). -/
@[ext]
structure TwoStateRates where
  /-- Component failure rate $\lambda$ (1/h). -/
  failureRate : ℝ
  /-- Component repair rate $\mu$ (1/h). -/
  repairRate : ℝ

/-- Stationary probability of component availability $P_A = \mu / (\lambda + \mu)$. -/
def availProb (r : TwoStateRates) : ℝ :=
  r.repairRate / (r.failureRate + r.repairRate)

/-- Definitional unfolding of `availProb`. -/
theorem availProb_def (r : TwoStateRates) :
    availProb r = r.repairRate / (r.failureRate + r.repairRate) := rfl

/-- Stationary probability of component unavailability $P_U = \lambda / (\lambda + \mu)$. -/
def unavailProb (r : TwoStateRates) : ℝ :=
  r.failureRate / (r.failureRate + r.repairRate)

/-- Definitional unfolding of `unavailProb`. -/
theorem unavailProb_def (r : TwoStateRates) :
    unavailProb r = r.failureRate / (r.failureRate + r.repairRate) := rfl

/-- Infinitesimal generator matrix `Q = ![![-λ, λ], ![μ, -μ]]` on states `{0 (available),
1 (unavailable)}`. -/
def twoStateGenerator (r : TwoStateRates) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-r.failureRate, r.failureRate], ![r.repairRate, -r.repairRate]]

/-- Definitional unfolding of `twoStateGenerator`. -/
theorem twoStateGenerator_def (r : TwoStateRates) :
    twoStateGenerator r = ![![-r.failureRate, r.failureRate], ![r.repairRate, -r.repairRate]] :=
  rfl

/-- First-order discrete-time transition matrix `P(dt) = I + dt • Q` over time step `dt`. -/
def twoStateTransitionMatrix (r : TwoStateRates) (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + dt • twoStateGenerator r

/-- Definitional unfolding of `twoStateTransitionMatrix`. -/
theorem twoStateTransitionMatrix_def (r : TwoStateRates) (dt : ℝ) :
    twoStateTransitionMatrix r dt = 1 + dt • twoStateGenerator r := rfl

/-- Whenever `failureRate + repairRate ≠ 0`, the stationary availability and unavailability
probabilities sum to `1`. -/
theorem availProb_add_unavailProb_eq_one {r : TwoStateRates}
    (hne : r.failureRate + r.repairRate ≠ 0) :
    availProb r + unavailProb r = 1 := by
  rw [availProb_def, unavailProb_def, ← add_div, add_comm, div_self hne]

/-- For nonnegative failure and repair rates with `0 < failureRate + repairRate`, the stationary
availability probability `availProb r` lies in `[0, 1]`. -/
theorem availProb_mem_Icc_zero_one {r : TwoStateRates}
    (hlam : 0 ≤ r.failureRate) (hmu : 0 ≤ r.repairRate)
    (hsum : 0 < r.failureRate + r.repairRate) :
    availProb r ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, availProb_def]
  exact ⟨div_nonneg hmu hsum.le, (div_le_one hsum).mpr (by linarith)⟩

/-- For nonnegative failure and repair rates with `0 < failureRate + repairRate`, the stationary
unavailability probability `unavailProb r` lies in `[0, 1]`. -/
theorem unavailProb_mem_Icc_zero_one {r : TwoStateRates}
    (hlam : 0 ≤ r.failureRate) (hmu : 0 ≤ r.repairRate)
    (hsum : 0 < r.failureRate + r.repairRate) :
    unavailProb r ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, unavailProb_def]
  exact ⟨div_nonneg hlam hsum.le, (div_le_one hsum).mpr (by linarith)⟩

/-- The row vector `![availProb r, unavailProb r]` satisfies the continuous-time stationarity
equation `π Q = 0` for `twoStateGenerator r`. -/
theorem stationary_vecMul_twoStateGenerator (r : TwoStateRates) :
    Matrix.vecMul ![availProb r, unavailProb r] (twoStateGenerator r) = 0 := by
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoStateGenerator_def, availProb_def,
      unavailProb_def] <;>
    ring

/-- Uniqueness of the stationary probability distribution of `twoStateGenerator r`: any vector `π`
satisfying `π Q = 0` and `π 0 + π 1 = 1` when `failureRate + repairRate ≠ 0` equals
`(availProb r, unavailProb r)`. -/
theorem stationary_unique_twoStateGenerator {r : TwoStateRates} {π : Fin 2 → ℝ}
    (hstat : Matrix.vecMul π (twoStateGenerator r) = 0)
    (hsum1 : π 0 + π 1 = 1) (hne : r.failureRate + r.repairRate ≠ 0) :
    π 0 = availProb r ∧ π 1 = unavailProb r := by
  have h0 : π 0 * (-r.failureRate) + π 1 * r.repairRate = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoStateGenerator_def] using
      congr_fun hstat 0
  have hpi1 : π 1 = 1 - π 0 := by linarith
  have hpi0_mul : π 0 * (r.failureRate + r.repairRate) = r.repairRate := by
    rw [hpi1] at h0
    linarith
  have hpi0 : π 0 = availProb r := by
    rw [availProb_def, eq_div_iff hne]
    exact hpi0_mul
  refine ⟨hpi0, ?_⟩
  rw [hpi1, hpi0, availProb_def, unavailProb_def]
  field_simp [hne]
  ring

/-- The stationary distribution `![availProb r, unavailProb r]` is invariant under multiplication
by `twoStateTransitionMatrix r dt = 1 + dt • twoStateGenerator r`. -/
theorem stationary_vecMul_twoStateTransitionMatrix (r : TwoStateRates) (dt : ℝ) :
    Matrix.vecMul ![availProb r, unavailProb r] (twoStateTransitionMatrix r dt) =
      ![availProb r, unavailProb r] := by
  rw [twoStateTransitionMatrix_def, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul,
    stationary_vecMul_twoStateGenerator, smul_zero, add_zero]

/-- Concrete physical transition rates for a microgrid generator unit with failure rate
`λ = 0.01` h⁻¹ (mean time to failure 100 h) and repair rate `μ = 0.1` h⁻¹ (mean time to repair
10 h). -/
def sampleTwoStateRates : TwoStateRates where
  failureRate := 1 / 100
  repairRate := 1 / 10

/-- Stationary availability and unavailability probabilities for `sampleTwoStateRates` equal
`10 / 11` and `1 / 11`, respectively. -/
theorem sampleTwoStateRates_probs :
    availProb sampleTwoStateRates = 10 / 11 ∧
      unavailProb sampleTwoStateRates = 1 / 11 := by
  simp only [availProb_def, unavailProb_def, sampleTwoStateRates]
  norm_num

/-! ### Microgrid Decision Variables and Net Present Cost Objective -/

/-- Six-dimensional decision vector `(P_PV, P_WT, E_BSS, P_MT, T_rp, T_er)` for joint microgrid
component sizing and low-emissions policy incentive optimization. -/
@[ext]
structure MicrogridVars where
  /-- Photovoltaic array rated power capacity (kW). -/
  pvCap : ℝ
  /-- Wind turbine rated power capacity (kW). -/
  wtCap : ℝ
  /-- Battery energy storage maximum capacity (kWh). -/
  bssCap : ℝ
  /-- Backup microturbine rated power capacity (kW). -/
  mtCap : ℝ
  /-- Renewable energy penetration subsidy threshold `T_rp`. -/
  renThreshold : ℝ
  /-- Carbon emissions reduction subsidy threshold `T_er`. -/
  emThreshold : ℝ

/-- Embed `MicrogridVars` into `EuclideanSpace ℝ (Fin 6)` in the canonical coordinate order
`[pvCap, wtCap, bssCap, mtCap, renThreshold, emThreshold]`. -/
def toEuclidean (x : MicrogridVars) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![x.pvCap, x.wtCap, x.bssCap, x.mtCap, x.renThreshold, x.emThreshold]

/-- Definitional unfolding of `toEuclidean`. -/
theorem toEuclidean_def (x : MicrogridVars) :
    toEuclidean x =
      WithLp.toLp 2 ![x.pvCap, x.wtCap, x.bssCap, x.mtCap, x.renThreshold, x.emThreshold] := rfl

/-- Coordinate `0` of `toEuclidean x` is `x.pvCap`. -/
@[simp]
theorem toEuclidean_apply_zero (x : MicrogridVars) : toEuclidean x 0 = x.pvCap := rfl

/-- Coordinate `1` of `toEuclidean x` is `x.wtCap`. -/
@[simp]
theorem toEuclidean_apply_one (x : MicrogridVars) : toEuclidean x 1 = x.wtCap := rfl

/-- Coordinate `2` of `toEuclidean x` is `x.bssCap`. -/
@[simp]
theorem toEuclidean_apply_two (x : MicrogridVars) : toEuclidean x 2 = x.bssCap := rfl

/-- Coordinate `3` of `toEuclidean x` is `x.mtCap`. -/
@[simp]
theorem toEuclidean_apply_three (x : MicrogridVars) : toEuclidean x 3 = x.mtCap := rfl

/-- Coordinate `4` of `toEuclidean x` is `x.renThreshold`. -/
@[simp]
theorem toEuclidean_apply_four (x : MicrogridVars) : toEuclidean x 4 = x.renThreshold := rfl

/-- Coordinate `5` of `toEuclidean x` is `x.emThreshold`. -/
@[simp]
theorem toEuclidean_apply_five (x : MicrogridVars) : toEuclidean x 5 = x.emThreshold := rfl

/-- Reconstruct `MicrogridVars` from a six-dimensional Euclidean vector. -/
def ofEuclidean (v : EuclideanSpace ℝ (Fin 6)) : MicrogridVars where
  pvCap := v 0
  wtCap := v 1
  bssCap := v 2
  mtCap := v 3
  renThreshold := v 4
  emThreshold := v 5

/-- Definitional unfolding of `ofEuclidean`. -/
theorem ofEuclidean_def (v : EuclideanSpace ℝ (Fin 6)) :
    ofEuclidean v = ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩ := rfl

/-- Left inverse property `ofEuclidean (toEuclidean x) = x`. -/
@[simp]
theorem ofEuclidean_toEuclidean (x : MicrogridVars) :
    ofEuclidean (toEuclidean x) = x := by
  ext <;> rfl

/-- Right inverse property `toEuclidean (ofEuclidean v) = v`. -/
@[simp]
theorem toEuclidean_ofEuclidean (v : EuclideanSpace ℝ (Fin 6)) :
    toEuclidean (ofEuclidean v) = v := by
  ext i
  fin_cases i <;> rfl

/-- Canonical equivalence between `MicrogridVars` and `EuclideanSpace ℝ (Fin 6)`. -/
def microgridVarsEquivEuclidean : MicrogridVars ≃ EuclideanSpace ℝ (Fin 6) where
  toFun := toEuclidean
  invFun := ofEuclidean
  left_inv := ofEuclidean_toEuclidean
  right_inv := toEuclidean_ofEuclidean

/-- Economic cost, subsidy, and capital-recovery components entering the Net Present Cost (NPC)
objective of a hybrid microgrid. -/
@[ext]
structure MicrogridCostTerms where
  /-- Total capital expenditure $\sum \mathrm{CAPEX}_i$ (USD). -/
  totalCapex : ℝ
  /-- Total operational and maintenance expenditure $\sum \mathrm{OPEX}_i$ (USD). -/
  totalOpex : ℝ
  /-- Carbon tax expenditure $C_{\mathrm{tax}}$ (USD). -/
  carbonTax : ℝ
  /-- Microturbine fuel cost $C_{\mathrm{fuel}}$ (USD). -/
  fuelCost : ℝ
  /-- Value of lost load cost $C_{\mathrm{voll}}$ (USD). -/
  vollCost : ℝ
  /-- Renewable energy penetration subsidy $I_{\mathrm{rp}}$ (USD). -/
  renSubsidy : ℝ
  /-- Carbon emissions reduction subsidy $I_{\mathrm{er}}$ (USD). -/
  emSubsidy : ℝ
  /-- Capital recovery factor $\mathrm{CRF}$. -/
  crf : ℝ

/-- Net Present Cost (USD):
`NPC = (totalCapex + totalOpex + carbonTax + fuelCost + vollCost - renSubsidy - emSubsidy) * crf`.
-/
def netPresentCost (c : MicrogridCostTerms) : ℝ :=
  (c.totalCapex + c.totalOpex + c.carbonTax + c.fuelCost + c.vollCost -
    c.renSubsidy - c.emSubsidy) * c.crf

/-- Definitional unfolding of `netPresentCost`. -/
theorem netPresentCost_def (c : MicrogridCostTerms) :
    netPresentCost c =
      (c.totalCapex + c.totalOpex + c.carbonTax + c.fuelCost + c.vollCost -
        c.renSubsidy - c.emSubsidy) * c.crf := rfl

/-- Difference between the subsidized Net Present Cost and the unsubsidized baseline
(`renSubsidy = 0`, `emSubsidy = 0`) equals `-((renSubsidy + emSubsidy) * crf)`. -/
theorem netPresentCost_sub_unsubsidized (c : MicrogridCostTerms) :
    netPresentCost c - netPresentCost { c with renSubsidy := 0, emSubsidy := 0 } =
      -((c.renSubsidy + c.emSubsidy) * c.crf) := by
  simp only [netPresentCost_def]
  ring

/-- For positive capital recovery factor `0 < c.crf`, `netPresentCost` is monotone nonincreasing
with respect to both the renewable penetration subsidy and the carbon emissions reduction
subsidy. -/
theorem netPresentCost_anti_subsidy (c : MicrogridCostTerms) {sRp sEr : ℝ}
    (hcrf : 0 < c.crf) (hRp : c.renSubsidy ≤ sRp) (hEr : c.emSubsidy ≤ sEr) :
    netPresentCost { c with renSubsidy := sRp, emSubsidy := sEr } ≤ netPresentCost c := by
  simp only [netPresentCost_def]
  exact mul_le_mul_of_nonneg_right (by linarith) hcrf.le

/-- Concrete non-degenerate microgrid cost breakdown for evaluating `netPresentCost` and subsidy
offsets. -/
def sampleCostTerms : MicrogridCostTerms where
  totalCapex := 2500000
  totalOpex := 120000
  carbonTax := 45000
  fuelCost := 180000
  vollCost := 5000
  renSubsidy := 300000
  emSubsidy := 10000
  crf := 8 / 100

/-- Exact Net Present Cost evaluation on `sampleCostTerms` (`2,540,000 * 0.08 = 203,200` USD). -/
theorem sampleCostTerms_netPresentCost :
    netPresentCost sampleCostTerms = 203200 := by
  simp only [netPresentCost_def, sampleCostTerms]
  norm_num

/-! ### Box and Lost-Load Planning Constraints -/

/-- Coordinate box bounds `[lo, hi]` on the six decision variables together with the maximum
allowable annual hours of lost load `maxLostLoadHours` ($h_{\max}$). -/
@[ext]
structure MicrogridBounds where
  /-- Coordinatewise lower bounds on `(P_PV, P_WT, E_BSS, P_MT, T_rp, T_er)`. -/
  lo : Fin 6 → ℝ
  /-- Coordinatewise upper bounds on `(P_PV, P_WT, E_BSS, P_MT, T_rp, T_er)`. -/
  hi : Fin 6 → ℝ
  /-- Maximum allowable annual hours of lost load $h_{\max}$ (h). -/
  maxLostLoadHours : ℝ

/-- Coordinate-box feasibility `lo i ≤ (toEuclidean x) i ≤ hi i` across all six decision
coordinates. -/
def IsBoxFeasible (b : MicrogridBounds) (x : MicrogridVars) : Prop :=
  ∀ i : Fin 6, b.lo i ≤ toEuclidean x i ∧ toEuclidean x i ≤ b.hi i

/-- Definitional unfolding of `IsBoxFeasible`. -/
theorem isBoxFeasible_def (b : MicrogridBounds) (x : MicrogridVars) :
    IsBoxFeasible b x = ∀ i : Fin 6, b.lo i ≤ toEuclidean x i ∧ toEuclidean x i ≤ b.hi i := rfl

/-- Full microgrid planning feasibility: coordinate-box feasibility `IsBoxFeasible b x`
together with the annual lost-load reliability bound `hll ≤ b.maxLostLoadHours`. -/
def IsPlanningFeasible (b : MicrogridBounds) (x : MicrogridVars) (hll : ℝ) : Prop :=
  IsBoxFeasible b x ∧ hll ≤ b.maxLostLoadHours

/-- Definitional unfolding of `IsPlanningFeasible`. -/
theorem isPlanningFeasible_def (b : MicrogridBounds) (x : MicrogridVars) (hll : ℝ) :
    IsPlanningFeasible b x hll = (IsBoxFeasible b x ∧ hll ≤ b.maxLostLoadHours) := rfl

/-- `IsBoxFeasible b x` holds if and only if `toEuclidean x` belongs to the closed coordinate
hyperrectangle `BoxProjection.extendedBox` induced by `(b.lo, b.hi)`. -/
theorem isBoxFeasible_iff_mem_extendedBox (b : MicrogridBounds) (x : MicrogridVars) :
    IsBoxFeasible b x ↔
      toEuclidean x ∈
        BoxProjection.extendedBox (fun i ↦ (b.lo i : EReal)) (fun i ↦ (b.hi i : EReal)) := by
  simp only [isBoxFeasible_def, BoxProjection.mem_extendedBox_iff,
    BoxProjection.mem_extendedScalarInterval_iff, EReal.coe_le_coe_iff]

/-- Euclidean box projection `boxProject b.lo b.hi (toEuclidean x)` always maps into the
box-feasible region `IsBoxFeasible b` whenever `∀ i, b.lo i ≤ b.hi i`. -/
theorem boxProject_toEuclidean_mem_isBoxFeasible {b : MicrogridBounds}
    (hle : ∀ i : Fin 6, b.lo i ≤ b.hi i) (x : MicrogridVars) :
    IsBoxFeasible b (ofEuclidean (boxProject b.lo b.hi (toEuclidean x))) := by
  intro i
  rw [toEuclidean_ofEuclidean]
  exact boxProject_mem hle (toEuclidean x) i

/-- For `r > 0` and a box-feasible configuration `IsBoxFeasible b x`, the quadratic exterior
penalty loss equals `netPresentCost c` if and only if `IsPlanningFeasible b x hll` holds. -/
theorem quadraticPenaltyLoss_eq_netPresentCost_iff (b : MicrogridBounds)
    (c : MicrogridCostTerms) (x : MicrogridVars) (hll : ℝ) {r : ℝ} (hr : 0 < r)
    (hbox : IsBoxFeasible b x) :
    quadraticPenaltyLoss (netPresentCost c) hll b.maxLostLoadHours r = netPresentCost c ↔
      IsPlanningFeasible b x hll := by
  rw [quadraticPenaltyLoss_eq_npc_iff (netPresentCost c) hll b.maxLostLoadHours hr,
    isPlanningFeasible_def]
  exact ⟨fun hhll ↦ ⟨hbox, hhll⟩, fun h ↦ h.2⟩

/-- Concrete non-degenerate microgrid planning bounds with strictly positive lower capacity
bounds and a 0.5% annual lost-load tolerance (`43.8` h/yr). -/
def samplePlanningBounds : MicrogridBounds where
  lo := ![100, 50, 200, 500, 0, 0]
  hi := ![8000, 8000, 8000, 8000, 1 / 2, 1 / 2]
  maxLostLoadHours := 438 / 10

/-- `samplePlanningBounds` has nonempty coordinate intervals and positive lost-load allowance. -/
theorem samplePlanningBounds_valid :
    (∀ i : Fin 6, samplePlanningBounds.lo i ≤ samplePlanningBounds.hi i) ∧
      0 < samplePlanningBounds.maxLostLoadHours := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [samplePlanningBounds] <;> norm_num
  · simp [samplePlanningBounds]

/-! ### Popova Island Planning Configurations -/

/-- Popova Island planning bounds: component capacities in `[0, 10000]` (matching the midpoint
initialization `[5000, 5000, 5000, 5000]`), policy incentive thresholds in `[0, 1]`, and a
1% annual lost-load reliability allowance (`87.6` h out of `8760` h/yr). -/
def popovaPlanningBounds : MicrogridBounds where
  lo := ![0, 0, 0, 0, 0, 0]
  hi := ![10000, 10000, 10000, 10000, 1, 1]
  maxLostLoadHours := 876 / 10

/-- Initial decision vector `θ̂_0 = [5000, 5000, 5000, 5000, 0, 0]^T` for the Popova Island
case study. -/
def popovaInitVars : MicrogridVars where
  pvCap := 5000
  wtCap := 5000
  bssCap := 5000
  mtCap := 5000
  renThreshold := 0
  emThreshold := 0

/-- `toEuclidean popovaInitVars` coincides with `popovaInitPoint` from `ConstrainedMspsa`. -/
theorem toEuclidean_popovaInitVars :
    toEuclidean popovaInitVars = popovaInitPoint := by
  ext i
  fin_cases i <;> rfl

/-- Popova Island optimized configuration without policy incentives
(`PV = 1380` kW, `WT = 103` kW, `BSS = 3064` kWh, `MT = 2962` kW, `T_rp = 0`, `T_er = 0`). -/
def popovaWithoutIncentivesVars : MicrogridVars where
  pvCap := 1380
  wtCap := 103
  bssCap := 3064
  mtCap := 2962
  renThreshold := 0
  emThreshold := 0

/-- Popova Island optimized configuration with low-emissions policy incentives
(`PV = 1686` kW, `WT = 1077` kW, `BSS = 1783` kWh, `MT = 1756` kW, `T_rp = 0.221`,
`T_er = 0.069`). -/
def popovaWithIncentivesVars : MicrogridVars where
  pvCap := 1686
  wtCap := 1077
  bssCap := 1783
  mtCap := 1756
  renThreshold := 221 / 1000
  emThreshold := 69 / 1000

/-- The photovoltaic capacity of `popovaWithIncentivesVars` matches the Standard Test
Conditions rated output of `popovaPvSpec` (`1686` kW). -/
theorem popovaWithIncentivesVars_pvCap_eq_stc :
    pvPower popovaPvSpec 1 25 = popovaWithIncentivesVars.pvCap := by
  rw [popovaPvSpec_at_stc]
  rfl

/-- `popovaInitVars` satisfies `IsPlanningFeasible popovaPlanningBounds` whenever
`hll ≤ popovaPlanningBounds.maxLostLoadHours`. -/
theorem popovaInitVars_isPlanningFeasible {hll : ℝ}
    (hhll : hll ≤ popovaPlanningBounds.maxLostLoadHours) :
    IsPlanningFeasible popovaPlanningBounds popovaInitVars hll := by
  refine ⟨fun i ↦ ?_, hhll⟩
  fin_cases i <;> simp [popovaPlanningBounds, popovaInitVars] <;> norm_num

/-- `popovaWithoutIncentivesVars` satisfies `IsPlanningFeasible popovaPlanningBounds` whenever
`hll ≤ popovaPlanningBounds.maxLostLoadHours`. -/
theorem popovaWithoutIncentivesVars_isPlanningFeasible {hll : ℝ}
    (hhll : hll ≤ popovaPlanningBounds.maxLostLoadHours) :
    IsPlanningFeasible popovaPlanningBounds popovaWithoutIncentivesVars hll := by
  refine ⟨fun i ↦ ?_, hhll⟩
  fin_cases i <;> simp [popovaPlanningBounds, popovaWithoutIncentivesVars] <;> norm_num

/-- `popovaWithIncentivesVars` satisfies `IsPlanningFeasible popovaPlanningBounds` whenever
`hll ≤ popovaPlanningBounds.maxLostLoadHours`. -/
theorem popovaWithIncentivesVars_isPlanningFeasible {hll : ℝ}
    (hhll : hll ≤ popovaPlanningBounds.maxLostLoadHours) :
    IsPlanningFeasible popovaPlanningBounds popovaWithIncentivesVars hll := by
  refine ⟨fun i ↦ ?_, hhll⟩
  fin_cases i <;> simp [popovaPlanningBounds, popovaWithIncentivesVars] <;> norm_num

/-- All three Popova Island configurations (`popovaInitVars`, `popovaWithoutIncentivesVars`,
and `popovaWithIncentivesVars`) are jointly `IsPlanningFeasible` under `popovaPlanningBounds`
whenever `hll ≤ popovaPlanningBounds.maxLostLoadHours`. -/
theorem popova_all_configs_isPlanningFeasible {hll : ℝ}
    (hhll : hll ≤ popovaPlanningBounds.maxLostLoadHours) :
    IsPlanningFeasible popovaPlanningBounds popovaInitVars hll ∧
      IsPlanningFeasible popovaPlanningBounds popovaWithoutIncentivesVars hll ∧
      IsPlanningFeasible popovaPlanningBounds popovaWithIncentivesVars hll :=
  ⟨popovaInitVars_isPlanningFeasible hhll,
    popovaWithoutIncentivesVars_isPlanningFeasible hhll,
    popovaWithIncentivesVars_isPlanningFeasible hhll⟩

end Papers.arxiv_2502_11359

end

end
