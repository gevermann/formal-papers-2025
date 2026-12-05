module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujun Huang, Marius Furter, Gioele Zardini,
   "On Composable and Parametric Uncertainty in Systems Co-Design", arXiv:2504.02766 (v1),
   https://arxiv.org/abs/2504.02766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2504_02766.Parameterized

/-!
# Uncertain Task-Driven UAV Co-Design Case Study (`arXiv:2504.02766v1`, Section 4)

This module formalizes Section 4 (`chapters/example.tex`) of
*On Composable and Parametric Uncertainty in Systems Co-Design* (`arXiv:2504.02766v1`), including
the co-design decomposition diagrams (`pics/uav-dp-composition-combined.pdf` and
`pics/parameterized-uncertainty-uav-composition.pdf`), Table 1,
and Table 2:
- **Atomic component design problems**:
  - `TaskProfile` (`missions`, `distance`, `frequency`) and `taskManagementDP` / `taskDemandDP`.
  - `perceptionDP`: velocity-dependent perception power demand.
  - `Actuator` (`a1`, `a2`, `a3`) with exact Table 1 parameters (`mass`, `cost`, `maxVelocity`,
    `nominalP0`, `nominalP1`), quadratic power model `P ≥ p0 + p1 * F ^ 2`, and post-observation
    free choice `actuatorChoiceDP` (`\bar{\vee}`).
  - `BatteryTech` (`NiMH`, `NiH2`, `LCO`, `LMO`, `NiCad`, `SLA`, `LiPo`, `LFP`) with exact
    Table 2 parameters (`energyDensity`, `specificCost`, `nominalCycles`) and replacement-aware
    `batteryDP`.
  - Arithmetic interconnection blocks (`dpAdd`, `dpMul`, `dpGravity`) and routing DPs.
- **Compositional closed-loop UAV assembly**:
  - `uavOpenLoopDP` built from the subsystem DPs via `DesignProblem.series` and
    `DesignProblem.parallel`, and `uavClosedLoopDP` obtained via `DesignProblem.trace` on the
    self-weight feedback loop.
- **Pareto trade-offs and uncertain parameterized UAV kernel**:
  - `uav_actuator_pareto_tradeoff`: exact Pareto crossover between actuators `a1` and `a2` as lift
    increases.
  - `uavClosedLoopDP_feasible_witness`: concrete positive closed-loop feasibility witness.
  - `uavUncertainKernel`: concrete Markov kernel `BatteryTech ⇝ DesignProblem ℝ≥0 (ℝ≥0 × ℝ≥0)`
    (`\label{fig:uav-dp-composition-uncertain}`, `example.tex:115`) demonstrating pre-sampling
    battery selection, post-sampling actuator selection, and `0 < successProb < 1`.

## Main declarations

- `Papers.arxiv_2504_02766.Actuator`, `Papers.arxiv_2504_02766.actuatorDP`,
  `Papers.arxiv_2504_02766.actuatorChoiceDP`
- `Papers.arxiv_2504_02766.BatteryTech`, `Papers.arxiv_2504_02766.batteryDP`
- `Papers.arxiv_2504_02766.TaskProfile`, `Papers.arxiv_2504_02766.taskManagementDP`,
  `Papers.arxiv_2504_02766.taskDemandDP`
- `Papers.arxiv_2504_02766.dpAdd`, `Papers.arxiv_2504_02766.dpMul`,
  `Papers.arxiv_2504_02766.dpGravity`, `Papers.arxiv_2504_02766.perceptionDP`
- `Papers.arxiv_2504_02766.uavOpenLoopDP`, `Papers.arxiv_2504_02766.uavClosedLoopDP`
- `Papers.arxiv_2504_02766.uav_actuator_pareto_tradeoff`,
  `Papers.arxiv_2504_02766.uavClosedLoopDP_feasible_witness`,
  `Papers.arxiv_2504_02766.uavUncertainKernel`,
  `Papers.arxiv_2504_02766.uavUncertainKernel_strict_successProb`

## Source correspondence

Compiled source `chapters/example.tex` (`arXiv:2504.02766v1`):
- Section 4.1: `TaskProfile`, `taskManagementDP`, `perceptionDP`,
  `Actuator`, `actuatorDP`, `actuatorChoiceDP`, `BatteryTech`, `batteryDP`, `dpAdd`, `dpMul`,
  `dpGravity`, `uavOpenLoopDP`, `uavClosedLoopDP`, `uav_actuator_pareto_tradeoff`,
  `uavClosedLoopDP_feasible_witness`.
- Section 4.2:
  `taskDemandDP`, `uavTaskDrivenDP`, `uavUncertainKernel`, `uavUncertainKernel_strict_successProb`.

## Formalization Notes

None in Section 4 (`chapters/example.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02766

open MeasureTheory MeasurableSpace Order ProbabilityTheory Set

section ArithmeticBuildingBlocks

/-- Addition design problem: `((f₁, f₂), r)` is feasible iff
`f₁ + f₂ ≤ r`. -/
def dpAdd : DesignProblem (NNReal × NNReal) NNReal where
  carrier := { pr | pr.1.1 + pr.1.2 ≤ pr.2 }
  upper' := by
    rintro ⟨f₁, f₂⟩ ⟨f₁', f₂'⟩ r r' ⟨hf₁, hf₂⟩ hr hle
    exact (add_le_add hf₁ hf₂).trans (hle.trans hr)

@[simp]
theorem mem_dpAdd {f₁ f₂ r : NNReal} : ((f₁, f₂), r) ∈ dpAdd ↔ f₁ + f₂ ≤ r :=
  Iff.rfl

/-- Multiplication design problem: `((f₁, f₂), r)` is feasible
iff `f₁ * f₂ ≤ r`. -/
def dpMul : DesignProblem (NNReal × NNReal) NNReal where
  carrier := { pr | pr.1.1 * pr.1.2 ≤ pr.2 }
  upper' := by
    rintro ⟨f₁, f₂⟩ ⟨f₁', f₂'⟩ r r' ⟨hf₁, hf₂⟩ hr hle
    exact (mul_le_mul' hf₁ hf₂).trans (hle.trans hr)

@[simp]
theorem mem_dpMul {f₁ f₂ r : NNReal} : ((f₁, f₂), r) ∈ dpMul ↔ f₁ * f₂ ≤ r :=
  Iff.rfl

/-- Gravitational conversion design problem (`g` block in `\label{fig:uav-dp-composition}`):
`(mass, lift)` is feasible iff `g * mass ≤ lift`. -/
def dpGravity (g : NNReal) : DesignProblem NNReal NNReal where
  carrier := { pr | g * pr.1 ≤ pr.2 }
  upper' := by
    intro m₁ m₂ F₁ F₂ hm hF hle
    exact (mul_le_mul_of_nonneg_left hm zero_le).trans (hle.trans hF)

@[simp]
theorem mem_dpGravity {g m F : NNReal} : (m, F) ∈ dpGravity g ↔ g * m ≤ F :=
  Iff.rfl

/-- Diagonal duplication design problem `P → P × P`: `(p, (q₁, q₂))` is feasible iff
`p ≤ q₁ ∧ p ≤ q₂`. -/
def dpDup (P : Type*) [PartialOrder P] : DesignProblem P (P × P) where
  carrier := { pr | pr.1 ≤ pr.2.1 ∧ pr.1 ≤ pr.2.2 }
  upper' := fun _ _ _ _ hp hq ⟨h1, h2⟩ ↦ ⟨hp.trans (h1.trans hq.1), hp.trans (h2.trans hq.2)⟩

@[simp]
theorem mem_dpDup {P : Type*} [PartialOrder P] {p q₁ q₂ : P} :
    (p, (q₁, q₂)) ∈ dpDup P ↔ p ≤ q₁ ∧ p ≤ q₂ :=
  Iff.rfl

/-- Left unit insertion design problem `P → Unit × P`: `(p, ((), r))` is feasible iff `p ≤ r`. -/
def dpUnitLeft (P : Type*) [PartialOrder P] : DesignProblem P (Unit × P) where
  carrier := { pr | pr.1 ≤ pr.2.2 }
  upper' := fun _ _ _ _ hp hr hle ↦ hp.trans (hle.trans hr.2)

@[simp]
theorem mem_dpUnitLeft {P : Type*} [PartialOrder P] {p r : P} :
    (p, ((), r)) ∈ dpUnitLeft P ↔ p ≤ r :=
  Iff.rfl

end ArithmeticBuildingBlocks

section Subsystems

/-- Mission task profile (`example.tex:33`): number of delivery missions, distance coverage, and
mission frequency, ordered componentwise. -/
@[ext]
structure TaskProfile where
  /-- Number of delivery missions required over lifetime. -/
  missions : NNReal
  /-- Distance coverage per mission. -/
  distance : NNReal
  /-- Mission frequency. -/
  frequency : NNReal

instance : PartialOrder TaskProfile where
  le a b := a.missions ≤ b.missions ∧ a.distance ≤ b.distance ∧ a.frequency ≤ b.frequency
  le_refl a := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  le_antisymm a b h1 h2 := by
    ext
    · exact le_antisymm h1.1 h2.1
    · exact le_antisymm h1.2.1 h2.2.1
    · exact le_antisymm h1.2.2 h2.2.2

/-- Task management subsystem (`example.tex:40-41`): maps a `TaskProfile` to required
`(number of missions, endurance, velocity)`. -/
def taskManagementDP : DesignProblem TaskProfile (NNReal × NNReal × NNReal) where
  carrier := { pr |
    pr.1.missions ≤ pr.2.1 ∧
    pr.1.distance ≤ pr.2.2.1 * pr.2.2.2 ∧
    pr.1.distance * pr.1.frequency ≤ pr.2.2.2 }
  upper' := by
    rintro tp₁ tp₂ ⟨n₁, e₁, v₁⟩ ⟨n₂, e₂, v₂⟩ htp ⟨hn, he, hv⟩ ⟨h1, h2, h3⟩
    refine ⟨htp.1.trans (h1.trans hn), ?_, ?_⟩
    · exact htp.2.1.trans (h2.trans (mul_le_mul' he hv))
    · exact (mul_le_mul' htp.2.1 htp.2.2).trans (h3.trans hv)

@[simp]
theorem mem_taskManagementDP {tp : TaskProfile} {n e v : NNReal} :
    (tp, (n, e, v)) ∈ taskManagementDP ↔
      tp.missions ≤ n ∧ tp.distance ≤ e * v ∧ tp.distance * tp.frequency ≤ v :=
  Iff.rfl

/-- Task demand source `d_task` (`example.tex:106`):
provides no functionalities (`Unit`) and requires task profile `tp`. -/
def taskDemandDP (tp : TaskProfile) : DesignProblem Unit TaskProfile where
  carrier := { pr | tp ≤ pr.2 }
  upper' := fun _ _ _ _ _ hr hle ↦ hle.trans hr

@[simp]
theorem mem_taskDemandDP {tp tp' : TaskProfile} : ((), tp') ∈ taskDemandDP tp ↔ tp ≤ tp' :=
  Iff.rfl

/-- Perception subsystem (`example.tex:42-44`): consumes power `P ≥ alpha + beta * v ^ 2`
increasing monotonically with velocity `v`. -/
def perceptionDP (alpha beta : NNReal) : DesignProblem NNReal NNReal where
  carrier := { pr | alpha + beta * pr.1 ^ 2 ≤ pr.2 }
  upper' := by
    intro v₁ v₂ P₁ P₂ hv hP hle
    have hsq : v₂ ^ 2 ≤ v₁ ^ 2 := pow_le_pow_left' hv 2
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hsq zero_le) alpha).trans (hle.trans hP)

@[simp]
theorem mem_perceptionDP {alpha beta v P : NNReal} :
    (v, P) ∈ perceptionDP alpha beta ↔ alpha + beta * v ^ 2 ≤ P :=
  Iff.rfl

/-- Three candidate UAV actuators from Table 1 (`\label{tab:param-actuators}`,
`example.tex:54-67`). -/
inductive Actuator where
  | a1
  | a2
  | a3
  deriving DecidableEq, Repr

instance : Fintype Actuator where
  elems := {.a1, .a2, .a3}
  complete a := by cases a <;> simp

instance : Nonempty Actuator := ⟨.a1⟩

instance : MeasurableSpace Actuator := ⊤

namespace Actuator

/-- Actuator mass in grams. -/
def mass : Actuator → NNReal
  | .a1 => 50
  | .a2 => 100
  | .a3 => 150

/-- Actuator purchase cost in USD. -/
def cost : Actuator → NNReal
  | .a1 => 50
  | .a2 => 100
  | .a3 => 150

/-- Maximum supported velocity in m/s. -/
def maxVelocity : Actuator → NNReal
  | .a1 => 3
  | .a2 => 3
  | .a3 => 3

/-- Nominal quiescent power parameter `p₀` in Watts. -/
def nominalP0 : Actuator → NNReal
  | .a1 => 1
  | .a2 => 2
  | .a3 => 3

/-- Nominal quadratic lift-power coefficient `p₁` in W/N². -/
noncomputable def nominalP1 : Actuator → NNReal
  | .a1 => 2
  | .a2 => 3 / 2
  | .a3 => 3 / 2

end Actuator

/-- Design problem of actuator `a` with power parameters `(p0, p1)` (`example.tex:45-47`):
functionalities `(velocity, lift)`, resources `(power, cost, mass)`, governed by
`P ≥ p0 + p1 * F ^ 2`. -/
def actuatorDP (a : Actuator) (p0 p1 : NNReal) :
    DesignProblem (NNReal × NNReal) (NNReal × NNReal × NNReal) where
  carrier := { pr |
    pr.1.1 ≤ a.maxVelocity ∧
    p0 + p1 * pr.1.2 ^ 2 ≤ pr.2.1 ∧
    a.cost ≤ pr.2.2.1 ∧
    a.mass ≤ pr.2.2.2 }
  upper' := by
    rintro ⟨v₁, F₁⟩ ⟨v₂, F₂⟩ ⟨P₁, c₁, m₁⟩ ⟨P₂, c₂, m₂⟩ ⟨hv, hF⟩ ⟨hP, hc, hm⟩ ⟨h1, h2, h3, h4⟩
    have hsq : F₂ ^ 2 ≤ F₁ ^ 2 := pow_le_pow_left' hF 2
    refine ⟨hv.trans h1, ?_, h3.trans hc, h4.trans hm⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hsq zero_le) p0).trans (h2.trans hP)

@[simp]
theorem mem_actuatorDP {a : Actuator} {p0 p1 v F P c m : NNReal} :
    ((v, F), (P, c, m)) ∈ actuatorDP a p0 p1 ↔
      v ≤ a.maxVelocity ∧ p0 + p1 * F ^ 2 ≤ P ∧ a.cost ≤ c ∧ a.mass ≤ m :=
  Iff.rfl

/-- Post-observation free choice over the three actuators (`\bar{\vee}` box in
`\label{fig:uav-dp-composition-uncertain}`, `example.tex:112-113`). -/
def actuatorChoiceDP (p0 p1 : Actuator → NNReal) :
    DesignProblem (NNReal × NNReal) (NNReal × NNReal × NNReal) :=
  ⨆ a : Actuator, actuatorDP a (p0 a) (p1 a)

@[simp]
theorem mem_actuatorChoiceDP {p0 p1 : Actuator → NNReal} {v F P c m : NNReal} :
    ((v, F), (P, c, m)) ∈ actuatorChoiceDP p0 p1 ↔
      ∃ a : Actuator, v ≤ a.maxVelocity ∧ p0 a + p1 a * F ^ 2 ≤ P ∧ a.cost ≤ c ∧ a.mass ≤ m := by
  simp [actuatorChoiceDP, DesignProblem.mem_iSup]

/-- Eight candidate battery technologies from Table 2 (`\label{tab:param-battery-types}`,
`example.tex:69-87`). -/
inductive BatteryTech where
  | NiMH
  | NiH2
  | LCO
  | LMO
  | NiCad
  | SLA
  | LiPo
  | LFP
  deriving DecidableEq, Repr

instance : Fintype BatteryTech where
  elems := {.NiMH, .NiH2, .LCO, .LMO, .NiCad, .SLA, .LiPo, .LFP}
  complete b := by cases b <;> simp

instance : Nonempty BatteryTech := ⟨.LCO⟩

instance : MeasurableSpace BatteryTech := ⊤

namespace BatteryTech

/-- Nominal gravimetric energy density in Wh/kg. -/
def energyDensity : BatteryTech → NNReal
  | .NiMH => 100
  | .NiH2 => 45
  | .LCO => 195
  | .LMO => 150
  | .NiCad => 30
  | .SLA => 30
  | .LiPo => 150
  | .LFP => 90

/-- Nominal energy per unit cost in Wh/USD. -/
noncomputable def specificCost : BatteryTech → NNReal
  | .NiMH => 341 / 100
  | .NiH2 => 105 / 10
  | .LCO => 284 / 100
  | .LMO => 284 / 100
  | .NiCad => 75 / 10
  | .SLA => 7
  | .LiPo => 25 / 10
  | .LFP => 15 / 10

/-- Nominal operating cycles before replacement. -/
def nominalCycles : BatteryTech → NNReal
  | .NiMH => 500
  | .NiH2 => 20000
  | .LCO => 750
  | .LMO => 500
  | .NiCad => 500
  | .SLA => 500
  | .LiPo => 600
  | .LFP => 1500

end BatteryTech

/-- Battery subsystem design problem (`example.tex:48-52`):
functionalities `(cycles, capacity)` [cycles, Wh], resources `(cost, mass)` [USD, g].
Energy density `rho` [Wh/kg] yields `(rho / 1000) * mass` Wh; specific cost `gamma` [Wh/USD] and
cycle life `n0` determine initial and replacement battery costs. -/
def batteryDP (rho gamma n0 : NNReal) :
    DesignProblem (NNReal × NNReal) (NNReal × NNReal) where
  carrier := { pr |
    pr.1.2 ≤ (rho / 1000) * pr.2.2 ∧
    pr.1.2 ≤ gamma * pr.2.1 ∧
    pr.1.1 * pr.1.2 ≤ n0 * gamma * pr.2.1 }
  upper' := by
    rintro ⟨n₁, cap₁⟩ ⟨n₂, cap₂⟩ ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ ⟨hn, hcap⟩ ⟨hc, hm⟩ ⟨h1, h2, h3⟩
    refine ⟨hcap.trans (h1.trans (mul_le_mul_of_nonneg_left hm zero_le)),
      hcap.trans (h2.trans (mul_le_mul_of_nonneg_left hc zero_le)), ?_⟩
    exact (mul_le_mul' hn hcap).trans (h3.trans (mul_le_mul_of_nonneg_left hc zero_le))

@[simp]
theorem mem_batteryDP {rho gamma n0 cycles cap cost mass : NNReal} :
    ((cycles, cap), (cost, mass)) ∈ batteryDP rho gamma n0 ↔
      cap ≤ (rho / 1000) * mass ∧ cap ≤ gamma * cost ∧ cycles * cap ≤ n0 * gamma * cost :=
  Iff.rfl

end Subsystems

section CompositionalUAV

/-- Stage 1 of the UAV co-design diagram: routes external
`(TaskProfile, Payload)` and feedback `SelfWeight` into `(N_miss, T_end, v_perc, v_act, F_lift)`. -/
def uavFrontStage (g : NNReal) :
    DesignProblem (TaskProfile × (NNReal × NNReal))
      ((NNReal × (NNReal × NNReal)) × (NNReal × NNReal)) :=
  let stageA : DesignProblem (TaskProfile × (NNReal × NNReal))
      ((NNReal × NNReal × NNReal) × NNReal) :=
    (taskManagementDP.parallel (DesignProblem.id (NNReal × NNReal))).series
      ((DesignProblem.id (NNReal × NNReal × NNReal)).parallel (dpAdd.series (dpGravity g)))
  let stageB : DesignProblem ((NNReal × NNReal × NNReal) × NNReal)
      ((NNReal × (NNReal × NNReal)) × (NNReal × NNReal)) :=
    { carrier := { pr |
        pr.1.1.1 ≤ pr.2.1.1 ∧
        pr.1.1.2.1 ≤ pr.2.1.2.1 ∧
        pr.1.1.2.2 ≤ pr.2.1.2.2 ∧
        pr.1.1.2.2 ≤ pr.2.2.1 ∧
        pr.1.2 ≤ pr.2.2.2 }
      upper' := by
        rintro ⟨⟨n₁, e₁, v₁⟩, F₁⟩ ⟨⟨n₂, e₂, v₂⟩, F₂⟩
          ⟨⟨n₁', e₁', vp₁⟩, ⟨va₁, F₁'⟩⟩ ⟨⟨n₂', e₂', vp₂⟩, ⟨va₂, F₂'⟩⟩
          ⟨⟨hn, he, hv⟩, hF⟩ ⟨⟨hn', he', hvp⟩, ⟨hva, hF'⟩⟩ ⟨h1, h2, h3, h4, h5⟩
        exact ⟨hn.trans (h1.trans hn'), he.trans (h2.trans he'),
          hv.trans (h3.trans hvp), hv.trans (h4.trans hva), hF.trans (h5.trans hF')⟩ }
  stageA.series stageB

/-- Stage 2 of the UAV co-design diagram: runs `Perception` and
`Actuation` in parallel, sums power, multiplies by endurance to obtain required battery capacity,
and pairs with `N_miss`, `C_act`, and `M_act`. -/
def uavMiddleStage
    (dpPerc : DesignProblem NNReal NNReal)
    (dpAct : DesignProblem (NNReal × NNReal) (NNReal × NNReal × NNReal)) :
    DesignProblem ((NNReal × (NNReal × NNReal)) × (NNReal × NNReal))
      ((NNReal × NNReal) × (NNReal × NNReal)) :=
  let parSub : DesignProblem ((NNReal × (NNReal × NNReal)) × (NNReal × NNReal))
      ((NNReal × (NNReal × NNReal)) × (NNReal × NNReal × NNReal)) :=
    ((DesignProblem.id NNReal).parallel ((DesignProblem.id NNReal).parallel dpPerc)).parallel dpAct
  let powerCap : DesignProblem ((NNReal × (NNReal × NNReal)) × (NNReal × NNReal × NNReal))
      ((NNReal × NNReal) × (NNReal × NNReal)) :=
    { carrier := { pr |
        pr.1.1.1 ≤ pr.2.1.1 ∧
        pr.1.1.2.1 * (pr.1.1.2.2 + pr.1.2.1) ≤ pr.2.1.2 ∧
        pr.1.2.2.1 ≤ pr.2.2.1 ∧
        pr.1.2.2.2 ≤ pr.2.2.2 }
      upper' := by
        rintro ⟨⟨n₁, e₁, pp₁⟩, ⟨pa₁, ca₁, ma₁⟩⟩ ⟨⟨n₂, e₂, pp₂⟩, ⟨pa₂, ca₂, ma₂⟩⟩
          ⟨⟨n₁', cap₁⟩, ⟨ca₁', ma₁'⟩⟩ ⟨⟨n₂', cap₂⟩, ⟨ca₂', ma₂'⟩⟩
          ⟨⟨hn, he, hpp⟩, ⟨hpa, hca, hma⟩⟩ ⟨⟨hn', hcap⟩, ⟨hca', hma'⟩⟩ ⟨h1, h2, h3, h4⟩
        refine ⟨hn.trans (h1.trans hn'), ?_, hca.trans (h3.trans hca'), hma.trans (h4.trans hma')⟩
        exact (mul_le_mul' he (add_le_add hpp hpa)).trans (h2.trans hcap) }
  parSub.series powerCap

/-- Stage 3 of the UAV co-design diagram: evaluates `Battery`,
sums `(C_batt + C_act)` for `Lifetime cost` and `(M_batt + M_act)` for `Self weight`, and
duplicates `Self weight` onto the feedback port. -/
def uavBackStage
    (dpBatt : DesignProblem (NNReal × NNReal) (NNReal × NNReal)) :
    DesignProblem ((NNReal × NNReal) × (NNReal × NNReal))
      ((NNReal × NNReal) × NNReal) :=
  let withBatt : DesignProblem ((NNReal × NNReal) × (NNReal × NNReal))
      ((NNReal × NNReal) × (NNReal × NNReal)) :=
    dpBatt.parallel (DesignProblem.id (NNReal × NNReal))
  let sumOut : DesignProblem ((NNReal × NNReal) × (NNReal × NNReal))
      ((NNReal × NNReal) × NNReal) :=
    { carrier := { pr |
        pr.1.1.1 + pr.1.2.1 ≤ pr.2.1.1 ∧
        pr.1.1.2 + pr.1.2.2 ≤ pr.2.1.2 ∧
        pr.1.1.2 + pr.1.2.2 ≤ pr.2.2 }
      upper' := by
        rintro ⟨⟨cb₁, mb₁⟩, ⟨ca₁, ma₁⟩⟩ ⟨⟨cb₂, mb₂⟩, ⟨ca₂, ma₂⟩⟩
          ⟨⟨c₁, w₁⟩, wf₁⟩ ⟨⟨c₂, w₂⟩, wf₂⟩
          ⟨⟨hcb, hmb⟩, ⟨hca, hma⟩⟩ ⟨⟨hc, hw⟩, hwf⟩ ⟨h1, h2, h3⟩
        exact ⟨(add_le_add hcb hca).trans (h1.trans hc),
          (add_le_add hmb hma).trans (h2.trans hw),
          (add_le_add hmb hma).trans (h3.trans hwf)⟩ }
  withBatt.series sumOut

/-- Open-loop UAV design problem before closing the self-weight
feedback wire via `DesignProblem.trace`. -/
def uavOpenLoopDP (g : NNReal)
    (dpPerc : DesignProblem NNReal NNReal)
    (dpAct : DesignProblem (NNReal × NNReal) (NNReal × NNReal × NNReal))
    (dpBatt : DesignProblem (NNReal × NNReal) (NNReal × NNReal)) :
    DesignProblem ((TaskProfile × NNReal) × NNReal) ((NNReal × NNReal) × NNReal) :=
  let assocIn : DesignProblem ((TaskProfile × NNReal) × NNReal)
      (TaskProfile × (NNReal × NNReal)) :=
    { carrier := { pr | pr.1.1.1 ≤ pr.2.1 ∧ pr.1.1.2 ≤ pr.2.2.1 ∧ pr.1.2 ≤ pr.2.2.2 }
      upper' := fun _ _ _ _ hp hq ⟨h1, h2, h3⟩ ↦
        ⟨hp.1.1.trans (h1.trans hq.1), hp.1.2.trans (h2.trans hq.2.1),
          hp.2.trans (h3.trans hq.2.2)⟩ }
  assocIn.series
    (((uavFrontStage g).series (uavMiddleStage dpPerc dpAct)).series (uavBackStage dpBatt))

/-- Closed-loop task-driven UAV design problem obtained by
applying `DesignProblem.trace` to close the self-weight feedback wire. -/
def uavClosedLoopDP (g : NNReal)
    (dpPerc : DesignProblem NNReal NNReal)
    (dpAct : DesignProblem (NNReal × NNReal) (NNReal × NNReal × NNReal))
    (dpBatt : DesignProblem (NNReal × NNReal) (NNReal × NNReal)) :
    DesignProblem (TaskProfile × NNReal) (NNReal × NNReal) :=
  (uavOpenLoopDP g dpPerc dpAct dpBatt).trace

/-- Task-driven UAV design problem with fixed task demand `tp` (`\label{subsec:uncertain-uav}`,
`example.tex:106, 115`), mapping `Payload : NNReal` to
`(LifetimeCost, SelfWeight) : NNReal × NNReal`. -/
def uavTaskDrivenDP (tp : TaskProfile) (g : NNReal)
    (dpPerc : DesignProblem NNReal NNReal)
    (dpAct : DesignProblem (NNReal × NNReal) (NNReal × NNReal × NNReal))
    (dpBatt : DesignProblem (NNReal × NNReal) (NNReal × NNReal)) :
    DesignProblem NNReal (NNReal × NNReal) :=
  (dpUnitLeft NNReal).series
    (((taskDemandDP tp).parallel (DesignProblem.id NNReal)).series
      (uavClosedLoopDP g dpPerc dpAct dpBatt))

end CompositionalUAV

section ParetoAndUncertainty

/-- Exact Pareto trade-off between actuators `a1` and `a2`:
1. At low lift `F = 1` N, `a1` achieves `(P = 3, cost = 50, mass = 50)`, whereas `a2` cannot.
2. At higher lift `F = 2` N, `a2` achieves power `P = 8` W, whereas `a1` requires `9` W (`8` W is
   infeasible for `a1`). -/
theorem uav_actuator_pareto_tradeoff :
    ((3, 1), (3, 50, 50)) ∈ actuatorDP .a1 Actuator.a1.nominalP0 Actuator.a1.nominalP1 ∧
      ((3, 1), (3, 50, 50)) ∉ actuatorDP .a2 Actuator.a2.nominalP0 Actuator.a2.nominalP1 ∧
      ((3, 2), (8, 100, 100)) ∈ actuatorDP .a2 Actuator.a2.nominalP0 Actuator.a2.nominalP1 ∧
      ((3, 2), (8, 100, 100)) ∉ actuatorDP .a1 Actuator.a1.nominalP0 Actuator.a1.nominalP1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_actuatorDP, Actuator.maxVelocity, Actuator.nominalP0, Actuator.nominalP1,
      Actuator.cost, Actuator.mass]
    norm_num
  · simp only [mem_actuatorDP, Actuator.maxVelocity, Actuator.nominalP0, Actuator.nominalP1,
      Actuator.cost, Actuator.mass]
    norm_num
  · simp only [mem_actuatorDP, Actuator.maxVelocity, Actuator.nominalP0, Actuator.nominalP1,
      Actuator.cost, Actuator.mass]
    norm_num
  · simp only [mem_actuatorDP, Actuator.maxVelocity, Actuator.nominalP0, Actuator.nominalP1,
      Actuator.cost, Actuator.mass]
    norm_num

/-- Non-vacuous closed-loop feasibility witness for `uavClosedLoopDP` (with the `Self weight`
feedback loop closed via `DesignProblem.trace`), using `BatteryTech.LiPo` and `Actuator.a2`. -/
theorem uavClosedLoopDP_feasible_witness :
    let tp : TaskProfile := ⟨100, 6, 1 / 2⟩
    let g : NNReal := 1 / 200
    let dpPerc := perceptionDP 1 (1 / 10)
    let dpAct := actuatorChoiceDP Actuator.nominalP0 Actuator.nominalP1
    let dpBatt := batteryDP BatteryTech.LiPo.energyDensity
      BatteryTech.LiPo.specificCost BatteryTech.LiPo.nominalCycles
    ((tp, 100), (200, 300)) ∈ uavClosedLoopDP g dpPerc dpAct dpBatt := by
  intro tp g dpPerc dpAct dpBatt
  refine ⟨300, (tp, (100, 300)), ⟨le_rfl, le_rfl, le_rfl⟩, ?_⟩
  refine ⟨(((100 : NNReal), (20 : NNReal)), ((100 : NNReal), (100 : NNReal))), ?_, ?_⟩
  · refine ⟨(((100 : NNReal), ((2 : NNReal), (3 : NNReal))), ((3 : NNReal), (2 : NNReal))),
      ?_, ?_⟩
    · refine ⟨(((100 : NNReal), ((2 : NNReal), (3 : NNReal))), (2 : NNReal)), ?_, ?_⟩
      · refine ⟨(((100 : NNReal), ((2 : NNReal), (3 : NNReal))), ((100 : NNReal), (300 : NNReal))),
          ?_, ?_⟩
        · refine ⟨?_, ⟨le_rfl, le_rfl⟩⟩
          simp only [mem_taskManagementDP, tp]
          norm_num
        · refine ⟨⟨le_rfl, ⟨le_rfl, le_rfl⟩⟩, ?_⟩
          refine ⟨400, ?_, ?_⟩
          · simp only [mem_dpAdd]
            norm_num
          · simp only [mem_dpGravity, g]
            norm_num
      · change 100 ≤ 100 ∧ 2 ≤ 2 ∧ 3 ≤ 3 ∧ 3 ≤ 3 ∧ 2 ≤ 2
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    · refine ⟨((100, (2, 2)), (8, 100, 100)), ?_, ?_⟩
      · refine ⟨⟨le_rfl, ⟨le_rfl, ?_⟩⟩, ?_⟩
        · simp only [mem_perceptionDP, dpPerc]
          exact_mod_cast (by norm_num : (1 : ℝ) + (1 / 10) * 3 ^ 2 ≤ 2)
        · rw [mem_actuatorChoiceDP]
          refine ⟨.a2, ?_⟩
          simp only [Actuator.maxVelocity, Actuator.nominalP0, Actuator.nominalP1,
            Actuator.cost, Actuator.mass]
          norm_num
      · change 100 ≤ 100 ∧ 2 * (2 + 8) ≤ 20 ∧ 100 ≤ 100 ∧ 100 ≤ 100
        refine ⟨le_rfl, by norm_num, le_rfl, le_rfl⟩
  · refine ⟨((100, 200), (100, 100)), ?_, ?_⟩
    · refine ⟨?_, ⟨le_rfl, le_rfl⟩⟩
      simp only [mem_batteryDP, dpBatt, BatteryTech.energyDensity,
        BatteryTech.specificCost, BatteryTech.nominalCycles]
      norm_num
    · change 100 + 100 ≤ 200 ∧ 200 + 100 ≤ 300 ∧ 200 + 100 ≤ 300
      refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Nominal realization of the task-driven UAV design problem for battery technology `b`. -/
noncomputable def uavNominalDP (b : BatteryTech) : DesignProblem NNReal (NNReal × NNReal) :=
  uavTaskDrivenDP ⟨100, 6, 1 / 2⟩ (1 / 200)
    (perceptionDP 1 (1 / 10))
    (actuatorChoiceDP Actuator.nominalP0 Actuator.nominalP1)
    (batteryDP b.energyDensity b.specificCost b.nominalCycles)

/-- Degraded-parameter realization of the task-driven UAV design problem for battery technology `b`
(reduced energy density `b.energyDensity / 2` and doubled quadratic actuator power coefficient
`2 * Actuator.nominalP1 a`), modeling manufacturing/parameter uncertainty (`example.tex:110`). -/
noncomputable def uavDegradedDP (b : BatteryTech) : DesignProblem NNReal (NNReal × NNReal) :=
  uavTaskDrivenDP ⟨100, 6, 1 / 2⟩ (1 / 200)
    (perceptionDP 1 (1 / 10))
    (actuatorChoiceDP Actuator.nominalP0 (fun a ↦ 2 * Actuator.nominalP1 a))
    (batteryDP (b.energyDensity / 2) b.specificCost b.nominalCycles)

/-- Concrete uncertain parameterized UAV design problem
`a_UAV : BatteryTech ⇝ DesignProblem ℝ≥0 (ℝ≥0 × ℝ≥0)` (`example.tex:115`), placing probability
`7 / 8` on the nominal realization
and `1 / 8` (`12.5%`, cf. `12.8%` in `example.tex:149`) on the degraded realization. -/
noncomputable def uavUncertainKernel : UncertainParamDP BatteryTech NNReal (NNReal × NNReal) :=
  @Kernel.mk BatteryTech (DesignProblem NNReal (NNReal × NNReal)) inferInstance (upperSet _)
    (fun b ↦
      (7 / 8 : ENNReal) • @Measure.dirac (DesignProblem NNReal (NNReal × NNReal)) (upperSet _)
          (uavNominalDP b) +
        (1 / 8 : ENNReal) • @Measure.dirac (DesignProblem NNReal (NNReal × NNReal)) (upperSet _)
          (uavDegradedDP b))
    Measurable.of_discrete

instance instIsMarkovKernelUavUncertain :
    @IsMarkovKernel BatteryTech (DesignProblem NNReal (NNReal × NNReal))
      inferInstance (upperSet _) uavUncertainKernel := by
  let _ : MeasurableSpace (DesignProblem NNReal (NNReal × NNReal)) := upperSet _
  refine ⟨fun b ↦ ⟨?_⟩⟩
  simp only [uavUncertainKernel, Kernel.coe_mk, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- For `BatteryTech.LiPo` at payload `100` g and budget `(cost = 200 $, selfWeight = 300 g)`, the
nominal realization is feasible while the degraded realization is infeasible (`example.tex:149`),
yielding exact success probability `7 / 8` (`0 < successProb < 1`). -/
theorem uavUncertainKernel_strict_successProb :
    successProb uavUncertainKernel .LiPo 100 (200, 300) = 7 / 8 ∧
      0 < successProb uavUncertainKernel .LiPo 100 (200, 300) ∧
      successProb uavUncertainKernel .LiPo 100 (200, 300) < 1 := by
  have hnom : (100, (200, 300)) ∈ uavNominalDP .LiPo := by
    dsimp only [uavNominalDP, uavTaskDrivenDP]
    refine ⟨((), 100), le_rfl, ?_⟩
    refine ⟨(⟨100, 6, 1 / 2⟩, 100), ⟨⟨le_rfl, le_rfl, le_rfl⟩, le_rfl⟩, ?_⟩
    refine ⟨300, (⟨100, 6, 1 / 2⟩, (100, 300)), ⟨le_rfl, le_rfl, le_rfl⟩, ?_⟩
    refine ⟨(((100 : NNReal), (20 : NNReal)), ((100 : NNReal), (100 : NNReal))), ?_, ?_⟩
    · refine ⟨(((100 : NNReal), ((2 : NNReal), (3 : NNReal))), ((3 : NNReal), (2 : NNReal))),
        ?_, ?_⟩
      · refine ⟨(((100 : NNReal), ((2 : NNReal), (3 : NNReal))), (2 : NNReal)), ?_, ?_⟩
        · refine ⟨(((100 : NNReal), ((2 : NNReal), (3 : NNReal))),
            ((100 : NNReal), (300 : NNReal))), ?_, ?_⟩
          · refine ⟨?_, ⟨le_rfl, le_rfl⟩⟩
            simp only [mem_taskManagementDP]
            norm_num
          · refine ⟨⟨le_rfl, ⟨le_rfl, le_rfl⟩⟩, ?_⟩
            refine ⟨400, ?_, ?_⟩
            · simp only [mem_dpAdd]
              norm_num
            · simp only [mem_dpGravity]
              norm_num
        · change 100 ≤ 100 ∧ 2 ≤ 2 ∧ 3 ≤ 3 ∧ 3 ≤ 3 ∧ 2 ≤ 2
          exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      · refine ⟨((100, (2, 2)), (8, 100, 100)), ?_, ?_⟩
        · refine ⟨⟨le_rfl, ⟨le_rfl, ?_⟩⟩, ?_⟩
          · simp only [mem_perceptionDP]
            exact_mod_cast (by norm_num : (1 : ℝ) + (1 / 10) * 3 ^ 2 ≤ 2)
          · rw [mem_actuatorChoiceDP]
            refine ⟨.a2, ?_⟩
            simp only [Actuator.maxVelocity, Actuator.nominalP0, Actuator.nominalP1,
              Actuator.cost, Actuator.mass]
            norm_num
        · change 100 ≤ 100 ∧ 2 * (2 + 8) ≤ 20 ∧ 100 ≤ 100 ∧ 100 ≤ 100
          refine ⟨le_rfl, by norm_num, le_rfl, le_rfl⟩
    · refine ⟨((100, 200), (100, 100)), ?_, ?_⟩
      · refine ⟨?_, ⟨le_rfl, le_rfl⟩⟩
        simp only [mem_batteryDP, BatteryTech.energyDensity,
          BatteryTech.specificCost, BatteryTech.nominalCycles]
        norm_num
      · change 100 + 100 ≤ 200 ∧ 200 + 100 ≤ 300 ∧ 200 + 100 ≤ 300
        refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hdeg : (100, (200, 300)) ∉ uavDegradedDP .LiPo := by
    intro hmem
    dsimp only [uavDegradedDP, uavTaskDrivenDP] at hmem
    obtain ⟨⟨u_id, p₀⟩, hp₀, ⟨tp', p₀'⟩, ⟨htp, hp_par⟩, w, ⟨tp_m, p_m, w_m⟩, ⟨tp_in, hp_in, hw_in⟩,
      ⟨⟨n₁, cap⟩, ⟨ca, ma⟩⟩, hfront_mid, hback⟩ := hmem
    obtain ⟨⟨⟨n, e, v⟩, vp, F⟩, hfront, hmid⟩ := hfront_mid
    obtain ⟨⟨⟨n₀, e₀, v₀⟩, F₀⟩, hstageA, hn, he, hvp, hva, hF⟩ := hfront
    obtain ⟨⟨⟨n₀', e₀', v₀'⟩, p₁, w₁⟩, ⟨htm, hp₁, hw₁⟩, ⟨hid_mid, hadd_grav⟩⟩ := hstageA
    obtain ⟨Mtot, haddM, hgrav⟩ := hadd_grav
    obtain ⟨⟨⟨n₂, e₂, pp⟩, pa, ca₀, ma₀⟩,
      ⟨⟨hn₂, he₂, hperc⟩, hact⟩, hn₁, hcap, hca, hma⟩ := hmid
    obtain ⟨⟨⟨cb, mb⟩, ca₁, ma₁⟩, ⟨hbatt, hca₁, hma₁⟩, hcost, hweight, hfeedback⟩ := hback
    simp only [mem_taskManagementDP] at htm
    simp only [mem_dpAdd] at haddM
    simp only [mem_dpGravity] at hgrav
    simp only [mem_perceptionDP] at hperc
    rw [mem_actuatorChoiceDP] at hact
    simp only [mem_batteryDP, BatteryTech.energyDensity,
      BatteryTech.specificCost, BatteryTech.nominalCycles] at hbatt
    have hv0 : (3 : NNReal) ≤ v₀ := by
      have hmul : (3 : NNReal) = 6 * (1 / 2) := by norm_num
      have hd : (6 : NNReal) ≤ tp_m.distance := htp.2.1.trans tp_in.2.1
      have hf : (1 / 2 : NNReal) ≤ tp_m.frequency := htp.2.2.trans tp_in.2.2
      exact (hmul ▸ (mul_le_mul' hd hf).trans htm.2.2).trans hid_mid.2.2
    have he0 : (2 : NNReal) ≤ e₀ := by
      have hv_le3 : v₀ ≤ 3 := by
        obtain ⟨a, hva_max, _⟩ := hact
        have ha3 : a.maxVelocity = 3 := by cases a <;> rfl
        exact hva.trans (hva_max.trans ha3.le)
      have hv0'_le3 : v₀' ≤ 3 := hid_mid.2.2.trans hv_le3
      have hd : (6 : NNReal) ≤ tp_m.distance := htp.2.1.trans tp_in.2.1
      have hdist : (6 : NNReal) ≤ e₀' * 3 :=
        hd.trans (htm.2.1.trans (mul_le_mul_of_nonneg_left hv0'_le3 zero_le))
      have he0' : (2 : NNReal) ≤ e₀' := by
        by_contra hlt
        push Not at hlt
        exact not_le_of_gt
          ((mul_lt_mul_of_pos_right hlt (by norm_num)).trans_eq (by norm_num)) hdist
      exact he0'.trans hid_mid.2.1
    dsimp only at hp₀ hp_par hp_in hp₁
    have hp100 : (100 : NNReal) ≤ p₁ := hp₀.trans (hp_par.trans (hp_in.trans hp₁))
    have hF_ge : (1 / 2 : NNReal) ≤ F := by
      have hM100 : (100 : NNReal) ≤ Mtot := hp100.trans (le_add_right le_rfl |>.trans haddM)
      have h1 : (1 / 2 : NNReal) = (1 / 200) * 100 := by norm_num
      exact (h1 ▸ (mul_le_mul_of_nonneg_left hM100 zero_le).trans hgrav).trans hF
    obtain ⟨a, _, hpa_min, _, hma_min⟩ := hact
    have hma_ge : (50 : NNReal) ≤ ma₀ := by
      cases a <;> simp only [Actuator.mass] at hma_min ⊢ <;>
        exact (NNReal.coe_le_coe.mp (by norm_num)).trans hma_min
    have hma1_ge : (50 : NNReal) ≤ ma₁ := hma_ge.trans (hma.trans hma₁)
    have hpp_ge : (1 : NNReal) ≤ pp := le_add_right le_rfl |>.trans hperc
    have he1 : (2 : NNReal) ≤ e₂ := he0.trans (he.trans he₂)
    have hstep1 : (130 : NNReal) ≤ w := by
      have hpa1 : (2 : NNReal) ≤ pa := by
        have hsq : (1 / 4 : NNReal) ≤ F ^ 2 := by
          calc (1 / 4 : NNReal) ≤ (1 / 2 : NNReal) ^ 2 := NNReal.coe_le_coe.mp (by norm_num)
            _ ≤ F ^ 2 := by gcongr
        cases a <;> simp only [Actuator.nominalP0, Actuator.nominalP1] at hpa_min
        · calc (2 : NNReal) ≤ 1 + 2 * 2 * (1 / 4) := NNReal.coe_le_coe.mp (by norm_num)
            _ ≤ 1 + 2 * 2 * F ^ 2 := by gcongr
            _ ≤ pa := hpa_min
        · calc (2 : NNReal) ≤ 2 + 2 * (3 / 2) * (1 / 4) := NNReal.coe_le_coe.mp (by norm_num)
            _ ≤ 2 + 2 * (3 / 2) * F ^ 2 := by gcongr
            _ ≤ pa := hpa_min
        · calc (2 : NNReal) ≤ 3 + 2 * (3 / 2) * (1 / 4) := NNReal.coe_le_coe.mp (by norm_num)
            _ ≤ 3 + 2 * (3 / 2) * F ^ 2 := by gcongr
            _ ≤ pa := hpa_min
      have hcap1 : (6 : NNReal) ≤ cap := by
        have h6 : (6 : NNReal) = 2 * (1 + 2) := by norm_num
        exact (h6 ▸ mul_le_mul' he1 (add_le_add hpp_ge hpa1)).trans hcap
      have hmb1 : (80 : NNReal) ≤ mb := by
        by_contra hlt
        push Not at hlt
        have hstrict : (150 / 2 / 1000 : NNReal) * mb < 6 :=
          (mul_lt_mul_of_pos_left hlt (by norm_num)).trans_eq (by norm_num)
        exact not_le_of_gt hstrict (hcap1.trans hbatt.1)
      exact (by norm_num : (130 : NNReal) ≤ 80 + 50).trans
        ((add_le_add hmb1 hma1_ge).trans hfeedback)
    have hM230 : (230 : NNReal) ≤ Mtot := by
      have hw130 : (130 : NNReal) ≤ w₁ := hstep1.trans (hw_in.trans hw₁)
      exact (by norm_num : (230 : NNReal) ≤ 100 + 130).trans
        ((add_le_add hp100 hw130).trans haddM)
    have hF2 : (1 : NNReal) ≤ F := by
      have h1 : (1 : NNReal) ≤ (1 / 200) * 230 := NNReal.coe_le_coe.mp (by norm_num)
      exact (h1.trans ((mul_le_mul_of_nonneg_left hM230 zero_le).trans hgrav)).trans hF
    have hpa2 : (5 : NNReal) ≤ pa := by
      have hsq : (1 : NNReal) ≤ F ^ 2 := by
        calc (1 : NNReal) ≤ (1 : NNReal) ^ 2 := by norm_num
          _ ≤ F ^ 2 := by gcongr
      cases a <;> simp only [Actuator.nominalP0, Actuator.nominalP1] at hpa_min
      · calc (5 : NNReal) ≤ 1 + 2 * 2 * 1 := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ 1 + 2 * 2 * F ^ 2 := by gcongr
          _ ≤ pa := hpa_min
      · calc (5 : NNReal) ≤ 2 + 2 * (3 / 2) * 1 := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ 2 + 2 * (3 / 2) * F ^ 2 := by gcongr
          _ ≤ pa := hpa_min
      · calc (5 : NNReal) ≤ 3 + 2 * (3 / 2) * 1 := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ 3 + 2 * (3 / 2) * F ^ 2 := by gcongr
          _ ≤ pa := hpa_min
    have hcap2 : (12 : NNReal) ≤ cap := by
      have h12 : (12 : NNReal) = 2 * (1 + 5) := by norm_num
      exact (h12 ▸ mul_le_mul' he1 (add_le_add hpp_ge hpa2)).trans hcap
    have hmb2 : (160 : NNReal) ≤ mb := by
      by_contra hlt
      push Not at hlt
      have hstrict : (150 / 2 / 1000 : NNReal) * mb < 12 :=
        (mul_lt_mul_of_pos_left hlt (by norm_num)).trans_eq (by norm_num)
      exact not_le_of_gt hstrict (hcap2.trans hbatt.1)
    have h210 : (210 : NNReal) ≤ w :=
      (by norm_num : (210 : NNReal) ≤ 160 + 50).trans
        ((add_le_add hmb2 hma1_ge).trans hfeedback)
    have hM310 : (310 : NNReal) ≤ Mtot := by
      have hw210 : (210 : NNReal) ≤ w₁ := h210.trans (hw_in.trans hw₁)
      exact (by norm_num : (310 : NNReal) ≤ 100 + 210).trans
        ((add_le_add hp100 hw210).trans haddM)
    have hF3 : (3 / 2 : NNReal) ≤ F := by
      have h1 : (3 / 2 : NNReal) ≤ (1 / 200) * 310 := NNReal.coe_le_coe.mp (by norm_num)
      exact (h1.trans ((mul_le_mul_of_nonneg_left hM310 zero_le).trans hgrav)).trans hF
    have hpa3 : (35 / 4 : NNReal) ≤ pa := by
      have hsq : (9 / 4 : NNReal) ≤ F ^ 2 := by
        calc (9 / 4 : NNReal) ≤ (3 / 2 : NNReal) ^ 2 := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ F ^ 2 := by gcongr
      cases a <;> simp only [Actuator.nominalP0, Actuator.nominalP1] at hpa_min
      · calc (35 / 4 : NNReal) ≤ 1 + 2 * 2 * (9 / 4) := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ 1 + 2 * 2 * F ^ 2 := by gcongr
          _ ≤ pa := hpa_min
      · calc (35 / 4 : NNReal) ≤ 2 + 2 * (3 / 2) * (9 / 4) := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ 2 + 2 * (3 / 2) * F ^ 2 := by gcongr
          _ ≤ pa := hpa_min
      · calc (35 / 4 : NNReal) ≤ 3 + 2 * (3 / 2) * (9 / 4) := NNReal.coe_le_coe.mp (by norm_num)
          _ ≤ 3 + 2 * (3 / 2) * F ^ 2 := by gcongr
          _ ≤ pa := hpa_min
    have hcap3 : (39 / 2 : NNReal) ≤ cap := by
      have h39 : (39 / 2 : NNReal) = 2 * (1 + 35 / 4) := by norm_num
      exact (h39 ▸ mul_le_mul' he1 (add_le_add hpp_ge hpa3)).trans hcap
    have hmb3 : (260 : NNReal) ≤ mb := by
      by_contra hlt
      push Not at hlt
      have hstrict : (150 / 2 / 1000 : NNReal) * mb < 39 / 2 :=
        (mul_lt_mul_of_pos_left hlt (by norm_num)).trans_eq (by norm_num)
      exact not_le_of_gt hstrict (hcap3.trans hbatt.1)
    exact not_le_of_gt
      (lt_of_lt_of_le (by norm_num : (300 : NNReal) < 260 + 50) (add_le_add hmb3 hma1_ge))
      hweight
  have hprob : successProb uavUncertainKernel .LiPo 100 (200, 300) = 7 / 8 := by
    let _ : MeasurableSpace (DesignProblem NNReal (NNReal × NNReal)) := upperSet _
    have hev : MeasurableSet (feasibleEvent (100 : NNReal) ((200, 300) : NNReal × NNReal)) :=
      measurableSet_feasibleEvent 100 (200, 300)
    rw [successProb_def]
    simp only [uavUncertainKernel, Kernel.coe_mk, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hev]
    rw [Set.indicator_of_mem (mem_feasibleEvent.mpr hnom),
      Set.indicator_of_notMem (mt mem_feasibleEvent.mp hdeg)]
    simp
  refine ⟨hprob, ?_, ?_⟩
  · rw [hprob]
    norm_num
  · rw [hprob, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num

end ParetoAndUncertainty

end Papers.arxiv_2504_02766

end
