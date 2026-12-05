module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import all Papers.arxiv_2508_20059.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Water Heater Physics, Finite-Population Constraints, and MPC / Online Control

Formalization of Sections 2, 5, and 6 of
`main.tex` (`arXiv:2508.20059`): water heater ODE/discretization,
nominal/two-switch trajectories, cylinder geometry, finite-population constraints, local costs,
Algorithms 2–3, online dual steps, and non-vacuity.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section WaterHeaterPhysics

/-- Physical and discretization parameters. -/
structure WaterHeaterParams where
  /-- Minute-wise heat-loss fraction. -/ ρ : ℝ
  /-- Specific heat capacity factor. -/ σ : ℝ
  /-- Maximum heating power. -/ pMax : ℝ
  /-- Ambient room temperature. -/ θAmb : ℝ
  /-- Lower thermostat deadband bound. -/ θMin : ℝ
  /-- Upper thermostat deadband bound. -/ θMax : ℝ
  /-- Discretization time step in minutes. -/ dt : ℝ
  (ρ_pos : 0 < ρ) (σ_pos : 0 < σ) (pMax_pos : 0 < pMax) (dt_pos : 0 < dt)
  (band_lt : θMin < θMax)

/-- Heterogeneous cylinder geometry: volume, height, thickness, W. -/
structure WaterHeaterGeometry where
  /-- Tank water volume in `m^3`. -/ volume : ℝ
  /-- Cylinder height in `m`. -/ height : ℝ
  /-- Insulation thickness in `m`. -/ insulationThickness : ℝ
  /-- Heating resistance power in `W`. -/ resistancePower : ℝ

/-- Physical box `[0.1, 0.3] × [0.8, 2] × [0.02, 0.05] × [1500, 2900]`
(`\label{fig:Heterogeneous}`, `main.tex:830`). -/
def WaterHeaterGeometry.InPhysicalRange (g : WaterHeaterGeometry) : Prop :=
  0.1 ≤ g.volume ∧ g.volume ≤ 0.3 ∧ 0.8 ≤ g.height ∧ g.height ≤ 2 ∧
  0.02 ≤ g.insulationThickness ∧ g.insulationThickness ≤ 0.05 ∧
  1500 ≤ g.resistancePower ∧ g.resistancePower ≤ 2900

/-- Equivalence unfolding `WaterHeaterGeometry.InPhysicalRange`. -/
theorem WaterHeaterGeometry.inPhysicalRange_iff (g : WaterHeaterGeometry) :
    g.InPhysicalRange ↔
      0.1 ≤ g.volume ∧ g.volume ≤ 0.3 ∧ 0.8 ≤ g.height ∧ g.height ≤ 2 ∧
      0.02 ≤ g.insulationThickness ∧ g.insulationThickness ≤ 0.05 ∧
      1500 ≤ g.resistancePower ∧ g.resistancePower ≤ 2900 := Iff.rfl

/-- Thermal parameters derived from cylindrical tank geometry `g`. -/
noncomputable def WaterHeaterGeometry.toParams (g : WaterHeaterGeometry)
    (hg : g.InPhysicalRange) (θAmb : ℝ := 20) (θMin : ℝ := 50) (θMax : ℝ := 65)
    (dt : ℝ := 10) (hBand : θMin < θMax := by norm_num) (hdt : 0 < dt := by norm_num) :
    WaterHeaterParams :=
  let cap := 4186000 * g.volume
  let area := 2 * g.volume / g.height + 2 * Real.sqrt (Real.pi * g.volume * g.height)
  let cond := 0.04 * area / g.insulationThickness
  have hV : 0 < g.volume := by linarith [hg.1]
  have hH : 0 < g.height := by linarith [hg.2.2.1]
  have hE : 0 < g.insulationThickness := by linarith [hg.2.2.2.2.1]
  have hCap : 0 < cap := mul_pos (by norm_num) hV
  have hArea : 0 < area := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hCond : 0 < cond := div_pos (mul_pos (by norm_num) hArea) hE
  { ρ := 60 * cond / cap, σ := 60 / cap, pMax := g.resistancePower, θAmb, θMin, θMax, dt,
    ρ_pos := by positivity, σ_pos := by positivity,
    pMax_pos := by linarith [hg.2.2.2.2.2.2.1], dt_pos := hdt, band_lt := hBand }

/-- Heat-loss coefficient `\rho` derived from cylindrical geometry `g`. -/
theorem WaterHeaterGeometry.toParams_ρ (g : WaterHeaterGeometry) (hg : g.InPhysicalRange)
    (θAmb θMin θMax dt : ℝ) (hBand : θMin < θMax) (hdt : 0 < dt) :
    (g.toParams hg θAmb θMin θMax dt hBand hdt).ρ =
      60 * (0.04 * (2 * g.volume / g.height +
        2 * Real.sqrt (Real.pi * g.volume * g.height)) / g.insulationThickness) /
        (4186000 * g.volume) := by
  unfold WaterHeaterGeometry.toParams; rfl

/-- Heat-capacity factor `\sigma` derived from cylindrical geometry `g`. -/
theorem WaterHeaterGeometry.toParams_σ (g : WaterHeaterGeometry) (hg : g.InPhysicalRange)
    (θAmb θMin θMax dt : ℝ) (hBand : θMin < θMax) (hdt : 0 < dt) :
    (g.toParams hg θAmb θMin θMax dt hBand hdt).σ = 60 / (4186000 * g.volume) := by
  unfold WaterHeaterGeometry.toParams; rfl

/-- Heating power `pMax` derived from cylindrical geometry `g`. -/
theorem WaterHeaterGeometry.toParams_pMax (g : WaterHeaterGeometry) (hg : g.InPhysicalRange)
    (θAmb θMin θMax dt : ℝ) (hBand : θMin < θMax) (hdt : 0 < dt) :
    (g.toParams hg θAmb θMin θMax dt hBand hdt).pMax = g.resistancePower := by
  unfold WaterHeaterGeometry.toParams; rfl

/-- Ambient room temperature `θAmb` stored in `WaterHeaterGeometry.toParams`. -/
theorem WaterHeaterGeometry.toParams_θAmb (g : WaterHeaterGeometry) (hg : g.InPhysicalRange)
    (θAmb θMin θMax dt : ℝ) (hBand : θMin < θMax) (hdt : 0 < dt) :
    (g.toParams hg θAmb θMin θMax dt hBand hdt).θAmb = θAmb := by
  unfold WaterHeaterGeometry.toParams; rfl

/-- Time step `dt` stored in `WaterHeaterGeometry.toParams`. -/
theorem WaterHeaterGeometry.toParams_dt (g : WaterHeaterGeometry) (hg : g.InPhysicalRange)
    (θAmb θMin θMax dt : ℝ) (hBand : θMin < θMax) (hdt : 0 < dt) :
    (g.toParams hg θAmb θMin θMax dt hBand hdt).dt = dt := by
  unfold WaterHeaterGeometry.toParams; rfl

/-- Continuous-time water heater thermal ODE right-hand side (`\label{e:ODE}`, `main.tex:181`). -/
def odeRhs (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) : ℝ :=
  -p.ρ * (θ - p.θAmb) + p.σ * (if m then p.pMax else 0) - p.σ * drain
/-- Unfolding equation for `odeRhs`. -/
theorem odeRhs_def (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) :
    odeRhs p θ m drain = -p.ρ * (θ - p.θAmb) + p.σ * (if m then p.pMax else 0) - p.σ * drain := by
  unfold odeRhs; rfl
/-- Forward Euler temperature step `\theta + \delta t \cdot \mathrm{odeRhs}` of `\eqref{e:ODE}`
(`main.tex:181`; note `main.tex:473` omits `\delta t` on `-\sigma\epsilon_t`). -/
def tempStep (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) : ℝ :=
  θ + p.dt * odeRhs p θ m drain
/-- Unfolding equation for `tempStep`. -/
theorem tempStep_def (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) :
    tempStep p θ m drain = θ + p.dt * odeRhs p θ m drain := by
  unfold tempStep; rfl
/-- Expanded form of `tempStep` discretizing `\eqref{e:ODE}` (`main.tex:181`; cf. `main.tex:473`).
-/
theorem tempStep_eq_expanded (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) :
    tempStep p θ m drain = θ - p.ρ * p.dt * (θ - p.θAmb) +
      p.σ * p.dt * (if m then p.pMax else 0) - p.σ * p.dt * drain := by unfold tempStep odeRhs; ring
/-- Literal sign-flipped discretization appearing in `main.tex:189`. -/
def literalEqDiffStep (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) : ℝ :=
  θ - (p.ρ * (θ - p.θAmb) + p.σ * (if m then p.pMax else 0) - p.σ * drain) * p.dt
/-- Unfolding equation for `literalEqDiffStep`. -/
theorem literalEqDiffStep_def (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) :
    literalEqDiffStep p θ m drain =
      θ - (p.ρ * (θ - p.θAmb) + p.σ * (if m then p.pMax else 0) - p.σ * drain) * p.dt := by
  unfold literalEqDiffStep; rfl
/-- Difference between `tempStep` of `\eqref{e:ODE}` and `literalEqDiffStep`. -/
theorem tempStep_sub_literalEqDiffStep (p : WaterHeaterParams) (θ : ℝ) (m : Bool) (drain : ℝ) :
    tempStep p θ m drain - literalEqDiffStep p θ m drain =
      2 * p.dt * (p.σ * (if m then p.pMax else 0) - p.σ * drain) := by
  unfold tempStep odeRhs literalEqDiffStep; ring

/-- Discrete-time water heater trajectory `\{(\theta_t, m_t)\}_{0 \le t \le T}` (`main.tex:193`). -/
abbrev Trajectory (T : ℕ) := Fin (T + 1) → ℝ × Bool
/-- Initial state `(\theta_0, m_0)` of a water heater trajectory (`main.tex:269`). -/
@[expose] def trajInit {T : ℕ} (x : Trajectory T) : ℝ × Bool := x 0
/-- Unfolding equation for `trajInit`. -/
theorem trajInit_def {T : ℕ} (x : Trajectory T) : trajInit x = x 0 := rfl
/-- Nominal thermostatic deadband relay update (`main.tex:475-481`). -/
noncomputable def nominalModeUpdate (θMin θMax : ℝ) (m : Bool) (θNext : ℝ) : Bool :=
  if θMax ≤ θNext then false else if θNext ≤ θMin then true else m
/-- Single-step nominal transition `(\theta_t, m_t) \mapsto (\theta_{t+1}, m_{t+1})`. -/
noncomputable def nominalStep (p : WaterHeaterParams) (drain : ℝ) (s : ℝ × Bool) : ℝ × Bool :=
  let θNext := tempStep p s.1 s.2 drain; (θNext, nominalModeUpdate p.θMin p.θMax s.2 θNext)
/-- Nominal uncontrolled water heater trajectory (`main.tex:470-486`). -/
@[expose] noncomputable def nominalTrajectory {T : ℕ} (p : WaterHeaterParams) (init : ℝ × Bool)
    (drains : Fin T → ℝ) : Trajectory T := fun t ↦
  Nat.rec init (fun k prev ↦ nominalStep p (if h : k < T then drains ⟨k, h⟩ else 0) prev) t.1
@[simp] theorem nominalTrajectory_zero {T : ℕ} (p : WaterHeaterParams) (init : ℝ × Bool)
    (drains : Fin T → ℝ) : nominalTrajectory p init drains 0 = init := rfl
theorem nominalTrajectory_succ {T : ℕ} (p : WaterHeaterParams) (init : ℝ × Bool)
    (drains : Fin T → ℝ) (t : Fin T) : nominalTrajectory p init drains t.succ =
      nominalStep p (drains t) (nominalTrajectory p init drains t.castSucc) := by
  simp [nominalTrajectory, t.isLt]
/-- Consistency of `nominalModeUpdate` across upper, lower, and interior thermostat zones. -/
theorem nominalModeUpdate_band_consistent {θMin θMax : ℝ} (hBand : θMin < θMax)
    (m : Bool) (θNext : ℝ) :
    (θMax ≤ θNext → nominalModeUpdate θMin θMax m θNext = false) ∧
    (θNext ≤ θMin → nominalModeUpdate θMin θMax m θNext = true) ∧
    (θMin < θNext → θNext < θMax → nominalModeUpdate θMin θMax m θNext = m) := by
  unfold nominalModeUpdate
  exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [not_le.mpr (lt_of_le_of_lt h hBand), h],
    fun h1 h2 ↦ by simp [not_le.mpr h2, not_le.mpr h1]⟩

/-- Controlled power-mode update allowing interior switches at `t₁, t₂` (`main.tex:528-536`). -/
noncomputable def controlledModeUpdate (θMin θMax : ℝ) (t₁ t₂ t : ℕ) (m : Bool)
    (θNext : ℝ) : Bool :=
  if θMax ≤ θNext then false else if θNext ≤ θMin then true
  else if t = t₁ ∨ t = t₂ then !m else m
/-- Single-step controlled transition with allowed interior switch indices `t₁, t₂`. -/
noncomputable def controlledStep (p : WaterHeaterParams) (t₁ t₂ t : ℕ) (drain : ℝ)
    (s : ℝ × Bool) : ℝ × Bool :=
  (tempStep p s.1 s.2 drain,
    controlledModeUpdate p.θMin p.θMax t₁ t₂ t s.2 (tempStep p s.1 s.2 drain))
/-- Controlled trajectory with at most two scheduled interior switches `t₁, t₂`
(`\label{fig:2switchTraj}`, `main.tex:505-536`). -/
@[expose] noncomputable def controlledTrajectory {T : ℕ} (p : WaterHeaterParams) (t₁ t₂ : ℕ)
    (init : ℝ × Bool) (drains : Fin T → ℝ) : Trajectory T := fun t ↦
  Nat.rec init
    (fun k prev ↦ controlledStep p t₁ t₂ k (if h : k < T then drains ⟨k, h⟩ else 0) prev) t.1
@[simp] theorem controlledTrajectory_zero {T : ℕ} (p : WaterHeaterParams) (t₁ t₂ : ℕ)
    (init : ℝ × Bool) (drains : Fin T → ℝ) :
    controlledTrajectory p t₁ t₂ init drains 0 = init := rfl
theorem controlledTrajectory_succ {T : ℕ} (p : WaterHeaterParams) (t₁ t₂ : ℕ)
    (init : ℝ × Bool) (drains : Fin T → ℝ) (t : Fin T) :
    controlledTrajectory p t₁ t₂ init drains t.succ = controlledStep p t₁ t₂ t.1 (drains t)
      (controlledTrajectory p t₁ t₂ init drains t.castSucc) := by
  simp [controlledTrajectory, t.isLt]
/-- Number of interior mode switches along a trajectory (`main.tex:505`). -/
noncomputable def interiorSwitchCount {T : ℕ} (θMin θMax : ℝ) (x : Trajectory T) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦
    θMin < (x t.succ).1 ∧ (x t.succ).1 < θMax ∧ (x t.succ).2 ≠ (x t.castSucc).2).card
/-- Every trajectory generated by `controlledTrajectory` performs at most 2 interior switches. -/
theorem controlledTrajectory_interiorSwitchCount_le_two {T : ℕ} (p : WaterHeaterParams)
    (t₁ t₂ : ℕ) (init : ℝ × Bool) (drains : Fin T → ℝ) :
    interiorSwitchCount p.θMin p.θMax (controlledTrajectory p t₁ t₂ init drains) ≤ 2 := by
  let A (k : ℕ) := Finset.univ.filter fun t : Fin T ↦ t.1 = k
  have hsub : (Finset.univ.filter fun t : Fin T ↦
      p.θMin < (controlledTrajectory p t₁ t₂ init drains t.succ).1 ∧
      (controlledTrajectory p t₁ t₂ init drains t.succ).1 < p.θMax ∧
      (controlledTrajectory p t₁ t₂ init drains t.succ).2 ≠
        (controlledTrajectory p t₁ t₂ init drains t.castSucc).2) ⊆ A t₁ ∪ A t₂ := fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      controlledTrajectory_succ, controlledStep, controlledModeUpdate] at ht
    obtain ⟨h1, h2, hne⟩ := ht; simp only [not_le.mpr h2, ↓reduceIte, not_le.mpr h1] at hne
    have hc : t.1 = t₁ ∨ t.1 = t₂ := by by_contra hnc; simp [hnc] at hne
    exact hc.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, h⟩))
      fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, h⟩)
  have hcard (k : ℕ) : (A k).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (by linarith [hcard t₁, hcard t₂]))

/-- Uncontrolled nominal trajectories perform zero interior switches. -/
theorem nominalTrajectory_interiorSwitchCount_eq_zero {T : ℕ} (p : WaterHeaterParams)
    (init : ℝ × Bool) (drains : Fin T → ℝ) :
    interiorSwitchCount p.θMin p.θMax (nominalTrajectory p init drains) = 0 := by
  unfold interiorSwitchCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ⟨h1, h2, hne⟩
  rw [nominalTrajectory_succ, nominalStep] at h1 h2 hne
  simp only [nominalModeUpdate, not_le.mpr h1, not_le.mpr h2, ↓reduceIte] at hne
  exact hne rfl

end WaterHeaterPhysics

section FinitePopulationAndConstraints

/-- Normalized aggregate consumption `G_t = \frac{1}{N} \sum_{i=1}^N m_t^i` (`main.tex:632`). -/
noncomputable def aggregateConsumption (N T : ℕ) (X : Fin N → Trajectory T)
    (t : Fin (T + 1)) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, if (X i t).2 then 1 else 0
/-- Finite-population constraint feasibility (`\label{e:ConstraintsN}`, `main.tex:222`). -/
def FiniteFeasible {N T A : ℕ} (f : Trajectory T → Fin A → ℝ) (Y : Fin N → Trajectory T) : Prop :=
  ∀ a : Fin A, ∑ i : Fin N, f (Y i) a ≤ 0
/-- Finite-population total transport cost `\sum_{i=1}^N c(X^i, Y^i)`. -/
def finiteObjective {N T : ℕ} (c : Trajectory T × Trajectory T → ℝ)
    (X Y : Fin N → Trajectory T) : ℝ := ∑ i : Fin N, c (X i, Y i)
/-- Discretized thermal dynamics consistency along a trajectory `y`. -/
def FollowsDiscreteThermalDynamics {T : ℕ} (p : WaterHeaterParams)
    (drains : Fin T → ℝ) (y : Trajectory T) : Prop :=
  ∀ t : Fin T, (y t.succ).1 = tempStep p (y t.castSucc).1 (y t.castSucc).2 (drains t)
/-- Every nominal rollout satisfies `FollowsDiscreteThermalDynamics`. -/
theorem nominalTrajectory_followsDiscreteThermalDynamics {T : ℕ} (p : WaterHeaterParams)
    (init : ℝ × Bool) (drains : Fin T → ℝ) :
    FollowsDiscreteThermalDynamics p drains (nominalTrajectory p init drains) := fun t ↦ by
  simp [nominalTrajectory_succ, nominalStep]
/-- Every two-switch controlled rollout satisfies `FollowsDiscreteThermalDynamics`. -/
theorem controlledTrajectory_followsDiscreteThermalDynamics {T : ℕ} (p : WaterHeaterParams)
    (t₁ t₂ : ℕ) (init : ℝ × Bool) (drains : Fin T → ℝ) :
    FollowsDiscreteThermalDynamics p drains (controlledTrajectory p t₁ t₂ init drains) :=
  fun t ↦ by simp [controlledTrajectory_succ, controlledStep]
/-- Admissible population `{Y^i}_{1 \le i \le N}` for `\eqref{e:ProbN}` (`main.tex:231-237`;
note `main.tex:234` prints `K` as a typo for `N`). -/
def FiniteProblemAdmissible {N T A : ℕ} (p : WaterHeaterParams)
    (drains : Fin N → Fin T → ℝ) (f : Trajectory T → Fin A → ℝ)
    (X Y : Fin N → Trajectory T) : Prop :=
  FiniteFeasible f Y ∧
  (∀ i : Fin N, trajInit (X i) = trajInit (Y i)) ∧
  (∀ i : Fin N, FollowsDiscreteThermalDynamics p (drains i) (Y i))
/-- Optimal finite-population value for `\eqref{e:ProbN}` (`main.tex:231-237`). -/
noncomputable def finiteProblemValue {N T A : ℕ} (p : WaterHeaterParams)
    (drains : Fin N → Fin T → ℝ) (c : Trajectory T × Trajectory T → ℝ)
    (f : Trajectory T → Fin A → ℝ) (X : Fin N → Trajectory T) : ℝ :=
  sInf {v : ℝ | ∃ Y : Fin N → Trajectory T,
    FiniteProblemAdmissible p drains f X Y ∧ v = finiteObjective c X Y}

/-- Exact equivalence between `\eqref{e:ConstraintsN}` and `\hat{\mu}_N \in \mathcal{P}_f` using
`TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem finiteFeasible_iff_empirical_mem_momentSet {N T A : ℕ} (hN : 1 ≤ N)
    (f : Trajectory T → Fin A → ℝ) (Y : Fin N → Trajectory T) :
    FiniteFeasible f Y ↔
      (TauCeti.Probability.empiricalFiniteMeasure Y : Measure (Trajectory T)) ∈ momentSet f := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.empiricalFiniteMeasure Y : Measure (Trajectory T)) :=
    TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure Y
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hint (g : Trajectory T → ℝ) :
      Integrable g (TauCeti.Probability.empiricalFiniteMeasure Y : Measure (Trajectory T)) ∧
        ∫ x, g x ∂(TauCeti.Probability.empiricalFiniteMeasure Y : Measure (Trajectory T)) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, g (Y i) := by
    refine ⟨?_, ?_⟩
    · rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
      exact integrable_finsetSum_measure.mpr fun i _ ↦
        (integrable_dirac (by simp)).smul_measure (by simp [show N ≠ 0 by omega])
    · rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [Fintype.card_fin, smul_eq_mul]
  simp only [FiniteFeasible, momentSet_def, perturbedMomentSet_def, Set.mem_ofPred_eq,
    Pi.zero_apply]
  refine ⟨fun h ↦ ⟨hprob, fun a ↦ ⟨(hint _).1, ?_⟩⟩, fun ⟨_, h⟩ a ↦ ?_⟩
  · rw [(hint _).2]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hNpos.le) (h a)
  · have ha := (h a).2; rw [(hint _).2] at ha
    nlinarith [inv_pos.mpr hNpos, inv_mul_cancel₀ hNpos.ne']

private lemma sum_diff_sub_div_le_zero {N : ℕ} (hNpos : (0 : ℝ) < N) (f g : Fin N → ℝ) (d : ℝ) :
    (∑ i : Fin N, (f i - g i - d / N)) ≤ 0 ↔
      (N : ℝ)⁻¹ * (∑ i : Fin N, f i) - (N : ℝ)⁻¹ * (∑ i : Fin N, g i) ≤ d / N := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) (inv_nonneg.mpr hNpos.le)
    rwa [mul_sub, inv_mul_eq_div (N : ℝ) d] at hm
  · have hm := mul_le_mul_of_nonneg_left h hNpos.le
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul,
      mul_div_cancel₀ _ hNpos.ne'] at hm; linarith

/-- Signal tracking constraint family (`\label{e:tracking}`, `main.tex:545-563`). -/
noncomputable def trackingConstraints (N T : ℕ) (r : Fin T → ℝ) (x : Trajectory T)
    (a : Fin (2 * T)) : ℝ :=
  if ha : a.1 < T then let t : Fin T := ⟨a.1, ha⟩; (if (x t.succ).2 then 1 else 0) - r t / N
  else let t : Fin T := ⟨a.1 - T, by omega⟩; r t / N - (if (x t.succ).2 then 1 else 0)

/-- Finite feasibility under `trackingConstraints` iff `G_{t+1} = r_t / N`. -/
theorem finiteFeasible_trackingConstraints_iff {N T : ℕ} (hN : 1 ≤ N) (r : Fin T → ℝ)
    (Y : Fin N → Trajectory T) : FiniteFeasible (trackingConstraints N T r) Y ↔
      ∀ t : Fin T, aggregateConsumption N T Y t.succ = r t / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let c (t : Fin T) (i : Fin N) : ℝ := if (Y i t.succ).2 then 1 else 0
  refine ⟨fun h t ↦ ?_, fun h a ↦ ?_⟩
  · have h1 := (sum_diff_sub_div_le_zero hNpos (c t) (fun _ ↦ 0) (r t)).mp
      (by simpa [trackingConstraints, t.isLt, c] using h ⟨t.1, by omega⟩)
    have h2 := (sum_diff_sub_div_le_zero hNpos (fun _ ↦ 0) (c t) (-r t)).mp (by
      simpa [trackingConstraints, not_lt.mpr (Nat.le_add_right T t.1), Nat.add_sub_cancel_left,
        neg_div, sub_eq_add_neg, add_comm, c] using h ⟨T + t.1, by omega⟩)
    simp only [Finset.sum_const_zero, mul_zero, sub_zero, zero_sub, neg_div] at h1 h2
    unfold aggregateConsumption; dsimp only [c] at h1 h2; linarith
  · by_cases ha : a.1 < T
    · let t : Fin T := ⟨a.1, ha⟩; have ht := h t; unfold aggregateConsumption at ht
      simpa [trackingConstraints, ha, t, c] using (sum_diff_sub_div_le_zero hNpos (c t)
        (fun _ ↦ 0) (r t)).mpr (by simpa [c] using ht.le)
    · let t : Fin T := ⟨a.1 - T, by omega⟩; have ht := h t; unfold aggregateConsumption at ht
      simpa [trackingConstraints, ha, t, neg_div, sub_eq_add_neg, add_comm, c] using
        (sum_diff_sub_div_le_zero hNpos (fun _ ↦ 0) (c t) (-r t)).mpr
        (by simp only [Finset.sum_const_zero, mul_zero, zero_sub, c, ht, neg_div, le_refl])

/-- Consumption upper-bound constraint family (`\label{e:upperb}`, `main.tex:571-583`). -/
noncomputable def upperBoundConstraints (N T : ℕ) (u : Fin T → ℝ) (x : Trajectory T)
    (t : Fin T) : ℝ := (if (x t.succ).2 then 1 else 0) - u t / (N : ℝ)

/-- Finite feasibility under `upperBoundConstraints` iff `G_{t+1} \le u_t / N`. -/
theorem finiteFeasible_upperBoundConstraints_iff {N T : ℕ} (hN : 1 ≤ N) (u : Fin T → ℝ)
    (Y : Fin N → Trajectory T) : FiniteFeasible (upperBoundConstraints N T u) Y ↔
      ∀ t : Fin T, aggregateConsumption N T Y t.succ ≤ u t / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine forall_congr' fun t ↦ ?_
  simpa [upperBoundConstraints, aggregateConsumption] using
    sum_diff_sub_div_le_zero hNpos (fun i ↦ if (Y i t.succ).2 then 1 else 0) (fun _ ↦ 0) (u t)

/-- Consumption ramp constraint family (`\label{e:gradconstraints}`, `main.tex:590-608`). -/
noncomputable def rampConstraints (N T : ℕ) (dPlus dMinus : Fin (T - 1) → ℝ) (x : Trajectory T)
    (a : Fin (2 * (T - 1))) : ℝ :=
  if ha : a.1 < T - 1 then let t : Fin (T - 1) := ⟨a.1, ha⟩
    (if (x ⟨t.1 + 2, by omega⟩).2 then 1 else 0) -
      (if (x ⟨t.1 + 1, by omega⟩).2 then 1 else 0) - dPlus t / (N : ℝ)
  else let t : Fin (T - 1) := ⟨a.1 - (T - 1), by omega⟩
    (if (x ⟨t.1 + 1, by omega⟩).2 then 1 else 0) -
      (if (x ⟨t.1 + 2, by omega⟩).2 then 1 else 0) - dMinus t / (N : ℝ)

/-- Finite feasibility under `rampConstraints` iff
`-d^-_t / N \le G_{t+2} - G_{t+1} \le d^+_t / N`. -/
theorem finiteFeasible_rampConstraints_iff {N T : ℕ} (hN : 1 ≤ N)
    (dPlus dMinus : Fin (T - 1) → ℝ) (Y : Fin N → Trajectory T) :
    FiniteFeasible (rampConstraints N T dPlus dMinus) Y ↔
      ∀ t : Fin (T - 1), -(dMinus t / (N : ℝ)) ≤ aggregateConsumption N T Y ⟨t.1 + 2, by omega⟩ -
          aggregateConsumption N T Y ⟨t.1 + 1, by omega⟩ ∧
        aggregateConsumption N T Y ⟨t.1 + 2, by omega⟩ -
          aggregateConsumption N T Y ⟨t.1 + 1, by omega⟩ ≤ dPlus t / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let c (k : ℕ) (hk : k < T + 1) (i : Fin N) : ℝ := if (Y i ⟨k, hk⟩).2 then 1 else 0
  refine ⟨fun h t ↦ ?_, fun h a ↦ ?_⟩
  · have h1 := (sum_diff_sub_div_le_zero hNpos (c (t.1 + 2) (by omega)) (c (t.1 + 1) (by omega))
      (dPlus t)).mp (by simpa [rampConstraints, t.isLt, c] using h ⟨t.1, by omega⟩)
    have h2 := (sum_diff_sub_div_le_zero hNpos (c (t.1 + 1) (by omega)) (c (t.1 + 2) (by omega))
      (dMinus t)).mp (by simpa [rampConstraints, not_lt.mpr (Nat.le_add_right (T - 1) t.1),
        Nat.add_sub_cancel_left, c] using h ⟨(T - 1) + t.1, by omega⟩)
    unfold aggregateConsumption; dsimp only [c] at h1 h2; exact ⟨by linarith, h1⟩
  · by_cases ha : a.1 < T - 1
    · simpa [rampConstraints, ha, c] using (sum_diff_sub_div_le_zero hNpos
        (c (a.1 + 2) (by omega)) (c (a.1 + 1) (by omega)) (dPlus ⟨a.1, ha⟩)).mpr
        (by simpa [aggregateConsumption, c] using (h ⟨a.1, ha⟩).2)
    · simpa [rampConstraints, ha, c] using (sum_diff_sub_div_le_zero hNpos
        (c (a.1 - (T - 1) + 1) (by omega)) (c (a.1 - (T - 1) + 2) (by omega))
        (dMinus ⟨a.1 - (T - 1), by omega⟩)).mpr (by
          unfold aggregateConsumption at h; dsimp only [c]
          linarith [(h ⟨a.1 - (T - 1), by omega⟩).1])

/-- Indicator local cost `c(X, Y) = \mathbf{1}_{X \ne Y}` (`main.tex:615`). -/
noncomputable def indicatorCost {𝒳 : Type*} (p : 𝒳 × 𝒳) : ℝ :=
  @ite ℝ (p.1 = p.2) (Classical.propDecidable _) 0 1

theorem indicatorCost_nonneg {𝒳 : Type*} (p : 𝒳 × 𝒳) : 0 ≤ indicatorCost p := by
  unfold indicatorCost; split_ifs <;> norm_num
theorem indicatorCost_eq_zero_iff {𝒳 : Type*} (x y : 𝒳) : indicatorCost (x, y) = 0 ↔ x = y := by
  unfold indicatorCost; split_ifs with h <;> simp_all
theorem indicatorCost_eq_one_iff {𝒳 : Type*} (x y : 𝒳) : indicatorCost (x, y) = 1 ↔ x ≠ y := by
  unfold indicatorCost; split_ifs with h <;> simp_all
theorem indicatorCost_symm {𝒳 : Type*} (x y : 𝒳) :
    indicatorCost (x, y) = indicatorCost (y, x) := by
  unfold indicatorCost; split_ifs <;> simp_all [Ne.symm]
theorem indicatorCost_triangle {𝒳 : Type*} (x y z : 𝒳) :
    indicatorCost (x, z) ≤ indicatorCost (x, y) + indicatorCost (y, z) := by
  unfold indicatorCost; split_ifs <;> simp_all

/-- Alternative daily total consumption difference cost (`main.tex:627`). -/
def consumptionDiffCost {T : ℕ} (p : Trajectory T × Trajectory T) : ℝ :=
  |(∑ t : Fin T, if (p.1 t.succ).2 then (1 : ℝ) else 0) -
   (∑ t : Fin T, if (p.2 t.succ).2 then (1 : ℝ) else 0)|
/-- Alternative end-of-day terminal temperature difference cost (`main.tex:627`). -/
def terminalTempCost {T : ℕ} (p : Trajectory T × Trajectory T) : ℝ :=
  |(p.1 (Fin.last T)).1 - (p.2 (Fin.last T)).1|
/-- Alternative switching-count difference cost (`main.tex:627`). -/
noncomputable def switchCountCost {T : ℕ} (θMin θMax : ℝ) (p : Trajectory T × Trajectory T) :
    ℝ :=
  |((interiorSwitchCount θMin θMax p.1 : ℝ) - (interiorSwitchCount θMin θMax p.2 : ℝ))|
theorem switchCountCost_nonneg {T : ℕ} (θMin θMax : ℝ) (p : Trajectory T × Trajectory T) :
    0 ≤ switchCountCost θMin θMax p := abs_nonneg _
theorem switchCountCost_symm {T : ℕ} (θMin θMax : ℝ) (x y : Trajectory T) :
    switchCountCost θMin θMax (x, y) = switchCountCost θMin θMax (y, x) := by
  unfold switchCountCost; exact abs_sub_comm _ _

end FinitePopulationAndConstraints

section AlgorithmsAndMPC

/-- Population Monte Carlo gradient estimator in Algorithm 2 (`\label{a:Evaluation}`, lines 7-9). -/
noncomputable def evalPopulationGrad {𝒳 : Type*} {N Z A : ℕ} (w : 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ)
    (samples : Fin N → Fin Z → 𝒳) (a : Fin A) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (Z : ℝ)⁻¹ * ∑ z : Fin Z, w (samples i z) * f (samples i z) a
/-- Extract up to two interior switch time indices from a trajectory `y` (defaulting to `T`). -/
noncomputable def extractSwitchPair {T : ℕ} (θMin θMax : ℝ) (y : Trajectory T) : ℕ × ℕ :=
  let sw := ((Finset.univ.filter fun t : Fin T ↦ θMin < (y t.succ).1 ∧ (y t.succ).1 < θMax ∧
    (y t.succ).2 ≠ (y t.castSucc).2).sort (· ≤ ·)).map Fin.val
  (sw.headD T, sw.tail.headD T)
/-- Validation rollout `\tilde{Y}^i` in Algorithm 2 (`\label{a:Evaluation}`, line 14). -/
noncomputable def evalTrajectoryWithSwitches {T : ℕ} (p : WaterHeaterParams)
    (y : Trajectory T) (valDrains : Fin T → ℝ) : Trajectory T :=
  let sw := extractSwitchPair p.θMin p.θMax y
  controlledTrajectory p sw.1 sw.2 (trajInit y) valDrains
/-- Every validation rollout `\tilde{Y}^i` produced by Algorithm 2 has at most 2 interior
switches (`\label{a:Evaluation}`, line 14). -/
theorem evalTrajectoryWithSwitches_switchCount_le_two {T : ℕ} (p : WaterHeaterParams)
    (y : Trajectory T) (valDrains : Fin T → ℝ) :
    interiorSwitchCount p.θMin p.θMax (evalTrajectoryWithSwitches p y valDrains) ≤ 2 :=
  controlledTrajectory_interiorSwitchCount_le_two p _ _ (trajInit y) valDrains

/-- Population state for Model Predictive Control (`\label{a:MPC}`, `main.tex:786-799`). -/
structure MPCState (N : ℕ) where
  /-- Current `(θ_t^i, m_t^i)` state per water heater. -/ state : Fin N → ℝ × Bool
  /-- Remaining interior switch budget (`0..2`) per water heater. -/ remainingSwitches : Fin N → ℕ
  /-- Cumulative interior switches used per water heater. -/ usedSwitches : Fin N → ℕ
/-- Initial MPC population state with full budget of `2` interior switches per water heater. -/
def mpcInit {N : ℕ} (x₀ : Fin N → ℝ × Bool) : MPCState N where
  state := x₀; remainingSwitches := fun _ ↦ 2; usedSwitches := fun _ ↦ 0
/-- Single receding-horizon MPC step (`\label{a:MPC}`, lines 4-7, `main.tex:793-796`). -/
noncomputable def mpcStep {N : ℕ} (p : WaterHeaterParams) (drains : Fin N → ℝ)
    (proposedMode : Fin N → Bool) (s : MPCState N) : MPCState N where
  state i := let θ := tempStep p (s.state i).1 (s.state i).2 (drains i); let cur := (s.state i).2
    (θ, if p.θMax ≤ θ then false else if θ ≤ p.θMin then true
      else if 0 < s.remainingSwitches i ∧ proposedMode i ≠ cur then proposedMode i else cur)
  remainingSwitches i := if p.θMin < tempStep p (s.state i).1 (s.state i).2 (drains i) ∧
      tempStep p (s.state i).1 (s.state i).2 (drains i) < p.θMax ∧
      0 < s.remainingSwitches i ∧ proposedMode i ≠ (s.state i).2 then
    s.remainingSwitches i - 1 else s.remainingSwitches i
  usedSwitches i := if p.θMin < tempStep p (s.state i).1 (s.state i).2 (drains i) ∧
      tempStep p (s.state i).1 (s.state i).2 (drains i) < p.θMax ∧
      0 < s.remainingSwitches i ∧ proposedMode i ≠ (s.state i).2 then
    s.usedSwitches i + 1 else s.usedSwitches i

private noncomputable def mpcSeq {N T : ℕ} (p : WaterHeaterParams) (x₀ : Fin N → ℝ × Bool)
    (drains : Fin T → Fin N → ℝ) (proposedModes : Fin T → Fin N → Bool) : ℕ → MPCState N
  | 0 => mpcInit x₀
  | k + 1 => if hk : k < T then
      mpcStep p (drains ⟨k, hk⟩) (proposedModes ⟨k, hk⟩) (mpcSeq p x₀ drains proposedModes k)
    else mpcSeq p x₀ drains proposedModes k
/-- Full `T`-step MPC execution (`\label{a:MPC}`, `main.tex:792-797`). -/
noncomputable def mpcRun {N T : ℕ} (p : WaterHeaterParams) (x₀ : Fin N → ℝ × Bool)
    (drains : Fin T → Fin N → ℝ) (proposedModes : Fin T → Fin N → Bool) :
    Fin (T + 1) → MPCState N := fun t ↦ mpcSeq p x₀ drains proposedModes t.1

private lemma mpcStep_budget_conservation {N : ℕ} (p : WaterHeaterParams) (drains : Fin N → ℝ)
    (proposedMode : Fin N → Bool) (s : MPCState N)
    (hinv : ∀ i, s.usedSwitches i + s.remainingSwitches i = 2) (i : Fin N) :
    (mpcStep p drains proposedMode s).usedSwitches i +
      (mpcStep p drains proposedMode s).remainingSwitches i = 2 := by
  unfold mpcStep; dsimp only; split_ifs <;> have := hinv i <;> omega

private lemma mpcStep_usedSwitches_eq {N : ℕ} (p : WaterHeaterParams) (drains : Fin N → ℝ)
    (proposedMode : Fin N → Bool) (s : MPCState N) (i : Fin N) :
    (mpcStep p drains proposedMode s).usedSwitches i = s.usedSwitches i +
      (if p.θMin < ((mpcStep p drains proposedMode s).state i).1 ∧
          ((mpcStep p drains proposedMode s).state i).1 < p.θMax ∧
          ((mpcStep p drains proposedMode s).state i).2 ≠ (s.state i).2 then 1 else 0) := by
  unfold mpcStep; dsimp only
  suffices ∀ θ : ℝ, (if p.θMin < θ ∧ θ < p.θMax ∧ 0 < s.remainingSwitches i ∧
      proposedMode i ≠ (s.state i).2 then s.usedSwitches i + 1 else s.usedSwitches i) =
      s.usedSwitches i + (if p.θMin < θ ∧ θ < p.θMax ∧ (if p.θMax ≤ θ then false else
        if θ ≤ p.θMin then true else if 0 < s.remainingSwitches i ∧
          proposedMode i ≠ (s.state i).2 then proposedMode i else (s.state i).2) ≠
        (s.state i).2 then 1 else 0) from this (tempStep p (s.state i).1 (s.state i).2 (drains i))
  intro θ; by_cases h1 : p.θMin < θ <;> by_cases h2 : θ < p.θMax
  · by_cases h3 : 0 < s.remainingSwitches i ∧ proposedMode i ≠ (s.state i).2 <;>
      simp [h1, h2, not_le.mpr h1, not_le.mpr h2, h3]
  all_goals simp [h1, h2]

private lemma card_filter_lt_succ {T : ℕ} (P : ℕ → Prop) [DecidablePred P] {k : ℕ} (hk : k < T) :
    (Finset.univ.filter fun t : Fin T ↦ t.1 < k + 1 ∧ P t.1).card =
      (Finset.univ.filter fun t : Fin T ↦ t.1 < k ∧ P t.1).card + if P k then 1 else 0 := by
  simp only [Finset.card_filter]
  have h1 : ∑ t : Fin T, (if t.1 < k + 1 ∧ P t.1 then 1 else 0) =
      ∑ t : Fin T, ((if t.1 < k ∧ P t.1 then 1 else 0) +
        if t = ⟨k, hk⟩ ∧ P k then 1 else 0) := Finset.sum_congr rfl fun t _ ↦ by
    rcases lt_trichotomy t.1 k with h | h | h
    · simp [h, show t.1 < k + 1 by omega, show t ≠ ⟨k, hk⟩ from fun he ↦ h.ne (congrArg Fin.val he)]
    · have h2 : t = ⟨k, hk⟩ := Fin.ext h; subst h2; simp
    · simp [not_lt.mpr h.le, show ¬ t.1 < k + 1 by omega,
        show t ≠ ⟨k, hk⟩ from fun he ↦ h.ne' (congrArg Fin.val he)]
  rw [h1, Finset.sum_add_distrib, show (∑ t : Fin T, if t = ⟨k, hk⟩ ∧ P k then 1 else 0) =
    if P k then 1 else 0 by by_cases hPk : P k <;> simp [hPk]]

/-- Switch-budget invariant for Algorithm 3: at every step `t`, every water
heater has `0 \le \text{remainingSwitches} \le 2` and at most `2` cumulative interior switches. -/
theorem mpcRun_switchBudget_invariant {N T : ℕ} (p : WaterHeaterParams)
    (x₀ : Fin N → ℝ × Bool) (drains : Fin T → Fin N → ℝ)
    (proposedModes : Fin T → Fin N → Bool) (i : Fin N) :
    (∀ t : Fin (T + 1), 0 ≤ (mpcRun p x₀ drains proposedModes t).remainingSwitches i ∧
      (mpcRun p x₀ drains proposedModes t).remainingSwitches i ≤ 2 ∧
      (mpcRun p x₀ drains proposedModes t).usedSwitches i +
        (mpcRun p x₀ drains proposedModes t).remainingSwitches i = 2) ∧
    interiorSwitchCount p.θMin p.θMax
      (fun t ↦ (mpcRun p x₀ drains proposedModes t).state i) ≤ 2 := by
  have hseq (k : ℕ) (j : Fin N) : (mpcSeq p x₀ drains proposedModes k).usedSwitches j +
      (mpcSeq p x₀ drains proposedModes k).remainingSwitches j = 2 := by
    induction k generalizing j with
    | zero => simp [mpcSeq, mpcInit]
    | succ k ih => by_cases hk : k < T <;> simp [mpcSeq, hk, mpcStep_budget_conservation, ih]
  refine ⟨fun t ↦ ⟨Nat.zero_le _, by have := hseq t.1 i; unfold mpcRun; omega, hseq t.1 i⟩, ?_⟩
  let sw (k : ℕ) : Prop := p.θMin < ((mpcSeq p x₀ drains proposedModes (k + 1)).state i).1 ∧
    ((mpcSeq p x₀ drains proposedModes (k + 1)).state i).1 < p.θMax ∧
    ((mpcSeq p x₀ drains proposedModes (k + 1)).state i).2 ≠
      ((mpcSeq p x₀ drains proposedModes k).state i).2
  have hcount (k : ℕ) (hk : k ≤ T) : (Finset.univ.filter fun t : Fin T ↦ t.1 < k ∧ sw t.1).card =
      (mpcSeq p x₀ drains proposedModes k).usedSwitches i := by
    induction k with
    | zero => simp [mpcSeq, mpcInit]
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le hk
      have hstep : mpcSeq p x₀ drains proposedModes (k + 1) = mpcStep p (drains ⟨k, hkT⟩)
          (proposedModes ⟨k, hkT⟩) (mpcSeq p x₀ drains proposedModes k) := by simp [mpcSeq, hkT]
      rw [card_filter_lt_succ sw hkT, ih (Nat.le_of_succ_le hk)]
      dsimp only [sw]; rw [hstep, ← mpcStep_usedSwitches_eq, ← hstep]
  rw [show interiorSwitchCount p.θMin p.θMax
      (fun t ↦ (mpcRun p x₀ drains proposedModes t).state i) =
      (Finset.univ.filter fun t : Fin T ↦ t.1 < T ∧ sw t.1).card from by
    unfold interiorSwitchCount; congr 1; ext t
    rw [Finset.mem_filter, Finset.mem_filter]; simp [sw, mpcRun, t.isLt], hcount T le_rfl]
  have := hseq T i; omega

/-- Online scalar dual multiplier update (`main.tex:861`):
`\lambda_k \gets \lambda_{k-1} - \rho_k G_{k,t}`. -/
@[expose] def onlineScalarDualStep (lam stepSize gradAtT : ℝ) : ℝ := lam - stepSize * gradAtT
theorem onlineScalarDualStep_def (lam stepSize gradAtT : ℝ) :
    onlineScalarDualStep lam stepSize gradAtT = lam - stepSize * gradAtT := rfl

/-- Sign-corrected projected online scalar dual multiplier update (`main.tex:861`):
`\lambda_k \gets \max(0, \lambda_{k-1} + \rho_k G_{k,t})`. -/
@[expose] def onlineScalarDualStepProjected (lam stepSize gradAtT : ℝ) : ℝ :=
  max 0 (lam + stepSize * gradAtT)
theorem onlineScalarDualStepProjected_def (lam stepSize gradAtT : ℝ) :
    onlineScalarDualStepProjected lam stepSize gradAtT = max 0 (lam + stepSize * gradAtT) := rfl
/-- Every iterate of `onlineScalarDualStepProjected` remains nonnegative. -/
theorem onlineScalarDualStepProjected_nonneg (lam stepSize gradAtT : ℝ) :
    0 ≤ onlineScalarDualStepProjected lam stepSize gradAtT := le_max_left 0 _
/-- Nonexpansive distance bound for `onlineScalarDualStepProjected` relative to `\lambda^* \ge 0`.
-/
theorem onlineScalarDualStepProjected_dist_sq_le (lam lamStar : ℝ) (hstar : 0 ≤ lamStar)
    (stepSize gradAtT : ℝ) :
    (onlineScalarDualStepProjected lam stepSize gradAtT - lamStar) ^ 2 ≤
      (lam - lamStar) ^ 2 + 2 * stepSize * ((lam - lamStar) * gradAtT) +
        stepSize ^ 2 * gradAtT ^ 2 := by
  have hproj : (max 0 (lam + stepSize * gradAtT) - lamStar) ^ 2 ≤
      (lam + stepSize * gradAtT - lamStar) ^ 2 := by
    rcases le_total 0 (lam + stepSize * gradAtT) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; nlinarith
  unfold onlineScalarDualStepProjected
  linarith [show (lam + stepSize * gradAtT - lamStar) ^ 2 =
    (lam - lamStar) ^ 2 + 2 * stepSize * ((lam - lamStar) * gradAtT) +
      stepSize ^ 2 * gradAtT ^ 2 by ring]

end AlgorithmsAndMPC

section JointNonVacuity

/-- Nominal 1-step trajectory from `(54°C, Off)` staying Off: `(54, false) ↦ (53, false)`. -/
def whTraj00 : Trajectory 1 | 0 => (54, false) | 1 => (53, false)
/-- Controlled 1-step trajectory from `(54°C, Off)` switching On: `(54, false) ↦ (56, true)`. -/
def whTraj01 : Trajectory 1 | 0 => (54, false) | 1 => (56, true)
/-- Nominal 1-step trajectory from `(58°C, On)` cooling/Off: `(58, true) ↦ (57, false)`. -/
def whTraj10 : Trajectory 1 | 0 => (58, true) | 1 => (57, false)
/-- Controlled 1-step trajectory from `(58°C, On)` staying On: `(58, true) ↦ (60, true)`. -/
def whTraj11 : Trajectory 1 | 0 => (58, true) | 1 => (60, true)

/-- The two `54°C` benchmark trajectories are distinct. -/
theorem whTraj00_ne_whTraj01 : whTraj00 ≠ whTraj01 := fun h ↦ by
  have := congrFun h 1
  simp [whTraj00, whTraj01] at this

/-- The two `58°C` benchmark trajectories are distinct. -/
theorem whTraj10_ne_whTraj11 : whTraj10 ≠ whTraj11 := fun h ↦ by
  have := congrFun h 1
  simp [whTraj10, whTraj11] at this

/-- The two `54°C` benchmark trajectories share the same initial state `(54, false)`. -/
theorem trajInit_whTraj00_eq_01 : trajInit whTraj00 = trajInit whTraj01 := by
  unfold whTraj00 whTraj01; rfl

/-- The two `58°C` benchmark trajectories share the same initial state `(58, true)`. -/
theorem trajInit_whTraj10_eq_11 : trajInit whTraj10 = trajInit whTraj11 := by
  unfold whTraj10 whTraj11; rfl

/-- The two nominal trajectories start in distinct initial states `(54, false) ≠ (58, true)`. -/
theorem trajInit_whTraj00_ne_whTraj10 : trajInit whTraj00 ≠ trajInit whTraj10 := by
  intro h
  have h1 := congrArg Prod.fst h
  norm_num [trajInit, whTraj00, whTraj10] at h1

/-- `whTraj00` and `whTraj10` have distinct initial states, hence are distinct trajectories. -/
theorem whTraj00_ne_whTraj10 : whTraj00 ≠ whTraj10 := fun h ↦
  trajInit_whTraj00_ne_whTraj10 (congrArg trajInit h)

/-- `whTraj00` and `whTraj11` have distinct initial states, hence are distinct trajectories. -/
theorem whTraj00_ne_whTraj11 : whTraj00 ≠ whTraj11 := fun h ↦
  trajInit_whTraj00_ne_whTraj10 ((congrArg trajInit h).trans trajInit_whTraj10_eq_11.symm)

/-- Nominal two-initial-state trajectory distribution
`\mu_1 = \frac{1}{2}\delta_{x_{00}} + \frac{1}{2}\delta_{x_{10}}` on `Trajectory 1`. -/
noncomputable def whBenchmarkMu1 : Measure (Trajectory 1) :=
  (TauCeti.Probability.empiricalFiniteMeasure ![whTraj00, whTraj10] : Measure (Trajectory 1))

/-- Unfolding equation for `whBenchmarkMu1`. -/
theorem whBenchmarkMu1_def :
    whBenchmarkMu1 =
      (TauCeti.Probability.empiricalFiniteMeasure ![whTraj00, whTraj10] :
        Measure (Trajectory 1)) := by
  unfold whBenchmarkMu1; rfl

/-- Uniform four-trajectory proposal distribution `\mu_2` across both initial states
`(54, false)` and `(58, true)` on `Trajectory 1`. -/
noncomputable def whBenchmarkMu2 : Measure (Trajectory 1) :=
  (TauCeti.Probability.empiricalFiniteMeasure ![whTraj00, whTraj01, whTraj10, whTraj11] :
    Measure (Trajectory 1))

/-- Unfolding equation for `whBenchmarkMu2`. -/
theorem whBenchmarkMu2_def :
    whBenchmarkMu2 =
      (TauCeti.Probability.empiricalFiniteMeasure ![whTraj00, whTraj01, whTraj10, whTraj11] :
        Measure (Trajectory 1)) := by
  unfold whBenchmarkMu2; rfl

/-- Integration formula for `whBenchmarkMu1`. -/
theorem whBenchmark_integral_mu1 (g : Trajectory 1 → ℝ) :
    ∫ x, g x ∂whBenchmarkMu1 = (1 / 2 : ℝ) * (g whTraj00 + g whTraj10) := by
  rw [whBenchmarkMu1_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Integration formula for `whBenchmarkMu2`. -/
theorem whBenchmark_integral_mu2 (g : Trajectory 1 → ℝ) :
    ∫ y, g y ∂whBenchmarkMu2 =
      (1 / 4 : ℝ) * (g whTraj00 + g whTraj01 + g whTraj10 + g whTraj11) := by
  rw [whBenchmarkMu2_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Local indicator cost `c(x, y) = \mathbf{1}_{x \ne y}` on `Trajectory 1 × Trajectory 1`
(`main.tex:615`). -/
noncomputable def whBenchmarkCost (p : Trajectory 1 × Trajectory 1) : ℝ := indicatorCost p

/-- Unfolding equation for `whBenchmarkCost`. -/
theorem whBenchmarkCost_def (p : Trajectory 1 × Trajectory 1) :
    whBenchmarkCost p = indicatorCost p := by
  unfold whBenchmarkCost; rfl

/-- Consumption cap feature `f^{(0)}(x) = m_1 - \frac{1}{2}` on `Trajectory 1`. -/
noncomputable def whBenchmarkFeat (x : Trajectory 1) (_ : Fin 1) : ℝ :=
  (if (x 1).2 then 1 else 0) - 1 / 2

/-- Feature evaluation on the benchmark trajectories. -/
theorem whBenchmarkFeat_vals (a : Fin 1) :
    whBenchmarkFeat whTraj00 a = -(1 / 2 : ℝ) ∧ whBenchmarkFeat whTraj01 a = 1 / 2 ∧
    whBenchmarkFeat whTraj10 a = -(1 / 2 : ℝ) ∧ whBenchmarkFeat whTraj11 a = 1 / 2 := by
  simp [whBenchmarkFeat, whTraj00, whTraj01, whTraj10, whTraj11]
  norm_num

/-- `whBenchmarkMu1` is a probability measure. -/
instance instIsProbWHBenchmarkMu1 : IsProbabilityMeasure whBenchmarkMu1 := by
  rw [whBenchmarkMu1_def]; infer_instance

/-- `whBenchmarkMu2` is a probability measure. -/
instance instIsProbWHBenchmarkMu2 : IsProbabilityMeasure whBenchmarkMu2 := by
  rw [whBenchmarkMu2_def]; infer_instance

/-- Lower bound `1/2` on `whBenchmarkMu1` singleton atoms. -/
theorem whBenchmarkMu1_singleton_le {z : Trajectory 1}
    (hz : z = whTraj00 ∨ z = whTraj10) : (2 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu1 {z} := by
  rw [whBenchmarkMu1_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_singleton z)]
  have hle : (1 : ℝ≥0∞) ≤ ∑ i : Fin 2, ({z} : Set (Trajectory 1)).indicator 1
      (![whTraj00, whTraj10] i) := by
    let fam : Fin 2 → Trajectory 1 := ![whTraj00, whTraj10]
    have hidx : ∃ i : Fin 2, fam i = z := by
      rcases hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨i, rfl⟩ := hidx
    exact (Finset.single_le_sum (f := fun j : Fin 2 ↦ ({fam i} : Set (Trajectory 1)).indicator 1
      (fam j)) (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans' (by simp)
  simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hle bot_le

/-- Lower bound `1/4` on `whBenchmarkMu2` singleton atoms. -/
theorem whBenchmarkMu2_singleton_le {z : Trajectory 1}
    (hz : z = whTraj00 ∨ z = whTraj01 ∨ z = whTraj10 ∨ z = whTraj11) :
    (4 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu2 {z} := by
  rw [whBenchmarkMu2_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_singleton z)]
  have hle : (1 : ℝ≥0∞) ≤ ∑ i : Fin 4, ({z} : Set (Trajectory 1)).indicator 1
      (![whTraj00, whTraj01, whTraj10, whTraj11] i) := by
    let fam : Fin 4 → Trajectory 1 := ![whTraj00, whTraj01, whTraj10, whTraj11]
    have hidx : ∃ i : Fin 4, fam i = z := by
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨i, rfl⟩ := hidx
    exact (Finset.single_le_sum (f := fun j : Fin 4 ↦ ({fam i} : Set (Trajectory 1)).indicator 1
      (fam j)) (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans' (by simp)
  simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hle bot_le

private lemma whBenchmark_mu2_fiber_pos {z : Trajectory 1}
    (hz : z = whTraj00 ∨ z = whTraj10) :
    0 < whBenchmarkMu2.real {y : Trajectory 1 | trajInit y = trajInit z} := by
  have hle : (4 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu2 {y : Trajectory 1 | trajInit y = trajInit z} :=
    (whBenchmarkMu2_singleton_le (hz.imp id fun h ↦ Or.inr (Or.inl h))).trans
      (measure_mono (Set.singleton_subset_iff.mpr rfl))
  have hne : whBenchmarkMu2 {y : Trajectory 1 | trajInit y = trajInit z} ≠ ⊤ := measure_ne_top _ _
  have hpos : (0 : ℝ≥0∞) < whBenchmarkMu2 {y : Trajectory 1 | trajInit y = trajInit z} :=
    lt_of_lt_of_le (by norm_num) hle
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' hne

private lemma whBenchmark_meas_eq_init :
    MeasurableSet {p : Trajectory 1 × Trajectory 1 | trajInit p.1 = trajInit p.2} :=
  measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)

private lemma whBenchmark_regularity :
    MCOTRegularity trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 where
  eps_pos := zero_lt_one
  prob_fst := inferInstance
  prob_snd := inferInstance
  meas_init := measurable_pi_apply 0
  meas_fiber x₀ := (measurableSet_singleton x₀).preimage (measurable_pi_apply 0)
  meas_eq_init := whBenchmark_meas_eq_init
  meas_cost := by
    classical
    have hdiag : MeasurableSet {p : Trajectory 1 × Trajectory 1 | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [show whBenchmarkCost = fun p : Trajectory 1 × Trajectory 1 ↦
        if p.1 = p.2 then (0 : ℝ) else 1 from funext fun p ↦ by
      unfold whBenchmarkCost indicatorCost; split_ifs <;> rfl]
    exact measurable_const.ite hdiag measurable_const
  cost_nonneg z := indicatorCost_nonneg z
  cost_bdd := ⟨1, zero_le_one, fun z ↦ by
    unfold whBenchmarkCost indicatorCost; split_ifs <;> norm_num⟩
  meas_feat := measurable_pi_iff.mpr fun _ ↦
    (Measurable.ite ((measurable_snd.comp (measurable_pi_apply 1))
      (measurableSet_singleton true)) measurable_const measurable_const).sub measurable_const
  feat_bdd := ⟨1, zero_le_one, fun x _ ↦ by unfold whBenchmarkFeat; split_ifs <;> norm_num⟩
  ae_fiber_pos := by
    let U : Set (Trajectory 1) :=
      {x : Trajectory 1 | ¬ 0 < whBenchmarkMu2.real {y : Trajectory 1 | trajInit y = trajInit x}}
    have hrew (x : Trajectory 1) :
        whBenchmarkMu2 {y : Trajectory 1 | trajInit y = trajInit x} =
          whBenchmarkMu2 (Prod.mk x ⁻¹'
            {p : Trajectory 1 × Trajectory 1 | trajInit p.1 = trajInit p.2}) := by
      congr 1; ext y; simp [eq_comm]
    have hm_real : Measurable (fun x : Trajectory 1 ↦
        whBenchmarkMu2.real {y : Trajectory 1 | trajInit y = trajInit x}) := by
      simp_rw [measureReal_def, hrew]
      exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left whBenchmark_meas_eq_init)
    have hU : MeasurableSet U := (measurableSet_lt measurable_const hm_real).compl
    rw [ae_iff]
    change whBenchmarkMu1 U = 0
    rw [whBenchmarkMu1_def, TauCeti.Probability.empiricalFiniteMeasure_apply hU, Fin.sum_univ_two]
    have hn0 : whTraj00 ∉ U := fun h ↦ h (whBenchmark_mu2_fiber_pos (Or.inl rfl))
    have hn1 : whTraj10 ∉ U := fun h ↦ h (whBenchmark_mu2_fiber_pos (Or.inr rfl))
    change ((2 : ℕ) : ℝ≥0∞)⁻¹ * (U.indicator 1 (![whTraj00, whTraj10] 0) +
      U.indicator 1 (![whTraj00, whTraj10] 1)) = 0
    rw [show ![whTraj00, whTraj10] 0 = whTraj00 from rfl,
      show ![whTraj00, whTraj10] 1 = whTraj10 from rfl,
      Set.indicator_of_notMem hn0, Set.indicator_of_notMem hn1]
    simp

private lemma whBenchmark_slater :
    SlaterFeasible trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat := by
  let fam : Fin 2 → Trajectory 1 × Trajectory 1 := ![(whTraj00, whTraj00), (whTraj10, whTraj10)]
  let γ₀ : Measure (Trajectory 1 × Trajectory 1) :=
    (TauCeti.Probability.empiricalFiniteMeasure fam : Measure (Trajectory 1 × Trajectory 1))
  have hproj (proj : Trajectory 1 × Trajectory 1 → Trajectory 1) (hpm : Measurable proj)
      (heq : proj ∘ fam = ![whTraj00, whTraj10]) : γ₀.map proj = whBenchmarkMu1 := by
    have hmap := congrArg FiniteMeasure.toMeasure
      (TauCeti.Probability.map_empiricalFiniteMeasure hpm fam)
    rw [FiniteMeasure.toMeasure_map] at hmap
    exact hmap.trans (by rw [whBenchmarkMu1_def, heq])
  have hγ₀_fst : γ₀.fst = whBenchmarkMu1 :=
    hproj Prod.fst measurable_fst (funext fun i ↦ by fin_cases i <;> rfl)
  have hγ₀_snd : γ₀.snd = whBenchmarkMu1 :=
    hproj Prod.snd measurable_snd (funext fun i ↦ by fin_cases i <;> rfl)
  have hγ₀_int (g : Trajectory 1 × Trajectory 1 → ℝ) : Integrable g γ₀ := by
    dsimp only [γ₀]
    rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    exact integrable_finsetSum_measure.mpr fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)
  refine ⟨1 / 4, γ₀, by norm_num, ⟨by dsimp only [γ₀]; infer_instance, hγ₀_fst, ?_⟩, ?_,
    hγ₀_int _, ?_⟩
  · have hcompl : {p : Trajectory 1 × Trajectory 1 | trajInit p.1 ≠ trajInit p.2} =
        {p : Trajectory 1 × Trajectory 1 | trajInit p.1 = trajInit p.2}ᶜ := rfl
    dsimp only [γ₀]
    rw [hcompl, TauCeti.Probability.empiricalFiniteMeasure_apply whBenchmark_meas_eq_init.compl,
      Fin.sum_univ_two]
    simp [fam]
  · refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_) (hγ₀_int _)
    dsimp only [γ₀]
    rw [TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fin.sum_univ_two]
    have hnotmem : ∀ {z : Trajectory 1}, (z = whTraj00 ∨ z = whTraj10) → (z, z) ∉ s := by
      intro z hz hm
      have hle := measure_mono (Set.singleton_subset_iff.mpr hm)
        (μ := whBenchmarkMu1.prod whBenchmarkMu2)
      rw [hνs, nonpos_iff_eq_zero, ← Set.singleton_prod_singleton, Measure.prod_prod] at hle
      have hpos1 : (0 : ℝ≥0∞) < whBenchmarkMu1 {z} :=
        lt_of_lt_of_le (by norm_num) (whBenchmarkMu1_singleton_le hz)
      have hpos2 : (0 : ℝ≥0∞) < whBenchmarkMu2 {z} :=
        lt_of_lt_of_le (by norm_num)
          (whBenchmarkMu2_singleton_le (hz.imp id fun h ↦ Or.inr (Or.inl h)))
      exact mul_ne_zero hpos1.ne' hpos2.ne' hle
    simp [fam, Set.indicator_of_notMem (hnotmem (Or.inl rfl)),
      Set.indicator_of_notMem (hnotmem (Or.inr rfl))]
  · rw [hγ₀_snd]
    refine ⟨inferInstance, fun a ↦ ⟨?_, ?_⟩⟩
    · rw [whBenchmarkMu1_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
      exact integrable_finsetSum_measure.mpr fun _ _ ↦
        (integrable_dirac (by simp)).smul_measure (by simp)
    · rw [whBenchmark_integral_mu1]
      have hf := whBenchmarkFeat_vals a
      rw [hf.1, hf.2.2.1]
      norm_num

private lemma whBenchmark_fiber_var_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : 1 / 4 * (a + b) = 1) (hc : c ≠ 0) :
    0 < 1 / 4 * (a * (c * -(1 / 2)) ^ 2 + b * (c * (1 / 2)) ^ 2) -
      (1 / 4 * (a * (c * -(1 / 2)) + b * (c * (1 / 2)))) ^ 2 := by
  have hvar : 1 / 4 * (a * (c * -(1 / 2)) ^ 2 + b * (c * (1 / 2)) ^ 2) -
      (1 / 4 * (a * (c * -(1 / 2)) + b * (c * (1 / 2)))) ^ 2 =
      (1 / 4 * a) * (1 / 4 * b) * c ^ 2 := by
    rw [show b = 4 - a by linarith]; ring
  rw [hvar]
  exact mul_pos (mul_pos (mul_pos (by norm_num) ha) (mul_pos (by norm_num) hb))
    (sq_pos_of_ne_zero hc)

private lemma whBenchmark_covNonDegenerate :
    CovNonDegenerate trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1 := by
  intro zeta _ v hv
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun a ↦ by fin_cases a; exact h)
  have hf := whBenchmarkFeat_vals 0
  have hnorm0 := integral_exp_gibbsLogRatio_eq_one whBenchmark_regularity (fun a ↦ 1 * zeta a)
    (whBenchmark_mu2_fiber_pos (Or.inl rfl))
  have hnorm1 := integral_exp_gibbsLogRatio_eq_one whBenchmark_regularity (fun a ↦ 1 * zeta a)
    (whBenchmark_mu2_fiber_pos (Or.inr rfl))
  have hne01 : trajInit whTraj10 ≠ trajInit whTraj00 := trajInit_whTraj00_ne_whTraj10.symm
  have hne02 : trajInit whTraj11 ≠ trajInit whTraj00 := trajInit_whTraj00_ne_whTraj10.symm
  have hne10 : trajInit whTraj00 ≠ trajInit whTraj10 := trajInit_whTraj00_ne_whTraj10
  have hne11 : trajInit whTraj01 ≠ trajInit whTraj10 := trajInit_whTraj00_ne_whTraj10
  have heq01 : trajInit whTraj01 = trajInit whTraj00 := rfl
  have heq11 : trajInit whTraj11 = trajInit whTraj10 := rfl
  simp only [one_mul, whBenchmark_integral_mu2, Set.indicator_apply, Set.mem_ofPred_eq,
    heq01, hne01, hne02, ↓reduceIte, add_zero] at hnorm0
  simp only [one_mul, whBenchmark_integral_mu2, Set.indicator_apply, Set.mem_ofPred_eq,
    heq11, hne10, hne11, ↓reduceIte, zero_add] at hnorm1
  rw [whBenchmark_integral_mu1]
  simp only [one_mul, whBenchmark_integral_mu2, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Set.indicator_apply, Set.mem_ofPred_eq,
    heq01, heq11, hne01, hne10, ↓reduceIte, add_zero, zero_add,
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  have hp0 := whBenchmark_fiber_var_pos _ _ (v 0) (Real.exp_pos _) (Real.exp_pos _) hnorm0 hv0
  have hp1 := whBenchmark_fiber_var_pos _ _ (v 0) (Real.exp_pos _) (Real.exp_pos _) hnorm1 hv0
  linarith

/-- Joint non-vacuity theorem: `MCOTRegularity`, `SlaterFeasible`, and `CovNonDegenerate` hold
simultaneously on the genuine two-initial-state trajectory space `(Trajectory 1, trajInit)`. -/
theorem whBenchmark_joint_nonvacuity :
    MCOTRegularity trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1 ∧
    SlaterFeasible trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat ∧
    CovNonDegenerate trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1 :=
  ⟨whBenchmark_regularity, whBenchmark_slater, whBenchmark_covNonDegenerate⟩

/-- The product measure `\mu_1 \otimes \mu_2` is excluded from `initPreservingPlans trajInit`
on `whBenchmark`, witnessing nontriviality of the initial-state preservation constraint. -/
theorem whBenchmark_prod_not_initPreserving :
    whBenchmarkMu1.prod whBenchmarkMu2 ∉ initPreservingPlans trajInit whBenchmarkMu1 := by
  intro hmem
  have hzero := hmem.2.2
  have hle : (whBenchmarkMu1.prod whBenchmarkMu2) {(whTraj00, whTraj10)} ≤
      (whBenchmarkMu1.prod whBenchmarkMu2) {p : Trajectory 1 × Trajectory 1 |
        trajInit p.1 ≠ trajInit p.2} :=
    measure_mono (Set.singleton_subset_iff.mpr trajInit_whTraj00_ne_whTraj10)
  rw [hzero, nonpos_iff_eq_zero, ← Set.singleton_prod_singleton, Measure.prod_prod] at hle
  have hpos1 : (0 : ℝ≥0∞) < whBenchmarkMu1 {whTraj00} :=
    lt_of_lt_of_le (by norm_num) (whBenchmarkMu1_singleton_le (Or.inl rfl))
  have hpos2 : (0 : ℝ≥0∞) < whBenchmarkMu2 {whTraj10} :=
    lt_of_lt_of_le (by norm_num) (whBenchmarkMu2_singleton_le (Or.inr (Or.inr (Or.inl rfl))))
  exact mul_ne_zero hpos1.ne' hpos2.ne' hle

end JointNonVacuity

end Papers.arxiv_2508_20059
