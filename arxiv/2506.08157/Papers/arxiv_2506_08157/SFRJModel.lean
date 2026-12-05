module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeBoskey, Parham Oveissi, Venkat
   Narayanaswamy, Ankit Goel, "An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation
   Framework Using Neural Networks and Adaptive Control", arXiv:2506.08157,
   https://arxiv.org/abs/2506.08157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-One-Dimensional Solid Fuel Ramjet (SFRJ) Thermodynamic Model (`arXiv:2506.08157`)

Formalization of Section 2 and Section 2.1
of DeBoskey, Oveissi, Narayanaswamy, and Goel, *An In-situ Solid Fuel Ramjet Thrust Monitoring and
Regulation Framework Using Neural Networks and Adaptive Control* (`arXiv:2506.08157`).

## Main declarations

- **Thermodynamic stations, cruise condition, and nominal geometry (Fig. 1, Tables 1–2)**:
  `ThermodynamicStation`, `ThermodynamicStation.stationIndex`, `CruiseCondition`,
  `nominalCruiseCondition`, `GeometryParams`, `nominalGeometry`, `htpbDensity`,
  `nominalCombustionEfficiency`, `nominalNozzleEfficiency`, `nominalParams_valid`.
- **Thermodynamic & geometric relations (Equations (1)–(8))**: `regressionRate` (Eq. `(1)`),
  `frictionPressureDrop` (Eq. `(2)`), `portRadiusStep` and `portRadiusTrajectory`
  (repaired Eq. `(3)`), `fuelSurfaceArea`, `fuelMassFlowRate` (Eq. `(4)`),
  `equivalenceRatio` (Eq. `(5)`), `aftStaticTemp` (Eq. `(6)`),
  `theoreticalExhaustVel` (Eq. `(7)`), `actualExhaustVel`, and `thrust` (Eq. `(8)`).
- **Exact algebraic identities, positivity, and monotonicity**: `fuelMassFlowRate_pos`,
  `equivalenceRatio_pos`, `aftStaticTemp_eq_convex_comb`, `aftStaticTemp_mem_Icc`,
  `theoreticalExhaustVel_pos`, `thrust_eq_airMassFlow_mul`, `thrust_pos_iff`,
  `thrust_strictMono_fuelRatio`, `portRadiusStep_gt_of_pos`, `portRadiusTrajectory_strictMono`,
  `literalEq3PortRadiusStep_lt_of_pos`, `literalEq3_nominal_counterexample`, and
  `sfrj_nominal_operating_point_witness`.

## Source correspondence

From `main_2025_01_29.tex` (Section `\label{sec:numerical_model}`):

- Figure `\label{IntegratedSystemDiagram}` (stations `0, 1, 2, 3, 4, e`):
  `ThermodynamicStation`, `ThermodynamicStation.stationIndex`,
  `ThermodynamicStation.stationIndex_injective`.
- Table `\label{cruise_condition}`: `CruiseCondition`, `nominalCruiseCondition`.
- Table `\label{nominalgeo}`: `GeometryParams`, `nominalGeometry`.
- Equation `\eqref{regression}` (Eq. `(1)`): `regressionRate`, `regressionRate_pos`.
- Equation `(2)`: `frictionPressureDrop`, `frictionPressureDrop_portRadius`,
  `frictionPressureDrop_nonneg`, `frictionPressureDrop_pos`.
- Equation `(3)` (with sign erratum repaired; see `README.md#formalization-notes`):
  `portRadiusStep`, `portRadiusStep_gt_of_pos`, `portRadiusTrajectory`,
  `portRadiusTrajectory_strictMono`, `literalEq3PortRadiusStep`,
  `literalEq3PortRadiusStep_lt_of_pos`, `literalEq3_nominal_counterexample`.
- Equation `(4)`: `fuelSurfaceArea`, `fuelMassFlowRate`, `fuelMassFlowRate_pos`.
- Equation `(5)`: `equivalenceRatio`, `equivalenceRatio_eq_div_mul`, `equivalenceRatio_pos`.
- Equation `(6)`: `aftStaticTemp`, `aftStaticTemp_eq_convex_comb`, `aftStaticTemp_mem_Icc`.
- Equation `(7)`: `theoreticalExhaustVel`, `theoreticalExhaustVel_sq`,
  `theoreticalExhaustVel_pos`, `actualExhaustVel`, `actualExhaustVel_pos`.
- Equation `(8)`: `thrust`, `thrust_eq_airMassFlow_mul`, `thrust_eq_fuelMassFlow`,
  `thrust_pos_iff`, `thrust_strictMono_fuelRatio`, `sfrj_nominal_operating_point_witness`.

## Formalization Notes

- **Section 2.1, Equation `(3)`** (`main_2025_01_29.tex:138`): the displayed update writes
  $r_3(t_{i+1}) = r_3(t_i) - \dot{r}(t_i)(t_{i+1}-t_i)$, which decreases $r_3$ when
  $\dot{r}(t_i) > 0$ and $t_{i+1} > t_i$, contradicting the adjacent prose ("constantly increasing")
  and Table `\label{nominalgeo}` ($r_3 \in [59.2, 68.6]\text{ mm}$). Formalized with the positive
  sign in `portRadiusStep` (`r3 + rDot * dt`) and a disproof of the literal `-` formula in
  `literalEq3_nominal_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2506_08157

/-! ### 1. Thermodynamic Stations, Cruise Conditions, and SFRJ Geometry (Fig. 1, Tables 1–2) -/

section Parameters

/-- Six thermodynamic stations along the quasi-one-dimensional SFRJ flowpath in Figure 1
(`\label{IntegratedSystemDiagram}`, `main_2025_01_29.tex:103–112`): freestream (`0`), inlet/isolator
(`1`), combustor entrance (`2`), solid-fuel combustion chamber (`3`), combustor aft-end mixing
(`4`), and nozzle exit (`e`). -/
inductive ThermodynamicStation
  | freestream0
  | isolator1
  | combustorEntrance2
  | fuelGrain3
  | combustorAft4
  | nozzleExitE
  deriving DecidableEq, Repr

/-- Streamwise ordering index in `Fin 6` for `ThermodynamicStation`. -/
def ThermodynamicStation.stationIndex : ThermodynamicStation → Fin 6
  | .freestream0 => 0
  | .isolator1 => 1
  | .combustorEntrance2 => 2
  | .fuelGrain3 => 3
  | .combustorAft4 => 4
  | .nozzleExitE => 5

@[simp, grind =]
lemma ThermodynamicStation.stationIndex_freestream0 :
    ThermodynamicStation.freestream0.stationIndex = 0 := rfl

@[simp, grind =]
lemma ThermodynamicStation.stationIndex_isolator1 :
    ThermodynamicStation.isolator1.stationIndex = 1 := rfl

@[simp, grind =]
lemma ThermodynamicStation.stationIndex_combustorEntrance2 :
    ThermodynamicStation.combustorEntrance2.stationIndex = 2 := rfl

@[simp, grind =]
lemma ThermodynamicStation.stationIndex_fuelGrain3 :
    ThermodynamicStation.fuelGrain3.stationIndex = 3 := rfl

@[simp, grind =]
lemma ThermodynamicStation.stationIndex_combustorAft4 :
    ThermodynamicStation.combustorAft4.stationIndex = 4 := rfl

@[simp, grind =]
lemma ThermodynamicStation.stationIndex_nozzleExitE :
    ThermodynamicStation.nozzleExitE.stationIndex = 5 := rfl

/-- Injectivity of the streamwise station indexing `ThermodynamicStation.stationIndex`. -/
theorem ThermodynamicStation.stationIndex_injective :
    Function.Injective ThermodynamicStation.stationIndex := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> first | rfl | cases h

/-- Steady cruise flight condition parameters (`M`, altitude `H` in `km`, freestream total
pressure `pt0` in `Pa`, and freestream total temperature `tt0` in `K`). -/
@[ext]
structure CruiseCondition where
  /-- Flight Mach number. -/
  mach : ℝ
  /-- Flight altitude in `km`. -/
  altitudeKm : ℝ
  /-- Freestream total pressure in `Pa`. -/
  pt0 : ℝ
  /-- Freestream total temperature in `K`. -/
  tt0 : ℝ

/-- Nominal steady cruise condition from Table 1:
$M = 3.25$, $H = 30\text{ km}$, $P_{t0} = 63677\text{ Pa}$, $T_{t0} = 748.6\text{ K}$. -/
def nominalCruiseCondition : CruiseCondition where
  mach := 3.25
  altitudeKm := 30
  pt0 := 63677
  tt0 := 748.6

@[simp, grind =] lemma nominalCruiseCondition_mach : nominalCruiseCondition.mach = 3.25 := rfl
@[simp, grind =]
lemma nominalCruiseCondition_altitudeKm : nominalCruiseCondition.altitudeKm = 30 := rfl
@[simp, grind =] lemma nominalCruiseCondition_pt0 : nominalCruiseCondition.pt0 = 63677 := rfl
@[simp, grind =] lemma nominalCruiseCondition_tt0 : nominalCruiseCondition.tt0 = 748.6 := rfl

/-- Geometric bounds and fixed dimensions (in `mm`) of the 140 mm external-diameter SFRJ
(`Table \ref{nominalgeo}`). -/
@[ext]
structure GeometryParams where
  /-- Minimum freestream capture (cowl) radius `r_{0,min}` in `mm`. -/
  r0Min : ℝ
  /-- Maximum freestream capture (cowl) radius `r_{0,max}` in `mm`. -/
  r0Max : ℝ
  /-- Isolator / combustor inlet radius `r_2` in `mm`. -/
  r2 : ℝ
  /-- Initial solid-fuel port radius `r_{3,min}` in `mm`. -/
  r3Min : ℝ
  /-- Maximum allowable solid-fuel port radius `r_{3,max}` in `mm`. -/
  r3Max : ℝ
  /-- Nozzle throat radius `r_t` in `mm`. -/
  rt : ℝ
  /-- Solid-fuel grain length `L_f` in `mm`. -/
  grainLength : ℝ

/-- Nominal SFRJ geometry from Table 2:
$r_0 \in [47.88, 59.28]\text{ mm}$, $r_2 = 46.7\text{ mm}$, $r_3 \in [59.2, 68.6]\text{ mm}$,
$r_t = 50.4\text{ mm}$, $L_f = 500\text{ mm}$. -/
def nominalGeometry : GeometryParams where
  r0Min := 47.88
  r0Max := 59.28
  r2 := 46.7
  r3Min := 59.2
  r3Max := 68.6
  rt := 50.4
  grainLength := 500

@[simp, grind =] lemma nominalGeometry_r0Min : nominalGeometry.r0Min = 47.88 := rfl
@[simp, grind =] lemma nominalGeometry_r0Max : nominalGeometry.r0Max = 59.28 := rfl
@[simp, grind =] lemma nominalGeometry_r2 : nominalGeometry.r2 = 46.7 := rfl
@[simp, grind =] lemma nominalGeometry_r3Min : nominalGeometry.r3Min = 59.2 := rfl
@[simp, grind =] lemma nominalGeometry_r3Max : nominalGeometry.r3Max = 68.6 := rfl
@[simp, grind =] lemma nominalGeometry_rt : nominalGeometry.rt = 50.4 := rfl
@[simp, grind =] lemma nominalGeometry_grainLength : nominalGeometry.grainLength = 500 := rfl

/-- External diameter of the model SFRJ in `mm` (Section 2). -/
def externalDiameterMm : ℝ := 140

/-- Solid HTPB fuel density $\rho_f = 900\text{ kg/m}^3$ (Section 2.1). -/
def htpbDensity : ℝ := 900

/-- Nominal constant combustion efficiency $\eta_c = 0.75$ (Section 2.1). -/
def nominalCombustionEfficiency : ℝ := 0.75

/-- Nominal idealized nozzle efficiency $\eta_n = 0.95$ (Section 2.1). -/
def nominalNozzleEfficiency : ℝ := 0.95

/-- Well-formedness and positivity of `nominalCruiseCondition` and `nominalGeometry`. -/
theorem nominalParams_valid :
    0 < nominalCruiseCondition.mach ∧
      0 < nominalCruiseCondition.altitudeKm ∧
      0 < nominalCruiseCondition.pt0 ∧
      0 < nominalCruiseCondition.tt0 ∧
      nominalGeometry.r0Min < nominalGeometry.r0Max ∧
      0 < nominalGeometry.r2 ∧
      nominalGeometry.r3Min < nominalGeometry.r3Max ∧
      0 < nominalGeometry.rt ∧
      0 < nominalGeometry.grainLength ∧
      2 * nominalGeometry.r3Max < externalDiameterMm := by
  simp only [nominalCruiseCondition_mach, nominalCruiseCondition_altitudeKm,
    nominalCruiseCondition_pt0, nominalCruiseCondition_tt0, nominalGeometry_r0Min,
    nominalGeometry_r0Max, nominalGeometry_r2, nominalGeometry_r3Min, nominalGeometry_r3Max,
    nominalGeometry_rt, nominalGeometry_grainLength, externalDiameterMm]
  norm_num

end Parameters

/-! ### 2. Combustor Regression, Friction, and Port-Radius Evolution (Equations (1)–(3)) -/

section CombustorEvolution

/-- Empirical solid-fuel regression rate $\dot{r} = \alpha G_a^a P_4^b T_{t2}^c$ (Eq. `(1)`). -/
noncomputable def regressionRate (alpha a b c ga p4 tt2 : ℝ) : ℝ :=
  alpha * ga ^ a * p4 ^ b * tt2 ^ c

lemma regressionRate_def (alpha a b c ga p4 tt2 : ℝ) :
    regressionRate alpha a b c ga p4 tt2 = alpha * ga ^ a * p4 ^ b * tt2 ^ c := rfl

/-- Positivity of `regressionRate` whenever $\alpha > 0$ and the flow quantities
$G_a, P_4, T_{t2}$ are strictly positive. -/
theorem regressionRate_pos {alpha a b c ga p4 tt2 : ℝ} (halpha : 0 < alpha) (hga : 0 < ga)
    (hp4 : 0 < p4) (htt2 : 0 < tt2) : 0 < regressionRate alpha a b c ga p4 tt2 := by
  rw [regressionRate_def]
  exact mul_pos (mul_pos (mul_pos halpha (Real.rpow_pos_of_pos hga a))
    (Real.rpow_pos_of_pos hp4 b)) (Real.rpow_pos_of_pos htt2 c)

/-- Darcy friction pressure drop $\Delta P_{t,2-4} = \frac{f_D}{4}\frac{L_f}{d}
\frac{\rho_3 u_3^2}{2}$ between stations 2 and 4 (Eq. `(2)`). -/
noncomputable def frictionPressureDrop (fD grainLen d rho3 u3 : ℝ) : ℝ :=
  (fD / 4) * (grainLen / d) * (rho3 * u3 ^ 2 / 2)

lemma frictionPressureDrop_def (fD grainLen d rho3 u3 : ℝ) :
    frictionPressureDrop fD grainLen d rho3 u3 =
      (fD / 4) * (grainLen / d) * (rho3 * u3 ^ 2 / 2) := rfl

/-- Port-radius form of Eq. `(2)` using hydraulic diameter $d = 2 r_3$. -/
theorem frictionPressureDrop_portRadius (fD grainLen r3 rho3 u3 : ℝ) :
    frictionPressureDrop fD grainLen (2 * r3) rho3 u3 =
      (fD / 4) * (grainLen / (2 * r3)) * (rho3 * u3 ^ 2 / 2) := rfl

/-- Nonnegativity of `frictionPressureDrop` under nonnegative physical parameters. -/
theorem frictionPressureDrop_nonneg {fD grainLen d rho3 : ℝ} (hfD : 0 ≤ fD) (hL : 0 ≤ grainLen)
    (hd : 0 < d) (hrho : 0 ≤ rho3) (u3 : ℝ) :
    0 ≤ frictionPressureDrop fD grainLen d rho3 u3 := by
  rw [frictionPressureDrop_def]
  have h1 : 0 ≤ fD / 4 := div_nonneg hfD (by norm_num)
  have h2 : 0 ≤ grainLen / d := div_nonneg hL hd.le
  have h3 : 0 ≤ rho3 * u3 ^ 2 / 2 := div_nonneg (mul_nonneg hrho (sq_nonneg u3)) (by norm_num)
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Positivity of `frictionPressureDrop` under strictly positive parameters and nonzero port
velocity. -/
theorem frictionPressureDrop_pos {fD grainLen d rho3 u3 : ℝ} (hfD : 0 < fD) (hL : 0 < grainLen)
    (hd : 0 < d) (hrho : 0 < rho3) (hu3 : u3 ≠ 0) :
    0 < frictionPressureDrop fD grainLen d rho3 u3 := by
  rw [frictionPressureDrop_def]
  positivity

/-- Repaired Euler port-radius update $r_3(t_{i+1}) = r_3(t_i) + \dot{r}(t_i)(t_{i+1} - t_i)$
corresponding to the prose specification in Section 2.1 that $r_3$ is constantly increasing during
combustion (see `README.md#formalization-notes` for Eq. `(3)`). -/
def portRadiusStep (r3 rDot dt : ℝ) : ℝ :=
  r3 + rDot * dt

lemma portRadiusStep_def (r3 rDot dt : ℝ) : portRadiusStep r3 rDot dt = r3 + rDot * dt := rfl

/-- When $\dot{r} > 0$ and $\Delta t > 0$, `portRadiusStep` strictly increases the port radius
($r_3(t_{i+1}) > r_3(t_i)$). -/
theorem portRadiusStep_gt_of_pos {r3 rDot dt : ℝ} (hr : 0 < rDot) (hdt : 0 < dt) :
    r3 < portRadiusStep r3 rDot dt := by
  rw [portRadiusStep_def]
  linarith [mul_pos hr hdt]

/-- Discrete-time port-radius evolution $r_3(t_k)$ under repaired Eq. `(3)` starting at `r3Init`
with step regression rates `rDot k` and time increments `dt k`. -/
def portRadiusTrajectory (r3Init : ℝ) (rDot dt : ℕ → ℝ) : ℕ → ℝ
  | 0 => r3Init
  | k + 1 => portRadiusStep (portRadiusTrajectory r3Init rDot dt k) (rDot k) (dt k)

@[simp, grind =]
lemma portRadiusTrajectory_zero (r3Init : ℝ) (rDot dt : ℕ → ℝ) :
    portRadiusTrajectory r3Init rDot dt 0 = r3Init := rfl

@[simp, grind =]
lemma portRadiusTrajectory_succ (r3Init : ℝ) (rDot dt : ℕ → ℝ) (k : ℕ) :
    portRadiusTrajectory r3Init rDot dt (k + 1) =
      portRadiusStep (portRadiusTrajectory r3Init rDot dt k) (rDot k) (dt k) := rfl

/-- Strict monotonicity of the solid-fuel port radius $k \mapsto r_3(t_k)$ across all steps
whenever $\dot{r}(t_k) > 0$ and $\Delta t_k > 0$. -/
theorem portRadiusTrajectory_strictMono (r3Init : ℝ) {rDot dt : ℕ → ℝ}
    (hr : ∀ k, 0 < rDot k) (hdt : ∀ k, 0 < dt k) :
    StrictMono (portRadiusTrajectory r3Init rDot dt) :=
  strictMono_nat_of_lt_succ fun k ↦ portRadiusStep_gt_of_pos (hr k) (hdt k)

/-- Literal displayed formula of Eq. `(3)` (`main_2025_01_29.tex:138`):
$r_3(t_{i+1}) = r_3(t_i) - \dot{r}(t_i)(t_{i+1} - t_i)$. -/
def literalEq3PortRadiusStep (r3 rDot dt : ℝ) : ℝ :=
  r3 - rDot * dt

lemma literalEq3PortRadiusStep_def (r3 rDot dt : ℝ) :
    literalEq3PortRadiusStep r3 rDot dt = r3 - rDot * dt := rfl

/-- When $\dot{r} > 0$ and $\Delta t > 0$, the literal `-` formula of Eq. `(3)` strictly decreases
the port radius, contradicting the increasing port radius stated in Section 2.1 and Table 2. -/
theorem literalEq3PortRadiusStep_lt_of_pos {r3 rDot dt : ℝ} (hr : 0 < rDot) (hdt : 0 < dt) :
    literalEq3PortRadiusStep r3 rDot dt < r3 := by
  rw [literalEq3PortRadiusStep_def]
  linarith [mul_pos hr hdt]

/-- Concrete intended-domain counterexample to literal Eq. `(3)` starting at Table 2's initial
port radius `r3Min = 59.2 mm` with positive regression rate and time step: literal Eq. `(3)`
leaves the Table 2 interval `[59.2, 68.6]`, whereas `portRadiusStep` advances inside it. -/
theorem literalEq3_nominal_counterexample :
    let r3 := nominalGeometry.r3Min
    let rDot : ℝ := 1
    let dt : ℝ := 0.5
    0 < rDot ∧ 0 < dt ∧
      literalEq3PortRadiusStep r3 rDot dt < nominalGeometry.r3Min ∧
      portRadiusStep r3 rDot dt ∈ Set.Icc nominalGeometry.r3Min nominalGeometry.r3Max := by
  simp only [nominalGeometry, literalEq3PortRadiusStep_def, portRadiusStep_def, Set.mem_Icc]
  norm_num

end CombustorEvolution

/-! ### 3. Fuel Mass Flow, Equivalence Ratio, Aft Temperature, Nozzle & Thrust (Eqs. (4)–(8)) -/

section NozzleAndThrust

/-- Exposed cylindrical surface area of the solid fuel grain $A_f = 2\pi r_3 L_f$. -/
noncomputable def fuelSurfaceArea (r3 grainLen : ℝ) : ℝ :=
  2 * Real.pi * r3 * grainLen

lemma fuelSurfaceArea_def (r3 grainLen : ℝ) :
    fuelSurfaceArea r3 grainLen = 2 * Real.pi * r3 * grainLen := rfl

/-- Positivity of `fuelSurfaceArea` for positive port radius and grain length. -/
theorem fuelSurfaceArea_pos {r3 grainLen : ℝ} (hr3 : 0 < r3) (hL : 0 < grainLen) :
    0 < fuelSurfaceArea r3 grainLen := by
  rw [fuelSurfaceArea_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Fuel mass flow rate of 1,3-butadiene $\dot{m}_f = A_f \rho_f \dot{r} =
2\pi r_3 L_f \rho_f \dot{r}$ (Eq. `(4)`). -/
noncomputable def fuelMassFlowRate (r3 grainLen rhof rDot : ℝ) : ℝ :=
  fuelSurfaceArea r3 grainLen * rhof * rDot

lemma fuelMassFlowRate_def (r3 grainLen rhof rDot : ℝ) :
    fuelMassFlowRate r3 grainLen rhof rDot = fuelSurfaceArea r3 grainLen * rhof * rDot := rfl

/-- Expanded cylindrical formula for `fuelMassFlowRate`. -/
theorem fuelMassFlowRate_eq (r3 grainLen rhof rDot : ℝ) :
    fuelMassFlowRate r3 grainLen rhof rDot = 2 * Real.pi * r3 * grainLen * rhof * rDot := by
  rw [fuelMassFlowRate_def, fuelSurfaceArea_def]

/-- Positivity of `fuelMassFlowRate` under positive physical parameters. -/
theorem fuelMassFlowRate_pos {r3 grainLen rhof rDot : ℝ} (hr3 : 0 < r3) (hL : 0 < grainLen)
    (hrhof : 0 < rhof) (hr : 0 < rDot) : 0 < fuelMassFlowRate r3 grainLen rhof rDot := by
  rw [fuelMassFlowRate_def]
  exact mul_pos (mul_pos (fuelSurfaceArea_pos hr3 hL) hrhof) hr

/-- Global equivalence ratio $\phi_G = \frac{f}{f_{\mathrm{stoich}}} =
\frac{\dot{m}_f / \dot{m}_{\mathrm{air}}}{f_{\mathrm{stoich}}}$ (Eq. `(5)`). -/
noncomputable def equivalenceRatio (mDotF mDotAir fStoich : ℝ) : ℝ :=
  (mDotF / mDotAir) / fStoich

lemma equivalenceRatio_def (mDotF mDotAir fStoich : ℝ) :
    equivalenceRatio mDotF mDotAir fStoich = (mDotF / mDotAir) / fStoich := rfl

/-- Single-quotient identity $\phi_G = \dot{m}_f / (\dot{m}_{\mathrm{air}} f_{\mathrm{stoich}})$
(valid in general without positivity via `div_div`). -/
theorem equivalenceRatio_eq_div_mul (mDotF mDotAir fStoich : ℝ) :
    equivalenceRatio mDotF mDotAir fStoich = mDotF / (mDotAir * fStoich) := by
  rw [equivalenceRatio_def, div_div]

/-- Positivity of `equivalenceRatio` for positive fuel flow, air flow, and stoichiometric
ratio. -/
theorem equivalenceRatio_pos {mDotF mDotAir fStoich : ℝ} (hmf : 0 < mDotF) (hma : 0 < mDotAir)
    (hfs : 0 < fStoich) : 0 < equivalenceRatio mDotF mDotAir fStoich := by
  rw [equivalenceRatio_def]
  positivity

/-- Aft-mixing static temperature $T_4 = \eta_c (T_{4,\mathrm{eq}} - T_2) + T_2$ (Eq. `(6)`). -/
def aftStaticTemp (etaC t4Eq t2 : ℝ) : ℝ :=
  etaC * (t4Eq - t2) + t2

lemma aftStaticTemp_def (etaC t4Eq t2 : ℝ) :
    aftStaticTemp etaC t4Eq t2 = etaC * (t4Eq - t2) + t2 := rfl

/-- Convex-combination rewrite $T_4 = (1 - \eta_c) T_2 + \eta_c T_{4,\mathrm{eq}}$. -/
theorem aftStaticTemp_eq_convex_comb (etaC t4Eq t2 : ℝ) :
    aftStaticTemp etaC t4Eq t2 = (1 - etaC) * t2 + etaC * t4Eq := by
  rw [aftStaticTemp_def]; ring

/-- When $\eta_c \in [0, 1]$ and $T_2 \le T_{4,\mathrm{eq}}$, the aft static temperature lies in
$[T_2, T_{4,\mathrm{eq}}]$. -/
theorem aftStaticTemp_mem_Icc {etaC t4Eq t2 : ℝ} (h0 : 0 ≤ etaC) (h1 : etaC ≤ 1)
    (hT : t2 ≤ t4Eq) : aftStaticTemp etaC t4Eq t2 ∈ Set.Icc t2 t4Eq := by
  rw [Set.mem_Icc, aftStaticTemp_def]
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- Theoretical isentropic exhaust velocity
$u_{e,\mathrm{th}} = \bigl[2 \gamma_4 R_4 T_{t4} \frac{1}{\gamma_4 - 1}
(1 - (P_0 / P_{t4})^{(\gamma_4 - 1)/\gamma_4})\bigr]^{1/2}$ (Eq. `(7)`). -/
noncomputable def theoreticalExhaustVel (gamma4 r4 tt4 p0 pt4 : ℝ) : ℝ :=
  Real.sqrt
    (2 * gamma4 * r4 * tt4 * (1 / (gamma4 - 1)) *
      (1 - (p0 / pt4) ^ ((gamma4 - 1) / gamma4)))

lemma theoreticalExhaustVel_def (gamma4 r4 tt4 p0 pt4 : ℝ) :
    theoreticalExhaustVel gamma4 r4 tt4 p0 pt4 =
      Real.sqrt
        (2 * gamma4 * r4 * tt4 * (1 / (gamma4 - 1)) *
          (1 - (p0 / pt4) ^ ((gamma4 - 1) / gamma4))) := rfl

/-- Positivity of `theoreticalExhaustVel` under physical conditions $\gamma_4 > 1$,
$R_4 > 0$, $T_{t4} > 0$, and $0 < P_0 < P_{t4}$. -/
theorem theoreticalExhaustVel_pos {gamma4 r4 tt4 p0 pt4 : ℝ} (hgamma : 1 < gamma4)
    (hr4 : 0 < r4) (htt4 : 0 < tt4) (hp0 : 0 < p0) (hp0_lt : p0 < pt4) :
    0 < theoreticalExhaustVel gamma4 r4 tt4 p0 pt4 := by
  rw [theoreticalExhaustVel_def]
  refine Real.sqrt_pos.mpr ?_
  have hpt4 : 0 < pt4 := lt_trans hp0 hp0_lt
  have hratio_pos : 0 < p0 / pt4 := div_pos hp0 hpt4
  have hratio_lt : p0 / pt4 < 1 := (div_lt_one hpt4).mpr hp0_lt
  have hexp_pos : 0 < (gamma4 - 1) / gamma4 := div_pos (sub_pos.mpr hgamma) (by linarith)
  have hrpow_lt : (p0 / pt4) ^ ((gamma4 - 1) / gamma4) < 1 :=
    Real.rpow_lt_one hratio_pos.le hratio_lt hexp_pos
  have hpref_pos : 0 < 2 * gamma4 * r4 * tt4 * (1 / (gamma4 - 1)) := by
    have hg0 : 0 < gamma4 := by linarith
    have hg1 : 0 < gamma4 - 1 := sub_pos.mpr hgamma
    positivity
  exact mul_pos hpref_pos (sub_pos.mpr hrpow_lt)

/-- Squared isentropic exhaust velocity identity under the physical domain hypotheses. -/
theorem theoreticalExhaustVel_sq {gamma4 r4 tt4 p0 pt4 : ℝ} (hgamma : 1 < gamma4)
    (hr4 : 0 < r4) (htt4 : 0 < tt4) (hp0 : 0 < p0) (hp0_lt : p0 < pt4) :
    (theoreticalExhaustVel gamma4 r4 tt4 p0 pt4) ^ 2 =
      2 * gamma4 * r4 * tt4 * (1 / (gamma4 - 1)) *
        (1 - (p0 / pt4) ^ ((gamma4 - 1) / gamma4)) := by
  have hpos : 0 ≤
      2 * gamma4 * r4 * tt4 * (1 / (gamma4 - 1)) *
        (1 - (p0 / pt4) ^ ((gamma4 - 1) / gamma4)) := by
    have h := theoreticalExhaustVel_pos hgamma hr4 htt4 hp0 hp0_lt
    rw [theoreticalExhaustVel_def] at h
    exact (Real.sqrt_pos.mp h).le
  rw [theoreticalExhaustVel_def]
  exact Real.sq_sqrt hpos

/-- Actual nozzle exhaust velocity $u_e = \eta_n u_{e,\mathrm{th}}$. -/
def actualExhaustVel (etaN uEth : ℝ) : ℝ :=
  etaN * uEth

lemma actualExhaustVel_def (etaN uEth : ℝ) : actualExhaustVel etaN uEth = etaN * uEth := rfl

/-- Positivity of `actualExhaustVel` for $\eta_n > 0$ and $u_{e,\mathrm{th}} > 0$. -/
theorem actualExhaustVel_pos {etaN uEth : ℝ} (heta : 0 < etaN) (hu : 0 < uEth) :
    0 < actualExhaustVel etaN uEth :=
  mul_pos heta hu

/-- Net generated thrust $T = \dot{m}_{\mathrm{air}} (1 + f) u_e - \dot{m}_{\mathrm{air}} u_0$
(Eq. `(8)`), where $f = \dot{m}_f / \dot{m}_{\mathrm{air}}$ is the fuel-to-air mass flow ratio. -/
def thrust (mDotAir f ue u0 : ℝ) : ℝ :=
  mDotAir * (1 + f) * ue - mDotAir * u0

lemma thrust_def (mDotAir f ue u0 : ℝ) :
    thrust mDotAir f ue u0 = mDotAir * (1 + f) * ue - mDotAir * u0 := rfl

/-- Factored thrust identity $T = \dot{m}_{\mathrm{air}} ((1 + f) u_e - u_0)$. -/
theorem thrust_eq_airMassFlow_mul (mDotAir f ue u0 : ℝ) :
    thrust mDotAir f ue u0 = mDotAir * ((1 + f) * ue - u0) := by
  rw [thrust_def]; ring

/-- Substituting $f = \dot{m}_f / \dot{m}_{\mathrm{air}}$ with $\dot{m}_{\mathrm{air}} \ne 0$
yields $T = (\dot{m}_{\mathrm{air}} + \dot{m}_f) u_e - \dot{m}_{\mathrm{air}} u_0$. -/
theorem thrust_eq_fuelMassFlow {mDotAir mDotF ue u0 : ℝ} (hma : mDotAir ≠ 0) :
    thrust mDotAir (mDotF / mDotAir) ue u0 = (mDotAir + mDotF) * ue - mDotAir * u0 := by
  rw [thrust_def]
  have h : mDotAir * (1 + mDotF / mDotAir) = mDotAir + mDotF := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hma]
  rw [h]

/-- Positive net thrust criterion when $\dot{m}_{\mathrm{air}} > 0$: $T > 0 \iff u_0 < (1 + f) u_e$.
-/
theorem thrust_pos_iff {mDotAir : ℝ} (hma : 0 < mDotAir) (f ue u0 : ℝ) :
    0 < thrust mDotAir f ue u0 ↔ u0 < (1 + f) * ue := by
  rw [thrust_eq_airMassFlow_mul, mul_pos_iff_of_pos_left hma, sub_pos]

/-- For positive air mass flow $\dot{m}_{\mathrm{air}} > 0$ and positive exhaust velocity
$u_e > 0$, thrust is strictly increasing in the fuel-to-air ratio $f$. -/
theorem thrust_strictMono_fuelRatio {mDotAir ue u0 : ℝ} (hma : 0 < mDotAir) (hue : 0 < ue) :
    StrictMono fun f ↦ thrust mDotAir f ue u0 := by
  intro f₁ f₂ hf
  dsimp only
  rw [thrust_def, thrust_def]
  have hdiff : mDotAir * (1 + f₂) * ue - mDotAir * u0 -
      (mDotAir * (1 + f₁) * ue - mDotAir * u0) = mDotAir * (f₂ - f₁) * ue := by ring
  have hpos : 0 < mDotAir * (f₂ - f₁) * ue := mul_pos (mul_pos hma (sub_pos.mpr hf)) hue
  linarith

/-- Concrete non-degenerate SFRJ operating-point witness at Table 1–2 cruise parameters:
all thermodynamic quantities (`regressionRate`, `frictionPressureDrop`, `portRadiusStep`,
`fuelMassFlowRate`, `equivalenceRatio`, `aftStaticTemp`, `theoreticalExhaustVel`,
`actualExhaustVel`, and `thrust`) are jointly positive and consistent. -/
theorem sfrj_nominal_operating_point_witness :
    let ga : ℝ := 120
    let p4 : ℝ := 500000
    let tt2 : ℝ := 748.6
    let t2 : ℝ := 620
    let t4Eq : ℝ := 2400
    let gamma4 : ℝ := 1.25
    let r4 : ℝ := 300
    let tt4 : ℝ := 2100
    let p0 : ℝ := 1197
    let pt4 : ℝ := 500000
    let mDotAir : ℝ := 1.2
    let fStoich : ℝ := 0.068
    let u0 : ℝ := 970
    let rDot := regressionRate 1e-5 0.5 0.3 0.2 ga p4 tt2
    let dp := frictionPressureDrop 0.02 (nominalGeometry.grainLength / 1000)
      (2 * (nominalGeometry.r3Min / 1000)) 1.5 220
    let r3Next := portRadiusStep nominalGeometry.r3Min rDot 0.1
    let mDotF := fuelMassFlowRate (nominalGeometry.r3Min / 1000)
      (nominalGeometry.grainLength / 1000) htpbDensity rDot
    let phiG := equivalenceRatio mDotF mDotAir fStoich
    let t4 := aftStaticTemp nominalCombustionEfficiency t4Eq t2
    let ueTh := theoreticalExhaustVel gamma4 r4 tt4 p0 pt4
    let ue := actualExhaustVel nominalNozzleEfficiency ueTh
    let T := thrust mDotAir (mDotF / mDotAir) ue u0
    0 < rDot ∧ 0 < dp ∧ nominalGeometry.r3Min < r3Next ∧ 0 < mDotF ∧ 0 < phiG ∧
      t4 ∈ Set.Icc t2 t4Eq ∧ 0 < ueTh ∧ 0 < ue ∧
      thrust mDotAir (mDotF / mDotAir) ue u0 = T := by
  intro ga p4 tt2 t2 t4Eq gamma4 r4 tt4 p0 pt4 mDotAir fStoich u0
    rDot dp r3Next mDotF phiG t4 ueTh ue T
  have hrDot : 0 < rDot :=
    regressionRate_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdp : 0 < dp :=
    frictionPressureDrop_pos (by norm_num) (by simp only [nominalGeometry]; norm_num)
      (by simp only [nominalGeometry]; norm_num) (by norm_num) (by norm_num)
  have hr3 : nominalGeometry.r3Min < r3Next :=
    portRadiusStep_gt_of_pos hrDot (by norm_num)
  have hmDotF : 0 < mDotF :=
    fuelMassFlowRate_pos (by simp only [nominalGeometry]; norm_num)
      (by simp only [nominalGeometry]; norm_num) (by simp only [htpbDensity]; norm_num) hrDot
  have hphiG : 0 < phiG :=
    equivalenceRatio_pos hmDotF (by norm_num) (by norm_num)
  have ht4 : t4 ∈ Set.Icc t2 t4Eq :=
    aftStaticTemp_mem_Icc (by simp only [nominalCombustionEfficiency]; norm_num)
      (by simp only [nominalCombustionEfficiency]; norm_num) (by norm_num)
  have hueTh : 0 < ueTh :=
    theoreticalExhaustVel_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hue : 0 < ue :=
    actualExhaustVel_pos (by simp only [nominalNozzleEfficiency]; norm_num) hueTh
  exact ⟨hrDot, hdp, hr3, hmDotF, hphiG, ht4, hueTh, hue, rfl⟩

end NozzleAndThrust

end Papers.arxiv_2506_08157
