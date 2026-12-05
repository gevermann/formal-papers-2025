module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Core Domain Structures and Predicates for UAM Corridor Merging (`arXiv:2508.15395v1`)

Core parameter structures, coordinate projections, multi-layer corridor graph types, corridor
aircraft kinematics, merging-pair categories, and tactical scheduling result types.
-/

public section

namespace Papers.arxiv_2508_15395

/-- Geometric parameters defining a Take-off and Merging (TM) section and its upstream
observation zone. -/
@[ext]
structure CorridorGeometry where
  /-- Transition point altitude `L_d` above the vertiport. -/
  L_d : ℝ
  /-- Corridor centerline height `L_c` above the vertiport reference plane. -/
  L_c : ℝ
  /-- Length `L_m` of the Take-off and Merging (TM) section. -/
  L_m : ℝ
  /-- Length `L_o` of the upstream observation zone. -/
  L_o : ℝ
  /-- Minimum safe longitudinal distance `L_s` between adjacent corridor eVTOLs. -/
  L_s : ℝ
  /-- Minimum safe separation distance `s_f` between any two eVTOLs. -/
  s_f : ℝ
  /-- Obstacle limitation surface (OLS) departure angle `Θ_dep`. -/
  Θ_dep : ℝ
  /-- Rotation angle `φ` of the climb plane `X' D Z'` about the longitudinal axis. -/
  φ : ℝ

/-- Corridor centerline vertical coordinate `(L_c - L_d) / cos φ` in the rotated `X' D Z'` frame. -/
@[expose] noncomputable def CorridorGeometry.corridorTopZ (G : CorridorGeometry) : ℝ :=
  (G.L_c - G.L_d) / Real.cos G.φ

/-- Definitional expansion of `CorridorGeometry.corridorTopZ`. -/
theorem CorridorGeometry.corridorTopZ_def (G : CorridorGeometry) :
    G.corridorTopZ = (G.L_c - G.L_d) / Real.cos G.φ := rfl

/-- Well-formedness predicate on `CorridorGeometry` ensuring positive dimensions, valid tilt and
departure angles in `(-π/2, π/2)` / `[0, π/2)`, `s_f ≤ L_s`, and OLS clearance at the farthest
merging point `L_m - L_s`. -/
def IsWellFormedGeometry (G : CorridorGeometry) : Prop :=
  0 < G.L_d ∧ G.L_d < G.L_c ∧ 0 < G.L_m ∧ 0 < G.L_o ∧ 0 < G.s_f ∧ G.s_f ≤ G.L_s ∧
    |G.φ| < Real.pi / 2 ∧ 0 ≤ G.Θ_dep ∧ G.Θ_dep < Real.pi / 2 ∧
    (G.L_m - G.L_s) * Real.tan G.Θ_dep ≤ G.L_c - G.L_d

/-- Definitional characterization of `IsWellFormedGeometry`. -/
theorem isWellFormedGeometry_def (G : CorridorGeometry) :
    IsWellFormedGeometry G ↔
      0 < G.L_d ∧ G.L_d < G.L_c ∧ 0 < G.L_m ∧ 0 < G.L_o ∧ 0 < G.s_f ∧ G.s_f ≤ G.L_s ∧
        |G.φ| < Real.pi / 2 ∧ 0 ≤ G.Θ_dep ∧ G.Θ_dep < Real.pi / 2 ∧
        (G.L_m - G.L_s) * Real.tan G.Θ_dep ≤ G.L_c - G.L_d := Iff.rfl

/-- Grouped conjunction characterization of `IsWellFormedGeometry`. -/
theorem isWellFormedGeometry_iff (G : CorridorGeometry) :
    IsWellFormedGeometry G ↔
      (0 < G.L_d ∧ G.L_d < G.L_c) ∧ (0 < G.L_m ∧ 0 < G.L_o) ∧ (0 < G.s_f ∧ G.s_f ≤ G.L_s) ∧
        (|G.φ| < Real.pi / 2 ∧ 0 ≤ G.Θ_dep ∧ G.Θ_dep < Real.pi / 2) ∧
        (G.L_m - G.L_s) * Real.tan G.Θ_dep ≤ G.L_c - G.L_d := by
  rw [isWellFormedGeometry_def]; tauto

/-- Physical and mechanical parameters of a merging eVTOL vehicle. -/
@[ext]
structure EvtolVehicle where
  /-- Vehicle mass `m`. -/
  m : ℝ
  /-- Maximum available net thrust `F_max`. -/
  F_max : ℝ
  /-- Maximum permissible total airspeed `V_max`. -/
  V_max : ℝ
  /-- Gravitational acceleration constant `g`. -/
  g : ℝ
  /-- Take-off safety speed `v_TOSS` reached during the vertical ascent phase. -/
  v_TOSS : ℝ
  /-- Maximum permissible vertical rate of climb `RoC_max`. -/
  roc_max : ℝ

/-- Well-formedness predicate on `EvtolVehicle` requiring positive physical parameters,
`v_TOSS ≤ V_max`, and hover-capable maximum thrust `m * g < F_max`. -/
def IsWellFormedEvtolVehicle (E : EvtolVehicle) : Prop :=
  0 < E.m ∧ 0 < E.F_max ∧ 0 < E.V_max ∧ 0 < E.g ∧
    0 < E.v_TOSS ∧ E.v_TOSS ≤ E.V_max ∧ 0 < E.roc_max ∧ E.m * E.g < E.F_max

/-- Definitional characterization of `IsWellFormedEvtolVehicle`. -/
theorem isWellFormedEvtolVehicle_def (E : EvtolVehicle) :
    IsWellFormedEvtolVehicle E ↔
      0 < E.m ∧ 0 < E.F_max ∧ 0 < E.V_max ∧ 0 < E.g ∧
        0 < E.v_TOSS ∧ E.v_TOSS ≤ E.V_max ∧ 0 < E.roc_max ∧ E.m * E.g < E.F_max := Iff.rfl

/-- Grouped conjunction characterization of `IsWellFormedEvtolVehicle`. -/
theorem isWellFormedEvtolVehicle_iff (E : EvtolVehicle) :
    IsWellFormedEvtolVehicle E ↔
      (0 < E.m ∧ 0 < E.F_max ∧ 0 < E.V_max ∧ 0 < E.g) ∧
        (0 < E.v_TOSS ∧ E.v_TOSS ≤ E.V_max ∧ 0 < E.roc_max ∧ E.m * E.g < E.F_max) := by
  rw [isWellFormedEvtolVehicle_def]; tauto

/-- Traffic flow direction of a corridor in the multi-layer semicircular network. -/
inductive CorridorDirection
  | inbound
  | outbound
  deriving DecidableEq, Repr

/-- Concentric ring assignment in the semicircular multi-layer corridor cross-section: outer ring
(short-range, directly accessible from vertiports) vs. inner ring (long-range, accessed via passing
zones). -/
inductive CorridorRing
  | outer
  | inner
  deriving DecidableEq, Repr

/-- Node representing an individual UAM corridor in the multi-layer cross-section. -/
@[ext]
structure CorridorNode where
  /-- Ring membership (`outer` or `inner`). -/
  ring : CorridorRing
  /-- Traffic direction (`inbound` or `outbound`). -/
  dir : CorridorDirection
  /-- Vertical layer index `k`. -/
  layer : ℕ
  deriving DecidableEq, Repr

/-- Alternating inbound/outbound direction assignment by layer index `k`. -/
@[expose] def layerDirection (k : ℕ) : CorridorDirection :=
  if k % 2 = 0 then .inbound else .outbound

/-- Definitional expansion of `layerDirection`. -/
theorem layerDirection_def (k : ℕ) :
    layerDirection k = if k % 2 = 0 then .inbound else .outbound := rfl

/-- Multi-layer UAM corridor network equipped with direct vertiport-to-outer-corridor links and
symmetric, irreflexive, direction-preserving passing-zone connections. -/
structure CorridorNetwork where
  /-- Direct take-off merge connection from the vertiport to corridor `c`. -/
  directConnected : CorridorNode → Prop
  /-- Symmetric passing-zone transfer relation between corridors `u` and `v`. -/
  passingZone : CorridorNode → CorridorNode → Prop
  /-- Only outer-ring corridors can be directly connected to a vertiport. -/
  directConnected_outer : ∀ ⦃c : CorridorNode⦄, directConnected c → c.ring = .outer
  /-- Symmetry of passing-zone connectivity. -/
  passingZone_symm : Std.Symm passingZone
  /-- Irreflexivity of passing-zone connectivity. -/
  passingZone_irrefl : Std.Irrefl passingZone
  /-- Passing zones only connect corridors of the same traffic direction. -/
  passingZone_dir : ∀ ⦃u v : CorridorNode⦄, passingZone u v → u.dir = v.dir

/-- Simple graph on `CorridorNode` induced by `N.passingZone`. -/
@[expose] def CorridorNetwork.passingGraph (N : CorridorNetwork) : SimpleGraph CorridorNode where
  Adj := N.passingZone
  symm := N.passingZone_symm
  loopless := N.passingZone_irrefl

/-- Adjacency characterization for `CorridorNetwork.passingGraph`. -/
@[simp, grind =]
theorem CorridorNetwork.passingGraph_adj (N : CorridorNetwork) (u v : CorridorNode) :
    N.passingGraph.Adj u v ↔ N.passingZone u v := Iff.rfl

/-- Augmented simple graph on `Option CorridorNode` adjoining the vertiport (`none`) with edges
to directly connected corridors (`some c`) and passing-zone edges among corridors. -/
@[expose] def CorridorNetwork.vertiportGraph (N : CorridorNetwork) :
    SimpleGraph (Option CorridorNode) where
  Adj a b := match a, b with
    | none, some c => N.directConnected c
    | some c, none => N.directConnected c
    | some u, some v => N.passingZone u v
    | none, none => False
  symm := ⟨fun a b h ↦ by
    rcases a with _ | u <;> rcases b with _ | v
    · exact False.elim h
    · exact h
    · exact h
    · exact N.passingZone_symm.symm u v h⟩
  loopless := ⟨fun a h ↦ by
    rcases a with _ | u
    · exact h
    · exact N.passingZone_irrefl.irrefl u h⟩

/-- Adjacency between vertiport `none` and corridor `some c` in `CorridorNetwork.vertiportGraph`. -/
@[simp, grind =]
theorem CorridorNetwork.vertiportGraph_adj_none_some (N : CorridorNetwork) (c : CorridorNode) :
    N.vertiportGraph.Adj none (some c) ↔ N.directConnected c := Iff.rfl

/-- Adjacency between corridors `some u` and `some v` in `CorridorNetwork.vertiportGraph`. -/
@[simp, grind =]
theorem CorridorNetwork.vertiportGraph_adj_some_some (N : CorridorNetwork)
    (u v : CorridorNode) :
    N.vertiportGraph.Adj (some u) (some v) ↔ N.passingZone u v := Iff.rfl

/-- Constant-velocity corridor eVTOL trajectory parameterized by state `(x0, z0, vx, vz)` at
reference time `t0`. -/
@[ext]
structure CorridorAircraft where
  /-- Longitudinal coordinate `x'(t0)` in the climb-plane frame at reference time `t0`. -/
  x0 : ℝ
  /-- Vertical coordinate `z'(t0)` in the climb-plane frame at reference time `t0`. -/
  z0 : ℝ
  /-- Constant longitudinal cruise speed `v^{x'}`. -/
  vx : ℝ
  /-- Constant vertical speed `v^{z'}`. -/
  vz : ℝ
  /-- Reference timestamp `t0`. -/
  t0 : ℝ

/-- Longitudinal coordinate `a.x0 + a.vx * (t - a.t0)` of corridor aircraft `a` at time `t`. -/
@[expose] def CorridorAircraft.x (a : CorridorAircraft) (t : ℝ) : ℝ :=
  a.x0 + a.vx * (t - a.t0)

/-- Definitional expansion of `CorridorAircraft.x`. -/
theorem CorridorAircraft.x_def (a : CorridorAircraft) (t : ℝ) :
    a.x t = a.x0 + a.vx * (t - a.t0) := rfl

/-- Evaluation of `CorridorAircraft.x` at its reference time `a.t0`. -/
@[simp, grind =]
theorem CorridorAircraft.x_t0 (a : CorridorAircraft) : a.x a.t0 = a.x0 := by
  simp [CorridorAircraft.x_def]

/-- Longitudinal displacement `a.x t₁ - a.x t₂ = a.vx * (t₁ - t₂)`. -/
theorem CorridorAircraft.x_sub_x (a : CorridorAircraft) (t₁ t₂ : ℝ) :
    a.x t₁ - a.x t₂ = a.vx * (t₁ - t₂) := by
  simp only [CorridorAircraft.x_def]; ring

/-- Vertical coordinate `a.z0 + a.vz * (t - a.t0)` of corridor aircraft `a` at time `t`. -/
@[expose] def CorridorAircraft.z (a : CorridorAircraft) (t : ℝ) : ℝ :=
  a.z0 + a.vz * (t - a.t0)

/-- Definitional expansion of `CorridorAircraft.z`. -/
theorem CorridorAircraft.z_def (a : CorridorAircraft) (t : ℝ) :
    a.z t = a.z0 + a.vz * (t - a.t0) := rfl

/-- Evaluation of `CorridorAircraft.z` at its reference time `a.t0`. -/
@[simp, grind =]
theorem CorridorAircraft.z_t0 (a : CorridorAircraft) : a.z a.t0 = a.z0 := by
  simp [CorridorAircraft.z_def]

/-- Planar 2D Euclidean position vector `![a.x t, a.z t]` of corridor aircraft `a` at time `t`. -/
@[expose] noncomputable def CorridorAircraft.pos (a : CorridorAircraft) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a.x t, a.z t]

/-- Definitional expansion of `CorridorAircraft.pos`. -/
theorem CorridorAircraft.pos_def (a : CorridorAircraft) (t : ℝ) :
    a.pos t = WithLp.toLp 2 ![a.x t, a.z t] := rfl

/-- Coordinate projection of `CorridorAircraft.pos`. -/
@[simp, grind =]
theorem CorridorAircraft.pos_apply (a : CorridorAircraft) (t : ℝ) (i : Fin 2) :
    a.pos t i = match i with | 0 => a.x t | 1 => a.z t := by
  fin_cases i <;> simp [CorridorAircraft.pos]

/-- Predicate asserting that `a` cruises along the corridor centerline at altitude
`G.corridorTopZ` with zero vertical velocity (`vz = 0`) and positive forward speed (`0 < vx`). -/
def IsCorridorCruising (G : CorridorGeometry) (a : CorridorAircraft) : Prop :=
  a.z0 = G.corridorTopZ ∧ a.vz = 0 ∧ 0 < a.vx

/-- Definitional expansion of `IsCorridorCruising`. -/
theorem isCorridorCruising_def (G : CorridorGeometry) (a : CorridorAircraft) :
    IsCorridorCruising G a ↔ a.z0 = G.corridorTopZ ∧ a.vz = 0 ∧ 0 < a.vx := Iff.rfl

/-- Characterization of `IsCorridorCruising`. -/
theorem isCorridorCruising_iff (G : CorridorGeometry) (a : CorridorAircraft) :
    IsCorridorCruising G a ↔ a.z0 = G.corridorTopZ ∧ a.vz = 0 ∧ 0 < a.vx := Iff.rfl

/-- A cruising corridor aircraft remains at altitude `G.corridorTopZ` for all `t`. -/
theorem IsCorridorCruising.z_eq {G : CorridorGeometry} {a : CorridorAircraft}
    (ha : IsCorridorCruising G a) (t : ℝ) : a.z t = G.corridorTopZ := by
  rw [CorridorAircraft.z_def, ha.1, ha.2.1, zero_mul, add_zero]

/-- A cruising corridor aircraft has strictly positive forward speed. -/
theorem IsCorridorCruising.vx_pos {G : CorridorGeometry} {a : CorridorAircraft}
    (ha : IsCorridorCruising G a) : 0 < a.vx := ha.2.2

/-- Three-way tactical classification of a candidate merging pair `(h_k, h_{k+1})`. -/
inductive MergingPairCategory
  | safeAndValid
  | failedPair
  | unsafePair
  deriving DecidableEq, Repr

/-- Output tuple returned by the tactical merging-pair selection and take-off scheduling
procedure (Algorithm 1). -/
@[ext]
structure TacticalScheduleResult where
  /-- Selected leading corridor aircraft `h_d`. -/
  targetLead : CorridorAircraft
  /-- Selected trailing corridor aircraft `h_{d+1}`. -/
  targetTrail : CorridorAircraft
  /-- Zero-based index `d` of the selected pair in the extended observation list. -/
  pairIndex : ℕ
  /-- Scheduled actual take-off time `\bar{t}_i^0`. -/
  actualTakeOffTime : ℝ
  /-- Scheduled request evaluation time `t_i^q`. -/
  actualRequestTime : ℝ

/-- Table 2 simulation environment geometry parameters with vertical climb plane (`φ = 0`). -/
@[expose] noncomputable def table2Geometry : CorridorGeometry where
  L_d := 30.5; L_c := 305; L_m := 1050; L_o := 600
  L_s := 50; s_f := 50; Θ_dep := 2.58 * Real.pi / 180; φ := 0

/-- Definitional expansion of `table2Geometry`. -/
theorem table2Geometry_def : table2Geometry =
    ⟨30.5, 305, 1050, 600, 50, 50, 2.58 * Real.pi / 180, 0⟩ := rfl

/-- Tilted-plane variant (`φ = π / 6`) of the Table 2 simulation geometry parameters. -/
@[expose] noncomputable def tiltedCorridorGeometry : CorridorGeometry where
  L_d := 30.5; L_c := 305; L_m := 1050; L_o := 600
  L_s := 50; s_f := 50; Θ_dep := 2.58 * Real.pi / 180; φ := Real.pi / 6

/-- Definitional expansion of `tiltedCorridorGeometry`. -/
theorem tiltedCorridorGeometry_def : tiltedCorridorGeometry =
    ⟨30.5, 305, 1050, 600, 50, 50, 2.58 * Real.pi / 180, Real.pi / 6⟩ := rfl

/-- Table 2 simulation eVTOL vehicle parameters. -/
@[expose] def table2EvtolVehicle : EvtolVehicle where
  m := 240; F_max := 4800; V_max := 40; g := 9.81; v_TOSS := 8; roc_max := 9

/-- Definitional expansion of `table2EvtolVehicle`. -/
theorem table2EvtolVehicle_def : table2EvtolVehicle = ⟨240, 4800, 40, 9.81, 8, 9⟩ := rfl

end Papers.arxiv_2508_15395
