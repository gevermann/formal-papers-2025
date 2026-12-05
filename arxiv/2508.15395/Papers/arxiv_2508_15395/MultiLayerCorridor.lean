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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2508_15395.CubicTrajectoryHelpers
public import Papers.arxiv_2508_15395.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-Layer UAM Corridor Accessibility and Benchmark Parameter Witnesses

Graph-theoretic reachability properties of semicircular multi-layer UAM corridor networks (direct
vertiport-to-outer-ring merging, passing-zone direction conservation, inbound/outbound component
separation, and two-stage indirect reachability for inner-ring corridors), together with
well-formedness proofs for the horizontal and tilted corridor benchmark geometries, eVTOL vehicle
parameters, and positive/negative multi-layer network witnesses.
-/

public section

namespace Papers.arxiv_2508_15395

section MultiLayerCorridors

/-- Adjacent layers receive opposite traffic directions under `layerDirection`. -/
theorem layerDirection_succ_ne (k : ℕ) : layerDirection (k + 1) ≠ layerDirection k := by
  rw [layerDirection_def, layerDirection_def]
  split_ifs <;> simp_all <;> omega

/-- **Direction preservation along passing zones**: any two corridors reachable via passing zones
share the same inbound/outbound direction. -/
theorem CorridorNetwork.passingGraph_reachable_dir (N : CorridorNetwork) {u v : CorridorNode}
    (h : N.passingGraph.Reachable u v) : u.dir = v.dir := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => rfl
  | cons hadj _ ih => exact (N.passingZone_dir hadj).trans ih

/-- **Inbound/outbound component separation**: corridors of opposite directions lie in disjoint
connected components of `N.passingGraph`. -/
theorem CorridorNetwork.disjoint_inbound_outbound_passing (N : CorridorNetwork)
    {u v : CorridorNode} (hdir : u.dir ≠ v.dir) : ¬ N.passingGraph.Reachable u v :=
  fun h ↦ hdir (N.passingGraph_reachable_dir h)

/-- Under alternating layer directions (`c.dir = layerDirection c.layer`), consecutive layers are
not reachable from one another via passing zones. -/
theorem CorridorNetwork.alternating_layer_disjoint (N : CorridorNetwork)
    {u v : CorridorNode} (hu : u.dir = layerDirection u.layer)
    (hv : v.dir = layerDirection v.layer) (hl : v.layer = u.layer + 1) :
    ¬ N.passingGraph.Reachable u v := by
  apply N.disjoint_inbound_outbound_passing
  rw [hu, hv, hl]
  exact (layerDirection_succ_ne u.layer).symm

/-- No inner-ring corridor can have a direct merge edge from the vertiport. -/
theorem CorridorNetwork.directConnected_disjoint_inner (N : CorridorNetwork)
    {c : CorridorNode} (hc : c.ring = .inner) :
    ¬ N.directConnected c ∧ ¬ N.vertiportGraph.Adj none (some c) := by
  have hn : ¬ N.directConnected c := fun h ↦ by
    have := N.directConnected_outer h
    rw [hc] at this
    exact CorridorRing.noConfusion this
  exact ⟨hn, by simpa using hn⟩

private def liftPassingWalk (N : CorridorNetwork) {u v : CorridorNode} :
    N.passingGraph.Walk u v → N.vertiportGraph.Walk (some u) (some v)
  | .nil => .nil
  | @SimpleGraph.Walk.cons _ _ _ w _ h rest =>
      @SimpleGraph.Walk.cons _ N.vertiportGraph (some u) (some w) (some v) h
        (liftPassingWalk N rest)

private lemma exists_outer_passing_of_vertiport_walk (N : CorridorNetwork) {c : CorridorNode}
    (W : N.vertiportGraph.Walk none (some c)) :
    ∃ c₀ : CorridorNode,
      N.directConnected c₀ ∧ c₀.ring = .outer ∧ N.passingGraph.Reachable c₀ c := by
  suffices h : ∀ {a b : Option CorridorNode} (W : N.vertiportGraph.Walk a b),
      ∀ c, b = some c →
        (∃ c₀, N.directConnected c₀ ∧ c₀.ring = .outer ∧ N.passingGraph.Reachable c₀ c) ∨
        ∃ u, a = some u ∧ N.passingGraph.Reachable u c by
    rcases h W c rfl with hex | ⟨_, hu, _⟩
    · exact hex
    · cases hu
  intro a b W
  induction W with
  | nil =>
    intro c hc
    right
    exact ⟨c, hc, SimpleGraph.Reachable.refl c⟩
  | @cons x y z hxy W' ih =>
    intro c hc
    rcases ih c hc with ⟨c₀, hd, hr, hreach⟩ | ⟨u, hy, hreach⟩
    · exact Or.inl ⟨c₀, hd, hr, hreach⟩
    · subst hy
      rcases x with _ | x'
      · exact Or.inl ⟨u, hxy, N.directConnected_outer hxy, hreach⟩
      · have hpass : N.passingGraph.Adj x' u := hxy
        exact Or.inr ⟨x', rfl, hpass.reachable.trans hreach⟩

/-- **Two-stage direct-indirect reachability**: a corridor `c` is reachable from the vertiport
`none` in `N.vertiportGraph` if and only if there exists a directly-connected outer corridor `c₀`
in the same direction (`c₀.dir = c.dir`) from which `c` is reachable via passing zones. -/
theorem CorridorNetwork.vertiport_direct_indirect_reachability (N : CorridorNetwork)
    (c : CorridorNode) :
    N.vertiportGraph.Reachable none (some c) ↔
      ∃ c₀ : CorridorNode,
        N.directConnected c₀ ∧ c₀.ring = .outer ∧ c₀.dir = c.dir ∧
          N.passingGraph.Reachable c₀ c := by
  constructor
  · rintro ⟨W⟩
    obtain ⟨c₀, hd, hr, hreach⟩ := exists_outer_passing_of_vertiport_walk N W
    exact ⟨c₀, hd, hr, N.passingGraph_reachable_dir hreach, hreach⟩
  · rintro ⟨c₀, hd, _, _, ⟨W⟩⟩
    exact ⟨@SimpleGraph.Walk.cons _ N.vertiportGraph none (some c₀) (some c) hd
      (liftPassingWalk N W)⟩

/-- **Inner-ring two-stage transition necessity**: every inner-ring corridor `c` reachable from
the vertiport cannot be directly connected and must first be accessed through a directly-connected
outer corridor `c₀ ≠ c` of the same direction followed by a nontrivial passing-zone transfer. -/
theorem CorridorNetwork.inner_reachability_requires_outer_passing (N : CorridorNetwork)
    {c : CorridorNode} (hc : c.ring = .inner)
    (hreach : N.vertiportGraph.Reachable none (some c)) :
    ¬ N.directConnected c ∧
      ∃ c₀ : CorridorNode,
        N.directConnected c₀ ∧ c₀.ring = .outer ∧ c₀ ≠ c ∧ c₀.dir = c.dir ∧
          N.passingGraph.Reachable c₀ c := by
  refine ⟨(N.directConnected_disjoint_inner hc).1, ?_⟩
  obtain ⟨c₀, hd, hr, hdir, hp⟩ := (N.vertiport_direct_indirect_reachability c).mp hreach
  have hne : c₀ ≠ c := fun heq ↦ by rw [heq, hc] at hr; exact CorridorRing.noConfusion hr
  exact ⟨c₀, hd, hr, hne, hdir, hp⟩

end MultiLayerCorridors

section BenchmarkWellFormednessAndWitnesses

/-- The horizontal benchmark geometry `table2Geometry` satisfies `IsWellFormedGeometry`. -/
theorem table2Geometry_wellFormed : IsWellFormedGeometry table2Geometry := by
  have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
  have htan := tan_deg_258_lt
  rw [isWellFormedGeometry_def, table2Geometry_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simpa using Real.pi_pos, by positivity [Real.pi_pos], by nlinarith, by nlinarith⟩

/-- The tilted-plane geometry `tiltedCorridorGeometry` satisfies `IsWellFormedGeometry`. -/
theorem tiltedCorridorGeometry_wellFormed : IsWellFormedGeometry tiltedCorridorGeometry := by
  have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
  have htan := tan_deg_258_lt
  rw [isWellFormedGeometry_def, tiltedCorridorGeometry_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by positivity [Real.pi_pos], by nlinarith, by nlinarith⟩
  rw [abs_of_pos (by positivity [Real.pi_pos])]; linarith [Real.pi_pos]

/-- The benchmark eVTOL vehicle `table2EvtolVehicle` satisfies `IsWellFormedEvtolVehicle`. -/
theorem table2EvtolVehicle_wellFormed : IsWellFormedEvtolVehicle table2EvtolVehicle := by
  rw [isWellFormedEvtolVehicle_def, table2EvtolVehicle_def]; norm_num

/-- Concrete multi-layer corridor network with alternating inbound/outbound layers:
lower outer corridors (`layer ≤ 1`) are directly connected to the vertiport while upper outer
corridors (`layer ≥ 2`) are not, and passing zones connect same-direction outer/inner pairs at
each layer and same-direction layers separated by `2`. -/
def exampleMultiLayerNetwork : CorridorNetwork where
  directConnected c := c.ring = .outer ∧ c.dir = layerDirection c.layer ∧ c.layer ≤ 1
  passingZone u v :=
    u ≠ v ∧ u.dir = layerDirection u.layer ∧ v.dir = layerDirection v.layer ∧
      u.dir = v.dir ∧
      ((u.layer = v.layer ∧ u.ring ≠ v.ring) ∨
        (u.ring = v.ring ∧ (u.layer + 2 = v.layer ∨ v.layer + 2 = u.layer)))
  directConnected_outer _ hc := hc.1
  passingZone_symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1.symm, ?_⟩
    rcases h.2.2.2.2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact Or.inl ⟨hl.symm, hr.symm⟩
    · exact Or.inr ⟨hr.symm, hl.symm⟩⟩
  passingZone_irrefl := ⟨fun _ h ↦ h.1 rfl⟩
  passingZone_dir _ _ h := h.2.2.2.1

/-- Direct-connection predicate characterization for `exampleMultiLayerNetwork`. -/
@[simp, grind =]
theorem exampleMultiLayerNetwork_directConnected_iff (c : CorridorNode) :
    exampleMultiLayerNetwork.directConnected c ↔
      c.ring = .outer ∧ c.dir = layerDirection c.layer ∧ c.layer ≤ 1 := Iff.rfl

/-- Passing-zone adjacency characterization for `exampleMultiLayerNetwork`. -/
@[simp, grind =]
theorem exampleMultiLayerNetwork_passingZone_iff (u v : CorridorNode) :
    exampleMultiLayerNetwork.passingZone u v ↔
      u ≠ v ∧ u.dir = layerDirection u.layer ∧ v.dir = layerDirection v.layer ∧
        u.dir = v.dir ∧
        ((u.layer = v.layer ∧ u.ring ≠ v.ring) ∨
          (u.ring = v.ring ∧ (u.layer + 2 = v.layer ∨ v.layer + 2 = u.layer))) := Iff.rfl

/-- Positive direct-reachability witness: in `exampleMultiLayerNetwork`, the lower outer inbound
corridor `⟨.outer, .inbound, 0⟩` is directly connected to the vertiport (`none`) and reachable
in a single edge of `exampleMultiLayerNetwork.vertiportGraph`. -/
theorem exampleMultiLayer_outer_direct :
    exampleMultiLayerNetwork.directConnected ⟨.outer, .inbound, 0⟩ ∧
      exampleMultiLayerNetwork.vertiportGraph.Reachable none
        (some ⟨.outer, .inbound, 0⟩) := by
  have hd : exampleMultiLayerNetwork.directConnected ⟨.outer, .inbound, 0⟩ := by
    refine ⟨rfl, ?_, by simp⟩
    rw [layerDirection_def]; decide
  exact ⟨hd, SimpleGraph.Adj.reachable hd⟩

/-- Positive indirect-reachability witness: in `exampleMultiLayerNetwork`, the upper inner inbound
corridor `⟨.inner, .inbound, 2⟩` is indirectly reachable from the vertiport via outer corridor
`⟨.outer, .inbound, 0⟩`. -/
theorem exampleMultiLayer_inner_reachable :
    exampleMultiLayerNetwork.vertiportGraph.Reachable none
      (some ⟨.inner, .inbound, 2⟩) := by
  rw [exampleMultiLayerNetwork.vertiport_direct_indirect_reachability]
  refine ⟨⟨.outer, .inbound, 0⟩, ?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, ?_, by simp⟩; rw [layerDirection_def]; decide
  · have h1 : exampleMultiLayerNetwork.passingGraph.Adj
        ⟨.outer, .inbound, 0⟩ ⟨.outer, .inbound, 2⟩ := by
      refine ⟨by simp, ?_, ?_, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩ <;>
        (rw [layerDirection_def]; decide)
    have h2 : exampleMultiLayerNetwork.passingGraph.Adj
        ⟨.outer, .inbound, 2⟩ ⟨.inner, .inbound, 2⟩ := by
      refine ⟨by simp, ?_, ?_, rfl, Or.inl ⟨rfl, by simp⟩⟩ <;>
        (rw [layerDirection_def]; decide)
    exact h1.reachable.trans h2.reachable

/-- Negative witness: upper outer corridors (`layer = 2`) are not directly connected, and inbound
and outbound corridors are unreachable in `exampleMultiLayerNetwork.passingGraph`. -/
theorem exampleMultiLayer_negative_witnesses :
    ¬ exampleMultiLayerNetwork.directConnected ⟨.outer, .inbound, 2⟩ ∧
      ¬ exampleMultiLayerNetwork.passingGraph.Reachable
          ⟨.outer, .inbound, 0⟩ ⟨.outer, .outbound, 1⟩ := by
  refine ⟨fun h ↦ by dsimp [exampleMultiLayerNetwork] at h; omega, ?_⟩
  exact exampleMultiLayerNetwork.alternating_layer_disjoint
    (by rw [layerDirection_def]; decide) (by rw [layerDirection_def]; decide) rfl

end BenchmarkWellFormednessAndWitnesses

end Papers.arxiv_2508_15395
