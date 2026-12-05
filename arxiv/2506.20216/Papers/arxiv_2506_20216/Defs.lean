/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Rosolia, Marc Bataillou Almagro, George
   Iosifidis, Martin Gross, Georgios Paschos, "Speed-Aware Network Design: A Parametric
   Optimization Approach", arXiv:2506.20216, https://arxiv.org/abs/2506.20216v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_20216/README.md.
-/

public import PaperLib.Optimization.Combinatorial.ConcaveClosure
public import TauCeti.Combinatorics.Network.Augmentation
public import TauCeti.Combinatorics.Network.Excess
public import TauCeti.Combinatorics.Network.Walk

/-!
# Network, Multicommodity Demand, Path Transit Times, and Origin Inventory

Core domain structures and helper APIs for the speed-aware Multicommodity Capacitated Network
Design with Unsplittable demands (MCND-U) problem of Rosolia et al. (`arXiv:2506.20216`,
Section 3):

1. **`TransportNetwork`**: directed middle-mile graph `G = (V, E)` partitioned into origins `O`,
   destinations `D`, and intermediate consolidation hubs `H`, together with per-truck link opening
   costs `c_e`, per-truck capacities `V_e ≥ 0`, link transit times, and the Next-Day Delivery
   (NDD) transit-time threshold `max_tt`.
2. **Walk transit times & short-path indicators**: path transit time along a `TauCeti.ArrowWalk`,
   predicate `IsShortWalk`, and binary indicator `shortWalkWeight` (`w_p ∈ {0, 1}`).
3. **`CommodityDemand`**: multicommodity demand catalog `K` with origin-destination pairs
   `k = (o_k, d_k)`, volumes `v_k ≥ 0`, and active simple directed paths `P_k` realized as
   `TauCeti.ArrowWalk`s, plus link-incidence sets `P_{k ∋ e}` and destination origin sets `O_d`.
4. **`OriginInventory`**: finite item sets `U_o` stored at origin nodes `o ∈ O`.

## Main declarations

- `Papers.arxiv_2506_20216.TransportNetwork`: directed middle-mile transportation network.
- `Papers.arxiv_2506_20216.walkTransitTime`, `Papers.arxiv_2506_20216.IsShortWalk`,
  `Papers.arxiv_2506_20216.shortWalkWeight`: walk transit time and `0`/`1` short-path indicator.
- `Papers.arxiv_2506_20216.CommodityDemand`: multicommodity demands and active simple paths.
- `Papers.arxiv_2506_20216.originsFor`, `Papers.arxiv_2506_20216.commodityOfOrigin`:
  origins serving a destination `d` and the unique commodity for `(o, d)`.
- `Papers.arxiv_2506_20216.OriginInventory`: item inventories stored at origin nodes.

## Source correspondence

Corresponds to Section 3.1–3.2 of `arXiv:2506.20216`
(`sec3-model.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open BigOperators Finset TauCeti

namespace Papers.arxiv_2506_20216

/-! ### 1. Directed Transportation Network -/

/-- Directed middle-mile transportation network `G = (V, E)` with vertex partition
`V = O ∪ D ∪ H`, per-truck link costs `c_e`, link truck capacities `V_e ≥ 0`, link transit
times, and Next-Day Delivery threshold `maxTransitTime`. -/
@[ext]
structure TransportNetwork (V : Type*) (Hom : V → V → Type*)
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)] where
  /-- Origin warehouse nodes `O`. -/
  origins : Finset V
  /-- Destination distribution-center nodes `D`. -/
  destinations : Finset V
  /-- Intermediate consolidation hub nodes `H`. -/
  hubs : Finset V
  /-- `O` and `D` are disjoint. -/
  origins_disjoint_destinations : Disjoint origins destinations
  /-- `O` and `H` are disjoint. -/
  origins_disjoint_hubs : Disjoint origins hubs
  /-- `D` and `H` are disjoint. -/
  destinations_disjoint_hubs : Disjoint destinations hubs
  /-- Every vertex lies in `O ∪ D ∪ H`. -/
  univ_eq_union : origins ∪ destinations ∪ hubs = Finset.univ
  /-- Cost `c_e` of opening one truck on link `e`. -/
  truckCost : TauCeti.Assignment Hom ℝ
  /-- Capacity `V_e` of one truck on link `e`. -/
  truckCapacity : TauCeti.Assignment Hom ℝ
  /-- Truck capacities are nonnegative (`V_e ≥ 0`). -/
  truckCapacity_nonneg : ∀ {u v : V} (e : Hom u v), 0 ≤ truckCapacity e
  /-- Transit time on link `e`. -/
  transitTime : TauCeti.Assignment Hom ℝ
  /-- Link transit times are nonnegative. -/
  transitTime_nonneg : ∀ {u v : V} (e : Hom u v), 0 ≤ transitTime e
  /-- Maximum transit time eligible for Next-Day Delivery (NDD). -/
  maxTransitTime : ℝ
  /-- NDD transit-time threshold is nonnegative. -/
  maxTransitTime_nonneg : 0 ≤ maxTransitTime

section NetworkHelpers

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]

/-- Any origin node is distinct from any destination node. -/
theorem TransportNetwork.origin_ne_dest (N : TransportNetwork V Hom) {o d : V}
    (ho : o ∈ N.origins) (hd : d ∈ N.destinations) : o ≠ d :=
  fun heq ↦ Finset.disjoint_left.mp N.origins_disjoint_destinations ho (heq ▸ hd)

/-- Any origin node is distinct from any hub node. -/
theorem TransportNetwork.origin_ne_hub (N : TransportNetwork V Hom) {o h : V}
    (ho : o ∈ N.origins) (hh : h ∈ N.hubs) : o ≠ h :=
  fun heq ↦ Finset.disjoint_left.mp N.origins_disjoint_hubs ho (heq ▸ hh)

/-- Any destination node is distinct from any hub node. -/
theorem TransportNetwork.dest_ne_hub (N : TransportNetwork V Hom) {d h : V}
    (hd : d ∈ N.destinations) (hh : h ∈ N.hubs) : d ≠ h :=
  fun heq ↦ Finset.disjoint_left.mp N.destinations_disjoint_hubs hd (heq ▸ hh)

/-- Total transit time of a directed walk `p` in `N`, defined as the sum of link transit times
along `p.arrows`. -/
def walkTransitTime (N : TransportNetwork V Hom) {s t : V} (p : ArrowWalk Hom s t) : ℝ :=
  (p.arrows.map fun a ↦ N.transitTime a.2.2).sum

/-- Definitional unfolding of `walkTransitTime`. -/
lemma walkTransitTime_def (N : TransportNetwork V Hom) {s t : V} (p : ArrowWalk Hom s t) :
    walkTransitTime N p = (p.arrows.map fun a ↦ N.transitTime a.2.2).sum := rfl

@[simp]
theorem walkTransitTime_nil (N : TransportNetwork V Hom) (s : V) :
    walkTransitTime N (ArrowWalk.nil s : ArrowWalk Hom s s) = 0 := by
  simp [walkTransitTime]

@[simp]
theorem walkTransitTime_cons (N : TransportNetwork V Hom) {s t x : V}
    (p : ArrowWalk Hom s t) (e : Hom t x) :
    walkTransitTime N (p.cons e) = walkTransitTime N p + N.transitTime e := by
  simp [walkTransitTime]

@[simp]
theorem walkTransitTime_comp (N : TransportNetwork V Hom) {s t x : V}
    (p : ArrowWalk Hom s t) (p' : ArrowWalk Hom t x) :
    walkTransitTime N (p.comp p') = walkTransitTime N p + walkTransitTime N p' := by
  simp [walkTransitTime]

theorem walkTransitTime_nonneg (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) : 0 ≤ walkTransitTime N p := by
  rw [walkTransitTime_def]
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact N.transitTime_nonneg a.2.2

/-- A directed walk `p` is short (eligible for Next-Day Delivery) when its total transit time is
strictly below `N.maxTransitTime`. -/
def IsShortWalk (N : TransportNetwork V Hom) {s t : V} (p : ArrowWalk Hom s t) : Prop :=
  walkTransitTime N p < N.maxTransitTime

/-- Characterization of `IsShortWalk`. -/
@[simp, grind =]
lemma isShortWalk_iff (N : TransportNetwork V Hom) {s t : V} (p : ArrowWalk Hom s t) :
    IsShortWalk N p ↔ walkTransitTime N p < N.maxTransitTime := Iff.rfl

/-- Binary indicator `w_p ∈ {0, 1}` equal to `1` if `p` is short and `0` otherwise. -/
noncomputable def shortWalkWeight (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) : ℝ := by
  classical
  exact if IsShortWalk N p then 1 else 0

/-- Evaluation of `shortWalkWeight` as an `ite` under any `Decidable` instance. -/
lemma shortWalkWeight_eq_ite (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) [Decidable (IsShortWalk N p)] :
    shortWalkWeight N p = if IsShortWalk N p then 1 else 0 := by
  unfold shortWalkWeight
  split_ifs <;> rfl

@[simp]
theorem shortWalkWeight_eq_one_iff (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) :
    shortWalkWeight N p = 1 ↔ IsShortWalk N p := by
  classical
  rw [shortWalkWeight_eq_ite]
  by_cases h : IsShortWalk N p <;> simp

@[simp]
theorem shortWalkWeight_eq_zero_iff (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) :
    shortWalkWeight N p = 0 ↔ ¬IsShortWalk N p := by
  classical
  rw [shortWalkWeight_eq_ite]
  by_cases h : IsShortWalk N p <;> simp

theorem shortWalkWeight_nonneg (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) : 0 ≤ shortWalkWeight N p := by
  classical
  rw [shortWalkWeight_eq_ite]
  split_ifs <;> norm_num

theorem shortWalkWeight_le_one (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) : shortWalkWeight N p ≤ 1 := by
  classical
  rw [shortWalkWeight_eq_ite]
  split_ifs <;> norm_num

theorem shortWalkWeight_binary (N : TransportNetwork V Hom) {s t : V}
    (p : ArrowWalk Hom s t) :
    shortWalkWeight N p = 0 ∨ shortWalkWeight N p = 1 := by
  classical
  rw [shortWalkWeight_eq_ite]
  split_ifs <;> simp

end NetworkHelpers

/-! ### 2. Multicommodity Demands, Active Paths, and Origin Inventories -/

/-- Multicommodity demand catalog `K` on `N`, assigning each commodity `k = (o_k, d_k)` a
volume `v_k ≥ 0` and a finite nonempty family of active simple directed paths `P_k`. -/
@[ext]
structure CommodityDemand {V : Type*} {Hom : V → V → Type*}
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
    (N : TransportNetwork V Hom) (K : Type*) [Fintype K] [DecidableEq K] where
  /-- Origin node `o_k` of commodity `k`. -/
  origin : K → V
  /-- Destination node `d_k` of commodity `k`. -/
  dest : K → V
  /-- Each commodity originates at an origin node in `N.origins`. -/
  origin_mem : ∀ k, origin k ∈ N.origins
  /-- Each commodity terminates at a destination node in `N.destinations`. -/
  dest_mem : ∀ k, dest k ∈ N.destinations
  /-- Commodities are uniquely indexed by their `(o_k, d_k)` origin-destination pair. -/
  pair_injective : Function.Injective (fun k ↦ (origin k, dest k))
  /-- Demand volume `v_k` of commodity `k`. -/
  volume : K → ℝ
  /-- Demand volumes are nonnegative (`v_k ≥ 0`). -/
  volume_nonneg : ∀ k, 0 ≤ volume k
  /-- Index type for active paths `P_k` of commodity `k`. -/
  PathId : K → Type*
  /-- Finite path index instance. -/
  pathId_fintype : ∀ k, Fintype (PathId k)
  /-- Decidable equality on path indices. -/
  pathId_decidableEq : ∀ k, DecidableEq (PathId k)
  /-- Directed walk in `G` realizing active path `p ∈ P_k`. -/
  pathWalk : ∀ k, PathId k → ArrowWalk Hom (origin k) (dest k)
  /-- Active paths are simple directed paths (no repeated vertices or links). -/
  pathWalk_isPath : ∀ k p, (pathWalk k p).IsPath
  /-- Distinct path indices map to distinct walks. -/
  pathWalk_injective : ∀ k, Function.Injective (pathWalk k)
  /-- Every commodity has at least one active path. -/
  pathId_nonempty : ∀ k, Nonempty (PathId k)

attribute [instance] CommodityDemand.pathId_fintype CommodityDemand.pathId_decidableEq

section CommodityHelpers

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  (D : CommodityDemand N K)

/-- For every commodity `k`, `D.origin k ≠ D.dest k`. -/
theorem CommodityDemand.origin_ne_dest (k : K) : D.origin k ≠ D.dest k :=
  N.origin_ne_dest (D.origin_mem k) (D.dest_mem k)

/-- Binary short-path weight `w_p ∈ {0, 1}` of active path `p ∈ P_k`. -/
noncomputable def pathShortWeight (k : K) (p : D.PathId k) : ℝ :=
  shortWalkWeight N (D.pathWalk k p)

/-- Definitional unfolding of `pathShortWeight`. -/
lemma pathShortWeight_def (k : K) (p : D.PathId k) :
    pathShortWeight D k p = shortWalkWeight N (D.pathWalk k p) := rfl

theorem pathShortWeight_nonneg (k : K) (p : D.PathId k) :
    0 ≤ pathShortWeight D k p :=
  shortWalkWeight_nonneg N (D.pathWalk k p)

theorem pathShortWeight_le_one (k : K) (p : D.PathId k) :
    pathShortWeight D k p ≤ 1 :=
  shortWalkWeight_le_one N (D.pathWalk k p)

theorem pathShortWeight_binary (k : K) (p : D.PathId k) :
    pathShortWeight D k p = 0 ∨ pathShortWeight D k p = 1 :=
  shortWalkWeight_binary N (D.pathWalk k p)

/-- Subset `P_{k ∋ e} ⊆ P_k` of active commodity-`k` paths traversing link `e : Hom u v`. -/
def pathsTraversing (k : K) {u v : V} (e : Hom u v) : Finset (D.PathId k) :=
  Finset.univ.filter fun p ↦ (⟨u, v, e⟩ : Σ a b, Hom a b) ∈ (D.pathWalk k p).arrows

/-- Definitional unfolding of `pathsTraversing`. -/
lemma pathsTraversing_def (k : K) {u v : V} (e : Hom u v) :
    pathsTraversing D k e =
      Finset.univ.filter fun p ↦ (⟨u, v, e⟩ : Σ a b, Hom a b) ∈ (D.pathWalk k p).arrows := rfl

@[simp, grind =]
lemma mem_pathsTraversing_iff (k : K) {u v : V} (e : Hom u v) (p : D.PathId k) :
    p ∈ pathsTraversing D k e ↔
      (⟨u, v, e⟩ : Σ a b, Hom a b) ∈ (D.pathWalk k p).arrows := by
  simp [pathsTraversing]

/-- Because every active path is a simple directed path, `walkAssignment` counts each traversed
link `e` either `1` time (when `p ∈ P_{k ∋ e}`) or `0` times. -/
theorem walkAssignment_pathWalk_eq_ite (k : K) (p : D.PathId k) (q : ℝ)
    {u v : V} (e : Hom u v) :
    walkAssignment (D.pathWalk k p) q e =
      if p ∈ pathsTraversing D k e then q else 0 := by
  have hnodup : (D.pathWalk k p).arrows.Nodup := (D.pathWalk_isPath k p).nodup_arrows
  split_ifs with hmem
  · rw [mem_pathsTraversing_iff] at hmem
    exact walkAssignment_eq_of_mem hnodup q hmem
  · rw [mem_pathsTraversing_iff] at hmem
    exact walkAssignment_eq_zero_of_notMem (D.pathWalk k p) q hmem

/-- Set `O_d ⊆ O` of origins that form a commodity `(o, d) ∈ K` with destination `d`. -/
def originsFor (d : V) : Finset ↥N.origins :=
  Finset.univ.filter fun o : ↥N.origins ↦ ∃ k : K, D.origin k = o.1 ∧ D.dest k = d

/-- Definitional unfolding of `originsFor`. -/
lemma originsFor_def (d : V) :
    originsFor D d =
      Finset.univ.filter fun o : ↥N.origins ↦ ∃ k : K, D.origin k = o.1 ∧ D.dest k = d := rfl

@[simp, grind =]
lemma mem_originsFor_iff (d : V) (o : ↥N.origins) :
    o ∈ originsFor D d ↔ ∃ k : K, D.origin k = o.1 ∧ D.dest k = d := by
  simp [originsFor]

/-- For each origin `o` serving `d` (`o ∈ O_d`), the unique commodity `k = (o, d) ∈ K`. -/
noncomputable def commodityOfOrigin (d : V) (o : ↥N.origins) (ho : o ∈ originsFor D d) : K :=
  Classical.choose ((mem_originsFor_iff D d o).mp ho)

theorem commodityOfOrigin_spec (d : V) (o : ↥N.origins) (ho : o ∈ originsFor D d) :
    D.origin (commodityOfOrigin D d o ho) = o.1 ∧
      D.dest (commodityOfOrigin D d o ho) = d :=
  Classical.choose_spec ((mem_originsFor_iff D d o).mp ho)

theorem commodityOfOrigin_eq_of_eq (d : V) (o : ↥N.origins) (ho : o ∈ originsFor D d)
    {k : K} (hko : D.origin k = o.1) (hkd : D.dest k = d) :
    commodityOfOrigin D d o ho = k := by
  have hspec := commodityOfOrigin_spec D d o ho
  exact D.pair_injective (Prod.ext (hspec.1.trans hko.symm) (hspec.2.trans hkd.symm))

end CommodityHelpers

/-- Item inventory assignment `{U_o}_{o ∈ O}` mapping each origin node `o ∈ O` to the finite
set `U_o` of unique items stored at `o`. -/
@[ext]
structure OriginInventory {V : Type*} {Hom : V → V → Type*}
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
    (N : TransportNetwork V Hom) (Item : Type*) [Fintype Item] [DecidableEq Item] where
  /-- Finite set `U_o` of unique items stored at origin `o`. -/
  stock : ↥N.origins → Finset Item

end Papers.arxiv_2506_20216
