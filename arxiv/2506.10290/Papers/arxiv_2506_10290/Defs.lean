module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiankuo Zhang, Jingze Li, and Benoit
   Montreuil, "Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub
   Networks with Multi-Carrier Operations", arXiv:2506.10290, https://arxiv.org/abs/2506.10290.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10290.TimeExpandedNetwork

/-!
# Multi-Carrier Hyperconnected LTL Problem, Schedule, and Constraints (Section 3, Equations (1)–(6))

Defines the problem data, decision variables, objective function, and constraint predicates of the
multi-carrier hyperconnected less-than-truckload (LTL) service network design formulation from
Section 3 of Tiankuo Zhang, Jingze Li, and Benoit Montreuil, *Dynamic Less-Than-Truckload
Transportation Planning in Hyperconnected Hub Networks with Multi-Carrier Operations*
(`paper__1_.tex`, lines 59–74, Equations (1)–(6)).

## Main declarations

- **Problem and schedule structures**: `HyperconnectedLTL.LTLProblem`,
  `HyperconnectedLTL.IsAdmissibleLTLProblem`, `HyperconnectedLTL.LTLSchedule`.
- **Objective and constraints (Equations (1)–(6))**: `HyperconnectedLTL.variableCost`,
  `HyperconnectedLTL.fixedTruckCost`, `HyperconnectedLTL.totalCost`,
  `HyperconnectedLTL.commodityRhs`, `HyperconnectedLTL.IsCommodityFlowConserved`,
  `HyperconnectedLTL.IsArcCapacityFeasible`, `HyperconnectedLTL.IsArcCapacityFeasibleLiteral`,
  `HyperconnectedLTL.IsInitialFleetMatched`, `HyperconnectedLTL.IsFinalFleetBounded`,
  `HyperconnectedLTL.IsFinalFleetBoundedLiteral`, `HyperconnectedLTL.IsTruckFlowConserved`,
  `HyperconnectedLTL.IsScheduleIntegrality`, `HyperconnectedLTL.IsFeasibleSchedule`,
  `HyperconnectedLTL.IsFeasibleScheduleLiteral`, `HyperconnectedLTL.IsOptimalSchedule`.

## Source correspondence

- `paper__1_.tex`, Section 3 (`lines 59–74`), Equations (1)–(6).

## Formalization Notes

Both the repaired and literal printed forms of Equations (3) and (5) (`paper__1_.tex`, lines 70
and 72) are defined here (`IsArcCapacityFeasible` vs `IsArcCapacityFeasibleLiteral` and
`IsFinalFleetBounded` vs `IsFinalFleetBoundedLiteral`); compiling counterexamples and equivalence
characterizations are proved in `Papers/arxiv_2506_10290/MultiCarrierModel.lean`.
-/

@[expose] public section

namespace HyperconnectedLTL

open Finset

/-! ### Multi-carrier LTL problem and schedule -/

section Definitions

/-- Multi-carrier hyperconnected LTL transportation planning problem (`LTLProblem`), bundling the
physical hub network $\mathcal{G}^P$, commodity orders $\mathcal{K}$, participating carriers
$\mathcal{S}$, service regions $\mathcal{N}_s$, fleet bounds $(m_{sn}^0, m_{sn}^T)$, fixed
costs $f_a$, and uniform truck volume capacity $v^{\max}$. -/
@[ext]
structure LTLProblem (H K S : Type*) where
  /-- Underlying physical hub network $\mathcal{G}^P = (\mathcal{N}^P, \mathcal{A}^P)$ and
  horizon $T$. -/
  network : PhysicalNetwork H
  /-- Set of commodity orders $\mathcal{K}$. -/
  commodities : Finset K
  /-- Origin hub $o_k$ of commodity $k$. -/
  origin : K → H
  /-- Destination hub $d_k$ of commodity $k$. -/
  dest : K → H
  /-- Release time $r_k$ of commodity $k$. -/
  releaseTime : K → ℕ
  /-- Deadline $l_k$ of commodity $k$. -/
  deadline : K → ℕ
  /-- Volume $v_k$ of commodity $k$. -/
  volume : K → ℝ
  /-- Variable transportation cost $c_a^k$ for commodity $k$ on timed moving arc $a$. -/
  varCost : K → ((H × ℕ) × (H × ℕ)) → ℝ
  /-- Set of participating carriers $\mathcal{S}$. -/
  carriers : Finset S
  /-- Service region $\mathcal{N}_s \subseteq \mathcal{N}^P$ of carrier $s$. -/
  serviceRegion : S → Finset H
  /-- Initial truck count $m_{sn}^0$ of carrier $s$ at hub $n$ at $t = 0$. -/
  initTrucks : S → H → ℕ
  /-- Minimum required final truck count $m_{sn}^T$ of carrier $s$ at hub $n$ at $t = T$. -/
  minFinalTrucks : S → H → ℕ
  /-- Fixed truck allocation cost $f_a$ on timed moving arc $a$. -/
  fixedCost : ((H × ℕ) × (H × ℕ)) → ℝ
  /-- Uniform truck volume capacity $v^{\max}$. -/
  truckMaxVolume : ℝ

/-- Admissibility conditions for an `LTLProblem`: well-formed physical network, valid distinct
timed origin/destination pairs with positive commodity volumes, nonnegative costs, positive truck
capacity, and carrier service regions contained in `network.hubs`. -/
def IsAdmissibleLTLProblem {H K S : Type*} [DecidableEq H] (P : LTLProblem H K S) : Prop :=
  IsWellFormedPhysicalNetwork P.network ∧
    (∀ k ∈ P.commodities,
      (P.origin k, P.releaseTime k) ∈ timedNodes P.network ∧
      (P.dest k, P.deadline k) ∈ timedNodes P.network ∧
      (P.origin k, P.releaseTime k) ≠ (P.dest k, P.deadline k) ∧
      0 < P.volume k) ∧
    (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, 0 ≤ P.varCost k a) ∧
    (∀ a ∈ movingArcs P.network, 0 ≤ P.fixedCost a) ∧
    0 < P.truckMaxVolume ∧
    (∀ s ∈ P.carriers, P.serviceRegion s ⊆ P.network.hubs)

lemma isAdmissibleLTLProblem_def {H K S : Type*} [DecidableEq H] (P : LTLProblem H K S) :
    IsAdmissibleLTLProblem P =
      (IsWellFormedPhysicalNetwork P.network ∧
        (∀ k ∈ P.commodities,
          (P.origin k, P.releaseTime k) ∈ timedNodes P.network ∧
          (P.dest k, P.deadline k) ∈ timedNodes P.network ∧
          (P.origin k, P.releaseTime k) ≠ (P.dest k, P.deadline k) ∧
          0 < P.volume k) ∧
        (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, 0 ≤ P.varCost k a) ∧
        (∀ a ∈ movingArcs P.network, 0 ≤ P.fixedCost a) ∧
        0 < P.truckMaxVolume ∧
        (∀ s ∈ P.carriers, P.serviceRegion s ⊆ P.network.hubs)) := rfl

@[simp, grind =]
lemma isAdmissibleLTLProblem_iff {H K S : Type*} [DecidableEq H] (P : LTLProblem H K S) :
    IsAdmissibleLTLProblem P ↔
      IsWellFormedPhysicalNetwork P.network ∧
        (∀ k ∈ P.commodities,
          (P.origin k, P.releaseTime k) ∈ timedNodes P.network ∧
          (P.dest k, P.deadline k) ∈ timedNodes P.network ∧
          (P.origin k, P.releaseTime k) ≠ (P.dest k, P.deadline k) ∧
          0 < P.volume k) ∧
        (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, 0 ≤ P.varCost k a) ∧
        (∀ a ∈ movingArcs P.network, 0 ≤ P.fixedCost a) ∧
        0 < P.truckMaxVolume ∧
        (∀ s ∈ P.carriers, P.serviceRegion s ⊆ P.network.hubs) := Iff.rfl

namespace IsAdmissibleLTLProblem
variable {H K S : Type*} [DecidableEq H] {P : LTLProblem H K S}

/-- Physical hub network of an admissible problem is well-formed. -/
theorem network_wellFormed (hP : IsAdmissibleLTLProblem P) :
    IsWellFormedPhysicalNetwork P.network := hP.1
/-- Timed origin `(o_k, r_k)` of any commodity `k ∈ P.commodities` lies in `timedNodes P.network`.
-/
theorem origin_mem_timedNodes (hP : IsAdmissibleLTLProblem P) {k : K}
    (hk : k ∈ P.commodities) : (P.origin k, P.releaseTime k) ∈ timedNodes P.network :=
  (hP.2.1 k hk).1
/-- Timed destination `(d_k, l_k)` of any commodity `k ∈ P.commodities` lies in `timedNodes
P.network`. -/
theorem dest_mem_timedNodes (hP : IsAdmissibleLTLProblem P) {k : K}
    (hk : k ∈ P.commodities) : (P.dest k, P.deadline k) ∈ timedNodes P.network :=
  (hP.2.1 k hk).2.1
/-- Timed origin and destination of any commodity `k ∈ P.commodities` are distinct. -/
theorem origin_ne_dest_timed (hP : IsAdmissibleLTLProblem P) {k : K}
    (hk : k ∈ P.commodities) : (P.origin k, P.releaseTime k) ≠ (P.dest k, P.deadline k) :=
  (hP.2.1 k hk).2.2.1
/-- Every commodity `k ∈ P.commodities` in an admissible problem has positive volume. -/
theorem volume_pos (hP : IsAdmissibleLTLProblem P) {k : K}
    (hk : k ∈ P.commodities) : 0 < P.volume k := (hP.2.1 k hk).2.2.2
/-- Variable transportation costs are nonnegative on moving arcs for commodities in `P`. -/
theorem varCost_nonneg (hP : IsAdmissibleLTLProblem P) {k : K} (hk : k ∈ P.commodities)
    {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ movingArcs P.network) : 0 ≤ P.varCost k a :=
  hP.2.2.1 k hk a ha
/-- Fixed truck allocation costs are nonnegative on moving arcs. -/
theorem fixedCost_nonneg (hP : IsAdmissibleLTLProblem P) {a : (H × ℕ) × (H × ℕ)}
    (ha : a ∈ movingArcs P.network) : 0 ≤ P.fixedCost a := hP.2.2.2.1 a ha
/-- Uniform truck capacity `P.truckMaxVolume` is strictly positive. -/
theorem truckMaxVolume_pos (hP : IsAdmissibleLTLProblem P) : 0 < P.truckMaxVolume :=
  hP.2.2.2.2.1
/-- Every carrier service region in `P` is contained in `P.network.hubs`. -/
theorem serviceRegion_subset (hP : IsAdmissibleLTLProblem P) {s : S} (hs : s ∈ P.carriers) :
    P.serviceRegion s ⊆ P.network.hubs := hP.2.2.2.2.2 s hs

end IsAdmissibleLTLProblem

/-- Decision variables $(X_{ka}, Y_{sa})$ for commodity routing and carrier truck allocation on
timed arcs. -/
@[ext]
structure LTLSchedule (H K S : Type*) where
  /-- Commodity arc indicator $X_{ka}$ on timed arcs. -/
  x : K → ((H × ℕ) × (H × ℕ)) → ℤ
  /-- Carrier truck count $Y_{sa}$ on timed arcs. -/
  y : S → ((H × ℕ) × (H × ℕ)) → ℤ

end Definitions

/-! ### Objective function and constraints (Equations (1)–(6)) -/

section ObjectiveAndConstraints

variable {H K S : Type*} [DecidableEq H]

/-- Total variable transportation cost $\sum_{k \in \mathcal{K}} \sum_{a \in \mathcal{A}}
c_a^k X_{ka}$ in Equation (1). -/
def variableCost (P : LTLProblem H K S) (w : LTLSchedule H K S) : ℝ :=
  ∑ k ∈ P.commodities, ∑ a ∈ movingArcs P.network, P.varCost k a * (w.x k a : ℝ)

/-- Total fixed truck allocation cost $\sum_{s \in \mathcal{S}} \sum_{a \in \mathcal{A}}
f_a Y_{sa}$ in Equation (1). -/
def fixedTruckCost (P : LTLProblem H K S) (w : LTLSchedule H K S) : ℝ :=
  ∑ s ∈ P.carriers, ∑ a ∈ movingArcs P.network, P.fixedCost a * (w.y s a : ℝ)

/-- Total objective value in Equation (1): `variableCost P w + fixedTruckCost P w`. -/
def totalCost (P : LTLProblem H K S) (w : LTLSchedule H K S) : ℝ :=
  variableCost P w + fixedTruckCost P w

lemma variableCost_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    variableCost P w =
      ∑ k ∈ P.commodities, ∑ a ∈ movingArcs P.network, P.varCost k a * (w.x k a : ℝ) := rfl

lemma fixedTruckCost_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    fixedTruckCost P w =
      ∑ s ∈ P.carriers, ∑ a ∈ movingArcs P.network, P.fixedCost a * (w.y s a : ℝ) := rfl

lemma totalCost_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    totalCost P w = variableCost P w + fixedTruckCost P w := rfl

/-- Right-hand side of the commodity flow conservation constraint (Eq. (2)) at timed node `i`. -/
def commodityRhs (P : LTLProblem H K S) (k : K) (i : H × ℕ) : ℤ :=
  if i = (P.origin k, P.releaseTime k) then 1
  else if i = (P.dest k, P.deadline k) then -1
  else 0

lemma commodityRhs_def (P : LTLProblem H K S) (k : K) (i : H × ℕ) :
    commodityRhs P k i =
      if i = (P.origin k, P.releaseTime k) then 1
      else if i = (P.dest k, P.deadline k) then -1
      else 0 := rfl

/-- Equation (2): commodity flow conservation at every timed node $i \in \mathcal{N}$ for every
commodity $k \in \mathcal{K}$. -/
def IsCommodityFlowConserved (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ k ∈ P.commodities, ∀ i ∈ timedNodes P.network,
    (∑ a ∈ movingOutArcs P.network i ∪ holdingOutArcs P.network i, w.x k a) -
      (∑ a ∈ movingInArcs P.network i ∪ holdingInArcs P.network i, w.x k a) =
      commodityRhs P k i

lemma isCommodityFlowConserved_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsCommodityFlowConserved P w =
      (∀ k ∈ P.commodities, ∀ i ∈ timedNodes P.network,
        (∑ a ∈ movingOutArcs P.network i ∪ holdingOutArcs P.network i, w.x k a) -
          (∑ a ∈ movingInArcs P.network i ∪ holdingInArcs P.network i, w.x k a) =
          commodityRhs P k i) := rfl

@[simp, grind =]
lemma isCommodityFlowConserved_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsCommodityFlowConserved P w ↔
      ∀ k ∈ P.commodities, ∀ i ∈ timedNodes P.network,
        (∑ a ∈ movingOutArcs P.network i ∪ holdingOutArcs P.network i, w.x k a) -
          (∑ a ∈ movingInArcs P.network i ∪ holdingInArcs P.network i, w.x k a) =
          commodityRhs P k i := Iff.rfl

/-- Repaired Equation (3): volume-weighted commodity capacity on each moving arc
$a \in \mathcal{A}$, $\sum_{k \in \mathcal{K}} v_k X_{ka} \le
\sum_{s \in \mathcal{S}} v^{\max} Y_{sa}$. -/
def IsArcCapacityFeasible (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ a ∈ movingArcs P.network,
    ∑ k ∈ P.commodities, P.volume k * (w.x k a : ℝ) ≤
      ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ)

lemma isArcCapacityFeasible_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsArcCapacityFeasible P w =
      (∀ a ∈ movingArcs P.network,
        ∑ k ∈ P.commodities, P.volume k * (w.x k a : ℝ) ≤
          ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ)) := rfl

@[simp, grind =]
lemma isArcCapacityFeasible_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsArcCapacityFeasible P w ↔
      ∀ a ∈ movingArcs P.network,
        ∑ k ∈ P.commodities, P.volume k * (w.x k a : ℝ) ≤
          ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ) := Iff.rfl

/-- Literal printed Equation (3) omitting commodity volumes $v_k$:
$\sum_{k \in \mathcal{K}} X_{ka} \le \sum_{s \in \mathcal{S}} v^{\max} Y_{sa}$. -/
def IsArcCapacityFeasibleLiteral (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ a ∈ movingArcs P.network,
    ∑ k ∈ P.commodities, (w.x k a : ℝ) ≤
      ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ)

lemma isArcCapacityFeasibleLiteral_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsArcCapacityFeasibleLiteral P w =
      (∀ a ∈ movingArcs P.network,
        ∑ k ∈ P.commodities, (w.x k a : ℝ) ≤
          ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ)) := rfl

@[simp, grind =]
lemma isArcCapacityFeasibleLiteral_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsArcCapacityFeasibleLiteral P w ↔
      ∀ a ∈ movingArcs P.network,
        ∑ k ∈ P.commodities, (w.x k a : ℝ) ≤
          ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ) := Iff.rfl

/-- Equation (4): initial truck fleet at $t = 0$ equals $m_{sn}^0$ for each carrier
$s \in \mathcal{S}$ and physical hub $n \in \mathcal{N}^P$. -/
def IsInitialFleetMatched (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
    ∑ a ∈ movingOutArcs P.network (n, 0) ∪ holdingOutArcs P.network (n, 0), w.y s a =
      (P.initTrucks s n : ℤ)

lemma isInitialFleetMatched_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsInitialFleetMatched P w =
      (∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        ∑ a ∈ movingOutArcs P.network (n, 0) ∪ holdingOutArcs P.network (n, 0), w.y s a =
          (P.initTrucks s n : ℤ)) := rfl

@[simp, grind =]
lemma isInitialFleetMatched_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsInitialFleetMatched P w ↔
      ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        ∑ a ∈ movingOutArcs P.network (n, 0) ∪ holdingOutArcs P.network (n, 0), w.y s a =
          (P.initTrucks s n : ℤ) := Iff.rfl

/-- Repaired Equation (5): final truck fleet arriving at $(n, T)$ via
$\mathcal{A}^-(n, T) \cup \mathcal{H}^-(n, T)$ is at least $m_{sn}^T$. -/
def IsFinalFleetBounded (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
    (P.minFinalTrucks s n : ℤ) ≤
      ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
        holdingInArcs P.network (n, P.network.horizon), w.y s a

lemma isFinalFleetBounded_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFinalFleetBounded P w =
      (∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        (P.minFinalTrucks s n : ℤ) ≤
          ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
            holdingInArcs P.network (n, P.network.horizon), w.y s a) := rfl

@[simp, grind =]
lemma isFinalFleetBounded_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFinalFleetBounded P w ↔
      ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        (P.minFinalTrucks s n : ℤ) ≤
          ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
            holdingInArcs P.network (n, P.network.horizon), w.y s a := Iff.rfl

/-- Literal printed Equation (5) using $\mathcal{H}^+(n, T)$ in place of $\mathcal{H}^-(n, T)$. -/
def IsFinalFleetBoundedLiteral (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
    (P.minFinalTrucks s n : ℤ) ≤
      ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
        holdingOutArcs P.network (n, P.network.horizon), w.y s a

lemma isFinalFleetBoundedLiteral_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFinalFleetBoundedLiteral P w =
      (∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        (P.minFinalTrucks s n : ℤ) ≤
          ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
            holdingOutArcs P.network (n, P.network.horizon), w.y s a) := rfl

@[simp, grind =]
lemma isFinalFleetBoundedLiteral_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFinalFleetBoundedLiteral P w ↔
      ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs,
        (P.minFinalTrucks s n : ℤ) ≤
          ∑ a ∈ movingInArcs P.network (n, P.network.horizon) ∪
            holdingOutArcs P.network (n, P.network.horizon), w.y s a := Iff.rfl

/-- Equation (6): intermediate truck flow conservation for every carrier $s \in \mathcal{S}$,
physical hub $n \in \mathcal{N}^P$, and $t \in \mathcal{T} \setminus \{0, T\}$. -/
def IsTruckFlowConserved (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs, ∀ t ∈ timeInstances P.network,
    t ≠ 0 → t ≠ P.network.horizon →
      ∑ a ∈ movingOutArcs P.network (n, t) ∪ holdingOutArcs P.network (n, t), w.y s a =
        ∑ a ∈ movingInArcs P.network (n, t) ∪ holdingInArcs P.network (n, t), w.y s a

lemma isTruckFlowConserved_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsTruckFlowConserved P w =
      (∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs, ∀ t ∈ timeInstances P.network,
        t ≠ 0 → t ≠ P.network.horizon →
          ∑ a ∈ movingOutArcs P.network (n, t) ∪ holdingOutArcs P.network (n, t), w.y s a =
            ∑ a ∈ movingInArcs P.network (n, t) ∪ holdingInArcs P.network (n, t), w.y s a) := rfl

@[simp, grind =]
lemma isTruckFlowConserved_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsTruckFlowConserved P w ↔
      ∀ s ∈ P.carriers, ∀ n ∈ P.network.hubs, ∀ t ∈ timeInstances P.network,
        t ≠ 0 → t ≠ P.network.horizon →
          ∑ a ∈ movingOutArcs P.network (n, t) ∪ holdingOutArcs P.network (n, t), w.y s a =
            ∑ a ∈ movingInArcs P.network (n, t) ∪ holdingInArcs P.network (n, t), w.y s a := Iff.rfl

/-- Binary and nonnegative-integer integrality of $X_{ka} \in \{0, 1\}$ and $Y_{sa} \in
\mathbb{Z}_{\ge 0}$ on timed arcs. -/
def IsScheduleIntegrality (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  (∀ k ∈ P.commodities, ∀ a ∈ timedArcs P.network, w.x k a = 0 ∨ w.x k a = 1) ∧
    (∀ s ∈ P.carriers, ∀ a ∈ timedArcs P.network, 0 ≤ w.y s a)

lemma isScheduleIntegrality_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsScheduleIntegrality P w =
      ((∀ k ∈ P.commodities, ∀ a ∈ timedArcs P.network, w.x k a = 0 ∨ w.x k a = 1) ∧
        (∀ s ∈ P.carriers, ∀ a ∈ timedArcs P.network, 0 ≤ w.y s a)) := rfl

@[simp, grind =]
lemma isScheduleIntegrality_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsScheduleIntegrality P w ↔
      (∀ k ∈ P.commodities, ∀ a ∈ timedArcs P.network, w.x k a = 0 ∨ w.x k a = 1) ∧
        (∀ s ∈ P.carriers, ∀ a ∈ timedArcs P.network, 0 ≤ w.y s a) := Iff.rfl

/-- Full feasibility of a schedule `w` for problem `P` under the repaired formulation (2)–(6). -/
def IsFeasibleSchedule (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  IsCommodityFlowConserved P w ∧ IsArcCapacityFeasible P w ∧ IsInitialFleetMatched P w ∧
    IsFinalFleetBounded P w ∧ IsTruckFlowConserved P w ∧ IsScheduleIntegrality P w

lemma isFeasibleSchedule_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFeasibleSchedule P w =
      (IsCommodityFlowConserved P w ∧ IsArcCapacityFeasible P w ∧ IsInitialFleetMatched P w ∧
        IsFinalFleetBounded P w ∧ IsTruckFlowConserved P w ∧ IsScheduleIntegrality P w) := rfl

@[simp, grind =]
lemma isFeasibleSchedule_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFeasibleSchedule P w ↔
      IsCommodityFlowConserved P w ∧ IsArcCapacityFeasible P w ∧ IsInitialFleetMatched P w ∧
        IsFinalFleetBounded P w ∧ IsTruckFlowConserved P w ∧ IsScheduleIntegrality P w := Iff.rfl

namespace IsFeasibleSchedule
variable {P : LTLProblem H K S} {w : LTLSchedule H K S}

/-- Commodity flow conservation extracted from a feasible schedule. -/
theorem commodityFlowConserved (hw : IsFeasibleSchedule P w) :
    IsCommodityFlowConserved P w := hw.1
/-- Moving-arc volume capacity feasibility extracted from a feasible schedule. -/
theorem arcCapacityFeasible (hw : IsFeasibleSchedule P w) :
    IsArcCapacityFeasible P w := hw.2.1
/-- Initial fleet balance extracted from a feasible schedule. -/
theorem initialFleetMatched (hw : IsFeasibleSchedule P w) :
    IsInitialFleetMatched P w := hw.2.2.1
/-- Final fleet lower bound extracted from a feasible schedule. -/
theorem finalFleetBounded (hw : IsFeasibleSchedule P w) :
    IsFinalFleetBounded P w := hw.2.2.2.1
/-- Intermediate truck conservation extracted from a feasible schedule. -/
theorem truckFlowConserved (hw : IsFeasibleSchedule P w) :
    IsTruckFlowConserved P w := hw.2.2.2.2.1
/-- Integrality bounds (`X_{ka} ∈ {0, 1}`, `Y_{sa} ≥ 0`) extracted from a feasible schedule. -/
theorem integrality (hw : IsFeasibleSchedule P w) :
    IsScheduleIntegrality P w := hw.2.2.2.2.2

end IsFeasibleSchedule

/-- Feasibility under the literal printed Equations (3) and (5). -/
def IsFeasibleScheduleLiteral (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  IsCommodityFlowConserved P w ∧ IsArcCapacityFeasibleLiteral P w ∧ IsInitialFleetMatched P w ∧
    IsFinalFleetBoundedLiteral P w ∧ IsTruckFlowConserved P w ∧ IsScheduleIntegrality P w

lemma isFeasibleScheduleLiteral_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFeasibleScheduleLiteral P w =
      (IsCommodityFlowConserved P w ∧ IsArcCapacityFeasibleLiteral P w ∧
        IsInitialFleetMatched P w ∧ IsFinalFleetBoundedLiteral P w ∧
        IsTruckFlowConserved P w ∧ IsScheduleIntegrality P w) := rfl

@[simp, grind =]
lemma isFeasibleScheduleLiteral_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsFeasibleScheduleLiteral P w ↔
      IsCommodityFlowConserved P w ∧ IsArcCapacityFeasibleLiteral P w ∧
        IsInitialFleetMatched P w ∧ IsFinalFleetBoundedLiteral P w ∧
        IsTruckFlowConserved P w ∧ IsScheduleIntegrality P w := Iff.rfl

/-- Optimality of a feasible schedule `w` minimizing Equation (1) over all feasible schedules. -/
def IsOptimalSchedule (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  IsFeasibleSchedule P w ∧ ∀ w', IsFeasibleSchedule P w' → totalCost P w ≤ totalCost P w'

lemma isOptimalSchedule_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsOptimalSchedule P w =
      (IsFeasibleSchedule P w ∧
        ∀ w', IsFeasibleSchedule P w' → totalCost P w ≤ totalCost P w') := rfl

@[simp, grind =]
lemma isOptimalSchedule_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsOptimalSchedule P w ↔
      IsFeasibleSchedule P w ∧
        ∀ w', IsFeasibleSchedule P w' → totalCost P w ≤ totalCost P w' := Iff.rfl

end ObjectiveAndConstraints

end HyperconnectedLTL
