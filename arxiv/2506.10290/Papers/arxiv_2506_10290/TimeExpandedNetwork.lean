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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import TauCeti.Combinatorics.Network.Excess

/-!
# Time-Expanded Hyperconnected Hub Network and Arc-Flow Bridge (Section 3, Figure 1)

Formalizes the physical hub network $\mathcal{G}^P = (\mathcal{N}^P, \mathcal{A}^P)$, discrete
planning horizon $\mathcal{T} = \{0, 1, \dots, T\}$, and time-expanded network
$\mathcal{G} = (\mathcal{N}, \mathcal{A} \cup \mathcal{H})$ from Section 3 and Figure 1 of
Tiankuo Zhang, Jingze Li, and Benoit Montreuil, *Dynamic Less-Than-Truckload Transportation Planning
in Hyperconnected Hub Networks with Multi-Carrier Operations*
(`paper__1_.tex`, lines 49–58).

## Main declarations

- **Physical and time-expanded networks**: `HyperconnectedLTL.PhysicalNetwork`,
  `HyperconnectedLTL.IsWellFormedPhysicalNetwork`, `HyperconnectedLTL.timeInstances`,
  `HyperconnectedLTL.timedNodes`, `HyperconnectedLTL.movingArcs`, `HyperconnectedLTL.holdingArcs`,
  `HyperconnectedLTL.timedArcs`, `HyperconnectedLTL.movingOutArcs`,
  `HyperconnectedLTL.movingInArcs`, `HyperconnectedLTL.holdingOutArcs`,
  `HyperconnectedLTL.holdingInArcs`, `HyperconnectedLTL.timedOutArcs`,
  `HyperconnectedLTL.timedInArcs`.
- **Structural cardinalities and boundary identities**: `HyperconnectedLTL.card_timedNodes`,
  `HyperconnectedLTL.card_holdingArcs`, `HyperconnectedLTL.disjoint_movingArcs_holdingArcs`,
  `HyperconnectedLTL.card_timedArcs`, `HyperconnectedLTL.holdingOutArcs_horizon_eq_empty`,
  `HyperconnectedLTL.holdingInArcs_zero_eq_empty`, `HyperconnectedLTL.movingInArcs_zero_eq_empty`,
  `HyperconnectedLTL.movingOutArcs_horizon_eq_empty`.
- **Directed acyclicity (`PaperLib.Combinatorics.Digraph.Acyclic`)**:
  `HyperconnectedLTL.timeExpandedDigraph`, `HyperconnectedLTL.isAcyclic_timeExpandedDigraph`,
  `HyperconnectedLTL.not_exists_isCycle_timeExpandedDigraph`,
  `HyperconnectedLTL.isPath_arrowWalk_timeExpandedDigraph`,
  `HyperconnectedLTL.exists_linearOrder_timeExpandedDigraph`.
- **Directed arc-flow calculus (`TauCeti.Combinatorics.Network.Excess`)**:
  `HyperconnectedLTL.TimedArcHom`, `HyperconnectedLTL.timedFlowAssignment`,
  `HyperconnectedLTL.timedOutflow`, `HyperconnectedLTL.timedInflow`,
  `HyperconnectedLTL.timedDivergence`, `HyperconnectedLTL.arrowSum_timedFlowAssignment_eq`,
  `HyperconnectedLTL.timedDivergence_eq_neg_excessAt`,
  `HyperconnectedLTL.sum_timedDivergence_eq_zero`,
  `HyperconnectedLTL.sum_timedDivergence_subset_eq`,
  `HyperconnectedLTL.timedOutflow_timedArcs_eq_sum_union`,
  `HyperconnectedLTL.timedInflow_timedArcs_eq_sum_union`.
- **Figure 1 and non-vacuity witnesses**: `HyperconnectedLTL.fig1Network`,
  `HyperconnectedLTL.isWellFormedPhysicalNetwork_fig1Network`,
  `HyperconnectedLTL.card_timedNodes_fig1Network`,
  `HyperconnectedLTL.card_holdingArcs_fig1Network`,
  `HyperconnectedLTL.card_movingArcs_fig1Network`,
  `HyperconnectedLTL.card_timedArcs_fig1Network`,
  `HyperconnectedLTL.isAcyclic_timeExpandedDigraph_fig1Network`,
  `HyperconnectedLTL.exists_isWellFormedPhysicalNetwork_fin3`,
  `HyperconnectedLTL.exists_not_isWellFormedPhysicalNetwork_fin2`.

## Source correspondence

- `paper__1_.tex`, Section 3 (`lines 50–58`) and Figure 1.

## Formalization Notes

None in the time-expanded network definition itself; `holdingOutArcs_horizon_eq_empty` records the
structural boundary fact $\mathcal{H}^+(n, T) = \emptyset$ underlying the Constraint (5) boundary
discrepancy in `Papers/arxiv_2506_10290/MultiCarrierModel.lean`.
-/

@[expose] public section

namespace HyperconnectedLTL

open Finset Relation

/-! ### Physical hub network and well-formedness -/

section PhysicalNetwork

/-- Physical hub network $\mathcal{G}^P = (\mathcal{N}^P, \mathcal{A}^P)$ with arc transit times
$\tau$ and discrete planning horizon $T$. -/
@[ext]
structure PhysicalNetwork (H : Type*) where
  /-- Set of physical hub nodes $\mathcal{N}^P$. -/
  hubs : Finset H
  /-- Set of directed physical arcs $\mathcal{A}^P$ connecting hub pairs. -/
  arcs : Finset (H × H)
  /-- Transit time $\tau(e)$ (in discrete planning periods) for physical arc `e`. -/
  transitTime : H × H → ℕ
  /-- Terminal time index $T$ of the planning horizon $\mathcal{T} = \{0, 1, \dots, T\}$. -/
  horizon : ℕ

/-- Well-formedness of a physical hub network: all physical arcs have endpoints in `G.hubs`,
are irreflexive (connect distinct hubs), and carry strictly positive transit times `1 ≤ τ(e)`. -/
def IsWellFormedPhysicalNetwork {H : Type*} (G : PhysicalNetwork H) : Prop :=
  ∀ e ∈ G.arcs, e.1 ∈ G.hubs ∧ e.2 ∈ G.hubs ∧ e.1 ≠ e.2 ∧ 1 ≤ G.transitTime e

lemma isWellFormedPhysicalNetwork_def {H : Type*} (G : PhysicalNetwork H) :
    IsWellFormedPhysicalNetwork G =
      (∀ e ∈ G.arcs, e.1 ∈ G.hubs ∧ e.2 ∈ G.hubs ∧ e.1 ≠ e.2 ∧ 1 ≤ G.transitTime e) := rfl

@[simp, grind =]
lemma isWellFormedPhysicalNetwork_iff {H : Type*} (G : PhysicalNetwork H) :
    IsWellFormedPhysicalNetwork G ↔
      ∀ e ∈ G.arcs, e.1 ∈ G.hubs ∧ e.2 ∈ G.hubs ∧ e.1 ≠ e.2 ∧ 1 ≤ G.transitTime e := Iff.rfl

namespace IsWellFormedPhysicalNetwork
variable {H : Type*} {G : PhysicalNetwork H}

/-- Left endpoint of any physical arc belongs to `G.hubs`. -/
theorem fst_mem_hubs (hG : IsWellFormedPhysicalNetwork G) {e : H × H} (he : e ∈ G.arcs) :
    e.1 ∈ G.hubs := (hG e he).1
/-- Right endpoint of any physical arc belongs to `G.hubs`. -/
theorem snd_mem_hubs (hG : IsWellFormedPhysicalNetwork G) {e : H × H} (he : e ∈ G.arcs) :
    e.2 ∈ G.hubs := (hG e he).2.1
/-- Every physical arc connects distinct hubs. -/
theorem fst_ne_snd (hG : IsWellFormedPhysicalNetwork G) {e : H × H} (he : e ∈ G.arcs) :
    e.1 ≠ e.2 := (hG e he).2.2.1
/-- Every physical arc has strictly positive transit time. -/
theorem one_le_transitTime (hG : IsWellFormedPhysicalNetwork G) {e : H × H} (he : e ∈ G.arcs) :
    1 ≤ G.transitTime e := (hG e he).2.2.2

end IsWellFormedPhysicalNetwork

end PhysicalNetwork

/-! ### Time horizon, timed nodes, moving arcs, and holding arcs -/

section TimeExpanded

variable {H : Type*}

/-- Discrete planning instances $\mathcal{T} = \{0, 1, \dots, T\}$. -/
def timeInstances (G : PhysicalNetwork H) : Finset ℕ := Finset.range (G.horizon + 1)

lemma timeInstances_def (G : PhysicalNetwork H) :
    timeInstances G = Finset.range (G.horizon + 1) := rfl

@[simp, grind =]
lemma mem_timeInstances_iff (G : PhysicalNetwork H) (t : ℕ) :
    t ∈ timeInstances G ↔ t ≤ G.horizon := by
  simp [timeInstances_def]

@[simp]
lemma card_timeInstances (G : PhysicalNetwork H) : (timeInstances G).card = G.horizon + 1 := by
  simp [timeInstances_def]

lemma zero_mem_timeInstances (G : PhysicalNetwork H) : 0 ∈ timeInstances G := by
  simp

lemma horizon_mem_timeInstances (G : PhysicalNetwork H) : G.horizon ∈ timeInstances G := by
  simp

/-- Timed node set $\mathcal{N} = \mathcal{N}^P \times \mathcal{T}$. -/
def timedNodes (G : PhysicalNetwork H) : Finset (H × ℕ) := G.hubs ×ˢ timeInstances G

lemma timedNodes_def (G : PhysicalNetwork H) :
    timedNodes G = G.hubs ×ˢ timeInstances G := rfl

@[simp, grind =]
lemma mem_timedNodes_iff (G : PhysicalNetwork H) (i : H × ℕ) :
    i ∈ timedNodes G ↔ i.1 ∈ G.hubs ∧ i.2 ≤ G.horizon := by
  simp [timedNodes_def]

/-- Total number of timed nodes is $|\mathcal{N}^P| \cdot (T + 1)$. -/
theorem card_timedNodes (G : PhysicalNetwork H) :
    (timedNodes G).card = G.hubs.card * (G.horizon + 1) := by
  simp [timedNodes_def]

section Decidable
variable [DecidableEq H]

/-- Timed moving arcs $\mathcal{A} = \{((n_1, t), (n_2, t + \tau(n_1, n_2))) \mid
(n_1, n_2) \in \mathcal{A}^P,\, (n_1, t), (n_2, t + \tau(n_1, n_2)) \in \mathcal{N}\}$. -/
def movingArcs (G : PhysicalNetwork H) : Finset ((H × ℕ) × (H × ℕ)) :=
  (timedNodes G ×ˢ timedNodes G).filter fun a ↦
    (a.1.1, a.2.1) ∈ G.arcs ∧ a.2.2 = a.1.2 + G.transitTime (a.1.1, a.2.1)

lemma movingArcs_def (G : PhysicalNetwork H) :
    movingArcs G = (timedNodes G ×ˢ timedNodes G).filter fun a ↦
      (a.1.1, a.2.1) ∈ G.arcs ∧ a.2.2 = a.1.2 + G.transitTime (a.1.1, a.2.1) := rfl

@[simp, grind =]
lemma mem_movingArcs_iff (G : PhysicalNetwork H) (a : (H × ℕ) × (H × ℕ)) :
    a ∈ movingArcs G ↔ a.1 ∈ timedNodes G ∧ a.2 ∈ timedNodes G ∧
      (a.1.1, a.2.1) ∈ G.arcs ∧ a.2.2 = a.1.2 + G.transitTime (a.1.1, a.2.1) := by
  simp only [movingArcs_def, Finset.mem_filter, Finset.mem_product]
  tauto

/-- Every moving arc has both endpoints in `timedNodes G`. -/
theorem endpoints_mem_timedNodes_of_mem_movingArcs {G : PhysicalNetwork H}
    {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ movingArcs G) :
    a.1 ∈ timedNodes G ∧ a.2 ∈ timedNodes G :=
  ⟨((mem_movingArcs_iff G a).mp ha).1, ((mem_movingArcs_iff G a).mp ha).2.1⟩

/-- Timed holding arcs $\mathcal{H} = \{((n, t), (n, t + 1)) \mid (n, t), (n, t + 1) \in
\mathcal{N}\}$. -/
def holdingArcs (G : PhysicalNetwork H) : Finset ((H × ℕ) × (H × ℕ)) :=
  (timedNodes G ×ˢ timedNodes G).filter fun a ↦ a.1.1 = a.2.1 ∧ a.2.2 = a.1.2 + 1

lemma holdingArcs_def (G : PhysicalNetwork H) :
    holdingArcs G = (timedNodes G ×ˢ timedNodes G).filter fun a ↦
      a.1.1 = a.2.1 ∧ a.2.2 = a.1.2 + 1 := rfl

@[simp, grind =]
lemma mem_holdingArcs_iff (G : PhysicalNetwork H) (a : (H × ℕ) × (H × ℕ)) :
    a ∈ holdingArcs G ↔ a.1 ∈ timedNodes G ∧ a.2 ∈ timedNodes G ∧
      a.1.1 = a.2.1 ∧ a.2.2 = a.1.2 + 1 := by
  simp only [holdingArcs_def, Finset.mem_filter, Finset.mem_product]
  tauto

/-- Every holding arc has both endpoints in `timedNodes G`. -/
theorem endpoints_mem_timedNodes_of_mem_holdingArcs {G : PhysicalNetwork H}
    {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ holdingArcs G) :
    a.1 ∈ timedNodes G ∧ a.2 ∈ timedNodes G :=
  ⟨((mem_holdingArcs_iff G a).mp ha).1, ((mem_holdingArcs_iff G a).mp ha).2.1⟩

/-- Exact cardinality of holding arcs: $|\mathcal{H}| = |\mathcal{N}^P| \cdot T$. -/
theorem card_holdingArcs (G : PhysicalNetwork H) :
    (holdingArcs G).card = G.hubs.card * G.horizon := by
  have heq : holdingArcs G =
      (G.hubs ×ˢ Finset.range G.horizon).map
        ⟨fun p : H × ℕ ↦ ((p.1, p.2), (p.1, p.2 + 1)), fun p q h ↦ by
          have h1 := congrArg (fun x : (H × ℕ) × (H × ℕ) ↦ x.1) h
          exact Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)⟩ := by
    ext ⟨⟨n₁, t₁⟩, ⟨n₂, t₂⟩⟩
    simp only [mem_holdingArcs_iff, mem_timedNodes_iff, Finset.mem_map, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn₁, ht₁⟩, ⟨_, ht₂⟩, rfl, rfl⟩
      exact ⟨(n₁, t₁), ⟨hn₁, by omega⟩, rfl⟩
    · rintro ⟨⟨n, t⟩, ⟨hn, ht⟩, h⟩
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨⟨hn, by omega⟩, ⟨hn, by omega⟩, rfl, rfl⟩
  rw [heq, Finset.card_map, Finset.card_product, Finset.card_range]

/-- Combined timed arc set $\mathcal{A} \cup \mathcal{H}$. -/
def timedArcs (G : PhysicalNetwork H) : Finset ((H × ℕ) × (H × ℕ)) :=
  movingArcs G ∪ holdingArcs G

lemma timedArcs_def (G : PhysicalNetwork H) :
    timedArcs G = movingArcs G ∪ holdingArcs G := rfl

@[simp, grind =]
lemma mem_timedArcs_iff (G : PhysicalNetwork H) (a : (H × ℕ) × (H × ℕ)) :
    a ∈ timedArcs G ↔ a ∈ movingArcs G ∨ a ∈ holdingArcs G := Finset.mem_union

/-- Every arc in `timedArcs G` has both endpoints in `timedNodes G`. -/
theorem endpoints_mem_timedNodes_of_mem_timedArcs {G : PhysicalNetwork H}
    {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ timedArcs G) :
    a.1 ∈ timedNodes G ∧ a.2 ∈ timedNodes G :=
  (mem_timedArcs_iff G a).mp ha |>.elim
    endpoints_mem_timedNodes_of_mem_movingArcs
    endpoints_mem_timedNodes_of_mem_holdingArcs

/-- Moving arcs and holding arcs are disjoint whenever every physical arc connects distinct hubs.
-/
theorem disjoint_movingArcs_holdingArcs (G : PhysicalNetwork H)
    (hirr : ∀ e ∈ G.arcs, e.1 ≠ e.2) :
    Disjoint (movingArcs G) (holdingArcs G) :=
  Finset.disjoint_left.mpr fun _ hm hh ↦
    hirr _ (mem_movingArcs_iff G _ |>.mp hm).2.2.1 (mem_holdingArcs_iff G _ |>.mp hh).2.2.1

/-- Under physical irreflexivity, the total timed arc count is $|\mathcal{A}| + |\mathcal{H}|$. -/
theorem card_timedArcs (G : PhysicalNetwork H) (hirr : ∀ e ∈ G.arcs, e.1 ≠ e.2) :
    (timedArcs G).card = (movingArcs G).card + (holdingArcs G).card :=
  Finset.card_union_of_disjoint (disjoint_movingArcs_holdingArcs G hirr)

/-- Every moving arc in a well-formed physical network strictly increases the time index. -/
theorem fst_time_lt_snd_time_of_mem_movingArcs {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ movingArcs G) :
    a.1.2 < a.2.2 := by
  obtain ⟨_, _, harc, heq⟩ := (mem_movingArcs_iff G a).mp ha
  have h1 := hpos _ harc
  omega

/-- Every holding arc strictly increases the time index by `1`. -/
theorem fst_time_lt_snd_time_of_mem_holdingArcs {G : PhysicalNetwork H}
    {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ holdingArcs G) : a.1.2 < a.2.2 := by
  obtain ⟨_, _, _, heq⟩ := (mem_holdingArcs_iff G a).mp ha
  omega

/-- Every timed arc in $\mathcal{A} \cup \mathcal{H}$ strictly increases time when all physical
transit times are at least `1`. -/
theorem fst_time_lt_snd_time_of_mem_timedArcs {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) {a : (H × ℕ) × (H × ℕ)} (ha : a ∈ timedArcs G) :
    a.1.2 < a.2.2 :=
  (mem_timedArcs_iff G a).mp ha |>.elim
    (fst_time_lt_snd_time_of_mem_movingArcs hpos)
    fst_time_lt_snd_time_of_mem_holdingArcs

/-! #### Incoming and outgoing arc neighborhoods $\mathcal{A}^\pm(i)$ and $\mathcal{H}^\pm(i)$ -/

/-- Moving arcs leaving timed node `i`: $\mathcal{A}^+(i)$. -/
def movingOutArcs (G : PhysicalNetwork H) (i : H × ℕ) : Finset ((H × ℕ) × (H × ℕ)) :=
  (movingArcs G).filter (·.1 = i)
/-- Moving arcs entering timed node `i`: $\mathcal{A}^-(i)$. -/
def movingInArcs (G : PhysicalNetwork H) (i : H × ℕ) : Finset ((H × ℕ) × (H × ℕ)) :=
  (movingArcs G).filter (·.2 = i)
/-- Holding arcs leaving timed node `i`: $\mathcal{H}^+(i)$. -/
def holdingOutArcs (G : PhysicalNetwork H) (i : H × ℕ) : Finset ((H × ℕ) × (H × ℕ)) :=
  (holdingArcs G).filter (·.1 = i)
/-- Holding arcs entering timed node `i`: $\mathcal{H}^-(i)$. -/
def holdingInArcs (G : PhysicalNetwork H) (i : H × ℕ) : Finset ((H × ℕ) × (H × ℕ)) :=
  (holdingArcs G).filter (·.2 = i)
/-- All timed arcs leaving timed node `i`: $(\mathcal{A} \cup \mathcal{H})^+(i)$. -/
def timedOutArcs (G : PhysicalNetwork H) (i : H × ℕ) : Finset ((H × ℕ) × (H × ℕ)) :=
  (timedArcs G).filter (·.1 = i)
/-- All timed arcs entering timed node `i`: $(\mathcal{A} \cup \mathcal{H})^-(i)$. -/
def timedInArcs (G : PhysicalNetwork H) (i : H × ℕ) : Finset ((H × ℕ) × (H × ℕ)) :=
  (timedArcs G).filter (·.2 = i)

lemma movingOutArcs_def (G : PhysicalNetwork H) (i : H × ℕ) :
    movingOutArcs G i = (movingArcs G).filter (·.1 = i) := rfl
lemma movingInArcs_def (G : PhysicalNetwork H) (i : H × ℕ) :
    movingInArcs G i = (movingArcs G).filter (·.2 = i) := rfl
lemma holdingOutArcs_def (G : PhysicalNetwork H) (i : H × ℕ) :
    holdingOutArcs G i = (holdingArcs G).filter (·.1 = i) := rfl
lemma holdingInArcs_def (G : PhysicalNetwork H) (i : H × ℕ) :
    holdingInArcs G i = (holdingArcs G).filter (·.2 = i) := rfl
lemma timedOutArcs_def (G : PhysicalNetwork H) (i : H × ℕ) :
    timedOutArcs G i = (timedArcs G).filter (·.1 = i) := rfl
lemma timedInArcs_def (G : PhysicalNetwork H) (i : H × ℕ) :
    timedInArcs G i = (timedArcs G).filter (·.2 = i) := rfl

@[simp, grind =] lemma mem_movingOutArcs_iff (G : PhysicalNetwork H) (i : H × ℕ)
    (a : (H × ℕ) × (H × ℕ)) :
    a ∈ movingOutArcs G i ↔ a ∈ movingArcs G ∧ a.1 = i := Finset.mem_filter
@[simp, grind =] lemma mem_movingInArcs_iff (G : PhysicalNetwork H) (i : H × ℕ)
    (a : (H × ℕ) × (H × ℕ)) :
    a ∈ movingInArcs G i ↔ a ∈ movingArcs G ∧ a.2 = i := Finset.mem_filter
@[simp, grind =] lemma mem_holdingOutArcs_iff (G : PhysicalNetwork H) (i : H × ℕ)
    (a : (H × ℕ) × (H × ℕ)) :
    a ∈ holdingOutArcs G i ↔ a ∈ holdingArcs G ∧ a.1 = i := Finset.mem_filter
@[simp, grind =] lemma mem_holdingInArcs_iff (G : PhysicalNetwork H) (i : H × ℕ)
    (a : (H × ℕ) × (H × ℕ)) :
    a ∈ holdingInArcs G i ↔ a ∈ holdingArcs G ∧ a.2 = i := Finset.mem_filter
@[simp, grind =] lemma mem_timedOutArcs_iff (G : PhysicalNetwork H) (i : H × ℕ)
    (a : (H × ℕ) × (H × ℕ)) :
    a ∈ timedOutArcs G i ↔ a ∈ timedArcs G ∧ a.1 = i := Finset.mem_filter
@[simp, grind =] lemma mem_timedInArcs_iff (G : PhysicalNetwork H) (i : H × ℕ)
    (a : (H × ℕ) × (H × ℕ)) :
    a ∈ timedInArcs G i ↔ a ∈ timedArcs G ∧ a.2 = i := Finset.mem_filter

/-- Outgoing timed arcs at `i` decompose as moving outgoing arcs union holding outgoing arcs. -/
theorem timedOutArcs_eq_union (G : PhysicalNetwork H) (i : H × ℕ) :
    timedOutArcs G i = movingOutArcs G i ∪ holdingOutArcs G i := by
  ext a; simp only [mem_timedOutArcs_iff, mem_timedArcs_iff, Finset.mem_union,
    mem_movingOutArcs_iff, mem_holdingOutArcs_iff]; tauto

/-- Incoming timed arcs at `i` decompose as moving incoming arcs union holding incoming arcs. -/
theorem timedInArcs_eq_union (G : PhysicalNetwork H) (i : H × ℕ) :
    timedInArcs G i = movingInArcs G i ∪ holdingInArcs G i := by
  ext a; simp only [mem_timedInArcs_iff, mem_timedArcs_iff, Finset.mem_union,
    mem_movingInArcs_iff, mem_holdingInArcs_iff]; tauto

/-- Moving and holding outgoing arcs at `i` are disjoint under physical irreflexivity. -/
theorem disjoint_movingOutArcs_holdingOutArcs (G : PhysicalNetwork H)
    (hirr : ∀ e ∈ G.arcs, e.1 ≠ e.2) (i : H × ℕ) :
    Disjoint (movingOutArcs G i) (holdingOutArcs G i) :=
  (disjoint_movingArcs_holdingArcs G hirr).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Moving and holding incoming arcs at `i` are disjoint under physical irreflexivity. -/
theorem disjoint_movingInArcs_holdingInArcs (G : PhysicalNetwork H)
    (hirr : ∀ e ∈ G.arcs, e.1 ≠ e.2) (i : H × ℕ) :
    Disjoint (movingInArcs G i) (holdingInArcs G i) :=
  (disjoint_movingArcs_holdingArcs G hirr).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- **Terminal holding outflow vanishes**: at the final planning instant $T$, $\mathcal{H}^+(n, T)$
is always empty because $T + 1 \notin \mathcal{T}$. -/
@[simp]
theorem holdingOutArcs_horizon_eq_empty (G : PhysicalNetwork H) (n : H) :
    holdingOutArcs G (n, G.horizon) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rcases (mem_holdingOutArcs_iff G (n, G.horizon) a).mp ha with ⟨hh, hfst⟩
  rcases (mem_holdingArcs_iff G a).mp hh with ⟨_, h2, _, ht⟩
  rw [mem_timedNodes_iff] at h2
  rw [hfst] at ht
  dsimp only at ht h2
  omega

/-- **Initial holding inflow vanishes**: at $t = 0$, $\mathcal{H}^-(n, 0)$ is empty. -/
@[simp]
theorem holdingInArcs_zero_eq_empty (G : PhysicalNetwork H) (n : H) :
    holdingInArcs G (n, 0) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rcases (mem_holdingInArcs_iff G (n, 0) a).mp ha with ⟨hh, hsnd⟩
  rcases (mem_holdingArcs_iff G a).mp hh with ⟨_, _, _, ht⟩
  rw [hsnd] at ht
  dsimp only at ht
  omega

/-- Explicit singleton formula for $\mathcal{H}^+(n, t)$ when $n \in \mathcal{N}^P$ and
$t < T$. -/
theorem holdingOutArcs_of_lt (G : PhysicalNetwork H) {n : H} (hn : n ∈ G.hubs)
    {t : ℕ} (ht : t < G.horizon) :
    holdingOutArcs G (n, t) = {((n, t), (n, t + 1))} := by
  ext ⟨⟨u₁, s₁⟩, ⟨u₂, s₂⟩⟩
  simp only [mem_holdingOutArcs_iff, mem_holdingArcs_iff, mem_timedNodes_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, _, rfl, hs₂⟩, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rw [hs₂]
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨⟨⟨hn, by omega⟩, ⟨hn, by omega⟩, rfl, rfl⟩, rfl⟩

/-- Explicit singleton formula for $\mathcal{H}^-(n, t)$ when $n \in \mathcal{N}^P$ and
$0 < t \le T$. -/
theorem holdingInArcs_of_pos (G : PhysicalNetwork H) {n : H} (hn : n ∈ G.hubs)
    {t : ℕ} (ht0 : 0 < t) (htT : t ≤ G.horizon) :
    holdingInArcs G (n, t) = {((n, t - 1), (n, t))} := by
  ext ⟨⟨u₁, s₁⟩, ⟨u₂, s₂⟩⟩
  simp only [mem_holdingInArcs_iff, mem_holdingArcs_iff, mem_timedNodes_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, _, hu, hs₂⟩, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hsub : s₁ = s₂ - 1 := by omega
    subst hu hsub
    rfl
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    refine ⟨⟨⟨hn, by omega⟩, ⟨hn, htT⟩, rfl, ?_⟩, rfl⟩
    omega

/-- Under positive transit times (`1 ≤ τ(e)`), no moving arc enters `(n, 0)`. -/
theorem movingInArcs_zero_eq_empty {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) (n : H) :
    movingInArcs G (n, 0) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rcases (mem_movingInArcs_iff G (n, 0) a).mp ha with ⟨hm, hsnd⟩
  have hlt := fst_time_lt_snd_time_of_mem_movingArcs hpos hm
  rw [hsnd] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Under positive transit times (`1 ≤ τ(e)`), no moving arc leaves `(n, T)`. -/
theorem movingOutArcs_horizon_eq_empty {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) (n : H) :
    movingOutArcs G (n, G.horizon) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rcases (mem_movingOutArcs_iff G (n, G.horizon) a).mp ha with ⟨hm, hfst⟩
  have hlt := fst_time_lt_snd_time_of_mem_movingArcs hpos hm
  have h2 := (mem_timedNodes_iff G a.2).mp ((mem_movingArcs_iff G a).mp hm).2.1 |>.2
  rw [hfst] at hlt
  dsimp only at hlt
  omega

/-- Combined initial inflow vanishes at `(n, 0)` when transit times are positive. -/
theorem timedInArcs_zero_eq_empty {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) (n : H) :
    timedInArcs G (n, 0) = ∅ := by
  rw [timedInArcs_eq_union, movingInArcs_zero_eq_empty hpos n, holdingInArcs_zero_eq_empty,
    Finset.empty_union]

/-- Combined terminal outflow vanishes at `(n, T)` when transit times are positive. -/
theorem timedOutArcs_horizon_eq_empty {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) (n : H) :
    timedOutArcs G (n, G.horizon) = ∅ := by
  rw [timedOutArcs_eq_union, movingOutArcs_horizon_eq_empty hpos n,
    holdingOutArcs_horizon_eq_empty, Finset.empty_union]

end Decidable

end TimeExpanded

/-! ### Directed acyclicity via `PaperLib.Combinatorics.Digraph.Acyclic` -/

section Acyclicity

variable {H : Type*} [DecidableEq H]

/-- Canonical `Digraph (H × ℕ)` of the time-expanded network $\mathcal{G} = (\mathcal{N},
\mathcal{A} \cup \mathcal{H})$. -/
def timeExpandedDigraph (G : PhysicalNetwork H) : Digraph (H × ℕ) where
  Adj u v := (u, v) ∈ timedArcs G

lemma timeExpandedDigraph_def (G : PhysicalNetwork H) :
    timeExpandedDigraph G = ⟨fun u v ↦ (u, v) ∈ timedArcs G⟩ := rfl

@[simp, grind =]
lemma timeExpandedDigraph_adj (G : PhysicalNetwork H) (u v : H × ℕ) :
    (timeExpandedDigraph G).Adj u v ↔ (u, v) ∈ timedArcs G := Iff.rfl

private theorem time_lt_of_transGen_timeExpandedDigraph {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) {u v : H × ℕ}
    (huv : TransGen (timeExpandedDigraph G).Adj u v) : u.2 < v.2 := by
  induction huv with
  | single hadj => exact fst_time_lt_snd_time_of_mem_timedArcs hpos hadj
  | tail _ hadj ih => exact ih.trans (fst_time_lt_snd_time_of_mem_timedArcs hpos hadj)

/-- **Acyclicity of the time-expanded network**: whenever all physical arcs have positive transit
times `1 ≤ τ(e)`, `timeExpandedDigraph G` is acyclic (`Digraph.IsAcyclic`). -/
theorem isAcyclic_timeExpandedDigraph {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) :
    (timeExpandedDigraph G).IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun v hv ↦
    Nat.lt_irrefl v.2 (time_lt_of_transGen_timeExpandedDigraph hpos hv)

/-- Under positive physical transit times, `timeExpandedDigraph G` contains no directed cycle. -/
theorem not_exists_isCycle_timeExpandedDigraph {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) :
    ¬ ∃ (v : H × ℕ) (c : TauCeti.ArrowWalk (timeExpandedDigraph G).AdjHom v v), c.IsCycle :=
  Digraph.isAcyclic_iff_not_exists_isCycle.mp (isAcyclic_timeExpandedDigraph hpos)

/-- Every directed walk in `timeExpandedDigraph G` is a simple directed path. -/
theorem isPath_arrowWalk_timeExpandedDigraph {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) {u v : H × ℕ}
    (p : TauCeti.ArrowWalk (timeExpandedDigraph G).AdjHom u v) : p.IsPath :=
  (isAcyclic_timeExpandedDigraph hpos).isPath_arrowWalk p

/-- `timeExpandedDigraph G` admits a topological `LinearOrder` strictly respecting all timed arcs.
-/
theorem exists_linearOrder_timeExpandedDigraph {G : PhysicalNetwork H}
    (hpos : ∀ e ∈ G.arcs, 1 ≤ G.transitTime e) :
    ∃ l : LinearOrder (H × ℕ),
      ∀ ⦃u v : H × ℕ⦄, (timeExpandedDigraph G).Adj u v → @LT.lt (H × ℕ) l.toLT u v :=
  Digraph.isAcyclic_iff_exists_linearOrder.mp (isAcyclic_timeExpandedDigraph hpos)

end Acyclicity

/-! ### Canonical `TauCeti.Combinatorics.Network.Excess` arc-flow bridge -/

section ArcFlowBridge

/-- Explicit arrow family on `↥V` induced by a finite timed arc set `A` on `H × ℕ`. -/
def TimedArcHom {H : Type*} (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ))
    (u v : ↥V) : Type :=
  PLift ((u.1, v.1) ∈ A)

/-- Finite enumeration of `TimedArcHom A V u v`. -/
instance instFintypeTimedArcHom {H : Type*} [DecidableEq H]
    (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ)) (u v : ↥V) :
    Fintype (TimedArcHom A V u v) where
  elems := if h : (u.1, v.1) ∈ A then {PLift.up h} else ∅
  complete := fun ⟨h⟩ ↦ by split_ifs; exact Finset.mem_singleton_self _

/-- Interprets a timed-arc function `f : (H × ℕ) × (H × ℕ) → R` as a `TauCeti.Assignment` on
`TimedArcHom A V`. -/
def timedFlowAssignment {H R : Type*} (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ))
    (f : (H × ℕ) × (H × ℕ) → R) : TauCeti.Assignment (TimedArcHom A V) R :=
  fun u v _ ↦ f (u.1, v.1)

lemma timedFlowAssignment_def {H R : Type*} (A : Finset ((H × ℕ) × (H × ℕ)))
    (V : Finset (H × ℕ)) (f : (H × ℕ) × (H × ℕ) → R) :
    timedFlowAssignment A V f = fun u v _ ↦ f (u.1, v.1) := rfl

@[simp, grind =]
lemma timedFlowAssignment_apply {H R : Type*} (A : Finset ((H × ℕ) × (H × ℕ)))
    (V : Finset (H × ℕ)) (f : (H × ℕ) × (H × ℕ) → R) {u v : ↥V}
    (e : TimedArcHom A V u v) : timedFlowAssignment A V f e = f (u.1, v.1) := rfl

private theorem sum_timedArcHom_const {H R : Type*} [DecidableEq H] [AddCommMonoid R]
    (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ)) (u v : ↥V) (c : R) :
    (∑ _ : TimedArcHom A V u v, c) = if (u.1, v.1) ∈ A then c else 0 := by
  change (Finset.sum (if h : (u.1, v.1) ∈ A then {PLift.up h} else ∅) (fun _ ↦ c)) = _
  split_ifs <;> simp

/-- `TauCeti.arrowSum` of `timedFlowAssignment A V f` between two subsets of `V` equals the sum of
`f` over all arcs in `A` whose endpoints project into those subsets. -/
theorem arrowSum_timedFlowAssignment_eq {H R : Type*} [DecidableEq H] [AddCommMonoid R]
    (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ)) (f : (H × ℕ) × (H × ℕ) → R)
    (S T : Finset (↥V)) :
    TauCeti.arrowSum (timedFlowAssignment A V f) S T =
      ∑ a ∈ A.filter (fun a ↦ (∃ h : a.1 ∈ V, (⟨a.1, h⟩ : ↥V) ∈ S) ∧
        (∃ h : a.2 ∈ V, (⟨a.2, h⟩ : ↥V) ∈ T)), f a := by
  classical
  rw [TauCeti.arrowSum_def]
  simp_rw [timedFlowAssignment_apply, sum_timedArcHom_const]
  rw [← Finset.sum_product']
  have h1 : (∑ p ∈ S ×ˢ T, if (p.1.1, p.2.1) ∈ A then f (p.1.1, p.2.1) else 0) =
      ∑ p ∈ (S ×ˢ T).filter (fun p ↦ (p.1.1, p.2.1) ∈ A), f (p.1.1, p.2.1) := by
    rw [Finset.sum_filter]
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.2, ⟨u.2, hp.1.1⟩, ⟨v.2, hp.1.2⟩⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hu, hv⟩
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
  · intro ⟨a₁, a₂⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨haA, ⟨h1V, h1S⟩, ⟨h2V, h2T⟩⟩
    exact ⟨(⟨a₁, h1V⟩, ⟨a₂, h2V⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1S, h2T⟩, haA⟩, rfl⟩
  · intro _ _; rfl

section OutflowInflow
variable {H R : Type*} [DecidableEq H] [AddCommMonoid R]

/-- Total timed flow leaving node `i` along arcs in `A`. -/
def timedOutflow (A : Finset ((H × ℕ) × (H × ℕ))) (f : (H × ℕ) × (H × ℕ) → R)
    (i : H × ℕ) : R :=
  ∑ a ∈ A.filter (fun a ↦ a.1 = i), f a

lemma timedOutflow_def (A : Finset ((H × ℕ) × (H × ℕ))) (f : (H × ℕ) × (H × ℕ) → R)
    (i : H × ℕ) : timedOutflow A f i = ∑ a ∈ A.filter (fun a ↦ a.1 = i), f a := rfl

/-- Total timed flow entering node `i` along arcs in `A`. -/
def timedInflow (A : Finset ((H × ℕ) × (H × ℕ))) (f : (H × ℕ) × (H × ℕ) → R)
    (i : H × ℕ) : R :=
  ∑ a ∈ A.filter (fun a ↦ a.2 = i), f a

lemma timedInflow_def (A : Finset ((H × ℕ) × (H × ℕ))) (f : (H × ℕ) × (H × ℕ) → R)
    (i : H × ℕ) : timedInflow A f i = ∑ a ∈ A.filter (fun a ↦ a.2 = i), f a := rfl

/-- Outflow at `i` on `timedArcs G` splits over `movingOutArcs G i ∪ holdingOutArcs G i`. -/
theorem timedOutflow_timedArcs_eq_sum_union (G : PhysicalNetwork H)
    (f : (H × ℕ) × (H × ℕ) → R) (i : H × ℕ) :
    timedOutflow (timedArcs G) f i =
      ∑ a ∈ movingOutArcs G i ∪ holdingOutArcs G i, f a := by
  rw [timedOutflow_def, ← timedOutArcs_def, ← timedOutArcs_eq_union]

/-- Inflow at `i` on `timedArcs G` splits over `movingInArcs G i ∪ holdingInArcs G i`. -/
theorem timedInflow_timedArcs_eq_sum_union (G : PhysicalNetwork H)
    (f : (H × ℕ) × (H × ℕ) → R) (i : H × ℕ) :
    timedInflow (timedArcs G) f i =
      ∑ a ∈ movingInArcs G i ∪ holdingInArcs G i, f a := by
  rw [timedInflow_def, ← timedInArcs_def, ← timedInArcs_eq_union]

/-- Under disjointness of moving and holding arcs, `timedOutflow (timedArcs G)` splits as
moving outflow plus holding outflow. -/
theorem timedOutflow_timedArcs_eq_add (G : PhysicalNetwork H)
    (hirr : ∀ e ∈ G.arcs, e.1 ≠ e.2) (f : (H × ℕ) × (H × ℕ) → R) (i : H × ℕ) :
    timedOutflow (timedArcs G) f i =
      (∑ a ∈ movingOutArcs G i, f a) + (∑ a ∈ holdingOutArcs G i, f a) := by
  rw [timedOutflow_timedArcs_eq_sum_union,
    Finset.sum_union (disjoint_movingOutArcs_holdingOutArcs G hirr i)]

/-- Under disjointness of moving and holding arcs, `timedInflow (timedArcs G)` splits as
moving inflow plus holding inflow. -/
theorem timedInflow_timedArcs_eq_add (G : PhysicalNetwork H)
    (hirr : ∀ e ∈ G.arcs, e.1 ≠ e.2) (f : (H × ℕ) × (H × ℕ) → R) (i : H × ℕ) :
    timedInflow (timedArcs G) f i =
      (∑ a ∈ movingInArcs G i, f a) + (∑ a ∈ holdingInArcs G i, f a) := by
  rw [timedInflow_timedArcs_eq_sum_union,
    Finset.sum_union (disjoint_movingInArcs_holdingInArcs G hirr i)]

/-- Outflow at `i : ↥V` equals `TauCeti.arrowSum` leaving `{i}`. -/
theorem timedOutflow_eq_arrowSum (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ))
    (hAV : ∀ a ∈ A, a.1 ∈ V ∧ a.2 ∈ V) (f : (H × ℕ) × (H × ℕ) → R) (i : ↥V) :
    timedOutflow A f i.1 = TauCeti.arrowSum (timedFlowAssignment A V f) {i} Finset.univ := by
  rw [arrowSum_timedFlowAssignment_eq A V f {i} Finset.univ, timedOutflow_def]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ]
  constructor
  · rintro ⟨haA, ha1⟩
    exact ⟨haA, ⟨(hAV a haA).1, Subtype.ext ha1⟩, ⟨(hAV a haA).2, trivial⟩⟩
  · rintro ⟨haA, ⟨_, h1⟩, _⟩
    exact ⟨haA, congrArg Subtype.val h1⟩

/-- Inflow at `i : ↥V` equals `TauCeti.arrowSum` entering `{i}`. -/
theorem timedInflow_eq_arrowSum (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ))
    (hAV : ∀ a ∈ A, a.1 ∈ V ∧ a.2 ∈ V) (f : (H × ℕ) × (H × ℕ) → R) (i : ↥V) :
    timedInflow A f i.1 = TauCeti.arrowSum (timedFlowAssignment A V f) Finset.univ {i} := by
  rw [arrowSum_timedFlowAssignment_eq A V f Finset.univ {i}, timedInflow_def]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ]
  constructor
  · rintro ⟨haA, ha2⟩
    exact ⟨haA, ⟨(hAV a haA).1, trivial⟩, ⟨(hAV a haA).2, Subtype.ext ha2⟩⟩
  · rintro ⟨haA, _, ⟨_, h2⟩⟩
    exact ⟨haA, congrArg Subtype.val h2⟩

end OutflowInflow

section Divergence
variable {H R : Type*} [DecidableEq H] [AddCommGroup R]

/-- Net outflow divergence of timed flow `f` on `A` at timed node `i`: outflow minus inflow. -/
def timedDivergence (A : Finset ((H × ℕ) × (H × ℕ))) (f : (H × ℕ) × (H × ℕ) → R)
    (i : H × ℕ) : R :=
  timedOutflow A f i - timedInflow A f i

lemma timedDivergence_def (A : Finset ((H × ℕ) × (H × ℕ))) (f : (H × ℕ) × (H × ℕ) → R)
    (i : H × ℕ) :
    timedDivergence A f i = timedOutflow A f i - timedInflow A f i := rfl

/-- Net outflow divergence on `A` agrees with `-TauCeti.excessAt` on `↥V` whenever all arcs of
`A` have both endpoints in `V`. -/
theorem timedDivergence_eq_neg_excessAt (A : Finset ((H × ℕ) × (H × ℕ)))
    (V : Finset (H × ℕ)) (hAV : ∀ a ∈ A, a.1 ∈ V ∧ a.2 ∈ V)
    (f : (H × ℕ) × (H × ℕ) → R) (i : ↥V) :
    timedDivergence A f i.1 = -TauCeti.excessAt (timedFlowAssignment A V f) i := by
  rw [TauCeti.excessAt_eq_arrowSum_sub, neg_sub,
    ← timedOutflow_eq_arrowSum A V hAV f i,
    ← timedInflow_eq_arrowSum A V hAV f i, timedDivergence_def]

/-- **Global divergence conservation**: summing `timedDivergence A f` over all vertices in `V`
vanishes whenever every arc of `A` has both endpoints in `V`. -/
theorem sum_timedDivergence_eq_zero (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ))
    (hAV : ∀ a ∈ A, a.1 ∈ V ∧ a.2 ∈ V) (f : (H × ℕ) × (H × ℕ) → R) :
    ∑ i ∈ V, timedDivergence A f i = 0 := by
  have hattach : (∑ i ∈ V, timedDivergence A f i) =
      ∑ i : ↥V, timedDivergence A f i.1 := by
    rw [← Finset.sum_coe_sort V]
  rw [hattach]
  simp_rw [timedDivergence_eq_neg_excessAt A V hAV f]
  rw [Finset.sum_neg_distrib, TauCeti.sum_excessAt, neg_zero]

/-- **Cut-set balance on timed networks**: total `timedDivergence A f` over any subset `S ⊆ V`
equals net flow leaving `S` minus net flow entering `S`. -/
theorem sum_timedDivergence_subset_eq (A : Finset ((H × ℕ) × (H × ℕ))) (V : Finset (H × ℕ))
    (hAV : ∀ a ∈ A, a.1 ∈ V ∧ a.2 ∈ V) (f : (H × ℕ) × (H × ℕ) → R)
    (S : Finset (H × ℕ)) (hS : S ⊆ V) :
    ∑ i ∈ S, timedDivergence A f i =
      (∑ a ∈ A.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S), f a) -
        (∑ a ∈ A.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S), f a) := by
  classical
  let S' : Finset (↥V) := Finset.univ.filter fun u ↦ u.1 ∈ S
  have hS_eq : (∑ i ∈ S, timedDivergence A f i) =
      ∑ u ∈ S', timedDivergence A f u.1 := by
    symm
    refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
    · intro i hi; exact ⟨⟨i, hS hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    · intro _ _; rfl
  rw [hS_eq]
  have hneg : (∑ u ∈ S', timedDivergence A f u.1) =
      -(∑ u ∈ S', TauCeti.excessAt (timedFlowAssignment A V f) u) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ timedDivergence_eq_neg_excessAt A V hAV f u
  rw [hneg, TauCeti.sum_excessAt_eq_arrowSum_sub, neg_sub,
    arrowSum_timedFlowAssignment_eq A V f S' S'ᶜ,
    arrowSum_timedFlowAssignment_eq A V f S'ᶜ S']
  congr 1
  · congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, S']
    exact and_congr_right fun haA ↦
      ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨⟨(hAV a haA).1, h1⟩, ⟨(hAV a haA).2, h2⟩⟩⟩
  · congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, S']
    exact and_congr_right fun haA ↦
      ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨⟨(hAV a haA).1, h1⟩, ⟨(hAV a haA).2, h2⟩⟩⟩

end Divergence

end ArcFlowBridge

/-! ### Figure 1 witness (3 hubs, 3 arcs, $T = 3$) and non-vacuity checks -/

section Figure1AndWitnesses

/-- Concrete 3-node, 3-arc physical hub network with horizon $T = 3$ modeling the three-hub
time-expanded illustration of Section 3. -/
def fig1Network : PhysicalNetwork (Fin 3) where
  hubs := Finset.univ
  arcs := {(0, 1), (1, 2), (0, 2)}
  transitTime := fun e ↦ if e = (0, 2) then 2 else 1
  horizon := 3

lemma fig1Network_def : fig1Network =
    ⟨Finset.univ, {(0, 1), (1, 2), (0, 2)}, fun e ↦ if e = (0, 2) then 2 else 1, 3⟩ := rfl

/-- `fig1Network` is a well-formed physical network. -/
theorem isWellFormedPhysicalNetwork_fig1Network :
    IsWellFormedPhysicalNetwork fig1Network := by
  intro e he
  simp only [fig1Network, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [fig1Network]

/-- `fig1Network` has `3` physical hubs and `3` physical arcs. -/
theorem card_hubs_and_arcs_fig1Network :
    fig1Network.hubs.card = 3 ∧ fig1Network.arcs.card = 3 := by
  refine ⟨by simp [fig1Network], ?_⟩
  decide

/-- Time expansion of `fig1Network` at $T = 3$ has `12` timed nodes ($3 \times 4$). -/
theorem card_timedNodes_fig1Network : (timedNodes fig1Network).card = 12 := by
  rw [card_timedNodes]
  simp [fig1Network]

/-- Time expansion of `fig1Network` at $T = 3$ has `9` holding arcs ($3 \times 3$). -/
theorem card_holdingArcs_fig1Network : (holdingArcs fig1Network).card = 9 := by
  rw [card_holdingArcs]
  simp [fig1Network]

/-- Time expansion of `fig1Network` at $T = 3$ has `8` moving arcs (`3` on `(0,1)`, `3` on
`(1,2)`, and `2` on `(0,2)` with transit time `2`). -/
theorem card_movingArcs_fig1Network : (movingArcs fig1Network).card = 8 := by
  decide

/-- Total timed arcs in `fig1Network` at $T = 3$: $|\mathcal{A} \cup \mathcal{H}| = 8 + 9 = 17$.
-/
theorem card_timedArcs_fig1Network : (timedArcs fig1Network).card = 17 := by
  rw [card_timedArcs fig1Network fun e he ↦ isWellFormedPhysicalNetwork_fig1Network.fst_ne_snd he,
    card_movingArcs_fig1Network, card_holdingArcs_fig1Network]

/-- The time-expanded digraph of `fig1Network` is acyclic (`Digraph.IsAcyclic`). -/
theorem isAcyclic_timeExpandedDigraph_fig1Network :
    (timeExpandedDigraph fig1Network).IsAcyclic :=
  isAcyclic_timeExpandedDigraph fun _ he ↦
    isWellFormedPhysicalNetwork_fig1Network.one_le_transitTime he

/-- Positive witness on `Fin 3` for `IsWellFormedPhysicalNetwork`. -/
theorem exists_isWellFormedPhysicalNetwork_fin3 :
    ∃ G : PhysicalNetwork (Fin 3), IsWellFormedPhysicalNetwork G ∧ G.arcs.Nonempty :=
  ⟨fig1Network, isWellFormedPhysicalNetwork_fig1Network, ⟨(0, 1), by simp [fig1Network]⟩⟩

/-- Negative witness on `Fin 2` confirming `IsWellFormedPhysicalNetwork` is non-tautological
(violated by zero transit time). -/
theorem exists_not_isWellFormedPhysicalNetwork_fin2 :
    ∃ G : PhysicalNetwork (Fin 2), ¬ IsWellFormedPhysicalNetwork G := by
  refine ⟨⟨Finset.univ, {(0, 1)}, fun _ ↦ 0, 2⟩, fun h ↦ ?_⟩
  have h1 := h.one_le_transitTime (Finset.mem_singleton_self (0, 1))
  norm_num at h1

end Figure1AndWitnesses

end HyperconnectedLTL
