module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyang Zhao, Mingyu Xiao, "An Improved
   Approximation Algorithm for the Capacitated Arc Routing Problem", arXiv:2508.05471,
   https://arxiv.org/abs/2508.05471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.Foundations.Data.List.ConsecutivePairs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Capacitated Arc Routing Problem (CARP)

This module defines the metric Capacitated Arc Routing Problem (CARP) following Section 2
(Definition 1) of Jingyang Zhao and Mingyu Xiao,
*An Improved Approximation Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471`).

## Main definitions

* `Papers.arxiv_2508_05471.CARPInstance`: a complete undirected metric graph
  `G = (V ∪ {v₀}, E)` modeled on `Option V` (`none` is the depot `v₀`, `some v` are customer
  vertices `v ∈ V`), together with a set `customers` (`E*`) of vertex-disjoint customer edges
  covering `V`, positive integer demands `demand`, and vehicle capacity `capacity ≥ 1`.
* `Papers.arxiv_2508_05471.CARPInstance.IsUnitDemand`: the equal-demand (unit-demand) condition
  `d(e) = 1` for all `e ∈ E*`.
* `Papers.arxiv_2508_05471.walkCost`, `IsTour`, `CARPInstance.tourCustomers`,
  `CARPInstance.IsRPPTour`, `CARPInstance.IsValidCARPSolution`: walks, depot-rooted tours, RPP
  tours, and feasible CARP solutions (Definition 1, conditions (1)–(3)).
* `Papers.arxiv_2508_05471.tourOfPairs`, `CARPInstance.IsCanonicalTour`,
  `CARPInstance.IsCanonicalRPPTour`, `CARPInstance.IsCanonicalSolution`: canonical cycle tours
  `(v₀, v₁, v₂, ..., v_{2l}, v₀)` satisfying Property (5).
* `Papers.arxiv_2508_05471.CARPInstance.delta`, `customersCost`, `optRPPCost`, `optCARPCost`,
  `mstCost`, `mstTourCost`: the cost functionals `δ(E')`, `c(E')`, `c(H*)`, `OPT`, `MST`, and
  `MST_T`.
-/

public section

namespace Papers.arxiv_2508_05471

open Finset

/-! ### CARP problem instance (Definition 1) -/

/-- A metric instance of the Capacitated Arc Routing Problem (CARP) on the complete undirected
graph `G = (V ∪ {v₀}, E)` represented on `Option V`, where `none` is the depot `v₀` and `some v`
are the customer vertices `v ∈ V`. Each vertex in `V` is incident to a unique positive-demand edge
in `customers` (`E*`), and every customer demand satisfies `1 ≤ demand e ≤ capacity`. -/
structure CARPInstance (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Symmetric metric edge cost function `c : (V ∪ {v₀}) × (V ∪ {v₀}) → ℝ`. -/
  cost : Option V → Option V → ℝ
  /-- Zero self-distance: `c(a, a) = 0`. -/
  cost_self : ∀ x, cost x x = 0
  /-- Symmetry: `c(a, b) = c(b, a)`. -/
  cost_symm : ∀ x y, cost x y = cost y x
  /-- Triangle inequality: `c(a, h) ≤ c(a, b) + c(b, h)`. -/
  cost_triangle : ∀ x y z, cost x z ≤ cost x y + cost y z
  /-- Set `E*` of customer edges (positive-demand edges in `G[V]`). -/
  customers : Finset (Sym2 V)
  /-- Every customer edge connects two distinct vertices of `V`. -/
  customers_loopless : ∀ e ∈ customers, ¬ e.IsDiag
  /-- Every vertex in `V` is incident to a unique customer edge in `E*`. -/
  customers_partition : ∀ v : V, ∃! e, e ∈ customers ∧ v ∈ e
  /-- Positive integer demand `d(e)` for each edge. -/
  demand : Sym2 V → ℕ
  /-- Every customer edge has demand at least `1`. -/
  demand_pos : ∀ e ∈ customers, 1 ≤ demand e
  /-- Vehicle capacity `k ≥ 1`. -/
  capacity : ℕ
  /-- Vehicle capacity is at least `1`. -/
  capacity_pos : 1 ≤ capacity
  /-- Every customer can be served by a single vehicle (`d(e) ≤ k`). -/
  demand_le_capacity : ∀ e ∈ customers, demand e ≤ capacity

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-- Unit-demand (equal-demand) CARP: every customer edge `e ∈ E*` has demand `d(e) = 1`. -/
structure IsUnitDemand : Prop where
  /-- Every customer edge has demand `1`. -/
  demand_eq_one : ∀ e ∈ I.customers, I.demand e = 1

/-- Nonnegativity of metric edge costs, derived from symmetry, self-zero, and triangle
inequality. -/
theorem cost_nonneg (x y : Option V) : 0 ≤ I.cost x y := by
  have h := I.cost_triangle x y x
  rw [I.cost_self, I.cost_symm y x] at h
  linarith

/-- The unique customer edge in `E*` incident to `v : V`. -/
noncomputable def customerEdge (v : V) : Sym2 V :=
  (I.customers_partition v).choose

/-- `I.customerEdge v` lies in `I.customers`. -/
theorem customerEdge_mem (v : V) : I.customerEdge v ∈ I.customers :=
  (I.customers_partition v).choose_spec.1.1

/-- `v` is an endpoint of `I.customerEdge v`. -/
theorem mem_customerEdge (v : V) : v ∈ I.customerEdge v :=
  (I.customers_partition v).choose_spec.1.2

/-- Uniqueness of the customer edge incident to `v`. -/
theorem eq_customerEdge_of_mem {v : V} {e : Sym2 V} (he : e ∈ I.customers) (hv : v ∈ e) :
    e = I.customerEdge v :=
  (I.customers_partition v).choose_spec.2 e ⟨he, hv⟩

/-- Distinct customer edges are vertex-disjoint. -/
theorem disjoint_of_ne_customers {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ I.customers) (h₂ : e₂ ∈ I.customers)
    (hne : e₁ ≠ e₂) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : False :=
  hne ((I.eq_customerEdge_of_mem h₁ hv₁).trans (I.eq_customerEdge_of_mem h₂ hv₂).symm)

/-- The unique partner vertex of `v` across its incident customer edge in `E*`. -/
noncomputable def partner (v : V) : V :=
  Sym2.Mem.other (I.mem_customerEdge v)

/-- The customer edge incident to `v` is `s(v, I.partner v)`. -/
theorem customerEdge_eq_mk (v : V) : I.customerEdge v = s(v, I.partner v) :=
  (Sym2.other_spec (I.mem_customerEdge v)).symm

/-- `s(v, I.partner v)` belongs to `I.customers`. -/
theorem mk_partner_mem (v : V) : s(v, I.partner v) ∈ I.customers := by
  rw [← I.customerEdge_eq_mk]
  exact I.customerEdge_mem v

/-- Every customer vertex differs from its partner. -/
theorem partner_ne (v : V) : I.partner v ≠ v := by
  intro h
  have hdiag : (I.customerEdge v).IsDiag := by
    rw [I.customerEdge_eq_mk, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  exact I.customers_loopless _ (I.customerEdge_mem v) hdiag

/-- Partnering is an involution on `V`. -/
theorem partner_partner (v : V) : I.partner (I.partner v) = v := by
  have hmem : I.partner v ∈ I.customerEdge v := by
    rw [I.customerEdge_eq_mk]
    exact Sym2.mem_mk_right v (I.partner v)
  have heq : I.customerEdge (I.partner v) = I.customerEdge v :=
    (I.eq_customerEdge_of_mem (I.customerEdge_mem v) hmem).symm
  have hmk : s(I.partner v, I.partner (I.partner v)) = s(I.partner v, v) := by
    rw [← I.customerEdge_eq_mk, heq, I.customerEdge_eq_mk, Sym2.eq_swap]
  exact (Sym2.congr_right.mp hmk)

/-- A pair `(u, w)` forms a customer edge iff `w = I.partner u`. -/
theorem mk_mem_customers_iff {u w : V} : s(u, w) ∈ I.customers ↔ w = I.partner u := by
  constructor
  · intro h
    have heq := I.eq_customerEdge_of_mem h (Sym2.mem_mk_left u w)
    rw [I.customerEdge_eq_mk] at heq
    exact Sym2.congr_right.mp heq
  · rintro rfl
    exact I.mk_partner_mem u

/-- Every vertex subset covered by `E*` has cardinality `|V| = 2 |E*|`. -/
theorem card_eq_two_mul_customers : Fintype.card V = 2 * I.customers.card := by
  classical
  let fibre : Sym2 V → Finset V := fun e => Finset.univ.filter (fun v : V => v ∈ e)
  have hbi : (Finset.univ : Finset V) = I.customers.biUnion fibre := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, fibre, Finset.mem_filter, true_and, true_iff]
    exact ⟨I.customerEdge v, I.customerEdge_mem v, I.mem_customerEdge v⟩
  have hdisj : Set.PairwiseDisjoint (I.customers : Set (Sym2 V)) fibre := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (fibre e₁) (fibre e₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact I.disjoint_of_ne_customers he₁ he₂ hne hv₁ hv₂
  have hcard : ∀ e ∈ I.customers, (fibre e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      have hne : u ≠ w := by
        intro h
        exact I.customers_loopless _ he (Sym2.mk_isDiag_iff.mpr h)
      have hset : fibre s(u, w) = {u, w} := by
        ext v
        simp [fibre, Sym2.mem_iff]
      rw [hset, Finset.card_pair hne]
  have hsum : (I.customers.biUnion fibre).card = ∑ e ∈ I.customers, (fibre e).card :=
    Finset.card_biUnion hdisj
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = (I.customers.biUnion fibre).card := congrArg Finset.card hbi
    _ = ∑ e ∈ I.customers, (fibre e).card := hsum
    _ = ∑ _e ∈ I.customers, 2 := Finset.sum_congr rfl hcard
    _ = 2 * I.customers.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Edge costs and the functional `δ` -/

/-- Symmetric edge cost lifted to `Sym2 (Option V)`. -/
def sym2Cost : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨I.cost, I.cost_symm⟩

@[simp]
theorem sym2Cost_mk (x y : Option V) : I.sym2Cost s(x, y) = I.cost x y := by
  rfl

/-- Nonnegativity of `sym2Cost`. -/
theorem sym2Cost_nonneg (e : Sym2 (Option V)) : 0 ≤ I.sym2Cost e := by
  induction e using Sym2.ind with
  | _ x y => exact I.cost_nonneg x y

/-- Edge cost `c(u, w)` lifted to unordered customer edges `Sym2 V`. -/
def edgeCost : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => I.cost (some u) (some w), fun u w => I.cost_symm (some u) (some w)⟩

@[simp]
theorem edgeCost_mk (u w : V) : I.edgeCost s(u, w) = I.cost (some u) (some w) := by
  rfl

/-- `edgeCost e` coincides with `sym2Cost (e.map some)`. -/
theorem edgeCost_eq_sym2Cost_map (e : Sym2 V) : I.edgeCost e = I.sym2Cost (e.map some) := by
  induction e using Sym2.ind with
  | _ u w => rfl

/-- Nonnegativity of `edgeCost`. -/
theorem edgeCost_nonneg (e : Sym2 V) : 0 ≤ I.edgeCost e := by
  induction e using Sym2.ind with
  | _ u w => exact I.cost_nonneg (some u) (some w)

/-- Per-customer radial-plus-edge quantity `(c(v₀, u) + c(u, w) + c(v₀, w)) / 2`. -/
noncomputable def edgeDelta : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w =>
    (I.cost none (some u) + I.cost (some u) (some w) + I.cost none (some w)) / 2,
    fun u w => by
      dsimp only
      rw [I.cost_symm (some u) (some w)]
      ring⟩

@[simp]
theorem edgeDelta_mk (u w : V) :
    I.edgeDelta s(u, w) =
      (I.cost none (some u) + I.cost (some u) (some w) + I.cost none (some w)) / 2 := by
  rfl

/-- Nonnegativity of `edgeDelta`. -/
theorem edgeDelta_nonneg (e : Sym2 V) : 0 ≤ I.edgeDelta e := by
  induction e using Sym2.ind with
  | _ u w =>
    simp only [edgeDelta_mk]
    have h1 := I.cost_nonneg none (some u)
    have h2 := I.cost_nonneg (some u) (some w)
    have h3 := I.cost_nonneg none (some w)
    linarith

/-- Total cost `c(E') = ∑_{e ∈ E'} c(e)` of a finite set of customer edges `E'`. -/
def customersCost (E' : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ E', I.edgeCost e

@[simp]
theorem customersCost_empty : I.customersCost ∅ = 0 := by
  simp [customersCost]

/-- `customersCost` is additive over disjoint unions. -/
theorem customersCost_union {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂) :
    I.customersCost (E₁ ∪ E₂) = I.customersCost E₁ + I.customersCost E₂ := by
  simp [customersCost, Finset.sum_union h]

/-- Nonnegativity of `customersCost`. -/
theorem customersCost_nonneg (E' : Finset (Sym2 V)) : 0 ≤ I.customersCost E' :=
  Finset.sum_nonneg fun e _ => I.edgeCost_nonneg e

/-- The radial-plus-edge functional `δ(E') = ∑_{(u, w) ∈ E'} (c(v₀, u) + c(u, w) + c(v₀, w)) / 2`
from Section 2 of `arXiv:2508.05471`. -/
noncomputable def delta (E' : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ E', I.edgeDelta e

@[simp]
theorem delta_empty : I.delta ∅ = 0 := by
  simp [delta]

/-- `delta` equals the sum of `edgeDelta` over `E'`. -/
theorem delta_eq_sum (E' : Finset (Sym2 V)) : I.delta E' = ∑ e ∈ E', I.edgeDelta e := by
  rfl

/-- `customersCost` equals the sum of `edgeCost` over `E'`. -/
theorem customersCost_eq_sum (E' : Finset (Sym2 V)) :
    I.customersCost E' = ∑ e ∈ E', I.edgeCost e := by
  rfl

/-- `delta` is additive over disjoint unions. -/
theorem delta_union {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂) :
    I.delta (E₁ ∪ E₂) = I.delta E₁ + I.delta E₂ := by
  simp [delta, Finset.sum_union h]

/-- Nonnegativity of `delta`. -/
theorem delta_nonneg (E' : Finset (Sym2 V)) : 0 ≤ I.delta E' :=
  Finset.sum_nonneg fun e _ => I.edgeDelta_nonneg e

/-- `c(E') ≤ δ(E')` by the triangle inequality `c(u, w) ≤ c(v₀, u) + c(v₀, w)`. -/
theorem customersCost_le_delta (E' : Finset (Sym2 V)) :
    I.customersCost E' ≤ I.delta E' := by
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with
  | _ u w =>
    simp only [edgeCost_mk, edgeDelta_mk]
    have htri := I.cost_triangle (some u) none (some w)
    rw [I.cost_symm (some u) none] at htri
    linarith

end CARPInstance

/-! ### Walks, tours, RPP tours, and CARP solutions -/

/-- Cost of a walk `w = (w₁, …, w_l)` measured as the sum of costs of consecutive pairs. -/
def walkCost {α : Type*} (c : α → α → ℝ) (w : List α) : ℝ :=
  (w.consecutivePairs.map fun e => c e.1 e.2).sum

/-- `walkCost` equals the sum of edge costs over `w.consecutivePairs`. -/
theorem walkCost_eq_sum {α : Type*} (c : α → α → ℝ) (w : List α) :
    walkCost c w = (w.consecutivePairs.map fun e => c e.1 e.2).sum := by
  rfl

@[simp]
theorem walkCost_nil {α : Type*} (c : α → α → ℝ) : walkCost c [] = 0 := by
  rfl

@[simp]
theorem walkCost_singleton {α : Type*} (c : α → α → ℝ) (a : α) : walkCost c [a] = 0 := by
  rfl

@[simp]
theorem walkCost_cons_cons {α : Type*} (c : α → α → ℝ) (a b : α) (l : List α) :
    walkCost c (a :: b :: l) = c a b + walkCost c (b :: l) := by
  simp [walkCost]

/-- Nonnegativity of `walkCost` for nonnegative edge costs. -/
theorem walkCost_nonneg {α : Type*} {c : α → α → ℝ} (hc : ∀ x y, 0 ≤ c x y) (w : List α) :
    0 ≤ walkCost c w := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hc e.1 e.2

/-- Cost of concatenating two walks sharing an endpoint `x`. -/
theorem walkCost_append_cons {α : Type*} (c : α → α → ℝ) (A : List α) (x : α) (B : List α) :
    walkCost c (A ++ x :: B) = walkCost c (A ++ [x]) + walkCost c (x :: B) := by
  induction A with
  | nil => simp [walkCost]
  | cons a A ih =>
    cases A with
    | nil => simp [walkCost]
    | cons a' A' =>
      simp only [List.cons_append, walkCost_cons_cons] at ih ⊢
      linarith

/-- A tour (route) is a closed walk starting and ending at the depot `none` (`v₀`). -/
structure IsTour {V : Type*} (w : List (Option V)) : Prop where
  /-- The walk starts at the depot `v₀`. -/
  head_eq : w.head? = some none
  /-- The walk ends at the depot `v₀`. -/
  last_eq : w.getLast? = some none

/-- Canonical depot-rooted walk `(v₀, v₁, v₂, …, v_{2l-1}, v_{2l}, v₀)` formed from a list of
oriented customer pairs `[(v₁, v₂), …, (v_{2l-1}, v_{2l})]`. -/
@[expose] def tourOfPairs {V : Type*} (seq : List (V × V)) : List (Option V) :=
  none :: seq.flatMap (fun p => [some p.1, some p.2]) ++ [none]

/-- `tourOfPairs seq` is always a depot-rooted tour. -/
theorem isTour_tourOfPairs {V : Type*} (seq : List (V × V)) : IsTour (tourOfPairs seq) := by
  constructor
  · simp [tourOfPairs]
  · rw [tourOfPairs, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

@[simp]
theorem tourOfPairs_nil {V : Type*} : tourOfPairs ([] : List (V × V)) = [none, none] := by
  rfl

@[simp]
theorem tourOfPairs_singleton {V : Type*} (p : V × V) :
    tourOfPairs [p] = [none, some p.1, some p.2, none] := by
  rfl

/-- Cons unfolding of `tourOfPairs`. -/
theorem tourOfPairs_cons {V : Type*} (p : V × V) (seq : List (V × V)) :
    tourOfPairs (p :: seq) =
      none :: some p.1 :: some p.2 :: (seq.flatMap (fun q => [some q.1, some q.2]) ++ [none]) := by
  simp [tourOfPairs]

/-- Splitting `tourOfPairs (A ++ [a])` at the final vertex `some a.2`. -/
theorem tourOfPairs_append_singleton {V : Type*} (A : List (V × V)) (a : V × V) :
    tourOfPairs (A ++ [a]) =
      (none :: A.flatMap (fun p => [some p.1, some p.2]) ++ [some a.1]) ++
        some a.2 :: [none] := by
  simp [tourOfPairs, List.flatMap_append, List.append_assoc]

/-- Splitting `tourOfPairs (A ++ p :: B)` around a middle customer pair `p`. -/
theorem tourOfPairs_append_cons {V : Type*} (A : List (V × V)) (p : V × V) (B : List (V × V)) :
    tourOfPairs (A ++ p :: B) =
      (none :: A.flatMap (fun q => [some q.1, some q.2])) ++
        some p.1 :: some p.2 :: (B.flatMap (fun q => [some q.1, some q.2]) ++ [none]) := by
  simp [tourOfPairs, List.flatMap_append]

/-- Splitting `tourOfPairs ((A ++ [a]) ++ b :: B)` across the junction `(a, b)`. -/
theorem tourOfPairs_append_singleton_cons {V : Type*} (A : List (V × V)) (a b : V × V)
    (B : List (V × V)) :
    tourOfPairs ((A ++ [a]) ++ b :: B) =
      (none :: A.flatMap (fun p => [some p.1, some p.2]) ++ [some a.1]) ++
        some a.2 :: some b.1 :: (some b.2 :: B.flatMap (fun p => [some p.1, some p.2]) ++
          [none]) := by
  simp [tourOfPairs, List.flatMap_append, List.append_assoc]

/-- Sublist monotonicity of `tourOfPairs` with respect to the interior vertex list. -/
theorem tourOfPairs_sublist_of_flatMap_sublist {V : Type*} {seq : List (V × V)}
    {mid : List (Option V)}
    (h : (seq.flatMap fun p => [some p.1, some p.2]).Sublist mid) :
    (tourOfPairs seq).Sublist (none :: mid ++ [none]) := by
  rw [tourOfPairs]
  exact List.Sublist.cons_cons none (h.append (List.Sublist.refl [none]))

/-- Concatenating `tourOfPairs s₁` with `(tourOfPairs s₂).tail` joins them at the shared depot. -/
theorem tourOfPairs_append_tail_eq {V : Type*} (s₁ s₂ : List (V × V)) :
    tourOfPairs s₁ ++ (tourOfPairs s₂).tail =
      (none :: s₁.flatMap (fun p => [some p.1, some p.2])) ++
        none :: (s₂.flatMap (fun p => [some p.1, some p.2]) ++ [none]) := by
  simp [tourOfPairs]

/-- `tourOfPairs (s₁ ++ s₂)` is a sublist of the depot-joined concatenation of `s₁` and `s₂`. -/
theorem tourOfPairs_append_sublist_concat {V : Type*} (s₁ s₂ : List (V × V)) :
    (tourOfPairs (s₁ ++ s₂)).Sublist (tourOfPairs s₁ ++ (tourOfPairs s₂).tail) := by
  rw [tourOfPairs_append_tail_eq, tourOfPairs, List.flatMap_append]
  have h1 : (none :: (s₁.flatMap (fun p => [some p.1, some p.2]) ++
      s₂.flatMap (fun p => [some p.1, some p.2])) ++ [none]) =
      (none :: s₁.flatMap (fun p => [some p.1, some p.2])) ++
        (s₂.flatMap (fun p => [some p.1, some p.2]) ++ [none]) := by
    simp [List.append_assoc]
  rw [h1]
  exact (List.Sublist.refl _).append (List.Sublist.cons none (List.Sublist.refl _))

/-- Vertices visited by a canonical tour `seq` (including the depot `v₀`). -/
@[expose] def tourVertices {V : Type*} [DecidableEq V] (seq : List (V × V)) : Finset (Option V) :=
  insert none (seq.flatMap (fun p => [some p.1, some p.2])).toFinset

/-- Membership characterization of `tourVertices`. -/
theorem mem_tourVertices_iff {V : Type*} [DecidableEq V] {seq : List (V × V)} {x : Option V} :
    x ∈ tourVertices seq ↔ x = none ∨ x ∈ seq.flatMap (fun p => [some p.1, some p.2]) := by
  simp [tourVertices]

/-- Customer edges listed in a canonical tour `seq`. -/
@[expose] def tourEdgeSet {V : Type*} [DecidableEq V] (seq : List (V × V)) : Finset (Sym2 V) :=
  (seq.map fun p => s(p.1, p.2)).toFinset

@[simp]
theorem tourEdgeSet_nil {V : Type*} [DecidableEq V] :
    tourEdgeSet ([] : List (V × V)) = ∅ := by
  simp [tourEdgeSet]

@[simp]
theorem tourEdgeSet_singleton {V : Type*} [DecidableEq V] (p : V × V) :
    tourEdgeSet [p] = {s(p.1, p.2)} := by
  simp [tourEdgeSet]

/-- Membership characterization of `tourEdgeSet`. -/
theorem mem_tourEdgeSet_iff {V : Type*} [DecidableEq V] {seq : List (V × V)} {e : Sym2 V} :
    e ∈ tourEdgeSet seq ↔ e ∈ seq.map fun p => s(p.1, p.2) := by
  simp [tourEdgeSet]

/-- Cardinality of `tourEdgeSet seq` when the customer edges of `seq` are duplicate-free. -/
theorem card_tourEdgeSet_of_nodup {V : Type*} [DecidableEq V] {seq : List (V × V)}
    (h : (seq.map fun p => s(p.1, p.2)).Nodup) :
    (tourEdgeSet seq).card = seq.length := by
  rw [tourEdgeSet, List.toFinset_card_of_nodup h, List.length_map]

/-- Sum over `tourEdgeSet seq` equals the list sum when customer edges are duplicate-free. -/
theorem sum_tourEdgeSet_of_nodup {V : Type*} [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (f : Sym2 V → M) {seq : List (V × V)} (h : (seq.map fun p => s(p.1, p.2)).Nodup) :
    ∑ e ∈ tourEdgeSet seq, f e = (seq.map fun p => f s(p.1, p.2)).sum := by
  rw [tourEdgeSet]
  induction seq with
  | nil => simp
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using h.1),
      List.map_cons, List.sum_cons, ih h.2]

/-- The depot `none` always lies in `tourVertices seq`. -/
theorem none_mem_tourVertices {V : Type*} [DecidableEq V] (seq : List (V × V)) :
    none ∈ tourVertices seq :=
  Finset.mem_insert_self _ _

/-- Endpoints of every pair in `seq` lie in `tourVertices seq`. -/
theorem mem_tourVertices_of_mem {V : Type*} [DecidableEq V] {seq : List (V × V)}
    {p : V × V} (hp : p ∈ seq) :
    some p.1 ∈ tourVertices seq ∧ some p.2 ∈ tourVertices seq := by
  constructor <;>
    exact Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))

/-- A spanning tree of the induced subgraph `G[U]` containing all edges in `E'`. -/
structure IsConstrainedSubtree {V : Type*} (U : Finset (Option V)) (E' : Finset (Sym2 V))
    (T : SimpleGraph U) : Prop where
  /-- `T` is a spanning tree of `G[U]`. -/
  isTree : T.IsTree
  /-- Every required edge in `E'` belongs to `T`. -/
  contains : ∀ e ∈ E', ∀ u v : U, s(u.1, v.1) = e.map some → T.Adj u v

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-- Customer edges traversed by a walk `w`, corresponding to `E*_T = E* ∩ E(T)`. -/
def tourCustomers (w : List (Option V)) : Finset (Sym2 V) :=
  I.customers.filter fun e => ∃ p ∈ w.consecutivePairs, s(p.1, p.2) = e.map some

/-- Every traversed customer edge lies in `I.customers`. -/
theorem tourCustomers_subset (w : List (Option V)) : I.tourCustomers w ⊆ I.customers :=
  Finset.filter_subset _ _

/-- Membership characterization for `tourCustomers`. -/
theorem mem_tourCustomers_iff {w : List (Option V)} {e : Sym2 V} :
    e ∈ I.tourCustomers w ↔
      e ∈ I.customers ∧ ∃ p ∈ w.consecutivePairs, s(p.1, p.2) = e.map some := by
  simp [tourCustomers]

/-- An RPP tour is a depot-rooted tour traversing every customer edge in `E*` at least once. -/
structure IsRPPTour (w : List (Option V)) : Prop where
  /-- `w` is a depot-rooted tour. -/
  isTour : IsTour w
  /-- `w` traverses every customer edge in `E*`. -/
  covers : ∀ e ∈ I.customers, e ∈ I.tourCustomers w

/-- A canonical tour sequence `seq` lists distinct customer edges in `E*` with orientation. -/
structure IsCanonicalTour (seq : List (V × V)) : Prop where
  /-- Every listed pair is a customer edge in `E*`. -/
  mem_customers : ∀ p ∈ seq, s(p.1, p.2) ∈ I.customers
  /-- No customer edge is repeated. -/
  nodup_edges : (seq.map fun p => s(p.1, p.2)).Nodup

/-- A canonical (Hamiltonian) RPP tour visits every customer edge in `E*` exactly once. -/
structure IsCanonicalRPPTour (seq : List (V × V)) : Prop where
  /-- `seq` is a canonical tour sequence. -/
  canonical : I.IsCanonicalTour seq
  /-- Every customer edge in `E*` appears in `seq`. -/
  covers : ∀ e ∈ I.customers, e ∈ seq.map fun p => s(p.1, p.2)

/-- Every vertex in `V` appears at most once in a canonical tour sequence `seq`. -/
theorem IsCanonicalTour.nodup_vertices {seq : List (V × V)} (hseq : I.IsCanonicalTour seq) :
    (seq.flatMap fun p => [p.1, p.2]).Nodup := by
  induction seq with
  | nil => simp
  | cons p seq ih =>
    have hp : s(p.1, p.2) ∈ I.customers := hseq.mem_customers p List.mem_cons_self
    have hnod : s(p.1, p.2) ∉ seq.map (fun q => s(q.1, q.2)) ∧
        (seq.map fun q => s(q.1, q.2)).Nodup := by
      simpa using hseq.nodup_edges
    have hne : p.1 ≠ p.2 := fun h =>
      I.customers_loopless _ hp (Sym2.mk_isDiag_iff.mpr h)
    have hsub : I.IsCanonicalTour seq :=
      ⟨fun q hq => hseq.mem_customers q (List.mem_cons_of_mem _ hq), hnod.2⟩
    have hdisj : ∀ x ∈ [p.1, p.2], x ∉ seq.flatMap (fun q => [q.1, q.2]) := by
      intro x hx hmem
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hmem
      have hqmem : s(q.1, q.2) ∈ I.customers := hsub.mem_customers q hq
      have hxp : x ∈ s(p.1, p.2) := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Sym2.mem_mk_left _ _
        · rw [List.mem_singleton.mp hx']; exact Sym2.mem_mk_right _ _
      have hxq' : x ∈ s(q.1, q.2) := by
        rcases List.mem_cons.mp hxq with rfl | hx'
        · exact Sym2.mem_mk_left _ _
        · rw [List.mem_singleton.mp hx']; exact Sym2.mem_mk_right _ _
      have heq : s(p.1, p.2) = s(q.1, q.2) :=
        (I.eq_customerEdge_of_mem hp hxp).trans (I.eq_customerEdge_of_mem hqmem hxq').symm
      exact hnod.1 (List.mem_map.mpr ⟨q, hq, heq.symm⟩)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ih hsub⟩
    · intro h
      rcases List.mem_cons.mp h with h1 | h2
      · exact hne h1
      · exact hdisj p.1 List.mem_cons_self h2
    · exact hdisj p.2 (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Consecutive pairs of `tourOfPairs seq` intersect `E*` in exactly `tourEdgeSet seq`. -/
theorem tourCustomers_tourOfPairs {seq : List (V × V)} (hseq : I.IsCanonicalTour seq) :
    I.tourCustomers (tourOfPairs seq) = tourEdgeSet seq := by
  have hnod := hseq.nodup_vertices
  ext e
  simp only [mem_tourCustomers_iff, tourEdgeSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨he, ⟨x, y⟩, hxy, hmap⟩
    have hinner : ∀ (L : List (V × V)),
        (∀ p ∈ L, s(p.1, p.2) ∈ I.customers) →
        (L.flatMap fun p => [p.1, p.2]).Nodup →
        ∀ (a b : Option V), (a, b) ∈ (tourOfPairs L).consecutivePairs →
        s(a, b) = e.map some → ∃ p ∈ L, s(p.1, p.2) = e := by
      intro L hL hLnod a b hab hsm
      induction e using Sym2.ind with
      | _ u w =>
        have hsome : ∃ u' w' : V, a = some u' ∧ b = some w' ∧ s(u', w') = s(u, w) := by
          change s(a, b) = s(some u, some w) at hsm
          rw [Sym2.eq_iff] at hsm
          rcases hsm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u, w, rfl, rfl, rfl⟩
          · exact ⟨w, u, rfl, rfl, Sym2.eq_swap⟩
        obtain ⟨u', w', rfl, rfl, huw⟩ := hsome
        have hfm : (some u', some w') ∈
            (L.flatMap fun p => [some p.1, some p.2]).consecutivePairs := by
          rw [tourOfPairs,
            List.consecutivePairs_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)] at hab
          simp only [List.head_cons, List.consecutivePairs_singleton] at hab
          rcases List.mem_append.mp hab with hleft | hright
          · cases hM : L.flatMap (fun p => [some p.1, some p.2]) with
            | nil => simp [hM] at hleft
            | cons z zs =>
              rw [hM, List.consecutivePairs_cons_cons, List.mem_cons] at hleft
              rcases hleft with h0 | htail
              · cases h0
              · exact htail
          · simp only [List.mem_singleton, Prod.mk.injEq] at hright
            exact absurd hright.2 (Option.some_ne_none w')
        clear hab hsm
        induction L with
        | nil => simp at hfm
        | cons p L ih =>
          have hp_mem : s(p.1, p.2) ∈ I.customers := hL p List.mem_cons_self
          have hL_mem : ∀ q ∈ L, s(q.1, q.2) ∈ I.customers :=
            fun q hq => hL q (List.mem_cons_of_mem _ hq)
          simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hLnod hfm
          have hLnod' : (L.flatMap fun q => [q.1, q.2]).Nodup :=
            (List.nodup_cons.mp (List.nodup_cons.mp hLnod).2).2
          cases hLs : L with
          | nil =>
            simp only [hLs, List.flatMap_nil, List.consecutivePairs_cons_cons,
              List.consecutivePairs_singleton, List.mem_singleton, Prod.mk.injEq,
              Option.some.injEq] at hfm
            rcases hfm with ⟨rfl, rfl⟩
            exact ⟨p, List.mem_cons_self, huw⟩
          | cons q L' =>
            rw [hLs] at hfm
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.consecutivePairs_cons_cons, List.mem_cons, Prod.mk.injEq,
              Option.some.injEq] at hfm
            rcases hfm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hrest
            · exact ⟨p, List.mem_cons_self, huw⟩
            · have he_u : s(p.2, q.1) ∈ I.customers := huw.symm ▸ he
              have heq1 : s(p.2, q.1) = s(p.1, p.2) :=
                (I.eq_customerEdge_of_mem he_u (Sym2.mem_mk_left _ _)).trans
                  (I.eq_customerEdge_of_mem hp_mem (Sym2.mem_mk_right _ _)).symm
              have hq1_mem : q.1 ∈ s(p.1, p.2) := heq1 ▸ Sym2.mem_mk_right _ _
              rcases Sym2.mem_iff.mp hq1_mem with hq1 | hq1
              · have hp1_not : p.1 ∉ p.2 :: L.flatMap (fun r => [r.1, r.2]) :=
                  (List.nodup_cons.mp hLnod).1
                exact absurd (List.mem_cons_of_mem _ (by
                  rw [hLs]; exact List.mem_flatMap.mpr ⟨q, List.mem_cons_self, by simp [hq1]⟩))
                  hp1_not
              · have hp2_not : p.2 ∉ L.flatMap (fun r => [r.1, r.2]) :=
                  (List.nodup_cons.mp (List.nodup_cons.mp hLnod).2).1
                exact absurd (by
                  rw [hLs]; exact List.mem_flatMap.mpr ⟨q, List.mem_cons_self, by simp [hq1]⟩)
                  hp2_not
            · have hfm' : (some u', some w') ∈
                  (L.flatMap fun r => [some r.1, some r.2]).consecutivePairs := by
                rw [hLs]; simpa [List.flatMap_cons] using hrest
              obtain ⟨r, hr, hre⟩ := ih hL_mem hLnod' hfm'
              rw [hLs] at hr
              exact ⟨r, List.mem_cons_of_mem _ hr, hre⟩
    exact hinner seq hseq.mem_customers hnod x y hxy hmap
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hseq.mem_customers p hp, (some p.1, some p.2), ?_, rfl⟩
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have hsplit : tourOfPairs (A ++ p :: B) =
        (none :: A.flatMap (fun q => [some q.1, some q.2])) ++
          some p.1 :: some p.2 :: (B.flatMap (fun q => [some q.1, some q.2]) ++ [none]) := by
      simp [tourOfPairs, List.flatMap_append]
    rw [hsplit]
    have hmem_cp : ∀ (X : List (Option V)) (a b : Option V) (Y : List (Option V)),
        (a, b) ∈ (X ++ a :: b :: Y).consecutivePairs := by
      intro X a b Y
      induction X with
      | nil => simp
      | cons z zs ih =>
        cases zs with
        | nil => simp
        | cons z' zs' =>
          simp only [List.cons_append, List.consecutivePairs_cons_cons, List.mem_cons]
          exact Or.inr ih
    exact hmem_cp _ _ _ _

/-- A canonical RPP tour produces a valid RPP tour via `tourOfPairs`. -/
theorem IsCanonicalRPPTour.isRPPTour {seq : List (V × V)} (hseq : I.IsCanonicalRPPTour seq) :
    I.IsRPPTour (tourOfPairs seq) := by
  refine ⟨isTour_tourOfPairs seq, fun e he => ?_⟩
  rw [I.tourCustomers_tourOfPairs hseq.canonical]
  exact List.mem_toFinset.mpr (hseq.covers e he)

/-- Length of a canonical RPP tour equals `|E*|`. -/
theorem IsCanonicalRPPTour.length_eq {seq : List (V × V)} (hseq : I.IsCanonicalRPPTour seq) :
    seq.length = I.customers.card := by
  have h1 : (seq.map fun p => s(p.1, p.2)).toFinset = I.customers := by
    ext e
    simp only [List.mem_toFinset]
    exact ⟨fun h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact hseq.canonical.mem_customers p hp, hseq.covers e⟩
  rw [← h1, List.toFinset_card_of_nodup hseq.canonical.nodup_edges, List.length_map]

/-- A feasible CARP solution (Definition 1, conditions (1)–(3) in `arXiv:2508.05471`):
a list of depot-rooted tours each serving total demand at most `k`, jointly covering all customer
edges in `E*`, and serving pairwise disjoint customer sets. -/
structure IsValidCARPSolution (𝒯 : List (List (Option V))) : Prop where
  /-- Every route in `𝒯` is a depot-rooted tour. -/
  all_tours : ∀ T ∈ 𝒯, IsTour T
  /-- Each tour serves total demand at most vehicle capacity `k`. -/
  capacity_bound : ∀ T ∈ 𝒯, (∑ e ∈ I.tourCustomers T, I.demand e) ≤ I.capacity
  /-- Every customer edge in `E*` is served by some tour. -/
  covers_all : ∀ e ∈ I.customers, ∃ T ∈ 𝒯, e ∈ I.tourCustomers T
  /-- Distinct tours serve pairwise disjoint sets of customers. -/
  pairwise_disjoint :
    𝒯.Pairwise (fun T₁ T₂ => Disjoint (I.tourCustomers T₁) (I.tourCustomers T₂))

/-- Total cost `∑_{T ∈ 𝒯} c(T)` of a CARP solution `𝒯`. -/
def solCost (𝒯 : List (List (Option V))) : ℝ :=
  (𝒯.map (walkCost I.cost)).sum

@[simp]
theorem solCost_nil : I.solCost [] = 0 := by
  simp [solCost]

@[simp]
theorem solCost_cons (T : List (Option V)) (𝒯 : List (List (Option V))) :
    I.solCost (T :: 𝒯) = walkCost I.cost T + I.solCost 𝒯 := by
  simp [solCost]

/-- `solCost` is additive over list concatenation. -/
theorem solCost_append (𝒯₁ 𝒯₂ : List (List (Option V))) :
    I.solCost (𝒯₁ ++ 𝒯₂) = I.solCost 𝒯₁ + I.solCost 𝒯₂ := by
  simp [solCost]

/-- `solCost` equals the sum of mapped walk costs. -/
theorem solCost_eq_sum (𝒯 : List (List (Option V))) :
    I.solCost 𝒯 = (𝒯.map (walkCost I.cost)).sum := by
  rfl

/-- Nonnegativity of `solCost`. -/
theorem solCost_nonneg (𝒯 : List (List (Option V))) : 0 ≤ I.solCost 𝒯 := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨T, _, rfl⟩ := List.mem_map.mp hr
  exact walkCost_nonneg I.cost_nonneg T

/-- A canonical CARP solution is a list of nonempty canonical tours whose `tourOfPairs` images
form a valid CARP solution (automatically satisfying Property (5)). -/
structure IsCanonicalSolution (seqs : List (List (V × V))) : Prop where
  /-- Every sequence is nonempty and canonical. -/
  all_canonical : ∀ seq ∈ seqs, seq ≠ [] ∧ I.IsCanonicalTour seq
  /-- The resulting list of tours is a valid CARP solution. -/
  isValid : I.IsValidCARPSolution (seqs.map tourOfPairs)

/-- Property (5) from Section 2 (`main.tex:262`): distinct tours in a canonical solution share only
the depot vertex `v₀` (`none`). -/
theorem IsCanonicalSolution.pairwise_inter_vertices {seqs : List (List (V × V))}
    (hsol : I.IsCanonicalSolution seqs) :
    seqs.Pairwise (fun s₁ s₂ => tourVertices s₁ ∩ tourVertices s₂ = {none}) := by
  have hpair := hsol.isValid.pairwise_disjoint
  rw [List.pairwise_map] at hpair
  have hmem : ∀ s ∈ seqs, I.IsCanonicalTour s := fun s hs => (hsol.all_canonical s hs).2
  clear hsol
  induction seqs with
  | nil => simp
  | cons s₁ rest ih =>
    rw [List.pairwise_cons] at hpair ⊢
    refine ⟨fun s₂ hs₂ => ?_, ih hpair.2 (fun s hs => hmem s (List.mem_cons_of_mem _ hs))⟩
    have hdisj := hpair.1 s₂ hs₂
    have hs₁ := hmem s₁ List.mem_cons_self
    have hs₂' := hmem s₂ (List.mem_cons_of_mem _ hs₂)
    rw [I.tourCustomers_tourOfPairs hs₁, I.tourCustomers_tourOfPairs hs₂'] at hdisj
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      cases x with
      | none => rfl
      | some v =>
        simp only [tourVertices, Finset.mem_insert, reduceCtorEq, false_or, List.mem_toFinset,
          List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hx₁ hx₂
        obtain ⟨p₁, hp₁, hvp₁⟩ := hx₁
        obtain ⟨p₂, hp₂, hvp₂⟩ := hx₂
        have he₁ : s(p₁.1, p₁.2) ∈ I.customers := hs₁.1 p₁ hp₁
        have he₂ : s(p₂.1, p₂.2) ∈ I.customers := hs₂'.1 p₂ hp₂
        have hve₁ : v ∈ s(p₁.1, p₁.2) := by
          rcases hvp₁ with rfl | rfl
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
        have hve₂ : v ∈ s(p₂.1, p₂.2) := by
          rcases hvp₂ with rfl | rfl
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
        have heq : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) :=
          (I.eq_customerEdge_of_mem he₁ hve₁).trans (I.eq_customerEdge_of_mem he₂ hve₂).symm
        exact False.elim (Finset.disjoint_left.mp hdisj
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p₁, hp₁, rfl⟩))
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p₂, hp₂, heq.symm⟩)))
    · rintro rfl
      exact ⟨none_mem_tourVertices s₁, none_mem_tourVertices s₂⟩

/-! ### Optimal RPP cost, optimal CARP cost, and constrained MSTs -/

/-- Optimal RPP tour cost `c(H*)`, defined as the infimum over all RPP tours in `G`. -/
noncomputable def optRPPCost : ℝ :=
  sInf { r : ℝ | ∃ w, I.IsRPPTour w ∧ r = walkCost I.cost w }

/-- Optimal CARP solution cost `OPT`, defined as the infimum over all valid CARP solutions. -/
noncomputable def optCARPCost : ℝ :=
  sInf { r : ℝ | ∃ 𝒯, I.IsValidCARPSolution 𝒯 ∧ r = I.solCost 𝒯 }

/-- A spanning tree of `G = (V ∪ {v₀}, E)` containing all customer edges `E*`. -/
structure IsConstrainedSpanningTree (T : SimpleGraph (Option V)) : Prop where
  /-- `T` is a spanning tree of `G`. -/
  isTree : T.IsTree
  /-- Every customer edge in `E*` belongs to `T`. -/
  contains : ∀ e ∈ I.customers, e.map some ∈ T.edgeSet

/-- Minimum cost `MST` of a spanning tree of `G` containing all edges in `E*` (Section 4,
`main.tex:347`). -/
noncomputable def mstCost : ℝ :=
  sInf { r : ℝ | ∃ T : SimpleGraph (Option V),
    I.IsConstrainedSpanningTree T ∧ r = T.edgeWeightSum I.sym2Cost }

/-- Restriction of `sym2Cost` to an induced vertex subset `U : Finset (Option V)`. -/
def subSym2Cost (U : Finset (Option V)) : Sym2 U → ℝ :=
  fun e => I.sym2Cost (e.map Subtype.val)

/-- Minimum cost of a spanning tree of `G[U]` containing all edges in `E'`. -/
noncomputable def mstSubtreeCost (U : Finset (Option V)) (E' : Finset (Sym2 V)) : ℝ :=
  sInf { r : ℝ | ∃ T : SimpleGraph U,
    IsConstrainedSubtree U E' T ∧ r = T.edgeWeightSum (I.subSym2Cost U) }

/-- Minimum cost `MST_T` of a spanning tree of `G[V_T]` containing all customer edges `E*_T` of
a canonical tour `seq` (Section 4, `main.tex:383`). -/
noncomputable def mstTourCost (seq : List (V × V)) : ℝ :=
  I.mstSubtreeCost (tourVertices seq) (tourEdgeSet seq)

/-- Lower bound `0` on the set of RPP tour costs. -/
theorem bddBelow_rppCosts :
    BddBelow { r : ℝ | ∃ w, I.IsRPPTour w ∧ r = walkCost I.cost w } :=
  ⟨0, by rintro r ⟨w, _, rfl⟩; exact walkCost_nonneg I.cost_nonneg w⟩

/-- Lower bound `0` on the set of valid CARP solution costs. -/
theorem bddBelow_carpCosts :
    BddBelow { r : ℝ | ∃ 𝒯, I.IsValidCARPSolution 𝒯 ∧ r = I.solCost 𝒯 } :=
  ⟨0, by rintro r ⟨𝒯, _, rfl⟩; exact I.solCost_nonneg 𝒯⟩

/-- Lower bound `0` on the set of constrained spanning tree costs. -/
theorem bddBelow_mstCosts :
    BddBelow { r : ℝ | ∃ T : SimpleGraph (Option V),
      I.IsConstrainedSpanningTree T ∧ r = T.edgeWeightSum I.sym2Cost } := by
  classical
  refine ⟨0, ?_⟩
  rintro r ⟨T, _, rfl⟩
  rw [T.edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e _ => I.sym2Cost_nonneg e

/-- Lower bound `0` on the set of constrained subtree costs. -/
theorem bddBelow_mstSubtreeCosts (U : Finset (Option V)) (E' : Finset (Sym2 V)) :
    BddBelow { r : ℝ | ∃ T : SimpleGraph U,
      IsConstrainedSubtree U E' T ∧ r = T.edgeWeightSum (I.subSym2Cost U) } := by
  classical
  refine ⟨0, ?_⟩
  rintro r ⟨T, _, rfl⟩
  rw [T.edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e _ => I.sym2Cost_nonneg (e.map Subtype.val)

/-- Every RPP tour has cost at least `I.optRPPCost`. -/
theorem optRPPCost_le {w : List (Option V)} (hw : I.IsRPPTour w) :
    I.optRPPCost ≤ walkCost I.cost w :=
  csInf_le I.bddBelow_rppCosts ⟨w, hw, rfl⟩

/-- Lower bound characterization for `I.optRPPCost`. -/
theorem le_optRPPCost {r : ℝ} {w₀ : List (Option V)} (hw₀ : I.IsRPPTour w₀)
    (hle : ∀ w, I.IsRPPTour w → r ≤ walkCost I.cost w) :
    r ≤ I.optRPPCost :=
  le_csInf ⟨walkCost I.cost w₀, w₀, hw₀, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hle w hw)

/-- Every valid CARP solution has cost at least `I.optCARPCost`. -/
theorem optCARPCost_le {𝒯 : List (List (Option V))} (h𝒯 : I.IsValidCARPSolution 𝒯) :
    I.optCARPCost ≤ I.solCost 𝒯 :=
  csInf_le I.bddBelow_carpCosts ⟨𝒯, h𝒯, rfl⟩

/-- Lower bound characterization for `I.optCARPCost`. -/
theorem le_optCARPCost {r : ℝ} {𝒯₀ : List (List (Option V))} (h𝒯₀ : I.IsValidCARPSolution 𝒯₀)
    (hle : ∀ 𝒯, I.IsValidCARPSolution 𝒯 → r ≤ I.solCost 𝒯) :
    r ≤ I.optCARPCost :=
  le_csInf ⟨I.solCost 𝒯₀, 𝒯₀, h𝒯₀, rfl⟩ (by rintro _ ⟨𝒯, h𝒯, rfl⟩; exact hle 𝒯 h𝒯)

/-- Every constrained spanning tree has cost at least `I.mstCost`. -/
theorem mstCost_le {T : SimpleGraph (Option V)} (hT : I.IsConstrainedSpanningTree T) :
    I.mstCost ≤ T.edgeWeightSum I.sym2Cost :=
  csInf_le I.bddBelow_mstCosts ⟨T, hT, rfl⟩

/-- Lower bound characterization for `I.mstCost`. -/
theorem le_mstCost {r : ℝ} {T₀ : SimpleGraph (Option V)} (hT₀ : I.IsConstrainedSpanningTree T₀)
    (hle : ∀ T, I.IsConstrainedSpanningTree T → r ≤ T.edgeWeightSum I.sym2Cost) :
    r ≤ I.mstCost :=
  le_csInf ⟨T₀.edgeWeightSum I.sym2Cost, T₀, hT₀, rfl⟩ (by rintro _ ⟨T, hT, rfl⟩; exact hle T hT)

/-- Every constrained spanning tree of `G[U]` has cost at least `I.mstSubtreeCost U E'`. -/
theorem mstSubtreeCost_le {U : Finset (Option V)} {E' : Finset (Sym2 V)}
    {T : SimpleGraph U} (hT : IsConstrainedSubtree U E' T) :
    I.mstSubtreeCost U E' ≤ T.edgeWeightSum (I.subSym2Cost U) :=
  csInf_le (I.bddBelow_mstSubtreeCosts U E') ⟨T, hT, rfl⟩

/-- Lower bound characterization for `I.mstSubtreeCost`. -/
theorem le_mstSubtreeCost {U : Finset (Option V)} {E' : Finset (Sym2 V)} {r : ℝ}
    {T₀ : SimpleGraph U} (hT₀ : IsConstrainedSubtree U E' T₀)
    (hle : ∀ T, IsConstrainedSubtree U E' T → r ≤ T.edgeWeightSum (I.subSym2Cost U)) :
    r ≤ I.mstSubtreeCost U E' :=
  le_csInf ⟨T₀.edgeWeightSum (I.subSym2Cost U), T₀, hT₀, rfl⟩
    (by rintro _ ⟨T, hT, rfl⟩; exact hle T hT)

/-- Evaluation of `subSym2Cost` on an unordered pair `s(x, y)` equals `I.cost x.1 y.1`. -/
theorem subSym2Cost_mk (U : Finset (Option V)) (x y : U) :
    I.subSym2Cost U s(x, y) = I.cost x.1 y.1 := by
  rfl

/-- Evaluation of `subSym2Cost` equals `I.sym2Cost` on the embedded edge `e.map Subtype.val`. -/
theorem subSym2Cost_map (U : Finset (Option V)) (e : Sym2 U) :
    I.subSym2Cost U e = I.sym2Cost (e.map Subtype.val) := by
  rfl

/-- Every constrained spanning tree of `G[V_T]` has cost at least `I.mstTourCost seq`. -/
theorem mstTourCost_le {seq : List (V × V)} {T : SimpleGraph (tourVertices seq)}
    (hT : IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) T) :
    I.mstTourCost seq ≤ T.edgeWeightSum (I.subSym2Cost (tourVertices seq)) :=
  I.mstSubtreeCost_le hT

/-- Lower bound characterization for `I.mstTourCost seq`. -/
theorem le_mstTourCost {seq : List (V × V)} {r : ℝ} {T₀ : SimpleGraph (tourVertices seq)}
    (hT₀ : IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) T₀)
    (hle : ∀ T, IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) T →
      r ≤ T.edgeWeightSum (I.subSym2Cost (tourVertices seq))) :
    r ≤ I.mstTourCost seq :=
  I.le_mstSubtreeCost hT₀ hle

/-- `I.optCARPCost` is nonnegative. -/
theorem optCARPCost_nonneg : 0 ≤ I.optCARPCost := by
  classical
  let seqs : List (List (Option V)) :=
    I.customers.toList.map fun e =>
      let u := e.out.1
      let w := e.out.2
      [none, some u, some w, none]
  have hne : { r : ℝ | ∃ 𝒯, I.IsValidCARPSolution 𝒯 ∧ r = I.solCost 𝒯 }.Nonempty := by
    refine ⟨I.solCost seqs, seqs, ?_, rfl⟩
    have hcust : ∀ e ∈ I.customers,
        I.tourCustomers [none, some e.out.1, some e.out.2, none] = {e} := by
      intro e he
      have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hcan : I.IsCanonicalTour [(e.out.1, e.out.2)] := by
        refine ⟨fun p hp => ?_, by simp⟩
        rw [List.mem_singleton.mp hp, hout]
        exact he
      have htp : tourOfPairs [(e.out.1, e.out.2)] = [none, some e.out.1, some e.out.2, none] := rfl
      rw [← htp, I.tourCustomers_tourOfPairs hcan, tourEdgeSet]
      simp [hout]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hT
      exact ⟨rfl, rfl⟩
    · intro T hT
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hT
      have he' : e ∈ I.customers := Finset.mem_toList.mp he
      rw [hcust e he', Finset.sum_singleton]
      exact I.demand_le_capacity e he'
    · intro e he
      refine ⟨[none, some e.out.1, some e.out.2, none],
        List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩, ?_⟩
      rw [hcust e he]
      exact Finset.mem_singleton_self e
    · rw [List.pairwise_map]
      have hnod : I.customers.toList.Nodup := Finset.nodup_toList I.customers
      have hsub : ∀ e ∈ I.customers.toList, e ∈ I.customers := fun e he => Finset.mem_toList.mp he
      generalize I.customers.toList = L at hnod hsub
      induction L with
      | nil => simp
      | cons e₁ rest ih =>
        rw [List.nodup_cons] at hnod
        rw [List.pairwise_cons]
        refine ⟨fun e₂ he₂ => ?_, ih hnod.2 (fun e he => hsub e (List.mem_cons_of_mem _ he))⟩
        rw [hcust e₁ (hsub e₁ List.mem_cons_self),
          hcust e₂ (hsub e₂ (List.mem_cons_of_mem _ he₂))]
        exact Finset.disjoint_singleton.mpr (fun heq => hnod.1 (heq ▸ he₂))
  exact le_csInf hne (fun r ⟨𝒯, _, hr⟩ => hr ▸ I.solCost_nonneg 𝒯)

end CARPInstance

end Papers.arxiv_2508_05471
