module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacey Jeffery, "Composing Quantum
   Algorithms", arXiv:2502.09240, https://arxiv.org/abs/2502.09240, DOI:
   https://doi.org/10.1145/3710795.3710801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electrical Networks, Effective Resistance, Commute Time, and Walk Vectors (Section 4)

This module formalizes the weighted-graph and electrical-network machinery from Section 4 of
Stacey Jeffery, *"Composing Quantum Algorithms"* (`arXiv:2502.09240`), built on the canonical
upstream carriers `SimpleGraph.WeightedGraph` and `Cslib.Probability.MarkovChain`:

- **Total weight `totalWeight G`** (`main.tex:485`): `𝒲(G) = ∑_{e ∈ E} w_e`.
- **Unit `st`-flow `UnitFlow G s t`** (`main.tex:486-492`): skew-symmetric, edge-supported,
  flow-conserving on `V \ {s, t}`, with unit source outflow at `s` and unit sink inflow at `t`.
- **Flow energy and effective resistance `effectiveResistance G s t`** (`main.tex:494`):
  `ℛ_{s,t}(G) = inf_θ ∑_{e ∈ E} θ(e)² / w_e`.
- **Weighted random walk `weightedWalk G` and Commute Time Theorem** (`eq:commute`,
  `main.tex:496-498`): `ℋ_{s,t}(G) + ℋ_{t,s}(G) = 2 𝒲(G) ℛ_{s,t}(G)`, proved unconditionally via
  the hitting-time harmonic potential and Thomson's principle.
- **Quantum walk star states and flow/weight Hilbert-space vectors** (`eq:qw-state`,
  `main.tex:543-548`): exact norms and orthogonality relations on `EuclideanSpace ℂ`.
- **Electric-network quantum walk complexity expression (`eq:elec`, `main.tex:541`)** together with
  a concrete counterexample and sharp repair for the unnormalized comparison remark at
  `main.tex:551`.
-/

public section

namespace Papers.arxiv_2502_09240

open Cslib Cslib.Probability Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Total weight, adjacency weights, and weighted degrees -/

/-- Oriented edge weight `w(u, v)`: equals `G.weight s(u, v)` if `G.graph.Adj u v` and `0`
otherwise. -/
noncomputable def adjWeight {V : Type*} (G : SimpleGraph.WeightedGraph V) (u v : V) : ℝ := by
  classical
  exact if G.graph.Adj u v then G.weight s(u, v) else 0

/-- `adjWeight G u v` equals `G.weight s(u, v)` on adjacent vertices. -/
theorem adjWeight_of_adj {V : Type*} {G : SimpleGraph.WeightedGraph V} {u v : V}
    (h : G.graph.Adj u v) : adjWeight G u v = G.weight s(u, v) := by
  classical
  simp only [adjWeight, h, ↓reduceIte]

/-- `adjWeight G u v` vanishes on non-adjacent vertices. -/
theorem adjWeight_of_not_adj {V : Type*} {G : SimpleGraph.WeightedGraph V} {u v : V}
    (h : ¬ G.graph.Adj u v) : adjWeight G u v = 0 := by
  classical
  simp only [adjWeight, h, ↓reduceIte]

/-- `adjWeight G u v` is nonnegative. -/
theorem adjWeight_nonneg {V : Type*} (G : SimpleGraph.WeightedGraph V) (u v : V) :
    0 ≤ adjWeight G u v := by
  classical
  simp only [adjWeight]
  split_ifs with h
  · exact (G.weight_pos h).le
  · exact le_rfl

/-- `adjWeight G u v` is symmetric. -/
theorem adjWeight_symm {V : Type*} (G : SimpleGraph.WeightedGraph V) (u v : V) :
    adjWeight G u v = adjWeight G v u := by
  classical
  simp only [adjWeight]
  have hadj : G.graph.Adj u v ↔ G.graph.Adj v u := G.graph.adj_comm u v
  by_cases h : G.graph.Adj u v
  · simp only [h, hadj.mp h, ↓reduceIte, Sym2.eq_swap]
  · simp only [h, mt hadj.mpr h, ↓reduceIte]

/-- `adjWeight G u v` is positive iff `G.graph.Adj u v`. -/
theorem adjWeight_pos_iff {V : Type*} (G : SimpleGraph.WeightedGraph V) (u v : V) :
    0 < adjWeight G u v ↔ G.graph.Adj u v := by
  classical
  simp only [adjWeight]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => G.weight_pos h⟩
  · exact ⟨fun hpos => absurd hpos (lt_irrefl 0), fun hadj => absurd hadj h⟩

/-- Weighted degree `d(u) = ∑_v w(u, v)` of a vertex `u` in a finite weighted graph. -/
noncomputable def weightedDegree {V : Type*} [Fintype V]
    (G : SimpleGraph.WeightedGraph V) (u : V) : ℝ :=
  ∑ v : V, adjWeight G u v

/-- **Total weight `𝒲(G) = ∑_{e ∈ E} w_e`** of a finite weighted undirected graph
(`main.tex:485`). -/
noncomputable def totalWeight {V : Type*} [Fintype V]
    (G : SimpleGraph.WeightedGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset, G.weight e

/-- Helper converting any symmetric edge-weighted double sum over `V × V` to twice the edge sum.
-/
private theorem sum_adj_eq_two_mul_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then f s(u, v) else 0) =
      2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then f s(u, v) else 0) =
      ∑ d : G.Dart, f d.edge := by
    have hprod : (∑ u : V, ∑ v : V, if G.Adj u v then f s(u, v) else 0) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
          f s(p.1, p.2) := by
      have hpair : (∑ p : V × V, if G.Adj p.1 p.2 then f s(p.1, p.2) else 0) =
          ∑ u : V, ∑ v : V, if G.Adj u v then f s(u, v) else 0 :=
        Fintype.sum_prod_type fun p : V × V => if G.Adj p.1 p.2 then f s(p.1, p.2) else 0
      rw [← hpair, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hprod]
    refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg SimpleGraph.Dart.toProd h
    · intro d _
      exact ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩
    · intro p _; rfl
  have h2 : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    have hfiber : ∀ e ∈ G.edgeFinset,
        (Finset.univ.filter fun d : G.Dart => d.edge = e).card = 2 := fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := G.ne_of_adj huv
        have hpair : (Finset.univ.filter fun d : G.Dart => d.edge = s(u, v)) =
            {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; ext <;> assumption
            · right; ext <;> assumption
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
        rw [hpair, Finset.card_pair]
        intro h
        exact hne (congrArg (fun d : G.Dart => d.fst) h)
    have hsum_eq : ∑ d : G.Dart, f d.edge =
        ∑ e ∈ G.edgeFinset,
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.edge = e), f e := by
      have hmap : ∀ d : G.Dart, d.edge ∈ G.edgeFinset := fun d =>
        SimpleGraph.mem_edgeFinset.mpr d.adj
      rw [← Finset.sum_fiberwise_of_maps_to (fun d _ => hmap d)]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_const, hfiber e he, nsmul_eq_mul]
    ring
  rw [h1, h2]

/-- Handshaking identity: the double sum of oriented adjacency weights equals `2 · 𝒲(G)`. -/
theorem sum_adjWeight_eq_two_mul_totalWeight {V : Type*} [Fintype V]
    (G : SimpleGraph.WeightedGraph V) :
    ∑ u : V, ∑ v : V, adjWeight G u v = 2 * totalWeight G := by
  classical
  simpa only [adjWeight, totalWeight] using sum_adj_eq_two_mul_edgeFinset G.graph G.weight

/-- Every vertex of a nontrivial connected weighted graph has strictly positive weighted degree. -/
theorem weightedDegree_pos {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (u : V) : 0 < weightedDegree G u := by
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨p⟩ := G.connected u w
  cases p with
  | nil => exact absurd rfl hwu
  | @cons _ v _ huv _ =>
    have hle : adjWeight G u v ≤ weightedDegree G u :=
      Finset.single_le_sum (fun x _ => adjWeight_nonneg G u x) (Finset.mem_univ v)
    exact lt_of_lt_of_le ((adjWeight_pos_iff G u v).mpr huv) hle

/-- The total weight of a nontrivial connected weighted graph is strictly positive. -/
theorem totalWeight_pos {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) : 0 < totalWeight G := by
  have hsum : 0 < ∑ u : V, weightedDegree G u :=
    Finset.sum_pos (fun u _ => weightedDegree_pos G u) Finset.univ_nonempty
  have h2 : ∑ u : V, weightedDegree G u = 2 * totalWeight G :=
    sum_adjWeight_eq_two_mul_totalWeight G
  linarith

/-- Total weight is nonnegative on every finite weighted graph. -/
theorem totalWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph.WeightedGraph V) :
    0 ≤ totalWeight G := by
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, adjWeight G u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => adjWeight_nonneg G u v
  have h2 := sum_adjWeight_eq_two_mul_totalWeight G
  linarith

/-! ### Unit `st`-flows and effective resistance (`main.tex:486-495`) -/

/-- A **unit `st`-flow** on a finite weighted undirected graph `G` (`main.tex:486-492`). -/
@[ext]
structure UnitFlow {V : Type*} [Fintype V] (G : SimpleGraph.WeightedGraph V) (s t : V) where
  /-- Flow value `θ(u, v)` along directed pair `(u, v)`. -/
  val : V → V → ℝ
  /-- Antisymmetry: `θ(u, v) = -θ(v, u)`. -/
  skew : ∀ u v, val u v = -val v u
  /-- Edge support: `θ(u, v) = 0` whenever `{u, v} ∉ E`. -/
  support : ∀ u v, ¬ G.graph.Adj u v → val u v = 0
  /-- Flow conservation at every interior vertex `u ∉ {s, t}`. -/
  conservation : ∀ u, u ≠ s → u ≠ t → ∑ v : V, val u v = 0
  /-- Unit net outflow at source `s`. -/
  source : ∑ v : V, val s v = 1
  /-- Unit net inflow at terminal `t`. -/
  sink : ∑ v : V, val v t = 1

/-- Well-defined squared flow `θ(e)²` on undirected edges `e ∈ Sym2 V` (`main.tex:494`). -/
def UnitFlow.edgeSq {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (θ.val u v) ^ 2, fun u v => by dsimp only; rw [θ.skew u v, neg_sq]⟩

/-- The energy `∑_{e ∈ E} θ(e)² / w_e` of a unit `st`-flow `θ` (`main.tex:494`). -/
noncomputable def flowEnergy {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if G.graph.Adj u v then (θ.val u v) ^ 2 / G.weight s(u, v) else 0

/-- Directed-pair half-sum formula for flow energy. -/
theorem flowEnergy_eq_half_sum {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) [DecidableRel G.graph.Adj] :
    flowEnergy θ = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.graph.Adj u v then (θ.val u v) ^ 2 / G.weight s(u, v) else 0 := by
  simp only [flowEnergy]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.graph.Adj u v <;> simp [h]

/-- Flow energy equals the undirected edge sum `∑_{e ∈ E} θ(e)² / w_e`. -/
theorem flowEnergy_eq_edgeSum {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) [DecidableRel G.graph.Adj] :
    flowEnergy θ = ∑ e ∈ G.graph.edgeFinset, θ.edgeSq e / G.weight e := by
  have h := sum_adj_eq_two_mul_edgeFinset G.graph (fun e => θ.edgeSq e / G.weight e)
  have hEq :
      flowEnergy θ =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if G.graph.Adj u v then θ.edgeSq s(u, v) / G.weight s(u, v) else 0 := by
    simp only [flowEnergy]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.graph.Adj u v <;> simp [hadj, UnitFlow.edgeSq]
  rw [hEq, h]
  ring

/-- Every unit `st`-flow has nonnegative energy. -/
theorem flowEnergy_nonneg {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) : 0 ≤ flowEnergy θ := by
  classical
  simp only [flowEnergy]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs with h
  · exact div_nonneg (sq_nonneg _) (G.weight_pos h).le
  · exact le_rfl

/-- **Effective resistance `ℛ_{s,t}(G) = min_θ ∑_{e ∈ E} θ(e)² / w_e`** (`main.tex:494`). -/
noncomputable def effectiveResistance {V : Type*} [Fintype V]
    (G : SimpleGraph.WeightedGraph V) (s t : V) : ℝ :=
  sInf { r : ℝ | ∃ θ : UnitFlow G s t, flowEnergy θ = r }

/-- Every unit `st`-flow upper bounds the effective resistance. -/
theorem effectiveResistance_le_flowEnergy {V : Type*} [Fintype V]
    {G : SimpleGraph.WeightedGraph V} {s t : V} (θ : UnitFlow G s t) :
    effectiveResistance G s t ≤ flowEnergy θ :=
  csInf_le ⟨0, fun _ ⟨η, hη⟩ => hη ▸ flowEnergy_nonneg η⟩ ⟨θ, rfl⟩

/-! ### Weighted random walk, Thomson's principle, and Commute Time Theorem (`eq:commute`) -/

/-- The weighted random walk Markov chain on a nontrivial finite connected weighted graph `G`,
stepping from `u` to `v` with probability `w(u, v) / d(u)` (`main.tex:495-498`). -/
noncomputable def weightedWalk {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) : MarkovChain V where
  step u := PMF.ofFintype (fun v => ENNReal.ofReal (adjWeight G u v / weightedDegree G u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ =>
      div_nonneg (adjWeight_nonneg G u v) (weightedDegree_pos G u).le)]
    rw [← Finset.sum_div]
    change ENNReal.ofReal (weightedDegree G u / weightedDegree G u) = 1
    rw [div_self (weightedDegree_pos G u).ne', ENNReal.ofReal_one])

/-- Transition probability of `weightedWalk G` from `u` to `v`. -/
theorem weightedWalk_apply {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (u v : V) :
    weightedWalk G u v = ENNReal.ofReal (adjWeight G u v / weightedDegree G u) := by
  simp [weightedWalk]

/-- Every hitting time of `weightedWalk G` is finite (since `G` is connected). -/
theorem hittingTime_weightedWalk_ne_top {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (t u : V) :
    MarkovChain.hittingTime (weightedWalk G) t u ≠ ⊤ := by
  refine MarkovChain.hittingTime_ne_top (S := Set.univ) (fun _ _ _ _ => Set.mem_univ _)
    (fun y _ => ?_) (Set.mem_univ u)
  obtain ⟨p⟩ := G.connected y t
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hab _ ih =>
    refine Relation.ReflTransGen.head ?_ (ih (Set.mem_univ _))
    rw [weightedWalk_apply]
    have hpos : 0 < adjWeight G a b / weightedDegree G a :=
      div_pos ((adjWeight_pos_iff G a b).mpr hab) (weightedDegree_pos G a)
    exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Expected hitting time `ℋ_{s,t}(G)` from `s` to `t` as a real number (`main.tex:495`). -/
noncomputable def hittingTimeReal {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (s t : V) : ℝ := by
  classical
  exact (MarkovChain.hittingTime (weightedWalk G) t s).toReal

/-- Harmonic equation for hitting times: for `u ≠ t`,
`∑_v w(u, v) * (h_t(u) - h_t(v)) = d(u)`. -/
private theorem laplacian_hittingTime_ne {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) {t u : V} (hut : u ≠ t) :
    ∑ v : V, adjWeight G u v * (hittingTimeReal G u t - hittingTimeReal G v t) =
      weightedDegree G u := by
  classical
  have heq := MarkovChain.hittingTime_eq_of_ne (P := weightedWalk G) hut
  have hfin_sum : ∑ v : V, weightedWalk G u v * MarkovChain.hittingTime (weightedWalk G) t v ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun v _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hittingTime_weightedWalk_ne_top G t v)
  have hreal : hittingTimeReal G u t =
      1 + ∑ v : V, (adjWeight G u v / weightedDegree G u) * hittingTimeReal G v t := by
    simp only [hittingTimeReal]
    rw [heq, ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun v _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hittingTime_weightedWalk_ne_top G t v))]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ENNReal.toReal_mul, weightedWalk_apply,
      ENNReal.toReal_ofReal (div_nonneg (adjWeight_nonneg G u v) (weightedDegree_pos G u).le)]
  have hd_pos : 0 < weightedDegree G u := weightedDegree_pos G u
  have hmul : weightedDegree G u * hittingTimeReal G u t =
      weightedDegree G u + ∑ v : V, adjWeight G u v * hittingTimeReal G v t := by
    have h := congrArg (weightedDegree G u * ·) hreal
    rw [mul_add, mul_one, Finset.mul_sum] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by
      have hd0 : weightedDegree G u ≠ 0 := hd_pos.ne'
      field_simp
  have hsub : ∑ v : V, adjWeight G u v * (hittingTimeReal G u t - hittingTimeReal G v t) =
      weightedDegree G u * hittingTimeReal G u t -
        ∑ v : V, adjWeight G u v * hittingTimeReal G v t := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weightedDegree]
  linarith

/-- Sum of weighted graph Laplacian values over all vertices is zero. -/
private theorem sum_laplacian_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph.WeightedGraph V) (φ : V → ℝ) :
    ∑ u : V, ∑ v : V, adjWeight G u v * (φ u - φ v) = 0 := by
  have h1 : ∑ u : V, ∑ v : V, adjWeight G u v * (φ u - φ v) =
      (∑ u : V, ∑ v : V, adjWeight G u v * φ u) - ∑ u : V, ∑ v : V, adjWeight G u v * φ v := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ u : V, ∑ v : V, adjWeight G u v * φ v =
      ∑ u : V, ∑ v : V, adjWeight G u v * φ u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [adjWeight_symm]
  linarith

/-- Laplacian of `h_t` at the target `t`: equals `d(t) - 2 𝒲(G)`. -/
private theorem laplacian_hittingTime_self {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (t : V) :
    ∑ v : V, adjWeight G t v * (hittingTimeReal G t t - hittingTimeReal G v t) =
      weightedDegree G t - 2 * totalWeight G := by
  classical
  have h0 := sum_laplacian_eq_zero G (fun u => hittingTimeReal G u t)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at h0
  have herase :
      ∑ u ∈ Finset.univ.erase t,
        ∑ v : V, adjWeight G u v * (hittingTimeReal G u t - hittingTimeReal G v t) =
      ∑ u ∈ Finset.univ.erase t, weightedDegree G u := by
    refine Finset.sum_congr rfl fun u hu => laplacian_hittingTime_ne G (Finset.ne_of_mem_erase hu)
  have htot : weightedDegree G t + ∑ u ∈ Finset.univ.erase t, weightedDegree G u =
      2 * totalWeight G := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    exact sum_adjWeight_eq_two_mul_totalWeight G
  linarith

/-- The harmonic potential `φ(u) = (ℋ_{u,t}(G) - ℋ_{u,s}(G)) / (2 𝒲(G))` generating the optimal
unit `st`-flow. -/
private noncomputable def harmonicPotential {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (s t : V) (u : V) : ℝ :=
  (hittingTimeReal G u t - hittingTimeReal G u s) / (2 * totalWeight G)

/-- Algebraic factorization of the weighted Laplacian of `harmonicPotential`. -/
private theorem sum_harmonicPotential_diff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) (s t u : V) :
    ∑ v : V, adjWeight G u v * (harmonicPotential G s t u - harmonicPotential G s t v) =
      ((∑ v : V, adjWeight G u v * (hittingTimeReal G u t - hittingTimeReal G v t)) -
        (∑ v : V, adjWeight G u v * (hittingTimeReal G u s - hittingTimeReal G v s))) /
        (2 * totalWeight G) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [harmonicPotential]
  ring

/-- The canonical harmonic unit `st`-flow `θ*(u, v) = w(u, v) (φ(u) - φ(v))` constructed from
hitting times. -/
noncomputable def harmonicFlow {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) {s t : V} (hst : s ≠ t) : UnitFlow G s t where
  val u v := adjWeight G u v * (harmonicPotential G s t u - harmonicPotential G s t v)
  skew u v := by rw [adjWeight_symm]; ring
  support u v h := by
    classical
    simp [adjWeight, h]
  conservation u hus hut := by
    rw [sum_harmonicPotential_diff, laplacian_hittingTime_ne G hut,
      laplacian_hittingTime_ne G hus, sub_self, zero_div]
  source := by
    have hW0 : totalWeight G ≠ 0 := (totalWeight_pos G).ne'
    rw [sum_harmonicPotential_diff, laplacian_hittingTime_ne G hst,
      laplacian_hittingTime_self G s]
    field_simp
    ring
  sink := by
    have hW0 : totalWeight G ≠ 0 := (totalWeight_pos G).ne'
    have hneg :
        ∑ v : V, adjWeight G v t * (harmonicPotential G s t v - harmonicPotential G s t t) =
          -(∑ v : V,
            adjWeight G t v * (harmonicPotential G s t t - harmonicPotential G s t v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [adjWeight_symm G v t]
      ring
    rw [hneg, sum_harmonicPotential_diff, laplacian_hittingTime_self G t,
      laplacian_hittingTime_ne G hst.symm]
    field_simp
    ring

/-- **Thomson's Principle**: the harmonic flow `harmonicFlow G hst` minimizes `flowEnergy` over all
unit `st`-flows, attaining `effectiveResistance G s t = flowEnergy (harmonicFlow G hst)`. -/
theorem thomson_principle {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) {s t : V} (hst : s ≠ t) :
    effectiveResistance G s t = flowEnergy (harmonicFlow G hst) ∧
    ∀ θ : UnitFlow G s t, flowEnergy (harmonicFlow G hst) ≤ flowEnergy θ := by
  classical
  set θ₀ := harmonicFlow G hst
  set φ := harmonicPotential G s t
  have hle : ∀ θ : UnitFlow G s t, flowEnergy θ₀ ≤ flowEnergy θ := fun θ => by
    let δ : V → V → ℝ := fun u v => θ.val u v - θ₀.val u v
    have hδ_skew : ∀ u v, δ u v = -δ v u := fun u v => by
      simp only [δ, θ.skew u v, θ₀.skew u v]; ring
    have hδ_div : ∀ u : V, ∑ v : V, δ u v = 0 := fun u => by
      simp only [δ, Finset.sum_sub_distrib]
      by_cases hus : u = s
      · subst hus; rw [θ.source, θ₀.source, sub_self]
      · by_cases hut : u = t
        · subst hut
          have h1 : ∑ v : V, θ.val u v = -1 := by
            have := θ.sink
            simp_rw [θ.skew u]
            rw [Finset.sum_neg_distrib, this]
          have h2 : ∑ v : V, θ₀.val u v = -1 := by
            have := θ₀.sink
            simp_rw [θ₀.skew u]
            rw [Finset.sum_neg_distrib, this]
          linarith
        · rw [θ.conservation u hus hut, θ₀.conservation u hus hut, sub_self]
    have hcross :
        ∑ u : V, ∑ v : V,
          (if G.graph.Adj u v then θ₀.val u v * δ u v / G.weight s(u, v) else 0) = 0 := by
      have hterm : ∀ u v : V,
          (if G.graph.Adj u v then θ₀.val u v * δ u v / G.weight s(u, v) else 0) =
            (φ u - φ v) * δ u v := fun u v => by
        by_cases hadj : G.graph.Adj u v
        · have hw : G.weight s(u, v) ≠ 0 := (G.weight_pos hadj).ne'
          simp only [hadj, ↓reduceIte, θ₀, harmonicFlow, adjWeight, φ]
          field_simp
        · simp only [hadj, ↓reduceIte, δ, θ.support u v hadj, θ₀.support u v hadj, sub_self,
            mul_zero]
      simp_rw [hterm, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ u : V, ∑ v : V, φ u * δ u v = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [← Finset.mul_sum, hδ_div u, mul_zero]
      have hB : ∑ u : V, ∑ v : V, φ v * δ u v = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hsum : ∑ u : V, φ v * δ u v = -(φ v * ∑ u : V, δ v u) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => by rw [hδ_skew u v]; ring
        rw [hsum, hδ_div v, mul_zero, neg_zero]
      linarith
    have hdiff :
        flowEnergy θ - flowEnergy θ₀ =
          (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
            (if G.graph.Adj u v then (δ u v) ^ 2 / G.weight s(u, v) else 0) := by
      simp only [flowEnergy]
      have hexp :
          ∑ u : V, ∑ v : V,
            (if G.graph.Adj u v then (θ.val u v) ^ 2 / G.weight s(u, v) else 0) -
          ∑ u : V, ∑ v : V,
            (if G.graph.Adj u v then (θ₀.val u v) ^ 2 / G.weight s(u, v) else 0) =
          (∑ u : V, ∑ v : V,
            (if G.graph.Adj u v then (δ u v) ^ 2 / G.weight s(u, v) else 0)) +
          2 * ∑ u : V, ∑ v : V,
            (if G.graph.Adj u v then θ₀.val u v * δ u v / G.weight s(u, v) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · simp only [δ]; ring
        · ring
      rw [← mul_sub, hexp, hcross, mul_zero, add_zero]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (if G.graph.Adj u v then (δ u v) ^ 2 / G.weight s(u, v) else 0) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
      split_ifs with h
      · exact div_nonneg (sq_nonneg _) (G.weight_pos h).le
      · exact le_rfl
    linarith
  refine ⟨le_antisymm (effectiveResistance_le_flowEnergy θ₀) ?_, hle⟩
  exact le_csInf ⟨flowEnergy θ₀, θ₀, rfl⟩ fun r ⟨θ, hθ⟩ => hθ ▸ hle θ

/-- **Chandra–Raghavan–Ruzzo–Smolensky–Tiwari Commute Time Theorem (`eq:commute`,
`main.tex:497`)**: for any finite connected weighted graph `G` and distinct vertices `s ≠ t`,
`ℋ_{s,t}(G) + ℋ_{t,s}(G) = 2 𝒲(G) ℛ_{s,t}(G)`. -/
theorem commute_time_eq {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) {s t : V} (hst : s ≠ t) :
    hittingTimeReal G s t + hittingTimeReal G t s =
      2 * totalWeight G * effectiveResistance G s t := by
  classical
  rw [(thomson_principle G hst).1]
  set θ₀ := harmonicFlow G hst
  set φ := harmonicPotential G s t
  have henergy : flowEnergy θ₀ = φ s - φ t := by
    simp only [flowEnergy]
    have hterm : ∀ u v : V,
        (if G.graph.Adj u v then (θ₀.val u v) ^ 2 / G.weight s(u, v) else 0) =
          (φ u - φ v) * θ₀.val u v := fun u v => by
      by_cases hadj : G.graph.Adj u v
      · have hw : G.weight s(u, v) ≠ 0 := (G.weight_pos hadj).ne'
        simp only [hadj, ↓reduceIte, θ₀, harmonicFlow, adjWeight, φ]
        field_simp
      · simp only [hadj, ↓reduceIte, θ₀.support u v hadj, mul_zero]
    simp_rw [hterm, sub_mul, Finset.sum_sub_distrib]
    have hsym : ∑ u : V, ∑ v : V, φ v * θ₀.val u v = -(∑ u : V, ∑ v : V, φ u * θ₀.val u v) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by rw [θ₀.skew v u]; ring
    rw [hsym]
    have hsum_u : ∑ u : V, ∑ v : V, φ u * θ₀.val u v = φ s - φ t := by
      have hfactor : ∀ u : V, ∑ v : V, φ u * θ₀.val u v = φ u * ∑ v : V, θ₀.val u v := fun u =>
        (Finset.mul_sum _ _ _).symm
      simp_rw [hfactor]
      have hterm_u : ∀ u : V, φ u * ∑ v : V, θ₀.val u v =
          if u = s then φ s else if u = t then -φ t else 0 := fun u => by
        by_cases hus : u = s
        · subst hus; simp [θ₀.source]
        · by_cases hut : u = t
          · subst hut
            have hsink : ∑ v : V, θ₀.val u v = -1 := by
              have := θ₀.sink
              simp_rw [θ₀.skew u]
              rw [Finset.sum_neg_distrib, this]
            simp [hus, hsink]
          · simp [hus, hut, θ₀.conservation u hus hut]
      simp_rw [hterm_u]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      simp only [↓reduceIte]
      have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
      rw [← Finset.add_sum_erase _ _ ht_mem]
      simp only [hst.symm, ↓reduceIte]
      have hrest : ∑ u ∈ (Finset.univ.erase s).erase t,
          (if u = s then φ s else if u = t then -φ t else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hut : u ≠ t := Finset.ne_of_mem_erase hu
        have hus : u ≠ s := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        simp [hus, hut]
      rw [hrest, add_zero]
      ring
    linarith
  rw [henergy]
  have hss : hittingTimeReal G s s = 0 := by
    simp only [hittingTimeReal, MarkovChain.hittingTime_self, ENNReal.toReal_zero]
  have htt : hittingTimeReal G t t = 0 := by
    simp only [hittingTimeReal, MarkovChain.hittingTime_self, ENNReal.toReal_zero]
  have hW0 : totalWeight G ≠ 0 := (totalWeight_pos G).ne'
  simp only [φ, harmonicPotential, hss, htt, sub_zero, zero_sub]
  field_simp
  ring

/-- Effective resistance is always nonnegative on a nontrivial connected weighted graph. -/
theorem effectiveResistance_nonneg {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph.WeightedGraph V) {s t : V} (hst : s ≠ t) :
    0 ≤ effectiveResistance G s t := by
  rw [(thomson_principle G hst).1]
  exact flowEnergy_nonneg _

/-! ### Quantum walk star states and flow/weight vectors (`eq:qw-state`, `main.tex:543-548`) -/

/-- The quantum walk vertex star state `∑_{v ∈ V} √w_{u,v} e_{u,v} + √w_{u,∅} e_{u,∅}`
(`eq:qw-state`, `main.tex:545`). -/
noncomputable def starState {V : Type*} (G : SimpleGraph.WeightedGraph V)
    (wBdry : V → ℝ) (u : V) : EuclideanSpace ℂ (V × Option V) := by
  classical
  exact WithLp.toLp 2 fun p =>
    if p.1 = u then
      match p.2 with
      | some v => ((Real.sqrt (adjWeight G u v) : ℝ) : ℂ)
      | none => ((Real.sqrt (wBdry u) : ℝ) : ℂ)
    else 0

/-- The squared norm of `starState G wBdry u` equals `weightedDegree G u + wBdry u`. -/
theorem norm_sq_starState {V : Type*} [Fintype V] (G : SimpleGraph.WeightedGraph V)
    {wBdry : V → ℝ} (hw : ∀ u, 0 ≤ wBdry u) (u : V) :
    ‖starState G wBdry u‖ ^ 2 = weightedDegree G u + wBdry u := by
  classical
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · rw [Fintype.sum_option]
    simp only [starState, PiLp.toLp_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hw u), weightedDegree]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ => Real.sq_sqrt (adjWeight_nonneg G u v)
  · intro u' _ hne
    refine Finset.sum_eq_zero fun o _ => by simp [starState, hne]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- The edge-only star vector `∑_{v ∈ V} √w_{u,v} e_{u,v}` on `V × V`. -/
noncomputable def starEdgeVector {V : Type*} (G : SimpleGraph.WeightedGraph V) (u : V) :
    EuclideanSpace ℂ (V × V) := by
  classical
  exact WithLp.toLp 2 fun p => if p.1 = u then ((Real.sqrt (adjWeight G u p.2) : ℝ) : ℂ) else 0

/-- The symmetric weight vector `∑_{u,v} √w_{u,v} e_{u,v}` encoding total weight `2 𝒲(G)`. -/
noncomputable def weightVector {V : Type*} (G : SimpleGraph.WeightedGraph V) :
    EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 fun p => ((Real.sqrt (adjWeight G p.1 p.2) : ℝ) : ℂ)

/-- The antisymmetric flow vector `∑_{u ~ v} (θ(u,v) / √w_{u,v}) e_{u,v}` encoding energy
`2 ℰ_G(θ)`. -/
noncomputable def flowVector {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) : EuclideanSpace ℂ (V × V) := by
  classical
  exact WithLp.toLp 2 fun p =>
    if G.graph.Adj p.1 p.2 then ((θ.val p.1 p.2 / Real.sqrt (G.weight s(p.1, p.2)) : ℝ) : ℂ) else 0

/-- Squared norm of the weight vector equals `2 𝒲(G)`. -/
theorem norm_sq_weightVector {V : Type*} [Fintype V] (G : SimpleGraph.WeightedGraph V) :
    ‖weightVector G‖ ^ 2 = 2 * totalWeight G := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← sum_adjWeight_eq_two_mul_totalWeight]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [weightVector, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (adjWeight_nonneg G u v)

/-- Squared norm of the flow vector equals `2 ℰ_G(θ)`. -/
theorem norm_sq_flowVector {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V} {s t : V}
    (θ : UnitFlow G s t) :
    ‖flowVector θ‖ ^ 2 = 2 * flowEnergy θ := by
  classical
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [flowEnergy]
  have hhalf : 2 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.graph.Adj u v then (θ.val u v) ^ 2 / G.weight s(u, v) else 0) =
      ∑ u : V, ∑ v : V, if G.graph.Adj u v then (θ.val u v) ^ 2 / G.weight s(u, v) else 0 := by
    ring
  rw [hhalf]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [flowVector, PiLp.toLp_apply]
  split_ifs with h
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (G.weight_pos h).le]
  · simp

/-- Inner product of a vertex star vector with a unit `st`-flow vector equals `1` at `s`, `-1` at
`t`, and `0` at every interior vertex `u ∉ {s, t}` (`main.tex:543-548`). -/
theorem inner_starEdgeVector_flowVector {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V}
    {s t : V} (θ : UnitFlow G s t) :
    inner ℂ (starEdgeVector G s) (flowVector θ) = 1 ∧
    inner ℂ (starEdgeVector G t) (flowVector θ) = -1 ∧
    ∀ u : V, u ≠ s → u ≠ t → inner ℂ (starEdgeVector G u) (flowVector θ) = 0 := by
  classical
  have hgeneral : ∀ u : V,
      inner ℂ (starEdgeVector G u) (flowVector θ) = ((∑ v : V, θ.val u v : ℝ) : ℂ) := fun u => by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      change (flowVector θ).ofLp (u, v) * starRingEnd ℂ ((starEdgeVector G u).ofLp (u, v)) = _
      by_cases hadj : G.graph.Adj u v
      · have hpos : 0 < Real.sqrt (G.weight s(u, v)) := Real.sqrt_pos.mpr (G.weight_pos hadj)
        simp only [flowVector, starEdgeVector, PiLp.toLp_apply, hadj, adjWeight, ↓reduceIte,
          Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
      · simp [flowVector, hadj, θ.support u v hadj]
    · intro u' _ hne
      refine Finset.sum_eq_zero fun v _ => ?_
      change (flowVector θ).ofLp (u', v) * starRingEnd ℂ ((starEdgeVector G u).ofLp (u', v)) = 0
      simp [starEdgeVector, hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  refine ⟨?_, ?_, ?_⟩
  · rw [hgeneral s, θ.source]; simp
  · have hsink : ∑ v : V, θ.val t v = -1 := by
      have := θ.sink
      simp_rw [θ.skew t]
      rw [Finset.sum_neg_distrib, this]
    rw [hgeneral t, hsink]; simp
  · intro u hus hut
    rw [hgeneral u, θ.conservation u hus hut]; simp

/-- The symmetric weight vector and every antisymmetric flow vector are orthogonal. -/
theorem inner_weightVector_flowVector {V : Type*} [Fintype V] {G : SimpleGraph.WeightedGraph V}
    {s t : V} (θ : UnitFlow G s t) :
    inner ℂ (weightVector G) (flowVector θ) = 0 := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hterm : ∀ u v : V,
      inner ℂ ((weightVector G).ofLp (u, v)) ((flowVector θ).ofLp (u, v)) = (θ.val u v : ℂ) := by
    intro u v
    change (flowVector θ).ofLp (u, v) * starRingEnd ℂ ((weightVector G).ofLp (u, v)) = _
    by_cases hadj : G.graph.Adj u v
    · have hpos : 0 < Real.sqrt (G.weight s(u, v)) := Real.sqrt_pos.mpr (G.weight_pos hadj)
      simp only [flowVector, weightVector, PiLp.toLp_apply, hadj, adjWeight, ↓reduceIte,
        Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
    · simp [flowVector, hadj, θ.support u v hadj]
  simp_rw [hterm, ← Complex.ofReal_sum]
  have hskew : ∑ u : V, ∑ v : V, θ.val u v = 0 := by
    have h1 : ∑ u : V, ∑ v : V, θ.val u v = -(∑ u : V, ∑ v : V, θ.val u v) := by
      calc
        ∑ u : V, ∑ v : V, θ.val u v = ∑ u : V, ∑ v : V, (-θ.val v u) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => θ.skew u v
        _ = -(∑ u : V, ∑ v : V, θ.val v u) := by simp [Finset.sum_neg_distrib]
        _ = -(∑ u : V, ∑ v : V, θ.val u v) := by rw [Finset.sum_comm]
    linarith
  simp [hskew]

/-! ### Electric network walk complexity (`eq:elec`) and comparison remark (`main.tex:551`) -/

/-- **Electric-network quantum walk complexity expression (`eq:elec`, `main.tex:541`)**:
`√( (max_{f(x) = 0} 𝒲(G_x)) · (max_{f(x) = 1} ℛ_{s,t}(G_x)) )`. -/
noncomputable def electricWalkComplexity {X V : Type*} [Fintype X] [Fintype V]
    (G : X → SimpleGraph.WeightedGraph V) (f : X → Bool)
    (h0 : (Finset.univ.filter fun x : X => f x = false).Nonempty)
    (h1 : (Finset.univ.filter fun x : X => f x = true).Nonempty)
    (s t : V) : ℝ :=
  Real.sqrt
    (((Finset.univ.filter fun x : X => f x = false).sup' h0 fun x => totalWeight (G x)) *
     ((Finset.univ.filter fun x : X => f x = true).sup' h1 fun x =>
       effectiveResistance (G x) s t))

/-- Upper bound on `electricWalkComplexity` from uniform rejecting weight and accepting resistance
bounds. -/
theorem electricWalkComplexity_le_of_bounds {X V : Type*} [Fintype X] [Fintype V] [Nontrivial V]
    (G : X → SimpleGraph.WeightedGraph V) (f : X → Bool)
    (h0 : (Finset.univ.filter fun x : X => f x = false).Nonempty)
    (h1 : (Finset.univ.filter fun x : X => f x = true).Nonempty)
    {s t : V} (hst : s ≠ t) {W R : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ x, f x = false → totalWeight (G x) ≤ W)
    (hR : ∀ x, f x = true → effectiveResistance (G x) s t ≤ R) :
    electricWalkComplexity G f h0 h1 s t ≤ Real.sqrt (W * R) := by
  have hW_sup :
      ((Finset.univ.filter fun x : X => f x = false).sup' h0 fun x => totalWeight (G x)) ≤ W :=
    Finset.sup'_le _ _ fun x hx => hW x (Finset.mem_filter.mp hx).2
  have hR_sup :
      ((Finset.univ.filter fun x : X => f x = true).sup' h1 fun x =>
        effectiveResistance (G x) s t) ≤ R :=
    Finset.sup'_le _ _ fun x hx => hR x (Finset.mem_filter.mp hx).2
  have hR_nn :
      0 ≤ (Finset.univ.filter fun x : X => f x = true).sup' h1 fun x =>
        effectiveResistance (G x) s t := by
    obtain ⟨x₁, hx₁⟩ := h1
    exact (effectiveResistance_nonneg (G x₁) hst).trans
      (Finset.le_sup' (f := fun x => effectiveResistance (G x) s t) hx₁)
  rw [electricWalkComplexity]
  exact Real.sqrt_le_sqrt (mul_le_mul hW_sup hR_sup hR_nn hW0)

/-- Two-vertex single-edge weighted graph `K₂` with positive weight `c > 0`. -/
private def singleEdgeK2 (c : ℝ) (hc : 0 < c) : SimpleGraph.WeightedGraph (Fin 2) where
  graph := ⊤
  weight := fun _ => c
  weight_pos := fun _ _ _ => hc
  connected := SimpleGraph.connected_top

private theorem totalWeight_singleEdgeK2 (c : ℝ) (hc : 0 < c) :
    totalWeight (singleEdgeK2 c hc) = c := by
  have h2 := sum_adjWeight_eq_two_mul_totalWeight (singleEdgeK2 c hc)
  have hsum : ∑ u : Fin 2, ∑ v : Fin 2, adjWeight (singleEdgeK2 c hc) u v = 2 * c := by
    simp only [Fin.sum_univ_two, adjWeight, singleEdgeK2, SimpleGraph.top_adj]
    norm_num
    ring
  linarith

private theorem effectiveResistance_singleEdgeK2 (c : ℝ) (hc : 0 < c) :
    effectiveResistance (singleEdgeK2 c hc) 0 1 = c⁻¹ := by
  classical
  have hne : (0 : Fin 2) ≠ 1 := by decide
  let θ : UnitFlow (singleEdgeK2 c hc) 0 1 :=
    { val := fun u v => if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 0 then -1 else 0
      skew := fun u v => by fin_cases u <;> fin_cases v <;> norm_num
      support := fun u v h => by
        fin_cases u <;> fin_cases v <;> simp [singleEdgeK2] at h ⊢
      conservation := fun u h0 h1 => by fin_cases u <;> simp at h0 h1
      source := by simp
      sink := by simp }
  have huniq : ∀ η : UnitFlow (singleEdgeK2 c hc) 0 1, η = θ := fun η => by
    ext u v
    have h00 : η.val 0 0 = 0 := η.support 0 0 (by simp [singleEdgeK2])
    have h11 : η.val 1 1 = 0 := η.support 1 1 (by simp [singleEdgeK2])
    have h01 : η.val 0 1 = 1 := by
      have hs := η.source
      rw [Fin.sum_univ_two, h00, zero_add] at hs
      exact hs
    have h10 : η.val 1 0 = -1 := by rw [η.skew 1 0, h01]
    fin_cases u <;> fin_cases v <;> simp [θ, h00, h11, h01, h10]
  have hE : flowEnergy θ = c⁻¹ := by
    simp only [flowEnergy, Fin.sum_univ_two, singleEdgeK2, SimpleGraph.top_adj, θ]
    norm_num
    ring
  rw [(thomson_principle (singleEdgeK2 c hc) hne).1,
    huniq (harmonicFlow (singleEdgeK2 c hc) hne), hE]

/-- **Counterexample to the unnormalized comparison remark (`main.tex:551`)**: without a weight
normalization across inputs `x`, `√(max_{f=0} 𝒲(G_x) · max_{f=1} ℛ_{s,t}(G_x))` can strictly
exceed `√(max_x (𝒲(G_x) · ℛ_{s,t}(G_x)))` (here `2 > 1` on two rescalings of `K₂` with weights
`2` and `1 / 2`, where `𝒲(G_x) · ℛ_{s,t}(G_x) = 1` for every `x`). -/
theorem electricWalkComplexity_not_le_max_prod :
    ∃ (G : Bool → SimpleGraph.WeightedGraph (Fin 2))
      (h0 : (Finset.univ.filter fun x : Bool => x = false).Nonempty)
      (h1 : (Finset.univ.filter fun x : Bool => x = true).Nonempty),
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun x =>
        totalWeight (G x) * effectiveResistance (G x) 0 1) <
      electricWalkComplexity G id h0 h1 0 1 := by
  let G : Bool → SimpleGraph.WeightedGraph (Fin 2) :=
    fun x => if x then singleEdgeK2 (1 / 2) (by norm_num) else singleEdgeK2 2 (by norm_num)
  have h0 : (Finset.univ.filter fun x : Bool => x = false).Nonempty := ⟨false, by simp⟩
  have h1 : (Finset.univ.filter fun x : Bool => x = true).Nonempty := ⟨true, by simp⟩
  refine ⟨G, h0, h1, ?_⟩
  have hprod : ∀ x : Bool, totalWeight (G x) * effectiveResistance (G x) 0 1 = 1 := fun x => by
    cases x
    · simp only [G, Bool.false_eq_true, ↓reduceIte, totalWeight_singleEdgeK2,
        effectiveResistance_singleEdgeK2]
      norm_num
    · simp only [G, ↓reduceIte, totalWeight_singleEdgeK2, effectiveResistance_singleEdgeK2]
      norm_num
  have hrhs_sup : (Finset.univ.sup' Finset.univ_nonempty fun x =>
      totalWeight (G x) * effectiveResistance (G x) 0 1) = 1 := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun x _ => (hprod x).le
    · exact (hprod false).symm.le.trans
        (Finset.le_sup' (f := fun x => totalWeight (G x) * effectiveResistance (G x) 0 1)
          (Finset.mem_univ false))
  have hW0 : ((Finset.univ.filter fun x : Bool => x = false).sup' h0 fun x => totalWeight (G x)) =
      2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x hx => ?_
      have hx' : x = false := (Finset.mem_filter.mp hx).2
      subst hx'
      simp [G, totalWeight_singleEdgeK2]
    · have h := Finset.le_sup' (f := fun x => totalWeight (G x))
        (b := false) (by simp : false ∈ Finset.univ.filter fun x : Bool => x = false)
      simp only [G, Bool.false_eq_true, ↓reduceIte, totalWeight_singleEdgeK2] at h
      exact h
  have hR1 : ((Finset.univ.filter fun x : Bool => x = true).sup' h1 fun x =>
      effectiveResistance (G x) 0 1) = 2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x hx => ?_
      have hx' : x = true := (Finset.mem_filter.mp hx).2
      subst hx'
      simp only [G, ↓reduceIte, effectiveResistance_singleEdgeK2]
      norm_num
    · have h := Finset.le_sup' (f := fun x => effectiveResistance (G x) 0 1)
        (b := true) (by simp : true ∈ Finset.univ.filter fun x : Bool => x = true)
      simp only [G, ↓reduceIte, effectiveResistance_singleEdgeK2] at h
      norm_num at h
      exact h
  rw [electricWalkComplexity]
  simp only [id_eq]
  rw [hrhs_sup, hW0, hR1]
  have hsqrt4 : Real.sqrt (2 * 2) = 2 := Real.sqrt_mul_self (by norm_num)
  rw [Real.sqrt_one, hsqrt4]
  norm_num

/-- **Unconditional product-of-maxima upper bound** (always holds):
`electricWalkComplexity G f ≤ √((max_x 𝒲(G_x)) · (max_x ℛ_{s,t}(G_x)))`. -/
theorem electricWalkComplexity_le_sqrt_max_mul_max {X V : Type*} [Fintype X] [Nonempty X]
    [Fintype V] [Nontrivial V] (G : X → SimpleGraph.WeightedGraph V) (f : X → Bool)
    (h0 : (Finset.univ.filter fun x : X => f x = false).Nonempty)
    (h1 : (Finset.univ.filter fun x : X => f x = true).Nonempty)
    {s t : V} (hst : s ≠ t) :
    electricWalkComplexity G f h0 h1 s t ≤
      Real.sqrt
        ((Finset.univ.sup' Finset.univ_nonempty fun x => totalWeight (G x)) *
         (Finset.univ.sup' Finset.univ_nonempty fun x => effectiveResistance (G x) s t)) := by
  rw [electricWalkComplexity]
  refine Real.sqrt_le_sqrt ?_
  have hW_le :
      ((Finset.univ.filter fun x : X => f x = false).sup' h0 fun x => totalWeight (G x)) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun x => totalWeight (G x)) :=
    Finset.sup'_le _ _ fun x _ =>
      Finset.le_sup' (f := fun x => totalWeight (G x)) (Finset.mem_univ x)
  have hR_le :
      ((Finset.univ.filter fun x : X => f x = true).sup' h1 fun x =>
        effectiveResistance (G x) s t) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun x => effectiveResistance (G x) s t) :=
    Finset.sup'_le _ _ fun x _ =>
      Finset.le_sup' (f := fun x => effectiveResistance (G x) s t) (Finset.mem_univ x)
  have hW_nn : 0 ≤ (Finset.univ.filter fun x : X => f x = false).sup' h0
      fun x => totalWeight (G x) := by
    obtain ⟨x₀, hx₀⟩ := h0
    exact (totalWeight_nonneg (G x₀)).trans
      (Finset.le_sup' (f := fun x => totalWeight (G x)) hx₀)
  have hR1_nn : 0 ≤ (Finset.univ.filter fun x : X => f x = true).sup' h1
      fun x => effectiveResistance (G x) s t := by
    obtain ⟨x₁, hx₁⟩ := h1
    exact (effectiveResistance_nonneg (G x₁) hst).trans
      (Finset.le_sup' (f := fun x => effectiveResistance (G x) s t) hx₁)
  exact mul_le_mul hW_le hR_le hR1_nn (hW_nn.trans hW_le)

/-- **Sharp repaired commute-time comparison (`main.tex:551-554`)**: whenever every rejecting
graph has total weight at most every accepting graph (in particular when `𝒲(G_x)` is constant
across `x`), the electric-network walk complexity is bounded above by the square root of half the
worst-case commute time `√(max_x (ℋ_{s,t}(G_x) + ℋ_{t,s}(G_x)) / 2)`. -/
theorem electricWalkComplexity_le_sqrt_max_commute {X V : Type*} [Fintype X] [Nonempty X]
    [Fintype V] [Nontrivial V] (G : X → SimpleGraph.WeightedGraph V) (f : X → Bool)
    (h0 : (Finset.univ.filter fun x : X => f x = false).Nonempty)
    (h1 : (Finset.univ.filter fun x : X => f x = true).Nonempty)
    {s t : V} (hst : s ≠ t)
    (hnorm : ∀ x₀ x₁, f x₀ = false → f x₁ = true → totalWeight (G x₀) ≤ totalWeight (G x₁)) :
    electricWalkComplexity G f h0 h1 s t ≤
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun x =>
        (1 / 2 : ℝ) * (hittingTimeReal (G x) s t + hittingTimeReal (G x) t s)) := by
  rw [electricWalkComplexity]
  refine Real.sqrt_le_sqrt ?_
  set W0 := (Finset.univ.filter fun x : X => f x = false).sup' h0 fun x => totalWeight (G x)
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := Finset.exists_mem_eq_sup' h1
    (fun x => effectiveResistance (G x) s t)
  have hx₁ : f x₁ = true := (Finset.mem_filter.mp hx₁_mem).2
  have hW0_le : W0 ≤ totalWeight (G x₁) :=
    Finset.sup'_le _ _ fun x₀ hx₀ => hnorm x₀ x₁ (Finset.mem_filter.mp hx₀).2 hx₁
  calc
    W0 * ((Finset.univ.filter fun x : X => f x = true).sup' h1 fun x =>
        effectiveResistance (G x) s t)
      = W0 * effectiveResistance (G x₁) s t := by rw [hx₁_eq]
    _ ≤ totalWeight (G x₁) * effectiveResistance (G x₁) s t :=
        mul_le_mul_of_nonneg_right hW0_le (effectiveResistance_nonneg (G x₁) hst)
    _ = (1 / 2 : ℝ) * (hittingTimeReal (G x₁) s t + hittingTimeReal (G x₁) t s) := by
        rw [commute_time_eq (G x₁) hst]; ring
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun x =>
        (1 / 2 : ℝ) * (hittingTimeReal (G x) s t + hittingTimeReal (G x) t s) :=
      Finset.le_sup' (f := fun x =>
        (1 / 2 : ℝ) * (hittingTimeReal (G x) s t + hittingTimeReal (G x) t s))
        (Finset.mem_univ x₁)

end Papers.arxiv_2502_09240
