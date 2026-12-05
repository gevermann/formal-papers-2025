module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Nachmias, Yuval Peres, "Every
   recurrent network has a potential tending to infinity", arXiv:2502.17285,
   https://arxiv.org/abs/2502.17285, DOI: https://doi.org/10.5802/crmath.758. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import TauCeti.Probability.MarkovChain.Recurrence

import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams

/-!
# Rooted Conductance Networks, Graph Spheres, and Network Potentials

Foundational definitions, remarks, integer-line witnesses, and the exponential half-line
counterexample from Section 1 (and graph ball/sphere notation from Section 3) of Asaf Nachmias and
Yuval Peres, *Every recurrent network has a potential tending to infinity* (`arXiv:2502.17285`).

## Main declarations

- `Papers.«arxiv-2502.17285».IsEdgeConductance`,
  `Papers.«arxiv-2502.17285».IsEdgeConductance.isLocallyFiniteConductance`,
  `Papers.«arxiv-2502.17285».IsEdgeConductance.conductanceSupportGraph_eq`,
  `Papers.«arxiv-2502.17285».IsEdgeConductance.infVertexConductance_pos`,
  `Papers.«arxiv-2502.17285».IsEdgeConductance.isIrreducible_infConductanceKernel`,
  `Papers.«arxiv-2502.17285».IsEdgeConductance.infVertexConductance_mul_infConductanceKernel_real`,
  `Papers.«arxiv-2502.17285».IsEdgeConductance.detailed_balance_infConductanceKernel`: positive
  symmetric edge conductances on simple graphs, irreducibility, and detailed balance.
- `Papers.«arxiv-2502.17285».sphere`, `Papers.«arxiv-2502.17285».mem_ball_nat_iff`,
  `Papers.«arxiv-2502.17285».finite_setOf_dist_le`, `Papers.«arxiv-2502.17285».finite_ball_nat`,
  `Papers.«arxiv-2502.17285».finite_sphere`, `Papers.«arxiv-2502.17285».nonempty_sphere`,
  `Papers.«arxiv-2502.17285».countable_of_connected`: graph spheres, balls, and countability of
  connected locally finite graphs.
- `Papers.«arxiv-2502.17285».IsNetworkPotential`, `Papers.«arxiv-2502.17285».potentialSet`,
  `Papers.«arxiv-2502.17285».convex_potentialSet`,
  `Papers.«arxiv-2502.17285».IsNetworkPotential.infinite`: network potentials, convexity, and
  infinitude of any vertex type admitting a potential.
- `Papers.«arxiv-2502.17285».TendstoInfty`,
  `Papers.«arxiv-2502.17285».tendstoInfty_iff_tendsto_cofinite_atTop`,
  `Papers.«arxiv-2502.17285».isRecurrent_of_isNetworkPotential_tendstoInfty`: functions tending to
  infinity and the recurrence implication.
- `Papers.«arxiv-2502.17285».intUnitConductance`,
  `Papers.«arxiv-2502.17285».isRecurrent_intUnitConductance`,
  `Papers.«arxiv-2502.17285».intRightPotential`, `Papers.«arxiv-2502.17285».intLeftPotential`,
  `Papers.«arxiv-2502.17285».isNetworkPotential_and_tendstoInfty_convex_int`: integer-line
  witnesses.
- `Papers.«arxiv-2502.17285».natHalfLineGraph`, `Papers.«arxiv-2502.17285».natExpConductance`,
  `Papers.«arxiv-2502.17285».isTransient_natExpConductance`,
  `Papers.«arxiv-2502.17285».natExpPotential`,
  `Papers.«arxiv-2502.17285».existsUnique_isNetworkPotential_natExpConductance`,
  `Papers.«arxiv-2502.17285».exists_unique_isNetworkPotential_and_not_tendstoInfty_natExp`:
  transient exponential half-line counterexample.

## Source correspondence

`PotentialKernel.tex`:
- `\label{sec:intro}` (lines 269–294): `IsEdgeConductance`, `IsNetworkPotential`, `potentialSet`,
  `convex_potentialSet`, `IsNetworkPotential.infinite`, `TendstoInfty`, `intUnitConductance`,
  `intRightPotential`, `intLeftPotential`, `isNetworkPotential_and_tendstoInfty_convex_int`.
- `\label{conj:main}` remarks (lines 304–308): `isRecurrent_of_isNetworkPotential_tendstoInfty`,
  `exists_unique_isNetworkPotential_and_not_tendstoInfty_natExp`.
- `\label{sec:MainProof}` (line 403): `sphere`, `mem_ball_nat_iff`, `finite_ball_nat`,
  `finite_sphere`, `nonempty_sphere`.
-/

public section

namespace Papers.arxiv_2502_17285

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Edge conductances on simple graphs -/

section EdgeConductance

variable {V : Type*}

/-- Symmetric nonnegative edge conductances `c : V → V → ℝ≥0` supported strictly on the edges of a
simple graph `G : SimpleGraph V`. -/
def IsEdgeConductance (G : SimpleGraph V) (c : V → V → ℝ≥0) : Prop :=
  IsConductanceNetwork c ∧ ∀ x y, 0 < c x y ↔ G.Adj x y

theorem isEdgeConductance_def (G : SimpleGraph V) (c : V → V → ℝ≥0) :
    IsEdgeConductance G c ↔ IsConductanceNetwork c ∧ ∀ x y, 0 < c x y ↔ G.Adj x y := by rfl

@[simp, grind =]
theorem isEdgeConductance_iff {G : SimpleGraph V} {c : V → V → ℝ≥0} :
    IsEdgeConductance G c ↔ IsConductanceNetwork c ∧ ∀ x y, 0 < c x y ↔ G.Adj x y := by rfl

/-- Underlying conductance-network symmetry of `IsEdgeConductance`. -/
theorem IsEdgeConductance.isConductanceNetwork {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) : IsConductanceNetwork c := hc.1

/-- Edge-weight symmetry `c x y = c y x` for `IsEdgeConductance G c`. -/
theorem IsEdgeConductance.symm {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) (x y : V) : c x y = c y x := hc.1.symm x y

/-- Positivity of `c x y` is equivalent to adjacency `G.Adj x y`. -/
theorem IsEdgeConductance.pos_iff {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) {x y : V} : 0 < c x y ↔ G.Adj x y := hc.2 x y

/-- Vanishing of `c x y` is equivalent to non-adjacency `¬ G.Adj x y`. -/
theorem IsEdgeConductance.eq_zero_iff {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) {x y : V} : c x y = 0 ↔ ¬ G.Adj x y := by
  rw [← hc.pos_iff, ← nonpos_iff_eq_zero, not_lt]

/-- Self-loop conductances vanish on a simple graph. -/
theorem IsEdgeConductance.diag {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) (x : V) : c x x = 0 :=
  hc.eq_zero_iff.mpr (G.loopless.irrefl x)

/-- The outgoing conductance support at `x` coincides with `G.neighborSet x`. -/
theorem IsEdgeConductance.support_eq {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) (x : V) : Function.support (c x) = G.neighborSet x := by
  ext y; rw [Function.mem_support, ← pos_iff_ne_zero, hc.pos_iff, mem_neighborSet]

/-- On a locally finite simple graph, any edge conductance is a locally finite conductance
network. -/
theorem IsEdgeConductance.isLocallyFiniteConductance {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hc : IsEdgeConductance G c) : IsLocallyFiniteConductance c := by
  rw [isLocallyFiniteConductance_iff]
  refine ⟨hc.isConductanceNetwork, fun x ↦ ?_⟩
  rw [hc.support_eq]; exact Set.toFinite (G.neighborSet x)

/-- The conductance support graph of `c` recovers `G`. -/
theorem IsEdgeConductance.conductanceSupportGraph_eq {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsEdgeConductance G c) : conductanceSupportGraph c = G := by
  ext x y
  rw [conductanceSupportGraph_adj, hc.pos_iff, hc.pos_iff, adj_comm (G := G) y x, or_self]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- On a locally finite graph, `infVertexConductance c x` equals the finite sum of `(c x y : ℝ)`
over `G.neighborFinset x`. -/
theorem IsEdgeConductance.infVertexConductance_eq_sum {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hc : IsEdgeConductance G c) (x : V) :
    infVertexConductance c x = ∑ y ∈ G.neighborFinset x, (c x y : ℝ) := by
  refine ProbabilityTheory.infVertexConductance_eq_sum c x ?_
  rw [hc.support_eq, coe_neighborFinset]

/-- On a locally finite graph, `discreteLaplacian c f v` equals the finite sum of
`(c v x : ℝ) * (f x - f v)` over `G.neighborFinset v`. -/
theorem IsEdgeConductance.discreteLaplacian_eq_sum {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hc : IsEdgeConductance G c) (f : V → ℝ) (v : V) :
    discreteLaplacian c f v = ∑ x ∈ G.neighborFinset v, (c v x : ℝ) * (f x - f v) := by
  rw [discreteLaplacian_def]
  refine finsum_eq_sum_of_support_subset _ fun x hx ↦ ?_
  rw [Function.mem_support, mul_ne_zero_iff, NNReal.coe_ne_zero, ← pos_iff_ne_zero,
    hc.pos_iff] at hx
  exact Finset.mem_coe.mpr ((mem_neighborFinset G v x).mpr hx.1)

/-- Every vertex of a nontrivial connected locally finite graph has strictly positive vertex
conductance. -/
theorem IsEdgeConductance.infVertexConductance_pos {G : SimpleGraph V} [G.LocallyFinite]
    [Nontrivial V] {c : V → V → ℝ≥0} (hc : IsEdgeConductance G c) (hconn : G.Connected)
    (x : V) : 0 < infVertexConductance c x := by
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨w⟩ := hconn.preconnected x y
  cases w with
  | nil => exact absurd rfl hyx
  | cons hadj _ =>
    rename_i z _
    exact (NNReal.coe_pos.mpr (hc.pos_iff.mpr hadj)).trans_le
      (le_infVertexConductance c (hc.isLocallyFiniteConductance.finite_support x) z)

end EdgeConductance

section EdgeConductanceKernel

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- Adjacent vertices reach each other in one step under `infConductanceKernel c`. -/
theorem IsEdgeConductance.reaches_infConductanceKernel_of_adj (hc : IsEdgeConductance G c)
    {x y : V} (hadj : G.Adj x y) :
    (infConductanceKernel c).Reaches x y := by
  have hcxy : 0 < (c x y : ℝ) := NNReal.coe_pos.mpr (hc.pos_iff.mpr hadj)
  have hfin : (Function.support (c x)).Finite := hc.isLocallyFiniteConductance.finite_support x
  have hvpos : 0 < infVertexConductance c x :=
    hcxy.trans_le (le_infVertexConductance c hfin y)
  refine Kernel.reaches_of_pos ?_
  rw [infConductanceKernel_apply_singleton_of_pos hfin hvpos]
  exact ENNReal.ofReal_pos.mpr (div_pos hcxy hvpos)

/-- On a countable connected locally finite graph, `infConductanceKernel c` is irreducible with
respect to counting measure. -/
theorem IsEdgeConductance.isIrreducible_infConductanceKernel (hc : IsEdgeConductance G c)
    (hconn : G.Connected) :
    Kernel.IsIrreducible Measure.count (infConductanceKernel c) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨w⟩ := hconn.preconnected x y
  induction w with
  | nil => exact Kernel.Reaches.refl _
  | cons hadj _ ih => exact (hc.reaches_infConductanceKernel_of_adj hadj).trans ih

/-- Reversing-measure identity `c_x * p(x, y) = c(x, y)` on a nontrivial connected locally finite
graph. -/
theorem IsEdgeConductance.infVertexConductance_mul_infConductanceKernel_real [Nontrivial V]
    (hc : IsEdgeConductance G c) (hconn : G.Connected) (x y : V) :
    infVertexConductance c x * (infConductanceKernel c x).real {y} = (c x y : ℝ) := by
  have hpos := hc.infVertexConductance_pos hconn x
  rw [infConductanceKernel_real_singleton_of_pos
      (hc.isLocallyFiniteConductance.finite_support x) hpos,
    mul_div_cancel₀ _ hpos.ne']

/-- Detailed balance `c_x * p(x, y) = c_y * p(y, x)` for `infConductanceKernel c` on a nontrivial
connected locally finite graph. -/
theorem IsEdgeConductance.detailed_balance_infConductanceKernel [Nontrivial V]
    (hc : IsEdgeConductance G c) (hconn : G.Connected) (x y : V) :
    infVertexConductance c x * (infConductanceKernel c x).real {y} =
      infVertexConductance c y * (infConductanceKernel c y).real {x} := by
  rw [hc.infVertexConductance_mul_infConductanceKernel_real hconn x y,
    hc.infVertexConductance_mul_infConductanceKernel_real hconn y x, hc.symm x y]

end EdgeConductanceKernel

/-! ### Graph spheres, balls, and countability -/

section SpheresAndBalls

variable {V : Type*}

/-- The **graph sphere** `∂B(o, r) = {w : V | G.dist o w = r}` of radius `r : ℕ` centered at `o`
in a simple graph `G`. -/
def sphere (G : SimpleGraph V) (o : V) (r : ℕ) : Set V := {w : V | G.dist o w = r}

theorem sphere_def (G : SimpleGraph V) (o : V) (r : ℕ) :
    sphere G o r = {w : V | G.dist o w = r} := by rfl

@[simp, grind =]
theorem mem_sphere {G : SimpleGraph V} {o w : V} {r : ℕ} :
    w ∈ sphere G o r ↔ G.dist o w = r := by rfl

@[simp]
theorem sphere_zero {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    sphere G o 0 = {o} := by
  ext w; simp [mem_sphere, hconn.dist_eq_zero_iff, eq_comm]

@[simp]
theorem sphere_one (G : SimpleGraph V) (o : V) :
    sphere G o 1 = G.neighborSet o := by
  ext w; simp [mem_sphere, mem_neighborSet]

/-- On a connected graph, membership in the open ball `G.ball o r` of natural radius `r : ℕ` is
equivalent to `G.dist o w < r`. -/
theorem mem_ball_nat_iff {G : SimpleGraph V} (hconn : G.Connected) {o w : V} {r : ℕ} :
    w ∈ G.ball o r ↔ G.dist o w < r := by
  rw [mem_ball, edist_comm, ← (hconn o w).coe_dist_eq_edist, Nat.cast_lt]

private lemma exists_dist_le_and_adj_of_dist_eq_succ {G : SimpleGraph V} (hconn : G.Connected)
    {o w : V} {m : ℕ} (hw : G.dist o w = m + 1) : ∃ u : V, G.dist o u ≤ m ∧ G.Adj w u := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o w
  have hrev : p.reverse.length = m + 1 := by rw [Walk.length_reverse, hp, hw]
  cases hrp : p.reverse with
  | nil => simp [hrp] at hrev
  | cons hadj q =>
    rename_i u
    have hqlen : q.reverse.length = m := by rw [Walk.length_reverse]; simp [hrp] at hrev; omega
    exact ⟨u, (G.dist_le q.reverse).trans_eq hqlen, hadj⟩

/-- Closed graph-metric balls `{w : V | G.dist o w ≤ r}` in a connected locally finite graph are
finite. -/
theorem finite_setOf_dist_le {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (r : ℕ) : {w : V | G.dist o w ≤ r}.Finite := by
  induction r with
  | zero =>
    exact (Set.finite_singleton o).subset fun w hw ↦
      Set.mem_singleton_iff.mpr ((hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)).symm)
  | succ r ih =>
    refine (ih.union (ih.biUnion fun u _ ↦ Set.toFinite (G.neighborSet u))).subset fun w hw ↦ ?_
    rcases Nat.of_le_succ hw with hle | heq
    · exact Or.inl hle
    · obtain ⟨u, hdu, hadj⟩ := exists_dist_le_and_adj_of_dist_eq_succ hconn heq
      exact Or.inr (Set.mem_biUnion hdu hadj.symm)

/-- Open balls `G.ball o r` of natural radius `r : ℕ` in a connected locally finite graph are
finite. -/
theorem finite_ball_nat {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (r : ℕ) : (G.ball o r).Finite :=
  (finite_setOf_dist_le hconn o r).subset fun _ hw ↦ ((mem_ball_nat_iff hconn).mp hw).le

/-- Graph spheres `sphere G o r` in a connected locally finite graph are finite. -/
theorem finite_sphere {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (r : ℕ) : (sphere G o r).Finite :=
  (finite_setOf_dist_le hconn o r).subset fun _ hw ↦ (mem_sphere.mp hw).le

/-- On an infinite connected locally finite graph, every sphere `sphere G o r` is nonempty. -/
theorem nonempty_sphere {G : SimpleGraph V} [Infinite V] [G.LocallyFinite] (hconn : G.Connected)
    (o : V) (r : ℕ) : (sphere G o r).Nonempty := by
  obtain ⟨z, hz⟩ := (finite_ball_nat hconn o r).infinite_compl.nonempty
  have hrz : r ≤ G.dist o z := not_lt.mp (mt (mem_ball_nat_iff hconn).mpr hz)
  suffices hstep : ∀ (k : ℕ) (w : V), G.dist o w = r + k → (sphere G o r).Nonempty from
    hstep (G.dist o z - r) z (by omega)
  intro k
  induction k with
  | zero => exact fun w hw ↦ ⟨w, by simpa [mem_sphere] using hw⟩
  | succ k ih =>
    intro w hw
    obtain ⟨u, hle, hadj⟩ := exists_dist_le_and_adj_of_dist_eq_succ hconn (m := r + k) hw
    have htri : G.dist o w ≤ G.dist o u + G.dist u w := hconn.dist_triangle
    have h1 : G.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    exact ih u (by omega)

/-- Every connected locally finite simple graph has a countable vertex type. -/
theorem countable_of_connected {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) :
    Countable V := by
  obtain ⟨o⟩ := hconn.nonempty
  have huniv : (Set.univ : Set V) = ⋃ r : ℕ, {w : V | G.dist o w ≤ r} := by
    ext w; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨G.dist o w, le_rfl⟩
  exact Set.countable_univ_iff.mp
    (huniv ▸ Set.countable_iUnion fun r ↦ (finite_setOf_dist_le hconn o r).countable)

end SpheresAndBalls

/-! ### Nearest-neighbor line and half-line graphs on `ℤ` and `ℕ` -/

section ConcreteGraphs

/-- Adjacency in `SimpleGraph.intLineGraph` is equivalent to `m + 1 = n ∨ n + 1 = m`. -/
theorem intLineGraph_adj_iff_add_one {m n : ℤ} :
    intLineGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- Nearest-neighbor half-line simple graph on `ℕ`, with `Adj m n ↔ m + 1 = n ∨ n + 1 = m`. -/
def natHalfLineGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem natHalfLineGraph_def :
    natHalfLineGraph.Adj = fun m n : ℕ ↦ m + 1 = n ∨ n + 1 = m := by rfl

@[simp, grind =]
theorem natHalfLineGraph_adj {m n : ℕ} :
    natHalfLineGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m := by rfl

/-- Decidable adjacency on `natHalfLineGraph`. -/
instance instDecidableRelNatHalfLineGraphAdj : DecidableRel natHalfLineGraph.Adj :=
  fun m n ↦ inferInstanceAs (Decidable (m + 1 = n ∨ n + 1 = m))

/-- Finite neighborhood structure at each vertex of `natHalfLineGraph`. -/
instance instFintypeNeighborSetNatHalfLineGraph (n : ℕ) :
    Fintype (natHalfLineGraph.neighborSet n) :=
  Fintype.ofFinset (if n = 0 then {1} else {n - 1, n + 1}) fun m ↦ by
    rcases n with _ | k
    · simp only [↓reduceIte, Finset.mem_singleton, mem_neighborSet, natHalfLineGraph_adj]; omega
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.mem_insert,
        Finset.mem_singleton, mem_neighborSet, natHalfLineGraph_adj]; omega

/-- `natHalfLineGraph` is locally finite. -/
instance instLocallyFiniteNatHalfLineGraph : LocallyFinite natHalfLineGraph :=
  fun n ↦ instFintypeNeighborSetNatHalfLineGraph n

@[simp]
theorem natHalfLineGraph_neighborFinset_zero :
    natHalfLineGraph.neighborFinset 0 = {1} := by
  ext m; simp only [mem_neighborFinset, natHalfLineGraph_adj, Finset.mem_singleton]; omega

@[simp]
theorem natHalfLineGraph_neighborFinset_succ (n : ℕ) :
    natHalfLineGraph.neighborFinset (n + 1) = {n, n + 2} := by
  ext m
  simp only [mem_neighborFinset, natHalfLineGraph_adj, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The natural-number half-line graph `natHalfLineGraph` is connected. -/
theorem connected_natHalfLineGraph : natHalfLineGraph.Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hreach0 : ∀ n : ℕ, natHalfLineGraph.Reachable 0 n := fun n ↦ by
    induction n with
    | zero => exact Reachable.refl 0
    | succ k ih => exact ih.trans (Adj.reachable (Or.inl rfl))
  exact (hreach0 x).symm.trans (hreach0 y)

end ConcreteGraphs

/-! ### Network potentials, convexity, and infinitude -/

section NetworkPotentials

variable {V : Type*}

/-- A **potential** on a rooted conductance network `(c, o)` is a nonnegative function `h : V → ℝ`
normalized by `h o = 0` and `discreteLaplacian c h o = 1` that is discrete harmonic at every vertex
`v ≠ o`. -/
def IsNetworkPotential (c : V → V → ℝ≥0) (o : V) (h : V → ℝ) : Prop :=
  (∀ v, 0 ≤ h v) ∧ h o = 0 ∧ discreteLaplacian c h o = 1 ∧
    ∀ v, v ≠ o → discreteLaplacian c h v = 0

theorem isNetworkPotential_def (c : V → V → ℝ≥0) (o : V) (h : V → ℝ) :
    IsNetworkPotential c o h ↔
      (∀ v, 0 ≤ h v) ∧ h o = 0 ∧ discreteLaplacian c h o = 1 ∧
        ∀ v, v ≠ o → discreteLaplacian c h v = 0 := by rfl

@[simp, grind =]
theorem isNetworkPotential_iff {c : V → V → ℝ≥0} {o : V} {h : V → ℝ} :
    IsNetworkPotential c o h ↔
      (∀ v, 0 ≤ h v) ∧ h o = 0 ∧ discreteLaplacian c h o = 1 ∧
        ∀ v, v ≠ o → discreteLaplacian c h v = 0 := by rfl

/-- Pointwise nonnegativity of a network potential. -/
theorem IsNetworkPotential.nonneg {c : V → V → ℝ≥0} {o : V} {h : V → ℝ}
    (hh : IsNetworkPotential c o h) (v : V) : 0 ≤ h v := hh.1 v

/-- A network potential vanishes at the root `o`. -/
theorem IsNetworkPotential.apply_root {c : V → V → ℝ≥0} {o : V} {h : V → ℝ}
    (hh : IsNetworkPotential c o h) : h o = 0 := hh.2.1

/-- Unit discrete Laplacian of a network potential at the root `o`. -/
theorem IsNetworkPotential.discreteLaplacian_root {c : V → V → ℝ≥0} {o : V} {h : V → ℝ}
    (hh : IsNetworkPotential c o h) : discreteLaplacian c h o = 1 := hh.2.2.1

/-- Off-root harmonicity of a network potential. -/
theorem IsNetworkPotential.discreteLaplacian_of_ne {c : V → V → ℝ≥0} {o : V} {h : V → ℝ}
    (hh : IsNetworkPotential c o h) {v : V} (hv : v ≠ o) : discreteLaplacian c h v = 0 :=
  hh.2.2.2 v hv

/-- At the root `o` of a locally finite graph network,
`∑ x ∈ G.neighborFinset o, c(o, x) * h(x) = 1`. -/
theorem IsNetworkPotential.sum_neighborFinset_root {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} {o : V} {h : V → ℝ} (hh : IsNetworkPotential c o h)
    (hc : IsEdgeConductance G c) :
    ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * h x = 1 := by
  have hlap := hh.discreteLaplacian_root
  rw [hc.discreteLaplacian_eq_sum, hh.apply_root] at hlap
  simpa only [sub_zero] using hlap

/-- At every non-root vertex `v ≠ o` of a connected locally finite graph network, `h v` equals the
transition-probability-weighted average of `h` over `G.neighborFinset v`. -/
theorem IsNetworkPotential.eq_sum_neighborFinset_of_ne {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} {o : V} {h : V → ℝ} (hh : IsNetworkPotential c o h)
    (hc : IsEdgeConductance G c) (hconn : G.Connected) {v : V} (hv : v ≠ o) :
    h v = ∑ x ∈ G.neighborFinset v, ((c v x : ℝ) / infVertexConductance c v) * h x := by
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩
  have hvpos : 0 < infVertexConductance c v := hc.infVertexConductance_pos hconn v
  have hlap := hh.discreteLaplacian_of_ne hv
  rw [hc.discreteLaplacian_eq_sum] at hlap
  have hsplit : (∑ x ∈ G.neighborFinset v, (c v x : ℝ) * (h x - h v)) =
      (∑ x ∈ G.neighborFinset v, (c v x : ℝ) * h x) - infVertexConductance c v * h v := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hc.infVertexConductance_eq_sum v]
  have hmul : infVertexConductance c v * h v = ∑ x ∈ G.neighborFinset v, (c v x : ℝ) * h x := by
    linarith
  calc h v
      = (infVertexConductance c v)⁻¹ * (infVertexConductance c v * h v) := by
          field_simp [hvpos.ne']
    _ = (infVertexConductance c v)⁻¹ * ∑ x ∈ G.neighborFinset v, (c v x : ℝ) * h x := by
          rw [hmul]
    _ = ∑ x ∈ G.neighborFinset v, ((c v x : ℝ) / infVertexConductance c v) * h x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The set `{h : V → ℝ | IsNetworkPotential c o h}` of network potentials on `(c, o)`. -/
def potentialSet (c : V → V → ℝ≥0) (o : V) : Set (V → ℝ) := {h | IsNetworkPotential c o h}

theorem potentialSet_def (c : V → V → ℝ≥0) (o : V) :
    potentialSet c o = {h | IsNetworkPotential c o h} := by rfl

@[simp, grind =]
theorem mem_potentialSet {c : V → V → ℝ≥0} {o : V} {h : V → ℝ} :
    h ∈ potentialSet c o ↔ IsNetworkPotential c o h := by rfl

/-- On a locally finite conductance network, `potentialSet c o` is a convex subset of `V → ℝ`. -/
theorem convex_potentialSet {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c) (o : V) :
    Convex ℝ (potentialSet c o) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  rw [mem_potentialSet, isNetworkPotential_iff] at hh₁ hh₂ ⊢
  refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (hh₁.1 v)) (mul_nonneg hb (hh₂.1 v)),
    by simp [hh₁.2.1, hh₂.2.1], ?_, fun v hv ↦ ?_⟩
  · rw [discreteLaplacian_add (hc.finite_support o), discreteLaplacian_smul,
      discreteLaplacian_smul, hh₁.2.2.1, hh₂.2.2.1, mul_one, mul_one, hab]
  · rw [discreteLaplacian_add (hc.finite_support v), discreteLaplacian_smul,
      discreteLaplacian_smul, hh₁.2.2.2 v hv, hh₂.2.2.2 v hv, mul_zero, mul_zero, add_zero]

/-- No finite symmetric conductance network admits a network potential: edge symmetry forces the
sum of `discreteLaplacian c h` over a finite vertex type to vanish, contradicting unit Laplacian at
`o` and harmonicity off `o`. -/
theorem IsNetworkPotential.infinite {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {o : V}
    {h : V → ℝ} (hh : IsNetworkPotential c o h) : Infinite V := by
  by_contra hnot
  classical
  have : Finite V := not_infinite_iff_finite.mp hnot
  let _ : Fintype V := Fintype.ofFinite V
  have hlap_eq : ∀ v : V,
      discreteLaplacian c h v = ∑ x : V, (c v x : ℝ) * (h x - h v) := fun v ↦ by
    rw [discreteLaplacian_def, finsum_eq_sum_of_fintype]
  have hsum_one : ∑ v : V, discreteLaplacian c h v = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), hh.discreteLaplacian_root,
      Finset.sum_eq_zero fun v hv ↦ hh.discreteLaplacian_of_ne (Finset.ne_of_mem_erase hv),
      add_zero]
  have hsum_zero : ∑ v : V, discreteLaplacian c h v = 0 := by
    simp_rw [hlap_eq]
    have hswap : (∑ v : V, ∑ x : V, (c v x : ℝ) * (h x - h v)) =
        -(∑ v : V, ∑ x : V, (c v x : ℝ) * (h x - h v)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hc.symm v x]; ring
    linarith
  linarith

end NetworkPotentials

/-! ### Functions tending to infinity and recurrence -/

section TendstoInftyAndRecurrence

/-- A function `h : V → ℝ` **tends to infinity** (`h → ∞`) if the sublevel set
`{v : V | h v ≤ M}` is finite for every `M > 0`. -/
def TendstoInfty {V : Type*} (h : V → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → {v : V | h v ≤ M}.Finite

theorem tendstoInfty_def {V : Type*} (h : V → ℝ) :
    TendstoInfty h ↔ ∀ M : ℝ, 0 < M → {v : V | h v ≤ M}.Finite := by rfl

@[simp, grind =]
theorem tendstoInfty_iff {V : Type*} {h : V → ℝ} :
    TendstoInfty h ↔ ∀ M : ℝ, 0 < M → {v : V | h v ≤ M}.Finite := by rfl

/-- `TendstoInfty h` is equivalent to `Filter.Tendsto h Filter.cofinite Filter.atTop`. -/
theorem tendstoInfty_iff_tendsto_cofinite_atTop {V : Type*} {h : V → ℝ} :
    TendstoInfty h ↔ Filter.Tendsto h Filter.cofinite Filter.atTop := by
  rw [tendstoInfty_iff, Filter.tendsto_atTop]
  constructor
  · intro ht b
    rw [Filter.eventually_cofinite]
    refine (ht (max b 1) (lt_max_of_lt_right zero_lt_one)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hv ⊢
    exact hv.le.trans (le_max_left b 1)
  · intro ht M _
    refine (Filter.eventually_cofinite.mp (ht (M + 1))).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hv ⊢; linarith

private lemma sq_sub_max_zero_le {a b : ℝ} :
    (max a 0 - max b 0) ^ 2 ≤ (max a 0 - max b 0) * (a - b) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> nlinarith

/-- If a connected locally finite rooted conductance network `(G, c, o)` admits a network potential
`h` tending to infinity, then the network random walk `infConductanceKernel c` is recurrent at
`o`. -/
theorem isRecurrent_of_isNetworkPotential_tendstoInfty {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} {o : V} {h : V → ℝ} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hh : IsNetworkPotential c o h) (htend : TendstoInfty h) :
    (infConductanceKernel c).IsRecurrent o := by
  classical
  have : Infinite V := hh.infinite hc.isConductanceNetwork
  have hc_lf : IsLocallyFiniteConductance c := hc.isLocallyFiniteConductance
  have hconn_supp : (conductanceSupportGraph c).Connected :=
    hc.conductanceSupportGraph_eq.symm ▸ hconn
  let f : ℕ → V → ℝ := fun n v ↦ max (1 - h v / ((n : ℝ) + 1)) 0
  have hfo : ∀ n : ℕ, f n o = 1 := fun n ↦ by simp [f, hh.apply_root]
  have hf_fin : ∀ n : ℕ, (Function.support (f n)).Finite := fun n ↦ by
    refine (htend ((n : ℝ) + 1) (by positivity)).subset fun v hv ↦ ?_
    simp only [Function.mem_support, f, ne_eq] at hv
    have hpos : 0 < 1 - h v / ((n : ℝ) + 1) := by
      by_contra hle; exact hv (max_eq_right (not_lt.mp hle))
    have hlt : h v < (n : ℝ) + 1 := (div_lt_one (by positivity)).mp (by linarith)
    exact hlt.le
  have henergy_le : ∀ n : ℕ, infNetworkEnergy c (f n) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    let M : ℝ := (n : ℝ) + 1
    have hM : 0 < M := by positivity
    let A : Finset V := insert o (hf_fin n).toFinset
    let S : Finset V := A ∪ A.biUnion fun x ↦ (hc_lf.finite_support x).toFinset
    have hoS : o ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self o _)
    have hS_supp : Function.support (f n) ⊆ (S : Set V) := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_insert_of_mem ((hf_fin n).mem_toFinset.mpr hx)))
    have hS_nb : ∀ x ∈ Function.support (f n), Function.support (c x) ⊆ (S : Set V) :=
      fun x hx y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_of_mem ((hf_fin n).mem_toFinset.mpr hx),
          (hc_lf.finite_support x).mem_toFinset.mpr hy⟩))
    rw [infNetworkEnergy_eq_half_sum_of_support_subset hc_lf hS_supp hS_nb]
    have hpw : ∀ x y : V, (c x y : ℝ) * (f n x - f n y) ^ 2 ≤
        ((c x y : ℝ) * (f n x - f n y) * (h y - h x)) / M := fun x y ↦ by
      have hsq := sq_sub_max_zero_le (a := 1 - h x / M) (b := 1 - h y / M)
      rw [show (1 - h x / M) - (1 - h y / M) = (h y - h x) / M by ring] at hsq
      calc (c x y : ℝ) * (f n x - f n y) ^ 2
          ≤ (c x y : ℝ) * ((f n x - f n y) * ((h y - h x) / M)) :=
            mul_le_mul_of_nonneg_left hsq (NNReal.coe_nonneg (c x y))
        _ = ((c x y : ℝ) * (f n x - f n y) * (h y - h x)) / M := by ring
    have hsum_le : (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f n x - f n y) ^ 2) ≤
        (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f n x - f n y) * (h y - h x)) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun y _ ↦ hpw x y
    have hsum_id : (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f n x - f n y) * (h y - h x)) = 2 := by
      have hsplit : (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f n x - f n y) * (h y - h x)) =
          (∑ x ∈ S, f n x * ∑ y ∈ S, (c x y : ℝ) * (h y - h x)) -
            ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * f n y * (h y - h x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsecond : (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * f n y * (h y - h x)) =
          -(∑ x ∈ S, f n x * ∑ y ∈ S, (c x y : ℝ) * (h y - h x)) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
          rw [hc.symm x y]; ring
      have hrow : ∀ x ∈ S,
          f n x * (∑ y ∈ S, (c x y : ℝ) * (h y - h x)) = if x = o then 1 else 0 := fun x _ ↦ by
        by_cases hfx : f n x = 0
        · by_cases hxo : x = o
          · subst hxo; rw [hfo n] at hfx; exact absurd hfx one_ne_zero
          · simp [hfx, hxo]
        · have hsupp_row :
              Function.support (fun y ↦ (c x y : ℝ) * (h y - h x)) ⊆ (S : Set V) := fun y hy ↦
            hS_nb x (by simpa [Function.mem_support] using hfx) (by
              simp only [Function.mem_support, ne_eq, mul_eq_zero, NNReal.coe_eq_zero,
                not_or] at hy ⊢; exact hy.1)
          have hlap_x : (∑ y ∈ S, (c x y : ℝ) * (h y - h x)) = discreteLaplacian c h x := by
            rw [discreteLaplacian_def]; exact (finsum_eq_sum_of_support_subset _ hsupp_row).symm
          rw [hlap_x]
          by_cases hxo : x = o
          · subst hxo; simp [hfo n, hh.discreteLaplacian_root]
          · simp [hxo, hh.discreteLaplacian_of_ne hxo]
      rw [hsplit, hsecond, Finset.sum_congr rfl hrow, Finset.sum_ite_eq' S o (fun _ ↦ (1 : ℝ)),
        ite_eq_left_iff.mpr fun hno ↦ absurd hoS hno]; ring
    rw [hsum_id] at hsum_le
    calc (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f n x - f n y) ^ 2
        ≤ (1 / 2 : ℝ) * (2 / M) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by dsimp only [M]; ring
  have heff0 : effectiveConductanceInf c o = 0 :=
    le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦
      (effectiveConductanceInf_le_infNetworkEnergy c (hfo n) (hf_fin n)).trans (henergy_le n))
      (effectiveConductanceInf_nonneg c o)
  exact (isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero
    hc_lf hconn_supp o).mpr heff0

end TendstoInftyAndRecurrence

/-! ### Concrete potentials and recurrence on `ℤ` -/

section IntegerLineWitnesses

/-- Unit nearest-neighbor conductance on `ℤ`, assigning weight `1` when `x + 1 = y ∨ y + 1 = x`
and `0` otherwise. -/
def intUnitConductance (x y : ℤ) : ℝ≥0 :=
  if x + 1 = y ∨ y + 1 = x then 1 else 0

theorem intUnitConductance_def (x y : ℤ) :
    intUnitConductance x y = if x + 1 = y ∨ y + 1 = x then 1 else 0 := by rfl

@[simp, grind =]
theorem intUnitConductance_apply (x y : ℤ) :
    intUnitConductance x y = if x + 1 = y ∨ y + 1 = x then 1 else 0 := by rfl

/-- `intUnitConductance` is an edge conductance on `SimpleGraph.intLineGraph`. -/
theorem isEdgeConductance_intUnitConductance :
    IsEdgeConductance SimpleGraph.intLineGraph intUnitConductance := by
  rw [isEdgeConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ by simp only [intUnitConductance_apply, or_comm], fun x y ↦ ?_⟩
  rw [intLineGraph_adj_iff_add_one, intUnitConductance_apply]
  by_cases h : x + 1 = y ∨ y + 1 = x <;> simp [h]

private lemma discreteLaplacian_intUnitConductance (g : ℤ → ℝ) (v : ℤ) :
    discreteLaplacian intUnitConductance g v = (g (v - 1) - g v) + (g (v + 1) - g v) := by
  rw [isEdgeConductance_intUnitConductance.discreteLaplacian_eq_sum,
    SimpleGraph.intLineGraph_neighborFinset, Finset.sum_pair (by omega)]
  have h1 : intUnitConductance v (v - 1) = 1 := by
    rw [intUnitConductance_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h
  have h2 : intUnitConductance v (v + 1) = 1 := by
    rw [intUnitConductance_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by omega)) h
  rw [h1, h2]; simp

/-- The right-ray potential `h₁(n) = max(n, 0)` on `(ℤ, intUnitConductance, 0)`. -/
def intRightPotential (n : ℤ) : ℝ := max (n : ℝ) 0

theorem intRightPotential_def (n : ℤ) : intRightPotential n = max (n : ℝ) 0 := by rfl

@[simp, grind =]
theorem intRightPotential_apply (n : ℤ) : intRightPotential n = max (n : ℝ) 0 := by rfl

/-- The left-ray potential `h₂(n) = max(-n, 0)` on `(ℤ, intUnitConductance, 0)`. -/
def intLeftPotential (n : ℤ) : ℝ := max (-(n : ℝ)) 0

theorem intLeftPotential_def (n : ℤ) : intLeftPotential n = max (-(n : ℝ)) 0 := by rfl

@[simp, grind =]
theorem intLeftPotential_apply (n : ℤ) : intLeftPotential n = max (-(n : ℝ)) 0 := by rfl

/-- `intRightPotential` (`n ↦ max(n, 0)`) is a network potential on `(intUnitConductance, 0)`. -/
theorem isNetworkPotential_intRightPotential :
    IsNetworkPotential intUnitConductance 0 intRightPotential := by
  rw [isNetworkPotential_iff]
  refine ⟨fun _ ↦ le_max_right _ _, by simp, ?_, fun v hv ↦ ?_⟩
  · rw [discreteLaplacian_intUnitConductance]; norm_num
  · rw [discreteLaplacian_intUnitConductance]
    simp only [intRightPotential_apply]
    rcases lt_trichotomy v 0 with hlt | rfl | hgt
    · have hv1 : (v : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      push_cast
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · exact absurd rfl hv
    · have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hgt
      push_cast
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- `intLeftPotential` (`n ↦ max(-n, 0)`) is a network potential on `(intUnitConductance, 0)`. -/
theorem isNetworkPotential_intLeftPotential :
    IsNetworkPotential intUnitConductance 0 intLeftPotential := by
  rw [isNetworkPotential_iff]
  refine ⟨fun _ ↦ le_max_right _ _, by simp, ?_, fun v hv ↦ ?_⟩
  · rw [discreteLaplacian_intUnitConductance]; norm_num
  · rw [discreteLaplacian_intUnitConductance]
    simp only [intLeftPotential_apply]
    rcases lt_trichotomy v 0 with hlt | rfl | hgt
    · have hv1 : (v : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      push_cast
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · exact absurd rfl hv
    · have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hgt
      push_cast
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- `intRightPotential` does not tend to infinity on `ℤ`, as it vanishes on all nonpositive
integers. -/
theorem not_tendstoInfty_intRightPotential : ¬ TendstoInfty intRightPotential := by
  intro ht
  have hinj : Function.Injective (fun k : ℕ ↦ -((k : ℤ))) :=
    fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)
  refine Set.infinite_range_of_injective hinj ((ht 1 zero_lt_one).subset ?_)
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, intRightPotential_apply, Int.cast_neg, Int.cast_natCast]
  rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg k))]; exact zero_le_one

/-- `intLeftPotential` does not tend to infinity on `ℤ`, as it vanishes on all nonnegative
integers. -/
theorem not_tendstoInfty_intLeftPotential : ¬ TendstoInfty intLeftPotential := by
  intro ht
  refine Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))
    ((ht 1 zero_lt_one).subset ?_)
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, intLeftPotential_apply, Int.cast_natCast]
  rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg k))]; exact zero_le_one

/-- Every strict convex combination `n ↦ t * intRightPotential n + (1 - t) * intLeftPotential n`
(`0 < t < 1`) is both a network potential on `(intUnitConductance, 0)` and a function tending to
infinity. -/
theorem isNetworkPotential_and_tendstoInfty_convex_int {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsNetworkPotential intUnitConductance 0
        (fun n ↦ t * intRightPotential n + (1 - t) * intLeftPotential n) ∧
      TendstoInfty (fun n ↦ t * intRightPotential n + (1 - t) * intLeftPotential n) := by
  have hpot : (t • intRightPotential + (1 - t) • intLeftPotential) ∈
      potentialSet intUnitConductance 0 :=
    convex_potentialSet isEdgeConductance_intUnitConductance.isLocallyFiniteConductance 0
      isNetworkPotential_intRightPotential isNetworkPotential_intLeftPotential
      ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _)
  refine ⟨hpot, tendstoInfty_iff.mpr fun M hM ↦ ?_⟩
  let cmin : ℝ := min t (1 - t)
  have hcmin : 0 < cmin := lt_min ht0 (sub_pos.mpr ht1)
  let K : ℕ := ⌈M / cmin⌉₊
  refine (Finset.Icc (-(K : ℤ)) (K : ℤ)).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, intRightPotential_apply, intLeftPotential_apply] at hn
  have hbound : cmin * |(n : ℝ)| ≤ t * max (n : ℝ) 0 + (1 - t) * max (-(n : ℝ)) 0 := by
    rcases le_or_gt 0 (n : ℝ) with hnn | hneg
    · rw [abs_of_nonneg hnn, max_eq_left hnn, max_eq_right (by linarith), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (min_le_left t (1 - t)) hnn
    · rw [abs_of_neg hneg, max_eq_right hneg.le, max_eq_left (by linarith), mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (min_le_right t (1 - t)) (by linarith)
  obtain ⟨hl, hr⟩ := abs_le.mp
    (((le_div_iff₀' hcmin).mpr (hbound.trans hn)).trans (Nat.le_ceil _))
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩)

/-- The symmetric nearest-neighbor random walk on `ℤ` (`infConductanceKernel intUnitConductance`)
is recurrent at `0`. -/
theorem isRecurrent_intUnitConductance :
    (infConductanceKernel intUnitConductance).IsRecurrent 0 := by
  obtain ⟨hpot, htend⟩ :=
    isNetworkPotential_and_tendstoInfty_convex_int (t := 1 / 2) (by norm_num) (by norm_num)
  exact isRecurrent_of_isNetworkPotential_tendstoInfty SimpleGraph.connected_intLineGraph
    isEdgeConductance_intUnitConductance hpot htend

end IntegerLineWitnesses

/-! ### Transient exponential half-line counterexample on `ℕ` -/

section ExponentialHalfLineCounterexample

/-- Exponential nearest-neighbor conductances `c(n, n + 1) = 2 ^ n` on the half-line `ℕ`. -/
noncomputable def natExpConductance (x y : ℕ) : ℝ≥0 :=
  if y = x + 1 then (2 : ℝ≥0) ^ x else if x = y + 1 then (2 : ℝ≥0) ^ y else 0

theorem natExpConductance_def (x y : ℕ) :
    natExpConductance x y =
      if y = x + 1 then (2 : ℝ≥0) ^ x else if x = y + 1 then (2 : ℝ≥0) ^ y else 0 := by rfl

/-- `natExpConductance` is an edge conductance on `natHalfLineGraph`. -/
theorem isEdgeConductance_natExpConductance :
    IsEdgeConductance natHalfLineGraph natExpConductance := by
  rw [isEdgeConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [natExpConductance_def]; split_ifs <;> first | rfl | omega
  · rw [natHalfLineGraph_adj, natExpConductance_def]
    by_cases h1 : y = x + 1
    · subst h1; simp [pow_pos (by norm_num : (0 : ℝ≥0) < 2) x]
    · by_cases h2 : x = y + 1
      · subst h2; simp [h1, pow_pos (by norm_num : (0 : ℝ≥0) < 2) y]
      · simp [h1, h2, show x + 1 ≠ y by omega, show y + 1 ≠ x by omega]

/-- The random walk `infConductanceKernel natExpConductance` on the exponential half-line `ℕ` is
transient at `0`. -/
theorem isTransient_natExpConductance :
    (infConductanceKernel natExpConductance).IsTransient 0 :=
  natExpHalfLine_transient.2.2.2

/-- The geometric potential `h(n) = ∑ k ∈ Finset.range n, 2⁻¹ ^ k` on
`(ℕ, natExpConductance, 0)`. -/
noncomputable def natExpPotential (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ k

theorem natExpPotential_def (n : ℕ) :
    natExpPotential n = ∑ k ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ k := by rfl

@[simp]
private lemma natExpPotential_zero : natExpPotential 0 = 0 := by simp [natExpPotential_def]

private lemma natExpPotential_succ (n : ℕ) :
    natExpPotential (n + 1) = natExpPotential n + ((2 : ℝ)⁻¹) ^ n := by
  rw [natExpPotential_def, Finset.sum_range_succ, ← natExpPotential_def]

private lemma natExpPotential_eq_two_sub (n : ℕ) :
    natExpPotential n = 2 - 2 * ((2 : ℝ)⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [natExpPotential_succ, ih, pow_succ]; ring

private lemma natExpConductance_succ_self (n : ℕ) :
    (natExpConductance (n + 1) n : ℝ) = (2 : ℝ) ^ n := by
  rw [natExpConductance_def, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  norm_cast

private lemma natExpConductance_succ_succ (n : ℕ) :
    (natExpConductance (n + 1) (n + 2) : ℝ) = (2 : ℝ) ^ (n + 1) := by
  rw [natExpConductance_def, ite_eq_left_iff.mpr (by omega)]; norm_cast

/-- `natExpPotential` is a network potential on `(natExpConductance, 0)`. -/
theorem isNetworkPotential_natExpPotential :
    IsNetworkPotential natExpConductance 0 natExpPotential := by
  rw [isNetworkPotential_iff]
  refine ⟨fun n ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, natExpPotential_zero, ?_, ?_⟩
  · rw [isEdgeConductance_natExpConductance.discreteLaplacian_eq_sum,
      natHalfLineGraph_neighborFinset_zero, Finset.sum_singleton,
      natExpPotential_succ 0, natExpPotential_zero, natExpConductance_def]; norm_num
  · intro v hv
    rcases v with _ | n
    · exact absurd rfl hv
    · rw [isEdgeConductance_natExpConductance.discreteLaplacian_eq_sum,
        natHalfLineGraph_neighborFinset_succ, Finset.sum_pair (by omega),
        natExpConductance_succ_self, natExpConductance_succ_succ]
      have hd1 : natExpPotential n - natExpPotential (n + 1) = -(((2 : ℝ)⁻¹) ^ n) := by
        rw [natExpPotential_succ]; ring
      have hd2 : natExpPotential (n + 2) - natExpPotential (n + 1) = ((2 : ℝ)⁻¹) ^ (n + 1) := by
        rw [natExpPotential_succ]; ring
      have hp1 : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n = 1 := by rw [← mul_pow]; norm_num
      have hp2 : (2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [hd1, hd2, mul_neg, hp1, hp2, neg_add_cancel]

/-- Every network potential on `(natExpConductance, 0)` is equal to `natExpPotential`. -/
theorem eq_natExpPotential_of_isNetworkPotential {h : ℕ → ℝ}
    (hh : IsNetworkPotential natExpConductance 0 h) : h = natExpPotential := by
  have hstep : ∀ n : ℕ, h (n + 1) - h n = ((2 : ℝ)⁻¹) ^ n := fun n ↦ by
    induction n with
    | zero =>
      have h0 := hh.discreteLaplacian_root
      rw [isEdgeConductance_natExpConductance.discreteLaplacian_eq_sum,
        natHalfLineGraph_neighborFinset_zero, Finset.sum_singleton,
        natExpConductance_def] at h0
      norm_num at h0 ⊢; linarith
    | succ k ih =>
      have hk := hh.discreteLaplacian_of_ne (Nat.succ_ne_zero k)
      rw [isEdgeConductance_natExpConductance.discreteLaplacian_eq_sum,
        natHalfLineGraph_neighborFinset_succ, Finset.sum_pair (by omega),
        natExpConductance_succ_self, natExpConductance_succ_succ] at hk
      have hprev : (2 : ℝ) ^ k * (h k - h (k + 1)) = -1 := by
        rw [show h k - h (k + 1) = -(((2 : ℝ)⁻¹) ^ k) by linarith, mul_neg, ← mul_pow]
        norm_num
      have hnext : (2 : ℝ) ^ (k + 1) * (h (k + 2) - h (k + 1)) = 1 := by linarith
      have hpow_ne : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
      calc h (k + 2) - h (k + 1)
          = ((2 : ℝ) ^ (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 1) * (h (k + 2) - h (k + 1))) := by
              field_simp [hpow_ne]
        _ = ((2 : ℝ)⁻¹) ^ (k + 1) := by rw [hnext, mul_one, inv_pow]
  funext n
  induction n with
  | zero => rw [hh.apply_root, natExpPotential_zero]
  | succ k ih =>
    have hk := hstep k
    rw [natExpPotential_succ, ← ih]; linarith

/-- `(natExpConductance, 0)` admits a unique network potential. -/
theorem existsUnique_isNetworkPotential_natExpConductance :
    ∃! h : ℕ → ℝ, IsNetworkPotential natExpConductance 0 h :=
  ⟨natExpPotential, isNetworkPotential_natExpPotential,
    fun _ hh ↦ eq_natExpPotential_of_isNetworkPotential hh⟩

/-- `natExpPotential` is bounded above by `2` on `ℕ`, hence does not tend to infinity. -/
theorem not_tendstoInfty_natExpPotential : ¬ TendstoInfty natExpPotential := by
  intro ht
  have huniv : {n : ℕ | natExpPotential n ≤ 2} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, natExpPotential_eq_two_sub]
    have hnn : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ n := by positivity
    linarith
  exact Set.infinite_univ (huniv ▸ ht 2 (by norm_num))

/-- Counterexample on the infinite connected locally finite exponential half-line `ℕ`: there exists
a unique network potential on `(natExpConductance, 0)`, yet no network potential on
`(natExpConductance, 0)` tends to infinity. -/
theorem exists_unique_isNetworkPotential_and_not_tendstoInfty_natExp :
    Infinite ℕ ∧
      natHalfLineGraph.Connected ∧
      IsEdgeConductance natHalfLineGraph natExpConductance ∧
      (∃! h : ℕ → ℝ, IsNetworkPotential natExpConductance 0 h) ∧
      ∀ h : ℕ → ℝ, IsNetworkPotential natExpConductance 0 h → ¬ TendstoInfty h :=
  ⟨inferInstance, connected_natHalfLineGraph, isEdgeConductance_natExpConductance,
    existsUnique_isNetworkPotential_natExpConductance,
    fun _ hh ↦ eq_natExpPotential_of_isNetworkPotential hh ▸ not_tendstoInfty_natExpPotential⟩

end ExponentialHalfLineCounterexample

end Papers.arxiv_2502_17285

end
