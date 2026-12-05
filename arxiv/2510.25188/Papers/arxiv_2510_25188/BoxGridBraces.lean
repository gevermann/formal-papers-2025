module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "A Tight Lower Bound on Cubic
   Vertices and Upper Bounds on Thin and Non-thin edges in Planar Braces", arXiv:2510.25188,
   https://arxiv.org/abs/2510.25188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.MatchingCuts
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Topology.Path.Arc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Prism-Grid Planar Braces and the Three-Dimensional Cube

This module constructs and analyzes the Cartesian prism-grid family
`boxGridGraph r := cycleGraph 4 □ pathGraph r` on `Fin 4 × Fin r` under standard Lean axioms,
supporting the extremal tightness and thin-edge analysis of Koustav De (`arXiv:2510.25188`):

* **Hypercube isomorphism ($r = 2$)**: `hypercubeThreeIsoBoxGridTwo` exhibits an explicit graph
  isomorphism `SimpleGraph.hypercubeGraph 3 ≃g boxGridGraph 2`, establishing that the 3-cube $Q_3$
  is a 3-regular bipartite topologically planar brace with $8$ vertices, $12$ edges, and $8$ cubic
  vertices.
* **Bipartition and degree profile ($r \ge 2$)**: `boxGridGraph r` is bipartite with parts
  `boxGridLeft r` and `boxGridRight r`, has degree $3$ on the $8$ end-layer vertices (`j = 0` or
  `j = r - 1`) and degree $4$ on all $4(r - 2)$ interior-layer vertices, hence has exactly $8$
  cubic vertices (`ncard_cubic_boxGridGraph`).
* **Topological planarity**: `isTopologicallyPlanar_boxGridGraph` embeds `boxGridGraph r` for all
  `r : ℕ` via straight-line segments on concentric axis-aligned diamonds in `ℂ`.
* **Bracehood and cycle-edge tight cuts ($r \ge 2$)**: `isBrace_boxGridGraph` proves that
  `boxGridGraph r` is a brace for every `r ≥ 2`, and `cycleEdge_tightCut_le_three_boxGridGraph`
  proves that deleting any of the `4 * r` cycle edges (`boxGridCycleEdges r`) leaves only tight
  cuts with shore or co-shore of cardinality at most $3$.
-/

public section

namespace Papers.arxiv_2510_25188

open SimpleGraph Set Function

/-! ### Definition and Bipartition of `boxGridGraph` -/

/-- The prism-grid graph $C_4 \mathbin{\square} P_r$ on `Fin 4 × Fin r`, defined as the Cartesian
box product `cycleGraph 4 □ pathGraph r`. -/
def boxGridGraph (r : ℕ) : SimpleGraph (Fin 4 × Fin r) := cycleGraph 4 □ pathGraph r

/-- Unapplied definitional equation for `boxGridGraph`. -/
theorem boxGridGraph_def (r : ℕ) : boxGridGraph r = cycleGraph 4 □ pathGraph r := by rfl

/-- Adjacency in `boxGridGraph r` holds iff vertices share a layer and are `cycleGraph 4`-adjacent
or share a cycle coordinate and are `pathGraph r`-adjacent. -/
@[simp]
theorem boxGridGraph_adj {r : ℕ} {u v : Fin 4 × Fin r} :
    (boxGridGraph r).Adj u v ↔
      ((cycleGraph 4).Adj u.1 v.1 ∧ u.2 = v.2) ∨ ((pathGraph r).Adj u.2 v.2 ∧ u.1 = v.1) := by
  exact boxProd_adj

private lemma cycleGraph_four_adj_iff_mod_two {i₁ i₂ : Fin 4} :
    (cycleGraph 4).Adj i₁ i₂ ↔ i₁.val % 2 ≠ i₂.val % 2 := by
  fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- The even-parity partite class `{(i, j) | (i + j) % 2 = 0}` of `boxGridGraph r`. -/
def boxGridLeft (r : ℕ) : Set (Fin 4 × Fin r) := {p | (p.1.val + p.2.val) % 2 = 0}

/-- Definitional equation for `boxGridLeft`. -/
theorem boxGridLeft_def (r : ℕ) :
    boxGridLeft r = {p : Fin 4 × Fin r | (p.1.val + p.2.val) % 2 = 0} := by rfl

/-- Membership characterization for `boxGridLeft`. -/
@[simp]
theorem mem_boxGridLeft_iff {r : ℕ} {p : Fin 4 × Fin r} :
    p ∈ boxGridLeft r ↔ (p.1.val + p.2.val) % 2 = 0 := by rfl

/-- The odd-parity partite class `{(i, j) | (i + j) % 2 = 1}` of `boxGridGraph r`. -/
def boxGridRight (r : ℕ) : Set (Fin 4 × Fin r) := {p | (p.1.val + p.2.val) % 2 = 1}

/-- Definitional equation for `boxGridRight`. -/
theorem boxGridRight_def (r : ℕ) :
    boxGridRight r = {p : Fin 4 × Fin r | (p.1.val + p.2.val) % 2 = 1} := by rfl

/-- Membership characterization for `boxGridRight`. -/
@[simp]
theorem mem_boxGridRight_iff {r : ℕ} {p : Fin 4 × Fin r} :
    p ∈ boxGridRight r ↔ (p.1.val + p.2.val) % 2 = 1 := by rfl

/-- The partite classes `boxGridLeft r` and `boxGridRight r` cover all vertices. -/
theorem boxGridLeft_union_boxGridRight (r : ℕ) :
    boxGridLeft r ∪ boxGridRight r = Set.univ := by
  ext p; simp only [mem_union, mem_boxGridLeft_iff, mem_boxGridRight_iff, mem_univ, iff_true]
  omega

/-- `boxGridGraph r` is bipartite with explicit partite sets `boxGridLeft r` and
`boxGridRight r`. -/
theorem isBipartiteWith_boxGridGraph (r : ℕ) :
    (boxGridGraph r).IsBipartiteWith (boxGridLeft r) (boxGridRight r) where
  disjoint := Set.disjoint_left.mpr fun p hp₀ hp₁ ↦ by
    rw [mem_boxGridLeft_iff] at hp₀; rw [mem_boxGridRight_iff] at hp₁; omega
  mem_of_adj u v hadj := by
    rw [boxGridGraph_adj] at hadj
    simp only [mem_boxGridLeft_iff, mem_boxGridRight_iff]
    rcases hadj with ⟨hc, hj⟩ | ⟨hp, hi⟩
    · rw [cycleGraph_four_adj_iff_mod_two] at hc
      have := congrArg Fin.val hj; omega
    · rw [pathGraph_adj] at hp
      have := congrArg Fin.val hi; omega

/-- Every prism-grid graph `boxGridGraph r` is bipartite. -/
theorem isBipartite_boxGridGraph (r : ℕ) : (boxGridGraph r).IsBipartite := by
  refine ⟨Coloring.mk (fun p : Fin 4 × Fin r ↦ if (p.1.val + p.2.val) % 2 = 0 then (0 : Fin 2)
    else 1) fun hadj ↦ ?_⟩
  rcases (isBipartiteWith_boxGridGraph r).mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp_all

/-! ### Explicit Graph Isomorphism `hypercubeGraph 3 ≃g boxGridGraph 2` -/

private def grayToFinFour : Bool → Bool → Fin 4
  | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3

private def finFourBitZero : Fin 4 → Bool
  | 0 => false | 1 => true | 2 => true | 3 => false

private def finFourBitOne : Fin 4 → Bool
  | 0 => false | 1 => false | 2 => true | 3 => true

private def hypercubeThreeEquivBoxGridTwo : (Fin 3 → Bool) ≃ Fin 4 × Fin 2 where
  toFun x := (grayToFinFour (x 0) (x 1), if x 2 then 1 else 0)
  invFun p k :=
    match k with
    | 0 => finFourBitZero p.1 | 1 => finFourBitOne p.1 | 2 => decide (p.2 = 1)
  left_inv x := by
    funext k
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [grayToFinFour, finFourBitZero, finFourBitOne, h0, h1, h2]
  right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- Explicit Gray-code graph isomorphism between the 3-dimensional hypercube
`SimpleGraph.hypercubeGraph 3` ($Q_3$) and the $2$-layer prism grid `boxGridGraph 2`
($C_4 \mathbin{\square} P_2$). -/
def hypercubeThreeIsoBoxGridTwo : SimpleGraph.hypercubeGraph 3 ≃g boxGridGraph 2 where
  toEquiv := hypercubeThreeEquivBoxGridTwo
  map_rel_iff' := by
    intro x y
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := hypercubeThreeEquivBoxGridTwo.symm.surjective x
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := hypercubeThreeEquivBoxGridTwo.symm.surjective y
    simp only [Equiv.apply_symm_apply, boxGridGraph_adj, cycleGraph_four_adj_iff_mod_two,
      pathGraph_adj, hypercubeGraph_adj]
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      dsimp only [hypercubeThreeEquivBoxGridTwo, finFourBitZero, finFourBitOne] <;> decide

/-- Forward evaluation formula for `hypercubeThreeIsoBoxGridTwo`. -/
theorem hypercubeThreeIsoBoxGridTwo_apply (x : Fin 3 → Bool) :
    hypercubeThreeIsoBoxGridTwo x =
      (match x 0, x 1 with
        | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3,
        if x 2 then 1 else 0) := by rfl

/-- Inverse evaluation formula for `hypercubeThreeIsoBoxGridTwo`. -/
theorem hypercubeThreeIsoBoxGridTwo_symm_apply (p : Fin 4 × Fin 2) (k : Fin 3) :
    hypercubeThreeIsoBoxGridTwo.symm p k =
      match k with
      | 0 => decide (p.1 = 1 ∨ p.1 = 2)
      | 1 => decide (p.1 = 2 ∨ p.1 = 3)
      | 2 => decide (p.2 = 1) := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- The 3-cube `SimpleGraph.hypercubeGraph 3` is bipartite. -/
theorem isBipartite_hypercubeGraph_three : (SimpleGraph.hypercubeGraph 3).IsBipartite := by
  obtain ⟨c⟩ := isBipartite_boxGridGraph 2
  exact ⟨c.comp hypercubeThreeIsoBoxGridTwo.toHom⟩

/-! ### Vertex Neighborhoods, Cubic Vertex Count, and Cycle Edges -/

private lemma cycleGraph_four_neighborSet (i : Fin 4) :
    (cycleGraph 4).neighborSet i = {i + 1, i - 1} := by
  ext k; simp only [mem_neighborSet, mem_insert_iff, mem_singleton_iff]
  fin_cases i <;> fin_cases k <;> decide

private lemma fin_four_add_one_ne_sub_one (i : Fin 4) : i + 1 ≠ i - 1 := by
  fin_cases i <;> decide

private lemma ncard_neighborSet_boxGridGraph_eq {r : ℕ} (i : Fin 4) (j : Fin r) :
    ((boxGridGraph r).neighborSet (i, j)).ncard =
      2 + ((pathGraph r).neighborSet j).ncard := by
  have hset : (boxGridGraph r).neighborSet (i, j) =
      {(i + 1, j), (i - 1, j)} ∪ ((fun b : Fin r ↦ (i, b)) '' (pathGraph r).neighborSet j) := by
    ext ⟨a, b⟩
    have hcyc : (cycleGraph 4).Adj i a ↔ a = i + 1 ∨ a = i - 1 := by
      simpa [mem_neighborSet] using Set.ext_iff.mp (cycleGraph_four_neighborSet i) a
    simp only [mem_neighborSet, boxGridGraph_adj, hcyc, mem_union, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq, mem_image]
    refine ⟨?_, ?_⟩
    · rintro (⟨ha | ha, rfl⟩ | ⟨hp, rfl⟩)
      exacts [Or.inl (Or.inl ⟨ha, rfl⟩), Or.inl (Or.inr ⟨ha, rfl⟩), Or.inr ⟨b, hp, rfl, rfl⟩]
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨_, hp, rfl, rfl⟩)
      exacts [Or.inl ⟨Or.inl rfl, rfl⟩, Or.inl ⟨Or.inr rfl, rfl⟩, Or.inr ⟨hp, rfl⟩]
  have hdisj : Disjoint ({(i + 1, j), (i - 1, j)} : Set (Fin 4 × Fin r))
      ((fun b : Fin r ↦ (i, b)) '' (pathGraph r).neighborSet j) := by
    rw [Set.disjoint_left]; rintro _ hmem ⟨b, hb, heq⟩
    have hbj : b ≠ j := (pathGraph r).ne_of_adj hb.symm
    rcases hmem with h1 | h2
    · exact hbj (congrArg Prod.snd (heq.trans h1))
    · exact hbj (congrArg Prod.snd (heq.trans (mem_singleton_iff.mp h2)))
  have hpair : ({(i + 1, j), (i - 1, j)} : Set (Fin 4 × Fin r)).ncard = 2 :=
    Set.ncard_pair fun h ↦ fin_four_add_one_ne_sub_one i (congrArg Prod.fst h)
  have hinj : Injective (fun b : Fin r ↦ (i, b)) := fun _ _ h ↦ congrArg Prod.snd h
  rw [hset, Set.ncard_union_eq hdisj, hpair, Set.ncard_image_of_injective _ hinj]

/-- Every vertex in an end layer (`p.2.val = 0` or `p.2.val + 1 = r`) of `boxGridGraph r`
(`2 ≤ r`) has degree $3$. -/
theorem ncard_neighborSet_boxGridGraph_of_end {r : ℕ} (hr : 2 ≤ r) {p : Fin 4 × Fin r}
    (hp : p.2.val = 0 ∨ p.2.val + 1 = r) :
    ((boxGridGraph r).neighborSet p).ncard = 3 := by
  rcases p with ⟨i, j⟩
  dsimp only at hp
  rw [ncard_neighborSet_boxGridGraph_eq]
  rcases hp with hj0 | hjr
  · have hset : (pathGraph r).neighborSet j = {⟨1, by omega⟩} := by
      ext b; simp only [mem_neighborSet, pathGraph_adj, mem_singleton_iff, Fin.ext_iff]; omega
    rw [hset, Set.ncard_singleton]
  · have hset : (pathGraph r).neighborSet j = {⟨j.val - 1, by omega⟩} := by
      ext b; simp only [mem_neighborSet, pathGraph_adj, mem_singleton_iff, Fin.ext_iff]
      have := b.isLt; omega
    rw [hset, Set.ncard_singleton]

/-- Every vertex in an interior layer (`0 < p.2.val` and `p.2.val + 1 < r`) of `boxGridGraph r`
has degree $4$. -/
theorem ncard_neighborSet_boxGridGraph_of_interior {r : ℕ} {p : Fin 4 × Fin r}
    (hp₀ : 0 < p.2.val) (hpr : p.2.val + 1 < r) :
    ((boxGridGraph r).neighborSet p).ncard = 4 := by
  rcases p with ⟨i, j⟩
  dsimp only at hp₀ hpr
  rw [ncard_neighborSet_boxGridGraph_eq]
  let j_prev : Fin r := ⟨j.val - 1, by omega⟩
  let j_next : Fin r := ⟨j.val + 1, hpr⟩
  have hset : (pathGraph r).neighborSet j = {j_prev, j_next} := by
    ext b; simp only [mem_neighborSet, pathGraph_adj, mem_insert_iff, mem_singleton_iff,
      Fin.ext_iff, j_prev, j_next]; omega
  rw [hset, Set.ncard_pair (Fin.ne_of_val_ne (by dsimp [j_prev, j_next]; omega))]

/-- Characterization of the cubic vertices of `boxGridGraph r` (`2 ≤ r`) as the two end layers
`j = 0` and `j = r - 1`. -/
theorem cubic_set_boxGridGraph_eq {r : ℕ} (hr : 2 ≤ r) :
    {p : Fin 4 × Fin r | ((boxGridGraph r).neighborSet p).ncard = 3} =
      {p : Fin 4 × Fin r | p.2.val = 0 ∨ p.2.val + 1 = r} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h3 ↦ ?_, ncard_neighborSet_boxGridGraph_of_end hr⟩
  by_contra hnot; push Not at hnot
  have := p.2.isLt
  have := ncard_neighborSet_boxGridGraph_of_interior (p := p) (by omega) (by omega)
  omega

/-- For every `r ≥ 2`, `boxGridGraph r` has exactly $8$ cubic vertices. -/
theorem ncard_cubic_boxGridGraph {r : ℕ} (hr : 2 ≤ r) :
    {p : Fin 4 × Fin r | ((boxGridGraph r).neighborSet p).ncard = 3}.ncard = 8 := by
  rw [cubic_set_boxGridGraph_eq hr]
  let j₀ : Fin r := ⟨0, by omega⟩
  let j₁ : Fin r := ⟨r - 1, by omega⟩
  have hprod : {p : Fin 4 × Fin r | p.2.val = 0 ∨ p.2.val + 1 = r} =
      (Set.univ : Set (Fin 4)) ×ˢ ({j₀, j₁} : Set (Fin r)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, mem_prod, mem_univ, mem_insert_iff, mem_singleton_iff, true_and,
      Fin.ext_iff, j₀, j₁]
    have := j.isLt; omega
  rw [hprod, Set.ncard_prod, Set.ncard_univ, Nat.card_fin,
    Set.ncard_pair (Fin.ne_of_val_ne (by dsimp [j₀, j₁]; omega))]

/-- Every vertex of `SimpleGraph.hypercubeGraph 3` ($Q_3$) has degree $3$. -/
theorem ncard_neighborSet_hypercubeGraph_three (x : Fin 3 → Bool) :
    ((SimpleGraph.hypercubeGraph 3).neighborSet x).ncard = 3 := by
  have himg : hypercubeThreeIsoBoxGridTwo '' ((SimpleGraph.hypercubeGraph 3).neighborSet x) =
      (boxGridGraph 2).neighborSet (hypercubeThreeIsoBoxGridTwo x) := by
    ext p; simp only [mem_image, mem_neighborSet]
    refine ⟨fun ⟨_, hxy, h⟩ ↦ h ▸ hypercubeThreeIsoBoxGridTwo.map_rel_iff.mpr hxy, fun hp ↦
      ⟨hypercubeThreeIsoBoxGridTwo.symm p, ?_, hypercubeThreeIsoBoxGridTwo.apply_symm_apply p⟩⟩
    rwa [← hypercubeThreeIsoBoxGridTwo.map_rel_iff, hypercubeThreeIsoBoxGridTwo.apply_symm_apply]
  rw [← Set.ncard_image_of_injective _ hypercubeThreeIsoBoxGridTwo.injective, himg]
  have := (hypercubeThreeIsoBoxGridTwo x).2.isLt
  exact ncard_neighborSet_boxGridGraph_of_end (by omega) (by omega)

/-- The 3-cube `SimpleGraph.hypercubeGraph 3` ($Q_3$) has exactly $12$ edges. -/
theorem ncard_edgeSet_hypercubeGraph_three :
    (SimpleGraph.hypercubeGraph 3).edgeSet.ncard = 12 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 := (SimpleGraph.hypercubeGraph 3).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).degree x = 3 := fun x ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset, ncard_neighborSet_hypercubeGraph_three]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul] at h2
  omega

/-- The set of $4r$ cycle-layer edges `s((i₁, j), (i₂, j))` of `boxGridGraph r`. -/
def boxGridCycleEdges (r : ℕ) : Set (Sym2 (Fin 4 × Fin r)) :=
  {e | ∃ (i₁ i₂ : Fin 4) (j : Fin r), (cycleGraph 4).Adj i₁ i₂ ∧ e = s((i₁, j), (i₂, j))}

/-- Definitional equation for `boxGridCycleEdges`. -/
theorem boxGridCycleEdges_def (r : ℕ) :
    boxGridCycleEdges r = {e | ∃ (i₁ i₂ : Fin 4) (j : Fin r),
      (cycleGraph 4).Adj i₁ i₂ ∧ e = s((i₁, j), (i₂, j))} := by rfl

/-- Membership characterization for `boxGridCycleEdges`. -/
@[simp]
theorem mem_boxGridCycleEdges_iff {r : ℕ} {e : Sym2 (Fin 4 × Fin r)} :
    e ∈ boxGridCycleEdges r ↔
      ∃ (i₁ i₂ : Fin 4) (j : Fin r), (cycleGraph 4).Adj i₁ i₂ ∧ e = s((i₁, j), (i₂, j)) := by
  rfl

/-- Every cycle-layer edge in `boxGridCycleEdges r` is an edge of `boxGridGraph r`. -/
theorem boxGridCycleEdges_subset_edgeSet (r : ℕ) :
    boxGridCycleEdges r ⊆ (boxGridGraph r).edgeSet := by
  rintro e ⟨i₁, i₂, j, hadj, rfl⟩
  exact (mem_edgeSet _).mpr (boxGridGraph_adj.mpr (Or.inl ⟨hadj, rfl⟩))

/-- `boxGridGraph r` contains exactly $4r$ cycle-layer edges. -/
theorem ncard_boxGridCycleEdges (r : ℕ) : (boxGridCycleEdges r).ncard = 4 * r := by
  let f : Fin 4 × Fin r → Sym2 (Fin 4 × Fin r) := fun p ↦ s((p.1, p.2), (p.1 + 1, p.2))
  have hrange : Set.range f = boxGridCycleEdges r := by
    ext e; simp only [mem_range, mem_boxGridCycleEdges_iff, f]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨i, i + 1, j, by fin_cases i <;> decide, rfl⟩
    · rintro ⟨i₁, i₂, j, hadj, rfl⟩
      have hstep : i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 := by
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact False.elim (by revert hadj; decide) | simp
      rcases hstep with rfl | rfl
      · exact ⟨(i₁, j), rfl⟩
      · exact ⟨(i₂, j), Sym2.eq_swap⟩
  have hinj : Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hi1 : i₁ = i₂ + 1 := congrArg Prod.fst h1
      have hi2 : i₁ + 1 = i₂ := congrArg Prod.fst h2
      subst hi1; fin_cases i₂ <;> revert hi2 <;> decide
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-! ### Topological Planarity via Concentric Axis-Aligned Diamonds -/

private noncomputable def diamondDir : Fin 4 → ℂ
  | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I

private noncomputable def boxGridPlanarVertex {r : ℕ} (p : Fin 4 × Fin r) : ℂ :=
  ((p.2.val + 1 : ℕ) : ℂ) * diamondDir p.1

private lemma diamondDir_re_im (i : Fin 4) :
    (diamondDir i).re = (match i with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0) ∧
      (diamondDir i).im = (match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1) := by
  fin_cases i <;> simp [diamondDir]

private lemma diamondDir_l1 (i : Fin 4) : |(diamondDir i).re| + |(diamondDir i).im| = 1 := by
  rcases diamondDir_re_im i with ⟨hre, him⟩; fin_cases i <;> simp_all

private lemma boxGridPlanarVertex_re_im {r : ℕ} (p : Fin 4 × Fin r) :
    (boxGridPlanarVertex p).re = ((p.2.val + 1 : ℕ) : ℝ) * (diamondDir p.1).re ∧
      (boxGridPlanarVertex p).im = ((p.2.val + 1 : ℕ) : ℝ) * (diamondDir p.1).im := by
  rcases p with ⟨i, j⟩; fin_cases i <;> simp [boxGridPlanarVertex, diamondDir]

private lemma boxGridPlanarVertex_axis {r : ℕ} (p : Fin 4 × Fin r) :
    (boxGridPlanarVertex p).re = 0 ∨ (boxGridPlanarVertex p).im = 0 := by
  rcases boxGridPlanarVertex_re_im p with ⟨hre, him⟩
  rcases p with ⟨i, _⟩; fin_cases i <;> simp_all [diamondDir]

private lemma boxGridPlanarVertex_l1 {r : ℕ} (p : Fin 4 × Fin r) :
    |(boxGridPlanarVertex p).re| + |(boxGridPlanarVertex p).im| = ((p.2.val + 1 : ℕ) : ℝ) := by
  rcases boxGridPlanarVertex_re_im p with ⟨hre, him⟩
  have hpos : (0 : ℝ) < ((p.2.val + 1 : ℕ) : ℝ) := by positivity
  rw [hre, him, abs_mul, abs_mul, abs_of_pos hpos, ← mul_add, diamondDir_l1, mul_one]

private lemma injective_diamondDir : Injective diamondDir := by
  intro i₁ i₂ h
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | rfl | (exfalso; simp [diamondDir] at hre him; done)
    | (exfalso; simp [diamondDir] at hre him; linarith)

private lemma injective_boxGridPlanarVertex (r : ℕ) :
    Injective (boxGridPlanarVertex (r := r)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hl1 : (((j₁.val + 1 : ℕ) : ℝ)) = ((j₂.val + 1 : ℕ) : ℝ) := by
    rw [← boxGridPlanarVertex_l1 (i₁, j₁), ← boxGridPlanarVertex_l1 (i₂, j₂), h]
  have hj : j₁ = j₂ := Fin.ext (by have := Nat.cast_injective hl1; omega)
  subst hj
  have hne : (((j₁.val + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Prod.ext (injective_diamondDir (mul_left_cancel₀ hne h)) rfl

private lemma diamond_cycle_props {i₁ i₂ : Fin 4} (hc : (cycleGraph 4).Adj i₁ i₂)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let u := (1 - t) • diamondDir i₁ + t • diamondDir i₂
    (u.re ≠ 0 ∧ u.im ≠ 0) ∧ |u.re| + |u.im| = 1 := by
  intro u
  have hure : u.re = (1 - t) * (diamondDir i₁).re + t * (diamondDir i₂).re := by
    simp [u, Complex.real_smul]
  have huim : u.im = (1 - t) * (diamondDir i₁).im + t * (diamondDir i₂).im := by
    simp [u, Complex.real_smul]
  rw [hure, huim]; fin_cases i₁ <;> fin_cases i₂
  all_goals first
    | exact False.elim (by revert hc; decide)
    | (simp only [diamondDir, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, mul_zero, add_zero, zero_add, mul_one, mul_neg];
       refine ⟨⟨by linarith, by linarith⟩, ?_⟩;
       (first | rw [abs_of_pos (by linarith)] | rw [abs_of_neg (by linarith)]);
       (first | rw [abs_of_pos (by linarith)] | rw [abs_of_neg (by linarith)]); linarith)

private lemma diamond_cycle_disjoint {i₁ i₂ i₁' i₂' : Fin 4}
    (hc : (cycleGraph 4).Adj i₁ i₂) (hc' : (cycleGraph 4).Adj i₁' i₂')
    (hne : s(i₁, i₂) ≠ s(i₁', i₂')) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - s) • diamondDir i₁ + s • diamondDir i₂ ≠
      (1 - t) • diamondDir i₁' + t • diamondDir i₂' := by
  intro heq
  have hre : (1 - s) * (diamondDir i₁).re + s * (diamondDir i₂).re =
      (1 - t) * (diamondDir i₁').re + t * (diamondDir i₂').re := by
    simpa [Complex.real_smul] using congrArg Complex.re heq
  have him : (1 - s) * (diamondDir i₁).im + s * (diamondDir i₂).im =
      (1 - t) * (diamondDir i₁').im + t * (diamondDir i₂').im := by
    simpa [Complex.real_smul] using congrArg Complex.im heq
  rw [(diamondDir_re_im i₁).1, (diamondDir_re_im i₂).1,
    (diamondDir_re_im i₁').1, (diamondDir_re_im i₂').1] at hre
  rw [(diamondDir_re_im i₁).2, (diamondDir_re_im i₂).2,
    (diamondDir_re_im i₁').2, (diamondDir_re_im i₂').2] at him
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | exact False.elim (by revert hc; decide)
    | (fin_cases i₁' <;> fin_cases i₂' <;> first
        | exact False.elim (by revert hc'; decide) | exact hne (by decide) | linarith)

private lemma cycle_segment_props {r : ℕ} {i₁ i₂ : Fin 4} (hc : (cycleGraph 4).Adj i₁ i₂)
    (j : Fin r) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let z := (1 - t) • boxGridPlanarVertex (i₁, j) + t • boxGridPlanarVertex (i₂, j)
    (z.re ≠ 0 ∧ z.im ≠ 0) ∧ |z.re| + |z.im| = ((j.val + 1 : ℕ) : ℝ) := by
  intro z
  have hR : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
  let u := (1 - t) • diamondDir i₁ + t • diamondDir i₂
  have hz : z = ((j.val + 1 : ℕ) : ℂ) * u := by
    simp only [z, u, boxGridPlanarVertex, Complex.real_smul]; ring
  have hre : z.re = ((j.val + 1 : ℕ) : ℝ) * u.re := by rw [hz]; simp
  have him : z.im = ((j.val + 1 : ℕ) : ℝ) * u.im := by rw [hz]; simp
  obtain ⟨⟨hure, huim⟩, hul1⟩ := diamond_cycle_props hc ht0 ht1
  refine ⟨⟨hre ▸ mul_ne_zero hR.ne' hure, him ▸ mul_ne_zero hR.ne' huim⟩, ?_⟩
  rw [hre, him, abs_mul, abs_mul, abs_of_pos hR, ← mul_add, hul1, mul_one]

private lemma radial_segment_props {r : ℕ} (i : Fin 4) {j₁ j₂ : Fin r}
    (hp : (pathGraph r).Adj j₁ j₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let z := (1 - t) • boxGridPlanarVertex (i, j₁) + t • boxGridPlanarVertex (i, j₂)
    let ρ := (1 - t) * ((j₁.val + 1 : ℕ) : ℝ) + t * ((j₂.val + 1 : ℕ) : ℝ)
    z = (ρ : ℂ) * diamondDir i ∧ (z.re = 0 ∨ z.im = 0) ∧ |z.re| + |z.im| = ρ ∧
      ((min j₁.val j₂.val + 1 : ℕ) : ℝ) < ρ ∧ ρ < ((min j₁.val j₂.val + 2 : ℕ) : ℝ) := by
  intro z ρ
  have hz : z = (ρ : ℂ) * diamondDir i := by
    simp only [z, ρ, boxGridPlanarVertex, Complex.real_smul]; push_cast; ring
  have hbounds : ((min j₁.val j₂.val + 1 : ℕ) : ℝ) < ρ ∧
      ρ < ((min j₁.val j₂.val + 2 : ℕ) : ℝ) := by
    rcases pathGraph_adj.mp hp with h12 | h21
    · have hj2 : ((j₂.val + 1 : ℕ) : ℝ) = ((j₁.val + 1 : ℕ) : ℝ) + 1 := by
        rw [← h12]; push_cast; ring
      rw [show min j₁.val j₂.val = j₁.val by omega]; dsimp only [ρ]; rw [hj2]
      push_cast; exact ⟨by linarith, by linarith⟩
    · have hj1 : ((j₁.val + 1 : ℕ) : ℝ) = ((j₂.val + 1 : ℕ) : ℝ) + 1 := by
        rw [← h21]; push_cast; ring
      rw [show min j₁.val j₂.val = j₂.val by omega]; dsimp only [ρ]; rw [hj1]
      push_cast; exact ⟨by linarith, by linarith⟩
  have hρpos : 0 < ρ := lt_of_le_of_lt (by positivity) hbounds.1
  have hre : z.re = ρ * (diamondDir i).re := by rw [hz]; simp
  have him : z.im = ρ * (diamondDir i).im := by rw [hz]; simp
  have haxis : z.re = 0 ∨ z.im = 0 := by
    rw [hre, him]; rcases diamondDir_re_im i with ⟨_, _⟩; fin_cases i <;> simp_all
  have hl1 : |z.re| + |z.im| = ρ := by
    rw [hre, him, abs_mul, abs_mul, abs_of_pos hρpos, ← mul_add, diamondDir_l1, mul_one]
  exact ⟨hz, haxis, hl1, hbounds⟩

/-- Every prism-grid graph `boxGridGraph r` (`r : ℕ`) is topologically planar. -/
theorem isTopologicallyPlanar_boxGridGraph (r : ℕ) :
    (boxGridGraph r).IsTopologicallyPlanar := by
  refine ((isPlanarDrawing_iff (ν := boxGridPlanarVertex)
    (γ := fun u v _ ↦ _root_.Path.segment (boxGridPlanarVertex u) (boxGridPlanarVertex v))).mpr
    ⟨injective_boxGridPlanarVertex r, fun u v h ↦ _root_.Path.segment_injective_of_ne
      ((injective_boxGridPlanarVertex r).ne h.ne), ?_, ?_, ?_⟩).isTopologicallyPlanar
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w ⟨t, ht, htw⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
    rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
    rcases boxGridGraph_adj.mp h with ⟨hc, hj⟩ | ⟨hp, hi⟩
    · dsimp only at hc hj; subst hj
      obtain ⟨⟨hre, him⟩, _⟩ := cycle_segment_props hc j₁ ht0 ht1
      exact (boxGridPlanarVertex_axis w).elim
        (fun hw ↦ hre (htw ▸ hw)) (fun hw ↦ him (htw ▸ hw))
    · dsimp only at hp hi; subst hi
      obtain ⟨_, _, hl1, hlo, hhi⟩ := radial_segment_props i₁ hp ht0 ht1
      have hwl1 : ((w.2.val + 1 : ℕ) : ℝ) =
          |((1 - (t : ℝ)) • boxGridPlanarVertex (i₁, j₁) +
            (t : ℝ) • boxGridPlanarVertex (i₁, j₂)).re| +
          |((1 - (t : ℝ)) • boxGridPlanarVertex (i₁, j₁) +
            (t : ℝ) • boxGridPlanarVertex (i₁, j₂)).im| := by rw [htw, boxGridPlanarVertex_l1]
      rw [hl1] at hwl1; rw [← hwl1] at hlo hhi
      have : min j₁.val j₂.val + 1 < w.2.val + 1 := by exact_mod_cast hlo
      have : w.2.val + 1 < min j₁.val j₂.val + 2 := by exact_mod_cast hhi
      omega
  · intro u v u' v' h h' hne; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hst
    rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
    rcases u' with ⟨i₁', j₁'⟩; rcases v' with ⟨i₂', j₂'⟩
    rcases boxGridGraph_adj.mp h with ⟨hc, hj⟩ | ⟨hp, hi⟩ <;>
      rcases boxGridGraph_adj.mp h' with ⟨hc', hj'⟩ | ⟨hp', hi'⟩
    · dsimp only at hc hj hc' hj'; subst hj; subst hj'
      obtain ⟨_, hl1⟩ := cycle_segment_props hc j₁ hs0 hs1
      obtain ⟨_, hl1'⟩ := cycle_segment_props hc' j₁' ht0 ht1
      have hj_eq : j₁ = j₁' := Fin.ext <| by
        have : ((j₁.val + 1 : ℕ) : ℝ) = ((j₁'.val + 1 : ℕ) : ℝ) := by rw [← hl1, ← hl1', hst]
        have := Nat.cast_injective this; omega
      subst hj_eq
      have hne_c : s(i₁, i₂) ≠ s(i₁', i₂') := fun heq ↦ hne <|
        (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl)
          (fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; exact Sym2.eq_swap)
      have hRne : (((j₁.val + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine diamond_cycle_disjoint hc hc' hne_c hs0 hs1 ht0 ht1 (mul_left_cancel₀ hRne ?_)
      have h1 : ((j₁.val + 1 : ℕ) : ℂ) *
          ((1 - (s : ℝ)) • diamondDir i₁ + (s : ℝ) • diamondDir i₂) =
          (1 - (s : ℝ)) • boxGridPlanarVertex (i₁, j₁) +
            (s : ℝ) • boxGridPlanarVertex (i₂, j₁) := by
        simp only [boxGridPlanarVertex, Complex.real_smul]; ring
      have h2 : ((j₁.val + 1 : ℕ) : ℂ) *
          ((1 - (t : ℝ)) • diamondDir i₁' + (t : ℝ) • diamondDir i₂') =
          (1 - (t : ℝ)) • boxGridPlanarVertex (i₁', j₁) +
            (t : ℝ) • boxGridPlanarVertex (i₂', j₁) := by
        simp only [boxGridPlanarVertex, Complex.real_smul]; ring
      rw [h1, h2, hst.symm]
    · dsimp only at hc hj hp' hi'; subst hj; subst hi'
      obtain ⟨⟨hre, him⟩, _⟩ := cycle_segment_props hc j₁ hs0 hs1
      obtain ⟨_, haxis, _, _, _⟩ := radial_segment_props i₁' hp' ht0 ht1
      exact haxis.elim (fun h ↦ hre (hst.symm ▸ h)) (fun h ↦ him (hst.symm ▸ h))
    · dsimp only at hp hi hc' hj'; subst hi; subst hj'
      obtain ⟨_, haxis, _, _, _⟩ := radial_segment_props i₁ hp hs0 hs1
      obtain ⟨⟨hre', him'⟩, _⟩ := cycle_segment_props hc' j₁' ht0 ht1
      exact haxis.elim (fun h ↦ hre' (hst ▸ h)) (fun h ↦ him' (hst ▸ h))
    · dsimp only at hp hi hp' hi'; subst hi; subst hi'
      obtain ⟨hz, _, hl1, hlo, hhi⟩ := radial_segment_props i₁ hp hs0 hs1
      obtain ⟨hz', _, hl1', hlo', hhi'⟩ := radial_segment_props i₁' hp' ht0 ht1
      have hρ_eq : (1 - (t : ℝ)) * ((j₁'.val + 1 : ℕ) : ℝ) +
          (t : ℝ) * ((j₂'.val + 1 : ℕ) : ℝ) =
          (1 - (s : ℝ)) * ((j₁.val + 1 : ℕ) : ℝ) +
          (s : ℝ) * ((j₂.val + 1 : ℕ) : ℝ) := by rw [← hl1', ← hl1, hst]
      have hρ_ne : (((1 - (s : ℝ)) * ((j₁.val + 1 : ℕ) : ℝ) +
          (s : ℝ) * ((j₂.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt (by positivity) hlo).ne'
      have hi_eq : i₁ = i₁' :=
        injective_diamondDir (mul_left_cancel₀ hρ_ne (by rw [← hz, ← hst, hz', hρ_eq]))
      subst hi_eq; rw [hρ_eq] at hlo' hhi'
      have : min j₁.val j₂.val + 1 < min j₁'.val j₂'.val + 2 := by
        exact_mod_cast lt_trans hlo hhi'
      have : min j₁'.val j₂'.val + 1 < min j₁.val j₂.val + 2 := by
        exact_mod_cast lt_trans hlo' hhi
      have : min j₁.val j₂.val = min j₁'.val j₂'.val := by omega
      apply hne
      rcases pathGraph_adj.mp hp with h12 | h21 <;> rcases pathGraph_adj.mp hp' with h12' | h21'
      · rw [show j₁ = j₁' from Fin.ext (by omega), show j₂ = j₂' from Fin.ext (by omega)]
      · rw [show j₁ = j₂' from Fin.ext (by omega), show j₂ = j₁' from Fin.ext (by omega),
          Sym2.eq_swap]
      · rw [show j₁ = j₂' from Fin.ext (by omega), show j₂ = j₁' from Fin.ext (by omega),
          Sym2.eq_swap]
      · rw [show j₁ = j₁' from Fin.ext (by omega), show j₂ = j₂' from Fin.ext (by omega)]

/-- The 3-cube `SimpleGraph.hypercubeGraph 3` ($Q_3$) is topologically planar. -/
theorem isTopologicallyPlanar_hypercubeGraph_three :
    (SimpleGraph.hypercubeGraph 3).IsTopologicallyPlanar :=
  hypercubeThreeIsoBoxGridTwo.isTopologicallyPlanar_iff.mpr (isTopologicallyPlanar_boxGridGraph 2)

/-! ### Matching-Coveredness of `boxGridGraph r` (`1 ≤ r`) -/

private lemma connected_pathGraph {r : ℕ} (hr : 1 ≤ r) : (pathGraph r).Connected := by
  let j₀ : Fin r := ⟨0, hr⟩
  have hreach : ∀ (k : ℕ) (hk : k < r), (pathGraph r).Reachable j₀ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact .refl j₀
    | succ m ih =>
      exact fun hm ↦ (ih (by omega)).trans ⟨.cons (pathGraph_adj.mpr (Or.inl rfl)) .nil⟩
  let _ : Nonempty (Fin r) := ⟨j₀⟩
  exact ⟨fun u v ↦ (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)⟩

private def mkInvolutionSubgraph {V : Type*} {G : SimpleGraph V} (p : V → V)
    (hinv : Involutive p) (hadj : ∀ v, G.Adj v (p v)) : G.Subgraph where
  verts := Set.univ
  Adj u v := p u = v
  adj_sub h := h ▸ hadj _
  edge_vert _ := trivial
  symm := ⟨fun {u v} h ↦ by rw [← h, hinv u]⟩

private lemma isPerfectMatching_mkInvolutionSubgraph {V : Type*} {G : SimpleGraph V}
    (p : V → V) (hinv : Involutive p) (hadj : ∀ v, G.Adj v (p v)) :
    (mkInvolutionSubgraph p hinv hadj).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun v ↦ ⟨p v, rfl, fun _ hw ↦ Eq.symm hw⟩

private def c4Pair : Bool → Fin 4 → Fin 4
  | false, 0 => 1 | false, 1 => 0 | false, 2 => 3 | false, 3 => 2
  | true, 0 => 3 | true, 1 => 2 | true, 2 => 1 | true, 3 => 0

private lemma involutive_c4Pair (b : Bool) : Involutive (c4Pair b) := by
  cases b <;> intro i <;> fin_cases i <;> rfl

private lemma adj_c4Pair (b : Bool) (i : Fin 4) : (cycleGraph 4).Adj i (c4Pair b i) := by
  cases b <;> fin_cases i <;> decide

private lemma exists_c4Pair_of_adj {i₁ i₂ : Fin 4} (hadj : (cycleGraph 4).Adj i₁ i₂) :
    ∃ b : Bool, c4Pair b i₁ = i₂ := by
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | exact False.elim (by revert hadj; decide) | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

/-- Every prism-grid graph `boxGridGraph r` with `1 ≤ r` is matching covered. -/
theorem isMatchingCovered_boxGridGraph {r : ℕ} (hr : 1 ≤ r) :
    (boxGridGraph r).IsMatchingCovered := by
  rw [isMatchingCovered_iff]
  have hconn : (boxGridGraph r).Connected :=
    isMatchingCovered_cycleGraph_four.connected.boxProd (connected_pathGraph hr)
  have hne : (boxGridGraph r).edgeSet.Nonempty :=
    ⟨s((0, ⟨0, hr⟩), (1, ⟨0, hr⟩)),
      (mem_edgeSet _).mpr (boxGridGraph_adj.mpr (Or.inl ⟨by dsimp; decide, rfl⟩))⟩
  refine ⟨hconn, hne, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
    rcases boxGridGraph_adj.mp ((boxGridGraph r).mem_edgeSet.mp he) with ⟨hc, hj⟩ | ⟨hp, hi⟩
    · dsimp only at hc hj; subst hj
      obtain ⟨b, hb⟩ := exists_c4Pair_of_adj hc
      let p : Fin 4 × Fin r → Fin 4 × Fin r := fun q ↦ (c4Pair b q.1, q.2)
      have hinv : Involutive p := fun ⟨i, j⟩ ↦ Prod.ext (involutive_c4Pair b i) rfl
      have hadj : ∀ q, (boxGridGraph r).Adj q (p q) := fun ⟨i, j⟩ ↦
        boxGridGraph_adj.mpr (Or.inl ⟨adj_c4Pair b i, rfl⟩)
      exact ⟨mkInvolutionSubgraph p hinv hadj,
        isPerfectMatching_mkInvolutionSubgraph p hinv hadj, Prod.ext hb rfl⟩
    · dsimp only at hp hi; subst hi
      have hrad : ∀ (j₀ : Fin r) (hj₀ : j₀.val + 1 < r),
          ∃ M : (boxGridGraph r).Subgraph, M.IsPerfectMatching ∧
            s((i₁, j₀), (i₁, ⟨j₀.val + 1, hj₀⟩)) ∈ M.edgeSet := by
        intro j₀ hj₀
        let j_next : Fin r := ⟨j₀.val + 1, hj₀⟩
        let p : Fin 4 × Fin r → Fin 4 × Fin r := fun q ↦
          if q.2.val = j₀.val then (q.1, j_next)
          else if q.2.val = j₀.val + 1 then (q.1, j₀)
          else (c4Pair false q.1, q.2)
        have hinv : Involutive p := by
          rintro ⟨i, j⟩; by_cases h0 : j.val = j₀.val
          · have hne0 : j_next.val ≠ j₀.val := by dsimp [j_next]; omega
            rw [show p (i, j) = (i, j_next) by simp [p, h0]]
            change (if j_next.val = j₀.val then _
              else if j_next.val = j₀.val + 1 then _ else _) = _
            rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            exact Prod.ext rfl (Fin.ext h0.symm)
          · by_cases h1 : j.val = j₀.val + 1
            · rw [show p (i, j) = (i, j₀) by simp [p, h1]]
              change (if j₀.val = j₀.val then _ else _) = _
              rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
              exact Prod.ext rfl (Fin.ext h1.symm)
            · rw [show p (i, j) = (c4Pair false i, j) by simp [p, h0, h1]]
              change (if j.val = j₀.val then _ else if j.val = j₀.val + 1 then _ else _) = _
              rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
              exact Prod.ext (involutive_c4Pair false i) rfl
        have hadj : ∀ q, (boxGridGraph r).Adj q (p q) := by
          rintro ⟨i, j⟩
          by_cases h0 : j.val = j₀.val
          · rw [show p (i, j) = (i, j_next) by simp [p, h0]]
            exact boxGridGraph_adj.mpr
              (Or.inr ⟨pathGraph_adj.mpr (Or.inl (by dsimp [j_next]; omega)), rfl⟩)
          · by_cases h1 : j.val = j₀.val + 1
            · rw [show p (i, j) = (i, j₀) by simp [p, h1]]
              exact boxGridGraph_adj.mpr
                (Or.inr ⟨pathGraph_adj.mpr (Or.inr (by dsimp; omega)), rfl⟩)
            · rw [show p (i, j) = (c4Pair false i, j) by simp [p, h0, h1]]
              exact boxGridGraph_adj.mpr (Or.inl ⟨adj_c4Pair false i, rfl⟩)
        refine ⟨mkInvolutionSubgraph p hinv hadj,
          isPerfectMatching_mkInvolutionSubgraph p hinv hadj, ?_⟩
        change p (i₁, j₀) = (i₁, j_next); simp [p]
      rcases pathGraph_adj.mp hp with h12 | h21
      · obtain ⟨M, hM, heM⟩ := hrad j₁ (by rw [h12]; exact j₂.isLt)
        rw [show (⟨j₁.val + 1, by rw [h12]; exact j₂.isLt⟩ : Fin r) = j₂ from Fin.ext h12] at heM
        exact ⟨M, hM, heM⟩
      · obtain ⟨M, hM, heM⟩ := hrad j₂ (by rw [h21]; exact j₁.isLt)
        rw [show (⟨j₂.val + 1, by rw [h21]; exact j₁.isLt⟩ : Fin r) = j₁ from Fin.ext h21,
          Sym2.eq_swap] at heM
        exact ⟨M, hM, heM⟩

/-! ### Layer Analysis of Tight Cuts, Bracehood, and Cycle-Edge Thinness (`2 ≤ r`) -/

private noncomputable def aLayer {r : ℕ} (X : Set (Fin 4 × Fin r)) (j : Fin r) : Finset (Fin 4) :=
  by classical exact Finset.univ.filter fun i ↦ (i, j) ∈ X ∩ boxGridLeft r

private noncomputable def bLayer {r : ℕ} (X : Set (Fin 4 × Fin r)) (j : Fin r) : Finset (Fin 4) :=
  by classical exact Finset.univ.filter fun i ↦ (i, j) ∈ X ∩ boxGridRight r

private lemma mem_aLayer_iff {r : ℕ} {X : Set (Fin 4 × Fin r)} {j : Fin r} {i : Fin 4} :
    i ∈ aLayer X j ↔ (i, j) ∈ X ∩ boxGridLeft r := by classical simp [aLayer]

private lemma mem_bLayer_iff {r : ℕ} {X : Set (Fin 4 × Fin r)} {j : Fin r} {i : Fin 4} :
    i ∈ bLayer X j ↔ (i, j) ∈ X ∩ boxGridRight r := by classical simp [bLayer]

private lemma ncard_set_eq_sum_layers {r : ℕ} (S : Set (Fin 4 × Fin r)) :
    S.ncard = ∑ j : Fin r,
      (by classical exact (Finset.univ.filter fun i : Fin 4 ↦ (i, j) ∈ S).card) := by
  classical
  have hcoe : ((Finset.univ.filter fun p : Fin 4 × Fin r ↦ p ∈ S : Finset (Fin 4 × Fin r)) :
      Set (Fin 4 × Fin r)) = S := by ext p; simp
  conv_lhs =>
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

private lemma ncard_inter_left_eq_sum {r : ℕ} (X : Set (Fin 4 × Fin r)) :
    (X ∩ boxGridLeft r).ncard = ∑ j : Fin r, (aLayer X j).card := by
  classical simpa [aLayer] using ncard_set_eq_sum_layers (X ∩ boxGridLeft r)

private lemma ncard_inter_right_eq_sum {r : ℕ} (X : Set (Fin 4 × Fin r)) :
    (X ∩ boxGridRight r).ncard = ∑ j : Fin r, (bLayer X j).card := by
  classical simpa [bLayer] using ncard_set_eq_sum_layers (X ∩ boxGridRight r)

private lemma ncard_eq_sum_aLayer_add_bLayer {r : ℕ} (X : Set (Fin 4 × Fin r)) :
    X.ncard = ∑ j : Fin r, ((aLayer X j).card + (bLayer X j).card) := by
  have hpart : X = (X ∩ boxGridLeft r) ∪ (X ∩ boxGridRight r) := by
    rw [← inter_union_distrib_left, boxGridLeft_union_boxGridRight, inter_univ]
  have hdisj : Disjoint (X ∩ boxGridLeft r) (X ∩ boxGridRight r) :=
    (isBipartiteWith_boxGridGraph r).disjoint.mono inter_subset_right inter_subset_right
  conv_lhs => rw [hpart]
  rw [Set.ncard_union_eq hdisj, ncard_inter_left_eq_sum, ncard_inter_right_eq_sum,
    ← Finset.sum_add_distrib]

private lemma ncard_boxGridLeft_eq_ncard_boxGridRight (r : ℕ) :
    (boxGridLeft r).ncard = (boxGridRight r).ncard := by
  let swap : Fin 4 × Fin r → Fin 4 × Fin r := fun p ↦ (c4Pair false p.1, p.2)
  have hinj : Injective swap :=
    (Involutive.bijective fun ⟨i, j⟩ ↦ Prod.ext (involutive_c4Pair false i) rfl).injective
  have himg : swap '' boxGridLeft r = boxGridRight r := by
    ext ⟨i, j⟩
    simp only [mem_image, mem_boxGridLeft_iff, mem_boxGridRight_iff, swap]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      dsimp only at hab heq ⊢
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hi, rfl⟩; subst hi
      have := (cycleGraph_four_adj_iff_mod_two.mp (adj_c4Pair false a)).symm; omega
    · intro hij
      refine ⟨(c4Pair false i, j), ?_, Prod.ext (involutive_c4Pair false i) rfl⟩
      dsimp only at hij ⊢
      have := (cycleGraph_four_adj_iff_mod_two.mp (adj_c4Pair false i)).symm; omega
  rw [← himg, Set.ncard_image_of_injective _ hinj]

private lemma card_fin_four_parity (par : Fin 2) (rem : ℕ) (hrem : rem = 0 ∨ rem = 1) :
    (Finset.univ.filter fun i : Fin 4 ↦ (i.val + par.val) % 2 = rem).card = 2 := by
  rcases hrem with rfl | rfl <;> fin_cases par <;> decide

private lemma aLayer_card_le_two {r : ℕ} (X : Set (Fin 4 × Fin r)) (j : Fin r) :
    (aLayer X j).card ≤ 2 := by
  have hsub : aLayer X j ⊆ Finset.univ.filter
      fun i : Fin 4 ↦ (i.val + (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2).val) % 2 = 0 :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : (i.val + j.val) % 2 = 0 := (mem_aLayer_iff.mp hi).2; dsimp; omega⟩
  exact (Finset.card_le_card hsub).trans
    (card_fin_four_parity ⟨j.val % 2, Nat.mod_lt _ two_pos⟩ 0 (Or.inl rfl)).le

private lemma bLayer_card_le_two {r : ℕ} (X : Set (Fin 4 × Fin r)) (j : Fin r) :
    (bLayer X j).card ≤ 2 := by
  have hsub : bLayer X j ⊆ Finset.univ.filter
      fun i : Fin 4 ↦ (i.val + (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2).val) % 2 = 1 :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : (i.val + j.val) % 2 = 1 := (mem_bLayer_iff.mp hi).2; dsimp; omega⟩
  exact (Finset.card_le_card hsub).trans
    (card_fin_four_parity ⟨j.val % 2, Nat.mod_lt _ two_pos⟩ 1 (Or.inr rfl)).le

private lemma bLayer_eq_two_of_vertex {r : ℕ} {G' : SimpleGraph (Fin 4 × Fin r)}
    {X : Set (Fin 4 × Fin r)}
    (hclosed : ∀ u ∈ X ∩ boxGridLeft r, ∀ v ∈ Xᶜ ∩ boxGridRight r, ¬ G'.Adj u v)
    {j : Fin r} {a : Fin 4} (ha : a ∈ aLayer X j)
    (hC4a : ∀ b : Fin 4, (cycleGraph 4).Adj a b → G'.Adj (a, j) (b, j)) :
    (bLayer X j).card = 2 := by
  have haX : (a, j) ∈ X ∩ boxGridLeft r := mem_aLayer_iff.mp ha
  have ha0 : (a.val + j.val) % 2 = 0 := haX.2
  have hsup : (Finset.univ.filter fun b : Fin 4 ↦
      (b.val + (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2).val) % 2 = 1) ⊆ bLayer X j := by
    intro b hb
    have hb1 : (b.val + j.val) % 2 = 1 := by
      have := (Finset.mem_filter.mp hb).2; dsimp at this; omega
    have hadj : (cycleGraph 4).Adj a b := cycleGraph_four_adj_iff_mod_two.mpr (by omega)
    have hbX : (b, j) ∈ X := by
      by_contra hnot; exact hclosed (a, j) haX (b, j) ⟨hnot, hb1⟩ (hC4a b hadj)
    exact mem_bLayer_iff.mpr ⟨hbX, hb1⟩
  exact le_antisymm (bLayer_card_le_two X j)
    (card_fin_four_parity ⟨j.val % 2, Nat.mod_lt _ two_pos⟩ 1 (Or.inr rfl) ▸
      Finset.card_le_card hsup)

private lemma intact_layer_bLayer_eq_two {r : ℕ} {G' : SimpleGraph (Fin 4 × Fin r)}
    {X : Set (Fin 4 × Fin r)}
    (hclosed : ∀ u ∈ X ∩ boxGridLeft r, ∀ v ∈ Xᶜ ∩ boxGridRight r, ¬ G'.Adj u v)
    {j : Fin r} (hC4 : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → G'.Adj (a, j) (b, j))
    (hne : 1 ≤ (aLayer X j).card) :
    (bLayer X j).card = 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (aLayer X j).card)
  exact bLayer_eq_two_of_vertex hclosed ha (hC4 a)

private lemma deleted_cycle_layer_bounds {r : ℕ} {i₁ i₂ : Fin 4}
    (hadj : (cycleGraph 4).Adj i₁ i₂) (j : Fin r) {X : Set (Fin 4 × Fin r)}
    (hclosed : ∀ u ∈ X ∩ boxGridLeft r, ∀ v ∈ Xᶜ ∩ boxGridRight r,
      ¬ ((boxGridGraph r).deleteEdges {s((i₁, j), (i₂, j))}).Adj u v) :
    (aLayer X j).card ≤ (bLayer X j).card ∧
      ((aLayer X j).card = 2 → (bLayer X j).card = 2) := by
  have hdel_adj : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → s(a, b) ≠ s(i₁, i₂) →
      ((boxGridGraph r).deleteEdges {s((i₁, j), (i₂, j))}).Adj (a, j) (b, j) := by
    intro a b hab hne
    rw [deleteEdges_adj, mem_singleton_iff]
    refine ⟨boxGridGraph_adj.mpr (Or.inl ⟨hab, rfl⟩), fun heq ↦ hne ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩)
  have h2 : (aLayer X j).card = 2 → (bLayer X j).card = 2 := fun ha2 ↦ by
    have hmod_ne : i₁.val % 2 ≠ i₂.val % 2 := cycleGraph_four_adj_iff_mod_two.mp hadj
    have hex_avoid : ∃ a ∈ aLayer X j, a ≠ i₁ ∧ a ≠ i₂ := by
      by_contra hall; push Not at hall
      have hsub : aLayer X j ⊆ {i₁, i₂} := fun a ha ↦ by
        rcases eq_or_ne a i₁ with rfl | hne1
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall a ha hne1))
      have hpair : ({i₁, i₂} : Finset (Fin 4)).card ≤ 2 := Finset.card_insert_le _ _
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have h10 : (i₁.val + j.val) % 2 = 0 :=
        (mem_aLayer_iff.mp (heq ▸ Finset.mem_insert_self i₁ {i₂})).2
      have h20 : (i₂.val + j.val) % 2 = 0 :=
        (mem_aLayer_iff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))).2
      omega
    obtain ⟨a, ha, hai1, hai2⟩ := hex_avoid
    refine bLayer_eq_two_of_vertex hclosed ha fun b hab ↦ hdel_adj a b hab fun heq ↦ ?_
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hai1 rfl
    · exact hai2 rfl
  refine ⟨?_, h2⟩
  have hale := aLayer_card_le_two X j
  rcases (by omega : (aLayer X j).card = 0 ∨ (aLayer X j).card = 1 ∨
      (aLayer X j).card = 2) with h0 | h1 | h2'
  · omega
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (aLayer X j).card)
    have haX : (a, j) ∈ X ∩ boxGridLeft r := mem_aLayer_iff.mp ha
    have ha0 : (a.val + j.val) % 2 = 0 := haX.2
    have hpick : ∃ b : Fin 4, (cycleGraph 4).Adj a b ∧ s(a, b) ≠ s(i₁, i₂) := by
      fin_cases a <;> fin_cases i₁ <;> fin_cases i₂ <;> first
        | exact ⟨1, by decide, by decide⟩ | exact ⟨3, by decide, by decide⟩
        | exact ⟨0, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨b, hab, hne_s⟩ := hpick
    have hb1 : (b.val + j.val) % 2 = 1 := by
      have := cycleGraph_four_adj_iff_mod_two.mp hab; omega
    have hbX : (b, j) ∈ X := by
      by_contra hnot; exact hclosed (a, j) haX (b, j) ⟨hnot, hb1⟩ (hdel_adj a b hab hne_s)
    have : 1 ≤ (bLayer X j).card := Finset.card_pos.mpr ⟨b, mem_bLayer_iff.mpr ⟨hbX, hb1⟩⟩
    omega
  · have := h2 h2'; omega

private lemma radial_aLayer_le_bLayer {r : ℕ} {G' : SimpleGraph (Fin 4 × Fin r)}
    (hrad : ∀ (i : Fin 4) {j₁ j₂ : Fin r}, (pathGraph r).Adj j₁ j₂ → G'.Adj (i, j₁) (i, j₂))
    {X : Set (Fin 4 × Fin r)}
    (hclosed : ∀ u ∈ X ∩ boxGridLeft r, ∀ v ∈ Xᶜ ∩ boxGridRight r, ¬ G'.Adj u v)
    {j₁ j₂ : Fin r} (hp : (pathGraph r).Adj j₁ j₂) :
    (aLayer X j₁).card ≤ (bLayer X j₂).card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  have hiX := mem_aLayer_iff.mp hi; have : (i.val + j₁.val) % 2 = 0 := hiX.2
  have := pathGraph_adj.mp hp; have hi1 : (i.val + j₂.val) % 2 = 1 := by omega
  exact mem_bLayer_iff.mpr
    ⟨by by_contra h; exact hclosed (i, j₁) hiX (i, j₂) ⟨h, hi1⟩ (hrad i hp), hi1⟩

private lemma finset_sum_eq_one_exists {α : Type*} {s : Finset α} {f : α → ℕ}
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | insert a t hat ih =>
    rw [Finset.sum_insert hat] at hsum
    rcases (by omega : f a = 1 ∧ ∑ x ∈ t, f x = 0 ∨ f a = 0 ∧ ∑ x ∈ t, f x = 1) with
      ⟨hfa, hft⟩ | ⟨hfa, hft⟩
    · exact ⟨a, Finset.mem_insert_self _ _, hfa, fun x hx hne ↦
        Finset.sum_eq_zero_iff.mp hft x ((Finset.mem_insert.mp hx).resolve_left hne)⟩
    · obtain ⟨x₀, hx₀, hfx₀, hzero⟩ := ih hft
      exact ⟨x₀, Finset.mem_insert_of_mem hx₀, hfx₀, fun x hx hne ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hfa) (fun hxt ↦ hzero x hxt hne)⟩

private def IsRegLayer {r : ℕ} (X : Set (Fin 4 × Fin r)) (k : Fin r) : Prop :=
  ((aLayer X k).card = 0 ∧ (bLayer X k).card = 0) ∨
    ((aLayer X k).card = 2 ∧ (bLayer X k).card = 2)

private lemma reg_interval_const {r : ℕ} {X : Set (Fin 4 × Fin r)}
    (hstep : ∀ {j₁ j₂ : Fin r}, (pathGraph r).Adj j₁ j₂ →
      (aLayer X j₁).card ≤ (bLayer X j₂).card)
    (a d : ℕ) (hd : a + d < r)
    (hreg : ∀ (t : ℕ) (ht : t < r), a ≤ t → t ≤ a + d → IsRegLayer X ⟨t, ht⟩) :
    (aLayer X ⟨a + d, hd⟩).card = (aLayer X ⟨a, by omega⟩).card ∧
      (bLayer X ⟨a + d, hd⟩).card = (bLayer X ⟨a, by omega⟩).card := by
  induction d with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha_eq, hb_eq⟩ := ih (by omega) fun t ht h1 h2 ↦ hreg t ht h1 (by omega)
    have h1 := hreg (a + m) (by omega) (by omega) (by omega)
    have h2 := hreg (a + (m + 1)) hd (by omega) le_rfl
    have hadj : (pathGraph r).Adj ⟨a + m, by omega⟩ ⟨a + (m + 1), hd⟩ :=
      pathGraph_adj.mpr (Or.inl (by simp; omega))
    have := hstep hadj; have := hstep hadj.symm
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma reg_right_of_j0 {r : ℕ} {X : Set (Fin 4 × Fin r)}
    (hstep : ∀ {j₁ j₂ : Fin r}, (pathGraph r).Adj j₁ j₂ →
      (aLayer X j₁).card ≤ (bLayer X j₂).card)
    {j₀ k : Fin r} (hjk : j₀.val < k.val)
    (hreg : ∀ (t : ℕ) (ht : t < r), j₀.val < t → IsRegLayer X ⟨t, ht⟩) :
    ((bLayer X j₀).card ≤ 1 → (aLayer X k).card = 0 ∧ (bLayer X k).card = 0) ∧
      (1 ≤ (aLayer X j₀).card → (aLayer X k).card = 2 ∧ (bLayer X k).card = 2) := by
  have hk_eq : k = ⟨(j₀.val + 1) + (k.val - (j₀.val + 1)), by have := k.isLt; omega⟩ :=
    Fin.ext (by simp; omega)
  obtain ⟨ha_eq, hb_eq⟩ := reg_interval_const hstep (j₀.val + 1) (k.val - (j₀.val + 1))
    (by have := k.isLt; omega) fun t ht h1 _ ↦ hreg t ht (by omega)
  rw [hk_eq, ha_eq, hb_eq]
  have hadj : (pathGraph r).Adj j₀ ⟨j₀.val + 1, by have := k.isLt; omega⟩ :=
    pathGraph_adj.mpr (Or.inl rfl)
  have := hstep hadj; have := hstep hadj.symm
  rcases hreg (j₀.val + 1) (by have := k.isLt; omega) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma reg_left_of_j0 {r : ℕ} {X : Set (Fin 4 × Fin r)}
    (hstep : ∀ {j₁ j₂ : Fin r}, (pathGraph r).Adj j₁ j₂ →
      (aLayer X j₁).card ≤ (bLayer X j₂).card)
    {j₀ k : Fin r} (hkj : k.val < j₀.val)
    (hreg : ∀ (t : ℕ) (ht : t < r), t < j₀.val → IsRegLayer X ⟨t, ht⟩) :
    ((bLayer X j₀).card ≤ 1 → (aLayer X k).card = 0 ∧ (bLayer X k).card = 0) ∧
      (1 ≤ (aLayer X j₀).card → (aLayer X k).card = 2 ∧ (bLayer X k).card = 2) := by
  obtain ⟨ha_eq, hb_eq⟩ := reg_interval_const hstep k.val (j₀.val - 1 - k.val)
    (by have := j₀.isLt; omega) fun t ht _ h2 ↦ hreg t ht (by omega)
  have hk_fin : (⟨k.val, by have := j₀.isLt; omega⟩ : Fin r) = k := Fin.ext rfl
  rw [hk_fin] at ha_eq hb_eq; rw [← ha_eq, ← hb_eq]
  have hadj : (pathGraph r).Adj ⟨k.val + (j₀.val - 1 - k.val), by have := j₀.isLt; omega⟩ j₀ :=
    pathGraph_adj.mpr (Or.inl (by simp; omega))
  have := hstep hadj; have := hstep hadj.symm
  rcases hreg (k.val + (j₀.val - 1 - k.val)) (by have := j₀.isLt; omega) (by omega) with
    ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma tightCut_wlog_first_branch {r : ℕ} {G' : SimpleGraph (Fin 4 × Fin r)}
    (hsub : G' ≤ boxGridGraph r) (P : Set (Fin 4 × Fin r) → Prop) (hsym : ∀ Y, P Yᶜ → P Y)
    (hbranch1 : ∀ Y : Set (Fin 4 × Fin r),
      (Y ∩ boxGridRight r).ncard = (Y ∩ boxGridLeft r).ncard + 1 →
      (∀ u ∈ Y ∩ boxGridLeft r, ∀ v ∈ Yᶜ ∩ boxGridRight r, ¬ G'.Adj u v) → P Y)
    {X : Set (Fin 4 × Fin r)} (hX : G'.IsMatchingTightCut X) : P X := by
  have hbip : G'.IsBipartiteWith (boxGridLeft r) (boxGridRight r) :=
    ⟨(isBipartiteWith_boxGridGraph r).disjoint,
      fun _ _ h ↦ (isBipartiteWith_boxGridGraph r).mem_of_adj (hsub h)⟩
  rcases (hbip.isMatchingTightCut_iff_of_odd hX.isMatchingCovered hX.odd_ncard).mp hX with
    ⟨hcard, hcl⟩ | ⟨hcard, _⟩
  · exact hbranch1 X hcard hcl
  · apply hsym; have hXc := hX.compl
    rcases (hbip.isMatchingTightCut_iff_of_odd hXc.isMatchingCovered hXc.odd_ncard).mp hXc with
      ⟨hcard_c, hcl_c⟩ | ⟨hcard_c, _⟩
    · exact hbranch1 Xᶜ hcard_c hcl_c
    · exfalso
      have hpart (S : Set (Fin 4 × Fin r)) : (X ∩ S).ncard + (Xᶜ ∩ S).ncard = S.ncard := by
        rw [← Set.ncard_union_eq (disjoint_compl_right.mono inter_subset_left inter_subset_left),
          ← union_inter_distrib_right, union_compl_self, univ_inter]
      have := hpart (boxGridLeft r); have := hpart (boxGridRight r)
      have := ncard_boxGridLeft_eq_ncard_boxGridRight r; omega

private lemma unique_deficit_layer {r : ℕ} {X : Set (Fin 4 × Fin r)}
    (hcard : (X ∩ boxGridRight r).ncard = (X ∩ boxGridLeft r).ncard + 1)
    (hle : ∀ j : Fin r, (aLayer X j).card ≤ (bLayer X j).card) :
    ∃ j₀ : Fin r, (bLayer X j₀).card = (aLayer X j₀).card + 1 ∧
      ∀ j : Fin r, j ≠ j₀ → (bLayer X j).card = (aLayer X j).card := by
  classical
  rw [ncard_inter_right_eq_sum, ncard_inter_left_eq_sum] at hcard
  have hsplit : ∑ j : Fin r, (bLayer X j).card =
      (∑ j : Fin r, (aLayer X j).card) +
        ∑ j : Fin r, ((bLayer X j).card - (aLayer X j).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by have := hle j; omega
  obtain ⟨j₀, _, hj₀, hzero⟩ := finset_sum_eq_one_exists
    (by omega : ∑ j : Fin r, ((bLayer X j).card - (aLayer X j).card) = 1)
  refine ⟨j₀, by have := hle j₀; omega, fun j hj ↦ ?_⟩
  have := hzero j (Finset.mem_univ j) hj; have := hle j; omega

private lemma ncard_compl_of_sum_layers {r : ℕ} (X : Set (Fin 4 × Fin r)) :
    Xᶜ.ncard = ∑ j : Fin r, (4 - ((aLayer X j).card + (bLayer X j).card)) := by
  have htot : X.ncard + Xᶜ.ncard = 4 * r := by
    simpa [Nat.card_prod, Nat.card_fin] using Set.ncard_add_ncard_compl X
  have hsum4 : X.ncard + ∑ j : Fin r, (4 - ((aLayer X j).card + (bLayer X j).card)) = 4 * r := by
    rw [ncard_eq_sum_aLayer_add_bLayer, ← Finset.sum_add_distrib]
    have h4 : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        ((aLayer X j).card + (bLayer X j).card) +
          (4 - ((aLayer X j).card + (bLayer X j).card)) = 4 := fun j _ ↦ by
      have := aLayer_card_le_two X j; have := bLayer_card_le_two X j; omega
    rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]; ring
  omega

private lemma shore_eq_one_of_regular_away {r : ℕ} {X : Set (Fin 4 × Fin r)}
    (hstep : ∀ {j₁ j₂ : Fin r}, (pathGraph r).Adj j₁ j₂ →
      (aLayer X j₁).card ≤ (bLayer X j₂).card)
    {j₀ : Fin r} (hj₀ : (bLayer X j₀).card = (aLayer X j₀).card + 1)
    (hj₀_2 : (aLayer X j₀).card = 2 → (bLayer X j₀).card = 2)
    (hreg : ∀ j : Fin r, j ≠ j₀ → IsRegLayer X j) :
    X.ncard = 1 ∨ Xᶜ.ncard = 1 := by
  classical
  have ha_le := aLayer_card_le_two X j₀
  have hcases : ((aLayer X j₀).card = 0 ∧ (bLayer X j₀).card = 1) ∨
      ((aLayer X j₀).card = 1 ∧ (bLayer X j₀).card = 2) := by
    rcases (by omega : (aLayer X j₀).card = 0 ∨ (aLayer X j₀).card = 1 ∨
        (aLayer X j₀).card = 2) with h0 | h1 | h2
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
    · have := hj₀_2 h2; omega
  rcases hcases with ⟨ha0, hb1⟩ | ⟨ha1, hb2⟩
  · left
    rw [ncard_eq_sum_aLayer_add_bLayer, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ha0, hb1]
    have hrest : ∑ k ∈ Finset.univ.erase j₀, ((aLayer X k).card + (bLayer X k).card) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)) with hlt | hgt
      · obtain ⟨_, _⟩ := (reg_left_of_j0 hstep hlt fun t ht _ ↦
          hreg ⟨t, ht⟩ (Fin.ne_of_val_ne (by simp; omega))).1 (by omega); omega
      · obtain ⟨_, _⟩ := (reg_right_of_j0 hstep hgt fun t ht _ ↦
          hreg ⟨t, ht⟩ (Fin.ne_of_val_ne (by simp; omega))).1 (by omega); omega
    omega
  · right
    rw [ncard_compl_of_sum_layers, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ha1, hb2]
    have hrest : ∑ k ∈ Finset.univ.erase j₀,
        (4 - ((aLayer X k).card + (bLayer X k).card)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)) with hlt | hgt
      · obtain ⟨_, _⟩ := (reg_left_of_j0 hstep hlt fun t ht _ ↦
          hreg ⟨t, ht⟩ (Fin.ne_of_val_ne (by simp; omega))).2 (by omega); omega
      · obtain ⟨_, _⟩ := (reg_right_of_j0 hstep hgt fun t ht _ ↦
          hreg ⟨t, ht⟩ (Fin.ne_of_val_ne (by simp; omega))).2 (by omega); omega
    omega

/-- For every `r ≥ 2`, the prism-grid graph `boxGridGraph r` is a brace. -/
theorem isBrace_boxGridGraph {r : ℕ} (hr : 2 ≤ r) : (boxGridGraph r).IsBrace := by
  rw [isBrace_def]
  refine ⟨isMatchingCovered_boxGridGraph (by omega), isBipartite_boxGridGraph r, fun X hX ↦ ?_⟩
  refine tightCut_wlog_first_branch le_rfl (fun Y ↦ Y.ncard = 1 ∨ Yᶜ.ncard = 1)
    (fun Y h ↦ by simpa [compl_compl] using Or.symm h) ?_ hX
  intro Y hcard hclosed
  have hC4 : ∀ (j : Fin r) (a b : Fin 4),
      (cycleGraph 4).Adj a b → (boxGridGraph r).Adj (a, j) (b, j) :=
    fun _ _ _ hab ↦ boxGridGraph_adj.mpr (Or.inl ⟨hab, rfl⟩)
  have hrad : ∀ (i : Fin 4) {j₁ j₂ : Fin r},
      (pathGraph r).Adj j₁ j₂ → (boxGridGraph r).Adj (i, j₁) (i, j₂) :=
    fun _ _ _ hp ↦ boxGridGraph_adj.mpr (Or.inr ⟨hp, rfl⟩)
  have hle : ∀ j : Fin r, (aLayer Y j).card ≤ (bLayer Y j).card := fun j ↦ by
    rcases eq_or_ne (aLayer Y j).card 0 with h0 | hne
    · omega
    · have := intact_layer_bLayer_eq_two hclosed (hC4 j) (by omega)
      have := aLayer_card_le_two Y j; omega
  obtain ⟨j₀, hj₀, heq_away⟩ := unique_deficit_layer hcard hle
  have hreg : ∀ j : Fin r, j ≠ j₀ → IsRegLayer Y j := fun j hj ↦ by
    have heq := heq_away j hj
    rcases eq_or_ne (aLayer Y j).card 0 with h0 | hne
    · exact Or.inl ⟨h0, by omega⟩
    · have hb2 := intact_layer_bLayer_eq_two hclosed (hC4 j) (by omega)
      exact Or.inr ⟨by omega, hb2⟩
  exact shore_eq_one_of_regular_away (radial_aLayer_le_bLayer hrad hclosed) hj₀
    (fun _ ↦ intact_layer_bLayer_eq_two hclosed (hC4 j₀) (by omega)) hreg

/-- The 3-cube `SimpleGraph.hypercubeGraph 3` ($Q_3$) is a brace. -/
theorem isBrace_hypercubeGraph_three : (SimpleGraph.hypercubeGraph 3).IsBrace :=
  hypercubeThreeIsoBoxGridTwo.isBrace_iff.mpr (isBrace_boxGridGraph (by omega))

/-- Deleting any cycle-layer edge `s((i₁, j), (i₂, j))` of `boxGridGraph r` (`2 ≤ r`) leaves only
matching tight cuts `X` with `X.ncard ≤ 3` or `Xᶜ.ncard ≤ 3`. -/
theorem cycleEdge_tightCut_le_three_boxGridGraph {r : ℕ} (hr : 2 ≤ r) {i₁ i₂ : Fin 4}
    (hadj : (cycleGraph 4).Adj i₁ i₂) (j : Fin r) {X : Set (Fin 4 × Fin r)}
    (hX : ((boxGridGraph r).deleteEdges {s((i₁, j), (i₂, j))}).IsMatchingTightCut X) :
    X.ncard ≤ 3 ∨ Xᶜ.ncard ≤ 3 := by
  classical
  let G' := (boxGridGraph r).deleteEdges {s((i₁, j), (i₂, j))}
  have hsub : G' ≤ boxGridGraph r := fun _ _ h ↦ (deleteEdges_adj.mp h).1
  refine tightCut_wlog_first_branch hsub (fun Y ↦ Y.ncard ≤ 3 ∨ Yᶜ.ncard ≤ 3)
    (fun Y h ↦ by simpa [compl_compl] using Or.symm h) ?_ hX
  intro Y hcard hclosed
  have hC4_other : ∀ {k : Fin r}, k ≠ j → ∀ a b : Fin 4,
      (cycleGraph 4).Adj a b → G'.Adj (a, k) (b, k) := fun {k} hkj a b hab ↦ by
    rw [deleteEdges_adj, mem_singleton_iff]
    refine ⟨boxGridGraph_adj.mpr (Or.inl ⟨hab, rfl⟩), fun heq ↦ hkj ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Prod.snd h1
  have hrad : ∀ (i : Fin 4) {j₁ j₂ : Fin r},
      (pathGraph r).Adj j₁ j₂ → G'.Adj (i, j₁) (i, j₂) := fun i {j₁ j₂} hp ↦ by
    rw [deleteEdges_adj, mem_singleton_iff]
    refine ⟨boxGridGraph_adj.mpr (Or.inr ⟨hp, rfl⟩), fun heq ↦ ?_⟩
    have hj_ne : j₁ ≠ j₂ := by
      rcases pathGraph_adj.mp hp with h12 | h21 <;> exact Fin.ne_of_val_ne (by omega)
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hj_ne ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
  have hstep : ∀ {j₁ j₂ : Fin r}, (pathGraph r).Adj j₁ j₂ →
      (aLayer Y j₁).card ≤ (bLayer Y j₂).card := radial_aLayer_le_bLayer hrad hclosed
  obtain ⟨hle_j, h2_j⟩ := deleted_cycle_layer_bounds hadj j hclosed
  have hle : ∀ k : Fin r, (aLayer Y k).card ≤ (bLayer Y k).card := fun k ↦ by
    rcases eq_or_ne k j with rfl | hkj
    · exact hle_j
    · rcases eq_or_ne (aLayer Y k).card 0 with h0 | hne
      · omega
      · have := intact_layer_bLayer_eq_two hclosed (hC4_other hkj) (by omega)
        have := aLayer_card_le_two Y k; omega
  obtain ⟨j₀, hj₀, heq_away⟩ := unique_deficit_layer hcard hle
  have hj₀_2 : (aLayer Y j₀).card = 2 → (bLayer Y j₀).card = 2 := by
    rcases eq_or_ne j₀ j with rfl | hj₀j
    · exact h2_j
    · exact fun _ ↦ intact_layer_bLayer_eq_two hclosed (hC4_other hj₀j) (by omega)
  have hreg_other : ∀ {k : Fin r}, k ≠ j₀ → k ≠ j → IsRegLayer Y k := fun {k} hkj₀ hkj ↦ by
    have heq := heq_away k hkj₀
    rcases eq_or_ne (aLayer Y k).card 0 with h0 | hne
    · exact Or.inl ⟨h0, by omega⟩
    · have hb2 := intact_layer_bLayer_eq_two hclosed (hC4_other hkj) (by omega)
      exact Or.inr ⟨by omega, hb2⟩
  by_cases hspecial : j ≠ j₀ ∧ (aLayer Y j).card = 1
  · rcases hspecial with ⟨hjj₀, haj1⟩
    have hbj1 : (bLayer Y j).card = 1 := by have := heq_away j hjj₀; omega
    have huniq_nbr : ∀ k : Fin r, (pathGraph r).Adj j k → k = j₀ := fun k hjk ↦ by
      by_contra hkj₀
      have hkj : k ≠ j := (pathGraph r).ne_of_adj hjk.symm
      have := hstep hjk; have := hstep hjk.symm
      rcases hreg_other hkj₀ hkj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hend : (j.val = 0 ∧ j₀.val = 1) ∨ (j.val = r - 1 ∧ j₀.val = r - 2) := by
      by_cases hj0_val : j.val = 0
      · have h1 := huniq_nbr ⟨1, by omega⟩ (pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
        exact Or.inl ⟨hj0_val, (congrArg Fin.val h1).symm⟩
      · by_cases hjr_val : j.val = r - 1
        · have h2 := huniq_nbr ⟨r - 2, by omega⟩ (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
          exact Or.inr ⟨hjr_val, (congrArg Fin.val h2).symm⟩
        · exfalso; have := j.isLt
          have hm := huniq_nbr ⟨j.val - 1, by omega⟩
            (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
          have hp := huniq_nbr ⟨j.val + 1, by omega⟩ (pathGraph_adj.mpr (Or.inl rfl))
          have hmv : (⟨j.val - 1, by omega⟩ : Fin r).val = (⟨j.val + 1, by omega⟩ : Fin r).val :=
            congrArg Fin.val (hm.trans hp.symm)
          dsimp at hmv; omega
    have ha_le := aLayer_card_le_two Y j₀
    have hj₀_cases : ((aLayer Y j₀).card = 0 ∧ (bLayer Y j₀).card = 1) ∨
        ((aLayer Y j₀).card = 1 ∧ (bLayer Y j₀).card = 2) := by
      rcases (by omega : (aLayer Y j₀).card = 0 ∨ (aLayer Y j₀).card = 1 ∨
          (aLayer Y j₀).card = 2) with h0 | h1 | h2
      · exact Or.inl ⟨h0, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
      · have := hj₀_2 h2; omega
    have hk_away : ∀ {k : Fin r}, k ≠ j₀ → k ≠ j →
        (((bLayer Y j₀).card ≤ 1 → (aLayer Y k).card = 0 ∧ (bLayer Y k).card = 0) ∧
          (1 ≤ (aLayer Y j₀).card → (aLayer Y k).card = 2 ∧ (bLayer Y k).card = 2)) := by
      intro k hkj₀ hkj
      have := Fin.val_ne_of_ne hkj₀; have := Fin.val_ne_of_ne hkj
      rcases hend with ⟨hjv, hj₀v⟩ | ⟨hjv, hj₀v⟩
      · exact reg_right_of_j0 hstep (by omega) fun t ht _ ↦
          hreg_other (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      · have := k.isLt
        exact reg_left_of_j0 hstep (by omega) fun t ht _ ↦
          hreg_other (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
    rcases hj₀_cases with h01 | h12
    · left
      rw [ncard_eq_sum_aLayer_add_bLayer, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j⟩),
        h01.1, h01.2, haj1, hbj1]
      have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase j,
          ((aLayer Y k).card + (bLayer Y k).card) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          obtain ⟨_, _⟩ := (hk_away (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)).1 (by omega); omega
      omega
    · right
      rw [ncard_compl_of_sum_layers, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j⟩),
        h12.1, h12.2, haj1, hbj1]
      have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase j,
          (4 - ((aLayer Y k).card + (bLayer Y k).card)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          obtain ⟨_, _⟩ := (hk_away (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)).2 (by omega); omega
      omega
  · have hreg : ∀ k : Fin r, k ≠ j₀ → IsRegLayer Y k := fun k hkj₀ ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · have := heq_away k hkj₀; have := aLayer_card_le_two Y k
        have : (aLayer Y k).card ≠ 1 := fun h1 ↦ hspecial ⟨hkj₀, h1⟩
        rcases (by omega : (aLayer Y k).card = 0 ∨ (aLayer Y k).card = 2) with h0 | h2
        · exact Or.inl ⟨h0, by omega⟩
        · exact Or.inr ⟨h2, by omega⟩
      · exact hreg_other hkj₀ hkj
    rcases shore_eq_one_of_regular_away hstep hj₀ hj₀_2 hreg with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Papers.arxiv_2510_25188
