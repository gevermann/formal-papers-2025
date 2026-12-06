module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Nzongani, Andrea Simonetto, Giuseppe Di
   Molfetta, "Non-unitary enhanced transfer efficiency in quantum walk search on complex
   networks", arXiv:2503.01762, https://arxiv.org/abs/2503.01762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2503_01762.Entropy
public import Papers.arxiv_2503_01762.GraphMetrics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lollipop, Tadpole, and Ring-Lattice Topologies and Intended-Domain SQWS Witness

This module completes the graph-topology analysis of Section III.A (Table 1, `main.tex:270-275`,
Fig. 3, `main.tex:288`) and Appendix B.2 (Ring-lattice transition, `main.tex:430-453`) of
Nzongani, Simonetto, and Di Molfetta (`arXiv:2503.01762`), proves strict positivity of the paper's
literal normalization rate $1 / \|D - \hat{A}\|_2$ on every nontrivial connected graph, and
provides a non-degenerate intended-domain joint-hypothesis witness instantiating all headline SQWS
theorems on $C_4$.

## Main definitions

- `lollipopGraph M N`: fusion of the complete graph $K_M$ with the path graph $P_N$ via a single
  bridge edge (`main.tex:221, 270-272, 288`).
- `tadpoleGraph M N`: fusion of the cycle graph $C_M$ with the path graph $P_N$ via a single
  bridge edge (`main.tex:221, 273-275, 288`).
- `ringLattice N k`: $k$-nearest-neighbor ring-lattice graph $RL_{N,k}$ on `Fin N`
  (`main.tex:430-453`).

## Main results

- Exact global density, normalized degree centrality, and eccentricity formulas for `lollipopGraph`
  (`complete`, `shared`, `path` vertices) and `tadpoleGraph` (`cycle`, `shared`, `path` vertices)
  matching Table 1 (`main.tex:270-275`).
- Exact ring-lattice transition properties (`main.tex:430-453`): vertex-transitivity, exact
  recovery of $C_N$ at $k = 2$ and $K_N$ at $k \ge 2 \lfloor N / 2 \rfloor$, exact degree $2r$ and
  eccentricity $\lceil \lfloor N / 2 \rfloor / r \rceil$ at $k = 2r$, monotonicity of degree
  centrality and density in $k$, and antitonicity of eccentricity in $k$.
- `sqwsLiteralRate_pos_of_connected`: strict positivity of `sqwsLiteralRate G m` on every
  nontrivial connected finite graph.
- `sqws_cycle4_intended_domain_witness`: non-degenerate intended-domain witness on $C_4$ with
  literal rate `sqwsLiteralRate (cycleGraph 4) 0`, $\omega = 1/10$, $\gamma = 1$, $\Gamma = 1$.
-/

open scoped Matrix
open Finset Filter SimpleGraph Topology

namespace Papers.arxiv_2503_01762

public section

section FusePathHelpers

/-- Graph obtained by attaching a path $P_N$ to a graph `G₁` on `Fin M` via a single bridge edge
between `Sum.inl 0` and `Sum.inr 0`. -/
private def fusePath {M : ℕ} (G₁ : SimpleGraph (Fin M)) (N : ℕ) :
    SimpleGraph (Fin M ⊕ Fin N) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => G₁.Adj i j
    | Sum.inr a, Sum.inr b => (SimpleGraph.pathGraph N).Adj a b
    | Sum.inl i, Sum.inr a => i.val = 0 ∧ a.val = 0
    | Sum.inr a, Sum.inl i => a.val = 0 ∧ i.val = 0
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact G₁.symm.symm _ _ h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact (SimpleGraph.pathGraph N).symm.symm _ _ h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact G₁.loopless.irrefl i h
    | inr a => exact (SimpleGraph.pathGraph N).loopless.irrefl a h⟩

private lemma fusePath_adj_inl_inl {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (i j : Fin M) :
    (fusePath G₁ N).Adj (Sum.inl i) (Sum.inl j) ↔ G₁.Adj i j := Iff.rfl

private lemma fusePath_adj_inr_inr {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (a b : Fin N) :
    (fusePath G₁ N).Adj (Sum.inr a) (Sum.inr b) ↔ (SimpleGraph.pathGraph N).Adj a b := Iff.rfl

private lemma fusePath_adj_inl_inr {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (i : Fin M) (a : Fin N) :
    (fusePath G₁ N).Adj (Sum.inl i) (Sum.inr a) ↔ i.val = 0 ∧ a.val = 0 := Iff.rfl

private lemma fusePath_adj_inr_inl {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (a : Fin N) (i : Fin M) :
    (fusePath G₁ N).Adj (Sum.inr a) (Sum.inl i) ↔ a.val = 0 ∧ i.val = 0 := Iff.rfl

private instance instDecidableRelFusePathAdj {M N : ℕ} (G₁ : SimpleGraph (Fin M))
    [DecidableRel G₁.Adj] : DecidableRel (fusePath G₁ N).Adj := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact decidable_of_iff _ (fusePath_adj_inl_inl G₁ i j).symm
    | inr a => exact decidable_of_iff _ (fusePath_adj_inl_inr G₁ i a).symm
  | inr a =>
    cases v with
    | inl i => exact decidable_of_iff _ (fusePath_adj_inr_inl G₁ a i).symm
    | inr b => exact decidable_of_iff _ (fusePath_adj_inr_inr G₁ a b).symm

private lemma connected_pathGraph {N : ℕ} (hN : 1 ≤ N) :
    (SimpleGraph.pathGraph N).Connected := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk ?_
  have hreach0 : ∀ a : Fin N, (SimpleGraph.pathGraph N).Reachable ⟨0, by omega⟩ a := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hk' : k < N := by omega
      have hadj : (SimpleGraph.pathGraph N).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
        rw [SimpleGraph.pathGraph_adj]
        exact Or.inl rfl
      exact (ih hk').trans hadj.reachable
  intro a b
  exact (hreach0 a).symm.trans (hreach0 b)

private lemma edist_pathGraph_eq_natDist {N : ℕ} (a b : Fin N) :
    (SimpleGraph.pathGraph N).edist a b = ↑(Nat.dist a.val b.val) := by
  have ha := a.isLt
  have hN : 1 ≤ N := by omega
  have hne : (SimpleGraph.pathGraph N).edist a b ≠ ⊤ :=
    (connected_pathGraph hN).edist_ne_top a b
  rw [← ENat.natCast_toNat hne]
  exact congrArg ((↑) : ℕ → ℕ∞) (SimpleGraph.dist_pathGraph_eq_natDist a b)

private lemma sum_degrees_pathGraph {N : ℕ} (hN : 1 ≤ N) :
    ∑ a : Fin N, (SimpleGraph.pathGraph N).degree a = 2 * (N - 1) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  · have h2 : 2 ≤ N := hN2
    have h := (SimpleGraph.pathGraph N).sum_degrees_eq_twice_card_edges
    have hd := graphDensity_pathGraph h2
    rw [graphDensity_eq, Fintype.card_fin] at hd
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hR : (2 * ((SimpleGraph.pathGraph N).edgeFinset.card : ℝ)) = 2 * ((N : ℝ) - 1) := by
      field_simp [hNm1, hN0] at hd
      linarith
    have hnat : 2 * (SimpleGraph.pathGraph N).edgeFinset.card = 2 * (N - 1) := by
      have hcast : ((2 * (SimpleGraph.pathGraph N).edgeFinset.card : ℕ) : ℝ) =
          ((2 * (N - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        exact hR
      exact_mod_cast hcast
    exact h.trans hnat

private lemma degree_fusePath_inl_zero {M N : ℕ} (G₁ : SimpleGraph (Fin M))
    [DecidableRel G₁.Adj] [DecidableRel (fusePath G₁ N).Adj] (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (fusePath G₁ N).degree (Sum.inl ⟨0, by omega⟩) = G₁.degree ⟨0, by omega⟩ + 1 := by
  rw [← (fusePath G₁ N).card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin M ⊕ Fin N) :=
    (G₁.neighborFinset ⟨0, by omega⟩).map ⟨Sum.inl, Sum.inl_injective⟩
  have hnot : Sum.inr (⟨0, by omega⟩ : Fin N) ∉ S₁ := by simp [S₁]
  have hset : (fusePath G₁ N).neighborFinset (Sum.inl ⟨0, by omega⟩) =
      insert (Sum.inr ⟨0, by omega⟩) S₁ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    cases x with
    | inl j =>
      rw [fusePath_adj_inl_inl]
      simp [S₁]
    | inr a =>
      rw [fusePath_adj_inl_inr]
      simp only [S₁, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, or_false, Sum.inr.injEq]
      constructor
      · intro h; ext; exact h.2
      · intro h; exact ⟨trivial, congrArg Fin.val h⟩
  rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma degree_fusePath_inl_pos {M N : ℕ} (G₁ : SimpleGraph (Fin M))
    [DecidableRel G₁.Adj] [DecidableRel (fusePath G₁ N).Adj] {i : Fin M} (hi : 0 < i.val) :
    (fusePath G₁ N).degree (Sum.inl i) = G₁.degree i := by
  rw [← (fusePath G₁ N).card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin M ⊕ Fin N) := (G₁.neighborFinset i).map ⟨Sum.inl, Sum.inl_injective⟩
  have hset : (fusePath G₁ N).neighborFinset (Sum.inl i) = S₁ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl j =>
      rw [fusePath_adj_inl_inl]
      simp [S₁]
    | inr a =>
      rw [fusePath_adj_inl_inr]
      simp only [S₁, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro h; omega
  rw [hset, Finset.card_map]

private lemma degree_fusePath_inr_zero {M N : ℕ} (G₁ : SimpleGraph (Fin M))
    [DecidableRel (fusePath G₁ N).Adj] (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (fusePath G₁ N).degree (Sum.inr ⟨0, by omega⟩) =
      (SimpleGraph.pathGraph N).degree ⟨0, by omega⟩ + 1 := by
  rw [← (fusePath G₁ N).card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree]
  let S₂ : Finset (Fin M ⊕ Fin N) :=
    ((SimpleGraph.pathGraph N).neighborFinset ⟨0, by omega⟩).map ⟨Sum.inr, Sum.inr_injective⟩
  have hnot : Sum.inl (⟨0, by omega⟩ : Fin M) ∉ S₂ := by simp [S₂]
  have hset : (fusePath G₁ N).neighborFinset (Sum.inr ⟨0, by omega⟩) =
      insert (Sum.inl ⟨0, by omega⟩) S₂ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    cases x with
    | inr b =>
      rw [fusePath_adj_inr_inr]
      simp [S₂]
    | inl i =>
      rw [fusePath_adj_inr_inl]
      simp only [S₂, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, or_false, Sum.inl.injEq]
      constructor
      · intro h; ext; exact h.2
      · intro h; exact ⟨trivial, congrArg Fin.val h⟩
  rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma degree_fusePath_inr_pos {M N : ℕ} (G₁ : SimpleGraph (Fin M))
    [DecidableRel (fusePath G₁ N).Adj] {a : Fin N} (ha : 0 < a.val) :
    (fusePath G₁ N).degree (Sum.inr a) = (SimpleGraph.pathGraph N).degree a := by
  rw [← (fusePath G₁ N).card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree]
  let S₂ : Finset (Fin M ⊕ Fin N) :=
    ((SimpleGraph.pathGraph N).neighborFinset a).map ⟨Sum.inr, Sum.inr_injective⟩
  have hset : (fusePath G₁ N).neighborFinset (Sum.inr a) = S₂ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inr b =>
      rw [fusePath_adj_inr_inr]
      simp [S₂]
    | inl i =>
      rw [fusePath_adj_inr_inl]
      simp only [S₂, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro h; omega
  rw [hset, Finset.card_map]

private lemma twice_card_edges_fusePath {M N : ℕ} (G₁ : SimpleGraph (Fin M))
    [DecidableRel G₁.Adj] [DecidableRel (fusePath G₁ N).Adj] (hM : 1 ≤ M) (hN : 1 ≤ N) :
    2 * (fusePath G₁ N).edgeFinset.card = 2 * G₁.edgeFinset.card + 2 * N := by
  rw [← (fusePath G₁ N).sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
  have hleft : ∑ i : Fin M, (fusePath G₁ N).degree (Sum.inl i) =
      (∑ i : Fin M, G₁.degree i) + 1 := by
    let z : Fin M := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (fusePath G₁ N).degree (Sum.inl i))
        (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ G₁.degree i) (Finset.mem_univ z)]
    have hz : (fusePath G₁ N).degree (Sum.inl z) = G₁.degree z + 1 :=
      degree_fusePath_inl_zero G₁ hM hN
    have hrest : ∑ i ∈ Finset.univ.erase z, (fusePath G₁ N).degree (Sum.inl i) =
        ∑ i ∈ Finset.univ.erase z, G₁.degree i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ z := (Finset.mem_erase.mp hi).1
      have hpos : 0 < i.val := by
        by_contra h0
        apply hne
        ext
        dsimp [z]
        omega
      exact degree_fusePath_inl_pos G₁ hpos
    rw [hz, hrest]
    omega
  have hright : ∑ a : Fin N, (fusePath G₁ N).degree (Sum.inr a) =
      (∑ a : Fin N, (SimpleGraph.pathGraph N).degree a) + 1 := by
    let z : Fin N := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ (fusePath G₁ N).degree (Sum.inr a))
        (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ (fun a ↦ (SimpleGraph.pathGraph N).degree a)
        (Finset.mem_univ z)]
    have hz : (fusePath G₁ N).degree (Sum.inr z) = (SimpleGraph.pathGraph N).degree z + 1 :=
      degree_fusePath_inr_zero G₁ hM hN
    have hrest : ∑ a ∈ Finset.univ.erase z, (fusePath G₁ N).degree (Sum.inr a) =
        ∑ a ∈ Finset.univ.erase z, (SimpleGraph.pathGraph N).degree a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne : a ≠ z := (Finset.mem_erase.mp ha).1
      have hpos : 0 < a.val := by
        by_contra h0
        apply hne
        ext
        dsimp [z]
        omega
      exact degree_fusePath_inr_pos G₁ hpos
    rw [hz, hrest]
    omega
  rw [hleft, hright, G₁.sum_degrees_eq_twice_card_edges, sum_degrees_pathGraph hN]
  omega

/-- Closed-form distance metric on `fusePath G₁ N`. -/
private noncomputable def fusePathDist {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (hM : 1 ≤ M) :
    Fin M ⊕ Fin N → Fin M ⊕ Fin N → ℕ∞
  | Sum.inl i, Sum.inl j => G₁.edist i j
  | Sum.inl i, Sum.inr a => G₁.edist i ⟨0, by omega⟩ + ↑(a.val + 1)
  | Sum.inr a, Sum.inl i => G₁.edist i ⟨0, by omega⟩ + ↑(a.val + 1)
  | Sum.inr a, Sum.inr b => (SimpleGraph.pathGraph N).edist a b

private lemma fusePathDist_self {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (hM : 1 ≤ M)
    (u : Fin M ⊕ Fin N) : fusePathDist G₁ hM u u = 0 := by
  cases u <;> simp [fusePathDist]

private lemma fusePathDist_step {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (hM : 1 ≤ M)
    {x y : Fin M ⊕ Fin N} (hadj : (fusePath G₁ N).Adj x y) (z : Fin M ⊕ Fin N) :
    fusePathDist G₁ hM x z ≤ 1 + fusePathDist G₁ hM y z := by
  cases z with
  | inl k =>
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hadj' : G₁.Adj i j := hadj
        simp only [fusePathDist]
        calc
          G₁.edist i k ≤ G₁.edist i j + G₁.edist j k := SimpleGraph.edist_triangle
          _ ≤ 1 + G₁.edist j k :=
            add_le_add (SimpleGraph.edist_le (G := G₁) (SimpleGraph.Walk.cons hadj' .nil)) le_rfl
      | inr b =>
        simp only [fusePathDist]
        have hi : i = ⟨0, by omega⟩ := by ext; exact hadj.1
        rw [hi, SimpleGraph.edist_comm]
        calc
          G₁.edist k ⟨0, by omega⟩ = G₁.edist k ⟨0, by omega⟩ + 0 := (add_zero _).symm
          _ ≤ G₁.edist k ⟨0, by omega⟩ + (1 + ↑(b.val + 1)) := add_le_add le_rfl bot_le
          _ = 1 + (G₁.edist k ⟨0, by omega⟩ + ↑(b.val + 1)) := by ac_rfl
    | inr a =>
      cases y with
      | inl j =>
        simp only [fusePathDist]
        have ha : a.val = 0 := hadj.1
        have hj : j = ⟨0, by omega⟩ := by ext; exact hadj.2
        rw [ha, hj, SimpleGraph.edist_comm]
        simp only [zero_add, Nat.cast_one]
        rw [add_comm]
      | inr b =>
        have hadj' : (SimpleGraph.pathGraph N).Adj a b := hadj
        simp only [fusePathDist]
        have hstep : (↑(a.val + 1) : ℕ∞) ≤ 1 + ↑(b.val + 1) := by
          have hab : a.val ≤ b.val + 1 := by
            rw [SimpleGraph.pathGraph_adj] at hadj'
            omega
          exact_mod_cast (by omega : a.val + 1 ≤ 1 + (b.val + 1))
        calc
          G₁.edist k ⟨0, by omega⟩ + ↑(a.val + 1)
              ≤ G₁.edist k ⟨0, by omega⟩ + (1 + ↑(b.val + 1)) := add_le_add le_rfl hstep
          _ = 1 + (G₁.edist k ⟨0, by omega⟩ + ↑(b.val + 1)) := by ac_rfl
  | inr c =>
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hadj' : G₁.Adj i j := hadj
        simp only [fusePathDist]
        have htri : G₁.edist i ⟨0, by omega⟩ ≤ 1 + G₁.edist j ⟨0, by omega⟩ := by
          calc
            G₁.edist i ⟨0, by omega⟩
                ≤ G₁.edist i j + G₁.edist j ⟨0, by omega⟩ := SimpleGraph.edist_triangle
            _ ≤ 1 + G₁.edist j ⟨0, by omega⟩ :=
              add_le_add (SimpleGraph.edist_le (G := G₁) (SimpleGraph.Walk.cons hadj' .nil)) le_rfl
        calc
          G₁.edist i ⟨0, by omega⟩ + ↑(c.val + 1)
              ≤ (1 + G₁.edist j ⟨0, by omega⟩) + ↑(c.val + 1) := add_le_add htri le_rfl
          _ = 1 + (G₁.edist j ⟨0, by omega⟩ + ↑(c.val + 1)) := by ac_rfl
      | inr b =>
        simp only [fusePathDist]
        have hi : i = ⟨0, by omega⟩ := by ext; exact hadj.1
        have hb : b.val = 0 := hadj.2
        rw [hi, SimpleGraph.edist_self, zero_add, edist_pathGraph_eq_natDist, hb]
        simp only [Nat.dist_zero_left]
        rw [Nat.cast_add, Nat.cast_one, add_comm]
    | inr a =>
      cases y with
      | inl j =>
        simp only [fusePathDist]
        have ha : a.val = 0 := hadj.1
        have hj : j = ⟨0, by omega⟩ := by ext; exact hadj.2
        rw [hj, SimpleGraph.edist_self, zero_add, edist_pathGraph_eq_natDist, ha]
        simp only [Nat.dist_zero_left]
        exact_mod_cast (by omega : c.val ≤ 1 + (c.val + 1))
      | inr b =>
        have hadj' : (SimpleGraph.pathGraph N).Adj a b := hadj
        simp only [fusePathDist]
        calc
          (SimpleGraph.pathGraph N).edist a c
              ≤ (SimpleGraph.pathGraph N).edist a b + (SimpleGraph.pathGraph N).edist b c :=
                SimpleGraph.edist_triangle
          _ ≤ 1 + (SimpleGraph.pathGraph N).edist b c :=
            add_le_add
              (SimpleGraph.edist_le (G := SimpleGraph.pathGraph N)
                (SimpleGraph.Walk.cons hadj' .nil)) le_rfl

private lemma edist_fusePath_eq {M N : ℕ} (G₁ : SimpleGraph (Fin M)) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (u v : Fin M ⊕ Fin N) :
    (fusePath G₁ N).edist u v = fusePathDist G₁ hM u v := by
  apply le_antisymm
  · let f₁ : G₁ →g fusePath G₁ N := ⟨Sum.inl, fun hadj ↦ hadj⟩
    let f₂ : SimpleGraph.pathGraph N →g fusePath G₁ N := ⟨Sum.inr, fun hadj ↦ hadj⟩
    have hbridge : (fusePath G₁ N).Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) :=
      ⟨rfl, rfl⟩
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [fusePathDist]
        cases hd : G₁.edist i j with
        | top => exact le_top
        | coe d =>
          obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [hd]; simp)
          have hle := SimpleGraph.edist_le (w.map f₁)
          rw [SimpleGraph.Walk.length_map, hw, hd] at hle
          exact hle
      | inr a =>
        simp only [fusePathDist]
        cases hd : G₁.edist i ⟨0, by omega⟩ with
        | top => simp
        | coe d =>
          obtain ⟨w₁, hw₁⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [hd]; simp)
          obtain ⟨w₂, hw₂⟩ := SimpleGraph.exists_walk_of_edist_ne_top
            ((connected_pathGraph hN).edist_ne_top ⟨0, by omega⟩ a)
          have hw₂' : (w₂.length : ℕ∞) = ↑a.val := by
            rw [hw₂, edist_pathGraph_eq_natDist]
            simp [Nat.dist_zero_left]
          let w : (fusePath G₁ N).Walk (Sum.inl i) (Sum.inr a) :=
            (w₁.map f₁).append (SimpleGraph.Walk.cons hbridge (w₂.map f₂))
          have hle := SimpleGraph.edist_le w
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map, Nat.cast_add,
            Nat.cast_add, Nat.cast_one, hw₁, hw₂', hd] at hle
          simpa [Nat.cast_add, Nat.cast_one] using hle
    | inr a =>
      cases v with
      | inl i =>
        rw [SimpleGraph.edist_comm]
        simp only [fusePathDist]
        cases hd : G₁.edist i ⟨0, by omega⟩ with
        | top => simp
        | coe d =>
          obtain ⟨w₁, hw₁⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [hd]; simp)
          obtain ⟨w₂, hw₂⟩ := SimpleGraph.exists_walk_of_edist_ne_top
            ((connected_pathGraph hN).edist_ne_top ⟨0, by omega⟩ a)
          have hw₂' : (w₂.length : ℕ∞) = ↑a.val := by
            rw [hw₂, edist_pathGraph_eq_natDist]
            simp [Nat.dist_zero_left]
          let w : (fusePath G₁ N).Walk (Sum.inl i) (Sum.inr a) :=
            (w₁.map f₁).append (SimpleGraph.Walk.cons hbridge (w₂.map f₂))
          have hle := SimpleGraph.edist_le w
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map, Nat.cast_add,
            Nat.cast_add, Nat.cast_one, hw₁, hw₂', hd] at hle
          simpa [Nat.cast_add, Nat.cast_one] using hle
      | inr b =>
        simp only [fusePathDist]
        obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
          ((connected_pathGraph hN).edist_ne_top a b)
        have hle := SimpleGraph.edist_le (w.map f₂)
        rw [SimpleGraph.Walk.length_map, hw] at hle
        exact hle
  · refine le_iInf fun w ↦ ?_
    induction w with
    | nil => simp [fusePathDist_self]
    | @cons x y z hadj w ih =>
      have hlen : ((SimpleGraph.Walk.cons hadj w).length : ℕ∞) = 1 + (w.length : ℕ∞) := by
        simp [SimpleGraph.Walk.length_cons, add_comm]
      rw [hlen]
      exact le_trans (fusePathDist_step G₁ hM hadj z) (add_le_add le_rfl ih)

end FusePathHelpers

section LollipopAndTadpole

/-- **Lollipop Graph $L_{M,N}$ (`main.tex:221, 270-272, 288`)**: Fusion of the complete graph $K_M$
on `Fin M` with the path graph $P_N$ on `Fin N` via a single bridge edge between the shared vertex
`Sum.inl 0` and the path attachment vertex `Sum.inr 0`. -/
@[nolint defsWithUnderscore]
def lollipopGraph (M N : ℕ) : SimpleGraph (Fin M ⊕ Fin N) :=
  fusePath (⊤ : SimpleGraph (Fin M)) N

/-- Adjacency characterization of `lollipopGraph M N`. -/
theorem lollipopGraph_adj {M N : ℕ} {u v : Fin M ⊕ Fin N} :
    (lollipopGraph M N).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inr a, Sum.inr b => (SimpleGraph.pathGraph N).Adj a b
      | Sum.inl i, Sum.inr a => i.val = 0 ∧ a.val = 0
      | Sum.inr a, Sum.inl i => a.val = 0 ∧ i.val = 0 := by
  cases u <;> cases v <;> rfl

/-- Decidability of adjacency on `lollipopGraph M N`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelLollipopGraphAdj (M N : ℕ) : DecidableRel (lollipopGraph M N).Adj := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact decidable_of_iff (i ≠ j) (lollipopGraph_adj (u := .inl i) (v := .inl j)).symm
    | inr a =>
      exact decidable_of_iff (i.val = 0 ∧ a.val = 0)
        (lollipopGraph_adj (u := .inl i) (v := .inr a)).symm
  | inr a =>
    cases v with
    | inl i =>
      exact decidable_of_iff (a.val = 0 ∧ i.val = 0)
        (lollipopGraph_adj (u := .inr a) (v := .inl i)).symm
    | inr b =>
      exact decidable_of_iff ((SimpleGraph.pathGraph N).Adj a b)
        (lollipopGraph_adj (u := .inr a) (v := .inr b)).symm

/-- Degree of the `shared` vertex `Sum.inl 0` in $L_{M,N}$ (`M ≥ 1, N ≥ 1`) equals $M$
(`main.tex:271`). -/
theorem degree_lollipopGraph_shared {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (lollipopGraph M N).degree (Sum.inl ⟨0, by omega⟩) = M := by
  have h : (lollipopGraph M N).degree (Sum.inl ⟨0, by omega⟩) =
      (⊤ : SimpleGraph (Fin M)).degree ⟨0, by omega⟩ + 1 := by
    convert degree_fusePath_inl_zero (⊤ : SimpleGraph (Fin M)) hM hN; rfl
  rw [h, degree_complete]
  omega

/-- Degree of any non-shared `complete` vertex `Sum.inl i` (`0 < i.val`) in $L_{M,N}$ equals
$M - 1$ (`main.tex:270`). -/
theorem degree_lollipopGraph_complete {M N : ℕ} {i : Fin M} (hi : 0 < i.val) :
    (lollipopGraph M N).degree (Sum.inl i) = M - 1 := by
  have h : (lollipopGraph M N).degree (Sum.inl i) = (⊤ : SimpleGraph (Fin M)).degree i := by
    convert degree_fusePath_inl_pos (N := N) (⊤ : SimpleGraph (Fin M)) hi; rfl
  rw [h, degree_complete]

/-- Degree of the far `path` endpoint `Sum.inr (N - 1)` in $L_{M,N}$ (`M ≥ 1, N ≥ 1`) equals $1$
(`main.tex:272`). -/
theorem degree_lollipopGraph_path {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (lollipopGraph M N).degree (Sum.inr ⟨N - 1, by omega⟩) = 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have h : (lollipopGraph M 1).degree (Sum.inr ⟨0, by omega⟩) =
        (SimpleGraph.pathGraph 1).degree ⟨0, by omega⟩ + 1 := by
      convert degree_fusePath_inr_zero (⊤ : SimpleGraph (Fin M)) hM (le_refl 1); rfl
    have h0 : (SimpleGraph.pathGraph 1).degree ⟨0, by omega⟩ = 0 := by
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
    simpa [h0] using h
  · have hpos : 0 < (⟨N - 1, by omega⟩ : Fin N).val := by dsimp; omega
    have h : (lollipopGraph M N).degree (Sum.inr ⟨N - 1, by omega⟩) =
        (SimpleGraph.pathGraph N).degree ⟨N - 1, by omega⟩ := by
      convert degree_fusePath_inr_pos (⊤ : SimpleGraph (Fin M)) hpos; rfl
    rw [h]
    exact degree_pathGraph_last hN2

/-- Global density of the lollipop graph $L_{M,N}$ (`M ≥ 1, N ≥ 1`) equals
$(M(M - 1) + 2N) / ((M + N)(M + N - 1))$ (`main.tex:270`). For $M = N = 32$ this is
$11/42 \approx 0.2619$. -/
theorem graphDensity_lollipopGraph {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    graphDensity (lollipopGraph M N) =
      ((M : ℝ) * ((M : ℝ) - 1) + 2 * (N : ℝ)) /
        (((M : ℝ) + (N : ℝ)) * ((M : ℝ) + (N : ℝ) - 1)) := by
  rw [graphDensity_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have htop : 2 * (⊤ : SimpleGraph (Fin M)).edgeFinset.card = M * (M - 1) := by
    rw [← (⊤ : SimpleGraph (Fin M)).sum_degrees_eq_twice_card_edges]
    have hsum : ∑ v : Fin M, (⊤ : SimpleGraph (Fin M)).degree v = ∑ _ : Fin M, (M - 1) :=
      Finset.sum_congr rfl fun v _ ↦ degree_complete v
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2E : 2 * (lollipopGraph M N).edgeFinset.card = M * (M - 1) + 2 * N := by
    have h : 2 * (lollipopGraph M N).edgeFinset.card =
        2 * (⊤ : SimpleGraph (Fin M)).edgeFinset.card + 2 * N := by
      convert twice_card_edges_fusePath (⊤ : SimpleGraph (Fin M)) hM hN; rfl
    rw [h, htop]
  have h2E_R : (2 * ((lollipopGraph M N).edgeFinset.card : ℝ)) =
      (M : ℝ) * ((M : ℝ) - 1) + 2 * (N : ℝ) := by
    have h : ((2 * (lollipopGraph M N).edgeFinset.card : ℕ) : ℝ) =
        ((M * (M - 1) + 2 * N : ℕ) : ℝ) := by exact_mod_cast h2E
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hM, Nat.cast_one] at h
    exact h
  rw [h2E_R, Nat.cast_add]

/-- Normalized degree centrality of a `complete` vertex in $L_{M,N}$ (`main.tex:270`). -/
theorem normalizedDegreeCentrality_lollipopGraph_complete {M N : ℕ} (hM : 1 ≤ M)
    {i : Fin M} (hi : 0 < i.val) :
    normalizedDegreeCentrality (lollipopGraph M N) (Sum.inl i) =
      ((M : ℝ) - 1) / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_lollipopGraph_complete hi, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_sub hM, Nat.cast_one, Nat.cast_add]

/-- Normalized degree centrality of the `shared` vertex in $L_{M,N}$ (`main.tex:271`). -/
theorem normalizedDegreeCentrality_lollipopGraph_shared {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    normalizedDegreeCentrality (lollipopGraph M N) (Sum.inl ⟨0, by omega⟩) =
      (M : ℝ) / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_lollipopGraph_shared hM hN, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_add]

/-- Normalized degree centrality of the `path` vertex in $L_{M,N}$ (`main.tex:272`). -/
theorem normalizedDegreeCentrality_lollipopGraph_path {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    normalizedDegreeCentrality (lollipopGraph M N) (Sum.inr ⟨N - 1, by omega⟩) =
      1 / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_lollipopGraph_path hM hN, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_one, Nat.cast_add]

private lemma edist_top_le_one {V : Type*} (u v : V) : (⊤ : SimpleGraph V).edist u v ≤ 1 := by
  by_cases h : u = v
  · subst h; simp
  · exact SimpleGraph.edist_le (G := (⊤ : SimpleGraph V)) (SimpleGraph.Walk.cons h .nil)

private lemma edist_top_of_ne {V : Type*} {u v : V} (h : u ≠ v) :
    (⊤ : SimpleGraph V).edist u v = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.mpr h

/-- Eccentricity of the `shared` vertex in $L_{M,N}$ (`M ≥ 2, N ≥ 1`) equals $N$
(`main.tex:271`). -/
theorem eccent_lollipopGraph_shared {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) :
    (lollipopGraph M N).eccent (Sum.inl ⟨0, by omega⟩) = N := by
  have hM1 : 1 ≤ M := by omega
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro v
    change (fusePath (⊤ : SimpleGraph (Fin M)) N).edist _ v ≤ N
    rw [edist_fusePath_eq _ hM1 hN]
    cases v with
    | inl j =>
      simp only [fusePathDist]
      exact le_trans (edist_top_le_one _ _) (by exact_mod_cast hN)
    | inr a =>
      simp only [fusePathDist, SimpleGraph.edist_self, zero_add]
      exact_mod_cast (by omega : a.val + 1 ≤ N)
  · refine le_iSup_of_le (Sum.inr ⟨N - 1, by omega⟩) ?_
    change (N : ℕ∞) ≤ (fusePath (⊤ : SimpleGraph (Fin M)) N).edist _ _
    rw [edist_fusePath_eq _ hM1 hN]
    simp only [fusePathDist, SimpleGraph.edist_self, zero_add]
    exact_mod_cast (by omega : N ≤ N - 1 + 1)

/-- Eccentricity of a `complete` vertex `Sum.inl i` (`0 < i.val`) in $L_{M,N}$ (`M ≥ 2, N ≥ 1`)
equals $N + 1$ (`main.tex:270`). -/
theorem eccent_lollipopGraph_complete {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    {i : Fin M} (hi : 0 < i.val) :
    (lollipopGraph M N).eccent (Sum.inl i) = ↑(N + 1) := by
  have hM1 : 1 ≤ M := by omega
  have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro v
    change (fusePath (⊤ : SimpleGraph (Fin M)) N).edist _ v ≤ ↑(N + 1)
    rw [edist_fusePath_eq _ hM1 hN]
    cases v with
    | inl j =>
      simp only [fusePathDist]
      exact le_trans (edist_top_le_one _ _) (by exact_mod_cast (by omega : 1 ≤ N + 1))
    | inr a =>
      simp only [fusePathDist, edist_top_of_ne hne]
      exact_mod_cast (by omega : 1 + (a.val + 1) ≤ N + 1)
  · refine le_iSup_of_le (Sum.inr ⟨N - 1, by omega⟩) ?_
    change (↑(N + 1) : ℕ∞) ≤ (fusePath (⊤ : SimpleGraph (Fin M)) N).edist _ _
    rw [edist_fusePath_eq _ hM1 hN]
    simp only [fusePathDist, edist_top_of_ne hne]
    exact_mod_cast (by omega : N + 1 ≤ 1 + (N - 1 + 1))

/-- Eccentricity of the far `path` vertex `Sum.inr (N - 1)` in $L_{M,N}$ (`M ≥ 2, N ≥ 1`) equals
$N + 1$ (`main.tex:272`). -/
theorem eccent_lollipopGraph_path {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) :
    (lollipopGraph M N).eccent (Sum.inr ⟨N - 1, by omega⟩) = ↑(N + 1) := by
  have hM1 : 1 ≤ M := by omega
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro v
    change (fusePath (⊤ : SimpleGraph (Fin M)) N).edist _ v ≤ ↑(N + 1)
    rw [edist_fusePath_eq _ hM1 hN]
    cases v with
    | inl j =>
      simp only [fusePathDist]
      have h1 : (⊤ : SimpleGraph (Fin M)).edist j ⟨0, by omega⟩ ≤ 1 := edist_top_le_one _ _
      have h2 : (↑(N - 1 + 1) : ℕ∞) = N := by exact_mod_cast (by omega : N - 1 + 1 = N)
      rw [h2, Nat.cast_add, Nat.cast_one, add_comm (N : ℕ∞) 1]
      exact add_le_add h1 le_rfl
    | inr b =>
      simp only [fusePathDist, edist_pathGraph_eq_natDist]
      exact_mod_cast (by
        have h : Nat.dist (N - 1) b.val ≤ N - 1 := by
          rw [Nat.dist_eq_sub_of_le_right (by omega : b.val ≤ N - 1)]; omega
        omega : Nat.dist (N - 1) b.val ≤ N + 1)
  · refine le_iSup_of_le (Sum.inl ⟨1, by omega⟩) ?_
    change (↑(N + 1) : ℕ∞) ≤ (fusePath (⊤ : SimpleGraph (Fin M)) N).edist _ _
    rw [edist_fusePath_eq _ hM1 hN]
    have hne : (⟨1, by omega⟩ : Fin M) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    simp only [fusePathDist, edist_top_of_ne hne]
    exact_mod_cast (by omega : N + 1 ≤ 1 + (N - 1 + 1))

/-- **Tadpole Graph $T_{M,N}$ (`main.tex:221, 273-275, 288`)**: Fusion of the cycle graph $C_M$
on `Fin M` with the path graph $P_N$ on `Fin N` via a single bridge edge between the shared vertex
`Sum.inl 0` and the path attachment vertex `Sum.inr 0`. -/
@[nolint defsWithUnderscore]
def tadpoleGraph (M N : ℕ) : SimpleGraph (Fin M ⊕ Fin N) :=
  fusePath (SimpleGraph.cycleGraph M) N

/-- Adjacency characterization of `tadpoleGraph M N`. -/
theorem tadpoleGraph_adj {M N : ℕ} {u v : Fin M ⊕ Fin N} :
    (tadpoleGraph M N).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => (SimpleGraph.cycleGraph M).Adj i j
      | Sum.inr a, Sum.inr b => (SimpleGraph.pathGraph N).Adj a b
      | Sum.inl i, Sum.inr a => i.val = 0 ∧ a.val = 0
      | Sum.inr a, Sum.inl i => a.val = 0 ∧ i.val = 0 := by
  cases u <;> cases v <;> rfl

/-- Decidability of adjacency on `tadpoleGraph M N`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTadpoleGraphAdj (M N : ℕ) : DecidableRel (tadpoleGraph M N).Adj := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      exact decidable_of_iff ((SimpleGraph.cycleGraph M).Adj i j)
        (tadpoleGraph_adj (u := .inl i) (v := .inl j)).symm
    | inr a =>
      exact decidable_of_iff (i.val = 0 ∧ a.val = 0)
        (tadpoleGraph_adj (u := .inl i) (v := .inr a)).symm
  | inr a =>
    cases v with
    | inl i =>
      exact decidable_of_iff (a.val = 0 ∧ i.val = 0)
        (tadpoleGraph_adj (u := .inr a) (v := .inl i)).symm
    | inr b =>
      exact decidable_of_iff ((SimpleGraph.pathGraph N).Adj a b)
        (tadpoleGraph_adj (u := .inr a) (v := .inr b)).symm

/-- Degree of the `shared` vertex `Sum.inl 0` in $T_{M,N}$ (`M ≥ 3, N ≥ 1`) equals $3$
(`main.tex:274`). -/
theorem degree_tadpoleGraph_shared {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) :
    (tadpoleGraph M N).degree (Sum.inl ⟨0, by omega⟩) = 3 := by
  have h : (tadpoleGraph M N).degree (Sum.inl ⟨0, by omega⟩) =
      (SimpleGraph.cycleGraph M).degree ⟨0, by omega⟩ + 1 := by
    convert degree_fusePath_inl_zero (SimpleGraph.cycleGraph M) (by omega) hN; rfl
  rw [h, degree_cycleGraph hM]

/-- Degree of any non-shared `cycle` vertex `Sum.inl i` (`0 < i.val`) in $T_{M,N}$ (`M ≥ 3`)
equals $2$ (`main.tex:273`). -/
theorem degree_tadpoleGraph_cycle {M N : ℕ} (hM : 3 ≤ M) {i : Fin M} (hi : 0 < i.val) :
    (tadpoleGraph M N).degree (Sum.inl i) = 2 := by
  have h : (tadpoleGraph M N).degree (Sum.inl i) = (SimpleGraph.cycleGraph M).degree i := by
    convert degree_fusePath_inl_pos (N := N) (SimpleGraph.cycleGraph M) hi; rfl
  rw [h, degree_cycleGraph hM]

/-- Degree of the far `path` vertex `Sum.inr (N - 1)` in $T_{M,N}$ (`M ≥ 1, N ≥ 1`) equals $1$
(`main.tex:275`). -/
theorem degree_tadpoleGraph_path {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (tadpoleGraph M N).degree (Sum.inr ⟨N - 1, by omega⟩) = 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have h : (tadpoleGraph M 1).degree (Sum.inr ⟨0, by omega⟩) =
        (SimpleGraph.pathGraph 1).degree ⟨0, by omega⟩ + 1 := by
      convert degree_fusePath_inr_zero (SimpleGraph.cycleGraph M) hM (le_refl 1); rfl
    have h0 : (SimpleGraph.pathGraph 1).degree ⟨0, by omega⟩ = 0 := by
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
    simpa [h0] using h
  · have hpos : 0 < (⟨N - 1, by omega⟩ : Fin N).val := by dsimp; omega
    have h : (tadpoleGraph M N).degree (Sum.inr ⟨N - 1, by omega⟩) =
        (SimpleGraph.pathGraph N).degree ⟨N - 1, by omega⟩ := by
      convert degree_fusePath_inr_pos (SimpleGraph.cycleGraph M) hpos; rfl
    rw [h]
    exact degree_pathGraph_last hN2

/-- Global density of the tadpole graph $T_{M,N}$ (`M ≥ 3, N ≥ 1`) equals $2 / (M + N - 1)$
(`main.tex:273`). For $M = N = 32$ this is $2 / 63 \approx 0.0317$. -/
theorem graphDensity_tadpoleGraph {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) :
    graphDensity (tadpoleGraph M N) = 2 / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [graphDensity_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcyc : 2 * (SimpleGraph.cycleGraph M).edgeFinset.card = 2 * M := by
    rw [← (SimpleGraph.cycleGraph M).sum_degrees_eq_twice_card_edges]
    have hsum : ∑ v : Fin M, (SimpleGraph.cycleGraph M).degree v = ∑ _ : Fin M, 2 :=
      Finset.sum_congr rfl fun v _ ↦ degree_cycleGraph hM v
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have h2E : 2 * (tadpoleGraph M N).edgeFinset.card = 2 * (M + N) := by
    have h : 2 * (tadpoleGraph M N).edgeFinset.card =
        2 * (SimpleGraph.cycleGraph M).edgeFinset.card + 2 * N := by
      convert twice_card_edges_fusePath (SimpleGraph.cycleGraph M) (by omega) hN; rfl
    omega
  have h2E_R : (2 * ((tadpoleGraph M N).edgeFinset.card : ℝ)) = 2 * ((M : ℝ) + (N : ℝ)) := by
    have h : ((2 * (tadpoleGraph M N).edgeFinset.card : ℕ) : ℝ) = ((2 * (M + N) : ℕ) : ℝ) := by
      exact_mod_cast h2E
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at h
    exact h
  rw [h2E_R, Nat.cast_add]
  have hMN : (M : ℝ) + (N : ℝ) ≠ 0 := by positivity
  have hMN1 : (M : ℝ) + (N : ℝ) - 1 ≠ 0 := by
    have hM' : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hMN, hMN1]

/-- Normalized degree centrality of a non-shared `cycle` vertex in $T_{M,N}$ (`main.tex:273`). -/
theorem normalizedDegreeCentrality_tadpoleGraph_cycle {M N : ℕ} (hM : 3 ≤ M)
    {i : Fin M} (hi : 0 < i.val) :
    normalizedDegreeCentrality (tadpoleGraph M N) (Sum.inl i) =
      2 / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_tadpoleGraph_cycle hM hi, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_add]

/-- Normalized degree centrality of the `shared` vertex in $T_{M,N}$ (`main.tex:274`). -/
theorem normalizedDegreeCentrality_tadpoleGraph_shared {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) :
    normalizedDegreeCentrality (tadpoleGraph M N) (Sum.inl ⟨0, by omega⟩) =
      3 / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_tadpoleGraph_shared hM hN, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_add]

/-- Normalized degree centrality of the `path` vertex in $T_{M,N}$ (`main.tex:275`). -/
theorem normalizedDegreeCentrality_tadpoleGraph_path {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    normalizedDegreeCentrality (tadpoleGraph M N) (Sum.inr ⟨N - 1, by omega⟩) =
      1 / ((M : ℝ) + (N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_tadpoleGraph_path hM hN, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_one, Nat.cast_add]

private lemma cycleDist_zero_half {M : ℕ} (hM : 1 ≤ M) :
    SimpleGraph.cycleDist M ⟨M / 2, by omega⟩ ⟨0, by omega⟩ = M / 2 := by
  have : NeZero M := ⟨by omega⟩
  have h := SimpleGraph.dist_cycleGraph_cycleAntipodeIso (0 : Fin M)
  rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleAntipodeIso_apply, zero_add] at h
  have hof : Fin.ofNat M (M / 2) = ⟨M / 2, by omega⟩ := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : M / 2 < M)]
  have h0 : (0 : Fin M) = ⟨0, by omega⟩ := rfl
  rw [hof, h0, SimpleGraph.cycleDist_comm] at h
  exact h

/-- Eccentricity of the `shared` vertex in $T_{M,N}$ (`M ≥ 3, N ≥ 1`) equals
$\max(N, \lfloor M / 2 \rfloor)$ (`main.tex:274`). -/
theorem eccent_tadpoleGraph_shared {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) :
    (tadpoleGraph M N).eccent (Sum.inl ⟨0, by omega⟩) = ↑(max N (M / 2)) := by
  have hM1 : 1 ≤ M := by omega
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro v
    change (fusePath (SimpleGraph.cycleGraph M) N).edist _ v ≤ ↑(max N (M / 2))
    rw [edist_fusePath_eq _ hM1 hN]
    cases v with
    | inl j =>
      simp only [fusePathDist, SimpleGraph.edist_cycleGraph]
      have hle := SimpleGraph.cycleDist_le_half (⟨0, by omega⟩ : Fin M) j
      exact_mod_cast le_trans hle (le_max_right N (M / 2))
    | inr a =>
      simp only [fusePathDist, SimpleGraph.edist_self, zero_add]
      exact_mod_cast le_trans (by omega : a.val + 1 ≤ N) (le_max_left N (M / 2))
  · have hcast : (↑(max N (M / 2)) : ℕ∞) = max (N : ℕ∞) (↑(M / 2)) := by
      cases le_total N (M / 2) with
      | inl h =>
        rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
      | inr h =>
        rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
    rw [hcast, max_le_iff]
    constructor
    · refine le_iSup_of_le (Sum.inr ⟨N - 1, by omega⟩) ?_
      change (N : ℕ∞) ≤ (fusePath (SimpleGraph.cycleGraph M) N).edist _ _
      rw [edist_fusePath_eq _ hM1 hN]
      simp only [fusePathDist, SimpleGraph.edist_self, zero_add]
      exact_mod_cast (by omega : N ≤ N - 1 + 1)
    · refine le_iSup_of_le (Sum.inl ⟨M / 2, by omega⟩) ?_
      change (↑(M / 2) : ℕ∞) ≤ (fusePath (SimpleGraph.cycleGraph M) N).edist _ _
      rw [edist_fusePath_eq _ hM1 hN]
      simp only [fusePathDist, SimpleGraph.edist_cycleGraph]
      rw [SimpleGraph.cycleDist_comm, cycleDist_zero_half hM1]

/-- Eccentricity of the far `path` vertex `Sum.inr (N - 1)` in $T_{M,N}$ (`M ≥ 3, N ≥ 1`) equals
$N + \lfloor M / 2 \rfloor$ (`main.tex:275`). -/
theorem eccent_tadpoleGraph_path {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) :
    (tadpoleGraph M N).eccent (Sum.inr ⟨N - 1, by omega⟩) = ↑(N + M / 2) := by
  have hM1 : 1 ≤ M := by omega
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro v
    change (fusePath (SimpleGraph.cycleGraph M) N).edist _ v ≤ ↑(N + M / 2)
    rw [edist_fusePath_eq _ hM1 hN]
    cases v with
    | inl j =>
      simp only [fusePathDist, SimpleGraph.edist_cycleGraph]
      have hle := SimpleGraph.cycleDist_le_half j (⟨0, by omega⟩ : Fin M)
      exact_mod_cast (by omega : SimpleGraph.cycleDist M j ⟨0, by omega⟩ + (N - 1 + 1) ≤ N + M / 2)
    | inr b =>
      simp only [fusePathDist, edist_pathGraph_eq_natDist]
      have hle : Nat.dist (N - 1) b.val ≤ N - 1 := by
        rw [Nat.dist_eq_sub_of_le_right (by omega : b.val ≤ N - 1)]
        omega
      exact_mod_cast (by omega : Nat.dist (N - 1) b.val ≤ N + M / 2)
  · refine le_iSup_of_le (Sum.inl ⟨M / 2, by omega⟩) ?_
    change (↑(N + M / 2) : ℕ∞) ≤ (fusePath (SimpleGraph.cycleGraph M) N).edist _ _
    rw [edist_fusePath_eq _ hM1 hN]
    simp only [fusePathDist, SimpleGraph.edist_cycleGraph, cycleDist_zero_half hM1]
    exact_mod_cast (by omega : N + M / 2 ≤ M / 2 + (N - 1 + 1))

/-- Eccentricity of the antipodal `cycle` vertex `Sum.inl (M / 2)` in $T_{M,N}$ (`M ≥ 3, N ≥ 1`)
equals $N + \lfloor M / 2 \rfloor$ (`main.tex:273`). -/
theorem eccent_tadpoleGraph_cycle_antipode {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) :
    (tadpoleGraph M N).eccent (Sum.inl ⟨M / 2, by omega⟩) = ↑(N + M / 2) := by
  have hM1 : 1 ≤ M := by omega
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro v
    change (fusePath (SimpleGraph.cycleGraph M) N).edist _ v ≤ ↑(N + M / 2)
    rw [edist_fusePath_eq _ hM1 hN]
    cases v with
    | inl j =>
      simp only [fusePathDist, SimpleGraph.edist_cycleGraph]
      have hle := SimpleGraph.cycleDist_le_half (⟨M / 2, by omega⟩ : Fin M) j
      exact_mod_cast (by omega : SimpleGraph.cycleDist M ⟨M / 2, by omega⟩ j ≤ N + M / 2)
    | inr a =>
      simp only [fusePathDist, SimpleGraph.edist_cycleGraph, cycleDist_zero_half hM1]
      exact_mod_cast (by omega : M / 2 + (a.val + 1) ≤ N + M / 2)
  · refine le_iSup_of_le (Sum.inr ⟨N - 1, by omega⟩) ?_
    change (↑(N + M / 2) : ℕ∞) ≤ (fusePath (SimpleGraph.cycleGraph M) N).edist _ _
    rw [edist_fusePath_eq _ hM1 hN]
    simp only [fusePathDist, SimpleGraph.edist_cycleGraph, cycleDist_zero_half hM1]
    exact_mod_cast (by omega : N + M / 2 ≤ M / 2 + (N - 1 + 1))

end LollipopAndTadpole

section RingLattice

/-- **Ring-Lattice Graph $RL_{N,k}$ (`main.tex:430-453`)**: The $k$-nearest-neighbor ring-lattice
graph on `Fin N`, where distinct vertices $i, j$ are adjacent iff their cyclic distance
`SimpleGraph.cycleDist N i j` is at most $\lfloor k / 2 \rfloor$. -/
@[nolint defsWithUnderscore]
def ringLattice (N k : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ SimpleGraph.cycleDist N i j ≤ k / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [SimpleGraph.cycleDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `ringLattice N k`. -/
theorem ringLattice_adj {N k : ℕ} {i j : Fin N} :
    (ringLattice N k).Adj i j ↔ i ≠ j ∧ SimpleGraph.cycleDist N i j ≤ k / 2 :=
  Iff.rfl

/-- Decidability of adjacency on `ringLattice N k`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelRingLatticeAdj (N k : ℕ) : DecidableRel (ringLattice N k).Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ SimpleGraph.cycleDist N i j ≤ k / 2) ringLattice_adj.symm

/-- Every ring-lattice graph $RL_{N,k}$ is vertex-transitive (`main.tex:432`). -/
theorem isVertexTransitive_ringLattice (N k : ℕ) :
    IsVertexTransitive (ringLattice N k) := by
  rw [isVertexTransitive_iff]
  intro u v
  have : NeZero N := ⟨by have := u.isLt; omega⟩
  refine ⟨{
    toEquiv := Equiv.addRight (v - u)
    map_rel_iff' := by
      intro a b
      simp only [Equiv.coe_addRight, ringLattice_adj, SimpleGraph.cycleDist_def]
      have hsub1 : (b + (v - u)) - (a + (v - u)) = b - a := by abel
      have hsub2 : (a + (v - u)) - (b + (v - u)) = a - b := by abel
      rw [hsub1, hsub2]
      simp
  }, by simp⟩

/-- At $k = 2$, the ring-lattice $RL_{N,2}$ (`N ≥ 3`) recovers the cycle graph $C_N$
(`main.tex:432, 451`). -/
theorem ringLattice_two_eq_cycleGraph {N : ℕ} (hN : 3 ≤ N) :
    ringLattice N 2 = SimpleGraph.cycleGraph N := by
  have : NeZero N := ⟨by omega⟩
  ext i j
  rw [ringLattice_adj, ← SimpleGraph.edist_eq_one_iff_adj, SimpleGraph.edist_cycleGraph]
  have hzero : SimpleGraph.cycleDist N i j = 0 ↔ i = j := by
    rw [SimpleGraph.cycleDist_def, Nat.min_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact (sub_eq_zero.mp (Fin.ext (by simpa using h))).symm
      · exact sub_eq_zero.mp (Fin.ext (by simpa using h))
    · rintro rfl; left; simp
  constructor
  · rintro ⟨hne, hle⟩
    have hpos : 0 < SimpleGraph.cycleDist N i j := Nat.pos_of_ne_zero (mt hzero.mp hne)
    have h1 : SimpleGraph.cycleDist N i j = 1 := by omega
    simp [h1]
  · intro h1
    have h1' : SimpleGraph.cycleDist N i j = 1 := by exact_mod_cast h1
    exact ⟨fun heq ↦ by have := hzero.mpr heq; omega, by omega⟩

/-- Whenever $\lfloor N / 2 \rfloor \le \lfloor k / 2 \rfloor$ (in particular $k = N$), the
ring-lattice $RL_{N,k}$ recovers the complete graph $K_N$ (`main.tex:432, 451`). -/
theorem ringLattice_eq_top_of_half_le {N k : ℕ} (hk : N / 2 ≤ k / 2) :
    ringLattice N k = ⊤ := by
  ext i j
  simp only [ringLattice_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  exact le_trans (SimpleGraph.cycleDist_le_half i j) hk

/-- Monotonicity of the ring-lattice graph family in $k$ (`main.tex:432`). -/
theorem ringLattice_mono {N k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ringLattice N k₁ ≤ ringLattice N k₂ := fun _ _ hadj ↦
  ⟨hadj.1, le_trans hadj.2 (Nat.div_le_div_right h)⟩

/-- Exact degree of every vertex in $RL_{N,2r}$ when $2r < N$ equals $2r$ (`main.tex:432, 444`). -/
theorem degree_ringLattice_even {N r : ℕ} (hr : 2 * r < N) (v : Fin N) :
    (ringLattice N (2 * r)).degree v = 2 * r := by
  have : NeZero N := ⟨by omega⟩
  rw [← (ringLattice N (2 * r)).card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin N) :=
    (Finset.Icc 1 r).image (fun t ↦ v + Fin.ofNat N t)
  let S₂ : Finset (Fin N) :=
    (Finset.Icc 1 r).image (fun t ↦ v - Fin.ofNat N t)
  have hcard1 : S₁.card = r := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have h' : Fin.ofNat N a = Fin.ofNat N b := add_left_cancel hab
      have hval := congrArg Fin.val h'
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : a < N),
        Nat.mod_eq_of_lt (by omega : b < N)] at hval
      exact hval
  have hcard2 : S₂.card = r := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have h' : Fin.ofNat N a = Fin.ofNat N b := by
        have hsub : v - (v - Fin.ofNat N a) = v - (v - Fin.ofNat N b) :=
          congrArg (fun x ↦ v - x) hab
        simpa [sub_sub_cancel] using hsub
      have hval := congrArg Fin.val h'
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : a < N),
        Nat.mod_eq_of_lt (by omega : b < N)] at hval
      exact hval
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_image] at hw1 hw2
    obtain ⟨a, ha, rfl⟩ := hw1
    obtain ⟨b, hb, hab⟩ := hw2
    rw [Finset.mem_Icc] at ha hb
    have hsum : Fin.ofNat N a + Fin.ofNat N b = 0 := by
      calc
        Fin.ofNat N a + Fin.ofNat N b = (v + Fin.ofNat N a) - (v - Fin.ofNat N b) := by abel
        _ = 0 := sub_eq_zero.mpr hab.symm
    have hval := congrArg Fin.val hsum
    simp only [Fin.val_add, Fin.val_ofNat, Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : a < N), Nat.mod_eq_of_lt (by omega : b < N)] at hval
    rw [Nat.mod_eq_of_lt (by omega : a + b < N)] at hval
    omega
  have hunion : (ringLattice N (2 * r)).neighborFinset v = S₁ ∪ S₂ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, ringLattice_adj, SimpleGraph.cycleDist_def,
      Nat.mul_div_cancel_left r (by omega : 0 < 2), Finset.mem_union, Finset.mem_image,
      Finset.mem_image]
    constructor
    · rintro ⟨hne, hle⟩
      rcases min_le_iff.mp hle with h1 | h2
      · left
        refine ⟨(w - v).val, Finset.mem_Icc.mpr ⟨?_, h1⟩, ?_⟩
        · by_contra h0
          apply hne
          exact (sub_eq_zero.mp (Fin.ext (by omega : (w - v).val = 0))).symm
        · have hof : Fin.ofNat N (w - v).val = w - v := by
            ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (w - v).isLt]
          rw [hof]
          abel
      · right
        refine ⟨(v - w).val, Finset.mem_Icc.mpr ⟨?_, h2⟩, ?_⟩
        · by_contra h0
          apply hne
          exact sub_eq_zero.mp (Fin.ext (by omega : (v - w).val = 0))
        · have hof : Fin.ofNat N (v - w).val = v - w := by
            ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (v - w).isLt]
          rw [hof]
          abel
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · rw [Finset.mem_Icc] at ha
        have hsub : v + Fin.ofNat N a - v = Fin.ofNat N a := by abel
        refine ⟨?_, ?_⟩
        · intro heq
          have h0 : Fin.ofNat N a = 0 := by
            calc
              Fin.ofNat N a = (v + Fin.ofNat N a) - v := hsub.symm
              _ = v - v := by rw [← heq]
              _ = 0 := sub_self v
          have hval := congrArg Fin.val h0
          simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : a < N)] at hval
          omega
        · rw [hsub]
          refine le_trans (min_le_left _ _) ?_
          simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : a < N), ha.2]
      · rw [Finset.mem_Icc] at hb
        have hsub : v - (v - Fin.ofNat N b) = Fin.ofNat N b := by abel
        refine ⟨?_, ?_⟩
        · intro heq
          have h0 : Fin.ofNat N b = 0 := by
            calc
              Fin.ofNat N b = v - (v - Fin.ofNat N b) := hsub.symm
              _ = v - v := by rw [← heq]
              _ = 0 := sub_self v
          have hval := congrArg Fin.val h0
          simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : b < N)] at hval
          omega
        · rw [hsub]
          refine le_trans (min_le_right _ _) ?_
          simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : b < N), hb.2]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  omega

/-- Exact normalized degree centrality of $RL_{N,2r}$ when $2r < N$ equals $2r / (N - 1)$
(`main.tex:432, 444`). -/
theorem normalizedDegreeCentrality_ringLattice_even {N r : ℕ} (hr : 2 * r < N) (v : Fin N) :
    normalizedDegreeCentrality (ringLattice N (2 * r)) v = (2 * (r : ℝ)) / ((N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_ringLattice_even hr v, Fintype.card_fin]
  push_cast
  rfl

/-- Exact global density of $RL_{N,2r}$ when $2r < N$ (`N ≥ 1`) equals $2r / (N - 1)$
(`main.tex:432`). -/
theorem graphDensity_ringLattice_even {N r : ℕ} (hr : 2 * r < N) :
    graphDensity (ringLattice N (2 * r)) = (2 * (r : ℝ)) / ((N : ℝ) - 1) := by
  have hN : 1 ≤ N := by omega
  rw [(isVertexTransitive_ringLattice N (2 * r)).graphDensity_eq_normalizedDegreeCentrality
    ⟨0, by omega⟩]
  exact normalizedDegreeCentrality_ringLattice_even hr _

/-- Vertex degree in $RL_{N,k}$ is monotone in $k$ (`main.tex:432`). -/
theorem degree_ringLattice_mono {N k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (v : Fin N) :
    (ringLattice N k₁).degree v ≤ (ringLattice N k₂).degree v := by
  rw [← (ringLattice N k₁).card_neighborFinset_eq_degree,
    ← (ringLattice N k₂).card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact ringLattice_mono h hw

/-- Normalized degree centrality in $RL_{N,k}$ (`N ≥ 2`) is monotone in $k$
(`main.tex:432, 444`). -/
theorem normalizedDegreeCentrality_ringLattice_mono {N k₁ k₂ : ℕ} (hN : 2 ≤ N)
    (h : k₁ ≤ k₂) (v : Fin N) :
    normalizedDegreeCentrality (ringLattice N k₁) v ≤
      normalizedDegreeCentrality (ringLattice N k₂) v := by
  rw [normalizedDegreeCentrality_eq, normalizedDegreeCentrality_eq, Fintype.card_fin]
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact div_le_div_of_nonneg_right (by exact_mod_cast degree_ringLattice_mono h v) hpos.le

/-- Global density of $RL_{N,k}$ (`N ≥ 2`) is monotone in $k$ (`main.tex:432`). -/
theorem graphDensity_ringLattice_mono {N k₁ k₂ : ℕ} (hN : 2 ≤ N) (h : k₁ ≤ k₂) :
    graphDensity (ringLattice N k₁) ≤ graphDensity (ringLattice N k₂) := by
  rw [(isVertexTransitive_ringLattice N k₁).graphDensity_eq_normalizedDegreeCentrality
    ⟨0, by omega⟩,
    (isVertexTransitive_ringLattice N k₂).graphDensity_eq_normalizedDegreeCentrality
    ⟨0, by omega⟩]
  exact normalizedDegreeCentrality_ringLattice_mono hN h _

/-- Vertex eccentricity in $RL_{N,k}$ is antitone in $k$ (`main.tex:432, 444`). -/
theorem eccent_ringLattice_anti {N k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (v : Fin N) :
    (ringLattice N k₂).eccent v ≤ (ringLattice N k₁).eccent v := by
  let hom : ringLattice N k₁ →g ringLattice N k₂ := ⟨id, fun hadj ↦ ringLattice_mono h hadj⟩
  rw [SimpleGraph.eccent, SimpleGraph.eccent]
  refine iSup_mono fun w ↦ ?_
  refine le_iInf fun walk ↦ ?_
  have hle := SimpleGraph.edist_le (walk.map hom)
  rwa [SimpleGraph.Walk.length_map] at hle

private lemma cycleDist_le_mul_length_ringLattice {N r : ℕ} {u v : Fin N}
    (w : (ringLattice N (2 * r)).Walk u v) :
    SimpleGraph.cycleDist N u v ≤ r * w.length := by
  induction w with
  | nil => simp [SimpleGraph.cycleDist_self]
  | @cons a b c hadj w ih =>
    have hstep : SimpleGraph.cycleDist N a b ≤ r := by
      have h := hadj.2
      rwa [Nat.mul_div_cancel_left r (by omega : 0 < 2)] at h
    have htri : SimpleGraph.cycleDist N a c ≤
        SimpleGraph.cycleDist N a b + SimpleGraph.cycleDist N b c := by
      have h1 := SimpleGraph.edist_triangle (G := SimpleGraph.cycleGraph N) (u := a) (v := b)
        (w := c)
      rw [SimpleGraph.edist_cycleGraph, SimpleGraph.edist_cycleGraph,
        SimpleGraph.edist_cycleGraph] at h1
      exact_mod_cast h1
    rw [SimpleGraph.Walk.length_cons, Nat.mul_add, mul_one]
    omega

private lemma edist_ringLattice_even_le {N r : ℕ} (hr : 1 ≤ r) (u v : Fin N) :
    (ringLattice N (2 * r)).edist u v ≤ ↑((SimpleGraph.cycleDist N u v + r - 1) / r) := by
  have : NeZero N := ⟨by have := u.isLt; omega⟩
  have hmain : ∀ d : ℕ, ∀ x y : Fin N, SimpleGraph.cycleDist N x y = d →
      (ringLattice N (2 * r)).edist x y ≤ ↑((d + r - 1) / r) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x y hd
      by_cases hd0 : d = 0
      · subst hd0
        have hxy : x = y := by
          rw [SimpleGraph.cycleDist_def, Nat.min_eq_zero_iff] at hd
          rcases hd with h | h
          · exact (sub_eq_zero.mp (Fin.ext (by simpa using h))).symm
          · exact sub_eq_zero.mp (Fin.ext (by simpa using h))
        subst hxy
        simp
      · by_cases hdr : d ≤ r
        · have hadj : (ringLattice N (2 * r)).Adj x y := by
            refine ⟨?_, ?_⟩
            · intro hxy; subst hxy; rw [SimpleGraph.cycleDist_self] at hd; omega
            · rw [Nat.mul_div_cancel_left r (by omega : 0 < 2), hd]; exact hdr
          have h1 : 1 ≤ (d + r - 1) / r := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]; omega
          exact le_trans (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil))
            (by exact_mod_cast h1)
        · have hstep_lt : r < N := by
            have := SimpleGraph.cycleDist_le_half x y
            omega
          have hd_def : min (y - x).val (x - y).val = d := by
            rwa [SimpleGraph.cycleDist_def] at hd
          let z : Fin N :=
            if (y - x).val ≤ (x - y).val then x + Fin.ofNat N r else x - Fin.ofNat N r
          have hxz_adj : (ringLattice N (2 * r)).Adj x z := by
            have hof_val : (Fin.ofNat N r).val = r := by
              simp [Fin.ofNat, Nat.mod_eq_of_lt hstep_lt]
            have hof_ne : Fin.ofNat N r ≠ 0 := fun h ↦ by
              have hv := congrArg Fin.val h
              simp only [hof_val, Fin.val_zero] at hv
              omega
            dsimp only [z]
            split_ifs with hle
            · refine ⟨fun h ↦ hof_ne (by
                have hsub : x + Fin.ofNat N r - x = Fin.ofNat N r := by abel
                calc
                  Fin.ofNat N r = (x + Fin.ofNat N r) - x := hsub.symm
                  _ = x - x := by rw [← h]
                  _ = 0 := sub_self x), ?_⟩
              rw [SimpleGraph.cycleDist_def, Nat.mul_div_cancel_left r (by omega : 0 < 2)]
              have hsub : x + Fin.ofNat N r - x = Fin.ofNat N r := by abel
              rw [hsub]
              exact le_trans (min_le_left _ _) (by rw [hof_val])
            · refine ⟨fun h ↦ hof_ne (by
                have hsub : x - (x - Fin.ofNat N r) = Fin.ofNat N r := by abel
                calc
                  Fin.ofNat N r = x - (x - Fin.ofNat N r) := hsub.symm
                  _ = x - x := by rw [← h]
                  _ = 0 := sub_self x), ?_⟩
              rw [SimpleGraph.cycleDist_def, Nat.mul_div_cancel_left r (by omega : 0 < 2)]
              have hsub : x - (x - Fin.ofNat N r) = Fin.ofNat N r := by abel
              rw [hsub]
              exact le_trans (min_le_right _ _) (by rw [hof_val])
          have hfin_sub : ∀ a b : Fin N, b.val ≤ a.val → (a - b).val = a.val - b.val := by
            intro a b hba
            have hlt : a.val - b.val < N := by omega
            have hsplit : N - b.val + a.val = (a.val - b.val) + N := by omega
            rw [Fin.val_sub, hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have hzy_le : SimpleGraph.cycleDist N z y ≤ d - r := by
            have hof_val : (Fin.ofNat N r).val = r := by
              simp [Fin.ofNat, Nat.mod_eq_of_lt hstep_lt]
            dsimp only [z]
            split_ifs with hle
            · have hyx : (y - x).val = d := by
                rw [min_eq_left hle] at hd_def; exact hd_def
              have hsub : y - (x + Fin.ofNat N r) = (y - x) - Fin.ofNat N r := by abel
              rw [SimpleGraph.cycleDist_def, hsub]
              refine le_trans (min_le_left _ _) ?_
              rw [hfin_sub _ _ (by omega : (Fin.ofNat N r).val ≤ (y - x).val), hyx, hof_val]
            · have hxy : (x - y).val = d := by
                rw [min_eq_right (le_of_not_ge hle)] at hd_def; exact hd_def
              have hsub : (x - Fin.ofNat N r) - y = (x - y) - Fin.ofNat N r := by abel
              rw [SimpleGraph.cycleDist_def, hsub]
              refine le_trans (min_le_right _ _) ?_
              rw [hfin_sub _ _ (by omega : (Fin.ofNat N r).val ≤ (x - y).val), hxy, hof_val]
          have hzy_lt : SimpleGraph.cycleDist N z y < d := by omega
          have hrec := ih (SimpleGraph.cycleDist N z y) hzy_lt z y rfl
          have hdiv_le : 1 + (SimpleGraph.cycleDist N z y + r - 1) / r ≤ (d + r - 1) / r := by
            have h1 : (SimpleGraph.cycleDist N z y + r - 1) / r ≤ (d - r + r - 1) / r :=
              Nat.div_le_div_right (by omega)
            have h2 : d - r + r - 1 = d - 1 := by omega
            rw [h2] at h1
            have h3 : (d + r - 1) / r = (d - 1) / r + 1 := by
              have : d + r - 1 = (d - 1) + 1 * r := by omega
              rw [this, Nat.add_mul_div_right _ _ (by omega : 0 < r)]
            omega
          calc
            (ringLattice N (2 * r)).edist x y
                ≤ (ringLattice N (2 * r)).edist x z + (ringLattice N (2 * r)).edist z y :=
                  SimpleGraph.edist_triangle
            _ ≤ 1 + ↑((SimpleGraph.cycleDist N z y + r - 1) / r) :=
              add_le_add (SimpleGraph.edist_le (SimpleGraph.Walk.cons hxz_adj .nil)) hrec
            _ ≤ ↑((d + r - 1) / r) := by exact_mod_cast hdiv_le
  exact hmain (SimpleGraph.cycleDist N u v) u v rfl

/-- Exact eccentricity of every vertex in the ring-lattice $RL_{N,2r}$ (`r ≥ 1`) equals
$\lceil \lfloor N / 2 \rfloor / r \rceil = (\lfloor N / 2 \rfloor + r - 1) / r$
(`main.tex:432, 444`). -/
theorem eccent_ringLattice_even {N r : ℕ} (hr : 1 ≤ r) (v : Fin N) :
    (ringLattice N (2 * r)).eccent v = ↑((N / 2 + r - 1) / r) := by
  have : NeZero N := ⟨by have := v.isLt; omega⟩
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro w
    have hle := edist_ringLattice_even_le hr v w
    have hcd := SimpleGraph.cycleDist_le_half v w
    have hdiv : (SimpleGraph.cycleDist N v w + r - 1) / r ≤ (N / 2 + r - 1) / r :=
      Nat.div_le_div_right (by omega)
    exact le_trans hle (by exact_mod_cast hdiv)
  · let w : Fin N := SimpleGraph.cycleAntipodeIso N v
    refine le_iSup_of_le w ?_
    refine le_iInf fun walk ↦ ?_
    have hdist := cycleDist_le_mul_length_ringLattice walk
    have hanti : SimpleGraph.cycleDist N v w = N / 2 := by
      have h := SimpleGraph.dist_cycleGraph_cycleAntipodeIso v
      rwa [SimpleGraph.dist_cycleGraph] at h
    rw [hanti] at hdist
    have hceil : (N / 2 + r - 1) / r ≤ walk.length := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)]
      omega
    exact_mod_cast hceil

end RingLattice

section LiteralRateAndIntendedDomainWitness

/-- **Well-definedness of Literal SQWS Normalization (`main.tex:126, 161`)**: On every nontrivial
connected finite graph $G$, the unnormalized absorbing Laplacian $D - \hat{A}$ is nonzero, so
`sqwsLiteralRate G m = ‖D - \hat{A}‖₂⁻¹` is strictly positive (and in particular nonzero). -/
theorem sqwsLiteralRate_pos_of_connected {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (m : V) :
    0 < sqwsLiteralRate G m := by
  rw [sqwsLiteralRate_eq]
  apply inv_pos.mpr
  rw [literalAbsorbingLaplacianNorm_eq]
  apply norm_pos_iff.mpr
  obtain ⟨v, hv⟩ := exists_ne m
  obtain ⟨w⟩ := hG m v
  cases w with
  | nil => exact (hv rfl).elim
  | @cons _ u _ hadj _ =>
    have hum : u ≠ m := hadj.ne.symm
    have hdeg_pos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨m, (G.mem_neighborFinset u m).mpr hadj.symm⟩
    intro hzero
    let e : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single u (1 : ℝ))
    have heval := congrArg (fun f : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V ↦ (f e) u) hzero
    simp only [zero_apply, PiLp.zero_apply] at heval
    have hvec : ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)
        (literalAbsorbingLaplacianUnnorm G m)) e) u =
        literalAbsorbingLaplacianUnnorm G m u u := by
      change (literalAbsorbingLaplacianUnnorm G m *ᵥ (Pi.single u (1 : ℝ))) u = _
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hvec, literalAbsorbingLaplacianUnnorm_eq, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, literalAbsorbingAdj_apply, SimpleGraph.adjMatrix_apply] at heval
    simp only [↓reduceIte, hum, G.loopless.irrefl, sub_zero] at heval
    have hdeg_ne : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
    exact hdeg_ne heval

/-- **Non-Degenerate Intended-Domain Joint-Hypothesis Witness**: Concrete instantiation on the
4-cycle $C_4$ with literal normalization rate `sqwsLiteralRate (cycleGraph 4) 0`, hybrid
interpolation $\omega = 1/10 \in (0, 1)$, oracle strength $\gamma = 1$, and sink rate $\Gamma = 1$,
jointly exercising the paper's graph-metric, vertex-transitivity, density-matrix, transfer
efficiency, asymptotic sink convergence, Von Neumann entropy, maximum-entropy time, and
$\ell_1$-norm coherence theorems. -/
theorem sqws_cycle4_intended_domain_witness :
    let G := SimpleGraph.cycleGraph 4
    let m : Fin 4 := 0
    let rate : ℝ := sqwsLiteralRate G m
    let ω : ℝ := 1 / 10
    let γ : ℝ := 1
    let Γ : ℝ := 1
    G.Connected ∧
    IsVertexTransitive G ∧
    0 < rate ∧
    graphDensity G = 2 / 3 ∧
    normalizedDegreeCentrality G m = 2 / 3 ∧
    G.eccent m = 2 ∧
    (∀ t : ℝ, 0 ≤ t → Cslib.Quantum.IsDensityMatrix (sqwsState G m rate ω γ Γ t)) ∧
    (∀ t : ℝ, 0 ≤ t → sinkPop (sqwsState G m rate ω γ Γ t) ∈ Set.Icc 0 1) ∧
    (∀ t : ℝ, 0 < t → 0 ≤ transferEfficiency G m rate ω γ Γ t ∧
      transferEfficiency G m rate ω γ Γ t < 1) ∧
    (∀ m' : Fin 4, ∀ t : ℝ,
      transferEfficiency G m' (sqwsLiteralRate G m') ω γ Γ t =
        transferEfficiency G m rate ω γ Γ t) ∧
    Tendsto (fun t ↦ sqwsState G m rate ω γ Γ t) atTop (𝓝 (sinkProjector (Fin 4))) ∧
    Tendsto (fun t ↦ transferEfficiency G m rate ω γ Γ t) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ (sqwsState G m rate ω γ Γ t).vonNeumannEntropy) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ l1Coherence (sqwsState G m rate ω γ Γ t)) atTop (𝓝 0) ∧
    l1Coherence (sqwsInitialState (Fin 4)) = 3 ∧
    (∃ tS : ℝ, 0 ≤ tS ∧ ∀ t : ℝ, 0 ≤ t →
      (sqwsState G m rate ω γ Γ t).vonNeumannEntropy ≤
        (sqwsState G m rate ω γ Γ tS).vonNeumannEntropy) := by
  dsimp only
  have hconn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.connected_cycleGraph (by omega)
  have hvt : IsVertexTransitive (SimpleGraph.cycleGraph 4) := isVertexTransitive_cycleGraph 4
  have hrate : 0 < sqwsLiteralRate (SimpleGraph.cycleGraph 4) (0 : Fin 4) :=
    sqwsLiteralRate_pos_of_connected hconn 0
  have hω : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hΓ : (0 : ℝ) < 1 := by norm_num
  refine ⟨hconn, hvt, hrate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [graphDensity_cycleGraph (by omega : 3 ≤ 4)]; norm_num
  · rw [normalizedDegreeCentrality_cycleGraph (by omega : 3 ≤ 4)]; norm_num
  · rw [eccent_cycleGraph_eq]; norm_num
  · intro t ht
    exact isDensityMatrix_sqwsState _ _ _ hω 1 hΓ.le ht
  · intro t ht
    exact sinkPop_sqwsState_mem_Icc _ _ _ hω 1 hΓ.le ht
  · intro t ht
    exact ⟨transferEfficiency_nonneg _ _ _ hω 1 hΓ.le ht.le,
      transferEfficiency_lt_one _ _ _ hω 1 hΓ.le ht⟩
  · intro m' t
    exact hvt.transferEfficiency_literalRate_eq m' 0 (1 / 10) 1 1 t
  · exact tendsto_sqwsState_sinkProjector hconn 0 hrate.ne' hω 1 hΓ
  · exact tendsto_transferEfficiency_one hconn 0 hrate.ne' hω 1 hΓ
  · exact tendsto_vonNeumannEntropy_sqwsState_zero hconn 0 hrate.ne' hω 1 hΓ
  · exact tendsto_l1Coherence_sqwsState_zero hconn 0 hrate.ne' hω 1 hΓ
  · rw [l1Coherence_sqwsInitialState, Fintype.card_fin]; norm_num
  · exact exists_max_vonNeumannEntropy_sqwsState hconn 0 hrate.ne' hω 1 hΓ

end LiteralRateAndIntendedDomainWitness

end

end Papers.arxiv_2503_01762
