module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Xueliang Li, "On the local
   metric dimension of $K_5$-free graphs", arXiv:2507.13752, https://arxiv.org/abs/2507.13752.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13752.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sequential Greedy Subgraph Decomposition and Structural Properties `(I)–(VII)`

This module formalizes the sequential greedy decomposition into maximum vertex-disjoint copies of
`H_1, ..., H_6` and the seven structural properties `(I)–(VII)` from Section 2 of
`DA18483R1.tex` (arXiv:2507.13752):

1. **Sequential greedy decomposition (`DA18483R1.tex:200-213`)**: `activeVerts` tracks the
   residual vertex sets `V(G_1), ..., V(G_6), V_7`; `GreedyDecomp G` packages six maximal
   vertex-disjoint packings; `exists_greedyDecomp` constructs one for every finite graph `G`;
   and partition, cardinality, and `V_7`-independence (`adj_v7_false`) lemmas are established.
2. **Properties `(I)–(VII)` and `K_4`-distinguishers (`DA18483R1.tex:217-224`)**: under
   `G.CliqueFree 5`, we prove `propI` through `propVII`, including the `K_4`-in-`V(G_2)` helper
   `not_adj_three_of_cliqueFour_in_active1`, `P_3` distinguisher `propV`, and `K_4`-vertex
   distinguishers for `H_1, H_2, H_3`.

## Main declarations

* `Papers.arxiv_2507_13752.activeVerts`, `Papers.arxiv_2507_13752.activeVerts_zero`,
  `Papers.arxiv_2507_13752.activeVerts_succ`, `Papers.arxiv_2507_13752.activeVerts_subset`,
  `Papers.arxiv_2507_13752.activeVerts_antitone`.
* `Papers.arxiv_2507_13752.GreedyDecomp`,
  `Papers.arxiv_2507_13752.exists_greedyDecomp`,
  `Papers.arxiv_2507_13752.GreedyDecomp.univ_eq_union`,
  `Papers.arxiv_2507_13752.GreedyDecomp.mem_partition_unique`,
  `Papers.arxiv_2507_13752.GreedyDecomp.card_eq_sum_add_v7`,
  `Papers.arxiv_2507_13752.GreedyDecomp.adj_v7_false`.
* `Papers.arxiv_2507_13752.GreedyDecomp.propI`,
  `Papers.arxiv_2507_13752.GreedyDecomp.not_adj_three_of_cliqueFour_in_active1`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propII`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propIII`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propIV`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propV_not_adj`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propV`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propVI`,
  `Papers.arxiv_2507_13752.GreedyDecomp.propVII`.
* `Papers.arxiv_2507_13752.exists_not_adj_of_cliqueFour`,
  `Papers.arxiv_2507_13752.exists_not_adj_H1_castSucc`,
  `Papers.arxiv_2507_13752.exists_not_adj_H1_four`,
  `Papers.arxiv_2507_13752.exists_not_adj_H2_castSucc`,
  `Papers.arxiv_2507_13752.exists_not_adj_H3_castSucc`.

## Source correspondence

* `DA18483R1.tex:199-213`: sequential greedy decomposition `G_1, ..., G_6`, `H_1(G), ..., H_7(G)`,
  and `V_1, ..., V_7`.
* `DA18483R1.tex:215-224`: properties `(I)–(VII)` under `ω(G) ≤ 4` (`CliqueFree 5`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13752

open SimpleGraph

/-! ### 1. Sequential greedy decomposition -/

section GreedyDecomposition

private def activeVertsAux {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) : (n : ℕ) → n < 7 → Finset V
  | 0, _ => Finset.univ
  | k + 1, hk => activeVertsAux packs k (by omega) \ unionVerts (packs ⟨k, by omega⟩)

/-- Residual active vertex finset `V(G_{m+1})` (and `V_7` for `m = 6`) obtained by removing
`unionVerts (packs 0), ..., unionVerts (packs (m - 1))` from `Finset.univ`. -/
def activeVerts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) (m : Fin 7) : Finset V :=
  activeVertsAux packs m.val m.isLt

/-- Base case: `activeVerts packs 0 = Finset.univ`. -/
@[simp] theorem activeVerts_zero {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) : activeVerts packs 0 = Finset.univ := by
  dsimp [activeVerts, activeVertsAux]

/-- Recurrence step: `activeVerts packs k.succ` removes `unionVerts (packs k)` from
`activeVerts packs k.castSucc`. -/
@[simp] theorem activeVerts_succ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) (k : Fin 6) :
    activeVerts packs k.succ = activeVerts packs k.castSucc \ unionVerts (packs k) := by
  dsimp [activeVerts, activeVertsAux]

private lemma activeVertsAux_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) {m n : ℕ} (hm : m < 7) (hn : n < 7)
    (hmn : m ≤ n) : activeVertsAux packs n hn ⊆ activeVertsAux packs m hm := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Finset.Subset.rfl
    · exact Finset.sdiff_subset.trans (ih hm (by omega) (by omega))

/-- Monotonicity of active vertex sets: `m ≤ n → activeVerts packs n ⊆ activeVerts packs m`. -/
theorem activeVerts_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {packs : ∀ k : Fin 6, List (graphH k ↪g G)} {m n : Fin 7} (hmn : m ≤ n) :
    activeVerts packs n ⊆ activeVerts packs m :=
  activeVertsAux_subset packs m.isLt n.isLt hmn

/-- `activeVerts packs` is antitone with respect to `Fin 7` order. -/
theorem activeVerts_antitone {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) : Antitone (activeVerts packs) :=
  fun _ _ h ↦ activeVerts_subset h

/-- One-step inclusion `activeVerts packs k.succ ⊆ activeVerts packs k.castSucc`. -/
theorem activeVerts_step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (packs : ∀ k : Fin 6, List (graphH k ↪g G)) (k : Fin 6) :
    activeVerts packs k.succ ⊆ activeVerts packs k.castSucc := by
  rw [activeVerts_succ]
  exact Finset.sdiff_subset

/-- Sequential greedy decomposition of a finite graph `G` into maximum vertex-disjoint induced
packings of `H_1, ..., H_6` inside the successive residual graphs `G_1, ..., G_6`. -/
structure GreedyDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Vertex-disjoint packings `H_1(G), ..., H_6(G)`. -/
  packs : ∀ k : Fin 6, List (graphH k ↪g G)
  /-- Maximality of each packing `packs k` inside `activeVerts packs k.castSucc`. -/
  isMax : ∀ k : Fin 6, IsMaxPacking G (activeVerts packs k.castSucc) k (packs k)

/-- Every finite graph admits a sequential greedy decomposition `GreedyDecomp G`. -/
theorem exists_greedyDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Nonempty (GreedyDecomp G) := by
  obtain ⟨p0, hp0⟩ := exists_isMaxPacking G Finset.univ 0
  obtain ⟨p1, hp1⟩ := exists_isMaxPacking G (Finset.univ \ unionVerts p0) 1
  obtain ⟨p2, hp2⟩ := exists_isMaxPacking G ((Finset.univ \ unionVerts p0) \ unionVerts p1) 2
  obtain ⟨p3, hp3⟩ := exists_isMaxPacking G
    (((Finset.univ \ unionVerts p0) \ unionVerts p1) \ unionVerts p2) 3
  obtain ⟨p4, hp4⟩ := exists_isMaxPacking G
    ((((Finset.univ \ unionVerts p0) \ unionVerts p1) \ unionVerts p2) \ unionVerts p3) 4
  obtain ⟨p5, hp5⟩ := exists_isMaxPacking G
    (((((Finset.univ \ unionVerts p0) \ unionVerts p1) \ unionVerts p2) \ unionVerts p3) \
      unionVerts p4) 5
  let packs : ∀ k : Fin 6, List (graphH k ↪g G)
    | ⟨0, _⟩ => p0
    | ⟨1, _⟩ => p1
    | ⟨2, _⟩ => p2
    | ⟨3, _⟩ => p3
    | ⟨4, _⟩ => p4
    | ⟨5, _⟩ => p5
  refine ⟨⟨packs, fun k ↦ ?_⟩⟩
  fin_cases k
  · dsimp [activeVerts, activeVertsAux, packs]; exact hp0
  · dsimp [activeVerts, activeVertsAux, packs]; exact hp1
  · dsimp [activeVerts, activeVertsAux, packs]; exact hp2
  · dsimp [activeVerts, activeVertsAux, packs]; exact hp3
  · dsimp [activeVerts, activeVertsAux, packs]; exact hp4
  · dsimp [activeVerts, activeVertsAux, packs]; exact hp5

/-- Each `d.packs k` is a valid packing inside `activeVerts d.packs k.castSucc`. -/
theorem GreedyDecomp.validPacking {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (k : Fin 6) :
    ValidPacking G (activeVerts d.packs k.castSucc) k (d.packs k) :=
  ((isMaxPacking_def _ _ _ _).mp (d.isMax k)).1

/-- The vertex set `unionVerts (d.packs k)` is contained in `activeVerts d.packs k.castSucc`. -/
theorem GreedyDecomp.unionVerts_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (k : Fin 6) :
    unionVerts (d.packs k) ⊆ activeVerts d.packs k.castSucc :=
  (d.validPacking k).unionVerts_subset

/-- Every copy `f ∈ d.packs k` has `embVerts f ⊆ activeVerts d.packs k.castSucc`. -/
theorem GreedyDecomp.embVerts_subset_active {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) {k : Fin 6} {f : graphH k ↪g G}
    (hf : f ∈ d.packs k) : embVerts f ⊆ activeVerts d.packs k.castSucc :=
  (embVerts_subset_unionVerts hf).trans (d.unionVerts_subset k)

private lemma GreedyDecomp.disjoint_unionVerts_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) {i j : Fin 6} (hij : i < j) :
    Disjoint (unionVerts (d.packs i)) (unionVerts (d.packs j)) := by
  have hsub : unionVerts (d.packs j) ⊆ activeVerts d.packs i.succ :=
    (d.unionVerts_subset j).trans (activeVerts_subset (Fin.succ_le_castSucc_iff.mpr hij))
  rw [activeVerts_succ] at hsub
  exact Finset.disjoint_left.mpr fun v hvi hvj ↦ (Finset.mem_sdiff.mp (hsub hvj)).2 hvi

/-- Distinct decomposition levels `i ≠ j` have disjoint vertex sets `unionVerts`. -/
theorem GreedyDecomp.disjoint_unionVerts_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (unionVerts (d.packs i)) (unionVerts (d.packs j)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact d.disjoint_unionVerts_of_lt hlt
  · exact (d.disjoint_unionVerts_of_lt hgt).symm

/-- Every packing `unionVerts (d.packs k)` is disjoint from the isolated remainder `V_7`. -/
theorem GreedyDecomp.disjoint_unionVerts_v7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) (k : Fin 6) :
    Disjoint (unionVerts (d.packs k)) (activeVerts d.packs 6) := by
  have hle : k.succ ≤ (6 : Fin 7) := Fin.le_last k.succ
  have hsub : activeVerts d.packs 6 ⊆ activeVerts d.packs k.succ := activeVerts_subset hle
  rw [activeVerts_succ] at hsub
  exact Finset.disjoint_left.mpr fun v hvk hv6 ↦ (Finset.mem_sdiff.mp (hsub hv6)).2 hvk

/-- One-step decomposition of `activeVerts d.packs k.castSucc` as a union with `k.succ`. -/
theorem GreedyDecomp.activeVerts_castSucc_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) (k : Fin 6) :
    activeVerts d.packs k.castSucc = unionVerts (d.packs k) ∪ activeVerts d.packs k.succ := by
  rw [activeVerts_succ, Finset.union_sdiff_of_subset (d.unionVerts_subset k)]

/-- Partition of `Finset.univ` into `V_1 ∪ ... ∪ V_6 ∪ V_7`. -/
theorem GreedyDecomp.univ_eq_union {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) :
    (Finset.univ : Finset V) =
      (Finset.univ.biUnion fun k : Fin 6 ↦ unionVerts (d.packs k)) ∪ activeVerts d.packs 6 := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
  by_cases hv6 : v ∈ activeVerts d.packs 6
  · exact Or.inr hv6
  · left
    have hstep : ∀ k : Fin 6, v ∈ activeVerts d.packs k.castSucc →
        v ∉ activeVerts d.packs k.succ → v ∈ unionVerts (d.packs k) := by
      intro k hk hns
      rw [activeVerts_succ, Finset.mem_sdiff] at hns
      by_contra hn
      exact hns ⟨hk, hn⟩
    have hv0 : v ∈ activeVerts d.packs 0 := by simp
    by_cases hv1 : v ∈ activeVerts d.packs 1
    · by_cases hv2 : v ∈ activeVerts d.packs 2
      · by_cases hv3 : v ∈ activeVerts d.packs 3
        · by_cases hv4 : v ∈ activeVerts d.packs 4
          · by_cases hv5 : v ∈ activeVerts d.packs 5
            · exact ⟨5, hstep 5 hv5 hv6⟩
            · exact ⟨4, hstep 4 hv4 hv5⟩
          · exact ⟨3, hstep 3 hv3 hv4⟩
        · exact ⟨2, hstep 2 hv2 hv3⟩
      · exact ⟨1, hstep 1 hv1 hv2⟩
    · exact ⟨0, hstep 0 hv0 hv1⟩

/-- Every vertex `v : V` belongs either to a unique `unionVerts (d.packs k)` (`k : Fin 6`) and
not `V_7`, or to `V_7` and none of the `unionVerts (d.packs k)`. -/
theorem GreedyDecomp.mem_partition_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) (v : V) :
    ((∃! k : Fin 6, v ∈ unionVerts (d.packs k)) ∧ v ∉ activeVerts d.packs 6) ∨
      ((∀ k : Fin 6, v ∉ unionVerts (d.packs k)) ∧ v ∈ activeVerts d.packs 6) := by
  by_cases hv6 : v ∈ activeVerts d.packs 6
  · right
    refine ⟨fun k hvk ↦ Finset.disjoint_left.mp (d.disjoint_unionVerts_v7 k) hvk hv6, hv6⟩
  · left
    have hmem : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
    rw [d.univ_eq_union, Finset.mem_union] at hmem
    rcases hmem with hbi | hv6'
    · rw [Finset.mem_biUnion] at hbi
      obtain ⟨k, -, hvk⟩ := hbi
      refine ⟨⟨k, hvk, fun j hvj ↦ ?_⟩, hv6⟩
      by_contra hne
      exact Finset.disjoint_left.mp (d.disjoint_unionVerts_of_ne hne) hvj hvk
    · exact (hv6 hv6').elim

/-- Cardinality decomposition `|V(G)| = ∑_{k=0}^5 |V_{k+1}| + |V_7|`. -/
theorem GreedyDecomp.card_eq_sum_add_v7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) :
    Fintype.card V =
      (∑ k : Fin 6, (unionVerts (d.packs k)).card) + (activeVerts d.packs 6).card := by
  have hdisj7 : Disjoint (Finset.univ.biUnion fun k : Fin 6 ↦ unionVerts (d.packs k))
      (activeVerts d.packs 6) := by
    rw [Finset.disjoint_left]
    intro v hbi hv6
    rw [Finset.mem_biUnion] at hbi
    obtain ⟨k, -, hvk⟩ := hbi
    exact Finset.disjoint_left.mp (d.disjoint_unionVerts_v7 k) hvk hv6
  rw [← Finset.card_univ, d.univ_eq_union, Finset.card_union_of_disjoint hdisj7,
    Finset.card_biUnion (fun i _ j _ hij ↦ d.disjoint_unionVerts_of_ne hij)]

/-- Weighted cardinality decomposition over `H_{k+1}` counts and `|V_7|`. -/
theorem GreedyDecomp.card_eq_sum_lengths_add_v7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) :
    Fintype.card V =
      (∑ k : Fin 6, (d.packs k).length * modelOrder k) + (activeVerts d.packs 6).card := by
  rw [d.card_eq_sum_add_v7]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (d.validPacking k).card_unionVerts

/-- Maximality of `H_6(G)` implies `V_7 = activeVerts d.packs 6` is an independent set. -/
theorem GreedyDecomp.adj_v7_false {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {u v : V} (hu : u ∈ activeVerts d.packs 6)
    (hv : v ∈ activeVerts d.packs 6) : ¬ G.Adj u v := by
  intro huv
  let emb := mkEmbeddingH6 u v huv
  let g : graphH 5 ↪g G :=
    { toFun := emb
      inj' := emb.injective
      map_rel_iff' := by
        rw [graphH_five]
        exact emb.map_rel_iff' }
  refine (d.isMax 5).not_exists_embedding ⟨g, ?_⟩
  rw [← activeVerts_succ, show ((5 : Fin 6).succ : Fin 7) = 6 from rfl, embVerts_subset_iff]
  intro i
  let i' : Fin 2 := i
  change emb i' ∈ activeVerts d.packs 6
  dsimp only [emb]
  rw [mkEmbeddingH6_apply]
  split_ifs <;> assumption

end GreedyDecomposition

/-! ### 2. Properties `(I)–(VII)` and `K_4`-vertex distinguishers -/

section Properties

private lemma isNClique_insert_of_cliqueFour {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : Fin 4 → V} (hinj : Function.Injective u)
    (hclq : ∀ a b : Fin 4, a ≠ b → G.Adj (u a) (u b))
    {v : V} (hv : v ∉ Set.range u) (hadj : ∀ a : Fin 4, G.Adj (u a) v) :
    G.IsNClique 5 (insert v (Finset.univ.image u)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx hy
    rcases hx with rfl | ⟨a, rfl⟩ <;> rcases hy with rfl | ⟨b, rfl⟩
    · exact (hxy rfl).elim
    · exact (hadj b).symm
    · exact hadj a
    · exact hclq a b (fun hab ↦ hxy (congrArg u hab))
  · have hv_mem : v ∉ Finset.univ.image u := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact hv
    rw [Finset.card_insert_of_notMem hv_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]

private lemma graphH1_castSucc_adj {a b : Fin 4} (hab : a ≠ b) :
    graphH1.Adj a.castSucc b.castSucc := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma graphH2_castSucc_adj {a b : Fin 4} (hab : a ≠ b) :
    graphH2.Adj a.castSucc b.castSucc := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma graphH3_castSucc_adj {a b : Fin 4} (hab : a ≠ b) :
    graphH3.Adj a.castSucc b.castSucc := by
  fin_cases a <;> fin_cases b <;> simp_all

private def h1AltIdx : Fin 4 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4

private lemma injective_h1AltIdx : Function.Injective h1AltIdx := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [h1AltIdx]

private lemma graphH1_alt_adj {a b : Fin 4} (hab : a ≠ b) :
    graphH1.Adj (h1AltIdx a) (h1AltIdx b) := by
  fin_cases a <;> fin_cases b <;> simp_all [h1AltIdx]

/-- General `K_4`-vertex distinguisher under `G.CliqueFree 5`: if `u : Fin 4 → V` spans a `K_4`,
`v ∉ Set.range u`, and `G.Adj (u l) v`, then some `m ≠ l` is non-adjacent to `v`. -/
theorem exists_not_adj_of_cliqueFour {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 5)
    {u : Fin 4 → V} (hinj : Function.Injective u)
    (hclq : ∀ a b : Fin 4, a ≠ b → G.Adj (u a) (u b))
    {v : V} (hv : v ∉ Set.range u) (l : Fin 4) (hadj : G.Adj (u l) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (u m) v := by
  classical
  by_contra hno
  push Not at hno
  have hall : ∀ a : Fin 4, G.Adj (u a) v := fun a ↦ if ha : a = l then ha ▸ hadj else hno a ha
  exact hcf _ (isNClique_insert_of_cliqueFour hinj hclq hv hall)

/-- `K_4`-distinguisher for `{f 0, f 1, f 2, f 3}` in `H_1`. -/
theorem exists_not_adj_H1_castSucc {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 5)
    (f : graphH 0 ↪g G) (l : Fin 4) {v : V} (hv : v ∉ Set.range f)
    (hadj : G.Adj (f l.castSucc) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (f m.castSucc) v :=
  exists_not_adj_of_cliqueFour hcf
    (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
    (fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_zero]; exact graphH1_castSucc_adj hab))
    (fun ⟨a, ha⟩ ↦ hv ⟨a.castSucc, ha⟩) l hadj

/-- `K_4`-distinguisher for `{f 0, f 1, f 2, f 4}` in `H_1` when `v` is adjacent to `f 4`. -/
theorem exists_not_adj_H1_four {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 5)
    (f : graphH 0 ↪g G) {v : V} (hv : v ∉ Set.range f) (hadj : G.Adj (f (4 : Fin 5)) v) :
    ∃ m : Fin 3, ¬ G.Adj (f m.castSucc.castSucc) v := by
  obtain ⟨m, hm, hnot⟩ := exists_not_adj_of_cliqueFour hcf
    (fun a b hab ↦ injective_h1AltIdx (f.injective hab))
    (fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_zero]; exact graphH1_alt_adj hab))
    (fun ⟨a, ha⟩ ↦ hv ⟨h1AltIdx a, ha⟩) 3 hadj
  have hm3 : m.val < 3 := by omega
  refine ⟨⟨m.val, hm3⟩, ?_⟩
  have heq : (⟨m.val, hm3⟩ : Fin 3).castSucc.castSucc = h1AltIdx m := by
    fin_cases m <;> first | exact (hm rfl).elim | rfl
  rwa [heq]

/-- `K_4`-distinguisher for `{f 0, f 1, f 2, f 3}` in `H_2`. -/
theorem exists_not_adj_H2_castSucc {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 5)
    (f : graphH 1 ↪g G) (l : Fin 4) {v : V} (hv : v ∉ Set.range f)
    (hadj : G.Adj (f l.castSucc) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (f m.castSucc) v :=
  exists_not_adj_of_cliqueFour hcf
    (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
    (fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_one]; exact graphH2_castSucc_adj hab))
    (fun ⟨a, ha⟩ ↦ hv ⟨a.castSucc, ha⟩) l hadj

/-- `K_4`-distinguisher for `{f 0, f 1, f 2, f 3}` in `H_3`. -/
theorem exists_not_adj_H3_castSucc {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 5)
    (f : graphH 2 ↪g G) (l : Fin 4) {v : V} (hv : v ∉ Set.range f)
    (hadj : G.Adj (f l.castSucc) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (f m.castSucc) v :=
  exists_not_adj_of_cliqueFour hcf
    (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
    (fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_two]; exact graphH3_castSucc_adj hab))
    (fun ⟨a, ha⟩ ↦ hv ⟨a.castSucc, ha⟩) l hadj

/-- `embVerts` version of `exists_not_adj_H1_castSucc`. -/
theorem exists_not_adj_H1_castSucc_of_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 5) (f : graphH 0 ↪g G) (l : Fin 4) {v : V} (hv : v ∉ embVerts f)
    (hadj : G.Adj (f l.castSucc) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (f m.castSucc) v :=
  exists_not_adj_H1_castSucc hcf f l (by rintro ⟨a, rfl⟩; exact hv (apply_mem_embVerts f a)) hadj

/-- `embVerts` version of `exists_not_adj_H1_four`. -/
theorem exists_not_adj_H1_four_of_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 5) (f : graphH 0 ↪g G) {v : V} (hv : v ∉ embVerts f)
    (hadj : G.Adj (f (4 : Fin 5)) v) :
    ∃ m : Fin 3, ¬ G.Adj (f m.castSucc.castSucc) v :=
  exists_not_adj_H1_four hcf f (by rintro ⟨a, rfl⟩; exact hv (apply_mem_embVerts f a)) hadj

/-- `embVerts` version of `exists_not_adj_H2_castSucc`. -/
theorem exists_not_adj_H2_castSucc_of_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 5) (f : graphH 1 ↪g G) (l : Fin 4) {v : V} (hv : v ∉ embVerts f)
    (hadj : G.Adj (f l.castSucc) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (f m.castSucc) v :=
  exists_not_adj_H2_castSucc hcf f l (by rintro ⟨a, rfl⟩; exact hv (apply_mem_embVerts f a)) hadj

/-- `embVerts` version of `exists_not_adj_H3_castSucc`. -/
theorem exists_not_adj_H3_castSucc_of_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 5) (f : graphH 2 ↪g G) (l : Fin 4) {v : V} (hv : v ∉ embVerts f)
    (hadj : G.Adj (f l.castSucc) v) :
    ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (f m.castSucc) v :=
  exists_not_adj_H3_castSucc hcf f l (by rintro ⟨a, rfl⟩; exact hv (apply_mem_embVerts f a)) hadj

/-- Property `(I)` (`DA18483R1.tex:217`): for `f ∈ d.packs 0`, `j ∈ {3, 4}`, and
`v ∉ embVerts f`, `{f 0, f 1, f 2, f j, v}` is not a `5`-clique of `G`. -/
theorem GreedyDecomp.propI {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) :
    ∀ f ∈ d.packs 0, ∀ j ∈ ({3, 4} : Finset (Fin 5)), ∀ v ∉ embVerts f,
      ¬ G.IsNClique 5 {f (0 : Fin 5), f (1 : Fin 5), f (2 : Fin 5), f j, v} :=
  fun _ _ _ _ _ _ ↦ hcf _

/-- Core helper for `(II)`, `(III)`, and `(IV)`: inside `activeVerts d.packs 1 = V(G_2)`, no
vertex `v` outside a `K_4` `u : Fin 4 → V` can be adjacent to three vertices of `u` (else `K_5`
contradicts `hcf`, or `H_1` contradicts maximality of `d.packs 0`). -/
theorem GreedyDecomp.not_adj_three_of_cliqueFour_in_active1 {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (d : GreedyDecomp G) (hcf : G.CliqueFree 5)
    {u : Fin 4 → V} (hinj : Function.Injective u)
    (hclq : ∀ a b : Fin 4, a ≠ b → G.Adj (u a) (u b))
    (hu : ∀ a : Fin 4, u a ∈ activeVerts d.packs 1)
    {v : V} (hv : v ∈ activeVerts d.packs 1) (hv_not : v ∉ Set.range u)
    (m : Fin 4) (hadj3 : ∀ a : Fin 4, a ≠ m → G.Adj (u a) v) : False := by
  by_cases hm : G.Adj (u m) v
  · exact hcf _ (isNClique_insert_of_cliqueFour hinj hclq hv_not
      (fun a ↦ if ha : a = m then ha ▸ hm else hadj3 a ha))
  · let σ := Equiv.swap m (3 : Fin 4)
    let w : Fin 5 → V := fun i ↦ if h : i.val < 4 then u (σ ⟨i.val, h⟩) else v
    have hw_inj : Function.Injective w := by
      intro i j hij
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · simp only [w, hi, hj, ↓reduceDIte] at hij
        exact Fin.ext (Fin.mk.inj (σ.injective (hinj hij)))
      · simp only [w, hi, hj, ↓reduceDIte] at hij
        exact (hv_not ⟨σ ⟨i.val, hi⟩, hij⟩).elim
      · simp only [w, hi, hj, ↓reduceDIte] at hij
        exact (hv_not ⟨σ ⟨j.val, hj⟩, hij.symm⟩).elim
      · exact Fin.ext (by omega)
    have hw_adj : ∀ i j : Fin 5, graphH1.Adj i j → G.Adj (w i) (w j) := by
      intro i j hij
      rw [graphH1_adj] at hij
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · simp only [w, hi, hj, ↓reduceDIte]
        apply hclq
        intro heq
        exact hij.1 (Fin.ext (Fin.mk.inj (σ.injective heq)))
      · have hj4 : j = 4 := Fin.ext (by omega)
        subst hj4
        have hi3 : i ≠ 3 := fun h3 ↦ by subst h3; exact hij.2 rfl
        have hne : (⟨i.val, hi⟩ : Fin 4) ≠ 3 := fun h ↦
          hi3 (Fin.ext (congrArg (Fin.val (n := 4)) h))
        have hσ : σ ⟨i.val, hi⟩ ≠ m := by
          intro hsm
          exact hne (σ.injective (hsm.trans (Equiv.swap_apply_right m 3).symm))
        simpa [w, hi] using hadj3 (σ ⟨i.val, hi⟩) hσ
      · have hi4 : i = 4 := Fin.ext (by omega)
        subst hi4
        have hj3 : j ≠ 3 := fun h3 ↦ by subst h3; exact hij.2 Sym2.eq_swap
        have hne : (⟨j.val, hj⟩ : Fin 4) ≠ 3 := fun h ↦
          hj3 (Fin.ext (congrArg (Fin.val (n := 4)) h))
        have hσ : σ ⟨j.val, hj⟩ ≠ m := by
          intro hsm
          exact hne (σ.injective (hsm.trans (Equiv.swap_apply_right m 3).symm))
        simpa [w, hj] using (hadj3 (σ ⟨j.val, hj⟩) hσ).symm
      · exact (hij.1 (Fin.ext (by omega))).elim
    have hw34 : ¬ G.Adj (w 3) (w 4) := by
      simpa [w, σ, Equiv.swap_apply_right] using hm
    let emb := mkEmbeddingH1 w hw_inj hw_adj hw34
    let g : graphH 0 ↪g G :=
      { toFun := w
        inj' := hw_inj
        map_rel_iff' {a b} := by
          rw [graphH_zero]
          let a' : Fin 5 := a
          let b' : Fin 5 := b
          have h : G.Adj (emb a') (emb b') ↔ graphH1.Adj a' b' := emb.map_adj_iff
          dsimp only [emb] at h
          rw [mkEmbeddingH1_apply, mkEmbeddingH1_apply] at h
          exact h }
    refine (d.isMax 0).not_exists_embedding ⟨g, ?_⟩
    rw [← activeVerts_succ, show ((0 : Fin 6).succ : Fin 7) = 1 from rfl, embVerts_subset_iff]
    intro i
    let i' : Fin 5 := i
    change w i' ∈ activeVerts d.packs 1
    dsimp only [w]
    split_ifs
    · exact hu _
    · exact hv

/-- Property `(II)` (`DA18483R1.tex:218`): for `f ∈ d.packs 1`, `j ∈ {1, 2}`, and
`v ∈ activeVerts d.packs 1 \ embVerts f`, `{f 0, f 3, f j, v}` is not a `4`-clique of `G`. -/
theorem GreedyDecomp.propII {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {f : graphH 1 ↪g G} (hf : f ∈ d.packs 1)
    {j : Fin 5} (hj : j ∈ ({1, 2} : Finset (Fin 5)))
    {v : V} (hv : v ∈ activeVerts d.packs 1 \ embVerts f) :
    ¬ G.IsNClique 4 {f (0 : Fin 5), f (3 : Fin 5), f j, v} := by
  intro hc
  rw [Finset.mem_sdiff] at hv
  have hv_range : v ∉ Set.range (fun a : Fin 4 ↦ f a.castSucc) := by
    rintro ⟨a, rfl⟩
    exact hv.2 (apply_mem_embVerts f a.castSucc)
  have hu : ∀ a : Fin 4, f a.castSucc ∈ activeVerts d.packs 1 :=
    fun a ↦ d.embVerts_subset_active hf (apply_mem_embVerts f a.castSucc)
  have hclq : ∀ a b : Fin 4, a ≠ b → G.Adj (f a.castSucc) (f b.castSucc) :=
    fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_one]; exact graphH2_castSucc_adj hab)
  have hv_mem : v ∈ (({f (0 : Fin 5), f (3 : Fin 5), f j, v} : Finset V) : Set V) := by
    simp
  have hadj_mem : ∀ w ∈ (({f (0 : Fin 5), f (3 : Fin 5), f j, v} : Finset V) : Set V),
      w ≠ v → G.Adj w v :=
    fun w hw hne ↦ hc.isClique hw hv_mem hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · refine d.not_adj_three_of_cliqueFour_in_active1 hcf
      (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
      hclq hu hv.1 hv_range 2 (fun a ha ↦ ?_)
    have hmem : f a.castSucc ∈
        (({f (0 : Fin 5), f (3 : Fin 5), f (1 : Fin 5), v} : Finset V) : Set V) := by
      fin_cases a <;> first | exact (ha rfl).elim | simp
    exact hadj_mem _ hmem fun heq ↦ hv.2 (heq ▸ apply_mem_embVerts f a.castSucc)
  · refine d.not_adj_three_of_cliqueFour_in_active1 hcf
      (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
      hclq hu hv.1 hv_range 1 (fun a ha ↦ ?_)
    have hmem : f a.castSucc ∈
        (({f (0 : Fin 5), f (3 : Fin 5), f (2 : Fin 5), v} : Finset V) : Set V) := by
      fin_cases a <;> first | exact (ha rfl).elim | simp
    exact hadj_mem _ hmem fun heq ↦ hv.2 (heq ▸ apply_mem_embVerts f a.castSucc)

/-- Property `(III)` (`DA18483R1.tex:219`): for `f ∈ d.packs 2`, `j ∈ {0, 1}`, and
`v ∈ activeVerts d.packs 2 \ embVerts f`, `{f 2, f 3, f j, v}` is not a `4`-clique of `G`. -/
theorem GreedyDecomp.propIII {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {f : graphH 2 ↪g G} (hf : f ∈ d.packs 2)
    {j : Fin 5} (hj : j ∈ ({0, 1} : Finset (Fin 5)))
    {v : V} (hv : v ∈ activeVerts d.packs 2 \ embVerts f) :
    ¬ G.IsNClique 4 {f (2 : Fin 5), f (3 : Fin 5), f j, v} := by
  intro hc
  rw [Finset.mem_sdiff] at hv
  have hv1 : v ∈ activeVerts d.packs 1 :=
    activeVerts_subset (by decide : (1 : Fin 7) ≤ 2) hv.1
  have hv_range : v ∉ Set.range (fun a : Fin 4 ↦ f a.castSucc) := by
    rintro ⟨a, rfl⟩
    exact hv.2 (apply_mem_embVerts f a.castSucc)
  have hu : ∀ a : Fin 4, f a.castSucc ∈ activeVerts d.packs 1 := fun a ↦
    activeVerts_subset (by decide : (1 : Fin 7) ≤ 2)
      (d.embVerts_subset_active hf (apply_mem_embVerts f a.castSucc))
  have hclq : ∀ a b : Fin 4, a ≠ b → G.Adj (f a.castSucc) (f b.castSucc) :=
    fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_two]; exact graphH3_castSucc_adj hab)
  have hv_mem : v ∈ (({f (2 : Fin 5), f (3 : Fin 5), f j, v} : Finset V) : Set V) := by
    simp
  have hadj_mem : ∀ w ∈ (({f (2 : Fin 5), f (3 : Fin 5), f j, v} : Finset V) : Set V),
      w ≠ v → G.Adj w v :=
    fun w hw hne ↦ hc.isClique hw hv_mem hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · refine d.not_adj_three_of_cliqueFour_in_active1 hcf
      (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
      hclq hu hv1 hv_range 1 (fun a ha ↦ ?_)
    have hmem : f a.castSucc ∈
        (({f (2 : Fin 5), f (3 : Fin 5), f (0 : Fin 5), v} : Finset V) : Set V) := by
      fin_cases a <;> first | exact (ha rfl).elim | simp
    exact hadj_mem _ hmem fun heq ↦ hv.2 (heq ▸ apply_mem_embVerts f a.castSucc)
  · refine d.not_adj_three_of_cliqueFour_in_active1 hcf
      (fun a b hab ↦ Fin.castSucc_injective 4 (f.injective hab))
      hclq hu hv1 hv_range 0 (fun a ha ↦ ?_)
    have hmem : f a.castSucc ∈
        (({f (2 : Fin 5), f (3 : Fin 5), f (1 : Fin 5), v} : Finset V) : Set V) := by
      fin_cases a <;> first | exact (ha rfl).elim | simp
    exact hadj_mem _ hmem fun heq ↦ hv.2 (heq ▸ apply_mem_embVerts f a.castSucc)

/-- Property `(IV)` (`DA18483R1.tex:220`): every `K_4` copy `f ∈ d.packs 3` has no edges to
`activeVerts d.packs 3 \ embVerts f`. -/
theorem GreedyDecomp.propIV {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {f : graphH 3 ↪g G} (hf : f ∈ d.packs 3)
    (j : Fin 4) {v : V} (hv : v ∈ activeVerts d.packs 3 \ embVerts f) :
    ¬ G.Adj (f j) v := by
  classical
  intro hadj
  rw [Finset.mem_sdiff] at hv
  have hf3 : ∀ a : Fin 4, f a ∈ activeVerts d.packs 3 :=
    fun a ↦ d.embVerts_subset_active hf (apply_mem_embVerts f a)
  have hv_range : v ∉ Set.range f := by
    rintro ⟨a, rfl⟩
    exact hv.2 (apply_mem_embVerts f a)
  have hclq : ∀ a b : Fin 4, a ≠ b → G.Adj (f a) (f b) :=
    fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_three, graphH4_adj]; exact hab)
  let N : Finset (Fin 4) := Finset.univ.filter fun a : Fin 4 ↦ G.Adj (f a) v
  have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩
  have h1_le : 1 ≤ N.card := Finset.card_pos.mpr ⟨j, hjN⟩
  have h_le4 : N.card ≤ 4 := (Finset.card_le_univ N).trans_eq (Fintype.card_fin 4)
  rcases Nat.lt_trichotomy N.card 3 with hlt3 | h3 | hgt3
  · rcases Nat.lt_trichotomy N.card 2 with hlt2 | h2 | hgt2
    · have h1 : N.card = 1 := by omega
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
      have hjm : j = m := by
        rw [hm, Finset.mem_singleton] at hjN
        exact hjN
      subst hjm
      have hnot_adj : ∀ a : Fin 4, a ≠ j → ¬ G.Adj (f a) v := by
        intro a ha ha_adj
        have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_adj⟩
        rw [hm, Finset.mem_singleton] at haN
        exact ha haN
      let σ := Equiv.swap (0 : Fin 4) j
      let w : Fin 5 → V := fun i ↦ if h : i.val < 4 then f (σ ⟨i.val, h⟩) else v
      have hw_inj : Function.Injective w := by
        intro x y hxy
        by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
        · simp only [w, hx, hy, ↓reduceDIte] at hxy
          exact Fin.ext (Fin.mk.inj (σ.injective (f.injective hxy)))
        · simp only [w, hx, hy, ↓reduceDIte] at hxy
          exact (hv_range ⟨σ ⟨x.val, hx⟩, hxy⟩).elim
        · simp only [w, hx, hy, ↓reduceDIte] at hxy
          exact (hv_range ⟨σ ⟨y.val, hy⟩, hxy.symm⟩).elim
        · exact Fin.ext (by omega)
      have hw_adj : ∀ x y : Fin 5, graphH3.Adj x y → G.Adj (w x) (w y) := by
        intro x y hxy
        rw [graphH3_adj] at hxy
        by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
        · simp only [w, hx, hy, ↓reduceDIte]
          apply hclq
          intro heq
          exact hxy.1 (Fin.ext (Fin.mk.inj (σ.injective heq)))
        · have hy4 : y = 4 := Fin.ext (by omega)
          subst hy4
          have hx0 : x = 0 := by
            rcases hxy with ⟨hne, h14, h24, h34⟩
            fin_cases x <;> first | rfl | exact (hne rfl).elim |
              exact (h14 rfl).elim | exact (h24 rfl).elim | exact (h34 rfl).elim
          subst hx0
          simpa [w, σ] using hadj
        · have hx4 : x = 4 := Fin.ext (by omega)
          subst hx4
          have hy0 : y = 0 := by
            rcases hxy with ⟨hne, h14, h24, h34⟩
            fin_cases y <;> first | rfl | exact (hne rfl).elim |
              exact (h14 Sym2.eq_swap).elim | exact (h24 Sym2.eq_swap).elim |
              exact (h34 Sym2.eq_swap).elim
          subst hy0
          simpa [w, σ] using hadj.symm
        · exact (hxy.1 (Fin.ext (by omega))).elim
      have hnot_w : ∀ c : Fin 4, c ≠ 0 → ¬ G.Adj (w c.castSucc) (w 4) := by
        intro c hc
        have hσc : σ c ≠ j := by
          intro h
          exact hc (σ.injective (h.trans (Equiv.swap_apply_left 0 j).symm))
        simpa [w, c.isLt] using hnot_adj (σ c) hσc
      let emb := mkEmbeddingH3 w hw_inj hw_adj (hnot_w 1 (by decide)) (hnot_w 2 (by decide))
        (hnot_w 3 (by decide))
      let g : graphH 2 ↪g G :=
        { toFun := w
          inj' := hw_inj
          map_rel_iff' {a b} := by
            rw [graphH_two]
            let a' : Fin 5 := a
            let b' : Fin 5 := b
            have h : G.Adj (emb a') (emb b') ↔ graphH3.Adj a' b' := emb.map_adj_iff
            dsimp only [emb] at h
            rw [mkEmbeddingH3_apply, mkEmbeddingH3_apply] at h
            exact h }
      refine (d.isMax 2).not_exists_embedding ⟨g, ?_⟩
      rw [← activeVerts_succ, show ((2 : Fin 6).succ : Fin 7) = 3 from rfl, embVerts_subset_iff]
      intro i
      let i' : Fin 5 := i
      change w i' ∈ activeVerts d.packs 3
      dsimp only [w]
      split_ifs
      · exact hf3 _
      · exact hv.1
    · obtain ⟨a₀, a₁, ha, hN⟩ := Finset.card_eq_two.mp h2
      have hcompl_card : (Finset.univ \ N).card = 2 := by
        have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) N
        rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, h2] at hsum
        omega
      obtain ⟨b₀, b₁, hb, hcN⟩ := Finset.card_eq_two.mp hcompl_card
      have ha0_adj : G.Adj (f a₀) v := by
        have : a₀ ∈ N := hN ▸ Finset.mem_insert_self a₀ {a₁}
        exact (Finset.mem_filter.mp this).2
      have ha1_adj : G.Adj (f a₁) v := by
        have : a₁ ∈ N := hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
        exact (Finset.mem_filter.mp this).2
      have hb0_not : ¬ G.Adj (f b₀) v := by
        have hm : b₀ ∈ Finset.univ \ N := hcN ▸ Finset.mem_insert_self b₀ {b₁}
        intro hadj_b0
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_b0⟩)
      have hb1_not : ¬ G.Adj (f b₁) v := by
        have hm : b₁ ∈ Finset.univ \ N :=
          hcN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
        intro hadj_b1
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_b1⟩)
      let p : Fin 4 → Fin 4
        | 0 => a₀
        | 1 => a₁
        | 2 => b₀
        | 3 => b₁
      have hp_inj : Function.Injective p := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> dsimp [p] at hxy
        all_goals first | rfl | exact (ha hxy).elim | exact (ha hxy.symm).elim |
          exact (hb hxy).elim | exact (hb hxy.symm).elim |
          exact (hb0_not (hxy ▸ ha0_adj)).elim | exact (hb1_not (hxy ▸ ha0_adj)).elim |
          exact (hb0_not (hxy ▸ ha1_adj)).elim | exact (hb1_not (hxy ▸ ha1_adj)).elim
      let w : Fin 5 → V := fun i ↦ if h : i.val < 4 then f (p ⟨i.val, h⟩) else v
      have hw_inj : Function.Injective w := by
        intro x y hxy
        by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
        · simp only [w, hx, hy, ↓reduceDIte] at hxy
          exact Fin.ext (Fin.mk.inj (hp_inj (f.injective hxy)))
        · simp only [w, hx, hy, ↓reduceDIte] at hxy
          exact (hv_range ⟨p ⟨x.val, hx⟩, hxy⟩).elim
        · simp only [w, hx, hy, ↓reduceDIte] at hxy
          exact (hv_range ⟨p ⟨y.val, hy⟩, hxy.symm⟩).elim
        · exact Fin.ext (by omega)
      have hw_adj : ∀ x y : Fin 5, graphH2.Adj x y → G.Adj (w x) (w y) := by
        intro x y hxy
        rw [graphH2_adj] at hxy
        by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
        · simp only [w, hx, hy, ↓reduceDIte]
          apply hclq
          intro heq
          exact hxy.1 (Fin.ext (Fin.mk.inj (hp_inj heq)))
        · have hy4 : y = 4 := Fin.ext (by omega)
          subst hy4
          rcases hxy with ⟨hne, h24, h34⟩
          fin_cases x
          · simpa [w, p] using ha0_adj
          · simpa [w, p] using ha1_adj
          · exact (h24 rfl).elim
          · exact (h34 rfl).elim
          · exact (hne rfl).elim
        · have hx4 : x = 4 := Fin.ext (by omega)
          subst hx4
          rcases hxy with ⟨hne, h24, h34⟩
          fin_cases y
          · simpa [w, p] using ha0_adj.symm
          · simpa [w, p] using ha1_adj.symm
          · exact (h24 Sym2.eq_swap).elim
          · exact (h34 Sym2.eq_swap).elim
          · exact (hne rfl).elim
        · exact (hxy.1 (Fin.ext (by omega))).elim
      have hw24 : ¬ G.Adj (w 2) (w 4) := by simpa [w, p] using hb0_not
      have hw34 : ¬ G.Adj (w 3) (w 4) := by simpa [w, p] using hb1_not
      let emb := mkEmbeddingH2 w hw_inj hw_adj hw24 hw34
      let g : graphH 1 ↪g G :=
        { toFun := w
          inj' := hw_inj
          map_rel_iff' {a b} := by
            rw [graphH_one]
            let a' : Fin 5 := a
            let b' : Fin 5 := b
            have h : G.Adj (emb a') (emb b') ↔ graphH2.Adj a' b' := emb.map_adj_iff
            dsimp only [emb] at h
            rw [mkEmbeddingH2_apply, mkEmbeddingH2_apply] at h
            exact h }
      refine (d.isMax 1).not_exists_embedding ⟨g, ?_⟩
      rw [← activeVerts_succ, show ((1 : Fin 6).succ : Fin 7) = 2 from rfl, embVerts_subset_iff]
      intro i
      have hsub23 : activeVerts d.packs 3 ⊆ activeVerts d.packs 2 :=
        activeVerts_subset (by decide : (2 : Fin 7) ≤ 3)
      let i' : Fin 5 := i
      change w i' ∈ activeVerts d.packs 2
      dsimp only [w]
      split_ifs
      · exact hsub23 (hf3 _)
      · exact hsub23 hv.1
    · omega
  · have hcompl_card : (Finset.univ \ N).card = 1 := by
      have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) N
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, h3] at hsum
      omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcompl_card
    have hsub13 : activeVerts d.packs 3 ⊆ activeVerts d.packs 1 :=
      activeVerts_subset (by decide : (1 : Fin 7) ≤ 3)
    refine d.not_adj_three_of_cliqueFour_in_active1 hcf f.injective hclq
      (fun a ↦ hsub13 (hf3 a)) (hsub13 hv.1) hv_range m (fun a ha ↦ ?_)
    by_contra hnot
    have ha_compl : a ∈ Finset.univ \ N :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haN ↦ hnot (Finset.mem_filter.mp haN).2⟩
    rw [hm, Finset.mem_singleton] at ha_compl
    exact ha ha_compl
  · have h4 : N.card = 4 := by omega
    have hN_univ : N = Finset.univ := Finset.eq_univ_of_card N (by simp [h4])
    refine hcf _ (isNClique_insert_of_cliqueFour f.injective hclq hv_range fun a ↦ ?_)
    have haN : a ∈ N := hN_univ ▸ Finset.mem_univ a
    exact (Finset.mem_filter.mp haN).2

/-- Distinguisher part of `(V)` (`DA18483R1.tex:221`): if `f ∈ d.packs 3` and
`v ∉ activeVerts d.packs 3` is adjacent to `f j`, then some `l ≠ j` is non-adjacent to `v`. -/
theorem GreedyDecomp.propV_not_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {f : graphH 3 ↪g G} (hf : f ∈ d.packs 3)
    (j : Fin 4) {v : V} (hv : v ∉ activeVerts d.packs 3) (hadj : G.Adj (f j) v) :
    ∃ l : Fin 4, l ≠ j ∧ ¬ G.Adj (f l) v := by
  have hv_range : v ∉ Set.range f := by
    rintro ⟨a, rfl⟩
    exact hv (d.embVerts_subset_active hf (apply_mem_embVerts f a))
  exact exists_not_adj_of_cliqueFour hcf f.injective
    (fun _ _ hab ↦ f.map_adj_iff.mpr (by rw [graphH_three, graphH4_adj]; exact hab))
    hv_range j hadj

/-- Property `(V)` (`DA18483R1.tex:221`): if `f ∈ d.packs 3` and `v ∉ activeVerts d.packs 3` is
adjacent to `f j`, then there exists `l ≠ j` with `¬ G.Adj (f l) v` such that `{f j, f l, v}`
induces `P_3`. -/
theorem GreedyDecomp.propV {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {f : graphH 3 ↪g G} (hf : f ∈ d.packs 3)
    (j : Fin 4) {v : V} (hv : v ∉ activeVerts d.packs 3) (hadj : G.Adj (f j) v) :
    ∃ l : Fin 4, l ≠ j ∧ ¬ G.Adj (f l) v ∧
      Nonempty ((G.induce ({f j, f l, v} : Set V) : SimpleGraph _) ≃g pathGraph 3) := by
  obtain ⟨l, hlj, hnot⟩ := d.propV_not_adj hcf hf j hv hadj
  refine ⟨l, hlj, hnot, ?_⟩
  have hflj : G.Adj (f l) (f j) :=
    f.map_adj_iff.mpr (by rw [graphH_three, graphH4_adj]; exact hlj)
  have hflv : f l ≠ v := fun heq ↦
    hv (heq ▸ d.embVerts_subset_active hf (apply_mem_embVerts f l))
  have hset : ({f j, f l, v} : Set V) = {f l, f j, v} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  exact (nonempty_induce_iso_pathGraph_three_iff hflj hadj hflv).mpr hnot

/-- Property `(VI)` (`DA18483R1.tex:222`): for `f ∈ d.packs 4` and
`v ∈ activeVerts d.packs 4 \ embVerts f`, `insert v (embVerts f)` is not a `4`-clique of `G`. -/
theorem GreedyDecomp.propVI {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {f : graphH 4 ↪g G} (hf : f ∈ d.packs 4)
    {v : V} (hv : v ∈ activeVerts d.packs 4 \ embVerts f) :
    ¬ G.IsNClique 4 (insert v (embVerts f)) := by
  intro hc
  rw [Finset.mem_sdiff] at hv
  let w : Fin 4 → V := fun a ↦ if h : a.val < 3 then f ⟨a.val, h⟩ else v
  have hw_inj : Function.Injective w := by
    intro a b hab
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
    · have ha' : w a = f ⟨a.val, ha⟩ := by dsimp [w]; split_ifs; rfl
      have hb' : w b = f ⟨b.val, hb⟩ := by dsimp [w]; split_ifs; rfl
      rw [ha', hb'] at hab
      exact Fin.ext (Fin.mk.inj (f.injective hab))
    · have ha' : w a = f ⟨a.val, ha⟩ := by dsimp [w]; split_ifs; rfl
      have hb' : w b = v := by dsimp [w]; split_ifs; rfl
      rw [ha', hb'] at hab
      exact (hv.2 (hab ▸ apply_mem_embVerts f ⟨a.val, ha⟩)).elim
    · have ha' : w a = v := by dsimp [w]; split_ifs; rfl
      have hb' : w b = f ⟨b.val, hb⟩ := by dsimp [w]; split_ifs; rfl
      rw [ha', hb'] at hab
      exact (hv.2 (hab.symm ▸ apply_mem_embVerts f ⟨b.val, hb⟩)).elim
    · exact Fin.ext (by omega)
  have hw_mem : ∀ a : Fin 4, w a ∈ ((insert v (embVerts f) : Finset V) : Set V) := by
    intro a
    dsimp [w]
    split_ifs
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (apply_mem_embVerts f _))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self v (embVerts f))
  have hw_adj : ∀ a b : Fin 4, a ≠ b → G.Adj (w a) (w b) :=
    fun a b hab ↦ hc.isClique (hw_mem a) (hw_mem b) (hw_inj.ne hab)
  let emb := mkEmbeddingH4 w hw_inj hw_adj
  let g : graphH 3 ↪g G :=
    { toFun := w
      inj' := hw_inj
      map_rel_iff' {x y} := by
        rw [graphH_three]
        let x' : Fin 4 := x
        let y' : Fin 4 := y
        have h : G.Adj (emb x') (emb y') ↔ graphH4.Adj x' y' := emb.map_adj_iff
        dsimp only [emb] at h
        rw [mkEmbeddingH4_apply, mkEmbeddingH4_apply] at h
        exact h }
  refine (d.isMax 3).not_exists_embedding ⟨g, ?_⟩
  rw [← activeVerts_succ, show ((3 : Fin 6).succ : Fin 7) = 4 from rfl, embVerts_subset_iff]
  intro a
  let a' : Fin 4 := a
  change w a' ∈ activeVerts d.packs 4
  dsimp only [w]
  split_ifs
  · exact d.embVerts_subset_active hf (apply_mem_embVerts f _)
  · exact hv.1

/-- Property `(VII)` (`DA18483R1.tex:223`): for `f ∈ d.packs 5` and
`v ∈ activeVerts d.packs 5 \ embVerts f`, `insert v (embVerts f)` is not a `3`-clique of `G`. -/
theorem GreedyDecomp.propVII {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {f : graphH 5 ↪g G} (hf : f ∈ d.packs 5)
    {v : V} (hv : v ∈ activeVerts d.packs 5 \ embVerts f) :
    ¬ G.IsNClique 3 (insert v (embVerts f)) := by
  intro hc
  rw [Finset.mem_sdiff] at hv
  let w : Fin 3 → V := fun a ↦ if h : a.val < 2 then f ⟨a.val, h⟩ else v
  have hw_inj : Function.Injective w := by
    intro a b hab
    by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
    · have ha' : w a = f ⟨a.val, ha⟩ := by dsimp [w]; split_ifs; rfl
      have hb' : w b = f ⟨b.val, hb⟩ := by dsimp [w]; split_ifs; rfl
      rw [ha', hb'] at hab
      exact Fin.ext (Fin.mk.inj (f.injective hab))
    · have ha' : w a = f ⟨a.val, ha⟩ := by dsimp [w]; split_ifs; rfl
      have hb' : w b = v := by dsimp [w]; split_ifs; rfl
      rw [ha', hb'] at hab
      exact (hv.2 (hab ▸ apply_mem_embVerts f ⟨a.val, ha⟩)).elim
    · have ha' : w a = v := by dsimp [w]; split_ifs; rfl
      have hb' : w b = f ⟨b.val, hb⟩ := by dsimp [w]; split_ifs; rfl
      rw [ha', hb'] at hab
      exact (hv.2 (hab.symm ▸ apply_mem_embVerts f ⟨b.val, hb⟩)).elim
    · exact Fin.ext (by omega)
  have hw_mem : ∀ a : Fin 3, w a ∈ ((insert v (embVerts f) : Finset V) : Set V) := by
    intro a
    dsimp [w]
    split_ifs
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (apply_mem_embVerts f _))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self v (embVerts f))
  have hw_adj : ∀ a b : Fin 3, a ≠ b → G.Adj (w a) (w b) :=
    fun a b hab ↦ hc.isClique (hw_mem a) (hw_mem b) (hw_inj.ne hab)
  let emb := mkEmbeddingH5 w hw_inj hw_adj
  let g : graphH 4 ↪g G :=
    { toFun := w
      inj' := hw_inj
      map_rel_iff' {x y} := by
        rw [graphH_four]
        let x' : Fin 3 := x
        let y' : Fin 3 := y
        have h : G.Adj (emb x') (emb y') ↔ graphH5.Adj x' y' := emb.map_adj_iff
        dsimp only [emb] at h
        rw [mkEmbeddingH5_apply, mkEmbeddingH5_apply] at h
        exact h }
  refine (d.isMax 4).not_exists_embedding ⟨g, ?_⟩
  rw [← activeVerts_succ, show ((4 : Fin 6).succ : Fin 7) = 5 from rfl, embVerts_subset_iff]
  intro a
  let a' : Fin 3 := a
  change w a' ∈ activeVerts d.packs 5
  dsimp only [w]
  split_ifs
  · exact d.embVerts_subset_active hf (apply_mem_embVerts f _)
  · exact hv.1

end Properties

end Papers.arxiv_2507_13752
