module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, Yibo Ren, Hehui Wu,
   "Decomposition of Cliques into $k$-Star-Forests", arXiv:2509.18567,
   https://arxiv.org/abs/2509.18567. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.SimpleGraph.StarForest

/-!
# Root-Hypergraph Structural and Counting Lemmas for Star-Forest Covers

This module formalizes (under standard Lean axioms) the root-hypergraph structural lemmas and
bipartite double-counting inequalities for star-forest covers of complete graphs from
`main.tex` (Section 2).

## Main declarations

- `Papers.arxiv_2509_18567.prop_no_isolated_vertex`,
  `Papers.arxiv_2509_18567.prop_no_isolated_vertex_fin`: a star-forest cover of a finite complete
  graph with `m + 1 < Fintype.card V` star forests has no isolated vertex in its root hypergraph.
- `Papers.arxiv_2509_18567.no_two_degOne_in_hyperedge`,
  `Papers.arxiv_2509_18567.not_degOne_and_degOne_of_mem_inc`: no hyperedge of the root
  hypergraph of a star-forest cover contains two distinct vertices of degree at most `1`.
- `Papers.arxiv_2509_18567.not_degTwo_adjacent_two_degOne`: no degree-`2` vertex of the root
  hypergraph of a star-forest cover lies in two distinct hyperedges each containing a degree-`1`
  vertex.
- `Papers.arxiv_2509_18567.degVerts`, `Papers.arxiv_2509_18567.degGeVerts`,
  `Papers.arxiv_2509_18567.degOneEdges`: degree-partition vertex finsets and hyperedges incident
  to degree-`1` vertices.
- `Papers.arxiv_2509_18567.sum_degree_eq_sum_card_inc_starForest`,
  `Papers.arxiv_2509_18567.sum_degree_le_mul_sub_starForest`,
  `Papers.arxiv_2509_18567.sum_degree_eq_three_mul_sub_starForest`,
  `Papers.arxiv_2509_18567.card_verts_eq_degOne_add_degTwo_add_degGeThree`,
  `Papers.arxiv_2509_18567.sum_degree_eq_degOne_add_two_degTwo_add_sum_degGeThree`:
  handshaking and vertex-degree partition identities.
- `Papers.arxiv_2509_18567.degOne_card_le_edges_sub_of_degTwo_nonempty`,
  `Papers.arxiv_2509_18567.sum_card_inc_sub_one_degOne_le`,
  `Papers.arxiv_2509_18567.degOne_le_two_deg_bound`,
  `Papers.arxiv_2509_18567.bipartite_double_counting_starForest`,
  `Papers.arxiv_2509_18567.degOneEdges_starForest_eq_filter`: bipartite double-counting
  inequalities relating degree-`1` vertices to vertices of degree at least `2`.
- `Papers.arxiv_2509_18567.brokenDoubleStarSix_witness`: concrete non-vacuity and sharpness
  witness on `K_6`.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 101–178):
- `\label{prop:no-iso}`: `prop_no_isolated_vertex`, `prop_no_isolated_vertex_fin`.
- `\label{Lem:3}` part (1): `no_two_degOne_in_hyperedge`, `not_degOne_and_degOne_of_mem_inc`.
- `\label{Lem:3}` part (2): `not_degTwo_adjacent_two_degOne`.
- `\label{eq:3-1}`, `\label{eq:3-2}`: `card_verts_eq_degOne_add_degTwo_add_degGeThree`,
  `sum_degree_eq_degOne_add_two_degTwo_add_sum_degGeThree`,
  `sum_degree_eq_sum_card_inc_starForest`, `sum_degree_eq_three_mul_sub_starForest`.
- Line 151 bipartite double-counting bound: `degOne_card_le_edges_sub_of_degTwo_nonempty`,
  `sum_card_inc_sub_one_degOne_le`, `degOne_le_two_deg_bound`,
  `bipartite_double_counting_starForest`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_18567

/-! ### 1. Private Helpers for Root-Hypergraph Incidence and Degree Bounds -/

private lemma mem_incEdges_of_mem_inc {V E : Type*} {B : MultiHypergraph V E} {v : V} {e : E}
    (hv : v ∈ B.inc e) : e ∈ B.incEdges v :=
  MultiHypergraph.mem_incEdges_iff.mpr ⟨B.mem_edges_of_mem_inc hv, hv⟩

private lemma pos_degree_of_mem_inc {V E : Type*} {B : MultiHypergraph V E} {v : V} {e : E}
    (hv : v ∈ B.inc e) : 1 ≤ B.degree v := by
  rw [MultiHypergraph.degree_def]
  exact Finset.card_pos.mpr ⟨e, mem_incEdges_of_mem_inc hv⟩

private lemma eq_of_degree_le_one_of_mem_inc {V E : Type*} {B : MultiHypergraph V E} {v : V}
    {e₁ e₂ : E} (hd : B.degree v ≤ 1) (h₁ : v ∈ B.inc e₁) (h₂ : v ∈ B.inc e₂) :
    e₁ = e₂ := by
  rw [MultiHypergraph.degree_def] at hd
  exact Finset.card_le_one.mp hd e₁ (mem_incEdges_of_mem_inc h₁) e₂ (mem_incEdges_of_mem_inc h₂)

private lemma mem_or_mem_of_degree_le_two {V E : Type*} {B : MultiHypergraph V E} {v : V}
    {e₁ e₂ e₃ : E} (hd : B.degree v ≤ 2) (hne : e₁ ≠ e₂)
    (h₁ : v ∈ B.inc e₁) (h₂ : v ∈ B.inc e₂) (h₃ : v ∈ B.inc e₃) :
    e₃ = e₁ ∨ e₃ = e₂ := by
  classical
  by_contra hnot
  push Not at hnot
  have hsub : {e₃, e₁, e₂} ⊆ B.incEdges v := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_incEdges_of_mem_inc h₃
    · exact mem_incEdges_of_mem_inc h₁
    · exact mem_incEdges_of_mem_inc h₂
  have hcard : ({e₃, e₁, e₂} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h ↦ h.elim hnot.1 hnot.2
  have hle : 3 ≤ B.degree v := by
    rw [MultiHypergraph.degree_def, ← hcard]
    exact Finset.card_le_card hsub
  omega

private lemma adj_of_iSup_eq_top {V : Type*} {m : ℕ} (F : Fin m → SimpleGraph V)
    (hSup : ⨆ i, F i = ⊤) {u v : V} (huv : u ≠ v) :
    ∃ i : Fin m, (F i).Adj u v := by
  have htop : (⊤ : SimpleGraph V).Adj u v := huv
  rw [← hSup, SimpleGraph.iSup_adj] at htop
  exact htop

/-! ### 2. Structural Lemmas on Root Hypergraphs of Star-Forest Covers -/

/-- If a family of `m` star forests covers the complete graph on `V` with `m + 1 < Fintype.card V`,
then every vertex has degree at least `1` in its root hypergraph (no isolated vertex). -/
theorem prop_no_isolated_vertex {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) (hm : m + 1 < Fintype.card V) :
    ∀ v : V, 1 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree v := by
  classical
  intro v
  by_contra hlt
  have hdeg0 : (SimpleGraph.starForestRootHypergraph F hSF).degree v = 0 := by omega
  rw [MultiHypergraph.degree_def, Finset.card_eq_zero] at hdeg0
  have hnot : ∀ i : Fin m, v ∉ (SimpleGraph.starForestRootHypergraph F hSF).inc i := by
    intro i hi
    have hmem : i ∈ (SimpleGraph.starForestRootHypergraph F hSF).incEdges v :=
      mem_incEdges_of_mem_inc hi
    rw [hdeg0] at hmem
    exact Finset.notMem_empty i hmem
  let W : Finset V := Finset.univ.erase v
  have hex : ∀ w : W, ∃ i : Fin m, (F i).Adj v w.1 := fun w ↦
    adj_of_iSup_eq_top F hSup (Finset.mem_erase.mp w.2).1.symm
  let f : W → Fin m := fun w ↦ (hex w).choose
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq
    have h₁ : (F (f w₁)).Adj v w₁.1 := (hex w₁).choose_spec
    have h₂ : (F (f w₁)).Adj v w₂.1 := heq ▸ (hex w₂).choose_spec
    exact Subtype.ext
      (SimpleGraph.starForestRootHypergraph_unique_adj_of_notMem F hSF (hnot (f w₁)) h₁ h₂)
  have hcard_le : Fintype.card W ≤ Fintype.card (Fin m) :=
    Fintype.card_le_of_injective f hf_inj
  have hW : Fintype.card W = Fintype.card V - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hW, Fintype.card_fin] at hcard_le
  omega

/-- Specialization of `prop_no_isolated_vertex` to complete graphs on `Fin n`. -/
theorem prop_no_isolated_vertex_fin {n m : ℕ}
    (F : Fin m → SimpleGraph (Fin n)) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) (hm : m + 1 < n) :
    ∀ v : Fin n, 1 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree v :=
  prop_no_isolated_vertex F hSF hSup (by simpa using hm)

/-- No hyperedge of the root hypergraph of a star-forest cover contains two distinct vertices of
degree at most `1`. -/
theorem no_two_degOne_in_hyperedge {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {i : Fin m} {p q : V} (hpq : p ≠ q)
    (hp : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i)
    (hq : q ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i) :
    ¬ ((SimpleGraph.starForestRootHypergraph F hSF).degree p ≤ 1 ∧
        (SimpleGraph.starForestRootHypergraph F hSF).degree q ≤ 1) := by
  rintro ⟨hdp, hdq⟩
  obtain ⟨j, hadj⟩ := adj_of_iSup_eq_top F hSup hpq
  have hji : j ≠ i := by
    rintro rfl
    exact SimpleGraph.starForestRootHypergraph_not_reachable F hSF hp hq hpq hadj.reachable
  rcases SimpleGraph.starForestRootHypergraph_adj_mem F hSF hadj with ⟨hpj, _⟩ | ⟨hqj, _⟩
  · exact hji (eq_of_degree_le_one_of_mem_inc hdp hpj hp)
  · exact hji (eq_of_degree_le_one_of_mem_inc hdq hqj hq)

/-- Corollary of `no_two_degOne_in_hyperedge`: no hyperedge contains two distinct degree-`1`
vertices. -/
theorem not_degOne_and_degOne_of_mem_inc {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {i : Fin m} {p q : V} (hpq : p ≠ q)
    (hp : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i)
    (hq : q ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i) :
    ¬ ((SimpleGraph.starForestRootHypergraph F hSF).degree p = 1 ∧
        (SimpleGraph.starForestRootHypergraph F hSF).degree q = 1) :=
  fun ⟨hdp, hdq⟩ ↦ no_two_degOne_in_hyperedge F hSF hSup hpq hp hq ⟨hdp.le, hdq.le⟩

private lemma not_degTwo_adjacent_two_degOne_aux {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {p q₁ q₂ : V} {i₁ i₂ : Fin m}
    (hpdeg : (SimpleGraph.starForestRootHypergraph F hSF).degree p ≤ 2)
    (hi : i₁ ≠ i₂)
    (hpi₁ : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₁)
    (hpi₂ : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₂)
    (hq₁ : q₁ ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₁)
    (hq₂ : q₂ ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₂)
    (hdq₁ : (SimpleGraph.starForestRootHypergraph F hSF).degree q₁ = 1)
    (hdq₂ : (SimpleGraph.starForestRootHypergraph F hSF).degree q₂ = 1)
    (hadj₁₂ : (F i₁).Adj q₁ q₂) : False := by
  have hpq₁ : p ≠ q₁ := by
    rintro rfl
    have h2 : 2 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree p := by
      classical
      rw [MultiHypergraph.degree_def, ← Finset.card_pair hi]
      refine Finset.card_le_card fun e he ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_incEdges_of_mem_inc hpi₁
      · exact mem_incEdges_of_mem_inc hpi₂
    omega
  have hpq₂ : p ≠ q₂ := by
    rintro rfl
    have h2 : 2 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree p := by
      classical
      rw [MultiHypergraph.degree_def, ← Finset.card_pair hi]
      refine Finset.card_le_card fun e he ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_incEdges_of_mem_inc hpi₁
      · exact mem_incEdges_of_mem_inc hpi₂
    omega
  obtain ⟨j', hadj'⟩ := adj_of_iSup_eq_top F hSup hpq₂
  by_cases hj' : j' = i₂
  · rw [hj'] at hadj'
    exact SimpleGraph.starForestRootHypergraph_not_reachable F hSF hpi₂ hq₂ hpq₂ hadj'.reachable
  · have hq₂_not_j' : q₂ ∉ (SimpleGraph.starForestRootHypergraph F hSF).inc j' := fun hmem ↦
      hj' (eq_of_degree_le_one_of_mem_inc hdq₂.le hmem hq₂)
    have hpj' : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc j' := by
      rcases SimpleGraph.starForestRootHypergraph_adj_mem F hSF hadj' with ⟨hpj', _⟩ | ⟨hq₂j', _⟩
      · exact hpj'
      · exact (hq₂_not_j' hq₂j').elim
    have hj'_eq : j' = i₁ := by
      rcases mem_or_mem_of_degree_le_two hpdeg hi hpi₁ hpi₂ hpj' with h | h
      · exact h
      · exact (hj' h).elim
    rw [hj'_eq] at hadj'
    have hq₂_not_i₁ : q₂ ∉ (SimpleGraph.starForestRootHypergraph F hSF).inc i₁ := fun hmem ↦
      hi (eq_of_degree_le_one_of_mem_inc hdq₂.le hmem hq₂)
    exact hpq₁ (SimpleGraph.starForestRootHypergraph_unique_adj_of_notMem F hSF
      hq₂_not_i₁ hadj'.symm hadj₁₂.symm)

/-- In the root hypergraph of a star-forest cover, no vertex of degree at most `2` belongs to two
distinct hyperedges that each contain a degree-`1` vertex. -/
theorem not_degTwo_adjacent_two_degOne {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {p q₁ q₂ : V} {i₁ i₂ : Fin m}
    (hpdeg : (SimpleGraph.starForestRootHypergraph F hSF).degree p ≤ 2)
    (hi : i₁ ≠ i₂)
    (hpi₁ : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₁)
    (hpi₂ : p ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₂)
    (hq₁ : q₁ ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₁)
    (hq₂ : q₂ ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i₂)
    (hdq₁ : (SimpleGraph.starForestRootHypergraph F hSF).degree q₁ = 1)
    (hdq₂ : (SimpleGraph.starForestRootHypergraph F hSF).degree q₂ = 1) : False := by
  have hq₁₂ : q₁ ≠ q₂ := by
    rintro rfl
    exact hi (eq_of_degree_le_one_of_mem_inc hdq₁.le hq₁ hq₂)
  obtain ⟨j, hadj⟩ := adj_of_iSup_eq_top F hSup hq₁₂
  rcases SimpleGraph.starForestRootHypergraph_adj_mem F hSF hadj with ⟨hq₁j, _⟩ | ⟨hq₂j, _⟩
  · have hji₁ : j = i₁ := eq_of_degree_le_one_of_mem_inc hdq₁.le hq₁j hq₁
    exact not_degTwo_adjacent_two_degOne_aux F hSF hSup hpdeg hi hpi₁ hpi₂ hq₁ hq₂ hdq₁ hdq₂
      (hji₁ ▸ hadj)
  · have hji₂ : j = i₂ := eq_of_degree_le_one_of_mem_inc hdq₂.le hq₂j hq₂
    exact not_degTwo_adjacent_two_degOne_aux F hSF hSup hpdeg hi.symm hpi₂ hpi₁ hq₂ hq₁ hdq₂ hdq₁
      (hji₂ ▸ hadj.symm)

/-! ### 3. Degree Partitions, Handshaking, and Bipartite Double Counting -/

/-- The finset of vertices of a multi-hypergraph `B` having degree exactly `d`. -/
noncomputable def degVerts {V E : Type*} (B : MultiHypergraph V E) (d : ℕ) : Finset V :=
  B.verts.filter fun v ↦ B.degree v = d

/-- Definitional unfolding of `degVerts`. -/
lemma degVerts_def {V E : Type*} (B : MultiHypergraph V E) (d : ℕ) :
    degVerts B d = B.verts.filter fun v ↦ B.degree v = d := by rfl

/-- Membership characterization of `degVerts`. -/
@[simp, grind =]
lemma mem_degVerts_iff {V E : Type*} {B : MultiHypergraph V E} {d : ℕ} {v : V} :
    v ∈ degVerts B d ↔ v ∈ B.verts ∧ B.degree v = d :=
  Finset.mem_filter

/-- The finset of vertices of a multi-hypergraph `B` having degree at least `d`. -/
noncomputable def degGeVerts {V E : Type*} (B : MultiHypergraph V E) (d : ℕ) : Finset V :=
  B.verts.filter fun v ↦ d ≤ B.degree v

/-- Definitional unfolding of `degGeVerts`. -/
lemma degGeVerts_def {V E : Type*} (B : MultiHypergraph V E) (d : ℕ) :
    degGeVerts B d = B.verts.filter fun v ↦ d ≤ B.degree v := by rfl

/-- Membership characterization of `degGeVerts`. -/
@[simp, grind =]
lemma mem_degGeVerts_iff {V E : Type*} {B : MultiHypergraph V E} {d : ℕ} {v : V} :
    v ∈ degGeVerts B d ↔ v ∈ B.verts ∧ d ≤ B.degree v :=
  Finset.mem_filter

/-- The finset of hyperedges of `B` that contain at least one vertex of degree `1`. -/
noncomputable def degOneEdges {V E : Type*} (B : MultiHypergraph V E) : Finset E :=
  @Finset.filter E (fun i ↦ ∃ u ∈ degVerts B 1, u ∈ B.inc i) (Classical.decPred _) B.edges

/-- Definitional unfolding of `degOneEdges`. -/
lemma degOneEdges_def {V E : Type*} (B : MultiHypergraph V E) :
    degOneEdges B =
      @Finset.filter E (fun i ↦ ∃ u ∈ degVerts B 1, u ∈ B.inc i) (Classical.decPred _) B.edges := by
  rfl

/-- Membership characterization of `degOneEdges`. -/
@[simp, grind =]
lemma mem_degOneEdges_iff {V E : Type*} {B : MultiHypergraph V E} {i : E} :
    i ∈ degOneEdges B ↔ i ∈ B.edges ∧ ∃ u ∈ degVerts B 1, u ∈ B.inc i :=
  @Finset.mem_filter E (fun i ↦ ∃ u ∈ degVerts B 1, u ∈ B.inc i) (Classical.decPred _) B.edges i

private lemma degGeVerts_two_eq_union {V E : Type*} [DecidableEq V] (B : MultiHypergraph V E) :
    degGeVerts B 2 = degVerts B 2 ∪ degGeVerts B 3 := by
  ext v
  simp only [Finset.mem_union, mem_degGeVerts_iff, mem_degVerts_iff]
  constructor
  · rintro ⟨hv, hd⟩
    by_cases h2 : B.degree v = 2
    · exact Or.inl ⟨hv, h2⟩
    · exact Or.inr ⟨hv, by omega⟩
  · rintro (⟨hv, h2⟩ | ⟨hv, h3⟩)
    · exact ⟨hv, by omega⟩
    · exact ⟨hv, by omega⟩

private lemma disjoint_degVerts_two_degGeVerts_three {V E : Type*} (B : MultiHypergraph V E) :
    Disjoint (degVerts B 2) (degGeVerts B 3) := by
  rw [Finset.disjoint_left]
  intro v hv2 hv3
  have h2 := (mem_degVerts_iff.mp hv2).2
  have h3 := (mem_degGeVerts_iff.mp hv3).2
  omega

private lemma verts_eq_union_deg_of_min {V E : Type*} [DecidableEq V] (B : MultiHypergraph V E)
    (hmin : ∀ v ∈ B.verts, 1 ≤ B.degree v) :
    B.verts = degVerts B 1 ∪ (degVerts B 2 ∪ degGeVerts B 3) := by
  ext v
  simp only [Finset.mem_union, mem_degVerts_iff, mem_degGeVerts_iff]
  constructor
  · intro hv
    have hd := hmin v hv
    by_cases h1 : B.degree v = 1
    · exact Or.inl ⟨hv, h1⟩
    · by_cases h2 : B.degree v = 2
      · exact Or.inr (Or.inl ⟨hv, h2⟩)
      · exact Or.inr (Or.inr ⟨hv, by omega⟩)
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

private lemma disjoint_degVerts_one_ge_two {V E : Type*} [DecidableEq V]
    (B : MultiHypergraph V E) :
    Disjoint (degVerts B 1) (degVerts B 2 ∪ degGeVerts B 3) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv23
  have h1 := (mem_degVerts_iff.mp hv1).2
  rcases Finset.mem_union.mp hv23 with hv2 | hv3
  · have h2 := (mem_degVerts_iff.mp hv2).2; omega
  · have h3 := (mem_degGeVerts_iff.mp hv3).2; omega

/-- Handshaking identity on the root hypergraph of a family of star forests. -/
theorem sum_degree_eq_sum_card_inc_starForest {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest) :
    ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v =
      ∑ i : Fin m, #((SimpleGraph.starForestRootHypergraph F hSF).inc i) := by
  simpa [SimpleGraph.starForestRootHypergraph_verts,
    SimpleGraph.starForestRootHypergraph_edges] using
    (SimpleGraph.starForestRootHypergraph F hSF).sum_degree_eq_sum_card_inc

/-- If every hyperedge of `B` has cardinality at most `k`, letting `r` count hyperedges of
cardinality strictly less than `k`, then the degree sum plus `r` is at most `k * m`. -/
theorem sum_degree_add_card_lt_le_starForest {V : Type*} [Fintype V] {m k : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hk : ∀ i : Fin m, #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ k) :
    ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v +
        #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) < k) ≤
      k * m := by
  rw [sum_degree_eq_sum_card_inc_starForest]
  let S := Finset.univ.filter fun i : Fin m ↦
    #((SimpleGraph.starForestRootHypergraph F hSF).inc i) < k
  have hS : #S = ∑ i : Fin m, if #((SimpleGraph.starForestRootHypergraph F hSF).inc i) < k
      then 1 else 0 := by
    rw [← Finset.card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hS, ← Finset.sum_add_distrib]
  have hle : ∑ i : Fin m,
      (#((SimpleGraph.starForestRootHypergraph F hSF).inc i) +
        if #((SimpleGraph.starForestRootHypergraph F hSF).inc i) < k then 1 else 0) ≤
      ∑ _i : Fin m, k := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hk i
    split_ifs <;> omega
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm] using hle

/-- Upper bound on the degree sum when every hyperedge has size at most `k`. -/
theorem sum_degree_le_mul_sub_starForest {V : Type*} [Fintype V] {m k : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hk : ∀ i : Fin m, #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ k) :
    ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v ≤
      k * m - #(Finset.univ.filter fun i : Fin m ↦
        #((SimpleGraph.starForestRootHypergraph F hSF).inc i) < k) :=
  Nat.le_sub_of_add_le (sum_degree_add_card_lt_le_starForest F hSF hk)

/-- Exact degree sum identity when every hyperedge of the root hypergraph has size `2` or `3`:
`∑ v, degree v + r = 3 * m` where `r` is the number of hyperedges of size `2`. -/
theorem sum_degree_add_card_eq_two_eq_three_mul_starForest {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hinc : ∀ i : Fin m,
      2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ∧
        #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ 3) :
    ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v +
        #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) =
      3 * m := by
  rw [sum_degree_eq_sum_card_inc_starForest]
  let S := Finset.univ.filter fun i : Fin m ↦
    #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2
  have hS : #S = ∑ i : Fin m, if #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2
      then 1 else 0 := by
    rw [← Finset.card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hS, ← Finset.sum_add_distrib]
  have heq : ∑ i : Fin m,
      (#((SimpleGraph.starForestRootHypergraph F hSF).inc i) +
        if #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2 then 1 else 0) =
      ∑ _i : Fin m, 3 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h2, h3⟩ := hinc i
    split_ifs <;> omega
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm] using heq

/-- Degree sum identity in `ℕ`-subtraction form when every hyperedge has size `2` or `3`. -/
theorem sum_degree_eq_three_mul_sub_starForest {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hinc : ∀ i : Fin m,
      2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ∧
        #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ 3) :
    #(Finset.univ.filter fun i : Fin m ↦
        #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) ≤ 3 * m ∧
      ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v =
        3 * m - #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) := by
  have hadd := sum_degree_add_card_eq_two_eq_three_mul_starForest F hSF hinc
  have hr_le : #(Finset.univ.filter fun i : Fin m ↦
      #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) ≤ m := by
    simpa [Finset.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
  exact ⟨by omega, by omega⟩

/-- Vertex count partition for any multi-hypergraph `B` with minimum degree at least `1` on
`B.verts`. -/
theorem card_verts_eq_degOne_add_degTwo_add_degGeThree_of_verts {V E : Type*}
    (B : MultiHypergraph V E) (hmin : ∀ v ∈ B.verts, 1 ≤ B.degree v) :
    #B.verts = #(degVerts B 1) + #(degVerts B 2) + #(degGeVerts B 3) := by
  classical
  have hpart := verts_eq_union_deg_of_min B hmin
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint (disjoint_degVerts_one_ge_two B),
    Finset.card_union_of_disjoint (disjoint_degVerts_two_degGeVerts_three B),
    Nat.add_assoc]

/-- Vertex count partition for a multi-hypergraph `B` with `B.verts = Finset.univ` and minimum
degree at least `1`. -/
theorem card_verts_eq_degOne_add_degTwo_add_degGeThree {V E : Type*} [Fintype V]
    (B : MultiHypergraph V E) (hverts : B.verts = Finset.univ)
    (hmin : ∀ v ∈ B.verts, 1 ≤ B.degree v) :
    Fintype.card V = #(degVerts B 1) + #(degVerts B 2) + #(degGeVerts B 3) := by
  rw [← Finset.card_univ, ← hverts]
  exact card_verts_eq_degOne_add_degTwo_add_degGeThree_of_verts B hmin

/-- Specialization of `card_verts_eq_degOne_add_degTwo_add_degGeThree` to root hypergraphs of
star-forest families. -/
theorem card_verts_eq_degOne_add_degTwo_add_degGeThree_starForest {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hmin : ∀ v : V, 1 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree v) :
    Fintype.card V =
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) +
        #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) +
        #(degGeVerts (SimpleGraph.starForestRootHypergraph F hSF) 3) :=
  card_verts_eq_degOne_add_degTwo_add_degGeThree _
    (SimpleGraph.starForestRootHypergraph_verts F hSF) fun v _ ↦ hmin v

/-- Degree-sum partition for any multi-hypergraph `B` with minimum degree at least `1` on
`B.verts`. -/
theorem sum_degree_verts_eq_degOne_add_two_degTwo_add_sum_degGeThree {V E : Type*}
    (B : MultiHypergraph V E) (hmin : ∀ v ∈ B.verts, 1 ≤ B.degree v) :
    ∑ v ∈ B.verts, B.degree v =
      #(degVerts B 1) + 2 * #(degVerts B 2) + ∑ v ∈ degGeVerts B 3, B.degree v := by
  classical
  have hpart := verts_eq_union_deg_of_min B hmin
  conv_lhs => rw [hpart]
  rw [Finset.sum_union (disjoint_degVerts_one_ge_two B),
    Finset.sum_union (disjoint_degVerts_two_degGeVerts_three B), Nat.add_assoc]
  have h1 : ∑ v ∈ degVerts B 1, B.degree v = #(degVerts B 1) := by
    have hcongr : ∑ v ∈ degVerts B 1, B.degree v = ∑ _v ∈ degVerts B 1, 1 :=
      Finset.sum_congr rfl fun v hv ↦ (mem_degVerts_iff.mp hv).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have h2 : ∑ v ∈ degVerts B 2, B.degree v = 2 * #(degVerts B 2) := by
    have hcongr : ∑ v ∈ degVerts B 2, B.degree v = ∑ _v ∈ degVerts B 2, 2 :=
      Finset.sum_congr rfl fun v hv ↦ (mem_degVerts_iff.mp hv).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [h1, h2]

/-- Degree-sum partition for a multi-hypergraph `B` with `B.verts = Finset.univ` and minimum
degree at least `1`. -/
theorem sum_degree_eq_degOne_add_two_degTwo_add_sum_degGeThree {V E : Type*} [Fintype V]
    (B : MultiHypergraph V E) (hverts : B.verts = Finset.univ)
    (hmin : ∀ v ∈ B.verts, 1 ≤ B.degree v) :
    ∑ v : V, B.degree v =
      #(degVerts B 1) + 2 * #(degVerts B 2) + ∑ v ∈ degGeVerts B 3, B.degree v := by
  rw [← hverts]
  exact sum_degree_verts_eq_degOne_add_two_degTwo_add_sum_degGeThree B hmin

/-- Specialization of `sum_degree_eq_degOne_add_two_degTwo_add_sum_degGeThree` to root hypergraphs
of star-forest families. -/
theorem sum_degree_starForest_eq_degOne_add_two_degTwo_add_sum_degGeThree {V : Type*} [Fintype V]
    {m : ℕ} (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hmin : ∀ v : V, 1 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree v) :
    ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v =
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) +
        2 * #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) +
        ∑ v ∈ degGeVerts (SimpleGraph.starForestRootHypergraph F hSF) 3,
          (SimpleGraph.starForestRootHypergraph F hSF).degree v :=
  sum_degree_eq_degOne_add_two_degTwo_add_sum_degGeThree _
    (SimpleGraph.starForestRootHypergraph_verts F hSF) fun v _ ↦ hmin v

/-- The number of hyperedges incident to at least one degree-`1` vertex equals the number of
degree-`1` vertices. -/
theorem card_degOneEdges_eq {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) :
    #(degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)) =
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) := by
  classical
  let B := SimpleGraph.starForestRootHypergraph F hSF
  have hex : ∀ u ∈ degVerts B 1, ∃ i : Fin m, u ∈ B.inc i := fun u hu ↦ by
    have hdeg := (mem_degVerts_iff.mp hu).2
    rw [MultiHypergraph.degree_def] at hdeg
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #(B.incEdges u))
    exact ⟨i, (MultiHypergraph.mem_incEdges_iff.mp hi).2⟩
  let f : degVerts B 1 → degOneEdges B := fun u ↦
    ⟨(hex u.1 u.2).choose, mem_degOneEdges_iff.mpr
      ⟨B.mem_edges_of_mem_inc (hex u.1 u.2).choose_spec, u.1, u.2, (hex u.1 u.2).choose_spec⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ heq ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hi_eq : (hex u₁.1 u₁.2).choose = (hex u₂.1 u₂.2).choose := congrArg Subtype.val heq
      have h₁ := (hex u₁.1 u₁.2).choose_spec
      have h₂ : u₂.1 ∈ B.inc (hex u₁.1 u₁.2).choose := hi_eq ▸ (hex u₂.1 u₂.2).choose_spec
      by_contra hne
      have hne' : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
      exact not_degOne_and_degOne_of_mem_inc F hSF hSup hne' h₁ h₂
        ⟨(mem_degVerts_iff.mp u₁.2).2, (mem_degVerts_iff.mp u₂.2).2⟩
    · obtain ⟨_, u, hu, hui⟩ := mem_degOneEdges_iff.mp hi
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      exact eq_of_degree_le_one_of_mem_inc (mem_degVerts_iff.mp hu).2.le
        (hex u hu).choose_spec hui
  simpa only [Fintype.card_coe] using (Fintype.card_of_bijective hf_bij).symm

/-- If the root hypergraph of a star-forest cover has at least one degree-`2` vertex, then the
number of degree-`1` vertices is strictly less than the number of star forests (`+ 1 ≤ m`). -/
theorem degOne_card_le_edges_sub_of_degTwo_nonempty {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤)
    (hne : (degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2).Nonempty) :
    #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) + 1 ≤ m := by
  classical
  let B := SimpleGraph.starForestRootHypergraph F hSF
  obtain ⟨p, hp⟩ := hne
  have hpdeg : B.degree p = 2 := (mem_degVerts_iff.mp hp).2
  have hcard2 : #(B.incEdges p) = 2 := by rwa [← MultiHypergraph.degree_def]
  obtain ⟨i₁, i₂, hi, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hpi₁ : p ∈ B.inc i₁ :=
    (MultiHypergraph.mem_incEdges_iff.mp (hpair ▸ Finset.mem_insert_self i₁ {i₂})).2
  have hpi₂ : p ∈ B.inc i₂ :=
    (MultiHypergraph.mem_incEdges_iff.mp
      (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))).2
  have hex_not : ∃ i₀ : Fin m, i₀ ∉ degOneEdges B := by
    by_contra hall
    push Not at hall
    obtain ⟨_, q₁, hq₁, hq₁i⟩ := mem_degOneEdges_iff.mp (hall i₁)
    obtain ⟨_, q₂, hq₂, hq₂i⟩ := mem_degOneEdges_iff.mp (hall i₂)
    exact not_degTwo_adjacent_two_degOne F hSF hSup hpdeg.le hi hpi₁ hpi₂ hq₁i hq₂i
      (mem_degVerts_iff.mp hq₁).2 (mem_degVerts_iff.mp hq₂).2
  obtain ⟨i₀, hi₀⟩ := hex_not
  have hsub : insert i₀ (degOneEdges B) ⊆ (Finset.univ : Finset (Fin m)) :=
    Finset.subset_univ _
  have hcard_ins : #(insert i₀ (degOneEdges B)) ≤ m := by
    simpa [Finset.card_fin] using Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi₀, card_degOneEdges_eq F hSF hSup] at hcard_ins
  exact hcard_ins

/-- Exact bipartite double-counting inequality on `degOneEdges`:
`#(degOneEdges B) = #(degVerts B 1)` and
`∑ i ∈ degOneEdges B, (#(B.inc i) - 1) ≤ #(degVerts B 2) + ∑ v ∈ degGeVerts B 3, B.degree v`. -/
theorem sum_card_inc_sub_one_degOne_le {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) :
    #(degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)) =
        #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) ∧
      ∑ i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF),
          (#((SimpleGraph.starForestRootHypergraph F hSF).inc i) - 1) ≤
        #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) +
          ∑ v ∈ degGeVerts (SimpleGraph.starForestRootHypergraph F hSF) 3,
            (SimpleGraph.starForestRootHypergraph F hSF).degree v := by
  classical
  let B := SimpleGraph.starForestRootHypergraph F hSF
  let E₁ := degOneEdges B
  refine ⟨card_degOneEdges_eq F hSF hSup, ?_⟩
  have hterm : ∀ i ∈ E₁, #(B.inc i) - 1 = #(degGeVerts B 2 |>.filter fun v ↦ v ∈ B.inc i) := by
    intro i hi
    obtain ⟨_, u, hu, hui⟩ := mem_degOneEdges_iff.mp hi
    have hdeg_u : B.degree u = 1 := (mem_degVerts_iff.mp hu).2
    have hfilt : (degGeVerts B 2).filter (fun v ↦ v ∈ B.inc i) = (B.inc i).erase u := by
      ext v
      simp only [Finset.mem_filter, mem_degGeVerts_iff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hdeg_v⟩, hvi⟩
        refine ⟨?_, hvi⟩
        rintro rfl
        omega
      · rintro ⟨hvu, hvi⟩
        refine ⟨⟨B.mem_verts_of_mem_inc hvi, ?_⟩, hvi⟩
        have hpos : 1 ≤ B.degree v := pos_degree_of_mem_inc hvi
        have hne1 : B.degree v ≠ 1 := fun hv1 ↦
          not_degOne_and_degOne_of_mem_inc F hSF hSup hvu hvi hui ⟨hv1, hdeg_u⟩
        omega
    rw [hfilt, Finset.card_erase_of_mem hui]
  have hswap :
      ∑ i ∈ E₁, #(degGeVerts B 2 |>.filter fun v ↦ v ∈ B.inc i) =
        ∑ v ∈ degGeVerts B 2, #(E₁.filter fun i ↦ v ∈ B.inc i) := by
    have h1 : ∀ i : Fin m,
        #(degGeVerts B 2 |>.filter fun v ↦ v ∈ B.inc i) =
          ∑ v ∈ degGeVerts B 2, if v ∈ B.inc i then 1 else 0 := fun i ↦ by
      rw [Finset.card_filter]
    have h2 : ∀ v : V,
        #(E₁.filter fun i ↦ v ∈ B.inc i) = ∑ i ∈ E₁, if v ∈ B.inc i then 1 else 0 := fun v ↦ by
      rw [Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hterm, hswap, degGeVerts_two_eq_union B,
    Finset.sum_union (disjoint_degVerts_two_degGeVerts_three B)]
  refine Nat.add_le_add ?_ ?_
  · have hdeg2 : ∀ v ∈ degVerts B 2, #(E₁.filter fun i ↦ v ∈ B.inc i) ≤ 1 := by
      intro v hv
      have hdv : B.degree v = 2 := (mem_degVerts_iff.mp hv).2
      rw [Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      rw [Finset.mem_filter] at hi₁ hi₂
      by_contra hne
      obtain ⟨_, q₁, hq₁, hq₁i⟩ := mem_degOneEdges_iff.mp hi₁.1
      obtain ⟨_, q₂, hq₂, hq₂i⟩ := mem_degOneEdges_iff.mp hi₂.1
      exact not_degTwo_adjacent_two_degOne F hSF hSup hdv.le hne hi₁.2 hi₂.2 hq₁i hq₂i
        (mem_degVerts_iff.mp hq₁).2 (mem_degVerts_iff.mp hq₂).2
    calc
      ∑ v ∈ degVerts B 2, #(E₁.filter fun i ↦ v ∈ B.inc i)
        ≤ ∑ _v ∈ degVerts B 2, 1 := Finset.sum_le_sum hdeg2
      _ = #(degVerts B 2) := by simp
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [MultiHypergraph.degree_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    exact mem_incEdges_of_mem_inc hi.2

/-- Bipartite double-counting inequality when every hyperedge has size at least `2` (in
particular for `2`-star-forest covers): `#(degVerts B 1) ≤ #(degVerts B 2) + ∑ v ∈ degGeVerts B 3,
B.degree v`. -/
theorem degOne_le_two_deg_bound {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤)
    (hinc : ∀ i : Fin m, 2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i)) :
    #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) ≤
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) +
        ∑ v ∈ degGeVerts (SimpleGraph.starForestRootHypergraph F hSF) 3,
          (SimpleGraph.starForestRootHypergraph F hSF).degree v := by
  obtain ⟨hcard, hsum⟩ := sum_card_inc_sub_one_degOne_le F hSF hSup
  have h1 : #(degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)) ≤
      ∑ i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF),
        (#((SimpleGraph.starForestRootHypergraph F hSF).inc i) - 1) := by
    have hones : #(degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)) =
        ∑ _i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF), 1 := by simp
    rw [hones]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hinc i
    omega
  rw [← hcard]
  exact h1.trans hsum

/-- Specialization of `degOne_le_two_deg_bound` to `2`-uniform root hypergraphs. -/
theorem degOne_le_two_deg_bound_of_eq_two {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤)
    (hinc : ∀ i : Fin m, #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) :
    #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) ≤
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) +
        ∑ v ∈ degGeVerts (SimpleGraph.starForestRootHypergraph F hSF) 3,
          (SimpleGraph.starForestRootHypergraph F hSF).degree v :=
  degOne_le_two_deg_bound F hSF hSup fun i ↦ (hinc i).ge

private lemma two_mul_degOne_le_card_eq_two_add_sum {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤)
    (hinc : ∀ i : Fin m, 2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i)) :
    2 * #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) ≤
      #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) +
        ∑ i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF),
          (#((SimpleGraph.starForestRootHypergraph F hSF).inc i) - 1) := by
  have hcard := card_degOneEdges_eq F hSF hSup
  have hsum : 2 * #(degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)) ≤
      ∑ i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF),
        ((#((SimpleGraph.starForestRootHypergraph F hSF).inc i) - 1) +
          if #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2 then 1 else 0) := by
    have htwos : 2 * #(degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)) =
        ∑ _i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF), 2 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [htwos]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hinc i
    split_ifs <;> omega
  rw [Finset.sum_add_distrib] at hsum
  have hS_le :
      (∑ i ∈ degOneEdges (SimpleGraph.starForestRootHypergraph F hSF),
          if #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2 then 1 else 0) ≤
        #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) := by
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, hi.2⟩
  omega

/-- Bipartite double-counting bound for `3`-star-forest covers whose root-hypergraph edges all have
cardinality `2` or `3`: letting `r` be the number of size-`2` hyperedges, we have
`2 * #(degVerts B 1) ≤ r + #(degVerts B 2) + ∑ v ∈ degGeVerts B 3, B.degree v`, `r ≤ 3 * m`, and
`∑ v : V, B.degree v = 3 * m - r`. -/
theorem bipartite_double_counting_starForest {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤)
    (hinc : ∀ i : Fin m,
      2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ∧
        #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ 3) :
    2 * #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) ≤
        #(Finset.univ.filter fun i : Fin m ↦
            #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) +
          #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) +
          ∑ v ∈ degGeVerts (SimpleGraph.starForestRootHypergraph F hSF) 3,
            (SimpleGraph.starForestRootHypergraph F hSF).degree v ∧
      #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) ≤ 3 * m ∧
      ∑ v : V, (SimpleGraph.starForestRootHypergraph F hSF).degree v =
        3 * m - #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) := by
  have h1 := two_mul_degOne_le_card_eq_two_add_sum F hSF hSup fun i ↦ (hinc i).1
  have h2 := (sum_card_inc_sub_one_degOne_le F hSF hSup).2
  have h3 := sum_degree_eq_three_mul_sub_starForest F hSF hinc
  exact ⟨by omega, h3.1, h3.2⟩

/-- When `V` has decidable equality, `degOneEdges (SimpleGraph.starForestRootHypergraph F hSF)`
equals the filtered `Finset.univ` of hyperedge indices containing a degree-`1` vertex. -/
lemma degOneEdges_starForest_eq_filter {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest) :
    degOneEdges (SimpleGraph.starForestRootHypergraph F hSF) =
      Finset.univ.filter fun i : Fin m ↦
        ∃ u ∈ degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1,
          u ∈ (SimpleGraph.starForestRootHypergraph F hSF).inc i := by
  ext i
  simp [mem_degOneEdges_iff, SimpleGraph.starForestRootHypergraph_edges]

/-! ### 4. Concrete Non-Vacuity Witness on `K_6` -/

private def brokenDoubleStarSix : Fin 4 → SimpleGraph (Fin 6)
  | 0 => SimpleGraph.starForestOfMap {0, 3}
      (fun x ↦ if x = 1 ∨ x = 2 then 0 else if x = 4 ∨ x = 5 then 3 else x)
  | 1 => SimpleGraph.starForestOfMap {1, 4}
      (fun x ↦ if x = 2 ∨ x = 3 then 1 else if x = 5 ∨ x = 0 then 4 else x)
  | 2 => SimpleGraph.starForestOfMap {2, 5}
      (fun x ↦ if x = 3 ∨ x = 4 then 2 else if x = 0 ∨ x = 1 then 5 else x)
  | 3 => SimpleGraph.starForestOfMap {0, 1, 2}
      (fun x ↦ if x = 3 then 0 else if x = 4 then 1 else if x = 5 then 2 else x)

/-- Concrete non-vacuity and sharpness witness on `K_6` (`m = 4`, `n = 6`, `r = 3`): the broken
double star family covers `⊤ : SimpleGraph (Fin 6)` with `4 + 1 < 6`, hyperedge cardinalities in
`{2, 3}`, nonempty `degVerts B 2`, and tight bipartite bound `2 * 3 = 3 + 3 + 0`. -/
theorem brokenDoubleStarSix_witness :
    ∃ (F : Fin 4 → SimpleGraph (Fin 6)) (hSF : ∀ i, (F i).IsStarForest),
      ⨆ i, F i = ⊤ ∧
      4 + 1 < Fintype.card (Fin 6) ∧
      (∀ v : Fin 6, 1 ≤ (SimpleGraph.starForestRootHypergraph F hSF).degree v) ∧
      (∀ i : Fin 4,
        2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ∧
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ 3) ∧
      (degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2).Nonempty ∧
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 1) = 3 ∧
      #(degVerts (SimpleGraph.starForestRootHypergraph F hSF) 2) = 3 := by
  have hSF : ∀ i, (brokenDoubleStarSix i).IsStarForest := fun i ↦ by
    fin_cases i
    · exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
    · exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
    · exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
    · exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
  have hcover : ∀ u v : Fin 6, u ≠ v →
      (brokenDoubleStarSix 0).Adj u v ∨ (brokenDoubleStarSix 1).Adj u v ∨
        (brokenDoubleStarSix 2).Adj u v ∨ (brokenDoubleStarSix 3).Adj u v := by
    simp only [brokenDoubleStarSix, SimpleGraph.starForestOfMap_adj]
    decide
  have hSup : ⨆ i, brokenDoubleStarSix i = ⊤ := by
    ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (brokenDoubleStarSix i).ne_of_adj hi
    · intro huv
      rcases hcover u v huv with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  let B := SimpleGraph.starForestRootHypergraph brokenDoubleStarSix hSF
  have hm : 4 + 1 < Fintype.card (Fin 6) := by decide
  have hmin : ∀ v : Fin 6, 1 ≤ B.degree v :=
    prop_no_isolated_vertex brokenDoubleStarSix hSF hSup hm
  have hmem_of_two_adj : ∀ {i : Fin 4} {c : Fin 6} (a b : Fin 6), a ≠ b →
      (brokenDoubleStarSix i).Adj c a → (brokenDoubleStarSix i).Adj c b → c ∈ B.inc i := by
    intro i c a b hab hca hcb
    by_contra hc
    exact hab (SimpleGraph.starForestRootHypergraph_unique_adj_of_notMem
      brokenDoubleStarSix hSF hc hca hcb)
  have hnot_of_adj : ∀ {i : Fin 4} {c v : Fin 6}, c ≠ v → c ∈ B.inc i →
      (brokenDoubleStarSix i).Adj c v → v ∉ B.inc i := fun hne hc hadj hv ↦
    SimpleGraph.starForestRootHypergraph_not_reachable brokenDoubleStarSix hSF
      hc hv hne hadj.reachable
  have hinc_pair : ∀ {i : Fin 4} {a b : Fin 6}, a ∈ B.inc i → b ∈ B.inc i →
      (∀ v : Fin 6, v ≠ a → v ≠ b →
        (brokenDoubleStarSix i).Adj a v ∨ (brokenDoubleStarSix i).Adj b v) →
      B.inc i = {a, b} := by
    intro i a b ha hb hdom
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hnot
      push Not at hnot
      rcases hdom v hnot.1 hnot.2 with hadj | hadj
      · exact hnot_of_adj hnot.1.symm ha hadj hv
      · exact hnot_of_adj hnot.2.symm hb hadj hv
    · rintro (rfl | rfl) <;> assumption
  have h0_mem : (0 : Fin 6) ∈ B.inc 0 :=
    hmem_of_two_adj 1 2 (by decide)
      (by simp [brokenDoubleStarSix]) (by simp [brokenDoubleStarSix])
  have h3_mem : (3 : Fin 6) ∈ B.inc 0 :=
    hmem_of_two_adj 4 5 (by decide)
      (by simp [brokenDoubleStarSix]) (by simp [brokenDoubleStarSix])
  have h1_mem : (1 : Fin 6) ∈ B.inc 1 :=
    hmem_of_two_adj 2 3 (by decide)
      (by simp [brokenDoubleStarSix]) (by simp [brokenDoubleStarSix])
  have h4_mem : (4 : Fin 6) ∈ B.inc 1 :=
    hmem_of_two_adj 5 0 (by decide)
      (by simp [brokenDoubleStarSix]) (by simp [brokenDoubleStarSix])
  have h2_mem : (2 : Fin 6) ∈ B.inc 2 :=
    hmem_of_two_adj 3 4 (by decide)
      (by simp [brokenDoubleStarSix]) (by simp [brokenDoubleStarSix])
  have h5_mem : (5 : Fin 6) ∈ B.inc 2 :=
    hmem_of_two_adj 0 1 (by decide)
      (by simp [brokenDoubleStarSix]) (by simp [brokenDoubleStarSix])
  have hinc0_eq : B.inc 0 = {0, 3} := hinc_pair h0_mem h3_mem (by
    simp only [brokenDoubleStarSix, SimpleGraph.starForestOfMap_adj]; decide)
  have hinc1_eq : B.inc 1 = {1, 4} := hinc_pair h1_mem h4_mem (by
    simp only [brokenDoubleStarSix, SimpleGraph.starForestOfMap_adj]; decide)
  have hinc2_eq : B.inc 2 = {2, 5} := hinc_pair h2_mem h5_mem (by
    simp only [brokenDoubleStarSix, SimpleGraph.starForestOfMap_adj]; decide)
  have hinc3_ge : 3 ≤ #(B.inc 3) := by
    have hex0 : ∃ x ∈ B.inc 3, x = (0 : Fin 6) ∨ x = 3 := by
      rcases SimpleGraph.starForestRootHypergraph_adj_mem brokenDoubleStarSix hSF
        (i := 3) (u := 0) (v := 3) (by simp [brokenDoubleStarSix]) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨0, h, Or.inl rfl⟩
      · exact ⟨3, h, Or.inr rfl⟩
    have hex1 : ∃ y ∈ B.inc 3, y = (1 : Fin 6) ∨ y = 4 := by
      rcases SimpleGraph.starForestRootHypergraph_adj_mem brokenDoubleStarSix hSF
        (i := 3) (u := 1) (v := 4) (by simp [brokenDoubleStarSix]) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨1, h, Or.inl rfl⟩
      · exact ⟨4, h, Or.inr rfl⟩
    have hex2 : ∃ z ∈ B.inc 3, z = (2 : Fin 6) ∨ z = 5 := by
      rcases SimpleGraph.starForestRootHypergraph_adj_mem brokenDoubleStarSix hSF
        (i := 3) (u := 2) (v := 5) (by simp [brokenDoubleStarSix]) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨2, h, Or.inl rfl⟩
      · exact ⟨5, h, Or.inr rfl⟩
    obtain ⟨x, hx, hx03⟩ := hex0
    obtain ⟨y, hy, hy14⟩ := hex1
    obtain ⟨z, hz, hz25⟩ := hex2
    have hxy : x ≠ y := by rcases hx03 with rfl | rfl <;> rcases hy14 with rfl | rfl <;> decide
    have hxz : x ≠ z := by rcases hx03 with rfl | rfl <;> rcases hz25 with rfl | rfl <;> decide
    have hyz : y ≠ z := by rcases hy14 with rfl | rfl <;> rcases hz25 with rfl | rfl <;> decide
    have hsub : {x, y, z} ⊆ B.inc 3 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hc3 : ({x, y, z} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hc := Finset.card_le_card hsub
    omega
  have hK3 : ∀ i : Fin 4, (brokenDoubleStarSix i).IsKStarForest 3 := fun i ↦ by
    fin_cases i <;>
      exact (SimpleGraph.isKStarForest_starForestOfMap _ _).mono (by decide)
  have hinc3_le : #(B.inc 3) ≤ 3 := by
    simpa using SimpleGraph.starForestRootHypergraph_card_inc_le brokenDoubleStarSix hK3 3
  have hinc : ∀ i : Fin 4, 2 ≤ #(B.inc i) ∧ #(B.inc i) ≤ 3 := fun i ↦ by
    fin_cases i
    · change 2 ≤ #(B.inc 0) ∧ #(B.inc 0) ≤ 3; rw [hinc0_eq]; decide
    · change 2 ≤ #(B.inc 1) ∧ #(B.inc 1) ≤ 3; rw [hinc1_eq]; decide
    · change 2 ≤ #(B.inc 2) ∧ #(B.inc 2) ≤ 3; rw [hinc2_eq]; decide
    · change 2 ≤ #(B.inc 3) ∧ #(B.inc 3) ≤ 3; omega
  have hB3_each : ∀ a b : Fin 6, a ≠ b → (brokenDoubleStarSix 3).Adj a b →
      ((a ∈ B.inc 3 ∧ b ∉ B.inc 3) ∨ (b ∈ B.inc 3 ∧ a ∉ B.inc 3)) := by
    intro a b hab hadj
    rcases SimpleGraph.starForestRootHypergraph_adj_mem brokenDoubleStarSix hSF hadj with
      ⟨ha, _⟩ | ⟨hb, _⟩
    · exact Or.inl ⟨ha, hnot_of_adj hab ha hadj⟩
    · exact Or.inr ⟨hb, hnot_of_adj hab.symm hb hadj.symm⟩
  have hdeg_two : ∀ (v : Fin 6) (i : Fin 4), i ≠ 3 →
      (∀ j : Fin 4, j ≠ 3 → (v ∈ B.inc j ↔ j = i)) →
      v ∈ B.inc 3 → B.degree v = 2 := by
    intro v i hi3 hother hv3
    have hinc_eq : B.incEdges v = {i, 3} := by
      ext j
      rw [MultiHypergraph.mem_incEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hvj⟩
        by_cases hj3 : j = 3
        · exact Or.inr hj3
        · exact Or.inl ((hother j hj3).mp hvj)
      · rintro (hji | hj3)
        · exact ⟨B.mem_edges_of_mem_inc (hji ▸ (hother i hi3).mpr rfl),
            hji ▸ (hother i hi3).mpr rfl⟩
        · exact ⟨B.mem_edges_of_mem_inc (hj3 ▸ hv3), hj3 ▸ hv3⟩
    rw [MultiHypergraph.degree_def, hinc_eq, Finset.card_pair hi3]
  have hdeg_one : ∀ (v : Fin 6) (i : Fin 4), i ≠ 3 →
      (∀ j : Fin 4, j ≠ 3 → (v ∈ B.inc j ↔ j = i)) →
      v ∉ B.inc 3 → B.degree v = 1 := by
    intro v i hi3 hother hv3
    have hinc_eq : B.incEdges v = {i} := by
      ext j
      rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hvj⟩
        by_cases hj3 : j = 3
        · exact absurd (hj3 ▸ hvj) hv3
        · exact (hother j hj3).mp hvj
      · intro hji
        exact ⟨B.mem_edges_of_mem_inc (hji ▸ (hother i hi3).mpr rfl),
          hji ▸ (hother i hi3).mpr rfl⟩
    rw [MultiHypergraph.degree_def, hinc_eq, Finset.card_singleton]
  have hother : ∀ (v : Fin 6) (i : Fin 4),
      (i = 0 → v ∈ ({0, 3} : Finset (Fin 6))) →
      (i = 1 → v ∈ ({1, 4} : Finset (Fin 6))) →
      (i = 2 → v ∈ ({2, 5} : Finset (Fin 6))) →
      (v ∈ ({0, 3} : Finset (Fin 6)) → i = 0) →
      (v ∈ ({1, 4} : Finset (Fin 6)) → i = 1) →
      (v ∈ ({2, 5} : Finset (Fin 6)) → i = 2) →
      ∀ j : Fin 4, j ≠ 3 → (v ∈ B.inc j ↔ j = i) := by
    intro v i hi0 hi1 hi2 hn0 hn1 hn2 j hj3
    fin_cases j
    · change v ∈ B.inc 0 ↔ (0 : Fin 4) = i; rw [hinc0_eq]
      exact ⟨fun hv ↦ (hn0 hv).symm, fun heq ↦ hi0 heq.symm⟩
    · change v ∈ B.inc 1 ↔ (1 : Fin 4) = i; rw [hinc1_eq]
      exact ⟨fun hv ↦ (hn1 hv).symm, fun heq ↦ hi1 heq.symm⟩
    · change v ∈ B.inc 2 ↔ (2 : Fin 4) = i; rw [hinc2_eq]
      exact ⟨fun hv ↦ (hn2 hv).symm, fun heq ↦ hi2 heq.symm⟩
    · exact absurd rfl hj3
  have hother0 : ∀ j : Fin 4, j ≠ 3 → ((0 : Fin 6) ∈ B.inc j ↔ j = 0) :=
    hother 0 0 (fun _ ↦ by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hother3 : ∀ j : Fin 4, j ≠ 3 → ((3 : Fin 6) ∈ B.inc j ↔ j = 0) :=
    hother 3 0 (fun _ ↦ by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hother1 : ∀ j : Fin 4, j ≠ 3 → ((1 : Fin 6) ∈ B.inc j ↔ j = 1) :=
    hother 1 1 (by decide) (fun _ ↦ by decide) (by decide) (by decide) (by decide) (by decide)
  have hother4 : ∀ j : Fin 4, j ≠ 3 → ((4 : Fin 6) ∈ B.inc j ↔ j = 1) :=
    hother 4 1 (by decide) (fun _ ↦ by decide) (by decide) (by decide) (by decide) (by decide)
  have hother2 : ∀ j : Fin 4, j ≠ 3 → ((2 : Fin 6) ∈ B.inc j ↔ j = 2) :=
    hother 2 2 (by decide) (by decide) (fun _ ↦ by decide) (by decide) (by decide) (by decide)
  have hother5 : ∀ j : Fin 4, j ≠ 3 → ((5 : Fin 6) ∈ B.inc j ↔ j = 2) :=
    hother 5 2 (by decide) (by decide) (fun _ ↦ by decide) (by decide) (by decide) (by decide)
  have hc03 : (B.degree 0 = 2 ∧ B.degree 3 = 1) ∨ (B.degree 0 = 1 ∧ B.degree 3 = 2) := by
    rcases hB3_each 0 3 (by decide) (by simp [brokenDoubleStarSix]) with ⟨h0, h3⟩ | ⟨h3, h0⟩
    · exact Or.inl ⟨hdeg_two 0 0 (by decide) hother0 h0, hdeg_one 3 0 (by decide) hother3 h3⟩
    · exact Or.inr ⟨hdeg_one 0 0 (by decide) hother0 h0, hdeg_two 3 0 (by decide) hother3 h3⟩
  have hc14 : (B.degree 1 = 2 ∧ B.degree 4 = 1) ∨ (B.degree 1 = 1 ∧ B.degree 4 = 2) := by
    rcases hB3_each 1 4 (by decide) (by simp [brokenDoubleStarSix]) with ⟨h1, h4⟩ | ⟨h4, h1⟩
    · exact Or.inl ⟨hdeg_two 1 1 (by decide) hother1 h1, hdeg_one 4 1 (by decide) hother4 h4⟩
    · exact Or.inr ⟨hdeg_one 1 1 (by decide) hother1 h1, hdeg_two 4 1 (by decide) hother4 h4⟩
  have hc25 : (B.degree 2 = 2 ∧ B.degree 5 = 1) ∨ (B.degree 2 = 1 ∧ B.degree 5 = 2) := by
    rcases hB3_each 2 5 (by decide) (by simp [brokenDoubleStarSix]) with ⟨h2, h5⟩ | ⟨h5, h2⟩
    · exact Or.inl ⟨hdeg_two 2 2 (by decide) hother2 h2, hdeg_one 5 2 (by decide) hother5 h5⟩
    · exact Or.inr ⟨hdeg_one 2 2 (by decide) hother2 h2, hdeg_two 5 2 (by decide) hother5 h5⟩
  refine ⟨brokenDoubleStarSix, hSF, hSup, hm, hmin, hinc, ?_, ?_, ?_⟩
  · rcases hc03 with ⟨h0, _⟩ | ⟨_, h3⟩
    · exact ⟨0, mem_degVerts_iff.mpr ⟨by simp, h0⟩⟩
    · exact ⟨3, mem_degVerts_iff.mpr ⟨by simp, h3⟩⟩
  · have hsum_deg1 :
        #(degVerts B 1) =
          ∑ v : Fin 6, if B.degree v = 1 then 1 else 0 := by
      rw [degVerts_def, SimpleGraph.starForestRootHypergraph_verts, Finset.card_filter]
    rw [hsum_deg1, Fin.sum_univ_six]
    have s03 : (if B.degree 0 = 1 then 1 else 0) + (if B.degree 3 = 1 then 1 else 0) = 1 := by
      rcases hc03 with ⟨h0, h3⟩ | ⟨h0, h3⟩ <;> simp [h0, h3]
    have s14 : (if B.degree 1 = 1 then 1 else 0) + (if B.degree 4 = 1 then 1 else 0) = 1 := by
      rcases hc14 with ⟨h1, h4⟩ | ⟨h1, h4⟩ <;> simp [h1, h4]
    have s25 : (if B.degree 2 = 1 then 1 else 0) + (if B.degree 5 = 1 then 1 else 0) = 1 := by
      rcases hc25 with ⟨h2, h5⟩ | ⟨h2, h5⟩ <;> simp [h2, h5]
    omega
  · have hsum_deg2 :
        #(degVerts B 2) =
          ∑ v : Fin 6, if B.degree v = 2 then 1 else 0 := by
      rw [degVerts_def, SimpleGraph.starForestRootHypergraph_verts, Finset.card_filter]
    rw [hsum_deg2, Fin.sum_univ_six]
    have s03 : (if B.degree 0 = 2 then 1 else 0) + (if B.degree 3 = 2 then 1 else 0) = 1 := by
      rcases hc03 with ⟨h0, h3⟩ | ⟨h0, h3⟩ <;> simp [h0, h3]
    have s14 : (if B.degree 1 = 2 then 1 else 0) + (if B.degree 4 = 2 then 1 else 0) = 1 := by
      rcases hc14 with ⟨h1, h4⟩ | ⟨h1, h4⟩ <;> simp [h1, h4]
    have s25 : (if B.degree 2 = 2 then 1 else 0) + (if B.degree 5 = 2 then 1 else 0) = 1 := by
      rcases hc25 with ⟨h2, h5⟩ | ⟨h2, h5⟩ <;> simp [h2, h5]
    omega

end Papers.arxiv_2509_18567
