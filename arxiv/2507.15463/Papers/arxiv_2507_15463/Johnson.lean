module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15463.Defs

/-!
# Hamilton-Connectedness and Paired 2-Coverability of Johnson Graphs

This module formalizes the Johnson-graph results of Section 2 of `arXiv:2507.15463v1` in Lean with
standard axioms:

1. **Vertex-pivot decomposition of Johnson graphs**: for any pivot element `x₀ : V`, the Johnson
   graph `SimpleGraph.johnsonGraph V k` partitions into two induced Johnson subgraphs on
   `{v : V // v ≠ x₀}` — `johnsonAvoidEmb x₀ k` (`k`-subsets avoiding `x₀`) and
   `johnsonContainEmb x₀ hk` (`k`-subsets containing `x₀`, parameterized by `(k - 1)`-subsets
   avoiding `x₀`) — with cross-edges governed by subset inclusion `u.1 ⊆ s.1`.
2. **Alspach's Hamilton-connectedness theorem for Johnson graphs**: every finite Johnson graph
   `SimpleGraph.johnsonGraph V k` with `k ≤ Fintype.card V` is Hamilton-connected
   (`isHamiltonConnected_johnsonGraph`), with sharp characterization
   `isHamiltonConnected_johnsonGraph_iff` and `Fin n` specializations.
3. **Octahedral base case $J(4, 2)$**: `isPairedTwoCoverable_johnsonGraph_fin_four_two`, proved by
   combining distance-transitivity of `SimpleGraph.johnsonGraph (Fin 4) 2` with the explicit
   paired 2-disjoint path covers of Table 1.
4. **Paired 2-coverability of Johnson graphs**: `SimpleGraph.johnsonGraph V k` is paired
   2-coverable whenever `4 ≤ Fintype.card V`, `1 ≤ k`, and `k < Fintype.card V`
   (`isPairedTwoCoverable_johnsonGraph`), proved by strong induction on `Fintype.card V + k` across
   complement duality, the $J(4, 2)$ base case, and the five endpoint-multiplicity cases of the
   vertex-pivot decomposition, together with the necessary-and-sufficient characterization
   `isPairedTwoCoverable_johnsonGraph_iff` and concrete witnesses.

## Main declarations

- `Papers.arxiv_2507_15463.johnsonAvoidEmb`,
  `Papers.arxiv_2507_15463.range_johnsonAvoidEmb`,
  `Papers.arxiv_2507_15463.johnsonContainEmb`,
  `Papers.arxiv_2507_15463.range_johnsonContainEmb`,
  `Papers.arxiv_2507_15463.disjoint_range_johnsonAvoidEmb_containEmb`,
  `Papers.arxiv_2507_15463.range_johnsonAvoidEmb_union_containEmb`,
  `Papers.arxiv_2507_15463.johnsonGraph_adj_containEmb_avoidEmb`,
  `Papers.arxiv_2507_15463.johnsonGraph_adj_avoidEmb_containEmb`
- `Papers.arxiv_2507_15463.isHamiltonConnected_johnsonGraph`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_johnsonGraph_iff`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_johnsonGraph_fin`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_johnsonGraph_fin_iff`
- `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph_fin_four_two`
- `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph_fin`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph_fin_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph_fin_five_two`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_johnsonGraph_fin_six_three`

## Source correspondence

- Section 2, Lemma 1 (`arXiv:2507.15463v1`, citing Alspach 2013):
  `isHamiltonConnected_johnsonGraph`, `isHamiltonConnected_johnsonGraph_iff`,
  `isHamiltonConnected_johnsonGraph_fin`, `isHamiltonConnected_johnsonGraph_fin_iff`.
- Section 2, Table 1 (`arXiv:2507.15463v1`):
  `isPairedTwoCoverable_johnsonGraph_fin_four_two`.
- Section 2, Theorem 4 (`arXiv:2507.15463v1`):
  `isPairedTwoCoverable_johnsonGraph`, `isPairedTwoCoverable_johnsonGraph_iff`,
  `isPairedTwoCoverable_johnsonGraph_fin`, `isPairedTwoCoverable_johnsonGraph_fin_iff`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Vertex-Pivot Decomposition of Johnson Graphs -/

section VertexPivot

/-- Induced subgraph embedding into `SimpleGraph.johnsonGraph V k` of `k`-subsets avoiding a chosen
pivot element `x₀ : V`. -/
def johnsonAvoidEmb {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ) :
    SimpleGraph.johnsonGraph {v : V // v ≠ x₀} k ↪g SimpleGraph.johnsonGraph V k :=
  SimpleGraph.johnsonGraphMap (Function.Embedding.subtype (· ≠ x₀)) k

/-- Definitional unfolding of `johnsonAvoidEmb`. -/
theorem johnsonAvoidEmb_def {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ) :
    johnsonAvoidEmb x₀ k =
      SimpleGraph.johnsonGraphMap (Function.Embedding.subtype (· ≠ x₀)) k :=
  rfl

/-- Underlying `Finset` of `johnsonAvoidEmb x₀ k s`. -/
@[simp, grind =]
theorem johnsonAvoidEmb_apply_val {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ)
    (s : {s : Finset {v : V // v ≠ x₀} // s.card = k}) :
    (johnsonAvoidEmb x₀ k s).1 = s.1.map (Function.Embedding.subtype (· ≠ x₀)) :=
  rfl

/-- Images of `johnsonAvoidEmb x₀ k` never contain the pivot `x₀`. -/
theorem notMem_johnsonAvoidEmb_self {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ)
    (s : {s : Finset {v : V // v ≠ x₀} // s.card = k}) :
    x₀ ∉ (johnsonAvoidEmb x₀ k s).1 := by
  simp only [johnsonAvoidEmb_apply_val, Finset.mem_map, Function.Embedding.coe_subtype]
  rintro ⟨⟨v, hv⟩, -, heq⟩
  exact hv heq

/-- The range of `johnsonAvoidEmb x₀ k` consists of all `k`-subsets of `V` avoiding `x₀`. -/
theorem range_johnsonAvoidEmb {V : Type*} [DecidableEq V] (x₀ : V) (k : ℕ) :
    Set.range (johnsonAvoidEmb x₀ k) = {s : {s : Finset V // s.card = k} | x₀ ∉ s.1} := by
  ext s
  constructor
  · rintro ⟨u, rfl⟩
    exact notMem_johnsonAvoidEmb_self x₀ k u
  · intro hx₀
    let u₀ : Finset {v : V // v ≠ x₀} := s.1.subtype (· ≠ x₀)
    have hmap : u₀.map (Function.Embedding.subtype (· ≠ x₀)) = s.1 := by
      ext z
      simp only [u₀, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
      refine ⟨?_, fun hz ↦ ⟨⟨z, fun h ↦ hx₀ (h ▸ hz)⟩, hz, rfl⟩⟩
      rintro ⟨a, ha, heq⟩
      exact heq ▸ ha
    have hcard : u₀.card = k := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ≠ x₀)), hmap, s.2]
    exact ⟨⟨u₀, hcard⟩, Subtype.ext hmap⟩

/-- Induced subgraph embedding into `SimpleGraph.johnsonGraph V k` of `k`-subsets containing a
chosen pivot element `x₀ : V`, parameterized by `(k - 1)`-subsets of `{v : V // v ≠ x₀}`. -/
def johnsonContainEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.johnsonGraph {v : V // v ≠ x₀} (k - 1) ↪g SimpleGraph.johnsonGraph V k where
  toFun u :=
    ⟨insert x₀ (u.1.map (Function.Embedding.subtype (· ≠ x₀))), by
      have hx₀ : x₀ ∉ u.1.map (Function.Embedding.subtype (· ≠ x₀)) := by
        simp only [Finset.mem_map, Function.Embedding.coe_subtype]
        rintro ⟨⟨v, hv⟩, -, heq⟩
        exact hv heq
      rw [Finset.card_insert_of_notMem hx₀, Finset.card_map, u.2]
      omega⟩
  inj' u₁ u₂ h := by
    have hval : insert x₀ (u₁.1.map (Function.Embedding.subtype (· ≠ x₀))) =
        insert x₀ (u₂.1.map (Function.Embedding.subtype (· ≠ x₀))) :=
      congrArg Subtype.val h
    have hx₁ : x₀ ∉ u₁.1.map (Function.Embedding.subtype (· ≠ x₀)) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      rintro ⟨⟨v, hv⟩, -, heq⟩
      exact hv heq
    have hx₂ : x₀ ∉ u₂.1.map (Function.Embedding.subtype (· ≠ x₀)) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      rintro ⟨⟨v, hv⟩, -, heq⟩
      exact hv heq
    have hmap : u₁.1.map (Function.Embedding.subtype (· ≠ x₀)) =
        u₂.1.map (Function.Embedding.subtype (· ≠ x₀)) := by
      rw [← Finset.erase_insert hx₁, hval, Finset.erase_insert hx₂]
    exact Subtype.ext (Finset.map_injective (Function.Embedding.subtype (· ≠ x₀)) hmap)
  map_rel_iff' {u₁ u₂} := by
    let emb := Function.Embedding.subtype (· ≠ x₀)
    change (insert x₀ (u₁.1.map emb) ∩ insert x₀ (u₂.1.map emb)).card + 1 = k ↔
      (u₁.1 ∩ u₂.1).card + 1 = k - 1
    have hx : x₀ ∉ (u₁.1 ∩ u₂.1).map emb := by
      simp only [emb, Finset.mem_map, Function.Embedding.coe_subtype]
      rintro ⟨⟨v, hv⟩, -, heq⟩
      exact hv heq
    rw [← Finset.insert_inter_distrib, ← Finset.map_inter, Finset.card_insert_of_notMem hx,
      Finset.card_map]
    omega

/-- Definitional unfolding of `johnsonContainEmb` on vertices. -/
theorem johnsonContainEmb_def {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ} (hk : 1 ≤ k)
    (u : {u : Finset {v : V // v ≠ x₀} // u.card = k - 1}) :
    johnsonContainEmb x₀ hk u =
      ⟨insert x₀ (u.1.map (Function.Embedding.subtype (· ≠ x₀))),
        (johnsonContainEmb x₀ hk u).2⟩ :=
  rfl

/-- Underlying `Finset` of `johnsonContainEmb x₀ hk u`. -/
@[simp, grind =]
theorem johnsonContainEmb_apply_val {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ} (hk : 1 ≤ k)
    (u : {u : Finset {v : V // v ≠ x₀} // u.card = k - 1}) :
    (johnsonContainEmb x₀ hk u).1 = insert x₀ (u.1.map (Function.Embedding.subtype (· ≠ x₀))) :=
  rfl

/-- Images of `johnsonContainEmb x₀ hk` always contain the pivot `x₀`. -/
theorem mem_johnsonContainEmb_self {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ} (hk : 1 ≤ k)
    (u : {u : Finset {v : V // v ≠ x₀} // u.card = k - 1}) :
    x₀ ∈ (johnsonContainEmb x₀ hk u).1 := by
  simp

/-- The range of `johnsonContainEmb x₀ hk` consists of all `k`-subsets of `V` containing `x₀`. -/
theorem range_johnsonContainEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    Set.range (johnsonContainEmb x₀ hk) = {s : {s : Finset V // s.card = k} | x₀ ∈ s.1} := by
  ext s
  constructor
  · rintro ⟨u, rfl⟩
    exact mem_johnsonContainEmb_self x₀ hk u
  · intro hx₀
    let u₀ : Finset {v : V // v ≠ x₀} := (s.1.erase x₀).subtype (· ≠ x₀)
    have hmap : u₀.map (Function.Embedding.subtype (· ≠ x₀)) = s.1.erase x₀ := by
      ext z
      simp only [u₀, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
      refine ⟨?_, fun hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, hz, rfl⟩⟩
      rintro ⟨a, ha, heq⟩
      exact heq ▸ ha
    have hcard : u₀.card = k - 1 := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ≠ x₀)), hmap,
        Finset.card_erase_of_mem hx₀, s.2]
    refine ⟨⟨u₀, hcard⟩, Subtype.ext ?_⟩
    rw [johnsonContainEmb_apply_val, hmap, Finset.insert_erase hx₀]

/-- The ranges of `johnsonAvoidEmb` and `johnsonContainEmb` are disjoint. -/
theorem disjoint_range_johnsonAvoidEmb_containEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 1 ≤ k) :
    Disjoint (Set.range (johnsonAvoidEmb x₀ k)) (Set.range (johnsonContainEmb x₀ hk)) := by
  rw [range_johnsonAvoidEmb, range_johnsonContainEmb, Set.disjoint_left]
  exact fun _ hnot hmem ↦ hnot hmem

/-- Every vertex of `SimpleGraph.johnsonGraph V k` (`1 ≤ k`) lies in the range of either
`johnsonAvoidEmb x₀ k` or `johnsonContainEmb x₀ hk`. -/
theorem mem_range_johnsonAvoidEmb_or_containEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 1 ≤ k) (s : {s : Finset V // s.card = k}) :
    s ∈ Set.range (johnsonAvoidEmb x₀ k) ∨ s ∈ Set.range (johnsonContainEmb x₀ hk) := by
  rw [range_johnsonAvoidEmb, range_johnsonContainEmb]
  by_cases hx₀ : x₀ ∈ s.1
  · exact Or.inr hx₀
  · exact Or.inl hx₀

/-- The ranges of `johnsonAvoidEmb` and `johnsonContainEmb` cover all vertices of
`SimpleGraph.johnsonGraph V k` (`1 ≤ k`). -/
theorem range_johnsonAvoidEmb_union_containEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 1 ≤ k) :
    Set.range (johnsonAvoidEmb x₀ k) ∪ Set.range (johnsonContainEmb x₀ hk) = Set.univ :=
  Set.eq_univ_of_forall (mem_range_johnsonAvoidEmb_or_containEmb x₀ hk)

/-- Cross-adjacency characterization between `johnsonContainEmb` and `johnsonAvoidEmb`: a `k`-subset
`insert x₀ u` is adjacent in `SimpleGraph.johnsonGraph V k` to a `x₀`-avoiding `k`-subset `s` if
and only if `u.1 ⊆ s.1`. -/
theorem johnsonGraph_adj_containEmb_avoidEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 1 ≤ k) (u : {u : Finset {v : V // v ≠ x₀} // u.card = k - 1})
    (s : {s : Finset {v : V // v ≠ x₀} // s.card = k}) :
    (SimpleGraph.johnsonGraph V k).Adj (johnsonContainEmb x₀ hk u) (johnsonAvoidEmb x₀ k s) ↔
      u.1 ⊆ s.1 := by
  let emb := Function.Embedding.subtype (· ≠ x₀)
  rw [SimpleGraph.johnsonGraph_adj, johnsonContainEmb_apply_val, johnsonAvoidEmb_apply_val]
  have hx₀ : x₀ ∉ s.1.map emb := notMem_johnsonAvoidEmb_self x₀ k s
  have hinter : insert x₀ (u.1.map emb) ∩ s.1.map emb = (u.1 ∩ s.1).map emb := by
    rw [Finset.insert_inter_of_notMem hx₀, Finset.map_inter]
  rw [hinter, Finset.card_map]
  constructor
  · intro hcard
    have heq : u.1 ∩ s.1 = u.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [u.2]; omega)
    exact heq ▸ Finset.inter_subset_right
  · intro hsub
    rw [Finset.inter_eq_left.mpr hsub, u.2]
    omega

/-- Symmetric cross-adjacency characterization between `johnsonAvoidEmb` and `johnsonContainEmb`. -/
theorem johnsonGraph_adj_avoidEmb_containEmb {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 1 ≤ k) (s : {s : Finset {v : V // v ≠ x₀} // s.card = k})
    (u : {u : Finset {v : V // v ≠ x₀} // u.card = k - 1}) :
    (SimpleGraph.johnsonGraph V k).Adj (johnsonAvoidEmb x₀ k s) (johnsonContainEmb x₀ hk u) ↔
      u.1 ⊆ s.1 := by
  rw [SimpleGraph.adj_comm, johnsonGraph_adj_containEmb_avoidEmb]

end VertexPivot

/-! ### 2. Combinatorial Subset, Superset, and Cardinality Helpers -/

section CombinatorialHelpers

private def johnsonGraphCongrIso {V : Type*} [DecidableEq V] {r₁ r₂ : ℕ} (h : r₁ = r₂) :
    SimpleGraph.johnsonGraph V r₁ ≃g SimpleGraph.johnsonGraph V r₂ where
  toFun s := ⟨s.1, h ▸ s.2⟩
  invFun t := ⟨t.1, h.symm ▸ t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {s t} := by
    change (s.1 ∩ t.1).card + 1 = r₂ ↔ (s.1 ∩ t.1).card + 1 = r₁
    omega

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (x₀ : V) :
    Fintype.card {v : V // v ≠ x₀} = Fintype.card V - 1 := by
  let e : {v : V // v ≠ x₀} ≃ {v : V // v ∈ (Finset.univ : Finset V).erase x₀} :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩⟩
      invFun := fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x₀),
    Finset.card_univ]

private lemma le_choose_of_pos_of_lt :
    ∀ {m r : ℕ}, 1 ≤ r → r < m → m ≤ m.choose r
  | _, 0, hr, _ => absurd hr (by omega)
  | m, 1, _, _ => by simp
  | 0, _ + 2, _, hrm => absurd hrm (by omega)
  | m + 1, r + 2, _, hrm => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hrm) with rfl | hlt
    · rw [Nat.choose_succ_self_right]
    · rw [Nat.choose_succ_succ]
      have h1 : 1 ≤ m.choose (r + 1) := Nat.choose_pos (by omega)
      have h2 : m ≤ m.choose ((r + 1).succ) := le_choose_of_pos_of_lt (by omega) hlt
      omega

private lemma isHamiltonian_reverse {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) : p.reverse.IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support] at hp ⊢
  exact ⟨hp.1.reverse, fun w ↦ by simpa using hp.2 w⟩

/-- Given a `k`-subset `a` with `2 ≤ k` and a forbidden `(k - 1)`-subset `u₀`, there exists a
`(k - 1)`-subset `b ≠ u₀` with `b.1 ⊆ a.1`. -/
private lemma exists_pred_subset_ne {W : Type*} {k : ℕ} (hk : 2 ≤ k)
    (a : {s : Finset W // s.card = k}) (u₀ : {u : Finset W // u.card = k - 1}) :
    ∃ b : {u : Finset W // u.card = k - 1}, b ≠ u₀ ∧ b.1 ⊆ a.1 := by
  classical
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by rw [a.2]; omega)
  let b₁ : {u : Finset W // u.card = k - 1} :=
    ⟨a.1.erase j₁, by rw [Finset.card_erase_of_mem hj₁, a.2]⟩
  let b₂ : {u : Finset W // u.card = k - 1} :=
    ⟨a.1.erase j₂, by rw [Finset.card_erase_of_mem hj₂, a.2]⟩
  by_cases hb₁ : b₁ ≠ u₀
  · exact ⟨b₁, hb₁, Finset.erase_subset j₁ a.1⟩
  · push Not at hb₁
    refine ⟨b₂, fun hb₂ ↦ ?_, Finset.erase_subset j₂ a.1⟩
    have heq : a.1.erase j₁ = a.1.erase j₂ := congrArg Subtype.val (hb₁.trans hb₂.symm)
    have hmem : j₂ ∈ a.1.erase j₂ := heq ▸ Finset.mem_erase.mpr ⟨hjne.symm, hj₂⟩
    exact (Finset.notMem_erase j₂ a.1) hmem

/-- Given an edge `a ~ b` in `SimpleGraph.johnsonGraph W k` with `2 ≤ k`, erasing a common element
yields distinct `(k - 1)`-subsets `a' ≠ b'` with `a'.1 ⊆ a.1` and `b'.1 ⊆ b.1`. -/
private lemma exists_pred_pair_of_adj {W : Type*} [DecidableEq W] {k : ℕ} (hk : 2 ≤ k)
    {a b : {s : Finset W // s.card = k}} (hab : (SimpleGraph.johnsonGraph W k).Adj a b) :
    ∃ a' b' : {u : Finset W // u.card = k - 1}, a' ≠ b' ∧ a'.1 ⊆ a.1 ∧ b'.1 ⊆ b.1 := by
  have hcard : (a.1 ∩ b.1).card + 1 = k := (SimpleGraph.johnsonGraph_adj k a b).mp hab
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (a.1 ∩ b.1).card)
  obtain ⟨hja, hjb⟩ := Finset.mem_inter.mp hj
  let a' : {u : Finset W // u.card = k - 1} :=
    ⟨a.1.erase j, by rw [Finset.card_erase_of_mem hja, a.2]⟩
  let b' : {u : Finset W // u.card = k - 1} :=
    ⟨b.1.erase j, by rw [Finset.card_erase_of_mem hjb, b.2]⟩
  refine ⟨a', b', fun heq ↦ hab.ne (Subtype.ext ?_), Finset.erase_subset j a.1,
    Finset.erase_subset j b.1⟩
  have hval : a.1.erase j = b.1.erase j := congrArg Subtype.val heq
  rw [← Finset.insert_erase hja, ← Finset.insert_erase hjb, hval]

/-- Given a `(k - 1)`-subset `a` with `1 ≤ k` and `k + 1 ≤ Fintype.card W`, and a forbidden
`k`-subset `s₀`, there exists a `k`-subset `b ≠ s₀` with `a.1 ⊆ b.1`. -/
private lemma exists_succ_superset_ne {W : Type*} [Fintype W] {k : ℕ}
    (hk : 1 ≤ k) (hcard : k + 1 ≤ Fintype.card W) (a : {u : Finset W // u.card = k - 1})
    (s₀ : {s : Finset W // s.card = k}) :
    ∃ b : {s : Finset W // s.card = k}, b ≠ s₀ ∧ a.1 ⊆ b.1 := by
  classical
  have hc_card : 1 < (a.1ᶜ).card := by rw [Finset.card_compl, a.2]; omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp hc_card
  have hc₁' : c₁ ∉ a.1 := Finset.mem_compl.mp hc₁
  have hc₂' : c₂ ∉ a.1 := Finset.mem_compl.mp hc₂
  let b₁ : {s : Finset W // s.card = k} :=
    ⟨insert c₁ a.1, by rw [Finset.card_insert_of_notMem hc₁', a.2]; omega⟩
  let b₂ : {s : Finset W // s.card = k} :=
    ⟨insert c₂ a.1, by rw [Finset.card_insert_of_notMem hc₂', a.2]; omega⟩
  by_cases hb₁ : b₁ ≠ s₀
  · exact ⟨b₁, hb₁, Finset.subset_insert c₁ a.1⟩
  · push Not at hb₁
    refine ⟨b₂, fun hb₂ ↦ ?_, Finset.subset_insert c₂ a.1⟩
    have heq : insert c₁ a.1 = insert c₂ a.1 := congrArg Subtype.val (hb₁.trans hb₂.symm)
    have hmem : c₁ ∈ insert c₂ a.1 := heq ▸ Finset.mem_insert_self c₁ a.1
    rcases Finset.mem_insert.mp hmem with rfl | hca
    · exact hcne rfl
    · exact hc₁' hca

/-- Given an edge `a ~ b` in `SimpleGraph.johnsonGraph W (k - 1)` with `1 ≤ k` and
`k + 1 ≤ Fintype.card W`, inserting a common outside element yields distinct `k`-subsets `a' ≠ b'`
with `a.1 ⊆ a'.1` and `b.1 ⊆ b'.1`. -/
private lemma exists_succ_pair_of_adj {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    (hk : 1 ≤ k) (hcard : k + 1 ≤ Fintype.card W)
    {a b : {u : Finset W // u.card = k - 1}}
    (hab : (SimpleGraph.johnsonGraph W (k - 1)).Adj a b) :
    ∃ a' b' : {s : Finset W // s.card = k}, a' ≠ b' ∧ a.1 ⊆ a'.1 ∧ b.1 ⊆ b'.1 := by
  have hunion : (a.1 ∪ b.1).card = k := by
    have h := (SimpleGraph.johnsonGraph_adj_iff_card_union (k - 1) a b).mp hab
    omega
  have hc_pos : 0 < ((a.1 ∪ b.1)ᶜ).card := by
    rw [Finset.card_compl, hunion]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hc_pos
  have hc_not : c ∉ a.1 ∪ b.1 := Finset.mem_compl.mp hc
  have hca : c ∉ a.1 := fun h ↦ hc_not (Finset.mem_union_left b.1 h)
  have hcb : c ∉ b.1 := fun h ↦ hc_not (Finset.mem_union_right a.1 h)
  let a' : {s : Finset W // s.card = k} :=
    ⟨insert c a.1, by rw [Finset.card_insert_of_notMem hca, a.2]; omega⟩
  let b' : {s : Finset W // s.card = k} :=
    ⟨insert c b.1, by rw [Finset.card_insert_of_notMem hcb, b.2]; omega⟩
  refine ⟨a', b', fun heq ↦ hab.ne (Subtype.ext ?_), Finset.subset_insert c a.1,
    Finset.subset_insert c b.1⟩
  have hval : insert c a.1 = insert c b.1 := congrArg Subtype.val heq
  rw [← Finset.erase_insert hca, ← Finset.erase_insert hcb, hval]

end CombinatorialHelpers

/-! ### 3. Alspach's Hamilton-Connectedness Theorem for Johnson Graphs -/

section HamiltonConnected

private lemma isHamiltonConnected_johnsonGraph_aux.{u} (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (k : ℕ),
      Fintype.card V = n → k ≤ n → IsHamiltonConnected (SimpleGraph.johnsonGraph V k) := by
  refine Nat.strongRecOn n fun n ih V _ _ k hcard hk ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0
    have : Nonempty {s : Finset V // s.card = 0} := ⟨⟨∅, Finset.card_empty⟩⟩
    have : Subsingleton {s : Finset V // s.card = 0} :=
      ⟨fun s t ↦ Subtype.ext ((Finset.card_eq_zero.mp s.2).trans
        (Finset.card_eq_zero.mp t.2).symm)⟩
    exact isHamiltonConnected_of_subsingleton _
  · by_cases hkn : k = n
    · have hk_card : k = Fintype.card V := hkn.trans hcard.symm
      have : Nonempty {s : Finset V // s.card = k} :=
        ⟨⟨Finset.univ, Finset.card_univ.trans hk_card.symm⟩⟩
      have : Subsingleton {s : Finset V // s.card = k} :=
        ⟨fun s t ↦ Subtype.ext ((Finset.eq_univ_of_card s.1 (s.2.trans hk_card)).trans
          (Finset.eq_univ_of_card t.1 (t.2.trans hk_card)).symm)⟩
      exact isHamiltonConnected_of_subsingleton (SimpleGraph.johnsonGraph V k)
    · by_cases hk1 : k = 1
      · subst hk1
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        exact (isHamiltonConnected_iff_of_iso (SimpleGraph.johnsonGraphOneIsoTop V)).mpr
          isHamiltonConnected_top
      · by_cases hkn1 : k = n - 1
        · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          have hsub : Fintype.card V - k = 1 := by omega
          let iso := (SimpleGraph.johnsonGraphComplIso (V := V) (r := k) (by omega)).trans
            ((johnsonGraphCongrIso hsub).trans (SimpleGraph.johnsonGraphOneIsoTop V))
          exact (isHamiltonConnected_iff_of_iso iso).mpr isHamiltonConnected_top
        · have hk2 : 2 ≤ k := by omega
          have hkn2 : k + 2 ≤ n := by omega
          obtain ⟨x₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          let V' := {v : V // v ≠ x₀}
          have hcard' : Fintype.card V' = n - 1 := by rw [card_subtype_ne, hcard]
          have hX : IsHamiltonConnected (SimpleGraph.johnsonGraph V' k) :=
            ih (n - 1) (by omega) V' k hcard' (by omega)
          have hY : IsHamiltonConnected (SimpleGraph.johnsonGraph V' (k - 1)) :=
            ih (n - 1) (by omega) V' (k - 1) hcard' (by omega)
          let fX := johnsonAvoidEmb x₀ k
          let fY := johnsonContainEmb x₀ (by omega : 1 ≤ k)
          have hdisj := disjoint_range_johnsonAvoidEmb_containEmb x₀ (by omega : 1 ≤ k)
          have hcov := mem_range_johnsonAvoidEmb_or_containEmb x₀ (by omega : 1 ≤ k)
          have hcardX : 3 ≤ Fintype.card {s : Finset V' // s.card = k} := by
            rw [SimpleGraph.card_finset_card_eq, hcard']
            exact le_trans (by omega : 3 ≤ n - 1)
              (le_choose_of_pos_of_lt (by omega) (by omega))
          have hcross : ∀ (u₀ : {s : Finset V' // s.card = k})
              (v₀ : {u : Finset V' // u.card = k - 1}),
              ∃ p : (SimpleGraph.johnsonGraph V k).Walk (fX u₀) (fY v₀), p.IsHamiltonian := by
            intro u₀ v₀
            have herase :
                0 < ((Finset.univ : Finset {s : Finset V' // s.card = k}).erase u₀).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
              omega
            obtain ⟨a, ha⟩ := Finset.card_pos.mp herase
            have hau₀ : u₀ ≠ a := (Finset.mem_erase.mp ha).1.symm
            obtain ⟨a', ha'v₀, ha'sub⟩ := exists_pred_subset_ne hk2 a v₀
            obtain ⟨p₁, hp₁⟩ := hX.exists_isHamiltonian hau₀
            obtain ⟨p₂, hp₂⟩ := hY.exists_isHamiltonian ha'v₀
            have hadj : (SimpleGraph.johnsonGraph V k).Adj (fX a) (fY a') :=
              (johnsonGraph_adj_avoidEmb_containEmb x₀ (by omega) a a').mpr ha'sub
            exact ⟨_, isHamiltonian_bridge fX.toHom fY.toHom fX.injective fY.injective hdisj hcov
              hp₁ hp₂ hadj⟩
          obtain ⟨s₀⟩ := hX.nonempty
          refine isHamiltonConnected_iff.mpr ⟨⟨fX s₀⟩, fun u v huv ↦ ?_⟩
          rcases hcov u with ⟨u₀, rfl⟩ | ⟨u₀, rfl⟩ <;>
            rcases hcov v with ⟨v₀, rfl⟩ | ⟨v₀, rfl⟩
          · have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ huv (congrArg fX h)
            obtain ⟨p, hp⟩ := hX.exists_isHamiltonian hu₀v₀
            obtain ⟨a, b, hab, p₁, p₂, -, -, rfl⟩ := hasStepIn_univ_of_ne hu₀v₀ p
            obtain ⟨a', b', ha'b', ha'sub, hb'sub⟩ := exists_pred_pair_of_adj hk2 hab
            obtain ⟨r, hr⟩ := hY.exists_isHamiltonian ha'b'
            have ha : (SimpleGraph.johnsonGraph V k).Adj (fX a) (fY a') :=
              (johnsonGraph_adj_avoidEmb_containEmb x₀ (by omega) a a').mpr ha'sub
            have hb : (SimpleGraph.johnsonGraph V k).Adj (fY b') (fX b) :=
              (johnsonGraph_adj_containEmb_avoidEmb x₀ (by omega) b' b).mpr hb'sub
            exact ⟨_, isHamiltonian_splice fX.toHom fY.toHom fX.injective fY.injective hdisj hcov
              hp hr ha hb⟩
          · exact hcross u₀ v₀
          · obtain ⟨p, hp⟩ := hcross v₀ u₀
            exact ⟨p.reverse, isHamiltonian_reverse hp⟩
          · have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ huv (congrArg fY h)
            obtain ⟨p, hp⟩ := hY.exists_isHamiltonian hu₀v₀
            obtain ⟨a, b, hab, p₁, p₂, -, -, rfl⟩ := hasStepIn_univ_of_ne hu₀v₀ p
            obtain ⟨a', b', ha'b', hasub, hbsub⟩ :=
              exists_succ_pair_of_adj (by omega) (by omega) hab
            obtain ⟨r, hr⟩ := hX.exists_isHamiltonian ha'b'
            have ha : (SimpleGraph.johnsonGraph V k).Adj (fY a) (fX a') :=
              (johnsonGraph_adj_containEmb_avoidEmb x₀ (by omega) a a').mpr hasub
            have hb : (SimpleGraph.johnsonGraph V k).Adj (fX b') (fY b) :=
              (johnsonGraph_adj_avoidEmb_containEmb x₀ (by omega) b' b).mpr hbsub
            exact ⟨_, isHamiltonian_splice fY.toHom fX.toHom fY.injective fX.injective hdisj.symm
              (fun w ↦ (hcov w).symm) hp hr ha hb⟩

/-- Every finite Johnson graph `SimpleGraph.johnsonGraph V k` with `k ≤ Fintype.card V` is
Hamilton-connected (Alspach, 2013). -/
theorem isHamiltonConnected_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) : IsHamiltonConnected (SimpleGraph.johnsonGraph V k) :=
  isHamiltonConnected_johnsonGraph_aux (Fintype.card V) V k rfl hk

/-- Necessary and sufficient characterization of Hamilton-connectedness for finite Johnson graphs:
`SimpleGraph.johnsonGraph V k` is Hamilton-connected if and only if `k ≤ Fintype.card V`. -/
theorem isHamiltonConnected_johnsonGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} :
    IsHamiltonConnected (SimpleGraph.johnsonGraph V k) ↔ k ≤ Fintype.card V := by
  refine ⟨fun h ↦ ?_, isHamiltonConnected_johnsonGraph⟩
  obtain ⟨s⟩ := h.nonempty
  exact s.2 ▸ s.1.card_le_univ

/-- Specialization to `Fin n`: `SimpleGraph.johnsonGraph (Fin n) k` is Hamilton-connected whenever
`k ≤ n`. -/
theorem isHamiltonConnected_johnsonGraph_fin {n k : ℕ} (hk : k ≤ n) :
    IsHamiltonConnected (SimpleGraph.johnsonGraph (Fin n) k) :=
  isHamiltonConnected_johnsonGraph (by simpa using hk)

/-- Necessary and sufficient characterization on `Fin n`: `SimpleGraph.johnsonGraph (Fin n) k` is
Hamilton-connected if and only if `k ≤ n`. -/
theorem isHamiltonConnected_johnsonGraph_fin_iff {n k : ℕ} :
    IsHamiltonConnected (SimpleGraph.johnsonGraph (Fin n) k) ↔ k ≤ n := by
  simpa using isHamiltonConnected_johnsonGraph_iff (V := Fin n) (k := k)

end HamiltonConnected

/-! ### 4. Base Case $J(4, 2)$ via Distance-Transitivity and Explicit Path Covers -/

section BaseCaseFourTwo

private abbrev J42Vertex : Type := {s : Finset (Fin 4) // s.card = 2}

private def j42_01 : J42Vertex := ⟨{0, 1}, by decide⟩
private def j42_02 : J42Vertex := ⟨{0, 2}, by decide⟩
private def j42_03 : J42Vertex := ⟨{0, 3}, by decide⟩
private def j42_12 : J42Vertex := ⟨{1, 2}, by decide⟩
private def j42_13 : J42Vertex := ⟨{1, 3}, by decide⟩
private def j42_23 : J42Vertex := ⟨{2, 3}, by decide⟩

private lemma mem_j42_vertices (w : J42Vertex) :
    w = j42_01 ∨ w = j42_02 ∨ w = j42_03 ∨ w = j42_12 ∨ w = j42_13 ∨ w = j42_23 := by
  revert w
  decide

private def walk1_j42 {a b : J42Vertex}
    (h1 : (SimpleGraph.johnsonGraph (Fin 4) 2).Adj a b) :
    (SimpleGraph.johnsonGraph (Fin 4) 2).Walk a b :=
  SimpleGraph.Walk.cons h1 .nil

private def walk2_j42 {a b c : J42Vertex}
    (h1 : (SimpleGraph.johnsonGraph (Fin 4) 2).Adj a b)
    (h2 : (SimpleGraph.johnsonGraph (Fin 4) 2).Adj b c) :
    (SimpleGraph.johnsonGraph (Fin 4) 2).Walk a c :=
  SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)

private def walk3_j42 {a b c d : J42Vertex}
    (h1 : (SimpleGraph.johnsonGraph (Fin 4) 2).Adj a b)
    (h2 : (SimpleGraph.johnsonGraph (Fin 4) 2).Adj b c)
    (h3 : (SimpleGraph.johnsonGraph (Fin 4) 2).Adj c d) :
    (SimpleGraph.johnsonGraph (Fin 4) 2).Walk a d :=
  SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))

private lemma hasP2C_j42_of_walks {u v x y : J42Vertex}
    (p : (SimpleGraph.johnsonGraph (Fin 4) 2).Walk u v)
    (q : (SimpleGraph.johnsonGraph (Fin 4) 2).Walk x y)
    (hp : p.support.Nodup) (hq : q.support.Nodup) (hd : ∀ a ∈ p.support, a ∉ q.support)
    (hcov : ∀ w ∈ ({j42_01, j42_02, j42_03, j42_12, j42_13, j42_23} : Finset J42Vertex),
      w ∈ p.support ∨ w ∈ q.support) :
    HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) u v x y := by
  refine ⟨p, q, by rwa [SimpleGraph.Walk.isPath_def], by rwa [SimpleGraph.Walk.isPath_def],
    fun a ha ↦ hd a ha, fun w ↦ hcov w ?_⟩
  rcases mem_j42_vertices w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma hasP2C_j42_adj_base {x y : J42Vertex}
    (hq : IsDisjointTerminalQuadruple j42_01 j42_02 x y) :
    HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 x y := by
  rcases hq with ⟨-, h01x, h01y, h02x, h02y, hxy⟩
  have hx : x = j42_03 ∨ x = j42_12 ∨ x = j42_13 ∨ x = j42_23 := by
    rcases mem_j42_vertices x with rfl | rfl | h | h | h | h
    · exact (h01x rfl).elim
    · exact (h02x rfl).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hy : y = j42_03 ∨ y = j42_12 ∨ y = j42_13 ∨ y = j42_23 := by
    rcases mem_j42_vertices y with rfl | rfl | h | h | h | h
    · exact (h01y rfl).elim
    · exact (h02y rfl).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have p03_12 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 j42_03 j42_12 :=
    hasP2C_j42_of_walks (walk1_j42 (by decide))
      (walk3_j42 (b := j42_13) (c := j42_23) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p03_13 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 j42_03 j42_13 :=
    hasP2C_j42_of_walks
      (walk3_j42 (b := j42_12) (c := j42_23) (by decide) (by decide) (by decide))
      (walk1_j42 (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p03_23 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 j42_03 j42_23 :=
    hasP2C_j42_of_walks (walk2_j42 (b := j42_12) (by decide) (by decide))
      (walk2_j42 (b := j42_13) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p12_13 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 j42_12 j42_13 :=
    hasP2C_j42_of_walks (walk2_j42 (b := j42_03) (by decide) (by decide))
      (walk2_j42 (b := j42_23) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p12_23 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 j42_12 j42_23 :=
    hasP2C_j42_of_walks
      (walk3_j42 (b := j42_13) (c := j42_03) (by decide) (by decide) (by decide))
      (walk1_j42 (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p13_23 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_02 j42_13 j42_23 :=
    hasP2C_j42_of_walks (walk2_j42 (b := j42_03) (by decide) (by decide))
      (walk2_j42 (b := j42_12) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact p03_12
  · exact p03_13
  · exact p03_23
  · exact p03_12.symm_right
  · exact (hxy rfl).elim
  · exact p12_13
  · exact p12_23
  · exact p03_13.symm_right
  · exact p12_13.symm_right
  · exact (hxy rfl).elim
  · exact p13_23
  · exact p03_23.symm_right
  · exact p12_23.symm_right
  · exact p13_23.symm_right
  · exact (hxy rfl).elim

private lemma hasP2C_j42_disj_base {x y : J42Vertex}
    (hq : IsDisjointTerminalQuadruple j42_01 j42_23 x y) :
    HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 x y := by
  rcases hq with ⟨-, h01x, h01y, h23x, h23y, hxy⟩
  have hx : x = j42_02 ∨ x = j42_03 ∨ x = j42_12 ∨ x = j42_13 := by
    rcases mem_j42_vertices x with rfl | h | h | h | h | rfl
    · exact (h01x rfl).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (h23x rfl).elim
  have hy : y = j42_02 ∨ y = j42_03 ∨ y = j42_12 ∨ y = j42_13 := by
    rcases mem_j42_vertices y with rfl | h | h | h | h | rfl
    · exact (h01y rfl).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (h23y rfl).elim
  have p02_03 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 j42_02 j42_03 :=
    hasP2C_j42_of_walks
      (walk3_j42 (b := j42_12) (c := j42_13) (by decide) (by decide) (by decide))
      (walk1_j42 (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p02_12 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 j42_02 j42_12 :=
    hasP2C_j42_of_walks
      (walk3_j42 (b := j42_03) (c := j42_13) (by decide) (by decide) (by decide))
      (walk1_j42 (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p02_13 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 j42_02 j42_13 :=
    hasP2C_j42_of_walks (walk2_j42 (b := j42_12) (by decide) (by decide))
      (walk2_j42 (b := j42_03) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p03_12 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 j42_03 j42_12 :=
    hasP2C_j42_of_walks (walk2_j42 (b := j42_13) (by decide) (by decide))
      (walk2_j42 (b := j42_02) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p03_13 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 j42_03 j42_13 :=
    hasP2C_j42_of_walks
      (walk3_j42 (b := j42_02) (c := j42_12) (by decide) (by decide) (by decide))
      (walk1_j42 (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have p12_13 : HasP2C (SimpleGraph.johnsonGraph (Fin 4) 2) j42_01 j42_23 j42_12 j42_13 :=
    hasP2C_j42_of_walks
      (walk3_j42 (b := j42_02) (c := j42_03) (by decide) (by decide) (by decide))
      (walk1_j42 (by decide))
      (by decide) (by decide) (by decide) (by decide)
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact p02_03
  · exact p02_12
  · exact p02_13
  · exact p02_03.symm_right
  · exact (hxy rfl).elim
  · exact p03_12
  · exact p03_13
  · exact p02_12.symm_right
  · exact p03_12.symm_right
  · exact (hxy rfl).elim
  · exact p12_13
  · exact p02_13.symm_right
  · exact p03_13.symm_right
  · exact p12_13.symm_right
  · exact (hxy rfl).elim

/-- The octahedral Johnson graph `SimpleGraph.johnsonGraph (Fin 4) 2` is paired 2-coverable. -/
theorem isPairedTwoCoverable_johnsonGraph_fin_four_two :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph (Fin 4) 2) := by
  have hdt := SimpleGraph.isDistanceTransitive_johnsonGraph (V := Fin 4) (r := 2) (by decide)
  have hcard : 4 ≤ Fintype.card J42Vertex := by
    rw [SimpleGraph.card_finset_card_eq]
    decide
  refine isPairedTwoCoverable_iff_card.mpr ⟨hcard, fun u v x y hq ↦ ?_⟩
  have hle : (u.1 ∩ v.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
  have hlt : (u.1 ∩ v.1).card < 2 := by
    by_contra hge
    have heq : (u.1 ∩ v.1).card = 2 := by omega
    have hu : u.1 ∩ v.1 = u.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, u.2])
    have hv : u.1 ∩ v.1 = v.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq, v.2])
    exact hq.1 (Subtype.ext (hu.symm.trans hv))
  rcases (by omega : (u.1 ∩ v.1).card = 1 ∨ (u.1 ∩ v.1).card = 0) with hinter | hinter
  · have hed : (SimpleGraph.johnsonGraph (Fin 4) 2).edist u v =
        (SimpleGraph.johnsonGraph (Fin 4) 2).edist j42_01 j42_02 := by
      rw [SimpleGraph.edist_johnsonGraph, SimpleGraph.edist_johnsonGraph, hinter]
      decide
    obtain ⟨φ, hφu, hφv⟩ := hdt.2 hed
    have hq' : IsDisjointTerminalQuadruple j42_01 j42_02 (φ x) (φ y) := by
      rw [← hφu, ← hφv]
      simp only [isDisjointTerminalQuadruple_iff, φ.injective.ne_iff]
      exact hq
    exact (hasP2C_iff_of_iso φ).mpr (hφu ▸ hφv ▸ hasP2C_j42_adj_base hq')
  · have hed : (SimpleGraph.johnsonGraph (Fin 4) 2).edist u v =
        (SimpleGraph.johnsonGraph (Fin 4) 2).edist j42_01 j42_23 := by
      rw [SimpleGraph.edist_johnsonGraph, SimpleGraph.edist_johnsonGraph, hinter]
      decide
    obtain ⟨φ, hφu, hφv⟩ := hdt.2 hed
    have hq' : IsDisjointTerminalQuadruple j42_01 j42_23 (φ x) (φ y) := by
      rw [← hφu, ← hφv]
      simp only [isDisjointTerminalQuadruple_iff, φ.injective.ne_iff]
      exact hq
    exact (hasP2C_iff_of_iso φ).mpr (hφu ▸ hφv ▸ hasP2C_j42_disj_base hq')

end BaseCaseFourTwo

/-! ### 5. Paired 2-Coverability of Finite Johnson Graphs -/

section PairedTwoCoverable

private def endpointMult {V : Type*} [DecidableEq V] {k : ℕ}
    (u v x y : {s : Finset V // s.card = k}) (z : V) : ℕ :=
  (if z ∈ u.1 then 1 else 0) + (if z ∈ v.1 then 1 else 0) +
    (if z ∈ x.1 then 1 else 0) + (if z ∈ y.1 then 1 else 0)

private lemma sum_endpointMult {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (u v x y : {s : Finset V // s.card = k}) :
    ∑ z : V, endpointMult u v x y z = 4 * k := by
  have h1 (s : {s : Finset V // s.card = k}) :
      (∑ z : V, if z ∈ s.1 then 1 else 0) = k := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, s.2]
  simp only [endpointMult, Finset.sum_add_distrib, h1]
  omega

private lemma card_sub_two_le_card_erase_erase {α : Type*} [DecidableEq α] (t : Finset α)
    (z₁ z₂ : α) : t.card - 2 ≤ ((t.erase z₁).erase z₂).card := by
  have h₁ : t.card - 1 ≤ (t.erase z₁).card := Finset.pred_card_le_card_erase
  have h₂ : (t.erase z₁).card - 1 ≤ ((t.erase z₁).erase z₂).card := Finset.pred_card_le_card_erase
  omega

/-- All four terminals contain the pivot `p₀` (multiplicity `4`). -/
private lemma hasP2C_johnson_all_contain {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : 2 * k ≤ Fintype.card V) (p₀ : V)
    (hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : p₀ ∈ u.1) (hv : p₀ ∈ v.1) (hx : p₀ ∈ x.1) (hy : p₀ ∈ y.1) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk_pos : 1 ≤ k := by omega
  let fX := johnsonAvoidEmb p₀ k
  let fY := johnsonContainEmb p₀ hk_pos
  obtain ⟨u₀, rfl⟩ : u ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨v₀, rfl⟩ : v ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨x₀, rfl⟩ : x ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  have hq₀ : IsDisjointTerminalQuadruple u₀ v₀ x₀ y₀ := by
    simp only [isDisjointTerminalQuadruple_iff, fY.injective.ne_iff] at hq
    exact hq
  obtain ⟨p, q, hpq⟩ := hY.2 hq₀
  obtain ⟨a, b, hab, p₁, p₂, -, -, rfl⟩ := hasStepIn_univ_of_ne hq₀.1 p
  have hcard' : k + 1 ≤ Fintype.card {z : V // z ≠ p₀} := by
    rw [card_subtype_ne]
    omega
  obtain ⟨a', b', ha'b', hasub, hbsub⟩ := exists_succ_pair_of_adj hk_pos hcard' hab
  have hX_ham : IsHamiltonConnected (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k) :=
    isHamiltonConnected_johnsonGraph (by omega)
  obtain ⟨r, hr⟩ := hX_ham.exists_isHamiltonian ha'b'
  have ha : (SimpleGraph.johnsonGraph V k).Adj (fY a) (fX a') :=
    (johnsonGraph_adj_containEmb_avoidEmb p₀ hk_pos a a').mpr hasub
  have hb : (SimpleGraph.johnsonGraph V k).Adj (fX b') (fY b) :=
    (johnsonGraph_adj_avoidEmb_containEmb p₀ hk_pos b' b).mpr hbsub
  exact hasP2C_splice_hamiltonian fY.toHom fX.toHom fY.injective fX.injective
    (disjoint_range_johnsonAvoidEmb_containEmb p₀ hk_pos).symm
    (fun w ↦ (mem_range_johnsonAvoidEmb_or_containEmb p₀ hk_pos w).symm) hpq hr ha hb

/-- None of the four terminals contain the pivot `p₀` (multiplicity `0`). -/
private lemma hasP2C_johnson_all_avoid {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : 2 * k ≤ Fintype.card V) (p₀ : V)
    (hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : p₀ ∉ u.1) (hv : p₀ ∉ v.1) (hx : p₀ ∉ x.1) (hy : p₀ ∉ y.1) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk_pos : 1 ≤ k := by omega
  let fX := johnsonAvoidEmb p₀ k
  let fY := johnsonContainEmb p₀ hk_pos
  obtain ⟨u₀, rfl⟩ : u ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨v₀, rfl⟩ : v ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨x₀, rfl⟩ : x ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  have hq₀ : IsDisjointTerminalQuadruple u₀ v₀ x₀ y₀ := by
    simp only [isDisjointTerminalQuadruple_iff, fX.injective.ne_iff] at hq
    exact hq
  obtain ⟨p, q, hpq⟩ := hX.2 hq₀
  obtain ⟨a, b, hab, p₁, p₂, -, -, rfl⟩ := hasStepIn_univ_of_ne hq₀.1 p
  obtain ⟨a', b', ha'b', ha'sub, hb'sub⟩ := exists_pred_pair_of_adj hk₁ hab
  have hY_ham : IsHamiltonConnected (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)) :=
    isHamiltonConnected_johnsonGraph (by rw [card_subtype_ne]; omega)
  obtain ⟨r, hr⟩ := hY_ham.exists_isHamiltonian ha'b'
  have ha : (SimpleGraph.johnsonGraph V k).Adj (fX a) (fY a') :=
    (johnsonGraph_adj_avoidEmb_containEmb p₀ hk_pos a a').mpr ha'sub
  have hb : (SimpleGraph.johnsonGraph V k).Adj (fY b') (fX b) :=
    (johnsonGraph_adj_containEmb_avoidEmb p₀ hk_pos b' b).mpr hb'sub
  exact hasP2C_splice_hamiltonian fX.toHom fY.toHom fX.injective fY.injective
    (disjoint_range_johnsonAvoidEmb_containEmb p₀ hk_pos)
    (mem_range_johnsonAvoidEmb_or_containEmb p₀ hk_pos) hpq hr ha hb

/-- Only `u` contains the pivot `p₀`, while `v, x, y` avoid `p₀`. -/
private lemma hasP2C_johnson_only_u_contain {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : 2 * k ≤ Fintype.card V) (p₀ : V)
    (hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : p₀ ∈ u.1) (hv : p₀ ∉ v.1) (hx : p₀ ∉ x.1) (hy : p₀ ∉ y.1) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk_pos : 1 ≤ k := by omega
  let V' := {z : V // z ≠ p₀}
  let fX := johnsonAvoidEmb p₀ k
  let fY := johnsonContainEmb p₀ hk_pos
  obtain ⟨u₀, rfl⟩ : u ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨v₀, rfl⟩ : v ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨x₀, rfl⟩ : x ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  have hvx : v₀ ≠ x₀ := fX.injective.ne_iff.mp hq.2.2.2.1
  have hvy : v₀ ≠ y₀ := fX.injective.ne_iff.mp hq.2.2.2.2.1
  have hxy : x₀ ≠ y₀ := fX.injective.ne_iff.mp hq.2.2.2.2.2
  have hcardX : 4 ≤ Fintype.card {s : Finset V' // s.card = k} :=
    (isPairedTwoCoverable_iff_card.mp hX).1
  let cand : Finset {s : Finset V' // s.card = k} :=
    (((Finset.univ : Finset {s : Finset V' // s.card = k}).erase v₀).erase x₀).erase y₀
  have hcand_pos : 0 < cand.card := by
    have h1 := Finset.pred_card_le_card_erase (s := ((Finset.univ.erase v₀).erase x₀)) (a := y₀)
    have h2 := card_sub_two_le_card_erase_erase
      (Finset.univ : Finset {s : Finset V' // s.card = k}) v₀ x₀
    rw [Finset.card_univ] at h2
    dsimp only [cand]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcand_pos
  simp only [cand, Finset.mem_erase, Finset.mem_univ, and_true] at ha
  have hqa : IsDisjointTerminalQuadruple a v₀ x₀ y₀ :=
    ⟨ha.2.2, ha.2.1, ha.1, hvx, hvy, hxy⟩
  obtain ⟨b, hbu₀, hbsub⟩ := exists_pred_subset_ne hk₁ a u₀
  have hY_ham : IsHamiltonConnected (SimpleGraph.johnsonGraph V' (k - 1)) :=
    isHamiltonConnected_johnsonGraph (by rw [card_subtype_ne]; omega)
  obtain ⟨r, hr⟩ := hY_ham.exists_isHamiltonian hbu₀.symm
  have hadj : (SimpleGraph.johnsonGraph V k).Adj (fY b) (fX a) :=
    (johnsonGraph_adj_containEmb_avoidEmb p₀ hk_pos b a).mpr hbsub
  exact hasP2C_bridge_one fX.toHom fY.toHom fX.injective fY.injective
    (disjoint_range_johnsonAvoidEmb_containEmb p₀ hk_pos)
    (mem_range_johnsonAvoidEmb_or_containEmb p₀ hk_pos) (hX.2 hqa) hr hadj

/-- Only `u` avoids the pivot `p₀`, while `v, x, y` contain `p₀`. -/
private lemma hasP2C_johnson_only_u_avoid {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : 2 * k ≤ Fintype.card V) (p₀ : V)
    (hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : p₀ ∉ u.1) (hv : p₀ ∈ v.1) (hx : p₀ ∈ x.1) (hy : p₀ ∈ y.1) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk_pos : 1 ≤ k := by omega
  let V' := {z : V // z ≠ p₀}
  let fX := johnsonAvoidEmb p₀ k
  let fY := johnsonContainEmb p₀ hk_pos
  obtain ⟨u₀, rfl⟩ : u ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨v₀, rfl⟩ : v ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨x₀, rfl⟩ : x ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  have hvx : v₀ ≠ x₀ := fY.injective.ne_iff.mp hq.2.2.2.1
  have hvy : v₀ ≠ y₀ := fY.injective.ne_iff.mp hq.2.2.2.2.1
  have hxy : x₀ ≠ y₀ := fY.injective.ne_iff.mp hq.2.2.2.2.2
  have hcardY : 4 ≤ Fintype.card {t : Finset V' // t.card = k - 1} :=
    (isPairedTwoCoverable_iff_card.mp hY).1
  let cand : Finset {t : Finset V' // t.card = k - 1} :=
    (((Finset.univ : Finset {t : Finset V' // t.card = k - 1}).erase v₀).erase x₀).erase y₀
  have hcand_pos : 0 < cand.card := by
    have h1 := Finset.pred_card_le_card_erase (s := ((Finset.univ.erase v₀).erase x₀)) (a := y₀)
    have h2 := card_sub_two_le_card_erase_erase
      (Finset.univ : Finset {t : Finset V' // t.card = k - 1}) v₀ x₀
    rw [Finset.card_univ] at h2
    dsimp only [cand]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcand_pos
  simp only [cand, Finset.mem_erase, Finset.mem_univ, and_true] at ha
  have hqa : IsDisjointTerminalQuadruple a v₀ x₀ y₀ :=
    ⟨ha.2.2, ha.2.1, ha.1, hvx, hvy, hxy⟩
  have hcard' : k + 1 ≤ Fintype.card V' := by rw [card_subtype_ne]; omega
  obtain ⟨b, hbu₀, hbsub⟩ := exists_succ_superset_ne hk_pos hcard' a u₀
  have hX_ham : IsHamiltonConnected (SimpleGraph.johnsonGraph V' k) :=
    isHamiltonConnected_johnsonGraph (by omega)
  obtain ⟨r, hr⟩ := hX_ham.exists_isHamiltonian hbu₀.symm
  have hadj : (SimpleGraph.johnsonGraph V k).Adj (fX b) (fY a) :=
    (johnsonGraph_adj_avoidEmb_containEmb p₀ hk_pos b a).mpr hbsub
  exact hasP2C_bridge_one fY.toHom fX.toHom fY.injective fX.injective
    (disjoint_range_johnsonAvoidEmb_containEmb p₀ hk_pos).symm
    (fun w ↦ (mem_range_johnsonAvoidEmb_or_containEmb p₀ hk_pos w).symm) (hY.2 hqa) hr hadj

/-- Unified unbalanced-pivot handler covering multiplicities `0`, `1`, `3`, and `4`. -/
private lemma hasP2C_johnson_unbalanced_pivot {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : 2 * k ≤ Fintype.card V) (p₀ : V)
    (hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k))
    (hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hp₀ : endpointMult u v x y p₀ ≠ 2) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  by_cases hu : p₀ ∈ u.1 <;> by_cases hv : p₀ ∈ v.1 <;>
    by_cases hx : p₀ ∈ x.1 <;> by_cases hy : p₀ ∈ y.1
  · exact hasP2C_johnson_all_contain hk₁ hk₂ p₀ hY hq hu hv hx hy
  · exact (hasP2C_johnson_only_u_avoid hk₁ hk₂ p₀ hY hq.swap.symm_left
      hy hx hu hv).symm_left.swap
  · exact (hasP2C_johnson_only_u_avoid hk₁ hk₂ p₀ hY hq.swap hx hy hu hv).swap
  · exact absurd (by simp [endpointMult, hu, hv, hx, hy]) hp₀
  · exact (hasP2C_johnson_only_u_avoid hk₁ hk₂ p₀ hY hq.symm_left hv hu hx hy).symm_left
  · exact absurd (by simp [endpointMult, hu, hv, hx, hy]) hp₀
  · exact absurd (by simp [endpointMult, hu, hv, hx, hy]) hp₀
  · exact hasP2C_johnson_only_u_contain hk₁ hk₂ p₀ hX hq hu hv hx hy
  · exact hasP2C_johnson_only_u_avoid hk₁ hk₂ p₀ hY hq hu hv hx hy
  · exact absurd (by simp [endpointMult, hu, hv, hx, hy]) hp₀
  · exact absurd (by simp [endpointMult, hu, hv, hx, hy]) hp₀
  · exact (hasP2C_johnson_only_u_contain hk₁ hk₂ p₀ hX hq.symm_left hv hu hx hy).symm_left
  · exact absurd (by simp [endpointMult, hu, hv, hx, hy]) hp₀
  · exact (hasP2C_johnson_only_u_contain hk₁ hk₂ p₀ hX hq.swap hx hy hu hv).swap
  · exact (hasP2C_johnson_only_u_contain hk₁ hk₂ p₀ hX hq.swap.symm_left
      hy hx hu hv).symm_left.swap
  · exact hasP2C_johnson_all_avoid hk₁ hk₂ p₀ hX hq hu hv hx hy

/-- Paired terminals sit in opposite pivot parts: `u, v` contain `p₀` and `x, y` avoid `p₀`. -/
private lemma hasP2C_johnson_two_same_pair {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : 2 * k ≤ Fintype.card V) (p₀ : V)
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : p₀ ∈ u.1) (hv : p₀ ∈ v.1) (hx : p₀ ∉ x.1) (hy : p₀ ∉ y.1) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk_pos : 1 ≤ k := by omega
  let V' := {z : V // z ≠ p₀}
  let fX := johnsonAvoidEmb p₀ k
  let fY := johnsonContainEmb p₀ hk_pos
  obtain ⟨u₀, rfl⟩ : u ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨v₀, rfl⟩ : v ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨x₀, rfl⟩ : x ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  have huv₀ : u₀ ≠ v₀ := fY.injective.ne_iff.mp hq.1
  have hxy₀ : x₀ ≠ y₀ := fX.injective.ne_iff.mp hq.2.2.2.2.2
  have hX_ham : IsHamiltonConnected (SimpleGraph.johnsonGraph V' k) :=
    isHamiltonConnected_johnsonGraph (by rw [card_subtype_ne]; omega)
  have hY_ham : IsHamiltonConnected (SimpleGraph.johnsonGraph V' (k - 1)) :=
    isHamiltonConnected_johnsonGraph (by rw [card_subtype_ne]; omega)
  obtain ⟨p, hp⟩ := hY_ham.exists_isHamiltonian huv₀
  obtain ⟨q, hq_ham⟩ := hX_ham.exists_isHamiltonian hxy₀
  exact hasP2C_of_two_hamiltonian fY.toHom fX.toHom fY.injective fX.injective
    (disjoint_range_johnsonAvoidEmb_containEmb p₀ hk_pos).symm
    (fun w ↦ (mem_range_johnsonAvoidEmb_or_containEmb p₀ hk_pos w).symm) hp hq_ham

/-- Split-pair multiplicity-`2` subcase when `Fintype.card V = 2 * k` and `3 ≤ k`: `u, x` avoid
`p₀` while `v, y` contain `p₀`. -/
private lemma hasP2C_johnson_two_split_pairs {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₃ : 3 ≤ k) (hcard : Fintype.card V = 2 * k) (p₀ : V)
    (hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k))
    (hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : p₀ ∉ u.1) (hv : p₀ ∈ v.1) (hx : p₀ ∉ x.1) (hy : p₀ ∈ y.1) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk_pos : 1 ≤ k := by omega
  let V' := {z : V // z ≠ p₀}
  have hcard' : Fintype.card V' = 2 * k - 1 := by rw [card_subtype_ne, hcard]
  let fX := johnsonAvoidEmb p₀ k
  let fY := johnsonContainEmb p₀ hk_pos
  obtain ⟨u₀, rfl⟩ : u ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨v₀, rfl⟩ : v ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  obtain ⟨x₀, rfl⟩ : x ∈ Set.range fX := by rwa [range_johnsonAvoidEmb]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range fY := by rwa [range_johnsonContainEmb]
  have hux₀ : u₀ ≠ x₀ := fX.injective.ne_iff.mp hq.2.1
  have hvy₀ : v₀ ≠ y₀ := fY.injective.ne_iff.mp hq.2.2.2.2.1
  have hcardY : 4 ≤ Fintype.card {t : Finset V' // t.card = k - 1} :=
    (isPairedTwoCoverable_iff_card.mp hY).1
  let remY : Finset {t : Finset V' // t.card = k - 1} :=
    ((Finset.univ : Finset {t : Finset V' // t.card = k - 1}).erase v₀).erase y₀
  have hremY : 1 < remY.card := by
    have h2 := card_sub_two_le_card_erase_erase
      (Finset.univ : Finset {t : Finset V' // t.card = k - 1}) v₀ y₀
    rw [Finset.card_univ] at h2
    dsimp only [remY]
    omega
  obtain ⟨a, ha_mem, b, hb_mem, hab_ne⟩ := Finset.one_lt_card.mp hremY
  simp only [remY, Finset.mem_erase, Finset.mem_univ, and_true] at ha_mem hb_mem
  have hqY : IsDisjointTerminalQuadruple a v₀ b y₀ :=
    ⟨ha_mem.2, hab_ne, ha_mem.1, hb_mem.2.symm, hvy₀, hb_mem.1⟩
  let insEmb (t : {t : Finset V' // t.card = k - 1}) :
      {c : V' // c ∈ t.1ᶜ} ↪ {s : Finset V' // s.card = k} :=
    { toFun := fun c ↦
        ⟨insert c.1 t.1, by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp c.2), t.2]
          omega⟩
      inj' := fun c₁ c₂ h ↦ by
        have hval : insert c₁.1 t.1 = insert c₂.1 t.1 := congrArg Subtype.val h
        have hc₁ : c₁.1 ∈ insert c₂.1 t.1 := hval ▸ Finset.mem_insert_self c₁.1 t.1
        rcases Finset.mem_insert.mp hc₁ with heq | hmem
        · exact Subtype.ext heq
        · exact ((Finset.mem_compl.mp c₁.2) hmem).elim }
  let Na : Finset {s : Finset V' // s.card = k} := (a.1ᶜ).attach.map (insEmb a)
  let Nb : Finset {s : Finset V' // s.card = k} := (b.1ᶜ).attach.map (insEmb b)
  have hNa_card : Na.card = k := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_compl, hcard', a.2]
    omega
  have hNb_card : Nb.card = k := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_compl, hcard', b.2]
    omega
  have hNa_sub {s : {s : Finset V' // s.card = k}} (hs : s ∈ Na) : a.1 ⊆ s.1 := by
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.subset_insert c.1 a.1
  have hNb_sub {s : {s : Finset V' // s.card = k}} (hs : s ∈ Nb) : b.1 ⊆ s.1 := by
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.subset_insert c.1 b.1
  have hcard_ab : k ≤ (a.1 ∪ b.1).card := by
    have hnot : ¬ b.1 ⊆ a.1 := fun hba ↦
      hab_ne (Subtype.ext (Finset.eq_of_subset_of_card_le hba (by rw [a.2, b.2])).symm)
    have hss : a.1 ⊂ a.1 ∪ b.1 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
        fun heq ↦ hnot (heq ▸ Finset.subset_union_right)⟩
    have hlt := Finset.card_lt_card hss
    rw [a.2] at hlt
    omega
  have hinter_le : (Na ∩ Nb).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have hub₁ : a.1 ∪ b.1 ⊆ s₁.1 :=
      Finset.union_subset (hNa_sub (Finset.mem_inter.mp hs₁).1)
        (hNb_sub (Finset.mem_inter.mp hs₁).2)
    have hub₂ : a.1 ∪ b.1 ⊆ s₂.1 :=
      Finset.union_subset (hNa_sub (Finset.mem_inter.mp hs₂).1)
        (hNb_sub (Finset.mem_inter.mp hs₂).2)
    have heq₁ : a.1 ∪ b.1 = s₁.1 :=
      Finset.eq_of_subset_of_card_le hub₁ (by rw [s₁.2]; exact hcard_ab)
    have heq₂ : a.1 ∪ b.1 = s₂.1 :=
      Finset.eq_of_subset_of_card_le hub₂ (by rw [s₂.2]; exact hcard_ab)
    exact Subtype.ext (heq₁.symm.trans heq₂)
  have hunion_card : 2 * k - 1 ≤ (Na ∪ Nb).card := by
    have hui := Finset.card_union_add_card_inter Na Nb
    rw [hNa_card, hNb_card] at hui
    omega
  let S₁ := (Na.erase u₀).erase x₀
  let S₂ := (Nb.erase u₀).erase x₀
  have hS₁ : 1 ≤ S₁.card := by
    have h := card_sub_two_le_card_erase_erase Na u₀ x₀
    rw [hNa_card] at h
    dsimp only [S₁]
    omega
  have hS₂ : 1 ≤ S₂.card := by
    have h := card_sub_two_le_card_erase_erase Nb u₀ x₀
    rw [hNb_card] at h
    dsimp only [S₂]
    omega
  have hS₁₂ : 2 ≤ (S₁ ∪ S₂).card := by
    have hsub : ((Na ∪ Nb).erase u₀).erase x₀ ⊆ S₁ ∪ S₂ := by
      intro w hw
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_erase] at hw ⊢
      tauto
    have hle := Finset.card_le_card hsub
    have h := card_sub_two_le_card_erase_erase (Na ∪ Nb) u₀ x₀
    omega
  obtain ⟨a', ha'S₁, b', hb'S₂, ha'b'⟩ := exists_ne_mem_of_card hS₁ hS₂ hS₁₂
  simp only [S₁, S₂, Finset.mem_erase] at ha'S₁ hb'S₂
  have hqX : IsDisjointTerminalQuadruple u₀ a' x₀ b' :=
    ⟨ha'S₁.2.1.symm, hux₀, hb'S₂.2.1.symm, ha'S₁.1, ha'b', hb'S₂.1.symm⟩
  have ha : (SimpleGraph.johnsonGraph V k).Adj (fX a') (fY a) :=
    (johnsonGraph_adj_avoidEmb_containEmb p₀ hk_pos a' a).mpr (hNa_sub ha'S₁.2.2)
  have hb : (SimpleGraph.johnsonGraph V k).Adj (fX b') (fY b) :=
    (johnsonGraph_adj_avoidEmb_containEmb p₀ hk_pos b' b).mpr (hNb_sub hb'S₂.2.2)
  exact hasP2C_cross_bridge fX.toHom fY.toHom fX.injective fY.injective
    (disjoint_range_johnsonAvoidEmb_containEmb p₀ hk_pos)
    (mem_range_johnsonAvoidEmb_or_containEmb p₀ hk_pos) (hX.2 hqX) (hY.2 hqY) ha hb

/-- Balanced multiplicity-`2` case (`Fintype.card V = 2 * k`, `3 ≤ k`, `endpointMult = 2`). -/
private lemma hasP2C_johnson_mult_two_balanced {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₃ : 3 ≤ k) (hcard : Fintype.card V = 2 * k) (p₀ : V)
    (hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k))
    (hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)))
    {u v x y : {s : Finset V // s.card = k}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hm : endpointMult u v x y p₀ = 2) :
    HasP2C (SimpleGraph.johnsonGraph V k) u v x y := by
  have hk₁ : 2 ≤ k := by omega
  have hk₂ : 2 * k ≤ Fintype.card V := by omega
  dsimp only [endpointMult] at hm
  by_cases hu : p₀ ∈ u.1 <;> by_cases hv : p₀ ∈ v.1 <;>
    by_cases hx : p₀ ∈ x.1 <;> by_cases hy : p₀ ∈ y.1 <;>
    simp only [hu, hv, hx, hy, ↓reduceIte] at hm
  any_goals omega
  · exact hasP2C_johnson_two_same_pair hk₁ hk₂ p₀ hq hu hv hx hy
  · exact (hasP2C_johnson_two_split_pairs hk₃ hcard p₀ hX hY
      hq.symm_left.symm_right hv hu hy hx).symm_right.symm_left
  · exact (hasP2C_johnson_two_split_pairs hk₃ hcard p₀ hX hY hq.symm_left hv hu hx hy).symm_left
  · exact (hasP2C_johnson_two_split_pairs hk₃ hcard p₀ hX hY hq.symm_right hu hv hy hx).symm_right
  · exact hasP2C_johnson_two_split_pairs hk₃ hcard p₀ hX hY hq hu hv hx hy
  · exact (hasP2C_johnson_two_same_pair hk₁ hk₂ p₀ hq.swap hx hy hu hv).swap

private lemma isPairedTwoCoverable_johnsonGraph_aux.{u} (s : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (k : ℕ),
      Fintype.card V + k = s → 4 ≤ Fintype.card V → 1 ≤ k → k < Fintype.card V →
        IsPairedTwoCoverable (SimpleGraph.johnsonGraph V k) := by
  refine Nat.strongRecOn s fun s ih V _ _ k hs hn hk₁ hk₂ ↦ ?_
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    exact (isPairedTwoCoverable_iff_of_iso (SimpleGraph.johnsonGraphOneIsoTop V)).mpr
      (isPairedTwoCoverable_top_of_card hn)
  · rcases lt_or_ge (Fintype.card V) (2 * k) with hlt2k | hge2k
    · have hc_rec : IsPairedTwoCoverable (SimpleGraph.johnsonGraph V (Fintype.card V - k)) :=
        ih (Fintype.card V + (Fintype.card V - k)) (by omega) V (Fintype.card V - k) rfl hn
          (by omega) (by omega)
      exact (isPairedTwoCoverable_iff_of_iso
        (SimpleGraph.johnsonGraphComplIso (le_of_lt hk₂))).mpr hc_rec
    · have hk2 : 2 ≤ k := by omega
      by_cases hn4 : Fintype.card V = 4
      · have hk_eq2 : k = 2 := by omega
        have hcard_eq : Fintype.card V = Fintype.card (Fin 4) := by simp [hn4]
        let iso := (johnsonGraphCongrIso hk_eq2).trans
          (SimpleGraph.johnsonGraphIso (Fintype.equivOfCardEq hcard_eq) 2)
        exact (isPairedTwoCoverable_iff_of_iso iso).mpr
          isPairedTwoCoverable_johnsonGraph_fin_four_two
      · have hn5 : 5 ≤ Fintype.card V := by omega
        have hcard_ge4 : 4 ≤ Fintype.card {s : Finset V // s.card = k} := by
          rw [SimpleGraph.card_finset_card_eq]
          exact le_trans hn (le_choose_of_pos_of_lt hk₁ hk₂)
        refine isPairedTwoCoverable_iff_card.mpr ⟨hcard_ge4, fun u v x y hq ↦ ?_⟩
        by_cases hex : ∃ p₀ : V, endpointMult u v x y p₀ ≠ 2
        · obtain ⟨p₀, hp₀⟩ := hex
          have hcard' : Fintype.card {z : V // z ≠ p₀} = Fintype.card V - 1 := card_subtype_ne p₀
          have hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k) :=
            ih (Fintype.card {z : V // z ≠ p₀} + k) (by omega) {z : V // z ≠ p₀} k rfl (by omega)
              hk₁ (by omega)
          have hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)) :=
            ih (Fintype.card {z : V // z ≠ p₀} + (k - 1)) (by omega) {z : V // z ≠ p₀} (k - 1) rfl
              (by omega) (by omega) (by omega)
          exact hasP2C_johnson_unbalanced_pivot hk2 hge2k p₀ hX hY hq hp₀
        · push Not at hex
          have hsum := sum_endpointMult u v x y
          have hsum2 : ∑ z : V, endpointMult u v x y z = 2 * Fintype.card V := by
            simp only [hex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
            omega
          have hcard_2k : Fintype.card V = 2 * k := by omega
          have hk3 : 3 ≤ k := by omega
          obtain ⟨p₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          have hcard' : Fintype.card {z : V // z ≠ p₀} = Fintype.card V - 1 := card_subtype_ne p₀
          have hX : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} k) :=
            ih (Fintype.card {z : V // z ≠ p₀} + k) (by omega) {z : V // z ≠ p₀} k rfl (by omega)
              hk₁ (by omega)
          have hY : IsPairedTwoCoverable (SimpleGraph.johnsonGraph {z : V // z ≠ p₀} (k - 1)) :=
            ih (Fintype.card {z : V // z ≠ p₀} + (k - 1)) (by omega) {z : V // z ≠ p₀} (k - 1) rfl
              (by omega) (by omega) (by omega)
          exact hasP2C_johnson_mult_two_balanced hk3 hcard_2k p₀ hX hY hq (hex p₀)

/-- Every finite Johnson graph `SimpleGraph.johnsonGraph V k` with `4 ≤ Fintype.card V`, `1 ≤ k`,
and `k < Fintype.card V` is paired 2-coverable. -/
theorem isPairedTwoCoverable_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hn : 4 ≤ Fintype.card V) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card V) :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph V k) :=
  isPairedTwoCoverable_johnsonGraph_aux (Fintype.card V + k) V k rfl hn hk₁ hk₂

/-- Necessary and sufficient characterization of paired 2-coverability for finite Johnson graphs:
`SimpleGraph.johnsonGraph V k` is paired 2-coverable if and only if `4 ≤ Fintype.card V`, `1 ≤ k`,
and `k < Fintype.card V` (equivalently, whenever `SimpleGraph.johnsonGraph V k` has at least four
vertices). -/
theorem isPairedTwoCoverable_johnsonGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph V k) ↔
      4 ≤ Fintype.card V ∧ 1 ≤ k ∧ k < Fintype.card V := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hk₁, hk₂⟩ ↦ isPairedTwoCoverable_johnsonGraph hn hk₁ hk₂⟩
  have hcard : 4 ≤ (Fintype.card V).choose k := by
    simpa [SimpleGraph.card_finset_card_eq] using (isPairedTwoCoverable_iff_card.mp h).1
  have hk₁ : 1 ≤ k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    subst hk_zero
    simp at hcard
  have hk₂ : k < Fintype.card V := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hlt
    · rw [← heq, Nat.choose_self] at hcard
      omega
    · rw [Nat.choose_eq_zero_of_lt hlt] at hcard
      omega
  have hn : 4 ≤ Fintype.card V := by
    by_contra hlt4
    have hcases : (Fintype.card V = 2 ∧ k = 1) ∨ (Fintype.card V = 3 ∧ k = 1) ∨
        (Fintype.card V = 3 ∧ k = 2) := by omega
    rcases hcases with ⟨hV, rfl⟩ | ⟨hV, rfl⟩ | ⟨hV, rfl⟩ <;>
      rw [hV] at hcard <;> exact absurd hcard (by decide)
  exact ⟨hn, hk₁, hk₂⟩

/-- Specialization to `Fin n`: `SimpleGraph.johnsonGraph (Fin n) k` is paired 2-coverable whenever
`4 ≤ n`, `1 ≤ k`, and `k < n`. -/
theorem isPairedTwoCoverable_johnsonGraph_fin {n k : ℕ} (hn : 4 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph (Fin n) k) :=
  isPairedTwoCoverable_johnsonGraph (by simpa using hn) hk₁ (by simpa using hk₂)

/-- Necessary and sufficient characterization on `Fin n`: `SimpleGraph.johnsonGraph (Fin n) k` is
paired 2-coverable if and only if `4 ≤ n`, `1 ≤ k`, and `k < n`. -/
theorem isPairedTwoCoverable_johnsonGraph_fin_iff {n k : ℕ} :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph (Fin n) k) ↔ 4 ≤ n ∧ 1 ≤ k ∧ k < n := by
  simpa using isPairedTwoCoverable_johnsonGraph_iff (V := Fin n) (k := k)

/-- Intended-domain non-vacuity witness: `SimpleGraph.johnsonGraph (Fin 5) 2` ($J(5, 2)$, the
10-vertex complement of the Petersen graph) is paired 2-coverable. -/
theorem isPairedTwoCoverable_johnsonGraph_fin_five_two :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph (Fin 5) 2) :=
  isPairedTwoCoverable_johnsonGraph_fin (by decide) (by decide) (by decide)

/-- Intended-domain non-vacuity witness exercising the balanced `n = 2 * k` (`k ≥ 3`) case:
`SimpleGraph.johnsonGraph (Fin 6) 3` ($J(6, 3)$, 20 vertices) is paired 2-coverable. -/
theorem isPairedTwoCoverable_johnsonGraph_fin_six_three :
    IsPairedTwoCoverable (SimpleGraph.johnsonGraph (Fin 6) 3) :=
  isPairedTwoCoverable_johnsonGraph_fin (by decide) (by decide) (by decide)

end PairedTwoCoverable

end Papers.arxiv_2507_15463
