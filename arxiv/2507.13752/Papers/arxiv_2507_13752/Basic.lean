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

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Conjectures
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Model Subgraphs, Induced Bridges, and Maximum Disjoint Packings

This module sets up the foundational objects for the proof of Theorem `\ref{3th}` in
`DA18483R1.tex` (Section 2):

1. **Model graphs `H_1, ..., H_6` (Figure 1)**: `graphH1` through `graphH6`,
   unified via `modelOrder` and `graphH : (k : Fin 6) → SimpleGraph (Fin (modelOrder k))`,
   together with adjacency characterizations and exact degree profiles matching lines 209–212.
2. **Induced-subgraph bridges**: characterizations of `G.induce (S : Set V) ≃g ⊤` (`K_m`) via
   `SimpleGraph.IsNClique`, and of `G.induce ({a, b, c} : Finset V) ≃g pathGraph 3` (`P_3`), plus
   embedding constructors `mkEmbeddingH1` through `mkEmbeddingH6`.
3. **Maximum vertex-disjoint packings**: `ValidPacking`, `unionVerts`, `IsMaxPacking`,
   unconditional existence `exists_isMaxPacking` on finite graphs, and the non-extendability
   maximality lemma `IsMaxPacking.not_exists_embedding`.

## Main declarations

* `Papers.arxiv_2507_13752.modelOrder`, `Papers.arxiv_2507_13752.graphH1` .. `graphH6`,
  `Papers.arxiv_2507_13752.graphH`.
* `Papers.arxiv_2507_13752.nonempty_induce_iso_top_iff_isNClique`,
  `Papers.arxiv_2507_13752.nonempty_induce_iso_pathGraph_three_iff`.
* `Papers.arxiv_2507_13752.ValidPacking`, `Papers.arxiv_2507_13752.unionVerts`,
  `Papers.arxiv_2507_13752.IsMaxPacking`, `Papers.arxiv_2507_13752.exists_isMaxPacking`,
  `Papers.arxiv_2507_13752.IsMaxPacking.not_exists_embedding`.

## Source correspondence

* `DA18483R1.tex:114-213`: Figure 1, degree profiles, and maximum
  vertex-disjoint induced subgraph packings.
-/

public section

namespace Papers.arxiv_2507_13752

open SimpleGraph

/-! ### 1. Model graphs `H_1, ..., H_6` -/

section ModelGraphs

/-- Vertex order of each model graph `H_{k+1}` (`k : Fin 6`): `5, 5, 5, 4, 3, 2`. -/
@[expose] def modelOrder : Fin 6 → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 2

@[simp] theorem modelOrder_zero : modelOrder 0 = 5 := rfl
@[simp] theorem modelOrder_one : modelOrder 1 = 5 := rfl
@[simp] theorem modelOrder_two : modelOrder 2 = 5 := rfl
@[simp] theorem modelOrder_three : modelOrder 3 = 4 := rfl
@[simp] theorem modelOrder_four : modelOrder 4 = 3 := rfl
@[simp] theorem modelOrder_five : modelOrder 5 = 2 := rfl

theorem two_le_modelOrder (k : Fin 6) : 2 ≤ modelOrder k := by
  fin_cases k <;> decide

/-- Model graph `H_1 ≅ K_5 - e` on `Fin 5` (vertices `0, 1, 2` of degree `4`, `3, 4` of
degree `3`, missing edge `{3, 4}`). -/
def graphH1 : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(3, 4)}

/-- Model graph `H_2` on `Fin 5`: `K_4` on `{0, 1, 2, 3}` plus vertex `4` adjacent to `0, 1`. -/
def graphH2 : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(2, 4), s(3, 4)}

/-- Model graph `H_3` on `Fin 5`: `K_4` on `{0, 1, 2, 3}` plus pendant `4` adjacent to `0`. -/
def graphH3 : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(1, 4), s(2, 4), s(3, 4)}

/-- Model graph `H_4 ≅ K_4` on `Fin 4`. -/
def graphH4 : SimpleGraph (Fin 4) := ⊤

/-- Model graph `H_5 ≅ K_3` on `Fin 3`. -/
def graphH5 : SimpleGraph (Fin 3) := ⊤

/-- Model graph `H_6 ≅ K_2` on `Fin 2`. -/
def graphH6 : SimpleGraph (Fin 2) := ⊤

/-- Indexed family `graphH k` for the six model graphs `H_1, ..., H_6`. -/
def graphH : (k : Fin 6) → SimpleGraph (Fin (modelOrder k))
  | 0 => graphH1
  | 1 => graphH2
  | 2 => graphH3
  | 3 => graphH4
  | 4 => graphH5
  | 5 => graphH6

@[simp] theorem graphH_zero : graphH 0 = graphH1 := by dsimp [graphH]
@[simp] theorem graphH_one : graphH 1 = graphH2 := by dsimp [graphH]
@[simp] theorem graphH_two : graphH 2 = graphH3 := by dsimp [graphH]
@[simp] theorem graphH_three : graphH 3 = graphH4 := by dsimp [graphH]
@[simp] theorem graphH_four : graphH 4 = graphH5 := by dsimp [graphH]
@[simp] theorem graphH_five : graphH 5 = graphH6 := by dsimp [graphH]

@[simp] theorem graphH1_adj (u v : Fin 5) :
    graphH1.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(3, 4) := by
  simp [graphH1, deleteEdges_adj]

@[simp] theorem graphH2_adj (u v : Fin 5) :
    graphH2.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(2, 4) ∧ s(u, v) ≠ s(3, 4) := by
  simp [graphH2, deleteEdges_adj]

@[simp] theorem graphH3_adj (u v : Fin 5) :
    graphH3.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(1, 4) ∧ s(u, v) ≠ s(2, 4) ∧ s(u, v) ≠ s(3, 4) := by
  simp [graphH3, deleteEdges_adj]

@[simp] theorem graphH4_adj (u v : Fin 4) : graphH4.Adj u v ↔ u ≠ v := by rfl
@[simp] theorem graphH5_adj (u v : Fin 3) : graphH5.Adj u v ↔ u ≠ v := by rfl
@[simp] theorem graphH6_adj (u v : Fin 2) : graphH6.Adj u v ↔ u ≠ v := by rfl

theorem graphH1_degree (u : Fin 5) [DecidableRel graphH1.Adj] :
    graphH1.degree u = if u.val ≤ 2 then 4 else 3 := by
  rw [← card_neighborFinset_eq_degree]
  have h1 : graphH1.neighborFinset u =
      Finset.univ.filter (fun v : Fin 5 ↦ u ≠ v ∧ s(u, v) ≠ s(3, 4)) := by
    ext v; simp
  rw [h1]
  fin_cases u <;> decide

theorem graphH2_degree (u : Fin 5) [DecidableRel graphH2.Adj] :
    graphH2.degree u = if u.val ≤ 1 then 4 else if u.val ≤ 3 then 3 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  have h1 : graphH2.neighborFinset u =
      Finset.univ.filter
        (fun v : Fin 5 ↦ u ≠ v ∧ s(u, v) ≠ s(2, 4) ∧ s(u, v) ≠ s(3, 4)) := by
    ext v; simp
  rw [h1]
  fin_cases u <;> decide

theorem graphH3_degree (u : Fin 5) [DecidableRel graphH3.Adj] :
    graphH3.degree u = if u.val = 0 then 4 else if u.val ≤ 3 then 3 else 1 := by
  rw [← card_neighborFinset_eq_degree]
  have h1 : graphH3.neighborFinset u =
      Finset.univ.filter
        (fun v : Fin 5 ↦ u ≠ v ∧ s(u, v) ≠ s(1, 4) ∧ s(u, v) ≠ s(2, 4) ∧ s(u, v) ≠ s(3, 4)) := by
    ext v; simp
  rw [h1]
  fin_cases u <;> decide

end ModelGraphs

/-! ### 2. Induced-subgraph bridges (`K_m`, `P_3`, and `H_k` embeddings) -/

section Bridges

variable {V : Type*}

/-- An induced subgraph `G[S]` is isomorphic to `K_m` iff `S` is an `m`-clique of `G`. -/
theorem nonempty_induce_iso_top_iff_isNClique {G : SimpleGraph V} {S : Finset V} {m : ℕ} :
    Nonempty ((G.induce (S : Set V)) ≃g (⊤ : SimpleGraph (Fin m))) ↔ G.IsNClique m S := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
    · have hadj : (⊤ : SimpleGraph (Fin m)).Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩) :=
        e.injective.ne (fun h ↦ huv (congrArg Subtype.val h))
      exact e.map_adj_iff.mp hadj
    · simpa using Fintype.card_congr e.toEquiv
  · rintro ⟨hcl, hcard⟩
    have hcardS : Fintype.card (S : Set V) = m := by simpa using hcard
    let e := Fintype.equivFinOfCardEq hcardS
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro x y
    constructor
    · intro hne
      exact hcl x.2 y.2 fun hxy ↦ hne (congrArg e (Subtype.ext hxy))
    · intro hadj
      exact e.injective.ne hadj.ne

/-- An induced 3-vertex subgraph `G[{a, b, c}]` with `a ~ b` and `b ~ c` (`a ≠ c`) is isomorphic
to `P_3` (`pathGraph 3`) iff `¬ G.Adj a c`. -/
theorem nonempty_induce_iso_pathGraph_three_iff {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    Nonempty ((G.induce ({a, b, c} : Set V) : SimpleGraph _) ≃g pathGraph 3) ↔
      ¬ G.Adj a c := by
  classical
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  constructor
  · rintro ⟨e⟩ hac_adj
    have h02_ne : (e.symm 0 : V) ≠ (e.symm 2 : V) :=
      fun h ↦ absurd (e.symm.injective (Subtype.ext h)) (by decide)
    have hadj : (G.induce ({a, b, c} : Set V)).Adj (e.symm 0) (e.symm 2) := by
      have h0 := (e.symm 0).2
      have h2 := (e.symm 2).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h2
      change G.Adj (e.symm 0 : V) (e.symm 2 : V)
      rcases h0 with h0 | h0 | h0 <;> rcases h2 with h2 | h2 | h2 <;> rw [h0, h2] at h02_ne ⊢
      · exact (h02_ne rfl).elim
      · exact hab
      · exact hac_adj
      · exact hab.symm
      · exact (h02_ne rfl).elim
      · exact hbc
      · exact hac_adj.symm
      · exact hbc.symm
      · exact (h02_ne rfl).elim
    have hpath : (pathGraph 3).Adj 0 2 := (e.symm.map_adj_iff).mp hadj
    exact (by decide : ¬ (pathGraph 3).Adj 0 2) hpath
  · intro hac_not
    let S : Set V := {a, b, c}
    let f : Fin 3 → S
      | 0 => ⟨a, by simp [S]⟩
      | 1 => ⟨b, by simp [S]⟩
      | 2 => ⟨c, by simp [S]⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, rfl | rfl | rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    let eqv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    refine ⟨{ toEquiv := eqv.symm, map_rel_iff' := ?_ }⟩
    intro x y
    obtain ⟨i, rfl⟩ := hf_surj x
    obtain ⟨j, rfl⟩ := hf_surj y
    change (pathGraph 3).Adj (eqv.symm (eqv i)) (eqv.symm (eqv j)) ↔ _
    rw [eqv.symm_apply_apply, eqv.symm_apply_apply]
    have hca_not : ¬ G.Adj c a := fun h ↦ hac_not h.symm
    fin_cases i <;> fin_cases j <;>
      simp [f, pathGraph_adj, hab, hab.symm, hbc, hbc.symm, hac_not, hca_not]

/-- Embedding constructor for `graphH1`. -/
def mkEmbeddingH1 {G : SimpleGraph V} (v : Fin 5 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 5, graphH1.Adj i j → G.Adj (v i) (v j))
    (h34 : ¬ G.Adj (v 3) (v 4)) : graphH1 ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' {i j} := by
    constructor
    · intro hv
      by_contra hnot
      rw [graphH1_adj] at hnot
      have hij : i ≠ j := fun h ↦ hv.ne (congrArg v h)
      have hs : s(i, j) = s(3, 4) := by tauto
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h34 hv
      · exact h34 hv.symm
    · exact hadj i j

/-- Embedding constructor for `graphH2`. -/
def mkEmbeddingH2 {G : SimpleGraph V} (v : Fin 5 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 5, graphH2.Adj i j → G.Adj (v i) (v j))
    (h24 : ¬ G.Adj (v 2) (v 4)) (h34 : ¬ G.Adj (v 3) (v 4)) : graphH2 ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' {i j} := by
    constructor
    · intro hv
      by_contra hnot
      rw [graphH2_adj] at hnot
      have hij : i ≠ j := fun h ↦ hv.ne (congrArg v h)
      have hs : s(i, j) = s(2, 4) ∨ s(i, j) = s(3, 4) := by tauto
      rcases hs with h2 | h3
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h24 hv
        · exact h24 hv.symm
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h34 hv
        · exact h34 hv.symm
    · exact hadj i j

/-- Embedding constructor for `graphH3`. -/
def mkEmbeddingH3 {G : SimpleGraph V} (v : Fin 5 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 5, graphH3.Adj i j → G.Adj (v i) (v j))
    (h14 : ¬ G.Adj (v 1) (v 4)) (h24 : ¬ G.Adj (v 2) (v 4)) (h34 : ¬ G.Adj (v 3) (v 4)) :
    graphH3 ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' {i j} := by
    constructor
    · intro hv
      by_contra hnot
      rw [graphH3_adj] at hnot
      have hij : i ≠ j := fun h ↦ hv.ne (congrArg v h)
      have hs : s(i, j) = s(1, 4) ∨ s(i, j) = s(2, 4) ∨ s(i, j) = s(3, 4) := by tauto
      rcases hs with h1 | h2 | h3
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h14 hv
        · exact h14 hv.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h24 hv
        · exact h24 hv.symm
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h34 hv
        · exact h34 hv.symm
    · exact hadj i j

/-- Embedding constructor for `graphH4 ≅ K_4`. -/
def mkEmbeddingH4 {G : SimpleGraph V} (v : Fin 4 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 4, i ≠ j → G.Adj (v i) (v j)) : graphH4 ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' {i j} := ⟨fun hv h ↦ hv.ne (congrArg v h), hadj i j⟩

/-- Embedding constructor for `graphH5 ≅ K_3`. -/
def mkEmbeddingH5 {G : SimpleGraph V} (v : Fin 3 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 3, i ≠ j → G.Adj (v i) (v j)) : graphH5 ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' {i j} := ⟨fun hv h ↦ hv.ne (congrArg v h), hadj i j⟩

/-- Embedding constructor for `graphH6 ≅ K_2`. -/
def mkEmbeddingH6 {G : SimpleGraph V} (u w : V) (huw : G.Adj u w) : graphH6 ↪g G where
  toFun i := if i = 0 then u else w
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp_all [huw.ne]
  map_rel_iff' {i j} := by
    change G.Adj (if i = 0 then u else w) (if j = 0 then u else w) ↔ graphH6.Adj i j
    fin_cases i <;> fin_cases j <;> simp [huw, huw.symm]

@[simp] theorem mkEmbeddingH1_apply {G : SimpleGraph V} (v : Fin 5 → V)
    (hinj : Function.Injective v) (hadj : ∀ i j : Fin 5, graphH1.Adj i j → G.Adj (v i) (v j))
    (h34 : ¬ G.Adj (v 3) (v 4)) (i : Fin 5) :
    mkEmbeddingH1 v hinj hadj h34 i = v i := by
  dsimp [mkEmbeddingH1]

@[simp] theorem mkEmbeddingH2_apply {G : SimpleGraph V} (v : Fin 5 → V)
    (hinj : Function.Injective v) (hadj : ∀ i j : Fin 5, graphH2.Adj i j → G.Adj (v i) (v j))
    (h24 : ¬ G.Adj (v 2) (v 4)) (h34 : ¬ G.Adj (v 3) (v 4)) (i : Fin 5) :
    mkEmbeddingH2 v hinj hadj h24 h34 i = v i := by
  dsimp [mkEmbeddingH2]

@[simp] theorem mkEmbeddingH3_apply {G : SimpleGraph V} (v : Fin 5 → V)
    (hinj : Function.Injective v) (hadj : ∀ i j : Fin 5, graphH3.Adj i j → G.Adj (v i) (v j))
    (h14 : ¬ G.Adj (v 1) (v 4)) (h24 : ¬ G.Adj (v 2) (v 4)) (h34 : ¬ G.Adj (v 3) (v 4))
    (i : Fin 5) :
    mkEmbeddingH3 v hinj hadj h14 h24 h34 i = v i := by
  dsimp [mkEmbeddingH3]

@[simp] theorem mkEmbeddingH4_apply {G : SimpleGraph V} (v : Fin 4 → V)
    (hinj : Function.Injective v) (hadj : ∀ i j : Fin 4, i ≠ j → G.Adj (v i) (v j))
    (i : Fin 4) :
    mkEmbeddingH4 v hinj hadj i = v i := by
  dsimp [mkEmbeddingH4]

@[simp] theorem mkEmbeddingH5_apply {G : SimpleGraph V} (v : Fin 3 → V)
    (hinj : Function.Injective v) (hadj : ∀ i j : Fin 3, i ≠ j → G.Adj (v i) (v j))
    (i : Fin 3) :
    mkEmbeddingH5 v hinj hadj i = v i := by
  dsimp [mkEmbeddingH5]

@[simp] theorem mkEmbeddingH6_apply {G : SimpleGraph V} (u w : V) (huw : G.Adj u w)
    (i : Fin 2) :
    mkEmbeddingH6 u w huw i = if i = 0 then u else w := by
  dsimp [mkEmbeddingH6]
  rfl

end Bridges

/-! ### 3. Vertex sets and maximum vertex-disjoint packings -/

section Packings

variable {V : Type*} [DecidableEq V]

/-- Vertex finset of an embedded copy `f : graphH k ↪g G`. -/
def embVerts {G : SimpleGraph V} {k : Fin 6} (f : graphH k ↪g G) : Finset V :=
  Finset.univ.image f

theorem mem_embVerts_iff {G : SimpleGraph V} {k : Fin 6} (f : graphH k ↪g G) (v : V) :
    v ∈ embVerts f ↔ ∃ i : Fin (modelOrder k), f i = v := by
  simp [embVerts]

@[simp] theorem apply_mem_embVerts {G : SimpleGraph V} {k : Fin 6} (f : graphH k ↪g G)
    (i : Fin (modelOrder k)) : f i ∈ embVerts f :=
  (mem_embVerts_iff f (f i)).mpr ⟨i, rfl⟩

theorem card_embVerts {G : SimpleGraph V} {k : Fin 6} (f : graphH k ↪g G) :
    (embVerts f).card = modelOrder k := by
  rw [embVerts, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]

theorem embVerts_subset_iff {G : SimpleGraph V} {k : Fin 6} {f : graphH k ↪g G} {U : Finset V} :
    embVerts f ⊆ U ↔ ∀ i : Fin (modelOrder k), f i ∈ U := by
  simp [embVerts, Finset.subset_iff]

/-- Union of vertex finsets of a list of embedded copies of `graphH k`. -/
def unionVerts {G : SimpleGraph V} {k : Fin 6} (pack : List (graphH k ↪g G)) : Finset V :=
  pack.foldr (fun f acc ↦ embVerts f ∪ acc) ∅

@[simp] theorem unionVerts_nil {G : SimpleGraph V} {k : Fin 6} :
    unionVerts ([] : List (graphH k ↪g G)) = ∅ := by dsimp [unionVerts]

@[simp] theorem unionVerts_cons {G : SimpleGraph V} {k : Fin 6} (f : graphH k ↪g G)
    (pack : List (graphH k ↪g G)) :
    unionVerts (f :: pack) = embVerts f ∪ unionVerts pack := by dsimp [unionVerts]

theorem mem_unionVerts_iff {G : SimpleGraph V} {k : Fin 6} {pack : List (graphH k ↪g G)}
    {v : V} : v ∈ unionVerts pack ↔ ∃ f ∈ pack, v ∈ embVerts f := by
  induction pack with
  | nil => simp
  | cons f pack ih =>
    simp [unionVerts_cons, ih]

theorem embVerts_subset_unionVerts {G : SimpleGraph V} {k : Fin 6} {f : graphH k ↪g G}
    {pack : List (graphH k ↪g G)} (hf : f ∈ pack) :
    embVerts f ⊆ unionVerts pack := fun _ hv ↦
  mem_unionVerts_iff.mpr ⟨f, hf, hv⟩

/-- A list `pack` of embeddings `graphH k ↪g G` is a valid vertex-disjoint packing inside `U` if
every copy's vertices lie in `U` and any two entries in `pack` are vertex-disjoint. -/
def ValidPacking (G : SimpleGraph V) (U : Finset V) (k : Fin 6)
    (pack : List (graphH k ↪g G)) : Prop :=
  (∀ f ∈ pack, embVerts f ⊆ U) ∧ pack.Pairwise (fun f g ↦ Disjoint (embVerts f) (embVerts g))

theorem validPacking_def (G : SimpleGraph V) (U : Finset V) (k : Fin 6)
    (pack : List (graphH k ↪g G)) :
    ValidPacking G U k pack ↔
      (∀ f ∈ pack, embVerts f ⊆ U) ∧
        pack.Pairwise (fun f g ↦ Disjoint (embVerts f) (embVerts g)) :=
  Iff.rfl

theorem validPacking_nil (G : SimpleGraph V) (U : Finset V) (k : Fin 6) :
    ValidPacking G U k [] :=
  ⟨fun _ h ↦ (by simp at h), List.Pairwise.nil⟩

theorem ValidPacking.cons {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {f : graphH k ↪g G} {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack)
    (hfU : embVerts f ⊆ U) (hdisj : Disjoint (embVerts f) (unionVerts pack)) :
    ValidPacking G U k (f :: pack) := by
  refine ⟨fun g hg ↦ ?_, List.Pairwise.cons (fun g hg ↦ ?_) hpack.2⟩
  · rcases List.mem_cons.mp hg with rfl | hg'
    · exact hfU
    · exact hpack.1 g hg'
  · exact hdisj.mono_right fun v hv ↦ mem_unionVerts_iff.mpr ⟨g, hg, hv⟩

theorem ValidPacking.nodup {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack) : pack.Nodup := by
  refine hpack.2.imp fun {f g} hfg heq ↦ ?_
  subst heq
  have h0 : f ⟨0, by have := two_le_modelOrder k; omega⟩ ∈ embVerts f :=
    apply_mem_embVerts f ⟨0, by have := two_le_modelOrder k; omega⟩
  exact Finset.disjoint_left.mp hfg h0 h0

theorem ValidPacking.disjoint_of_ne {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack) {f g : graphH k ↪g G}
    (hf : f ∈ pack) (hg : g ∈ pack) (hfg : f ≠ g) :
    Disjoint (embVerts f) (embVerts g) := by
  have hp := hpack.2
  clear hpack
  induction pack with
  | nil => simp at hf
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · exact (hfg rfl).elim
    · exact hp.1 g hg'
    · exact (hp.1 f hf').symm
    · exact ih hf' hg' hp.2

theorem ValidPacking.eq_of_mem_of_mem {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack) {f g : graphH k ↪g G}
    (hf : f ∈ pack) (hg : g ∈ pack) {v : V} (hvf : v ∈ embVerts f) (hvg : v ∈ embVerts g) :
    f = g := by
  by_contra hne
  exact Finset.disjoint_left.mp (hpack.disjoint_of_ne hf hg hne) hvf hvg

theorem ValidPacking.unionVerts_subset {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack) :
    unionVerts pack ⊆ U := by
  intro v hv
  obtain ⟨f, hf, hvf⟩ := mem_unionVerts_iff.mp hv
  exact hpack.1 f hf hvf

theorem ValidPacking.card_unionVerts {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack) :
    (unionVerts pack).card = pack.length * modelOrder k := by
  induction pack with
  | nil => simp
  | cons f pack ih =>
    have hcons : ValidPacking G U k pack :=
      ⟨fun g hg ↦ hpack.1 g (List.mem_cons_of_mem f hg), (List.pairwise_cons.mp hpack.2).2⟩
    have hdisj : Disjoint (embVerts f) (unionVerts pack) := by
      rw [Finset.disjoint_left]
      intro v hvf hvpack
      obtain ⟨g, hg, hvg⟩ := mem_unionVerts_iff.mp hvpack
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hpack.2).1 g hg) hvf hvg
    rw [unionVerts_cons, Finset.card_union_of_disjoint hdisj, card_embVerts, ih hcons,
      List.length_cons, Nat.add_one_mul, Nat.add_comm]

theorem ValidPacking.length_le_card {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hpack : ValidPacking G U k pack) :
    pack.length ≤ U.card := by
  have h1 : pack.length * modelOrder k ≤ U.card :=
    hpack.card_unionVerts ▸ Finset.card_le_card hpack.unionVerts_subset
  have h2 : 2 ≤ modelOrder k := two_le_modelOrder k
  nlinarith

/-- A vertex-disjoint packing `pack` of `graphH k` in `U` is *maximum* if every valid
vertex-disjoint packing in `U` has length at most `pack.length`. -/
def IsMaxPacking (G : SimpleGraph V) (U : Finset V) (k : Fin 6)
    (pack : List (graphH k ↪g G)) : Prop :=
  ValidPacking G U k pack ∧ ∀ pack', ValidPacking G U k pack' → pack'.length ≤ pack.length

theorem isMaxPacking_def (G : SimpleGraph V) (U : Finset V) (k : Fin 6)
    (pack : List (graphH k ↪g G)) :
    IsMaxPacking G U k pack ↔
      ValidPacking G U k pack ∧ ∀ pack', ValidPacking G U k pack' → pack'.length ≤ pack.length :=
  Iff.rfl

/-- Every finite graph admits a maximum vertex-disjoint packing of `graphH k` inside `U`. -/
theorem exists_isMaxPacking (G : SimpleGraph V) (U : Finset V) (k : Fin 6) :
    ∃ pack : List (graphH k ↪g G), IsMaxPacking G U k pack := by
  classical
  let lengths : Finset ℕ := (Finset.range (U.card + 1)).filter fun m ↦
    ∃ pack : List (graphH k ↪g G), ValidPacking G U k pack ∧ pack.length = m
  have h0 : 0 ∈ lengths := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    exact ⟨[], validPacking_nil G U k, rfl⟩
  let m₀ : ℕ := lengths.max' ⟨0, h0⟩
  have hm₀ : m₀ ∈ lengths := Finset.max'_mem lengths ⟨0, h0⟩
  obtain ⟨pack, hpack, hlen⟩ := (Finset.mem_filter.mp hm₀).2
  refine ⟨pack, hpack, fun pack' hpack' ↦ ?_⟩
  have hmem : pack'.length ∈ lengths :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpack'.length_le_card),
      pack', hpack', rfl⟩
  exact hlen ▸ Finset.le_max' lengths pack'.length hmem

/-- Maximality consequence: no embedding `g : graphH k ↪g G` lies inside `U \ unionVerts pack`. -/
theorem IsMaxPacking.not_exists_embedding {G : SimpleGraph V} {U : Finset V} {k : Fin 6}
    {pack : List (graphH k ↪g G)} (hmax : IsMaxPacking G U k pack) :
    ¬ ∃ g : graphH k ↪g G, embVerts g ⊆ U \ unionVerts pack := by
  rintro ⟨g, hg⟩
  have hgU : embVerts g ⊆ U := hg.trans Finset.sdiff_subset
  have hg_disj : Disjoint (embVerts g) (unionVerts pack) :=
    Finset.disjoint_left.mpr fun v hv ↦ (Finset.mem_sdiff.mp (hg hv)).2
  have hcons := hmax.1.cons hgU hg_disj
  have hle := hmax.2 (g :: pack) hcons
  simp at hle

end Packings

end Papers.arxiv_2507_13752
