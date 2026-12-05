module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Spanning Subgraph Operations and Path-Avoidance Criteria

This module formalizes the deterministic graph-decomposition operations and path-avoidance
criteria of `arXiv:2511.16656` (v2, Section 3.2 and Section 5):

1. **Spanning induced subgraphs and edge differences** (`SubgraphOps`): `induceSpan` and
   `edgeDiff` (`G \ H`), together with edge-count additivity and support containment.
2. **Path-avoidance criteria** (`PathAvoidance`): avoiding `pathGraph k` in edgeless graphs `⊥`,
   graphs of maximum degree at most `1`, bipartite star unions, and graphs admitting a vertex cover
   or bipartite part of size `< k / 2` (in particular `\eqref{eq:pk-free}` and vertex-cover path
   avoidance `|S| < k / 2 - 1`).
-/

namespace Papers.arxiv_2511_16656

public section

open Finset SimpleGraph

/-! ### 1. Induced Spanning Subgraphs and Edge Differences -/

section SubgraphOps

variable {V : Type*}

/-- The spanning subgraph of `G` keeping only edges with both endpoints in `S`. -/
def induceSpan (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- Characterization of adjacency in `induceSpan G S`. -/
@[simp]
theorem induceSpan_adj (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (induceSpan G S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S :=
  Iff.rfl

/-- Decidable adjacency for `induceSpan G S` when `V` has decidable equality and `G` has
decidable adjacency. -/
instance instDecidableRelInduceSpanAdj (G : SimpleGraph V) (S : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (induceSpan G S).Adj :=
  fun u v ↦ decidable_of_iff' _ (induceSpan_adj G S u v)

/-- The induced spanning subgraph `induceSpan G S` is a subgraph of `G`. -/
theorem induceSpan_le (G : SimpleGraph V) (S : Finset V) : induceSpan G S ≤ G :=
  fun _ _ h ↦ (induceSpan_adj G S _ _).mp h |>.1

/-- Restricting to `Finset.univ` recovers `G`. -/
theorem induceSpan_univ [Fintype V] (G : SimpleGraph V) : induceSpan G Finset.univ = G := by
  ext u v
  simp

/-- Restricting to the empty set yields the edgeless graph `⊥`. -/
theorem induceSpan_empty (G : SimpleGraph V) : induceSpan G ∅ = ⊥ := by
  ext u v
  simp

/-- Every non-isolated vertex of `induceSpan G S` lies in `S`. -/
theorem support_induceSpan_subset (G : SimpleGraph V) (S : Finset V) :
    (induceSpan G S).support ⊆ (S : Set V) := by
  intro u ⟨_, hv⟩
  exact hv.2.1

/-- Canonical isomorphism between `(induceSpan G S).induce S` and `G.induce S`. -/
def induceSpanIsoInduce (G : SimpleGraph V) (S : Finset V) :
    (induceSpan G S).induce (S : Set V) ≃g G.induce (S : Set V) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ ⟨h, u.prop, v.prop⟩, fun h ↦ h.1⟩

/-- The edge count of `induceSpan G S` equals that of `G.induce S`. -/
theorem card_edgeFinset_induceSpan_eq_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(induceSpan G S).edgeFinset = #(G.induce (S : Set V)).edgeFinset := by
  rw [← card_edgeFinset_induce_of_support_subset (support_induceSpan_subset G S)]
  convert (induceSpanIsoInduce G S).card_edgeFinset_eq

/-- The edge count of `induceSpan G S` is at most that of `G`. -/
theorem card_edgeFinset_induceSpan_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(induceSpan G S).edgeFinset ≤ #G.edgeFinset :=
  Finset.card_le_card (edgeFinset_mono (induceSpan_le G S))

/-- Vertex degrees in `induceSpan G S` are bounded by vertex degrees in `G`. -/
theorem degree_induceSpan_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (induceSpan G S).degree v ≤ G.degree v :=
  degree_le_of_le (induceSpan_le G S)

/-- Vertices outside `S` are isolated in `induceSpan G S`. -/
theorem degree_induceSpan_eq_zero_of_notMem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∉ S) :
    (induceSpan G S).degree v = 0 := by
  rw [degree_eq_zero]
  intro w hw
  exact hv ((induceSpan_adj G S v w).mp hw).2.1

/-- The subgraph obtained from `G` by deleting all edges present in `H`. -/
def edgeDiff (G H : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ H.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- Characterization of adjacency in `edgeDiff G H`. -/
@[simp]
theorem edgeDiff_adj (G H : SimpleGraph V) (u v : V) :
    (edgeDiff G H).Adj u v ↔ G.Adj u v ∧ ¬ H.Adj u v :=
  Iff.rfl

/-- Decidable adjacency for `edgeDiff G H` from decidable adjacency of `G` and `H`. -/
instance instDecidableRelEdgeDiffAdj (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (edgeDiff G H).Adj :=
  fun u v ↦ decidable_of_iff' _ (edgeDiff_adj G H u v)

/-- `edgeDiff G H` equals Mathlib's graph difference `G \ H`. -/
theorem edgeDiff_eq_sdiff (G H : SimpleGraph V) : edgeDiff G H = G \ H := by
  ext u v
  simp [edgeDiff_adj, sdiff_adj]

/-- `edgeDiff G H` is a subgraph of `G`. -/
theorem edgeDiff_le (G H : SimpleGraph V) : edgeDiff G H ≤ G :=
  fun _ _ h ↦ (edgeDiff_adj G H _ _).mp h |>.1

/-- `H` and `edgeDiff G H` are edge-disjoint. -/
theorem disjoint_edgeDiff (G H : SimpleGraph V) : Disjoint H (edgeDiff G H) := by
  rw [SimpleGraph.disjoint_left]
  intro u v hH hD
  exact ((edgeDiff_adj G H u v).mp hD).2 hH

/-- Characterization of edges in `edgeDiff G (induceSpan G S)`. -/
theorem edgeDiff_induceSpan_adj (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (edgeDiff G (induceSpan G S)).Adj u v ↔ G.Adj u v ∧ (u ∉ S ∨ v ∉ S) := by
  rw [edgeDiff_adj, induceSpan_adj]
  tauto

/-- Edge-count additivity for a subgraph `H ≤ G` and its edge difference `edgeDiff G H`. -/
theorem card_edgeFinset_add_edgeDiff [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : H ≤ G) :
    #H.edgeFinset + #(edgeDiff G H).edgeFinset = #G.edgeFinset := by
  classical
  have hsub : H.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono h
  have hdiff : (edgeDiff G H).edgeFinset = G.edgeFinset \ H.edgeFinset := by
    ext e
    induction e using Sym2.ind
    simp [edgeDiff_adj]
  rw [hdiff, add_comm]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Edge-count additivity for `induceSpan G S` and `edgeDiff G (induceSpan G S)`. -/
theorem card_edgeFinset_induceSpan_add_edgeDiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(induceSpan G S).edgeFinset + #(edgeDiff G (induceSpan G S)).edgeFinset = #G.edgeFinset :=
  card_edgeFinset_add_edgeDiff (induceSpan_le G S)

end SubgraphOps

/-! ### 2. Path-Avoidance Lemmas -/

section PathAvoidance

/-- A shorter path graph is contained in any longer path graph. -/
theorem pathGraph_isContained_of_le {m n : ℕ} (h : m ≤ n) : pathGraph m ⊑ pathGraph n := by
  refine ⟨⟨⟨Fin.castLE h, ?_⟩, Fin.castLE_injective h⟩⟩
  intro u v huv
  rw [pathGraph_adj] at huv ⊢
  simpa using huv

/-- If `G` avoids `pathGraph m`, then it avoids `pathGraph n` for all `m ≤ n`. -/
theorem not_pathGraph_isContained_of_le {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    (h : m ≤ n) (hfree : ¬ (pathGraph m ⊑ G)) : ¬ (pathGraph n ⊑ G) :=
  fun hcontain ↦ hfree ((pathGraph_isContained_of_le h).trans hcontain)

/-- Any graph of maximum degree at most `1` is `P₃`-free. -/
theorem not_pathGraph_three_isContained_of_maxDegree_le_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v, G.degree v ≤ 1) :
    ¬ (pathGraph 3 ⊑ G) := by
  classical
  rintro ⟨f⟩
  have h10 : f 0 ∈ G.neighborFinset (f 1) :=
    (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (by decide : (pathGraph 3).Adj 1 0))
  have h12 : f 2 ∈ G.neighborFinset (f 1) :=
    (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (by decide : (pathGraph 3).Adj 1 2))
  have hne : f 0 ≠ f 2 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (f.injective h)
  have hle : ({f 0, f 2} : Finset V).card ≤ (G.neighborFinset (f 1)).card :=
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h10, Finset.singleton_subset_iff.mpr h12⟩)
  rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree] at hle
  exact absurd (hle.trans (hdeg (f 1))) (by decide)

/-- Any graph of maximum degree at most `1` is `P_k`-free for all `k ≥ 3`. -/
theorem not_pathGraph_isContained_of_maxDegree_le_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hk : 3 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 1) : ¬ (pathGraph k ⊑ G) :=
  not_pathGraph_isContained_of_le hk (not_pathGraph_three_isContained_of_maxDegree_le_one hdeg)

/-- A bipartite graph whose edges all connect `V'` to `V \ V'`, with every vertex in `V'` of
degree at most `1`, is `P₄`-free. -/
theorem not_pathGraph_four_isContained_bipartite_star {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {V' : Set V}
    (hbip : ∀ u v, G.Adj u v → (u ∈ V' ∧ v ∉ V') ∨ (v ∈ V' ∧ u ∉ V'))
    (hdeg : ∀ v ∈ V', G.degree v ≤ 1) : ¬ (pathGraph 4 ⊑ G) := by
  classical
  rintro ⟨f⟩
  have hadj_deg_le_one : ∀ {x y z : Fin 4}, x ≠ z →
      (pathGraph 4).Adj y x → (pathGraph 4).Adj y z → f y ∈ V' → False := by
    intro x y z hxz hyx hyz hyV'
    have hfx : f x ∈ G.neighborFinset (f y) := (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj hyx)
    have hfz : f z ∈ G.neighborFinset (f y) := (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj hyz)
    have hne : f x ≠ f z := fun h ↦ hxz (f.injective h)
    have hle : ({f x, f z} : Finset V).card ≤ (G.neighborFinset (f y)).card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hfx, Finset.singleton_subset_iff.mpr hfz⟩)
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree] at hle
    exact absurd (hle.trans (hdeg (f y) hyV')) (by decide)
  have h12 : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide : (pathGraph 4).Adj 1 2)
  rcases hbip (f 1) (f 2) h12 with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hadj_deg_le_one (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide) h1
  · exact hadj_deg_le_one (by decide : (1 : Fin 4) ≠ 3) (by decide) (by decide) h2

/-- Any graph admitting a vertex cover `S` of size `< k / 2` is `P_k`-free. -/
theorem not_pathGraph_isContained_of_edgeCover_card_lt {V : Type*}
    {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hcov : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) (hcard : S.card < k / 2) :
    ¬ (pathGraph k ⊑ G) := by
  classical
  rintro ⟨f⟩
  have hmem : ∀ j : Fin (k / 2),
      f ⟨2 * j.val, by omega⟩ ∈ S ∨ f ⟨2 * j.val + 1, by omega⟩ ∈ S := by
    intro j
    refine hcov _ _ (f.toHom.map_adj ?_)
    rw [pathGraph_adj]
    exact Or.inl rfl
  let g : Fin (k / 2) → S := fun j ↦
    if h : f ⟨2 * j.val, by omega⟩ ∈ S then ⟨f ⟨2 * j.val, by omega⟩, h⟩
    else ⟨f ⟨2 * j.val + 1, by omega⟩, (hmem j).resolve_left h⟩
  have hval : ∀ j : Fin (k / 2), ∃ i : Fin k, i.val / 2 = j.val ∧ (g j).val = f i := by
    intro j
    dsimp [g]
    split_ifs with h
    · exact ⟨⟨2 * j.val, by omega⟩, by dsimp; omega, rfl⟩
    · exact ⟨⟨2 * j.val + 1, by omega⟩, by dsimp; omega, rfl⟩
  have hinj : Function.Injective g := by
    intro j₁ j₂ hj
    obtain ⟨i₁, hi₁, hg₁⟩ := hval j₁
    obtain ⟨i₂, hi₂, hg₂⟩ := hval j₂
    have hi : i₁ = i₂ := f.injective (hg₁.symm.trans ((congrArg Subtype.val hj).trans hg₂))
    ext
    omega
  have hle : k / 2 ≤ S.card := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hinj
  omega

/-- Any bipartite graph with one side `A` of size `< k / 2` is `P_k`-free. -/
theorem not_pathGraph_isContained_of_bipartite_card_lt {V : Type*}
    {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))
    (hcard : A.card < k / 2) : ¬ (pathGraph k ⊑ G) :=
  not_pathGraph_isContained_of_edgeCover_card_lt
    (fun u v hadj ↦ (hbip u v hadj).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)) hcard

/-- Equation `\eqref{eq:pk-free}`: if a bipartite graph has one side `A` satisfying
`(A.card : ℝ) < (k : ℝ) / 2 - 1`, then it contains no copy of `P_k`. -/
theorem not_pathGraph_isContained_of_bipartite_card_lt_real {V : Type*}
    {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))
    (hcard : (A.card : ℝ) < (k : ℝ) / 2 - 1) : ¬ (pathGraph k ⊑ G) := by
  have hhalf : (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := by
    have hk : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 2).symm
    have hmod : ((k % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide))
    linarith
  exact not_pathGraph_isContained_of_bipartite_card_lt hbip (Nat.cast_lt.mp (hcard.trans_le hhalf))

/-- Disjoint-parts version of `\eqref{eq:pk-free}` for bipartite graphs between `A` and `B`. -/
theorem not_pathGraph_isContained_of_bipartite_disjoint_card_lt_real {V : Type*}
    {G : SimpleGraph V} {A B : Finset V} {k : ℕ} (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
    (hcard : (A.card : ℝ) < (k : ℝ) / 2 - 1) : ¬ (pathGraph k ⊑ G) := by
  refine not_pathGraph_isContained_of_bipartite_card_lt_real (A := A) ?_ hcard
  intro u v hadj
  rcases hbip u v hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact Or.inl ⟨hu, Finset.disjoint_right.mp hdisj hv⟩
  · exact Or.inr ⟨hv, Finset.disjoint_right.mp hdisj hu⟩

/-- The edgeless graph `⊥` contains no copy of `P_k` for `2 ≤ k`. -/
theorem not_pathGraph_isContained_bot {V : Type*} {k : ℕ} (hk : 2 ≤ k) :
    ¬ (pathGraph k ⊑ (⊥ : SimpleGraph V)) := by
  rintro ⟨f⟩
  have h01 : (⊥ : SimpleGraph V).Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
    f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl))
  simp at h01

/-- Real-valued vertex-cover criterion: if `G` admits a vertex cover `S` satisfying
`(S.card : ℝ) < (k : ℝ) / 2 - 1`, then `G` contains no copy of `P_k`. -/
theorem not_pathGraph_isContained_of_edgeCover_card_lt_real {V : Type*}
    {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hcov : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S)
    (hcard : (S.card : ℝ) < (k : ℝ) / 2 - 1) : ¬ (pathGraph k ⊑ G) := by
  have hhalf : (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := by
    have hk : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 2).symm
    have hmod : ((k % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide))
    linarith
  exact not_pathGraph_isContained_of_edgeCover_card_lt hcov
    (Nat.cast_lt.mp (hcard.trans_le hhalf))

end PathAvoidance

end

end Papers.arxiv_2511_16656
