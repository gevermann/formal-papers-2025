module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanne Santos, Mykhaylo Tyomkyn, "The
   Brown-Erdős-Sós conjecture in dense triple systems", arXiv:2508.09841,
   https://arxiv.org/abs/2508.09841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09841.Defs
public import PaperLib.Combinatorics.SetFamily.Sunflower

/-!
# Bow-Tie Components and `(k + 3, k)`-Configurations

This module proves Propositions 2.6 and 2.7 of Santos and Tyomkyn (originally from Shapira and
Tyomkyn [ST21]) under standard Lean axioms, constructing `(k + 3, k)`-configurations from either a
large connected component or many dense connected components of the bow-tie graph `B_H`:

- `componentEdges` and `componentVerts`: hyperedges of `H` and vertices of `V` covered by a finite
  set of bow-tie vertices `S : Finset (BowTieVertex H)`.
- `hasConfig_of_connected_card_edges_ge`: any nonempty connected bow-tie subset spanning at least
  `k ≥ 3` hyperedges yields a `(k + 3, k)`-configuration.
- `hasConfig_of_large_component`: Proposition 2.6 (`lemma:large_config`) — a connected component
  of `B_H` with at least `3 ^ (10 * k ^ 2)` vertices (`k ≥ 3`) yields `HasConfig H k`.
- `exists_dense_connected_minDegree_ge_two`: iterative degree-1 pruning of a dense bow-tie subset
  in a linear `3`-graph yields a nonempty connected dense subset whose spanned hyperedges have
  minimum vertex degree at least `2`.
- `card_verts_le_card_edges_add_two`: a connected bow-tie subset whose spanned hyperedges have
  minimum vertex degree at least `2` spans at most `#(componentEdges S) + 2` vertices.
- `hasConfig_of_many_dense_components`: Proposition 2.7 (`lemma:dense_config`) — `β * n ^ 3` dense
  components of `B_H` of bounded size in a sufficiently large linear `3`-graph yield `HasConfig H k`
  via the Erdős–Rado sunflower lemma and core-anchored petal assembly.

## Main declarations

- `Papers.arxiv_2508_09841.componentEdges`
- `Papers.arxiv_2508_09841.componentVerts`
- `Papers.arxiv_2508_09841.hasConfig_of_connected_card_edges_ge`
- `Papers.arxiv_2508_09841.hasConfig_of_large_component`
- `Papers.arxiv_2508_09841.exists_dense_connected_minDegree_ge_two`
- `Papers.arxiv_2508_09841.card_verts_le_card_edges_add_two`
- `Papers.arxiv_2508_09841.hasConfig_of_many_dense_components`
-/

public section

namespace Papers.arxiv_2508_09841

open Finset TauCeti

/-! ### Edges and vertices covered by a bow-tie set -/

section ComponentSupport

variable {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}

/-- The hyperedges of `H` appearing in the bow-ties of `S`. -/
def componentEdges (S : Finset (BowTieVertex H)) : Finset (Finset V) :=
  S.biUnion fun v ↦ v.pair

/-- Definitional unfolding of `componentEdges`. -/
lemma componentEdges_def (S : Finset (BowTieVertex H)) :
    componentEdges S = S.biUnion fun v ↦ v.pair := by rfl

/-- Membership characterization for `componentEdges`. -/
@[simp]
lemma mem_componentEdges_iff {S : Finset (BowTieVertex H)} {e : Finset V} :
    e ∈ componentEdges S ↔ ∃ v ∈ S, e ∈ v.pair := by
  rw [componentEdges_def, mem_biUnion]

private lemma componentEdges_subset_edges (S : Finset (BowTieVertex H)) :
    componentEdges S ⊆ H.edges := fun _ he ↦ by
  rcases mem_componentEdges_iff.mp he with ⟨v, _, hve⟩
  exact (Finset.mem_powersetCard.mp v.mem_powersetCard).1 hve

private lemma componentEdges_mono {S₁ S₂ : Finset (BowTieVertex H)} (h : S₁ ⊆ S₂) :
    componentEdges S₁ ⊆ componentEdges S₂ := fun _ he ↦ by
  rcases mem_componentEdges_iff.mp he with ⟨v, hv, hve⟩
  exact mem_componentEdges_iff.mpr ⟨v, h hv, hve⟩

/-- The vertices of `H` covered by the hyperedges in `componentEdges S`. -/
def componentVerts (S : Finset (BowTieVertex H)) : Finset V :=
  (componentEdges S).biUnion id

/-- Definitional unfolding of `componentVerts`. -/
lemma componentVerts_def (S : Finset (BowTieVertex H)) :
    componentVerts S = (componentEdges S).biUnion id := by rfl

/-- Membership characterization for `componentVerts`. -/
@[simp]
lemma mem_componentVerts_iff {S : Finset (BowTieVertex H)} {x : V} :
    x ∈ componentVerts S ↔ ∃ e ∈ componentEdges S, x ∈ e := by
  rw [componentVerts_def, mem_biUnion]; simp only [id_eq]

private lemma card_componentEdges_singleton (v : BowTieVertex H) :
    #(componentEdges {v}) = 2 := by
  have hEq : componentEdges {v} = v.pair := by ext e; simp
  rw [hEq]; exact (Finset.mem_powersetCard.mp v.mem_powersetCard).2

private lemma card_componentVerts_singleton (v : BowTieVertex H) :
    #(componentVerts {v}) = 5 := by
  rcases v.exists_pair with ⟨e, f, hv, he, hf, _, hinter⟩
  have hverts : componentVerts {v} = e ∪ f := by ext x; simp [hv]
  have hu := card_union_add_card_inter e f
  rw [H.edge_card e he, H.edge_card f hf, hinter] at hu
  rw [hverts]; omega

private lemma card_sdiff_insert_lt {α : Type*} [DecidableEq α] {S T : Finset α} {w : α}
    (hwS : w ∈ S) (hwT : w ∉ T) : #(S \ insert w T) < #(S \ T) :=
  card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset_sdiff Subset.rfl (subset_insert w T), fun hEq ↦
      (mem_sdiff.mp (hEq ▸ mem_sdiff.mpr ⟨hwS, hwT⟩)).2 (mem_insert_self w T)⟩

private lemma step_edges_verts {S : Finset (BowTieVertex H)} {u w : BowTieVertex H}
    (hu : u ∈ S) (hadj : (bowTieGraph H).Adj u w) :
    ∃ g ∈ H.edges,
      componentEdges (insert w S) = insert g (componentEdges S) ∧
      componentVerts (insert w S) = g ∪ componentVerts S ∧
      #(g \ componentVerts S) ≤ 1 := by
  rcases bowTieGraph_adj_iff.mp hadj with ⟨e, f, g, hu_p, hw_p, _, hfg, heg, hemp⟩
  have heF : e ∈ componentEdges S :=
    mem_componentEdges_iff.mpr ⟨u, hu, hu_p ▸ mem_insert_self e {f}⟩
  have hfF : f ∈ componentEdges S :=
    mem_componentEdges_iff.mpr ⟨u, hu, hu_p ▸ mem_insert_of_mem (mem_singleton_self f)⟩
  have hgH : g ∈ H.edges :=
    (Finset.mem_powersetCard.mp w.mem_powersetCard).1
      (hw_p ▸ mem_insert_of_mem (mem_singleton_self g))
  have hedges : componentEdges (insert w S) = insert g (componentEdges S) := by
    ext h; simp only [mem_componentEdges_iff, mem_insert]
    constructor
    · rintro ⟨v, rfl | hvS, hvh⟩
      · rw [hw_p] at hvh
        rcases mem_insert.mp hvh with rfl | hvh
        · exact Or.inr (mem_componentEdges_iff.mp hfF)
        · exact Or.inl (mem_singleton.mp hvh)
      · exact Or.inr ⟨v, hvS, hvh⟩
    · rintro (rfl | ⟨v, hvS, hvh⟩)
      · exact ⟨w, Or.inl rfl, hw_p ▸ mem_insert_of_mem (mem_singleton_self h)⟩
      · exact ⟨v, Or.inr hvS, hvh⟩
  have hverts : componentVerts (insert w S) = g ∪ componentVerts S := by
    rw [componentVerts_def, componentVerts_def, hedges, biUnion_insert]; rfl
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(e ∩ g))
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(f ∩ g))
  rcases mem_inter.mp hx with ⟨hxe, hxg⟩; rcases mem_inter.mp hy with ⟨hyf, hyg⟩
  have hxy : x ≠ y := fun h ↦ by
    subst h
    have hmem : x ∈ e ∩ f ∩ g := mem_inter.mpr ⟨mem_inter.mpr ⟨hxe, hyf⟩, hxg⟩
    rw [hemp] at hmem; exact notMem_empty x hmem
  have hpair_sub : ({x, y} : Finset V) ⊆ g ∩ componentVerts S := fun z hz ↦ by
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hxg, mem_componentVerts_iff.mpr ⟨e, heF, hxe⟩⟩
    · exact (mem_singleton.mp hz) ▸ mem_inter.mpr ⟨hyg, mem_componentVerts_iff.mpr ⟨f, hfF, hyf⟩⟩
  have hinter_ge : 2 ≤ #(g ∩ componentVerts S) :=
    (card_pair hxy).symm.trans_le (card_le_card hpair_sub)
  have hsplit := card_sdiff_add_card_inter g (componentVerts S)
  rw [H.edge_card g hgH] at hsplit
  exact ⟨g, hgH, hedges, hverts, by omega⟩

private lemma exists_other_edge_mem {S : Finset (BowTieVertex H)}
    (hdeg : ∀ x ∈ componentVerts S, 2 ≤ #{e ∈ componentEdges S | x ∈ e})
    {g : Finset V} (hgS : g ∈ componentEdges S) {x : V} (hxg : x ∈ g) :
    ∃ e' ∈ componentEdges S, x ∈ e' ∧ e' ≠ g := by
  have h2 := hdeg x (mem_componentVerts_iff.mpr ⟨g, hgS, hxg⟩)
  have hne : (componentEdges S).filter (x ∈ ·) ≠ {g} := fun hEq ↦ by
    rw [hEq, card_singleton] at h2; omega
  have hsubg : ({g} : Finset (Finset V)) ⊆ (componentEdges S).filter (x ∈ ·) :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hgS, hxg⟩)
  obtain ⟨e', he'⟩ := sdiff_nonempty.mpr fun hsub ↦ hne (Subset.antisymm hsub hsubg)
  rcases mem_sdiff.mp he' with ⟨he'F, he'g⟩
  rcases mem_filter.mp he'F with ⟨he'S, hxe'⟩
  exact ⟨e', he'S, hxe', fun h ↦ he'g (mem_singleton.mpr h)⟩

end ComponentSupport

/-! ### Connected traversal and Proposition 2.6 -/

section TraversalAndProp26

private lemma exists_adj_across_cut {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S T : Finset α} (hconn : (G.induce (S : Set α)).Connected)
    (hTS : T ⊆ S) (hTne : T.Nonempty) (hTneS : T ≠ S) :
    ∃ u ∈ T, ∃ w ∈ S \ T, G.Adj u w := by
  obtain ⟨a, haT⟩ := hTne
  obtain ⟨b, hbST⟩ := sdiff_nonempty.mpr fun hsub ↦ hTneS (Subset.antisymm hTS hsub)
  obtain ⟨p⟩ := hconn.preconnected ⟨a, hTS haT⟩ ⟨b, (mem_sdiff.mp hbST).1⟩
  suffices ∀ {x y : (S : Set α)} (q : (G.induce (S : Set α)).Walk x y),
      x.1 ∈ T → y.1 ∉ T → ∃ u ∈ T, ∃ w ∈ S \ T, G.Adj u w from
    this p haT (mem_sdiff.mp hbST).2
  intro x y q
  induction q with
  | nil => exact fun hx hy ↦ absurd hx hy
  | @cons u z y huz _ ih =>
    intro huT hyT
    by_cases hzT : z.1 ∈ T
    · exact ih hzT hyT
    · exact ⟨u.1, huT, z.1, mem_sdiff.mpr ⟨z.2, hzT⟩, huz⟩

private lemma exists_subset_card_edges_eq_aux {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset (BowTieVertex H)} {k : ℕ}
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hkS : k ≤ #(componentEdges S)) :
    ∀ n : ℕ, ∀ T ⊆ S, #(S \ T) = n → T.Nonempty →
      #(componentEdges T) ≤ k → #(componentVerts T) ≤ #(componentEdges T) + 3 →
      ∃ T' ⊆ S, #(componentEdges T') = k ∧ #(componentVerts T') ≤ k + 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hTS hn hTne hTk hTv
    by_cases hEq : #(componentEdges T) = k
    · exact ⟨T, hTS, hEq, by omega⟩
    · obtain ⟨u, huT, w, hwST, hadj⟩ :=
        exists_adj_across_cut hconn hTS hTne fun h ↦ by subst h; omega
      rcases mem_sdiff.mp hwST with ⟨hwS, hwT⟩
      have hlt : #(S \ insert w T) < n := hn ▸ card_sdiff_insert_lt hwS hwT
      rcases step_edges_verts huT hadj with ⟨g, _, hedges, hverts, hsdiff⟩
      by_cases hg : g ∈ componentEdges T
      · have heqE : componentEdges (insert w T) = componentEdges T := by
          rw [hedges, insert_eq_of_mem hg]
        have heqV : componentVerts (insert w T) = componentVerts T := by
          rw [componentVerts_def, componentVerts_def, heqE]
        exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
          (insert_nonempty w T) (heqE ▸ hTk) (heqV ▸ heqE ▸ hTv)
      · have hcardE : #(componentEdges (insert w T)) = #(componentEdges T) + 1 := by
          rw [hedges, card_insert_of_notMem hg]
        have hsub : componentVerts (insert w T) ⊆ (g \ componentVerts T) ∪ componentVerts T := by
          rw [hverts]; intro x hx; simp only [mem_union, mem_sdiff] at hx ⊢; tauto
        have hcardV : #(componentVerts (insert w T)) ≤ #(componentVerts T) + 1 :=
          (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
        exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
          (insert_nonempty w T) (by omega) (by omega)

/-- Edge-count criterion: any nonempty connected subset of `B_H` spanning at least `k ≥ 3`
hyperedges yields a `(k + 3, k)`-configuration in `H`. -/
theorem hasConfig_of_connected_card_edges_ge {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (BowTieVertex H)} (hSne : S.Nonempty)
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hcard : k ≤ #(componentEdges S)) : HasConfig H k := by
  obtain ⟨v₀, hv₀⟩ := hSne
  obtain ⟨T', _, hE', hV'⟩ := exists_subset_card_edges_eq_aux hconn hcard #(S \ {v₀}) {v₀}
    (singleton_subset_iff.mpr hv₀) rfl (singleton_nonempty v₀)
    (by rw [card_componentEdges_singleton]; omega)
    (by rw [card_componentVerts_singleton, card_componentEdges_singleton])
  exact hasConfig_iff.mpr ⟨componentEdges T', componentEdges_subset_edges T', hE', hV'⟩

private lemma choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

private lemma choose_three_le_cube (n : ℕ) : n.choose 3 ≤ n ^ 3 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ]; have := choose_two_le_sq m; nlinarith

private def compFinset {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : (bowTieGraph H).ConnectedComponent) [Fintype C] : Finset (BowTieVertex H) :=
  (Finset.univ : Finset C).map ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_compFinset_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : (bowTieGraph H).ConnectedComponent) [Fintype C] {v : BowTieVertex H} :
    v ∈ compFinset C ↔ v ∈ C.supp := by
  simp only [compFinset, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨⟨_, hx⟩, hEq⟩ ↦ hEq ▸ hx, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

private lemma connected_induce_compFinset {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : (bowTieGraph H).ConnectedComponent) [Fintype C] :
    ((bowTieGraph H).induce (compFinset C : Set (BowTieVertex H))).Connected := by
  have hcoe : (compFinset C : Set (BowTieVertex H)) = C.supp := by ext v; exact mem_compFinset_iff C
  rw [hcoe]; exact C.connected_toSimpleGraph

/-- If `B_H` has a connected component with at least `3 ^ (10 * k ^ 2)` vertices (`k ≥ 3`), then
`H` contains a `(k + 3, k)`-configuration. -/
theorem hasConfig_of_large_component {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {k : ℕ} (hk : 3 ≤ k) (C : (bowTieGraph H).ConnectedComponent) [Fintype C]
    (hC : 3 ^ (10 * k ^ 2) ≤ Fintype.card C) : HasConfig H k := by
  let S := compFinset C
  have hScard : #S = Fintype.card C := by simp [S, compFinset]
  have hSne : S.Nonempty := card_pos.mp (hScard ▸ lt_of_lt_of_le (by positivity) hC)
  have hcard_le : #S ≤ (#(componentEdges S)).choose 2 := by
    calc #S
      _ = #(S.image fun v ↦ v.pair) :=
        (card_image_of_injective S fun _ _ h ↦ BowTieVertex.ext h).symm
      _ ≤ #((componentEdges S).powersetCard 2) := card_le_card fun p hp ↦ by
        rcases mem_image.mp hp with ⟨v, hvS, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨fun e he ↦ mem_componentEdges_iff.mpr ⟨v, hvS, he⟩,
          (Finset.mem_powersetCard.mp v.mem_powersetCard).2⟩
      _ = (#(componentEdges S)).choose 2 := card_powersetCard 2 _
  have hEk : k ≤ #(componentEdges S) := by
    by_contra hlt; push Not at hlt
    have hch : (#(componentEdges S)).choose 2 ≤ k ^ 2 :=
      (Nat.choose_le_choose 2 (le_of_lt hlt)).trans (choose_two_le_sq k)
    have hpow : k ^ 2 < 3 ^ (10 * k ^ 2) :=
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact hasConfig_of_connected_card_edges_ge hk hSne (connected_induce_compFinset C) hEk

end TraversalAndProp26

/-! ### Degree-1 pruning and defect bound -/

section PruningAndDefect

variable {V : Type*} [DecidableEq V]

private noncomputable def subEdges (H : UniformHypergraph 3 V)
    (S : Finset (BowTieVertex H)) : Finset (Sym2 (BowTieVertex H)) := by
  classical
  exact (bowTieGraph H).edgeFinset.filter fun p ↦ ∀ v ∈ p, v ∈ S

private lemma mem_subEdges_iff {H : UniformHypergraph 3 V} {S : Finset (BowTieVertex H)}
    {p : Sym2 (BowTieVertex H)} :
    p ∈ subEdges H S ↔ p ∈ (bowTieGraph H).edgeSet ∧ ∀ v ∈ p, v ∈ S := by
  classical
  simp only [subEdges, mem_filter, SimpleGraph.mem_edgeFinset]

private lemma card_subEdges_eq_induce_set {H : UniformHypergraph 3 V} {S : Finset (BowTieVertex H)}
    {s : Set (BowTieVertex H)} (hs : ∀ v, v ∈ s ↔ v ∈ S) [Fintype s]
    [DecidableRel ((bowTieGraph H).induce s).Adj] :
    #(subEdges H S) = #((bowTieGraph H).induce s).edgeFinset := by
  let f : Sym2 s → Sym2 (BowTieVertex H) := Sym2.map Subtype.val
  have himg : ((bowTieGraph H).induce s).edgeFinset.image f = subEdges H S := by
    ext p; simp only [mem_image, SimpleGraph.mem_edgeFinset, mem_subEdges_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Sym2.ind with
      | _ u v =>
        refine ⟨hq, fun w hw ↦ ?_⟩
        rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
        exact (hs x.1).mp x.2
    · rintro ⟨hp, hall⟩
      induction p using Sym2.ind with
      | _ u v =>
        exact ⟨s(⟨u, (hs u).mpr (hall u (Sym2.mem_mk_left u v))⟩,
          ⟨v, (hs v).mpr (hall v (Sym2.mem_mk_right u v))⟩), hp, rfl⟩
  rw [← himg, card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma card_subEdges_eq_comp_toSimpleGraph {H : UniformHypergraph 3 V}
    (C : (bowTieGraph H).ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    #(subEdges H (compFinset C)) = #C.toSimpleGraph.edgeFinset := by
  let f : Sym2 C → Sym2 (BowTieVertex H) := Sym2.map Subtype.val
  have himg : C.toSimpleGraph.edgeFinset.image f = subEdges H (compFinset C) := by
    ext p; simp only [mem_image, SimpleGraph.mem_edgeFinset, mem_subEdges_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Sym2.ind with
      | _ u v =>
        refine ⟨hq, fun w hw ↦ ?_⟩
        rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
        exact (mem_compFinset_iff C).mpr x.2
    · rintro ⟨hp, hall⟩
      induction p using Sym2.ind with
      | _ u v =>
        exact ⟨s(⟨u, (mem_compFinset_iff C).mp (hall u (Sym2.mem_mk_left u v))⟩,
          ⟨v, (mem_compFinset_iff C).mp (hall v (Sym2.mem_mk_right u v))⟩), hp, rfl⟩
  rw [← himg, card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma exists_dense_connected_subset {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)} (hSne : S.Nonempty)
    (hdense : 3 * #S ≤ #(subEdges H S)) :
    ∃ C₀ ⊆ S, C₀.Nonempty ∧
      ((bowTieGraph H).induce (C₀ : Set (BowTieVertex H))).Connected ∧
      3 * #C₀ ≤ #(subEdges H C₀) := by
  classical
  let G : SimpleGraph (S : Set (BowTieVertex H)) := (bowTieGraph H).induce (S : Set _)
  let part (c : G.ConnectedComponent) : Finset (BowTieVertex H) :=
    S.filter fun v ↦ ∃ hv : v ∈ S, G.connectedComponentMk ⟨v, hv⟩ = c
  have hpart_disj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent) part := by
    intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases (mem_filter.mp hv₁).2 with ⟨_, hc₁⟩; rcases (mem_filter.mp hv₂).2 with ⟨_, hc₂⟩
    exact hne (hc₁.symm.trans hc₂)
  have hS_eq : S = (Finset.univ : Finset G.ConnectedComponent).biUnion part := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, part, mem_filter]
    exact ⟨fun hv ↦ ⟨G.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hE_eq : subEdges H S =
      (Finset.univ : Finset G.ConnectedComponent).biUnion fun c ↦ subEdges H (part c) := by
    ext p; simp only [mem_biUnion, mem_univ, true_and, mem_subEdges_iff]
    constructor
    · rintro ⟨hp, hall⟩
      induction p using Sym2.ind with
      | _ u v =>
        have hu := hall u (Sym2.mem_mk_left u v); have hv := hall v (Sym2.mem_mk_right u v)
        have hadjG : G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hp
        have hcomp := SimpleGraph.ConnectedComponent.sound hadjG.reachable
        refine ⟨G.connectedComponentMk ⟨u, hu⟩, hp, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact mem_filter.mpr ⟨hu, hu, rfl⟩
        · exact mem_filter.mpr ⟨hv, hv, hcomp.symm⟩
    · rintro ⟨c, hp, hall⟩
      exact ⟨hp, fun w hw ↦ (filter_subset _ _) (hall w hw)⟩
  have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
      (fun c ↦ subEdges H (part c)) := by
    intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    induction p using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.mp (hpart_disj (mem_univ c₁) (mem_univ c₂) hne)
        ((mem_subEdges_iff.mp hp₁).2 u (Sym2.mem_mk_left u v))
        ((mem_subEdges_iff.mp hp₂).2 u (Sym2.mem_mk_left u v))
  have hsumS : #S = ∑ c : G.ConnectedComponent, #(part c) := by
    conv_lhs => rw [hS_eq]
    exact card_biUnion fun _ h₁ _ h₂ hne ↦ hpart_disj h₁ h₂ hne
  have hsumE : #(subEdges H S) = ∑ c : G.ConnectedComponent, #(subEdges H (part c)) := by
    conv_lhs => rw [hE_eq]
    exact card_biUnion fun _ h₁ _ h₂ hne ↦ hE_disj h₁ h₂ hne
  have hex : ∃ c : G.ConnectedComponent, 3 * #(part c) ≤ #(subEdges H (part c)) := by
    by_contra hall; push Not at hall
    obtain ⟨v₀, hv₀⟩ := hSne
    have hlt := sum_lt_sum (fun c _ ↦ le_of_lt (hall c))
      ⟨G.connectedComponentMk ⟨v₀, hv₀⟩, mem_univ _, hall _⟩
    rw [← mul_sum, ← hsumS, ← hsumE] at hlt; omega
  obtain ⟨c₀, hc₀⟩ := hex
  have hc₀_ne : (part c₀).Nonempty := by
    obtain ⟨⟨v, hvS⟩, hv⟩ := c₀.nonempty_supp
    exact ⟨v, mem_filter.mpr ⟨hvS, hvS, (c₀.mem_supp_iff ⟨v, hvS⟩).mp hv⟩⟩
  have : Nonempty (part c₀ : Set (BowTieVertex H)) := hc₀_ne.to_subtype
  have hconn : ((bowTieGraph H).induce (part c₀ : Set (BowTieVertex H))).Connected := by
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    rcases (mem_filter.mp hu).2 with ⟨huS, hcu⟩; rcases (mem_filter.mp hv).2 with ⟨hvS, hcv⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hcu.trans hcv.symm)
    suffices ∀ {x y : (S : Set (BowTieVertex H))} (q : G.Walk x y),
        G.connectedComponentMk x = c₀ →
        ∃ hx : x.1 ∈ part c₀, ∃ hy : y.1 ∈ part c₀,
          ((bowTieGraph H).induce (part c₀ : Set (BowTieVertex H))).Reachable
            ⟨x.1, hx⟩ ⟨y.1, hy⟩ by
      obtain ⟨_, _, hr⟩ := this p hcu; exact hr
    intro x y q
    induction q with
    | @nil u =>
      intro hcu
      have hu : u.1 ∈ part c₀ := mem_filter.mpr ⟨u.2, u.2, hcu⟩
      exact ⟨hu, hu, SimpleGraph.Reachable.refl _⟩
    | @cons a z y haz _ ih =>
      intro hca
      have hcz := (SimpleGraph.ConnectedComponent.sound haz.reachable).symm.trans hca
      obtain ⟨hz, hy, hr⟩ := ih hcz
      have ha : a.1 ∈ part c₀ := mem_filter.mpr ⟨a.2, a.2, hca⟩
      have hadj : ((bowTieGraph H).induce (part c₀ : Set _)).Adj ⟨a.1, ha⟩ ⟨z.1, hz⟩ := haz
      exact ⟨ha, hy, hadj.reachable.trans hr⟩
  exact ⟨part c₀, filter_subset _ _, hc₀_ne, hconn, hc₀⟩

private def tripleOfEdge {H : UniformHypergraph 3 V} :
    Sym2 (BowTieVertex H) → Finset (Finset V) :=
  Sym2.lift ⟨fun u v ↦ u.pair ∪ v.pair, fun _ _ ↦ union_comm _ _⟩

private lemma tripleOfEdge_spec {H : UniformHypergraph 3 V} {C₀ : Finset (BowTieVertex H)}
    {p : Sym2 (BowTieVertex H)} (hp : p ∈ subEdges H C₀) :
    #(tripleOfEdge p) = 3 ∧ tripleOfEdge p ⊆ componentEdges C₀ ∧
    (∀ h₁ ∈ tripleOfEdge p, ∀ h₂ ∈ tripleOfEdge p, h₁ ≠ h₂ → #(h₁ ∩ h₂) = 1) ∧
    (∀ x : V, ¬ ∀ h ∈ tripleOfEdge p, x ∈ h) := by
  rcases mem_subEdges_iff.mp hp with ⟨hpE, hall⟩
  induction p using Sym2.ind with
  | _ u v =>
    have hu := hall u (Sym2.mem_mk_left u v); have hv := hall v (Sym2.mem_mk_right u v)
    rcases bowTieGraph_adj_iff.mp hpE with ⟨e₁, f₁, g₁, hu_p, hv_p, hef, hfg, heg, hemp⟩
    have he₁ : e₁ ∈ componentEdges C₀ := mem_componentEdges_iff.mpr ⟨u, hu, hu_p ▸ by simp⟩
    have hf₁ : f₁ ∈ componentEdges C₀ := mem_componentEdges_iff.mpr ⟨u, hu, hu_p ▸ by simp⟩
    have hg₁ : g₁ ∈ componentEdges C₀ := mem_componentEdges_iff.mpr ⟨v, hv, hv_p ▸ by simp⟩
    have htEq : tripleOfEdge s(u, v) = {e₁, f₁, g₁} := by
      change u.pair ∪ v.pair = _; rw [hu_p, hv_p]; ext h; simp
    have hce := H.edge_card e₁ (componentEdges_subset_edges C₀ he₁)
    have hcf := H.edge_card f₁ (componentEdges_subset_edges C₀ hf₁)
    have h12 : e₁ ≠ f₁ := fun h ↦ by subst h; rw [inter_self] at hef; omega
    have h23 : f₁ ≠ g₁ := fun h ↦ by subst h; rw [inter_self] at hfg; omega
    have h13 : e₁ ≠ g₁ := fun h ↦ by subst h; rw [inter_self] at heg; omega
    rw [htEq]
    refine ⟨by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23],
      fun h hh ↦ by
        simp only [mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl | rfl <;> assumption,
      fun h₁ hh₁ h₂ hh₂ hne ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [mem_insert, mem_singleton] at hh₁ hh₂
      rcases hh₁ with rfl | rfl | rfl <;> rcases hh₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | assumption | rwa [inter_comm]
    · have hmem : x ∈ e₁ ∩ f₁ ∩ g₁ :=
        mem_inter.mpr ⟨mem_inter.mpr ⟨hx e₁ (by simp), hx f₁ (by simp)⟩, hx g₁ (by simp)⟩
      rw [hemp] at hmem; exact notMem_empty x hmem

private lemma deg_bowtie_in_triples_le_two {H : UniformHypergraph 3 V} (hH : H.IsLinear)
    {C₀ : Finset (BowTieVertex H)} {e : Finset V} (he : e ∈ componentEdges C₀)
    {z : V} (hze : z ∈ e) (hzuniq : ∀ e' ∈ componentEdges C₀, z ∈ e' → e' = e)
    {𝒯 : Finset (Finset (Finset V))}
    (h𝒯 : ∀ t ∈ 𝒯, #t = 3 ∧ t ⊆ componentEdges C₀ ∧
      (∀ h₁ ∈ t, ∀ h₂ ∈ t, h₁ ≠ h₂ → #(h₁ ∩ h₂) = 1) ∧ ∀ x : V, ¬ ∀ h ∈ t, x ∈ h)
    {v : BowTieVertex H} (hvC₀ : v ∈ C₀) (hev : e ∈ v.pair) :
    #{t ∈ 𝒯 | v.pair ⊆ t} ≤ 2 := by
  classical
  rcases v.exists_pair with ⟨e', f', hv_p, _, _, hne', hinter'⟩
  have hex_f : ∃ f : Finset V, v.pair = {e, f} ∧ f ∈ componentEdges C₀ ∧ f ≠ e ∧
      #(e ∩ f) = 1 := by
    rw [hv_p] at hev
    rcases mem_insert.mp hev with h | h
    · subst h
      exact ⟨f', hv_p, mem_componentEdges_iff.mpr ⟨v, hvC₀,
        hv_p ▸ mem_insert_of_mem (mem_singleton_self f')⟩, hne'.symm, hinter'⟩
    · have hf' : f' = e := (mem_singleton.mp h).symm
      subst hf'
      exact ⟨e', hv_p.trans (pair_comm _ _), mem_componentEdges_iff.mpr ⟨v, hvC₀,
        hv_p ▸ mem_insert_self e' {f'}⟩, hne', inter_comm e' f' ▸ hinter'⟩
  rcases hex_f with ⟨f, hv_ef, hfF, hfe, hef⟩
  obtain ⟨a, ha_eq⟩ := card_eq_one.mp hef
  rcases mem_inter.mp (ha_eq ▸ mem_singleton_self a) with ⟨hae, haf⟩
  have haz : a ≠ z := fun h ↦ hfe (hzuniq f hfF (h ▸ haf))
  have he_rem : #(e \ {z, a}) = 1 := by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hze, singleton_subset_iff.mpr hae⟩),
      H.edge_card e (componentEdges_subset_edges C₀ he), card_pair haz.symm]
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp he_rem
  have hb_mem : b ∈ e \ {z, a} := hb_eq ▸ mem_singleton_self b
  have hbe : b ∈ e := (mem_sdiff.mp hb_mem).1
  have hba : b ≠ a := fun h ↦ (mem_sdiff.mp hb_mem).2 (by subst h; simp)
  have hthird : ∀ t ∈ 𝒯.filter (v.pair ⊆ ·),
      ∃ g ∈ componentEdges C₀, t = {e, f, g} ∧ b ∈ g ∧ ∃ w ∈ f.erase a, w ∈ g := by
    intro t ht
    rcases mem_filter.mp ht with ⟨ht𝒯, hvsub⟩
    rcases h𝒯 t ht𝒯 with ⟨ht3, htF, hpair, hemp⟩
    have he_in : e ∈ t := hvsub (hv_ef ▸ by simp)
    have hf_in : f ∈ t := hvsub (hv_ef ▸ by simp)
    have hrem : #(t \ {e, f}) = 1 := by
      rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨he_in, singleton_subset_iff.mpr hf_in⟩),
        ht3, card_pair hfe.symm]
    obtain ⟨g, hg_eq⟩ := card_eq_one.mp hrem
    have hg_sd : g ∈ t \ {e, f} := hg_eq ▸ mem_singleton_self g
    have hg_in : g ∈ t := (mem_sdiff.mp hg_sd).1
    have hge : g ≠ e := fun h ↦ (mem_sdiff.mp hg_sd).2 (by subst h; simp)
    have hgf : g ≠ f := fun h ↦ (mem_sdiff.mp hg_sd).2 (by subst h; simp)
    have ht_efg : t = {e, f, g} := Eq.symm <| eq_of_subset_of_card_le
      (fun h hh ↦ by
        simp only [mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl | rfl <;> assumption)
      (by rw [ht3, card_insert_of_notMem (by simp [hfe.symm, hge.symm]), card_pair hgf.symm])
    have hgF := htF hg_in
    have hno3 : ∀ x : V, ¬ (x ∈ e ∧ x ∈ f ∧ x ∈ g) := fun x ⟨h1, h2, h3⟩ ↦
      hemp x fun h hh ↦ by
        rw [ht_efg] at hh; simp only [mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl | rfl <;> assumption
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [hpair e he_in g hg_in hge.symm]; omega)
    rcases mem_inter.mp hy with ⟨hye, hyg⟩
    have hyz : y ≠ z := fun h ↦ hge (hzuniq g hgF (h ▸ hyg))
    have hya : y ≠ a := fun h ↦ hno3 a ⟨hae, haf, h ▸ hyg⟩
    have hyb : y = b := mem_singleton.mp (hb_eq ▸ mem_sdiff.mpr ⟨hye, by simp [hyz, hya]⟩)
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [hpair f hf_in g hg_in hgf.symm]; omega)
    rcases mem_inter.mp hw with ⟨hwf, hwg⟩
    exact ⟨g, hgF, ht_efg, hyb ▸ hyg, w,
      mem_erase.mpr ⟨fun h ↦ hno3 a ⟨hae, haf, h ▸ hwg⟩, hwf⟩, hwg⟩
  let S_v := 𝒯.filter (v.pair ⊆ ·)
  let pickW (t : Finset (Finset V)) : V :=
    if ht : t ∈ S_v then (hthird t ht).choose_spec.2.2.2.choose else a
  have hpick_inj : Set.InjOn pickW (S_v : Set (Finset (Finset V))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' : t₁ ∈ S_v := ht₁; have ht₂' : t₂ ∈ S_v := ht₂
    have h1 : pickW t₁ = (hthird t₁ ht₁').choose_spec.2.2.2.choose := by simp [pickW, ht₁']
    have h2 : pickW t₂ = (hthird t₂ ht₂').choose_spec.2.2.2.choose := by simp [pickW, ht₂']
    rw [h1, h2] at heq
    have hg₁ := (hthird t₁ ht₁').choose_spec; have hw₁ := hg₁.2.2.2.choose_spec
    have hg₂ := (hthird t₂ ht₂').choose_spec; have hw₂ := hg₂.2.2.2.choose_spec
    have hbw₁ : b ≠ hg₁.2.2.2.choose := fun h ↦
      hba (mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨hbe, h ▸ (mem_erase.mp hw₁.1).2⟩))
    have hg_eq : (hthird t₁ ht₁').choose = (hthird t₂ ht₂').choose :=
      hH.eq_of_pair_subset (componentEdges_subset_edges C₀ hg₁.1)
        (componentEdges_subset_edges C₀ hg₂.1) hbw₁ hg₁.2.2.1 hw₁.2 hg₂.2.2.1 (heq ▸ hw₂.2)
    rw [hg₁.2.1, hg₂.2.1, hg_eq]
  calc #S_v
    _ = #(S_v.image pickW) := (card_image_of_injOn hpick_inj).symm
    _ ≤ #(f.erase a) := card_le_card fun w hw ↦ by
      rcases mem_image.mp hw with ⟨t, ht, rfl⟩
      simpa [pickW, ht] using (hthird t ht).choose_spec.2.2.2.choose_spec.1
    _ = 2 := by rw [card_erase_of_mem haf, H.edge_card f (componentEdges_subset_edges C₀ hfF)]

private lemma card_edges_in_subset_le_choose {H : UniformHypergraph 3 V}
    {W : Finset (BowTieVertex H)} {E : Finset (Sym2 (BowTieVertex H))}
    (hE : ∀ p ∈ E, p ∈ (bowTieGraph H).edgeSet ∧ ∀ v ∈ p, v ∈ W) :
    #E ≤ (#W).choose 2 := by
  have hinj : Set.InjOn Sym2.toFinset (E : Set (Sym2 (BowTieVertex H))) :=
      fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    have h1 := (hE p₁ hp₁).1
    induction p₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction p₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne₁ : u₁ ≠ v₁ := (bowTieGraph H).ne_of_adj h1
        have hu₁ := Sym2.mem_toFinset.mp (hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u₁ v₁))
        have hv₁ := Sym2.mem_toFinset.mp (hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u₁ v₁))
        rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact absurd rfl hne₁
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne₁
  have hsub : E.image Sym2.toFinset ⊆ W.powersetCard 2 := fun s hs ↦ by
    rcases mem_image.mp hs with ⟨p, hp, rfl⟩
    rcases hE p hp with ⟨hpE, hall⟩
    induction p using Sym2.ind with
    | _ u v =>
      refine Finset.mem_powersetCard.mpr ⟨fun w hw ↦ hall w (Sym2.mem_toFinset.mp hw), ?_⟩
      have : s(u, v).toFinset = {u, v} := by ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]
      rw [this, card_pair ((bowTieGraph H).ne_of_adj hpE)]
  calc #E = #(E.image Sym2.toFinset) := (card_image_of_injOn hinj).symm
    _ ≤ #(W.powersetCard 2) := card_le_card hsub
    _ = (#W).choose 2 := card_powersetCard 2 W

private lemma prune_degree_one_edge {H : UniformHypergraph 3 V} (hH : H.IsLinear)
    {C₀ : Finset (BowTieVertex H)} (hC₀ne : C₀.Nonempty)
    (hdense : 3 * #C₀ ≤ #(subEdges H C₀))
    {e : Finset V} (he : e ∈ componentEdges C₀)
    {z : V} (hze : z ∈ e) (hzuniq : ∀ e' ∈ componentEdges C₀, z ∈ e' → e' = e) :
    let X := C₀.filter fun v ↦ e ∈ v.pair
    (C₀ \ X).Nonempty ∧ 3 * #(C₀ \ X) ≤ #(subEdges H (C₀ \ X)) := by
  classical
  intro X
  let incEdges := (subEdges H C₀).filter fun p ↦ ∃ u ∈ X, u ∈ p
  let 𝒯 := incEdges.image tripleOfEdge
  have hXsub : X ⊆ C₀ := filter_subset _ _
  have hdisj_sub : Disjoint (subEdges H (C₀ \ X)) incEdges := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases (mem_filter.mp hp₂).2 with ⟨u, huX, hup⟩
    exact (mem_sdiff.mp ((mem_subEdges_iff.mp hp₁).2 u hup)).2 huX
  have hunion_sub : subEdges H C₀ = subEdges H (C₀ \ X) ∪ incEdges := by
    ext p; simp only [mem_union, incEdges, mem_filter, mem_subEdges_iff]
    exact ⟨fun hp ↦ if hex : ∃ u ∈ X, u ∈ p then Or.inr ⟨hp, hex⟩ else
        Or.inl ⟨hp.1, fun w hw ↦ mem_sdiff.mpr ⟨hp.2 w hw, fun hwX ↦ hex ⟨w, hwX, hw⟩⟩⟩,
      fun h ↦ h.elim (fun ⟨hE, ha⟩ ↦ ⟨hE, fun w hw ↦ (mem_sdiff.mp (ha w hw)).1⟩) And.left⟩
  have hcard_split : #(subEdges H C₀) = #(subEdges H (C₀ \ X)) + #incEdges := by
    rw [hunion_sub, card_union_of_disjoint hdisj_sub]
  have h𝒯_spec : ∀ t ∈ 𝒯, #t = 3 ∧ t ⊆ componentEdges C₀ ∧
      (∀ h₁ ∈ t, ∀ h₂ ∈ t, h₁ ≠ h₂ → #(h₁ ∩ h₂) = 1) ∧ ∀ x : V, ¬ ∀ h ∈ t, x ∈ h := fun t ht ↦ by
    rcases mem_image.mp ht with ⟨p, hp, rfl⟩; exact tripleOfEdge_spec (mem_filter.mp hp).1
  have h𝒯_mem_e : ∀ t ∈ 𝒯, e ∈ t := fun t ht ↦ by
    rcases mem_image.mp ht with ⟨p, hp, rfl⟩
    rcases (mem_filter.mp hp).2 with ⟨u, huX, hup⟩
    induction p using Sym2.ind with
    | _ w₁ w₂ =>
      rcases Sym2.mem_iff.mp hup with rfl | rfl
      · exact mem_union_left _ (mem_filter.mp huX).2
      · exact mem_union_right _ (mem_filter.mp huX).2
  let kX (t : Finset (Finset V)) : ℕ := #{v ∈ X | v.pair ⊆ t}
  let fiber (t : Finset (Finset V)) := incEdges.filter fun p ↦ tripleOfEdge p = t
  have hkX_ge : ∀ t ∈ 𝒯, 1 ≤ kX t := fun t ht ↦ by
    rcases mem_image.mp ht with ⟨p, hp, rfl⟩
    rcases (mem_filter.mp hp).2 with ⟨u, huX, hup⟩
    have husub : u.pair ⊆ tripleOfEdge p := by
      induction p using Sym2.ind with
      | _ w₁ w₂ => rcases Sym2.mem_iff.mp hup with rfl | rfl <;> simp [tripleOfEdge]
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huX, husub⟩⟩
  have hkX_le : ∀ t ∈ 𝒯, kX t ≤ 2 := fun t ht ↦ by
    have hte := h𝒯_mem_e t ht; have ht3 := (h𝒯_spec t ht).1
    have hsub : (X.filter fun v ↦ v.pair ⊆ t).image (fun v ↦ v.pair) ⊆
        (t.erase e).image fun f ↦ ({e, f} : Finset (Finset V)) := fun q hq ↦ by
      rcases mem_image.mp hq with ⟨v, hv, rfl⟩
      rcases mem_filter.mp hv with ⟨hvX, hvsub⟩
      have hev : e ∈ v.pair := (mem_filter.mp hvX).2
      rcases v.exists_pair with ⟨e', f', hv_p, _, _, hne', _⟩
      rw [hv_p] at hev hvsub ⊢
      rcases mem_insert.mp hev with h | h
      · subst h; exact mem_image.mpr ⟨f', mem_erase.mpr ⟨hne'.symm, hvsub (by simp)⟩, rfl⟩
      · have hf' : f' = e := (mem_singleton.mp h).symm
        subst hf'; exact mem_image.mpr ⟨e', mem_erase.mpr ⟨hne', hvsub (by simp)⟩, pair_comm _ _⟩
    calc kX t = #((X.filter fun v ↦ v.pair ⊆ t).image fun v ↦ v.pair) :=
          (card_image_of_injective _ fun _ _ h ↦ BowTieVertex.ext h).symm
      _ ≤ #((t.erase e).image fun f ↦ ({e, f} : Finset (Finset V))) := card_le_card hsub
      _ ≤ #(t.erase e) := card_image_le
      _ = 2 := by rw [card_erase_of_mem hte, ht3]
  have hfiber_ch : ∀ t ∈ 𝒯, #(fiber t) ≤ (#(C₀.filter fun v ↦ v.pair ⊆ t)).choose 2 := fun t _ ↦
    card_edges_in_subset_le_choose fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpinc, hpt⟩
      rcases mem_subEdges_iff.mp (mem_filter.mp hpinc).1 with ⟨hpE, hall⟩
      refine ⟨hpE, fun w hw ↦ mem_filter.mpr ⟨hall w hw, ?_⟩⟩
      induction p using Sym2.ind with
      | _ u v => rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rw [← hpt] <;> simp [tripleOfEdge]
  have hW_le_kX_add : ∀ t ∈ 𝒯, #(C₀.filter fun v ↦ v.pair ⊆ t) ≤ kX t + 1 := fun t ht ↦ by
    have hte := h𝒯_mem_e t ht; have ht3 := (h𝒯_spec t ht).1
    have hsub : (C₀.filter fun v ↦ v.pair ⊆ t).image (fun v ↦ v.pair) ⊆
        insert (t.erase e) ((X.filter fun v ↦ v.pair ⊆ t).image fun v ↦ v.pair) := fun q hq ↦ by
      rcases mem_image.mp hq with ⟨v, hv, rfl⟩
      rcases mem_filter.mp hv with ⟨hvC, hvsub⟩
      by_cases hev : e ∈ v.pair
      · exact mem_insert_of_mem
          (mem_image_of_mem _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hvC, hev⟩, hvsub⟩))
      · have hqsub : v.pair ⊆ t.erase e := fun g hg ↦ mem_erase.mpr ⟨fun h ↦ hev (h ▸ hg), hvsub hg⟩
        have hq2 := (Finset.mem_powersetCard.mp v.mem_powersetCard).2
        have her2 : #(t.erase e) = 2 := by rw [card_erase_of_mem hte, ht3]
        exact mem_insert_self _ _ |> fun h ↦ (eq_of_subset_of_card_le hqsub (by omega)) ▸ h
    calc #(C₀.filter fun v ↦ v.pair ⊆ t)
      _ = #((C₀.filter fun v ↦ v.pair ⊆ t).image fun v ↦ v.pair) :=
        (card_image_of_injective _ fun _ _ h ↦ BowTieVertex.ext h).symm
      _ ≤ #(insert (t.erase e) ((X.filter fun v ↦ v.pair ⊆ t).image fun v ↦ v.pair)) :=
        card_le_card hsub
      _ ≤ #((X.filter fun v ↦ v.pair ⊆ t).image fun v ↦ v.pair) + 1 := card_insert_le _ _
      _ = kX t + 1 := by rw [card_image_of_injective _ fun _ _ h ↦ BowTieVertex.ext h]
  have hdouble : ∑ t ∈ 𝒯, kX t ≤ 2 * #X := by
    have hswap : ∑ t ∈ 𝒯, kX t = ∑ v ∈ X, #{t ∈ 𝒯 | v.pair ⊆ t} := by
      simp only [kX, card_filter]; exact sum_comm
    rw [hswap]
    exact (sum_le_sum fun v hvX ↦
      deg_bowtie_in_triples_le_two hH he hze hzuniq h𝒯_spec (hXsub hvX) (mem_filter.mp hvX).2).trans
      (by simp [mul_comm])
  have hinc_eq : #incEdges = ∑ t ∈ 𝒯, #(fiber t) :=
    card_eq_sum_card_fiberwise (f := tripleOfEdge) fun p hp ↦ mem_image_of_mem _ hp
  have hinc_le : #incEdges ≤ 3 * #X := by
    have h2 : 2 * #incEdges ≤ 3 * (2 * #X) := by
      calc 2 * #incEdges = ∑ t ∈ 𝒯, 2 * #(fiber t) := by rw [hinc_eq, mul_sum]
        _ ≤ ∑ t ∈ 𝒯, 3 * kX t := sum_le_sum fun t ht ↦ by
          have h1 := hkX_ge t ht; have h2 := hkX_le t ht
          have hw := hW_le_kX_add t ht; have hch := hfiber_ch t ht
          by_cases hk1 : kX t = 1
          · have hle2 : #(C₀.filter fun v ↦ v.pair ⊆ t) ≤ 2 := by omega
            have : #(fiber t) ≤ (2 : ℕ).choose 2 := hch.trans (Nat.choose_le_choose 2 hle2)
            have : (2 : ℕ).choose 2 = 1 := rfl; omega
          · have hle3 : #(C₀.filter fun v ↦ v.pair ⊆ t) ≤ 3 := by omega
            have : #(fiber t) ≤ (3 : ℕ).choose 2 := hch.trans (Nat.choose_le_choose 2 hle3)
            have : (3 : ℕ).choose 2 = 3 := rfl; omega
        _ = 3 * ∑ t ∈ 𝒯, kX t := (mul_sum _ _ _).symm
        _ ≤ 3 * (2 * #X) := Nat.mul_le_mul_left 3 hdouble
    omega
  have hne_sdiff : (C₀ \ X).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hXC₀ : X = C₀ := Subset.antisymm hXsub (sdiff_eq_empty_iff_subset.mp hemp)
    have hsubE_eq : subEdges H C₀ = incEdges := by
      have : subEdges H (C₀ \ X) = ∅ := by
        rw [hemp]; ext p; simp only [mem_subEdges_iff, notMem_empty, iff_false, not_and]
        intro _ hall; induction p using Sym2.ind with | _ u v => exact hall u (Sym2.mem_mk_left u v)
      rw [hunion_sub, this, empty_union]
    have hle_X : 2 * #(subEdges H C₀) ≤ 2 * #X := by
      calc 2 * #(subEdges H C₀) = ∑ t ∈ 𝒯, 2 * #(fiber t) := by rw [hsubE_eq, hinc_eq, mul_sum]
        _ ≤ ∑ t ∈ 𝒯, kX t := sum_le_sum fun t ht ↦ by
          have hch := hfiber_ch t ht
          rw [show #(C₀.filter fun v ↦ v.pair ⊆ t) = kX t by rw [← hXC₀]] at hch
          have h1 := hkX_ge t ht; have h2 := hkX_le t ht
          by_cases hk1 : kX t = 1
          · have : #(fiber t) ≤ (1 : ℕ).choose 2 := hk1 ▸ hch
            have : (1 : ℕ).choose 2 = 0 := rfl; omega
          · have hk2 : kX t = 2 := by omega
            have : #(fiber t) ≤ (2 : ℕ).choose 2 := hk2 ▸ hch
            have : (2 : ℕ).choose 2 = 1 := rfl; omega
        _ ≤ 2 * #X := hdouble
    have hpos : 0 < #C₀ := card_pos.mpr hC₀ne
    rw [hXC₀] at hle_X; omega
  have hcard_C₀ : #C₀ = #(C₀ \ X) + #X := (card_sdiff_add_card_eq_card hXsub).symm
  exact ⟨hne_sdiff, by omega⟩

private lemma exists_dense_connected_minDegree_ge_two_aux {H : UniformHypergraph 3 V}
    (hH : H.IsLinear) :
    ∀ m : ℕ, ∀ S : Finset (BowTieVertex H), #(componentEdges S) = m → S.Nonempty →
      3 * #S ≤ #(subEdges H S) →
      ∃ S' ⊆ S, S'.Nonempty ∧
        ((bowTieGraph H).induce (S' : Set (BowTieVertex H))).Connected ∧
        3 * #S' ≤ #(subEdges H S') ∧
        ∀ x ∈ componentVerts S', 2 ≤ #{e ∈ componentEdges S' | x ∈ e} := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hm hSne hdense
    obtain ⟨C₀, hC₀S, hC₀ne, hC₀conn, hC₀dense⟩ := exists_dense_connected_subset hSne hdense
    by_cases hdeg : ∀ x ∈ componentVerts C₀, 2 ≤ #{e ∈ componentEdges C₀ | x ∈ e}
    · exact ⟨C₀, hC₀S, hC₀ne, hC₀conn, hC₀dense, hdeg⟩
    · push Not at hdeg
      obtain ⟨z, hzV, hzlt⟩ := hdeg
      obtain ⟨e, heF, hze⟩ := mem_componentVerts_iff.mp hzV
      have hzuniq : ∀ e' ∈ componentEdges C₀, z ∈ e' → e' = e := fun e' he' hze' ↦ by
        by_contra hne
        have hpair : ({e, e'} : Finset (Finset V)) ⊆ (componentEdges C₀).filter (z ∈ ·) :=
            fun g hg ↦ by
          rcases mem_insert.mp hg with rfl | hg
          · exact mem_filter.mpr ⟨heF, hze⟩
          · exact (mem_singleton.mp hg) ▸ mem_filter.mpr ⟨he', hze'⟩
        have h2 : 2 ≤ #{e ∈ componentEdges C₀ | z ∈ e} :=
          (card_pair (Ne.symm hne)).symm.trans_le (card_le_card hpair)
        omega
      obtain ⟨hS₁ne, hS₁dense⟩ := prune_degree_one_edge hH hC₀ne hC₀dense heF hze hzuniq
      let S₁ := C₀ \ C₀.filter fun v ↦ e ∈ v.pair
      have he_notMem : e ∉ componentEdges S₁ := fun hmem ↦ by
        rcases mem_componentEdges_iff.mp hmem with ⟨v, hvS₁, hev⟩
        exact (mem_sdiff.mp hvS₁).2 (mem_filter.mpr ⟨(mem_sdiff.mp hvS₁).1, hev⟩)
      have hE_lt : #(componentEdges S₁) < m := by
        rw [← hm]
        have hssub : componentEdges S₁ ⊂ componentEdges C₀ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨componentEdges_mono sdiff_subset, fun hEq ↦ he_notMem (hEq ▸ heF)⟩
        exact (card_lt_card hssub).trans_le (card_le_card (componentEdges_mono hC₀S))
      obtain ⟨S', hS'S₁, hS'ne, hS'conn, hS'dense, hS'deg⟩ := ih _ hE_lt S₁ rfl hS₁ne hS₁dense
      exact ⟨S', hS'S₁.trans (sdiff_subset.trans hC₀S), hS'ne, hS'conn, hS'dense, hS'deg⟩

/-- Degree-1 pruning: any nonempty dense subset `S` of `B_H` (where `H` is linear) contains a
nonempty connected dense subset `S' ⊆ S` whose spanned hyperedges have minimum vertex degree at
least `2`. -/
theorem exists_dense_connected_minDegree_ge_two {H : UniformHypergraph 3 V} (hH : H.IsLinear)
    {S : Finset (BowTieVertex H)} (hSne : S.Nonempty)
    [DecidableRel ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Adj]
    (hdense : 3 * #S ≤ #((bowTieGraph H).induce (S : Set (BowTieVertex H))).edgeFinset) :
    ∃ S' ⊆ S, S'.Nonempty ∧
      ((bowTieGraph H).induce (S' : Set (BowTieVertex H))).Connected ∧
      (∀ [DecidableRel ((bowTieGraph H).induce (S' : Set (BowTieVertex H))).Adj],
        3 * #S' ≤ #((bowTieGraph H).induce (S' : Set (BowTieVertex H))).edgeFinset) ∧
      ∀ x ∈ componentVerts S', 2 ≤ #{e ∈ componentEdges S' | x ∈ e} := by
  rw [← card_subEdges_eq_induce_set (S := S) (fun _ ↦ Iff.rfl)] at hdense
  obtain ⟨S', hS'S, hS'ne, hS'conn, hS'dense, hS'deg⟩ :=
    exists_dense_connected_minDegree_ge_two_aux hH #(componentEdges S) S rfl hSne hdense
  refine ⟨S', hS'S, hS'ne, hS'conn, ?_, hS'deg⟩
  intro _
  rwa [← card_subEdges_eq_induce_set (S := S') (fun _ ↦ Iff.rfl)]

private lemma card_verts_le_card_edges_add_two_aux {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)}
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hdeg : ∀ x ∈ componentVerts S, 2 ≤ #{e ∈ componentEdges S | x ∈ e}) :
    ∀ n : ℕ, ∀ T ⊆ S, #(S \ T) = n → T.Nonempty →
      componentEdges T ≠ componentEdges S →
      #(componentVerts T) ≤ #(componentEdges T) + 3 →
      #(componentVerts S) ≤ #(componentEdges S) + 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hTS hn hTne hEne hTv
    obtain ⟨u, huT, w, hwST, hadj⟩ :=
      exists_adj_across_cut hconn hTS hTne fun h ↦ hEne (congrArg componentEdges h)
    rcases mem_sdiff.mp hwST with ⟨hwS, hwT⟩
    have hlt : #(S \ insert w T) < n := hn ▸ card_sdiff_insert_lt hwS hwT
    rcases step_edges_verts huT hadj with ⟨g, _, hedges, hverts, hsdiff⟩
    by_cases hg : g ∈ componentEdges T
    · have heqE : componentEdges (insert w T) = componentEdges T := by
        rw [hedges, insert_eq_of_mem hg]
      have heqV : componentVerts (insert w T) = componentVerts T := by
        rw [componentVerts_def, componentVerts_def, heqE]
      exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
        (insert_nonempty w T) (heqE ▸ hEne) (heqV ▸ heqE ▸ hTv)
    · have hcardE : #(componentEdges (insert w T)) = #(componentEdges T) + 1 := by
        rw [hedges, card_insert_of_notMem hg]
      by_cases hE₁ : componentEdges (insert w T) = componentEdges S
      · have hg_sub : g ⊆ componentVerts T := fun x hxg ↦ by
          obtain ⟨e', he'S, hxe', he'g⟩ :=
            exists_other_edge_mem hdeg (hE₁ ▸ hedges ▸ mem_insert_self g _) hxg
          rw [← hE₁, hedges] at he'S
          rcases mem_insert.mp he'S with rfl | he'T
          · exact absurd rfl he'g
          · exact mem_componentVerts_iff.mpr ⟨e', he'T, hxe'⟩
        have hVS : componentVerts S = componentVerts T := by
          rw [componentVerts_def, ← hE₁, ← componentVerts_def, hverts]
          exact union_eq_right.mpr hg_sub
        rw [hVS, ← hE₁, hcardE]; omega
      · have hsub : componentVerts (insert w T) ⊆ (g \ componentVerts T) ∪ componentVerts T := by
          rw [hverts]; intro x hx; simp only [mem_union, mem_sdiff] at hx ⊢; tauto
        have hcardV : #(componentVerts (insert w T)) ≤ #(componentVerts T) + 1 :=
          (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
        exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
          (insert_nonempty w T) hE₁ (by omega)

/-- Defect bound: if `S` is nonempty, connected in `B_H`, and every vertex in `componentVerts S`
lies in at least `2` hyperedges of `componentEdges S`, then
`#(componentVerts S) ≤ #(componentEdges S) + 2`. -/
theorem card_verts_le_card_edges_add_two {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)} (hSne : S.Nonempty)
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hdeg : ∀ x ∈ componentVerts S, 2 ≤ #{e ∈ componentEdges S | x ∈ e}) :
    #(componentVerts S) ≤ #(componentEdges S) + 2 := by
  obtain ⟨v₀, hv₀⟩ := hSne
  have hEne : componentEdges {v₀} ≠ componentEdges S := fun hEq ↦ by
    rcases v₀.exists_pair with ⟨e, f, hv₀p, heH, _, _, hinter⟩
    have hsplit := card_sdiff_add_card_inter e f
    rw [H.edge_card e heH, hinter] at hsplit
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(e \ f))
    rcases mem_sdiff.mp hx with ⟨hxe, hxf⟩
    have heS : e ∈ componentEdges S :=
      hEq ▸ mem_componentEdges_iff.mpr ⟨v₀, mem_singleton_self v₀, hv₀p ▸ mem_insert_self e {f}⟩
    obtain ⟨e', he'S, hxe', he'e⟩ := exists_other_edge_mem hdeg heS hxe
    rcases mem_componentEdges_iff.mp (hEq.symm ▸ he'S) with ⟨v, hv, he'v⟩
    rw [mem_singleton.mp hv, hv₀p] at he'v
    rcases mem_insert.mp he'v with rfl | h
    · exact he'e rfl
    · exact hxf (mem_singleton.mp h ▸ hxe')
  exact card_verts_le_card_edges_add_two_aux hconn hdeg #(S \ {v₀}) {v₀}
    (singleton_subset_iff.mpr hv₀) rfl (singleton_nonempty v₀) hEne
    (by rw [card_componentVerts_singleton, card_componentEdges_singleton])

end PruningAndDefect

/-! ### Core-anchored petal bounds and Proposition 2.7 -/

section PetalsAndProp27

variable {V : Type*} [DecidableEq V]

private lemma componentVerts_sdiff_eq_petal_biUnion {H : UniformHypergraph 3 V}
    (S T : Finset (BowTieVertex H)) (K : Finset V) :
    componentVerts T \ K =
      ((componentEdges T \ (componentEdges S).filter (· ⊆ K)).biUnion id) \ K := by
  ext x; simp only [mem_sdiff, mem_componentVerts_iff, mem_biUnion, id_eq, mem_filter]
  exact ⟨fun ⟨⟨e, heT, hxe⟩, hxK⟩ ↦ ⟨⟨e, ⟨heT, fun ⟨_, heK⟩ ↦ hxK (heK hxe)⟩, hxe⟩, hxK⟩,
    fun ⟨⟨e, ⟨heT, _⟩, hxe⟩, hxK⟩ ↦ ⟨⟨e, heT, hxe⟩, hxK⟩⟩

private lemma exists_straddling_bowtie {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)} {K : Finset V}
    (hK₀ : ((componentEdges S).filter (· ⊆ K)).Nonempty)
    (hno : ∀ v ∈ S, ∃ e ∈ v.pair, ¬ e ⊆ K) :
    ∃ v₀ ∈ S,
      #(componentEdges {v₀} \ (componentEdges S).filter (· ⊆ K)) = 1 ∧
      #(componentVerts {v₀} \ K) ≤ 2 := by
  obtain ⟨e₁, he₁⟩ := hK₀
  rcases mem_filter.mp he₁ with ⟨he₁S, he₁K⟩
  rcases mem_componentEdges_iff.mp he₁S with ⟨v₀, hv₀S, he₁v₀⟩
  rcases v₀.exists_pair with ⟨a, b, hv₀p, haH, hbH, _, hinter⟩
  have hex_e₂ : ∃ e₂ : Finset V, v₀.pair = {e₁, e₂} ∧ e₂ ∈ H.edges ∧ #(e₁ ∩ e₂) = 1 := by
    rw [hv₀p] at he₁v₀
    rcases mem_insert.mp he₁v₀ with h | h
    · subst h; exact ⟨b, hv₀p, hbH, hinter⟩
    · have hb : b = e₁ := (mem_singleton.mp h).symm
      subst hb; exact ⟨a, hv₀p.trans (pair_comm a b), haH, inter_comm a b ▸ hinter⟩
  rcases hex_e₂ with ⟨e₂, hv₀_12, he₂H, hinter12⟩
  have he₂_notK : ¬ e₂ ⊆ K := by
    rcases hno v₀ hv₀S with ⟨e', he'v₀, he'K⟩
    rw [hv₀_12] at he'v₀
    rcases mem_insert.mp he'v₀ with rfl | h
    · exact absurd he₁K he'K
    · exact (mem_singleton.mp h) ▸ he'K
  have hP0 : componentEdges {v₀} \ (componentEdges S).filter (· ⊆ K) = {e₂} := by
    ext g; simp only [mem_sdiff, mem_filter, mem_singleton]
    have hg0 : g ∈ componentEdges {v₀} ↔ g = e₁ ∨ g = e₂ := by simp [hv₀_12]
    rw [hg0]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.elim (fun h1 ↦ absurd ⟨h1 ▸ he₁S, h1 ▸ he₁K⟩ hnot) id,
      fun h2 ↦ ⟨Or.inr h2, fun ⟨_, h⟩ ↦ he₂_notK (h2 ▸ h)⟩⟩
  have hV0 : componentVerts {v₀} \ K = e₂ \ K := by
    ext x
    simp only [mem_sdiff, mem_componentVerts_iff, mem_componentEdges_iff, mem_singleton,
      exists_eq_left, hv₀_12, mem_insert]
    exact ⟨fun ⟨⟨g, hg, hxg⟩, hxK⟩ ↦ hg.elim (fun h1 ↦ absurd (he₁K (h1 ▸ hxg)) hxK)
      (fun h2 ↦ ⟨h2 ▸ hxg, hxK⟩), fun ⟨hx, hxK⟩ ↦ ⟨⟨e₂, Or.inr rfl, hx⟩, hxK⟩⟩
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(e₁ ∩ e₂))
  rcases mem_inter.mp hy with ⟨hye₁, hye₂⟩
  have hsplit := card_sdiff_add_card_inter e₂ K
  rw [H.edge_card e₂ he₂H] at hsplit
  have hpos : 1 ≤ #(e₂ ∩ K) := card_pos.mpr ⟨y, mem_inter.mpr ⟨hye₂, he₁K hye₁⟩⟩
  exact ⟨v₀, hv₀S, by rw [hP0, card_singleton], by rw [hV0]; omega⟩

private lemma petal_step {H : UniformHypergraph 3 V} {S T : Finset (BowTieVertex H)}
    {K : Finset V} {u w : BowTieVertex H} (hu : u ∈ T) (hadj : (bowTieGraph H).Adj u w) :
    ∃ g ∈ H.edges,
      componentEdges (insert w T) = insert g (componentEdges T) ∧
      componentVerts (insert w T) = g ∪ componentVerts T ∧
      ((g ∈ componentEdges T ∨ g ∈ (componentEdges S).filter (· ⊆ K)) →
        componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K) =
          componentEdges T \ (componentEdges S).filter (· ⊆ K) ∧
        componentVerts (insert w T) \ K = componentVerts T \ K) ∧
      ((g ∉ componentEdges T ∧ g ∉ (componentEdges S).filter (· ⊆ K)) →
        componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K) =
          insert g (componentEdges T \ (componentEdges S).filter (· ⊆ K)) ∧
        #(componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K)) =
          #(componentEdges T \ (componentEdges S).filter (· ⊆ K)) + 1 ∧
        #(componentVerts (insert w T) \ K) ≤ #(componentVerts T \ K) + 1) := by
  rcases step_edges_verts hu hadj with ⟨g, hgH, hedges, hverts, hsdiff⟩
  refine ⟨g, hgH, hedges, hverts, fun hg ↦ ?_, fun ⟨hgT, hgK₀⟩ ↦ ?_⟩
  · have hPeq : componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K) =
        componentEdges T \ (componentEdges S).filter (· ⊆ K) := by
      rw [hedges]
      rcases hg with hgT | hgK₀
      · rw [insert_eq_of_mem hgT]
      · ext h; simp only [mem_sdiff, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun hEq ↦ h2 (hEq ▸ hgK₀), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    exact ⟨hPeq, by rw [componentVerts_sdiff_eq_petal_biUnion S (insert w T) K,
      componentVerts_sdiff_eq_petal_biUnion S T K, hPeq]⟩
  · have hPeq : componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K) =
        insert g (componentEdges T \ (componentEdges S).filter (· ⊆ K)) := by
      rw [hedges]; ext h; simp only [mem_sdiff, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hT ↦ Or.inr ⟨hT, h2⟩,
        fun h1 ↦ h1.elim (fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hgK₀⟩) fun ⟨hT, h2⟩ ↦ ⟨Or.inr hT, h2⟩⟩
    have hcardP : #(componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K)) =
        #(componentEdges T \ (componentEdges S).filter (· ⊆ K)) + 1 := by
      rw [hPeq, card_insert_of_notMem fun h ↦ hgT (mem_sdiff.mp h).1]
    have hsubV : componentVerts (insert w T) \ K ⊆
        (g \ componentVerts T) ∪ (componentVerts T \ K) := by
      rw [hverts]; intro x hx; simp only [mem_sdiff, mem_union] at hx ⊢; tauto
    have hcardV : #(componentVerts (insert w T) \ K) ≤ #(componentVerts T \ K) + 1 :=
      (card_le_card hsubV).trans ((card_union_le _ _).trans (by omega))
    exact ⟨hPeq, hcardP, hcardV⟩

private lemma exists_partial_petal_aux {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)} {K : Finset V} {q : ℕ}
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hqP : q ≤ #(componentEdges S \ (componentEdges S).filter (· ⊆ K))) :
    ∀ n : ℕ, ∀ T ⊆ S, #(S \ T) = n → T.Nonempty →
      #(componentEdges T \ (componentEdges S).filter (· ⊆ K)) ≤ q →
      #(componentVerts T \ K) ≤ #(componentEdges T \ (componentEdges S).filter (· ⊆ K)) + 1 →
      ∃ Q ⊆ componentEdges S \ (componentEdges S).filter (· ⊆ K),
        #Q = q ∧ #((Q.biUnion id) \ K) ≤ q + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hTS hn hTne hTq hTv
    by_cases hEq : #(componentEdges T \ (componentEdges S).filter (· ⊆ K)) = q
    · refine ⟨componentEdges T \ (componentEdges S).filter (· ⊆ K),
        sdiff_subset_sdiff (componentEdges_mono hTS) Subset.rfl, hEq, ?_⟩
      rw [← componentVerts_sdiff_eq_petal_biUnion S T K]; omega
    · obtain ⟨u, huT, w, hwST, hadj⟩ :=
        exists_adj_across_cut hconn hTS hTne fun h ↦ by subst h; omega
      rcases mem_sdiff.mp hwST with ⟨hwS, hwT⟩
      have hlt : #(S \ insert w T) < n := hn ▸ card_sdiff_insert_lt hwS hwT
      rcases petal_step (S := S) (K := K) huT hadj with ⟨g, _, _, _, hsame, hgrow⟩
      by_cases hg : g ∈ componentEdges T ∨ g ∈ (componentEdges S).filter (· ⊆ K)
      · obtain ⟨hPeq, hVeq⟩ := hsame hg
        exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
          (insert_nonempty w T) (hPeq ▸ hTq) (hVeq ▸ hPeq ▸ hTv)
      · push Not at hg
        obtain ⟨_, hcardP, hcardV⟩ := hgrow hg
        exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
          (insert_nonempty w T) (by omega) (by omega)

private lemma card_full_petal_verts_le_aux {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)} {K : Finset V}
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hdeg : ∀ x ∈ componentVerts S, 2 ≤ #{e ∈ componentEdges S | x ∈ e}) :
    ∀ n : ℕ, ∀ T ⊆ S, #(S \ T) = n → T.Nonempty →
      componentEdges T \ (componentEdges S).filter (· ⊆ K) ≠
        componentEdges S \ (componentEdges S).filter (· ⊆ K) →
      #(componentVerts T \ K) ≤ #(componentEdges T \ (componentEdges S).filter (· ⊆ K)) + 1 →
      #(((componentEdges S \ (componentEdges S).filter (· ⊆ K)).biUnion id) \ K) ≤
        #(componentEdges S \ (componentEdges S).filter (· ⊆ K)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hTS hn hTne hPne hTv
    obtain ⟨u, huT, w, hwST, hadj⟩ :=
      exists_adj_across_cut hconn hTS hTne fun h ↦ hPne (by subst h; rfl)
    rcases mem_sdiff.mp hwST with ⟨hwS, hwT⟩
    have hlt : #(S \ insert w T) < n := hn ▸ card_sdiff_insert_lt hwS hwT
    rcases petal_step (S := S) (K := K) huT hadj with ⟨g, _, _, hverts, hsame, hgrow⟩
    by_cases hg : g ∈ componentEdges T ∨ g ∈ (componentEdges S).filter (· ⊆ K)
    · obtain ⟨hPeq, hVeq⟩ := hsame hg
      exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
        (insert_nonempty w T) (hPeq ▸ hPne) (hVeq ▸ hPeq ▸ hTv)
    · push Not at hg
      obtain ⟨hPeq, hcardP, hcardV⟩ := hgrow hg
      by_cases hP₁ : componentEdges (insert w T) \ (componentEdges S).filter (· ⊆ K) =
          componentEdges S \ (componentEdges S).filter (· ⊆ K)
      · have hgK_sub : g \ K ⊆ componentVerts T \ K := fun x hx ↦ by
          rcases mem_sdiff.mp hx with ⟨hxg, hxK⟩
          have hgS := (mem_sdiff.mp (hP₁ ▸ hPeq ▸ mem_insert_self g _)).1
          obtain ⟨e', he'S, hxe', he'g⟩ := exists_other_edge_mem hdeg hgS hxg
          have he'P : e' ∈ componentEdges S \ (componentEdges S).filter (· ⊆ K) :=
            mem_sdiff.mpr ⟨he'S, fun h ↦ hxK ((mem_filter.mp h).2 hxe')⟩
          rw [← hP₁, hPeq] at he'P
          rcases mem_insert.mp he'P with rfl | he'T
          · exact absurd rfl he'g
          · exact mem_sdiff.mpr ⟨mem_componentVerts_iff.mpr ⟨e', (mem_sdiff.mp he'T).1, hxe'⟩, hxK⟩
        have hVeq : ((componentEdges S \ (componentEdges S).filter (· ⊆ K)).biUnion id) \ K =
            componentVerts T \ K := by
          rw [← hP₁, ← componentVerts_sdiff_eq_petal_biUnion S (insert w T) K, hverts]
          ext x; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨h, hxK⟩ ↦ h.elim (fun hxg ↦ mem_sdiff.mp (hgK_sub (mem_sdiff.mpr ⟨hxg, hxK⟩)))
            fun hxT ↦ ⟨hxT, hxK⟩, fun ⟨hxT, hxK⟩ ↦ ⟨Or.inr hxT, hxK⟩⟩
        rw [hVeq, ← hP₁, hcardP]; omega
      · exact ih _ hlt (insert w T) (insert_subset_iff.mpr ⟨hwS, hTS⟩) rfl
          (insert_nonempty w T) hP₁ (by omega)

private lemma core_anchored_petal_bounds {H : UniformHypergraph 3 V}
    {S : Finset (BowTieVertex H)} {K : Finset V}
    (hconn : ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected)
    (hdeg : ∀ x ∈ componentVerts S, 2 ≤ #{e ∈ componentEdges S | x ∈ e})
    (hK₀ : ((componentEdges S).filter (· ⊆ K)).Nonempty)
    (hPne : (componentEdges S \ (componentEdges S).filter (· ⊆ K)).Nonempty)
    (hno : ∀ v ∈ S, ∃ e ∈ v.pair, ¬ e ⊆ K) :
    #(((componentEdges S \ (componentEdges S).filter (· ⊆ K)).biUnion id) \ K) ≤
        #(componentEdges S \ (componentEdges S).filter (· ⊆ K)) ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ #(componentEdges S \ (componentEdges S).filter (· ⊆ K)) →
        ∃ Q ⊆ componentEdges S \ (componentEdges S).filter (· ⊆ K),
          #Q = q ∧ #((Q.biUnion id) \ K) ≤ q + 1 := by
  let P := componentEdges S \ (componentEdges S).filter (· ⊆ K)
  obtain ⟨v₀, hv₀S, hP0, hV0⟩ := exists_straddling_bowtie hK₀ hno
  have hsub0 : ({v₀} : Finset (BowTieVertex H)) ⊆ S := singleton_subset_iff.mpr hv₀S
  have hPge2 : 2 ≤ #P := by
    by_contra hlt
    have hP1 : #P = 1 := by have := card_pos.mpr hPne; dsimp only [P] at *; omega
    obtain ⟨g, hgP⟩ := card_eq_one.mp hP1
    have hg_mem : g ∈ P := hgP ▸ mem_singleton_self g
    have hgS := (mem_sdiff.mp hg_mem).1
    obtain ⟨x, hxg, hxK⟩ := Finset.not_subset.mp
      fun h ↦ (mem_sdiff.mp hg_mem).2 (mem_filter.mpr ⟨hgS, h⟩)
    obtain ⟨e', he'S, hxe', he'g⟩ := exists_other_edge_mem hdeg hgS hxg
    have he'P : e' ∈ P := mem_sdiff.mpr ⟨he'S, fun h ↦ hxK ((mem_filter.mp h).2 hxe')⟩
    exact he'g (mem_singleton.mp (hgP ▸ he'P))
  refine ⟨?_, fun q hq1 hqP ↦
    exists_partial_petal_aux hconn hqP #(S \ {v₀}) {v₀} hsub0 rfl (singleton_nonempty v₀)
      (by omega) (by omega)⟩
  have hPne0 : componentEdges {v₀} \ (componentEdges S).filter (· ⊆ K) ≠ P := fun hEq ↦ by
    have := congrArg Finset.card hEq; dsimp only [P] at hPge2 this; omega
  exact card_full_petal_verts_le_aux hconn hdeg #(S \ {v₀}) {v₀} hsub0 rfl
    (singleton_nonempty v₀) hPne0 (by omega)

private lemma card_bowties_supported_le {H : UniformHypergraph 3 V} {k : ℕ}
    {U : Finset V} (hU : #U ≤ k + 1) {B : Finset (BowTieVertex H)}
    (hB : ∀ v ∈ B, ∀ e ∈ v.pair, e ⊆ U) : #B ≤ (k + 1) ^ 6 := by
  have hsub : B.image (fun v ↦ v.pair) ⊆ (U.powersetCard 3).powersetCard 2 := fun q hq ↦ by
    rcases mem_image.mp hq with ⟨v, hv, rfl⟩
    have hvpc := Finset.mem_powersetCard.mp v.mem_powersetCard
    exact Finset.mem_powersetCard.mpr
      ⟨fun e he ↦ Finset.mem_powersetCard.mpr ⟨hB v hv e he, H.edge_card e (hvpc.1 he)⟩, hvpc.2⟩
  have hm_le : (#U).choose 3 ≤ (k + 1) ^ 3 :=
    (Nat.choose_le_choose 3 hU).trans (choose_three_le_cube (k + 1))
  calc #B = #(B.image fun v ↦ v.pair) :=
        (card_image_of_injective B fun _ _ h ↦ BowTieVertex.ext h).symm
    _ ≤ #((U.powersetCard 3).powersetCard 2) := card_le_card hsub
    _ = ((#U).choose 3).choose 2 := by rw [card_powersetCard, card_powersetCard]
    _ ≤ ((#U).choose 3) ^ 2 := choose_two_le_sq _
    _ ≤ ((k + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hm_le 2
    _ = (k + 1) ^ 6 := by ring

private lemma assemble_petals_hasConfig {H : UniformHypergraph 3 V} {k : ℕ}
    {K : Finset V} {A₀ : Finset (Finset V)} {ℛ : Finset (Finset V)}
    {P : Finset V → Finset (Finset V)}
    (hA₀H : A₀ ⊆ H.edges) (hKA₀ : K ⊆ A₀.biUnion id) (hA₀V : #(A₀.biUnion id) ≤ #A₀ + 2)
    (hPH : ∀ U ∈ ℛ, P U ⊆ H.edges) (hPne : ∀ U ∈ ℛ, 1 ≤ #(P U))
    (hPdisjA₀ : ∀ U ∈ ℛ, Disjoint (P U) A₀)
    (hPdisj : ∀ U₁ ∈ ℛ, ∀ U₂ ∈ ℛ, U₁ ≠ U₂ → Disjoint (P U₁) (P U₂))
    (hPfull : ∀ U ∈ ℛ, #((P U).biUnion id \ K) ≤ #(P U))
    (hPpart : ∀ U ∈ ℛ, ∀ q : ℕ, 1 ≤ q → q ≤ #(P U) →
      ∃ Q ⊆ P U, #Q = q ∧ #((Q.biUnion id) \ K) ≤ q + 1)
    (hkℛ : k ≤ #ℛ) (hA₀lt : #A₀ < k) : HasConfig H k := by
  let edgesOf (𝒯 : Finset (Finset V)) := A₀ ∪ 𝒯.biUnion P
  have hsubH : ∀ 𝒯 ⊆ ℛ, edgesOf 𝒯 ⊆ H.edges := fun 𝒯 h𝒯 e he ↦
    (mem_union.mp he).elim (fun h ↦ hA₀H h) fun h ↦ by
      rcases mem_biUnion.mp h with ⟨U, hU, heU⟩; exact hPH U (h𝒯 hU) heU
  have hdisj_new : ∀ 𝒯 ⊆ ℛ, ∀ U ∈ ℛ \ 𝒯, Disjoint (edgesOf 𝒯) (P U) := fun 𝒯 h𝒯 U hU ↦ by
    rcases mem_sdiff.mp hU with ⟨hUℛ, hU𝒯⟩
    rw [Finset.disjoint_left]
    intro e heT heU
    rcases mem_union.mp heT with heA₀ | heP
    · exact Finset.disjoint_left.mp (hPdisjA₀ U hUℛ) heU heA₀
    · rcases mem_biUnion.mp heP with ⟨U', hU', heU'⟩
      exact Finset.disjoint_left.mp (hPdisj U hUℛ U' (h𝒯 hU') fun h ↦ hU𝒯 (h ▸ hU')) heU heU'
  have hcard_total : k ≤ #(edgesOf ℛ) := by
    have hsum : #(ℛ.biUnion P) = ∑ U ∈ ℛ, #(P U) :=
      card_biUnion fun U₁ hU₁ U₂ hU₂ hne ↦ hPdisj U₁ hU₁ U₂ hU₂ hne
    have hge : #ℛ ≤ #(ℛ.biUnion P) := by
      rw [hsum]; calc #ℛ = ∑ _U ∈ ℛ, 1 := by simp
        _ ≤ ∑ U ∈ ℛ, #(P U) := sum_le_sum hPne
    exact hkℛ.trans (hge.trans (card_le_card subset_union_right))
  have haux : ∀ n : ℕ, ∀ 𝒯 ⊆ ℛ, #(ℛ \ 𝒯) = n →
      #(edgesOf 𝒯) < k → #((edgesOf 𝒯).biUnion id) ≤ #(edgesOf 𝒯) + 2 → HasConfig H k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro 𝒯 h𝒯 hn hlt hV
      obtain ⟨U, hU⟩ := sdiff_nonempty.mpr fun hsub ↦
        (show 𝒯 ≠ ℛ from fun h ↦ by subst h; omega) (Subset.antisymm h𝒯 hsub)
      rcases mem_sdiff.mp hU with ⟨hUℛ, hU𝒯⟩
      have hdisjU := hdisj_new 𝒯 h𝒯 U hU
      have hK_sub : K ⊆ (edgesOf 𝒯).biUnion id :=
        hKA₀.trans (biUnion_subset_biUnion_of_subset_left id subset_union_left)
      have hE₁ : edgesOf (insert U 𝒯) = edgesOf 𝒯 ∪ P U := by
        simp only [edgesOf, biUnion_insert]; ext e; simp only [mem_union]; tauto
      have hcardE₁ : #(edgesOf (insert U 𝒯)) = #(edgesOf 𝒯) + #(P U) := by
        rw [hE₁, card_union_of_disjoint hdisjU]
      by_cases hlt₁ : #(edgesOf (insert U 𝒯)) < k
      · have hsubV : (edgesOf (insert U 𝒯)).biUnion id ⊆
            (edgesOf 𝒯).biUnion id ∪ ((P U).biUnion id \ K) := fun x hx ↦ by
          rw [hE₁, Finset.union_biUnion] at hx
          rcases mem_union.mp hx with hxT | hxP
          · exact mem_union_left _ hxT
          · exact if hxK : x ∈ K then mem_union_left _ (hK_sub hxK)
              else mem_union_right _ (mem_sdiff.mpr ⟨hxP, hxK⟩)
        exact ih _ (hn ▸ card_sdiff_insert_lt hUℛ hU𝒯) (insert U 𝒯)
          (insert_subset_iff.mpr ⟨hUℛ, h𝒯⟩) rfl hlt₁
          (((card_le_card hsubV).trans (card_union_le _ _)).trans
            ((Nat.add_le_add hV (hPfull U hUℛ)).trans (by omega)))
      · push Not at hlt₁
        let q := k - #(edgesOf 𝒯)
        obtain ⟨Q, hQP, hQcard, hQV⟩ := hPpart U hUℛ q (by omega) (by omega)
        have hsubV : (edgesOf 𝒯 ∪ Q).biUnion id ⊆ (edgesOf 𝒯).biUnion id ∪ (Q.biUnion id \ K) :=
          fun x hx ↦ by
            rw [Finset.union_biUnion] at hx
            rcases mem_union.mp hx with hxT | hxQ
            · exact mem_union_left _ hxT
            · exact if hxK : x ∈ K then mem_union_left _ (hK_sub hxK)
                else mem_union_right _ (mem_sdiff.mpr ⟨hxQ, hxK⟩)
        exact hasConfig_iff.mpr ⟨edgesOf 𝒯 ∪ Q, union_subset (hsubH 𝒯 h𝒯) (hQP.trans (hPH U hUℛ)),
          by rw [card_union_of_disjoint (Disjoint.mono_right hQP hdisjU), hQcard]; omega,
          ((card_le_card hsubV).trans (card_union_le _ _)).trans
            ((Nat.add_le_add hV hQV).trans (by omega))⟩
  exact haux #ℛ ∅ (empty_subset ℛ) (by rw [sdiff_empty]) (by simpa [edgesOf] using hA₀lt)
    (by simpa [edgesOf] using hA₀V)

/-- Pigeonhole + deduplication + Erdős–Rado sunflower extraction from pruned components. -/
private lemma exists_sunflower_of_pruned_components [Fintype V] {H : UniformHypergraph 3 V}
    (hH : H.IsLinear) {k : ℕ} {β : ℝ} (hβ : 0 < β)
    (hn : Nat.ceil ((((((k + 1) ^ 6 + k + 2) ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) *
        (((k + 1) ^ 6 : ℕ) : ℝ) + 1) / β) + 1 ≤ Fintype.card V)
    {𝒟 : Finset (bowTieGraph H).ConnectedComponent}
    (h𝒟card : β * (Fintype.card V : ℝ) ^ 3 ≤ (#𝒟 : ℝ))
    {S_of : (bowTieGraph H).ConnectedComponent → Finset (BowTieVertex H)}
    (hS_ne : ∀ C ∈ 𝒟, (S_of C).Nonempty)
    (hS_disj : ∀ C₁ ∈ 𝒟, ∀ C₂ ∈ 𝒟, C₁ ≠ C₂ → Disjoint (S_of C₁) (S_of C₂))
    (hV_le : ∀ C ∈ 𝒟, #(componentVerts (S_of C)) ≤ k + 1) :
    ∃ (e₀ : Finset V) (𝒟₁ : Finset (bowTieGraph H).ConnectedComponent)
      (𝒮 : Finset (Finset V)) (K : Finset V),
      𝒟₁ ⊆ 𝒟 ∧ (∀ C ∈ 𝒟₁, e₀ ∈ componentEdges (S_of C)) ∧
      𝒮 ⊆ 𝒟₁.image (fun C ↦ componentVerts (S_of C)) ∧
      #𝒮 = (k + 1) ^ 6 + k + 3 ∧ PaperLib.Sunflower.IsSunflowerWithCore K (𝒮 : Set (Finset V)) ∧
      (∀ U ∈ 𝒮, K ⊆ U) ∧ #K ≤ k + 1 ∧ e₀ ⊆ K := by
  classical
  let M : ℕ := (k + 1) ^ 6
  let s : ℕ := M + k + 3
  let R : ℕ := (s - 1) ^ (k + 1) * (k + 1).factorial
  have hn_pos : 0 < Fintype.card V := by omega
  have h𝒟_pos : 0 < #𝒟 := by
    have : (0 : ℝ) < (#𝒟 : ℝ) := lt_of_lt_of_le (by positivity) h𝒟card
    exact_mod_cast this
  have hF_ne : ∀ C ∈ 𝒟, (componentEdges (S_of C)).Nonempty := fun C hC ↦ by
    obtain ⟨v, hv⟩ := hS_ne C hC
    obtain ⟨e, _, hvp, _, _, _, _⟩ := v.exists_pair
    exact ⟨e, mem_componentEdges_iff.mpr ⟨v, hv, hvp ▸ mem_insert_self _ _⟩⟩
  let pickE (C : (bowTieGraph H).ConnectedComponent) : Finset V :=
    if hC : C ∈ 𝒟 then (hF_ne C hC).choose else ∅
  have hpickE_mem : ∀ C ∈ 𝒟, pickE C ∈ componentEdges (S_of C) := fun C hC ↦ by
    simpa [pickE, hC] using (hF_ne C hC).choose_spec
  have hpickE_H : ∀ C ∈ 𝒟, pickE C ∈ H.edges := fun C hC ↦
    componentEdges_subset_edges (S_of C) (hpickE_mem C hC)
  have hH_ne : H.edges.Nonempty := by
    obtain ⟨C, hC⟩ := card_pos.mp h𝒟_pos; exact ⟨pickE C, hpickE_H C hC⟩
  have hH_le_sq : #H.edges ≤ (Fintype.card V) ^ 2 := by
    have h3 := hH.three_mul_card_edges_le; have h2 := choose_two_le_sq (Fintype.card V); omega
  obtain ⟨e₀, _, hmax_e₀⟩ := exists_max_image H.edges (fun e ↦ #{C ∈ 𝒟 | pickE C = e}) hH_ne
  let 𝒟₁ := 𝒟.filter fun C ↦ pickE C = e₀
  have h𝒟_le_mul : #𝒟 ≤ #H.edges * #𝒟₁ := by
    rw [card_eq_sum_card_fiberwise hpickE_H]
    exact (sum_le_sum hmax_e₀).trans (by simp [𝒟₁])
  have h𝒟₁_ge : β * (Fintype.card V : ℝ) ≤ (#𝒟₁ : ℝ) := by
    have h1 : (#𝒟 : ℝ) ≤ (#H.edges : ℝ) * (#𝒟₁ : ℝ) := by exact_mod_cast h𝒟_le_mul
    have h2 : (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hH_le_sq
    have h3 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    nlinarith
  let ℱ := 𝒟₁.image fun C ↦ componentVerts (S_of C)
  have h𝒟₁_le_ℱ : #𝒟₁ ≤ #ℱ * M := by
    rw [card_eq_sum_card_fiberwise (f := fun C ↦ componentVerts (S_of C)) (t := ℱ)
      fun C hC ↦ mem_image_of_mem _ hC]
    refine (sum_le_sum fun U hU ↦ ?_).trans (by rw [sum_const, smul_eq_mul])
    rcases mem_image.mp hU with ⟨C₀, hC₀, rfl⟩
    let fib := 𝒟₁.filter fun C ↦ componentVerts (S_of C) = componentVerts (S_of C₀)
    let pickV (C : (bowTieGraph H).ConnectedComponent) : BowTieVertex H :=
      if hC : C ∈ 𝒟 then (hS_ne C hC).choose else (hS_ne C₀ (mem_filter.mp hC₀).1).choose
    have hpickV_inj : Set.InjOn pickV (fib : Set _) := fun C₁ hC₁ C₂ hC₂ hEq ↦ by
      have h1 : C₁ ∈ 𝒟 := (mem_filter.mp (mem_filter.mp hC₁).1).1
      have h2 : C₂ ∈ 𝒟 := (mem_filter.mp (mem_filter.mp hC₂).1).1
      simp only [pickV, h1, h2, dite_true] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hS_disj C₁ h1 C₂ h2 hne)
        (hS_ne C₁ h1).choose_spec (hEq ▸ (hS_ne C₂ h2).choose_spec)
    calc #fib = #(fib.image pickV) := (card_image_of_injOn hpickV_inj).symm
      _ ≤ M := card_bowties_supported_le (hV_le C₀ (mem_filter.mp hC₀).1) fun v hv e he x hxe ↦ by
        rcases mem_image.mp hv with ⟨C, hC, rfl⟩
        rcases mem_filter.mp hC with ⟨hC𝒟₁, hVC⟩
        have hC𝒟 : C ∈ 𝒟 := (mem_filter.mp hC𝒟₁).1
        simp only [pickV, hC𝒟, dite_true] at he
        rw [← hVC]
        exact mem_componentVerts_iff.mpr
          ⟨e, mem_componentEdges_iff.mpr ⟨_, (hS_ne C hC𝒟).choose_spec, he⟩, hxe⟩
  have hR_lt_ℱ : R < #ℱ := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hR_eq : R = ((k + 1) ^ 6 + k + 2) ^ (k + 1) * (k + 1).factorial := by
      simp [R, s, M]
    have hceil : (((R : ℝ) * (M : ℝ) + 1) / β) < (Fintype.card V : ℝ) := by
      have h1 := Nat.le_ceil (((R : ℝ) * (M : ℝ) + 1) / β)
      have h2 : (Nat.ceil (((R : ℝ) * (M : ℝ) + 1) / β) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
        rw [hR_eq]; exact_mod_cast hn
      linarith
    have hRM_lt : (R : ℝ) * (M : ℝ) + 1 < β * (Fintype.card V : ℝ) := by
      have := (div_lt_iff₀ hβ).mp hceil; linarith
    have h𝒟₁_r : (#𝒟₁ : ℝ) ≤ (#ℱ : ℝ) * (M : ℝ) := by exact_mod_cast h𝒟₁_le_ℱ
    have hlt_r : (R : ℝ) < (#ℱ : ℝ) := lt_of_mul_lt_mul_right (by linarith) (le_of_lt hM_pos)
    exact_mod_cast hlt_r
  have hℱ_card_le : ∀ U ∈ ℱ, #U ≤ k + 1 := fun U hU ↦ by
    rcases mem_image.mp hU with ⟨C, hC, rfl⟩; exact hV_le C (mem_filter.mp hC).1
  obtain ⟨𝒮, h𝒮ℱ, h𝒮card, h𝒮sun⟩ :=
    PaperLib.Finset.exists_sunflower_of_card_lt hℱ_card_le hR_lt_ℱ
  rw [PaperLib.Sunflower.isSunflower_def] at h𝒮sun
  rcases h𝒮sun with ⟨K, hKcore⟩
  have h𝒮_nt : (𝒮 : Set (Finset V)).Nontrivial := by
    obtain ⟨U₁, U₂, h1, h2, hne⟩ := one_lt_card_iff.mp (by omega : 1 < #𝒮)
    exact ⟨U₁, h1, U₂, h2, hne⟩
  have hK_sub : ∀ U ∈ 𝒮, K ⊆ U := fun U hU ↦ hKcore.core_le_of_nontrivial h𝒮_nt hU
  have hK_le : #K ≤ k + 1 := by
    obtain ⟨U₁, hU₁, _, _, _⟩ := h𝒮_nt
    exact (card_le_card (hK_sub U₁ hU₁)).trans (hℱ_card_le U₁ (h𝒮ℱ hU₁))
  have he₀_sub_K : e₀ ⊆ K := by
    obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := h𝒮_nt
    have he₀U : ∀ U ∈ 𝒮, e₀ ⊆ U := fun U hU x hx ↦ by
      rcases mem_image.mp (h𝒮ℱ hU) with ⟨C, hC𝒟₁, rfl⟩
      exact mem_componentVerts_iff.mpr
        ⟨e₀, (mem_filter.mp hC𝒟₁).2 ▸ hpickE_mem C (mem_filter.mp hC𝒟₁).1, hx⟩
    have hKeq : U₁ ∩ U₂ = K := PaperLib.Sunflower.isSunflowerWithCore_iff.mp hKcore hU₁ hU₂ hne
    exact hKeq ▸ subset_inter (he₀U U₁ hU₁) (he₀U U₂ hU₂)
  exact ⟨e₀, 𝒟₁, 𝒮, K, filter_subset _ _,
    fun C hC ↦ (mem_filter.mp hC).2 ▸ hpickE_mem C (mem_filter.mp hC).1,
    h𝒮ℱ, h𝒮card, hKcore, hK_sub, hK_le, he₀_sub_K⟩

/-- Building a `(k + 3, k)`-configuration from a sunflower of pruned component vertex sets. -/
private lemma hasConfig_of_component_sunflower {H : UniformHypergraph 3 V} {k : ℕ}
    {e₀ : Finset V} {𝒟₁ : Finset (bowTieGraph H).ConnectedComponent}
    {𝒮 : Finset (Finset V)} {K : Finset V}
    {S_of : (bowTieGraph H).ConnectedComponent → Finset (BowTieVertex H)}
    (hS_ne : ∀ C ∈ 𝒟₁, (S_of C).Nonempty)
    (hS_conn : ∀ C ∈ 𝒟₁, ((bowTieGraph H).induce (S_of C : Set (BowTieVertex H))).Connected)
    (hS_deg : ∀ C ∈ 𝒟₁, ∀ x ∈ componentVerts (S_of C),
      2 ≤ #{e ∈ componentEdges (S_of C) | x ∈ e})
    (hS_disj : ∀ C₁ ∈ 𝒟₁, ∀ C₂ ∈ 𝒟₁, C₁ ≠ C₂ → Disjoint (S_of C₁) (S_of C₂))
    (hF_lt : ∀ C ∈ 𝒟₁, #(componentEdges (S_of C)) < k)
    (he₀_mem : ∀ C ∈ 𝒟₁, e₀ ∈ componentEdges (S_of C))
    (h𝒮ℱ : 𝒮 ⊆ 𝒟₁.image fun C ↦ componentVerts (S_of C))
    (h𝒮card : #𝒮 = (k + 1) ^ 6 + k + 3)
    (hKcore : PaperLib.Sunflower.IsSunflowerWithCore K (𝒮 : Set (Finset V)))
    (hK_sub : ∀ U ∈ 𝒮, K ⊆ U) (hK_le : #K ≤ k + 1) (he₀_sub_K : e₀ ⊆ K) :
    HasConfig H k := by
  classical
  have h𝒮_pos : 0 < #𝒮 := by omega
  obtain ⟨U_any, hU_any⟩ := card_pos.mp h𝒮_pos
  obtain ⟨C_any, hC_any, _⟩ := mem_image.mp (h𝒮ℱ hU_any)
  have hC_ex : ∀ U ∈ 𝒮, ∃ C ∈ 𝒟₁, componentVerts (S_of C) = U := fun U hU ↦ mem_image.mp (h𝒮ℱ hU)
  let C_of (U : Finset V) : (bowTieGraph H).ConnectedComponent :=
    if hU : U ∈ 𝒮 then (hC_ex U hU).choose else C_any
  have hC_𝒟₁ : ∀ U ∈ 𝒮, C_of U ∈ 𝒟₁ := fun U hU ↦ by
    simpa [C_of, hU] using (hC_ex U hU).choose_spec.1
  have hC_V : ∀ U ∈ 𝒮, componentVerts (S_of (C_of U)) = U := fun U hU ↦ by
    simpa [C_of, hU] using (hC_ex U hU).choose_spec.2
  let Bad := 𝒮.filter fun U ↦ ∃ v ∈ S_of (C_of U), ∀ e ∈ v.pair, e ⊆ K
  have hBad_le : #Bad ≤ (k + 1) ^ 6 := by
    let pickB (U : Finset V) : BowTieVertex H :=
      if hU : U ∈ Bad then (mem_filter.mp hU).2.choose else (hS_ne C_any hC_any).choose
    have hpickB_inj : Set.InjOn pickB (Bad : Set (Finset V)) := fun U₁ hU₁ U₂ hU₂ hEq ↦ by
      have h1 : U₁ ∈ Bad := hU₁; have h2 : U₂ ∈ Bad := hU₂
      simp only [pickB, h1, h2, dite_true] at hEq
      by_contra hne
      have hU₁𝒮 := (mem_filter.mp h1).1; have hU₂𝒮 := (mem_filter.mp h2).1
      have hCne : C_of U₁ ≠ C_of U₂ := fun h ↦
        hne (by rw [← hC_V U₁ hU₁𝒮, ← hC_V U₂ hU₂𝒮, h])
      exact Finset.disjoint_left.mp (hS_disj _ (hC_𝒟₁ U₁ hU₁𝒮) _ (hC_𝒟₁ U₂ hU₂𝒮) hCne)
        (mem_filter.mp h1).2.choose_spec.1 (hEq ▸ (mem_filter.mp h2).2.choose_spec.1)
    calc #Bad = #(Bad.image pickB) := (card_image_of_injOn hpickB_inj).symm
      _ ≤ (k + 1) ^ 6 := card_bowties_supported_le hK_le fun v hv e he ↦ by
        rcases mem_image.mp hv with ⟨U, hU, rfl⟩
        simp only [pickB, hU, dite_true] at he
        exact (mem_filter.mp hU).2.choose_spec.2 e he
  let 𝒮' := (𝒮.erase K) \ Bad
  have h𝒮'card : k + 2 ≤ #𝒮' := by
    have h1 : #𝒮 - 1 ≤ #(𝒮.erase K) := by
      by_cases hK : K ∈ 𝒮
      · rw [card_erase_of_mem hK]
      · rw [erase_eq_of_notMem hK]; omega
    have h2 : #(𝒮.erase K) - #Bad ≤ #𝒮' := le_card_sdiff Bad (𝒮.erase K)
    omega
  obtain ⟨U₀, hU₀⟩ := card_pos.mp (by omega : 0 < #𝒮')
  have h𝒮'_sub : ∀ U ∈ 𝒮', U ∈ 𝒮 := fun U hU ↦ mem_of_mem_erase (mem_sdiff.mp hU).1
  have hℛ_card : k ≤ #(𝒮'.erase U₀) := by have := card_erase_of_mem hU₀; omega
  let P (U : Finset V) :=
    componentEdges (S_of (C_of U)) \ (componentEdges (S_of (C_of U))).filter (· ⊆ K)
  have hpetal : ∀ U ∈ 𝒮', (P U).Nonempty ∧ #((P U).biUnion id \ K) ≤ #(P U) ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ #(P U) → ∃ Q ⊆ P U, #Q = q ∧ #((Q.biUnion id) \ K) ≤ q + 1 := by
    intro U hU
    have hU𝒮 := h𝒮'_sub U hU
    have hK₀ne : ((componentEdges (S_of (C_of U))).filter (· ⊆ K)).Nonempty :=
      ⟨e₀, mem_filter.mpr ⟨he₀_mem _ (hC_𝒟₁ U hU𝒮), he₀_sub_K⟩⟩
    have hPne : (P U).Nonempty := by
      obtain ⟨x, hx⟩ := sdiff_nonempty.mpr fun hsub ↦
        (mem_erase.mp (mem_sdiff.mp hU).1).1 (Subset.antisymm hsub (hK_sub U hU𝒮))
      rcases mem_sdiff.mp hx with ⟨hxU, hxK⟩
      rcases mem_componentVerts_iff.mp (hC_V U hU𝒮 ▸ hxU) with ⟨e, heF, hxe⟩
      exact ⟨e, mem_sdiff.mpr ⟨heF, fun h ↦ hxK ((mem_filter.mp h).2 hxe)⟩⟩
    have hno : ∀ v ∈ S_of (C_of U), ∃ e ∈ v.pair, ¬ e ⊆ K := fun v hv ↦ by
      by_contra hall; push Not at hall
      exact (mem_sdiff.mp hU).2 (mem_filter.mpr ⟨hU𝒮, v, hv, hall⟩)
    obtain ⟨hfull, hpart⟩ := core_anchored_petal_bounds
      (hS_conn _ (hC_𝒟₁ U hU𝒮)) (hS_deg _ (hC_𝒟₁ U hU𝒮)) hK₀ne hPne hno
    exact ⟨hPne, hfull, hpart⟩
  have hP_disj_F : ∀ U₁ ∈ 𝒮', ∀ U₂ ∈ 𝒮', U₁ ≠ U₂ →
      Disjoint (P U₁) (componentEdges (S_of (C_of U₂))) := fun U₁ hU₁ U₂ hU₂ hne ↦ by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he₁F := (mem_sdiff.mp he₁).1
    obtain ⟨x, hxe, hxK⟩ := Finset.not_subset.mp
      fun h ↦ (mem_sdiff.mp he₁).2 (mem_filter.mpr ⟨he₁F, h⟩)
    have hxU₁ : x ∈ U₁ := hC_V U₁ (h𝒮'_sub U₁ hU₁) ▸ mem_componentVerts_iff.mpr ⟨e, he₁F, hxe⟩
    have hxU₂ : x ∈ U₂ := hC_V U₂ (h𝒮'_sub U₂ hU₂) ▸ mem_componentVerts_iff.mpr ⟨e, he₂, hxe⟩
    have hKeq : U₁ ∩ U₂ = K :=
      PaperLib.Sunflower.isSunflowerWithCore_iff.mp hKcore (h𝒮'_sub U₁ hU₁) (h𝒮'_sub U₂ hU₂) hne
    exact hxK (hKeq ▸ mem_inter.mpr ⟨hxU₁, hxU₂⟩)
  have hU₀𝒮 := h𝒮'_sub U₀ hU₀
  exact assemble_petals_hasConfig (componentEdges_subset_edges _)
    (by change K ⊆ componentVerts (S_of (C_of U₀)); rw [hC_V U₀ hU₀𝒮]; exact hK_sub U₀ hU₀𝒮)
    (card_verts_le_card_edges_add_two (hS_ne _ (hC_𝒟₁ U₀ hU₀𝒮))
      (hS_conn _ (hC_𝒟₁ U₀ hU₀𝒮)) (hS_deg _ (hC_𝒟₁ U₀ hU₀𝒮)))
    (fun U hU ↦ sdiff_subset.trans (componentEdges_subset_edges _))
    (fun U hU ↦ card_pos.mpr (hpetal U (mem_of_mem_erase hU)).1)
    (fun U hU ↦ hP_disj_F U (mem_of_mem_erase hU) U₀ hU₀ (mem_erase.mp hU).1)
    (fun U₁ hU₁ U₂ hU₂ hne ↦ Disjoint.mono_right sdiff_subset
      (hP_disj_F U₁ (mem_of_mem_erase hU₁) U₂ (mem_of_mem_erase hU₂) hne))
    (fun U hU ↦ (hpetal U (mem_of_mem_erase hU)).2.1)
    (fun U hU ↦ (hpetal U (mem_of_mem_erase hU)).2.2)
    hℛ_card (hF_lt _ (hC_𝒟₁ U₀ hU₀𝒮))

/-- For every `k ≥ 3` and `β > 0`, there exists `n₂` such that any linear `3`-graph `H` on
`n ≥ n₂` vertices whose bow-tie graph has at least `β * n ^ 3` dense components of size at most
`3 ^ (10 * k ^ 2)` contains a `(k + 3, k)`-configuration. -/
theorem hasConfig_of_many_dense_components.{u} {k : ℕ} (hk : 3 ≤ k) {β : ℝ} (hβ : 0 < β) :
    ∃ n₂ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      H.IsLinear → n₂ ≤ Fintype.card V →
      ∀ 𝒟 : Finset (bowTieGraph H).ConnectedComponent,
        (∀ C ∈ 𝒟, IsDenseComponent H C ∧ ∀ [Fintype C], Fintype.card C ≤ 3 ^ (10 * k ^ 2)) →
        β * (Fintype.card V : ℝ) ^ 3 ≤ (#𝒟 : ℝ) →
        HasConfig H k := by
  refine ⟨Nat.ceil ((((((k + 1) ^ 6 + k + 2) ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) *
      (((k + 1) ^ 6 : ℕ) : ℝ) + 1) / β) + 1, ?_⟩
  intro V _ _ H hH hn₂ 𝒟 h𝒟 h𝒟card
  classical
  by_cases hbig : ∃ C ∈ 𝒟, k ≤ #(componentEdges (compFinset C))
  · obtain ⟨C, _, hCk⟩ := hbig
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact hasConfig_of_connected_card_edges_ge hk ⟨v, (mem_compFinset_iff C).mpr hv⟩
      (connected_induce_compFinset C) hCk
  push Not at hbig
  have hprune : ∀ C ∈ 𝒟, ∃ S ⊆ compFinset C, S.Nonempty ∧
      ((bowTieGraph H).induce (S : Set (BowTieVertex H))).Connected ∧
      ∀ x ∈ componentVerts S, 2 ≤ #{e ∈ componentEdges S | x ∈ e} := fun C hC ↦ by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have hdenseC := (isDenseComponent_iff_three_mul_card_le C).mp (h𝒟 C hC).1
    have hE₁ := card_subEdges_eq_comp_toSimpleGraph C
    have hE₂ := card_subEdges_eq_induce_set (S := compFinset C) (fun _ ↦ Iff.rfl)
    have hdenseS : 3 * #(compFinset C) ≤
        #((bowTieGraph H).induce (compFinset C : Set (BowTieVertex H))).edgeFinset := by
      rw [← hE₂, hE₁]; simpa [compFinset] using hdenseC
    obtain ⟨S', h1, h2, h3, _, h4⟩ :=
      exists_dense_connected_minDegree_ge_two hH ⟨v, (mem_compFinset_iff C).mpr hv⟩ hdenseS
    exact ⟨S', h1, h2, h3, h4⟩
  let S_of (C : (bowTieGraph H).ConnectedComponent) : Finset (BowTieVertex H) :=
    if hC : C ∈ 𝒟 then (hprune C hC).choose else ∅
  have hS_eq : ∀ C (hC : C ∈ 𝒟), S_of C = (hprune C hC).choose := fun C hC ↦ by simp [S_of, hC]
  have hS_sub : ∀ C ∈ 𝒟, S_of C ⊆ compFinset C := fun C hC ↦
    hS_eq C hC ▸ (hprune C hC).choose_spec.1
  have hS_ne : ∀ C ∈ 𝒟, (S_of C).Nonempty := fun C hC ↦
    hS_eq C hC ▸ (hprune C hC).choose_spec.2.1
  have hS_conn : ∀ C ∈ 𝒟, ((bowTieGraph H).induce (S_of C : Set (BowTieVertex H))).Connected :=
    fun C hC ↦ hS_eq C hC ▸ (hprune C hC).choose_spec.2.2.1
  have hS_deg : ∀ C ∈ 𝒟, ∀ x ∈ componentVerts (S_of C),
      2 ≤ #{e ∈ componentEdges (S_of C) | x ∈ e} := fun C hC ↦
    hS_eq C hC ▸ (hprune C hC).choose_spec.2.2.2
  have hS_disj : ∀ C₁ ∈ 𝒟, ∀ C₂ ∈ 𝒟, C₁ ≠ C₂ → Disjoint (S_of C₁) (S_of C₂) :=
    fun C₁ hC₁ C₂ hC₂ hne ↦ by
      rw [Finset.disjoint_left]; intro v hv₁ hv₂
      have hm₁ := (C₁.mem_supp_iff v).mp ((mem_compFinset_iff C₁).mp (hS_sub C₁ hC₁ hv₁))
      have hm₂ := (C₂.mem_supp_iff v).mp ((mem_compFinset_iff C₂).mp (hS_sub C₂ hC₂ hv₂))
      exact hne (hm₁.symm.trans hm₂)
  have hF_lt : ∀ C ∈ 𝒟, #(componentEdges (S_of C)) < k := fun C hC ↦
    lt_of_le_of_lt (card_le_card (componentEdges_mono (hS_sub C hC))) (hbig C hC)
  have hV_le : ∀ C ∈ 𝒟, #(componentVerts (S_of C)) ≤ k + 1 := fun C hC ↦ by
    have := card_verts_le_card_edges_add_two (hS_ne C hC) (hS_conn C hC) (hS_deg C hC)
    have := hF_lt C hC; omega
  obtain ⟨e₀, 𝒟₁, 𝒮, K, h𝒟₁sub, he₀, h𝒮ℱ, h𝒮card, hKcore, hK_sub, hK_le, he₀_sub_K⟩ :=
    exists_sunflower_of_pruned_components hH hβ hn₂ h𝒟card hS_ne hS_disj hV_le
  exact hasConfig_of_component_sunflower
    (fun C hC ↦ hS_ne C (h𝒟₁sub hC)) (fun C hC ↦ hS_conn C (h𝒟₁sub hC))
    (fun C hC ↦ hS_deg C (h𝒟₁sub hC))
    (fun C₁ h₁ C₂ h₂ hne ↦ hS_disj C₁ (h𝒟₁sub h₁) C₂ (h𝒟₁sub h₂) hne)
    (fun C hC ↦ hF_lt C (h𝒟₁sub hC)) he₀ h𝒮ℱ h𝒮card hKcore hK_sub hK_le he₀_sub_K

end PetalsAndProp27

end Papers.arxiv_2508_09841
