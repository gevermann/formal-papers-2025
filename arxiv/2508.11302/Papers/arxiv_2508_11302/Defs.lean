module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence

/-!
# Core Definitions and Factor Characterizations for Spanning Path-Cycle Systems

This module formalizes the foundational graph-theoretic definitions and structural factor
characterizations from Yoshimi Egawa, Mikio Kano, and Kenta Ozeki, *Spanning path-cycle systems
with given end-vertices in regular graphs (full version)* (`arXiv:2508.11302v1`), in Lean with
standard Lean axioms:

1. **Stars and $K_{1, m}$-freeness** (`starBipartite`, `IsStarFree`): induced-containment
   definition of $K_{1, m}$-free graphs via `completeBipartiteGraph (Fin 1) (Fin m)`,
   neighborhood independent-set characterizations (`isStarFree_iff_forall_indepSetFreeOn`,
   `isStarFree_iff_forall_finset`, `IsStarFree.exists_adj_of_subset_neighborSet`), and equivalence
   at $m = 3$ with `SimpleGraph.IsClawFree` (`isStarFree_three_iff_isClawFree`).
2. **Path systems and spanning path-cycle systems** (`HasPathSystem`,
   `HasSpanningPathCycleSystem`): vertex-disjoint systems of nontrivial paths whose endpoints
   partition $W$ (together with vertex-disjoint cycles covering the remaining vertices of $G$),
   along with internal-vertex exclusion (`notMem_of_mem_support_of_ne_endpoints`), endpoint
   cardinality $2m = |W|$ (`ncard_eq_two_mul_of_endpoints`), and evenness of $|W|$
   (`HasPathSystem.even_ncard`, `HasSpanningPathCycleSystem.even_ncard`).
3. **Target degree function and factor bridges** (`pathCycleDegree`,
   `hasSpanningPathCycleSystem_iff_exists_degree_subgraph`,
   `hasPathSystem_iff_hasZeroHParityFactor`): equivalence between spanning path-cycle systems with
   respect to $W$ and spanning subgraphs realizing degree $1$ on $W$ and degree $2$ on
   $V(G) \setminus W$, and equivalence between path systems with respect to $W$ and
   $(0, \mathrm{pathCycleDegree}\;W)$-parity factors.
4. **Distance-$3$ to neighborhood-intersection bound**
   (`ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three`): if pairwise extended distances in
   $W$ are at least $3$, then every vertex $v$ satisfies $|N_G(v) \cap W| \le 1$.

## Main declarations

- `Papers.arxiv_2508_11302.starBipartite`, `Papers.arxiv_2508_11302.IsStarFree`,
  `Papers.arxiv_2508_11302.isStarFree_iff_forall_indepSetFreeOn`,
  `Papers.arxiv_2508_11302.isStarFree_iff_forall_finset`,
  `Papers.arxiv_2508_11302.IsStarFree.exists_adj_of_subset_neighborSet`,
  `Papers.arxiv_2508_11302.isStarFree_three_iff_isClawFree`
- `Papers.arxiv_2508_11302.HasPathSystem`, `Papers.arxiv_2508_11302.hasPathSystem_empty`,
  `Papers.arxiv_2508_11302.notMem_of_mem_support_of_ne_endpoints`,
  `Papers.arxiv_2508_11302.ncard_eq_two_mul_of_endpoints`,
  `Papers.arxiv_2508_11302.HasPathSystem.even_ncard`
- `Papers.arxiv_2508_11302.HasSpanningPathCycleSystem`,
  `Papers.arxiv_2508_11302.HasSpanningPathCycleSystem.hasPathSystem`,
  `Papers.arxiv_2508_11302.HasSpanningPathCycleSystem.even_ncard`
- `Papers.arxiv_2508_11302.pathCycleDegree`,
  `Papers.arxiv_2508_11302.hasSpanningPathCycleSystem_iff_exists_degree_subgraph`,
  `Papers.arxiv_2508_11302.hasPathSystem_iff_hasZeroHParityFactor`
- `Papers.arxiv_2508_11302.ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three`

## Source correspondence

- Section 1 (Introduction, definitions of $K_{1, m}$, claw, $K_{1, m}$-free graphs, path systems,
  spanning path-cycle systems, and distance-$3$ implication to $|N_G(v) \cap W| \le 1$):
  `starBipartite`, `IsStarFree`, `isStarFree_three_iff_isClawFree`, `HasPathSystem`,
  `HasSpanningPathCycleSystem`, `ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three`.
- Section 2 (Preliminaries on $f$-factors and reduction of spanning path-cycle systems to the
  $(1, 2)$-valued degree function $f$): `pathCycleDegree`,
  `hasSpanningPathCycleSystem_iff_exists_degree_subgraph`,
  `hasPathSystem_iff_hasZeroHParityFactor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11302

/-! ### 1. Stars and $K_{1, m}$-Free Graphs -/

/-- The star $K_{1, m}$ of order $m + 1$, realized as the complete bipartite graph with partite
sets `Fin 1` and `Fin m`. -/
abbrev starBipartite (m : ℕ) : SimpleGraph (Fin 1 ⊕ Fin m) :=
  completeBipartiteGraph (Fin 1) (Fin m)

/-- A simple graph `G` is **$K_{1, m}$-free** if it contains no induced subgraph isomorphic to
`starBipartite m`. -/
def IsStarFree {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ¬ (starBipartite m).IsIndContained G

/-- Definitional expansion of `IsStarFree`. -/
theorem isStarFree_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    IsStarFree G m = ¬ (starBipartite m).IsIndContained G := rfl

/-- Logical characterization of `IsStarFree`. -/
@[simp, grind =]
theorem isStarFree_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    IsStarFree G m ↔ ¬ (starBipartite m).IsIndContained G := Iff.rfl

/-- For $m \ge 1$, a graph `G` is $K_{1, m}$-free if and only if no vertex neighborhood
`G.neighborSet v` contains an $m$-element independent set. -/
theorem isStarFree_iff_forall_indepSetFreeOn {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) :
    IsStarFree G m ↔ ∀ v : V, G.IndepSetFreeOn (G.neighborSet v) m := by
  rcases Nat.exists_eq_add_one.mpr hm with ⟨k, rfl⟩
  constructor
  · intro h v s hs hns
    obtain ⟨hind, hcard⟩ := (G.isNIndepSet_iff (k + 1) s).mp hns
    let e : Fin (k + 1) ≃ s := (s.equivFinOfCardEq hcard).symm
    let emb : Fin 1 ⊕ Fin (k + 1) ↪ V :=
      ⟨Sum.elim (fun _ ↦ v) (fun i ↦ (e i).1), fun x y hxy ↦ by
        rcases x with a | i <;> rcases y with b | j
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · exact False.elim ((hs (e j).2).ne hxy)
        · exact False.elim ((hs (e i).2).ne.symm hxy)
        · exact congrArg Sum.inr (e.injective (Subtype.ext hxy))⟩
    refine h ⟨⟨emb, ?_⟩⟩
    intro x y
    rcases x with a | i <;> rcases y with b | j
    · change G.Adj v v ↔ (starBipartite (k + 1)).Adj (.inl a) (.inl b)
      simp [starBipartite]
    · change G.Adj v (e j).1 ↔ (starBipartite (k + 1)).Adj (.inl a) (.inr j)
      simpa [starBipartite] using hs (e j).2
    · change G.Adj (e i).1 v ↔ (starBipartite (k + 1)).Adj (.inr i) (.inl b)
      simpa [starBipartite] using (hs (e i).2).symm
    · change G.Adj (e i).1 (e j).1 ↔ (starBipartite (k + 1)).Adj (.inr i) (.inr j)
      simp only [starBipartite, completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
        false_and, Sum.isRight_inr, and_false, or_self, iff_false]
      intro hadj
      exact hind (e i).2 (e j).2 hadj.ne hadj
  · rintro h ⟨f⟩
    let v : V := f (.inl 0)
    let emb : Fin (k + 1) ↪ V :=
      ⟨fun i ↦ f (.inr i), fun _ _ hij ↦ Sum.inr_injective (f.injective hij)⟩
    let s : Finset V := Finset.univ.map emb
    have hs : (s : Set V) ⊆ G.neighborSet v := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact f.map_rel_iff.mpr (by simp [starBipartite])
    have hind : G.IsIndepSet (s : Set V) := by
      intro x hx y hy _ hadj
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
      have hstar : (starBipartite (k + 1)).Adj (.inr i) (.inr j) := f.map_rel_iff.mp hadj
      simp [starBipartite] at hstar
    exact h v hs ((G.isNIndepSet_iff (k + 1) s).mpr ⟨hind, by simp [s]⟩)

/-- Finset neighborhood characterization of `IsStarFree` for $m \ge 1$: no subset of
`G.neighborSet v` of cardinality `m` is an independent set in `G`. -/
theorem isStarFree_iff_forall_finset {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) :
    IsStarFree G m ↔
      ∀ (v : V) (s : Finset V),
        (s : Set V) ⊆ G.neighborSet v → s.card = m → ¬ G.IsIndepSet (s : Set V) := by
  rw [isStarFree_iff_forall_indepSetFreeOn hm]
  exact forall_congr' fun v ↦
    ⟨fun hv s hs hcard hind ↦ hv hs ((G.isNIndepSet_iff m s).mpr ⟨hind, hcard⟩),
      fun hv s hs hns ↦ hv s hs ((G.isNIndepSet_iff m s).mp hns).2
        ((G.isNIndepSet_iff m s).mp hns).1⟩

/-- In a $K_{1, m}$-free graph ($m \ge 1$), every finite subset `s` of `G.neighborSet v` of
cardinality at least `m` contains two distinct adjacent vertices. -/
theorem IsStarFree.exists_adj_of_subset_neighborSet {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (h : IsStarFree G m) (hm : 1 ≤ m) {v : V} {s : Finset V}
    (hs : (s : Set V) ⊆ G.neighborSet v) (hcard : m ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ G.Adj x y := by
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
  have hnotind : ¬ G.IsIndepSet (t : Set V) :=
    (isStarFree_iff_forall_finset hm).mp h v t ((Finset.coe_subset.mpr hts).trans hs) htcard
  unfold SimpleGraph.IsIndepSet Set.Pairwise at hnotind
  push Not at hnotind
  obtain ⟨x, hx, y, hy, hxy, hadj⟩ := hnotind
  exact ⟨x, hts hx, y, hts hy, hxy, hadj⟩

/-- A graph is $K_{1, 3}$-free (`IsStarFree G 3`) if and only if it is claw-free
(`SimpleGraph.IsClawFree`). -/
theorem isStarFree_three_iff_isClawFree {V : Type*} (G : SimpleGraph V) :
    IsStarFree G 3 ↔ G.IsClawFree := by
  rw [isStarFree_iff_forall_indepSetFreeOn (by decide), SimpleGraph.isClawFree_def]

/-! ### 2. Path Systems (`HasPathSystem`) -/

/-- A graph `G` **has a path system with respect to `W`** if there exist pairwise vertex-disjoint
nontrivial simple paths $P_1, \ldots, P_m$ in `G` whose set of endpoints equals `W`. -/
def HasPathSystem {V : Type*} (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ (m : ℕ) (u v : Fin m → V) (P : ∀ i, G.Path (u i) (v i)),
    (∀ i, u i ≠ v i) ∧
    (⋃ i, ({u i, v i} : Set V)) = W ∧
    Pairwise fun i j ↦ Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support}

/-- Definitional expansion of `HasPathSystem`. -/
theorem hasPathSystem_def {V : Type*} (G : SimpleGraph V) (W : Set V) :
    HasPathSystem G W =
      ∃ (m : ℕ) (u v : Fin m → V) (P : ∀ i, G.Path (u i) (v i)),
        (∀ i, u i ≠ v i) ∧
        (⋃ i, ({u i, v i} : Set V)) = W ∧
        Pairwise fun i j ↦
          Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support} := rfl

/-- Logical characterization of `HasPathSystem`. -/
@[simp, grind =]
theorem hasPathSystem_iff {V : Type*} {G : SimpleGraph V} {W : Set V} :
    HasPathSystem G W ↔
      ∃ (m : ℕ) (u v : Fin m → V) (P : ∀ i, G.Path (u i) (v i)),
        (∀ i, u i ≠ v i) ∧
        (⋃ i, ({u i, v i} : Set V)) = W ∧
        Pairwise fun i j ↦
          Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support} := Iff.rfl

/-- Every graph has the empty path system with respect to `∅`. -/
theorem hasPathSystem_empty {V : Type*} (G : SimpleGraph V) : HasPathSystem G ∅ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩

/-- Internal-vertex exclusion for a path system: if pairwise vertex-disjoint paths `P i` from
`u i` to `v i` have endpoint union `W`, then no internal vertex of `P i` belongs to `W`. -/
theorem notMem_of_mem_support_of_ne_endpoints {V : Type*} {G : SimpleGraph V} {W : Set V}
    {m : ℕ} {u v : Fin m → V} {P : ∀ i, G.Path (u i) (v i)}
    (hW : (⋃ i, ({u i, v i} : Set V)) = W)
    (hdisj : Pairwise fun i j ↦
      Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support})
    {i : Fin m} {x : V} (hx : x ∈ (P i).1.support) (hxu : x ≠ u i) (hxv : x ≠ v i) :
    x ∉ W := by
  intro hxW
  rw [← hW, Set.mem_iUnion] at hxW
  obtain ⟨j, hxj⟩ := hxW
  by_cases hij : i = j
  · subst hij
    rcases hxj with rfl | rfl
    · exact hxu rfl
    · exact hxv rfl
  · have hxj_supp : x ∈ (P j).1.support := by
      rcases hxj with rfl | rfl
      · exact (P j).1.start_mem_support
      · exact (P j).1.end_mem_support
    exact Set.disjoint_left.mp (hdisj hij) hx hxj_supp

/-- Endpoint-counting identity for a path system: if `m` pairwise vertex-disjoint nontrivial paths
`P i` from `u i` to `v i` have endpoint union `W`, then `W.ncard = 2 * m`. -/
theorem ncard_eq_two_mul_of_endpoints {V : Type*} {G : SimpleGraph V} {W : Set V}
    {m : ℕ} {u v : Fin m → V} {P : ∀ i, G.Path (u i) (v i)}
    (hne : ∀ i, u i ≠ v i)
    (hW : (⋃ i, ({u i, v i} : Set V)) = W)
    (hdisj : Pairwise fun i j ↦
      Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support}) :
    W.ncard = 2 * m := by
  classical
  let F : Fin m → Finset V := fun i ↦ {u i, v i}
  have hcoe : ((Finset.univ.biUnion F : Finset V) : Set V) = W := by
    rw [← hW, Finset.coe_biUnion]
    ext x
    simp [F]
  have hpdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint F := by
    intro i _ j _ hij
    change Disjoint (F i) (F j)
    rw [← Finset.disjoint_coe]
    refine (hdisj hij).mono ?_ ?_
    · intro x hx
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (P i).1.start_mem_support
      · exact (P i).1.end_mem_support
    · intro x hx
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (P j).1.start_mem_support
      · exact (P j).1.end_mem_support
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hpdisj]
  have hcardF : ∀ i : Fin m, (F i).card = 2 := fun i ↦ Finset.card_pair (hne i)
  simp [hcardF, mul_comm]

/-- If `G` admits a path system with respect to `W`, then `W.ncard` is even. -/
theorem HasPathSystem.even_ncard {V : Type*} {G : SimpleGraph V} {W : Set V}
    (h : HasPathSystem G W) : Even W.ncard := by
  obtain ⟨m, u, v, P, hne, hW, hdisj⟩ := h
  rw [ncard_eq_two_mul_of_endpoints hne hW hdisj]
  exact even_two_mul m

/-! ### 3. Spanning Path-Cycle Systems (`HasSpanningPathCycleSystem`) -/

/-- A graph `G` **has a spanning path-cycle system with respect to `W`** if there exist pairwise
vertex-disjoint nontrivial paths $P_1, \ldots, P_m$ and cycles $C_1, \ldots, C_n$ in `G` such that
the endpoints of the paths partition `W` and the vertices of all paths and cycles cover `Set.univ`.
-/
def HasSpanningPathCycleSystem {V : Type*} (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ (m n : ℕ) (u v : Fin m → V) (P : ∀ i, G.Path (u i) (v i))
    (z : Fin n → V) (C : ∀ j, G.Walk (z j) (z j)),
    (∀ i, u i ≠ v i) ∧
    (⋃ i, ({u i, v i} : Set V)) = W ∧
    (∀ j, (C j).IsCycle) ∧
    (Pairwise fun i j ↦ Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support}) ∧
    (Pairwise fun i j ↦ Disjoint {x : V | x ∈ (C i).support} {x : V | x ∈ (C j).support}) ∧
    (∀ i j, Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (C j).support}) ∧
    (⋃ i, {x : V | x ∈ (P i).1.support}) ∪ (⋃ j, {x : V | x ∈ (C j).support}) = Set.univ

/-- Definitional expansion of `HasSpanningPathCycleSystem`. -/
theorem hasSpanningPathCycleSystem_def {V : Type*} (G : SimpleGraph V) (W : Set V) :
    HasSpanningPathCycleSystem G W =
      ∃ (m n : ℕ) (u v : Fin m → V) (P : ∀ i, G.Path (u i) (v i))
        (z : Fin n → V) (C : ∀ j, G.Walk (z j) (z j)),
        (∀ i, u i ≠ v i) ∧
        (⋃ i, ({u i, v i} : Set V)) = W ∧
        (∀ j, (C j).IsCycle) ∧
        (Pairwise fun i j ↦
          Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support}) ∧
        (Pairwise fun i j ↦
          Disjoint {x : V | x ∈ (C i).support} {x : V | x ∈ (C j).support}) ∧
        (∀ i j, Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (C j).support}) ∧
        (⋃ i, {x : V | x ∈ (P i).1.support}) ∪ (⋃ j, {x : V | x ∈ (C j).support}) = Set.univ := rfl

/-- Logical characterization of `HasSpanningPathCycleSystem`. -/
@[simp, grind =]
theorem hasSpanningPathCycleSystem_iff {V : Type*} {G : SimpleGraph V} {W : Set V} :
    HasSpanningPathCycleSystem G W ↔
      ∃ (m n : ℕ) (u v : Fin m → V) (P : ∀ i, G.Path (u i) (v i))
        (z : Fin n → V) (C : ∀ j, G.Walk (z j) (z j)),
        (∀ i, u i ≠ v i) ∧
        (⋃ i, ({u i, v i} : Set V)) = W ∧
        (∀ j, (C j).IsCycle) ∧
        (Pairwise fun i j ↦
          Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (P j).1.support}) ∧
        (Pairwise fun i j ↦
          Disjoint {x : V | x ∈ (C i).support} {x : V | x ∈ (C j).support}) ∧
        (∀ i j, Disjoint {x : V | x ∈ (P i).1.support} {x : V | x ∈ (C j).support}) ∧
        (⋃ i, {x : V | x ∈ (P i).1.support}) ∪ (⋃ j, {x : V | x ∈ (C j).support}) = Set.univ :=
  Iff.rfl

/-- Every spanning path-cycle system with respect to `W` restricts to a path system with respect
to `W` by retaining its path components. -/
theorem HasSpanningPathCycleSystem.hasPathSystem {V : Type*} {G : SimpleGraph V} {W : Set V}
    (h : HasSpanningPathCycleSystem G W) : HasPathSystem G W := by
  obtain ⟨m, _, u, v, P, _, _, hne, hW, _, hdisjP, _, _, _⟩ := h
  exact ⟨m, u, v, P, hne, hW, hdisjP⟩

/-- If `G` admits a spanning path-cycle system with respect to `W`, then `W.ncard` is even. -/
theorem HasSpanningPathCycleSystem.even_ncard {V : Type*} {G : SimpleGraph V} {W : Set V}
    (h : HasSpanningPathCycleSystem G W) : Even W.ncard :=
  h.hasPathSystem.even_ncard

/-! ### 4. Target Degree Function and Subgraph/Factor Characterizations -/

/-- The target degree function for spanning path-cycle systems and path systems with respect to
`W`: `1` on `W` and `2` on `Wᶜ`. -/
noncomputable def pathCycleDegree {V : Type*} (W : Set V) (v : V) : ℕ := by
  classical exact if v ∈ W then 1 else 2

/-- Definitional expansion of `pathCycleDegree` under `[Decidable (v ∈ W)]`. -/
theorem pathCycleDegree_def {V : Type*} (W : Set V) (v : V) [Decidable (v ∈ W)] :
    pathCycleDegree W v = if v ∈ W then 1 else 2 := by
  unfold pathCycleDegree
  split_ifs <;> rfl

/-- On vertices `v ∈ W`, `pathCycleDegree W v` equals `1`. -/
@[simp, grind =]
theorem pathCycleDegree_of_mem {V : Type*} {W : Set V} {v : V} (hv : v ∈ W) :
    pathCycleDegree W v = 1 := by
  unfold pathCycleDegree
  split_ifs
  rfl

/-- On vertices `v ∉ W`, `pathCycleDegree W v` equals `2`. -/
@[simp, grind =]
theorem pathCycleDegree_of_notMem {V : Type*} {W : Set V} {v : V} (hv : v ∉ W) :
    pathCycleDegree W v = 2 := by
  unfold pathCycleDegree
  split_ifs
  rfl

/-- Every vertex satisfies `1 ≤ pathCycleDegree W v`. -/
theorem one_le_pathCycleDegree {V : Type*} (W : Set V) (v : V) :
    1 ≤ pathCycleDegree W v := by
  by_cases hv : v ∈ W <;> simp [hv]

/-- Every vertex satisfies `pathCycleDegree W v ≤ 2`. -/
theorem pathCycleDegree_le_two {V : Type*} (W : Set V) (v : V) :
    pathCycleDegree W v ≤ 2 := by
  by_cases hv : v ∈ W <;> simp [hv]

/-! #### Private Helpers for Walk Subgraphs and Max-Degree-2 Component Decompositions -/

private lemma neighborSet_spanningCoe_eq {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (v : V) : H.spanningCoe.neighborSet v = H.neighborSet v := rfl

private lemma neighborSet_toSubgraph_eq_empty_of_notMem {V : Type*} {G : SimpleGraph V}
    {u v x : V} (p : G.Walk u v) (hx : x ∉ p.support) :
    p.toSubgraph.spanningCoe.neighborSet x = ∅ := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.Subgraph.spanningCoe_adj,
    Set.mem_empty_iff_false, iff_false]
  intro hadj
  exact hx (p.mem_support_of_adj_toSubgraph hadj)

private lemma ncard_neighborSet_path_endpoint {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Path u v) (hne : u ≠ v) (hx : x = u ∨ x = v) :
    (p.1.toSubgraph.spanningCoe.neighborSet x).ncard = 1 := by
  have hnotnil : ¬ p.1.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  rw [neighborSet_spanningCoe_eq]
  rcases hx with rfl | rfl
  · rw [p.2.neighborSet_toSubgraph_startpoint hnotnil, Set.ncard_singleton]
  · rw [p.2.neighborSet_toSubgraph_endpoint hnotnil, Set.ncard_singleton]

private lemma ncard_neighborSet_path_internal {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Path u v) (hx : x ∈ p.1.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    (p.1.toSubgraph.spanningCoe.neighborSet x).ncard = 2 := by
  rw [neighborSet_spanningCoe_eq]
  obtain ⟨k, hkx, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rw [← hkx]
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hxu (hkx.symm.trans p.1.getVert_zero)
  have hklt : k < p.1.length := by
    refine lt_of_le_of_ne hk_le ?_
    rintro rfl
    exact hxv (hkx.symm.trans p.1.getVert_length)
  exact p.2.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hklt

private lemma neighborSet_iSup_eq_of_mem {V ι : Type*} {H : ι → SimpleGraph V} {S : ι → Set V}
    (hsupp : ∀ i x, x ∉ S i → (H i).neighborSet x = ∅)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {i : ι} {x : V} (hx : x ∈ S i) :
    (⨆ j, H j).neighborSet x = (H i).neighborSet x := by
  rw [SimpleGraph.neighborSet_iSup]
  ext y
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨i, hi⟩⟩
  by_cases hij : i = j
  · exact hij ▸ hj
  · have hx_not : x ∉ S j := Set.disjoint_left.mp (hdisj hij) hx
    rw [hsupp j x hx_not] at hj
    exact False.elim hj

private lemma neighborSet_iSup_eq_empty_of_forall_notMem {V ι : Type*} {H : ι → SimpleGraph V}
    {S : ι → Set V} (hsupp : ∀ i x, x ∉ S i → (H i).neighborSet x = ∅)
    {x : V} (hx : ∀ i, x ∉ S i) :
    (⨆ j, H j).neighborSet x = ∅ := by
  rw [SimpleGraph.neighborSet_iSup]
  ext y
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i hi
  rw [hsupp i x (hx i)] at hi
  exact hi

private lemma exists_longest_path_from {V : Type*} [Finite V] (J : SimpleGraph V) (u₀ : V) :
    ∃ (v₀ : V) (p : J.Path u₀ v₀),
      ∀ (y : V) (q : J.Path u₀ y), q.1.length ≤ p.1.length := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P_len : ℕ → Prop := fun k ↦ ∃ (y : V) (p : J.Path u₀ y), p.1.length = k
  have h0 : P_len 0 := ⟨u₀, SimpleGraph.Path.nil, rfl⟩
  obtain ⟨v₀, p, hpL⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  refine ⟨v₀, p, fun y q ↦ ?_⟩
  have hle_card : q.1.length ≤ Fintype.card V := by
    have hnodup : q.1.support.Nodup := q.2.support_nodup
    have hcard : q.1.support.toFinset.card ≤ Fintype.card V :=
      Finset.card_le_univ q.1.support.toFinset
    rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support] at hcard
    omega
  rw [hpL]
  exact Nat.le_findGreatest hle_card ⟨y, q, rfl⟩

private lemma not_internal_of_adj_end_of_deg_le_two {V : Type*} [Finite V] {J : SimpleGraph V}
    (hdeg_le : ∀ v : V, (J.neighborSet v).ncard ≤ 2) {u₀ v₀ z : V} (p : J.Path u₀ v₀)
    (hz_adj : J.Adj v₀ z) (hz_ne_pen : z ≠ p.1.penultimate)
    (hz_mem : z ∈ p.1.support) : z = u₀ := by
  obtain ⟨k, hzk, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_mem
  by_cases hk0 : k = 0
  · rw [← hzk, hk0, p.1.getVert_zero]
  have hklt : k < p.1.length := by
    refine lt_of_le_of_ne hk_le ?_
    rintro rfl
    rw [p.1.getVert_length] at hzk
    exact hz_adj.ne hzk
  have hsub : p.1.toSubgraph.neighborSet (p.1.getVert k) ⊆ J.neighborSet z := by
    rw [← hzk]
    intro w hw
    exact p.1.toSubgraph.adj_sub hw
  have hpair : p.1.toSubgraph.neighborSet (p.1.getVert k) =
      {p.1.getVert (k - 1), p.1.getVert (k + 1)} :=
    p.2.neighborSet_toSubgraph_internal hk0 hklt
  have hv₀_not : v₀ ∉ ({p.1.getVert (k - 1), p.1.getVert (k + 1)} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_⟩
    · intro h1
      have hinj := p.2.getVert_injOn (by rw [Set.mem_ofPred_eq])
        (by rw [Set.mem_ofPred_eq]; omega) (p.1.getVert_length.trans h1)
      omega
    · intro h2
      have hinj := p.2.getVert_injOn (by rw [Set.mem_ofPred_eq])
        (by rw [Set.mem_ofPred_eq]; omega) (p.1.getVert_length.trans h2)
      apply hz_ne_pen
      rw [← hzk, SimpleGraph.Walk.penultimate]
      congr 1
      omega
  have hins : insert v₀ {p.1.getVert (k - 1), p.1.getVert (k + 1)} ⊆ J.neighborSet z := by
    refine Set.insert_subset hz_adj.symm ?_
    rwa [← hpair]
  have hcard2 : ({p.1.getVert (k - 1), p.1.getVert (k + 1)} : Set V).ncard = 2 := by
    rw [← hpair]
    exact p.2.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hklt
  have hcard3 :
      (insert v₀ ({p.1.getVert (k - 1), p.1.getVert (k + 1)} : Set V)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hv₀_not, hcard2]
  have hle3 : 3 ≤ (J.neighborSet z).ncard := by
    rw [← hcard3]
    exact Set.ncard_le_ncard hins (Set.toFinite _)
  have := hdeg_le z
  omega

private lemma exists_neighbor_ne_of_ncard_eq_two {V : Type*} [Finite V] {J : SimpleGraph V}
    {v x : V} (hdeg : (J.neighborSet v).ncard = 2) :
    ∃ z : V, J.Adj v z ∧ z ≠ x := by
  by_contra! h
  have hsub : J.neighborSet v ⊆ {x} := fun z hz ↦ Set.mem_singleton_iff.mpr (h z hz)
  have hle : (J.neighborSet v).ncard ≤ ({x} : Set V).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_singleton, hdeg] at hle
  omega

private lemma supp_eq_of_closed {V : Type*} {J : SimpleGraph V} {S : Set V} {u₀ : V}
    (hreach : ∀ x ∈ S, J.Reachable u₀ x)
    (hclosed : ∀ x ∈ S, ∀ y, J.Adj x y → y ∈ S)
    (hu₀ : u₀ ∈ S) :
    S = (J.connectedComponentMk u₀).supp := by
  ext x
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun hx ↦ (hreach x hx).symm, fun hx ↦ ?_⟩
  obtain ⟨w⟩ := hx.symm
  have hw : ∀ {a b : V} (q : J.Walk a b), a ∈ S → b ∈ S := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
  exact hw w hu₀

/-- On a connected component `c` of `J ≤ G` meeting `W` where vertices in `W` have `J`-degree `1`
and vertices outside `W` have `J`-degree `0` or `2`, `c.supp` is traced by a single simple path in
`G` whose two distinct endpoints are precisely `c.supp ∩ W`. -/
private lemma decompose_path_component {V : Type*} [Finite V] {G J : SimpleGraph V} {W : Set V}
    (hJG : J ≤ G)
    (hW1 : ∀ v ∈ W, (J.neighborSet v).ncard = 1)
    (hW2 : ∀ v ∉ W, (J.neighborSet v).ncard = 0 ∨ (J.neighborSet v).ncard = 2)
    (c : J.ConnectedComponent) (hcW : (c.supp ∩ W).Nonempty) :
    ∃ (u v : V) (p : G.Path u v),
      u ≠ v ∧ ({u, v} : Set V) = c.supp ∩ W ∧ {x : V | x ∈ p.1.support} = c.supp := by
  have hdeg_le : ∀ v : V, (J.neighborSet v).ncard ≤ 2 := fun v ↦ by
    by_cases hv : v ∈ W
    · rw [hW1 v hv]; omega
    · rcases hW2 v hv with h0 | h2 <;> omega
  obtain ⟨u₀, hu₀c, hu₀W⟩ := hcW
  have hc_eq : c = J.connectedComponentMk u₀ :=
    ((SimpleGraph.ConnectedComponent.mem_supp_iff c u₀).mp hu₀c).symm
  obtain ⟨v₀, p, hmax⟩ := exists_longest_path_from J u₀
  have hu₀_deg : (J.neighborSet u₀).ncard = 1 := hW1 u₀ hu₀W
  have hu₀_adj : (J.neighborSet u₀).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨w₀, hw₀⟩ := hu₀_adj
  have hp_pos : 1 ≤ p.1.length := hmax w₀ ⟨hw₀.toWalk, hw₀.isPath_toWalk⟩
  have hne : u₀ ≠ v₀ := by
    rintro rfl
    have hnil : p.1.Nil := SimpleGraph.Walk.isPath_iff_nil.mp p.2
    rw [hnil.eq_nil] at hp_pos
    simp at hp_pos
  have hnotnil : ¬ p.1.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hv₀_adj_pen : J.Adj p.1.penultimate v₀ :=
    p.1.toSubgraph.adj_sub (p.1.toSubgraph_adj_penultimate hnotnil)
  have hv₀W : v₀ ∈ W := by
    by_contra hv₀_notW
    have hv₀_deg2 : (J.neighborSet v₀).ncard = 2 := by
      rcases hW2 v₀ hv₀_notW with h0 | h2
      · have hpos : 0 < (J.neighborSet v₀).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.1.penultimate, hv₀_adj_pen.symm⟩
        omega
      · exact h2
    obtain ⟨z, hz_adj, hz_ne_pen⟩ :=
      exists_neighbor_ne_of_ncard_eq_two (x := p.1.penultimate) hv₀_deg2
    by_cases hz_mem : z ∈ p.1.support
    · have hzu₀ : z = u₀ :=
        not_internal_of_adj_end_of_deg_le_two hdeg_le p hz_adj hz_ne_pen hz_mem
      have hu₀_snd : J.Adj u₀ p.1.snd :=
        p.1.toSubgraph.adj_sub (p.1.toSubgraph_adj_snd hnotnil)
      have hv₀_eq_snd : v₀ = p.1.snd := by
        have hpair : ({v₀, p.1.snd} : Set V) ⊆ J.neighborSet u₀ := by
          intro y hy
          rcases hy with rfl | rfl
          · exact (hzu₀ ▸ hz_adj).symm
          · exact hu₀_snd
        by_contra hne_vs
        have hle2 : 2 ≤ (J.neighborSet u₀).ncard := by
          rw [← Set.ncard_pair hne_vs]
          exact Set.ncard_le_ncard hpair (Set.toFinite _)
        omega
      have hlen1 : p.1.length = 1 := by
        have hinj := p.2.getVert_injOn (by rw [Set.mem_ofPred_eq])
          (by rw [Set.mem_ofPred_eq]; omega)
          (p.1.getVert_length.trans hv₀_eq_snd)
        omega
      apply hz_ne_pen
      rw [hzu₀, SimpleGraph.Walk.penultimate, hlen1, Nat.sub_self, p.1.getVert_zero]
    · let q : J.Path u₀ z := ⟨p.1.concat hz_adj, p.2.concat hz_mem hz_adj⟩
      have hle := hmax z q
      simp [q] at hle
  have hclosed : ∀ x ∈ p.1.support, ∀ y, J.Adj x y → y ∈ p.1.support := by
    intro x hx y hxy
    have hsub_nbr : p.1.toSubgraph.neighborSet x ⊆ J.neighborSet x :=
      fun w hw ↦ p.1.toSubgraph.adj_sub hw
    have heq_nbr : J.neighborSet x = p.1.toSubgraph.neighborSet x := by
      refine (Set.eq_of_subset_of_ncard_le hsub_nbr ?_ (Set.toFinite _)).symm
      by_cases hxu : x = u₀
      · rw [hxu, hW1 u₀ hu₀W, ← neighborSet_spanningCoe_eq,
          ncard_neighborSet_path_endpoint p hne (Or.inl rfl)]
      · by_cases hxv : x = v₀
        · rw [hxv, hW1 v₀ hv₀W, ← neighborSet_spanningCoe_eq,
            ncard_neighborSet_path_endpoint p hne (Or.inr rfl)]
        · rw [← neighborSet_spanningCoe_eq, ncard_neighborSet_path_internal p hx hxu hxv]
          exact hdeg_le x
    have hy_sub : p.1.toSubgraph.Adj x y := by
      change y ∈ p.1.toSubgraph.neighborSet x
      rwa [← heq_nbr]
    exact p.1.mem_support_of_adj_toSubgraph hy_sub.symm
  have hsupp_eq : {x : V | x ∈ p.1.support} = c.supp := by
    rw [hc_eq]
    exact supp_eq_of_closed
      (fun x hx ↦ p.1.reachable_of_mem_support p.1.start_mem_support hx)
      hclosed p.1.start_mem_support
  have hend_eq : ({u₀, v₀} : Set V) = c.supp ∩ W := by
    rw [← hsupp_eq]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hx_supp, hxW⟩ ↦ ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨p.1.start_mem_support, hu₀W⟩
      · exact ⟨p.1.end_mem_support, hv₀W⟩
    · by_contra! hne_uv
      have h2 : (J.neighborSet x).ncard = 2 := by
        have hle : 2 ≤ (J.neighborSet x).ncard := by
          rw [← ncard_neighborSet_path_internal p hx_supp hne_uv.1 hne_uv.2,
            neighborSet_spanningCoe_eq]
          exact Set.ncard_le_ncard (fun w hw ↦ p.1.toSubgraph.adj_sub hw) (Set.toFinite _)
        have := hdeg_le x
        omega
      have h1 := hW1 x hxW
      omega
  refine ⟨u₀, v₀, ⟨p.1.mapLe hJG, p.2.mapLe hJG⟩, hne, hend_eq, ?_⟩
  simpa [SimpleGraph.Walk.support_mapLe_eq_support] using hsupp_eq

/-- On a connected component `c` of `F ≤ G` disjoint from `W` where every vertex of `c` has
`F`-degree `2`, `c.supp` is traced by a single simple cycle in `G`. -/
private lemma decompose_cycle_component {V : Type*} [Finite V] {G F : SimpleGraph V}
    (hFG : F ≤ G) (hdeg_le : ∀ v : V, (F.neighborSet v).ncard ≤ 2)
    (c : F.ConnectedComponent) (hc_deg2 : ∀ v ∈ c.supp, (F.neighborSet v).ncard = 2) :
    ∃ (z : V) (C : G.Walk z z), C.IsCycle ∧ {x : V | x ∈ C.support} = c.supp := by
  obtain ⟨z₀, hz₀c⟩ := c.nonempty_supp
  have hc_eq : c = F.connectedComponentMk z₀ :=
    ((SimpleGraph.ConnectedComponent.mem_supp_iff c z₀).mp hz₀c).symm
  obtain ⟨v₀, p, hmax⟩ := exists_longest_path_from F z₀
  have hz₀_deg2 : (F.neighborSet z₀).ncard = 2 := hc_deg2 z₀ hz₀c
  have hz₀_adj : (F.neighborSet z₀).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨w₀, hw₀⟩ := hz₀_adj
  have hp_pos : 1 ≤ p.1.length := hmax w₀ ⟨hw₀.toWalk, hw₀.isPath_toWalk⟩
  have hne : z₀ ≠ v₀ := by
    rintro rfl
    have hnil : p.1.Nil := SimpleGraph.Walk.isPath_iff_nil.mp p.2
    rw [hnil.eq_nil] at hp_pos
    simp at hp_pos
  have hv₀c : v₀ ∈ c.supp := by
    rw [hc_eq, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨p.1.reverse⟩
  obtain ⟨w, hw_adj, hw_ne_pen⟩ :=
    exists_neighbor_ne_of_ncard_eq_two (x := p.1.penultimate) (hc_deg2 v₀ hv₀c)
  have hw_mem : w ∈ p.1.support := by
    by_contra hw_not
    let q : F.Path z₀ w := ⟨p.1.concat hw_adj, p.2.concat hw_not hw_adj⟩
    have hle := hmax w q
    simp [q] at hle
  have hwz₀ : w = z₀ :=
    not_internal_of_adj_end_of_deg_le_two hdeg_le p hw_adj hw_ne_pen hw_mem
  have hlen_ge2 : 2 ≤ p.1.length := by
    by_contra hlt2
    have hlen1 : p.1.length = 1 := by omega
    apply hw_ne_pen
    rw [hwz₀, SimpleGraph.Walk.penultimate, hlen1, Nat.sub_self, p.1.getVert_zero]
  have hnot_mem_edges : s(z₀, v₀) ∉ p.reverse.1.edges := by
    intro he
    rw [SimpleGraph.Path.reverse_coe, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    have hlen1 := p.2.length_eq_one_of_mem_edges he
    omega
  have hz₀v₀ : F.Adj z₀ v₀ := (hwz₀ ▸ hw_adj).symm
  let cF : F.Walk z₀ z₀ := SimpleGraph.Walk.cons hz₀v₀ p.reverse.1
  have hcF : cF.IsCycle := p.reverse.cons_isCycle hz₀v₀ hnot_mem_edges
  have hclosed : ∀ x ∈ cF.support, ∀ y, F.Adj x y → y ∈ cF.support := by
    intro x hx y hxy
    have hsub_nbr : cF.toSubgraph.neighborSet x ⊆ F.neighborSet x :=
      fun u hu ↦ cF.toSubgraph.adj_sub hu
    have heq_nbr : F.neighborSet x = cF.toSubgraph.neighborSet x := by
      refine (Set.eq_of_subset_of_ncard_le hsub_nbr ?_ (Set.toFinite _)).symm
      rw [hcF.ncard_neighborSet_toSubgraph_eq_two hx]
      exact hdeg_le x
    have hy_sub : cF.toSubgraph.Adj x y := by
      change y ∈ cF.toSubgraph.neighborSet x
      rwa [← heq_nbr]
    exact cF.mem_support_of_adj_toSubgraph hy_sub.symm
  have hsupp_eq : {x : V | x ∈ cF.support} = c.supp := by
    rw [hc_eq]
    exact supp_eq_of_closed
      (fun x hx ↦ cF.reachable_of_mem_support cF.start_mem_support hx)
      hclosed cF.start_mem_support
  refine ⟨z₀, cF.mapLe hFG, hcF.mapLe hFG, ?_⟩
  simpa [SimpleGraph.Walk.support_mapLe_eq_support] using hsupp_eq

/-- On a finite vertex type, `G` admits a spanning path-cycle system with respect to `W` if and
only if `G` has a spanning subgraph `F ≤ G` with degree `1` on `W` and degree `2` outside `W`. -/
theorem hasSpanningPathCycleSystem_iff_exists_degree_subgraph {V : Type*} [Finite V]
    (G : SimpleGraph V) (W : Set V) :
    HasSpanningPathCycleSystem G W ↔
      ∃ F : SimpleGraph V, F ≤ G ∧ ∀ v : V, (F.neighborSet v).ncard = pathCycleDegree W v := by
  constructor
  · rintro ⟨m, n, u, v, P, z, C, hne, hW, hC, hdisjP, hdisjC, hdisjPC, hspan⟩
    let H : Fin m ⊕ Fin n → SimpleGraph V :=
      Sum.elim (fun i ↦ (P i).1.toSubgraph.spanningCoe) (fun j ↦ (C j).toSubgraph.spanningCoe)
    let S : Fin m ⊕ Fin n → Set V :=
      Sum.elim (fun i ↦ {x : V | x ∈ (P i).1.support}) (fun j ↦ {x : V | x ∈ (C j).support})
    have hsupp : ∀ k x, x ∉ S k → (H k).neighborSet x = ∅ := by
      rintro (i | j) x hx
      · exact neighborSet_toSubgraph_eq_empty_of_notMem (P i).1 hx
      · exact neighborSet_toSubgraph_eq_empty_of_notMem (C j) hx
    have hdisjS : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂) := by
      rintro (i₁ | j₁) (i₂ | j₂) hk
      · exact hdisjP (fun h ↦ hk (congrArg Sum.inl h))
      · exact hdisjPC i₁ j₂
      · exact (hdisjPC i₂ j₁).symm
      · exact hdisjC (fun h ↦ hk (congrArg Sum.inr h))
    refine ⟨⨆ k, H k, iSup_le fun k ↦ ?_, fun x ↦ ?_⟩
    · rcases k with i | j <;> exact SimpleGraph.Subgraph.spanningCoe_le _
    · have hx_univ : x ∈ (⋃ i, {y : V | y ∈ (P i).1.support}) ∪
          (⋃ j, {y : V | y ∈ (C j).support}) := by
        rw [hspan]; trivial
      rcases hx_univ with hxP | hxC
      · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxP
        have hnbr := neighborSet_iSup_eq_of_mem hsupp hdisjS (i := .inl i) hxi
        rw [hnbr]
        by_cases hxW : x ∈ W
        · rw [pathCycleDegree_of_mem hxW]
          have h_end : x = u i ∨ x = v i := by
            by_contra! hne_end
            exact notMem_of_mem_support_of_ne_endpoints hW hdisjP hxi hne_end.1 hne_end.2 hxW
          exact ncard_neighborSet_path_endpoint (P i) (hne i) h_end
        · rw [pathCycleDegree_of_notMem hxW]
          have hxu : x ≠ u i := by
            rintro rfl
            exact hxW (hW ▸ Set.mem_iUnion.mpr ⟨i, Or.inl rfl⟩)
          have hxv : x ≠ v i := by
            rintro rfl
            exact hxW (hW ▸ Set.mem_iUnion.mpr ⟨i, Or.inr rfl⟩)
          exact ncard_neighborSet_path_internal (P i) hxi hxu hxv
      · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxC
        have hnbr := neighborSet_iSup_eq_of_mem hsupp hdisjS (i := .inr j) hxj
        have hx_notW : x ∉ W := by
          intro hxW
          rw [← hW, Set.mem_iUnion] at hxW
          obtain ⟨i, hxi_uv⟩ := hxW
          have hxi_supp : x ∈ (P i).1.support := by
            rcases hxi_uv with rfl | rfl
            · exact (P i).1.start_mem_support
            · exact (P i).1.end_mem_support
          exact Set.disjoint_left.mp (hdisjPC i j) hxi_supp hxj
        rw [hnbr, pathCycleDegree_of_notMem hx_notW]
        exact (hC j).ncard_neighborSet_toSubgraph_eq_two hxj
  · rintro ⟨F, hFG, hFdeg⟩
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hW1 : ∀ v ∈ W, (F.neighborSet v).ncard = 1 := fun v hv ↦ by
      rw [hFdeg v, pathCycleDegree_of_mem hv]
    have hW2 : ∀ v ∉ W, (F.neighborSet v).ncard = 0 ∨ (F.neighborSet v).ncard = 2 := fun v hv ↦
      Or.inr (by rw [hFdeg v, pathCycleDegree_of_notMem hv])
    have hdeg_le : ∀ v : V, (F.neighborSet v).ncard ≤ 2 := fun v ↦ by
      rw [hFdeg v]; exact pathCycleDegree_le_two W v
    let CompP := {c : F.ConnectedComponent // (c.supp ∩ W).Nonempty}
    let CompC := {c : F.ConnectedComponent // c.supp ∩ W = ∅}
    let _ : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
    let _ : Fintype CompP := Fintype.ofFinite CompP
    let _ : Fintype CompC := Fintype.ofFinite CompC
    let eP : Fin (Fintype.card CompP) ≃ CompP := (Fintype.equivFin CompP).symm
    let eC : Fin (Fintype.card CompC) ≃ CompC := (Fintype.equivFin CompC).symm
    have hP_ex : ∀ i : Fin (Fintype.card CompP),
        ∃ (u v : V) (p : G.Path u v),
          u ≠ v ∧ ({u, v} : Set V) = (eP i).1.supp ∩ W ∧
            {x : V | x ∈ p.1.support} = (eP i).1.supp :=
      fun i ↦ decompose_path_component hFG hW1 hW2 (eP i).1 (eP i).2
    choose u v P hne hendP hsuppP using hP_ex
    have hC_ex : ∀ j : Fin (Fintype.card CompC),
        ∃ (z : V) (C : G.Walk z z), C.IsCycle ∧ {x : V | x ∈ C.support} = (eC j).1.supp :=
      fun j ↦ decompose_cycle_component hFG hdeg_le (eC j).1 fun x hx ↦ by
        have hxW : x ∉ W := fun h ↦ by
          have : x ∈ (eC j).1.supp ∩ W := ⟨hx, h⟩
          rw [(eC j).2] at this
          exact this
        rw [hFdeg x, pathCycleDegree_of_notMem hxW]
    choose z C hCyc hsuppC using hC_ex
    refine ⟨Fintype.card CompP, Fintype.card CompC, u, v, P, z, C, hne, ?_, hCyc, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, hendP, Set.mem_inter_iff]
      refine ⟨fun ⟨i, _, hxW⟩ ↦ hxW, fun hxW ↦ ?_⟩
      let c : CompP := ⟨F.connectedComponentMk x, ⟨x, rfl, hxW⟩⟩
      refine ⟨eP.symm c, ?_, hxW⟩
      rw [eP.apply_symm_apply]
      rfl
    · intro i₁ i₂ hi
      rw [hsuppP i₁, hsuppP i₂]
      exact F.pairwise_disjoint_supp_connectedComponent
        (fun hc ↦ hi (eP.injective (Subtype.ext hc)))
    · intro j₁ j₂ hj
      rw [hsuppC j₁, hsuppC j₂]
      exact F.pairwise_disjoint_supp_connectedComponent
        (fun hc ↦ hj (eC.injective (Subtype.ext hc)))
    · intro i j
      rw [hsuppP i, hsuppC j]
      refine F.pairwise_disjoint_supp_connectedComponent fun hc ↦ ?_
      have hne_empty := (eP i).2.ne_empty
      rw [hc, (eC j).2] at hne_empty
      exact hne_empty rfl
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, hsuppP, hsuppC, Set.mem_univ, iff_true]
      let c := F.connectedComponentMk x
      by_cases hcW : (c.supp ∩ W).Nonempty
      · refine Or.inl ⟨eP.symm ⟨c, hcW⟩, ?_⟩
        rw [eP.apply_symm_apply]
        rfl
      · have hc0 : c.supp ∩ W = ∅ := Set.not_nonempty_iff_eq_empty.mp hcW
        refine Or.inr ⟨eC.symm ⟨c, hc0⟩, ?_⟩
        rw [eC.apply_symm_apply]
        rfl

/-- On a finite vertex type, `G` admits a path system with respect to `W` if and only if `G` has
a `(0, pathCycleDegree W)`-parity factor (`SimpleGraph.HasZeroHParityFactor`). -/
theorem hasPathSystem_iff_hasZeroHParityFactor {V : Type*} [Finite V]
    (G : SimpleGraph V) (W : Set V) :
    HasPathSystem G W ↔ G.HasZeroHParityFactor (pathCycleDegree W) := by
  constructor
  · rintro ⟨m, u, v, P, hne, hW, hdisj⟩
    let H : Fin m → SimpleGraph V := fun i ↦ (P i).1.toSubgraph.spanningCoe
    let S : Fin m → Set V := fun i ↦ {x : V | x ∈ (P i).1.support}
    have hsupp : ∀ i x, x ∉ S i → (H i).neighborSet x = ∅ :=
      fun i x hx ↦ neighborSet_toSubgraph_eq_empty_of_notMem (P i).1 hx
    refine ⟨⨆ i, H i, iSup_le fun i ↦ SimpleGraph.Subgraph.spanningCoe_le _, fun x ↦ ?_⟩
    by_cases hxW : x ∈ W
    · rw [pathCycleDegree_of_mem hxW]
      have hx_uv : x ∈ ⋃ i, ({u i, v i} : Set V) := hW ▸ hxW
      obtain ⟨i, hxi_uv⟩ := Set.mem_iUnion.mp hx_uv
      have hxi_supp : x ∈ S i := by
        rcases hxi_uv with rfl | rfl
        · exact (P i).1.start_mem_support
        · exact (P i).1.end_mem_support
      rw [neighborSet_iSup_eq_of_mem hsupp hdisj hxi_supp,
        ncard_neighborSet_path_endpoint (P i) (hne i) hxi_uv]
      exact ⟨le_rfl, Nat.ModEq.rfl⟩
    · rw [pathCycleDegree_of_notMem hxW]
      by_cases hxS : ∃ i, x ∈ S i
      · obtain ⟨i, hxi⟩ := hxS
        have hxu : x ≠ u i := by
          rintro rfl
          exact hxW (hW ▸ Set.mem_iUnion.mpr ⟨i, Or.inl rfl⟩)
        have hxv : x ≠ v i := by
          rintro rfl
          exact hxW (hW ▸ Set.mem_iUnion.mpr ⟨i, Or.inr rfl⟩)
        rw [neighborSet_iSup_eq_of_mem hsupp hdisj hxi,
          ncard_neighborSet_path_internal (P i) hxi hxu hxv]
        exact ⟨le_rfl, Nat.ModEq.rfl⟩
      · push Not at hxS
        rw [neighborSet_iSup_eq_empty_of_forall_notMem hsupp hxS, Set.ncard_empty]
        exact ⟨by decide, by decide⟩
  · rintro ⟨J, hJG, hJ⟩
    classical
    have hW1 : ∀ v ∈ W, (J.neighborSet v).ncard = 1 := fun v hv ↦ by
      obtain ⟨hle, hmod⟩ := hJ v
      rw [pathCycleDegree_of_mem hv] at hle hmod
      change (J.neighborSet v).ncard % 2 = 1 % 2 at hmod
      omega
    have hW2 : ∀ v ∉ W, (J.neighborSet v).ncard = 0 ∨ (J.neighborSet v).ncard = 2 := fun v hv ↦ by
      obtain ⟨hle, hmod⟩ := hJ v
      rw [pathCycleDegree_of_notMem hv] at hle hmod
      change (J.neighborSet v).ncard % 2 = 2 % 2 at hmod
      omega
    let CompP := {c : J.ConnectedComponent // (c.supp ∩ W).Nonempty}
    let _ : Fintype J.ConnectedComponent := Fintype.ofFinite J.ConnectedComponent
    let _ : Fintype CompP := Fintype.ofFinite CompP
    let eP : Fin (Fintype.card CompP) ≃ CompP := (Fintype.equivFin CompP).symm
    have hP_ex : ∀ i : Fin (Fintype.card CompP),
        ∃ (u v : V) (p : G.Path u v),
          u ≠ v ∧ ({u, v} : Set V) = (eP i).1.supp ∩ W ∧
            {x : V | x ∈ p.1.support} = (eP i).1.supp :=
      fun i ↦ decompose_path_component hJG hW1 hW2 (eP i).1 (eP i).2
    choose u v P hne hendP hsuppP using hP_ex
    refine ⟨Fintype.card CompP, u, v, P, hne, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, hendP, Set.mem_inter_iff]
      refine ⟨fun ⟨i, _, hxW⟩ ↦ hxW, fun hxW ↦ ?_⟩
      let c : CompP := ⟨J.connectedComponentMk x, ⟨x, rfl, hxW⟩⟩
      refine ⟨eP.symm c, ?_, hxW⟩
      rw [eP.apply_symm_apply]
      rfl
    · intro i₁ i₂ hi
      rw [hsuppP i₁, hsuppP i₂]
      exact J.pairwise_disjoint_supp_connectedComponent
        (fun hc ↦ hi (eP.injective (Subtype.ext hc)))

/-! ### 5. Distance-$3$ to Neighborhood-Intersection Bound -/

/-- If every pair of distinct vertices in `W` has extended distance at least `3` in `G`, then
every vertex `v` of `G` has at most one neighbor in `W`. -/
theorem ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three {V : Type*} {G : SimpleGraph V}
    {W : Set V} (hdist : W.Pairwise fun u v ↦ 3 ≤ G.edist u v) (v : V) :
    (G.neighborSet v ∩ W).ncard ≤ 1 := by
  have hsub : (G.neighborSet v ∩ W).Subsingleton := fun x hx y hy ↦ by
    by_contra hxy
    have h3 : 3 ≤ G.edist x y := hdist hx.2 hy.2 hxy
    have h2 : G.edist x y ≤ 2 :=
      G.edist_le (SimpleGraph.Walk.cons hx.1.symm
        (SimpleGraph.Walk.cons hy.1 SimpleGraph.Walk.nil))
    exact absurd (h3.trans h2) (by decide)
  rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
  · simp [h0]
  · simp [hx]

end Papers.arxiv_2508_11302
