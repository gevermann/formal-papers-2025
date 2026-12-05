module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Alexis A. Dowhuszko, Mehdi
   Sookhak, Risto Wichman, "Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic
   Environments with Random Obstacles", arXiv:2507.21676, https://arxiv.org/abs/2507.21676.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_21676/README.md.
-/

public import Papers.arxiv_2507_21676.PVGraph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Maximal Clique Clustering (MCC) and Maximum Clique Packing (MCP)

This module formalizes the two PV-graph clustering algorithms of Section IV of Abedi et al.,
*Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with Random
Obstacles* (`arXiv:2507.21676`), together with their formal LoS coverage and tolerable-gap
guarantees and a concrete two-realization stochastic environment instantiation.

## Main declarations

* `greedyClique`: greedy clique construction scanning an ordered list of PV-graph nodes and
  adding each candidate node that is adjacent to all current cluster members and preserves
  non-empty cluster visibility $\mathcal{V}_r(c') \neq \emptyset$.
* `mccClustering`, `mcc_guarantees_seamless_coverage`: Maximal Clique Clustering (MCC, Section
  IV.A), partitioning the PV graph into pairwise disjoint maximal visibility cliques by
  iteratively sorting remaining nodes in ascending order of degree, and proving full LoS
  coverage across all realizations when $R \le \sqrt{3}\,r$.
* `mcpPacking`, `mcpPacking_tolerable_gap`: Maximum Clique Packing (MCP, Section IV.B,
  Algorithm 2), iteratively extracting high-degree visibility cliques in descending order of
  degree and pruning any realization once at most $\alpha_{\text{GAP}} M^{(t)}$ of its
  triangles remain uncovered, guaranteeing at least $(1 - \alpha_{\text{GAP}}) M^{(t)}$
  covered triangles in every realization.
* `exampleTwoRealizationEnv`, `exampleTwoRealization_seamless_coverage`: non-degenerate
  two-realization ($T = 2$) stochastic environment with a moving obstacle and verified seamless
  LoS coverage.

## Source correspondence

* `mccClustering`, `mcc_guarantees_seamless_coverage`: Maximal Clique Clustering (Section IV.A,
  `main.tex:622-705`).
* `mcpPacking`, `mcpPacking_tolerable_gap`: Maximum Clique Packing, Algorithm 2
  (`\label{tabel:Maximum_Clique_partitioning}`, `main.tex:741-864`).
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

namespace StochasticEnvironment

/-- Single greedy step of MCC and MCP (`main.tex:655-661, 800-806`): adds node `u` to the
current cluster `c` iff `u` is adjacent to every vertex in `c` and the augmented cluster
retains a non-empty visibility area $\mathcal{V}_r(\{u\} \cup c) \neq \emptyset$. -/
def greedyCliqueStep (env : StochasticEnvironment) (r : ℝ)
    (c : Finset env.PVNode) (u : env.PVNode) : Finset env.PVNode :=
  by
    classical
    exact if (∀ v ∈ c, (env.pvGraph r).Adj u v) ∧
        (env.clusterVisibility r (insert u c)).Nonempty then
      insert u c
    else
      c

/-- Greedy visibility-clique builder scanning a candidate node list `order` sequentially. -/
def greedyClique (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) : Finset env.PVNode :=
  order.foldl (greedyCliqueStep env r) ∅

lemma greedyCliqueStep_subset (env : StochasticEnvironment) (r : ℝ)
    (c : Finset env.PVNode) (u : env.PVNode) :
    greedyCliqueStep env r c u ⊆ insert u c := by
  classical
  dsimp [greedyCliqueStep]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert u c

lemma subset_greedyCliqueStep (env : StochasticEnvironment) (r : ℝ)
    (c : Finset env.PVNode) (u : env.PVNode) :
    c ⊆ greedyCliqueStep env r c u := by
  classical
  dsimp [greedyCliqueStep]
  split_ifs
  · exact Finset.subset_insert u c
  · exact Finset.Subset.rfl

lemma greedyCliqueStep_isClique (env : StochasticEnvironment) (r : ℝ)
    {c : Finset env.PVNode} (hc : (env.pvGraph r).IsClique (c : Set env.PVNode))
    (u : env.PVNode) :
    (env.pvGraph r).IsClique (greedyCliqueStep env r c u : Set env.PVNode) := by
  classical
  dsimp [greedyCliqueStep]
  split_ifs with h
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact h.1 y hy
    · exact ((env.pvGraph r).adj_comm y x).mp (h.1 x hx)
    · exact hc hx hy hxy
  · exact hc

lemma greedyCliqueStep_nonempty_vis (env : StochasticEnvironment) (r : ℝ)
    {c : Finset env.PVNode} (hc : (env.clusterVisibility r c).Nonempty)
    (u : env.PVNode) :
    (env.clusterVisibility r (greedyCliqueStep env r c u)).Nonempty := by
  classical
  dsimp [greedyCliqueStep]
  split_ifs with h
  · exact h.2
  · exact hc

private lemma foldl_greedyCliqueStep_subset (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) (c : Finset env.PVNode) :
    order.foldl (greedyCliqueStep env r) c ⊆ c ∪ order.toFinset := by
  induction order generalizing c with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    refine (ih _).trans ?_
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
    rcases hx with hstep | hrest
    · have hsub := greedyCliqueStep_subset env r c u hstep
      simp only [Finset.mem_insert] at hsub
      rcases hsub with rfl | hc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hc
    · exact Or.inr (Or.inr hrest)

private lemma foldl_greedyCliqueStep_isClique (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) {c : Finset env.PVNode}
    (hc : (env.pvGraph r).IsClique (c : Set env.PVNode)) :
    (env.pvGraph r).IsClique
      ((order.foldl (greedyCliqueStep env r) c : Finset env.PVNode) : Set env.PVNode) := by
  induction order generalizing c with
  | nil => simpa using hc
  | cons u us ih =>
    simp only [List.foldl_cons]
    exact ih (greedyCliqueStep_isClique env r hc u)

private lemma foldl_greedyCliqueStep_nonempty_vis (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) {c : Finset env.PVNode}
    (hc : (env.clusterVisibility r c).Nonempty) :
    (env.clusterVisibility r (order.foldl (greedyCliqueStep env r) c)).Nonempty := by
  induction order generalizing c with
  | nil => simpa using hc
  | cons u us ih =>
    simp only [List.foldl_cons]
    exact ih (greedyCliqueStep_nonempty_vis env r hc u)

private lemma subset_foldl_greedyCliqueStep (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) (c : Finset env.PVNode) :
    c ⊆ order.foldl (greedyCliqueStep env r) c := by
  induction order generalizing c with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons]
    exact (subset_greedyCliqueStep env r c u).trans (ih _)

/-- Every cluster produced by `greedyClique` is a subset of the candidate list. -/
theorem greedyClique_subset (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) :
    greedyClique env r order ⊆ order.toFinset := by
  simpa [greedyClique] using foldl_greedyCliqueStep_subset env r order ∅

/-- Every cluster produced by `greedyClique` is a clique in the PV graph. -/
theorem greedyClique_isClique (env : StochasticEnvironment) (r : ℝ)
    (order : List env.PVNode) :
    (env.pvGraph r).IsClique (greedyClique env r order : Set env.PVNode) := by
  apply foldl_greedyCliqueStep_isClique
  simp

/-- When the first candidate node `u₀` has non-empty visibility $\mathcal{V}_r(u_0) \neq
\emptyset$, `greedyClique` includes `u₀` and produces a cluster with non-empty visibility
$\mathcal{V}_r(c) \neq \emptyset$. -/
theorem greedyClique_head_mem_and_nonempty_vis (env : StochasticEnvironment) (r : ℝ)
    (u₀ : env.PVNode) (us : List env.PVNode)
    (hu₀ : (env.nodeVisibility r u₀).Nonempty) :
    u₀ ∈ greedyClique env r (u₀ :: us) ∧
      (env.clusterVisibility r (greedyClique env r (u₀ :: us))).Nonempty := by
  classical
  have hstep : greedyCliqueStep env r ∅ u₀ = {u₀} := by
    unfold greedyCliqueStep
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨fun _ h' ↦ absurd h' (Finset.notMem_empty _),
      by simpa [clusterVisibility_def] using hu₀⟩)
  have hvis0 : (env.clusterVisibility r ({u₀} : Finset env.PVNode)).Nonempty := by
    simpa [clusterVisibility_def] using hu₀
  unfold greedyClique
  simp only [List.foldl_cons, hstep]
  refine ⟨subset_foldl_greedyCliqueStep env r us {u₀} (Finset.mem_singleton_self u₀), ?_⟩
  exact foldl_greedyCliqueStep_nonempty_vis env r us hvis0

/-- Degree of node `u` within the remaining node subset `rem`. -/
def residualDegree (env : StochasticEnvironment) (r : ℝ)
    (rem : Finset env.PVNode) (u : env.PVNode) : ℕ :=
  by
    classical
    exact (rem.filter (fun v ↦ (env.pvGraph r).Adj u v)).card

/-- Ascending degree order on `rem` used by Maximal Clique Clustering (Section IV.A),
tie-broken deterministically via `Fintype.equivFin`. -/
def ascDegreeList (env : StochasticEnvironment) (r : ℝ)
    (rem : Finset env.PVNode) : List env.PVNode :=
  by
    classical
    let idx := Fintype.equivFin env.PVNode
    exact rem.toList.mergeSort (fun u v ↦
      decide (residualDegree env r rem u < residualDegree env r rem v ∨
        (residualDegree env r rem u = residualDegree env r rem v ∧ idx u ≤ idx v)))

/-- Descending degree order on `rem` used by Maximum Clique Packing (Algorithm 2),
tie-broken deterministically via `Fintype.equivFin`. -/
def descDegreeList (env : StochasticEnvironment) (r : ℝ)
    (rem : Finset env.PVNode) : List env.PVNode :=
  by
    classical
    let idx := Fintype.equivFin env.PVNode
    exact rem.toList.mergeSort (fun u v ↦
      decide (residualDegree env r rem v < residualDegree env r rem u ∨
        (residualDegree env r rem u = residualDegree env r rem v ∧ idx u ≤ idx v)))

private lemma ascDegreeList_toFinset (env : StochasticEnvironment) (r : ℝ)
    (rem : Finset env.PVNode) :
    (ascDegreeList env r rem).toFinset = rem := by
  classical
  ext u
  simp only [List.mem_toFinset, ascDegreeList]
  rw [(List.mergeSort_perm _ _).mem_iff]
  exact Finset.mem_toList

private lemma descDegreeList_toFinset (env : StochasticEnvironment) (r : ℝ)
    (rem : Finset env.PVNode) :
    (descDegreeList env r rem).toFinset = rem := by
  classical
  ext u
  simp only [List.mem_toFinset, descDegreeList]
  rw [(List.mergeSort_perm _ _).mem_iff]
  exact Finset.mem_toList

private lemma ascDegreeList_ne_nil {env : StochasticEnvironment} (r : ℝ)
    {rem : Finset env.PVNode} (hne : rem.Nonempty) :
    ascDegreeList env r rem ≠ [] := by
  intro hnil
  have hset := ascDegreeList_toFinset env r rem
  rw [hnil, List.toFinset_nil] at hset
  rcases hne with ⟨u, hu⟩
  rw [← hset] at hu
  exact Finset.notMem_empty u hu

private lemma descDegreeList_ne_nil {env : StochasticEnvironment} (r : ℝ)
    {rem : Finset env.PVNode} (hne : rem.Nonempty) :
    descDegreeList env r rem ≠ [] := by
  intro hnil
  have hset := descDegreeList_toFinset env r rem
  rw [hnil, List.toFinset_nil] at hset
  rcases hne with ⟨u, hu⟩
  rw [← hset] at hu
  exact Finset.notMem_empty u hu

/-- Recursive Maximal Clique Clustering (MCC) routine on a residual node set `rem`. -/
def mccClusteringAux (env : StochasticEnvironment) (r : ℝ)
    (hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty)
    (rem : Finset env.PVNode) : List (Finset env.PVNode) :=
  if hrem : rem.Nonempty then
    let c := greedyClique env r (ascDegreeList env r rem)
    have hc_ne : c.Nonempty := by
      have hne := ascDegreeList_ne_nil r hrem
      rcases List.exists_cons_of_ne_nil hne with ⟨u₀, us, heq⟩
      have hhead : u₀ ∈ greedyClique env r (u₀ :: us) :=
        (greedyClique_head_mem_and_nonempty_vis env r u₀ us (hvis u₀)).1
      exact ⟨u₀, by dsimp [c]; rw [heq]; exact hhead⟩
    have hc_sub : c ⊆ rem := by
      simpa [c, ascDegreeList_toFinset] using greedyClique_subset env r (ascDegreeList env r rem)
    have hlt : (rem \ c).card < rem.card := by
      rcases hc_ne with ⟨u₀, hu₀⟩
      exact Finset.card_lt_card (Finset.sdiff_ssubset hc_sub ⟨u₀, hu₀⟩)
    c :: mccClusteringAux env r hvis (rem \ c)
  else
    []
termination_by rem.card

/-- Maximal Clique Clustering (MCC, Section IV.A, `main.tex:622-698`): partitions all nodes of
the PV graph into a finite list of cliques with non-empty cluster visibility areas. -/
def mccClustering (env : StochasticEnvironment) (r : ℝ)
    (hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty) :
    List (Finset env.PVNode) :=
  mccClusteringAux env r hvis Finset.univ

private lemma mccClusteringAux_props (env : StochasticEnvironment) (r : ℝ)
    (hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty)
    (rem : Finset env.PVNode) :
    (∀ c ∈ mccClusteringAux env r hvis rem,
        (env.pvGraph r).IsClique (c : Set env.PVNode) ∧
        (env.clusterVisibility r c).Nonempty) ∧
      (∀ u ∈ rem, ∃ c ∈ mccClusteringAux env r hvis rem, u ∈ c) := by
  unfold mccClusteringAux
  split_ifs with hrem
  · set c := greedyClique env r (ascDegreeList env r rem)
    have hne := ascDegreeList_ne_nil r hrem
    rcases List.exists_cons_of_ne_nil hne with ⟨u₀, us, heq⟩
    have hhead := greedyClique_head_mem_and_nonempty_vis env r u₀ us (hvis u₀)
    have hc_ne : c.Nonempty := ⟨u₀, by dsimp [c]; rw [heq]; exact hhead.1⟩
    have hc_vis : (env.clusterVisibility r c).Nonempty := by
      dsimp [c]; rw [heq]; exact hhead.2
    have hc_sub : c ⊆ rem := by
      simpa [c, ascDegreeList_toFinset] using greedyClique_subset env r (ascDegreeList env r rem)
    have hlt : (rem \ c).card < rem.card := by
      rcases hc_ne with ⟨w, hw⟩
      exact Finset.card_lt_card (Finset.sdiff_ssubset hc_sub ⟨w, hw⟩)
    rcases mccClusteringAux_props env r hvis (rem \ c) with ⟨ih_clq, ih_cov⟩
    refine ⟨?_, ?_⟩
    · intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hrest
      · exact ⟨greedyClique_isClique env r _, hc_vis⟩
      · exact ih_clq c' hrest
    · intro u hu
      by_cases huc : u ∈ c
      · exact ⟨c, List.mem_cons_self .., huc⟩
      · rcases ih_cov u (Finset.mem_sdiff.mpr ⟨hu, huc⟩) with ⟨c', hc', huc'⟩
        exact ⟨c', List.mem_cons_of_mem _ hc', huc'⟩
  · refine ⟨by simp, ?_⟩
    intro u hu
    exfalso
    exact hrem ⟨u, hu⟩
termination_by rem.card

/-- Soundness and seamless-coverage theorem for Maximal Clique Clustering (Section IV.A):
when $R \le \sqrt{3}\,r$ and `env.HasInteriorVisibility r` holds (e.g. via Lemma 3 or Lemma 4),
`mccClustering` produces a finite family of cliques with non-empty cluster visibility areas,
and deploying one AP in each cluster guarantees seamless LoS coverage across all realizations. -/
theorem mcc_guarantees_seamless_coverage (env : StochasticEnvironment) (r : ℝ)
    (hRr : env.R ≤ Real.sqrt 3 * r)
    (hint : env.HasInteriorVisibility r) :
    let clusters := mccClustering env r (fun u ↦ by
      rw [nodeVisibility_def, triangle_def]
      exact nonempty_triangleVisibility_of_le_sqrt_three_mul hRr (env.ht u.1) u.2)
    (∀ c ∈ clusters,
      (env.pvGraph r).IsClique (c : Set env.PVNode) ∧
      (env.clusterVisibility r c).Nonempty) ∧
    (∀ (ap : Fin clusters.length → Point2D),
      (∀ j : Fin clusters.length, ap j ∈ env.clusterVisibility r (clusters[j])) →
      ∀ (t : Fin env.T) (Q : Point2D), Q ∈ env.layout t →
        ∃ j : Fin clusters.length, Q ∈ pointVisibility (env.layout t) r (ap j)) := by
  dsimp only
  have hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty := fun u ↦ by
    rw [nodeVisibility_def, triangle_def]
    exact nonempty_triangleVisibility_of_le_sqrt_three_mul hRr (env.ht u.1) u.2
  set clusters := mccClustering env r hvis
  have hprops := mccClusteringAux_props env r hvis Finset.univ
  refine ⟨hprops.1, fun ap hap t Q hQ ↦ ?_⟩
  refine env.clique_partitioning_seamless_coverage r hint
    (fun j : Fin clusters.length ↦ clusters[j])
    (fun j ↦ (hprops.1 clusters[j] (List.getElem_mem j.2)).1)
    (fun u ↦ ?_) ap hap t Q hQ
  rcases hprops.2 u (Finset.mem_univ u) with ⟨c, hc_mem, huc⟩
  rcases List.mem_iff_getElem.mp hc_mem with ⟨k, hk, rfl⟩
  exact ⟨⟨k, hk⟩, huc⟩

/-- Gap-pruning step of Maximum Clique Packing (Algorithm 2, lines 9–10, `main.tex:814-819`):
removes all remaining nodes of any realization $t$ whose residual node count is at most
$\alpha_{\text{GAP}} M^{(t)}$. -/
def pruneTolerableRealizations (env : StochasticEnvironment) (α_gap : ℝ)
    (rem : Finset env.PVNode) : Finset env.PVNode :=
  by
    classical
    exact rem.filter (fun u ↦
      α_gap * (env.numTriangles u.1 : ℝ) <
        ((rem.filter (fun v ↦ v.1 = u.1)).card : ℝ))

lemma pruneTolerableRealizations_subset (env : StochasticEnvironment) (α_gap : ℝ)
    (rem : Finset env.PVNode) :
    pruneTolerableRealizations env α_gap rem ⊆ rem := by
  classical
  exact Finset.filter_subset _ _

/-- Recursive Maximum Clique Packing (MCP, Algorithm 2, `main.tex:741-864`) on residual node
set `rem`. -/
def mcpPackingAux (env : StochasticEnvironment) (r α_gap : ℝ)
    (hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty)
    (rem : Finset env.PVNode) : List (Finset env.PVNode) :=
  if hrem : rem.Nonempty then
    let c := greedyClique env r (descDegreeList env r rem)
    have hc_ne : c.Nonempty := by
      have hne := descDegreeList_ne_nil r hrem
      rcases List.exists_cons_of_ne_nil hne with ⟨u₀, us, heq⟩
      have hhead : u₀ ∈ greedyClique env r (u₀ :: us) :=
        (greedyClique_head_mem_and_nonempty_vis env r u₀ us (hvis u₀)).1
      exact ⟨u₀, by dsimp [c]; rw [heq]; exact hhead⟩
    have hc_sub : c ⊆ rem := by
      simpa [c, descDegreeList_toFinset] using
        greedyClique_subset env r (descDegreeList env r rem)
    let rem' := pruneTolerableRealizations env α_gap (rem \ c)
    have hlt : rem'.card < rem.card := by
      have hle : rem'.card ≤ (rem \ c).card :=
        Finset.card_le_card (pruneTolerableRealizations_subset env α_gap (rem \ c))
      rcases hc_ne with ⟨u₀, hu₀⟩
      have hlt1 : (rem \ c).card < rem.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hc_sub ⟨u₀, hu₀⟩)
      omega
    c :: mcpPackingAux env r α_gap hvis rem'
  else
    []
termination_by rem.card

/-- Maximum Clique Packing (MCP, Section IV.B, Algorithm 2): iteratively extracts high-degree
visibility cliques in descending degree order and prunes realizations once their uncovered
triangle count drops to at most $\alpha_{\text{GAP}} M^{(t)}$. -/
def mcpPacking (env : StochasticEnvironment) (r α_gap : ℝ)
    (hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty) :
    List (Finset env.PVNode) :=
  mcpPackingAux env r α_gap hvis Finset.univ

private lemma mcpPackingAux_props (env : StochasticEnvironment) (r α_gap : ℝ)
    (hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty)
    (rem : Finset env.PVNode) :
    (∀ c ∈ mcpPackingAux env r α_gap hvis rem,
        (env.pvGraph r).IsClique (c : Set env.PVNode) ∧
        (env.clusterVisibility r c).Nonempty) ∧
      (∀ t : Fin env.T,
        ((rem.filter (fun u ↦ u.1 = t ∧
          ∀ c ∈ mcpPackingAux env r α_gap hvis rem, u ∉ c)).card : ℝ) ≤
            max 0 (α_gap * (env.numTriangles t : ℝ))) := by
  unfold mcpPackingAux
  split_ifs with hrem
  · set c := greedyClique env r (descDegreeList env r rem)
    have hne := descDegreeList_ne_nil r hrem
    rcases List.exists_cons_of_ne_nil hne with ⟨u₀, us, heq⟩
    have hhead := greedyClique_head_mem_and_nonempty_vis env r u₀ us (hvis u₀)
    have hc_ne : c.Nonempty := ⟨u₀, by dsimp [c]; rw [heq]; exact hhead.1⟩
    have hc_vis : (env.clusterVisibility r c).Nonempty := by
      dsimp [c]; rw [heq]; exact hhead.2
    have hc_sub : c ⊆ rem := by
      simpa [c, descDegreeList_toFinset] using
        greedyClique_subset env r (descDegreeList env r rem)
    let rem₁ := rem \ c
    let rem' := pruneTolerableRealizations env α_gap rem₁
    have hlt : rem'.card < rem.card := by
      have hle : rem'.card ≤ rem₁.card :=
        Finset.card_le_card (pruneTolerableRealizations_subset env α_gap rem₁)
      rcases hc_ne with ⟨w, hw⟩
      have hlt1 : rem₁.card < rem.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hc_sub ⟨w, hw⟩)
      omega
    rcases mcpPackingAux_props env r α_gap hvis rem' with ⟨ih_clq, ih_gap⟩
    refine ⟨?_, ?_⟩
    · intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hrest
      · exact ⟨greedyClique_isClique env r _, hc_vis⟩
      · exact ih_clq c' hrest
    · intro t
      by_cases hpruned :
          α_gap * (env.numTriangles t : ℝ) < ((rem₁.filter (fun v ↦ v.1 = t)).card : ℝ)
      · have hsub_filt :
            rem.filter (fun u ↦ u.1 = t ∧
              ∀ c' ∈ c :: mcpPackingAux env r α_gap hvis rem', u ∉ c') ⊆
              rem'.filter (fun u ↦ u.1 = t ∧
                ∀ c' ∈ mcpPackingAux env r α_gap hvis rem', u ∉ c') := by
          intro u hu
          simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp] at hu ⊢
          rcases hu with ⟨hu_rem, rfl, hnot_c, hnot_rest⟩
          refine ⟨?_, rfl, hnot_rest⟩
          dsimp [rem', pruneTolerableRealizations]
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_sdiff.mpr ⟨hu_rem, hnot_c⟩, hpruned⟩
        have hcard_le :
            ((rem.filter (fun u ↦ u.1 = t ∧
              ∀ c' ∈ c :: mcpPackingAux env r α_gap hvis rem', u ∉ c')).card : ℝ) ≤
              ((rem'.filter (fun u ↦ u.1 = t ∧
                ∀ c' ∈ mcpPackingAux env r α_gap hvis rem', u ∉ c')).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_filt)
        exact hcard_le.trans (ih_gap t)
      · push Not at hpruned
        have hsub_rem₁ :
            rem.filter (fun u ↦ u.1 = t ∧
              ∀ c' ∈ c :: mcpPackingAux env r α_gap hvis rem', u ∉ c') ⊆
              rem₁.filter (fun v ↦ v.1 = t) := by
          intro u hu
          simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp] at hu ⊢
          exact ⟨Finset.mem_sdiff.mpr ⟨hu.1, hu.2.2.1⟩, hu.2.1⟩
        have hcard_le :
            ((rem.filter (fun u ↦ u.1 = t ∧
              ∀ c' ∈ c :: mcpPackingAux env r α_gap hvis rem', u ∉ c')).card : ℝ) ≤
              ((rem₁.filter (fun v ↦ v.1 = t)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_rem₁)
        exact (hcard_le.trans hpruned).trans (le_max_right _ _)
  · refine ⟨by simp, fun t ↦ ?_⟩
    have hempty : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
    simp [hempty]
termination_by rem.card

/-- Tolerable coverage-gap guarantee for Maximum Clique Packing (Section IV.B, Algorithm 2,
`main.tex:855, 863`): for any tolerable gap proportion $0 \le \alpha_{\text{GAP}}$, `mcpPacking`
produces cliques with non-empty visibility areas such that in every realization $t$, at most
$\alpha_{\text{GAP}} M^{(t)}$ sub-triangles remain uncovered (so at least
$(1 - \alpha_{\text{GAP}}) M^{(t)}$ sub-triangles enjoy clear LoS coverage from deployed APs). -/
theorem mcpPacking_tolerable_gap (env : StochasticEnvironment) (r α_gap : ℝ)
    (hRr : env.R ≤ Real.sqrt 3 * r) (hα : 0 ≤ α_gap) :
    let clusters := mcpPacking env r α_gap (fun u ↦ by
      rw [nodeVisibility_def, triangle_def]
      exact nonempty_triangleVisibility_of_le_sqrt_three_mul hRr (env.ht u.1) u.2)
    (∀ c ∈ clusters,
      (env.pvGraph r).IsClique (c : Set env.PVNode) ∧
      (env.clusterVisibility r c).Nonempty) ∧
    (∀ t : Fin env.T,
      ((Finset.univ.filter (fun i : Fin (env.numTriangles t) ↦
        ∀ c ∈ clusters, (⟨t, i⟩ : env.PVNode) ∉ c)).card : ℝ) ≤
          α_gap * (env.numTriangles t : ℝ)) := by
  dsimp only
  have hvis : ∀ u : env.PVNode, (env.nodeVisibility r u).Nonempty := fun u ↦ by
    rw [nodeVisibility_def, triangle_def]
    exact nonempty_triangleVisibility_of_le_sqrt_three_mul hRr (env.ht u.1) u.2
  set clusters := mcpPacking env r α_gap hvis
  have hprops := mcpPackingAux_props env r α_gap hvis Finset.univ
  refine ⟨hprops.1, fun t ↦ ?_⟩
  have hmap :
      (Finset.univ.filter (fun i : Fin (env.numTriangles t) ↦
        ∀ c ∈ clusters, (⟨t, i⟩ : env.PVNode) ∉ c)).card =
      (Finset.univ.filter (fun u : env.PVNode ↦
        u.1 = t ∧ ∀ c ∈ clusters, u ∉ c)).card := by
    refine Finset.card_bij (fun i _ ↦ (⟨t, i⟩ : env.PVNode)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases u with ⟨t', i⟩
      rcases hu with ⟨rfl, hnot⟩
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnot
  rw [hmap]
  have hmax : max 0 (α_gap * (env.numTriangles t : ℝ)) =
      α_gap * (env.numTriangles t : ℝ) :=
    max_eq_right (by positivity)
  exact (hprops.2 t).trans_eq hmax

end StochasticEnvironment

end

end Papers.arxiv_2507_21676
