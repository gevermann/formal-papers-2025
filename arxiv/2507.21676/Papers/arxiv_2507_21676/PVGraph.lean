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

public import Papers.arxiv_2507_21676.ObstacleVisibility
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators

/-!
# Partition-Based Visibility (PV) Graph and AP Coverage Theorems

This module formalizes Definition 4 (the Partition-based Visibility graph), Algorithm 1 (PV
graph construction), Theorem 1 (clique partitioning for seamless Line-of-Sight coverage), and
Theorem 2 (the independence-number lower bound on required access points) of Sections III.B and
IV.A of Abedi et al., *Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic
Environments with Random Obstacles* (`arXiv:2507.21676`).

## Main declarations

* `StochasticEnvironment`: a stochastic planar environment modeled by $T$ layout realizations
  $\mathcal{L}^{(t)}$ together with hyper-triangulations $\mathcal{HT}(R, \mathcal{L}^{(t)})$.
* `PVNode`: the node type $\Sigma t : \mathrm{Fin}\,T,\; \mathrm{Fin}\,M^{(t)}$ indexing all
  sub-triangles $p_i^{(t)}$ across all realizations.
* `pvGraph`, `createPVGraph`: Definition 4 and Algorithm 1, defining the simple unweighted PV
  graph on `PVNode`
  where distinct triangles $p_i^{(t)}$ and $p_j^{(t')}$ are adjacent iff
  $\mathcal{V}_r(p_i^{(t)}) \cap \mathcal{V}_r(p_j^{(t')}) \neq \emptyset$.
* `clique_partitioning_vertex_coverage`, `clique_partitioning_seamless_coverage`: Theorem 1,
  proving that any cover of the PV graph by $g$ cliques
  $c_1, \dots, c_g$ with non-empty cluster visibility $\mathcal{V}_r(c_j) \neq \emptyset$ yields
  seamless LoS coverage across realizations when one AP is deployed in each $\mathcal{V}_r(c_j)$.
* `indepNum_le_clique_cover`, `indepNum_le_single_triangle_ap_cover`: Theorem 2, proving that
  the independence number $\alpha(\mathcal{G})$
  of the PV graph lower-bounds the size of any clique cover and any AP deployment covering
  the environment.

## Source correspondence

* `pvGraph`: Definition 4 (`\label{definition:PV-graph}`, `main.tex:477-479`).
* `createPVGraph`, `card_pvNode_eq_sum`: Algorithm 1 (`\label{tabel:PV-graph creation}`,
  `main.tex:486-583`, and node count formula `main.tex:482`).
* `clique_partitioning_vertex_coverage`, `clique_partitioning_seamless_coverage`: Theorem 1
  (`\label{Theorem:clique_partitioning}`, `main.tex:611-618`).
* `indepNum_le_clique_cover`, `indepNum_le_single_triangle_ap_cover`: Theorem 2
  (`\label{Theorem:independent set}`, `main.tex:719-726`).
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

/-- A stochastic environment represented by `T` layout realizations $\mathcal{L}^{(t)}$
partitioned by hyper-triangulations $\mathcal{HT}(R, \mathcal{L}^{(t)})$ with side-length bound
`R` (Section III.B, `main.tex:475-476`). -/
structure StochasticEnvironment where
  /-- Number of stochastic realizations $T$. -/
  T : ℕ
  /-- Hyper-triangulation side-length bound $R$. -/
  R : ℝ
  /-- The $t$-th layout realization $\mathcal{L}^{(t)}$. -/
  layout : Fin T → Set Point2D
  /-- Hyper-triangulation $\mathcal{HT}(R, \mathcal{L}^{(t)})$ of each realization. -/
  ht : (t : Fin T) → HyperTriangulation (layout t) R

namespace StochasticEnvironment

/-- Number of sub-triangles $M^{(t)}$ in realization $t$. -/
abbrev numTriangles (env : StochasticEnvironment) (t : Fin env.T) : ℕ :=
  (env.ht t).M

/-- Node index $p_i^{(t)}$ of the PV graph: pairs `(t, i)` with `t : Fin T` and
`i : Fin (env.numTriangles t)` (Definition 4). -/
abbrev PVNode (env : StochasticEnvironment) : Type :=
  Σ t : Fin env.T, Fin (env.numTriangles t)

/-- Total number of nodes $\sum_{t=1}^T M^{(t)}$ in the PV graph (`main.tex:482`). -/
theorem card_pvNode_eq_sum (env : StochasticEnvironment) :
    Fintype.card env.PVNode = ∑ t : Fin env.T, env.numTriangles t := by
  simp [PVNode, Fintype.card_sigma]

/-- The triangle $p_i^{(t)}$ corresponding to PV-graph node `u = ⟨t, i⟩`. -/
def triangle (env : StochasticEnvironment) (u : env.PVNode) : Triangle2D :=
  (env.ht u.1).tri u.2

lemma triangle_def (env : StochasticEnvironment) (u : env.PVNode) :
    env.triangle u = (env.ht u.1).tri u.2 := by
  unfold triangle
  rfl

/-- The visibility area $\mathcal{V}_r(p_i^{(t)})$ of PV-graph node `u = ⟨t, i⟩` inside its
realization layout $\mathcal{L}^{(t)}$. -/
def nodeVisibility (env : StochasticEnvironment) (r : ℝ) (u : env.PVNode) : Set Point2D :=
  triangleVisibility (env.layout u.1) r (env.triangle u)

lemma nodeVisibility_def (env : StochasticEnvironment) (r : ℝ) (u : env.PVNode) :
    env.nodeVisibility r u = triangleVisibility (env.layout u.1) r (env.triangle u) := by
  unfold nodeVisibility
  rfl

/-- The visibility area $\mathcal{V}_r(c) = \bigcap_{u \in c} \mathcal{V}_r(u)$ of a cluster
(finite set of PV-graph nodes) `c` across realizations (`main.tex:386, 612`). -/
def clusterVisibility (env : StochasticEnvironment) (r : ℝ)
    (c : Finset env.PVNode) : Set Point2D :=
  ⋂ u ∈ c, env.nodeVisibility r u

lemma clusterVisibility_def (env : StochasticEnvironment) (r : ℝ)
    (c : Finset env.PVNode) :
    env.clusterVisibility r c = ⋂ u ∈ c, env.nodeVisibility r u := by
  unfold clusterVisibility
  rfl

@[simp]
lemma mem_clusterVisibility_iff {env : StochasticEnvironment} {r : ℝ}
    {c : Finset env.PVNode} {X : Point2D} :
    X ∈ env.clusterVisibility r c ↔ ∀ u ∈ c, X ∈ env.nodeVisibility r u := by
  rw [clusterVisibility_def]
  simp

/-- Definition 4: the Partition-based Visibility (PV) graph of
a stochastic environment at communication range $r$ is the simple unweighted graph on `env.PVNode`
in which two distinct nodes $p_i^{(t)}$ and $p_j^{(t')}$ are adjacent iff
$\mathcal{V}_r(p_i^{(t)}) \cap \mathcal{V}_r(p_j^{(t')}) \neq \emptyset$. -/
def pvGraph (env : StochasticEnvironment) (r : ℝ) : SimpleGraph env.PVNode where
  Adj u v := u ≠ v ∧ (env.nodeVisibility r u ∩ env.nodeVisibility r v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma pvGraph_adj_iff (env : StochasticEnvironment) (r : ℝ) (u v : env.PVNode) :
    (env.pvGraph r).Adj u v ↔
      u ≠ v ∧ (env.nodeVisibility r u ∩ env.nodeVisibility r v).Nonempty :=
  Iff.rfl

/-- Algorithm 1: constructs the PV graph of a stochastic
environment at communication range `r`. -/
def createPVGraph (env : StochasticEnvironment) (r : ℝ) : SimpleGraph env.PVNode :=
  env.pvGraph r

lemma createPVGraph_eq (env : StochasticEnvironment) (r : ℝ) :
    env.createPVGraph r = env.pvGraph r := by
  unfold createPVGraph
  rfl

/-- Any cluster `c` with non-empty visibility area $\mathcal{V}_r(c) \neq \emptyset$ forms a
clique in the PV graph. -/
theorem isClique_of_nonempty_clusterVisibility (env : StochasticEnvironment) (r : ℝ)
    {c : Finset env.PVNode} (hne : (env.clusterVisibility r c).Nonempty) :
    (env.pvGraph r).IsClique (c : Set env.PVNode) := by
  intro u hu v hv huv
  rcases hne with ⟨X, hX⟩
  rw [mem_clusterVisibility_iff] at hX
  exact ⟨huv, ⟨X, hX u hu, hX v hv⟩⟩

/-- Interior-triangle visibility property for a stochastic environment at range `r`: for every
realization `t` and sub-triangle $p_i^{(t)}$, visibility from $X$ to the vertices of
$p_i^{(t)}$ implies visibility from $X$ to every point $Q \in p_i^{(t)}$ (guaranteed by Lemmas 3
and 4). -/
def HasInteriorVisibility (env : StochasticEnvironment) (r : ℝ) : Prop :=
  ∀ (t : Fin env.T) (i : Fin (env.numTriangles t)) {X Q : Point2D},
    X ∈ triangleVisibility (env.layout t) r ((env.ht t).tri i) →
    Q ∈ ((env.ht t).tri i).toSet →
    X ∈ pointVisibility (env.layout t) r Q

/-- Obstacle-free environments satisfy `HasInteriorVisibility` for every $R$ by Lemma 3
(`visibility_to_inside_triangle_no_obstacle`). -/
theorem hasInteriorVisibility_of_obstacleFree (env : StochasticEnvironment) (r : ℝ)
    (hfree : ∀ t : Fin env.T, ObstacleFreeDomain (env.layout t)) :
    env.HasInteriorVisibility r := by
  intro t i X Q hX hQ
  exact visibility_to_inside_triangle_no_obstacle (hfree t) (env.ht t) i hX hQ

/-- Large-obstacle environments with $\psi^{5/2} r \le \delta_{\min}$ satisfy
`HasInteriorVisibility` for every $R$ by repaired Lemma 3
(`visibility_to_inside_triangle_large_obstacle`). -/
theorem hasInteriorVisibility_of_largeObstacle (env : StochasticEnvironment) {r δ_min : ℝ}
    (hr : 0 < r) (hδ : goldenConjugate ^ (5 / 2 : ℝ) * r ≤ δ_min)
    (dom : ∀ t : Fin env.T, ObstacleInradiusDomain (env.layout t) δ_min) :
    env.HasInteriorVisibility r := by
  intro t i X Q hX hQ
  exact visibility_to_inside_triangle_large_obstacle hr hδ (dom t) (env.ht t) i hX hQ

/-- Small-obstacle environments with $0 < \delta_{\min} \le \frac{\sqrt{3}}{6} r$ and
$R \le 2 x^*$ satisfy `HasInteriorVisibility` by Lemma 4
(`visibility_to_inside_triangle_with_obstacle`). -/
theorem hasInteriorVisibility_of_smallObstacle (env : StochasticEnvironment)
    {r δ_min x_star : ℝ}
    (hr : 0 < r) (hδ_pos : 0 < δ_min) (hδ_le : δ_min ≤ Real.sqrt 3 / 6 * r)
    (hx_star_root : x_star ^ 3 - r * x_star ^ 2 + δ_min ^ 2 * x_star + δ_min ^ 2 * r = 0)
    (hx_star_min : ∀ x : ℝ, 0 < x →
      x ^ 3 - r * x ^ 2 + δ_min ^ 2 * x + δ_min ^ 2 * r = 0 → x_star ≤ x)
    (hR : env.R ≤ 2 * x_star)
    (dom : ∀ t : Fin env.T, ObstacleInradiusDomain (env.layout t) δ_min) :
    env.HasInteriorVisibility r := by
  intro t i X Q hX hQ
  exact visibility_to_inside_triangle_with_obstacle hr hδ_pos hδ_le hx_star_root hx_star_min
    hR (dom t) (env.ht t) i hX hQ

/-- Vertex-level LoS coverage from a clique cover (`\label{Theorem:clique_partitioning}`,
Theorem 1, vertex step): if $c_1, \dots, c_g$ cover all nodes of the PV graph and each cluster
contains an AP `ap j ∈ \mathcal{V}_r(c_j)`, then every vertex of every sub-triangle across all
realizations has a clear LoS link within range $r$ to at least one AP. -/
theorem clique_partitioning_vertex_coverage (env : StochasticEnvironment) (r : ℝ)
    {g : ℕ} (c : Fin g → Finset env.PVNode)
    (hcover : ∀ u : env.PVNode, ∃ j : Fin g, u ∈ c j)
    (ap : Fin g → Point2D)
    (hap : ∀ j : Fin g, ap j ∈ env.clusterVisibility r (c j)) :
    ∀ (t : Fin env.T) (i : Fin (env.numTriangles t))
      (P : Point2D), P ∈ ((env.ht t).tri i).vertices →
      ∃ j : Fin g, P ∈ pointVisibility (env.layout t) r (ap j) := by
  intro t i P hP
  rcases hcover ⟨t, i⟩ with ⟨j, hj⟩
  have hap_node : ap j ∈ env.nodeVisibility r ⟨t, i⟩ :=
    (mem_clusterVisibility_iff.mp (hap j)) ⟨t, i⟩ hj
  rw [nodeVisibility_def, triangleVisibility_def, mem_polygonVisibility_iff] at hap_node
  exact ⟨j, mem_pointVisibility_comm.mp (hap_node P hP)⟩

/-- Theorem 1: let $c_1, \dots, c_g$ be a partitioning
(or cover) of the nodes of the PV graph into $g$ cliques such that $\mathcal{V}_r(c_j) \neq
\emptyset$ for all $j$. Deploying $g$ APs with `ap j ∈ \mathcal{V}_r(c_j)` guarantees seamless
LoS coverage of every point $Q \in \mathcal{L}^{(t)}$ across all realizations $t = 1, \dots, T$. -/
theorem clique_partitioning_seamless_coverage (env : StochasticEnvironment) (r : ℝ)
    (hint : env.HasInteriorVisibility r)
    {g : ℕ} (c : Fin g → Finset env.PVNode)
    (_hclique : ∀ j : Fin g, (env.pvGraph r).IsClique (c j : Set env.PVNode))
    (hcover : ∀ u : env.PVNode, ∃ j : Fin g, u ∈ c j)
    (ap : Fin g → Point2D)
    (hap : ∀ j : Fin g, ap j ∈ env.clusterVisibility r (c j)) :
    ∀ (t : Fin env.T) (Q : Point2D), Q ∈ env.layout t →
      ∃ j : Fin g, Q ∈ pointVisibility (env.layout t) r (ap j) := by
  intro t Q hQ
  rcases Set.mem_iUnion.mp ((env.ht t).cover_layout hQ) with ⟨i, hi⟩
  rcases hcover ⟨t, i⟩ with ⟨j, hj⟩
  have hap_node : ap j ∈ env.nodeVisibility r ⟨t, i⟩ :=
    (mem_clusterVisibility_iff.mp (hap j)) ⟨t, i⟩ hj
  rw [nodeVisibility_def] at hap_node
  have hvis : ap j ∈ pointVisibility (env.layout t) r Q := hint t i hap_node hi
  exact ⟨j, mem_pointVisibility_comm.mp hvis⟩

/-- Theorem 2 (`\label{Theorem:independent set}`, clique-cover lower bound): the independence
number $\alpha(\mathcal{G})$ of the PV graph is a lower bound on the number $g$ of cliques
partitioning or covering the PV graph (and hence on the number of APs produced by any clique
clustering). -/
theorem indepNum_le_clique_cover (env : StochasticEnvironment) (r : ℝ)
    {g : ℕ} (c : Fin g → Finset env.PVNode)
    (hclique : ∀ j : Fin g, (env.pvGraph r).IsClique (c j : Set env.PVNode))
    (hcover : ∀ u : env.PVNode, ∃ j : Fin g, u ∈ c j) :
    (env.pvGraph r).indepNum ≤ g := by
  classical
  rcases (env.pvGraph r).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
  choose f hf using fun u : s ↦ hcover u.1
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hne' : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hne
    have hadj : (env.pvGraph r).Adj u.1 v.1 :=
      hclique (f u) (hf u) (huv ▸ hf v) hne'
    exact hs u.2 v.2 hne' hadj
  calc (env.pvGraph r).indepNum = s.card := hcard.symm
    _ = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Fin g) := Fintype.card_le_of_injective f hinj
    _ = g := Fintype.card_fin g

/-- Theorem 2 (`\label{Theorem:independent set}`, physical AP deployment lower bound): if each
sub-triangle $p_i^{(t)}$ has at least one point whose covering AP sees the entire triangle
(which holds whenever $R$ is sufficiently small relative to $r$ and the obstacle clearances),
then the independence number $\alpha(\mathcal{G})$ of the PV graph lower-bounds the total
number $g$ of deployed APs. -/
theorem indepNum_le_single_triangle_ap_cover (env : StochasticEnvironment) (r : ℝ)
    {g : ℕ} (ap : Fin g → Point2D)
    (htri_cover : ∀ u : env.PVNode, ∃ j : Fin g, ap j ∈ env.nodeVisibility r u) :
    (env.pvGraph r).indepNum ≤ g := by
  classical
  rcases (env.pvGraph r).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
  choose f hf using fun u : s ↦ htri_cover u.1
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hne' : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hne
    have hadj : (env.pvGraph r).Adj u.1 v.1 :=
      ⟨hne', ⟨ap (f u), hf u, huv ▸ hf v⟩⟩
    exact hs u.2 v.2 hne' hadj
  calc (env.pvGraph r).indepNum = s.card := hcard.symm
    _ = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Fin g) := Fintype.card_le_of_injective f hinj
    _ = g := Fintype.card_fin g

end StochasticEnvironment

end

end Papers.arxiv_2507_21676
