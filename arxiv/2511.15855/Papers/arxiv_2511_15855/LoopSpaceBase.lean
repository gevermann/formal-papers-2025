module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.CoarseGeometry
public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.GraphPaths
public import Papers.arxiv_2511_15855.HammingObstacles
public import Papers.arxiv_2511_15855.PathMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Oriented Loop Space $L(\Gamma)$: Foundations and Cactus Structure for `arXiv:2511.15855`

Foundational constructions and cactus-graph cycle structure for Section 7, Remark 2 of
V. Manuilov, *Paths in graphs: bounded geometry and property A* (`arXiv:2511.15855`), proved under
standard Lean axioms:

1. **Oriented edges, walks, and the metric space $L(\Gamma)$**:
   * `OrientedEdge`, `OrientedEdge.reverse`, `walkOrientedEdges`, `walkOrientedEdgeFinset`.
   * `OrientedLoopSpace`, `orientedLoopOfTrail`, `OrientedLoopSpace.metricSpace`.
   * `orientedLoopIndicator_isometry`, `isUniformlyDiscrete_orientedLoopSpace`,
     `orientedLoopSpace_coarselyEmbeddable_hilbert`, `orientedLoop_dist_reverse_of_isTrail`,
     `orientedLoop_dist_reverse_cycle`.
2. **Cut-flow conservation and Eulerian closed-trail reconstruction**:
   * `walkOrientedEdges_cut_flow`, `walkOrientedEdgeFinset_cut_flow_closed`,
     `walkOrientedEdgeFinset_out_eq_in`.
   * `exists_closed_trail_of_balanced_connected`: balanced, undirected-injective, $v_0$-connected
     oriented edge finsets are realized by closed trails based at $v_0$.
3. **Cactus closed-trail cycle structure**:
   * `cactus_avoid_cycle_inter_support`: cut separation $A_x \cap V(C) = \{x\}$ in cactus graphs.
   * `cactus_loop_cycle_decomp` and `cactus_loop_cycle_orientation`: every closed trail in a cactus
     graph decomposes uniquely into pairwise edge-disjoint cycles, each traversed completely in a
     single cyclic orientation.
   * `cactus_loop_symmDiff_ge_of_disagree_cycle`: disagreeing on any oriented edge of a cycle $C$
     contributes at least $|C|$ (and $2|C|$ on opposite orientations) to $|S \Delta T|$.
   * `loopTouchesCycle`, `loopTouchesCycle_of_subset`, `exists_walk_in_loop_of_touched`, and
     `exists_walk_in_cycle`: loop-cycle vertex-touching predicate and reachability helpers.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

variable {V E : Type*}

/-! ## Section 1: Oriented Edges, Walks, and $L(\Gamma)$ Metric Geometry -/

section OrientedLoopDefs

/-- An oriented edge of a graph $G$, duplicating each undirected edge $e$ into its two oriented
incidences `(e, u, v)` and `(e, v, u)` (Section 7, Remark 2). -/
abbrev OrientedEdge (G : Graph V E) : Type _ :=
  {d : E × V × V // G.IsLink d.1 d.2.1 d.2.2}

/-- Reverse the orientation of an oriented edge `(e, u, v) ↦ (e, v, u)`. -/
def OrientedEdge.reverse {G : Graph V E} (d : OrientedEdge G) : OrientedEdge G :=
  ⟨(d.1.1, d.1.2.2, d.1.2.1), d.2.symm⟩

@[simp] theorem OrientedEdge.reverse_val {G : Graph V E} (d : OrientedEdge G) :
    d.reverse.1 = (d.1.1, d.1.2.2, d.1.2.1) := by rfl

@[simp] theorem OrientedEdge.reverse_reverse {G : Graph V E} (d : OrientedEdge G) :
    d.reverse.reverse = d := by rcases d with ⟨⟨e, u, v⟩, h⟩; rfl

theorem OrientedEdge.reverse_injective {G : Graph V E} :
    Function.Injective (@OrientedEdge.reverse V E G) :=
  Function.LeftInverse.injective OrientedEdge.reverse_reverse

theorem OrientedEdge.reverse_ne_self {G : Graph V E} [G.Loopless] (d : OrientedEdge G) :
    d.reverse ≠ d := fun h ↦
  d.2.ne (congrArg (fun x : OrientedEdge G ↦ x.1.2.1) h).symm

/-- Two oriented edges with the same underlying undirected edge are either equal or reverses of
each other. -/
theorem OrientedEdge.eq_or_eq_reverse_of_fst_eq {G : Graph V E}
    {d₁ d₂ : OrientedEdge G} (h : d₁.1.1 = d₂.1.1) :
    d₁ = d₂ ∨ d₁ = d₂.reverse := by
  rcases d₁ with ⟨⟨e₁, u₁, v₁⟩, h₁⟩
  rcases d₂ with ⟨⟨e₂, u₂, v₂⟩, h₂⟩
  dsimp only at h
  subst h
  rcases h₁.eq_and_eq_or_eq_and_eq h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The list of oriented edges traversed in order along a walk `w`. -/
def walkOrientedEdges {G : Graph V E} : ∀ {u v : V}, G.Walk u v → List (OrientedEdge G)
  | _, _, .nil => []
  | u, _, @Graph.Walk.cons _ _ _ _ v' _ e h w => ⟨(e, u, v'), h⟩ :: walkOrientedEdges w

@[simp] theorem walkOrientedEdges_nil {G : Graph V E} (x : V) :
    walkOrientedEdges (Graph.Walk.nil (G := G) (x := x)) = [] := by rfl

@[simp] theorem walkOrientedEdges_cons {G : Graph V E} {u v w : V} (e : E) (h : G.IsLink e u v)
    (p : G.Walk v w) :
    walkOrientedEdges (Graph.Walk.cons e h p) = ⟨(e, u, v), h⟩ :: walkOrientedEdges p := by rfl

theorem walkOrientedEdges_append {G : Graph V E} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkOrientedEdges (p.append q) = walkOrientedEdges p ++ walkOrientedEdges q := by
  induction p with
  | nil => simp [Graph.Walk.nil_append]
  | cons e h p ih => simp [Graph.Walk.cons_append, ih]

theorem walkOrientedEdges_map_fst {G : Graph V E} {u v : V} (p : G.Walk u v) :
    (walkOrientedEdges p).map (fun d : OrientedEdge G ↦ d.1.1) = p.edges := by
  induction p with
  | nil => simp [Graph.Walk.edges_nil]
  | cons e h p ih => simp [ih]

theorem walkOrientedEdges_reverse {G : Graph V E} {u v : V} (p : G.Walk u v) :
    walkOrientedEdges p.reverse = (walkOrientedEdges p).reverse.map OrientedEdge.reverse := by
  induction p with
  | nil => simp [Graph.Walk.reverse_nil]
  | cons e h p ih =>
    rw [Graph.Walk.reverse_cons, h.symm.toWalk_eq_cons, walkOrientedEdges_append, ih]
    simp [OrientedEdge.reverse]

theorem walkOrientedEdges_length {G : Graph V E} {u v : V} (p : G.Walk u v) :
    (walkOrientedEdges p).length = p.length := by
  rw [← Graph.Walk.length_edges, ← walkOrientedEdges_map_fst p, List.length_map]

private lemma start_mem_vertexSet_of_isCycle {G : Graph V E} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : u ∈ G.vertexSet := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons _ h _ => exact h.left_mem

section Decidable

variable [DecidableEq V] [DecidableEq E]

/-- The finite set of oriented edges traversed by a walk `w` (Section 7, Remark 2). -/
def walkOrientedEdgeFinset {G : Graph V E} {u v : V} (w : G.Walk u v) : Finset (OrientedEdge G) :=
  (walkOrientedEdges w).toFinset

theorem walkOrientedEdgeFinset_def {G : Graph V E} {u v : V} (w : G.Walk u v) :
    walkOrientedEdgeFinset w = (walkOrientedEdges w).toFinset := by rfl

@[simp] theorem mem_walkOrientedEdgeFinset_iff {G : Graph V E} {u v : V}
    (w : G.Walk u v) (d : OrientedEdge G) :
    d ∈ walkOrientedEdgeFinset w ↔ d ∈ walkOrientedEdges w := List.mem_toFinset

@[simp] theorem walkOrientedEdgeFinset_nil {G : Graph V E} (x : V) :
    walkOrientedEdgeFinset (Graph.Walk.nil (G := G) (x := x)) = ∅ := by
  simp [walkOrientedEdgeFinset]

@[simp] theorem walkOrientedEdgeFinset_append {G : Graph V E} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkOrientedEdgeFinset (p.append q) = walkOrientedEdgeFinset p ∪ walkOrientedEdgeFinset q := by
  ext d; simp [walkOrientedEdges_append]

theorem walkOrientedEdgeFinset_reverse {G : Graph V E} {u v : V} (p : G.Walk u v) :
    walkOrientedEdgeFinset p.reverse = (walkOrientedEdgeFinset p).image OrientedEdge.reverse := by
  ext d; simp only [mem_walkOrientedEdgeFinset_iff, walkOrientedEdges_reverse, List.mem_map,
    List.mem_reverse, Finset.mem_image]

theorem walkOrientedEdgeFinset_image_fst {G : Graph V E} {u v : V} (p : G.Walk u v) :
    (walkOrientedEdgeFinset p).image (fun d : OrientedEdge G ↦ d.1.1) = walkEdgeFinset p := by
  ext e; simp only [Finset.mem_image, mem_walkOrientedEdgeFinset_iff, mem_walkEdgeFinset_iff,
    ← walkOrientedEdges_map_fst, List.mem_map]

theorem card_walkOrientedEdgeFinset_of_isTrail {G : Graph V E} {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) : (walkOrientedEdgeFinset p).card = (walkEdgeFinset p).card := by
  have hnodup : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp
  have hnodup_map : ((walkOrientedEdges p).map (fun d : OrientedEdge G ↦ d.1.1)).Nodup := by
    rwa [walkOrientedEdges_map_fst]
  rw [walkOrientedEdgeFinset_def, List.toFinset_card_of_nodup (List.Nodup.of_map _ hnodup_map),
    walkEdgeFinset_def, List.toFinset_card_of_nodup hnodup,
    ← walkOrientedEdges_map_fst, List.length_map]

theorem card_walkOrientedEdgeFinset_eq_length_of_isTrail {G : Graph V E} {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) : (walkOrientedEdgeFinset p).card = p.length := by
  have hnodup : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp
  rw [card_walkOrientedEdgeFinset_of_isTrail hp, walkEdgeFinset_def,
    List.toFinset_card_of_nodup hnodup, Graph.Walk.length_edges]

theorem disjoint_walkOrientedEdgeFinset_reverse_of_isTrail {G : Graph V E} [G.Loopless]
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    Disjoint (walkOrientedEdgeFinset p) (walkOrientedEdgeFinset p.reverse) := by
  rw [Finset.disjoint_left]; intro d hd hdrev
  rw [walkOrientedEdgeFinset_reverse, Finset.mem_image] at hdrev
  obtain ⟨d', hd', hd'eq⟩ := hdrev
  have hne : d ≠ d' := fun heq ↦ OrientedEdge.reverse_ne_self d (heq ▸ hd'eq)
  have hfst : d'.1.1 = d.1.1 := by simpa using congrArg (fun x : OrientedEdge G ↦ x.1.1) hd'eq
  have hcard_map : ((walkOrientedEdgeFinset p).image (fun x : OrientedEdge G ↦ x.1.1)).card =
      (walkOrientedEdgeFinset p).card := by
    rw [walkOrientedEdgeFinset_image_fst, card_walkOrientedEdgeFinset_of_isTrail hp]
  exact hne (Finset.injOn_of_card_image_eq hcard_map hd hd' hfst.symm)

/-- The space $L(\Gamma)$ of edge-simple loops at $v_0$, realized as the set of oriented edge
finsets of closed trails based at $v_0$ (Section 7, Remark 2). Duplicating each edge with its
orientation distinguishes opposite traversals of a cycle while identifying loops that traverse the
same oriented edge set. -/
abbrev OrientedLoopSpace (G : Graph V E) (v₀ : V) : Type _ :=
  {S : Finset (OrientedEdge G) // ∃ w : G.Walk v₀ v₀, w.IsTrail ∧ walkOrientedEdgeFinset w = S}

/-- Construct an element of `OrientedLoopSpace G v₀` from a closed trail based at `v₀`. -/
def orientedLoopOfTrail {G : Graph V E} {v₀ : V} (w : G.Walk v₀ v₀) (hw : w.IsTrail) :
    OrientedLoopSpace G v₀ := ⟨walkOrientedEdgeFinset w, w, hw, rfl⟩

@[simp] theorem orientedLoopOfTrail_val {G : Graph V E} {v₀ : V} (w : G.Walk v₀ v₀)
    (hw : w.IsTrail) : (orientedLoopOfTrail w hw).1 = walkOrientedEdgeFinset w := by rfl

/-- The finset of undirected edges traversed by an oriented loop `S : OrientedLoopSpace G v₀`. -/
def loopUndirectedEdges {G : Graph V E} {v₀ : V} (S : OrientedLoopSpace G v₀) : Finset E :=
  S.1.image (fun d : OrientedEdge G ↦ d.1.1)

theorem loopUndirectedEdges_def {G : Graph V E} {v₀ : V} (S : OrientedLoopSpace G v₀) :
    loopUndirectedEdges S = S.1.image (fun d : OrientedEdge G ↦ d.1.1) := by rfl

@[simp] theorem mem_loopUndirectedEdges_iff {G : Graph V E} {v₀ : V}
    (S : OrientedLoopSpace G v₀) (e : E) :
    e ∈ loopUndirectedEdges S ↔ ∃ d ∈ S.1, d.1.1 = e := by
  simp [loopUndirectedEdges]

theorem loopUndirectedEdges_eq_walkEdgeFinset {G : Graph V E} {v₀ : V}
    {S : OrientedLoopSpace G v₀} {w : G.Walk v₀ v₀} (hS : walkOrientedEdgeFinset w = S.1) :
    loopUndirectedEdges S = walkEdgeFinset w := by
  rw [loopUndirectedEdges_def, ← hS, walkOrientedEdgeFinset_image_fst]

theorem loop_fst_injOn {G : Graph V E} {v₀ : V} (S : OrientedLoopSpace G v₀) :
    Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) S.1 := by
  obtain ⟨w, hw, hS⟩ := S.2
  have hcard : (S.1.image (fun d : OrientedEdge G ↦ d.1.1)).card = S.1.card := by
    rw [← hS, walkOrientedEdgeFinset_image_fst, card_walkOrientedEdgeFinset_of_isTrail hw]
  exact Finset.injOn_of_card_image_eq hcard

/-- Symmetric-difference metric $d(S_1, S_2) = |S_1 \Delta S_2|$ on the oriented loop space
$L(\Gamma)$ (Section 7, Remark 2). Defined as an `@[instance_reducible]` definition rather than a
global instance on `Subtype`. -/
@[instance_reducible]
noncomputable def OrientedLoopSpace.metricSpace (G : Graph V E) (v₀ : V) :
    MetricSpace (OrientedLoopSpace G v₀) where
  dist S₁ S₂ := pathSymmDiffDist S₁.1 S₂.1
  dist_self S := pathSymmDiffDist_self S.1
  dist_comm S₁ S₂ := pathSymmDiffDist_comm S₁.1 S₂.1
  dist_triangle S₁ S₂ S₃ := pathSymmDiffDist_triangle S₁.1 S₂.1 S₃.1
  eq_of_dist_eq_zero := fun {S₁ S₂} h ↦ by
    rw [pathSymmDiffDist_def, Nat.cast_eq_zero, Finset.card_eq_zero,
      ← Finset.bot_eq_empty, symmDiff_eq_bot] at h
    exact Subtype.ext h

@[simp] theorem OrientedLoopSpace.dist_eq (G : Graph V E) (v₀ : V)
    (S₁ S₂ : OrientedLoopSpace G v₀) :
    @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist S₁ S₂ = ((S₁.1 ∆ S₂.1).card : ℝ) :=
  pathSymmDiffDist_def S₁.1 S₂.1

/-- Indicator map $L(\Gamma) \to (\mathbb{Z}/2\mathbb{Z})^{\vec{E}}$ sending an oriented loop to
the characteristic function of its oriented edge set (Section 7, Remark 2). -/
noncomputable def orientedLoopIndicator {G : Graph V E} {v₀ : V} (S : OrientedLoopSpace G v₀) :
    HammingFinsupp (OrientedEdge G) :=
  ⟨Finsupp.onFinset S.1 (fun d ↦ if d ∈ S.1 then (1 : ZMod 2) else 0)
    (fun _ hd ↦ by by_contra hnot; exact hd (by simp [hnot]))⟩

@[simp] theorem orientedLoopIndicator_apply {G : Graph V E} {v₀ : V}
    (S : OrientedLoopSpace G v₀) (d : OrientedEdge G) :
    (orientedLoopIndicator S).toFinsupp d = if d ∈ S.1 then (1 : ZMod 2) else 0 := by rfl

@[simp] theorem orientedLoopIndicator_support {G : Graph V E} {v₀ : V}
    (S : OrientedLoopSpace G v₀) : (orientedLoopIndicator S).toFinsupp.support = S.1 := by
  ext d; rw [Finsupp.mem_support_iff, orientedLoopIndicator_apply]
  by_cases h : d ∈ S.1 <;> simp [h]

/-- Distance preservation for `orientedLoopIndicator` (Section 7, Remark 2). -/
theorem orientedLoopIndicator_dist_eq {G : Graph V E} {v₀ : V}
    (S₁ S₂ : OrientedLoopSpace G v₀) :
    @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist S₁ S₂ =
      dist (orientedLoopIndicator S₁) (orientedLoopIndicator S₂) := by
  rw [OrientedLoopSpace.dist_eq, HammingFinsupp.dist_eq, hammingFinsuppDist_def,
    orientedLoopIndicator_support, orientedLoopIndicator_support]

/-- The indicator map $L(\Gamma) \to (\mathbb{Z}/2\mathbb{Z})^{\vec{E}}$ is an isometry
(Section 7, Remark 2). -/
theorem orientedLoopIndicator_isometry (G : Graph V E) (v₀ : V) :
    @Isometry _ _ (OrientedLoopSpace.metricSpace G v₀).toPseudoEMetricSpace
      (inferInstance : PseudoEMetricSpace (HammingFinsupp (OrientedEdge G)))
      orientedLoopIndicator := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  exact Isometry.of_dist_eq fun S₁ S₂ ↦ (orientedLoopIndicator_dist_eq S₁ S₂).symm

/-- The oriented loop space $L(\Gamma)$ is uniformly discrete. -/
theorem isUniformlyDiscrete_orientedLoopSpace (G : Graph V E) (v₀ : V) :
    @IsUniformlyDiscrete (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  refine isUniformlyDiscrete_of_one_le fun S₁ S₂ hne ↦ ?_
  rw [OrientedLoopSpace.dist_eq]
  have hcard : 0 < (S₁.1 ∆ S₂.1).card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    exact fun hemp ↦ hne (Subtype.ext (symmDiff_eq_bot.mp (by rwa [Finset.bot_eq_empty])))
  exact_mod_cast hcard

private lemma memℓp_of_finset_indicator {ι : Type*} [DecidableEq ι] (F : Finset ι) :
    Memℓp (fun i : ι ↦ if i ∈ F then (1 : ℝ) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]

/-- Map $L(\Gamma) \to \ell_2(\vec{E})$ sending an oriented loop to the real indicator vector of
its oriented edge set. -/
noncomputable def orientedLoopToL2 {G : Graph V E} {v₀ : V} (S : OrientedLoopSpace G v₀) :
    lp (fun _ : OrientedEdge G ↦ ℝ) 2 :=
  ⟨fun d ↦ if d ∈ S.1 then (1 : ℝ) else 0, memℓp_of_finset_indicator S.1⟩

@[simp] theorem orientedLoopToL2_apply {G : Graph V E} {v₀ : V}
    (S : OrientedLoopSpace G v₀) (d : OrientedEdge G) :
    (orientedLoopToL2 S : OrientedEdge G → ℝ) d = if d ∈ S.1 then (1 : ℝ) else 0 := by rfl

/-- The $\ell_2(\vec{E})$ distance between `orientedLoopToL2 S₁` and `orientedLoopToL2 S₂` equals
$\sqrt{d(S_1, S_2)}$. -/
theorem dist_orientedLoopToL2 {G : Graph V E} {v₀ : V} (S₁ S₂ : OrientedLoopSpace G v₀) :
    dist (orientedLoopToL2 S₁) (orientedLoopToL2 S₂) =
      Real.sqrt (@dist _ (OrientedLoopSpace.metricSpace G v₀).toDist S₁ S₂) := by
  have hnorm : ‖orientedLoopToL2 S₁ - orientedLoopToL2 S₂‖ =
      Real.sqrt ((S₁.1 ∆ S₂.1).card : ℝ) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have htsum : ∑' d : OrientedEdge G,
        ‖((orientedLoopToL2 S₁ - orientedLoopToL2 S₂ :
          lp (fun _ : OrientedEdge G ↦ ℝ) 2) : OrientedEdge G → ℝ) d‖ ^
          (2 : ℝ≥0∞).toReal = ((S₁.1 ∆ S₂.1).card : ℝ) := by
      rw [tsum_eq_sum (s := S₁.1 ∪ S₂.1)]
      · have hfilter : S₁.1 ∆ S₂.1 =
            (S₁.1 ∪ S₂.1).filter (fun d ↦ (d ∈ S₁.1) ≠ (d ∈ S₂.1)) := by
          ext d; rw [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_union]
          by_cases h1 : d ∈ S₁.1 <;> by_cases h2 : d ∈ S₂.1 <;> simp [h1, h2]
        rw [hfilter, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [ENNReal.toReal_ofNat]
        simp only [lp.coeFn_sub, Pi.sub_apply, orientedLoopToL2_apply, Real.norm_eq_abs]
        by_cases h1 : d ∈ S₁.1 <;> by_cases h2 : d ∈ S₂.1 <;> simp [h1, h2]
      · intro d hd
        have h1 : d ∉ S₁.1 := fun h ↦ hd (Finset.mem_union_left _ h)
        have h2 : d ∉ S₂.1 := fun h ↦ hd (Finset.mem_union_right _ h)
        simp [orientedLoopToL2_apply, h1, h2]
    rw [htsum, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  rw [dist_eq_norm, hnorm, OrientedLoopSpace.dist_eq]

/-- The oriented loop space $L(\Gamma)$ coarsely embeds into the real Hilbert space
$\ell_2(\vec{E})$. -/
theorem orientedLoopSpace_coarselyEmbeddable_hilbert (G : Graph V E) (v₀ : V) :
    @CoarseSpace.IsCoarseEmbedding (OrientedLoopSpace G v₀) (lp (fun _ : OrientedEdge G ↦ ℝ) 2)
      (@CoarseSpace.ofPseudoMetricSpace (OrientedLoopSpace G v₀)
        (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace)
      (CoarseSpace.ofPseudoMetricSpace (lp (fun _ : OrientedEdge G ↦ ℝ) 2))
      orientedLoopToL2 := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  let _ : CoarseSpace (OrientedLoopSpace G v₀) :=
    CoarseSpace.ofPseudoMetricSpace (OrientedLoopSpace G v₀)
  let _ : CoarseSpace (lp (fun _ : OrientedEdge G ↦ ℝ) 2) :=
    CoarseSpace.ofPseudoMetricSpace (lp (fun _ : OrientedEdge G ↦ ℝ) 2)
  rw [CoarseSpace.isCoarseEmbedding_iff]
  refine ⟨CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
    ⟨Real.sqrt R, Real.sqrt_nonneg R, fun S₁ S₂ hle ↦ by
      rw [dist_orientedLoopToL2]; exact Real.sqrt_le_sqrt hle⟩, fun F hF ↦ ?_⟩
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨S, hS, hbd⟩
  refine CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨S ^ 2, sq_nonneg S, fun p hp ↦ ?_⟩
  have hle : dist (orientedLoopToL2 p.1) (orientedLoopToL2 p.2) ≤ S :=
    hbd (orientedLoopToL2 p.1, orientedLoopToL2 p.2) hp
  rw [dist_orientedLoopToL2] at hle
  have hsq : Real.sqrt (dist p.1 p.2) ^ 2 ≤ S ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (dist p.1 p.2)]) hle
  rwa [Real.sq_sqrt dist_nonneg] at hsq

/-- **Orientation sensitivity of $L(\Gamma)$** (Section 7, Remark 2): in a loopless graph,
reversing a closed trail `w` yields symmetric-difference distance $2 |E(w)|$ in $L(\Gamma)$. -/
theorem orientedLoop_dist_reverse_of_isTrail {G : Graph V E} [G.Loopless] {v₀ : V}
    (w : G.Walk v₀ v₀) (hw : w.IsTrail) :
    @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist
      (orientedLoopOfTrail w hw)
      (orientedLoopOfTrail w.reverse ((Graph.Walk.isTrail_reverse w).mpr hw)) =
      2 * ((walkEdgeFinset w).card : ℝ) := by
  rw [OrientedLoopSpace.dist_eq, orientedLoopOfTrail_val, orientedLoopOfTrail_val]
  have hdisj := disjoint_walkOrientedEdgeFinset_reverse_of_isTrail hw
  have hsd : walkOrientedEdgeFinset w ∆ walkOrientedEdgeFinset w.reverse =
      walkOrientedEdgeFinset w ∪ walkOrientedEdgeFinset w.reverse := by
    rw [symmDiff_def, Finset.sdiff_eq_self_of_disjoint hdisj,
      Finset.sdiff_eq_self_of_disjoint hdisj.symm]
  have hcard_rev : (walkOrientedEdgeFinset w.reverse).card = (walkOrientedEdgeFinset w).card := by
    rw [walkOrientedEdgeFinset_reverse,
      Finset.card_image_of_injective _ OrientedEdge.reverse_injective]
  rw [hsd, Finset.card_union_of_disjoint hdisj, hcard_rev,
    card_walkOrientedEdgeFinset_of_isTrail hw]
  push_cast; ring

/-- Reversing a cycle `c` based at `v₀` in a loopless graph produces a strictly distinct point of
$L(\Gamma)$ at distance $2 |E(c)| \ge 4 > 0$. -/
theorem orientedLoop_dist_reverse_cycle {G : Graph V E} [G.Loopless] {v₀ : V}
    (c : G.Walk v₀ v₀) (hc : c.IsCycle) :
    @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist
      (orientedLoopOfTrail c hc.isTrail)
      (orientedLoopOfTrail c.reverse ((Graph.Walk.isTrail_reverse c).mpr hc.isTrail)) =
      2 * ((walkEdgeFinset c).card : ℝ) ∧
    4 ≤ @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist
      (orientedLoopOfTrail c hc.isTrail)
      (orientedLoopOfTrail c.reverse ((Graph.Walk.isTrail_reverse c).mpr hc.isTrail)) := by
  have heq := orientedLoop_dist_reverse_of_isTrail c hc.isTrail
  have hcyc : IsCycleEdgeFinset G (walkEdgeFinset c) :=
    isCycleEdgeFinset_iff.mpr ⟨v₀, start_mem_vertexSet_of_isCycle hc, c, hc, rfl⟩
  have hlenR : (2 : ℝ) ≤ ((walkEdgeFinset c).card : ℝ) := by
    exact_mod_cast two_le_card_of_isCycleEdgeFinset hcyc
  exact ⟨heq, by linarith⟩

end Decidable
end OrientedLoopDefs

/-! ## Section 2: Cut-Flow Conservation and Eulerian Closed-Trail Reconstruction -/

section CutFlowAndEulerian

/-- Net flow of a walk `w : G.Walk u v` across any vertex cut `P : V → Prop`: the number of
oriented edges leaving `P` minus the number entering `P` equals `[P u] - [P v]`. -/
theorem walkOrientedEdges_cut_flow {G : Graph V E} {u v : V} (w : G.Walk u v)
    (P : V → Prop) [DecidablePred P] :
    ((walkOrientedEdges w).countP (fun d ↦ decide (P d.1.2.1 ∧ ¬ P d.1.2.2)) : ℤ) -
      ((walkOrientedEdges w).countP (fun d ↦ decide (¬ P d.1.2.1 ∧ P d.1.2.2)) : ℤ) =
      (if P u then 1 else 0) - (if P v then 1 else 0) := by
  induction w with
  | nil => simp
  | @cons x y z e h p ih =>
    simp only [walkOrientedEdges_cons, List.countP_cons]
    by_cases hx : P x <;> by_cases hy : P y <;> simp [hx, hy] at ih ⊢ <;> omega

private lemma exists_crossing_edge_of_walk {G : Graph V E} {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ (e : E) (x y : V), e ∈ p.edges ∧ G.IsLink e x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c e h p' ih =>
    by_cases hb : b ∈ S
    · obtain ⟨e', x, y, he', h', hx, hy⟩ := ih hb hv
      exact ⟨e', x, y, by simp [he'], h', hx, hy⟩
    · exact ⟨e, a, b, by simp, h, hu, hb⟩

section Decidable

variable [DecidableEq V] [DecidableEq E]

private lemma countP_eq_card_filter_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (p : α → Bool) :
    l.countP p = (l.toFinset.filter (fun a ↦ p a = true)).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    have ha_not : a ∉ l.toFinset.filter (fun x ↦ p x = true) := fun hm ↦
      hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    cases hpa : p a
    · simp [ih hnd.2]
    · simp [Finset.card_insert_of_notMem ha_not, ih hnd.2]

/-- Net flow of a trail `w : G.Walk u v` across any vertex cut `P : V → Prop` expressed as
filtered `Finset` cardinalities. -/
theorem walkOrientedEdgeFinset_cut_flow {G : Graph V E} {u v : V} {w : G.Walk u v}
    (hw : w.IsTrail) (P : V → Prop) [DecidablePred P] :
    (((walkOrientedEdgeFinset w).filter (fun d ↦ P d.1.2.1 ∧ ¬ P d.1.2.2)).card : ℤ) -
      (((walkOrientedEdgeFinset w).filter (fun d ↦ ¬ P d.1.2.1 ∧ P d.1.2.2)).card : ℤ) =
      (if P u then 1 else 0) - (if P v then 1 else 0) := by
  have hnd : (walkOrientedEdges w).Nodup := by
    have h1 : ((walkOrientedEdges w).map (fun d : OrientedEdge G ↦ d.1.1)).Nodup := by
      rw [walkOrientedEdges_map_fst]; exact (Graph.Walk.isTrail_def w).mp hw
    exact List.Nodup.of_map _ h1
  have h1 := countP_eq_card_filter_toFinset hnd (fun d ↦ decide (P d.1.2.1 ∧ ¬ P d.1.2.2))
  have h2 := countP_eq_card_filter_toFinset hnd (fun d ↦ decide (¬ P d.1.2.1 ∧ P d.1.2.2))
  simp only [decide_eq_true_eq] at h1 h2
  rw [walkOrientedEdgeFinset_def, ← h1, ← h2]
  exact walkOrientedEdges_cut_flow w P

/-- Cut-flow conservation for closed trails: the number of oriented edges leaving any vertex cut
`P` equals the number entering `P`. -/
theorem walkOrientedEdgeFinset_cut_flow_closed {G : Graph V E} {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : w.IsTrail) (P : V → Prop) [DecidablePred P] :
    ((walkOrientedEdgeFinset w).filter (fun d ↦ P d.1.2.1 ∧ ¬ P d.1.2.2)).card =
      ((walkOrientedEdgeFinset w).filter (fun d ↦ ¬ P d.1.2.1 ∧ P d.1.2.2)).card := by
  have h := walkOrientedEdgeFinset_cut_flow hw P
  omega

/-- Out-degree equals in-degree at every vertex along a closed trail in a loopless graph. -/
theorem walkOrientedEdgeFinset_out_eq_in {G : Graph V E} [G.Loopless] {v₀ : V}
    {w : G.Walk v₀ v₀} (hw : w.IsTrail) (v : V) :
    ((walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.1 = v)).card =
      ((walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.2 = v)).card := by
  have h := walkOrientedEdgeFinset_cut_flow_closed hw (fun x ↦ x = v)
  have h1 : (walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.1 = v ∧ ¬ d.1.2.2 = v) =
      (walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.1 = v) := by
    refine Finset.filter_congr fun d _ ↦ ?_
    exact ⟨fun hd ↦ hd.1, fun hd ↦ ⟨hd, fun h2 ↦ d.2.ne (hd.trans h2.symm)⟩⟩
  have h2 : (walkOrientedEdgeFinset w).filter (fun d ↦ ¬ d.1.2.1 = v ∧ d.1.2.2 = v) =
      (walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.2 = v) := by
    refine Finset.filter_congr fun d _ ↦ ?_
    exact ⟨fun hd ↦ hd.2, fun hd ↦ ⟨fun h1 ↦ d.2.ne (h1.trans hd.symm), hd⟩⟩
  rwa [h1, h2] at h

/-- Along any trail `w : G.Walk u v` in a loopless graph, out-degree minus in-degree at `x` equals
`[x = u] - [x = v]`. -/
private lemma walkOrientedEdgeFinset_out_sub_in {G : Graph V E} [G.Loopless] {u v : V}
    {w : G.Walk u v} (hw : w.IsTrail) (x : V) :
    (((walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.1 = x)).card : ℤ) -
      (((walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.2 = x)).card : ℤ) =
      (if u = x then 1 else 0) - (if v = x then 1 else 0) := by
  have h := walkOrientedEdgeFinset_cut_flow hw (fun y ↦ y = x)
  have h1 : (walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.1 = x ∧ ¬ d.1.2.2 = x) =
      (walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.1 = x) := by
    refine Finset.filter_congr fun d _ ↦ ?_
    exact ⟨fun hd ↦ hd.1, fun hd ↦ ⟨hd, fun h2 ↦ d.2.ne (hd.trans h2.symm)⟩⟩
  have h2 : (walkOrientedEdgeFinset w).filter (fun d ↦ ¬ d.1.2.1 = x ∧ d.1.2.2 = x) =
      (walkOrientedEdgeFinset w).filter (fun d ↦ d.1.2.2 = x) := by
    refine Finset.filter_congr fun d _ ↦ ?_
    exact ⟨fun hd ↦ hd.2, fun hd ↦ ⟨fun h1 ↦ d.2.ne (h1.trans hd.symm), hd⟩⟩
  rwa [h1, h2] at h

/-- Splicing a closed trail `q` based at `u ∈ w.support` into an edge-disjoint closed trail `w`
produces a closed trail whose oriented and undirected edge sets are the unions. -/
theorem splice_closed_trail {G : Graph V E} {v₀ u : V}
    (w : G.Walk v₀ v₀) (hw : w.IsTrail) (hu : u ∈ w.support)
    (q : G.Walk u u) (hq : q.IsTrail)
    (hdisj : Disjoint (walkEdgeFinset w) (walkEdgeFinset q)) :
    ∃ w' : G.Walk v₀ v₀, w'.IsTrail ∧
      (∀ z ∈ w.support, z ∈ w'.support) ∧
      walkEdgeFinset w' = walkEdgeFinset w ∪ walkEdgeFinset q ∧
      walkOrientedEdgeFinset w' = walkOrientedEdgeFinset w ∪ walkOrientedEdgeFinset q := by
  let p₁ := w.takeUntil u hu
  let p₂ := w.dropUntil u hu
  have hdecomp : p₁.append p₂ = w := w.takeUntil_append_dropUntil hu
  have hnodup_p₁p₂ : (p₁.edges ++ p₂.edges).Nodup := by
    rw [← Graph.Walk.edges_append]; exact (Graph.Walk.isTrail_def _).mp (hdecomp ▸ hw)
  have hedges_w : w.edges = p₁.edges ++ p₂.edges := by rw [← hdecomp, Graph.Walk.edges_append]
  let w' : G.Walk v₀ v₀ := (p₁.append q).append p₂
  refine ⟨w', ?_, ?_, ?_, ?_⟩
  · rw [Graph.Walk.isTrail_def]
    simp only [w', Graph.Walk.edges_append, List.nodup_append]
    obtain ⟨h1, h2, h12⟩ := List.nodup_append.mp hnodup_p₁p₂
    refine ⟨⟨h1, (Graph.Walk.isTrail_def q).mp hq, fun e he1 e' heq heq' ↦ by
        subst heq'
        exact Finset.disjoint_left.mp hdisj
          (mem_walkEdgeFinset_iff.mpr (hedges_w ▸ List.mem_append_left _ he1))
          (mem_walkEdgeFinset_iff.mpr heq)⟩,
      h2, fun e he e' he2 heq' ↦ by
        subst heq'
        rcases List.mem_append.mp he with he1 | heq
        · exact h12 e he1 e he2 rfl
        · exact Finset.disjoint_left.mp hdisj
            (mem_walkEdgeFinset_iff.mpr (hedges_w ▸ List.mem_append_right _ he2))
            (mem_walkEdgeFinset_iff.mpr heq)⟩
  · intro z hz
    rw [← hdecomp, Graph.Walk.support_append, List.mem_append] at hz
    simp only [w', Graph.Walk.support_append, List.mem_append]
    exact hz.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr
  · have hwe : walkEdgeFinset w = walkEdgeFinset p₁ ∪ walkEdgeFinset p₂ := by
      rw [← hdecomp, walkEdgeFinset_append]
    simp only [w', walkEdgeFinset_append, hwe]; ext e; simp [or_assoc, or_comm]
  · have hwo : walkOrientedEdgeFinset w =
        walkOrientedEdgeFinset p₁ ∪ walkOrientedEdgeFinset p₂ := by
      rw [← hdecomp, walkOrientedEdgeFinset_append]
    simp only [w', walkOrientedEdgeFinset_append, hwo]; ext d; simp [or_comm]

private lemma exists_nonempty_closed_trail_in_balanced {G : Graph V E} [G.Loopless]
    {F : Finset (OrientedEdge G)}
    (hinj : Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) F)
    (hbal : ∀ v : V, (F.filter (fun d ↦ d.1.2.1 = v)).card =
      (F.filter (fun d ↦ d.1.2.2 = v)).card)
    {x : V} (hx : 0 < (F.filter (fun d ↦ d.1.2.1 = x)).card) :
    ∃ q : G.Walk x x, q.IsTrail ∧ 0 < q.length ∧ walkOrientedEdgeFinset q ⊆ F := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (z : V) (q : G.Walk x z), q.IsTrail ∧ walkOrientedEdgeFinset q ⊆ F ∧ q.length = k
  let L : Finset ℕ := (Finset.range (F.card + 1)).filter P
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hx
  obtain ⟨hd₀F, hd₀src⟩ := Finset.mem_filter.mp hd₀
  have h1_mem : 1 ∈ L := by
    have hcard_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨d₀, hd₀F⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), d₀.1.2.2,
      Graph.Walk.cons d₀.1.1 (hd₀src ▸ d₀.2) Graph.Walk.nil, ?_, ?_, by simp⟩
    · simp [Graph.Walk.isTrail_def]
    · intro d hd
      rw [mem_walkOrientedEdgeFinset_iff, walkOrientedEdges_cons, walkOrientedEdges_nil,
        List.mem_singleton] at hd
      have hdeq : d = d₀ := by
        rcases d with ⟨⟨e, a, b⟩, h⟩
        rcases d₀ with ⟨⟨e₀, a₀, b₀⟩, h₀⟩
        dsimp only at hd₀src
        subst hd₀src
        exact hd
      exact hdeq ▸ hd₀F
  let m := L.max' ⟨1, h1_mem⟩
  have hm_mem : m ∈ L := Finset.max'_mem L ⟨1, h1_mem⟩
  have hm_ge : 1 ≤ m := Finset.le_max' L 1 h1_mem
  obtain ⟨z, q, hq, hqF, hqlen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hzx : z = x := by
    by_contra hne
    have hflow := walkOrientedEdgeFinset_out_sub_in hq z
    have hne' : x ≠ z := fun h ↦ hne h.symm
    simp only [hne', ite_false, ite_true] at hflow
    have hin_le : ((walkOrientedEdgeFinset q).filter (fun d ↦ d.1.2.2 = z)).card ≤
        (F.filter (fun d ↦ d.1.2.2 = z)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hqF)
    have hout_lt : ((walkOrientedEdgeFinset q).filter (fun d ↦ d.1.2.1 = z)).card <
        (F.filter (fun d ↦ d.1.2.1 = z)).card := by
      rw [hbal z]; omega
    have hssub : (walkOrientedEdgeFinset q).filter (fun d ↦ d.1.2.1 = z) ⊂
        F.filter (fun d ↦ d.1.2.1 = z) :=
      Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hqF) |>.mpr
        (by
          have hcard_ne := ne_of_lt hout_lt
          obtain ⟨d, hd1, hd2⟩ := Finset.exists_mem_notMem_of_card_lt_card hout_lt
          exact ⟨d, hd1, hd2⟩)
    obtain ⟨d, hdF_f, hdq_f⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨hdF, hdsrc⟩ := Finset.mem_filter.mp hdF_f
    have hd_not_q : d ∉ walkOrientedEdgeFinset q := fun hm ↦
      hdq_f (Finset.mem_filter.mpr ⟨hm, hdsrc⟩)
    have he_not_q : d.1.1 ∉ q.edges := fun hm ↦ by
      rw [← mem_walkEdgeFinset_iff, ← walkOrientedEdgeFinset_image_fst, Finset.mem_image] at hm
      obtain ⟨d', hd'q, hd'eq⟩ := hm
      have hdd' : d' = d := hinj (hqF hd'q) hdF hd'eq
      exact hd_not_q (hdd' ▸ hd'q)
    let step : G.Walk z d.1.2.2 := Graph.Walk.cons d.1.1 (hdsrc ▸ d.2) Graph.Walk.nil
    let q' : G.Walk x d.1.2.2 := q.append step
    have hq'_trail : q'.IsTrail := by
      rw [Graph.Walk.isTrail_def]
      simp only [q', step, Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
        List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
      exact ⟨(Graph.Walk.isTrail_def q).mp hq, fun e he b hb hEq ↦ he_not_q (hb ▸ hEq ▸ he)⟩
    have hq'_sub : walkOrientedEdgeFinset q' ⊆ F := by
      intro a ha
      rw [walkOrientedEdgeFinset_append, Finset.mem_union] at ha
      rcases ha with haq | has
      · exact hqF haq
      · rw [mem_walkOrientedEdgeFinset_iff, walkOrientedEdges_cons, walkOrientedEdges_nil,
          List.mem_singleton] at has
        have haeq : a = d := by
          rcases a with ⟨⟨e, u₁, v₁⟩, ha'⟩
          rcases d with ⟨⟨e₀, u₀, v₀⟩, hd'⟩
          dsimp only at hdsrc
          subst hdsrc
          exact has
        exact haeq ▸ hdF
    have hq'_len : q'.length = m + 1 := by simp [q', step, hqlen]
    have hle_F : m + 1 ≤ F.card := by
      rw [← hq'_len, ← card_walkOrientedEdgeFinset_eq_length_of_isTrail hq'_trail]
      exact Finset.card_le_card hq'_sub
    have hm1_mem : m + 1 ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), d.1.2.2, q', hq'_trail, hq'_sub,
        hq'_len⟩
    have hm1_le := Finset.le_max' L (m + 1) hm1_mem
    omega
  subst hzx
  exact ⟨q, hq, by omega, hqF⟩

/-- **Eulerian Closed-Trail Criterion**: in a loopless graph, any finite set `F` of oriented edges
such that (1) no undirected edge appears twice, (2) out-degree equals in-degree at every vertex,
and (3) every oriented edge of `F` is reachable from `v₀` using undirected edges of `F`, is the
oriented edge finset of a closed trail based at `v₀`. -/
theorem exists_closed_trail_of_balanced_connected {G : Graph V E} [G.Loopless] {v₀ : V}
    (F : Finset (OrientedEdge G))
    (hinj : Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) F)
    (hbal : ∀ v : V, (F.filter (fun d ↦ d.1.2.1 = v)).card =
      (F.filter (fun d ↦ d.1.2.2 = v)).card)
    (hconn : ∀ d ∈ F, ∃ p : G.Walk v₀ d.1.2.1, ∀ e ∈ p.edges, e ∈ F.image (fun d ↦ d.1.1)) :
    ∃ w : G.Walk v₀ v₀, w.IsTrail ∧ walkOrientedEdgeFinset w = F := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ w : G.Walk v₀ v₀, w.IsTrail ∧ walkOrientedEdgeFinset w ⊆ F ∧ w.length = k
  let L : Finset ℕ := (Finset.range (F.card + 1)).filter P
  have h0_mem : 0 ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Graph.Walk.nil,
      by simp [Graph.Walk.isTrail_def], by simp, Graph.Walk.length_nil⟩
  let m := L.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ L := Finset.max'_mem L ⟨0, h0_mem⟩
  obtain ⟨w, hw, hwF, hwlen⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨w, hw, ?_⟩
  by_contra hne
  let F' : Finset (OrientedEdge G) := F \ walkOrientedEdgeFinset w
  have hF'_ne : F'.Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.Subset.antisymm hwF hsub)
  obtain ⟨d₀, hd₀⟩ := hF'_ne
  obtain ⟨hd₀F, hd₀notw⟩ := Finset.mem_sdiff.mp hd₀
  have hF'_bal : ∀ v : V, (F'.filter (fun d ↦ d.1.2.1 = v)).card =
      (F'.filter (fun d ↦ d.1.2.2 = v)).card := fun v ↦ by
    have hsplit : ∀ (q : OrientedEdge G → Prop) [DecidablePred q],
        (F'.filter q).card + ((walkOrientedEdgeFinset w).filter q).card = (F.filter q).card := by
      intro q _
      have hdisj : Disjoint (F'.filter q) ((walkOrientedEdgeFinset w).filter q) :=
        Finset.disjoint_left.mpr fun d h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hunion : (F'.filter q) ∪ ((walkOrientedEdgeFinset w).filter q) = F.filter q := by
        ext d; simp only [F', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun ⟨⟨hF, _⟩, hq⟩ ↦ ⟨hF, hq⟩) (fun ⟨hw', hq⟩ ↦ ⟨hwF hw', hq⟩),
          fun ⟨hF, hq⟩ ↦ by by_cases h : d ∈ walkOrientedEdgeFinset w
                            · exact Or.inr ⟨h, hq⟩
                            · exact Or.inl ⟨⟨hF, h⟩, hq⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h1 := hsplit (fun d ↦ d.1.2.1 = v)
    have h2 := hsplit (fun d ↦ d.1.2.2 = v)
    have h3 := hbal v
    have h4 := walkOrientedEdgeFinset_out_eq_in hw v
    omega
  have hex_x : ∃ x ∈ w.support, 0 < (F'.filter (fun d ↦ d.1.2.1 = x)).card := by
    by_cases hmem : d₀.1.2.1 ∈ w.support
    · exact ⟨d₀.1.2.1, hmem, Finset.card_pos.mpr ⟨d₀, Finset.mem_filter.mpr ⟨hd₀, rfl⟩⟩⟩
    · obtain ⟨p, hp⟩ := hconn d₀ hd₀F
      obtain ⟨e, x, y, hep, hlink, hx, hy⟩ :=
        exists_crossing_edge_of_walk (S := {z | z ∈ w.support}) p w.start_mem_support hmem
      obtain ⟨d, hdF, hde⟩ := Finset.mem_image.mp (hp e hep)
      have hd_not_w : d ∉ walkOrientedEdgeFinset w := fun hdw ↦ by
        have hew : e ∈ w.edges := by
          rw [← mem_walkEdgeFinset_iff, ← walkOrientedEdgeFinset_image_fst]
          exact Finset.mem_image.mpr ⟨d, hdw, hde⟩
        exact hy (w.mem_support_of_isLink_of_mem_edges hlink.symm hew)
      have hdF' : d ∈ F' := Finset.mem_sdiff.mpr ⟨hdF, hd_not_w⟩
      have hinc : x = d.1.2.1 ∨ x = d.1.2.2 := by
        have hlink' : G.IsLink d.1.1 x y := hde.symm ▸ hlink
        exact hlink'.inc_left.eq_or_eq_of_isLink d.2
      refine ⟨x, hx, ?_⟩
      rcases hinc with rfl | rfl
      · exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hdF', rfl⟩⟩
      · rw [hF'_bal]
        exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hdF', rfl⟩⟩
  obtain ⟨x, hxsupp, hxpos⟩ := hex_x
  have hF'_inj : Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) F' :=
    hinj.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  obtain ⟨q, hq, hqpos, hqF'⟩ := exists_nonempty_closed_trail_in_balanced hF'_inj hF'_bal hxpos
  have hdisj_wq : Disjoint (walkEdgeFinset w) (walkEdgeFinset q) := by
    rw [Finset.disjoint_left]; intro e hew heq
    rw [← walkOrientedEdgeFinset_image_fst, Finset.mem_image] at hew heq
    obtain ⟨d₁, hd₁w, hd₁e⟩ := hew
    obtain ⟨d₂, hd₂q, hd₂e⟩ := heq
    have hd₂F' : d₂ ∈ F' := hqF' hd₂q
    have hdd : d₁ = d₂ := hinj (hwF hd₁w) (Finset.mem_sdiff.mp hd₂F').1 (hd₁e.trans hd₂e.symm)
    exact (Finset.mem_sdiff.mp hd₂F').2 (hdd ▸ hd₁w)
  obtain ⟨w', hw', _, _, hw'o⟩ := splice_closed_trail w hw hxsupp q hq hdisj_wq
  have hw'_sub : walkOrientedEdgeFinset w' ⊆ F := by
    rw [hw'o]; exact Finset.union_subset hwF (hqF'.trans Finset.sdiff_subset)
  have hdisj_wo : Disjoint (walkOrientedEdgeFinset w) (walkOrientedEdgeFinset q) :=
    Finset.disjoint_left.mpr fun d hdw hdq ↦ (Finset.mem_sdiff.mp (hqF' hdq)).2 hdw
  have hw'_len : w'.length = m + q.length := by
    rw [← card_walkOrientedEdgeFinset_eq_length_of_isTrail hw', hw'o,
      Finset.card_union_of_disjoint hdisj_wo,
      card_walkOrientedEdgeFinset_eq_length_of_isTrail hw,
      card_walkOrientedEdgeFinset_eq_length_of_isTrail hq, hwlen]
  have hw'_le : w'.length ≤ F.card := by
    rw [← card_walkOrientedEdgeFinset_eq_length_of_isTrail hw']
    exact Finset.card_le_card hw'_sub
  have hmem_L : w'.length ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), w', hw', hw'_sub, rfl⟩
  have hle_m := Finset.le_max' L w'.length hmem_L
  omega

end Decidable
end CutFlowAndEulerian

/-! ## Section 3: Cactus Closed-Trail Cycle Structure -/

section CactusLoopStructure

/-- **Cactus Cut Separation Lemma**: in a loopless cactus graph, any walk avoiding the edges of a
cycle `c` that starts and ends at vertices of `c` must start and end at the same vertex
($A_x \cap V(C) = \{x\}$). -/
theorem cactus_avoid_cycle_inter_support [DecidableEq E] {G : Graph V E}
    (hG : IsCactusGraph G) {u : V} {c : G.Walk u u} (hc : c.IsCycle) {x y : V}
    (hx : x ∈ c.support) (hy : y ∈ c.support)
    (p : G.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ walkEdgeFinset c) :
    y = x := by
  classical
  by_contra hne
  let P : ℕ → Prop := fun k ↦
    ∃ (a b : V) (r : G.Walk a b), a ∈ c.support ∧ b ∈ c.support ∧ a ≠ b ∧
      r.IsPath ∧ (∀ e ∈ r.edges, e ∉ walkEdgeFinset c) ∧ r.length = k
  have hex : ∃ k, P k := by
    let q := p.bypass
    refine ⟨q.length, x, y, q, hx, hy, fun h ↦ hne h.symm, p.bypass_isPath, fun e he ↦ ?_, rfl⟩
    exact hp e (p.edges_bypass_sublist_edges.subset he)
  let k := Nat.find hex
  obtain ⟨a, b, r, ha, hb, hab, hr_path, hr_avoid, hr_len⟩ := Nat.find_spec hex
  have hmin : ∀ k' < k, ¬ P k' := fun k' hk' ↦ Nat.find_min hex hk'
  have hr_int : ∀ z ∈ r.support, z ∈ c.support → z = a ∨ z = b := by
    intro z hzr hzc
    by_contra hnot
    push Not at hnot
    obtain ⟨hza, hzb⟩ := hnot
    let r₁ := r.takeUntil z hzr
    have hr₁_path : r₁.IsPath := hr_path.takeUntil hzr
    have hr₁_avoid : ∀ e ∈ r₁.edges, e ∉ walkEdgeFinset c := fun e he ↦
      hr_avoid e (r.edges_takeUntil_subset_edges hzr he)
    have hr₂_pos : 0 < (r.dropUntil z hzr).length := by
      cases hdrop : r.dropUntil z hzr with
      | nil => exact absurd rfl hzb
      | cons _ _ _ => simp
    have hdecomp := r.takeUntil_append_dropUntil hzr
    have hlen_lt : r₁.length < k := by
      have hadd : r₁.length + (r.dropUntil z hzr).length = r.length := by
        rw [← Graph.Walk.length_append, hdecomp]
      omega
    exact hmin r₁.length hlen_lt ⟨a, z, r₁, ha, hzc, fun h ↦ hza h.symm, hr₁_path, hr₁_avoid, rfl⟩
  obtain ⟨p₁, _, hp₁_path, _, _, _, hp_union, hp_supp⟩ :=
    cycle_split_two_paths c hc ha hb hab
  have hp₁_sub : ∀ z ∈ p₁.support, z ∈ c.support := fun z hz ↦ (hp_supp z).mp (Or.inl hz)
  have hp₁_edges : ∀ e ∈ p₁.edges, e ∈ walkEdgeFinset c := fun e he ↦
    hp_union ▸ Finset.mem_union_left _ (mem_walkEdgeFinset_iff.mpr he)
  have hint : r.InternallyDisjoint p₁ := by
    rw [Graph.Walk.internallyDisjoint_def]
    intro z hzr hzp
    exact hr_int z hzr (hp₁_sub z hzp)
  have hdisj_e : r.edges.Disjoint p₁.edges := fun e her hep ↦
    hr_avoid e her (hp₁_edges e hep)
  have hc' : (r.append p₁.reverse).IsCycle :=
    isCycle_append_reverse_of_internallyDisjoint hab hr_path hp₁_path hint hdisj_e
  have hr_ne_nil : ¬ r.Nil := fun hnil ↦ hab (Graph.Walk.eq_of_length_eq_zero
    (Graph.Walk.length_eq_zero_iff.mpr hnil))
  have hne_edges : walkEdgeFinset (r.append p₁.reverse) ≠ walkEdgeFinset c := by
    intro hEq
    cases hr_eq : r with
    | nil => exact hr_ne_nil (by simp [hr_eq])
    | cons e _ _ =>
      have he_r : e ∈ r.edges := by simp [hr_eq]
      have he_c' : e ∈ walkEdgeFinset (r.append p₁.reverse) := by
        rw [walkEdgeFinset_append]; exact Finset.mem_union_left _ (mem_walkEdgeFinset_iff.mpr he_r)
      exact hr_avoid e he_r (hEq ▸ he_c')
  have hsub := (isCactusGraph_iff.mp hG).2 (r.append p₁.reverse) c hc' hc hne_edges
  have ha_mem : a ∈ {w | w ∈ (r.append p₁.reverse).support} ∩ {w | w ∈ c.support} :=
    ⟨(r.append p₁.reverse).start_mem_support, ha⟩
  have hb_mem : b ∈ {w | w ∈ (r.append p₁.reverse).support} ∩ {w | w ∈ c.support} :=
    ⟨by rw [Graph.Walk.support_append]; exact List.mem_append_left _ r.end_mem_support, hb⟩
  exact hab (hsub ha_mem hb_mem)

/-- In a loopless graph, every closed trail has even incidence at every vertex. -/
theorem closed_trail_even_inc [DecidableEq E] {G : Graph V E} [G.Loopless] {v₀ : V}
    {w : G.Walk v₀ v₀} (hw : w.IsTrail) (v : V) [DecidablePred (G.Inc · v)] :
    Even ((walkEdgeFinset w).filter (fun e ↦ G.Inc e v)).card := by
  classical
  let S := walkOrientedEdgeFinset w
  let S_out := S.filter (fun d ↦ d.1.2.1 = v)
  let S_in := S.filter (fun d ↦ d.1.2.2 = v)
  have hdisj : Disjoint S_out S_in := Finset.disjoint_left.mpr fun d h1 h2 ↦
    d.2.ne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have himg : (S_out ∪ S_in).image (fun d : OrientedEdge G ↦ d.1.1) =
      (walkEdgeFinset w).filter (fun e ↦ G.Inc e v) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_union, S_out, S_in, Finset.mem_filter,
      ← walkOrientedEdgeFinset_image_fst, S]
    constructor
    · rintro ⟨d, ⟨hd, h1⟩ | ⟨hd, h2⟩, rfl⟩
      · exact ⟨⟨d, hd, rfl⟩, h1 ▸ d.2.inc_left⟩
      · exact ⟨⟨d, hd, rfl⟩, h2 ▸ d.2.inc_right⟩
    · rintro ⟨⟨d, hd, rfl⟩, hinc⟩
      rcases hinc.eq_or_eq_of_isLink d.2 with h1 | h2
      · exact ⟨d, Or.inl ⟨hd, h1.symm⟩, rfl⟩
      · exact ⟨d, Or.inr ⟨hd, h2.symm⟩, rfl⟩
  have hinj : Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) ((S_out ∪ S_in : Finset _) : Set _) := by
    have hcard_S : (S.image (fun d : OrientedEdge G ↦ d.1.1)).card = S.card := by
      rw [walkOrientedEdgeFinset_image_fst, card_walkOrientedEdgeFinset_of_isTrail hw]
    exact (Finset.injOn_of_card_image_eq hcard_S).mono (Finset.coe_subset.mpr
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj,
    walkOrientedEdgeFinset_out_eq_in hw v]
  exact ⟨S_in.card, by ring⟩

/-- In a loopless graph, at any vertex `x` of a cycle `c`, the edges of `c` incident to `x` are at
most two: if `e₁ ≠ e₂` in `walkEdgeFinset c` are both incident to `x`, then every edge of `c`
incident to `x` equals `e₁` or `e₂`. -/
private lemma cycle_inc_eq_or_eq [DecidableEq E] {G : Graph V E} [G.Loopless] {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {x : V} {e₁ e₂ : E}
    (he₁ : e₁ ∈ walkEdgeFinset c) (he₂ : e₂ ∈ walkEdgeFinset c)
    (hinc₁ : G.Inc e₁ x) (hinc₂ : G.Inc e₂ x) (hne : e₁ ≠ e₂) :
    ∀ e ∈ walkEdgeFinset c, G.Inc e x → e = e₁ ∨ e = e₂ := by
  have hx : x ∈ c.support :=
    c.mem_support_of_isLink_of_mem_edges hinc₁.isLink_other (mem_walkEdgeFinset_iff.mp he₁)
  obtain ⟨c', hc', hedge, _⟩ := cycle_rotate c hc hx
  cases c' with
  | nil => exact absurd rfl hc'.ne_nil
  | @cons _ y _ f₁ hf₁ p =>
    have hcr := (Graph.Walk.cons_isCycle_iff f₁ hf₁ p).mp hc'
    have hpr_path : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hcr.1
    cases hprev : p.reverse with
    | nil =>
      have hlen0 : p.length = 0 := by
        rw [← Graph.Walk.length_reverse, hprev, Graph.Walk.length_nil]
      exact absurd (Graph.Walk.eq_of_length_eq_zero hlen0).symm hf₁.ne
    | @cons _ z _ f₂ hf₂ q =>
      rw [hprev] at hpr_path
      have hx_not_q : x ∉ q.support := ((Graph.Walk.isPath_cons f₂ hf₂ q).mp hpr_path).2
      have hpair : ∀ e ∈ walkEdgeFinset c, G.Inc e x → e = f₁ ∨ e = f₂ := by
        intro e he hinc
        rw [← hedge, mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | hep
        · exact Or.inl rfl
        · have hepr : e ∈ p.reverse.edges := by simpa using hep
          rw [hprev, Graph.Walk.edges_cons, List.mem_cons] at hepr
          rcases hepr with rfl | heq
          · exact Or.inr rfl
          · exact absurd (q.mem_support_of_isLink_of_mem_edges hinc.isLink_other heq) hx_not_q
      have h1 := hpair e₁ he₁ hinc₁
      have h2 := hpair e₂ he₂ hinc₂
      intro e he hinc
      rcases hpair e he hinc with rfl | rfl <;>
        rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
      · exact absurd h2'.symm hne
      · exact Or.inl rfl
      · exact Or.inr h2'.symm
      · exact absurd h2'.symm hne
      · exact absurd h2'.symm hne
      · exact Or.inr h2'.symm
      · exact Or.inl rfl
      · exact absurd h2'.symm hne

private lemma walkOrientedEdges_all_of_first {G : Graph V E} {x y : V} (p : G.Walk x y)
    (Q : OrientedEdge G → Prop)
    (hstep : ∀ d₁ d₂ : OrientedEdge G, d₁ ∈ walkOrientedEdges p → d₂ ∈ walkOrientedEdges p →
      d₁.1.2.2 = d₂.1.2.1 → d₁.1.1 ≠ d₂.1.1 → (Q d₁ → Q d₂))
    (hnodup : p.edges.Nodup) :
    ∀ {d₀ : OrientedEdge G} {l : List (OrientedEdge G)},
      walkOrientedEdges p = d₀ :: l → Q d₀ → ∀ d ∈ walkOrientedEdges p, Q d := by
  induction p with
  | nil => intro _ _ h; simp at h
  | @cons a b z e h p' ih =>
    intro d₀ l hcons hQ0
    rw [walkOrientedEdges_cons, List.cons.injEq] at hcons
    obtain ⟨rfl, rfl⟩ := hcons
    rw [Graph.Walk.edges_cons, List.nodup_cons] at hnodup
    intro d hd
    rw [walkOrientedEdges_cons, List.mem_cons] at hd
    rcases hd with rfl | hdp'
    · exact hQ0
    · cases hp' : p' with
      | nil => simp [hp'] at hdp'
      | @cons _ w _ e' h' p'' =>
        subst hp'
        let d₁ : OrientedEdge G := ⟨(e', b, w), h'⟩
        have hd0_mem : ⟨(e, a, b), h⟩ ∈ walkOrientedEdges
            (Graph.Walk.cons e h (Graph.Walk.cons e' h' p'')) := by simp
        have hd1_mem : d₁ ∈ walkOrientedEdges
            (Graph.Walk.cons e h (Graph.Walk.cons e' h' p'')) := by simp [d₁]
        have hne : e ≠ e' := fun hEq ↦ hnodup.1 (by simp [hEq])
        have hQ1 : Q d₁ := hstep _ d₁ hd0_mem hd1_mem rfl hne hQ0
        have hstep' : ∀ a₁ a₂ : OrientedEdge G,
            a₁ ∈ walkOrientedEdges (Graph.Walk.cons e' h' p'') →
            a₂ ∈ walkOrientedEdges (Graph.Walk.cons e' h' p'') →
            a₁.1.2.2 = a₂.1.2.1 → a₁.1.1 ≠ a₂.1.1 → (Q a₁ → Q a₂) :=
          fun a₁ a₂ ha₁ ha₂ ↦ hstep a₁ a₂ (List.mem_cons_of_mem _ ha₁) (List.mem_cons_of_mem _ ha₂)
        exact ih hstep' hnodup.2 rfl hQ1 d hdp'

/-- Helper: in any cycle `c`, every vertex of `c.support` is reachable from any other vertex of
`c.support` using only edges of `walkEdgeFinset c`. -/
theorem exists_walk_in_cycle [DecidableEq E] {G : Graph V E} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) :
    ∃ p : G.Walk x y, ∀ e ∈ p.edges, e ∈ walkEdgeFinset c := by
  classical
  obtain ⟨c', _, hedge, hsupp⟩ := cycle_rotate c hc hx
  have hy' : y ∈ c'.support := (hsupp y).mpr hy
  refine ⟨c'.takeUntil y hy', fun e he ↦ ?_⟩
  rw [← hedge, mem_walkEdgeFinset_iff]
  exact c'.edges_takeUntil_subset_edges hy' he

section Decidable

variable [DecidableEq V] [DecidableEq E]

/-- **Cactus Closed-Trail Cycle Decomposition**: in a loopless cactus graph, the undirected edge
set of any oriented loop `S` decomposes uniquely into a finite set `𝒞` of pairwise edge-disjoint
cycles, and a cycle `C` belongs to `𝒞` iff `C ⊆ loopUndirectedEdges S` iff `C` shares at least one
edge with `loopUndirectedEdges S`. -/
theorem cactus_loop_cycle_decomp {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (S : OrientedLoopSpace G v₀) :
    ∃ 𝒞 : Finset (Finset E),
      (∀ C ∈ 𝒞, IsCycleEdgeFinset G C) ∧
      (𝒞 : Set (Finset E)).Pairwise Disjoint ∧
      𝒞.biUnion id = loopUndirectedEdges S ∧
      (∀ C : Finset E, IsCycleEdgeFinset G C →
        (C ∈ 𝒞 ↔ C ⊆ loopUndirectedEdges S) ∧
        (C ∈ 𝒞 ↔ (C ∩ loopUndirectedEdges S).Nonempty)) := by
  classical
  obtain ⟨w, hw, hSw⟩ := S.2
  have hU : loopUndirectedEdges S = walkEdgeFinset w := loopUndirectedEdges_eq_walkEdgeFinset hSw
  have hSE : ∀ e ∈ loopUndirectedEdges S, e ∈ G.edgeSet := fun e he ↦ by
    obtain ⟨d, _, rfl⟩ := (mem_loopUndirectedEdges_iff S e).mp he
    exact d.2.edge_mem
  have heven : ∀ v : V, Even ((loopUndirectedEdges S).filter (fun e ↦ G.Inc e v)).card := fun v ↦ by
    rw [hU]; exact closed_trail_even_inc hw v
  obtain ⟨𝒞, h𝒞_cyc, h𝒞_pw, h𝒞_uni⟩ := even_inc_decomp_cycles hSE heven
  refine ⟨𝒞, h𝒞_cyc, h𝒞_pw, h𝒞_uni, fun C hC ↦ ?_⟩
  have h1 : C ∈ 𝒞 → C ⊆ loopUndirectedEdges S := fun hCmem e he ↦ by
    rw [← h𝒞_uni]; exact Finset.mem_biUnion.mpr ⟨C, hCmem, he⟩
  have h2 : C ⊆ loopUndirectedEdges S → (C ∩ loopUndirectedEdges S).Nonempty := fun hsub ↦ by
    have hpos : 0 < C.card := lt_of_lt_of_le (by omega) (two_le_card_of_isCycleEdgeFinset hC)
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e, Finset.mem_inter.mpr ⟨he, hsub he⟩⟩
  have h3 : (C ∩ loopUndirectedEdges S).Nonempty → C ∈ 𝒞 := by
    rintro ⟨e, he⟩
    obtain ⟨heC, heU⟩ := Finset.mem_inter.mp he
    rw [← h𝒞_uni, Finset.mem_biUnion] at heU
    obtain ⟨C', hC'mem, heC'⟩ := heU
    have hEq : C = C' := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hG.disjoint_edges_of_ne_cycles hC (h𝒞_cyc C' hC'mem) hne) heC heC'
    exact hEq ▸ hC'mem
  exact ⟨⟨h1, fun hsub ↦ h3 (h2 hsub)⟩, ⟨fun hmem ↦ h2 (h1 hmem), h3⟩⟩

private lemma cactus_loop_cycle_step {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (S : OrientedLoopSpace G v₀) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hsub : walkEdgeFinset c ⊆ loopUndirectedEdges S)
    {d₁ d₂ : OrientedEdge G}
    (hd₁ : d₁ ∈ walkOrientedEdges c) (hd₂ : d₂ ∈ walkOrientedEdges c)
    (hmid : d₁.1.2.2 = d₂.1.2.1) (hne : d₁.1.1 ≠ d₂.1.1) :
    d₁ ∈ S.1 ↔ d₂ ∈ S.1 := by
  classical
  let C := walkEdgeFinset c
  let x := d₁.1.2.2
  have he₁C : d₁.1.1 ∈ C := by
    dsimp only [C]; rw [← walkOrientedEdgeFinset_image_fst]
    exact Finset.mem_image.mpr ⟨d₁, (mem_walkOrientedEdgeFinset_iff c d₁).mpr hd₁, rfl⟩
  have he₂C : d₂.1.1 ∈ C := by
    dsimp only [C]; rw [← walkOrientedEdgeFinset_image_fst]
    exact Finset.mem_image.mpr ⟨d₂, (mem_walkOrientedEdgeFinset_iff c d₂).mpr hd₂, rfl⟩
  have hinc₁ : G.Inc d₁.1.1 x := d₁.2.inc_right
  have hinc₂ : G.Inc d₂.1.1 x := by dsimp only [x]; rw [hmid]; exact d₂.2.inc_left
  have hx_supp : x ∈ c.support :=
    c.mem_support_of_isLink_of_mem_edges d₁.2.symm (mem_walkEdgeFinset_iff.mp he₁C)
  let P : V → Prop := fun y ↦ ∃ p : G.Walk x y, ∀ e ∈ p.edges, e ∉ C
  have hP_supp : ∀ z ∈ c.support, P z ↔ z = x := fun z hz ↦
    ⟨fun ⟨p, hp⟩ ↦ cactus_avoid_cycle_inter_support hG hc hx_supp hz p hp,
     fun hzx ↦ by subst hzx; exact ⟨Graph.Walk.nil, fun _ he ↦ by simp at he⟩⟩
  have hP_nonC : ∀ d : OrientedEdge G, d.1.1 ∉ C → (P d.1.2.1 ↔ P d.1.2.2) := fun d hdnot ↦ by
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p.append (Graph.Walk.cons d.1.1 d.2 Graph.Walk.nil), fun e he ↦ ?_⟩
      simp only [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
        List.mem_append, List.mem_singleton] at he
      exact he.elim (hp e) (fun hEq ↦ hEq ▸ hdnot)
    · rintro ⟨p, hp⟩
      refine ⟨p.append (Graph.Walk.cons d.1.1 d.2.symm Graph.Walk.nil), fun e he ↦ ?_⟩
      simp only [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
        List.mem_append, List.mem_singleton] at he
      exact he.elim (hp e) (fun hEq ↦ hEq ▸ hdnot)
  obtain ⟨w, hw, hSw⟩ := S.2
  have hcut := walkOrientedEdgeFinset_cut_flow_closed hw P
  rw [hSw] at hcut
  have hcross_out : ∀ d ∈ S.1, (P d.1.2.1 ∧ ¬ P d.1.2.2) ↔ d = d₁.reverse ∨ d = d₂ := fun d _ ↦ by
    constructor
    · rintro ⟨hP1, hP2⟩
      have hdC : d.1.1 ∈ C := by
        by_contra hnot; exact hP2 ((hP_nonC d hnot).mp hP1)
      have h1supp : d.1.2.1 ∈ c.support :=
        c.mem_support_of_isLink_of_mem_edges d.2 (mem_walkEdgeFinset_iff.mp hdC)
      have hsrcx : d.1.2.1 = x := (hP_supp _ h1supp).mp hP1
      rcases cycle_inc_eq_or_eq hc he₁C he₂C hinc₁ hinc₂ hne d.1.1 hdC (hsrcx ▸ d.2.inc_left) with
        heq1 | heq2
      · rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq heq1 with hd_eq | hd_eq
        · rw [hd_eq] at hsrcx; exact absurd hsrcx d₁.2.ne
        · exact Or.inl hd_eq
      · rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq heq2 with hd_eq | hd_eq
        · exact Or.inr hd_eq
        · rw [hd_eq, OrientedEdge.reverse_val] at hsrcx
          exact absurd (hsrcx.trans hmid) d₂.2.ne.symm
    · rintro (hd_eq | hd_eq)
      · rw [hd_eq, OrientedEdge.reverse_val]
        have h2supp : d₁.1.2.1 ∈ c.support :=
          c.mem_support_of_isLink_of_mem_edges d₁.2 (mem_walkEdgeFinset_iff.mp he₁C)
        exact ⟨(hP_supp x hx_supp).mpr rfl, fun h ↦ d₁.2.ne ((hP_supp _ h2supp).mp h)⟩
      · rw [hd_eq]
        have h1supp : d₂.1.2.1 ∈ c.support :=
          c.mem_support_of_isLink_of_mem_edges d₂.2 (mem_walkEdgeFinset_iff.mp he₂C)
        have h2supp : d₂.1.2.2 ∈ c.support :=
          c.mem_support_of_isLink_of_mem_edges d₂.2.symm (mem_walkEdgeFinset_iff.mp he₂C)
        exact ⟨(hP_supp _ h1supp).mpr hmid.symm,
          fun h ↦ d₂.2.ne (hmid.symm.trans ((hP_supp _ h2supp).mp h).symm)⟩
  have hcross_in : ∀ d ∈ S.1, (¬ P d.1.2.1 ∧ P d.1.2.2) ↔ d = d₁ ∨ d = d₂.reverse := fun d _ ↦ by
    constructor
    · rintro ⟨hP1, hP2⟩
      have hdC : d.1.1 ∈ C := by
        by_contra hnot; exact hP1 ((hP_nonC d hnot).mpr hP2)
      have h2supp : d.1.2.2 ∈ c.support :=
        c.mem_support_of_isLink_of_mem_edges d.2.symm (mem_walkEdgeFinset_iff.mp hdC)
      have hdstx : d.1.2.2 = x := (hP_supp _ h2supp).mp hP2
      rcases cycle_inc_eq_or_eq hc he₁C he₂C hinc₁ hinc₂ hne d.1.1 hdC (hdstx ▸ d.2.inc_right) with
        heq1 | heq2
      · rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq heq1 with hd_eq | hd_eq
        · exact Or.inl hd_eq
        · rw [hd_eq, OrientedEdge.reverse_val] at hdstx; exact absurd hdstx d₁.2.ne
      · rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq heq2 with hd_eq | hd_eq
        · rw [hd_eq] at hdstx; exact absurd (hdstx.trans hmid) d₂.2.ne.symm
        · exact Or.inr hd_eq
    · rintro (hd_eq | hd_eq)
      · rw [hd_eq]
        have h1supp : d₁.1.2.1 ∈ c.support :=
          c.mem_support_of_isLink_of_mem_edges d₁.2 (mem_walkEdgeFinset_iff.mp he₁C)
        exact ⟨fun h ↦ d₁.2.ne ((hP_supp _ h1supp).mp h), (hP_supp x hx_supp).mpr rfl⟩
      · rw [hd_eq, OrientedEdge.reverse_val]
        have h1supp : d₂.1.2.2 ∈ c.support :=
          c.mem_support_of_isLink_of_mem_edges d₂.2.symm (mem_walkEdgeFinset_iff.mp he₂C)
        have h2supp : d₂.1.2.1 ∈ c.support :=
          c.mem_support_of_isLink_of_mem_edges d₂.2 (mem_walkEdgeFinset_iff.mp he₂C)
        exact ⟨fun h ↦ d₂.2.ne (hmid.symm.trans ((hP_supp _ h1supp).mp h).symm),
          (hP_supp _ h2supp).mpr hmid.symm⟩
  have hex1 : d₁ ∈ S.1 ∨ d₁.reverse ∈ S.1 := by
    obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S d₁.1.1).mp (hsub he₁C)
    rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq hde with rfl | rfl
    · exact Or.inl hdS
    · exact Or.inr hdS
  have hex2 : d₂ ∈ S.1 ∨ d₂.reverse ∈ S.1 := by
    obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S d₂.1.1).mp (hsub he₂C)
    rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq hde with rfl | rfl
    · exact Or.inl hdS
    · exact Or.inr hdS
  have hnot_both1 : ¬ (d₁ ∈ S.1 ∧ d₁.reverse ∈ S.1) := fun ⟨h1, h2⟩ ↦
    OrientedEdge.reverse_ne_self d₁ (loop_fst_injOn S h2 h1 rfl)
  have hnot_both2 : ¬ (d₂ ∈ S.1 ∧ d₂.reverse ∈ S.1) := fun ⟨h1, h2⟩ ↦
    OrientedEdge.reverse_ne_self d₂ (loop_fst_injOn S h2 h1 rfl)
  have hne_out : d₁.reverse ≠ d₂ := fun h ↦
    hne (by simpa using congrArg (fun d : OrientedEdge G ↦ d.1.1) h)
  have hne_in : d₁ ≠ d₂.reverse := fun h ↦
    hne (by simpa using congrArg (fun d : OrientedEdge G ↦ d.1.1) h)
  have hout_eq : S.1.filter (fun d ↦ P d.1.2.1 ∧ ¬ P d.1.2.2) =
      ({d₁.reverse, d₂} : Finset (OrientedEdge G)).filter (· ∈ S.1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hdS, hP⟩ ↦ ⟨(hcross_out d hdS).mp hP, hdS⟩,
      fun ⟨hd, hdS⟩ ↦ ⟨hdS, (hcross_out d hdS).mpr hd⟩⟩
  have hin_eq : S.1.filter (fun d ↦ ¬ P d.1.2.1 ∧ P d.1.2.2) =
      ({d₁, d₂.reverse} : Finset (OrientedEdge G)).filter (· ∈ S.1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hdS, hP⟩ ↦ ⟨(hcross_in d hdS).mp hP, hdS⟩,
      fun ⟨hd, hdS⟩ ↦ ⟨hdS, (hcross_in d hdS).mpr hd⟩⟩
  rw [hout_eq, hin_eq] at hcut
  rcases hex1 with h1 | h1r <;> rcases hex2 with h2 | h2r
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · have h1r_not : d₁.reverse ∉ S.1 := fun hm ↦ hnot_both1 ⟨h1, hm⟩
    have h2_not : d₂ ∉ S.1 := fun hm ↦ hnot_both2 ⟨hm, h2r⟩
    have h0 : ({d₁.reverse, d₂} : Finset (OrientedEdge G)).filter (· ∈ S.1) = ∅ := by
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    have h2c : ({d₁, d₂.reverse} : Finset (OrientedEdge G)).filter (· ∈ S.1) =
        {d₁, d₂.reverse} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [h0, h2c, Finset.card_empty, Finset.card_pair hne_in] at hcut
    omega
  · have h1_not : d₁ ∉ S.1 := fun hm ↦ hnot_both1 ⟨hm, h1r⟩
    have h2r_not : d₂.reverse ∉ S.1 := fun hm ↦ hnot_both2 ⟨h2, hm⟩
    have h2c : ({d₁.reverse, d₂} : Finset (OrientedEdge G)).filter (· ∈ S.1) =
        {d₁.reverse, d₂} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    have h0 : ({d₁, d₂.reverse} : Finset (OrientedEdge G)).filter (· ∈ S.1) = ∅ := by
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [h2c, h0, Finset.card_empty, Finset.card_pair hne_out] at hcut
    omega
  · have h1_not : d₁ ∉ S.1 := fun hm ↦ hnot_both1 ⟨hm, h1r⟩
    have h2_not : d₂ ∉ S.1 := fun hm ↦ hnot_both2 ⟨hm, h2r⟩
    exact ⟨fun hm ↦ absurd hm h1_not, fun hm ↦ absurd hm h2_not⟩

/-- **Cactus Cycle-Orientation Rigidity**: in a loopless cactus graph, for any oriented loop
`S : OrientedLoopSpace G v₀` and any cycle `c`, the restriction of `S` to the edges of `c` is
either empty, all of `walkOrientedEdgeFinset c`, or all of `walkOrientedEdgeFinset c.reverse`. -/
theorem cactus_loop_cycle_orientation {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (S : OrientedLoopSpace G v₀) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c) = ∅ ∨
    S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c) = walkOrientedEdgeFinset c ∨
    S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c) = walkOrientedEdgeFinset c.reverse := by
  have hC : IsCycleEdgeFinset G (walkEdgeFinset c) :=
    isCycleEdgeFinset_iff.mpr ⟨u, start_mem_vertexSet_of_isCycle hc, c, hc, rfl⟩
  obtain ⟨𝒞, _, _, _, hiff⟩ := cactus_loop_cycle_decomp hG S
  by_cases hsub : walkEdgeFinset c ⊆ loopUndirectedEdges S
  · right
    have hcard_filt : (S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c)).card =
        (walkEdgeFinset c).card := by
      have himg : (S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c)).image
          (fun d : OrientedEdge G ↦ d.1.1) = walkEdgeFinset c := by
        ext e; simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨d, ⟨_, he⟩, rfl⟩; exact he
        · intro he
          obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S e).mp (hsub he)
          exact ⟨d, ⟨hdS, hde.symm ▸ he⟩, hde⟩
      calc (S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c)).card
          = ((S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c)).image
              (fun d : OrientedEdge G ↦ d.1.1)).card :=
            (Finset.card_image_of_injOn
              ((loop_fst_injOn S).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
        _ = (walkEdgeFinset c).card := by rw [himg]
    have hcons_ex : ∃ (d₀ : OrientedEdge G) (l : List (OrientedEdge G)),
        walkOrientedEdges c = d₀ :: l := by
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ y _ e₀ h₀ p₀ => exact ⟨⟨(e₀, u, y), h₀⟩, walkOrientedEdges p₀, rfl⟩
    obtain ⟨d₀, l, hcons⟩ := hcons_ex
    have he₀ : d₀.1.1 ∈ walkEdgeFinset c := by
      rw [← walkOrientedEdgeFinset_image_fst]
      exact Finset.mem_image.mpr ⟨d₀, (mem_walkOrientedEdgeFinset_iff c d₀).mpr (by simp [hcons]),
        rfl⟩
    have hex0 : d₀ ∈ S.1 ∨ d₀.reverse ∈ S.1 := by
      obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S d₀.1.1).mp (hsub he₀)
      rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq (d₁ := d) (d₂ := d₀) hde with rfl | rfl
      · exact Or.inl hdS
      · exact Or.inr hdS
    have hnd : c.edges.Nodup := (Graph.Walk.isTrail_def c).mp hc.isTrail
    rcases hex0 with hd0S | hd0rS
    · left
      have hall : ∀ d ∈ walkOrientedEdges c, d ∈ S.1 :=
        walkOrientedEdges_all_of_first c (· ∈ S.1)
          (fun d₁ d₂ h1 h2 hmid hne ↦
            (cactus_loop_cycle_step hG S hc hsub h1 h2 hmid hne).mp)
          hnd hcons hd0S
      have hsub_fwd : walkOrientedEdgeFinset c ⊆
          S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c) := fun d hd ↦ by
        rw [mem_walkOrientedEdgeFinset_iff] at hd
        refine Finset.mem_filter.mpr ⟨hall d hd, ?_⟩
        rw [← walkOrientedEdgeFinset_image_fst]
        exact Finset.mem_image.mpr ⟨d, (mem_walkOrientedEdgeFinset_iff c d).mpr hd, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hsub_fwd
        (by rw [hcard_filt, card_walkOrientedEdgeFinset_of_isTrail hc.isTrail])).symm
    · right
      have hall : ∀ d ∈ walkOrientedEdges c, d.reverse ∈ S.1 := by
        refine walkOrientedEdges_all_of_first c (fun d ↦ d.reverse ∈ S.1) ?_ hnd hcons hd0rS
        intro d₁ d₂ h1 h2 hmid hne h1r
        have h1not : d₁ ∉ S.1 := fun h1in ↦
          OrientedEdge.reverse_ne_self d₁ (loop_fst_injOn S h1r h1in rfl)
        have h2not : d₂ ∉ S.1 := fun h2in ↦
          h1not ((cactus_loop_cycle_step hG S hc hsub h1 h2 hmid hne).mpr h2in)
        have he₂ : d₂.1.1 ∈ walkEdgeFinset c := by
          rw [← walkOrientedEdgeFinset_image_fst]
          exact Finset.mem_image.mpr ⟨d₂, (mem_walkOrientedEdgeFinset_iff c d₂).mpr h2, rfl⟩
        obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S d₂.1.1).mp (hsub he₂)
        rcases OrientedEdge.eq_or_eq_reverse_of_fst_eq (d₁ := d) (d₂ := d₂) hde with rfl | rfl
        · exact absurd hdS h2not
        · exact hdS
      have hsub_bwd : walkOrientedEdgeFinset c.reverse ⊆
          S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c) := fun d hd ↦ by
        rw [walkOrientedEdgeFinset_reverse, Finset.mem_image] at hd
        obtain ⟨d', hd', rfl⟩ := hd
        rw [mem_walkOrientedEdgeFinset_iff] at hd'
        refine Finset.mem_filter.mpr ⟨hall d' hd', ?_⟩
        rw [OrientedEdge.reverse_val, ← walkOrientedEdgeFinset_image_fst]
        exact Finset.mem_image.mpr ⟨d', (mem_walkOrientedEdgeFinset_iff c d').mpr hd', rfl⟩
      have hcard_rev : (walkOrientedEdgeFinset c.reverse).card = (walkEdgeFinset c).card := by
        rw [walkOrientedEdgeFinset_reverse,
          Finset.card_image_of_injective _ OrientedEdge.reverse_injective,
          card_walkOrientedEdgeFinset_of_isTrail hc.isTrail]
      exact (Finset.eq_of_subset_of_card_le hsub_bwd (by rw [hcard_filt, hcard_rev])).symm
  · left
    have hnot_inter : ¬ (walkEdgeFinset c ∩ loopUndirectedEdges S).Nonempty := fun hne ↦
      hsub ((hiff _ hC).1.mp ((hiff _ hC).2.mpr hne))
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨hdS, hdC⟩ := Finset.mem_filter.mp hd
    exact hnot_inter ⟨d.1.1, Finset.mem_inter.mpr
      ⟨hdC, (mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, hdS, rfl⟩⟩⟩

/-- In a loopless cactus graph, if two oriented loops `S, T` disagree on the restriction to any
cycle `C`, then `C.card ≤ (S.1 ∆ T.1).card`. -/
theorem cactus_loop_symmDiff_ge_of_disagree_cycle {G : Graph V E} [G.Loopless]
    (hG : IsCactusGraph G) {v₀ : V} (S T : OrientedLoopSpace G v₀) {C : Finset E}
    (hC : IsCycleEdgeFinset G C)
    (hne : S.1.filter (fun d ↦ d.1.1 ∈ C) ≠ T.1.filter (fun d ↦ d.1.1 ∈ C)) :
    C.card ≤ (S.1 ∆ T.1).card := by
  obtain ⟨u, _, c, hc, rfl⟩ := isCycleEdgeFinset_iff.mp hC
  have hsub : (S.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c)) ∆
      (T.1.filter (fun d ↦ d.1.1 ∈ walkEdgeFinset c)) ⊆ S.1 ∆ T.1 := by
    intro d hd
    rw [Finset.mem_symmDiff] at hd ⊢
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hdS, hdC⟩ := Finset.mem_filter.mp h1
      exact Or.inl ⟨hdS, fun hdT ↦ h2 (Finset.mem_filter.mpr ⟨hdT, hdC⟩)⟩
    · obtain ⟨hdT, hdC⟩ := Finset.mem_filter.mp h1
      exact Or.inr ⟨hdT, fun hdS ↦ h2 (Finset.mem_filter.mpr ⟨hdS, hdC⟩)⟩
  have hle := Finset.card_le_card hsub
  have hcf : (walkOrientedEdgeFinset c).card = (walkEdgeFinset c).card :=
    card_walkOrientedEdgeFinset_of_isTrail hc.isTrail
  have hcb : (walkOrientedEdgeFinset c.reverse).card = (walkEdgeFinset c).card := by
    rw [walkOrientedEdgeFinset_reverse,
      Finset.card_image_of_injective _ OrientedEdge.reverse_injective, hcf]
  have hdisj := disjoint_walkOrientedEdgeFinset_reverse_of_isTrail hc.isTrail
  have hsd_opp : (walkOrientedEdgeFinset c ∆ walkOrientedEdgeFinset c.reverse).card =
      2 * (walkEdgeFinset c).card := by
    rw [symmDiff_def, Finset.sdiff_eq_self_of_disjoint hdisj,
      Finset.sdiff_eq_self_of_disjoint hdisj.symm, Finset.card_union_of_disjoint hdisj, hcf, hcb]
    omega
  rcases cactus_loop_cycle_orientation hG S hc with hS | hS | hS <;>
    rcases cactus_loop_cycle_orientation hG T hc with hT | hT | hT <;>
    rw [hS, hT] at hne hle
  · exact absurd rfl hne
  · rw [Finset.bot_eq_empty.symm, bot_symmDiff, hcf] at hle; exact hle
  · rw [Finset.bot_eq_empty.symm, bot_symmDiff, hcb] at hle; exact hle
  · rw [Finset.bot_eq_empty.symm, symmDiff_bot, hcf] at hle; exact hle
  · exact absurd rfl hne
  · rw [hsd_opp] at hle; omega
  · rw [Finset.bot_eq_empty.symm, symmDiff_bot, hcb] at hle; exact hle
  · rw [symmDiff_comm, hsd_opp] at hle; omega
  · exact absurd rfl hne

/-- A loop `S : OrientedLoopSpace G v₀` *touches* a cycle `C` at a vertex if `C` shares a vertex
with `S` (either the basepoint `v₀` or an endpoint of some edge of `S`), matching Section 7,
Remark 2 ("we have to take into account also cycles that have only a common vertex with a
path"). -/
def loopTouchesCycle (G : Graph V E) (v₀ : V) (S : OrientedLoopSpace G v₀) (C : Finset E) : Prop :=
  ∃ v ∈ G.vertexSet, (∃ e ∈ C, G.Inc e v) ∧ (v = v₀ ∨ ∃ d ∈ S.1, G.Inc d.1.1 v)

theorem loopTouchesCycle_def (G : Graph V E) (v₀ : V) (S : OrientedLoopSpace G v₀) (C : Finset E) :
    loopTouchesCycle G v₀ S C =
      (∃ v ∈ G.vertexSet, (∃ e ∈ C, G.Inc e v) ∧ (v = v₀ ∨ ∃ d ∈ S.1, G.Inc d.1.1 v)) := by rfl

@[simp] theorem loopTouchesCycle_iff {G : Graph V E} {v₀ : V} {S : OrientedLoopSpace G v₀}
    {C : Finset E} :
    loopTouchesCycle G v₀ S C ↔
      ∃ v ∈ G.vertexSet, (∃ e ∈ C, G.Inc e v) ∧ (v = v₀ ∨ ∃ d ∈ S.1, G.Inc d.1.1 v) := by rfl

/-- Any cycle whose edges are contained in `loopUndirectedEdges S` automatically touches `S`. -/
theorem loopTouchesCycle_of_subset {G : Graph V E} [G.Loopless] {v₀ : V}
    {S : OrientedLoopSpace G v₀} {C : Finset E} (hC : IsCycleEdgeFinset G C)
    (hsub : C ⊆ loopUndirectedEdges S) :
    loopTouchesCycle G v₀ S C := by
  have hpos : 0 < C.card := lt_of_lt_of_le (by omega) (two_le_card_of_isCycleEdgeFinset hC)
  obtain ⟨e, heC⟩ := Finset.card_pos.mp hpos
  obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S e).mp (hsub heC)
  exact ⟨d.1.2.1, d.2.left_mem, ⟨e, heC, hde ▸ d.2.inc_left⟩, Or.inr ⟨d, hdS, d.2.inc_left⟩⟩

/-- Helper: reachability from `v₀` along edges of `S` to any vertex touched by `S`. -/
theorem exists_walk_in_loop_of_touched {G : Graph V E} {v₀ : V} (S : OrientedLoopSpace G v₀)
    {v : V} (hv : v = v₀ ∨ ∃ d ∈ S.1, G.Inc d.1.1 v) :
    ∃ p : G.Walk v₀ v, ∀ e ∈ p.edges, e ∈ loopUndirectedEdges S := by
  rcases hv with rfl | ⟨d, hdS, hinc⟩
  · exact ⟨Graph.Walk.nil, fun _ he ↦ by simp at he⟩
  · obtain ⟨w, _, hSw⟩ := S.2
    have hew : d.1.1 ∈ w.edges := by
      rw [← mem_walkEdgeFinset_iff, ← walkOrientedEdgeFinset_image_fst, hSw]
      exact Finset.mem_image.mpr ⟨d, hdS, rfl⟩
    have hvsupp : v ∈ w.support := w.mem_support_of_isLink_of_mem_edges hinc.isLink_other hew
    refine ⟨w.takeUntil v hvsupp, fun e he ↦ ?_⟩
    rw [loopUndirectedEdges_eq_walkEdgeFinset hSw, mem_walkEdgeFinset_iff]
    exact w.edges_takeUntil_subset_edges hvsupp he

end Decidable
end CactusLoopStructure

end Papers.arxiv_2511_15855
