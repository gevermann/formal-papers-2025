module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.Spanner.WeightedExt
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Composite Distance Minimization and Vertex Discarding for Minimum Weight Cycles

This module formalizes Section 1 (`\label{sec:intro_framework}` and
`\label{subsec:composite_distance}`) of H. Shakeri, T. Amtoft, B. Moradi-Jamei, N. Albin, and
P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum Weight Cycles in Mining Cyclic Graph
Topologies* (`arXiv:2512.01049v1`).

## Main declarations

- Canonical simple cycles `SimpleGraph.SimpleCycle` (from
  `PaperLib.Combinatorics.GraphCurvature.SimpleCycle`), vertex sets `cycleVertices` /
  `cycleFinset`, and edge-weight length `cycleLength`.
- Shortest-path distance `distTop` (with `⊤` when unreachable) and `weightedDist_eq_sInf_isPath`.
- `IsMWC`, `mwcLength`, `exists_isMWC`: Minimum Weight Cycles (MWCs), the global MWC length
  $\min_{c \in \mathscr{C}} \ell(c)$, and existence of an MWC on finite non-acyclic weighted graphs.
- `distToCycle`, `distToCycleTop`, `compositeDistToCycle`, `compositeDistToCycleTop`,
  `compositeDist`, `compositeDistTop`: Definition 1, giving
  the distance $d(x, c) = \min_{y \in \mathrm{vertices}(c)} d(x, y)$, the composite distance
  $d^+(x, c) = d(x, c) + \ell(c)$, and the minimum composite distance
  $d^+(x) = \min_{c \in \mathscr{C}} d^+(x, c)$.
- `thm_minmin_equiv`, `thm_minmin_equiv_real`, `mwcLength_eq_sInf_compositeDistTop`,
  `mwcLength_eq_sInf_compositeDist`: Theorem 1 and Equation (4).
- `thm_exclude_vertices`, `thm_exclude_vertices_of_connected`: Theorem 2, the vertex discarding
  criterion.
-/

public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

variable {V : Type*}

/-! ### Simple Cycles, Path Lengths, and Shortest-Path Distances -/

/-- A simple graph $G$ is non-acyclic if and only if its family $\mathscr{C}$ of simple cycles
`SimpleGraph.SimpleCycle G` is nonempty. -/
theorem nonempty_simpleCycle_iff_not_isAcyclic {G : SimpleGraph V} :
    Nonempty (SimpleGraph.SimpleCycle G) ↔ ¬ G.IsAcyclic := by
  constructor
  · rintro ⟨c⟩ hacyc
    obtain ⟨_, w, hw, _⟩ := c.exists_ofWalk_eq
    exact hacyc w hw
  · intro h
    rw [IsAcyclic] at h
    push Not at h
    rcases h with ⟨_, w, hw⟩
    exact ⟨SimpleGraph.SimpleCycle.ofWalk w hw⟩

/-- The set of vertices $\mathrm{vertices}(c)$ visited by a simple cycle $c \in \mathscr{C}$
(Section 1, p. 1). -/
def cycleVertices {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) : Set V :=
  {v : V | ∃ e ∈ c.edges, v ∈ e}

lemma cycleVertices_def {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) :
    cycleVertices c = {v : V | ∃ e ∈ c.edges, v ∈ e} := by
  unfold cycleVertices; rfl

@[simp]
lemma mem_cycleVertices_iff {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) (v : V) :
    v ∈ cycleVertices c ↔ ∃ e ∈ c.edges, v ∈ e := by
  rw [cycleVertices_def]; rfl

private lemma mem_support_iff_exists_mem_edges_of_not_nil {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬ p.Nil) (x : V) :
    x ∈ p.support ↔ ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons a b c _ q ih =>
    constructor
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hq
      · exact ⟨s(x, b), by simp, Sym2.mem_mk_left x b⟩
      · cases q with
        | nil =>
          exact ⟨s(a, b), by simp, (List.mem_singleton.mp hq) ▸ Sym2.mem_mk_right a b⟩
        | cons _ _ =>
          obtain ⟨e, he, hxe⟩ := (ih (by simp)).mp hq
          exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩
    · rintro ⟨e, he, hxe⟩
      rcases List.mem_cons.mp he with rfl | hq
      · rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
      · cases q with
        | nil => simp at hq
        | cons _ _ => exact List.mem_cons_of_mem _ ((ih (by simp)).mpr ⟨e, hq, hxe⟩)

/-- For any walk representation `SimpleCycle.ofWalk p hp`, `cycleVertices` coincides with
`p.support`. -/
theorem mem_cycleVertices_ofWalk_iff {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (v : V) :
    v ∈ cycleVertices (SimpleGraph.SimpleCycle.ofWalk p hp) ↔ v ∈ p.support := by
  simp only [mem_cycleVertices_iff, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
  exact (mem_support_iff_exists_mem_edges_of_not_nil p hp.not_nil v).symm

/-- Every simple cycle `c` has at least one vertex in `cycleVertices c`. -/
theorem cycleVertices_nonempty {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) :
    (cycleVertices c).Nonempty := by
  obtain ⟨u, w, hw, rfl⟩ := c.exists_ofWalk_eq
  exact ⟨u, (mem_cycleVertices_ofWalk_iff w hw u).mpr (Walk.start_mem_support w)⟩

/-- Every simple cycle has a finite vertex set. -/
theorem cycleVertices_finite {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) :
    (cycleVertices c).Finite := by
  obtain ⟨u, w, hw, rfl⟩ := c.exists_ofWalk_eq
  have hsub : cycleVertices (SimpleGraph.SimpleCycle.ofWalk w hw) ⊆ {v : V | v ∈ w.support} :=
    fun v hv ↦ (mem_cycleVertices_ofWalk_iff w hw v).mp hv
  exact w.support.finite_toSet.subset hsub

/-- Any two vertices on a simple cycle are mutually reachable in $G$. -/
theorem cycleVertices_reachable {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G)
    {u v : V} (hu : u ∈ cycleVertices c) (hv : v ∈ cycleVertices c) :
    G.Reachable u v := by
  classical
  obtain ⟨r, w, hw, rfl⟩ := c.exists_ofWalk_eq
  rw [mem_cycleVertices_ofWalk_iff w hw] at hu hv
  exact (G.reachable_comm.mp ⟨w.takeUntil u hu⟩).trans ⟨w.takeUntil v hv⟩

/-- The finite set of vertices visited by a simple cycle $c \in \mathscr{C}$. -/
def cycleFinset [DecidableEq V] {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) : Finset V :=
  c.edges.biUnion Sym2.toFinset

lemma cycleFinset_def [DecidableEq V] {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) :
    cycleFinset c = c.edges.biUnion Sym2.toFinset := by
  unfold cycleFinset; rfl

@[simp]
lemma mem_cycleFinset_iff [DecidableEq V] {G : SimpleGraph V}
    (c : SimpleGraph.SimpleCycle G) (v : V) :
    v ∈ cycleFinset c ↔ v ∈ cycleVertices c := by
  simp [cycleFinset_def, cycleVertices_def]

@[simp]
lemma coe_cycleFinset [DecidableEq V] {G : SimpleGraph V} (c : SimpleGraph.SimpleCycle G) :
    (cycleFinset c : Set V) = cycleVertices c := by
  ext v
  simp

/-- The vertex `Finset` of any simple cycle is nonempty. -/
theorem cycleFinset_nonempty [DecidableEq V] {G : SimpleGraph V}
    (c : SimpleGraph.SimpleCycle G) : (cycleFinset c).Nonempty := by
  obtain ⟨v, hv⟩ := cycleVertices_nonempty c
  exact ⟨v, (mem_cycleFinset_iff c v).mpr hv⟩

/-- Equation (1): the weighted length
$\ell(c) := \sum_{i=1}^r w(v_{i-1}, v_i) = \sum_{e \in c.\mathrm{edges}} w(e)$ of a simple cycle
$c \in \mathscr{C}$. -/
noncomputable def cycleLength {G : SimpleGraph V} (w : V → V → ℝ)
    (c : SimpleGraph.SimpleCycle G) : ℝ :=
  ∑ e ∈ c.edges, SimpleGraph.sym2EdgeWeight w e

lemma cycleLength_def {G : SimpleGraph V} (w : V → V → ℝ) (c : SimpleGraph.SimpleCycle G) :
    cycleLength w c = ∑ e ∈ c.edges, SimpleGraph.sym2EdgeWeight w e := by
  unfold cycleLength; rfl

/-- For symmetric edge weights `w`, the weighted length of `SimpleCycle.ofWalk p hp` equals the
walk weight `p.weight w`. -/
theorem cycleLength_ofWalk {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ a b, w a b = w b a) {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    cycleLength w (SimpleGraph.SimpleCycle.ofWalk p hp) = p.weight w := by
  classical
  rw [cycleLength_def, SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset p hp]
  exact hp.isTrail.sum_toFinset_edges_sym2EdgeWeight hw_symm

/-- Under nonnegative symmetric edge weights (or `G.IsPosEdgeWeight`), every simple cycle has
nonnegative length $\ell(c) \ge 0$. -/
theorem cycleLength_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (c : SimpleGraph.SimpleCycle G) :
    0 ≤ cycleLength w c := by
  rw [cycleLength_def]
  refine Finset.sum_nonneg fun e he ↦ ?_
  have heG : e ∈ G.edgeSet := c.edges_subset_edgeSet he
  rw [← Quot.out_eq e, G.mem_edgeSet] at heG
  rw [SimpleGraph.sym2EdgeWeight_def]
  exact hw_nn heG

/-- Under strictly positive edge weights on $G$, every simple cycle has strictly positive length
$\ell(c) > 0$. -/
theorem cycleLength_pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y) (c : SimpleGraph.SimpleCycle G) :
    0 < cycleLength w c := by
  rw [cycleLength_def]
  have hne : c.edges.Nonempty := by
    have h3 : 3 ≤ c.edges.card := c.three_le_length
    exact Finset.card_pos.mp (by omega)
  refine Finset.sum_pos (fun e he ↦ ?_) hne
  have heG : e ∈ G.edgeSet := c.edges_subset_edgeSet he
  rw [← Quot.out_eq e, G.mem_edgeSet] at heG
  rw [SimpleGraph.sym2EdgeWeight_def]
  exact hw heG

/-- On a graph with nonnegative edge weights, the shortest-path distance `G.weightedDist w x y`
equals the infimum of `p.weight w` over all simple paths `p : G.Walk x y` (`p.IsPath`), matching
Section 1's definition of $d(x, y)$. -/
theorem weightedDist_eq_sInf_isPath {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (x y : V) :
    G.weightedDist w x y = sInf {r : ℝ | ∃ p : G.Walk x y, p.IsPath ∧ p.weight w = r} := by
  classical
  by_cases hreach : G.Reachable x y
  · obtain ⟨p₀⟩ := hreach
    have hne : {r : ℝ | ∃ p : G.Walk x y, p.IsPath ∧ p.weight w = r}.Nonempty :=
      ⟨p₀.bypass.weight w, p₀.bypass, p₀.bypass_isPath, rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ p : G.Walk x y, p.IsPath ∧ p.weight w = r} :=
      ⟨0, by rintro _ ⟨p, _, rfl⟩; exact p.weight_nonneg hw⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf hne ?_
      rintro _ ⟨p, _, rfl⟩
      exact G.weightedDist_le_weight hw p
    · refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact (csInf_le hbdd ⟨p.bypass, p.bypass_isPath, rfl⟩).trans (p.weight_bypass_le hw)
  · have h₁ : {r : ℝ | ∃ p : G.Walk x y, p.weight w = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hreach ⟨p⟩
    have h₂ : {r : ℝ | ∃ p : G.Walk x y, p.IsPath ∧ p.weight w = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hreach ⟨p⟩
    rw [SimpleGraph.weightedDist_def, h₁, h₂]

/-- Extended-real shortest-path distance $d(x, y) \in \mathbb{R} \cup \{\infty\}$ (Section 1,
line 85): equals `↑(G.weightedDist w x y)` when $x$ and $y$ are reachable in $G$, and `⊤` ($\infty$)
when no path exists. -/
noncomputable def distTop (G : SimpleGraph V) (w : V → V → ℝ) (x y : V) : WithTop ℝ := by
  classical
  exact if G.Reachable x y then ↑(G.weightedDist w x y) else ⊤

lemma distTop_def (G : SimpleGraph V) (w : V → V → ℝ) (x y : V) :
    distTop G w x y =
      @ite (WithTop ℝ) (G.Reachable x y) (Classical.propDecidable _)
        ↑(G.weightedDist w x y) ⊤ := by
  unfold distTop; rfl

lemma distTop_of_reachable {G : SimpleGraph V} (w : V → V → ℝ) {x y : V}
    (h : G.Reachable x y) : distTop G w x y = ↑(G.weightedDist w x y) := by
  classical
  simp [distTop, h]

lemma distTop_of_not_reachable {G : SimpleGraph V} (w : V → V → ℝ) {x y : V}
    (h : ¬ G.Reachable x y) : distTop G w x y = ⊤ := by
  classical
  simp [distTop, h]

theorem distTop_ne_top_iff {G : SimpleGraph V} (w : V → V → ℝ) {x y : V} :
    distTop G w x y ≠ ⊤ ↔ G.Reachable x y := by
  classical
  by_cases h : G.Reachable x y
  · simp [distTop_of_reachable w h, h]
  · simp [distTop_of_not_reachable w h, h]

theorem distTop_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x y : V) :
    (0 : WithTop ℝ) ≤ distTop G w x y := by
  classical
  by_cases h : G.Reachable x y
  · rw [distTop_of_reachable w h, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact G.weightedDist_nonneg hw x y
  · rw [distTop_of_not_reachable w h]
    exact le_top

@[simp]
theorem distTop_self {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) :
    distTop G w x x = 0 := by
  rw [distTop_of_reachable w (Reachable.refl x), G.weightedDist_self hw x]
  rfl

theorem distTop_symm {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ a b, w a b = w b a) (x y : V) :
    distTop G w x y = distTop G w y x := by
  by_cases h : G.Reachable x y
  · rw [distTop_of_reachable w h, distTop_of_reachable w h.symm, G.weightedDist_symm hw x y]
  · rw [distTop_of_not_reachable w h, distTop_of_not_reachable w (fun h' ↦ h h'.symm)]

theorem distTop_le_weight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {x y : V} (p : G.Walk x y) :
    distTop G w x y ≤ ↑(p.weight w) := by
  rw [distTop_of_reachable w ⟨p⟩, WithTop.coe_le_coe]
  exact G.weightedDist_le_weight hw p

theorem distTop_triangle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x y z : V) :
    distTop G w x z ≤ distTop G w x y + distTop G w y z := by
  by_cases hxy : G.Reachable x y
  · by_cases hyz : G.Reachable y z
    · rw [distTop_of_reachable w hxy, distTop_of_reachable w hyz,
        distTop_of_reachable w (hxy.trans hyz), ← WithTop.coe_add, WithTop.coe_le_coe]
      exact hxy.weightedDist_triangle hyz hw
    · rw [distTop_of_not_reachable w hyz, WithTop.add_top]
      exact le_top
  · rw [distTop_of_not_reachable w hxy, WithTop.top_add]
    exact le_top

theorem distTop_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v) (x y : V) :
    distTop G w x y = 0 ↔ x = y := by
  have hw_nn : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v := fun _ _ h ↦ (hw h).le
  constructor
  · intro h0
    have hreach : G.Reachable x y := (distTop_ne_top_iff w).mp (by simp [h0])
    rw [distTop_of_reachable w hreach, ← WithTop.coe_zero, WithTop.coe_inj] at h0
    by_contra hne
    have hpos_nbr : ∃ m : ℝ, 0 < m ∧ ∀ z, G.Adj x z → m ≤ w x z := by
      have hne_nbr : (G.neighborFinset x).Nonempty := by
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact (hne rfl).elim
        | cons hadj _ => exact ⟨_, (G.mem_neighborFinset x _).mpr hadj⟩
      obtain ⟨z₀, hz₀, hmin⟩ :=
        Finset.exists_min_image (G.neighborFinset x) (fun z ↦ w x z) hne_nbr
      refine ⟨w x z₀, hw ((G.mem_neighborFinset x z₀).mp hz₀), fun z hz ↦ ?_⟩
      exact hmin z ((G.mem_neighborFinset x z).mpr hz)
    obtain ⟨m, hm_pos, hm_le⟩ := hpos_nbr
    have hle : m ≤ G.weightedDist w x y := by
      obtain ⟨p₀⟩ := hreach
      refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      cases p with
      | nil => exact (hne rfl).elim
      | cons hadj q =>
        rw [Walk.weight_cons]
        linarith [hm_le _ hadj, q.weight_nonneg hw_nn]
    linarith
  · rintro rfl
    exact distTop_self hw_nn x

/-! ### Minimum Weight Cycles (MWC) and Finiteness of Cycle Lengths -/

/-- A simple cycle $c^* \in \mathscr{C}$ is a Minimum Weight Cycle (MWC) in $(G, w)$ if
$\ell(c^*) \le \ell(c)$ for all simple cycles $c \in \mathscr{C}$ (Section 1, p. 1). -/
def IsMWC (G : SimpleGraph V) (w : V → V → ℝ) (c : SimpleGraph.SimpleCycle G) : Prop :=
  ∀ c' : SimpleGraph.SimpleCycle G, cycleLength w c ≤ cycleLength w c'

lemma isMWC_def (G : SimpleGraph V) (w : V → V → ℝ) (c : SimpleGraph.SimpleCycle G) :
    IsMWC G w c = ∀ c' : SimpleGraph.SimpleCycle G, cycleLength w c ≤ cycleLength w c' := by
  unfold IsMWC; rfl

lemma isMWC_iff (G : SimpleGraph V) (w : V → V → ℝ) (c : SimpleGraph.SimpleCycle G) :
    IsMWC G w c ↔ ∀ c' : SimpleGraph.SimpleCycle G, cycleLength w c ≤ cycleLength w c' := by
  rw [isMWC_def]

/-- The Minimum Weight Cycle length (weighted girth) $\min_{c \in \mathscr{C}} \ell(c)$ of
$(G, w)$. -/
noncomputable def mwcLength (G : SimpleGraph V) (w : V → V → ℝ) : ℝ :=
  sInf (Set.range (cycleLength w : SimpleGraph.SimpleCycle G → ℝ))

lemma mwcLength_def (G : SimpleGraph V) (w : V → V → ℝ) :
    mwcLength G w = sInf (Set.range (cycleLength w : SimpleGraph.SimpleCycle G → ℝ)) := by
  unfold mwcLength; rfl

private lemma bddBelow_range_cycleLength {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    BddBelow (Set.range (cycleLength w : SimpleGraph.SimpleCycle G → ℝ)) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact cycleLength_nonneg hw c⟩

/-- The MWC length is a lower bound on the length of every simple cycle in $G$. -/
theorem mwcLength_le_length {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (c : SimpleGraph.SimpleCycle G) :
    mwcLength G w ≤ cycleLength w c := by
  rw [mwcLength_def]
  exact csInf_le (bddBelow_range_cycleLength hw) ⟨c, rfl⟩

/-- Any two Minimum Weight Cycles have the exact same length. -/
theorem IsMWC.length_eq_length {G : SimpleGraph V} {w : V → V → ℝ}
    {c₁ c₂ : SimpleGraph.SimpleCycle G} (h₁ : IsMWC G w c₁) (h₂ : IsMWC G w c₂) :
    cycleLength w c₁ = cycleLength w c₂ :=
  le_antisymm (h₁ c₂) (h₂ c₁)

/-- If $c^*$ is a Minimum Weight Cycle, then $\ell(c^*) = \mathrm{mwcLength}(G, w)$. -/
theorem IsMWC.length_eq_mwcLength {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {c : SimpleGraph.SimpleCycle G}
    (hc : IsMWC G w c) :
    cycleLength w c = mwcLength G w := by
  refine le_antisymm ?_ (mwcLength_le_length hw c)
  rw [mwcLength_def]
  refine le_csInf ⟨cycleLength w c, c, rfl⟩ ?_
  rintro _ ⟨c', rfl⟩
  exact hc c'

/-- Under nonnegative edge weights, a simple cycle $c^*$ is an MWC if and only if
$\ell(c^*) = \mathrm{mwcLength}(G, w)$. -/
theorem isMWC_iff_length_eq_mwcLength {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (c : SimpleGraph.SimpleCycle G) :
    IsMWC G w c ↔ cycleLength w c = mwcLength G w := by
  constructor
  · exact fun hc ↦ hc.length_eq_mwcLength hw
  · intro heq c'
    rw [heq]
    exact mwcLength_le_length hw c'

/-- On a finite graph containing at least one cycle (`Nonempty (SimpleGraph.SimpleCycle G)`), there
exists a Minimum Weight Cycle $c^* \in \mathscr{C}$. -/
theorem exists_isMWC [Finite V] {G : SimpleGraph V} (hne : Nonempty (SimpleGraph.SimpleCycle G))
    (w : V → V → ℝ) :
    ∃ c : SimpleGraph.SimpleCycle G, IsMWC G w c := by
  classical
  let _ : Fintype (SimpleGraph.SimpleCycle G) := Fintype.ofFinite (SimpleGraph.SimpleCycle G)
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (SimpleGraph.SimpleCycle G)) (cycleLength w)
      ⟨hne.some, Finset.mem_univ hne.some⟩
  exact ⟨c, fun c' ↦ hc c' (Finset.mem_univ c')⟩

/-! ### Definition 1: Composite Distance -/

/-- Definition 1: the real-valued shortest-path distance
$d(x, c) = \min_{y \in \mathrm{vertices}(c)} d(x, y)$ from a vertex $x \in V$ to a simple cycle
$c \in \mathscr{C}$ (intended when $x$ can reach $c$; see `distToCycleTop` for the general
$\mathbb{R} \cup \{\infty\}$-valued version). -/
noncomputable def distToCycle (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) : ℝ :=
  sInf (G.weightedDist w x '' cycleVertices c)

lemma distToCycle_def (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    distToCycle G w x c = sInf (G.weightedDist w x '' cycleVertices c) := by
  unfold distToCycle; rfl

/-- Extended-real distance $d(x, c) = \min_{y \in \mathrm{vertices}(c)} d(x, y) \in
\mathbb{R} \cup \{\infty\}$ from vertex $x$ to cycle $c$, equal to `⊤` ($\infty$) when $x$
cannot reach any vertex of $c$. -/
noncomputable def distToCycleTop (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) : WithTop ℝ := by
  classical
  exact if ∃ y ∈ cycleVertices c, G.Reachable x y then ↑(distToCycle G w x c) else ⊤

lemma distToCycleTop_def (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    distToCycleTop G w x c =
      @ite (WithTop ℝ) (∃ y ∈ cycleVertices c, G.Reachable x y) (Classical.propDecidable _)
        ↑(distToCycle G w x c) ⊤ := by
  unfold distToCycleTop; rfl

lemma distToCycleTop_of_reachable {G : SimpleGraph V} (w : V → V → ℝ)
    {x : V} {c : SimpleGraph.SimpleCycle G} (h : ∃ y ∈ cycleVertices c, G.Reachable x y) :
    distToCycleTop G w x c = ↑(distToCycle G w x c) := by
  rw [distToCycleTop_def]; exact ite_eq_left h

lemma distToCycleTop_of_not_reachable {G : SimpleGraph V} (w : V → V → ℝ)
    {x : V} {c : SimpleGraph.SimpleCycle G} (h : ¬ ∃ y ∈ cycleVertices c, G.Reachable x y) :
    distToCycleTop G w x c = ⊤ := by
  rw [distToCycleTop_def]; exact ite_eq_right h

theorem distToCycleTop_ne_top_iff {G : SimpleGraph V} (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    distToCycleTop G w x c ≠ ⊤ ↔ ∃ y ∈ cycleVertices c, G.Reachable x y := by
  by_cases h : ∃ y ∈ cycleVertices c, G.Reachable x y
  · rw [distToCycleTop_of_reachable w h]
    exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_ne_top⟩
  · rw [distToCycleTop_of_not_reachable w h]
    exact ⟨fun ht ↦ absurd rfl ht, fun h' ↦ absurd h' h⟩

/-- If $x$ is reachable from some vertex of $c$, it is reachable from every vertex of $c$. -/
theorem reachable_of_mem_cycleVertices {G : SimpleGraph V} {x : V}
    {c : SimpleGraph.SimpleCycle G} (h : ∃ y ∈ cycleVertices c, G.Reachable x y)
    {z : V} (hz : z ∈ cycleVertices c) : G.Reachable x z := by
  obtain ⟨y, hy, hxy⟩ := h
  exact hxy.trans (cycleVertices_reachable c hy hz)

/-- The distance $d(x, c)$ is at most $d(x, y)$ for every vertex $y \in \mathrm{vertices}(c)$. -/
theorem distToCycle_le_of_mem {G : SimpleGraph V} (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) {y : V} (hy : y ∈ cycleVertices c) :
    distToCycle G w x c ≤ G.weightedDist w x y := by
  rw [distToCycle_def]
  exact csInf_le ((cycleVertices_finite c).image (G.weightedDist w x)).bddBelow ⟨y, hy, rfl⟩

/-- Since $\mathrm{vertices}(c)$ is finite and nonempty, the minimum in
$d(x, c) = \min_{y \in \mathrm{vertices}(c)} d(x, y)$ is attained at some vertex
$y \in \mathrm{vertices}(c)$. -/
theorem exists_mem_cycleVertices_weightedDist_eq_distToCycle {G : SimpleGraph V}
    (w : V → V → ℝ) (x : V) (c : SimpleGraph.SimpleCycle G) :
    ∃ y ∈ cycleVertices c, G.weightedDist w x y = distToCycle G w x c := by
  rw [distToCycle_def]
  have hfin : (G.weightedDist w x '' cycleVertices c).Finite :=
    (cycleVertices_finite c).image (G.weightedDist w x)
  have hne : (G.weightedDist w x '' cycleVertices c).Nonempty :=
    (cycleVertices_nonempty c).image (G.weightedDist w x)
  exact hne.csInf_mem hfin

/-- Extended-real version: $d(x, c) \le d(x, y)$ for every $y \in \mathrm{vertices}(c)$. -/
theorem distToCycleTop_le_of_mem {G : SimpleGraph V} (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) {y : V} (hy : y ∈ cycleVertices c) :
    distToCycleTop G w x c ≤ distTop G w x y := by
  by_cases hreach : G.Reachable x y
  · have hrc : ∃ z ∈ cycleVertices c, G.Reachable x z := ⟨y, hy, hreach⟩
    rw [distToCycleTop_of_reachable w hrc, distTop_of_reachable w hreach, WithTop.coe_le_coe]
    exact distToCycle_le_of_mem w x c hy
  · rw [distTop_of_not_reachable w hreach]
    exact le_top

/-- Extended-real attainment: $d(x, c) = d(x, y)$ for some vertex $y \in \mathrm{vertices}(c)$. -/
theorem exists_mem_cycleVertices_distTop_eq_distToCycleTop {G : SimpleGraph V}
    (w : V → V → ℝ) (x : V) (c : SimpleGraph.SimpleCycle G) :
    ∃ y ∈ cycleVertices c, distTop G w x y = distToCycleTop G w x c := by
  by_cases h : ∃ y ∈ cycleVertices c, G.Reachable x y
  · obtain ⟨y, hy, hy_eq⟩ := exists_mem_cycleVertices_weightedDist_eq_distToCycle w x c
    have hry := reachable_of_mem_cycleVertices h hy
    exact ⟨y, hy, by rw [distTop_of_reachable w hry, distToCycleTop_of_reachable w h, hy_eq]⟩
  · obtain ⟨y, hy⟩ := cycleVertices_nonempty c
    have hnr : ¬ G.Reachable x y := fun hr ↦ h ⟨y, hy, hr⟩
    exact ⟨y, hy, by rw [distTop_of_not_reachable w hnr, distToCycleTop_of_not_reachable w h]⟩

/-- A real bound $r$ satisfies $r \le d(x, c)$ if and only if $r \le d(x, y)$ for all
$y \in \mathrm{vertices}(c)$. -/
theorem le_distToCycle_iff {G : SimpleGraph V} (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) {r : ℝ} :
    r ≤ distToCycle G w x c ↔ ∀ y ∈ cycleVertices c, r ≤ G.weightedDist w x y := by
  constructor
  · intro hr y hy
    exact hr.trans (distToCycle_le_of_mem w x c hy)
  · intro hall
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_cycleVertices_weightedDist_eq_distToCycle w x c
    rw [← hy_eq]
    exact hall y hy

theorem le_distToCycleTop_iff {G : SimpleGraph V} (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) {r : WithTop ℝ} :
    r ≤ distToCycleTop G w x c ↔ ∀ y ∈ cycleVertices c, r ≤ distTop G w x y := by
  constructor
  · intro hr y hy
    exact hr.trans (distToCycleTop_le_of_mem w x c hy)
  · intro hall
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_cycleVertices_distTop_eq_distToCycleTop w x c
    rw [← hy_eq]
    exact hall y hy

/-- Under nonnegative edge weights, $d(x, c) \ge 0$ for every vertex $x$ and cycle $c$. -/
theorem distToCycle_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    0 ≤ distToCycle G w x c :=
  (le_distToCycle_iff w x c).mpr fun y _ ↦ G.weightedDist_nonneg hw x y

theorem distToCycleTop_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    (0 : WithTop ℝ) ≤ distToCycleTop G w x c :=
  (le_distToCycleTop_iff w x c).mpr fun y _ ↦ distTop_nonneg hw x y

/-- If $x \in \mathrm{vertices}(c)$ and edge weights are nonnegative, then $d(x, c) = 0$. -/
theorem distToCycle_eq_zero_of_mem {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {x : V} {c : SimpleGraph.SimpleCycle G}
    (hx : x ∈ cycleVertices c) :
    distToCycle G w x c = 0 :=
  le_antisymm
    ((distToCycle_le_of_mem w x c hx).trans_eq (G.weightedDist_self hw x))
    (distToCycle_nonneg hw x c)

theorem distToCycleTop_eq_zero_of_mem {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {x : V} {c : SimpleGraph.SimpleCycle G}
    (hx : x ∈ cycleVertices c) :
    distToCycleTop G w x c = 0 :=
  le_antisymm
    ((distToCycleTop_le_of_mem w x c hx).trans_eq (distTop_self hw x))
    (distToCycleTop_nonneg hw x c)

/-- On a locally finite graph with strictly positive edge weights, $d(x, c) = 0$ (in
`WithTop ℝ`) if and only if $x \in \mathrm{vertices}(c)$ (Proof of Theorem 1, line 129). -/
theorem distToCycleTop_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    distToCycleTop G w x c = 0 ↔ x ∈ cycleVertices c := by
  constructor
  · intro h0
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_cycleVertices_distTop_eq_distToCycleTop w x c
    have hxy : distTop G w x y = 0 := hy_eq.trans h0
    have h_eq : x = y := (distTop_eq_zero_iff hw x y).mp hxy
    rwa [h_eq]
  · exact distToCycleTop_eq_zero_of_mem fun _ _ h ↦ (hw h).le

/-- On a locally finite connected graph with strictly positive edge weights, real-valued
$d(x, c) = 0$ if and only if $x \in \mathrm{vertices}(c)$. -/
theorem distToCycle_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    distToCycle G w x c = 0 ↔ x ∈ cycleVertices c := by
  obtain ⟨y₀, hy₀⟩ := cycleVertices_nonempty c
  have hreach : ∃ y ∈ cycleVertices c, G.Reachable x y := ⟨y₀, hy₀, hG x y₀⟩
  rw [← distToCycleTop_eq_zero_iff hw x c, distToCycleTop_of_reachable w hreach,
    ← WithTop.coe_zero, WithTop.coe_inj]

/-- Definition 1, Equation (2): real-valued composite distance
$d^+(x, c) = d(x, c) + \ell(c)$ from vertex $x \in V$ to cycle $c \in \mathscr{C}$. -/
noncomputable def compositeDistToCycle (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) : ℝ :=
  distToCycle G w x c + cycleLength w c

lemma compositeDistToCycle_def (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycle G w x c = distToCycle G w x c + cycleLength w c := by
  unfold compositeDistToCycle; rfl

/-- Extended-real composite distance $d^+(x, c) = d(x, c) + \ell(c) \in \mathbb{R} \cup \{\infty\}$
from vertex $x \in V$ to cycle $c \in \mathscr{C}$ (Definition 1, Eq. 2 `\label{eq:composite}`). -/
noncomputable def compositeDistToCycleTop (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) : WithTop ℝ :=
  distToCycleTop G w x c + ↑(cycleLength w c)

lemma compositeDistToCycleTop_def (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycleTop G w x c = distToCycleTop G w x c + ↑(cycleLength w c) := by
  unfold compositeDistToCycleTop; rfl

lemma compositeDistToCycleTop_of_reachable {G : SimpleGraph V} (w : V → V → ℝ)
    {x : V} {c : SimpleGraph.SimpleCycle G} (h : ∃ y ∈ cycleVertices c, G.Reachable x y) :
    compositeDistToCycleTop G w x c = ↑(compositeDistToCycle G w x c) := by
  rw [compositeDistToCycleTop_def, distToCycleTop_of_reachable w h, ← WithTop.coe_add,
    compositeDistToCycle_def]

lemma compositeDistToCycleTop_of_not_reachable {G : SimpleGraph V} (w : V → V → ℝ)
    {x : V} {c : SimpleGraph.SimpleCycle G} (h : ¬ ∃ y ∈ cycleVertices c, G.Reachable x y) :
    compositeDistToCycleTop G w x c = ⊤ := by
  rw [compositeDistToCycleTop_def, distToCycleTop_of_not_reachable w h, WithTop.top_add]

/-- Definition 1, Equation (3): real-valued composite distance
$d^+(x) = \min_{c \in \mathscr{C}} d^+(x, c)$ from vertex $x \in V$ to the family of all simple
cycles $\mathscr{C}$. -/
noncomputable def compositeDist (G : SimpleGraph V) (w : V → V → ℝ) (x : V) : ℝ :=
  sInf (Set.range (compositeDistToCycle G w x))

lemma compositeDist_def (G : SimpleGraph V) (w : V → V → ℝ) (x : V) :
    compositeDist G w x = sInf (Set.range (compositeDistToCycle G w x)) := by
  unfold compositeDist; rfl

/-- Extended-real composite distance $d^+(x) = \min_{c \in \mathscr{C}} d^+(x, c) \in
\mathbb{R} \cup \{\infty\}$ (Definition 1, Eq. 3 `\label{eq:closestC}`). Equals `⊤` when no
simple cycle is reachable from $x$. -/
noncomputable def compositeDistTop (G : SimpleGraph V) (w : V → V → ℝ) (x : V) : WithTop ℝ := by
  classical
  exact if ∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w x c ≠ ⊤ then
    ↑(sInf {r : ℝ | ∃ c : SimpleGraph.SimpleCycle G,
      compositeDistToCycleTop G w x c = ↑r})
  else ⊤

lemma compositeDistTop_def (G : SimpleGraph V) (w : V → V → ℝ) (x : V) :
    compositeDistTop G w x =
      @ite (WithTop ℝ) (∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w x c ≠ ⊤)
        (Classical.propDecidable _)
        ↑(sInf {r : ℝ | ∃ c : SimpleGraph.SimpleCycle G,
          compositeDistToCycleTop G w x c = ↑r})
        ⊤ := by
  unfold compositeDistTop; rfl

lemma compositeDistTop_of_not_exists {G : SimpleGraph V} (w : V → V → ℝ) (x : V)
    (h : ¬ ∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w x c ≠ ⊤) :
    compositeDistTop G w x = ⊤ := by
  rw [compositeDistTop_def]; exact ite_eq_right h

lemma compositeDistTop_of_exists {G : SimpleGraph V} (w : V → V → ℝ) (x : V)
    (h : ∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w x c ≠ ⊤) :
    compositeDistTop G w x =
      ↑(sInf {r : ℝ | ∃ c : SimpleGraph.SimpleCycle G,
        compositeDistToCycleTop G w x c = ↑r}) := by
  rw [compositeDistTop_def]; exact ite_eq_left h

/-- For every cycle $c \in \mathscr{C}$, its length satisfies $\ell(c) \le d^+(x, c)$. -/
theorem length_le_compositeDistToCycle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    cycleLength w c ≤ compositeDistToCycle G w x c := by
  rw [compositeDistToCycle_def]
  linarith [distToCycle_nonneg hw x c]

theorem length_le_compositeDistToCycleTop {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    (↑(cycleLength w c) : WithTop ℝ) ≤ compositeDistToCycleTop G w x c := by
  rw [compositeDistToCycleTop_def]
  have h := distToCycleTop_nonneg hw x c
  simpa using add_le_add_left h (↑(cycleLength w c) : WithTop ℝ)

/-- Equality $d^+(x, c) = \ell(c)$ holds if and only if $d(x, c) = 0$. -/
theorem compositeDistToCycle_eq_length_iff_distToCycle_eq_zero {G : SimpleGraph V}
    (w : V → V → ℝ) (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycle G w x c = cycleLength w c ↔ distToCycle G w x c = 0 := by
  rw [compositeDistToCycle_def, add_eq_right]

theorem compositeDistToCycleTop_eq_length_iff_distToCycleTop_eq_zero {G : SimpleGraph V}
    (w : V → V → ℝ) (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycleTop G w x c = ↑(cycleLength w c) ↔
      distToCycleTop G w x c = 0 := by
  cases hd : distToCycleTop G w x c with
  | top =>
    rw [compositeDistToCycleTop_def, hd, WithTop.top_add]
    exact ⟨fun h ↦ absurd h.symm WithTop.coe_ne_top, fun h ↦ absurd h WithTop.top_ne_coe⟩
  | coe r =>
    rw [compositeDistToCycleTop_def, hd, ← WithTop.coe_add, WithTop.coe_inj, add_eq_right,
      ← WithTop.coe_zero, WithTop.coe_inj]

/-- On a locally finite graph with strictly positive edge weights, $d^+(x, c) = \ell(c)$ if and
only if $x \in \mathrm{vertices}(c)$ (Proof of Theorem 1, line 129). -/
theorem compositeDistToCycleTop_eq_length_iff {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycleTop G w x c = ↑(cycleLength w c) ↔ x ∈ cycleVertices c := by
  rw [compositeDistToCycleTop_eq_length_iff_distToCycleTop_eq_zero,
    distToCycleTop_eq_zero_iff hw x c]

theorem compositeDistToCycle_eq_length_iff {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : V → V → ℝ} (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v)
    (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycle G w x c = cycleLength w c ↔ x ∈ cycleVertices c := by
  rw [compositeDistToCycle_eq_length_iff_distToCycle_eq_zero,
    distToCycle_eq_zero_iff hG hw x c]

private lemma bddBelow_range_compositeDistToCycle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) :
    BddBelow (Set.range (compositeDistToCycle G w x)) :=
  ⟨0, by
    rintro _ ⟨c, rfl⟩
    exact (cycleLength_nonneg hw c).trans (length_le_compositeDistToCycle hw x c)⟩

/-- For every vertex $x \in V$ and every cycle $c \in \mathscr{C}$, $d^+(x) \le d^+(x, c)$. -/
theorem compositeDist_le_compositeDistToCycle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDist G w x ≤ compositeDistToCycle G w x c := by
  rw [compositeDist_def]
  exact csInf_le (bddBelow_range_compositeDistToCycle hw x) ⟨c, rfl⟩

/-- Extended-real bound: for every vertex $x \in V$ and cycle $c \in \mathscr{C}$,
$d^+(x) \le d^+(x, c)$ in `WithTop ℝ`. -/
theorem compositeDistTop_le_compositeDistToCycleTop {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistTop G w x ≤ compositeDistToCycleTop G w x c := by
  by_cases hreach : ∃ y ∈ cycleVertices c, G.Reachable x y
  · have hc_ne : distToCycleTop G w x c ≠ ⊤ :=
      (distToCycleTop_ne_top_iff w x c).mpr hreach
    have hex : ∃ c' : SimpleGraph.SimpleCycle G, distToCycleTop G w x c' ≠ ⊤ := ⟨c, hc_ne⟩
    rw [compositeDistTop_of_exists w x hex, compositeDistToCycleTop_of_reachable w hreach,
      WithTop.coe_le_coe]
    have hbdd : BddBelow {r : ℝ | ∃ c' : SimpleGraph.SimpleCycle G,
        compositeDistToCycleTop G w x c' = ↑r} := by
      refine ⟨0, ?_⟩
      rintro r ⟨c', hc'⟩
      have h1 : (0 : WithTop ℝ) ≤ ↑(cycleLength w c') :=
        WithTop.coe_le_coe.mpr (cycleLength_nonneg hw c')
      have h2 := h1.trans (length_le_compositeDistToCycleTop hw x c')
      rw [hc', ← WithTop.coe_zero, WithTop.coe_le_coe] at h2
      exact h2
    exact csInf_le hbdd ⟨c, compositeDistToCycleTop_of_reachable w hreach⟩
  · rw [compositeDistToCycleTop_of_not_reachable w hreach]
    exact le_top

/-- On a connected graph, `distToCycleTop`, `compositeDistToCycleTop`, and `compositeDistTop`
coincide with their real-valued counterparts. -/
theorem distToCycleTop_eq_coe_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (w : V → V → ℝ) (x : V) (c : SimpleGraph.SimpleCycle G) :
    distToCycleTop G w x c = ↑(distToCycle G w x c) := by
  obtain ⟨y, hy⟩ := cycleVertices_nonempty c
  exact distToCycleTop_of_reachable w ⟨y, hy, hG x y⟩

theorem compositeDistToCycleTop_eq_coe_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (w : V → V → ℝ) (x : V) (c : SimpleGraph.SimpleCycle G) :
    compositeDistToCycleTop G w x c = ↑(compositeDistToCycle G w x c) := by
  rw [compositeDistToCycleTop_def, distToCycleTop_eq_coe_of_connected hG, ← WithTop.coe_add,
    compositeDistToCycle_def]

theorem compositeDistTop_eq_coe_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) (w : V → V → ℝ) (x : V) :
    compositeDistTop G w x = ↑(compositeDist G w x) := by
  obtain ⟨c₀⟩ := hne
  have hex : ∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w x c ≠ ⊤ := by
    refine ⟨c₀, ?_⟩
    rw [distToCycleTop_eq_coe_of_connected hG]
    exact WithTop.coe_ne_top
  rw [compositeDistTop_of_exists w x hex, compositeDist_def]
  congr 2
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range, compositeDistToCycleTop_eq_coe_of_connected hG,
    WithTop.coe_inj]

/-- On a finite graph with at least one simple cycle, the minimum in
$d^+(x) = \min_{c \in \mathscr{C}} d^+(x, c)$ is attained by some simple cycle
$c \in \mathscr{C}$. -/
theorem exists_compositeDistToCycleTop_eq_compositeDistTop [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) (w : V → V → ℝ) (x : V) :
    ∃ c : SimpleGraph.SimpleCycle G, compositeDistToCycleTop G w x c = compositeDistTop G w x := by
  by_cases hex : ∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w x c ≠ ⊤
  · let S : Set ℝ := {r : ℝ | ∃ c : SimpleGraph.SimpleCycle G,
      compositeDistToCycleTop G w x c = ↑r}
    have hfin : S.Finite := by
      refine (Set.finite_range (compositeDistToCycle G w x)).subset ?_
      rintro r ⟨c, hc⟩
      have hc_ne : distToCycleTop G w x c ≠ ⊤ := by
        intro htop
        rw [compositeDistToCycleTop_def, htop, WithTop.top_add] at hc
        exact WithTop.top_ne_coe hc
      have hr : ∃ y ∈ cycleVertices c, G.Reachable x y :=
        (distToCycleTop_ne_top_iff w x c).mp hc_ne
      rw [compositeDistToCycleTop_of_reachable w hr, WithTop.coe_inj] at hc
      exact ⟨c, hc⟩
    have hneS : S.Nonempty := by
      obtain ⟨c, hc⟩ := hex
      have hr := (distToCycleTop_ne_top_iff w x c).mp hc
      exact ⟨compositeDistToCycle G w x c, c, compositeDistToCycleTop_of_reachable w hr⟩
    obtain ⟨c, hc⟩ := hneS.csInf_mem hfin
    rw [compositeDistTop_of_exists w x hex]
    exact ⟨c, hc⟩
  · obtain ⟨c⟩ := hne
    have hc_not : ¬ ∃ y ∈ cycleVertices c, G.Reachable x y :=
      fun h ↦ hex ⟨c, (distToCycleTop_ne_top_iff w x c).mpr h⟩
    rw [compositeDistTop_of_not_exists w x hex]
    exact ⟨c, compositeDistToCycleTop_of_not_reachable w hc_not⟩

theorem exists_compositeDistToCycle_eq_compositeDist [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) (w : V → V → ℝ) (x : V) :
    ∃ c : SimpleGraph.SimpleCycle G, compositeDistToCycle G w x c = compositeDist G w x := by
  rw [compositeDist_def]
  have hfin : (Set.range (compositeDistToCycle G w x)).Finite :=
    Set.finite_range (compositeDistToCycle G w x)
  have hne_range : (Set.range (compositeDistToCycle G w x)).Nonempty :=
    ⟨compositeDistToCycle G w x hne.some, hne.some, rfl⟩
  exact hne_range.csInf_mem hfin

/-! ### Theorem 1: Equivalence to Minimum Weight Cycle -/

/-- For any MWC $c^*$, any vertex $y \in V$, and any cycle $c \in \mathscr{C}$,
$\ell(c^*) \le d^+(y, c)$ (Proof of Theorem 1, line 130). -/
theorem IsMWC.length_le_compositeDistToCycleTop {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) (y : V) (c : SimpleGraph.SimpleCycle G) :
    (↑(cycleLength w c_star) : WithTop ℝ) ≤ compositeDistToCycleTop G w y c :=
  (WithTop.coe_le_coe.mpr (hc_star c)).trans
    (Papers.arxiv_2512_01049.length_le_compositeDistToCycleTop hw y c)

theorem IsMWC.length_le_compositeDistToCycle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) (y : V) (c : SimpleGraph.SimpleCycle G) :
    cycleLength w c_star ≤ compositeDistToCycle G w y c :=
  (hc_star c).trans (Papers.arxiv_2512_01049.length_le_compositeDistToCycle hw y c)

/-- For any MWC $c^*$ and any vertex $y \in V$, $\ell(c^*) \le d^+(y)$. -/
theorem IsMWC.length_le_compositeDistTop {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) (y : V) :
    (↑(cycleLength w c_star) : WithTop ℝ) ≤ compositeDistTop G w y := by
  by_cases hex : ∃ c : SimpleGraph.SimpleCycle G, distToCycleTop G w y c ≠ ⊤
  · rw [compositeDistTop_of_exists w y hex, WithTop.coe_le_coe]
    obtain ⟨c₀, hc₀⟩ := hex
    have hr₀ := (distToCycleTop_ne_top_iff w y c₀).mp hc₀
    refine le_csInf ⟨compositeDistToCycle G w y c₀, c₀,
      compositeDistToCycleTop_of_reachable w hr₀⟩ ?_
    rintro r ⟨c, hc⟩
    have hle := hc_star.length_le_compositeDistToCycleTop hw y c
    rw [hc, WithTop.coe_le_coe] at hle
    exact hle
  · rw [compositeDistTop_of_not_exists w y hex]
    exact le_top

theorem IsMWC.length_le_compositeDist {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) (y : V) :
    cycleLength w c_star ≤ compositeDist G w y := by
  rw [compositeDist_def]
  refine le_csInf ⟨compositeDistToCycle G w y c_star, c_star, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  exact hc_star.length_le_compositeDistToCycle hw y c

/-- For any vertex $y \in V$ on a non-acyclic graph with nonnegative edge weights,
$\mathrm{mwcLength}(G, w) \le d^+(y)$. -/
theorem mwcLength_le_compositeDist {G : SimpleGraph V}
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (y : V) :
    mwcLength G w ≤ compositeDist G w y := by
  rw [compositeDist_def]
  refine le_csInf ⟨compositeDistToCycle G w y hne.some, hne.some, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  exact (mwcLength_le_length hw c).trans (length_le_compositeDistToCycle hw y c)

/-- For any cycle $c \in \mathscr{C}$ and any vertex $x \in \mathrm{vertices}(c)$,
$d^+(x, c) = \ell(c)$ (Proof of Theorem 1, line 130). -/
theorem compositeDistToCycle_eq_length_of_mem {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (c : SimpleGraph.SimpleCycle G)
    {x : V} (hx : x ∈ cycleVertices c) :
    compositeDistToCycle G w x c = cycleLength w c := by
  rw [compositeDistToCycle_def, distToCycle_eq_zero_of_mem hw hx, zero_add]

theorem compositeDistToCycleTop_eq_length_of_mem {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) (c : SimpleGraph.SimpleCycle G)
    {x : V} (hx : x ∈ cycleVertices c) :
    compositeDistToCycleTop G w x c = ↑(cycleLength w c) := by
  rw [compositeDistToCycleTop_def, distToCycleTop_eq_zero_of_mem hw hx, zero_add]

/-- For any MWC $c^*$ and any vertex $x^* \in \mathrm{vertices}(c^*)$, $d^+(x^*) = \ell(c^*)$
(Theorem 1). -/
theorem IsMWC.compositeDistTop_eq_length {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) {x : V} (hx : x ∈ cycleVertices c_star) :
    compositeDistTop G w x = ↑(cycleLength w c_star) :=
  le_antisymm
    ((compositeDistTop_le_compositeDistToCycleTop hw x c_star).trans_eq
      (compositeDistToCycleTop_eq_length_of_mem hw c_star hx))
    (hc_star.length_le_compositeDistTop hw x)

theorem IsMWC.compositeDist_eq_length {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) {x : V} (hx : x ∈ cycleVertices c_star) :
    compositeDist G w x = cycleLength w c_star :=
  le_antisymm
    ((compositeDist_le_compositeDistToCycle hw x c_star).trans_eq
      (compositeDistToCycle_eq_length_of_mem hw c_star hx))
    (hc_star.length_le_compositeDist hw x)

/-- **Theorem 1** (`\label{thm:minmin_equiv}`, Equivalence to MWC) and **Equation (4)**, full
$\mathbb{R} \cup \{\infty\}$ formulation (works on arbitrary,
possibly disconnected, graphs): for any Minimum Weight Cycle $c^* \in \mathscr{C}$ in a weighted
graph $(G, w)$ with nonnegative edge weights:
1. $d^+(y) \ge \ell(c^*)$ for every vertex $y \in V$;
2. $d^+(x) = \ell(c^*)$ for every vertex $x \in \mathrm{vertices}(c^*)$;
3. the nested minimization $\inf_{x \in V} d^+(x)$ equals $\ell(c^*) = \mathrm{mwcLength}(G, w)$. -/
theorem thm_minmin_equiv {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) :
    (∀ y : V, (↑(cycleLength w c_star) : WithTop ℝ) ≤ compositeDistTop G w y) ∧
    (∀ x ∈ cycleVertices c_star, compositeDistTop G w x = ↑(cycleLength w c_star)) ∧
    (sInf {r : ℝ | ∃ y : V, compositeDistTop G w y = ↑r} = cycleLength w c_star) ∧
    cycleLength w c_star = mwcLength G w := by
  obtain ⟨x₀, hx₀⟩ := cycleVertices_nonempty c_star
  refine ⟨hc_star.length_le_compositeDistTop hw,
    fun x hx ↦ hc_star.compositeDistTop_eq_length hw hx, ?_,
    hc_star.length_eq_mwcLength hw⟩
  have hx₀_eq : compositeDistTop G w x₀ = ↑(cycleLength w c_star) :=
    hc_star.compositeDistTop_eq_length hw hx₀
  have hbdd : BddBelow {r : ℝ | ∃ y : V, compositeDistTop G w y = ↑r} := by
    refine ⟨cycleLength w c_star, ?_⟩
    rintro r ⟨y, hy⟩
    have hle := hc_star.length_le_compositeDistTop hw y
    rwa [hy, WithTop.coe_le_coe] at hle
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd ⟨x₀, hx₀_eq⟩
  · refine le_csInf ⟨cycleLength w c_star, x₀, hx₀_eq⟩ ?_
    rintro r ⟨y, hy⟩
    have hle := hc_star.length_le_compositeDistTop hw y
    rwa [hy, WithTop.coe_le_coe] at hle

/-- Real-valued **Theorem 1** and **Equation (4)**: for any MWC $c^*$ in $(G, w)$, $\min_{x \in
V} d^+(x) = \ell(c^*) =
\mathrm{mwcLength}(G, w)$, attained at every $x \in \mathrm{vertices}(c^*)$. -/
theorem thm_minmin_equiv_real {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {c_star : SimpleGraph.SimpleCycle G}
    (hc_star : IsMWC G w c_star) :
    (∀ y : V, cycleLength w c_star ≤ compositeDist G w y) ∧
    (∀ x ∈ cycleVertices c_star, compositeDist G w x = cycleLength w c_star) ∧
    sInf (Set.range (compositeDist G w)) = cycleLength w c_star ∧
    cycleLength w c_star = mwcLength G w := by
  obtain ⟨x₀, hx₀⟩ := cycleVertices_nonempty c_star
  refine ⟨hc_star.length_le_compositeDist hw,
    fun x hx ↦ hc_star.compositeDist_eq_length hw hx, ?_,
    hc_star.length_eq_mwcLength hw⟩
  have hbdd : BddBelow (Set.range (compositeDist G w)) :=
    ⟨cycleLength w c_star, by rintro _ ⟨y, rfl⟩; exact hc_star.length_le_compositeDist hw y⟩
  refine le_antisymm ?_ ?_
  · exact (csInf_le hbdd ⟨x₀, rfl⟩).trans_eq (hc_star.compositeDist_eq_length hw hx₀)
  · refine le_csInf ⟨compositeDist G w x₀, x₀, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact hc_star.length_le_compositeDist hw y

/-- Equation (4): on a finite non-acyclic graph with nonnegative edge
weights, $\min_{x \in V} d^+(x) = \mathrm{mwcLength}(G, w)$. -/
theorem mwcLength_eq_sInf_compositeDistTop [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) :
    sInf {r : ℝ | ∃ y : V, compositeDistTop G w y = ↑r} = mwcLength G w := by
  obtain ⟨c_star, hc_star⟩ := exists_isMWC hne w
  obtain ⟨_, _, h1, h2⟩ := thm_minmin_equiv hw hc_star
  exact h1.trans h2

theorem mwcLength_eq_sInf_compositeDist [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) :
    sInf (Set.range (compositeDist G w)) = mwcLength G w := by
  obtain ⟨c_star, hc_star⟩ := exists_isMWC hne w
  obtain ⟨_, _, h1, h2⟩ := thm_minmin_equiv_real hw hc_star
  exact h1.trans h2

/-- Converse attainment characterization for Theorem 1 (general, without assuming `G.Connected`):
on a finite locally finite graph with strictly positive edge weights, a vertex $x \in V$ attains
$d^+(x) = \mathrm{mwcLength}(G, w)$ if and only if $x$ belongs to some Minimum Weight Cycle
$c^* \in \mathscr{C}$. -/
theorem compositeDistTop_eq_mwcLength_iff [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v) (x : V) :
    compositeDistTop G w x = ↑(mwcLength G w) ↔
      ∃ c_star : SimpleGraph.SimpleCycle G, IsMWC G w c_star ∧ x ∈ cycleVertices c_star := by
  have hw_nn : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v := fun _ _ h ↦ (hw h).le
  constructor
  · intro heq
    obtain ⟨c, hc_eq⟩ := exists_compositeDistToCycleTop_eq_compositeDistTop hne w x
    have h1 : (↑(mwcLength G w) : WithTop ℝ) ≤ ↑(cycleLength w c) :=
      WithTop.coe_le_coe.mpr (mwcLength_le_length hw_nn c)
    have h2 : (↑(cycleLength w c) : WithTop ℝ) ≤ compositeDistToCycleTop G w x c :=
      length_le_compositeDistToCycleTop hw_nn x c
    have h3 : compositeDistToCycleTop G w x c = ↑(mwcLength G w) := hc_eq.trans heq
    have hlen : cycleLength w c = mwcLength G w :=
      WithTop.coe_inj.mp (le_antisymm (h2.trans_eq h3) h1)
    have hcomp : compositeDistToCycleTop G w x c = ↑(cycleLength w c) := by
      rw [h3, hlen]
    exact ⟨c, (isMWC_iff_length_eq_mwcLength hw_nn c).mpr hlen,
      (compositeDistToCycleTop_eq_length_iff hw x c).mp hcomp⟩
  · rintro ⟨c_star, hc_star, hx⟩
    rw [hc_star.compositeDistTop_eq_length hw_nn hx, hc_star.length_eq_mwcLength hw_nn]

theorem compositeDist_eq_mwcLength_iff [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hne : Nonempty (SimpleGraph.SimpleCycle G)) (hG : G.Connected) {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v) (x : V) :
    compositeDist G w x = mwcLength G w ↔
      ∃ c_star : SimpleGraph.SimpleCycle G, IsMWC G w c_star ∧ x ∈ cycleVertices c_star := by
  rw [← WithTop.coe_inj (a := compositeDist G w x), ← compositeDistTop_eq_coe_of_connected hG hne]
  exact compositeDistTop_eq_mwcLength_iff hne hw x

/-! ### Theorem 2: Vertex Discarding Criterion -/

/-- Key intermediate inequality in the proof of Theorem 2 (`\label{thm:exclude_vertices}`,
lines 146–155): if $d^+(j) = d(j, c) + \ell(c) < \infty$ and $c^*$ is an MWC while $c$ is not a
shortest cycle ($\ell(c^*) < \ell(c)$), then $d(j, c) < d(j, c^*)$ in `WithTop ℝ`. -/
theorem distToCycleTop_lt_of_compositeDistTop_eq {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {j : V}
    {c c_star : SimpleGraph.SimpleCycle G}
    (hj : compositeDistTop G w j = distToCycleTop G w j c + ↑(cycleLength w c))
    (hj_fin : distToCycleTop G w j c ≠ ⊤)
    (hlt : cycleLength w c_star < cycleLength w c) :
    distToCycleTop G w j c < distToCycleTop G w j c_star := by
  have hle : compositeDistTop G w j ≤ compositeDistToCycleTop G w j c_star :=
    compositeDistTop_le_compositeDistToCycleTop hw j c_star
  rw [hj, compositeDistToCycleTop_def] at hle
  cases hd : distToCycleTop G w j c with
  | top => exact (hj_fin hd).elim
  | coe r =>
    cases hds : distToCycleTop G w j c_star with
    | top => exact WithTop.coe_lt_top r
    | coe s =>
      rw [hd, hds, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
      rw [WithTop.coe_lt_coe]
      linarith

/-- **Theorem 2** (`\label{thm:exclude_vertices}`, Vertex Discarding Criterion, full
$\mathbb{R} \cup \{\infty\}$ formulation): suppose for some vertex $j \in V$, the minimum
composite distance is finite and attained by cycle $c \in \mathscr{C}$:
$d^+(j) = d(j, c) + \ell(c)$ with $d(j, c) < \infty$. If $c$ is not a shortest cycle (i.e., a
cycle $c' \in \mathscr{C}$ exists with $\ell(c') < \ell(c)$), then any vertex $z \in V$ satisfying
$d(j, z) \le d(j, c)$ cannot belong to any Minimum Weight Cycle $c^*$ ($z \notin
\mathrm{vertices}(c^*)$). -/
theorem thm_exclude_vertices {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {j : V} {c : SimpleGraph.SimpleCycle G}
    (hj : compositeDistTop G w j = distToCycleTop G w j c + ↑(cycleLength w c))
    (hj_fin : distToCycleTop G w j c ≠ ⊤)
    (hnot_shortest : ∃ c' : SimpleGraph.SimpleCycle G, cycleLength w c' < cycleLength w c)
    {z : V} (hz : distTop G w j z ≤ distToCycleTop G w j c)
    {c_star : SimpleGraph.SimpleCycle G} (hc_star : IsMWC G w c_star) :
    z ∉ cycleVertices c_star := by
  rcases hnot_shortest with ⟨c', hc'⟩
  have hlt : cycleLength w c_star < cycleLength w c := (hc_star c').trans_lt hc'
  have hdist_lt : distToCycleTop G w j c < distToCycleTop G w j c_star :=
    distToCycleTop_lt_of_compositeDistTop_eq hw hj hj_fin hlt
  intro hz_mem
  have hdist_le : distToCycleTop G w j c_star ≤ distTop G w j z :=
    distToCycleTop_le_of_mem w j c_star hz_mem
  exact not_lt_of_ge (hdist_le.trans hz) hdist_lt

/-- Real-valued **Theorem 2** on a connected graph. -/
theorem thm_exclude_vertices_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) {j : V}
    {c : SimpleGraph.SimpleCycle G}
    (hj : compositeDist G w j = distToCycle G w j c + cycleLength w c)
    (hnot_shortest : ∃ c' : SimpleGraph.SimpleCycle G, cycleLength w c' < cycleLength w c)
    {z : V} (hz : G.weightedDist w j z ≤ distToCycle G w j c)
    {c_star : SimpleGraph.SimpleCycle G} (hc_star : IsMWC G w c_star) :
    z ∉ cycleVertices c_star := by
  have hj_top : compositeDistTop G w j = distToCycleTop G w j c + ↑(cycleLength w c) := by
    rw [compositeDistTop_eq_coe_of_connected hG ⟨c⟩, distToCycleTop_eq_coe_of_connected hG,
      ← WithTop.coe_add, hj]
  have hj_fin : distToCycleTop G w j c ≠ ⊤ := by
    rw [distToCycleTop_eq_coe_of_connected hG]
    exact WithTop.coe_ne_top
  have hz_top : distTop G w j z ≤ distToCycleTop G w j c := by
    rw [distTop_of_reachable w (hG j z), distToCycleTop_eq_coe_of_connected hG,
      WithTop.coe_le_coe]
    exact hz
  exact thm_exclude_vertices hw hj_top hj_fin hnot_shortest hz_top hc_star

end Papers.arxiv_2512_01049
