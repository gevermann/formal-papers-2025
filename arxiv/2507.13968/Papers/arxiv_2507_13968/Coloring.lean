module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodolfo E. Maza, "Continuity of Functions
   on Bare Representation of Graphs under Star Topology", arXiv:2507.13968 (v1),
   https://arxiv.org/abs/2507.13968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2507_13968.ContinuousMaps
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Continuous Surjections, Complete-Surjection Number, and Graph Coloring

This module formalizes Section 5 of Rodolfo E. Maza, *Continuity of Functions on Bare
Representation of Graphs under Star Topology* (`arXiv:2507.13968v1`) under standard Lean axioms,
covering walks and cycles, the complete-surjection invariant $\theta(G)$, graph coloring
characterizations, the inequality $\chi(G) \le \theta(G)$ with arbitrarily large gaps on cycle
graphs, and exact computations on non-degenerate benchmark graphs.

## Main declarations

* `Papers.arxiv_2507_13968.closedWalkCycleHom`,
  `Papers.arxiv_2507_13968.exists_surjective_homBareMap_cycleGraph_of_closed_walk`:
  graph homomorphism $C_n \to_g G$ induced by a closed walk of length $n \ge 3$ and surjectivity
  of the induced continuous vertex map $B(C_n) \to B(G)$.
* `Papers.arxiv_2507_13968.completeSurjectionSet`,
  `Papers.arxiv_2507_13968.completeSurjectionNumber`,
  `Papers.arxiv_2507_13968.isGreatest_completeSurjectionNumber`:
  the complete-surjection invariant $\theta(G)$, nonemptiness and boundedness above on finite
  graphs, cardinality bounds under vertex-map or no-isolated-vertex hypotheses, and
  the $\overline{K_3} \to K_2$ counterexample when `IsVertexMap` is dropped.
* `Papers.arxiv_2507_13968.not_forall_isIncidenceMap_surjective_completeGraph_fin2`,
  `Papers.arxiv_2507_13968.exists_surjective_isIncidenceMap_k3_to_k2`:
  counterexamples showing that literal `IsIncidenceMap` fails the coloring characterizations on
  $K_2$ and $K_3 \to K_2$ due to dangling edges.
* `Papers.arxiv_2507_13968.colorable_iff_exists_isFaithfulIncidenceMap`,
  `Papers.arxiv_2507_13968.isLeast_chromaticNumber_toNat_faithfulIncidenceMap`,
  `Papers.arxiv_2507_13968.chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective`,
  `Papers.arxiv_2507_13968.chromaticNumber_eq_iff_forall_isFaithfulIncidenceMap_surjective`:
  faithful incidence-map and homomorphism characterizations of $n$-colorability and $\chi(G)$.
* `Papers.arxiv_2507_13968.chromaticNumber_le_completeSurjectionNumber`,
  `Papers.arxiv_2507_13968.exists_cycleGraph_completeSurjectionNumber_eq`,
  `Papers.arxiv_2507_13968.exists_cycleGraph_completeSurjectionNumber_ge`,
  `Papers.arxiv_2507_13968.forall_exists_cycleGraph_gap_ge`:
  the bound $\chi(G) \le \theta(G)$ and explicit cycle graphs $C_m$ with $\chi(C_m) \le 3$ and
  $\theta(C_m) = n$ for every $n \ge 3$.
* `Papers.arxiv_2507_13968.completeGraph_fin3_benchmark`,
  `Papers.arxiv_2507_13968.cycleGraph5_benchmark`:
  exact values $\chi(K_3) = \theta(K_3) = 3$ and $\chi(C_5) = \theta(C_5) = 3$ on connected
  non-degenerate benchmark graphs.

## Source correspondence

Corresponds to Section 5 (`Main.tex`, lines 853–896):

* Subsection 5.1 (Walks and Cycles, lines 857–869):
  * Closed walk homomorphism and surjectivity $B(C_n) \to B(G)$ (lines 859–860) —
    `forall_mem_support_of_forall_mem_edges`, `closedWalkCycleHom`,
    `exists_surjective_homBareMap_cycleGraph_of_closed_walk`.
  * Complete-surjection invariant $\theta(G)$ and size bounds (lines 864, 868) —
    `completeSurjectionSet`, `completeSurjectionNumber`, `isGreatest_completeSurjectionNumber`,
    `card_vert_le_of_continuous_surjective`, `card_le_of_exists_continuous_isVertexMap_surjective`,
    `card_le_of_continuous_surjective_of_no_isolated`,
    `exists_continuous_surjective_bot_fin3_to_k2`.
* Subsection 5.2 (Coloring of graphs, lines 870–896):
  * Chromatic number characterization (line 872) —
    `colorable_iff_exists_isFaithfulIncidenceMap`,
    `isLeast_chromaticNumber_toNat_faithfulIncidenceMap`,
    `chromaticNumber_eq_sInf_faithfulIncidenceMap`.
  * Theorem 5.1 (lines 874–886) —
    `chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective`,
    `chromaticNumber_eq_iff_forall_isFaithfulIncidenceMap_surjective`.
  * Remark 5.2 and Inequality (5.1) (lines 888–895) —
    `chromaticNumber_le_completeSurjectionNumber`,
    `chromaticNumber_toNat_le_completeSurjectionNumber`, `chromaticNumber_cycleGraph_le_three`,
    `exists_cycleGraph_completeSurjectionNumber_eq`,
    `exists_cycleGraph_completeSurjectionNumber_ge`, `forall_exists_cycleGraph_gap_ge`.
-/

public section

namespace Papers.arxiv_2507_13968

/-! ### Subsection 5.1: Closed Walks, Cycle Homomorphisms, and the Invariant $\theta(G)$ -/

section WalksCyclesAndTheta

variable {V W : Type*}

/-- If `G` has no isolated vertices, any closed walk covering every edge of `G` also visits every
vertex of `G`. -/
lemma forall_mem_support_of_forall_mem_edges {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ IsIsolated G v) {u : V} (W : G.Walk u u)
    (hE : ∀ e ∈ G.edgeSet, e ∈ W.edges) : ∀ v : V, v ∈ W.support := by
  intro v
  have hnot : ¬ ∀ w : V, ¬ G.Adj v w := fun h ↦ hiso v (isIsolated_iff.mpr h)
  push Not at hnot
  rcases hnot with ⟨w, hvw⟩
  exact W.mem_support_of_mem_edges (hE s(v, w) (G.mem_edgeSet.mpr hvw)) (Sym2.mem_mk_left v w)

private lemma closedWalkCycleHom_step {G : SimpleGraph V} {n : ℕ} {u : V} (W : G.Walk u u)
    (hlen : W.length = n) {i j : Fin n} (h : (j - i).val = 1) :
    G.Adj (W.getVert i.val) (W.getVert j.val) := by
  rcases lt_or_ge j.val i.val with hij | hij
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
    have hi : i.val = W.length - 1 := by omega
    have hj : j.val = 0 := by omega
    have hnil : ¬ W.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
    rw [hi, hj, SimpleGraph.Walk.getVert_zero]
    exact W.adj_penultimate hnil
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr hij)] at h
    have hj : j.val = i.val + 1 := by omega
    rw [hj]
    exact W.adj_getVert_succ (by omega)

/-- The strong graph homomorphism `SimpleGraph.cycleGraph n →g G` sending `i : Fin n` to the
`i`-th vertex along a closed walk `W : G.Walk u u` of length `n ≥ 3`. -/
@[nolint defsWithUnderscore]
def closedWalkCycleHom {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) {u : V} (W : G.Walk u u)
    (hlen : W.length = n) : SimpleGraph.cycleGraph n →g G where
  toFun i := W.getVert i.val
  map_rel' {i j} hij := by
    have hn' : 2 ≤ n := by omega
    rcases SimpleGraph.cycleGraph_adj'.mp hij with h1 | h1
    · exact (closedWalkCycleHom_step W hlen h1).symm
    · exact closedWalkCycleHom_step W hlen h1

/-- Evaluation of `closedWalkCycleHom` at `i : Fin n`. -/
@[simp, grind =]
lemma closedWalkCycleHom_apply {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) {u : V}
    (W : G.Walk u u) (hlen : W.length = n) (i : Fin n) :
    closedWalkCycleHom hn W hlen i = W.getVert i.val := by rfl

/-- If a closed walk `W` of length `n ≥ 3` visits every vertex of `G`, then `closedWalkCycleHom`
is surjective on vertices. -/
lemma closedWalkCycleHom_surjective {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) {u : V}
    (W : G.Walk u u) (hlen : W.length = n) (hV : ∀ v : V, v ∈ W.support) :
    Function.Surjective (closedWalkCycleHom hn W hlen) := by
  intro v
  obtain ⟨k, hkv, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hV v)
  rw [hlen] at hk
  rcases lt_or_eq_of_le hk with hklt | rfl
  · exact ⟨⟨k, hklt⟩, hkv⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simpa [SimpleGraph.Walk.getVert_zero, ← hlen] using hkv

/-- If a closed walk `W` of length `n ≥ 3` covers all vertices and edges of `G`, then
`homBareMap (closedWalkCycleHom hn W hlen)` is surjective from `BareRep (cycleGraph n)` onto
`BareRep G`. -/
theorem homBareMap_closedWalkCycleHom_surjective {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    {u : V} (W : G.Walk u u) (hlen : W.length = n) (hV : ∀ v : V, v ∈ W.support)
    (hE : ∀ e ∈ G.edgeSet, e ∈ W.edges) :
    Function.Surjective (homBareMap (closedWalkCycleHom hn W hlen)) := by
  intro x
  cases x with
  | vert v =>
    obtain ⟨i, hi⟩ := closedWalkCycleHom_surjective hn W hlen hV v
    exact ⟨.vert i, by simp [hi]⟩
  | edge e =>
    rcases e with ⟨e1, he1⟩
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp (hE e1 he1)
    rw [SimpleGraph.Walk.length_edges, hlen] at hk
    rw [SimpleGraph.Walk.getElem_edges] at hke
    let a : Fin n := ⟨k, hk⟩
    let b : Fin n := ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hadj : (SimpleGraph.cycleGraph n).Adj a b := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hne : n ≠ 0 := by omega
      have hsub : ((b - a : Fin n) : ℕ) = 1 := by
        by_cases hk1 : k + 1 < n
        · have hb : b = ⟨k + 1, hk1⟩ := Fin.ext (Nat.mod_eq_of_lt hk1)
          rw [hb, Fin.sub_val_of_le (Fin.le_def.mpr (by simp [a]))]
          simp [a]
        · have hkn : k + 1 = n := by omega
          have hb : b = ⟨0, by omega⟩ := Fin.ext (by simp [b, hkn])
          have hlt : b < a := Fin.lt_def.mpr (by simp [a, hb]; omega)
          rw [Fin.coe_sub_iff_lt.mpr hlt]
          simp [a, hb]
          omega
      exact hsub
    have hmap : closedWalkCycleHom hn W hlen b = W.getVert (k + 1) := by
      by_cases hk1 : k + 1 < n
      · simp [b, Nat.mod_eq_of_lt hk1]
      · have hkn : k + 1 = n := by omega
        simp [b, hkn, ← hlen, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    refine ⟨.edge ⟨s(a, b), hadj⟩, ?_⟩
    rw [homBareMap_edge]
    apply congrArg BareRep.edge
    apply Subtype.ext
    have hma : closedWalkCycleHom hn W hlen a = W.getVert k := rfl
    dsimp only; rw [Sym2.map_mk, hma, hmap]; exact hke

/-- **Surjection from a Cycle Graph via a Closed Spanning Walk**: a closed walk `W` of length
`n ≥ 3` covering all vertices and edges of `G` induces a graph homomorphism
`g : SimpleGraph.cycleGraph n →g G` whose bare map `homBareMap g` is continuous, a vertex map,
and surjective. -/
theorem exists_surjective_homBareMap_cycleGraph_of_closed_walk {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) {u : V} (W : G.Walk u u) (hlen : W.length = n)
    (hV : ∀ v : V, v ∈ W.support) (hE : ∀ e ∈ G.edgeSet, e ∈ W.edges) :
    ∃ g : SimpleGraph.cycleGraph n →g G,
      Continuous (homBareMap g) ∧ IsVertexMap (homBareMap g) ∧
        Function.Surjective (homBareMap g) :=
  ⟨closedWalkCycleHom hn W hlen, continuous_homBareMap _, isVertexMap_homBareMap _,
    homBareMap_closedWalkCycleHom_surjective hn W hlen hV hE⟩

/-- Variant of `exists_surjective_homBareMap_cycleGraph_of_closed_walk` assuming `G` has no
isolated vertices so that edge coverage implies vertex coverage. -/
theorem exists_surjective_homBareMap_cycleGraph_of_closed_walk_no_isolated {G : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) (hiso : ∀ v : V, ¬ IsIsolated G v) {u : V} (W : G.Walk u u)
    (hlen : W.length = n) (hE : ∀ e ∈ G.edgeSet, e ∈ W.edges) :
    ∃ g : SimpleGraph.cycleGraph n →g G,
      Continuous (homBareMap g) ∧ IsVertexMap (homBareMap g) ∧
        Function.Surjective (homBareMap g) :=
  exists_surjective_homBareMap_cycleGraph_of_closed_walk hn W hlen
    (forall_mem_support_of_forall_mem_edges hiso W hE) hE

/-- The set of natural numbers `n` such that `BareRep G` admits a continuous surjection onto
`BareRep (SimpleGraph.completeGraph (Fin n))`. -/
@[nolint defsWithUnderscore]
def completeSurjectionSet (G : SimpleGraph V) : Set ℕ :=
  {n : ℕ | ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
    Continuous f ∧ Function.Surjective f}

/-- Definitional unfolding of `completeSurjectionSet`. -/
lemma completeSurjectionSet_def (G : SimpleGraph V) :
    completeSurjectionSet G =
      {n : ℕ | ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
        Continuous f ∧ Function.Surjective f} := by rfl

/-- Membership characterization for `completeSurjectionSet`. -/
@[simp, grind =]
lemma mem_completeSurjectionSet_iff {G : SimpleGraph V} {n : ℕ} :
    n ∈ completeSurjectionSet G ↔
      ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
        Continuous f ∧ Function.Surjective f := Iff.rfl

/-- The **complete-surjection invariant** $\theta(G)$, defined as the supremum of all `n : ℕ`
admitting a continuous surjection `BareRep G → BareRep (SimpleGraph.completeGraph (Fin n))`. -/
@[nolint defsWithUnderscore]
noncomputable def completeSurjectionNumber (G : SimpleGraph V) : ℕ :=
  sSup (completeSurjectionSet G)

/-- Definitional unfolding of `completeSurjectionNumber`. -/
lemma completeSurjectionNumber_def (G : SimpleGraph V) :
    completeSurjectionNumber G = sSup (completeSurjectionSet G) := by rfl

/-- Zero belongs to `completeSurjectionSet G` if and only if `V` is empty. -/
theorem zero_mem_completeSurjectionSet_iff (G : SimpleGraph V) :
    0 ∈ completeSurjectionSet G ↔ IsEmpty V := by
  constructor
  · rintro ⟨f, _, _⟩
    exact isEmpty_bareRep_iff.mp
      ⟨fun x ↦ by cases hfx : f x with | vert v => exact v.elim0 | edge e => exact e.1.out.1.elim0⟩
  · intro _
    have hE : IsEmpty (BareRep G) := isEmpty_bareRep_iff.mpr ‹_›
    refine ⟨isEmptyElim, continuous_of_discreteTopology, fun y ↦ ?_⟩
    cases y with
    | vert v => exact v.elim0
    | edge e =>
      rcases e with ⟨e1, _⟩
      induction e1 using Sym2.ind with | _ a _ => exact a.elim0

/-- On an empty vertex type, `completeSurjectionNumber G` equals `0`. -/
theorem completeSurjectionNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    completeSurjectionNumber G = 0 := by
  have hS : completeSurjectionSet G = {0} := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Set.mem_singleton_iff, iff_true]
      exact (zero_mem_completeSurjectionSet_iff G).mpr ‹_›
    · simp only [Set.mem_singleton_iff, hn.ne', iff_false, mem_completeSurjectionSet_iff]
      rintro ⟨f, _, hsurj⟩
      obtain ⟨x, _⟩ := hsurj (.vert ⟨0, hn⟩)
      exact (isEmpty_bareRep_iff.mpr ‹_›).false x
  rw [completeSurjectionNumber_def, hS, csSup_singleton]

/-- For every graph on a nonempty vertex type, `1 ∈ completeSurjectionSet G` via the constant map
to `.vert 0`. -/
theorem one_mem_completeSurjectionSet [Nonempty V] (G : SimpleGraph V) :
    1 ∈ completeSurjectionSet G := by
  refine ⟨fun _ ↦ .vert (0 : Fin 1), continuous_const, ?_⟩
  rintro (w | ⟨e1, he1⟩)
  · exact ⟨.vert (Classical.arbitrary V), congrArg BareRep.vert (Subsingleton.elim 0 w)⟩
  · induction e1 using Sym2.ind with | _ a b =>
    exact (((SimpleGraph.completeGraph (Fin 1)).mem_edgeSet.mp he1).ne
      (Subsingleton.elim a b)).elim

/-- For any vertex type, `completeSurjectionSet G` is nonempty (via `0` if empty, `1` if
nonempty). -/
theorem nonempty_completeSurjectionSet (G : SimpleGraph V) :
    (completeSurjectionSet G).Nonempty := by
  by_cases hV : Nonempty V
  · exact ⟨1, one_mem_completeSurjectionSet G⟩
  · exact ⟨0, (zero_mem_completeSurjectionSet_iff G).mpr (not_nonempty_iff.mp hV)⟩

/-- The edge set of `completeGraph (Fin n)` has cardinality `n * (n - 1) / 2`. -/
lemma natCard_edgeSet_completeGraph_fin (n : ℕ) :
    Nat.card (SimpleGraph.completeGraph (Fin n)).edgeSet = n * (n - 1) / 2 := by
  classical
  rw [SimpleGraph.completeGraph_eq_top]
  have hcard : Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet =
      Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet := Nat.card_eq_fintype_card
  rw [hcard, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-- The bare representation `BareRep (completeGraph (Fin n))` has cardinality
`n + n * (n - 1) / 2`. -/
lemma natCard_bareRep_completeGraph_fin (n : ℕ) :
    Nat.card (BareRep (SimpleGraph.completeGraph (Fin n))) = n + n * (n - 1) / 2 := by
  rw [natCard_bareRep, Nat.card_fin, natCard_edgeSet_completeGraph_fin]

/-- Any `n ∈ completeSurjectionSet G` on a finite graph satisfies
`n + n * (n - 1) / 2 ≤ Nat.card (BareRep G)`. -/
theorem le_natCard_bareRep_of_mem_completeSurjectionSet [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hn : n ∈ completeSurjectionSet G) :
    n + n * (n - 1) / 2 ≤ Nat.card (BareRep G) := by
  rcases hn with ⟨f, _, hsurj⟩
  rw [← natCard_bareRep_completeGraph_fin n]
  exact Nat.card_le_card_of_surjective f hsurj

/-- Any `n ∈ completeSurjectionSet G` on a finite graph satisfies `n ≤ Nat.card (BareRep G)`. -/
theorem le_natCard_bareRep_of_mem_completeSurjectionSet' [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hn : n ∈ completeSurjectionSet G) :
    n ≤ Nat.card (BareRep G) :=
  Nat.le_trans (Nat.le_add_right _ _) (le_natCard_bareRep_of_mem_completeSurjectionSet hn)

/-- For every finite graph `G`, `completeSurjectionSet G` is bounded above. -/
theorem bddAbove_completeSurjectionSet [Finite V] (G : SimpleGraph V) :
    BddAbove (completeSurjectionSet G) :=
  ⟨Nat.card (BareRep G), fun _ hn ↦ le_natCard_bareRep_of_mem_completeSurjectionSet' hn⟩

/-- On any finite graph, `completeSurjectionNumber G` is both attained in
`completeSurjectionSet G` and an upper bound for every element of `completeSurjectionSet G`. -/
theorem isGreatest_completeSurjectionNumber [Finite V] (G : SimpleGraph V) :
    IsGreatest (completeSurjectionSet G) (completeSurjectionNumber G) :=
  ⟨Nat.sSup_mem (nonempty_completeSurjectionSet G) (bddAbove_completeSurjectionSet G),
    fun _ hn ↦ le_csSup (bddAbove_completeSurjectionSet G) hn⟩

/-- On any finite graph, `completeSurjectionNumber G` belongs to `completeSurjectionSet G`. -/
theorem mem_completeSurjectionSet_completeSurjectionNumber [Finite V] (G : SimpleGraph V) :
    completeSurjectionNumber G ∈ completeSurjectionSet G :=
  (isGreatest_completeSurjectionNumber G).1

/-- On any finite graph, every `n ∈ completeSurjectionSet G` satisfies
`n ≤ completeSurjectionNumber G`. -/
theorem le_completeSurjectionNumber_of_mem [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hn : n ∈ completeSurjectionSet G) :
    n ≤ completeSurjectionNumber G :=
  le_csSup (bddAbove_completeSurjectionSet G) hn

/-- On any finite graph with nonempty vertex type, `1 ≤ completeSurjectionNumber G`. -/
theorem one_le_completeSurjectionNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ completeSurjectionNumber G :=
  le_completeSurjectionNumber_of_mem (one_mem_completeSurjectionSet G)

/-- Under any continuous surjection `f : BareRep G → BareRep H`, every vertex `w : W` has a
vertex preimage `.vert v`. -/
lemma exists_vert_preimage_of_continuous_surjective {G : SimpleGraph V} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} (hf : Continuous f) (hsurj : Function.Surjective f) (w : W) :
    ∃ v : V, f (.vert v) = .vert w := by
  obtain ⟨x, hx⟩ := hsurj (.vert w)
  cases x with
  | vert v => exact ⟨v, hx⟩
  | edge e =>
    rcases e with ⟨e1, _⟩
    induction e1 using Sym2.ind with | _ a b =>
    refine ⟨a, ?_⟩
    rcases continuous_preserves_incidence hf (e := ⟨s(a, b), _⟩) (Sym2.mem_mk_left a b) with
      hEq | ⟨_, _, _, h2, _⟩
    · exact hEq.trans hx
    · rw [hx] at h2; cases h2

/-- Under any continuous surjection `BareRep G → BareRep (completeGraph (Fin n))` on a finite
graph `G`, the number of vertices satisfies `n ≤ Nat.card V`. -/
theorem card_vert_le_of_continuous_surjective [Finite V] {G : SimpleGraph V} {n : ℕ}
    {f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n))}
    (hf : Continuous f) (hsurj : Function.Surjective f) :
    n ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  let g : V → Option (Fin n) := fun v ↦
    match f (.vert v) with
    | .vert i => some i
    | .edge _ => none
  have hle : Nat.card (Option (Fin n)) ≤ Nat.card V + 1 := by
    have hsurj' : ∀ y : Option (Fin n), y = none ∨ ∃ v : V, g v = y := by
      intro y
      cases y with
      | none => exact Or.inl rfl
      | some i =>
        right
        obtain ⟨v, hv⟩ := exists_vert_preimage_of_continuous_surjective hf hsurj i
        exact ⟨v, by simp [g, hv]⟩
    have hopt : Function.Surjective (fun x : Option V ↦ Option.elim x none g) :=
      fun y ↦ (hsurj' y).elim (fun h ↦ ⟨none, h.symm⟩) fun ⟨v, hv⟩ ↦ ⟨some v, hv⟩
    simpa [Nat.card_eq_fintype_card, Fintype.card_option] using
      Nat.card_le_card_of_surjective _ hopt
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hle
  have hcard : Fintype.card V = Nat.card V := Fintype.card_eq_nat_card
  omega

private lemma card_edgeSet_le_of_isVertexMap_surjective [Finite V] {G : SimpleGraph V} {n : ℕ}
    {f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n))}
    (hv : IsVertexMap f) (hsurj : Function.Surjective f) :
    n * (n - 1) / 2 ≤ Nat.card G.edgeSet := by
  classical
  have hpre : ∀ e' : (SimpleGraph.completeGraph (Fin n)).edgeSet,
      ∃ e : G.edgeSet, f (.edge e) = .edge e' := by
    intro e'
    obtain ⟨x, hx⟩ := hsurj (.edge e')
    cases x with
    | vert v =>
      rcases isVertexMap_iff.mp hv v with ⟨w, hw⟩
      rw [hw] at hx; cases hx
    | edge e => exact ⟨e, hx⟩
  let φ : G.edgeSet → Option (SimpleGraph.completeGraph (Fin n)).edgeSet := fun e ↦
    match f (.edge e) with
    | .vert _ => none
    | .edge e' => some e'
  have hφ : Function.Surjective (fun x : Option G.edgeSet ↦ Option.elim x none φ) := by
    intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some e' =>
      obtain ⟨e, he⟩ := hpre e'
      exact ⟨some e, by simp [φ, he]⟩
  have hfinite : Finite (G.edgeSet) := by
    have : Finite (Sym2 V) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    exact inferInstance
  have := Fintype.ofFinite G.edgeSet
  have hle := Nat.card_le_card_of_surjective _ hφ
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hle
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_edgeSet_completeGraph_fin] at hle
  omega

/-- If there exists a continuous surjective vertex map
`BareRep G → BareRep (SimpleGraph.completeGraph (Fin n))` on a finite graph `G`, then both
`n ≤ Nat.card V` and `n * (n - 1) / 2 ≤ Nat.card G.edgeSet`. -/
theorem card_le_of_exists_continuous_isVertexMap_surjective [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hex : ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
      Continuous f ∧ IsVertexMap f ∧ Function.Surjective f) :
    n ≤ Nat.card V ∧ n * (n - 1) / 2 ≤ Nat.card G.edgeSet := by
  rcases hex with ⟨f, hf, hv, hsurj⟩
  exact ⟨card_vert_le_of_continuous_surjective hf hsurj,
    card_edgeSet_le_of_isVertexMap_surjective hv hsurj⟩

/-- If `G` is finite and has no isolated vertices, any continuous surjection
`BareRep G → BareRep (SimpleGraph.completeGraph (Fin n))` satisfies both `n ≤ Nat.card V` and
`n * (n - 1) / 2 ≤ Nat.card G.edgeSet` without assuming `IsVertexMap f`. -/
theorem card_le_of_continuous_surjective_of_no_isolated [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ IsIsolated G v) {n : ℕ}
    {f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n))}
    (hf : Continuous f) (hsurj : Function.Surjective f) :
    n ≤ Nat.card V ∧ n * (n - 1) / 2 ≤ Nat.card G.edgeSet := by
  classical
  refine ⟨card_vert_le_of_continuous_surjective hf hsurj, ?_⟩
  have hpre : ∀ e' : (SimpleGraph.completeGraph (Fin n)).edgeSet,
      ∃ e : G.edgeSet, f (.edge e) = .edge e' := by
    intro e'
    obtain ⟨x, hx⟩ := hsurj (.edge e')
    cases x with
    | edge e => exact ⟨e, hx⟩
    | vert u =>
      have hnot : ¬ ∀ w : V, ¬ G.Adj u w := fun h ↦ hiso u (isIsolated_iff.mpr h)
      push Not at hnot
      rcases hnot with ⟨w, huw⟩
      let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
      rcases continuous_preserves_incidence hf (e := e) (Sym2.mem_mk_left u w) with
        hEq | ⟨_, _, hfu, _, _⟩
      · exact ⟨e, hEq.symm.trans hx⟩
      · rw [hx] at hfu; cases hfu
  let φ : G.edgeSet → Option (SimpleGraph.completeGraph (Fin n)).edgeSet := fun e ↦
    match f (.edge e) with
    | .vert _ => none
    | .edge e' => some e'
  have hφ : Function.Surjective (fun x : Option G.edgeSet ↦ Option.elim x none φ) := by
    intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some e' =>
      obtain ⟨e, he⟩ := hpre e'
      exact ⟨some e, by simp [φ, he]⟩
  have hfinite : Finite (G.edgeSet) := by
    have : Finite (Sym2 V) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    exact inferInstance
  have := Fintype.ofFinite G.edgeSet
  have hle := Nat.card_le_card_of_surjective _ hφ
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hle
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_edgeSet_completeGraph_fin] at hle
  omega

private def botFin3ToK2Map :
    BareRep (⊥ : SimpleGraph (Fin 3)) → BareRep (SimpleGraph.completeGraph (Fin 2))
  | .vert 0 => .vert 0
  | .vert 1 => .vert 1
  | .vert 2 => .edge ⟨s(0, 1), by decide⟩
  | .edge e => False.elim (by simpa using e.2)

/-- Counterexample on the edgeless graph `⊥ : SimpleGraph (Fin 3)`: there is a continuous
surjection `BareRep (⊥ : SimpleGraph (Fin 3)) → BareRep (completeGraph (Fin 2))` sending the
isolated vertex `2` to the edge of $K_2$, even though `⊥` has zero edges and $K_2$ has one edge. -/
theorem exists_continuous_surjective_bot_fin3_to_k2 :
    (∃ f : BareRep (⊥ : SimpleGraph (Fin 3)) → BareRep (SimpleGraph.completeGraph (Fin 2)),
      Continuous f ∧ Function.Surjective f) ∧
    Nat.card (⊥ : SimpleGraph (Fin 3)).edgeSet = 0 ∧
    Nat.card (SimpleGraph.completeGraph (Fin 2)).edgeSet = 1 := by
  refine ⟨⟨botFin3ToK2Map, ?_, ?_⟩, ?_, ?_⟩
  · rw [continuous_bareRep_iff_preserves_incidence]
    intro _ e _
    exact False.elim (by simpa using e.2)
  · rintro (w | ⟨e1, he1⟩)
    · fin_cases w
      · exact ⟨.vert 0, rfl⟩
      · exact ⟨.vert 1, rfl⟩
    · have hpair : e1 = s(0, 1) := by
        induction e1 using Sym2.ind with | _ a b =>
        have hab : a ≠ b := (SimpleGraph.completeGraph (Fin 2)).mem_edgeSet.mp he1
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl | exact Sym2.eq_swap
      exact ⟨.vert 2, congrArg BareRep.edge (Subtype.ext hpair.symm)⟩
  · have hbot : IsEmpty (⊥ : SimpleGraph (Fin 3)).edgeSet := by
      refine ⟨fun ⟨e1, he1⟩ ↦ ?_⟩
      simp at he1
    exact Nat.card_of_isEmpty
  · rw [natCard_edgeSet_completeGraph_fin]

/-- There is no continuous surjective *vertex* map from `BareRep (⊥ : SimpleGraph (Fin 3))` onto
`BareRep (completeGraph (Fin 2))`. -/
theorem not_exists_continuous_isVertexMap_surjective_bot_fin3_to_k2 :
    ¬ ∃ f : BareRep (⊥ : SimpleGraph (Fin 3)) → BareRep (SimpleGraph.completeGraph (Fin 2)),
      Continuous f ∧ IsVertexMap f ∧ Function.Surjective f := by
  intro hex
  have hle := (card_le_of_exists_continuous_isVertexMap_surjective hex).2
  have hbot : Nat.card (⊥ : SimpleGraph (Fin 3)).edgeSet = 0 :=
    exists_continuous_surjective_bot_fin3_to_k2.2.1
  have hk2 : Nat.card (SimpleGraph.completeGraph (Fin 2)).edgeSet = 1 :=
    exists_continuous_surjective_bot_fin3_to_k2.2.2
  omega

/-- Exact complete-surjection number of `⊥ : SimpleGraph (Fin 3)`: $\theta(\overline{K_3}) = 2$. -/
theorem completeSurjectionNumber_bot_fin3 :
    completeSurjectionNumber (⊥ : SimpleGraph (Fin 3)) = 2 := by
  apply le_antisymm
  · obtain ⟨f, hf, hsurj⟩ := mem_completeSurjectionSet_completeSurjectionNumber
      (⊥ : SimpleGraph (Fin 3))
    have hv := card_vert_le_of_continuous_surjective hf hsurj
    have he := le_natCard_bareRep_of_mem_completeSurjectionSet
      (mem_completeSurjectionSet_completeSurjectionNumber (⊥ : SimpleGraph (Fin 3)))
    have hbot : Nat.card (⊥ : SimpleGraph (Fin 3)).edgeSet = 0 :=
      exists_continuous_surjective_bot_fin3_to_k2.2.1
    rw [natCard_bareRep, Nat.card_fin, hbot] at he
    rw [Nat.card_fin] at hv
    set r := completeSurjectionNumber (⊥ : SimpleGraph (Fin 3))
    by_contra hr
    have hr3 : 3 ≤ r := by omega
    have hmul : 3 * 2 ≤ r * (r - 1) := Nat.mul_le_mul hr3 (by omega)
    have hdiv : 3 ≤ r * (r - 1) / 2 := by
      simpa using Nat.div_le_div_right (c := 2) hmul
    omega
  · exact le_completeSurjectionNumber_of_mem exists_continuous_surjective_bot_fin3_to_k2.1

end WalksCyclesAndTheta

/-! ### Subsection 5.2: Graph Colorings, Characterization of $\chi(G)$, and
$\chi(G) \le \theta(G)$ -/

section ColoringAndInequality

variable {V : Type*}

/-- Literal `IsIncidenceMap` fails the forward implication of the chromatic-number surjectivity
criterion on $K_2$: $K_2$ is $2$-colorable with $\chi(K_2) = 2$, yet `danglingIncidenceMapK2` is
a non-surjective incidence map $B(K_2) \to B(K_2)$. -/
theorem not_forall_isIncidenceMap_surjective_completeGraph_fin2 :
    (SimpleGraph.completeGraph (Fin 2)).Colorable 2 ∧
    (SimpleGraph.completeGraph (Fin 2)).chromaticNumber = 2 ∧
    ¬ ∀ f : BareRep (SimpleGraph.completeGraph (Fin 2)) →
        BareRep (SimpleGraph.completeGraph (Fin 2)),
      IsIncidenceMap f → Function.Surjective f := by
  refine ⟨⟨SimpleGraph.Hom.id⟩, ?_, fun hall ↦ ?_⟩
  · simp [SimpleGraph.completeGraph_eq_top]
  · exact not_surjective_danglingIncidenceMapK2
      (hall danglingIncidenceMapK2 isIncidenceMap_danglingIncidenceMapK2)

private def surjectiveDanglingK3ToK2Map :
    BareRep (SimpleGraph.completeGraph (Fin 3)) → BareRep (SimpleGraph.completeGraph (Fin 2))
  | .vert 0 => .vert 0
  | .vert 1 => .vert 0
  | .vert 2 => .vert 1
  | .edge _ => .edge ⟨s(0, 1), by decide⟩

/-- Literal `IsIncidenceMap` also admits a surjective incidence map $B(K_3) \to B(K_2)$ even
though $\chi(K_3) = 3$ and $K_3$ is not $2$-colorable. -/
theorem exists_surjective_isIncidenceMap_k3_to_k2 :
    (SimpleGraph.completeGraph (Fin 3)).chromaticNumber = 3 ∧
    ¬ (SimpleGraph.completeGraph (Fin 3)).Colorable 2 ∧
    ∃ f : BareRep (SimpleGraph.completeGraph (Fin 3)) →
        BareRep (SimpleGraph.completeGraph (Fin 2)),
      IsIncidenceMap f ∧ Function.Surjective f := by
  have hchi : (SimpleGraph.completeGraph (Fin 3)).chromaticNumber = 3 := by
    simp [SimpleGraph.completeGraph_eq_top]
  refine ⟨hchi, ?_, surjectiveDanglingK3ToK2Map, ?_, ?_⟩
  · intro h2
    have hle := h2.chromaticNumber_le
    rw [hchi] at hle
    norm_cast at hle
  · refine isIncidenceMap_iff.mpr ⟨?_, isVertexMap_iff.mpr fun v ↦ ?_,
      isEdgeMap_iff.mpr fun _ ↦ ⟨⟨s(0, 1), by decide⟩, rfl⟩⟩
    · rw [continuous_bareRep_iff_preserves_incidence]
      intro v _ _
      fin_cases v
      · exact Or.inr ⟨0, ⟨s(0, 1), by decide⟩, rfl, rfl, Sym2.mem_mk_left 0 1⟩
      · exact Or.inr ⟨0, ⟨s(0, 1), by decide⟩, rfl, rfl, Sym2.mem_mk_left 0 1⟩
      · exact Or.inr ⟨1, ⟨s(0, 1), by decide⟩, rfl, rfl, Sym2.mem_mk_right 0 1⟩
    · fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · rintro (w | ⟨e1, he1⟩)
    · fin_cases w
      · exact ⟨.vert 0, rfl⟩
      · exact ⟨.vert 2, rfl⟩
    · have hpair : e1 = s(0, 1) := by
        induction e1 using Sym2.ind with | _ a b =>
        fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      exact ⟨.edge ⟨s(0, 1), by decide⟩, congrArg BareRep.edge (Subtype.ext hpair.symm)⟩

/-- A graph `G` is `n`-colorable if and only if there exists a faithful incidence map from
`BareRep G` to `BareRep (SimpleGraph.completeGraph (Fin n))`. -/
theorem colorable_iff_exists_isFaithfulIncidenceMap {G : SimpleGraph V} {n : ℕ} :
    G.Colorable n ↔
      ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)), IsFaithfulIncidenceMap f := by
  constructor
  · rintro ⟨c⟩
    exact ⟨homBareMap c, isFaithfulIncidenceMap_homBareMap c⟩
  · rintro ⟨f, hf⟩
    obtain ⟨c, _⟩ := isFaithfulIncidenceMap_iff_exists_hom.mp hf
    exact ⟨c⟩

private lemma surjective_of_surjective_homBareMap {G : SimpleGraph V} {n : ℕ}
    {c : G.Coloring (Fin n)} (hsurj : Function.Surjective (homBareMap c)) :
    Function.Surjective c := by
  intro i
  obtain ⟨x, hx⟩ := hsurj (.vert i)
  cases x with
  | vert v => rw [homBareMap_vert] at hx; exact ⟨v, BareRep.vert.inj hx⟩
  | edge e => simp only [homBareMap_edge, reduceCtorEq] at hx

private lemma surjective_homBareMap_of_chromaticNumber_eq {G : SimpleGraph V} {n : ℕ}
    (hchi : G.chromaticNumber = (n : ℕ∞)) (c : G.Coloring (Fin n)) :
    Function.Surjective (homBareMap c) := by
  have hc_surj : Function.Surjective c :=
    (SimpleGraph.chromaticNumber_eq_iff_forall_surjective ⟨c⟩).mp hchi c
  rintro (i | ⟨e1, he1⟩)
  · obtain ⟨v, rfl⟩ := hc_surj i
    exact ⟨.vert v, homBareMap_vert c v⟩
  · induction e1 using Sym2.ind with | _ i j =>
    have hij : i ≠ j := (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mp he1
    by_contra hmiss
    have hno_adj : ∀ u v : V, G.Adj u v → ¬ (c u = i ∧ c v = j) := by
      intro u v huv ⟨hu, hv⟩
      apply hmiss
      refine ⟨.edge ⟨s(u, v), huv⟩, ?_⟩
      rw [homBareMap_edge]
      apply congrArg BareRep.edge
      apply Subtype.ext
      simp [Sym2.map_mk, hu, hv]
    let D : G.Coloring {k : Fin n // k ≠ j} :=
      SimpleGraph.Coloring.mk
        (fun v ↦ if hv : c v = j then ⟨i, hij⟩ else ⟨c v, hv⟩)
        (fun {u v} huv ↦ by
          have hcuv : c u ≠ c v := c.valid huv
          by_cases hu : c u = j <;> by_cases hv : c v = j
          · exact False.elim (hcuv (hu.trans hv.symm))
          · intro heq
            have hval := congrArg Subtype.val heq
            simp only [hu, hv, ↓reduceDIte] at hval
            exact hno_adj v u huv.symm ⟨hval.symm, hu⟩
          · intro heq
            have hval := congrArg Subtype.val heq
            simp only [hu, hv, ↓reduceDIte] at hval
            exact hno_adj u v huv ⟨hval, hv⟩
          · intro heq
            have hval := congrArg Subtype.val heq
            simp only [hu, hv, ↓reduceDIte] at hval
            exact hcuv hval)
    have hcard : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
      simp [Fintype.card_subtype_compl]
    have hcol' : G.Colorable (n - 1) :=
      ⟨G.recolorOfEquiv (Fintype.equivOfCardEq (by simp [hcard])) D⟩
    have hle : G.chromaticNumber ≤ ((n - 1 : ℕ) : ℕ∞) := hcol'.chromaticNumber_le
    rw [hchi, Nat.cast_le] at hle
    have hnpos : 0 < n := Fin.pos j
    omega

/-- **Homomorphism Characterization of Chromatic Number**: if `G` is `n`-colorable, then
`G.chromaticNumber = n` if and only if for every coloring `c : G.Coloring (Fin n)`, the induced
map `homBareMap c : BareRep G → BareRep (completeGraph (Fin n))` is surjective. -/
theorem chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective {G : SimpleGraph V} {n : ℕ}
    (hcol : G.Colorable n) :
    G.chromaticNumber = (n : ℕ∞) ↔
      ∀ c : G.Coloring (Fin n), Function.Surjective (homBareMap c) := by
  constructor
  · exact surjective_homBareMap_of_chromaticNumber_eq
  · intro hall
    rw [SimpleGraph.chromaticNumber_eq_iff_forall_surjective hcol]
    exact fun c ↦ surjective_of_surjective_homBareMap (hall c)

/-- **Faithful-Incidence-Map Characterization of Chromatic Number**: if `G` is `n`-colorable,
then `G.chromaticNumber = n` if and only if every faithful incidence map
`BareRep G → BareRep (completeGraph (Fin n))` is surjective. -/
theorem chromaticNumber_eq_iff_forall_isFaithfulIncidenceMap_surjective {G : SimpleGraph V} {n : ℕ}
    (hcol : G.Colorable n) :
    G.chromaticNumber = (n : ℕ∞) ↔
      ∀ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
        IsFaithfulIncidenceMap f → Function.Surjective f := by
  rw [chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective hcol]
  constructor
  · intro hall f hf
    obtain ⟨c, rfl⟩ := isFaithfulIncidenceMap_iff_exists_hom.mp hf
    exact hall c
  · intro hall c
    exact hall (homBareMap c) (isFaithfulIncidenceMap_homBareMap c)

/-- When `G` is colorable with finitely many colors, `G.chromaticNumber.toNat` is the least
natural number `n` admitting a surjective faithful incidence map
`BareRep G → BareRep (completeGraph (Fin n))`. -/
theorem isLeast_chromaticNumber_toNat_faithfulIncidenceMap {G : SimpleGraph V}
    (hcol : ∃ n, G.Colorable n) :
    IsLeast
      {n : ℕ | ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
        IsFaithfulIncidenceMap f ∧ Function.Surjective f}
      G.chromaticNumber.toNat := by
  rcases hcol with ⟨m, hm⟩
  have hk_col : G.Colorable G.chromaticNumber.toNat := SimpleGraph.colorable_chromaticNumber hm
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨m, hm⟩
  have hk_eq : G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) :=
    (ENat.natCast_toNat hne).symm
  constructor
  · rcases hk_col with ⟨c⟩
    refine ⟨homBareMap c, isFaithfulIncidenceMap_homBareMap c, ?_⟩
    exact (chromaticNumber_eq_iff_forall_coloring_homBareMap_surjective ⟨c⟩).mp hk_eq c
  · rintro n ⟨f, hf, _⟩
    have hn_col : G.Colorable n := colorable_iff_exists_isFaithfulIncidenceMap.mpr ⟨f, hf⟩
    have hle : G.chromaticNumber ≤ (n : ℕ∞) := hn_col.chromaticNumber_le
    rwa [hk_eq, Nat.cast_le] at hle

/-- On any finite graph, `G.chromaticNumber.toNat` is the least `n : ℕ` admitting a surjective
faithful incidence map `BareRep G → BareRep (completeGraph (Fin n))`. -/
theorem isLeast_chromaticNumber_toNat_faithfulIncidenceMap_of_finite [Finite V]
    (G : SimpleGraph V) :
    IsLeast
      {n : ℕ | ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
        IsFaithfulIncidenceMap f ∧ Function.Surjective f}
      G.chromaticNumber.toNat := by
  have := Fintype.ofFinite V
  exact isLeast_chromaticNumber_toNat_faithfulIncidenceMap ⟨_, G.colorable_of_fintype⟩

/-- For every graph `G`, `G.chromaticNumber` equals the infimum in `ℕ∞` of the numbers `n`
admitting a surjective faithful incidence map `BareRep G → BareRep (completeGraph (Fin n))`. -/
theorem chromaticNumber_eq_sInf_faithfulIncidenceMap (G : SimpleGraph V) :
    G.chromaticNumber =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {n : ℕ | ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
          IsFaithfulIncidenceMap f ∧ Function.Surjective f}) := by
  by_cases hcol : ∃ n, G.Colorable n
  · have hleast := isLeast_chromaticNumber_toNat_faithfulIncidenceMap hcol
    have hne : G.chromaticNumber ≠ ⊤ :=
      SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr hcol
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨n, hn, rfl⟩
      rw [← ENat.natCast_toNat hne, Nat.cast_le]
      exact hleast.2 hn
    · rw [← ENat.natCast_toNat hne]
      exact sInf_le ⟨G.chromaticNumber.toNat, hleast.1, rfl⟩
  · have htop : G.chromaticNumber = ⊤ := by
      by_contra hne
      exact hcol (SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne)
    have hS_empty :
        {n : ℕ | ∃ f : BareRep G → BareRep (SimpleGraph.completeGraph (Fin n)),
          IsFaithfulIncidenceMap f ∧ Function.Surjective f} = ∅ := by
      ext n
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, hf, _⟩
      exact hcol ⟨n, colorable_iff_exists_isFaithfulIncidenceMap.mpr ⟨f, hf⟩⟩
    rw [htop, hS_empty, Set.image_empty, sInf_empty]

/-- **Chromatic Number Bounded by Complete-Surjection Number**: for every finite graph `G`,
$\chi(G) \le \theta(G)$. -/
theorem chromaticNumber_le_completeSurjectionNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (completeSurjectionNumber G : ℕ∞) := by
  have := Fintype.ofFinite V
  have hcol : G.Colorable G.chromaticNumber.toNat := G.colorable_chromaticNumber_of_fintype
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, hcol⟩
  have hleast := isLeast_chromaticNumber_toNat_faithfulIncidenceMap_of_finite G
  obtain ⟨f, hf, hsurj⟩ := hleast.1
  have hmem : G.chromaticNumber.toNat ∈ completeSurjectionSet G :=
    ⟨f, (isIncidenceMap_iff.mp (isFaithfulIncidenceMap_iff.mp hf).1).1, hsurj⟩
  have hle : G.chromaticNumber.toNat ≤ completeSurjectionNumber G :=
    (isGreatest_completeSurjectionNumber G).2 hmem
  calc
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) := (ENat.natCast_toNat hne).symm
    _ ≤ (completeSurjectionNumber G : ℕ∞) := Nat.cast_le.mpr hle

/-- Natural-number form of `chromaticNumber_le_completeSurjectionNumber`: for every finite graph
`G`, `G.chromaticNumber.toNat ≤ completeSurjectionNumber G`. -/
theorem chromaticNumber_toNat_le_completeSurjectionNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ completeSurjectionNumber G := by
  have hle := chromaticNumber_le_completeSurjectionNumber G
  have := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
  rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle
  exact hle

/-- Every cycle graph `SimpleGraph.cycleGraph m` has chromatic number at most `3`. -/
theorem chromaticNumber_cycleGraph_le_three (m : ℕ) :
    (SimpleGraph.cycleGraph m).chromaticNumber ≤ 3 := by
  rcases Nat.lt_trichotomy m 2 with hm2 | rfl | hm2
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
      exact (SimpleGraph.chromaticNumber_le_one_of_subsingleton _).trans (by decide)
  · exact (SimpleGraph.cycleGraph.tricoloring 2).colorable.chromaticNumber_le
  · exact (SimpleGraph.cycleGraph.tricoloring m).colorable.chromaticNumber_le

/-- Every cycle graph `SimpleGraph.cycleGraph m` has `chromaticNumber.toNat ≤ 3`. -/
theorem chromaticNumber_toNat_cycleGraph_le_three (m : ℕ) :
    (SimpleGraph.cycleGraph m).chromaticNumber.toNat ≤ 3 := by
  have hle := chromaticNumber_cycleGraph_le_three m
  have hne : (SimpleGraph.cycleGraph m).chromaticNumber ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    exact (by simp at hle : False)
  rw [← ENat.natCast_toNat hne] at hle
  exact Nat.cast_le.mp hle

/-- No vertex of `SimpleGraph.cycleGraph m` (`3 ≤ m`) is isolated. -/
lemma not_isIsolated_cycleGraph {m : ℕ} (hm : 3 ≤ m) (v : Fin m) :
    ¬ IsIsolated (SimpleGraph.cycleGraph m) v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [isIsolated_iff_degree_eq_zero, SimpleGraph.cycleGraph_degree_three_le]
  omega

/-- For `3 ≤ m`, the edge set of `SimpleGraph.cycleGraph m` has cardinality `m`. -/
lemma natCard_edgeSet_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (SimpleGraph.cycleGraph m).edgeSet = m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cycleGraph (k + 3))
  have hdeg : ∀ v : Fin (k + 3), (SimpleGraph.cycleGraph (k + 3)).degree v = 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    SimpleGraph.edgeFinset_card] at hsum
  have hcard : Nat.card (SimpleGraph.cycleGraph (k + 3)).edgeSet =
      Fintype.card (SimpleGraph.cycleGraph (k + 3)).edgeSet := Nat.card_eq_fintype_card
  omega

section CompleteGraphTours

private def completeCastLEHom {a b : ℕ} (hab : a ≤ b) :
    SimpleGraph.completeGraph (Fin a) →g SimpleGraph.completeGraph (Fin b) where
  toFun := Fin.castLE hab
  map_rel' hadj := (Fin.castLE_injective hab).ne hadj

@[simp]
private lemma completeCastLEHom_apply {a b : ℕ} (hab : a ≤ b) (i : Fin a) :
    completeCastLEHom hab i = Fin.castLE hab i := rfl

private def fin3Tour : (SimpleGraph.completeGraph (Fin 3)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 2 0)
        SimpleGraph.Walk.nil))

private lemma fin3Tour_length : fin3Tour.length = 3 := rfl

private lemma fin3Tour_edges :
    ∀ e ∈ (SimpleGraph.completeGraph (Fin 3)).edgeSet, e ∈ fin3Tour.edges := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := (SimpleGraph.completeGraph (Fin 3)).mem_edgeSet.mp he
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

private def collarWalkSteps (k : ℕ) :
    (d : ℕ) → d ≤ k + 1 →
      (SimpleGraph.completeGraph (Fin (2 * k + 5))).Walk ⟨2 * (k + 1 - d), by omega⟩ 0
  | 0, _ =>
    let a : Fin (2 * k + 5) := ⟨2 * k + 3, by omega⟩
    let b : Fin (2 * k + 5) := ⟨2 * k + 4, by omega⟩
    let vend : Fin (2 * k + 5) := ⟨2 * (k + 1 - 0), by omega⟩
    have hea : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj vend a := by
      simp [SimpleGraph.completeGraph_eq_top, vend, a, Fin.ext_iff]; omega
    have hab : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj a b := by
      simp [SimpleGraph.completeGraph_eq_top, a, b, Fin.ext_iff]
    have hb0 : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj b 0 := by
      simp [SimpleGraph.completeGraph_eq_top, b, Fin.ext_iff]
    SimpleGraph.Walk.cons hea
      (SimpleGraph.Walk.cons hab
        (SimpleGraph.Walk.cons hb0 SimpleGraph.Walk.nil))
  | d + 1, hd =>
    let a : Fin (2 * k + 5) := ⟨2 * k + 3, by omega⟩
    let b : Fin (2 * k + 5) := ⟨2 * k + 4, by omega⟩
    let v₀ : Fin (2 * k + 5) := ⟨2 * (k + 1 - (d + 1)), by omega⟩
    let v₁ : Fin (2 * k + 5) := ⟨2 * (k + 1 - (d + 1)) + 1, by omega⟩
    let v₂ : Fin (2 * k + 5) := ⟨2 * (k + 1 - d), by omega⟩
    have h0a : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj v₀ a := by
      simp [SimpleGraph.completeGraph_eq_top, v₀, a, Fin.ext_iff]; omega
    have ha1 : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj a v₁ := by
      simp [SimpleGraph.completeGraph_eq_top, a, v₁, Fin.ext_iff]; omega
    have h1b : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj v₁ b := by
      simp [SimpleGraph.completeGraph_eq_top, v₁, b, Fin.ext_iff]; omega
    have hb2 : (SimpleGraph.completeGraph (Fin (2 * k + 5))).Adj b v₂ := by
      simp [SimpleGraph.completeGraph_eq_top, b, v₂, Fin.ext_iff]; omega
    SimpleGraph.Walk.cons h0a
      (SimpleGraph.Walk.cons ha1
        (SimpleGraph.Walk.cons h1b
          (SimpleGraph.Walk.cons hb2 (collarWalkSteps k d (by omega)))))

private lemma collarWalkSteps_length (k d : ℕ) (hd : d ≤ k + 1) :
    (collarWalkSteps k d hd).length = 4 * d + 3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [collarWalkSteps, SimpleGraph.Walk.length_cons, ih (by omega)]
    omega

private lemma collarWalkSteps_edges_base (k d : ℕ) (hd : d ≤ k + 1) :
    s((⟨2 * k + 3, by omega⟩ : Fin (2 * k + 5)), ⟨2 * k + 4, by omega⟩) ∈
        (collarWalkSteps k d hd).edges ∧
      s((⟨2 * k + 4, by omega⟩ : Fin (2 * k + 5)), (0 : Fin (2 * k + 5))) ∈
        (collarWalkSteps k d hd).edges := by
  induction d with
  | zero => constructor <;> simp [collarWalkSteps]
  | succ d ih =>
    rcases ih (by omega) with ⟨h1, h2⟩
    exact ⟨by simp [collarWalkSteps, h1], by simp [collarWalkSteps, h2]⟩

private lemma collarWalkSteps_edges_step (k d : ℕ) (hd : d ≤ k + 1) :
    (∀ m : ℕ, k + 1 - d ≤ m → (hm : m ≤ k + 1) →
      s((⟨2 * m, by omega⟩ : Fin (2 * k + 5)), ⟨2 * k + 3, by omega⟩) ∈
        (collarWalkSteps k d hd).edges) ∧
    (∀ m : ℕ, k + 1 - d ≤ m → (hm : m < k + 1) →
      s((⟨2 * m + 1, by omega⟩ : Fin (2 * k + 5)), ⟨2 * k + 3, by omega⟩) ∈
        (collarWalkSteps k d hd).edges ∧
      s((⟨2 * m + 1, by omega⟩ : Fin (2 * k + 5)), ⟨2 * k + 4, by omega⟩) ∈
        (collarWalkSteps k d hd).edges ∧
      s((⟨2 * m + 2, by omega⟩ : Fin (2 * k + 5)), ⟨2 * k + 4, by omega⟩) ∈
        (collarWalkSteps k d hd).edges) := by
  induction d with
  | zero =>
    refine ⟨fun m hjm hm ↦ ?_, fun m hjm hm ↦ by omega⟩
    have hmeq : (⟨2 * m, by omega⟩ : Fin (2 * k + 5)) = ⟨2 * (k + 1 - 0), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simp [collarWalkSteps, hmeq]
  | succ d ih =>
    rcases ih (by omega) with ⟨ih_even, ih_odd⟩
    refine ⟨fun m hjm hm ↦ ?_, fun m hjm hm ↦ ?_⟩
    · rcases eq_or_lt_of_le hjm with rfl | hjm'
      · simp [collarWalkSteps]
      · have hmem := ih_even m (by omega) hm
        simp [collarWalkSteps, hmem]
    · rcases eq_or_lt_of_le hjm with rfl | hjm'
      · refine ⟨by simp [collarWalkSteps], by simp [collarWalkSteps], ?_⟩
        have h2 : (⟨2 * (k + 1 - d), by omega⟩ : Fin (2 * k + 5)) =
            ⟨2 * (k + 1 - (d + 1)) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [collarWalkSteps, h2, Sym2.eq_swap]
      · rcases ih_odd m (by omega) hm with ⟨h1, h2, h3⟩
        exact ⟨by simp [collarWalkSteps, h1], by simp [collarWalkSteps, h2],
          by simp [collarWalkSteps, h3]⟩

private def oddCompleteTour : (k : ℕ) → (SimpleGraph.completeGraph (Fin (2 * k + 3))).Walk 0 0
  | 0 => fin3Tour
  | k + 1 =>
    (SimpleGraph.Walk.copy (u' := (0 : Fin (2 * k + 5))) (v' := (0 : Fin (2 * k + 5)))
      ((oddCompleteTour k).map (completeCastLEHom (by omega : 2 * k + 3 ≤ 2 * k + 5)))
      (Fin.ext (by simp)) (Fin.ext (by simp))).append
      (SimpleGraph.Walk.copy (u' := (0 : Fin (2 * k + 5))) (v' := (0 : Fin (2 * k + 5)))
        (collarWalkSteps k (k + 1) le_rfl) (Fin.ext (by simp)) rfl)

private lemma oddCompleteTour_length (k : ℕ) :
    (oddCompleteTour k).length = (2 * k + 3) * (2 * k + 2) / 2 := by
  induction k with
  | zero =>
    dsimp only [oddCompleteTour]
    rw [fin3Tour_length]
  | succ k ih =>
    have hstep : (oddCompleteTour (k + 1)).length =
        (oddCompleteTour k).length + (4 * (k + 1) + 3) := by
      dsimp only [oddCompleteTour]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_copy, collarWalkSteps_length]
    rw [hstep, ih]
    have hd1 : (2 * k + 3) * (2 * k + 2) / 2 = (2 * k + 3) * (k + 1) := by
      have : (2 * k + 3) * (2 * k + 2) = 2 * ((2 * k + 3) * (k + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have hd2 : (2 * (k + 1) + 3) * (2 * (k + 1) + 2) / 2 = (2 * k + 5) * (k + 2) := by
      have : (2 * (k + 1) + 3) * (2 * (k + 1) + 2) = 2 * ((2 * k + 5) * (k + 2)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hd1, hd2]
    ring

private lemma oddCompleteTour_edges (k : ℕ) :
    ∀ e ∈ (SimpleGraph.completeGraph (Fin (2 * k + 3))).edgeSet,
      e ∈ (oddCompleteTour k).edges := by
  induction k with
  | zero =>
    dsimp only [oddCompleteTour]
    exact fin3Tour_edges
  | succ k ih =>
    intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := (SimpleGraph.completeGraph (Fin (2 * (k + 1) + 3))).mem_edgeSet.mp he
    change s(x, y) ∈ (oddCompleteTour (k + 1)).edges
    have happ : (oddCompleteTour (k + 1)).edges =
        ((oddCompleteTour k).edges.map
            (Sym2.map (completeCastLEHom (by omega : 2 * k + 3 ≤ 2 * k + 5)))) ++
          (collarWalkSteps k (k + 1) le_rfl).edges := by
      dsimp only [oddCompleteTour]
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
        SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_copy]
    rw [happ, List.mem_append]
    have hcast : ∀ {u v : Fin (2 * k + 5)}, u.val < 2 * k + 3 → v.val < 2 * k + 3 → u ≠ v →
        s(u, v) ∈ (oddCompleteTour k).edges.map
          (Sym2.map (completeCastLEHom (by omega : 2 * k + 3 ≤ 2 * k + 5))) := by
      intro u v hu hv huv
      let u' : Fin (2 * k + 3) := ⟨u.val, hu⟩
      let v' : Fin (2 * k + 3) := ⟨v.val, hv⟩
      have huv' : u' ≠ v' := fun h ↦ huv (Fin.ext (by simpa [u', v'] using congrArg Fin.val h))
      have hmem := ih s(u', v') ((SimpleGraph.completeGraph (Fin (2 * k + 3))).mem_edgeSet.mpr huv')
      refine List.mem_map.mpr ⟨s(u', v'), hmem, ?_⟩
      simp [Sym2.map_mk, u', v']
    have hcollar_a : ∀ u : Fin (2 * k + 5), u.val < 2 * k + 3 →
        s(u, ⟨2 * k + 3, by omega⟩) ∈ (collarWalkSteps k (k + 1) le_rfl).edges := by
      intro u hu
      rcases Nat.even_or_odd' u.val with ⟨m, hm | hm⟩
      · have heq : u = ⟨2 * m, by omega⟩ := Fin.ext hm
        rw [heq]
        exact (collarWalkSteps_edges_step k (k + 1) le_rfl).1 m (by omega) (by omega)
      · have heq : u = ⟨2 * m + 1, by omega⟩ := Fin.ext hm
        rw [heq]
        exact ((collarWalkSteps_edges_step k (k + 1) le_rfl).2 m (by omega) (by omega)).1
    have hcollar_b : ∀ u : Fin (2 * k + 5), u.val < 2 * k + 3 →
        s(u, ⟨2 * k + 4, by omega⟩) ∈ (collarWalkSteps k (k + 1) le_rfl).edges := by
      intro u hu
      rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
      · have heq : u = 0 := Fin.ext hu0
        rw [heq, Sym2.eq_swap]
        exact (collarWalkSteps_edges_base k (k + 1) le_rfl).2
      · rcases Nat.even_or_odd' u.val with ⟨m, hm | hm⟩
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          have heq : u = ⟨2 * m' + 2, by omega⟩ := Fin.ext (by omega)
          rw [heq]
          exact ((collarWalkSteps_edges_step k (k + 1) le_rfl).2 m'
            (by omega) (by omega)).2.2
        · have heq : u = ⟨2 * m + 1, by omega⟩ := Fin.ext hm
          rw [heq]
          exact ((collarWalkSteps_edges_step k (k + 1) le_rfl).2 m
            (by omega) (by omega)).2.1
    by_cases hx : x.val < 2 * k + 3 <;> by_cases hy : y.val < 2 * k + 3
    · exact Or.inl (hcast hx hy hxy)
    · right
      rcases (by omega : y.val = 2 * k + 3 ∨ y.val = 2 * k + 4) with h3 | h4
      · rw [show y = ⟨2 * k + 3, by omega⟩ from Fin.ext h3]
        exact hcollar_a x hx
      · rw [show y = ⟨2 * k + 4, by omega⟩ from Fin.ext h4]
        exact hcollar_b x hx
    · right
      rw [@Sym2.eq_swap _ x y]
      rcases (by omega : x.val = 2 * k + 3 ∨ x.val = 2 * k + 4) with h3 | h4
      · rw [show x = ⟨2 * k + 3, by omega⟩ from Fin.ext h3]
        exact hcollar_a y hy
      · rw [show x = ⟨2 * k + 4, by omega⟩ from Fin.ext h4]
        exact hcollar_b y hy
    · right
      have hne_val : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
      rcases (by omega : (x.val = 2 * k + 3 ∧ y.val = 2 * k + 4) ∨
          (x.val = 2 * k + 4 ∧ y.val = 2 * k + 3)) with ⟨hx3, hy4⟩ | ⟨hx4, hy3⟩
      · rw [show x = ⟨2 * k + 3, by omega⟩ from Fin.ext hx3,
          show y = ⟨2 * k + 4, by omega⟩ from Fin.ext hy4]
        exact (collarWalkSteps_edges_base k (k + 1) le_rfl).1
      · rw [show x = ⟨2 * k + 4, by omega⟩ from Fin.ext hx4,
          show y = ⟨2 * k + 3, by omega⟩ from Fin.ext hy3, Sym2.eq_swap]
        exact (collarWalkSteps_edges_base k (k + 1) le_rfl).1

private def starPetalsLoop (N : ℕ) :
    (m : ℕ) → 1 ≤ m → m ≤ N →
      (SimpleGraph.completeGraph (Fin (N + 1))).Walk ⟨N, by omega⟩ ⟨N, by omega⟩
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, _ => SimpleGraph.Walk.nil
  | m + 2, _, hmN =>
    let hub : Fin (N + 1) := ⟨N, by omega⟩
    let spoke : Fin (N + 1) := ⟨m + 1, by omega⟩
    have hhs : (SimpleGraph.completeGraph (Fin (N + 1))).Adj hub spoke := by
      simp [SimpleGraph.completeGraph_eq_top, hub, spoke, Fin.ext_iff]; omega
    have hsh : (SimpleGraph.completeGraph (Fin (N + 1))).Adj spoke hub := hhs.symm
    (starPetalsLoop N (m + 1) (by omega) (by omega)).append
      (SimpleGraph.Walk.cons hhs (SimpleGraph.Walk.cons hsh SimpleGraph.Walk.nil))

private lemma starPetalsLoop_length (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (starPetalsLoop N m hm1 hmN).length = 2 * (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rfl
    · simp only [starPetalsLoop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, ih (by omega) (by omega)]
      omega

private lemma starPetalsLoop_edges (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∀ i : ℕ, 1 ≤ i → (him : i < m) →
      s((⟨i, by omega⟩ : Fin (N + 1)), ⟨N, by omega⟩) ∈ (starPetalsLoop N m hm1 hmN).edges := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro i hi1 him
    rcases m with _ | m
    · omega
    · simp only [starPetalsLoop, SimpleGraph.Walk.edges_append, List.mem_append]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ him) with him' | rfl
      · exact Or.inl (ih (by omega) (by omega) i hi1 him')
      · right
        simp [Sym2.eq_swap]

private def evenCompleteTour (k : ℕ) :
    (SimpleGraph.completeGraph (Fin (2 * k + 4))).Walk 0 0 :=
  have h0hub : (SimpleGraph.completeGraph (Fin (2 * k + 4))).Adj 0 ⟨2 * k + 3, by omega⟩ := by
    simp [SimpleGraph.completeGraph_eq_top, Fin.ext_iff]
  have hhub0 : (SimpleGraph.completeGraph (Fin (2 * k + 4))).Adj ⟨2 * k + 3, by omega⟩ 0 :=
    h0hub.symm
  (SimpleGraph.Walk.copy (u' := (0 : Fin (2 * k + 4))) (v' := (0 : Fin (2 * k + 4)))
    ((oddCompleteTour k).map (completeCastLEHom (by omega : 2 * k + 3 ≤ 2 * k + 4)))
    (Fin.ext (by simp)) (Fin.ext (by simp))).append
    (SimpleGraph.Walk.cons h0hub
      ((starPetalsLoop (2 * k + 3) (2 * k + 3) (by omega) le_rfl).append
        (SimpleGraph.Walk.cons hhub0 SimpleGraph.Walk.nil)))

private lemma evenCompleteTour_length (k : ℕ) :
    (evenCompleteTour k).length = (2 * k + 5) * (2 * k + 4) / 2 - 1 := by
  have hlen : (evenCompleteTour k).length =
      (2 * k + 3) * (2 * k + 2) / 2 + (2 * (2 * k + 2) + 2) := by
    dsimp only [evenCompleteTour]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, oddCompleteTour_length, starPetalsLoop_length]
    omega
  rw [hlen]
  have hd1 : (2 * k + 3) * (2 * k + 2) / 2 = (2 * k + 3) * (k + 1) := by
    have : (2 * k + 3) * (2 * k + 2) = 2 * ((2 * k + 3) * (k + 1)) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  have hd2 : (2 * k + 5) * (2 * k + 4) / 2 = (2 * k + 5) * (k + 2) := by
    have : (2 * k + 5) * (2 * k + 4) = 2 * ((2 * k + 5) * (k + 2)) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [hd1, hd2]
  have hring : (2 * k + 3) * (k + 1) + (2 * (2 * k + 2) + 2) + 1 = (2 * k + 5) * (k + 2) := by
    ring
  omega

private lemma evenCompleteTour_edges (k : ℕ) :
    ∀ e ∈ (SimpleGraph.completeGraph (Fin (2 * k + 4))).edgeSet,
      e ∈ (evenCompleteTour k).edges := by
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have hxy : x ≠ y := (SimpleGraph.completeGraph (Fin (2 * k + 4))).mem_edgeSet.mp he
  change s(x, y) ∈ (evenCompleteTour k).edges
  have happ : (evenCompleteTour k).edges =
      ((oddCompleteTour k).edges.map
          (Sym2.map (completeCastLEHom (by omega : 2 * k + 3 ≤ 2 * k + 4)))) ++
        (s((0 : Fin (2 * k + 4)), ⟨2 * k + 3, by omega⟩) ::
          ((starPetalsLoop (2 * k + 3) (2 * k + 3) (by omega) le_rfl).edges ++
            [s((⟨2 * k + 3, by omega⟩ : Fin (2 * k + 4)), (0 : Fin (2 * k + 4)))])) := by
    dsimp only [evenCompleteTour]
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
  rw [happ, List.mem_append]
  have hhub : ∀ (u : Fin (2 * k + 4)), u.val < 2 * k + 3 →
      s(u, ⟨2 * k + 3, by omega⟩) ∈
        (s((0 : Fin (2 * k + 4)), ⟨2 * k + 3, by omega⟩) ::
          ((starPetalsLoop (2 * k + 3) (2 * k + 3) (by omega) le_rfl).edges ++
            [s((⟨2 * k + 3, by omega⟩ : Fin (2 * k + 4)), (0 : Fin (2 * k + 4)))])) := by
    intro u hu
    rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
    · have : u = 0 := Fin.ext hu0
      subst this
      simp
    · rw [List.mem_cons]
      right
      rw [List.mem_append]
      left
      have heq : u = ⟨u.val, by omega⟩ := Fin.ext rfl
      rw [heq]
      exact starPetalsLoop_edges (2 * k + 3) (2 * k + 3) (by omega) le_rfl u.val hupos hu
  by_cases hx : x.val < 2 * k + 3 <;> by_cases hy : y.val < 2 * k + 3
  · left
    let x' : Fin (2 * k + 3) := ⟨x.val, hx⟩
    let y' : Fin (2 * k + 3) := ⟨y.val, hy⟩
    have hxy' : x' ≠ y' := fun h ↦ hxy (Fin.ext (by simpa [x', y'] using congrArg Fin.val h))
    have hmem := oddCompleteTour_edges k s(x', y')
      ((SimpleGraph.completeGraph (Fin (2 * k + 3))).mem_edgeSet.mpr hxy')
    refine List.mem_map.mpr ⟨s(x', y'), hmem, ?_⟩
    simp [Sym2.map_mk, x', y']
  · right
    rw [show y = ⟨2 * k + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hhub x hx
  · right
    rw [@Sym2.eq_swap _ x y, show x = ⟨2 * k + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hhub y hy
  · exfalso
    exact hxy (Fin.ext (by omega))

/-- For every `n ≥ 3`, `SimpleGraph.completeGraph (Fin n)` admits a closed walk `W` of length `m`
with `3 ≤ m < (n + 1) * n / 2` visiting all vertices and covering all edges. -/
theorem exists_closedWalk_completeGraph_fin {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : ℕ) (W : (SimpleGraph.completeGraph (Fin n)).Walk ⟨0, by omega⟩ ⟨0, by omega⟩),
      W.length = m ∧ 3 ≤ m ∧ m < (n + 1) * n / 2 ∧
      (∀ v : Fin n, v ∈ W.support) ∧
      (∀ e ∈ (SimpleGraph.completeGraph (Fin n)).edgeSet, e ∈ W.edges) := by
  have hiso : ∀ v : Fin n, ¬ IsIsolated (SimpleGraph.completeGraph (Fin n)) v := by
    intro v h
    have hex : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun eq ↦ by
          have := congrArg Fin.val eq
          dsimp at this
          omega⟩
      · exact ⟨⟨0, by omega⟩, fun eq ↦ hv (congrArg Fin.val eq).symm⟩
    rcases hex with ⟨w, hw⟩
    exact (isIsolated_iff.mp h w) hw.symm
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hn_eq : n = 2 * k' + 4 := by omega
    subst hn_eq
    refine ⟨(2 * k' + 5) * (2 * k' + 4) / 2 - 1, evenCompleteTour k',
      evenCompleteTour_length k', ?_, ?_, ?_, evenCompleteTour_edges k'⟩
    · have hmul : 2 * 10 ≤ (2 * k' + 5) * (2 * k' + 4) :=
        le_trans (by decide : 2 * 10 ≤ 5 * 4)
          (Nat.mul_le_mul (by omega : 5 ≤ 2 * k' + 5) (by omega : 4 ≤ 2 * k' + 4))
      have hge : 10 ≤ (2 * k' + 5) * (2 * k' + 4) / 2 :=
        (Nat.le_div_iff_mul_le (by decide)).mpr hmul
      omega
    · have hmul : 2 * 1 ≤ (2 * k' + 5) * (2 * k' + 4) :=
        le_trans (by decide : 2 * 1 ≤ 5 * 4)
          (Nat.mul_le_mul (by omega : 5 ≤ 2 * k' + 5) (by omega : 4 ≤ 2 * k' + 4))
      have hpos : 1 ≤ (2 * k' + 5) * (2 * k' + 4) / 2 :=
        (Nat.le_div_iff_mul_le (by decide)).mpr hmul
      have heq : (2 * k' + 4 + 1) * (2 * k' + 4) = (2 * k' + 5) * (2 * k' + 4) := by ring
      rw [heq]
      omega
    · exact forall_mem_support_of_forall_mem_edges hiso _ (evenCompleteTour_edges k')
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hn_eq : n = 2 * k' + 3 := by omega
    subst hn_eq
    refine ⟨(2 * k' + 3) * (2 * k' + 2) / 2, oddCompleteTour k',
      oddCompleteTour_length k', ?_, ?_, ?_, oddCompleteTour_edges k'⟩
    · have hmul : 2 * 3 ≤ (2 * k' + 3) * (2 * k' + 2) :=
        le_trans (by decide : 2 * 3 ≤ 3 * 2)
          (Nat.mul_le_mul (by omega : 3 ≤ 2 * k' + 3) (by omega : 2 ≤ 2 * k' + 2))
      exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
    · have hd1 : (2 * k' + 3) * (2 * k' + 2) / 2 = (2 * k' + 3) * (k' + 1) := by
        have : (2 * k' + 3) * (2 * k' + 2) = 2 * ((2 * k' + 3) * (k' + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      have hd2 : (2 * k' + 3 + 1) * (2 * k' + 3) / 2 = (2 * k' + 3) * (k' + 2) := by
        have : (2 * k' + 3 + 1) * (2 * k' + 3) = 2 * ((2 * k' + 3) * (k' + 2)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      rw [hd1, hd2]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · exact forall_mem_support_of_forall_mem_edges hiso _ (oddCompleteTour_edges k')

end CompleteGraphTours

/-- **Exact Cycle-Graph Witness for Arbitrary Complete-Surjection Number**: for every `n ≥ 3`,
there exists a cycle graph `SimpleGraph.cycleGraph m` (`m ≥ 3`) with chromatic number at most `3`
and `completeSurjectionNumber (SimpleGraph.cycleGraph m) = n`. -/
theorem exists_cycleGraph_completeSurjectionNumber_eq (n : ℕ) (hn : 3 ≤ n) :
    ∃ m : ℕ, 3 ≤ m ∧ (SimpleGraph.cycleGraph m).chromaticNumber ≤ 3 ∧
      completeSurjectionNumber (SimpleGraph.cycleGraph m) = n := by
  obtain ⟨m, W, hlen, hm3, hmlt, hV, hE⟩ := exists_closedWalk_completeGraph_fin hn
  have hne_m : NeZero m := ⟨by omega⟩
  obtain ⟨g, hcont, _, hsurj⟩ :=
    exists_surjective_homBareMap_cycleGraph_of_closed_walk hm3 W hlen hV hE
  have hn_mem : n ∈ completeSurjectionSet (SimpleGraph.cycleGraph m) :=
    ⟨homBareMap g, hcont, hsurj⟩
  have hge : n ≤ completeSurjectionNumber (SimpleGraph.cycleGraph m) :=
    le_completeSurjectionNumber_of_mem hn_mem
  have hle : completeSurjectionNumber (SimpleGraph.cycleGraph m) ≤ n := by
    obtain ⟨f, hfcont, hfsurj⟩ :=
      mem_completeSurjectionSet_completeSurjectionNumber (SimpleGraph.cycleGraph m)
    have hcard :=
      (card_le_of_continuous_surjective_of_no_isolated
        (not_isIsolated_cycleGraph hm3) hfcont hfsurj).2
    rw [natCard_edgeSet_cycleGraph hm3] at hcard
    set r := completeSurjectionNumber (SimpleGraph.cycleGraph m)
    have hcard' : r * (r - 1) / 2 ≤ m := hcard
    by_contra hr
    have hrn : n + 1 ≤ r := by omega
    have hmul : (n + 1) * n ≤ r * (r - 1) := Nat.mul_le_mul hrn (by omega)
    have hdiv : (n + 1) * n / 2 ≤ r * (r - 1) / 2 := Nat.div_le_div_right hmul
    omega
  exact ⟨m, hm3, chromaticNumber_cycleGraph_le_three m, le_antisymm hle hge⟩

/-- For every `n ≥ 3`, there exists a cycle graph `SimpleGraph.cycleGraph m` (`m ≥ 3`) with
chromatic number at most `3` and `n ≤ completeSurjectionNumber (SimpleGraph.cycleGraph m)`. -/
theorem exists_cycleGraph_completeSurjectionNumber_ge (n : ℕ) (hn : 3 ≤ n) :
    ∃ m : ℕ, 3 ≤ m ∧ (SimpleGraph.cycleGraph m).chromaticNumber ≤ 3 ∧
      n ≤ completeSurjectionNumber (SimpleGraph.cycleGraph m) := by
  obtain ⟨m, hm3, hchi, heq⟩ := exists_cycleGraph_completeSurjectionNumber_eq n hn
  exact ⟨m, hm3, hchi, heq.ge⟩

/-- **Arbitrarily Large Gap Between $\theta$ and $\chi$ on Cycle Graphs**: for every `K : ℕ`, there
exists `m ≥ 3` such that
`K ≤ completeSurjectionNumber (cycleGraph m) - (cycleGraph m).chromaticNumber.toNat`. -/
theorem forall_exists_cycleGraph_gap_ge (K : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧
      K ≤ completeSurjectionNumber (SimpleGraph.cycleGraph m) -
        (SimpleGraph.cycleGraph m).chromaticNumber.toNat := by
  obtain ⟨m, hm3, _, hge⟩ := exists_cycleGraph_completeSurjectionNumber_ge (K + 3) (by omega)
  have hchi : (SimpleGraph.cycleGraph m).chromaticNumber.toNat ≤ 3 :=
    chromaticNumber_toNat_cycleGraph_le_three m
  exact ⟨m, hm3, by omega⟩

end ColoringAndInequality

/-! ### Concrete Intended-Domain Joint Non-Vacuity Benchmarks -/

section Benchmarks

/-- The complete graph $K_3$ has complete-surjection number `3`. -/
theorem completeSurjectionNumber_completeGraph_fin3 :
    completeSurjectionNumber (SimpleGraph.completeGraph (Fin 3)) = 3 := by
  apply le_antisymm
  · have hmem := mem_completeSurjectionSet_completeSurjectionNumber
      (SimpleGraph.completeGraph (Fin 3))
    have hcard := le_natCard_bareRep_of_mem_completeSurjectionSet hmem
    rw [natCard_bareRep_completeGraph_fin 3] at hcard
    set r := completeSurjectionNumber (SimpleGraph.completeGraph (Fin 3))
    by_contra hr
    have hr4 : 4 ≤ r := by omega
    have hmul : 4 * 3 ≤ r * (r - 1) := Nat.mul_le_mul hr4 (by omega)
    have hdiv : 6 ≤ r * (r - 1) / 2 := by
      simpa using Nat.div_le_div_right (c := 2) hmul
    omega
  · exact le_completeSurjectionNumber_of_mem
      ⟨id, continuous_id, Function.surjective_id⟩

/-- Joint intended-domain benchmark on $K_3$: $\chi(K_3) = 3$ and $\theta(K_3) = 3$. -/
theorem completeGraph_fin3_benchmark :
    (SimpleGraph.completeGraph (Fin 3)).chromaticNumber = 3 ∧
    completeSurjectionNumber (SimpleGraph.completeGraph (Fin 3)) = 3 :=
  ⟨by simp [SimpleGraph.completeGraph_eq_top], completeSurjectionNumber_completeGraph_fin3⟩

/-- The 5-cycle $C_5$ has complete-surjection number `3`. -/
theorem completeSurjectionNumber_cycleGraph5 :
    completeSurjectionNumber (SimpleGraph.cycleGraph 5) = 3 := by
  have hiso : ∀ v : Fin 5, ¬ IsIsolated (SimpleGraph.cycleGraph 5) v :=
    not_isIsolated_cycleGraph (by decide)
  have hchi : (SimpleGraph.cycleGraph 5).chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  apply le_antisymm
  · set r := completeSurjectionNumber (SimpleGraph.cycleGraph 5)
    obtain ⟨f, hfcont, hfsurj⟩ :=
      mem_completeSurjectionSet_completeSurjectionNumber (SimpleGraph.cycleGraph 5)
    have hle_b := le_natCard_bareRep_of_mem_completeSurjectionSet
      (mem_completeSurjectionSet_completeSurjectionNumber (SimpleGraph.cycleGraph 5))
    have hc5 : Nat.card (BareRep (SimpleGraph.cycleGraph 5)) = 10 := by
      rw [natCard_bareRep, Nat.card_fin, natCard_edgeSet_cycleGraph (by decide)]
    rw [hc5] at hle_b
    have hr_le4 : r ≤ 4 := by
      by_contra hr
      have hr5 : 5 ≤ r := by omega
      have hmul : 5 * 4 ≤ r * (r - 1) := Nat.mul_le_mul hr5 (by omega)
      have hdiv : 10 ≤ r * (r - 1) / 2 := by
        simpa using Nat.div_le_div_right (c := 2) hmul
      have hle_b' : r + r * (r - 1) / 2 ≤ 10 := hle_b
      omega
    by_contra hr3
    have hr4 : r = 4 := by omega
    have hcard_eq : Nat.card (BareRep (SimpleGraph.cycleGraph 5)) ≤
        Nat.card (BareRep (SimpleGraph.completeGraph (Fin r))) := by
      rw [hc5, natCard_bareRep_completeGraph_fin, hr4]
    have hbij : Function.Bijective f := hfsurj.bijective_of_nat_card_le hcard_eq
    obtain ⟨g, hginj, _⟩ :=
      exists_injective_hom_of_injective_continuous_of_no_isolated
        hiso hbij.injective hfcont
    have h54 := Nat.card_le_card_of_injective g hginj
    have hr_eq : completeSurjectionNumber (SimpleGraph.cycleGraph 5) = 4 := hr4
    rw [Nat.card_fin, Nat.card_fin, hr_eq] at h54
    omega
  · have hle := chromaticNumber_le_completeSurjectionNumber (SimpleGraph.cycleGraph 5)
    rw [hchi] at hle
    exact Nat.cast_le.mp hle

/-- Joint intended-domain benchmark on $C_5$: connected, non-complete, non-bipartite, no isolated
vertices, $\chi(C_5) = 3$, and $\theta(C_5) = 3$. -/
theorem cycleGraph5_benchmark :
    (SimpleGraph.cycleGraph 5).Connected ∧
    SimpleGraph.cycleGraph 5 ≠ ⊤ ∧
    ¬ (SimpleGraph.cycleGraph 5).IsBipartite ∧
    (∀ v : Fin 5, ¬ IsIsolated (SimpleGraph.cycleGraph 5) v) ∧
    (SimpleGraph.cycleGraph 5).chromaticNumber = 3 ∧
    completeSurjectionNumber (SimpleGraph.cycleGraph 5) = 3 := by
  have hchi : (SimpleGraph.cycleGraph 5).chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 4), ?_, ?_,
    not_isIsolated_cycleGraph (by decide), hchi, completeSurjectionNumber_cycleGraph5⟩
  · rw [ne_eq, SimpleGraph.cycleGraph_eq_top_iff]
    omega
  · intro hb
    have hle : (SimpleGraph.cycleGraph 5).chromaticNumber ≤ 2 := hb.chromaticNumber_le
    rw [hchi] at hle
    norm_cast at hle

end Benchmarks

end Papers.arxiv_2507_13968
