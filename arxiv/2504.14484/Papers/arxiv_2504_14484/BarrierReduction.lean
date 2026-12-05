module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import «Papers».arxiv_2504_14484.PotentialGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barrier Reduction, Kruskal MST Bridge, and Enlarged Graphs

This module formalizes Sections 7.1, 7.4, and the enlarged-graph construction of Section 7.5 of
V. A. Buslov, *Digraphs of potential barriers: properties of their tree structure and algorithm
for constructing minimum spanning forests* (`arXiv:2504.14484`, snapshot dated 2025-04-20), under
standard Lean axioms:

1. **Minimal spanning trees of a barrier digraph (Section 7.1)**:
   identification of $\mathcal{F}^1$ with $\mathcal{T}^\bullet_{\mathcal{N}}$ and
   $\tilde{\mathcal{F}}^1$ with $\tilde{\mathcal{T}}^\bullet_{\mathcal{N}}$, root assignment at
   a minimum-loop vertex $y$, root reassignment across all remaining roots $q \in \mathcal{S}$, and
   the Kruskal MST bridge (`kruskalTree`, `kruskalTreeOn`, `kruskal_barrier_minEnteringTreesOnAt`,
   `kruskal_barrier_minEnteringTreesOn`, `kruskal_barrier_minEnteringForest_one`).
2. **Guiding considerations (Section 7.4)**:
   connectedness of induced tree components, root-loop minimality `p l l ≤ p t t` for all vertices
   $t \in \mathcal{V}T^F_l$ of a minimal forest $F \in \tilde{\mathcal{F}}^k$, and the barrier
   increment identity `lambdaCirc - lambdaBullet = boundaryMin - p l l` (Eqs. (`jll`)–(`jlll`)).
3. **Enlarged graphs $\mathsf{P}^k, V^k$ and minimum enlarged barrier (Section 7.5)**:
   cross-tree minimum weights `crossEdgeFinset` / `crossMinWeight` (Eq. (`jlll'`)), the enlarged
   simple graph `enlargedGraph F G`, potential and barrier weights `enlargedPotentialWeight`,
   `enlargedPotentialReal`, `enlargedBarrierWeight` (Eqs. (`vk`)–(`pk`), (`pab`)–(`vyx`)), and
   the minimum enlarged barrier identity `enlargedBarrier_inf_eq`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `enteringForestsK_one_eq_enteringTreesOnUnion`, `phi_one_eq_lambdaBullet`,
  `minEnteringForestsK_one_eq_minEnteringTreesOn`
- `minEnteringTreesOnAt_subset_minEnteringTreesOn`,
  `reorient_minEnteringTreesOnAt_of_mem_minEnteringTreesOn`
- `kruskalTree`, `kruskalTreeOn`, `kruskalTreeOn_mem_minUndirTreesOn`,
  `kruskal_barrier_minEnteringTreesOnAt`, `kruskal_barrier_minEnteringTreesOn`,
  `kruskal_barrier_minEnteringForest_one`
- `connected_induce_enteringTreeFinset`, `root_min_potential_of_mem_minEnteringForestsK`,
  `inc_eq_boundaryEdgeMinWeight_sub_diag`, `inf_inc_eq_boundary_sub_diag`
- `crossEdgeFinset`, `crossMinWeight`, `boundaryEdgeMinWeight_eq_inf_crossMinWeight`,
  `enlargedGraph`, `enlargedGraph_connected_of_connected`, `enlargedPotentialWeight`,
  `enlargedPotentialReal`, `enlargedBarrierWeight`, `enlargedBarrier_inf_eq`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 7.1 (`lines 856–862`): `minEnteringForestsK_one_eq_minEnteringTreesOn`,
    `minEnteringTreesOnAt_subset_minEnteringTreesOn`,
    `reorient_minEnteringTreesOnAt_of_mem_minEnteringTreesOn`, `kruskalTree`, `kruskalTreeOn`,
    `kruskal_barrier_minEnteringTreesOn`, `kruskal_barrier_minEnteringForest_one`.
  - Section 7.4 (`lines 946–969`, Eqs. `jll`–`jlll`):
    `connected_induce_enteringTreeFinset`, `root_min_potential_of_mem_minEnteringForestsK`,
    `inc_eq_boundaryEdgeMinWeight_sub_diag`, `inf_inc_eq_boundary_sub_diag`.
  - Section 7.5 (`lines 971–1010`, Eqs. `jlll'`–`vyx`):
    `crossEdgeFinset`, `crossMinWeight`, `boundaryEdgeMinWeight_eq_inf_crossMinWeight`,
    `enlargedGraph`, `enlargedPotentialWeight`, `enlargedPotentialReal`,
    `enlargedBarrierWeight`, `enlargedBarrier_inf_eq`.

-/

public section

open Finset Function Relation Digraph SimpleGraph

namespace Papers.arxiv_2504_14484

section Section71TreesAndKruskal

section ForestOneAndReorientation
variable {V : Type*} [Fintype V]

/-- Every `1`-tree spanning entering forest of `D` is an entering tree on `Finset.univ`, and
conversely. -/
theorem enteringForestsK_one_eq_enteringTreesOnUnion (D : Digraph V) :
    enteringForestsK D 1 = enteringTreesOnUnion D Finset.univ := by
  classical
  ext F
  simp only [mem_enteringForestsK_iff, mem_enteringTreesOnUnion_iff, Finset.mem_univ, true_and,
    Finset.coe_univ, isEnteringTreeOn_def]
  constructor
  · rintro ⟨hFD, hF_ef, hcard⟩
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard
    have hq_mem : q ∈ F.enteringRootFinset := hq_eq ▸ Finset.mem_singleton_self q
    have hq_sink : F.IsSink q := mem_enteringRootFinset_iff.mp hq_mem
    refine ⟨q, hFD, fun _ _ _ ↦ ⟨trivial, trivial⟩, hF_ef, trivial, hq_sink, fun x _ ↦ ?_⟩
    obtain ⟨r, ⟨hr_sink, hxr⟩, _⟩ := hF_ef.existsUnique_root_reflTransGen x
    have hr_mem : r ∈ F.enteringRootFinset := mem_enteringRootFinset_iff.mpr hr_sink
    have hrq : r = q := Finset.mem_singleton.mp (hq_eq ▸ hr_mem)
    exact hrq ▸ hxr
  · rintro ⟨q, hFD, _, hF_ef, _, hq_sink, hreach⟩
    refine ⟨hFD, hF_ef, Finset.card_eq_one.mpr ⟨q, ?_⟩⟩
    ext r
    simp only [mem_enteringRootFinset_iff, Finset.mem_singleton]
    exact ⟨fun hr ↦ (hr.eq_of_reflTransGen (hreach r trivial)).symm, fun hr ↦ hr ▸ hq_sink⟩

/-- $\phi^1(D) = \lambda^\bullet_{\mathcal{N}}(D)$. -/
theorem phi_one_eq_lambdaBullet (D : Digraph V) (v : V → V → ℝ) :
    phi D v 1 = lambdaBullet D v Finset.univ := by
  rw [phi_def, lambdaBullet_eq_inf_union, enteringForestsK_one_eq_enteringTreesOnUnion]

/-- Minimal spanning `1`-forests coincide with minimal entering trees on `Finset.univ`:
$\tilde{\mathcal{F}}^1 = \tilde{\mathcal{T}}^\bullet_{\mathcal{N}}$. -/
theorem minEnteringForestsK_one_eq_minEnteringTreesOn (D : Digraph V) (v : V → V → ℝ) :
    minEnteringForestsK D v 1 = minEnteringTreesOn D v Finset.univ := by
  ext F
  simp only [mem_minEnteringForestsK_iff, mem_minEnteringTreesOn_iff,
    enteringForestsK_one_eq_enteringTreesOnUnion, phi_one_eq_lambdaBullet]

/-- In a barrier digraph with symmetric potential `p`, if `y ∈ S` minimizes the diagonal `p t t` on
`S`, then every minimal `y`-rooted tree in $\tilde{\mathcal{T}}^{\bullet y}_{\mathcal{S}}$ is
also globally minimal in $\tilde{\mathcal{T}}^\bullet_{\mathcal{S}}$. -/
theorem minEnteringTreesOnAt_subset_minEnteringTreesOn {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {S : Finset V} {y : V} (hy : y ∈ S)
    (hy_min : ∀ t ∈ S, p y y ≤ p t t) :
    minEnteringTreesOnAt G.toDigraph (barrierWeight p) S y ⊆
      minEnteringTreesOn G.toDigraph (barrierWeight p) S := by
  intro T hT
  rw [mem_minEnteringTreesOnAt_iff] at hT
  rw [mem_minEnteringTreesOn_iff]
  refine ⟨mem_enteringTreesOnUnion_iff.mpr ⟨y, hy, mem_enteringTreesOn_iff.mp hT.1⟩, ?_⟩
  rw [hT.2, lambdaBullet_def]
  refine le_antisymm ?_ (Finset.inf_le hy)
  refine Finset.le_inf fun t ht ↦ ?_
  rw [lambdaBulletAt_eq_nu G hp hy, lambdaBulletAt_eq_nu G hp ht]
  refine add_le_add_right ?_ _
  exact WithTop.coe_le_coe.mpr (by linarith [hy_min t ht])

/-- **Root reassignment in minimal barrier trees**: given any globally minimal entering tree `T₀`
on `S`, reorienting its undirected tree `U = T₀.toSimpleGraphInclusive` toward any `q ∈ S` yields a
minimal `q`-rooted entering tree `T_q` on `S` whose barrier weight differs from that of `T₀` by
`p q q - p r₀ r₀`. -/
theorem reorient_minEnteringTreesOnAt_of_mem_minEnteringTreesOn {G : SimpleGraph V}
    {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) {S : Finset V} {T₀ : Digraph V}
    (hT₀ : T₀ ∈ minEnteringTreesOn G.toDigraph (barrierWeight p) S) {q : V} (hq : q ∈ S) :
    let U := T₀.toSimpleGraphInclusive
    SimpleGraph.orientToRootOn U (S : Set V) hq ∈
        minEnteringTreesOnAt G.toDigraph (barrierWeight p) S q ∧
      ∃ r₀ ∈ S, T₀ ∈ minEnteringTreesOnAt G.toDigraph (barrierWeight p) S r₀ ∧
        arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hq) - p q q =
          arcWeight (barrierWeight p) T₀ - p r₀ r₀ := by
  intro U
  rw [mem_minEnteringTreesOn_iff, mem_enteringTreesOnUnion_iff] at hT₀
  rcases hT₀ with ⟨⟨r₀, hr₀S, hT₀_r₀⟩, hT₀_w⟩
  have hT₀_at : T₀ ∈ minEnteringTreesOnAt G.toDigraph (barrierWeight p) S r₀ := by
    rw [mem_minEnteringTreesOnAt_iff]
    refine ⟨mem_enteringTreesOn_iff.mpr hT₀_r₀, le_antisymm ?_ (Finset.inf_le
        (mem_enteringTreesOn_iff.mpr hT₀_r₀))⟩
    rw [hT₀_w, lambdaBullet_def]
    exact Finset.inf_le hr₀S
  have hU_min : U ∈ minUndirTreesOn G p S := (theorem3 hp hr₀S hT₀_r₀).mp hT₀_at
  have hU_tree : G.IsUndirTreeOn (S : Set V) U :=
    mem_undirTreesOn_iff.mp (mem_minUndirTreesOn_iff.mp hU_min).1
  have hTq_min : SimpleGraph.orientToRootOn U (S : Set V) hq ∈
      minEnteringTreesOnAt G.toDigraph (barrierWeight p) S q :=
    (theorem3_orient hp hU_tree hq).mpr hU_min
  refine ⟨hTq_min, r₀, hr₀S, hT₀_at, ?_⟩
  have hwq := (claim2_orient hp hU_tree hq).2
  have hwr₀ := (claim2 hp hr₀S hT₀_r₀).2
  dsimp only [U] at hwq
  linarith

end ForestOneAndReorientation

section KruskalDefs
variable {V : Type*}

/-- Kruskal spanning tree of `G` (for an edge ordering `τ`) as a `SimpleGraph V`. -/
noncomputable def kruskalTree (G : SimpleGraph V) [Fintype G.edgeSet] {m : ℕ}
    (τ : Fin m ≃ ↥G.edgeFinset) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.kruskalFinset τ : Set (Sym2 V))

theorem kruskalTree_def (G : SimpleGraph V) [Fintype G.edgeSet] {m : ℕ}
    (τ : Fin m ≃ ↥G.edgeFinset) :
    kruskalTree G τ = SimpleGraph.fromEdgeSet (G.kruskalFinset τ : Set (Sym2 V)) := by rfl

/-- Kruskal spanning tree of `G.induce S` lifted to `SimpleGraph V` on vertex subset `S`. -/
noncomputable def kruskalTreeOn (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce (S : Set V)).edgeSet] {m : ℕ}
    (τ : Fin m ≃ ↥(G.induce (S : Set V)).edgeFinset) : SimpleGraph V :=
  liftSimpleGraph (S : Set V)
    (SimpleGraph.fromEdgeSet (((G.induce (S : Set V)).kruskalFinset τ : Finset (Sym2 S)) :
      Set (Sym2 S)))

theorem kruskalTreeOn_def (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce (S : Set V)).edgeSet] {m : ℕ}
    (τ : Fin m ≃ ↥(G.induce (S : Set V)).edgeFinset) :
    kruskalTreeOn G S τ = liftSimpleGraph (S : Set V)
      (SimpleGraph.fromEdgeSet (((G.induce (S : Set V)).kruskalFinset τ : Finset (Sym2 S)) :
        Set (Sym2 S))) := by rfl

private lemma sym2_map_val_injective (S : Set V) :
    Function.Injective (Sym2.map (Subtype.val : S → V)) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have h' : s(a₁.1, b₁.1) = s(a₂.1, b₂.1) := by simpa using h
  rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Subtype.ext h1, Subtype.ext h2]
  · rw [Sym2.eq_swap]; simp [Subtype.ext h1, Subtype.ext h2]

private noncomputable def sym2ValEmb (S : Set V) : Sym2 S ↪ Sym2 V where
  toFun := Sym2.map Subtype.val
  inj' := sym2_map_val_injective S

end KruskalDefs

section KruskalBridge
variable {V : Type*} [Fintype V]

private lemma edgeFinset_liftSimpleGraph_fromEdgeSet {S : Set V}
    {A : Finset (Sym2 S)} (hA : (A : Set (Sym2 S)) ⊆ (⊤ : SimpleGraph S).edgeSet) :
    simpleGraphEdgeFinset (liftSimpleGraph S (SimpleGraph.fromEdgeSet (A : Set (Sym2 S)))) =
      A.map (sym2ValEmb S) := by
  classical
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, liftSimpleGraph_adj,
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map, sym2ValEmb,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨ha, hb, ⟨hm, _⟩⟩
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hm, rfl⟩
  · rintro ⟨e', he', heq⟩
    have htop := hA he'
    induction e' using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at htop
    have hpair : s(x.1, y.1) = s(a, b) := by simpa using heq
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x.2, y.2, he', htop⟩
    · refine ⟨y.2, x.2, ?_, htop.symm⟩
      rwa [Sym2.eq_swap]

private lemma undirWeight_liftSimpleGraph_fromEdgeSet (p : V → V → ℝ) {S : Set V}
    {A : Finset (Sym2 S)} (hA : (A : Set (Sym2 S)) ⊆ (⊤ : SimpleGraph S).edgeSet) :
    undirWeight p (liftSimpleGraph S (SimpleGraph.fromEdgeSet (A : Set (Sym2 S)))) =
      ∑ e ∈ A, undirEdgeWeight p (Sym2.map Subtype.val e) := by
  rw [undirWeight_eq_sum, edgeFinset_liftSimpleGraph_fromEdgeSet hA, Finset.sum_map]
  rfl

private lemma edgeFinset_induce_map_eq {S : Finset V} {W : SimpleGraph V}
    [Fintype (W.induce (S : Set V)).edgeSet] (hSupp : W.SupportedOn (S : Set V)) :
    simpleGraphEdgeFinset W = (W.induce (S : Set V)).edgeFinset.map (sym2ValEmb (S : Set V)) := by
  classical
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, Finset.mem_map,
    sym2ValEmb, Function.Embedding.coeFn_mk, SimpleGraph.mem_edgeFinset]
  constructor
  · intro hab
    obtain ⟨ha, hb⟩ := hSupp hab
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  · rintro ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ x y =>
    have hadj : W.Adj x.1 y.1 := he'
    have hpair : s(x.1, y.1) = s(a, b) := by simpa using heq
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

/-- When `G.induce S` is connected and `τ` orders edge weights nondecreasingly, `kruskalTreeOn`
produces a minimal undirected tree in $\tilde{\textsc{T}}_{\mathcal{S}}$. -/
theorem kruskalTreeOn_mem_minUndirTreesOn {G : SimpleGraph V} {p : V → V → ℝ}
    {S : Finset V} [Fintype (G.induce (S : Set V)).edgeSet]
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) {m : ℕ}
    (τ : Fin m ≃ ↥(G.induce (S : Set V)).edgeFinset)
    (hτ : Monotone (fun i ↦ undirEdgeWeight p (Sym2.map Subtype.val (τ i).1))) :
    kruskalTreeOn G S τ ∈ minUndirTreesOn G p S := by
  classical
  let GS := G.induce (S : Set V)
  let c : Sym2 S → ℝ := fun e ↦ undirEdgeWeight p (Sym2.map Subtype.val e)
  have hkr := hconn.kruskal_minimum_spanning_tree (c := c) hτ
  have hK_sp : GS.IsSpanningTree (GS.kruskalFinset τ : Set (Sym2 S)) := hkr.1
  have hU_mem : kruskalTreeOn G S τ ∈ undirTreesOn G S := by
    rw [mem_undirTreesOn_iff, isUndirTreeOn_def, kruskalTreeOn_def]
    refine ⟨?_, liftSimpleGraph_supportedOn _ _, hS, ?_⟩
    · intro u v huv
      rw [liftSimpleGraph_adj] at huv
      rcases huv with ⟨hu, hv, huv'⟩
      rw [SimpleGraph.fromEdgeSet_adj] at huv'
      exact hK_sp.1 huv'.1
    · rw [induce_liftSimpleGraph]
      exact hK_sp.2
  rw [isMinUndirTreesOn_iff_forall]
  refine ⟨hU_mem, fun W hW ↦ ?_⟩
  rw [mem_undirTreesOn_iff, isUndirTreeOn_def] at hW
  let _ : Fintype (W.induce (S : Set V)).edgeSet := Fintype.ofFinite _
  let TW := (W.induce (S : Set V)).edgeFinset
  have hTW_sp : GS.IsSpanningTree (TW : Set (Sym2 S)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [TW, Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ x y =>
      exact hW.1 he
    · have heq : SimpleGraph.fromEdgeSet (TW : Set (Sym2 S)) = W.induce (S : Set V) := by
        simp only [TW, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      rw [heq]
      exact hW.2.2.2
  have hsub_top : ((GS.kruskalFinset τ : Finset (Sym2 S)) : Set (Sym2 S)) ⊆
      (⊤ : SimpleGraph S).edgeSet := by
    intro e he
    have he' := hK_sp.1 he
    induction e using Sym2.ind with | _ x y =>
    exact GS.ne_of_adj he'
  rw [kruskalTreeOn_def, undirWeight_liftSimpleGraph_fromEdgeSet p hsub_top,
    undirWeight_eq_sum, edgeFinset_induce_map_eq hW.2.1, Finset.sum_map]
  exact hkr.2.2.2 TW hTW_sp

/-- **Kruskal construction of minimal rooted barrier trees**:
orienting `kruskalTreeOn G S τ` toward any `q ∈ S` yields a minimal entering tree in
$\tilde{\mathcal{T}}^{\bullet q}_{\mathcal{S}}$ with exact weight
$\nu_{\mathcal{S}} - \sum_{t \in \mathcal{S}} p_{tt} + p_{qq}$. -/
theorem kruskal_barrier_minEnteringTreesOnAt {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {S : Finset V} [Fintype (G.induce (S : Set V)).edgeSet]
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) {m : ℕ}
    (τ : Fin m ≃ ↥(G.induce (S : Set V)).edgeFinset)
    (hτ : Monotone (fun i ↦ undirEdgeWeight p (Sym2.map Subtype.val (τ i).1)))
    {q : V} (hq : q ∈ S) :
    SimpleGraph.orientToRootOn (kruskalTreeOn G S τ) (S : Set V) hq ∈
        minEnteringTreesOnAt G.toDigraph (barrierWeight p) S q ∧
      (arcWeight (barrierWeight p)
          (SimpleGraph.orientToRootOn (kruskalTreeOn G S τ) (S : Set V) hq) : WithTop ℝ) =
        nu G p S + ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) := by
  have hK := kruskalTreeOn_mem_minUndirTreesOn hS hconn τ hτ
  have hU_tree : G.IsUndirTreeOn (S : Set V) (kruskalTreeOn G S τ) :=
    mem_undirTreesOn_iff.mp (mem_minUndirTreesOn_iff.mp hK).1
  have hmem := (theorem3_orient hp hU_tree hq).mpr hK
  refine ⟨hmem, ?_⟩
  rw [(mem_minEnteringTreesOnAt_iff.mp hmem).2, lambdaBulletAt_eq_nu G hp hq]

/-- **Kruskal construction of globally minimal subset barrier trees**:
assigning the root to a minimum-loop vertex `y ∈ S` produces a minimal entering tree in
$\tilde{\mathcal{T}}^\bullet_{\mathcal{S}}$. -/
theorem kruskal_barrier_minEnteringTreesOn {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {S : Finset V} [Fintype (G.induce (S : Set V)).edgeSet]
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) {m : ℕ}
    (τ : Fin m ≃ ↥(G.induce (S : Set V)).edgeFinset)
    (hτ : Monotone (fun i ↦ undirEdgeWeight p (Sym2.map Subtype.val (τ i).1)))
    {y : V} (hy : y ∈ S) (hy_min : ∀ t ∈ S, p y y ≤ p t t) :
    SimpleGraph.orientToRootOn (kruskalTreeOn G S τ) (S : Set V) hy ∈
      minEnteringTreesOn G.toDigraph (barrierWeight p) S :=
  minEnteringTreesOnAt_subset_minEnteringTreesOn hp hy hy_min
    (kruskal_barrier_minEnteringTreesOnAt hp hS hconn τ hτ hy).1

/-- **Kruskal construction of a spanning minimal entering tree**:
for a connected potential graph `G` and `y : V` with minimal loop `p y y`, orienting
`kruskalTree G τ` toward `y` yields a minimal `1`-forest in $\tilde{\mathcal{F}}^1$. -/
theorem kruskal_barrier_minEnteringForest_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) (hG : G.Connected) {m : ℕ}
    (τ : Fin m ≃ ↥G.edgeFinset) (hτ : Monotone (fun i ↦ undirEdgeWeight p (τ i).1))
    {y : V} (hy_min : ∀ t : V, p y y ≤ p t t) :
    SimpleGraph.orientToRoot (kruskalTree G τ) y ∈
      minEnteringForestsK G.toDigraph (barrierWeight p) 1 := by
  classical
  have hkr := hG.kruskal_minimum_spanning_tree (c := undirEdgeWeight p) hτ
  let φK : ((kruskalTree G τ).induce ((Finset.univ : Finset V) : Set V)) ≃g kruskalTree G τ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hU_tree : G.IsUndirTreeOn ((Finset.univ : Finset V) : Set V) (kruskalTree G τ) := by
    refine ⟨?_, fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_, ?_⟩
    · intro u v huv
      rw [kruskalTree_def, SimpleGraph.fromEdgeSet_adj] at huv
      exact hkr.1.1 huv.1
    · obtain ⟨v₀⟩ := hG.nonempty
      exact ⟨v₀, Finset.mem_coe.mpr (Finset.mem_univ v₀)⟩
    · have hK_tree : (kruskalTree G τ).IsTree := kruskalTree_def G τ ▸ hkr.1.2
      exact φK.isTree_iff.mpr hK_tree
  have hK_edges : simpleGraphEdgeFinset (kruskalTree G τ) = G.kruskalFinset τ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_simpleGraphEdgeFinset_iff, kruskalTree_def, SimpleGraph.mem_edgeSet,
      SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, ne_eq]
    constructor
    · exact (·.1)
    · intro h
      have hG_mem := hkr.1.1 h
      exact ⟨h, G.ne_of_adj hG_mem⟩
  have hU_min : kruskalTree G τ ∈ minUndirTreesOn G p Finset.univ := by
    rw [isMinUndirTreesOn_iff_forall]
    refine ⟨mem_undirTreesOn_iff.mpr hU_tree, fun W hW ↦ ?_⟩
    rw [mem_undirTreesOn_iff, isUndirTreeOn_def] at hW
    let _ : Fintype W.edgeSet := Fintype.ofFinite _
    let φW : (W.induce ((Finset.univ : Finset V) : Set V)) ≃g W :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hW_tree : W.IsTree := (φW.isTree_iff).mp hW.2.2.2
    have hW_sp : G.IsSpanningTree (W.edgeFinset : Set (Sym2 V)) :=
      ⟨by simpa using SimpleGraph.edgeSet_mono hW.1,
        by simpa only [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet] using hW_tree⟩
    have hW_edges : simpleGraphEdgeFinset W = W.edgeFinset := by ext e; simp
    rw [undirWeight_eq_sum, undirWeight_eq_sum, hK_edges, hW_edges]
    exact hkr.2.2.2 W.edgeFinset hW_sp
  have hy_univ : y ∈ ((Finset.univ : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_univ y)
  have hT_on : SimpleGraph.orientToRootOn (kruskalTree G τ) ((Finset.univ : Finset V) : Set V)
      hy_univ ∈ minEnteringTreesOn G.toDigraph (barrierWeight p) Finset.univ := by
    refine minEnteringTreesOnAt_subset_minEnteringTreesOn hp (Finset.mem_univ y)
      (fun t _ ↦ hy_min t) ?_
    exact (theorem3_orient hp hU_tree (Finset.mem_univ y)).mpr hU_min
  have heq_orient : SimpleGraph.orientToRoot (kruskalTree G τ) y =
      SimpleGraph.orientToRootOn (kruskalTree G τ) ((Finset.univ : Finset V) : Set V) hy_univ := by
    ext u w
    have hdu : (kruskalTree G τ).dist y u =
        ((kruskalTree G τ).induce ((Finset.univ : Finset V) : Set V)).dist
          ⟨y, hy_univ⟩ ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u)⟩ :=
      φK.dist_eq ⟨y, hy_univ⟩ ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u)⟩
    have hdw : (kruskalTree G τ).dist y w =
        ((kruskalTree G τ).induce ((Finset.univ : Finset V) : Set V)).dist
          ⟨y, hy_univ⟩ ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w)⟩ :=
      φK.dist_eq ⟨y, hy_univ⟩ ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w)⟩
    simp only [SimpleGraph.orientToRoot_adj, SimpleGraph.orientToRootOn_def,
      SimpleGraph.liftDigraph_adj]
    constructor
    · intro ⟨hadj, hdist⟩
      exact ⟨Finset.mem_coe.mpr (Finset.mem_univ u),
        Finset.mem_coe.mpr (Finset.mem_univ w), hadj, by omega⟩
    · rintro ⟨_, _, hadj, hdist⟩
      exact ⟨hadj, by omega⟩
  rw [heq_orient, minEnteringForestsK_one_eq_minEnteringTreesOn]
  exact hT_on

end KruskalBridge

end Section71TreesAndKruskal

section GuidingConsiderations
variable {V : Type*} [Fintype V]

/-- For any root `l` of an entering forest `F ≤ G.toDigraph`, the component vertex set
`F.enteringTreeFinset l` induces a connected subgraph of `G`. -/
theorem connected_induce_enteringTreeFinset {G : SimpleGraph V} {F : Digraph V}
    (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {l : V} (hl : l ∈ F.enteringRootFinset) :
    (G.induce (F.enteringTreeFinset l : Set V)).Connected := by
  have hl_sink : F.IsSink l := mem_enteringRootFinset_iff.mp hl
  have hl_mem : l ∈ (F.enteringTreeFinset l : Set V) :=
    Finset.mem_coe.mpr (mem_enteringTreeFinset_iff.mpr .refl)
  have hT := hF.isEnteringTreeOn_enteringTreeVerts hl_sink
  rw [← coe_enteringTreeFinset F l] at hT
  have hT_le : F.restrictVerts (F.enteringTreeFinset l : Set V) ≤ G.toDigraph :=
    le_trans (F.restrictVerts_le _) hFD
  have hT' : G.toDigraph.IsEnteringTreeOn (F.enteringTreeFinset l : Set V) l
      (F.restrictVerts (F.enteringTreeFinset l : Set V)) :=
    ⟨hT_le, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩
  have hU_tree : G.IsUndirTreeOn (F.enteringTreeFinset l : Set V)
      (F.restrictVerts (F.enteringTreeFinset l : Set V)).toSimpleGraphInclusive :=
    ((SimpleGraph.enteringTreeOnEquivUndirTreeOn G (F.enteringTreeFinset l : Set V) hl_mem)
      ⟨_, hT'⟩).2
  exact hU_tree.2.2.2.connected.mono fun ⟨_, _⟩ ⟨_, _⟩ huv ↦ hU_tree.1 huv

/-- **Root-loop minimality**: for every minimal forest `F` of `k` trees in the barrier digraph and
every root `l` of `F`, the root `l` attains the minimum loop potential in its tree:
`p l l ≤ p t t` for all `t ∈ F.enteringTreeFinset l`. -/
theorem root_min_potential_of_mem_minEnteringForestsK {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {F : Digraph V} {k : ℕ}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k)
    {l : V} (hl : l ∈ F.enteringRootFinset) {t : V} (ht : t ∈ F.enteringTreeFinset l) :
    p l l ≤ p t t := by
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  rw [mem_enteringForestsK_iff] at hFk
  obtain ⟨hFD, hF_ef, _⟩ := hFk
  have hconn := connected_induce_enteringTreeFinset hFD hF_ef hl
  have hne_S : (F.enteringTreeFinset l).Nonempty := ⟨l, mem_enteringTreeFinset_iff.mpr .refl⟩
  obtain ⟨U, hU⟩ := exists_mem_minUndirTreesOn p (exists_mem_undirTreesOn_of_connected hne_S hconn)
  have hnu : nu G p (F.enteringTreeFinset l) = (undirWeight p U : WithTop ℝ) :=
    (mem_minUndirTreesOn_iff.mp hU).2.symm
  have hprop3 := property3 hF hl
  have hle_lam : lambdaBullet G.toDigraph (barrierWeight p) (F.enteringTreeFinset l) ≤
      lambdaBulletAt G.toDigraph (barrierWeight p) (F.enteringTreeFinset l) t := Finset.inf_le ht
  rw [hprop3.2.2.1, ← hprop3.2.2.2] at hle_lam
  have hl_S : l ∈ F.enteringTreeFinset l := mem_enteringTreeFinset_iff.mpr .refl
  rw [lambdaBulletAt_eq_nu G hp hl_S, lambdaBulletAt_eq_nu G hp ht, hnu,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle_lam
  linarith

/-- Loop infimum on `F.enteringTreeFinset l` equals `(p l l : WithTop ℝ)`. -/
theorem inf_diag_enteringTreeFinset_eq {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {F : Digraph V} {k : ℕ}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k)
    {l : V} (hl : l ∈ F.enteringRootFinset) :
    ((F.enteringTreeFinset l).inf fun t ↦ (p t t : WithTop ℝ)) = (p l l : WithTop ℝ) := by
  refine le_antisymm (Finset.inf_le (mem_enteringTreeFinset_iff.mpr .refl)) ?_
  refine Finset.le_inf fun t ht ↦ WithTop.coe_le_coe.mpr ?_
  exact root_min_potential_of_mem_minEnteringForestsK hp hF hl ht

/-- **Barrier increment identity**: on every component `S = F.enteringTreeFinset l` of a minimal
forest `F` of `k` trees in the barrier digraph,
$\lambda^\circ_{\mathcal{S}} - \lambda^\bullet_{\mathcal{S}} =
\min_{q \in \mathcal{S}, r \notin \mathcal{S}} p_{qr} - p_{ll}$. -/
theorem inc_eq_boundaryEdgeMinWeight_sub_diag {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {F : Digraph V} {k : ℕ}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k)
    {l : V} (hl : l ∈ F.enteringRootFinset) :
    withTopSub (lambdaCirc G.toDigraph (barrierWeight p) (F.enteringTreeFinset l))
        (lambdaBullet G.toDigraph (barrierWeight p) (F.enteringTreeFinset l)) =
      withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset l)) (p l l : WithTop ℝ) := by
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  rw [mem_enteringForestsK_iff] at hFk
  have hconn := connected_induce_enteringTreeFinset hFk.1 hFk.2.1 hl
  have hne : (F.enteringTreeFinset l).Nonempty := ⟨l, mem_enteringTreeFinset_iff.mpr .refl⟩
  rw [claim9 hp hne hconn, inf_diag_enteringTreeFinset_eq hp hF hl]

/-- **Minimum step increment in barrier form**: for a minimal forest `F` of `k` trees (`1 ≤ k`),
$\phi^{k-1} - \phi^k$ equals
$\min_{l \in \mathcal{K}_F} (\min_{q \in \mathcal{V}T^F_l, r \notin \mathcal{V}T^F_l} p_{qr} -
p_{ll})$. -/
theorem inf_inc_eq_boundary_sub_diag {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {F : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k) :
    withTopSub (phi G.toDigraph (barrierWeight p) (k - 1))
        (phi G.toDigraph (barrierWeight p) k) =
      F.enteringRootFinset.inf fun l ↦
        withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset l)) (p l l : WithTop ℝ) := by
  rw [corollary1 hk hF]
  exact Finset.inf_congr rfl fun l hl ↦ inc_eq_boundaryEdgeMinWeight_sub_diag hp hF hl

end GuidingConsiderations

section InfHelpers

private lemma finset_univ_inf_prod_eq {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂]
    [SemilatticeInf β] [OrderTop β] (g : α₁ → α₂ → β) :
    Finset.univ.inf (fun e : α₁ × α₂ ↦ g e.1 e.2) =
      Finset.univ.inf (fun a₁ : α₁ ↦ Finset.univ.inf (fun a₂ : α₂ ↦ g a₁ a₂)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun a₁ _ ↦ Finset.le_inf fun a₂ _ ↦ ?_
    exact Finset.inf_le (f := fun e : α₁ × α₂ ↦ g e.1 e.2) (Finset.mem_univ (a₁, a₂))
  · refine Finset.le_inf fun e _ ↦
      le_trans (Finset.inf_le (Finset.mem_univ e.1)) (Finset.inf_le (Finset.mem_univ e.2))

private lemma finset_univ_inf_coe_eq {α β : Type*} [SemilatticeInf β] [OrderTop β]
    (s : Finset α) (g : α → β) :
    Finset.univ.inf (fun x : ↥s ↦ g x.1) = s.inf g := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun a ha ↦ ?_
    exact Finset.inf_le (f := fun x : ↥s ↦ g x.1) (Finset.mem_univ (⟨a, ha⟩ : ↥s))
  · refine Finset.le_inf fun x _ ↦ Finset.inf_le x.2

private lemma finset_univ_inf_ite_top_eq_erase {α β : Type*} [SemilatticeInf β] [OrderTop β]
    (s : Finset α) (l : ↥s) (g : α → β) :
    Finset.univ.inf (fun i : ↥s ↦
        @ite β (l = i) (Classical.propDecidable _) ⊤ (g i.1)) =
      (@Finset.erase α (Classical.decEq α) s l.1).inf g := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun a ha ↦ ?_
    have ha' : a ≠ l.1 ∧ a ∈ s := (@Finset.mem_erase α (Classical.decEq α) a l.1 s).mp ha
    let i_sub : ↥s := ⟨a, ha'.2⟩
    have hne : l ≠ i_sub := fun h ↦ ha'.1 (congrArg Subtype.val h).symm
    refine le_trans (Finset.inf_le (f := fun j : ↥s ↦
      @ite β (l = j) (Classical.propDecidable _) ⊤ (g j.1)) (Finset.mem_univ i_sub)) ?_
    split_ifs with h
    · exact (hne h).elim
    · exact le_rfl
  · refine Finset.le_inf fun i _ ↦ ?_
    split_ifs with hli
    · exact le_top
    · have hi_mem : i.1 ∈ @Finset.erase α (Classical.decEq α) s l.1 :=
        (@Finset.mem_erase α (Classical.decEq α) i.1 l.1 s).mpr
          ⟨fun h ↦ hli (Subtype.ext h.symm), i.2⟩
      exact Finset.inf_le hi_mem

end InfHelpers

section EnlargedGraphs
variable {V : Type*} [Fintype V]

/-- Directed edges `(q, r)` of `G` with `q ∈ S₁` and `r ∈ S₂`. -/
noncomputable def crossEdgeFinset (G : SimpleGraph V) (S₁ S₂ : Finset V) :
    Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ e.1 ∈ S₁ ∧ e.2 ∈ S₂ ∧ G.Adj e.1 e.2)
    (Classical.decPred _) Finset.univ

theorem crossEdgeFinset_def (G : SimpleGraph V) (S₁ S₂ : Finset V) :
    crossEdgeFinset G S₁ S₂ =
      @Finset.filter (V × V) (fun e ↦ e.1 ∈ S₁ ∧ e.2 ∈ S₂ ∧ G.Adj e.1 e.2)
        (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_crossEdgeFinset_iff {G : SimpleGraph V} {S₁ S₂ : Finset V} {e : V × V} :
    e ∈ crossEdgeFinset G S₁ S₂ ↔ e.1 ∈ S₁ ∧ e.2 ∈ S₂ ∧ G.Adj e.1 e.2 := by
  simp [crossEdgeFinset_def]

/-- Minimum potential weight $\min_{q \in S_1, r \in S_2} p_{qr}$ of edges of `G` between `S₁`
and `S₂`, defaulting to `⊤` (`∞`) when no such edge exists. -/
noncomputable def crossMinWeight (G : SimpleGraph V) (p : V → V → ℝ)
    (S₁ S₂ : Finset V) : WithTop ℝ :=
  (crossEdgeFinset G S₁ S₂).inf fun e ↦ (p e.1 e.2 : WithTop ℝ)

theorem crossMinWeight_def (G : SimpleGraph V) (p : V → V → ℝ) (S₁ S₂ : Finset V) :
    crossMinWeight G p S₁ S₂ = (crossEdgeFinset G S₁ S₂).inf fun e ↦ (p e.1 e.2 : WithTop ℝ) := by
  rfl

theorem crossMinWeight_symm (G : SimpleGraph V) {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    (S₁ S₂ : Finset V) : crossMinWeight G p S₁ S₂ = crossMinWeight G p S₂ S₁ := by
  rw [crossMinWeight_def, crossMinWeight_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun e he ↦ ?_
    rw [mem_crossEdgeFinset_iff] at he
    have he' : (e.2, e.1) ∈ crossEdgeFinset G S₁ S₂ :=
      mem_crossEdgeFinset_iff.mpr ⟨he.2.1, he.1, he.2.2.symm⟩
    have hle : ((crossEdgeFinset G S₁ S₂).inf fun x ↦ (p x.1 x.2 : WithTop ℝ)) ≤
        (p e.2 e.1 : WithTop ℝ) :=
      Finset.inf_le (f := fun x : V × V ↦ (p x.1 x.2 : WithTop ℝ)) he'
    rwa [hp e.2 e.1] at hle
  · refine Finset.le_inf fun e he ↦ ?_
    rw [mem_crossEdgeFinset_iff] at he
    have he' : (e.2, e.1) ∈ crossEdgeFinset G S₂ S₁ :=
      mem_crossEdgeFinset_iff.mpr ⟨he.2.1, he.1, he.2.2.symm⟩
    have hle : ((crossEdgeFinset G S₂ S₁).inf fun x ↦ (p x.1 x.2 : WithTop ℝ)) ≤
        (p e.2 e.1 : WithTop ℝ) :=
      Finset.inf_le (f := fun x : V × V ↦ (p x.1 x.2 : WithTop ℝ)) he'
    rwa [hp e.2 e.1] at hle

/-- **Cross-tree partition of boundary edges**: for an entering forest `F` and root `l`,
minimizing `p q r` over `q ∈ F.enteringTreeFinset l` and `r ∉ F.enteringTreeFinset l` equals
minimizing `crossMinWeight G p (F.enteringTreeFinset l) (F.enteringTreeFinset i)` over roots
`i ≠ l` of `F`. -/
theorem boundaryEdgeMinWeight_eq_inf_crossMinWeight {F : Digraph V} (hF : F.IsEnteringForest)
    (G : SimpleGraph V) (p : V → V → ℝ) {l : V} (hl : l ∈ F.enteringRootFinset) :
    boundaryEdgeMinWeight G p (F.enteringTreeFinset l) =
      (@Finset.erase V (Classical.decEq V) F.enteringRootFinset l).inf fun i ↦
        crossMinWeight G p (F.enteringTreeFinset l) (F.enteringTreeFinset i) := by
  let _ : DecidableEq V := Classical.decEq V
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun i hi ↦ ?_
    rw [crossMinWeight_def]
    refine Finset.le_inf fun e he ↦ ?_
    rw [Finset.mem_erase] at hi
    rw [mem_crossEdgeFinset_iff] at he
    have he2_not : e.2 ∉ F.enteringTreeFinset l := fun hm ↦
      hi.1 (hF.eq_root_of_mem_enteringTreeVerts
        (mem_enteringRootFinset_iff.mp hi.2) (mem_enteringRootFinset_iff.mp hl)
        (mem_enteringTreeFinset_iff.mp he.2.1) (mem_enteringTreeFinset_iff.mp hm))
    exact Finset.inf_le (f := fun x : V × V ↦ (p x.1 x.2 : WithTop ℝ))
      (mem_boundaryEdgeFinset_iff.mpr ⟨he.1, he2_not, he.2.2⟩)
  · refine Finset.le_inf fun e he ↦ ?_
    rw [mem_boundaryEdgeFinset_iff] at he
    obtain ⟨i, ⟨hi_sink, hi_reach⟩, _⟩ := hF.existsUnique_root_reflTransGen e.2
    have hi_mem : i ∈ F.enteringRootFinset := mem_enteringRootFinset_iff.mpr hi_sink
    have hil : i ≠ l := fun h ↦ he.2.1 (mem_enteringTreeFinset_iff.mpr (h ▸ hi_reach))
    have hi_erase : i ∈ F.enteringRootFinset.erase l := Finset.mem_erase.mpr ⟨hil, hi_mem⟩
    have he_cross : e ∈ crossEdgeFinset G (F.enteringTreeFinset l) (F.enteringTreeFinset i) :=
      mem_crossEdgeFinset_iff.mpr ⟨he.1, mem_enteringTreeFinset_iff.mpr hi_reach, he.2.2⟩
    refine le_trans (Finset.inf_le hi_erase) ?_
    rw [crossMinWeight_def]
    exact Finset.inf_le (f := fun x : V × V ↦ (p x.1 x.2 : WithTop ℝ)) he_cross

/-- The enlarged simple graph $\mathsf{P}^k$ on the root set of `F`: distinct roots `l ≠ i` are
adjacent iff `G` has an edge between `F.enteringTreeFinset l.1` and
`F.enteringTreeFinset i.1`. -/
def enlargedGraph (F : Digraph V) (G : SimpleGraph V) :
    SimpleGraph ↥F.enteringRootFinset where
  Adj l i := l ≠ i ∧ ∃ q ∈ F.enteringTreeFinset l.1, ∃ r ∈ F.enteringTreeFinset i.1, G.Adj q r
  symm := ⟨fun _ _ ⟨hne, q, hq, r, hr, hqr⟩ ↦ ⟨hne.symm, r, hr, q, hq, hqr.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem enlargedGraph_def (F : Digraph V) (G : SimpleGraph V) :
    enlargedGraph F G =
      ⟨fun l i ↦ l ≠ i ∧ ∃ q ∈ F.enteringTreeFinset l.1, ∃ r ∈ F.enteringTreeFinset i.1,
          G.Adj q r,
        ⟨fun _ _ ⟨hne, q, hq, r, hr, hqr⟩ ↦ ⟨hne.symm, r, hr, q, hq, hqr.symm⟩⟩,
        ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩ := by rfl

@[simp] theorem enlargedGraph_adj {F : Digraph V} {G : SimpleGraph V}
    {l i : ↥F.enteringRootFinset} :
    (enlargedGraph F G).Adj l i ↔
      l ≠ i ∧ ∃ q ∈ F.enteringTreeFinset l.1, ∃ r ∈ F.enteringTreeFinset i.1, G.Adj q r := by
  rfl

/-- If `G` is connected and `F` is an entering forest, the enlarged graph `enlargedGraph F G`
is connected. -/
theorem enlargedGraph_connected_of_connected {F : Digraph V} (hF : F.IsEnteringForest)
    {G : SimpleGraph V} (hG : G.Connected) : (enlargedGraph F G).Connected := by
  have hne : Nonempty ↥F.enteringRootFinset := by
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨r, ⟨hr, _⟩, _⟩ := hF.existsUnique_root_reflTransGen v₀
    exact ⟨⟨r, mem_enteringRootFinset_iff.mpr hr⟩⟩
  refine { preconnected := fun l i ↦ ?_, nonempty := hne }
  let rOf (x : V) : ↥F.enteringRootFinset :=
    ⟨F.enteringRoot hF x, mem_enteringRootFinset_iff.mpr (F.enteringRoot_spec hF x).1⟩
  have hr_self : ∀ u : ↥F.enteringRootFinset, rOf u.1 = u := fun u ↦ by
    apply Subtype.ext
    rw [enteringRoot_eq_iff]
    exact ⟨mem_enteringRootFinset_iff.mp u.2, .refl⟩
  have hreach_walk : ∀ {a b : V}, G.Walk a b → (enlargedGraph F G).Reachable (rOf a) (rOf b) := by
    intro a b w
    induction w with
    | nil => exact .refl _
    | @cons u v c huv _ ih =>
      refine Reachable.trans ?_ ih
      by_cases heq : rOf u = rOf v
      · rw [heq]
      · refine Adj.reachable ?_
        rw [enlargedGraph_adj]
        refine ⟨heq, u, ?_, v, ?_, huv⟩
        · exact mem_enteringTreeFinset_iff.mpr (F.enteringRoot_spec hF u).2
        · exact mem_enteringTreeFinset_iff.mpr (F.enteringRoot_spec hF v).2
  obtain ⟨w⟩ := hG.preconnected l.1 i.1
  simpa only [hr_self l, hr_self i] using hreach_walk w

/-- Enlarged potential matrix $p^k_{li}$ in `WithTop ℝ`: $p^k_{ll} = p_{ll}$ on loops,
$p^k_{li} = \min_{q \in \mathcal{V}T^F_l, r \in \mathcal{V}T^F_i} p_{qr}$ for `l ≠ i`, and `⊤`
(`∞`) when no edge connects the two trees. -/
noncomputable def enlargedPotentialWeight (F : Digraph V) (G : SimpleGraph V)
    (p : V → V → ℝ) (l i : ↥F.enteringRootFinset) : WithTop ℝ :=
  @ite (WithTop ℝ) (l = i) (Classical.propDecidable _) (p l.1 l.1 : WithTop ℝ)
    (crossMinWeight G p (F.enteringTreeFinset l.1) (F.enteringTreeFinset i.1))

theorem enlargedPotentialWeight_def (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    (l i : ↥F.enteringRootFinset) :
    enlargedPotentialWeight F G p l i =
      @ite (WithTop ℝ) (l = i) (Classical.propDecidable _) (p l.1 l.1 : WithTop ℝ)
        (crossMinWeight G p (F.enteringTreeFinset l.1) (F.enteringTreeFinset i.1)) := by rfl

@[simp] theorem enlargedPotentialWeight_diag (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    (l : ↥F.enteringRootFinset) :
    enlargedPotentialWeight F G p l l = (p l.1 l.1 : WithTop ℝ) := by
  simp [enlargedPotentialWeight_def]

theorem enlargedPotentialWeight_of_ne (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    {l i : ↥F.enteringRootFinset} (hne : l ≠ i) :
    enlargedPotentialWeight F G p l i =
      crossMinWeight G p (F.enteringTreeFinset l.1) (F.enteringTreeFinset i.1) := by
  rw [enlargedPotentialWeight_def]
  split_ifs with h
  · exact (hne h).elim
  · rfl

theorem enlargedPotentialWeight_symm (F : Digraph V) (G : SimpleGraph V) {p : V → V → ℝ}
    (hp : ∀ u v, p u v = p v u) (l i : ↥F.enteringRootFinset) :
    enlargedPotentialWeight F G p l i = enlargedPotentialWeight F G p i l := by
  by_cases h : l = i
  · subst h; rfl
  · rw [enlargedPotentialWeight_of_ne F G p h, enlargedPotentialWeight_of_ne F G p (Ne.symm h),
      crossMinWeight_symm G hp]

/-- Finite real-valued version of `enlargedPotentialWeight` (taking finite value `p^k_{li}` on
diagonal loops and edges of `enlargedGraph F G`, and `0` on non-edges). -/
noncomputable def enlargedPotentialReal (F : Digraph V) (G : SimpleGraph V)
    (p : V → V → ℝ) (l i : ↥F.enteringRootFinset) : ℝ :=
  match enlargedPotentialWeight F G p l i with
  | (r : ℝ) => r
  | ⊤ => 0

theorem enlargedPotentialReal_def (F : Digraph V) (G : SimpleGraph V)
    (p : V → V → ℝ) (l i : ↥F.enteringRootFinset) :
    enlargedPotentialReal F G p l i =
      match enlargedPotentialWeight F G p l i with
      | (r : ℝ) => r
      | ⊤ => 0 := by rfl

theorem enlargedPotentialReal_of_eq_coe {F : Digraph V} {G : SimpleGraph V} {p : V → V → ℝ}
    {l i : ↥F.enteringRootFinset} {r : ℝ}
    (h : enlargedPotentialWeight F G p l i = (r : WithTop ℝ)) :
    enlargedPotentialReal F G p l i = r := by
  rw [enlargedPotentialReal_def, h]

theorem enlargedPotentialReal_symm (F : Digraph V) (G : SimpleGraph V) {p : V → V → ℝ}
    (hp : ∀ u v, p u v = p v u) (l i : ↥F.enteringRootFinset) :
    enlargedPotentialReal F G p l i = enlargedPotentialReal F G p i l := by
  rw [enlargedPotentialReal_def, enlargedPotentialReal_def,
    enlargedPotentialWeight_symm F G hp l i]

@[simp] theorem enlargedPotentialReal_diag (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    (l : ↥F.enteringRootFinset) :
    enlargedPotentialReal F G p l l = p l.1 l.1 := by
  simp [enlargedPotentialReal_def, enlargedPotentialWeight_diag]

theorem enlargedPotentialWeight_eq_coe_of_adj (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    {l i : ↥F.enteringRootFinset} (hadj : (enlargedGraph F G).Adj l i) :
    enlargedPotentialWeight F G p l i = (enlargedPotentialReal F G p l i : WithTop ℝ) := by
  obtain ⟨hne, q, hq, r, hr, hqr⟩ := enlargedGraph_adj.mp hadj
  have hcross_ne : (crossEdgeFinset G (F.enteringTreeFinset l.1)
      (F.enteringTreeFinset i.1)).Nonempty :=
    ⟨(q, r), mem_crossEdgeFinset_iff.mpr ⟨hq, hr, hqr⟩⟩
  obtain ⟨e, _, he_eq⟩ := Finset.exists_mem_eq_inf
    (crossEdgeFinset G (F.enteringTreeFinset l.1) (F.enteringTreeFinset i.1)) hcross_ne
    (fun e ↦ (p e.1 e.2 : WithTop ℝ))
  have hw : enlargedPotentialWeight F G p l i = (p e.1 e.2 : WithTop ℝ) := by
    rw [enlargedPotentialWeight_of_ne F G p hne, crossMinWeight_def, he_eq]
  rw [enlargedPotentialReal_of_eq_coe hw, hw]

/-- Enlarged barrier weight matrix $v^k_{li}$ in `WithTop ℝ`: $v^k_{li} = p^k_{li} - p_{ll}$ for
`l ≠ i` (`⊤` on missing edges and diagonal `l = i`). -/
noncomputable def enlargedBarrierWeight (F : Digraph V) (G : SimpleGraph V)
    (p : V → V → ℝ) (l i : ↥F.enteringRootFinset) : WithTop ℝ :=
  @ite (WithTop ℝ) (l = i) (Classical.propDecidable _) ⊤
    (withTopSub (enlargedPotentialWeight F G p l i) (p l.1 l.1 : WithTop ℝ))

theorem enlargedBarrierWeight_def (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    (l i : ↥F.enteringRootFinset) :
    enlargedBarrierWeight F G p l i =
      @ite (WithTop ℝ) (l = i) (Classical.propDecidable _) ⊤
        (withTopSub (enlargedPotentialWeight F G p l i) (p l.1 l.1 : WithTop ℝ)) := by rfl

@[simp] theorem enlargedBarrierWeight_diag (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    (l : ↥F.enteringRootFinset) : enlargedBarrierWeight F G p l l = ⊤ := by
  simp [enlargedBarrierWeight_def]

theorem enlargedBarrierWeight_of_ne (F : Digraph V) (G : SimpleGraph V) (p : V → V → ℝ)
    {l i : ↥F.enteringRootFinset} (hne : l ≠ i) :
    enlargedBarrierWeight F G p l i =
      withTopSub (enlargedPotentialWeight F G p l i) (p l.1 l.1 : WithTop ℝ) := by
  rw [enlargedBarrierWeight_def]
  split_ifs with h
  · exact (hne h).elim
  · rfl

/-- On every arc `(l, i)` of `(enlargedGraph F G).toDigraph`, `enlargedBarrierWeight F G p l i`
coincides with `barrierWeight (enlargedPotentialReal F G p) l i`. -/
theorem enlargedBarrierWeight_eq_barrierWeight_of_adj (F : Digraph V) (G : SimpleGraph V)
    (p : V → V → ℝ) {l i : ↥F.enteringRootFinset} (hadj : (enlargedGraph F G).Adj l i) :
    enlargedBarrierWeight F G p l i =
      (barrierWeight (enlargedPotentialReal F G p) l i : WithTop ℝ) := by
  rw [enlargedBarrierWeight_of_ne F G p hadj.ne, enlargedPotentialWeight_eq_coe_of_adj F G p hadj,
    withTopSub_coe_coe, barrierWeight_apply, enlargedPotentialReal_diag]

/-- **Minimum enlarged barrier identity**: for a minimal forest `F` of `k` trees in the barrier
digraph, minimizing $v^k_{li}$ over pairs `(l, i)` equals
$\min_{l \in \mathcal{K}_F} (\lambda^\circ_{\mathcal{V}T^F_l} -
\lambda^\bullet_{\mathcal{V}T^F_l})$ (and hence $\phi^{k-1} - \phi^k$ when $1 \le k$). -/
theorem enlargedBarrier_inf_eq {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {F : Digraph V} {k : ℕ} (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k) :
    Finset.univ.inf (fun e : ↥F.enteringRootFinset × ↥F.enteringRootFinset ↦
        enlargedBarrierWeight F G p e.1 e.2) =
      F.enteringRootFinset.inf fun l ↦
        withTopSub (lambdaCirc G.toDigraph (barrierWeight p) (F.enteringTreeFinset l))
          (lambdaBullet G.toDigraph (barrierWeight p) (F.enteringTreeFinset l)) := by
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  rw [mem_enteringForestsK_iff] at hFk
  have hF_ef := hFk.2.1
  have h_row : ∀ l : ↥F.enteringRootFinset,
      Finset.univ.inf (fun i ↦ enlargedBarrierWeight F G p l i) =
        withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset l.1))
          (p l.1 l.1 : WithTop ℝ) := by
    intro l
    have hcongr : Finset.univ.inf (fun i : ↥F.enteringRootFinset ↦
          enlargedBarrierWeight F G p l i) =
        Finset.univ.inf (fun i : ↥F.enteringRootFinset ↦
          @ite (WithTop ℝ) (l = i) (Classical.propDecidable _) ⊤
            (withTopSub (crossMinWeight G p (F.enteringTreeFinset l.1)
              (F.enteringTreeFinset i.1)) (p l.1 l.1 : WithTop ℝ))) := by
      refine Finset.inf_congr rfl fun i _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp
      · rw [enlargedBarrierWeight_of_ne F G p hli, enlargedPotentialWeight_of_ne F G p hli]
        split_ifs
        rfl
    rw [hcongr,
      finset_univ_inf_ite_top_eq_erase F.enteringRootFinset l
        (fun m ↦ withTopSub (crossMinWeight G p (F.enteringTreeFinset l.1)
          (F.enteringTreeFinset m)) (p l.1 l.1 : WithTop ℝ)),
      boundaryEdgeMinWeight_eq_inf_crossMinWeight hF_ef G p l.2, finset_inf_withTopSub_coe]
  rw [finset_univ_inf_prod_eq (enlargedBarrierWeight F G p),
    Finset.inf_congr rfl fun l _ ↦ h_row l,
    finset_univ_inf_coe_eq F.enteringRootFinset
      (fun m ↦ withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset m))
        (p m m : WithTop ℝ))]
  exact Finset.inf_congr rfl fun l hl ↦ (inc_eq_boundaryEdgeMinWeight_sub_diag hp hF hl).symm

end EnlargedGraphs

end Papers.arxiv_2504_14484
