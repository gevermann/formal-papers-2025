module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.CartesianTree

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-!
# High-Level Approximation Algorithm (`algo:highest-level-approx`, Theorem 4)

This module formalizes Section 3 of Bathie and Lagarde (`arXiv:2503.13409`):

* Algorithm 1 (`algo:highest-level-approx`, `main.tex` lines 489–499): constructing the
  dendrogram ultrametric from a $\gamma$-Kruskal tree `T` and an $\alpha$-approximation `acw` of
  its cut weights via the Cartesian tree of `(T, acw)`.
* **Theorem 4 (`thm:main-approx`, [CKL20, Theorem 3.1], `main.tex` lines 501–504)** proved
  unconditionally under standard Lean axioms: for every $\gamma \ge 1$ and $\alpha \ge 1$, the
  output of Algorithm 1 is a $(\gamma \cdot \alpha)$-approximation of $\mathrm{BUF}_\infty$.
* Exact $\gamma = 1$ / $\alpha = 1$ optimality (`mst_isOneKruskalTree`, `exact_buf_of_isMST`):
  any minimum spanning tree of the complete graph is a $1$-Kruskal tree and yields an exact optimal
  solution of $\mathrm{BUF}_\infty$ with exact cut weights.
* Formalization-note counterexamples (`counterexample_literal_cutWeight_L392` and
  `counterexample_untiebroken_cutWeight_equal_weights`) demonstrating why the literal `≤` sign in
  `main.tex` line 392 and untie-broken `≥` on equal edge weights both fail.

## Main definitions

* `Papers.arxiv_2503_13409.acwSym2`
* `Papers.arxiv_2503_13409.highLevelApproxDendrogram`
* `Papers.arxiv_2503_13409.highLevelApproxUltrametric`

## Main results

* `Papers.arxiv_2503_13409.highLevelApprox_isBufApprox` (Theorem 4 / `thm:main-approx`)
* `Papers.arxiv_2503_13409.mst_isOneKruskalTree`
* `Papers.arxiv_2503_13409.exact_buf_of_isMST`
* `Papers.arxiv_2503_13409.counterexample_literal_cutWeight_L392`
* `Papers.arxiv_2503_13409.counterexample_untiebroken_cutWeight_equal_weights`
-/

public section

namespace Papers.arxiv_2503_13409

open SimpleGraph

section Lifting

variable {V : Type*}

/-- Lifting an edge-indexed weight function on `ord : OrderedTreeEdges T w` to `Sym2 V → ℝ`. -/
noncomputable def acwSym2 {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (ord : OrderedTreeEdges T w) (acw : Fin ord.edges.length → ℝ) (e : Sym2 V) : ℝ := by
  classical
  exact if h : ∃ i : Fin ord.edges.length, e = s((ord.edges[i.1]).1, (ord.edges[i.1]).2) then
    acw (Classical.choose h)
  else 0

/-- Evaluation of `acwSym2` on an indexed edge of `ord`. -/
theorem acwSym2_getElem {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (ord : OrderedTreeEdges T w) (acw : Fin ord.edges.length → ℝ)
    (i : Fin ord.edges.length) :
    acwSym2 ord acw s((ord.edges[i.1]).1, (ord.edges[i.1]).2) = acw i := by
  classical
  have hex : ∃ j : Fin ord.edges.length,
      s((ord.edges[i.1]).1, (ord.edges[i.1]).2) =
        s((ord.edges[j.1]).1, (ord.edges[j.1]).2) := ⟨i, rfl⟩
  simp only [acwSym2, hex, ↓reduceDIte]
  congr 1
  set j := Classical.choose hex
  have hj : s((ord.edges[i.1]).1, (ord.edges[i.1]).2) =
      s((ord.edges[j.1]).1, (ord.edges[j.1]).2) := Classical.choose_spec hex
  have hadj := ord.mem_edgeSet _ (List.getElem_mem i.2)
  have h1 := ord.indexOf_unique hadj i rfl
  have h2 := ord.indexOf_unique hadj j hj
  exact h2.symm.trans h1

/-- Evaluation of `acwSym2` on any tree edge via `ord.indexOf`. -/
theorem acwSym2_eq_indexOf {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (ord : OrderedTreeEdges T w) (acw : Fin ord.edges.length → ℝ)
    {u v : V} (huv : T.Adj u v) :
    acwSym2 ord acw s(u, v) = acw (ord.indexOf huv) := by
  rw [ord.indexOf_spec huv]
  exact acwSym2_getElem ord acw (ord.indexOf huv)

/-- Helper: splitting a simple path `q` at a dart `d' ∈ q.darts` yields prefix and suffix walks
avoiding the edge `d'.edge`. -/
private theorem split_path_at_dart {T : SimpleGraph V} {a b : V}
    (q : T.Walk a b) (hq : q.IsPath) {d' : T.Dart} (hd' : d' ∈ q.darts) :
    ∃ (q₁ : T.Walk a d'.fst) (q₂ : T.Walk d'.snd b),
      (∀ e ∈ q₁.edges, e ∈ q.edges ∧ e ≠ d'.edge) ∧
      (∀ e ∈ q₂.edges, e ∈ q.edges ∧ e ≠ d'.edge) := by
  induction q with
  | nil => simp at hd'
  | @cons x y z hxy q' ih =>
    simp only [Walk.darts_cons, List.mem_cons] at hd'
    rcases hd' with rfl | hd'
    · refine ⟨Walk.nil, q', fun _ h ↦ by simp at h, fun e he ↦ ?_⟩
      refine ⟨List.mem_cons_of_mem _ he, fun heq ↦ ?_⟩
      have hnd := hq.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      rw [heq] at he
      exact hnd.1 he
    · obtain ⟨q₁, q₂, h1, h2⟩ := ih hq.of_cons hd'
      refine ⟨Walk.cons hxy q₁, q₂, fun e he ↦ ?_,
        fun e he ↦ ⟨List.mem_cons_of_mem _ (h2 e he).1, (h2 e he).2⟩⟩
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨List.mem_cons_self, fun heq ↦ ?_⟩
        have hnd := hq.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        have hmem' : d'.edge ∈ q'.edges := List.mem_map.mpr ⟨d', hd', rfl⟩
        exact hnd.1 (heq.symm ▸ hmem')
      · exact ⟨List.mem_cons_of_mem _ (h1 e he).1, (h1 e he).2⟩

/-- Helper: a walk in `T` whose edges all precede index `k` in `ord` stays in `prefixGraph k`. -/
private theorem reachable_prefixGraph_of_walk {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (ord : OrderedTreeEdges T w) {k : ℕ} {u v : V} (p : T.Walk u v)
    (hp : ∀ e ∈ p.edges, ∃ j : Fin ord.edges.length,
      j.1 < k ∧ e = s((ord.edges[j.1]).1, (ord.edges[j.1]).2)) :
    (ord.prefixGraph k).Reachable u v := by
  induction p with
  | nil => exact .rfl
  | @cons a b c hab p ih =>
    obtain ⟨j, hjk, hsym⟩ := hp s(a, b) (by simp)
    have hadj_pre : (ord.prefixGraph k).Adj a b := by
      rw [OrderedTreeEdges.prefixGraph_adj]
      refine ⟨⟨ord.edges[j.1], ?_, hsym⟩, hab.ne⟩
      rw [List.mem_iff_getElem]
      exact ⟨j.1, by simp [Nat.lt_min.mpr ⟨hjk, j.2⟩], by simp⟩
    exact hadj_pre.reachable.trans (ih fun e he ↦ hp e (List.mem_cons_of_mem _ he))

end Lifting

section HighLevel

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- Every tree edge in a metric space has strictly positive cut weight. -/
theorem cutWeight_pos {T : SimpleGraph X} {w : Sym2 X → ℝ}
    (ord : OrderedTreeEdges T w) (i : Fin ord.edges.length) :
    0 < ord.cutWeight i := by
  have hadj := ord.mem_edgeSet _ (List.getElem_mem i.2)
  have hpos : 0 < dist (ord.edges[i.1]).1 (ord.edges[i.1]).2 := dist_pos.mpr hadj.ne
  exact hpos.trans_le (ord.dist_le_cutWeight i
    ((ord.mem_leftComponent i).mpr .rfl) ((ord.mem_rightComponent i).mpr .rfl))

/-- Any `α`-approximation of cut weights is strictly positive on every tree edge. -/
theorem acwSym2_pos_of_isApproxCutWeight {T : SimpleGraph X} {w : Sym2 X → ℝ}
    (ord : OrderedTreeEdges T w) {α : ℝ} {acw : Fin ord.edges.length → ℝ}
    (hacw : IsApproxCutWeight α ord.cutWeight acw) :
    ∀ e ∈ T.edgeSet, 0 < acwSym2 ord acw e := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := T.mem_edgeSet.mp he
    rw [acwSym2_eq_indexOf ord acw huv]
    exact (cutWeight_pos ord (ord.indexOf huv)).trans_le (hacw.le_acw (ord.indexOf huv))

/-- **Algorithm 1 (`algo:highest-level-approx`, `main.tex` lines 489–499)** dendrogram: the
Cartesian tree of spanning tree `T` with respect to approximate cut weights `acw`. -/
noncomputable def highLevelApproxDendrogram [DecidableEq X] {T : SimpleGraph X}
    (hT : T.IsTree) (ord : OrderedTreeEdges T sym2Dist) (acw : Fin ord.edges.length → ℝ) :
    Dendrogram X :=
  cartesianTree hT (acwSym2 ord acw)

/-- **Algorithm 1 (`algo:highest-level-approx`, `main.tex` lines 489–499)** output ultrametric:
the ultrametric induced by the Cartesian tree of `T` with respect to `acw`. -/
noncomputable def highLevelApproxUltrametric [DecidableEq X] {T : SimpleGraph X}
    (hT : T.IsTree) (ord : OrderedTreeEdges T sym2Dist) {α : ℝ}
    (acw : Fin ord.edges.length → ℝ) (hacw : IsApproxCutWeight α ord.cutWeight acw) :
    UltrametricOn X :=
  (highLevelApproxDendrogram hT ord acw).toUltrametric
    (cartesianTree_isValid hT (acwSym2_pos_of_isApproxCutWeight ord hacw))
    (cartesianTree_leaves hT (acwSym2_pos_of_isApproxCutWeight ord hacw))

/-- The ultrametric returned by Algorithm 1 equals `pathMaxDist hT (acwSym2 ord acw)`. -/
theorem highLevelApproxUltrametric_dist [DecidableEq X] {T : SimpleGraph X}
    (hT : T.IsTree) (ord : OrderedTreeEdges T sym2Dist) {α : ℝ}
    (acw : Fin ord.edges.length → ℝ) (hacw : IsApproxCutWeight α ord.cutWeight acw)
    (u v : X) :
    (highLevelApproxUltrametric hT ord acw hacw).dist u v =
      pathMaxDist hT (acwSym2 ord acw) u v := by
  unfold highLevelApproxUltrametric highLevelApproxDendrogram
  rw [Dendrogram.toUltrametric_dist]
  exact cartesianTree_lcaWeight_eq_pathMax hT (acwSym2_pos_of_isApproxCutWeight ord hacw) u v

omit [MetricSpace X] in
/-- Splitting a simple path `p` in `T` at its maximum-index edge `e₀` in `ord` places the two
endpoints `u, v` in opposite cut components `L(i₀)` and `R(i₀)`. -/
private theorem endpoints_in_components_of_max_index {T : SimpleGraph X} {w : Sym2 X → ℝ}
    (ord : OrderedTreeEdges T w) {u v : X} (p : T.Walk u v) (hp : p.IsPath)
    (hne : u ≠ v) :
    ∃ i₀ : Fin ord.edges.length,
      s((ord.edges[i₀.1]).1, (ord.edges[i₀.1]).2) ∈ p.edges ∧
      ((u ∈ ord.leftComponent i₀ ∧ v ∈ ord.rightComponent i₀) ∨
       (v ∈ ord.leftComponent i₀ ∧ u ∈ ord.rightComponent i₀)) := by
  classical
  have hne_edges : p.edges ≠ [] := fun h0 ↦ hne (Walk.Nil.eq (Walk.edges_eq_nil.mp h0))
  let idxOfEdge : Sym2 X → ℕ := fun e ↦
    if h : ∃ i : Fin ord.edges.length, e = s((ord.edges[i.1]).1, (ord.edges[i.1]).2) then
      (Classical.choose h).1
    else 0
  have hmem_idx : ∀ e ∈ p.edges,
      ∃ i : Fin ord.edges.length, e = s((ord.edges[i.1]).1, (ord.edges[i.1]).2) := fun e he ↦ by
    have heT : e ∈ T.edgeSet := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.Adj x y := T.mem_edgeSet.mp heT
      exact ⟨ord.indexOf hxy, ord.indexOf_spec hxy⟩
  have hidx_eq : ∀ (e : Sym2 X) (i : Fin ord.edges.length),
      e = s((ord.edges[i.1]).1, (ord.edges[i.1]).2) → idxOfEdge e = i.1 := by
    intro e i hsym
    have hex : ∃ j : Fin ord.edges.length, e = s((ord.edges[j.1]).1, (ord.edges[j.1]).2) :=
      ⟨i, hsym⟩
    simp only [idxOfEdge, hex, ↓reduceDIte]
    have hj := Classical.choose_spec hex
    have hadj := ord.mem_edgeSet _ (List.getElem_mem i.2)
    have h1 := ord.indexOf_unique hadj i rfl
    have h2 := ord.indexOf_unique hadj (Classical.choose hex) (hsym.symm.trans hj)
    exact congrArg Fin.val (h2.symm.trans h1)
  have hfin_ne : p.edges.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil p.edges hne_edges with ⟨e, he⟩
    exact ⟨e, List.mem_toFinset.mpr he⟩
  obtain ⟨e₀, he₀_fin, he₀_max⟩ := Finset.exists_max_image p.edges.toFinset idxOfEdge hfin_ne
  have he₀ : e₀ ∈ p.edges := List.mem_toFinset.mp he₀_fin
  obtain ⟨i₀, hsym₀⟩ := hmem_idx e₀ he₀
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp he₀
  obtain ⟨q₁, q₂, hq₁, hq₂⟩ := split_path_at_dart p hp hd
  have hlt_of_ne : ∀ e, e ∈ p.edges → e ≠ e₀ →
      ∃ j : Fin ord.edges.length,
        j.1 < i₀.1 ∧ e = s((ord.edges[j.1]).1, (ord.edges[j.1]).2) := by
    intro e he hne_e
    obtain ⟨j, hsym_j⟩ := hmem_idx e he
    have hle : j.1 ≤ i₀.1 := by
      have h1 := he₀_max e (List.mem_toFinset.mpr he)
      rwa [hidx_eq e j hsym_j, hidx_eq e₀ i₀ hsym₀] at h1
    have hne_ji : j.1 ≠ i₀.1 := fun heq ↦ by
      have hji : j = i₀ := Fin.ext heq
      subst hji
      exact hne_e (hsym_j.trans hsym₀.symm)
    exact ⟨j, lt_of_le_of_ne hle hne_ji, hsym_j⟩
  have hr₁ : (ord.prefixGraph i₀.1).Reachable u d.fst :=
    reachable_prefixGraph_of_walk ord q₁ fun e he ↦
      hlt_of_ne e (hq₁ e he).1 (hde ▸ (hq₁ e he).2)
  have hr₂ : (ord.prefixGraph i₀.1).Reachable d.snd v :=
    reachable_prefixGraph_of_walk ord q₂ fun e he ↦
      hlt_of_ne e (hq₂ e he).1 (hde ▸ (hq₂ e he).2)
  refine ⟨i₀, hsym₀ ▸ he₀, ?_⟩
  have hpair : s(d.fst, d.snd) = s((ord.edges[i₀.1]).1, (ord.edges[i₀.1]).2) :=
    hde.trans hsym₀
  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨(ord.mem_leftComponent i₀).mpr (h1 ▸ hr₁.symm),
      (ord.mem_rightComponent i₀).mpr (h2 ▸ hr₂)⟩
  · right
    exact ⟨(ord.mem_leftComponent i₀).mpr (h2 ▸ hr₂),
      (ord.mem_rightComponent i₀).mpr (h1 ▸ hr₁.symm)⟩

/-- **Theorem 4 (`thm:main-approx`, [CKL20, Theorem 3.1], `main.tex` lines 501–504)**:
for any $\gamma \ge 1$, $\alpha \ge 1$, any $\gamma$-Kruskal tree `T` of the complete metric
graph on `X`, any non-decreasing edge ordering `ord` of `T`, and any $\alpha$-approximation `acw`
of the cut weights of `(T, ord)`, the ultrametric returned by Algorithm 1 is a
$(\gamma \cdot \alpha)$-approximation of $\mathrm{BUF}_\infty$. -/
theorem highLevelApprox_isBufApprox [DecidableEq X] [Nontrivial X]
    {γ α : ℝ} (hγ : 1 ≤ γ) (hα : 1 ≤ α) {T : SimpleGraph X}
    (hKT : IsGammaKruskalTree (⊤ : SimpleGraph X) sym2Dist γ T)
    (ord : OrderedTreeEdges T sym2Dist) (acw : Fin ord.edges.length → ℝ)
    (hacw : IsApproxCutWeight α ord.cutWeight acw) :
    IsBufApprox (γ * α) (highLevelApproxUltrametric hKT.isTree ord acw hacw) := by
  set hT := hKT.isTree
  set Δ := highLevelApproxUltrametric hT ord acw hacw
  -- Step 1: Domination (`dist u v ≤ Δ.dist u v`).
  have hdom : Dominates Δ := dominates_iff.mpr fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv
    · simp [Δ.dist_self]
    · obtain ⟨i₀, hi₀_mem, hcomp⟩ :=
        endpoints_in_components_of_max_index ord (treePath hT u v) (treePath_isPath hT u v) huv
      have hdist_le : dist u v ≤ ord.cutWeight i₀ := by
        rcases hcomp with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
        · exact ord.dist_le_cutWeight i₀ huL hvR
        · rw [_root_.dist_comm]
          exact ord.dist_le_cutWeight i₀ hvL huR
      have hcw_le : ord.cutWeight i₀ ≤ acw i₀ := hacw.le_acw i₀
      have hacw_le : acw i₀ ≤ Δ.dist u v := by
        rw [highLevelApproxUltrametric_dist, pathMaxDist_eq_walkMaxWeight,
          ← acwSym2_getElem ord acw i₀]
        exact le_walkMaxWeight_of_mem_edges hi₀_mem
      exact hdist_le.trans (hcw_le.trans hacw_le)
  -- Step 2: Upper bound against every dominating ultrametric `Δ'`.
  refine isBufApprox_of_forall_le (by nlinarith) hdom fun Δ' hdom' ↦ ?_
  rw [distortionRatio_le_iff]
  intro u v
  rcases eq_or_ne u v with rfl | huv
  · simp [Δ.dist_self]
  · have hnil : ¬ (treePath hT u v).Nil := fun hn ↦ huv (Walk.Nil.eq hn)
    have hacw_pos := acwSym2_pos_of_isApproxCutWeight ord hacw
    obtain ⟨e₁, he₁_mem, he₁_eq⟩ := exists_mem_edges_walkMaxWeight_eq (treePath hT u v) hnil
      fun e he ↦ (hacw_pos e ((treePath hT u v).edges_subset_edgeSet he)).le
    have hΔ_eq : Δ.dist u v = acwSym2 ord acw e₁ := by
      rw [highLevelApproxUltrametric_dist, pathMaxDist_eq_walkMaxWeight, he₁_eq]
    have he₁T : e₁ ∈ T.edgeSet := (treePath hT u v).edges_subset_edgeSet he₁_mem
    obtain ⟨i₁, hsym₁⟩ : ∃ i₁ : Fin ord.edges.length,
        e₁ = s((ord.edges[i₁.1]).1, (ord.edges[i₁.1]).2) := by
      induction e₁ using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a b := T.mem_edgeSet.mp he₁T
        exact ⟨ord.indexOf hab, ord.indexOf_spec hab⟩
    have hacw_le : acwSym2 ord acw e₁ ≤ α * ord.cutWeight i₁ := by
      rw [hsym₁, acwSym2_getElem]
      exact hacw.acw_le i₁
    obtain ⟨x, hxL, y, hyR, hcw_eq⟩ := ord.exists_mem_cutWeight_eq i₁
    obtain ⟨px⟩ := ((ord.mem_leftComponent i₁).mp hxL).symm
    obtain ⟨py⟩ := (ord.mem_rightComponent i₁).mp hyR
    have hadj₁ : T.Adj (ord.edges[i₁.1]).1 (ord.edges[i₁.1]).2 :=
      ord.mem_edgeSet _ (List.getElem_mem i₁.2)
    let q : T.Walk x y :=
      (px.mapLe (ord.prefixGraph_le i₁.1)).append
        (Walk.cons hadj₁ (py.mapLe (ord.prefixGraph_le i₁.1)))
    have hq_wt : ∀ e ∈ q.edges, sym2Dist e ≤ sym2Dist e₁ := by
      intro e he
      rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
      rcases he with h1 | rfl | h2
      · rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at h1
        have heP := px.edges_subset_edgeSet h1
        induction e using Sym2.ind with
        | _ a b =>
          rw [hsym₁]
          exact ord.weight_le_of_prefixGraph_adj i₁.2 ((ord.prefixGraph i₁.1).mem_edgeSet.mp heP)
      · rw [hsym₁]
      · rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at h2
        have heP := py.edges_subset_edgeSet h2
        induction e using Sym2.ind with
        | _ a b =>
          rw [hsym₁]
          exact ord.weight_le_of_prefixGraph_adj i₁.2 ((ord.prefixGraph i₁.1).mem_edgeSet.mp heP)
    have hD'_nonneg : 0 ≤ distortionRatio Δ' :=
      zero_le_one.trans (one_le_distortionRatio hdom')
    have hdist_xy : dist x y ≤ distortionRatio Δ' * sym2Dist e₁ := by
      have h1 : dist x y ≤ Δ'.dist x y := hdom'.le x y
      have h2 : Δ'.dist x y ≤ walkMaxWeight (Sym2.lift ⟨Δ'.dist, Δ'.dist_comm⟩) q :=
        Δ'.dist_le_walkMaxWeight q
      have h3 : walkMaxWeight (Sym2.lift ⟨Δ'.dist, Δ'.dist_comm⟩) q ≤
          distortionRatio Δ' * sym2Dist e₁ := by
        refine walkMaxWeight_le_of_forall (mul_nonneg hD'_nonneg ?_) fun e he ↦ ?_
        · induction e₁ using Sym2.ind with
          | _ a b => exact dist_nonneg
        · have hle_e₁ := hq_wt e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.lift_mk]
            exact (dist_le_distortionRatio_mul Δ' a b).trans
              (mul_le_mul_of_nonneg_left hle_e₁ hD'_nonneg)
      exact h1.trans (h2.trans h3)
    have he₁_le : sym2Dist e₁ ≤ γ * dist u v := by
      have h1 : sym2Dist e₁ ≤ walkMaxWeight sym2Dist (treePath hT u v) :=
        le_walkMaxWeight_of_mem_edges he₁_mem
      have h2 : walkMaxWeight sym2Dist (treePath hT u v) ≤ γ * sym2Dist s(u, v) :=
        hKT.walkMaxWeight_le hγ
          (fun e _ ↦ by induction e using Sym2.ind with | _ a b => exact dist_nonneg)
          (by simp [huv]) (treePath hT u v) (treePath_isPath hT u v)
      exact h1.trans h2
    calc
      Δ.dist u v = acwSym2 ord acw e₁ := hΔ_eq
      _ ≤ α * ord.cutWeight i₁ := hacw_le
      _ = α * dist x y := by rw [hcw_eq]
      _ ≤ α * (distortionRatio Δ' * sym2Dist e₁) :=
          mul_le_mul_of_nonneg_left hdist_xy (by linarith)
      _ ≤ α * (distortionRatio Δ' * (γ * dist u v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₁_le hD'_nonneg) (by linarith)
      _ = γ * α * distortionRatio Δ' * dist u v := by ring

/-! ### Exact Optimality for $\gamma = 1$, $\alpha = 1$ (MST Base Case) -/

/-- Cycle-property helper: in any minimum spanning tree `T` of `(G, w)`, every edge `e'` on the
unique `u`–`v` path in `T` has weight at most `w s(u, v)` for any edge `s(u, v) ∈ G \ T`. -/
theorem IsMST.le_of_mem_path {V : Type*} [Finite V] {G T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hMST : G.IsMST w T) {u v : V} (hadj : G.Adj u v) (hnotT : ¬ T.Adj u v)
    {p : T.Walk u v} (hp : p.IsPath) {e' : Sym2 V} (he' : e' ∈ p.edges) :
    w e' ≤ w s(u, v) := by
  have := Fintype.ofFinite V
  classical
  have hT := hMST.1.2
  have hnotMem : s(u, v) ∉ T.edgeSet := fun hm ↦ hnotT (T.mem_edgeSet.mp hm)
  let H : SimpleGraph V := T.deleteEdges {e'}
  let S : Finset V := Finset.univ.filter fun z ↦ H.Reachable u z
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .rfl⟩
  have hvS : v ∉ S := by
    intro hv
    have hr : H.Reachable u v := (Finset.mem_filter.mp hv).2
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have hqT : (q.mapLe (deleteEdges_le _)).IsPath := hq.mapLe _
    have huniq : q.mapLe (deleteEdges_le _) = p := (hT.existsUnique_path u v).unique hqT hp
    have he'_in_q : e' ∈ q.edges := by
      have hm : e' ∈ (q.mapLe (deleteEdges_le _)).edges := huniq ▸ he'
      rwa [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hm
    have he'_H := q.edges_subset_edgeSet he'_in_q
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he'_H
    exact he'_H.2 rfl
  obtain ⟨e'', houtT, _, hST', hsum⟩ := hMST.1.swap_edge huS hvS hadj hnotMem w
  have he''_eq : e'' = e' := by
    by_contra hne
    obtain ⟨he''T, x, hxS, y, hyS, rfl⟩ := houtT
    have hadj_H : H.Adj x y := by
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨T.mem_edgeSet.mp he''T, hne⟩
    have hrx : H.Reachable u x := (Finset.mem_filter.mp hxS).2
    exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hrx.trans hadj_H.reachable⟩)
  subst he''_eq
  have hopt : edgeWeightSum T w ≤ edgeWeightSum ((T ⊔ edge u v).deleteEdges {e''}) w :=
    hMST.2 _ hST'
  linarith

/-- Any minimum spanning tree `T` of a nonnegative-weighted finite graph `(G, w)` is a
`1`-Kruskal tree. -/
theorem mst_isOneKruskalTree {V : Type*} [Finite V] {G T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hMST : G.IsMST w T) :
    IsGammaKruskalTree G w 1 T := by
  rw [isGammaKruskalTree_iff]
  refine ⟨hMST.1, fun u v hadj hnotT p hp ↦ ?_⟩
  rw [one_mul]
  exact walkMaxWeight_le_of_forall (hw s(u, v) (G.mem_edgeSet.mpr hadj))
    fun e' he' ↦ IsMST.le_of_mem_path hMST hadj hnotT hp he'

/-- **Exact `c = 1` optimality**: running Algorithm 1 with an exact MST of `(⊤, sym2Dist)` and
exact cut weights produces an optimal (`1`-approximate) solution to $\mathrm{BUF}_\infty$. -/
theorem exact_buf_of_isMST [DecidableEq X] [Nontrivial X] {T : SimpleGraph X}
    (hMST : (⊤ : SimpleGraph X).IsMST sym2Dist T) (ord : OrderedTreeEdges T sym2Dist) :
    IsBufApprox 1
      (highLevelApproxUltrametric hMST.1.2 ord ord.cutWeight
        (IsApproxCutWeight.refl ord.cutWeight)) := by
  have hKT : IsGammaKruskalTree (⊤ : SimpleGraph X) sym2Dist 1 T :=
    mst_isOneKruskalTree
      (fun e _ ↦ by induction e using Sym2.ind with | _ a b => exact dist_nonneg) hMST
  simpa only [one_mul] using
    highLevelApprox_isBufApprox le_rfl le_rfl hKT ord ord.cutWeight
      (IsApproxCutWeight.refl ord.cutWeight)

end HighLevel

/-! ### Formalization-Note Counterexamples for `def:cw` (`main.tex` line 392) -/

section CutWeightCounterexamples

/-- Three-point metric configuration `{0, 1, 3} ⊆ ℝ` used to refute the literal `≤` inequality in
`main.tex` line 392. -/
@[expose] def threePt013 : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3

/-- Induced metric carrier for `{0, 1, 3} ⊆ ℝ`. -/
@[expose] def Pts013 : Type := Set.range threePt013

noncomputable instance instMetricSpacePts013 : MetricSpace Pts013 :=
  Subtype.metricSpace

noncomputable instance instFintypePts013 : Fintype Pts013 := by
  classical
  exact Set.fintypeRange threePt013

/-- **Counterexample to literal `main.tex` line 392 (`def:cw`)**: on the 3-point Euclidean set
`{0, 1, 3} ⊆ ℝ` with MST path `0 — 1 — 3` (a `1`-Kruskal tree), the literal line-392 cut-weight
formula removing `{e' | dist e' ≤ dist e}` assigns `CW_L392(0, 1) = 3` and `CW_L392(1, 3) = 2`,
producing a Cartesian-tree ultrametric of distortion `3`, strictly exceeding `1 * optDistortion`
(since `optDistortion ≤ 3/2`), refuting Theorem 4 (`thm:main-approx`) for `γ = α = 1`. -/
theorem counterexample_literal_cutWeight_L392 :
    let p0 : Pts013 := ⟨0, ⟨0, rfl⟩⟩
    let p1 : Pts013 := ⟨1, ⟨1, rfl⟩⟩
    let p3 : Pts013 := ⟨3, ⟨2, rfl⟩⟩
    let T : SimpleGraph Pts013 := SimpleGraph.fromEdgeSet {s(p0, p1), s(p1, p3)}
    T.IsTree ∧
      IsGammaKruskalTree (⊤ : SimpleGraph Pts013) sym2Dist 1 T ∧
      literalCutWeightL392 T p0 p1 = 3 ∧
      literalCutWeightL392 T p1 p3 = 2 ∧
      optDistortion Pts013 ≤ 3 / 2 ∧
      literalCutWeightL392 T p0 p1 / dist p0 p1 = 3 := by
  classical
  intro p0 p1 p3 T
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hp13 : p1 ≠ p3 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hp03 : p0 ≠ p3 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hmem_all : ∀ x : Pts013, x = p0 ∨ x = p1 ∨ x = p3 := by
    rintro ⟨v, i, rfl⟩
    fin_cases i
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hd01 : dist p0 p1 = 1 := by change |((0 : ℝ) - 1)| = 1; norm_num
  have hd10 : dist p1 p0 = 1 := by rw [_root_.dist_comm, hd01]
  have hd13 : dist p1 p3 = 2 := by change |((1 : ℝ) - 3)| = 2; norm_num
  have hd31 : dist p3 p1 = 2 := by rw [_root_.dist_comm, hd13]
  have hd03 : dist p0 p3 = 3 := by change |((0 : ℝ) - 3)| = 3; norm_num
  have hd30 : dist p3 p0 = 3 := by rw [_root_.dist_comm, hd03]
  have hT_adj : ∀ x y : Pts013, T.Adj x y ↔
      (x = p0 ∧ y = p1) ∨ (x = p1 ∧ y = p0) ∨ (x = p1 ∧ y = p3) ∨ (x = p3 ∧ y = p1) := by
    intro x y
    simp only [T, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff]
    rcases hmem_all x with rfl | rfl | rfl <;> rcases hmem_all y with rfl | rfl | rfl <;>
      simp [hp01, hp01.symm, hp13, hp13.symm, hp03, hp03.symm]
  have h01 : T.Adj p0 p1 := (hT_adj p0 p1).mpr (.inl ⟨rfl, rfl⟩)
  have h13 : T.Adj p1 p3 := (hT_adj p1 p3).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have hT_tree : T.IsTree := by
    have : Nonempty Pts013 := ⟨p0⟩
    have hconn : T.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      rcases hmem_all u with rfl | rfl | rfl <;> rcases hmem_all v with rfl | rfl | rfl
      · exact .rfl
      · exact h01.reachable
      · exact h01.reachable.trans h13.reachable
      · exact h01.symm.reachable
      · exact .rfl
      · exact h13.reachable
      · exact h13.symm.reachable.trans h01.symm.reachable
      · exact h13.symm.reachable
      · exact .rfl
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hedges : T.edgeFinset = {s(p0, p1), s(p1, p3)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, hT_adj, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        tauto
    have hcard_V : Fintype.card Pts013 = 3 := by
      have hfin : (Finset.univ : Finset Pts013) = {p0, p1, p3} := by
        ext x; simp [hmem_all x]
      rw [← Finset.card_univ, hfin]
      simp [hp01, hp13, hp03]
    have hcard_E : T.edgeFinset.card = 2 := by
      rw [hedges, Finset.card_pair]
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp01 h1
      · exact hp03 h1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hcard_E, hcard_V]
  have hKT : IsGammaKruskalTree (⊤ : SimpleGraph Pts013) sym2Dist 1 T := by
    rw [isGammaKruskalTree_iff]
    refine ⟨⟨le_top, hT_tree⟩, fun u v hadj hnotT p hp ↦ ?_⟩
    rw [one_mul]
    have huv : (u = p0 ∧ v = p3) ∨ (u = p3 ∧ v = p0) := by
      have hne : u ≠ v := (SimpleGraph.top_adj (v := u) (w := v)).mp hadj
      rcases hmem_all u with rfl | rfl | rfl <;> rcases hmem_all v with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd h01 hnotT
      · exact .inl ⟨rfl, rfl⟩
      · exact absurd h01.symm hnotT
      · exact absurd rfl hne
      · exact absurd h13 hnotT
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd h13.symm hnotT
      · exact absurd rfl hne
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp_eq : p = Walk.cons h01 (Walk.cons h13 Walk.nil) :=
        (hT_tree.existsUnique_path p0 p3).unique hp
          (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hp13]))
            (by simp [hp01, hp03]))
      rw [hp_eq]
      simp [walkMaxWeight_cons, walkMaxWeight_nil, sym2Dist_mk, hd01, hd13, hd03]
      norm_num
    · have hp_eq : p = Walk.cons h13.symm (Walk.cons h01.symm Walk.nil) :=
        (hT_tree.existsUnique_path p3 p0).unique hp
          (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hp01.symm]))
            (by simp [hp13.symm, hp03.symm]))
      rw [hp_eq]
      simp [walkMaxWeight_cons, walkMaxWeight_nil, sym2Dist_mk, hd10, hd31, hd30]
      norm_num
  -- Compute `literalCutWeightL392 T p0 p1 = 3`: deleting `{e' | dist e' ≤ 1}` keeps `s(p1, p3)`.
  have hcw01 : literalCutWeightL392 T p0 p1 = 3 := by
    set H := T.deleteEdges {e' | sym2Dist e' ≤ dist p0 p1}
    have hH_13 : H.Adj p1 p3 := by
      rw [deleteEdges_adj, Set.mem_ofPred_eq, not_le, sym2Dist_mk, hd13, hd01]
      exact ⟨(hT_adj p1 p3).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), by norm_num⟩
    have hH_0 : ∀ z, H.Adj p0 z → False := by
      intro z hz
      rw [deleteEdges_adj, Set.mem_ofPred_eq, not_le, hT_adj] at hz
      rcases hz.1 with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · rw [sym2Dist_mk] at hz; exact lt_irrefl _ hz.2
      · exact hp01 h0
      · exact hp01 h0
      · exact hp03 h0
    have hL_mem : ∀ z : Pts013, H.Reachable p0 z ↔ z = p0 := fun z ↦ by
      refine ⟨fun ⟨w⟩ ↦ ?_, fun h ↦ h ▸ .rfl⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hH_0 _)
    have hR_mem : ∀ z : Pts013, H.Reachable p1 z ↔ z = p1 ∨ z = p3 := fun z ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ .rfl) (fun h3 ↦ h3 ▸ hH_13.reachable)⟩
      rcases hmem_all z with rfl | rfl | rfl
      · exfalso; exact hp01.symm ((hL_mem p1).mp h.symm)
      · exact .inl rfl
      · exact .inr rfl
    apply le_antisymm
    · refine literalCutWeightL392_le fun a b ha hb ↦ ?_
      have ha' : a = p0 := (hL_mem a).mp ha
      have hb' : b = p1 ∨ b = p3 := (hR_mem b).mp hb
      subst ha'
      rcases hb' with rfl | rfl <;> norm_num [hd01, hd03]
    · exact hd03 ▸ le_literalCutWeightL392 .rfl hH_13.reachable
  -- Compute `literalCutWeightL392 T p1 p3 = 2`: deleting `{e' | dist e' ≤ 2}` removes both edges.
  have hcw13 : literalCutWeightL392 T p1 p3 = 2 := by
    set H := T.deleteEdges {e' | sym2Dist e' ≤ dist p1 p3}
    have hH_empty : ∀ x y : Pts013, ¬ H.Adj x y := by
      intro x y hxy
      rw [deleteEdges_adj, Set.mem_ofPred_eq, not_le, hT_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [sym2Dist_mk, hd01, hd10, hd13, hd31] at hxy
    have hreach : ∀ x y : Pts013, H.Reachable x y ↔ x = y := fun x y ↦ by
      refine ⟨fun ⟨w⟩ ↦ ?_, fun h ↦ h ▸ .rfl⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hH_empty _ _)
    apply le_antisymm
    · refine literalCutWeightL392_le fun a b ha hb ↦ ?_
      have ha' : p1 = a := (hreach p1 a).mp ha
      have hb' : p3 = b := (hreach p3 b).mp hb
      subst ha'; subst hb'; exact hd13.le
    · exact hd13 ▸ le_literalCutWeightL392 .rfl .rfl
  -- Optimal ultrametric witness on `{0, 1, 3}` with distortion `3 / 2`.
  have hopt_le : optDistortion Pts013 ≤ 3 / 2 := by
    let Δstar : UltrametricOn Pts013 :=
      { dist := fun x y ↦
          if x = y then 0
          else if (x = p0 ∧ y = p1) ∨ (x = p1 ∧ y = p0) then 1
          else 3
        dist_self := fun x ↦ by simp
        dist_comm := fun x y ↦ by
          rcases hmem_all x with rfl | rfl | rfl <;> rcases hmem_all y with rfl | rfl | rfl <;>
            simp [hp01, hp01.symm, hp13, hp13.symm, hp03, hp03.symm]
        dist_triangle_max := fun x y z ↦ by
          rcases hmem_all x with rfl | rfl | rfl <;>
            rcases hmem_all y with rfl | rfl | rfl <;>
            rcases hmem_all z with rfl | rfl | rfl <;>
            simp [hp01, hp01.symm, hp13, hp13.symm, hp03, hp03.symm]
        eq_of_dist_eq_zero := fun {x y} h ↦ by
          rcases hmem_all x with rfl | rfl | rfl <;> rcases hmem_all y with rfl | rfl | rfl <;>
            simp [hp01, hp01.symm, hp13, hp13.symm, hp03, hp03.symm] at h ⊢ }
    have hdom : Dominates Δstar := dominates_iff.mpr fun x y ↦ by
      rcases hmem_all x with rfl | rfl | rfl <;> rcases hmem_all y with rfl | rfl | rfl <;>
        simp [Δstar, hp01, hp01.symm, hp13, hp13.symm, hp03, hp03.symm,
          hd01, hd10, hd13, hd31, hd03, hd30] <;> norm_num
    have hnt : Nontrivial Pts013 := ⟨⟨p0, p1, hp01⟩⟩
    have hratio : distortionRatio Δstar ≤ 3 / 2 := by
      rw [distortionRatio_le_iff]
      intro x y
      rcases hmem_all x with rfl | rfl | rfl <;> rcases hmem_all y with rfl | rfl | rfl <;>
        simp [Δstar, hp01, hp01.symm, hp13, hp13.symm, hp03, hp03.symm,
          hd01, hd10, hd13, hd31, hd03, hd30] <;> norm_num
    exact (optDistortion_le hdom).trans hratio
  refine ⟨hT_tree, hKT, hcw01, hcw13, hopt_le, ?_⟩
  rw [hcw01, hd01, div_one]

/-- Three-point metric configuration `{0, 1, 2} ⊆ ℝ` with equal MST edge weights. -/
@[expose] def threePt012 : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- Induced metric carrier for `{0, 1, 2} ⊆ ℝ`. -/
@[expose] def Pts012 : Type := Set.range threePt012

noncomputable instance instMetricSpacePts012 : MetricSpace Pts012 :=
  Subtype.metricSpace

noncomputable instance instFintypePts012 : Fintype Pts012 := by
  classical
  exact Set.fintypeRange threePt012

/-- **Counterexample to untie-broken `≥` cut weights on equal-weight edges**: on `{0, 1, 2} ⊆ ℝ`
with MST path `0 — 1 — 2`, removing all edges with weight `≥ w(e)` without breaking equal-weight
ties yields `CW(0, 1) = CW(1, 2) = 1`, so the induced Cartesian-tree ultrametric assigns distance
`1 < 2 = dist 0 2`, violating domination. -/
theorem counterexample_untiebroken_cutWeight_equal_weights :
    let p0 : Pts012 := ⟨0, ⟨0, rfl⟩⟩
    let p1 : Pts012 := ⟨1, ⟨1, rfl⟩⟩
    let p2 : Pts012 := ⟨2, ⟨2, rfl⟩⟩
    let T : SimpleGraph Pts012 := SimpleGraph.fromEdgeSet {s(p0, p1), s(p1, p2)}
    untiebrokenCutWeight T p0 p1 = 1 ∧
      untiebrokenCutWeight T p1 p2 = 1 ∧
      max (untiebrokenCutWeight T p0 p1) (untiebrokenCutWeight T p1 p2) < dist p0 p2 := by
  classical
  intro p0 p1 p2 T
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hp12 : p1 ≠ p2 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hp02 : p0 ≠ p2 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hmem_all : ∀ x : Pts012, x = p0 ∨ x = p1 ∨ x = p2 := by
    rintro ⟨v, i, rfl⟩
    fin_cases i
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hd01 : dist p0 p1 = 1 := by change |((0 : ℝ) - 1)| = 1; norm_num
  have hd10 : dist p1 p0 = 1 := by rw [_root_.dist_comm, hd01]
  have hd12 : dist p1 p2 = 1 := by change |((1 : ℝ) - 2)| = 1; norm_num
  have hd21 : dist p2 p1 = 1 := by rw [_root_.dist_comm, hd12]
  have hd02 : dist p0 p2 = 2 := by change |((0 : ℝ) - 2)| = 2; norm_num
  have hT_adj : ∀ x y : Pts012, T.Adj x y ↔
      (x = p0 ∧ y = p1) ∨ (x = p1 ∧ y = p0) ∨ (x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1) := by
    intro x y
    simp only [T, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff]
    rcases hmem_all x with rfl | rfl | rfl <;> rcases hmem_all y with rfl | rfl | rfl <;>
      simp [hp01, hp01.symm, hp12, hp12.symm, hp02, hp02.symm]
  have hcw_eq_one : ∀ u v : Pts012, dist u v = 1 → untiebrokenCutWeight T u v = 1 := by
    intro u v huv
    set H := T.deleteEdges {e' | dist u v ≤ sym2Dist e'}
    have hH_empty : ∀ x y : Pts012, ¬ H.Adj x y := by
      intro x y hxy
      rw [deleteEdges_adj, Set.mem_ofPred_eq, not_le, hT_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [sym2Dist_mk, hd01, hd10, hd12, hd21, huv] at hxy
    have hreach : ∀ x y : Pts012, H.Reachable x y ↔ x = y := fun x y ↦ by
      refine ⟨fun ⟨w⟩ ↦ ?_, fun h ↦ h ▸ .rfl⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hH_empty _ _)
    apply le_antisymm
    · refine untiebrokenCutWeight_le fun a b ha hb ↦ ?_
      have ha' : u = a := (hreach u a).mp ha
      have hb' : v = b := (hreach v b).mp hb
      subst ha'; subst hb'; exact huv.le
    · exact huv ▸ le_untiebrokenCutWeight .rfl .rfl
  have h1 := hcw_eq_one p0 p1 hd01
  have h2 := hcw_eq_one p1 p2 hd12
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, hd02]
  norm_num

end CutWeightCounterexamples

end Papers.arxiv_2503_13409
