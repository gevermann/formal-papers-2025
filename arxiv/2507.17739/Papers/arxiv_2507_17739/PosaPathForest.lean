module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Pósa's Hamiltonian Extension Lemma for Vertex-Disjoint Path Systems

This module formalizes Pósa's theorem on extending a small vertex-disjoint path system (linear
forest) in a dense finite simple graph to a Hamiltonian cycle, proved unconditionally in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2507_17739.IsVertexDisjointPathUnion`: predicate characterizing subgraphs `L` of
  `G` that decompose as the supremum of a finite family of pairwise vertex-disjoint paths.
* `Papers.arxiv_2507_17739.isVertexDisjointPathUnion_bot`: the empty subgraph `⊥` is a
  vertex-disjoint path union.
* `Papers.arxiv_2507_17739.IsVertexDisjointPathUnion.of_paths`: constructor for a finite family
  of pairwise support-disjoint paths.
* `Papers.arxiv_2507_17739.ncard_edgeSet_iSup_of_pairwise_disjoint_paths`: the edge count of a
  pairwise vertex-disjoint path union equals the sum of the path lengths.
* `Papers.arxiv_2507_17739.IsVertexDisjointPathUnion.ncard_edgeSet_eq_sum_length`: edge-set
  cardinality formula for any subgraph presented as a union of pairwise vertex-disjoint paths.
* `Papers.arxiv_2507_17739.include_path_forest_nat`: sharp natural-number degree bound
  `Fintype.card V + C ≤ 2 * G.minDegree` extending any vertex-disjoint path union with at most
  `C` edges (`1 ≤ C`) to a Hamiltonian cycle of `G`.
* `Papers.arxiv_2507_17739.include_path_forest`: real-valued minimum-degree formulation
  `(Fintype.card V : ℝ) / 2 + ((C : ℝ) + 1) / 2 ≤ (G.minDegree : ℝ)` matching the source paper,
  together with `Papers.arxiv_2507_17739.include_path_forest_of_eq` for exact equality.

## Source correspondence

* Lemma 2.1 (`\label{include-path-forest}`, `arxiv_V2.tex` lines 295–299):
  `Papers.arxiv_2507_17739.IsVertexDisjointPathUnion`,
  `Papers.arxiv_2507_17739.include_path_forest_nat`,
  `Papers.arxiv_2507_17739.include_path_forest`,
  `Papers.arxiv_2507_17739.include_path_forest_of_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_17739

/-! ### Vertex-disjoint path unions and edge-cardinality identities -/

/-- A subgraph `L` of a simple graph `G` is a *union of vertex-disjoint paths* if there exists a
finite family of paths in `G` with pairwise disjoint vertex supports whose subgraph supremum is
`L`. -/
def IsVertexDisjointPathUnion {V : Type*} (G : SimpleGraph V) (L : G.Subgraph) : Prop :=
  ∃ (k : ℕ) (u v : Fin k → V) (P : ∀ i : Fin k, G.Walk (u i) (v i)),
    (∀ i, (P i).IsPath) ∧
    Pairwise (fun i j ↦ List.Disjoint (P i).support (P j).support) ∧
    L = ⨆ i, (P i).toSubgraph

/-- Definitional expansion of `IsVertexDisjointPathUnion`. -/
theorem isVertexDisjointPathUnion_def {V : Type*} (G : SimpleGraph V) (L : G.Subgraph) :
    IsVertexDisjointPathUnion G L =
      ∃ (k : ℕ) (u v : Fin k → V) (P : ∀ i : Fin k, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) ∧
        Pairwise (fun i j ↦ List.Disjoint (P i).support (P j).support) ∧
        L = ⨆ i, (P i).toSubgraph := rfl

/-- Logical characterization of `IsVertexDisjointPathUnion`. -/
@[simp, grind =]
theorem isVertexDisjointPathUnion_iff {V : Type*} (G : SimpleGraph V) (L : G.Subgraph) :
    IsVertexDisjointPathUnion G L ↔
      ∃ (k : ℕ) (u v : Fin k → V) (P : ∀ i : Fin k, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) ∧
        Pairwise (fun i j ↦ List.Disjoint (P i).support (P j).support) ∧
        L = ⨆ i, (P i).toSubgraph := Iff.rfl

/-- The empty subgraph `⊥` is a union of zero vertex-disjoint paths. -/
theorem isVertexDisjointPathUnion_bot {V : Type*} (G : SimpleGraph V) :
    IsVertexDisjointPathUnion G ⊥ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- The supremum of any finite family of pairwise vertex-disjoint paths in `G` satisfies
`IsVertexDisjointPathUnion`. -/
theorem IsVertexDisjointPathUnion.of_paths {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u v : Fin k → V} (P : ∀ i : Fin k, G.Walk (u i) (v i)) (hP : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (P i).support (P j).support) :
    IsVertexDisjointPathUnion G (⨆ i, (P i).toSubgraph) :=
  ⟨k, u, v, P, hP, hdisj, rfl⟩

/-- The edge count of the subgraph supremum of pairwise vertex-disjoint paths equals the sum of
their lengths. -/
theorem ncard_edgeSet_iSup_of_pairwise_disjoint_paths {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {u v : Fin k → V} (P : ∀ i : Fin k, G.Walk (u i) (v i))
    (hP : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (P i).support (P j).support) :
    (⨆ i, (P i).toSubgraph).edgeSet.ncard = ∑ i, (P i).length := by
  classical
  let E : Finset (Sym2 V) := Finset.univ.biUnion fun i ↦ (P i).edges.toFinset
  have hcoe : (E : Set (Sym2 V)) = (⨆ i, (P i).toSubgraph).edgeSet := by
    ext e
    simp [E, Subgraph.edgeSet_iSup]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.toFinset_card_of_nodup (hP i).isTrail.edges_nodup, Walk.length_edges]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e hei hej ↦ ?_
    rw [List.mem_toFinset] at hei hej
    induction e using Sym2.ind with
    | h x y =>
      exact hdisj hij ((P i).fst_mem_support_of_mem_edges hei)
        ((P j).fst_mem_support_of_mem_edges hej)

/-- For a subgraph `L` given as the supremum of pairwise support-disjoint paths `P`, the number of
edges `L.edgeSet.ncard` equals `∑ i, (P i).length`. -/
theorem IsVertexDisjointPathUnion.ncard_edgeSet_eq_sum_length {V : Type*}
    {G : SimpleGraph V} {L : G.Subgraph} {k : ℕ} {u v : Fin k → V}
    {P : ∀ i : Fin k, G.Walk (u i) (v i)} (hP : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (P i).support (P j).support)
    (hL : L = ⨆ i, (P i).toSubgraph) :
    L.edgeSet.ncard = ∑ i, (P i).length := by
  subst hL
  exact ncard_edgeSet_iSup_of_pairwise_disjoint_paths P hP hdisj

/-! ### Internal vertices and edge-containment properties of paths and cycles -/

section PathAndCycleHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- In a path `W : G.Walk x y`, the starting vertex `x` cannot be incident to two distinct edges
of `W`. -/
private lemma not_two_incident_edges_start_of_isPath {x y : V} {W : G.Walk x y} (hW : W.IsPath)
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ W.edges) (he₂ : e₂ ∈ W.edges)
    (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) : False := by
  obtain ⟨u₁, rfl⟩ := Sym2.mem_iff_exists.mp hx₁
  obtain ⟨u₂, rfl⟩ := Sym2.mem_iff_exists.mp hx₂
  have hu₁ : u₁ = W.snd := hW.eq_snd_of_mem_edges he₁
  have hu₂ : u₂ = W.snd := hW.eq_snd_of_mem_edges he₂
  exact hne (by rw [hu₁, hu₂])

/-- In a path `W : G.Walk x y`, neither endpoint `x` nor `y` can be incident to two distinct edges
of `W`. -/
private lemma not_endpoint_of_two_incident_edges {x y w : V} {W : G.Walk x y} (hW : W.IsPath)
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ W.edges) (he₂ : e₂ ∈ W.edges)
    (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂) : w ≠ x ∧ w ≠ y := by
  refine ⟨fun hwx ↦ ?_, fun hwy ↦ ?_⟩
  · subst hwx
    exact not_two_incident_edges_start_of_isPath hW hne he₁ he₂ hw₁ hw₂
  · subst hwy
    exact not_two_incident_edges_start_of_isPath hW.reverse hne
      (by simpa using he₁) (by simpa using he₂) hw₁ hw₂

/-- Every vertex of a nontrivial walk `Q` (`1 ≤ Q.length`) belongs to some edge in `Q.edges`. -/
private lemma exists_mem_edges_of_mem_support_of_pos_length {a b v : V} {Q : G.Walk a b}
    (hlen : 1 ≤ Q.length) (hv : v ∈ Q.support) :
    ∃ e ∈ Q.edges, v ∈ e :=
  (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_iff_lt_length.mpr hlen)).mp hv

/-- If every edge of a nontrivial walk `Q` (`1 ≤ Q.length`) lies in `W.edges`, then every vertex
of `Q.support` lies in `W.support`. -/
private lemma support_subset_of_edges_subset {a b x y : V} {Q : G.Walk a b} {W : G.Walk x y}
    (hlen : 1 ≤ Q.length) (hedges : ∀ e ∈ Q.edges, e ∈ W.edges) :
    Q.support ⊆ W.support := by
  intro v hv
  obtain ⟨e, heQ, hve⟩ := exists_mem_edges_of_mem_support_of_pos_length hlen hv
  exact W.mem_support_of_mem_edges (hedges e heQ) hve

/-- Joining two vertex-disjoint paths `A : G.Walk x y` and `B : G.Walk z w` along an edge
`hyz : G.Adj y z` produces a path `A.append (Walk.cons hyz B)`. -/
private lemma isPath_append_cons_of_disjoint {x y z w : V} {A : G.Walk x y} {B : G.Walk z w}
    (hA : A.IsPath) (hB : B.IsPath) (hdisj : List.Disjoint A.support B.support)
    (hyz : G.Adj y z) :
    (A.append (Walk.cons hyz B)).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
  exact ⟨hA.support_nodup, hB.support_nodup, hdisj⟩

/-- In a walk `W`, every edge `e ∈ W.edges` other than `s(W.getVert i, W.getVert (i + 1))`
(`i < W.length`) belongs to either `(W.take i).edges` or `(W.drop (i + 1)).edges`. -/
private lemma mem_edges_take_or_drop_of_ne_cut {x y : V} (W : G.Walk x y) {i : ℕ}
    (hi : i < W.length) {e : Sym2 V} (he : e ∈ W.edges)
    (hne : e ≠ s(W.getVert i, W.getVert (i + 1))) :
    e ∈ (W.take i).edges ∨ e ∈ (W.drop (i + 1)).edges := by
  have hsplit : W.edges = (W.take i).edges ++ (W.drop i).edges := by
    conv_lhs => rw [← W.append_take_drop_eq i, Walk.edges_append]
  rw [hsplit, List.mem_append] at he
  rcases he with htake | hdrop
  · exact .inl htake
  · have hnnil : ¬ (W.drop i).Nil := by
      rw [Walk.nil_drop_iff]
      omega
    rw [← (W.drop i).cons_tail_eq hnnil, Walk.edges_cons, List.mem_cons] at hdrop
    rcases hdrop with hhead | htail
    · exfalso
      apply hne
      have hsnd : (W.drop i).snd = W.getVert (i + 1) := by
        simp [Walk.snd]
      rwa [hsnd] at hhead
    · right
      have htail_eq : (W.drop i).tail =
          (W.drop (i + 1)).copy (W.drop_getVert i 1).symm rfl := by
        simp [Walk.tail]
      rwa [htail_eq, Walk.edges_copy] at htail

/-- Closing a path `P : G.Walk x y` along `i < P.length` (`2 ≤ P.length`) with
`G.Adj x (P.getVert (i + 1))` and `G.Adj (P.getVert i) y` produces a cycle on the exact same vertex
set that retains every edge of `P` except possibly `s(P.getVert i, P.getVert (i + 1))`. -/
private lemma close_path_at_index {x y : V} {P : G.Walk x y} (hP : P.IsPath)
    (hlen2 : 2 ≤ P.length) {i : ℕ} (hi : i < P.length)
    (hadj_x : G.Adj x (P.getVert (i + 1))) (hadj_y : G.Adj (P.getVert i) y) :
    ∃ cyc : G.Walk x x,
      cyc.IsCycle ∧
      cyc.length = P.length + 1 ∧
      (∀ v, v ∈ cyc.support ↔ v ∈ P.support) ∧
      (∀ e ∈ P.edges, e ≠ s(P.getVert i, P.getVert (i + 1)) → e ∈ cyc.edges) := by
  have hi_le : i ≤ P.length := hi.le
  have hip1_le : i + 1 ≤ P.length := hi
  have hdisj : (P.take i).support.Disjoint (P.drop (i + 1)).support := by
    have hnd := hP.support_nodup
    rw [← List.take_append_drop (i + 1) P.support, List.nodup_append'] at hnd
    intro w hwA hwB
    rw [Walk.support_take] at hwA
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwB
    exact hnd.2.2 hwA hwB
  have hne_sym : s(x, P.getVert (i + 1)) ≠ s(y, P.getVert i) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨hxy_eq, _⟩ | ⟨hx_eq, hy_eq⟩
    · have hx0 : P.getVert 0 = P.getVert P.length := by simpa using hxy_eq
      have := hP.getVert_injOn (Nat.zero_le P.length) (Nat.le_refl P.length) hx0
      omega
    · have := (hP.getVert_eq_start_iff hi_le).mp hx_eq.symm
      have := (hP.getVert_eq_end_iff hip1_le).mp hy_eq
      omega
  let cyc : G.Walk x x :=
    Walk.cons hadj_x ((P.drop (i + 1)).append (Walk.cons hadj_y.symm (P.take i).reverse))
  have hcyc : cyc.IsCycle :=
    (hP.take i).isCycle_cons_append_cons_reverse (hP.drop (i + 1)) hdisj
      hadj_x hadj_y.symm hne_sym
  have hcyc_len : cyc.length = P.length + 1 := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have : i ⊓ P.length = i := Nat.min_eq_left hi_le
    omega
  refine ⟨cyc, hcyc, hcyc_len, fun v ↦ ?_, fun e heP hne ↦ ?_⟩
  · constructor
    · intro hv
      simp only [cyc, Walk.support_cons, Walk.support_append, Walk.support_reverse,
        List.mem_cons, List.mem_append, List.tail_cons, List.mem_reverse] at hv
      rcases hv with rfl | hv_drop | hv_take
      · exact P.start_mem_support
      · exact (P.isSubwalk_drop (i + 1)).support_subset hv_drop
      · exact (P.isSubwalk_take i).support_subset hv_take
    · intro hv
      have hsplit : P.support = P.support.take (i + 1) ++ P.support.drop (i + 1) :=
        (List.take_append_drop (i + 1) P.support).symm
      rw [hsplit, List.mem_append] at hv
      simp only [cyc, Walk.support_cons, Walk.support_append, List.mem_cons, List.mem_append]
      rcases hv with htake | hdrop
      · rw [← Walk.support_take] at htake
        right; right
        have hmem_rev : v ∈ (P.take i).reverse.support := by simpa using htake
        exact hmem_rev
      · rw [← Nat.min_eq_left hip1_le, ← Walk.drop_support_eq_support_drop_min] at hdrop
        exact .inr (.inl hdrop)
  · simp only [cyc, Walk.edges_cons, Walk.edges_append, Walk.edges_reverse,
      List.mem_cons, List.mem_append, List.mem_reverse]
    rcases mem_edges_take_or_drop_of_ne_cut P hi heP hne with htake | hdrop
    · exact .inr (.inr (.inr htake))
    · exact .inr (.inl hdrop)

/-- Opening a cycle `cyc : G.Walk x x` at a vertex `w ∈ cyc.support` that is incident to at most
one edge in a forbidden set `F : Set (Sym2 V)`: there exists a path starting at `w` of length
`cyc.length - 1` on the exact same vertex set `cyc.support` that retains every edge of
`cyc.edges ∩ F`. -/
private lemma open_cycle_avoiding_forbidden {x w : V} {cyc : G.Walk x x}
    (hcyc : cyc.IsCycle) (hw : w ∈ cyc.support) {F : Set (Sym2 V)}
    (hwF : ∀ e₁ e₂ : Sym2 V, e₁ ∈ F → e₂ ∈ F → w ∈ e₁ → w ∈ e₂ → e₁ = e₂) :
    ∃ (y' : V) (P' : G.Walk w y'),
      P'.IsPath ∧
      P'.length = cyc.length - 1 ∧
      (∀ v, v ∈ P'.support ↔ v ∈ cyc.support) ∧
      (∀ e ∈ cyc.edges, e ∈ F → e ∈ P'.edges) := by
  classical
  let c := cyc.rotate w hw
  have hc : c.IsCycle := hcyc.rotate hw
  have hnnil : ¬ c.Nil := hc.not_nil
  let e_first : Sym2 V := s(w, c.snd)
  let e_last : Sym2 V := s(c.penultimate, w)
  have hne_fl : e_first ≠ e_last := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hsnd_w⟩ | ⟨_, hpen⟩
    · exact (c.adj_snd hnnil).ne hsnd_w.symm
    · exact hc.snd_ne_penultimate hpen
  have hnot_both : ¬ (e_first ∈ F ∧ e_last ∈ F) := fun ⟨hf1, hf2⟩ ↦
    hne_fl (hwF e_first e_last hf1 hf2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
  by_cases hf1 : e_first ∈ F
  · have hf2 : e_last ∉ F := fun h2 ↦ hnot_both ⟨hf1, h2⟩
    refine ⟨c.penultimate, c.dropLast, hc.isPath_dropLast, ?_, fun v ↦ ?_, fun e hec heF ↦ ?_⟩
    · rw [Walk.length_dropLast, Walk.length_rotate]
    · rw [← Walk.mem_support_rotate_iff cyc w hw]
      constructor
      · intro hv
        exact (c.isSubwalk_take (c.length - 1)).support_subset hv
      · intro hv
        have hconcat := c.support_dropLast_concat hnnil
        rw [← hconcat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv' | rfl
        · exact hv'
        · exact c.dropLast.start_mem_support
    · have hed : e ∈ c.edges := (cyc.rotate_edges w hw).mem_iff.mpr hec
      rw [← c.concat_dropLast (c.adj_penultimate hnnil), Walk.edges_concat,
        List.concat_eq_append, List.mem_append, List.mem_singleton] at hed
      rcases hed with hmem | rfl
      · exact hmem
      · exact (hf2 heF).elim
  · refine ⟨c.snd, c.tail.reverse, hc.isPath_tail.reverse, ?_, fun v ↦ ?_, fun e hec heF ↦ ?_⟩
    · rw [Walk.length_reverse, Walk.length_tail, Walk.length_rotate]
    · rw [← Walk.mem_support_rotate_iff cyc w hw, Walk.support_reverse, List.mem_reverse]
      constructor
      · intro hv
        exact List.mem_of_mem_tail (c.support_tail_of_not_nil hnnil ▸ hv)
      · intro hv
        rw [← c.cons_support_tail hnnil, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact c.tail.end_mem_support
        · exact hv'
    · have hed : e ∈ c.edges := (cyc.rotate_edges w hw).mem_iff.mpr hec
      rw [← c.cons_tail_eq hnnil, Walk.edges_cons, List.mem_cons] at hed
      rcases hed with rfl | hmem
      · exact (hf1 heF).elim
      · simpa using hmem

end PathAndCycleHelpers

/-! ### Extending a family of nontrivial pairwise disjoint paths -/

section NontrivialPathSystem

/-- A walk `W` *respects* a family `Q : ∀ j : Fin t, G.Walk (a j) (b j)` if `W` is a path and for
each `j`, either `W` is vertex-disjoint from `Q j` or `W.edges` contains every edge of `Q j`. -/
private def IsSystemRespectingPath {V : Type*} {G : SimpleGraph V} {t : ℕ} {a b : Fin t → V}
    (Q : ∀ j : Fin t, G.Walk (a j) (b j)) {x y : V} (W : G.Walk x y) : Prop :=
  W.IsPath ∧ ∀ j : Fin t,
    List.Disjoint W.support (Q j).support ∨ ∀ e ∈ (Q j).edges, e ∈ W.edges

/-- Reversing a `Q`-respecting path preserves `IsSystemRespectingPath`. -/
private lemma IsSystemRespectingPath.reverse {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {a b : Fin t → V} {Q : ∀ j : Fin t, G.Walk (a j) (b j)} {x y : V} {W : G.Walk x y}
    (hW : IsSystemRespectingPath Q W) :
    IsSystemRespectingPath Q W.reverse := by
  refine ⟨hW.1.reverse, fun j ↦ ?_⟩
  rcases hW.2 j with hdisj | hedges
  · left
    intro v hvW hvQ
    rw [Walk.support_reverse, List.mem_reverse] at hvW
    exact hdisj hvW hvQ
  · right
    intro e heQ
    rw [Walk.edges_reverse, List.mem_reverse]
    exact hedges e heQ

/-- Core extension lemma for a nonempty family of nontrivial pairwise vertex-disjoint paths. -/
private lemma exists_hamiltonianCycle_containing_nontrivial_paths
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t)
    (hdeg : Fintype.card V + C ≤ 2 * G.minDegree)
    {a b : Fin t → V} (Q : ∀ j : Fin t, G.Walk (a j) (b j))
    (hQ_path : ∀ j, (Q j).IsPath)
    (hQ_pos : ∀ j, 1 ≤ (Q j).length)
    (hQ_disj : Pairwise fun i j ↦ List.Disjoint (Q i).support (Q j).support)
    (hQ_sum : ∑ j, (Q j).length ≤ C) :
    ∃ (r : V) (p : G.Walk r r),
      p.IsHamiltonianCycle ∧ ∀ j, ∀ e ∈ (Q j).edges, e ∈ p.edges := by
  have hV_nonempty : Nonempty V := ⟨a ⟨0, ht⟩⟩
  have hmin_lt : G.minDegree < Fintype.card V := G.minDegree_lt_card
  let j₀ : Fin t := ⟨0, ht⟩
  have hQ0_resp : IsSystemRespectingPath Q (Q j₀) := by
    refine ⟨hQ_path j₀, fun j ↦ ?_⟩
    by_cases hjj₀ : j = j₀
    · subst hjj₀; exact .inr fun _ h ↦ h
    · exact .inl (hQ_disj (Ne.symm hjj₀))
  -- Choose a Q-respecting path P : G.Walk x₀ y₀ of maximum length.
  let S : Set ℕ := {ℓ | ∃ (x y : V) (W : G.Walk x y), IsSystemRespectingPath Q W ∧ W.length = ℓ}
  have hS_fin : S.Finite := Set.Finite.subset (Set.finite_lt_nat (Fintype.card V))
    fun ℓ ⟨_, _, _, hW, hℓ⟩ ↦ hℓ ▸ hW.1.length_lt
  have hS_ne : S.Nonempty := ⟨(Q j₀).length, a j₀, b j₀, Q j₀, hQ0_resp, rfl⟩
  obtain ⟨_, ⟨⟨x₀, y₀, P, hP_resp, rfl⟩, hP_max_set⟩⟩ := hS_fin.exists_maximal hS_ne
  have hP_max : ∀ {x y : V} (W : G.Walk x y), IsSystemRespectingPath Q W → W.length ≤ P.length := by
    intro x y W hW
    have := hP_max_set ⟨x, y, W, hW, rfl⟩
    omega
  have hP_path : P.IsPath := hP_resp.1
  have hP_len_pos : 1 ≤ P.length := (hQ_pos j₀).trans (hP_max (Q j₀) hQ0_resp)
  -- Partition Fin t into indices meeting P (Jin) and disjoint from P (Jout).
  let Jin : Finset (Fin t) := Finset.univ.filter fun j ↦ ∀ e ∈ (Q j).edges, e ∈ P.edges
  let Jout : Finset (Fin t) := Jinᶜ
  have hJin_iff : ∀ j : Fin t, j ∈ Jin ↔ ∀ e ∈ (Q j).edges, e ∈ P.edges := by
    intro j; simp [Jin]
  have hJout_disj : ∀ j ∈ Jout, List.Disjoint P.support (Q j).support := by
    intro j hj
    rw [Finset.mem_compl, hJin_iff] at hj
    exact (hP_resp.2 j).resolve_right hj
  -- Internal vertex finsets of each Q j:
  let IntSet (j : Fin t) : Finset V := ((Q j).support.toFinset.erase (a j)).erase (b j)
  have hIntSet_mem : ∀ (j : Fin t) (v : V),
      v ∈ IntSet j ↔ v ∈ (Q j).support ∧ v ≠ a j ∧ v ≠ b j := by
    intro j v
    simp only [IntSet, Finset.mem_erase, List.mem_toFinset]
    tauto
  have hIntSet_card : ∀ j : Fin t, #(IntSet j) = (Q j).length - 1 := by
    intro j
    have hab_ne : a j ≠ b j := by
      rintro heq
      have hnil := (hQ_path j).nil_iff_eq.mpr heq
      have := hnil.length_eq_zero
      have := hQ_pos j
      omega
    have ha_mem : a j ∈ (Q j).support.toFinset := List.mem_toFinset.mpr (Q j).start_mem_support
    have hb_mem : b j ∈ (Q j).support.toFinset.erase (a j) :=
      Finset.mem_erase.mpr ⟨hab_ne.symm, List.mem_toFinset.mpr (Q j).end_mem_support⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
      List.toFinset_card_of_nodup (hQ_path j).support_nodup, Walk.length_support]
    omega
  have hQ_disj_finset :
      Pairwise fun i j ↦ Disjoint (Q i).support.toFinset (Q j).support.toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [List.mem_toFinset] at hvi hvj
    exact hQ_disj hij hvi hvj
  have hIntSet_disj : Pairwise fun i j ↦ Disjoint (IntSet i) (IntSet j) := by
    intro i j hij
    exact (hQ_disj_finset hij).mono
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  let I_in : Finset V := Jin.biUnion IntSet
  let I_out : Finset V := Jout.biUnion IntSet
  -- Forbidden edge set F_edges = union of edges of all Q j:
  let F_edges : Set (Sym2 V) := {e | ∃ j : Fin t, e ∈ (Q j).edges}
  have hnot_internal_unique_F : ∀ w : V, (∀ j : Fin t, w ∉ IntSet j) →
      ∀ e₁ e₂ : Sym2 V, e₁ ∈ F_edges → e₂ ∈ F_edges → w ∈ e₁ → w ∈ e₂ → e₁ = e₂ := by
    intro w hw_not e₁ e₂ ⟨j₁, he₁⟩ ⟨j₂, he₂⟩ hw₁ hw₂
    have hw_supp₁ : w ∈ (Q j₁).support := (Q j₁).mem_support_of_mem_edges he₁ hw₁
    have hw_supp₂ : w ∈ (Q j₂).support := (Q j₂).mem_support_of_mem_edges he₂ hw₂
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact hQ_disj hne hw_supp₁ hw_supp₂
    subst hj_eq
    have hw_end : w = a j₁ ∨ w = b j₁ := by
      have hni := hw_not j₁
      rw [hIntSet_mem] at hni
      tauto
    by_contra he_ne
    have hnot_end := not_endpoint_of_two_incident_edges (hQ_path j₁) he_ne he₁ he₂ hw₁ hw₂
    rcases hw_end with rfl | rfl
    · exact hnot_end.1 rfl
    · exact hnot_end.2 rfl
  -- Every neighbor outside W.support of the start vertex u of ANY Q-respecting path W of length
  -- P.length on P.support must belong to I_out (by maximality of P.length!).
  have h_end_outside_mem_Iout :
      ∀ {u v : V} (W : G.Walk u v),
        IsSystemRespectingPath Q W → W.length = P.length →
        (∀ x, x ∈ W.support ↔ x ∈ P.support) →
        ∀ z : V, G.Adj u z → z ∉ W.support → z ∈ I_out := by
    intro u v W hW hW_len hW_supp z huz hz_not_W
    have hz_not_P : z ∉ P.support := fun h ↦ hz_not_W ((hW_supp z).mpr h)
    by_cases hz_some_Q : ∃ j : Fin t, z ∈ (Q j).support
    · obtain ⟨j, hzj⟩ := hz_some_Q
      have hj_out : j ∈ Jout := by
        rw [Finset.mem_compl, hJin_iff]
        exact fun hall ↦ hz_not_P (support_subset_of_edges_subset (hQ_pos j) hall hzj)
      rw [Finset.mem_biUnion]
      refine ⟨j, hj_out, ?_⟩
      rw [hIntSet_mem]
      refine ⟨hzj, fun hza ↦ ?_, fun hzb ↦ ?_⟩
      · subst hza
        have hdisj_QrW : List.Disjoint (Q j).reverse.support W.support := by
          intro x hxQr hxW
          rw [Walk.support_reverse, List.mem_reverse] at hxQr
          exact hJout_disj j hj_out ((hW_supp x).mp hxW) hxQr
        let W_ext : G.Walk (b j) v := (Q j).reverse.append (Walk.cons huz.symm W)
        have hW_ext_path : W_ext.IsPath :=
          isPath_append_cons_of_disjoint (hQ_path j).reverse hW.1 hdisj_QrW huz.symm
        have hW_ext_resp : IsSystemRespectingPath Q W_ext := by
          refine ⟨hW_ext_path, fun j' ↦ ?_⟩
          by_cases hjj' : j' = j
          · subst hjj'
            right
            intro e heQ
            simp only [W_ext, Walk.edges_append, Walk.edges_reverse, List.mem_append,
              List.mem_reverse]
            exact .inl heQ
          · rcases hW.2 j' with hdisj' | hedges'
            · left
              intro x hxExt hxQj'
              simp only [W_ext, Walk.support_append, Walk.support_reverse, Walk.support_cons,
                List.mem_append, List.mem_reverse, List.tail_cons] at hxExt
              rcases hxExt with hxQj | hxW
              · exact hQ_disj (Ne.symm hjj') hxQj hxQj'
              · exact hdisj' hxW hxQj'
            · right
              intro e heQj'
              simp only [W_ext, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
              exact .inr (.inr (hedges' e heQj'))
        have hlen_ext : W_ext.length = (Q j).length + W.length + 1 := by
          simp only [W_ext, Walk.length_append, Walk.length_reverse, Walk.length_cons]
          omega
        have hle := hP_max W_ext hW_ext_resp
        have := hQ_pos j
        omega
      · subst hzb
        have hdisj_QW : List.Disjoint (Q j).support W.support := by
          intro x hxQ hxW
          exact hJout_disj j hj_out ((hW_supp x).mp hxW) hxQ
        let W_ext : G.Walk (a j) v := (Q j).append (Walk.cons huz.symm W)
        have hW_ext_path : W_ext.IsPath :=
          isPath_append_cons_of_disjoint (hQ_path j) hW.1 hdisj_QW huz.symm
        have hW_ext_resp : IsSystemRespectingPath Q W_ext := by
          refine ⟨hW_ext_path, fun j' ↦ ?_⟩
          by_cases hjj' : j' = j
          · subst hjj'
            right
            intro e heQ
            simp only [W_ext, Walk.edges_append, List.mem_append]
            exact .inl heQ
          · rcases hW.2 j' with hdisj' | hedges'
            · left
              intro x hxExt hxQj'
              simp only [W_ext, Walk.support_append, Walk.support_cons, List.mem_append,
                List.tail_cons] at hxExt
              rcases hxExt with hxQj | hxW
              · exact hQ_disj (Ne.symm hjj') hxQj hxQj'
              · exact hdisj' hxW hxQj'
            · right
              intro e heQj'
              simp only [W_ext, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
              exact .inr (.inr (hedges' e heQj'))
        have hlen_ext : W_ext.length = (Q j).length + W.length + 1 := by
          simp only [W_ext, Walk.length_append, Walk.length_cons]
          omega
        have hle := hP_max W_ext hW_ext_resp
        have := hQ_pos j
        omega
    · push Not at hz_some_Q
      let W_ext : G.Walk z v := Walk.cons huz.symm W
      have hW_ext_path : W_ext.IsPath := hW.1.cons hz_not_W
      have hW_ext_resp : IsSystemRespectingPath Q W_ext := by
        refine ⟨hW_ext_path, fun j' ↦ ?_⟩
        rcases hW.2 j' with hdisj' | hedges'
        · left
          intro x hxExt hxQj'
          rw [Walk.support_cons, List.mem_cons] at hxExt
          rcases hxExt with rfl | hxW
          · exact hz_some_Q j' hxQj'
          · exact hdisj' hxW hxQj'
        · right
          intro e heQj'
          rw [Walk.edges_cons, List.mem_cons]
          exact .inr (hedges' e heQj')
      have hle := hP_max W_ext hW_ext_resp
      simp only [W_ext, Walk.length_cons] at hle
      omega
  have hx₀_out : ∀ z, G.Adj x₀ z → z ∉ P.support → z ∈ I_out :=
    h_end_outside_mem_Iout P hP_resp rfl (fun _ ↦ Iff.rfl)
  have hy₀_out : ∀ z, G.Adj y₀ z → z ∉ P.support → z ∈ I_out := by
    intro z hyz hzP
    refine h_end_outside_mem_Iout P.reverse hP_resp.reverse (Walk.length_reverse P) ?_ z hyz ?_
    · intro x; simp
    · simpa using hzP
  -- Cardinality & arithmetic identities for Jin, Jout, I_in, I_out:
  let e_in : ℕ := ∑ j ∈ Jin, (Q j).length
  let e_out : ℕ := ∑ j ∈ Jout, (Q j).length
  let c_out : ℕ := #Jout
  have he_sum_split : e_in + e_out = ∑ j, (Q j).length :=
    Finset.sum_add_sum_compl Jin fun j ↦ (Q j).length
  have he_sum_le : e_in + e_out ≤ C := he_sum_split.trans_le hQ_sum
  have hI_in_card : #I_in = ∑ j ∈ Jin, ((Q j).length - 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hIntSet_disj hij)]
    exact Finset.sum_congr rfl fun j _ ↦ hIntSet_card j
  have hI_in_le : #I_in ≤ e_in := by
    rw [hI_in_card]
    exact Finset.sum_le_sum fun j _ ↦ Nat.sub_le _ _
  have hI_out_card_eq : #I_out + c_out = e_out := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hIntSet_disj hij)]
    have hc_eq : c_out = ∑ _j ∈ Jout, 1 := by simp [c_out]
    rw [hc_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hIntSet_card j]
    have := hQ_pos j
    omega
  -- Also if c_out = 0 then Jout = ∅ so e_out = 0:
  have he_out_zero_of_c_out_zero : c_out = 0 → e_out = 0 := by
    intro hc0
    have hJ : Jout = ∅ := Finset.card_eq_zero.mp hc0
    simp [e_out, hJ]
  -- Vertex count outside P.support: all Q j for j ∈ Jout lie in V \ P.support.toFinset!
  have hPsupp_card : #P.support.toFinset = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hP_path.support_nodup, Walk.length_support]
  have hPlen_le_V : P.length + 1 ≤ Fintype.card V := by
    rw [← hPsupp_card]
    exact Finset.card_le_univ _
  have hV_out_ge : P.length + 1 + (e_out + c_out) ≤ Fintype.card V := by
    let U_out : Finset V := Jout.biUnion fun j ↦ (Q j).support.toFinset
    have hU_sub : U_out ⊆ Finset.univ \ P.support.toFinset := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨j, hj, hvQ⟩ := hv
      rw [List.mem_toFinset] at hvQ
      rw [Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨Finset.mem_univ v, fun hvP ↦ hJout_disj j hj hvP hvQ⟩
    have hU_card : #U_out = e_out + c_out := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hQ_disj_finset hij)]
      have hc_eq : c_out = ∑ _j ∈ Jout, 1 := by simp [c_out]
      rw [hc_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [List.toFinset_card_of_nodup (hQ_path j).support_nodup, Walk.length_support]
    have hle := Finset.card_le_card hU_sub
    rw [hU_card, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      hPsupp_card] at hle
    omega
  -- Bound #I_out + 1 ≤ C (since either c_out = 0 so e_out = 0 and #I_out = 0, or c_out ≥ 1):
  have hI_out_add_one_le_C : #I_out + 1 ≤ C := by
    by_cases hc0 : c_out = 0
    · have := he_out_zero_of_c_out_zero hc0
      omega
    · omega
  -- Bound neighborhood of x₀ and y₀ along P:
  let m := P.length
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ G.Adj x₀ (P.getVert (i.val + 1))
  let B : Finset (Fin m) := Finset.univ.filter fun i ↦ G.Adj (P.getVert i.val) y₀
  have hdeg_x₀_le : G.degree x₀ ≤ #A + #I_out := by
    have hsub : G.neighborFinset x₀ ⊆ (G.neighborFinset x₀ ∩ P.support.toFinset) ∪ I_out := by
      intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hzP : z ∈ P.support
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz, List.mem_toFinset.mpr hzP⟩)
      · exact Finset.mem_union_right _ (hx₀_out z hz hzP)
    have hcard_in : #(G.neighborFinset x₀ ∩ P.support.toFinset) = #A := by
      symm
      refine Finset.card_bij (fun i _ ↦ P.getVert (i.val + 1))
        (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_) (fun w hw ↦ ?_)
      · rw [Finset.mem_filter] at hi
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hi.2,
          List.mem_toFinset.mpr (P.getVert_mem_support _)⟩
      · have h1 : i.val + 1 ∈ {k | k ≤ P.length} := by dsimp; omega
        have h2 : j.val + 1 ∈ {k | k ≤ P.length} := by dsimp; omega
        have heq := hP_path.getVert_injOn h1 h2 hij
        exact Fin.ext (by omega)
      · rw [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset] at hw
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw.2
        have hk0 : k ≠ 0 := by rintro rfl; exact G.irrefl (Walk.getVert_zero P ▸ hw.1)
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Nat.sub_add_cancel hk1] using hw.1⟩, by simp [Nat.sub_add_cancel hk1]⟩
    calc G.degree x₀ = #(G.neighborFinset x₀) := (G.card_neighborFinset_eq_degree x₀).symm
      _ ≤ #(G.neighborFinset x₀ ∩ P.support.toFinset ∪ I_out) := Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset x₀ ∩ P.support.toFinset) + #I_out := Finset.card_union_le _ _
      _ = #A + #I_out := by rw [hcard_in]
  have hdeg_y₀_le : G.degree y₀ ≤ #B + #I_out := by
    have hsub : G.neighborFinset y₀ ⊆ (G.neighborFinset y₀ ∩ P.support.toFinset) ∪ I_out := by
      intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hzP : z ∈ P.support
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz, List.mem_toFinset.mpr hzP⟩)
      · exact Finset.mem_union_right _ (hy₀_out z hz hzP)
    have hcard_in : #(G.neighborFinset y₀ ∩ P.support.toFinset) = #B := by
      symm
      refine Finset.card_bij (fun i _ ↦ P.getVert i.val)
        (fun i hi ↦ ?_)
        (fun i _ j _ hij ↦ Fin.ext (hP_path.getVert_injOn i.isLt.le j.isLt.le hij))
        (fun w hw ↦ ?_)
      · rw [Finset.mem_filter] at hi
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hi.2.symm,
          List.mem_toFinset.mpr (P.getVert_mem_support _)⟩
      · rw [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset] at hw
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw.2
        have hk_lt : k < m := by
          rcases hk.eq_or_lt with rfl | hlt
          · rw [Walk.getVert_length] at hw; exact (G.irrefl hw.1).elim
          · exact hlt
        exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1.symm⟩, rfl⟩
    calc G.degree y₀ = #(G.neighborFinset y₀) := (G.card_neighborFinset_eq_degree y₀).symm
      _ ≤ #(G.neighborFinset y₀ ∩ P.support.toFinset ∪ I_out) := Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset y₀ ∩ P.support.toFinset) + #I_out := Finset.card_union_le _ _
      _ = #B + #I_out := by rw [hcard_in]
  have hmin_x₀ : G.minDegree ≤ G.degree x₀ := G.minDegree_le_degree x₀
  have hmin_y₀ : G.minDegree ≤ G.degree y₀ := G.minDegree_le_degree y₀
  have hA_le_m : #A ≤ m := (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)
  -- Deduce 2 ≤ P.length:
  have hP_len_two : 2 ≤ P.length := by
    dsimp [m] at hA_le_m
    omega
  -- Forbidden indices along P whose edge s(P.getVert i, P.getVert (i + 1)) lies in F_edges:
  let BadIdx : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ ∃ j ∈ Jin, s(P.getVert i.val, P.getVert (i.val + 1)) ∈ (Q j).edges
  have hBadIdx_le : #BadIdx ≤ e_in := by
    let E_Jin : Finset (Sym2 V) := Jin.biUnion fun j ↦ (Q j).edges.toFinset
    have hE_Jin_card : #E_Jin = e_in := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [List.toFinset_card_of_nodup (hQ_path j).isTrail.edges_nodup, Walk.length_edges]
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        rw [List.mem_toFinset] at he₁ he₂
        induction e using Sym2.ind with
        | h u v =>
          exact hQ_disj hne ((Q j₁).fst_mem_support_of_mem_edges he₁)
            ((Q j₂).fst_mem_support_of_mem_edges he₂)
    rw [← hE_Jin_card]
    refine Finset.card_le_card_of_injOn (fun i ↦ s(P.getVert i.val, P.getVert (i.val + 1)))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hi
      obtain ⟨j, hj, hej⟩ := hi.2
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨j, hj, List.mem_toFinset.mpr hej⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, h1⟩
      · exact Fin.ext (hP_path.getVert_injOn i₁.isLt.le i₂.isLt.le h0)
      · have := hP_path.getVert_injOn i₁.isLt.le
          (by dsimp [m] at i₂; omega : i₂.val + 1 ≤ P.length) h0
        have := hP_path.getVert_injOn
          (by dsimp [m] at i₁; omega : i₁.val + 1 ≤ P.length) i₂.isLt.le h1
        omega
  -- Pigeonhole on Fin m: #(A ∩ B \ BadIdx) > 0!
  have hex_good_idx : ∃ i : Fin m, i ∈ A ∧ i ∈ B ∧ i ∉ BadIdx := by
    have hunion_AB : #(A ∪ B) ≤ m := (Finset.card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum_AB := Finset.card_union_add_card_inter A B
    have hsdiff : #((A ∩ B) \ BadIdx) + #BadIdx ≥ #(A ∩ B) := by
      have h1 := Finset.card_sdiff_add_card_inter (A ∩ B) BadIdx
      have h2 : #((A ∩ B) ∩ BadIdx) ≤ #BadIdx := Finset.card_le_card Finset.inter_subset_right
      omega
    have hpos : 0 < #((A ∩ B) \ BadIdx) := by
      dsimp [m] at hunion_AB
      by_cases hc0 : c_out = 0
      · have := he_out_zero_of_c_out_zero hc0
        omega
      · omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_inter] at hi
    exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  obtain ⟨i, hiA, hiB, hi_not_bad⟩ := hex_good_idx
  rw [Finset.mem_filter] at hiA hiB
  -- Close P along i into a cycle cyc on P.support preserving all edges of Q j for j ∈ Jin!
  obtain ⟨cyc, hcyc, hcyc_len, hcyc_supp, hcyc_edges⟩ :=
    close_path_at_index hP_path hP_len_two i.isLt hiA.2 hiB.2
  have hcyc_Jin : ∀ j ∈ Jin, ∀ e ∈ (Q j).edges, e ∈ cyc.edges := by
    intro j hj e heQ
    have heP : e ∈ P.edges := (hJin_iff j).mp hj e heQ
    refine hcyc_edges e heP fun he_eq ↦ hi_not_bad ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, j, hj, he_eq ▸ heQ⟩
  -- Now prove P.support.toFinset = Finset.univ (hence cyc is Hamiltonian and Jout = ∅)!
  by_cases hspan : P.support.toFinset = Finset.univ
  · have hJout_empty : Jout = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have ha_univ : a j ∈ P.support.toFinset := hspan.symm ▸ Finset.mem_univ (a j)
      rw [List.mem_toFinset] at ha_univ
      exact hJout_disj j hj ha_univ (Q j).start_mem_support
    have hcyc_len_V : cyc.length = Fintype.card V := by
      have hc := congrArg Finset.card hspan
      rw [hPsupp_card, Finset.card_univ] at hc
      omega
    have hHam : cyc.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len_V⟩
    refine ⟨x₀, cyc, hHam, fun j e heQ ↦ ?_⟩
    by_cases hj : j ∈ Jin
    · exact hcyc_Jin j hj e heQ
    · have hj_out : j ∈ Jout := Finset.mem_compl.mpr hj
      rw [hJout_empty] at hj_out
      exact (Finset.notMem_empty j hj_out).elim
  · exfalso
    obtain ⟨z, hz_not_P, hz_not_Iout⟩ : ∃ z : V, z ∉ P.support ∧ z ∉ I_out := by
      rcases Finset.eq_empty_or_nonempty Jout with hJout_eq | ⟨j₁, hj₁⟩
      · have hne_sdiff : (Finset.univ \ P.support.toFinset).Nonempty := by
          rw [Finset.sdiff_nonempty]
          exact fun h ↦ hspan (Finset.eq_univ_of_forall fun v ↦ h (Finset.mem_univ v))
        obtain ⟨z, hz⟩ := hne_sdiff
        rw [Finset.mem_sdiff, List.mem_toFinset] at hz
        refine ⟨z, hz.2, ?_⟩
        simp [I_out, hJout_eq]
      · refine ⟨a j₁, fun haP ↦ hJout_disj j₁ hj₁ haP (Q j₁).start_mem_support, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨j₂, _, hj₂_int⟩
        rw [hIntSet_mem] at hj₂_int
        by_cases hj₁₂ : j₁ = j₂
        · subst hj₁₂; exact hj₂_int.2.1 rfl
        · exact hQ_disj hj₁₂ (Q j₁).start_mem_support hj₂_int.1
    have hex_w : ∃ w ∈ P.support, w ∉ I_in ∧ G.Adj z w := by
      by_contra! hno_w
      have hsub_z : G.neighborFinset z ⊆ ((Finset.univ \ P.support.toFinset).erase z) ∪ I_in := by
        intro w hw
        rw [mem_neighborFinset] at hw
        by_cases hwP : w ∈ P.support
        · exact Finset.mem_union_right _ (by_contra fun hw_not_Iin ↦ hno_w w hwP hw_not_Iin hw)
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, ?_⟩)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h ↦ hwP (List.mem_toFinset.mp h)⟩
      have hz_mem_sdiff : z ∈ Finset.univ \ P.support.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h ↦ hz_not_P (List.mem_toFinset.mp h)⟩
      have hcard_out_z : #((Finset.univ \ P.support.toFinset).erase z) =
          Fintype.card V - (P.length + 1) - 1 := by
        rw [Finset.card_erase_of_mem hz_mem_sdiff,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hPsupp_card]
      have hdeg_z_le : G.degree z ≤ (Fintype.card V - (P.length + 1) - 1) + #I_in := by
        calc G.degree z = #(G.neighborFinset z) := (G.card_neighborFinset_eq_degree z).symm
          _ ≤ #(((Finset.univ \ P.support.toFinset).erase z) ∪ I_in) := Finset.card_le_card hsub_z
          _ ≤ #((Finset.univ \ P.support.toFinset).erase z) + #I_in := Finset.card_union_le _ _
          _ = (Fintype.card V - (P.length + 1) - 1) + #I_in := by rw [hcard_out_z]
      have hmin_z : G.minDegree ≤ G.degree z := G.minDegree_le_degree z
      have hPlen_lt_V : P.length + 1 < Fintype.card V := by
        have hlt := Finset.card_lt_card
          (lt_of_le_of_ne (Finset.subset_univ P.support.toFinset) hspan)
        rwa [hPsupp_card, Finset.card_univ] at hlt
      dsimp [m] at hA_le_m
      omega
    obtain ⟨w, hwP, hw_not_Iin, hzw⟩ := hex_w
    have hw_not_any_Int : ∀ j : Fin t, w ∉ IntSet j := by
      intro j hw_int
      by_cases hj : j ∈ Jin
      · exact hw_not_Iin (Finset.mem_biUnion.mpr ⟨j, hj, hw_int⟩)
      · have hj_out : j ∈ Jout := Finset.mem_compl.mpr hj
        exact hJout_disj j hj_out hwP ((hIntSet_mem j w).mp hw_int).1
    have hw_cyc : w ∈ cyc.support := (hcyc_supp w).mpr hwP
    obtain ⟨y', P', hP'_path, hP'_len, hP'_supp, hP'_edges⟩ :=
      open_cycle_avoiding_forbidden hcyc hw_cyc (hnot_internal_unique_F w hw_not_any_Int)
    have hP'_len_eq : P'.length = P.length := by omega
    have hP'_supp_P : ∀ v, v ∈ P'.support ↔ v ∈ P.support :=
      fun v ↦ (hP'_supp v).trans (hcyc_supp v)
    have hP'_resp : IsSystemRespectingPath Q P' := by
      refine ⟨hP'_path, fun j ↦ ?_⟩
      by_cases hj : j ∈ Jin
      · right
        intro e heQ
        exact hP'_edges e (hcyc_Jin j hj e heQ) ⟨j, heQ⟩
      · left
        have hj_out : j ∈ Jout := Finset.mem_compl.mpr hj
        intro v hvP' hvQ
        exact hJout_disj j hj_out ((hP'_supp_P v).mp hvP') hvQ
    have hz_not_P' : z ∉ P'.support := fun h ↦ hz_not_P ((hP'_supp_P z).mp h)
    exact hz_not_Iout
      (h_end_outside_mem_Iout P' hP'_resp hP'_len_eq hP'_supp_P z hzw.symm hz_not_P')

end NontrivialPathSystem

/-! ### Main Pósa Hamiltonian extension theorems -/

/-- **Pósa's vertex-disjoint path system Hamiltonian extension theorem** (sharp natural-number
form): if `G` is a finite simple graph satisfying `Fintype.card V + C ≤ 2 * G.minDegree` for
`1 ≤ C`, and `L` is a union of vertex-disjoint paths in `G` with at most `C` edges, then `G`
contains a Hamiltonian cycle `p` with `L ≤ p.toSubgraph`. -/
theorem include_path_forest_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℕ} (hC : 1 ≤ C)
    (hdeg : Fintype.card V + C ≤ 2 * G.minDegree) {L : G.Subgraph}
    (hL : IsVertexDisjointPathUnion G L) (he : L.edgeSet.ncard ≤ C) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ L ≤ p.toSubgraph := by
  have hV_ne : Nonempty V := by
    by_contra! h_empty
    have hmin0 : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  have hmin_lt : G.minDegree < Fintype.card V := G.minDegree_lt_card
  have hn3 : 3 ≤ Fintype.card V := by omega
  obtain ⟨k, u, v, P, hP_path, hP_disj, rfl⟩ := hL
  have hsum_le : ∑ i, (P i).length ≤ C := by
    rwa [← ncard_edgeSet_iSup_of_pairwise_disjoint_paths P hP_path hP_disj]
  -- Filter indices i : Fin k with 1 ≤ (P i).length:
  let PosIdx : Finset (Fin k) := Finset.univ.filter fun i ↦ 1 ≤ (P i).length
  let t := #PosIdx
  have hcard_pos : Fintype.card PosIdx = t := Fintype.card_coe PosIdx
  let emb : Fin t ≃ PosIdx := (Fintype.equivFinOfCardEq hcard_pos).symm
  let idx (j : Fin t) : Fin k := (emb j).val
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ emb.injective (Subtype.ext h)
  let a' (j : Fin t) : V := u (idx j)
  let b' (j : Fin t) : V := v (idx j)
  let Q (j : Fin t) : G.Walk (a' j) (b' j) := P (idx j)
  have hQ_path : ∀ j, (Q j).IsPath := fun j ↦ hP_path (idx j)
  have hQ_pos : ∀ j, 1 ≤ (Q j).length := fun j ↦ (Finset.mem_filter.mp (emb j).prop).2
  have hQ_disj : Pairwise fun j₁ j₂ ↦ List.Disjoint (Q j₁).support (Q j₂).support :=
    fun _ _ hne ↦ hP_disj (hidx_inj.ne hne)
  have hQ_sum : ∑ j, (Q j).length ≤ C := by
    have hle_pos : ∑ j : Fin t, (Q j).length ≤ ∑ i : Fin k, (P i).length := by
      have heq_sum : ∑ j : Fin t, (Q j).length = ∑ i ∈ PosIdx, (P i).length := by
        rw [← Finset.sum_attach PosIdx fun i ↦ (P i).length]
        exact Fintype.sum_equiv emb (fun j ↦ (Q j).length)
          (fun x ↦ (P x.val).length) fun _ ↦ rfl
      rw [heq_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact hle_pos.trans hsum_le
  -- Obtain a Hamiltonian cycle p containing all edges of every Q j (using Dirac if t = 0):
  obtain ⟨r, p, hp_ham, hp_edges⟩ :
      ∃ (r : V) (p : G.Walk r r),
        p.IsHamiltonianCycle ∧ ∀ j : Fin t, ∀ e ∈ (Q j).edges, e ∈ p.edges := by
    by_cases ht0 : t = 0
    · have hdirac : G.IsHamiltonian := G.isHamiltonian_of_dirac hn3 fun w ↦ by
        have := G.minDegree_le_degree w
        omega
      obtain ⟨r, p, hp⟩ := hdirac (by omega)
      refine ⟨r, p, hp, fun j ↦ ?_⟩
      exfalso; exact Nat.not_lt_zero j.val (ht0 ▸ j.isLt)
    · exact exists_hamiltonianCycle_containing_nontrivial_paths G hC (Nat.pos_of_ne_zero ht0)
        hdeg Q hQ_path hQ_pos hQ_disj hQ_sum
  -- Show ⨆ i, (P i).toSubgraph ≤ p.toSubgraph:
  refine ⟨r, p, hp_ham, iSup_le fun i ↦ ?_⟩
  refine ⟨fun w _ ↦ p.mem_verts_toSubgraph.mpr (hp_ham.mem_support w), fun x y hxy ↦ ?_⟩
  rw [Walk.adj_toSubgraph_iff_mem_edges] at hxy ⊢
  have hi_pos : 1 ≤ (P i).length := by
    have hlen_ed : (P i).edges.length = (P i).length := Walk.length_edges (P i)
    have hpos_ed : 0 < (P i).edges.length := List.length_pos_of_mem hxy
    omega
  have hi_mem : i ∈ PosIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩
  let j : Fin t := emb.symm ⟨i, hi_mem⟩
  have hidx_j : idx j = i := by simp [idx, j]
  have hxy_Q : s(x, y) ∈ (Q j).edges := by
    have hmem : ∀ i' : Fin k, i' = i → s(x, y) ∈ (P i').edges := by
      rintro _ rfl
      exact hxy
    exact hmem (idx j) hidx_j
  exact hp_edges j s(x, y) hxy_Q

/-- **Pósa's vertex-disjoint path system Hamiltonian extension theorem** (real-valued minimum-degree
form): if `G` is a finite simple graph with minimum degree at least `(|V| / 2) + ((C + 1) / 2)` for
an integer `C ≥ 1`, and `L` is a union of vertex-disjoint paths in `G` with `|E(L)| ≤ C`, then `G`
contains a Hamiltonian cycle containing `L` as a subgraph. -/
theorem include_path_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℕ} (hC : 1 ≤ C)
    (hdeg : (Fintype.card V : ℝ) / 2 + ((C : ℝ) + 1) / 2 ≤ (G.minDegree : ℝ))
    {L : G.Subgraph} (hL : IsVertexDisjointPathUnion G L) (he : L.edgeSet.ncard ≤ C) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ L ≤ p.toSubgraph := by
  have hdeg_nat : Fintype.card V + C ≤ 2 * G.minDegree := by
    have hreal : ((Fintype.card V + C + 1 : ℕ) : ℝ) ≤ ((2 * G.minDegree : ℕ) : ℝ) := by
      push_cast
      linarith
    have hlt := Nat.cast_le.mp hreal
    omega
  exact include_path_forest_nat G hC hdeg_nat hL he

/-- Specialization of `include_path_forest` when the minimum degree equals
`(|V| / 2) + ((C + 1) / 2)`. -/
theorem include_path_forest_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℕ} (hC : 1 ≤ C)
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + ((C : ℝ) + 1) / 2)
    {L : G.Subgraph} (hL : IsVertexDisjointPathUnion G L) (he : L.edgeSet.ncard ≤ C) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ L ≤ p.toSubgraph :=
  include_path_forest G hC hdeg.symm.le hL he

end Papers.arxiv_2507_17739
