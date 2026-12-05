module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Spanning Tree Proxy and Metric Net Size Bound

Formalizes the MST proxy $\mathrm{MST}(X)$ using `SimpleGraph.IsMST` from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`, the classic
2-approximation between $\mathrm{MST}(X)$ and $\mathrm{OPT}(X)$, the $r$-net size lemma,
and the distance-matrix MST oracle equivalence for Christian Bertram, *Online Metric TSP*
(`arXiv:2504.17716`, Section 3 and Appendix A.1).

## Main definitions

- `distEdgeWeight`: symmetric edge weight `s(u, v) ↦ dist u.1 v.1` on the complete graph over a
  finite subset `X : Finset M`.
- `mstWeight`: minimum spanning tree weight $\mathrm{MST}(X)$ (`main.tex:181-184`).
- `mstWeightPseudo`: minimum spanning tree weight computed directly from a pseudometric distance
  matrix `D : Fin k → Fin k → ℝ` for distance-oracle algorithms.

## Main results

- `mstWeight_le_optSet`, `optSet_le_two_mul_mstWeight`, `mst_two_approx`:
  Lemma `2-approx` (`main.tex:191-194`, Appendix A.1 `main.tex:517-523`),
  $\mathrm{MST}(X) \le \mathrm{OPT}(X) \le 2\,\mathrm{MST}(X)$.
- `net_size_le_two_mul_mstWeight`: Lemma `net-size` (`main.tex:212-220`),
  $(|C| - 1) r \le 2\,\mathrm{MST}(X)$.
- `mstWeightPseudo_distMatrix`: the distance-matrix MST weight on a stream equals `mstWeight` of
  its image.
-/

public section

namespace Papers.arxiv_2504_17716

/-! ### Minimum spanning tree weight on finite subsets -/

/-- Edge weight function `s(u, v) ↦ dist u.1 v.1` on the complete graph over `↥X`. -/
def distEdgeWeight {M : Type*} [PseudoMetricSpace M] (X : Finset M) : Sym2 ↥X → ℝ :=
  Sym2.lift ⟨fun u v ↦ dist u.1 v.1, fun u v ↦ dist_comm u.1 v.1⟩

/-- Evaluation of `distEdgeWeight` on an unordered pair `s(u, v)`. -/
@[simp] theorem distEdgeWeight_mk {M : Type*} [PseudoMetricSpace M] (X : Finset M) (u v : ↥X) :
    distEdgeWeight X s(u, v) = dist u.1 v.1 := by
  unfold distEdgeWeight
  rfl

/-- `distEdgeWeight` is always nonnegative. -/
theorem distEdgeWeight_nonneg {M : Type*} [PseudoMetricSpace M] (X : Finset M) (e : Sym2 ↥X) :
    0 ≤ distEdgeWeight X e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

/-- The complete graph `⊤` on a nonempty type is connected. -/
private theorem connected_top_of_nonempty {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

/-- The minimum spanning tree weight $\mathrm{MST}(X)$ of the complete graph on a finite subset
$X \subseteq M$ with edge weights given by `dist` (Definition at `main.tex:181-184`), defined to
be `0` when $X = \emptyset$. -/
noncomputable def mstWeight {M : Type*} [PseudoMetricSpace M] (X : Finset M) : ℝ := by
  classical
  exact if h : X.Nonempty then
    have : Nonempty ↥X := h.to_subtype
    let hEx := SimpleGraph.exists_isMST (V := ↥X) (G := ⊤) connected_top_of_nonempty
      (distEdgeWeight X)
    SimpleGraph.edgeWeightSum hEx.choose (distEdgeWeight X)
  else 0

/-- `mstWeight X` equals `edgeWeightSum T (distEdgeWeight X)` for every MST `T` of `(⊤, X)`. -/
theorem mstWeight_eq_of_isMST {M : Type*} [PseudoMetricSpace M] {X : Finset M}
    {T : SimpleGraph ↥X} (hT : SimpleGraph.IsMST ⊤ (distEdgeWeight X) T) :
    mstWeight X = SimpleGraph.edgeWeightSum T (distEdgeWeight X) := by
  classical
  have hne : X.Nonempty := by
    obtain ⟨v⟩ := hT.1.2.connected.nonempty
    exact ⟨v.1, v.2⟩
  unfold mstWeight
  simp only [hne, ↓reduceDIte]
  have : Nonempty ↥X := hne.to_subtype
  have hMST := (SimpleGraph.exists_isMST (V := ↥X) (G := ⊤) connected_top_of_nonempty
    (distEdgeWeight X)).choose_spec
  exact le_antisymm (hMST.2 T hT.1) (hT.2 _ hMST.1)

/-- `mstWeight X` is at most the edge weight sum of any spanning tree of `⊤` on `↥X`. -/
theorem mstWeight_le_of_isSpanningTree {M : Type*} [PseudoMetricSpace M] {X : Finset M}
    {T : SimpleGraph ↥X} (hT : SimpleGraph.IsSpanningTree ⊤ T) :
    mstWeight X ≤ SimpleGraph.edgeWeightSum T (distEdgeWeight X) := by
  classical
  have hne : X.Nonempty := by
    obtain ⟨v⟩ := hT.2.connected.nonempty
    exact ⟨v.1, v.2⟩
  have : Nonempty ↥X := hne.to_subtype
  obtain ⟨T₀, hT₀⟩ := SimpleGraph.exists_isMST (V := ↥X) (G := ⊤) connected_top_of_nonempty
    (distEdgeWeight X)
  rw [mstWeight_eq_of_isMST hT₀]
  exact hT₀.2 T hT

/-- `mstWeight` of the empty set is `0`. -/
@[simp] theorem mstWeight_empty {M : Type*} [PseudoMetricSpace M] :
    mstWeight (∅ : Finset M) = 0 := by
  classical
  unfold mstWeight
  simp

/-- `mstWeight` is always nonnegative. -/
theorem mstWeight_nonneg {M : Type*} [PseudoMetricSpace M] (X : Finset M) :
    0 ≤ mstWeight X := by
  classical
  by_cases hne : X.Nonempty
  · have : Nonempty ↥X := hne.to_subtype
    obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (V := ↥X) (G := ⊤) connected_top_of_nonempty
      (distEdgeWeight X)
    rw [mstWeight_eq_of_isMST hT, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    exact Finset.sum_nonneg fun e _ ↦ distEdgeWeight_nonneg X e
  · unfold mstWeight
    simp [hne]

/-- `mstWeight` of a singleton is `0`. -/
@[simp] theorem mstWeight_singleton {M : Type*} [PseudoMetricSpace M] (x : M) :
    mstWeight ({x} : Finset M) = 0 := by
  classical
  have : Nonempty ↥({x} : Finset M) := ⟨⟨x, Finset.mem_singleton_self x⟩⟩
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (V := ↥({x} : Finset M)) (G := ⊤)
    connected_top_of_nonempty (distEdgeWeight {x})
  rw [mstWeight_eq_of_isMST hT, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hempty : T.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hu : u.1 = x := Finset.mem_singleton.mp u.2
      have hv : v.1 = x := Finset.mem_singleton.mp v.2
      exact he.ne (Subtype.ext (hu.trans hv.symm))
  simp [hempty]

/-- Along any walk in a simple graph on `↥X`, the endpoint distance is at most the sum of edge
weights along the walk. -/
private theorem dist_le_walk_weight_sum {M : Type*} [PseudoMetricSpace M] {X : Finset M}
    {G : SimpleGraph ↥X} {u v : ↥X} (p : G.Walk u v) :
    dist u.1 v.1 ≤ (p.edges.map (distEdgeWeight X)).sum := by
  induction p with
  | nil => simp
  | @cons a b c _ rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, distEdgeWeight_mk]
    linarith [dist_triangle a.1 b.1 c.1]

/-- For any two points `x, y ∈ X`, `dist x y ≤ mstWeight X` (`main.tex:337`). -/
theorem dist_le_mstWeight {M : Type*} [PseudoMetricSpace M] {X : Finset M} {x y : M}
    (hx : x ∈ X) (hy : y ∈ X) : dist x y ≤ mstWeight X := by
  classical
  have : Nonempty ↥X := ⟨⟨x, hx⟩⟩
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (V := ↥X) (G := ⊤) connected_top_of_nonempty
    (distEdgeWeight X)
  rw [mstWeight_eq_of_isMST hT, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  obtain ⟨p, hp⟩ := hT.1.2.connected.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  have h1 : dist x y ≤ (p.edges.map (distEdgeWeight X)).sum := dist_le_walk_weight_sum p
  have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
  have hsub : p.edges.toFinset ⊆ T.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have h2 : (p.edges.map (distEdgeWeight X)).sum = ∑ e ∈ p.edges.toFinset, distEdgeWeight X e := by
    rw [← List.sum_toFinset _ hnodup]
  have h3 :
      ∑ e ∈ p.edges.toFinset, distEdgeWeight X e ≤ ∑ e ∈ T.edgeFinset, distEdgeWeight X e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ distEdgeWeight_nonneg X e
  linarith

/-! ### Lemma `2-approx`: $\mathrm{MST}(X) \le \mathrm{OPT}(X) \le 2\,\mathrm{MST}(X)$ -/

/-- Path graph on `Fin m` connecting consecutive indices `i` and `i + 1`. -/
private def finPathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- `finPathGraph m` is connected for `0 < m`. -/
private theorem finPathGraph_connected {m : ℕ} (hm : 0 < m) : (finPathGraph m).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun i j ↦ ?_⟩
  have hreach_le : ∀ a b : Fin m, a.1 ≤ b.1 → (finPathGraph m).Reachable a b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this
      exact SimpleGraph.Reachable.refl a
    | succ k ih =>
      let a' : Fin m := ⟨a.1 + 1, by omega⟩
      have ha'val : a'.1 = a.1 + 1 := rfl
      have hadj : (finPathGraph m).Adj a a' := Or.inl rfl
      exact hadj.reachable.trans (ih a' b (by omega) (by omega))
  rcases le_total i.1 j.1 with hij | hji
  · exact hreach_le i j hij
  · exact (hreach_le j i hji).symm

/-- Edge finset of `finPathGraph m` is in bijection with `Fin (m - 1)`. -/
private theorem finPathGraph_edgeFinset {m : ℕ} [Fintype (finPathGraph m).edgeSet] :
    (finPathGraph m).edgeFinset =
      Finset.univ.image (fun i : Fin (m - 1) ↦
        s((⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le m 1)⟩ : Fin m),
          (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ : Fin m))) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, finPathGraph]
    constructor
    · rintro (huv | hvu)
      · refine ⟨⟨u.1, by omega⟩, ?_⟩
        rw [Sym2.eq_iff]
        left
        exact ⟨Fin.ext rfl, Fin.ext huv⟩
      · refine ⟨⟨v.1, by omega⟩, ?_⟩
        rw [Sym2.eq_iff]
        right
        exact ⟨Fin.ext rfl, Fin.ext hvu⟩
    · rintro ⟨i, hi⟩
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
      · right; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega

/-- `finPathGraph m` is a tree for `0 < m`. -/
private theorem finPathGraph_isTree {m : ℕ} (hm : 0 < m) : (finPathGraph m).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨finPathGraph_connected hm, ?_⟩
  have hcard_edge : (finPathGraph m).edgeFinset.card = m - 1 := by
    rw [finPathGraph_edgeFinset, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hval := congrArg Fin.val h1
        dsimp at hval
        exact Fin.ext hval
      · have hval1 := congrArg Fin.val h1
        have hval2 := congrArg Fin.val h2
        dsimp at hval1 hval2
        omega
  have hnat_edge : Nat.card (finPathGraph m).edgeSet = (finPathGraph m).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hnat_edge, hcard_edge, Nat.card_fin]
  omega

/-- First half of Lemma `2-approx` (`main.tex:191-194`, Appendix A.1 `main.tex:519-520`):
$\mathrm{MST}(X) \le \mathrm{OPT}(X)$. -/
theorem mstWeight_le_optSet {M : Type*} [PseudoMetricSpace M] (X : Finset M) :
    mstWeight X ≤ optSet X := by
  classical
  by_cases hne : X.Nonempty
  · have hm : 0 < X.card := hne.card_pos
    obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq
      (fun i : Fin X.card ↦ (X.equivFin.symm i).1)
    let e : Fin X.card ≃ ↥X := σ.trans X.equivFin.symm
    have hopt : optSet X = arrayCost (fun i : Fin X.card ↦ (e i).1) := by
      rw [optSet_eq_optSeq_of_equiv X X.equivFin.symm, ← hσ]
      rfl
    let T : SimpleGraph ↥X := SimpleGraph.map e.toEmbedding (finPathGraph X.card)
    have hiso : finPathGraph X.card ≃g T := SimpleGraph.Iso.map e (finPathGraph X.card)
    have hT_adj : ∀ u v : ↥X, T.Adj u v ↔ (finPathGraph X.card).Adj (e.symm u) (e.symm v) := by
      intro u v
      simp only [T, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        simpa using hab
      · intro hab
        exact ⟨e.symm u, e.symm v, hab, e.apply_symm_apply u, e.apply_symm_apply v⟩
    have hT_tree : T.IsTree := hiso.isTree_iff.mp (finPathGraph_isTree hm)
    have hT_span : SimpleGraph.IsSpanningTree ⊤ T := ⟨le_top, hT_tree⟩
    have hle := mstWeight_le_of_isSpanningTree hT_span
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at hle
    have hedge_T :
        T.edgeFinset =
          Finset.univ.image (fun i : Fin (X.card - 1) ↦
            s(e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le X.card 1)⟩,
              e ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) := by
      ext z
      induction z using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · intro hadj
          have hadj' : (finPathGraph X.card).Adj (e.symm u) (e.symm v) := (hT_adj u v).mp hadj
          have hmem : s(e.symm u, e.symm v) ∈ (finPathGraph X.card).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr hadj'
          rw [finPathGraph_edgeFinset, Finset.mem_image] at hmem
          obtain ⟨i, _, hi⟩ := hmem
          refine ⟨i, ?_⟩
          rw [Sym2.eq_iff] at hi ⊢
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [h1, Equiv.apply_symm_apply], by rw [h2, Equiv.apply_symm_apply]⟩
          · right; exact ⟨by rw [h1, Equiv.apply_symm_apply], by rw [h2, Equiv.apply_symm_apply]⟩
        · rintro ⟨i, hi⟩
          rw [Sym2.eq_iff] at hi
          have hadj_fin :
              (finPathGraph X.card).Adj
                ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le X.card 1)⟩
                ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := Or.inl rfl
          have hadj_T :
              T.Adj (e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le X.card 1)⟩)
                    (e ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) :=
            (hT_adj _ _).mpr (by simpa using hadj_fin)
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hadj_T
          · rw [← h1, ← h2]; exact hadj_T.symm
    have hinj :
        Function.Injective (fun i : Fin (X.card - 1) ↦
          s(e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le X.card 1)⟩,
            e ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hval := congrArg Fin.val (e.injective h1)
        dsimp at hval
        exact Fin.ext hval
      · have hval1 := congrArg Fin.val (e.injective h1)
        have hval2 := congrArg Fin.val (e.injective h2)
        dsimp at hval1 hval2
        omega
    rw [hedge_T, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)] at hle
    rw [hopt, arrayCost_eq_sum_pred]
    simpa [distEdgeWeight_mk] using hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Closed walk cost of a list `L`: walk cost plus return edge from last to first. -/
private def closedWalkCost {M : Type*} [PseudoMetricSpace M] : List M → ℝ
  | [] => 0
  | a :: bs => listWalkCost (a :: bs ++ [a])

/-- `listWalkCost` is at most `closedWalkCost`. -/
private theorem listWalkCost_le_closedWalkCost {M : Type*} [PseudoMetricSpace M] (L : List M) :
    listWalkCost L ≤ closedWalkCost L := by
  cases L with
  | nil => exact le_rfl
  | cons a bs =>
    exact listWalkCost_sublist_le (List.sublist_append_left (a :: bs) [a])

/-- Inserting `v` right after `u` in a walk increases `listWalkCost` by at most `2 * dist u v`. -/
private theorem listWalkCost_append_insert_le {M : Type*} [PseudoMetricSpace M]
    (A B : List M) (u v : M) :
    listWalkCost (A ++ u :: v :: B) ≤ listWalkCost (A ++ u :: B) + 2 * dist u v := by
  induction A with
  | nil =>
    cases B with
    | nil =>
      simp only [List.nil_append, listWalkCost_cons_cons, listWalkCost_singleton, add_zero]
      linarith [dist_nonneg (x := u) (y := v)]
    | cons w ws =>
      simp only [List.nil_append, listWalkCost_cons_cons]
      linarith [dist_triangle v u w, dist_comm u v]
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, listWalkCost_cons_cons] at ih ⊢
      linarith
    | cons b bs =>
      simp only [List.cons_append, listWalkCost_cons_cons] at ih ⊢
      linarith

/-- Inserting `v` immediately after the first occurrence of `u` in a list. -/
private def insertAfterList {α : Type*} [DecidableEq α] (u v : α) : List α → List α
  | [] => []
  | a :: t => if a = u then a :: v :: t else a :: insertAfterList u v t

/-- If `u ∈ L`, `insertAfterList u v L` splits `L = A ++ u :: B` into `A ++ u :: v :: B`. -/
private theorem exists_eq_insertAfterList {α : Type*} [DecidableEq α] {u : α} (v : α)
    {L : List α} (hu : u ∈ L) :
    ∃ A B : List α, L = A ++ u :: B ∧ insertAfterList u v L = A ++ u :: v :: B := by
  induction L with
  | nil => cases hu
  | cons a t ih =>
    by_cases hau : a = u
    · subst hau
      exact ⟨[], t, rfl, by simp [insertAfterList]⟩
    · have hut : u ∈ t := by
        rcases List.mem_cons.mp hu with rfl | ht
        · exact absurd rfl hau
        · exact ht
      obtain ⟨A, B, hL, hins⟩ := ih hut
      refine ⟨a :: A, B, by simp [hL], ?_⟩
      simp [insertAfterList, hau, hins]

/-- Membership characterization for `insertAfterList`. -/
private theorem mem_insertAfterList_iff {α : Type*} [DecidableEq α] {u : α} (v : α)
    {L : List α} (hu : u ∈ L) (z : α) :
    z ∈ insertAfterList u v L ↔ z = v ∨ z ∈ L := by
  obtain ⟨A, B, hL, hins⟩ := exists_eq_insertAfterList v hu
  rw [hins, hL]
  simp [or_left_comm]

/-- Mapping an injective function commutes with `insertAfterList`. -/
private theorem map_insertAfterList {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (u v : α) (L : List α) :
    (insertAfterList u v L).map f = insertAfterList (f u) (f v) (L.map f) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases hau : a = u
    · subst hau
      simp [insertAfterList]
    · have hfa : f a ≠ f u := fun h ↦ hau (hf h)
      simp [insertAfterList, hau, hfa, ih]

/-- `insertAfterList` increases `closedWalkCost` by at most `2 * dist u v`. -/
private theorem closedWalkCost_insertAfterList_le {M : Type*} [PseudoMetricSpace M]
    [DecidableEq M] {u : M} (v : M) {L : List M} (hu : u ∈ L) :
    closedWalkCost (insertAfterList u v L) ≤ closedWalkCost L + 2 * dist u v := by
  obtain ⟨A, B, hL, hins⟩ := exists_eq_insertAfterList v hu
  rw [hins, hL]
  cases A with
  | nil =>
    simp only [List.nil_append, closedWalkCost]
    have := listWalkCost_append_insert_le [] (B ++ [u]) u v
    simpa [List.cons_append] using this
  | cons a as =>
    simp only [List.cons_append, closedWalkCost]
    have := listWalkCost_append_insert_le (a :: as) (B ++ [a]) u v
    simpa [List.cons_append, List.append_assoc] using this

/-- Inductive tour-growing step on a connected graph `T` over `↥X`. -/
private theorem exists_closedWalk_cover_of_connected {M : Type*} [PseudoMetricSpace M]
    [DecidableEq M] {X : Finset M} (T : SimpleGraph ↥X) [Fintype T.edgeSet]
    (hconn : T.Connected) :
    ∀ (k : ℕ) (L : List ↥X) (E : Finset (Sym2 ↥X)),
      L ≠ [] →
      E ⊆ T.edgeFinset →
      (∀ e ∈ E, ∀ w, w ∈ e → w ∈ L) →
      closedWalkCost (L.map Subtype.val) ≤ 2 * ∑ e ∈ E, distEdgeWeight X e →
      X.card ≤ L.toFinset.card + k →
      ∃ (L' : List ↥X) (E' : Finset (Sym2 ↥X)),
        (∀ v : ↥X, v ∈ L') ∧
        E' ⊆ T.edgeFinset ∧
        closedWalkCost (L'.map Subtype.val) ≤ 2 * ∑ e ∈ E', distEdgeWeight X e := by
  classical
  intro k
  induction k with
  | zero =>
    intro L E _ hET _ hcost hcard
    have hall : L.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : L.toFinset.card ≤ Fintype.card ↥X := Finset.card_le_univ _
      have hf : Fintype.card ↥X = X.card := Fintype.card_coe X
      omega
    refine ⟨L, E, fun v ↦ ?_, hET, hcost⟩
    have hv : v ∈ L.toFinset := by rw [hall]; exact Finset.mem_univ v
    exact List.mem_toFinset.mp hv
  | succ m ih =>
    intro L E hLne hET hEin hcost hcard
    by_cases hall : L.toFinset = Finset.univ
    · refine ⟨L, E, fun v ↦ ?_, hET, hcost⟩
      have hv : v ∈ L.toFinset := by rw [hall]; exact Finset.mem_univ v
      exact List.mem_toFinset.mp hv
    · have hS_ne : L.toFinset.Nonempty := by
        obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hLne
        exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
      obtain ⟨e, hout⟩ := SimpleGraph.exists_isOutgoingEdge hconn hS_ne hall
      obtain ⟨heT, u, huS, v, hvS, rfl⟩ := hout
      have huL : u ∈ L := List.mem_toFinset.mp huS
      have hvL : v ∉ L := fun h ↦ hvS (List.mem_toFinset.mpr h)
      have he_not_E : s(u, v) ∉ E := fun h ↦ hvL (hEin s(u, v) h v (Sym2.mem_mk_right u v))
      let L₁ : List ↥X := insertAfterList u v L
      let E₁ : Finset (Sym2 ↥X) := insert s(u, v) E
      have hL₁_ne : L₁ ≠ [] := by
        intro hnil
        have hv1 : v ∈ L₁ := (mem_insertAfterList_iff v huL v).mpr (Or.inl rfl)
        rw [hnil] at hv1
        cases hv1
      have hE₁_sub : E₁ ⊆ T.edgeFinset :=
        Finset.insert_subset_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heT, hET⟩
      have hE₁_in : ∀ e' ∈ E₁, ∀ w, w ∈ e' → w ∈ L₁ := by
        intro e' he' w hw
        rcases Finset.mem_insert.mp he' with he'eq | he'E
        · rw [he'eq] at hw
          rcases Sym2.mem_iff.mp hw with hwu | hwv
          · rw [hwu]; exact (mem_insertAfterList_iff v huL u).mpr (Or.inr huL)
          · rw [hwv]; exact (mem_insertAfterList_iff v huL v).mpr (Or.inl rfl)
        · exact (mem_insertAfterList_iff v huL w).mpr (Or.inr (hEin e' he'E w hw))
      have hmap_ins :
          L₁.map Subtype.val = insertAfterList u.1 v.1 (L.map Subtype.val) :=
        map_insertAfterList Subtype.val Subtype.val_injective u v L
      have hcost₁ :
          closedWalkCost (L₁.map Subtype.val) ≤ 2 * ∑ e' ∈ E₁, distEdgeWeight X e' := by
        rw [hmap_ins, Finset.sum_insert he_not_E, distEdgeWeight_mk]
        have hstep := closedWalkCost_insertAfterList_le v.1 (L := L.map Subtype.val)
          (List.mem_map_of_mem huL)
        linarith
      have htoFinset₁ : L₁.toFinset = insert v L.toFinset := by
        ext z
        simp only [List.mem_toFinset, Finset.mem_insert]
        exact mem_insertAfterList_iff v huL z
      have hcard₁ : X.card ≤ L₁.toFinset.card + m := by
        rw [htoFinset₁, Finset.card_insert_of_notMem hvS]
        omega
      exact ih L₁ E₁ hL₁_ne hE₁_sub hE₁_in hcost₁ hcard₁

/-- Second half of Lemma `2-approx` (`main.tex:191-194`, Appendix A.1 `main.tex:521-522`):
$\mathrm{OPT}(X) \le 2\,\mathrm{MST}(X)$. -/
theorem optSet_le_two_mul_mstWeight {M : Type*} [PseudoMetricSpace M] (X : Finset M) :
    optSet X ≤ 2 * mstWeight X := by
  classical
  by_cases hne : X.Nonempty
  · have : Nonempty ↥X := hne.to_subtype
    obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (V := ↥X) (G := ⊤) connected_top_of_nonempty
      (distEdgeWeight X)
    rw [mstWeight_eq_of_isMST hT, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    obtain ⟨x₀, hx₀⟩ := hne
    let r : ↥X := ⟨x₀, hx₀⟩
    have h0 : closedWalkCost (([r] : List ↥X).map Subtype.val) ≤
        2 * ∑ e ∈ (∅ : Finset (Sym2 ↥X)), distEdgeWeight X e := by
      simp [closedWalkCost, listWalkCost_cons_cons, listWalkCost_singleton]
    have hcard0 : X.card ≤ ([r] : List ↥X).toFinset.card + X.card := by omega
    obtain ⟨L', E', hcov, hE'sub, hcost⟩ :=
      exists_closedWalk_cover_of_connected T hT.1.2.connected X.card [r] ∅
        (List.cons_ne_nil r []) (Finset.empty_subset _) (fun _ h ↦ absurd h (Finset.notMem_empty _))
        h0 hcard0
    have hopt_le : optSet X ≤ listWalkCost (L'.map Subtype.val) := by
      refine optSet_le_listWalkCost X (L'.map Subtype.val) fun y hy ↦ ?_
      exact List.mem_map.mpr ⟨⟨y, hy⟩, hcov ⟨y, hy⟩, rfl⟩
    have hsum_le :
        ∑ e ∈ E', distEdgeWeight X e ≤ ∑ e ∈ T.edgeFinset, distEdgeWeight X e :=
      Finset.sum_le_sum_of_subset_of_nonneg hE'sub fun e _ _ ↦ distEdgeWeight_nonneg X e
    linarith [listWalkCost_le_closedWalkCost (L'.map Subtype.val)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Lemma `2-approx` (`main.tex:191-194`, Appendix A.1 `main.tex:517-523`):
$\mathrm{MST}(X) \le \mathrm{OPT}(X) \le 2\,\mathrm{MST}(X)$. -/
theorem mst_two_approx {M : Type*} [PseudoMetricSpace M] (X : Finset M) :
    mstWeight X ≤ optSet X ∧ optSet X ≤ 2 * mstWeight X :=
  ⟨mstWeight_le_optSet X, optSet_le_two_mul_mstWeight X⟩

/-! ### Lemma `net-size`: $(|C| - 1) r \le 2\,\mathrm{MST}(X)$ -/

/-- Separated-subset strengthening of Lemma `net-size`: any `r`-separated subset `C ⊆ X`
satisfies `((C.card : ℝ) - 1) * r ≤ 2 * mstWeight X`. -/
theorem separated_subset_le_two_mul_mstWeight {M : Type*} [MetricSpace M] {r : ℝ}
    {X C : Finset M} (hr : 0 ≤ r) (hsub : C ⊆ X)
    (hsep : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → r < dist c c') :
    ((C.card : ℝ) - 1) * r ≤ 2 * mstWeight X := by
  classical
  by_cases hne : C.Nonempty
  · have : Nonempty ↥C := hne.to_subtype
    obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (V := ↥C) (G := ⊤) connected_top_of_nonempty
      (distEdgeWeight C)
    have hmst_C : mstWeight C = ∑ e ∈ T.edgeFinset, distEdgeWeight C e := by
      rw [mstWeight_eq_of_isMST hT, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hcard_edges : T.edgeFinset.card + 1 = C.card := by
      have := hT.1.2.card_edgeFinset
      simpa using this
    have hedge_ge : ∀ e ∈ T.edgeFinset, r ≤ distEdgeWeight C e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hne_uv : u.1 ≠ v.1 := fun h ↦ he.ne (Subtype.ext h)
        exact le_of_lt (hsep u.1 u.2 v.1 v.2 hne_uv)
    have hlower : ((C.card : ℝ) - 1) * r ≤ mstWeight C := by
      rw [hmst_C]
      have hcard_real : (T.edgeFinset.card : ℝ) = (C.card : ℝ) - 1 := by
        have hnat : (T.edgeFinset.card : ℝ) + 1 = (C.card : ℝ) := by exact_mod_cast hcard_edges
        linarith
      calc
        ((C.card : ℝ) - 1) * r = (T.edgeFinset.card : ℝ) * r := by rw [hcard_real]
        _ = ∑ _e ∈ T.edgeFinset, r := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ T.edgeFinset, distEdgeWeight C e := Finset.sum_le_sum hedge_ge
    have hchain : mstWeight C ≤ 2 * mstWeight X := by
      calc
        mstWeight C ≤ optSet C := mstWeight_le_optSet C
        _ ≤ optSet X := optSet_mono hsub
        _ ≤ 2 * mstWeight X := optSet_le_two_mul_mstWeight X
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub, neg_mul, one_mul]
    linarith [mstWeight_nonneg X]

/-- Lemma `net-size` (`main.tex:212-220`): if `C` is an `r`-net of `X`, then
$(|C| - 1) r \le 2\,\mathrm{MST}(X)$. -/
theorem net_size_le_two_mul_mstWeight {M : Type*} [MetricSpace M] {r : ℝ}
    {X C : Finset M} (hnet : IsNet r X C) :
    ((C.card : ℝ) - 1) * r ≤ 2 * mstWeight X :=
  separated_subset_le_two_mul_mstWeight hnet.1 hnet.2.1 hnet.2.2.2

/-! ### Distance-matrix MST oracle equivalence -/

/-- Symmetric edge weight on `Sym2 (Fin k)` induced by a symmetric matrix `D`. -/
private def matrixEdgeWeight {k : ℕ} (D : Fin k → Fin k → ℝ)
    (hcomm : ∀ i j, D i j = D j i) : Sym2 (Fin k) → ℝ :=
  Sym2.lift ⟨D, hcomm⟩

/-- MST weight computed directly from a distance matrix `D : Fin k → Fin k → ℝ` (returns `0` if
`k = 0` or `D` is not a pseudometric matrix). -/
noncomputable def mstWeightPseudo {k : ℕ} (D : Fin k → Fin k → ℝ) : ℝ := by
  classical
  exact if h : 0 < k ∧ IsPseudoMetricMatrix D then
    have : Nonempty (Fin k) := ⟨⟨0, h.1⟩⟩
    let w := matrixEdgeWeight D h.2.2.1
    let hEx := SimpleGraph.exists_isMST (V := Fin k) (G := ⊤) connected_top_of_nonempty w
    SimpleGraph.edgeWeightSum hEx.choose w
  else 0

/-- Pushing a walk along `f : V → W` into a graph `H` on `W` preserving non-stationary edges. -/
private theorem reachable_of_walk_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a ≠ f b → H.Adj (f a) (f b))
    {u v : V} (p : G.Walk u v) : H.Reachable (f u) (f v) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    by_cases hfab : f a = f b
    · rw [hfab]; exact ih
    · exact (hf a b hab hfab).reachable.trans ih

/-- The distance-matrix MST weight of `distMatrix x` equals `mstWeight (Finset.univ.image x)`. -/
theorem mstWeightPseudo_distMatrix {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {k : ℕ}
    (x : Fin k → M) :
    mstWeightPseudo (distMatrix x) = mstWeight (Finset.univ.image x) := by
  classical
  let S := Finset.univ.image x
  by_cases hk : 0 < k
  · have hPM : IsPseudoMetricMatrix (distMatrix x) := isPseudoMetricMatrix_distMatrix x
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hSne : S.Nonempty := ⟨x ⟨0, hk⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    have : Nonempty ↥S := hSne.to_subtype
    let wD := matrixEdgeWeight (distMatrix x) hPM.2.1
    have hPseudoEq :
        ∀ T : SimpleGraph (Fin k), SimpleGraph.IsMST ⊤ wD T →
          mstWeightPseudo (distMatrix x) = SimpleGraph.edgeWeightSum T wD := by
      intro T hT
      unfold mstWeightPseudo
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk, hPM⟩)]
      have hspec := (SimpleGraph.exists_isMST (V := Fin k) (G := ⊤)
        connected_top_of_nonempty wD).choose_spec
      exact le_antisymm (hspec.2 T hT.1) (hT.2 _ hspec.1)
    obtain ⟨T_k, hTk⟩ := SimpleGraph.exists_isMST (V := Fin k) (G := ⊤)
      connected_top_of_nonempty wD
    obtain ⟨T_S, hTS⟩ := SimpleGraph.exists_isMST (V := ↥S) (G := ⊤)
      connected_top_of_nonempty (distEdgeWeight S)
    rw [hPseudoEq T_k hTk, mstWeight_eq_of_isMST hTS]
    apply le_antisymm
    · -- Lift `T_S` to a connected subgraph on `Fin k` by attaching duplicates with 0-weight edges
      let rep : ↥S → Fin k := fun u ↦ (Finset.mem_image.mp u.2).choose
      have hrep_eq : ∀ u : ↥S, x (rep u) = u.1 := fun u ↦ (Finset.mem_image.mp u.2).choose_spec.2
      have hrep_inj : Function.Injective rep := by
        intro u v huv
        exact Subtype.ext (by rw [← hrep_eq u, ← hrep_eq v, huv])
      let liftIdx : Fin k → ↥S := fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
      let E₁ : Finset (Sym2 (Fin k)) := T_S.edgeFinset.image (Sym2.map rep)
      let nonReps : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i ≠ rep (liftIdx i))
      let E₂ : Finset (Sym2 (Fin k)) := nonReps.image (fun i : Fin k ↦ s(i, rep (liftIdx i)))
      let G : SimpleGraph (Fin k) := SimpleGraph.fromEdgeSet (↑(E₁ ∪ E₂) : Set (Sym2 (Fin k)))
      have hG_noloop : ∀ e ∈ E₁ ∪ E₂, ¬e.IsDiag := by
        intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he1
          induction e0 using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he0
            change ¬(s(rep u, rep v) : Sym2 (Fin k)).IsDiag
            rw [Sym2.mk_isDiag_iff]
            exact fun h ↦ he0.ne (hrep_inj h)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he2
          simp only [nonReps, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Sym2.mk_isDiag_iff]
          exact hi
      have hG_edgeFinset : G.edgeFinset = E₁ ∪ E₂ := by
        ext e
        simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
          Finset.mem_coe]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hG_noloop e h⟩⟩
      have hG_adj_rep : ∀ u v : ↥S, T_S.Adj u v → G.Adj (rep u) (rep v) := by
        intro u v huv
        have hmem : s(rep u, rep v) ∈ G.edgeFinset := by
          rw [hG_edgeFinset]
          refine Finset.mem_union_left E₂ (Finset.mem_image.mpr ?_)
          exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mp hmem
      have hG_adj_dup : ∀ i : Fin k, i ≠ rep (liftIdx i) → G.Adj i (rep (liftIdx i)) := by
        intro i hi
        have hmem : s(i, rep (liftIdx i)) ∈ G.edgeFinset := by
          rw [hG_edgeFinset]
          refine Finset.mem_union_right E₁ (Finset.mem_image.mpr ?_)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mp hmem
      have hG_conn : G.Connected := by
        refine ⟨fun i j ↦ ?_⟩
        have hi : G.Reachable i (rep (liftIdx i)) := by
          by_cases h : i = rep (liftIdx i)
          · exact h ▸ SimpleGraph.Reachable.refl i
          · exact (hG_adj_dup i h).reachable
        have hj : G.Reachable (rep (liftIdx j)) j := by
          by_cases h : j = rep (liftIdx j)
          · exact h ▸ SimpleGraph.Reachable.refl j
          · exact (hG_adj_dup j h).symm.reachable
        have hmid : G.Reachable (rep (liftIdx i)) (rep (liftIdx j)) := by
          obtain ⟨p⟩ := hTS.1.2.connected (liftIdx i) (liftIdx j)
          exact reachable_of_walk_map rep (fun a b hab _ ↦ hG_adj_rep a b hab) p
        exact hi.trans (hmid.trans hj)
      have hdisj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp he2
        simp only [nonReps, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        induction e0 using Sym2.ind with
        | _ u v =>
          change s(i, rep (liftIdx i)) = s(rep u, rep v) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hlu : liftIdx i = u := Subtype.ext (by
              change x i = u.1; rw [h1, hrep_eq u])
            rw [hlu] at hi
            exact hi h1
          · have hlv : liftIdx i = v := Subtype.ext (by
              change x i = v.1; rw [h1, hrep_eq v])
            rw [hlv] at hi
            exact hi h1
      obtain ⟨T_lift, hTlift_le, hTlift_tree⟩ := hG_conn.exists_isTree_le
      have hspan : SimpleGraph.IsSpanningTree (⊤ : SimpleGraph (Fin k)) T_lift :=
        ⟨le_top, hTlift_tree⟩
      have hsum_le : SimpleGraph.edgeWeightSum T_k wD ≤ SimpleGraph.edgeWeightSum T_lift wD :=
        hTk.2 T_lift hspan
      rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
          SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at hsum_le ⊢
      have hsub_edges : T_lift.edgeFinset ⊆ E₁ ∪ E₂ := by
        rw [← hG_edgeFinset]
        exact SimpleGraph.edgeFinset_mono hTlift_le
      have hwD_nonneg : ∀ e : Sym2 (Fin k), 0 ≤ wD e := by
        intro e
        induction e using Sym2.ind with
        | _ a b => exact dist_nonneg
      have hE₂_zero : ∑ e ∈ E₂, wD e = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        change dist (x i) (x (rep (liftIdx i))) = 0
        rw [hrep_eq, dist_self]
      have hE₁_eq : ∑ e ∈ E₁, wD e = ∑ e ∈ T_S.edgeFinset, distEdgeWeight S e := by
        rw [Finset.sum_image (fun e₁ _ e₂ _ h ↦ Sym2.map.injective hrep_inj h)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          change dist (x (rep u)) (x (rep v)) = dist u.1 v.1
          rw [hrep_eq, hrep_eq]
      calc
        ∑ e ∈ T_k.edgeFinset, wD e ≤ ∑ e ∈ T_lift.edgeFinset, wD e := hsum_le
        _ ≤ ∑ e ∈ E₁ ∪ E₂, wD e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_edges fun e _ _ ↦ hwD_nonneg e
        _ = (∑ e ∈ E₁, wD e) + ∑ e ∈ E₂, wD e := Finset.sum_union hdisj
        _ = ∑ e ∈ T_S.edgeFinset, distEdgeWeight S e := by rw [hE₁_eq, hE₂_zero, add_zero]
    · -- Push `T_k` forward to a connected subgraph of `⊤` on `↥S`
      let liftIdx : Fin k → ↥S := fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
      let H : SimpleGraph ↥S :=
        { Adj := fun u v ↦ u ≠ v ∧ ∃ i j : Fin k, T_k.Adj i j ∧ x i = u.1 ∧ x j = v.1
          symm := ⟨fun _ _ ⟨hne, i, j, hadj, hi, hj⟩ ↦ ⟨hne.symm, j, i, hadj.symm, hj, hi⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      have hH_conn : H.Connected := by
        refine ⟨fun u v ↦ ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp u.2
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp v.2
        obtain ⟨p⟩ := hTk.1.2.connected i j
        have hreach := reachable_of_walk_map (H := H) liftIdx
          (fun a b hab hne ↦ ⟨hne, a, b, hab, rfl, rfl⟩) p
        have hu : liftIdx i = u := Subtype.ext hi
        have hv : liftIdx j = v := Subtype.ext hj
        rw [hu, hv] at hreach
        exact hreach
      obtain ⟨T_push, hTpush_le, hTpush_tree⟩ := hH_conn.exists_isTree_le
      have hpush_le :
          SimpleGraph.edgeWeightSum T_S (distEdgeWeight S) ≤
            SimpleGraph.edgeWeightSum T_push (distEdgeWeight S) :=
        hTS.2 T_push ⟨le_top, hTpush_tree⟩
      rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
          SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at hpush_le ⊢
      have hex_pre : ∀ e ∈ T_push.edgeFinset,
          ∃ e' ∈ T_k.edgeFinset, Sym2.map liftIdx e' = e := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          obtain ⟨_, i, j, hadjTk, hi, hj⟩ := hTpush_le he
          refine ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hadjTk, ?_⟩
          change s(liftIdx i, liftIdx j) = s(u, v)
          rw [Sym2.eq_iff]
          left
          exact ⟨Subtype.ext hi, Subtype.ext hj⟩
      let pre : Sym2 ↥S → Sym2 (Fin k) := fun e ↦
        if h : e ∈ T_push.edgeFinset then (hex_pre e h).choose else s(⟨0, hk⟩, ⟨0, hk⟩)
      have hpre_mem : ∀ e ∈ T_push.edgeFinset, pre e ∈ T_k.edgeFinset := by
        intro e he
        simp only [pre, he, ↓reduceDIte]
        exact (hex_pre e he).choose_spec.1
      have hpre_map : ∀ e ∈ T_push.edgeFinset, Sym2.map liftIdx (pre e) = e := by
        intro e he
        simp only [pre, he, ↓reduceDIte]
        exact (hex_pre e he).choose_spec.2
      have hpre_inj : Set.InjOn pre ↑T_push.edgeFinset := by
        intro e₁ he₁ e₂ he₂ heq
        rw [← hpre_map e₁ he₁, ← hpre_map e₂ he₂, heq]
      have hwt_map : ∀ e' : Sym2 (Fin k), wD e' = distEdgeWeight S (Sym2.map liftIdx e') := by
        intro e'
        induction e' using Sym2.ind with
        | _ a b => rfl
      have hpre_wt : ∀ e ∈ T_push.edgeFinset, wD (pre e) = distEdgeWeight S e := by
        intro e he
        rw [hwt_map (pre e), hpre_map e he]
      have hsum_img :
          ∑ e ∈ T_push.edgeFinset, distEdgeWeight S e =
            ∑ e' ∈ T_push.edgeFinset.image pre, wD e' := by
        rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h ↦ hpre_inj he₁ he₂ h)]
        exact Finset.sum_congr rfl fun e he ↦ (hpre_wt e he).symm
      have hsub_Tk : T_push.edgeFinset.image pre ⊆ T_k.edgeFinset := by
        intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        exact hpre_mem e he
      have hwD_nonneg : ∀ e : Sym2 (Fin k), 0 ≤ wD e := by
        intro e
        induction e using Sym2.ind with
        | _ a b => exact dist_nonneg
      calc
        ∑ e ∈ T_S.edgeFinset, distEdgeWeight S e
          ≤ ∑ e ∈ T_push.edgeFinset, distEdgeWeight S e := hpush_le
        _ = ∑ e' ∈ T_push.edgeFinset.image pre, wD e' := hsum_img
        _ ≤ ∑ e' ∈ T_k.edgeFinset, wD e' :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Tk fun e' _ _ ↦ hwD_nonneg e'
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    unfold mstWeightPseudo
    simp

end Papers.arxiv_2504_17716
