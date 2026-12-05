module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2510_23670.SpecialGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Extremal $n$-Vertex Graphs for $av_1$

This module characterizes the $n$-vertex graphs minimizing and maximizing the average size
$av_1(G)$ of $1$-nearly independent vertex sets, and establishes the edge-neighborhood extremal
bounds on $av_1(G)$ from Section 3 of Dossou-Olory and Andriantiana, *On the average size of
$1$-nearly independent vertex sets in graphs* (`arXiv:2510.23670`).

## Main declarations

- `IsGoodGraph`, `avgSize_one_ge_two_of_ne_bot`, `avgSize_one_eq_two_iff_isGoodGraph`,
  `avgSize_one_eq_two_iff_isGoodGraph_ne_K1`: characterization of non-edgeless graphs minimizing
  $av_1(G)$ at $av_1(G) = 2$ as good graphs distinct from $K_1$.
- `isGoodGraph_tree_iff_exists_starGraph`, `avgSize_one_ge_two_of_isTree`,
  `starGraph_uniquely_minimizes_avgSize_one_trees`: the star graph $S_n$ uniquely minimizes
  $av_1$ among $n$-vertex trees for $n \ge 2$.
- `minEdgeNeighborCard`, `maxEdgeNeighborCard`, `edgeNeighborCard_bounds`,
  `avgSize_one_delta_bounds`: bounds on $av_1(G)$ in terms of $\delta_1(G)$ and $\delta_2(G)$.
- `singleEdgeGraph`, `avgSize_one_singleEdgeGraph`, `avgSize_one_le_half_add_one`,
  `avgSize_one_eq_half_add_one_iff`, `avgSize_one_max_of_six_le`: the graph
  $G_n = K_2 \cup (n - 2) K_1$ uniquely maximizes $av_1(G)$ at $n/2 + 1$.

## Source correspondence

- Section 3 (`\label{Sect: extr}`): good graphs $\mathcal{H}$ and `\label{Thm:ngraph}`
  (lines 375--387), $\delta_1(G), \delta_2(G)$ and `\label{prop:delta}` (lines 390--416),
  and $G_n := K_2 \cup (n - 2) K_1$ and `\label{Th:GenMax}` (lines 866--893).
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph

section GoodGraphs

/-- A simple graph $G$ is a *good graph* if it is connected and every edge $uv$ satisfies
$N(u) \cup N(v) = V(G)$. -/
def IsGoodGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v, G.Adj u v → G.neighborSet u ∪ G.neighborSet v = Set.univ

/-- Definitional unfolding of `IsGoodGraph`. -/
theorem isGoodGraph_def {V : Type*} (G : SimpleGraph V) :
    IsGoodGraph G ↔ G.Connected ∧ ∀ u v, G.Adj u v → G.neighborSet u ∪ G.neighborSet v = Set.univ :=
  Iff.rfl

private lemma exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra hall
  push Not at hall
  apply hG
  ext u v
  simp [hall u v]

private lemma eq_of_bot_reachable {V : Type*} {G : SimpleGraph V} (hG : G = ⊥) {x y : V}
    (hr : G.Reachable x y) : x = y := by
  subst hG
  rcases hr with ⟨p⟩
  cases p with
  | nil => rfl
  | cons h _ => exact False.elim h

/-- For a non-edgeless simple graph, the edge-neighborhood covering condition automatically
implies connectedness. -/
theorem isGoodGraph_iff_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    IsGoodGraph G ↔ ∀ u v, G.Adj u v → G.neighborSet u ∪ G.neighborSet v = Set.univ := by
  refine ⟨fun h ↦ h.2, fun hall ↦ ⟨?_, hall⟩⟩
  obtain ⟨u₀, v₀, hadj0⟩ := exists_adj_of_ne_bot hG
  have hreach0 : ∀ x : V, G.Reachable u₀ x := by
    intro x
    have hx : x ∈ G.neighborSet u₀ ∪ G.neighborSet v₀ := by
      rw [hall u₀ v₀ hadj0]
      exact Set.mem_univ x
    rcases hx with hux | hvx
    · exact hux.reachable
    · exact hadj0.reachable.trans hvx.reachable
  have : Nonempty V := ⟨u₀⟩
  exact Connected.mk fun x y ↦ (hreach0 x).symm.trans (hreach0 y)

/-- Among finite simple graphs, $K_1$ is the unique edgeless good graph. -/
theorem isGoodGraph_and_eq_bot_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsGoodGraph G ∧ G = ⊥ ↔ Fintype.card V = 1 := by
  constructor
  · rintro ⟨⟨hconn, _⟩, rfl⟩
    obtain ⟨r⟩ := hconn.nonempty
    refine Fintype.card_eq_one_iff.mpr ⟨r, fun x ↦ ?_⟩
    exact eq_of_bot_reachable rfl (hconn.preconnected x r)
  · intro hc
    obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hc
    have hsub : Subsingleton V := ⟨fun a b ↦ (hr a).trans (hr b).symm⟩
    have hbot : G = ⊥ := Subsingleton.elim _ _
    have : Nonempty V := ⟨r⟩
    refine ⟨⟨Connected.mk fun a b ↦ by rw [hr a, hr b], ?_⟩, hbot⟩
    intro u v hadj
    exact (G.ne_of_adj hadj (Subsingleton.elim u v)).elim

/-- Every star graph is a good graph. -/
theorem isGoodGraph_starGraph {V : Type*} (r : V) : IsGoodGraph (SimpleGraph.starGraph r) := by
  refine ⟨SimpleGraph.connected_starGraph r, fun u v huv ↦ ?_⟩
  rw [SimpleGraph.starGraph_adj] at huv
  ext w
  simp only [Set.mem_union, SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj,
    Set.mem_univ, iff_true]
  rcases huv.2 with rfl | rfl
  · by_cases hw : w = u
    · subst hw
      exact Or.inr ⟨huv.1.symm, Or.inr rfl⟩
    · exact Or.inl ⟨Ne.symm hw, Or.inl rfl⟩
  · by_cases hw : w = v
    · subst hw
      exact Or.inl ⟨huv.1, Or.inr rfl⟩
    · exact Or.inr ⟨Ne.symm hw, Or.inl rfl⟩

/-- Every nonempty complete graph is a good graph. -/
theorem isGoodGraph_top {V : Type*} [Nonempty V] : IsGoodGraph (⊤ : SimpleGraph V) := by
  refine ⟨Connected.mk fun a b ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab
      rfl
    · exact Adj.reachable hab
  · have hne : u ≠ v := huv
    ext w
    simp only [Set.mem_union, SimpleGraph.mem_neighborSet, SimpleGraph.top_adj,
      Set.mem_univ, iff_true]
    by_cases hw : w = u
    · exact Or.inr (hw ▸ hne.symm)
    · exact Or.inl (Ne.symm hw)

private lemma isGoodGraph_iff_forall_edgeNeighborFinset_eq_univ {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    IsGoodGraph G ↔ ∀ e ∈ G.edgeFinset, edgeNeighborFinset G e = Finset.univ := by
  rw [isGoodGraph_iff_of_ne_bot hG]
  constructor
  · intro hall e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huniv := hall u v hadj
      ext w
      simp only [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
        Finset.mem_univ, iff_true]
      have hw : w ∈ G.neighborSet u ∪ G.neighborSet v := huniv ▸ Set.mem_univ w
      rcases hw with huw | hvw
      · exact Or.inr huw
      · exact Or.inl hvw
  · intro hall u v hadj
    have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have huniv := hall s(u, v) hmem
    ext w
    simp only [Set.mem_union, SimpleGraph.mem_neighborSet, Set.mem_univ, iff_true]
    have hw : w ∈ edgeNeighborFinset G s(u, v) := huniv ▸ Finset.mem_univ w
    rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset] at hw
    exact hw.symm

/-- Every non-edgeless finite simple graph $G$ satisfies $av_1(G) \ge 2$. -/
theorem avgSize_one_ge_two_of_ne_bot {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    2 ≤ avgSize G 1 := by
  classical
  have hle : 2 + (0 : ℚ) ≤ avgSize G 1 :=
    two_add_le_avgSize_one_of_forall_edge G hG fun e _ ↦ avgSize_nonneg _ 0
  linarith

/-- A non-edgeless finite simple graph $G$ satisfies $av_1(G) = 2$ if and only if $G$ is a good
graph. -/
theorem avgSize_one_eq_two_iff_isGoodGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G ≠ ⊥) :
    avgSize G 1 = 2 ↔ IsGoodGraph G := by
  classical
  rw [isGoodGraph_iff_forall_edgeNeighborFinset_eq_univ G hG]
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    obtain ⟨e₀, he₀, hne₀⟩ := hnot
    have hnonempty : Nonempty ↥((edgeNeighborFinset G e₀ : Set V)ᶜ) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      apply hne₀
      ext w
      simp only [Finset.mem_univ, iff_true]
      by_contra hw
      exact hemp.false ⟨w, hw⟩
    have hcard_pos : (0 : ℚ) < (Fintype.card ↥((edgeNeighborFinset G e₀ : Set V)ᶜ) : ℚ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlt₀ : (0 : ℚ) < avgSize (deleteVerts G (edgeNeighborFinset G e₀)) 0 := by
      have hge := avgSize_zero_ge_top (deleteVerts G (edgeNeighborFinset G e₀))
      have hpos_div : (0 : ℚ) <
          (Fintype.card ↥((edgeNeighborFinset G e₀ : Set V)ᶜ) : ℚ) /
            ((Fintype.card ↥((edgeNeighborFinset G e₀ : Set V)ᶜ) : ℚ) + 1) :=
        div_pos hcard_pos (by linarith)
      linarith
    obtain ⟨hpos, _, hrepr⟩ := avgSize_one_eq_two_add_weighted_avg G hG
    have hsum_pos : (0 : ℚ) <
        ∑ e ∈ G.edgeFinset,
          ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) *
            avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 := by
      refine Finset.sum_pos' ?_ ⟨e₀, he₀, mul_pos (hpos e₀ he₀) hlt₀⟩
      intro e he
      exact mul_nonneg (hpos e he).le (avgSize_nonneg _ 0)
    linarith
  · intro hall
    have hle : avgSize G 1 ≤ 2 + (0 : ℚ) := by
      refine avgSize_one_le_two_add_of_forall_edge G hG fun e he ↦ ?_
      rw [hall e he]
      have hemp : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := ⟨fun ⟨_, hx⟩ ↦ hx (by simp)⟩
      exact le_of_eq (avgSize_zero_of_isEmpty _)
    have hge := avgSize_one_ge_two_of_ne_bot G hG
    linarith

/-- A finite simple graph $G$ satisfies $av_1(G) = 2$ if and only if $G$ is a good graph other
than $K_1$. -/
theorem avgSize_one_eq_two_iff_isGoodGraph_ne_K1 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    avgSize G 1 = 2 ↔ IsGoodGraph G ∧ Fintype.card V ≠ 1 := by
  constructor
  · intro heq
    have hne : G ≠ ⊥ := by
      rintro rfl
      rw [avgSize_one_eq_zero_of_eq_bot (⊥ : SimpleGraph V) rfl] at heq
      norm_num at heq
    have hgood := (avgSize_one_eq_two_iff_isGoodGraph G hne).mp heq
    refine ⟨hgood, fun hc ↦ ?_⟩
    exact hne ((isGoodGraph_and_eq_bot_iff.mpr hc).2)
  · rintro ⟨hgood, hc⟩
    have hne : G ≠ ⊥ := fun hbot ↦ hc (isGoodGraph_and_eq_bot_iff.mp ⟨hgood, hbot⟩)
    exact (avgSize_one_eq_two_iff_isGoodGraph G hne).mpr hgood

private lemma walk_two_isPath {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath := by
  rw [Walk.cons_isPath_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simp [G.ne_of_adj hbc]⟩
  · simp [hac, G.ne_of_adj hab]

private lemma exists_isUniversal_of_isGoodGraph_of_isTree {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (hgood : IsGoodGraph T) :
    ∃ r : V, T.IsUniversal r := by
  classical
  have hconn : T.Connected := hT.connected
  obtain ⟨v₀⟩ := hconn.nonempty
  by_cases hbot : T = ⊥
  · refine ⟨v₀, fun w hw ↦ ?_⟩
    exact (hw (eq_of_bot_reachable hbot (hconn.preconnected v₀ w))).elim
  · obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hbot
    by_cases hex : ∃ u' : V, u' ≠ v ∧ T.Adj u u'
    · obtain ⟨u', hu'v, huu'⟩ := hex
      refine ⟨u, fun w hwu ↦ ?_⟩
      by_contra hnuw
      have hw_mem : w ∈ T.neighborSet u ∪ T.neighborSet v := by
        rw [hgood.2 u v huv]
        exact Set.mem_univ w
      have hvw : T.Adj v w := hw_mem.resolve_left hnuw
      have hw_mem' : w ∈ T.neighborSet u ∪ T.neighborSet u' := by
        rw [hgood.2 u u' huu']
        exact Set.mem_univ w
      have hu'w : T.Adj u' w := hw_mem'.resolve_left hnuw
      let p₁ : T.Walk u w := Walk.cons huv (Walk.cons hvw Walk.nil)
      let p₂ : T.Walk u w := Walk.cons huu' (Walk.cons hu'w Walk.nil)
      have hp₁ : p₁.IsPath := walk_two_isPath huv hvw hwu
      have hp₂ : p₂.IsPath := walk_two_isPath huu' hu'w hwu
      have heq_path : p₁ = p₂ :=
        Subtype.mk.inj ((hT.isAcyclic.subsingleton_path u w).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
      have hv_eq : v = u' := (Walk.cons.inj heq_path).1
      exact hu'v hv_eq.symm
    · refine ⟨v, fun w hwv ↦ ?_⟩
      have hw_mem : w ∈ T.neighborSet u ∪ T.neighborSet v := by
        rw [hgood.2 u v huv]
        exact Set.mem_univ w
      rcases hw_mem with huw | hvw
      · exact (hex ⟨w, hwv.symm, huw⟩).elim
      · exact hvw

/-- A tree is a good graph if and only if it is a star graph. -/
theorem isGoodGraph_tree_iff_exists_starGraph {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    IsGoodGraph T ↔ ∃ r : V, T = SimpleGraph.starGraph r := by
  refine ⟨fun hgood ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_isUniversal_of_isGoodGraph_of_isTree hT hgood
    exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three hr
      hT.isAcyclic.cliqueFree_three⟩
  · rintro ⟨r, rfl⟩
    exact isGoodGraph_starGraph r

private lemma tree_ne_bot_of_two_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) : T ≠ ⊥ := by
  intro hbot
  obtain ⟨r⟩ := hT.connected.nonempty
  have hc : Fintype.card V = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨r, fun x ↦ eq_of_bot_reachable hbot (hT.connected.preconnected x r)⟩
  omega

/-- Every finite tree $T$ on $n \ge 2$ vertices satisfies $av_1(T) \ge 2$. -/
theorem avgSize_one_ge_two_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 ≤ avgSize T 1 :=
  avgSize_one_ge_two_of_ne_bot T (tree_ne_bot_of_two_le_card hT hn)

/-- Among finite trees on $n \ge 2$ vertices, the star graph $S_n$ uniquely minimizes $av_1$ at
$av_1(S_n) = 2$. -/
theorem starGraph_uniquely_minimizes_avgSize_one_trees {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    avgSize T 1 = 2 ↔ ∃ r : V, T = SimpleGraph.starGraph r :=
  (avgSize_one_eq_two_iff_isGoodGraph T (tree_ne_bot_of_two_le_card hT hn)).trans
    (isGoodGraph_tree_iff_exists_starGraph hT)

end GoodGraphs

section EdgeNeighborhoodBounds

/-- The minimum edge-neighborhood cardinality $\delta_1(G) = \min_{uv \in E} |N(v) \cup N(u)|$,
defaulting to $0$ when $G$ is edgeless. -/
noncomputable def minEdgeNeighborCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : G.edgeFinset.Nonempty then
    (G.edgeFinset.image (fun e ↦ (edgeNeighborFinset G e).card)).min' (h.image _)
  else 0

/-- The maximum edge-neighborhood cardinality $\delta_2(G) = \max_{uv \in E} |N(v) \cup N(u)|$,
defaulting to $0$ when $G$ is edgeless. -/
noncomputable def maxEdgeNeighborCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : G.edgeFinset.Nonempty then
    (G.edgeFinset.image (fun e ↦ (edgeNeighborFinset G e).card)).max' (h.image _)
  else 0

private lemma minEdgeNeighborCard_eq_min' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    minEdgeNeighborCard G =
      (G.edgeFinset.image (fun e ↦ (edgeNeighborFinset G e).card)).min' (hne.image _) := by
  classical
  change (if h : _ then _ else _) = _
  split_ifs with h
  · congr 1
    ext x
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, by congr <;> exact Subsingleton.elim _ _⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, by congr <;> exact Subsingleton.elim _ _⟩
  · exact (h (by convert hne)).elim

private lemma maxEdgeNeighborCard_eq_max' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    maxEdgeNeighborCard G =
      (G.edgeFinset.image (fun e ↦ (edgeNeighborFinset G e).card)).max' (hne.image _) := by
  classical
  change (if h : _ then _ else _) = _
  split_ifs with h
  · congr 1
    ext x
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, by congr <;> exact Subsingleton.elim _ _⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, by congr <;> exact Subsingleton.elim _ _⟩
  · exact (h (by convert hne)).elim

/-- For every edge $e \in E(G)$, $\delta_1(G) \le |N(v) \cup N(u)|$. -/
theorem minEdgeNeighborCard_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    minEdgeNeighborCard G ≤ (edgeNeighborFinset G e).card := by
  have hne : G.edgeFinset.Nonempty := ⟨e, he⟩
  rw [minEdgeNeighborCard_eq_min' G hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun e' ↦ (edgeNeighborFinset G e').card) he)

/-- For every edge $e \in E(G)$, $|N(v) \cup N(u)| \le \delta_2(G)$. -/
theorem le_maxEdgeNeighborCard {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (edgeNeighborFinset G e).card ≤ maxEdgeNeighborCard G := by
  have hne : G.edgeFinset.Nonempty := ⟨e, he⟩
  rw [maxEdgeNeighborCard_eq_max' G hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e' ↦ (edgeNeighborFinset G e').card) he)

/-- Every non-edgeless finite simple graph has an edge achieving $\delta_1(G)$. -/
theorem exists_edge_card_eq_minEdgeNeighborCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    ∃ e ∈ G.edgeFinset, (edgeNeighborFinset G e).card = minEdgeNeighborCard G := by
  have hne : G.edgeFinset.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, SimpleGraph.edgeFinset_eq_empty]
  rw [minEdgeNeighborCard_eq_min' G hne]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hne.image _))

/-- Every non-edgeless finite simple graph has an edge achieving $\delta_2(G)$. -/
theorem exists_edge_card_eq_maxEdgeNeighborCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    ∃ e ∈ G.edgeFinset, (edgeNeighborFinset G e).card = maxEdgeNeighborCard G := by
  have hne : G.edgeFinset.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, SimpleGraph.edgeFinset_eq_empty]
  rw [maxEdgeNeighborCard_eq_max' G hne]
  exact Finset.mem_image.mp (Finset.max'_mem _ (hne.image _))

/-- For every non-edgeless finite simple graph $G$ on $n$ vertices,
$2 \le \delta_1(G) \le \delta_2(G) \le n$. -/
theorem edgeNeighborCard_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    2 ≤ minEdgeNeighborCard G ∧
      minEdgeNeighborCard G ≤ maxEdgeNeighborCard G ∧
      maxEdgeNeighborCard G ≤ Fintype.card V := by
  classical
  obtain ⟨e₁, he₁, hmin⟩ := exists_edge_card_eq_minEdgeNeighborCard G hG
  obtain ⟨e₂, he₂, hmax⟩ := exists_edge_card_eq_maxEdgeNeighborCard G hG
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmin]
    exact two_le_card_edgeNeighborFinset G he₁
  · rw [← hmax]
    exact minEdgeNeighborCard_le G he₂
  · rw [← hmax]
    exact Finset.card_le_univ _

/-- Bounds on $av_1(G)$ in terms of $\delta_1(G)$ and $\delta_2(G)$ for every non-edgeless
finite simple graph $G$ on $n$ vertices:
$2 \le \frac{3n + 2 - 3\delta_2(G)}{n + 1 - \delta_2(G)} \le av_1(G)
  \le \frac{n + 4 - \delta_1(G)}{2} \le \frac{n + 2}{2}$. -/
theorem avgSize_one_delta_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    let n : ℚ := Fintype.card V
    let d1 : ℚ := minEdgeNeighborCard G
    let d2 : ℚ := maxEdgeNeighborCard G
    2 ≤ (3 * n + 2 - 3 * d2) / (n + 1 - d2) ∧
    (3 * n + 2 - 3 * d2) / (n + 1 - d2) ≤ avgSize G 1 ∧
    avgSize G 1 ≤ (n + 4 - d1) / 2 ∧
    (n + 4 - d1) / 2 ≤ (n + 2) / 2 := by
  classical
  intro n d1 d2
  obtain ⟨hd1_ge, hd12, hd2_le⟩ := edgeNeighborCard_bounds G hG
  have hd1_q : (2 : ℚ) ≤ d1 := by dsimp only [d1]; exact_mod_cast hd1_ge
  have hd12_q : d1 ≤ d2 := by dsimp only [d1, d2]; exact_mod_cast hd12
  have hd2_q : d2 ≤ n := by dsimp only [d2, n]; exact_mod_cast hd2_le
  have hden_pos : (0 : ℚ) < n + 1 - d2 := by linarith
  have h1 : 2 ≤ (3 * n + 2 - 3 * d2) / (n + 1 - d2) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have h2 : (3 * n + 2 - 3 * d2) / (n + 1 - d2) ≤ avgSize G 1 := by
    have hsplit : (3 * n + 2 - 3 * d2) / (n + 1 - d2) = 2 + (n - d2) / (n + 1 - d2) := by
      have hne : n + 1 - d2 ≠ 0 := hden_pos.ne'
      field_simp
      ring
    rw [hsplit]
    refine two_add_le_avgSize_one_of_forall_edge G hG fun e he ↦ ?_
    have hce_le : (edgeNeighborFinset G e).card ≤ maxEdgeNeighborCard G :=
      le_maxEdgeNeighborCard G he
    have hce_le_n : (edgeNeighborFinset G e).card ≤ Fintype.card V := le_trans hce_le hd2_le
    have hcard_del : Fintype.card ↥((edgeNeighborFinset G e : Set V)ᶜ) =
        Fintype.card V - (edgeNeighborFinset G e).card :=
      card_compl_finset (edgeNeighborFinset G e)
    have hge_top := avgSize_zero_ge_top (deleteVerts G (edgeNeighborFinset G e))
    have hcast_del : (Fintype.card ↥((edgeNeighborFinset G e : Set V)ᶜ) : ℚ) =
        n - ((edgeNeighborFinset G e).card : ℚ) := by
      rw [hcard_del, Nat.cast_sub hce_le_n]
    have hce_q : ((edgeNeighborFinset G e).card : ℚ) ≤ d2 := by
      dsimp only [d2]
      exact_mod_cast hce_le
    have hden_e : (0 : ℚ) < n - ((edgeNeighborFinset G e).card : ℚ) + 1 := by linarith
    have hfrac : (n - d2) / (n + 1 - d2) ≤
        (n - ((edgeNeighborFinset G e).card : ℚ)) /
          (n - ((edgeNeighborFinset G e).card : ℚ) + 1) := by
      rw [div_le_div_iff₀ hden_pos hden_e]
      nlinarith
    rw [hcast_del] at hge_top
    linarith
  have h3 : avgSize G 1 ≤ (n + 4 - d1) / 2 := by
    have hsplit : (n + 4 - d1) / 2 = 2 + (n - d1) / 2 := by ring
    rw [hsplit]
    refine avgSize_one_le_two_add_of_forall_edge G hG fun e he ↦ ?_
    have hce_ge : minEdgeNeighborCard G ≤ (edgeNeighborFinset G e).card :=
      minEdgeNeighborCard_le G he
    have hce_le_n : (edgeNeighborFinset G e).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcard_del : Fintype.card ↥((edgeNeighborFinset G e : Set V)ᶜ) =
        Fintype.card V - (edgeNeighborFinset G e).card :=
      card_compl_finset (edgeNeighborFinset G e)
    have hle_half := avgSize_zero_le_half (deleteVerts G (edgeNeighborFinset G e))
    have hcast_del : (Fintype.card ↥((edgeNeighborFinset G e : Set V)ᶜ) : ℚ) =
        n - ((edgeNeighborFinset G e).card : ℚ) := by
      rw [hcard_del, Nat.cast_sub hce_le_n]
    have hce_q : d1 ≤ ((edgeNeighborFinset G e).card : ℚ) := by
      dsimp only [d1]
      exact_mod_cast hce_ge
    rw [hcast_del] at hle_half
    linarith
  have h4 : (n + 4 - d1) / 2 ≤ (n + 2) / 2 := by linarith
  exact ⟨h1, h2, h3, h4⟩

end EdgeNeighborhoodBounds

section MaximumAvgSizeOne

/-- The $n$-vertex graph $G_n = K_2 \cup (n - 2) K_1$ consisting of one isolated edge and
$n - 2$ isolated vertices. -/
def singleEdgeGraph (n : ℕ) : SimpleGraph (Fin 2 ⊕ Fin (n - 2)) :=
  (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 2)))

/-- For $n \ge 2$, the vertex type of `singleEdgeGraph n` has cardinality $n$. -/
theorem card_singleEdgeGraph {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Fin 2 ⊕ Fin (n - 2)) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- For $n \ge 2$, $av_1(G_n) = n / 2 + 1$. -/
theorem avgSize_one_singleEdgeGraph {n : ℕ} (hn : 2 ≤ n) :
    avgSize (singleEdgeGraph n) 1 = (n : ℚ) / 2 + 1 := by
  have hsig : sigma (singleEdgeGraph n) 1 = sigma (⊥ : SimpleGraph (Fin (n - 2))) 0 := by
    rw [singleEdgeGraph, sigma_one_sum, sigma_one_top, sigma_one_bot]
    simp
  have hsum : sizeSum (singleEdgeGraph n) 1 =
      2 * sigma (⊥ : SimpleGraph (Fin (n - 2))) 0 +
        sizeSum (⊥ : SimpleGraph (Fin (n - 2))) 0 := by
    rw [singleEdgeGraph, sizeSum_one_sum, sizeSum_one_top, sigma_one_top, sizeSum_one_bot,
      sigma_one_bot]
    simp
  have hsig_ne : (sigma (⊥ : SimpleGraph (Fin (n - 2))) 0 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sigma_zero_ne_zero _)
  have hav0 : (sizeSum (⊥ : SimpleGraph (Fin (n - 2))) 0 : ℚ) /
      (sigma (⊥ : SimpleGraph (Fin (n - 2))) 0 : ℚ) =
      ((n - 2 : ℕ) : ℚ) / 2 := by
    rw [← avgSize_def, avgSize_zero_bot, Fintype.card_fin]
  have hcast : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [avgSize_def, hsum, hsig]
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ hsig_ne, hav0, hcast]
  ring

/-- For $n \ge 2$, $av_1(G_n) = 2 + av_0(E_{n - 2})$. -/
theorem avgSize_one_singleEdgeGraph_eq_two_add {n : ℕ} (hn : 2 ≤ n) :
    avgSize (singleEdgeGraph n) 1 = 2 + avgSize (⊥ : SimpleGraph (Fin (n - 2))) 0 := by
  rw [avgSize_one_singleEdgeGraph hn, avgSize_zero_bot, Fintype.card_fin, Nat.cast_sub hn]
  norm_num
  ring

/-- Every finite simple graph $G$ on $n$ vertices satisfies $av_1(G) \le n / 2 + 1$. -/
theorem avgSize_one_le_half_add_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    avgSize G 1 ≤ (Fintype.card V : ℚ) / 2 + 1 := by
  by_cases hG : G = ⊥
  · rw [avgSize_one_eq_zero_of_eq_bot G hG]
    have hnonneg : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
    linarith
  · classical
    obtain ⟨_, _, _, h4⟩ := avgSize_one_delta_bounds G hG
    have h3 := (avgSize_one_delta_bounds G hG).2.2.1
    linarith

private lemma eq_singleEdgeGraph_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v)
    (hadj_iff : ∀ x y : V, G.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    Nonempty (G ≃g singleEdgeGraph (Fintype.card V)) := by
  classical
  let A : Finset V := {u, v}
  have hA_card : A.card = 2 := Finset.card_pair huv
  have hcompl_card : Fintype.card ↥((A : Set V)ᶜ) = Fintype.card V - 2 := by
    rw [card_compl_finset, hA_card]
  let eCompl : ↥((A : Set V)ᶜ) ≃ Fin (Fintype.card V - 2) :=
    Fintype.equivFinOfCardEq hcompl_card
  let toFun : V → Fin 2 ⊕ Fin (Fintype.card V - 2) := fun x ↦
    if hxu : x = u then Sum.inl 0
    else if hxv : x = v then Sum.inl 1
    else Sum.inr (eCompl ⟨x, by
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hxu, hxv⟩⟩)
  let invFun : Fin 2 ⊕ Fin (Fintype.card V - 2) → V := fun
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr k => (eCompl.symm k).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hxu : x = u
    · simp [toFun, invFun, hxu]
    · by_cases hxv : x = v
      · simp [toFun, invFun, hxv, huv.symm]
      · simp [toFun, invFun, hxu, hxv]
  have hright : Function.RightInverse invFun toFun := by
    rintro (i | k)
    · fin_cases i
      · simp [toFun, invFun]
      · simp [toFun, invFun, huv.symm]
    · have hk : (eCompl.symm k).1 ∈ ((A : Set V)ᶜ) := (eCompl.symm k).2
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
      simp [toFun, invFun, hk.1, hk.2]
  have hrel : ∀ p q : Fin 2 ⊕ Fin (Fintype.card V - 2),
      (singleEdgeGraph (Fintype.card V)).Adj p q ↔ G.Adj (invFun p) (invFun q) := by
    rintro (i | k₁) (j | k₂)
    · fin_cases i <;> fin_cases j <;> simp [singleEdgeGraph, invFun, hadj_iff, huv, huv.symm]
    · have hk₂ : (eCompl.symm k₂).1 ∈ ((A : Set V)ᶜ) := (eCompl.symm k₂).2
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk₂
      fin_cases i <;> simp [singleEdgeGraph, invFun, hadj_iff, hk₂.1, hk₂.2]
    · have hk₁ : (eCompl.symm k₁).1 ∈ ((A : Set V)ᶜ) := (eCompl.symm k₁).2
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk₁
      fin_cases j <;> simp [singleEdgeGraph, invFun, hadj_iff, hk₁.1, hk₁.2]
    · have hk₁ : (eCompl.symm k₁).1 ∈ ((A : Set V)ᶜ) := (eCompl.symm k₁).2
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk₁
      simp [singleEdgeGraph, invFun, hadj_iff, hk₁.1, hk₁.2]
  refine ⟨{ toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }⟩
  intro a b
  simpa only [Equiv.coe_fn_mk, hleft a, hleft b] using hrel (toFun a) (toFun b)

/-- A finite simple graph $G$ on $n \ge 2$ vertices attains $av_1(G) = n / 2 + 1$ if and only if
$G$ is isomorphic to $G_n = K_2 \cup (n - 2) K_1$. -/
theorem avgSize_one_eq_half_add_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) :
    avgSize G 1 = (Fintype.card V : ℚ) / 2 + 1 ↔
      Nonempty (G ≃g singleEdgeGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · classical
    have hG : G ≠ ⊥ := by
      rintro rfl
      rw [avgSize_one_eq_zero_of_eq_bot (⊥ : SimpleGraph V) rfl] at heq
      have hn_q : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    have hbound_edge : ∀ e ∈ G.edgeFinset,
        avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 ≤
          ((Fintype.card V - 2 : ℕ) : ℚ) / 2 := by
      intro e he
      have hcard_e := two_le_card_edgeNeighborFinset G he
      have hcard_le : (edgeNeighborFinset G e).card ≤ Fintype.card V := Finset.card_le_univ _
      have hdel := card_compl_finset (edgeNeighborFinset G e)
      have hle_half := avgSize_zero_le_half (deleteVerts G (edgeNeighborFinset G e))
      have hsub_le : ((Fintype.card V - (edgeNeighborFinset G e).card : ℕ) : ℚ) ≤
          ((Fintype.card V - 2 : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_le_sub_left hcard_e (Fintype.card V)
      rw [hdel] at hle_half
      linarith
    have htwo_add : 2 + ((Fintype.card V - 2 : ℕ) : ℚ) / 2 = (Fintype.card V : ℚ) / 2 + 1 := by
      rw [Nat.cast_sub hn]
      norm_num
      ring
    have heq_edge : ∀ e ∈ G.edgeFinset,
        avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 =
          ((Fintype.card V - 2 : ℕ) : ℚ) / 2 := by
      intro e he
      by_contra hne_e
      have hlt_e : avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 <
          ((Fintype.card V - 2 : ℕ) : ℚ) / 2 :=
        lt_of_le_of_ne (hbound_edge e he) hne_e
      have hlt := avgSize_one_lt_two_add_of_forall_le_exists_lt G hG hbound_edge ⟨e, he, hlt_e⟩
      linarith
    obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have he0_mem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    have he0_eq := heq_edge s(u, v) he0_mem
    have hcard_e0_ge := two_le_card_edgeNeighborFinset G he0_mem
    have hcard_e0_le : (edgeNeighborFinset G s(u, v)).card ≤ Fintype.card V := Finset.card_le_univ _
    have hdel0 := card_compl_finset (edgeNeighborFinset G s(u, v))
    have hle_half0 := avgSize_zero_le_half (deleteVerts G (edgeNeighborFinset G s(u, v)))
    have hcard_e0 : (edgeNeighborFinset G s(u, v)).card = 2 := by
      have hsub_eq : ((Fintype.card V - (edgeNeighborFinset G s(u, v)).card : ℕ) : ℚ) =
          ((Fintype.card V - 2 : ℕ) : ℚ) := by
        rw [hdel0] at hle_half0
        have hsub_le : ((Fintype.card V - (edgeNeighborFinset G s(u, v)).card : ℕ) : ℚ) ≤
            ((Fintype.card V - 2 : ℕ) : ℚ) := by
          exact_mod_cast Nat.sub_le_sub_left hcard_e0_ge (Fintype.card V)
        linarith
      have hsub_nat :
          Fintype.card V - (edgeNeighborFinset G s(u, v)).card = Fintype.card V - 2 := by
        exact_mod_cast hsub_eq
      omega
    have hdel0_bot : deleteVerts G (edgeNeighborFinset G s(u, v)) = ⊥ := by
      rw [← avgSize_zero_eq_half_iff, hdel0, hcard_e0]
      exact he0_eq
    have hN_eq : edgeNeighborFinset G s(u, v) = {u, v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_e0, Finset.card_pair huv_ne])).symm
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact Or.inl huv.symm
      · exact Or.inr huv
    refine eq_singleEdgeGraph_iso G u v huv_ne fun x y ↦ ?_
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hx_mem : x ∈ ({u, v} : Finset V) := by
        by_contra hx_not
        have hy_mem : y ∈ ({u, v} : Finset V) := by
          by_contra hy_not
          have hx_c : x ∈ ((edgeNeighborFinset G s(u, v) : Set V)ᶜ) := by
            rw [hN_eq]
            simpa using hx_not
          have hy_c : y ∈ ((edgeNeighborFinset G s(u, v) : Set V)ᶜ) := by
            rw [hN_eq]
            simpa using hy_not
          have hadj_del : (deleteVerts G (edgeNeighborFinset G s(u, v))).Adj ⟨x, hx_c⟩ ⟨y, hy_c⟩ :=
            hxy
          rw [hdel0_bot] at hadj_del
          exact hadj_del
        have hx_in : x ∈ edgeNeighborFinset G s(u, v) := by
          rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
            SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with rfl | rfl
          · exact Or.inr hxy.symm
          · exact Or.inl hxy.symm
        rw [hN_eq] at hx_in
        exact hx_not hx_in
      have hy_mem : y ∈ ({u, v} : Finset V) := by
        have hy_in : y ∈ edgeNeighborFinset G s(u, v) := by
          rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
            SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
          rcases hx_mem with rfl | rfl
          · exact Or.inr hxy
          · exact Or.inl hxy
        rwa [hN_eq] at hy_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
      rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
      · exact (hxy_ne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy_ne rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact huv
      · exact huv.symm
  · rintro ⟨iso⟩
    rw [avgSize_iso iso 1, avgSize_one_singleEdgeGraph hn]

/-- For every finite simple graph $G$ on $n \ge 6$ vertices, $av_1(G) \le n / 2 + 1$, with
equality if and only if $G$ is isomorphic to $G_n = K_2 \cup (n - 2) K_1$. -/
theorem avgSize_one_max_of_six_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 6 ≤ Fintype.card V) :
    avgSize G 1 ≤ (Fintype.card V : ℚ) / 2 + 1 ∧
      (avgSize G 1 = (Fintype.card V : ℚ) / 2 + 1 ↔
        Nonempty (G ≃g singleEdgeGraph (Fintype.card V))) :=
  ⟨avgSize_one_le_half_add_one G, avgSize_one_eq_half_add_one_iff G (by omega)⟩

end MaximumAvgSizeOne

end Papers.arxiv_2510_23670
