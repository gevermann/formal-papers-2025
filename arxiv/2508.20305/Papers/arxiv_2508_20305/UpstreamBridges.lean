module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Fischer, Yonggang Jiang, Sagnik
   Mukhopadhyay, Sorrachai Yingchareonthawornchai, "Directed and Undirected Vertex Connectivity
   Problems are Equivalent for Dense Graphs", arXiv:2508.20305,
   https://arxiv.org/abs/2508.20305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2508_20305.Reduction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upstream Bridges, Introduction Reductions, Complexity Transfers, and Concrete Witnesses

This module connects the Section 3 reduction of `arXiv:2508.20305` directly to upstream
`TauCeti` and `CslibFrontier` graph-connectivity definitions, states the formal counterparts of
the Section 1 reduction theorems (`thm:intro_1`, `thm:intro_2`, `thm:intro_3`) and black-box
asymptotic complexity transfers (Corollaries 1.2, 1.3, and `cor:intro_dirVC`), and provides
concrete non-degenerate intended-domain witnesses.

## Main definitions

* `Papers.arxiv_2508_20305.HasSubpolyExponent`: asymptotic upper bound `f(n) ≤ n^{c + o(1)}`.
* `Papers.arxiv_2508_20305.solveDirectedGlobalOfUndirected`: black-box functional reduction
  from directed global minimum vertex cut to any undirected global minimum vertex cut solver.
* `Papers.arxiv_2508_20305.witnessDigraph`, `Papers.arxiv_2508_20305.witnessWeight`:
  asymmetric, strongly connected, non-uniformly weighted 4-vertex directed graph witness.

## Main results

* `Papers.arxiv_2508_20305.undirectedMinVertexCut_unit_eq_vertexConnectivity` and
  `Papers.arxiv_2508_20305.vertexConnectivity_reductionGraph`: exact bridge to `TauCeti`'s
  `SimpleGraph.vertexConnectivity`.
* `Papers.arxiv_2508_20305.directedPairMinVertexCut_eq_iInf_isVertexCut` and
  `Papers.arxiv_2508_20305.iInf_isVertexCut_eq_reductionGraph`: exact bridge to
  `CslibFrontier`'s `Digraph.IsVertexCut`.
* `Papers.arxiv_2508_20305.unweighted_global_reduction` (`thm:intro_1`),
  `Papers.arxiv_2508_20305.allPairs_reduction` (`thm:intro_3`),
  `Papers.arxiv_2508_20305.weighted_global_reduction` (`thm:intro_2`).
* `Papers.arxiv_2508_20305.asymptotic_near_quadratic_of_near_linear`,
  `Papers.arxiv_2508_20305.asymptotic_parallel_work_depth_transfer`,
  `Papers.arxiv_2508_20305.asymptotic_weighted_subcubic_transfer`: asymptotic complexity
  transfer theorems underlying the Section 1 algorithmic corollaries (L287, L291, and
  `cor:intro_dirVC` L317).
* `Papers.arxiv_2508_20305.witness_global_and_pair_cuts`: joint non-vacuity and exact numerical
  verification on `witnessDigraph`.
-/

public section

namespace Papers.arxiv_2508_20305

universe u

/-! ### Bridge to `TauCeti`'s `SimpleGraph.vertexConnectivity` -/

/-- A walk in `H.induce (c.sep : Set W)ᶜ` starting in `c.left` stays entirely within `c.left`. -/
private theorem mem_left_of_walk_induce_compl {W : Type u} {H : SimpleGraph W}
    (c : UndirectedVertexCut H) {a b : ↥((c.sep : Set W)ᶜ)}
    (p : (H.induce (c.sep : Set W)ᶜ).Walk a b) (ha : a.1 ∈ c.left) : b.1 ∈ c.left := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    apply ih
    rcases c.cover y.1 with hyL | hyS | hyR
    · exact hyL
    · exact (y.2 hyS).elim
    · exact (c.no_edge x.1 ha y.1 hyR hxy).elim

/-- For every non-complete finite simple graph `H`, the unit-weighted minimum vertex cut
`undirectedMinVertexCut H (fun _ ↦ 1)` coincides with `TauCeti`'s `H.vertexConnectivity`. -/
theorem undirectedMinVertexCut_unit_eq_vertexConnectivity {W : Type u} [Finite W]
    (H : SimpleGraph W) (hH : H ≠ ⊤) :
    undirectedMinVertexCut H (fun _ ↦ 1) = H.vertexConnectivity := by
  classical
  have := Fintype.ofFinite W
  have hne_pair : ∃ u v : W, u ≠ v ∧ ¬H.Adj u v := by
    by_contra h
    push Not at h
    apply hH
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun hadj ↦ hadj.ne, fun huv ↦ h u v huv⟩
  obtain ⟨u₀, v₀, hu₀v₀, hnadj₀⟩ := hne_pair
  have : Nonempty W := ⟨u₀⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 H.vertexConnectivity_ne_top
  rw [← hk]
  have hconn_k : H.IsVertexConnected k :=
    (H.isVertexConnected_iff_le_vertexConnectivity k).2 hk.le
  refine le_antisymm ?_ ?_
  · have hnot_succ : ¬H.IsVertexConnected (k + 1) := by
      intro hsucc
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [hk]
        exact (H.isVertexConnected_iff_le_vertexConnectivity (k + 1)).1 hsucc
      exact absurd (Nat.cast_le.1 hle) (by omega)
    rw [SimpleGraph.isVertexConnected_iff] at hnot_succ
    push Not at hnot_succ
    by_cases hcard : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card W
    · obtain ⟨S, hScard, hnot_pre⟩ := hnot_succ hcard
      have hScard_le : S.toFinset.card ≤ k := by
        have hfin : S.encard = (S.toFinset.card : ℕ∞) := by
          rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
        rw [hfin] at hScard
        exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 hScard)
      rw [SimpleGraph.Preconnected] at hnot_pre
      push Not at hnot_pre
      obtain ⟨a, b, hab⟩ := hnot_pre
      let L : Finset W :=
        Finset.univ.filter fun x ↦ ∃ hx : x ∈ Sᶜ, (H.induce Sᶜ).Reachable a ⟨x, hx⟩
      let R : Finset W := (Finset.univ \ S.toFinset) \ L
      have haL : a.1 ∈ L := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a.2, SimpleGraph.Reachable.refl a⟩
      have hbR : b.1 ∈ R := by
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_toFinset, L,
          Finset.mem_filter]
        refine ⟨b.2, ?_⟩
        rintro ⟨hb', hreach⟩
        exact hab hreach
      let cut : UndirectedVertexCut H :=
        { left := L
          sep := S.toFinset
          right := R
          left_nonempty := ⟨a.1, haL⟩
          right_nonempty := ⟨b.1, hbR⟩
          disjoint_left_sep := by
            rw [Finset.disjoint_left]
            intro x hxL hxS
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hxL
            exact hxL.1 (Set.mem_toFinset.1 hxS)
          disjoint_left_right := by
            rw [Finset.disjoint_left]
            intro x hxL hxR
            simp only [R, Finset.mem_sdiff] at hxR
            exact hxR.2 hxL
          disjoint_sep_right := by
            rw [Finset.disjoint_left]
            intro x hxS hxR
            simp only [R, Finset.mem_sdiff] at hxR
            exact hxR.1.2 hxS
          cover := fun x ↦ by
            by_cases hxS : x ∈ S.toFinset
            · exact Or.inr (Or.inl hxS)
            · by_cases hxL : x ∈ L
              · exact Or.inl hxL
              · exact Or.inr (Or.inr (by simp [R, hxS, hxL]))
          no_edge := fun x hxL y hyR hadj ↦ by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hxL
            simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_toFinset] at hyR
            rcases hxL with ⟨hxS, hreach⟩
            have hyS : y ∈ Sᶜ := hyR.1
            have hstep : (H.induce Sᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
            have hyL : y ∈ L := by
              simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hyS, hreach.trans hstep.reachable⟩
            exact hyR.2 hyL }
      calc
        undirectedMinVertexCut H (fun _ ↦ 1) ≤ (cut.weight (fun _ ↦ 1) : ℕ∞) :=
          undirectedMinVertexCut_le cut
        _ = (S.toFinset.card : ℕ∞) := by
          rw [UndirectedVertexCut.weight_one, UndirectedVertexCut.size_eq]
        _ ≤ (k : ℕ∞) := Nat.cast_le.2 hScard_le
    · have hcard_nat : Fintype.card W ≤ k + 1 := by
        rw [ENat.card_eq_coe_fintype_card] at hcard
        have hlt : (Fintype.card W : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) + 1 := lt_of_not_ge hcard
        have hlt' : Fintype.card W < k + 2 := by
          exact_mod_cast hlt
        omega
      let cut := UndirectedVertexCut.ofNonEdge (H := H) hu₀v₀ hnadj₀
      have hcut_card : cut.sep.card ≤ k := by
        have hpair_card : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair hu₀v₀
        have hsep : cut.sep.card = Fintype.card W - 2 := by
          rw [UndirectedVertexCut.ofNonEdge_sep, Finset.card_sdiff]
          simp [hpair_card]
        omega
      calc
        undirectedMinVertexCut H (fun _ ↦ 1) ≤ (cut.weight (fun _ ↦ 1) : ℕ∞) :=
          undirectedMinVertexCut_le cut
        _ = (cut.sep.card : ℕ∞) := by
          rw [UndirectedVertexCut.weight_one, UndirectedVertexCut.size_eq]
        _ ≤ (k : ℕ∞) := Nat.cast_le.2 hcut_card
  · refine le_undirectedMinVertexCut fun c ↦ ?_
    rw [UndirectedVertexCut.weight_one, UndirectedVertexCut.size_eq]
    by_contra hlt
    have hlt' : (c.sep.card : ℕ∞) < (k : ℕ∞) := lt_of_not_ge hlt
    have henc : (c.sep : Set W).encard < (k : ℕ∞) := by
      simpa [Set.encard_coe_eq_coe_finsetCard] using hlt'
    have hpre := (SimpleGraph.isVertexConnected_iff.1 hconn_k).2 henc
    obtain ⟨u, hu⟩ := c.left_nonempty
    obtain ⟨v, hv⟩ := c.right_nonempty
    have huS : u ∈ (c.sep : Set W)ᶜ := Finset.disjoint_left.1 c.disjoint_left_sep hu
    have hvS : v ∈ (c.sep : Set W)ᶜ := Finset.disjoint_right.1 c.disjoint_sep_right hv
    obtain ⟨p⟩ := hpre ⟨u, huS⟩ ⟨v, hvS⟩
    have hvL : v ∈ c.left := mem_left_of_walk_induce_compl c p hu
    exact Finset.disjoint_left.1 c.disjoint_left_right hvL hv

/-- If a directed graph `G` is non-complete (admits `s ≠ t` with `¬G.Adj s t`), then the
undirected reduction graph `reductionGraph G` is also non-complete. -/
theorem reductionGraph_ne_top {V : Type u} {G : Digraph V}
    (hG : ∃ s t : V, s ≠ t ∧ ¬G.Adj s t) : reductionGraph G ≠ ⊤ := by
  obtain ⟨s, t, hst, hnadj⟩ := hG
  intro htop
  have hadj : (reductionGraph G).Adj (Sum.inl s) (Sum.inr t) := by
    simp [htop]
  rcases (reductionGraph_adj_inl_inr G s t).1 hadj with rfl | h
  · exact hst rfl
  · exact hnadj h

/-- **Unweighted `TauCeti` vertex connectivity identity:** for every finite non-complete directed
graph `G` on `n` vertices, `(reductionGraph G).vertexConnectivity = κ_G + n`. -/
theorem vertexConnectivity_reductionGraph {V : Type u} [Fintype V] (G : Digraph V)
    (hG : ∃ s t : V, s ≠ t ∧ ¬G.Adj s t) :
    (reductionGraph G).vertexConnectivity =
      directedMinVertexCut G (fun _ ↦ 1) + (Fintype.card V : ℕ∞) := by
  rw [← undirectedMinVertexCut_unit_eq_vertexConnectivity (reductionGraph G)
      (reductionGraph_ne_top hG),
    ← reductionWeight_one (V := V), undirectedMinVertexCut_reductionGraph, totalWeight_one]

/-! ### Bridge to `CslibFrontier`'s `Digraph.IsVertexCut` -/

/-- Any vertex appearing on a simple directed `s`-`u` path `p` is reached by a simple directed
`s`-`v` prefix path whose vertices lie in `p`. -/
private theorem exists_isDipath_prefix {V : Type u} {G : Digraph V} :
    ∀ {s u v : V} {p : List V}, G.IsDipath s u p → v ∈ p →
      ∃ q : List V, G.IsDipath s v q ∧ ∀ x ∈ q, x ∈ p
  | s, u, v, [], hp, hv => by simp at hv
  | s, u, v, a :: rest, hp, hv => by
    rcases hp with ⟨hnodup, hhead, hlast, hchain⟩
    obtain rfl : a = s := Option.some.inj hhead
    rcases List.mem_cons.1 hv with rfl | hv_rest
    · refine ⟨[v], ⟨by simp, rfl, rfl, by simp⟩, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      exact List.mem_cons_self
    · cases rest with
      | nil => simp at hv_rest
      | cons b rest' =>
        have hadj : G.Adj a b := (List.isChain_cons_cons.1 hchain).1
        have hchain' : (b :: rest').IsChain G.Adj := (List.isChain_cons_cons.1 hchain).2
        have hnodup' : (b :: rest').Nodup := (List.nodup_cons.1 hnodup).2
        have ha_not : a ∉ b :: rest' := (List.nodup_cons.1 hnodup).1
        have hlast' : (b :: rest').getLast? = some u := by
          simpa using hlast
        obtain ⟨q', hq', hq'sub⟩ :=
          exists_isDipath_prefix ⟨hnodup', rfl, hlast', hchain'⟩ hv_rest
        rcases hq' with ⟨hq'nodup, hq'head, hq'last, hq'chain⟩
        cases q' with
        | nil => simp at hq'head
        | cons c q'' =>
          have hcb : c = b := Option.some.inj hq'head
          subst hcb
          refine ⟨a :: c :: q'', ⟨?_, rfl, ?_, ?_⟩, fun x hx ↦ ?_⟩
          · exact List.nodup_cons.2 ⟨fun ha_in ↦ ha_not (hq'sub a ha_in), hq'nodup⟩
          · simpa using hq'last
          · exact List.isChain_cons_cons.2 ⟨hadj, hq'chain⟩
          · rcases List.mem_cons.1 hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hq'sub x hx')

/-- Appending an arc `(u, v)` with `v ∉ p` extends a simple directed `s`-`u` path `p` to a simple
directed `s`-`v` path `p ++ [v]`. -/
private theorem isDipath_append_singleton {V : Type u} {G : Digraph V} {s u v : V}
    {p : List V} (hp : G.IsDipath s u p) (hv : v ∉ p) (huv : G.Adj u v) :
    G.IsDipath s v (p ++ [v]) := by
  rcases hp with ⟨hnodup, hhead, hlast, hchain⟩
  have hp_ne : p ≠ [] := by
    intro h
    subst h
    simp at hhead
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact hv hx
  · rw [List.head?_append_of_ne_nil _ hp_ne]
    exact hhead
  · simp
  · rw [List.isChain_append]
    refine ⟨hchain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩
    rw [hlast] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact huv

/-- For any vertices `s, t` in a finite directed graph `G`, `directedPairMinVertexCut G w s t`
coincides with the minimum weight of a `CslibFrontier` directed `(s, t)`-vertex cut
`Digraph.IsVertexCut G s t S` (both sides equal `⊤` when `s = t` or `G.Adj s t`). -/
theorem directedPairMinVertexCut_eq_iInf_isVertexCut {V : Type u} [Finite V] (G : Digraph V)
    (w : V → ℕ) (s t : V) :
    directedPairMinVertexCut G w s t =
      ⨅ (S : Finset V) (_ : G.IsVertexCut s t S), (vertexWeight w S : ℕ∞) := by
  classical
  have := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun S hS ↦ ?_
    let L : Finset V :=
      Finset.univ.filter fun v ↦ v ∉ S ∧ ∃ p : List V, G.IsDipath s v p ∧ ∀ x ∈ p, x ∉ S
    let R : Finset V := (Finset.univ \ S) \ L
    have hsL : s ∈ L := by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hS.1, [s], ⟨by simp, rfl, rfl, by simp⟩, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      exact hS.1
    have htR : t ∈ R := by
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, L, Finset.mem_filter]
      refine ⟨hS.2.1, ?_⟩
      rintro ⟨-, p, hp, hpS⟩
      obtain ⟨x, hxp, hxS⟩ := hS.2.2 p hp
      exact hpS x hxp hxS
    let cut : DirectedVertexCut G :=
      { left := L
        sep := S
        right := R
        left_nonempty := ⟨s, hsL⟩
        right_nonempty := ⟨t, htR⟩
        disjoint_left_sep := by
          rw [Finset.disjoint_left]
          intro x hxL hxS
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hxL
          exact hxL.1 hxS
        disjoint_left_right := by
          rw [Finset.disjoint_left]
          intro x hxL hxR
          simp only [R, Finset.mem_sdiff] at hxR
          exact hxR.2 hxL
        disjoint_sep_right := by
          rw [Finset.disjoint_left]
          intro x hxS hxR
          simp only [R, Finset.mem_sdiff] at hxR
          exact hxR.1.2 hxS
        cover := fun x ↦ by
          by_cases hxS : x ∈ S
          · exact Or.inr (Or.inl hxS)
          · by_cases hxL : x ∈ L
            · exact Or.inl hxL
            · exact Or.inr (Or.inr (by simp [R, hxS, hxL]))
        no_edge := fun u huL v hvR huv ↦ by
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at huL
          simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and] at hvR
          rcases huL with ⟨_, p, hp, hpS⟩
          have hvL : v ∈ L := by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hvR.1, ?_⟩
            by_cases hvp : v ∈ p
            · obtain ⟨q, hq, hqsub⟩ := exists_isDipath_prefix hp hvp
              exact ⟨q, hq, fun x hx ↦ hpS x (hqsub x hx)⟩
            · refine ⟨p ++ [v], isDipath_append_singleton hp hvp huv, fun x hx ↦ ?_⟩
              rcases List.mem_append.1 hx with hxp | hxv
              · exact hpS x hxp
              · simp only [List.mem_singleton] at hxv
                subst hxv
                exact hvR.1
          exact hvR.2 hvL }
    have hcut_w : cut.weight w = vertexWeight w S := by
      rw [DirectedVertexCut.weight_eq]
    rw [← hcut_w]
    exact directedPairMinVertexCut_le cut ((DirectedVertexCut.isPairCut_iff cut s t).2 ⟨hsL, htR⟩)
  · refine le_directedPairMinVertexCut fun c hc ↦ ?_
    rw [DirectedVertexCut.isPairCut_iff] at hc
    have hvc : G.IsVertexCut s t c.sep := by
      refine Digraph.isVertexCut_of_forall_adj hc.1 ?_ ?_ ?_ ?_
      · exact Finset.disjoint_right.1 c.disjoint_left_right hc.2
      · exact Finset.disjoint_left.1 c.disjoint_left_sep hc.1
      · exact Finset.disjoint_right.1 c.disjoint_sep_right hc.2
      · intro u hu v huv hvL
        rcases c.cover v with hL | hS | hR
        · exact (hvL hL).elim
        · exact hS
        · exact (c.no_edge u hu v hR huv).elim
    rw [DirectedVertexCut.weight_eq]
    exact iInf₂_le c.sep hvc

/-- Reduction identity expressed directly in terms of `CslibFrontier`'s `Digraph.IsVertexCut`. -/
theorem iInf_isVertexCut_eq_reductionGraph {V : Type u} [Fintype V] (G : Digraph V) (w : V → ℕ)
    (s t : V) :
    (⨅ (S : Finset V) (_ : G.IsVertexCut s t S), (vertexWeight w S : ℕ∞)) =
      undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w) (Sum.inl s) (Sum.inr t) -
        (totalWeight w : ℕ∞) := by
  rw [← directedPairMinVertexCut_eq_iInf_isVertexCut G w s t,
    directedPairMinVertexCut_eq_reductionGraph]

/-! ### Section 1 Informal Theorems (`thm:intro_1`, `thm:intro_3`, `thm:intro_2`) -/

/-- **Theorem 1.1 (`thm:intro_1`):** Unweighted global directed vertex connectivity on an
`n`-vertex non-complete directed graph reduces to undirected vertex connectivity on the
`2n`-vertex, `≤ 2n^2`-edge graph `G' = reductionGraph G`, with
`κ(G') = κ_G + n` and cut extraction `|S| = |S'| - n`. -/
theorem unweighted_global_reduction {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : ∃ s t : V, s ≠ t ∧ ¬G.Adj s t) :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
      (reductionGraph G).edgeFinset.card ≤ 2 * (Fintype.card V) ^ 2 ∧
      (reductionGraph G).vertexConnectivity =
        directedMinVertexCut G (fun _ ↦ 1) + (Fintype.card V : ℕ∞) ∧
      ∀ c : UndirectedVertexCut (reductionGraph G),
        (extractDirectedCut c).size = c.size - Fintype.card V := by
  refine ⟨card_reductionVertices, card_edgeFinset_reductionGraph_le G,
    vertexConnectivity_reductionGraph G hG, fun c ↦ ?_⟩
  simpa [DirectedVertexCut.weight_one, UndirectedVertexCut.weight_one, reductionWeight_one,
    totalWeight_one] using weight_extractDirectedCut_eq_sub (fun _ : V ↦ 1) c

/-- **Theorem 1.4 (`thm:intro_3`):** All-pairs minimum vertex cuts on an `n`-vertex directed graph
reduce to all-pairs minimum vertex cuts on the `2n`-vertex, `≤ 2n^2`-edge graph
`G' = reductionGraph G`. -/
theorem allPairs_reduction {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (w : V → ℕ) :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
      (reductionGraph G).edgeFinset.card ≤ 2 * (Fintype.card V) ^ 2 ∧
      (∀ s t : V, directedPairMinVertexCut G w s t =
        undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w)
          (Sum.inl s) (Sum.inr t) - (totalWeight w : ℕ∞)) ∧
      (∀ s t : V, ∀ c : UndirectedVertexCut (reductionGraph G),
        c.IsPairCut (Sum.inl s) (Sum.inr t) →
        (c.weight (reductionWeight w) : ℕ∞) =
          undirectedPairMinVertexCut (reductionGraph G) (reductionWeight w)
            (Sum.inl s) (Sum.inr t) →
        (extractDirectedCut c).IsPairCut s t ∧
          ((extractDirectedCut c).weight w : ℕ∞) = directedPairMinVertexCut G w s t) :=
  ⟨card_reductionVertices, card_edgeFinset_reductionGraph_le G,
    fun s t ↦ directedPairMinVertexCut_eq_reductionGraph G w s t,
    fun _ _ _ hc hmin ↦ extractDirectedCut_isMin_pair w hc hmin⟩

/-- **Theorem 1.5 (`thm:intro_2`):** Weighted directed minimum vertex cut on an `n`-vertex directed
graph reduces to weighted undirected minimum vertex cut on the `2n`-vertex, `≤ 2n^2`-edge graph
`G' = reductionGraph G`. -/
theorem weighted_global_reduction {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (w : V → ℕ) :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
      (reductionGraph G).edgeFinset.card ≤ 2 * (Fintype.card V) ^ 2 ∧
      undirectedMinVertexCut (reductionGraph G) (reductionWeight w) =
        directedMinVertexCut G w + (totalWeight w : ℕ∞) ∧
      ∀ c : UndirectedVertexCut (reductionGraph G),
        (c.weight (reductionWeight w) : ℕ∞) =
          undirectedMinVertexCut (reductionGraph G) (reductionWeight w) →
        ((extractDirectedCut c).weight w : ℕ∞) = directedMinVertexCut G w :=
  ⟨card_reductionVertices, card_edgeFinset_reductionGraph_le G,
    undirectedMinVertexCut_reductionGraph G w,
    fun _ hmin ↦ extractDirectedCut_isMin_global w hmin⟩

/-! ### Black-Box Functional Solver Reduction and Asymptotic Complexity Transfers -/

/-- Given any black-box undirected global minimum vertex cut solver for non-complete simple graphs
on `V ⊕ V`, extract a directed global minimum vertex cut for any non-complete directed graph `G`. -/
def solveDirectedGlobalOfUndirected {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    (hG : ∃ s t : V, s ≠ t ∧ ¬G.Adj s t) (w : V → ℕ)
    (solve : (H : SimpleGraph (V ⊕ V)) → H ≠ ⊤ → (V ⊕ V → ℕ) → UndirectedVertexCut H) :
    DirectedVertexCut G :=
  extractDirectedCut (solve (reductionGraph G) (reductionGraph_ne_top hG) (reductionWeight w))

/-- Soundness of the black-box functional reduction `solveDirectedGlobalOfUndirected`: if `solve`
returns an exact minimum-weight undirected vertex cut on every non-complete simple graph on `V ⊕ V`,
then `solveDirectedGlobalOfUndirected` returns an exact minimum-weight directed vertex cut of
`G`. -/
theorem solveDirectedGlobalOfUndirected_isMin {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : ∃ s t : V, s ≠ t ∧ ¬G.Adj s t) (w : V → ℕ)
    (solve : (H : SimpleGraph (V ⊕ V)) → H ≠ ⊤ → (V ⊕ V → ℕ) → UndirectedVertexCut H)
    (hsolve : ∀ (H : SimpleGraph (V ⊕ V)) (hH : H ≠ ⊤) (w' : V ⊕ V → ℕ),
      ((solve H hH w').weight w' : ℕ∞) = undirectedMinVertexCut H w') :
    ((solveDirectedGlobalOfUndirected G hG w solve).weight w : ℕ∞) = directedMinVertexCut G w :=
  extractDirectedCut_isMin_global w (hsolve (reductionGraph G) (reductionGraph_ne_top hG) _)

/-- Non-vacuity of exact undirected solvers: every finite vertex type `W` admits an exact
black-box global minimum vertex cut solver on all non-complete simple graphs over `W`. -/
theorem exists_exact_undirected_solver {W : Type u} [Finite W] :
    ∃ solve : (H : SimpleGraph W) → H ≠ ⊤ → (W → ℕ) → UndirectedVertexCut H,
      ∀ (H : SimpleGraph W) (hH : H ≠ ⊤) (w : W → ℕ),
        ((solve H hH w).weight w : ℕ∞) = undirectedMinVertexCut H w := by
  have h : ∀ (H : SimpleGraph W) (hH : H ≠ ⊤) (w : W → ℕ),
      ∃ c : UndirectedVertexCut H, (c.weight w : ℕ∞) = undirectedMinVertexCut H w :=
    fun H hH w ↦ exists_undirectedVertexCut_weight_eq w (nonempty_undirectedVertexCut_iff.2 hH)
  exact ⟨fun H hH w ↦ Classical.choose (h H hH w), fun H hH w ↦ Classical.choose_spec (h H hH w)⟩

/-- Asymptotic upper bound `f(n) ≤ n^{c + o(1)}`: for every `δ > 0`, eventually
`f(n) ≤ n^{c + δ}` as `n → ∞`. -/
def HasSubpolyExponent (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, f n ≤ (n : ℝ) ^ (c + δ)

/-- For any `K, c : ℝ` and `ε > 0`, eventually `K * n^c ≤ n^{c + ε}` as `n → ∞`. -/
private theorem eventually_mul_rpow_le_rpow_add (K c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, K * (n : ℝ) ^ c ≤ (n : ℝ) ^ (c + ε) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (max K 0), Filter.eventually_ge_atTop 1] with n hn h1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 h1
  have hK : K ≤ (n : ℝ) ^ ε := (le_max_left K 0).trans hn
  calc
    K * (n : ℝ) ^ c ≤ (n : ℝ) ^ ε * (n : ℝ) ^ c :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hnpos.le c)
    _ = (n : ℝ) ^ (ε + c) := (Real.rpow_add hnpos ε c).symm
    _ = (n : ℝ) ^ (c + ε) := by rw [add_comm]

/-- **Section 1, Corollary 1.2 (complexity transfer, L287–289):** Combining the `O(n^2)` reduction
to `2n` vertices and `n^2 ≤ M(n) ≤ 2n^2` edges with any `m^{1 + o(1)}`-time undirected vertex
connectivity algorithm yields an `n^{2 + o(1)}`-time directed vertex connectivity bound. -/
theorem asymptotic_near_quadratic_of_near_linear {T : ℕ → ℕ → ℝ} {M : ℕ → ℕ} (C : ℝ)
    (hT : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in Filter.atTop, ∀ N : ℕ, T N m ≤ (m : ℝ) ^ ((1 : ℝ) + δ))
    (hM_lo : ∀ n : ℕ, n ^ 2 ≤ M n) (hM_hi : ∀ n : ℕ, M n ≤ 2 * n ^ 2) :
    HasSubpolyExponent 2 (fun n ↦ C * (n : ℝ) ^ 2 + T (2 * n) (M n)) := by
  intro δ hδ
  have hδ4 : 0 < δ / 4 := by linarith
  have hδ2 : 0 < δ / 2 := by linarith
  have hMtend : Filter.Tendsto M Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn ↦ ?_⟩
    calc
      b ≤ n := hn
      _ ≤ n * n := Nat.le_mul_self n
      _ = n ^ 2 := (sq n).symm
      _ ≤ M n := hM_lo n
  have hT_ev := hMtend.eventually (hT (δ / 4) hδ4)
  have hK_ev :=
    eventually_mul_rpow_le_rpow_add (max C 0 + (2 : ℝ) ^ ((1 : ℝ) + δ / 4)) (2 + δ / 2) hδ2
  filter_upwards [hT_ev, hK_ev, Filter.eventually_ge_atTop 1] with n hTn hKn h1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 h1
  have hMle : (M n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hM_hi n
  have hMnonneg : (0 : ℝ) ≤ (M n : ℝ) := Nat.cast_nonneg _
  have hT_bound : T (2 * n) (M n) ≤
      (2 : ℝ) ^ ((1 : ℝ) + δ / 4) * (n : ℝ) ^ ((2 : ℝ) + δ / 2) := by
    calc
      T (2 * n) (M n) ≤ (M n : ℝ) ^ ((1 : ℝ) + δ / 4) := hTn (2 * n)
      _ ≤ (2 * (n : ℝ) ^ 2) ^ ((1 : ℝ) + δ / 4) :=
        Real.rpow_le_rpow hMnonneg hMle (by linarith)
      _ = (2 : ℝ) ^ ((1 : ℝ) + δ / 4) * ((n : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) + δ / 4) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ = (2 : ℝ) ^ ((1 : ℝ) + δ / 4) * ((n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) + δ / 4) := by
        rw [Real.rpow_two]
      _ = (2 : ℝ) ^ ((1 : ℝ) + δ / 4) * (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + δ / 4)) := by
        rw [← Real.rpow_mul hnpos.le]
      _ = (2 : ℝ) ^ ((1 : ℝ) + δ / 4) * (n : ℝ) ^ ((2 : ℝ) + δ / 2) := by ring_nf
  have hC_bound : C * (n : ℝ) ^ 2 ≤ max C 0 * (n : ℝ) ^ ((2 : ℝ) + δ / 2) := by
    calc
      C * (n : ℝ) ^ 2 ≤ max C 0 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
      _ = max C 0 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ max C 0 * (n : ℝ) ^ ((2 : ℝ) + δ / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (le_max_right C 0)
  calc
    C * (n : ℝ) ^ 2 + T (2 * n) (M n)
      ≤ max C 0 * (n : ℝ) ^ ((2 : ℝ) + δ / 2) +
          (2 : ℝ) ^ ((1 : ℝ) + δ / 4) * (n : ℝ) ^ ((2 : ℝ) + δ / 2) :=
      add_le_add hC_bound hT_bound
    _ = (max C 0 + (2 : ℝ) ^ ((1 : ℝ) + δ / 4)) * (n : ℝ) ^ ((2 : ℝ) + δ / 2) := by ring
    _ ≤ (n : ℝ) ^ ((2 : ℝ) + δ / 2 + δ / 2) := hKn
    _ = (n : ℝ) ^ ((2 : ℝ) + δ) := by ring_nf

/-- **Section 1, Corollary 1.3 (parallel complexity transfer, L291–293):** Combining an
`O(n^2)`-work, `O(1)`-depth parallel reduction to `2n` vertices with any `N^{ω + o(1)}`-work,
`N^{o(1)}`-depth undirected algorithm (for `ω ≥ 2`) yields `n^{ω + o(1)}` work and `n^{o(1)}`
parallel depth. -/
theorem asymptotic_parallel_work_depth_transfer {ω : ℝ} (hω : 2 ≤ ω) {W D : ℕ → ℝ}
    (C₁ C₂ : ℝ) (hW : HasSubpolyExponent ω W) (hD : HasSubpolyExponent 0 D) :
    HasSubpolyExponent ω (fun n ↦ C₁ * (n : ℝ) ^ 2 + W (2 * n)) ∧
      HasSubpolyExponent 0 (fun n ↦ C₂ + D (2 * n)) := by
  have h2tend : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  constructor
  · intro δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    have hW_ev := h2tend.eventually (hW (δ / 2) hδ2)
    have hK_ev :=
      eventually_mul_rpow_le_rpow_add (max C₁ 0 + (2 : ℝ) ^ (ω + δ / 2)) (ω + δ / 2) hδ2
    filter_upwards [hW_ev, hK_ev, Filter.eventually_ge_atTop 1] with n hWn hKn h1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 h1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 h1
    have hW_bound : W (2 * n) ≤ (2 : ℝ) ^ (ω + δ / 2) * (n : ℝ) ^ (ω + δ / 2) := by
      calc
        W (2 * n) ≤ ((2 * n : ℕ) : ℝ) ^ (ω + δ / 2) := hWn
        _ = (2 * (n : ℝ)) ^ (ω + δ / 2) := by push_cast; rfl
        _ = (2 : ℝ) ^ (ω + δ / 2) * (n : ℝ) ^ (ω + δ / 2) :=
          Real.mul_rpow (by norm_num) hnpos.le
    have hC_bound : C₁ * (n : ℝ) ^ 2 ≤ max C₁ 0 * (n : ℝ) ^ (ω + δ / 2) := by
      calc
        C₁ * (n : ℝ) ^ 2 ≤ max C₁ 0 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg _)
        _ = max C₁ 0 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ ≤ max C₁ 0 * (n : ℝ) ^ (ω + δ / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (le_max_right C₁ 0)
    calc
      C₁ * (n : ℝ) ^ 2 + W (2 * n)
        ≤ max C₁ 0 * (n : ℝ) ^ (ω + δ / 2) + (2 : ℝ) ^ (ω + δ / 2) * (n : ℝ) ^ (ω + δ / 2) :=
        add_le_add hC_bound hW_bound
      _ = (max C₁ 0 + (2 : ℝ) ^ (ω + δ / 2)) * (n : ℝ) ^ (ω + δ / 2) := by ring
      _ ≤ (n : ℝ) ^ (ω + δ / 2 + δ / 2) := hKn
      _ = (n : ℝ) ^ (ω + δ) := by ring_nf
  · intro δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    have hD_ev := h2tend.eventually (hD (δ / 2) hδ2)
    have hK_ev :=
      eventually_mul_rpow_le_rpow_add (max C₂ 0 + (2 : ℝ) ^ (δ / 2)) (δ / 2) hδ2
    filter_upwards [hD_ev, hK_ev, Filter.eventually_ge_atTop 1] with n hDn hKn h1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 h1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 h1
    have hD_bound : D (2 * n) ≤ (2 : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
      calc
        D (2 * n) ≤ ((2 * n : ℕ) : ℝ) ^ ((0 : ℝ) + δ / 2) := hDn
        _ = (2 * (n : ℝ)) ^ (δ / 2) := by push_cast; simp
        _ = (2 : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
          Real.mul_rpow (by norm_num) hnpos.le
    have hC_bound : C₂ ≤ max C₂ 0 * (n : ℝ) ^ (δ / 2) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow hn1 hδ2.le
      calc
        C₂ ≤ max C₂ 0 := le_max_left C₂ 0
        _ = max C₂ 0 * 1 := (mul_one _).symm
        _ ≤ max C₂ 0 * (n : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left hge1 (le_max_right C₂ 0)
    calc
      C₂ + D (2 * n)
        ≤ max C₂ 0 * (n : ℝ) ^ (δ / 2) + (2 : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
        add_le_add hC_bound hD_bound
      _ = (max C₂ 0 + (2 : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (δ / 2) := by ring
      _ ≤ (n : ℝ) ^ (δ / 2 + δ / 2) := hKn
      _ = (n : ℝ) ^ ((0 : ℝ) + δ) := by ring_nf

/-- **Section 1, Corollary 1.6 (`cor:intro_dirVC`, complexity transfer, L317–319):** Combining the
`O(n^2)` reduction to `N = 2n` vertices and `M(n) ≤ 2n^2` edges with any
`O(min(M N^{0.99 + o(1)}, M^{1.5 + o(1)}))`-time weighted undirected vertex cut algorithm yields
an `n^{2.99 + o(1)}`-time directed weighted vertex cut bound. -/
theorem asymptotic_weighted_subcubic_transfer {T : ℕ → ℕ → ℝ} {M : ℕ → ℕ} {C_alg : ℝ}
    (hCalg : 0 ≤ C_alg) (C : ℝ)
    (hT : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in Filter.atTop, ∀ m : ℕ,
        T N m ≤ C_alg * min ((m : ℝ) * (N : ℝ) ^ ((99 / 100 : ℝ) + δ))
          ((m : ℝ) ^ ((3 / 2 : ℝ) + δ)))
    (hM_hi : ∀ n : ℕ, M n ≤ 2 * n ^ 2) :
    HasSubpolyExponent (299 / 100 : ℝ) (fun n ↦ C * (n : ℝ) ^ 2 + T (2 * n) (M n)) := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by linarith
  have h2tend : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hT_ev := h2tend.eventually (hT (δ / 2) hδ2)
  have hK_ev :=
    eventually_mul_rpow_le_rpow_add
      (max C 0 + C_alg * 2 * (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) ((299 / 100 : ℝ) + δ / 2) hδ2
  filter_upwards [hT_ev, hK_ev, Filter.eventually_ge_atTop 1] with n hTn hKn h1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 h1
  have hMle : (M n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hM_hi n
  have hT_bound : T (2 * n) (M n) ≤
      (C_alg * 2 * (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) *
        (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) := by
    have hmin : T (2 * n) (M n) ≤
        C_alg * ((M n : ℝ) * ((2 * n : ℕ) : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) :=
      (hTn (M n)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCalg)
    have hrpow2n : ((2 * n : ℕ) : ℝ) ^ ((99 / 100 : ℝ) + δ / 2) =
        (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2) * (n : ℝ) ^ ((99 / 100 : ℝ) + δ / 2) := by
      push_cast
      exact Real.mul_rpow (by norm_num) hnpos.le
    calc
      T (2 * n) (M n)
        ≤ C_alg * ((M n : ℝ) * ((2 * n : ℕ) : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) := hmin
      _ ≤ C_alg * ((2 * (n : ℝ) ^ 2) * ((2 * n : ℕ) : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCalg
        exact mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = C_alg * 2 * (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2) *
            ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) := by
        rw [hrpow2n, Real.rpow_two]
        ring
      _ = (C_alg * 2 * (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) *
            (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) := by
        rw [← Real.rpow_add hnpos]
        congr 2
        ring
  have hC_bound : C * (n : ℝ) ^ 2 ≤ max C 0 * (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) := by
    calc
      C * (n : ℝ) ^ 2 ≤ max C 0 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
      _ = max C 0 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ max C 0 * (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (le_max_right C 0)
  calc
    C * (n : ℝ) ^ 2 + T (2 * n) (M n)
      ≤ max C 0 * (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) +
          (C_alg * 2 * (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) *
            (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) :=
      add_le_add hC_bound hT_bound
    _ = (max C 0 + C_alg * 2 * (2 : ℝ) ^ ((99 / 100 : ℝ) + δ / 2)) *
          (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2) := by ring
    _ ≤ (n : ℝ) ^ ((299 / 100 : ℝ) + δ / 2 + δ / 2) := hKn
    _ = (n : ℝ) ^ ((299 / 100 : ℝ) + δ) := by ring_nf

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- A strongly connected, asymmetric, loopless, non-complete 4-vertex directed graph with arcs
`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`, and `3 → 0`. -/
@[expose] def witnessDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

instance instDecidableRelWitnessDigraph : DecidableRel witnessDigraph.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable
      ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))

/-- Non-uniform positive vertex weights `w = (2, 5, 3, 7)` (total weight `17`) on `Fin 4`. -/
@[expose] def witnessWeight : Fin 4 → ℕ := ![2, 5, 3, 7]

theorem witnessWeight_pos : ∀ v : Fin 4, 0 < witnessWeight v := by
  decide

theorem totalWeight_witnessWeight : totalWeight witnessWeight = 17 := by
  rw [totalWeight_eq_sum]
  decide

theorem witnessDigraph_irrefl : ∀ v : Fin 4, ¬witnessDigraph.Adj v v := by
  decide

theorem witnessDigraph_nonComplete : ∃ s t : Fin 4, s ≠ t ∧ ¬witnessDigraph.Adj s t :=
  ⟨0, 3, by decide, by decide⟩

/-- The global minimum directed vertex cut `({1, 3}, {0}, {2})` of `witnessDigraph` has weight `2`
and separates `1, 3` from `2`. -/
def witnessGlobalCut : DirectedVertexCut witnessDigraph where
  left := {1, 3}
  sep := {0}
  right := {2}
  left_nonempty := ⟨1, by decide⟩
  right_nonempty := ⟨2, by decide⟩
  disjoint_left_sep := by decide
  disjoint_left_right := by decide
  disjoint_sep_right := by decide
  cover x := by fin_cases x <;> decide
  no_edge x hx y hy := by
    fin_cases x <;> fin_cases y <;> simp [witnessDigraph] at hx hy ⊢

/-- The minimum directed `(0, 3)`-vertex cut `({0}, {1, 2}, {3})` of `witnessDigraph` has weight
`w(1) + w(2) = 8`. -/
def witnessPairCut : DirectedVertexCut witnessDigraph where
  left := {0}
  sep := {1, 2}
  right := {3}
  left_nonempty := ⟨0, by decide⟩
  right_nonempty := ⟨3, by decide⟩
  disjoint_left_sep := by decide
  disjoint_left_right := by decide
  disjoint_sep_right := by decide
  cover x := by fin_cases x <;> decide
  no_edge x hx y hy := by
    fin_cases x <;> fin_cases y <;> simp [witnessDigraph] at hx hy ⊢

/-- Joint intended-domain non-vacuity and exact numerical witness for the reduction:
on `witnessDigraph` (`4` vertices, `5` directed edges, `totalWeight = 17`),
`G' = reductionGraph witnessDigraph` has `8` vertices and `21` edges, global directed/undirected
min-cut weights `2` and `19`, `(0, 3)` pair min-cut weights `8` and `25`, Steiner min-cut weights
for `T = {0, 3}` equal to `8` and `25` (`|T'| = 4`), and unweighted `TauCeti` vertex connectivity
`(reductionGraph witnessDigraph).vertexConnectivity = 5`. -/
theorem witness_global_and_pair_cuts :
    Fintype.card (Fin 4 ⊕ Fin 4) = 8 ∧
      (reductionGraph witnessDigraph).edgeFinset.card = 21 ∧
      directedMinVertexCut witnessDigraph witnessWeight = 2 ∧
      undirectedMinVertexCut (reductionGraph witnessDigraph) (reductionWeight witnessWeight) = 19 ∧
      directedPairMinVertexCut witnessDigraph witnessWeight 0 3 = 8 ∧
      undirectedPairMinVertexCut (reductionGraph witnessDigraph) (reductionWeight witnessWeight)
        (Sum.inl 0) (Sum.inr 3) = 25 ∧
      directedSteinerMinVertexCut witnessDigraph witnessWeight {0, 3} = 8 ∧
      undirectedSteinerMinVertexCut (reductionGraph witnessDigraph) (reductionWeight witnessWeight)
        (reductionTerminals {0, 3}) = 25 ∧
      (reductionGraph witnessDigraph).vertexConnectivity = 5 := by
  have hcardV : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by decide
  have hcardE : (reductionGraph witnessDigraph).edgeFinset.card = 21 := by
    have h := card_edgeFinset_reductionGraph_eq witnessDigraph witnessDigraph_irrefl
    have harc : (arcFinset witnessDigraph).card = 5 := by
      rw [arcFinset_eq_filter]
      decide
    rw [h, harc]
    decide
  have hsep_nonempty : ∀ c : DirectedVertexCut witnessDigraph, c.sep.Nonempty := by
    intro c
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hstep : ∀ x y : Fin 4, witnessDigraph.Adj x y → x ∈ c.left → y ∈ c.left := by
      intro x y hxy hxL
      rcases c.cover y with hyL | hyS | hyR
      · exact hyL
      · rw [hemp] at hyS
        exact (Finset.notMem_empty y hyS).elim
      · exact (c.no_edge x hxL y hyR hxy).elim
    have h0 : (0 : Fin 4) ∈ c.left → ∀ v : Fin 4, v ∈ c.left := by
      intro h0L v
      have h1L : (1 : Fin 4) ∈ c.left := hstep 0 1 (by decide) h0L
      have h2L : (2 : Fin 4) ∈ c.left := hstep 0 2 (by decide) h0L
      have h3L : (3 : Fin 4) ∈ c.left := hstep 1 3 (by decide) h1L
      fin_cases v <;> assumption
    obtain ⟨u, huL⟩ := c.left_nonempty
    obtain ⟨v, hvR⟩ := c.right_nonempty
    have h0L : (0 : Fin 4) ∈ c.left := by
      fin_cases u
      · exact huL
      · exact hstep 3 0 (by decide) (hstep 1 3 (by decide) huL)
      · exact hstep 3 0 (by decide) (hstep 2 3 (by decide) huL)
      · exact hstep 3 0 (by decide) huL
    exact Finset.disjoint_left.1 c.disjoint_left_right (h0 h0L v) hvR
  have hdir_global : directedMinVertexCut witnessDigraph witnessWeight = 2 := by
    refine le_antisymm ?_ ?_
    · calc
        directedMinVertexCut witnessDigraph witnessWeight
          ≤ (witnessGlobalCut.weight witnessWeight : ℕ∞) :=
          directedMinVertexCut_le witnessGlobalCut
        _ = 2 := by
          rw [DirectedVertexCut.weight_eq]
          have hsep : witnessGlobalCut.sep = {0} := rfl
          rw [hsep, vertexWeight_singleton]
          rfl
    · refine le_directedMinVertexCut fun c ↦ ?_
      obtain ⟨v, hv⟩ := hsep_nonempty c
      have hle : witnessWeight v ≤ c.weight witnessWeight := by
        rw [DirectedVertexCut.weight_eq]
        exact single_le_vertexWeight hv
      have hge2 : 2 ≤ witnessWeight v := by fin_cases v <;> decide
      exact_mod_cast hge2.trans hle
  have hundir_global :
      undirectedMinVertexCut (reductionGraph witnessDigraph) (reductionWeight witnessWeight) =
        19 := by
    rw [undirectedMinVertexCut_reductionGraph, hdir_global, totalWeight_witnessWeight]
    norm_num
  have hval12 : vertexWeight witnessWeight ({1, 2} : Finset (Fin 4)) = 8 := by
    rw [vertexWeight_insert_of_notMem witnessWeight
        (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      vertexWeight_singleton]
    decide
  have hdir_pair : directedPairMinVertexCut witnessDigraph witnessWeight 0 3 = 8 := by
    refine le_antisymm ?_ ?_
    · calc
        directedPairMinVertexCut witnessDigraph witnessWeight 0 3
          ≤ (witnessPairCut.weight witnessWeight : ℕ∞) :=
          directedPairMinVertexCut_le witnessPairCut
            ((DirectedVertexCut.isPairCut_iff _ _ _).2 ⟨by decide, by decide⟩)
        _ = 8 := by
          rw [DirectedVertexCut.weight_eq]
          have hsep : witnessPairCut.sep = {1, 2} := rfl
          rw [hsep, hval12]
          rfl
    · refine le_directedPairMinVertexCut fun c hc ↦ ?_
      rcases (DirectedVertexCut.isPairCut_iff c 0 3).1 hc with ⟨h0L, h3R⟩
      have h1S : (1 : Fin 4) ∈ c.sep := by
        rcases c.cover 1 with h1L | h1S | h1R
        · exact (c.no_edge 1 h1L 3 h3R (by decide)).elim
        · exact h1S
        · exact (c.no_edge 0 h0L 1 h1R (by decide)).elim
      have h2S : (2 : Fin 4) ∈ c.sep := by
        rcases c.cover 2 with h2L | h2S | h2R
        · exact (c.no_edge 2 h2L 3 h3R (by decide)).elim
        · exact h2S
        · exact (c.no_edge 0 h0L 2 h2R (by decide)).elim
      have hsub : ({1, 2} : Finset (Fin 4)) ⊆ c.sep := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle : vertexWeight witnessWeight ({1, 2} : Finset (Fin 4)) ≤ c.weight witnessWeight := by
        rw [DirectedVertexCut.weight_eq]
        exact vertexWeight_mono hsub
      rw [hval12] at hle
      exact_mod_cast hle
  have hundir_pair :
      undirectedPairMinVertexCut (reductionGraph witnessDigraph) (reductionWeight witnessWeight)
        (Sum.inl 0) (Sum.inr 3) = 25 := by
    rw [undirectedPairMinVertexCut_reductionGraph, hdir_pair, totalWeight_witnessWeight]
    norm_num
  have hdir_steiner : directedSteinerMinVertexCut witnessDigraph witnessWeight {0, 3} = 8 := by
    rw [directedSteinerMinVertexCut_eq_iInf_pair]
    refine le_antisymm ?_ ?_
    · calc
        (⨅ s ∈ ({0, 3} : Finset (Fin 4)), ⨅ t ∈ ({0, 3} : Finset (Fin 4)),
            directedPairMinVertexCut witnessDigraph witnessWeight s t)
          ≤ directedPairMinVertexCut witnessDigraph witnessWeight 0 3 :=
          (iInf₂_le (0 : Fin 4) (by decide)).trans (iInf₂_le (3 : Fin 4) (by decide))
        _ = 8 := hdir_pair
    · refine le_iInf₂ fun s hs ↦ le_iInf₂ fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · rw [directedPairMinVertexCut_self]; exact le_top
      · rw [hdir_pair]
      · rw [directedPairMinVertexCut_of_adj _ (by decide)]; exact le_top
      · rw [directedPairMinVertexCut_self]; exact le_top
  have hundir_steiner :
      undirectedSteinerMinVertexCut (reductionGraph witnessDigraph) (reductionWeight witnessWeight)
        (reductionTerminals {0, 3}) = 25 := by
    rw [undirectedSteinerMinVertexCut_reductionGraph, hdir_steiner, totalWeight_witnessWeight]
    norm_num
  have hdir_unweighted : directedMinVertexCut witnessDigraph (fun _ ↦ 1) = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        directedMinVertexCut witnessDigraph (fun _ ↦ 1)
          ≤ (witnessGlobalCut.weight (fun _ ↦ 1) : ℕ∞) :=
          directedMinVertexCut_le witnessGlobalCut
        _ = 1 := by
          rw [DirectedVertexCut.weight_one, DirectedVertexCut.size_eq]
          decide
    · refine le_directedMinVertexCut fun c ↦ ?_
      rw [DirectedVertexCut.weight_one, DirectedVertexCut.size_eq]
      exact_mod_cast (hsep_nonempty c).card_pos
  have hvc : (reductionGraph witnessDigraph).vertexConnectivity = 5 := by
    rw [vertexConnectivity_reductionGraph witnessDigraph witnessDigraph_nonComplete,
      hdir_unweighted]
    norm_num
  exact ⟨hcardV, hcardE, hdir_global, hundir_global, hdir_pair, hundir_pair, hdir_steiner,
    hundir_steiner, hvc⟩

end Papers.arxiv_2508_20305
