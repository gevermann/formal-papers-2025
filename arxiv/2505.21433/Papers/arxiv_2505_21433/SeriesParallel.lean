module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21433.RoundingAlgorithm
public import Papers.arxiv_2505_21433.SeriesParallelDefs
public import Papers.arxiv_2505_21433.SeriesParallelTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(m)` Expected Distortion Bound on Bounded-Depth Series-Parallel Graphs (Section 5)

This module proves the Section 5 Theorem (`main.tex:715-760`) of Mallek and Simonov, *Optimal
Approximations for the Requirement Cut Problem on Sparse Graph Classes* (`arXiv:2505.21433`):

- `constructTree_expected_overlap_and_offPath`: under Emek–Peleg `Construct_Tree`, every leaf edge
  has expected `(src, dst)`-path overlap at most `1` and expected off-path length at most
  `2 * T.depth`.
- `constructTree_expected_edge_dist_le`: for every composition trace `T` of depth `m = T.depth`
  and every leaf edge `e = (u, v)`, `E[dist_F(u, v)] ≤ 2 m + 2`.
- `constructTree_expected_dist_le`: general vertex-pair distortion bound
  `E[dist_F(u, v)] ≤ (2 m + 2) · dist_G(u, v)` (`main.tex:759`).
- `seriesParallel_theorem_nonvacuous`: concrete alternating depth-2 parallel-paths witness.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section PathUpdateLemmas

/-- Exact deterministic update of `edgeOverlap` and `edgeOffPath` for a `.series` node. -/
private lemma series_edgeOverlap_and_offPath (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    (fs : ∀ i : Fin k, Leaf (cs i) → Bool)
    (hfs : ∀ i, fs i ∈ (constructTree (cs i)).support)
    (i : Fin k) (e : Leaf (cs i)) :
    let F : Leaf (.series k hk cs) → Bool := fun ⟨j, e'⟩ ↦ fs j e'
    edgeOverlap (.series k hk cs) F ⟨i, e⟩ = edgeOverlap (cs i) (fs i) e ∧
    edgeOffPath (.series k hk cs) F ⟨i, e⟩ = edgeOffPath (cs i) (fs i) e := by
  classical
  intro F
  have hF_supp : F ∈ (constructTree (.series k hk cs)).support := by
    rw [constructTree_series, PMF.mem_support_map_iff]
    exact ⟨fs, (mem_support_depPiPMF _ _).mpr hfs, rfl⟩
  have hTree := constructTree_isTree (.series k hk cs) hF_supp
  have hTree_i := constructTree_isTree (cs i) (hfs i)
  let hom (j : Fin k) : keptGraph (cs j) (fs j) →g keptGraph (.series k hk cs) F :=
    ⟨seriesEmbed k hk cs j, by
      intro u v huv
      obtain ⟨e', hFe', heq⟩ := (keptGraph_adj (cs j) (fs j) u v).mp huv
      rw [keptGraph_adj]
      exact ⟨⟨j, e'⟩, hFe', by
        rw [leafEdge_eq, endpoints_series]
        rw [leafEdge_eq] at heq
        exact congrArg (Sym2.map (seriesEmbed k hk cs j)) heq⟩⟩
  have hQ : treePathEdgeSet hTree (endpoints (.series k hk cs) ⟨i, e⟩).1
      (endpoints (.series k hk cs) ⟨i, e⟩).2 =
      (treePathEdgeSet hTree_i (endpoints (cs i) e).1 (endpoints (cs i) e).2).image
        (Sym2.map (seriesEmbed k hk cs i)) := by
    rw [endpoints_series]
    exact treePathEdgeSet_map_of_injective hTree_i hTree (hom i)
      (seriesEmbed_injective k hk cs i) _ _
  have hseg : ∀ j : Fin k,
      treePathEdgeSet hTree (seriesEmbed k hk cs j (src (cs j)))
        (seriesEmbed k hk cs j (dst (cs j))) =
      (treePathEdgeSet (constructTree_isTree (cs j) (hfs j)) (src (cs j)) (dst (cs j))).image
        (Sym2.map (seriesEmbed k hk cs j)) :=
    fun j ↦ treePathEdgeSet_map_of_injective (constructTree_isTree (cs j) (hfs j))
      hTree (hom j) (seriesEmbed_injective k hk cs j) _ _
  have hdisj : ∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ →
      ∀ (S₁ : Finset (Sym2 (SPVertex (cs j₁)))) (S₂ : Finset (Sym2 (SPVertex (cs j₂)))),
      (S₁ : Set (Sym2 _)) ⊆ (keptGraph (cs j₁) (fs j₁)).edgeSet →
      (S₂ : Set (Sym2 _)) ⊆ (keptGraph (cs j₂) (fs j₂)).edgeSet →
      Disjoint (S₁.image (Sym2.map (seriesEmbed k hk cs j₁)))
        (S₂.image (Sym2.map (seriesEmbed k hk cs j₂))) := by
    intro j₁ j₂ hne S₁ S₂ hS₁ hS₂
    rw [Finset.disjoint_left]
    intro ed h1 h2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
    have h1' := hS₁ he₁
    have h2' := hS₂ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        exact seriesEmbed_pair_ne hne ((keptGraph (cs j₁) (fs j₁)).ne_of_adj h1') heq.symm
  -- Full `(src, dst)` path in `keptGraph (.series k hk cs) F`.
  have hP_full :
      treePathEdgeSet hTree (src (.series k hk cs)) (dst (.series k hk cs)) =
      Finset.univ.biUnion fun j : Fin k ↦
        (treePathEdgeSet (constructTree_isTree (cs j) (hfs j)) (src (cs j)) (dst (cs j))).image
          (Sym2.map (seriesEmbed k hk cs j)) := by
    have hprefix : ∀ (m : ℕ) (hm : m < k),
        treePathEdgeSet hTree (src (.series k hk cs))
          (seriesEmbed k hk cs ⟨m, hm⟩ (dst (cs ⟨m, hm⟩))) =
        (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ m).biUnion fun j ↦
          (treePathEdgeSet (constructTree_isTree (cs j) (hfs j)) (src (cs j)) (dst (cs j))).image
            (Sym2.map (seriesEmbed k hk cs j)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        rw [← seriesEmbed_src_zero k hk cs, hseg ⟨0, hm⟩]
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ 0) = {⟨0, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.singleton_biUnion]
      | succ m ih =>
        intro hm
        rw [treePathEdgeSet_symmDiff hTree _
          (seriesEmbed k hk cs ⟨m, by omega⟩ (dst (cs ⟨m, by omega⟩))) _,
          ih (by omega), seriesEmbed_dst_eq_src_succ k hk cs m hm, hseg ⟨m + 1, hm⟩]
        have hd : Disjoint
            ((Finset.univ.filter fun j : Fin k ↦ j.1 ≤ m).biUnion fun j ↦
              (treePathEdgeSet (constructTree_isTree (cs j) (hfs j))
                (src (cs j)) (dst (cs j))).image
                (Sym2.map (seriesEmbed k hk cs j)))
            ((treePathEdgeSet (constructTree_isTree (cs ⟨m + 1, hm⟩) (hfs ⟨m + 1, hm⟩))
              (src (cs ⟨m + 1, hm⟩)) (dst (cs ⟨m + 1, hm⟩))).image
              (Sym2.map (seriesEmbed k hk cs ⟨m + 1, hm⟩))) := by
          rw [Finset.disjoint_biUnion_left]
          intro j hj
          have hilt : j.1 ≤ m := (Finset.mem_filter.mp hj).2
          exact hdisj j ⟨m + 1, hm⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _
            (treePathEdgeSet_subset_edgeSet _ _ _) (treePathEdgeSet_subset_edgeSet _ _ _)
        rw [symmDiff_disjoint_union hd]
        have hins : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hins, Finset.biUnion_insert, Finset.union_comm]
    have hlast := hprefix (k - 1) (by omega)
    rw [seriesEmbed_dst_last] at hlast
    have hall : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ k - 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rwa [hall] at hlast
  let φ := Sym2.map (seriesEmbed k hk cs i)
  have hφ_inj : Function.Injective φ := Sym2.map.injective (seriesEmbed_injective k hk cs i)
  let Qi := treePathEdgeSet hTree_i (endpoints (cs i) e).1 (endpoints (cs i) e).2
  let Pi := treePathEdgeSet hTree_i (src (cs i)) (dst (cs i))
  have hinter_eq :
      Qi.image φ ∩ treePathEdgeSet hTree (src (.series k hk cs)) (dst (.series k hk cs)) =
        (Qi ∩ Pi).image φ := by
    rw [hP_full]
    ext ed
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
      obtain ⟨a, haQ, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      by_cases hji : j = i
      · subst hji
        obtain ⟨b, hbP, hab⟩ := Finset.mem_image.mp hj
        have hba : b = a := hφ_inj hab
        exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨haQ, hba ▸ hbP⟩, rfl⟩
      · exfalso
        have hd := hdisj i j (Ne.symm hji) Qi
          (treePathEdgeSet (constructTree_isTree (cs j) (hfs j)) (src (cs j)) (dst (cs j)))
          (treePathEdgeSet_subset_edgeSet _ _ _) (treePathEdgeSet_subset_edgeSet _ _ _)
        exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem φ haQ) hj
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨haQ, haP⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem φ haQ,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem φ haP⟩⟩
  have hsdiff_eq :
      Qi.image φ \ treePathEdgeSet hTree (src (.series k hk cs)) (dst (.series k hk cs)) =
        (Qi \ Pi).image φ := by
    ext ed
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
      obtain ⟨a, haQ, rfl⟩ := Finset.mem_image.mp h1
      refine Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haQ, ?_⟩, rfl⟩
      intro haP
      apply h2
      rw [hP_full]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem φ haP⟩
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨haQ, haP⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem φ haQ, ?_⟩
      intro hmem
      have hinter : φ a ∈ (Qi ∩ Pi).image φ := by
        rw [← hinter_eq]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem φ haQ, hmem⟩
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hinter
      exact haP (Finset.mem_inter.mp (hφ_inj hba ▸ hb)).2
  rw [edgeOverlap_of_isTree hTree, edgeOverlap_of_isTree hTree_i,
    edgeOffPath_of_isTree hTree, edgeOffPath_of_isTree hTree_i,
    hQ, hinter_eq, hsdiff_eq, Finset.card_image_of_injective _ hφ_inj,
    Finset.card_image_of_injective _ hφ_inj]
  exact ⟨rfl, rfl⟩

/-- Exact deterministic update of `edgeOverlap` and `edgeOffPath` for a `.parallel` node. -/
private lemma parallel_edgeOverlap_and_offPath (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    (fs : ∀ i : Fin k, Leaf (cs i) → Bool)
    (hfs : ∀ i, fs i ∈ ((constructTree (cs i)).bind (parallelChildStep k hk cs i)).support) :
    let F : Leaf (.parallel k hk cs) → Bool := fun ⟨j, e'⟩ ↦ fs j e'
    (∀ e : Leaf (cs (shortestChild k hk cs)),
      edgeOverlap (.parallel k hk cs) F ⟨shortestChild k hk cs, e⟩ =
        edgeOverlap (cs (shortestChild k hk cs)) (fs (shortestChild k hk cs)) e ∧
      edgeOffPath (.parallel k hk cs) F ⟨shortestChild k hk cs, e⟩ =
        edgeOffPath (cs (shortestChild k hk cs)) (fs (shortestChild k hk cs)) e) ∧
    (∀ (j : Fin k) (_hj : j ≠ shortestChild k hk cs) (F₀ : Leaf (cs j) → Bool)
      (hF₀ : F₀ ∈ (constructTree (cs j)).support)
      (e_del : Leaf (cs j)), e_del ∈ srcDstLeaves (cs j) F₀ →
      fs j = (fun e' ↦ if e' = e_del then false else F₀ e') →
      ∀ e : Leaf (cs j),
        let hTj := constructTree_isTree (cs j) hF₀
        let Qj := treePathEdgeSet hTj (endpoints (cs j) e).1 (endpoints (cs j) e).2
        (leafEdge (cs j) e_del ∉ Qj →
          edgeOverlap (.parallel k hk cs) F ⟨j, e⟩ = 0 ∧
          edgeOffPath (.parallel k hk cs) F ⟨j, e⟩ =
            edgeOverlap (cs j) F₀ e + edgeOffPath (cs j) F₀ e) ∧
        (leafEdge (cs j) e_del ∈ Qj →
          edgeOverlap (.parallel k hk cs) F ⟨j, e⟩ = (cs (shortestChild k hk cs)).spDist ∧
          edgeOffPath (.parallel k hk cs) F ⟨j, e⟩ =
            edgeOffPath (cs j) F₀ e + ((cs j).spDist - edgeOverlap (cs j) F₀ e))) := by
  classical
  intro F
  let kstar := shortestChild k hk cs
  have hF_supp : F ∈ (constructTree (.parallel k hk cs)).support := by
    rw [constructTree_parallel, PMF.mem_support_map_iff]
    exact ⟨fs, (mem_support_depPiPMF _ _).mpr hfs, rfl⟩
  have hTree := constructTree_isTree (.parallel k hk cs) hF_supp
  -- `fs kstar` is in the support of `constructTree (cs kstar)`.
  have hkstar_supp : fs kstar ∈ (constructTree (cs kstar)).support := by
    have hk' := hfs kstar
    rw [PMF.mem_support_bind_iff] at hk'
    obtain ⟨F₀, hF₀, hstep⟩ := hk'
    rw [parallelChildStep_shortest, PMF.mem_support_pure_iff] at hstep
    rwa [hstep]
  have hTree_kstar := constructTree_isTree (cs kstar) hkstar_supp
  let hom (i : Fin k) : keptGraph (cs i) (fs i) →g keptGraph (.parallel k hk cs) F :=
    ⟨parallelEmbed k hk cs i, by
      intro u v huv
      obtain ⟨e', hFe', heq⟩ := (keptGraph_adj (cs i) (fs i) u v).mp huv
      rw [keptGraph_adj]
      exact ⟨⟨i, e'⟩, hFe', by
        rw [leafEdge_eq, endpoints_parallel]
        rw [leafEdge_eq] at heq
        exact congrArg (Sym2.map (parallelEmbed k hk cs i)) heq⟩⟩
  let φk := Sym2.map (parallelEmbed k hk cs kstar)
  have hφk_inj : Function.Injective φk := Sym2.map.injective (parallelEmbed_injective k hk cs kstar)
  let Pk := treePathEdgeSet hTree_kstar (src (cs kstar)) (dst (cs kstar))
  have hP_full :
      treePathEdgeSet hTree (src (.parallel k hk cs)) (dst (.parallel k hk cs)) =
        Pk.image φk := by
    rw [← parallelEmbed_src k hk cs kstar, ← parallelEmbed_dst k hk cs kstar]
    exact treePathEdgeSet_map_of_injective hTree_kstar hTree (hom kstar)
      (parallelEmbed_injective k hk cs kstar) _ _
  refine ⟨?_, ?_⟩
  · intro e
    let Qk := treePathEdgeSet hTree_kstar (endpoints (cs kstar) e).1 (endpoints (cs kstar) e).2
    have hQ : treePathEdgeSet hTree (endpoints (.parallel k hk cs) ⟨kstar, e⟩).1
        (endpoints (.parallel k hk cs) ⟨kstar, e⟩).2 = Qk.image φk := by
      rw [endpoints_parallel]
      exact treePathEdgeSet_map_of_injective hTree_kstar hTree (hom kstar)
        (parallelEmbed_injective k hk cs kstar) _ _
    rw [edgeOverlap_of_isTree hTree, edgeOverlap_of_isTree hTree_kstar,
      edgeOffPath_of_isTree hTree, edgeOffPath_of_isTree hTree_kstar,
      hQ, hP_full, ← Finset.image_inter _ _ hφk_inj, ← Finset.image_sdiff _ _ hφk_inj,
      Finset.card_image_of_injective _ hφk_inj, Finset.card_image_of_injective _ hφk_inj]
    exact ⟨rfl, rfl⟩
  · intro j hjk F₀ hF₀ e_del he_del hfsj e
    have hspec := constructTree_support_spec (cs j) F₀ hF₀
    have hInj0 := hspec.1
    have hTj := hspec.2.1
    have hdist_j := hspec.2.2
    let Qj := treePathEdgeSet hTj (endpoints (cs j) e).1 (endpoints (cs j) e).2
    let Pj := treePathEdgeSet hTj (src (cs j)) (dst (cs j))
    let ed_del := leafEdge (cs j) e_del
    rw [mem_srcDstLeaves_iff hTj] at he_del
    have hdel_graph : keptGraph (cs j) (fs j) =
        (keptGraph (cs j) F₀).deleteEdges {ed_del} := by
      rw [hfsj]
      exact keptGraph_update_false_eq_deleteEdges hInj0 he_del.1
    have hnot_sd : ¬(keptGraph (cs j) (fs j)).Reachable (src (cs j)) (dst (cs j)) := by
      rw [hdel_graph]
      exact (mem_treePathEdgeSet_iff_not_reachable hTj ed_del).mp he_del.2
    let φj := Sym2.map (parallelEmbed k hk cs j)
    have hφj_inj : Function.Injective φj := Sym2.map.injective (parallelEmbed_injective k hk cs j)
    -- Every edge of `keptGraph (cs j) (fs j)` is disjoint from `Pk.image φk`.
    have hdisj_jk : ∀ S : Finset (Sym2 (SPVertex (cs j))),
        (S : Set (Sym2 _)) ⊆ (keptGraph (cs j) (fs j)).edgeSet →
        Disjoint (S.image φj) (Pk.image φk) := by
      intro S hS
      rw [Finset.disjoint_left]
      intro ed h1 h2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
      have h1' : e₁ ∈ (keptGraph (cs j) (fs j)).edgeSet := hS he₁
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hne1 : u₁ ≠ v₁ := (keptGraph (cs j) (fs j)).ne_of_adj h1'
          obtain ⟨hs1, _⟩ := parallelEmbed_pair_eq_imp_src_dst hjk hne1 heq.symm
          have hadj_sd : (keptGraph (cs j) (fs j)).Adj (src (cs j)) (dst (cs j)) := by
            rw [← SimpleGraph.mem_edgeSet, ← hs1]
            exact h1'
          exact hnot_sd hadj_sd.reachable
    -- Helper: if `ed_del ∉ treePathEdgeSet hTj a b`, then the `(a, b)`-path lifts to the parent.
    have hlift : ∀ a b : SPVertex (cs j), ed_del ∉ treePathEdgeSet hTj a b →
        treePathEdgeSet hTree (parallelEmbed k hk cs j a) (parallelEmbed k hk cs j b) =
          (treePathEdgeSet hTj a b).image φj := by
      intro a b hnot
      let p := treeUniquePath hTj a b
      have htransfer : ∀ e' ∈ p.1.edges, e' ∈ (keptGraph (cs j) (fs j)).edgeSet := by
        intro e' he'
        rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]
        refine ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 he', ?_⟩
        intro hEq
        rw [Set.mem_singleton_iff] at hEq
        exact hnot (by rw [treePathEdgeSet_eq_edges_toFinset, List.mem_toFinset, ← hEq]; exact he')
      let p' : (keptGraph (cs j) (fs j)).Walk a b := p.1.transfer _ htransfer
      have hp'_path : p'.IsPath := p.2.transfer htransfer
      have hmap_path : (p'.map (hom j)).IsPath := hp'_path.map (parallelEmbed_injective k hk cs j)
      have htree_eq := treePathEdgeSet_eq_of_isPath hTree hmap_path
      change treePathEdgeSet hTree (parallelEmbed k hk cs j a) (parallelEmbed k hk cs j b) =
        (p'.map (hom j)).edges.toFinset at htree_eq
      rw [htree_eq, treePathEdgeSet_eq_edges_toFinset]
      ext ed
      simp only [List.mem_toFinset, SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_transfer,
        List.mem_map, Finset.mem_image, p, p', φj]
      rfl
    refine ⟨?_, ?_⟩
    · intro hnot
      have hQ_parent :
          treePathEdgeSet hTree (endpoints (.parallel k hk cs) ⟨j, e⟩).1
            (endpoints (.parallel k hk cs) ⟨j, e⟩).2 = Qj.image φj := by
        rw [endpoints_parallel]
        exact hlift _ _ hnot
      have hQj_sub : (Qj : Set (Sym2 _)) ⊆ (keptGraph (cs j) (fs j)).edgeSet := by
        intro e' he'
        rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]
        refine ⟨treePathEdgeSet_subset_edgeSet hTj _ _ he', ?_⟩
        intro hEq
        rw [Set.mem_singleton_iff] at hEq
        have he'' : e' ∈ Qj := Finset.mem_coe.mp he'
        rw [hEq] at he''
        exact hnot he''
      have hd := hdisj_jk Qj hQj_sub
      rw [edgeOverlap_of_isTree hTree, edgeOverlap_of_isTree hTj,
        edgeOffPath_of_isTree hTree, edgeOffPath_of_isTree hTj,
        hQ_parent, hP_full, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty,
        Finset.sdiff_eq_self_of_disjoint hd, Finset.card_image_of_injective _ hφj_inj,
        Finset.card_inter_add_card_sdiff]
      exact ⟨rfl, rfl⟩
    · intro hmem
      let u := (endpoints (cs j) e).1
      let v := (endpoints (cs j) e).2
      have hnot_uv : ¬(keptGraph (cs j) (fs j)).Reachable u v := by
        rw [hdel_graph]
        exact (mem_treePathEdgeSet_iff_not_reachable hTj ed_del).mp hmem
      have hadj_del : (keptGraph (cs j) F₀).Adj
          (endpoints (cs j) e_del).1 (endpoints (cs j) e_del).2 :=
        (keptGraph_adj _ _ _ _).mpr ⟨e_del, he_del.1, leafEdge_eq _ _⟩
      have hdel_graph' : keptGraph (cs j) (fs j) =
          (keptGraph (cs j) F₀).deleteEdges
            {s((endpoints (cs j) e_del).1, (endpoints (cs j) e_del).2)} := by
        rw [hdel_graph]; dsimp only [ed_del]; rw [leafEdge_eq]
      have hreach_sides :
          ((keptGraph (cs j) (fs j)).Reachable u (src (cs j)) ∧
           (keptGraph (cs j) (fs j)).Reachable v (dst (cs j))) ∨
          ((keptGraph (cs j) (fs j)).Reachable u (dst (cs j)) ∧
           (keptGraph (cs j) (fs j)).Reachable v (src (cs j))) := by
        rw [hdel_graph'] at hnot_uv hnot_sd ⊢
        rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del u with hua | hub <;>
          rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del v with hva | hvb <;>
          rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del
            (src (cs j)) with hsa | hsb <;>
          rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del
            (dst (cs j)) with hta | htb
        all_goals first
          | exact absurd (hua.trans hva.symm) hnot_uv
          | exact absurd (hub.trans hvb.symm) hnot_uv
          | exact absurd (hsa.trans hta.symm) hnot_sd
          | exact absurd (hsb.trans htb.symm) hnot_sd
          | exact Or.inl ⟨hua.trans hsa.symm, hvb.trans htb.symm⟩
          | exact Or.inr ⟨hua.trans hta.symm, hvb.trans hsb.symm⟩
          | exact Or.inr ⟨hub.trans htb.symm, hva.trans hsa.symm⟩
          | exact Or.inl ⟨hub.trans hsb.symm, hva.trans hta.symm⟩
      -- Show `treePathEdgeSet hTree (φj u) (φj v) = (symmDiff Qj Pj).image φj ∪ Pk.image φk`.
      have hsymm_sub : ((symmDiff Qj Pj : Finset _) : Set (Sym2 _)) ⊆
          (keptGraph (cs j) (fs j)).edgeSet := by
        intro e' he'
        rw [Finset.mem_coe, Finset.mem_symmDiff] at he'
        rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]
        refine ⟨?_, ?_⟩
        · rcases he' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact treePathEdgeSet_subset_edgeSet hTj _ _ h1
          · exact treePathEdgeSet_subset_edgeSet hTj _ _ h1
        · intro hEq
          rw [Set.mem_singleton_iff] at hEq
          subst hEq
          rcases he' with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 he_del.2
          · exact h2 hmem
      have hQ_parent :
          treePathEdgeSet hTree (endpoints (.parallel k hk cs) ⟨j, e⟩).1
            (endpoints (.parallel k hk cs) ⟨j, e⟩).2 =
          (symmDiff Qj Pj).image φj ∪ Pk.image φk := by
        rw [endpoints_parallel]
        have hd_symm := hdisj_jk (symmDiff Qj Pj) hsymm_sub
        have hcompute : ∀ (s₁ t₁ : SPVertex (cs j)),
            s₁ = src (cs j) ∧ t₁ = dst (cs j) ∨ s₁ = dst (cs j) ∧ t₁ = src (cs j) →
            (keptGraph (cs j) (fs j)).Reachable u s₁ →
            (keptGraph (cs j) (fs j)).Reachable v t₁ →
            treePathEdgeSet hTree (parallelEmbed k hk cs j u) (parallelEmbed k hk cs j v) =
              (symmDiff Qj Pj).image φj ∪ Pk.image φk := by
          intro s₁ t₁ hst hus hvt
          have hnot_us : ed_del ∉ treePathEdgeSet hTj u s₁ := by
            rw [mem_treePathEdgeSet_iff_not_reachable hTj ed_del, not_not, ← hdel_graph]
            exact hus
          have hnot_tv : ed_del ∉ treePathEdgeSet hTj t₁ v := by
            rw [mem_treePathEdgeSet_iff_not_reachable hTj ed_del, not_not, ← hdel_graph]
            exact hvt.symm
          have hP_st_j : treePathEdgeSet hTj s₁ t₁ = Pj := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact treePathEdgeSet_symm hTj _ _
          have hP_st_parent :
              treePathEdgeSet hTree (parallelEmbed k hk cs j s₁) (parallelEmbed k hk cs j t₁) =
                Pk.image φk := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [parallelEmbed_src, parallelEmbed_dst, hP_full]
            · rw [parallelEmbed_src, parallelEmbed_dst, treePathEdgeSet_symm, hP_full]
          -- Symmetric difference in `keptGraph (.parallel k hk cs) F`:
          rw [treePathEdgeSet_symmDiff hTree _ (parallelEmbed k hk cs j s₁) _,
            treePathEdgeSet_symmDiff hTree (parallelEmbed k hk cs j s₁)
              (parallelEmbed k hk cs j t₁) _,
            hlift u s₁ hnot_us, hlift t₁ v hnot_tv, hP_st_parent]
          have hcomm_assoc :
              symmDiff ((treePathEdgeSet hTj u s₁).image φj)
                (symmDiff (Pk.image φk) ((treePathEdgeSet hTj t₁ v).image φj)) =
              symmDiff
                (symmDiff ((treePathEdgeSet hTj u s₁).image φj)
                  ((treePathEdgeSet hTj t₁ v).image φj))
                (Pk.image φk) := by
            rw [symmDiff_comm (Pk.image φk), ← symmDiff_assoc]
          rw [hcomm_assoc]
          have himg_symm :
              symmDiff ((treePathEdgeSet hTj u s₁).image φj)
                ((treePathEdgeSet hTj t₁ v).image φj) =
                (symmDiff (treePathEdgeSet hTj u s₁) (treePathEdgeSet hTj t₁ v)).image φj := by
            ext ed
            simp only [Finset.mem_symmDiff, Finset.mem_image]
            constructor
            · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
              · refine ⟨a, Or.inl ⟨ha, fun h ↦ hnot ⟨a, h, rfl⟩⟩, rfl⟩
              · refine ⟨a, Or.inr ⟨ha, fun h ↦ hnot ⟨a, h, rfl⟩⟩, rfl⟩
            · rintro ⟨a, (⟨ha, hb⟩ | ⟨ha, hb⟩), rfl⟩
              · left
                refine ⟨⟨a, ha, rfl⟩, ?_⟩
                rintro ⟨b, hb', heq⟩
                exact hb ((hφj_inj heq).symm ▸ hb')
              · right
                refine ⟨⟨a, ha, rfl⟩, ?_⟩
                rintro ⟨b, hb', heq⟩
                exact hb ((hφj_inj heq).symm ▸ hb')
          rw [himg_symm]
          -- Symmetric difference in `keptGraph (cs j) F₀`:
          have hsymm_j :
              symmDiff (treePathEdgeSet hTj u s₁) (treePathEdgeSet hTj t₁ v) =
                symmDiff Qj Pj := by
            have h1 : Qj = symmDiff (treePathEdgeSet hTj u s₁)
                (symmDiff Pj (treePathEdgeSet hTj t₁ v)) := by
              change treePathEdgeSet hTj u v = _
              rw [treePathEdgeSet_symmDiff hTj u s₁ v,
                treePathEdgeSet_symmDiff hTj s₁ t₁ v, hP_st_j]
            rw [h1, symmDiff_comm Pj (treePathEdgeSet hTj t₁ v), ← symmDiff_assoc,
              symmDiff_symmDiff_cancel_right]
          rw [hsymm_j, symmDiff_disjoint_union hd_symm]
        rcases hreach_sides with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
        · exact hcompute (src (cs j)) (dst (cs j)) (Or.inl ⟨rfl, rfl⟩) hus hvt
        · exact hcompute (dst (cs j)) (src (cs j)) (Or.inr ⟨rfl, rfl⟩) hut hvs
      have hd_symm := hdisj_jk (symmDiff Qj Pj) hsymm_sub
      rw [edgeOverlap_of_isTree hTree, edgeOverlap_of_isTree hTj,
        edgeOffPath_of_isTree hTree, edgeOffPath_of_isTree hTj,
        hQ_parent, hP_full]
      have hinter : ((symmDiff Qj Pj).image φj ∪ Pk.image φk) ∩ Pk.image φk = Pk.image φk := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd_symm,
          Finset.empty_union, Finset.inter_self]
      have hsdiff : ((symmDiff Qj Pj).image φj ∪ Pk.image φk) \ Pk.image φk =
          (symmDiff Qj Pj).image φj := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty,
          Finset.sdiff_eq_self_of_disjoint hd_symm]
      rw [hinter, hsdiff, Finset.card_image_of_injective _ hφk_inj,
        Finset.card_image_of_injective _ hφj_inj]
      have hPk_card : Pk.card = (cs kstar).spDist := by
        rw [card_treePathEdgeSet_eq_dist]
        exact constructTree_dist_src_dst (cs kstar) hkstar_supp
      have hsymm_card : (symmDiff Qj Pj).card =
          (Qj \ Pj).card + ((cs j).spDist - (Qj ∩ Pj).card) := by
        rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
        congr 1
        have hPj_card : Pj.card = (cs j).spDist := by
          rw [card_treePathEdgeSet_eq_dist, hdist_j]
        have hadd := Finset.card_sdiff_add_card_inter Pj Qj
        rw [Finset.inter_comm] at hadd
        omega
      exact ⟨hPk_card, hsymm_card⟩

end PathUpdateLemmas

section MainExpectedDistortionTheorem

/-- **Core Inductive Bound**: Under Emek–Peleg's `Construct_Tree`, for every composition trace `T`
and every leaf edge `e : Leaf T`, the expected overlap with the `(src, dst)`-path is at most `1`
and the expected number of off-path edges is at most `2 * T.depth`. -/
theorem constructTree_expected_overlap_and_offPath :
    ∀ (T : SPTrace) (e : Leaf T),
      pmfExpect (constructTree T) (fun F ↦ (edgeOverlap T F e : ℝ)) ≤ 1 ∧
      pmfExpect (constructTree T) (fun F ↦ (edgeOffPath T F e : ℝ)) ≤ 2 * (T.depth : ℝ)
  | .edge, () => by
      classical
      have hsupp : (fun _ : Leaf .edge ↦ true) ∈ (constructTree .edge).support := by
        rw [constructTree_edge]; simp
      have hTree := constructTree_isTree .edge hsupp
      have hdist := constructTree_dist_src_dst .edge hsupp
      have h1 : pmfExpect (constructTree .edge) (fun F ↦ (edgeOverlap .edge F () : ℝ)) = 1 := by
        rw [constructTree_edge, pmfExpect_pure, edgeOverlap_of_isTree hTree]
        simp only [endpoints_edge, Finset.inter_self, card_treePathEdgeSet_eq_dist, hdist,
          SPTrace.spDist_edge, Nat.cast_one]
      have h2 : pmfExpect (constructTree .edge) (fun F ↦ (edgeOffPath .edge F () : ℝ)) = 0 := by
        rw [constructTree_edge, pmfExpect_pure, edgeOffPath_of_isTree hTree]
        simp only [endpoints_edge, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
      rw [h1, h2, SPTrace.depth_edge]
      norm_num
  | .series k hk cs, ⟨i, e⟩ => by
      classical
      obtain ⟨hB_ih, hC_ih⟩ := constructTree_expected_overlap_and_offPath (cs i) e
      have hB : pmfExpect (constructTree (.series k hk cs))
          (fun F ↦ (edgeOverlap (.series k hk cs) F ⟨i, e⟩ : ℝ)) =
          pmfExpect (constructTree (cs i)) (fun F_i ↦ (edgeOverlap (cs i) F_i e : ℝ)) := by
        rw [constructTree_series, pmfExpect_map]
        have hcongr : pmfExpect (depPiPMF fun j ↦ constructTree (cs j))
            (fun fs ↦ (edgeOverlap (.series k hk cs) (fun ⟨j, e'⟩ ↦ fs j e') ⟨i, e⟩ : ℝ)) =
            pmfExpect (depPiPMF fun j ↦ constructTree (cs j))
              (fun fs ↦ (edgeOverlap (cs i) (fs i) e : ℝ)) := by
          apply pmfExpect_congr_support
          intro fs hfs
          rw [mem_support_depPiPMF] at hfs
          exact_mod_cast (series_edgeOverlap_and_offPath k hk cs fs hfs i e).1
        rw [hcongr]
        exact pmfExpect_depPiPMF_coord (fun j ↦ constructTree (cs j)) i
          (fun F_i ↦ (edgeOverlap (cs i) F_i e : ℝ))
      have hC : pmfExpect (constructTree (.series k hk cs))
          (fun F ↦ (edgeOffPath (.series k hk cs) F ⟨i, e⟩ : ℝ)) =
          pmfExpect (constructTree (cs i)) (fun F_i ↦ (edgeOffPath (cs i) F_i e : ℝ)) := by
        rw [constructTree_series, pmfExpect_map]
        have hcongr : pmfExpect (depPiPMF fun j ↦ constructTree (cs j))
            (fun fs ↦ (edgeOffPath (.series k hk cs) (fun ⟨j, e'⟩ ↦ fs j e') ⟨i, e⟩ : ℝ)) =
            pmfExpect (depPiPMF fun j ↦ constructTree (cs j))
              (fun fs ↦ (edgeOffPath (cs i) (fs i) e : ℝ)) := by
          apply pmfExpect_congr_support
          intro fs hfs
          rw [mem_support_depPiPMF] at hfs
          exact_mod_cast (series_edgeOverlap_and_offPath k hk cs fs hfs i e).2
        rw [hcongr]
        exact pmfExpect_depPiPMF_coord (fun j ↦ constructTree (cs j)) i
          (fun F_i ↦ (edgeOffPath (cs i) F_i e : ℝ))
      have hdepth : ((cs i).depth : ℝ) ≤ ((SPTrace.series k hk cs).depth : ℝ) := by
        have := SPTrace.depth_le_series k hk cs i
        exact_mod_cast (by omega : (cs i).depth ≤ (SPTrace.series k hk cs).depth)
      rw [hB, hC]
      exact ⟨hB_ih, hC_ih.trans (by linarith)⟩
  | .parallel k hk cs, ⟨j, e⟩ => by
      classical
      let kstar := shortestChild k hk cs
      obtain ⟨hB_ih, hC_ih⟩ := constructTree_expected_overlap_and_offPath (cs j) e
      by_cases hjk : j = kstar
      · subst hjk
        have hB : pmfExpect (constructTree (.parallel k hk cs))
            (fun F ↦ (edgeOverlap (.parallel k hk cs) F ⟨kstar, e⟩ : ℝ)) =
            pmfExpect (constructTree (cs kstar))
              (fun F_k ↦ (edgeOverlap (cs kstar) F_k e : ℝ)) := by
          rw [constructTree_parallel, pmfExpect_map]
          have hcongr :
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ (edgeOverlap (.parallel k hk cs) (fun ⟨i, e'⟩ ↦ fs i e')
                  ⟨kstar, e⟩ : ℝ)) =
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ (edgeOverlap (cs kstar) (fs kstar) e : ℝ)) := by
            apply pmfExpect_congr_support
            intro fs hfs
            rw [mem_support_depPiPMF] at hfs
            exact_mod_cast (parallel_edgeOverlap_and_offPath k hk cs fs hfs).1 e |>.1
          rw [hcongr,
            pmfExpect_depPiPMF_coord
              (fun i ↦ (constructTree (cs i)).bind (parallelChildStep k hk cs i)) kstar
              (fun F_k ↦ (edgeOverlap (cs kstar) F_k e : ℝ)),
            pmfExpect_bind]
          apply pmfExpect_congr_support
          intro F₀ _
          rw [parallelChildStep_shortest]
          exact pmfExpect_pure F₀ _
        have hC : pmfExpect (constructTree (.parallel k hk cs))
            (fun F ↦ (edgeOffPath (.parallel k hk cs) F ⟨kstar, e⟩ : ℝ)) =
            pmfExpect (constructTree (cs kstar))
              (fun F_k ↦ (edgeOffPath (cs kstar) F_k e : ℝ)) := by
          rw [constructTree_parallel, pmfExpect_map]
          have hcongr :
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ (edgeOffPath (.parallel k hk cs) (fun ⟨i, e'⟩ ↦ fs i e')
                  ⟨kstar, e⟩ : ℝ)) =
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ (edgeOffPath (cs kstar) (fs kstar) e : ℝ)) := by
            apply pmfExpect_congr_support
            intro fs hfs
            rw [mem_support_depPiPMF] at hfs
            exact_mod_cast (parallel_edgeOverlap_and_offPath k hk cs fs hfs).1 e |>.2
          rw [hcongr,
            pmfExpect_depPiPMF_coord
              (fun i ↦ (constructTree (cs i)).bind (parallelChildStep k hk cs i)) kstar
              (fun F_k ↦ (edgeOffPath (cs kstar) F_k e : ℝ)),
            pmfExpect_bind]
          apply pmfExpect_congr_support
          intro F₀ _
          rw [parallelChildStep_shortest]
          exact pmfExpect_pure F₀ _
        have hdepth : ((cs kstar).depth : ℝ) ≤ ((SPTrace.parallel k hk cs).depth : ℝ) := by
          have := SPTrace.depth_le_parallel k hk cs kstar
          exact_mod_cast (by omega : (cs kstar).depth ≤ (SPTrace.parallel k hk cs).depth)
        rw [hB, hC]
        exact ⟨hB_ih, hC_ih.trans (by linarith)⟩
      · -- Case `j ≠ kstar`: marginalize to child `j`'s post-deletion tree `fs j`.
        let d : ℕ := (cs kstar).spDist
        let Lj : ℕ := (cs j).spDist
        have hd_le_Lj : d ≤ Lj := by
          dsimp only [d, Lj, kstar]
          rw [shortestChild_spDist]
          exact SPTrace.spDist_parallel_le k hk cs j
        have hLj_pos : (0 : ℝ) < (Lj : ℝ) := by
          exact_mod_cast (cs j).spDist_pos
        let gB (F_j' : Leaf (cs j) → Bool) : ℝ :=
          if (keptGraph (cs j) F_j').Reachable (endpoints (cs j) e).1 (endpoints (cs j) e).2
          then 0 else (d : ℝ)
        let gC (F_j' : Leaf (cs j) → Bool) : ℝ :=
          if (keptGraph (cs j) F_j').Reachable (endpoints (cs j) e).1 (endpoints (cs j) e).2
          then ((keptGraph (cs j) F_j').dist (endpoints (cs j) e).1 (endpoints (cs j) e).2 : ℝ)
          else
            if (keptGraph (cs j) F_j').Reachable (endpoints (cs j) e).1 (src (cs j)) then
              ((keptGraph (cs j) F_j').dist (endpoints (cs j) e).1 (src (cs j)) +
                (keptGraph (cs j) F_j').dist (endpoints (cs j) e).2 (dst (cs j)) : ℝ)
            else
              ((keptGraph (cs j) F_j').dist (endpoints (cs j) e).1 (dst (cs j)) +
                (keptGraph (cs j) F_j').dist (endpoints (cs j) e).2 (src (cs j)) : ℝ)
        have hg_match : ∀ (fs : ∀ i : Fin k, Leaf (cs i) → Bool),
            (∀ i, fs i ∈ ((constructTree (cs i)).bind (parallelChildStep k hk cs i)).support) →
            (edgeOverlap (.parallel k hk cs) (fun ⟨i, e'⟩ ↦ fs i e') ⟨j, e⟩ : ℝ) = gB (fs j) ∧
            (edgeOffPath (.parallel k hk cs) (fun ⟨i, e'⟩ ↦ fs i e') ⟨j, e⟩ : ℝ) = gC (fs j) := by
          intro fs hfs
          have hj_supp := hfs j
          rw [PMF.mem_support_bind_iff] at hj_supp
          obtain ⟨F₀, hF₀, hstep⟩ := hj_supp
          obtain ⟨hInj0, hTj, hdist0⟩ := constructTree_support_spec (cs j) F₀ hF₀
          have hne : (srcDstLeaves (cs j) F₀).Nonempty := by
            rw [← Finset.card_pos, card_srcDstLeaves_eq_dist hInj0 hTj, hdist0]
            exact (cs j).spDist_pos
          rw [parallelChildStep_other k hk cs hjk F₀ hne, PMF.mem_support_map_iff] at hstep
          obtain ⟨e_del, he_del, hfsj⟩ := hstep
          rw [mem_support_uniformFinsetPMF] at he_del
          have hupd := (parallel_edgeOverlap_and_offPath k hk cs fs hfs).2 j hjk F₀ hF₀ e_del
            he_del hfsj.symm e
          have he_del' := (mem_srcDstLeaves_iff hTj e_del).mp he_del
          have hdel_graph : keptGraph (cs j) (fs j) =
              (keptGraph (cs j) F₀).deleteEdges {leafEdge (cs j) e_del} := by
            rw [← hfsj]
            exact keptGraph_update_false_eq_deleteEdges hInj0 he_del'.1
          let Qj := treePathEdgeSet hTj (endpoints (cs j) e).1 (endpoints (cs j) e).2
          let Pj := treePathEdgeSet hTj (src (cs j)) (dst (cs j))
          have hreach_iff :
              (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).1 (endpoints (cs j) e).2 ↔
                leafEdge (cs j) e_del ∉ Qj := by
            rw [hdel_graph, mem_treePathEdgeSet_iff_not_reachable hTj _, not_not]
          by_cases hmem : leafEdge (cs j) e_del ∈ Qj
          · have hnotR : ¬(keptGraph (cs j) (fs j)).Reachable
                (endpoints (cs j) e).1 (endpoints (cs j) e).2 := fun h ↦ hreach_iff.mp h hmem
            obtain ⟨hB_eq, hC_eq⟩ := hupd.2 hmem
            refine ⟨?_, ?_⟩
            · rw [hB_eq]; simp [gB, hnotR, d, kstar]
            · rw [hC_eq]
              dsimp only [gC]
              simp only [hnotR, ↓reduceIte]
              have hnot_sd : ¬(keptGraph (cs j) (fs j)).Reachable (src (cs j)) (dst (cs j)) := by
                rw [hdel_graph]
                exact (mem_treePathEdgeSet_iff_not_reachable hTj _).mp he_del'.2
              have hadj_del : (keptGraph (cs j) F₀).Adj
                  (endpoints (cs j) e_del).1 (endpoints (cs j) e_del).2 :=
                (keptGraph_adj _ _ _ _).mpr ⟨e_del, he_del'.1, leafEdge_eq _ _⟩
              have hdel_graph' : keptGraph (cs j) (fs j) =
                  (keptGraph (cs j) F₀).deleteEdges
                    {s((endpoints (cs j) e_del).1, (endpoints (cs j) e_del).2)} := by
                rw [hdel_graph, leafEdge_eq]
              have hdist_del : ∀ a b : SPVertex (cs j),
                  (keptGraph (cs j) (fs j)).Reachable a b →
                  (keptGraph (cs j) (fs j)).dist a b = (treePathEdgeSet hTj a b).card := by
                intro a b hab
                have hnot_ab : leafEdge (cs j) e_del ∉ treePathEdgeSet hTj a b := by
                  rw [mem_treePathEdgeSet_iff_not_reachable hTj _, not_not, ← hdel_graph]
                  exact hab
                apply le_antisymm
                · let p := treeUniquePath hTj a b
                  have htr : ∀ e' ∈ p.1.edges, e' ∈ (keptGraph (cs j) (fs j)).edgeSet := by
                    intro e' he'
                    rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]
                    refine ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 he', ?_⟩
                    intro hEq
                    rw [Set.mem_singleton_iff] at hEq
                    exact hnot_ab
                      (by
                        rw [treePathEdgeSet_eq_edges_toFinset, List.mem_toFinset, ← hEq]
                        exact he')
                  calc (keptGraph (cs j) (fs j)).dist a b
                      ≤ (p.1.transfer _ htr).length := SimpleGraph.dist_le _
                    _ = p.1.length := SimpleGraph.Walk.length_transfer _ _
                    _ = (treePathEdgeSet hTj a b).card := by
                        rw [treePathEdgeSet_eq_edges_toFinset,
                          List.toFinset_card_of_nodup p.2.isTrail.edges_nodup,
                          SimpleGraph.Walk.length_edges]
                · rw [card_treePathEdgeSet_eq_dist]
                  obtain ⟨q, hq⟩ := hab.exists_walk_length_eq_dist
                  rw [← hq]
                  have hle : keptGraph (cs j) (fs j) ≤ keptGraph (cs j) F₀ := by
                    rw [hdel_graph]; exact SimpleGraph.deleteEdges_le _
                  let q' := q.map (SimpleGraph.Hom.ofLE hle)
                  simpa [q'] using SimpleGraph.dist_le q'
              have hdisj_comp : ∀ (s₁ t₁ : SPVertex (cs j)),
                  (s₁ = src (cs j) ∧ t₁ = dst (cs j)) ∨ (s₁ = dst (cs j) ∧ t₁ = src (cs j)) →
                  (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).1 s₁ →
                  (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).2 t₁ →
                  (keptGraph (cs j) (fs j)).dist (endpoints (cs j) e).1 s₁ +
                    (keptGraph (cs j) (fs j)).dist (endpoints (cs j) e).2 t₁ =
                  edgeOffPath (cs j) F₀ e + (Lj - edgeOverlap (cs j) F₀ e) := by
                intro s₁ t₁ hst hus hvt
                rw [hdist_del _ _ hus, hdist_del _ _ hvt, treePathEdgeSet_symm hTj _ t₁]
                have hP_st : treePathEdgeSet hTj s₁ t₁ = Pj := by
                  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact treePathEdgeSet_symm hTj _ _
                have hdisj_paths :
                    Disjoint (treePathEdgeSet hTj (endpoints (cs j) e).1 s₁)
                      (treePathEdgeSet hTj t₁ (endpoints (cs j) e).2) := by
                  rw [Finset.disjoint_left]
                  intro ed h1 h2
                  have h1' := treePathEdgeSet_subset_edgeSet hTj _ _ h1
                  have hnot1 : ed ≠ leafEdge (cs j) e_del := by
                    intro hEq; subst hEq
                    exact ((mem_treePathEdgeSet_iff_not_reachable hTj _).mp h1)
                      (hdel_graph ▸ hus)
                  have hsub1 : ed ∈ (keptGraph (cs j) (fs j)).edgeSet := by
                    rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]; exact ⟨h1', hnot1⟩
                  have hedge_reach : ∀ {a b : SPVertex (cs j)},
                      (keptGraph (cs j) (fs j)).Reachable a b →
                      ed ∈ treePathEdgeSet hTj a b →
                      ∃ w ∈ ed, (keptGraph (cs j) (fs j)).Reachable a w := by
                    intro a b hab hed_mem
                    have hnot_del : leafEdge (cs j) e_del ∉ treePathEdgeSet hTj a b := by
                      rw [mem_treePathEdgeSet_iff_not_reachable hTj _, not_not, ← hdel_graph]
                      exact hab
                    let p := treeUniquePath hTj a b
                    have htr : ∀ e' ∈ p.1.edges, e' ∈ (keptGraph (cs j) (fs j)).edgeSet := by
                      intro e' he'
                      rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]
                      refine ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 he', ?_⟩
                      intro hEq; rw [Set.mem_singleton_iff] at hEq
                      exact hnot_del
                        (by
                          rw [treePathEdgeSet_eq_edges_toFinset, List.mem_toFinset, ← hEq]
                          exact he')
                    let p' := p.1.transfer _ htr
                    have hed_p' : ed ∈ p'.edges := by
                      rw [SimpleGraph.Walk.edges_transfer]
                      rw [treePathEdgeSet_eq_edges_toFinset, List.mem_toFinset] at hed_mem
                      exact hed_mem
                    induction ed using Sym2.ind with
                    | _ x y =>
                      have hx : x ∈ p'.support :=
                        SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hed_p'
                      exact ⟨x, Sym2.mem_mk_left x y, (p'.takeUntil x hx).reachable⟩
                  obtain ⟨w₁, hw₁, hr₁⟩ := hedge_reach hus h1
                  obtain ⟨w₂, hw₂, hr₂⟩ := hedge_reach hvt.symm h2
                  have hr12 : (keptGraph (cs j) (fs j)).Reachable w₁ w₂ := by
                    induction ed using Sym2.ind with
                    | _ x y =>
                      have hxy : (keptGraph (cs j) (fs j)).Adj x y := hsub1
                      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;>
                        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
                      · exact SimpleGraph.Reachable.refl _
                      · exact hxy.reachable
                      · exact hxy.symm.reachable
                      · exact SimpleGraph.Reachable.refl _
                  have hs₁t₁ : (keptGraph (cs j) (fs j)).Reachable s₁ t₁ :=
                    hus.symm.trans (hr₁.trans (hr12.trans hr₂.symm))
                  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hnot_sd hs₁t₁
                  · exact hnot_sd hs₁t₁.symm
                have hsymm_eq :
                    symmDiff (treePathEdgeSet hTj (endpoints (cs j) e).1 s₁)
                      (treePathEdgeSet hTj t₁ (endpoints (cs j) e).2) = symmDiff Qj Pj := by
                  have h1 : Qj = symmDiff (treePathEdgeSet hTj (endpoints (cs j) e).1 s₁)
                      (symmDiff Pj (treePathEdgeSet hTj t₁ (endpoints (cs j) e).2)) := by
                    change treePathEdgeSet hTj _ _ = _
                    rw [treePathEdgeSet_symmDiff hTj _ s₁ _,
                      treePathEdgeSet_symmDiff hTj s₁ t₁ _, hP_st]
                  rw [h1, symmDiff_comm Pj, ← symmDiff_assoc, symmDiff_symmDiff_cancel_right]
                rw [← Finset.card_union_of_disjoint hdisj_paths,
                  ← symmDiff_disjoint_union hdisj_paths, hsymm_eq, symmDiff_def,
                  Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
                  edgeOffPath_of_isTree hTj, edgeOverlap_of_isTree hTj]
                congr 1
                have hPj_card : Pj.card = Lj := by rw [card_treePathEdgeSet_eq_dist, hdist0]
                have hadd := Finset.card_sdiff_add_card_inter Pj Qj
                rw [Finset.inter_comm] at hadd
                dsimp only [Qj, Pj] at hPj_card hadd ⊢
                omega
              have hreach_sides :
                  ((keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).1 (src (cs j)) ∧
                   (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).2 (dst (cs j))) ∨
                  ((keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).1 (dst (cs j)) ∧
                   (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).2 (src (cs j))) := by
                rw [hdel_graph'] at hnotR hnot_sd ⊢
                rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del
                    (endpoints (cs j) e).1 with hua | hub <;>
                  rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del
                    (endpoints (cs j) e).2 with hva | hvb <;>
                  rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del
                    (src (cs j)) with hsa | hsb <;>
                  rcases reachable_endpoint_of_deleteEdges_singleton hTj hadj_del
                    (dst (cs j)) with hta | htb
                all_goals first
                  | exact absurd (hua.trans hva.symm) hnotR
                  | exact absurd (hub.trans hvb.symm) hnotR
                  | exact absurd (hsa.trans hta.symm) hnot_sd
                  | exact absurd (hsb.trans htb.symm) hnot_sd
                  | exact Or.inl ⟨hua.trans hsa.symm, hvb.trans htb.symm⟩
                  | exact Or.inr ⟨hua.trans hta.symm, hvb.trans hsb.symm⟩
                  | exact Or.inr ⟨hub.trans htb.symm, hva.trans hsa.symm⟩
                  | exact Or.inl ⟨hub.trans hsb.symm, hva.trans hta.symm⟩
              by_cases hu_src :
                  (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).1 (src (cs j))
              · simp only [hu_src, ↓reduceIte]
                have hv_dst :
                    (keptGraph (cs j) (fs j)).Reachable (endpoints (cs j) e).2 (dst (cs j)) := by
                  rcases hreach_sides with ⟨_, hvt⟩ | ⟨hut, _⟩
                  · exact hvt
                  · exact absurd (hu_src.symm.trans hut) hnot_sd
                exact_mod_cast (hdisj_comp _ _ (Or.inl ⟨rfl, rfl⟩) hu_src hv_dst).symm
              · simp only [hu_src, ↓reduceIte]
                rcases hreach_sides with ⟨hus, _⟩ | ⟨hut, hvs⟩
                · exact absurd hus hu_src
                · exact_mod_cast (hdisj_comp _ _ (Or.inr ⟨rfl, rfl⟩) hut hvs).symm
          · have hR : (keptGraph (cs j) (fs j)).Reachable
                (endpoints (cs j) e).1 (endpoints (cs j) e).2 := hreach_iff.mpr hmem
            obtain ⟨hB_eq, hC_eq⟩ := hupd.1 hmem
            refine ⟨?_, ?_⟩
            · rw [hB_eq]; simp [gB, hR]
            · rw [hC_eq]
              dsimp only [gC]
              simp only [hR, ↓reduceIte]
              have hdist_eq :
                  (keptGraph (cs j) (fs j)).dist (endpoints (cs j) e).1 (endpoints (cs j) e).2 =
                    (keptGraph (cs j) F₀).dist (endpoints (cs j) e).1 (endpoints (cs j) e).2 := by
                apply le_antisymm
                · let p := treeUniquePath hTj (endpoints (cs j) e).1 (endpoints (cs j) e).2
                  have htr : ∀ e' ∈ p.1.edges, e' ∈ (keptGraph (cs j) (fs j)).edgeSet := by
                    intro e' he'
                    rw [hdel_graph, SimpleGraph.edgeSet_deleteEdges]
                    refine ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 he', ?_⟩
                    intro hEq; rw [Set.mem_singleton_iff] at hEq
                    exact hmem
                      (by
                        dsimp only [Qj]
                        rw [treePathEdgeSet_eq_edges_toFinset, List.mem_toFinset, ← hEq]
                        exact he')
                  calc (keptGraph (cs j) (fs j)).dist _ _
                      ≤ (p.1.transfer _ htr).length := SimpleGraph.dist_le _
                    _ = p.1.length := SimpleGraph.Walk.length_transfer _ _
                    _ = (treePathEdgeSet hTj _ _).card := by
                        rw [treePathEdgeSet_eq_edges_toFinset,
                          List.toFinset_card_of_nodup p.2.isTrail.edges_nodup,
                          SimpleGraph.Walk.length_edges]
                    _ = (keptGraph (cs j) F₀).dist _ _ := card_treePathEdgeSet_eq_dist hTj _ _
                · obtain ⟨q, hq⟩ := hR.exists_walk_length_eq_dist
                  rw [← hq]
                  have hle : keptGraph (cs j) (fs j) ≤ keptGraph (cs j) F₀ := by
                    rw [hdel_graph]; exact SimpleGraph.deleteEdges_le _
                  let q' := q.map (SimpleGraph.Hom.ofLE hle)
                  simpa [q'] using SimpleGraph.dist_le q'
              rw [hdist_eq, ← edgeOverlap_add_edgeOffPath hTj e]
        -- Conditional expectations of `gB` and `gC` given `F₀`.
        have hcond_B : ∀ F₀ ∈ (constructTree (cs j)).support,
            pmfExpect (parallelChildStep k hk cs j F₀) gB ≤ (edgeOverlap (cs j) F₀ e : ℝ) := by
          intro F₀ hF₀
          obtain ⟨hInj0, hTj, hdist0⟩ := constructTree_support_spec (cs j) F₀ hF₀
          let S := srcDstLeaves (cs j) F₀
          have hS_card : S.card = Lj := by
            rw [card_srcDstLeaves_eq_dist hInj0 hTj, hdist0]
          have hne : S.Nonempty := by
            rw [← Finset.card_pos, hS_card]; exact (cs j).spDist_pos
          rw [parallelChildStep_other k hk cs hjk F₀ hne, pmfExpect_map, pmfExpect_uniformFinsetPMF,
            hS_card]
          let Qj := treePathEdgeSet hTj (endpoints (cs j) e).1 (endpoints (cs j) e).2
          have hterm : ∀ e_del ∈ S,
              gB (fun e' ↦ if e' = e_del then false else F₀ e') =
                if leafEdge (cs j) e_del ∈ Qj then (d : ℝ) else 0 := by
            intro e_del he_del
            have he_del' := (mem_srcDstLeaves_iff hTj e_del).mp he_del
            have hdel := keptGraph_update_false_eq_deleteEdges hInj0 he_del'.1
            have hr : (keptGraph (cs j) (fun e' ↦ if e' = e_del then false else F₀ e')).Reachable
                (endpoints (cs j) e).1 (endpoints (cs j) e).2 ↔
                leafEdge (cs j) e_del ∉ Qj := by
              rw [hdel, mem_treePathEdgeSet_iff_not_reachable hTj _, not_not]
            dsimp only [gB]
            by_cases hm : leafEdge (cs j) e_del ∈ Qj
            · have hnr :
                  ¬(keptGraph (cs j) (fun e' ↦ if e' = e_del then false else F₀ e')).Reachable
                    (endpoints (cs j) e).1 (endpoints (cs j) e).2 := fun h ↦ hr.mp h hm
              simp only [hm, hnr, ↓reduceIte]
            · have hyr :
                  (keptGraph (cs j) (fun e' ↦ if e' = e_del then false else F₀ e')).Reachable
                    (endpoints (cs j) e).1 (endpoints (cs j) e).2 := hr.mpr hm
              simp only [hm, hyr, ↓reduceIte]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
          have hcard_inter : (S.filter fun e_del ↦ leafEdge (cs j) e_del ∈ Qj).card =
              edgeOverlap (cs j) F₀ e := by
            rw [edgeOverlap_of_isTree hTj]
            have himg : (S.filter fun e_del ↦ leafEdge (cs j) e_del ∈ Qj).image (leafEdge (cs j)) =
                Qj ∩ treePathEdgeSet hTj (src (cs j)) (dst (cs j)) := by
              rw [← image_leafEdge_srcDstLeaves hTj]
              ext ed
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, S]
              constructor
              · rintro ⟨a, ⟨haS, haQ⟩, rfl⟩
                exact ⟨haQ, ⟨a, haS, rfl⟩⟩
              · rintro ⟨hedQ, ⟨a, haS, rfl⟩⟩
                exact ⟨a, ⟨haS, hedQ⟩, rfl⟩
            rw [← himg]
            symm
            apply Finset.card_image_of_injOn
            intro a ha b hb heq
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            exact hInj0 ((mem_srcDstLeaves_iff hTj a).mp ha.1).1
              ((mem_srcDstLeaves_iff hTj b).mp hb.1).1 heq
          rw [hcard_inter, div_le_iff₀ hLj_pos]
          have hd_r : (d : ℝ) ≤ (Lj : ℝ) := by exact_mod_cast hd_le_Lj
          nlinarith
        have hcond_C : ∀ F₀ ∈ (constructTree (cs j)).support,
            pmfExpect (parallelChildStep k hk cs j F₀) gC ≤
              (edgeOffPath (cs j) F₀ e : ℝ) + 2 * (edgeOverlap (cs j) F₀ e : ℝ) := by
          intro F₀ hF₀
          obtain ⟨hInj0, hTj, hdist0⟩ := constructTree_support_spec (cs j) F₀ hF₀
          let S := srcDstLeaves (cs j) F₀
          have hS_card : S.card = Lj := by
            rw [card_srcDstLeaves_eq_dist hInj0 hTj, hdist0]
          have hne : S.Nonempty := by
            rw [← Finset.card_pos, hS_card]; exact (cs j).spDist_pos
          rw [parallelChildStep_other k hk cs hjk F₀ hne, pmfExpect_map, pmfExpect_uniformFinsetPMF,
            hS_card]
          let Qj := treePathEdgeSet hTj (endpoints (cs j) e).1 (endpoints (cs j) e).2
          let B : ℕ := edgeOverlap (cs j) F₀ e
          let C : ℕ := edgeOffPath (cs j) F₀ e
          have hB_le_Lj : B ≤ Lj := by
            dsimp only [B]
            rw [edgeOverlap_of_isTree hTj]
            calc (Qj ∩ treePathEdgeSet hTj (src (cs j)) (dst (cs j))).card
                ≤ (treePathEdgeSet hTj (src (cs j)) (dst (cs j))).card :=
                  Finset.card_le_card Finset.inter_subset_right
              _ = Lj := by rw [card_treePathEdgeSet_eq_dist, hdist0]
          have hex_other : ∀ i : Fin k,
              ∃ F_i ∈ ((constructTree (cs i)).bind (parallelChildStep k hk cs i)).support,
                True := by
            intro i
            obtain ⟨x, hx⟩ :=
              ((constructTree (cs i)).bind (parallelChildStep k hk cs i)).support_nonempty
            exact ⟨x, hx, trivial⟩
          choose fs_base hfs_base _ using hex_other
          have hterm : ∀ e_del ∈ S,
              gC (fun e' ↦ if e' = e_del then false else F₀ e') =
                if leafEdge (cs j) e_del ∈ Qj then ((C + (Lj - B) : ℕ) : ℝ)
                else ((B + C : ℕ) : ℝ) := by
            intro e_del he_del
            let F_j' : Leaf (cs j) → Bool := fun e' ↦ if e' = e_del then false else F₀ e'
            let fs : ∀ i : Fin k, Leaf (cs i) → Bool := fun i ↦
              if h : i = j then h ▸ F_j' else fs_base i
            have hfs_j : fs j = F_j' := by simp [fs]
            have hfs_supp : ∀ i : Fin k,
                fs i ∈ ((constructTree (cs i)).bind (parallelChildStep k hk cs i)).support := by
              intro i
              by_cases hi : i = j
              · subst hi
                rw [hfs_j, PMF.mem_support_bind_iff]
                refine ⟨F₀, hF₀, ?_⟩
                rw [parallelChildStep_other k hk cs hjk F₀ hne, PMF.mem_support_map_iff]
                exact ⟨e_del, (mem_support_uniformFinsetPMF S hne e_del).mpr he_del, rfl⟩
              · simp only [fs, hi, ↓reduceDIte]
                exact hfs_base i
            have hm := (hg_match fs hfs_supp).2
            rw [hfs_j] at hm
            rw [← hm]
            have hupd := (parallel_edgeOverlap_and_offPath k hk cs fs hfs_supp).2 j hjk F₀ hF₀
              e_del he_del hfs_j e
            by_cases hq : leafEdge (cs j) e_del ∈ Qj
            · simp only [hq, ↓reduceIte]
              exact_mod_cast (hupd.2 hq).2
            · simp only [hq, ↓reduceIte]
              exact_mod_cast (hupd.1 hq).2
          rw [Finset.sum_congr rfl hterm]
          have hcard_in : (S.filter fun e_del ↦ leafEdge (cs j) e_del ∈ Qj).card = B := by
            dsimp only [B]; rw [edgeOverlap_of_isTree hTj]
            have himg : (S.filter fun e_del ↦ leafEdge (cs j) e_del ∈ Qj).image (leafEdge (cs j)) =
                Qj ∩ treePathEdgeSet hTj (src (cs j)) (dst (cs j)) := by
              rw [← image_leafEdge_srcDstLeaves hTj]
              ext ed
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, S]
              constructor
              · rintro ⟨a, ⟨haS, haQ⟩, rfl⟩; exact ⟨haQ, ⟨a, haS, rfl⟩⟩
              · rintro ⟨hedQ, ⟨a, haS, rfl⟩⟩; exact ⟨a, ⟨haS, hedQ⟩, rfl⟩
            rw [← himg]; symm
            apply Finset.card_image_of_injOn
            intro a ha b hb heq
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            exact hInj0 ((mem_srcDstLeaves_iff hTj a).mp ha.1).1
              ((mem_srcDstLeaves_iff hTj b).mp hb.1).1 heq
          have hcard_out : (S.filter fun e_del ↦ leafEdge (cs j) e_del ∉ Qj).card = Lj - B := by
            have hadd : (S.filter fun e_del ↦ leafEdge (cs j) e_del ∈ Qj).card +
                (S.filter fun e_del ↦ leafEdge (cs j) e_del ∉ Qj).card = S.card := by
              rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
              congr 1
              ext x
              by_cases hx : leafEdge (cs j) x ∈ Qj <;> simp [hx]
            omega
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_in, hcard_out,
            nsmul_eq_mul, nsmul_eq_mul, div_le_iff₀ hLj_pos]
          have hsub_cast : ((Lj - B : ℕ) : ℝ) = (Lj : ℝ) - (B : ℝ) :=
            Nat.cast_sub hB_le_Lj
          push_cast
          rw [hsub_cast]
          have hdiff :
              ((B : ℝ) * ((C : ℝ) + ((Lj : ℝ) - (B : ℝ))) +
                ((Lj : ℝ) - (B : ℝ)) * ((B : ℝ) + (C : ℝ))) =
              ((C : ℝ) + 2 * (B : ℝ)) * (Lj : ℝ) - 2 * (B : ℝ) ^ 2 := by
            ring
          nlinarith [sq_nonneg (B : ℝ)]
        -- Combine conditional expectations via `pmfExpect_depPiPMF_coord` and `pmfExpect_bind`.
        have hB : pmfExpect (constructTree (.parallel k hk cs))
            (fun F ↦ (edgeOverlap (.parallel k hk cs) F ⟨j, e⟩ : ℝ)) ≤ 1 := by
          rw [constructTree_parallel, pmfExpect_map]
          have hcongr :
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ (edgeOverlap (.parallel k hk cs) (fun ⟨i, e'⟩ ↦ fs i e') ⟨j, e⟩ : ℝ)) =
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ gB (fs j)) := by
            apply pmfExpect_congr_support
            intro fs hfs
            rw [mem_support_depPiPMF] at hfs
            exact (hg_match fs hfs).1
          rw [hcongr,
            pmfExpect_depPiPMF_coord
              (fun i ↦ (constructTree (cs i)).bind (parallelChildStep k hk cs i)) j gB,
            pmfExpect_bind]
          exact (pmfExpect_mono_support _ hcond_B).trans hB_ih
        have hC : pmfExpect (constructTree (.parallel k hk cs))
            (fun F ↦ (edgeOffPath (.parallel k hk cs) F ⟨j, e⟩ : ℝ)) ≤
              2 * ((SPTrace.parallel k hk cs).depth : ℝ) := by
          rw [constructTree_parallel, pmfExpect_map]
          have hcongr :
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ (edgeOffPath (.parallel k hk cs) (fun ⟨i, e'⟩ ↦ fs i e') ⟨j, e⟩ : ℝ)) =
              pmfExpect (depPiPMF fun i ↦
                  (constructTree (cs i)).bind (parallelChildStep k hk cs i))
                (fun fs ↦ gC (fs j)) := by
            apply pmfExpect_congr_support
            intro fs hfs
            rw [mem_support_depPiPMF] at hfs
            exact (hg_match fs hfs).2
          rw [hcongr,
            pmfExpect_depPiPMF_coord
              (fun i ↦ (constructTree (cs i)).bind (parallelChildStep k hk cs i)) j gC,
            pmfExpect_bind]
          have hmono := pmfExpect_mono_support (constructTree (cs j)) hcond_C
          rw [pmfExpect_add, pmfExpect_const_mul] at hmono
          have hdepth : ((cs j).depth : ℝ) + 1 ≤ ((SPTrace.parallel k hk cs).depth : ℝ) := by
            exact_mod_cast SPTrace.depth_le_parallel k hk cs j
          linarith
        exact ⟨hB, hC⟩

/-- **Section 5 Theorem (`main.tex:715-760`)**: When Emek and Peleg's algorithm `Construct_Tree` is
invoked on a series-parallel graph with composition trace `T` of depth `m = T.depth`, every leaf
edge `e = (u, v)` has expected tree distance at most `2 m + 1` (and hence at most `2 m + 2`). -/
theorem constructTree_expected_edge_dist_le (T : SPTrace) (e : Leaf T) :
    pmfExpect (constructTree T)
      (fun F ↦ ((keptGraph T F).dist (endpoints T e).1 (endpoints T e).2 : ℝ)) ≤
        2 * (T.depth : ℝ) + 2 := by
  obtain ⟨hB, hC⟩ := constructTree_expected_overlap_and_offPath T e
  have hcongr :
      pmfExpect (constructTree T)
        (fun F ↦ ((keptGraph T F).dist (endpoints T e).1 (endpoints T e).2 : ℝ)) =
      pmfExpect (constructTree T)
        (fun F ↦ (edgeOverlap T F e : ℝ) + (edgeOffPath T F e : ℝ)) := by
    apply pmfExpect_congr_support
    intro F hF
    have hTree := constructTree_isTree T hF
    exact_mod_cast (edgeOverlap_add_edgeOffPath hTree e).symm
  rw [hcongr, pmfExpect_add]
  linarith

/-- **Vertex-Pair Expected Distortion Corollary (`main.tex:759`)**: For every series-parallel
composition trace `T` of depth `m = T.depth` and every pair of vertices `u, v : SPVertex T`, the
expected distance in `constructTree T` is at most `(2 m + 2) · dist_G(u, v)`. -/
theorem constructTree_expected_dist_le (T : SPTrace) (u v : SPVertex T) :
    pmfExpect (constructTree T) (fun F ↦ ((keptGraph T F).dist u v : ℝ)) ≤
      (2 * (T.depth : ℝ) + 2) * ((baseGraph T).dist u v : ℝ) := by
  obtain ⟨F₀, hF₀⟩ := (constructTree T).support_nonempty
  have hbase_conn : (baseGraph T).Connected :=
    (constructTree_isTree T hF₀).connected.mono (keptGraph_le_baseGraph T F₀)
  obtain ⟨w, hw⟩ := hbase_conn.exists_walk_length_eq_dist u v
  rw [← hw]
  clear hw
  induction w with
  | @nil a =>
    have hzero : pmfExpect (constructTree T) (fun F ↦ ((keptGraph T F).dist a a : ℝ)) = 0 := by
      simp [pmfExpect_eq_sum]
    rw [hzero]
    simp
  | @cons a b c hab q ih =>
    have hedge : pmfExpect (constructTree T) (fun F ↦ ((keptGraph T F).dist a b : ℝ)) ≤
        2 * (T.depth : ℝ) + 2 := by
      obtain ⟨e, he⟩ := (baseGraph_adj T a b).mp hab
      rw [leafEdge_eq] at he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        exact constructTree_expected_edge_dist_le T e
      · rw [← h1, ← h2]
        have hsymm :
            pmfExpect (constructTree T)
              (fun F ↦ ((keptGraph T F).dist (endpoints T e).2 (endpoints T e).1 : ℝ)) =
            pmfExpect (constructTree T)
              (fun F ↦ ((keptGraph T F).dist (endpoints T e).1 (endpoints T e).2 : ℝ)) := by
          apply pmfExpect_congr_support
          intro F _
          rw [SimpleGraph.dist_comm]
        rw [hsymm]
        exact constructTree_expected_edge_dist_le T e
    have htri : pmfExpect (constructTree T) (fun F ↦ ((keptGraph T F).dist a c : ℝ)) ≤
        pmfExpect (constructTree T) (fun F ↦ ((keptGraph T F).dist a b : ℝ)) +
        pmfExpect (constructTree T) (fun F ↦ ((keptGraph T F).dist b c : ℝ)) := by
      rw [← pmfExpect_add]
      apply pmfExpect_mono_support
      intro F hF
      have hconn := (constructTree_isTree T hF).connected
      have h1 := SimpleGraph.Connected.dist_triangle hconn (u := a) (v := b) (w := c)
      exact_mod_cast h1
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Non-Vacuity Witness for Section 5**: A concrete alternating depth-2 series-parallel graph
consisting of two parallel paths of length 3 (6 vertices, 6 leaf edges, `spDist = 3`) satisfies
both the algorithmic expected-distortion theorem and the algebraic Emek–Peleg parameter bound. -/
theorem seriesParallel_theorem_nonvacuous :
    ∃ (T : SPTrace) (e : Leaf T),
      T.depth = 2 ∧
      T.IsAlternating ∧
      T.spDist = 3 ∧
      pmfExpect (constructTree T)
        (fun F ↦ ((keptGraph T F).dist (endpoints T e).1 (endpoints T e).2 : ℝ)) ≤ 6 := by
  have hleaf : ∀ U : SPTrace, Nonempty (Leaf U) := by
    intro U
    induction U with
    | edge => exact ⟨()⟩
    | series k hk cs ih =>
        obtain ⟨e₀⟩ := ih ⟨0, by omega⟩
        exact ⟨⟨⟨0, by omega⟩, e₀⟩⟩
    | parallel k hk cs ih =>
        obtain ⟨e₀⟩ := ih ⟨0, by omega⟩
        exact ⟨⟨⟨0, by omega⟩, e₀⟩⟩
  let T : SPTrace := parallelPathsTrace 2 le_rfl (fun _ ↦ 3) (fun _ ↦ by omega)
  obtain ⟨e⟩ := hleaf T
  have hdepths := concrete_spTrace_depths 2 le_rfl (fun _ ↦ 3) (fun _ ↦ by omega)
  have hdepth2 : T.depth = 2 := hdepths.2.2.2.1
  have halt : T.IsAlternating := hdepths.2.2.2.2
  have hdist : T.spDist = 3 := parallelPathsTrace_spDist_const 2 3 le_rfl (by omega)
  have hbound := constructTree_expected_edge_dist_le T e
  rw [hdepth2] at hbound
  norm_num at hbound
  exact ⟨T, e, hdepth2, halt, hdist, hbound⟩

end MainExpectedDistortionTheorem

end Papers.arxiv_2505_21433
