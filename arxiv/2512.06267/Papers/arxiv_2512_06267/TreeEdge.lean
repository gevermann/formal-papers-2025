module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seomgeun Shim, "Impartial Avoidance Games
   on Convex Geometries", arXiv:2512.06267 (v1), https://arxiv.org/abs/2512.06267v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06267.SignatureFormula
public import Papers.arxiv_2512_06267.ExtremePoints
public import PaperLib.Combinatorics.GraphConvexity.TreeEdge
public import PaperLib.Combinatorics.GraphConvexity.AvoidanceGame
import Mathlib.Tactic.FinCases

/-!
# Edge Geometry on Trees and Spectrum Conjecture

Formalizes the edge-geometry classification for impartial avoidance games on trees together with
the general spectrum conjecture and its small-parameter realizations from Seomgeun Shim,
*"Impartial Avoidance Games on Convex Geometries"* (`arXiv:2512.06267v1`).
-/

public section

namespace Papers.arxiv_2512_06267

open Set

section Helpers

private lemma isTree_of_fin_rooted {n : ℕ} [NeZero n] (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hreach : ∀ v : Fin n, T.Reachable 0 v)
    (hcard : T.edgeFinset.card + 1 = n) : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    ← Set.toFinset_card, Nat.card_fin]
  exact ⟨{ preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨0⟩ }, hcard⟩

private lemma mem_treeEdgeConvexity_of_reachable_root {V : Type*} {T : SimpleGraph V}
    {K : Set ↥T.edgeSet} (r : V) (hr : r ∈ SimpleGraph.edgeIncVerts K)
    (hreach : ∀ v (hv : v ∈ SimpleGraph.edgeIncVerts K),
      (T.edgeInducedGraph K).Reachable ⟨r, hr⟩ ⟨v, hv⟩) :
    K ∈ T.treeEdgeConvexity := by
  rw [SimpleGraph.mem_treeEdgeConvexity_iff]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  exact (hreach u hu).symm.trans (hreach v hv)

private def sym2All {V : Type*} (p : V → Bool) (s : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ p u && p v, fun _ _ ↦ Bool.and_comm _ _⟩ s

private lemma sym2All_iff {V : Type*} (p : V → Bool) (s : Sym2 V) :
    sym2All p s = true ↔ ∀ v ∈ s, p v = true := by
  induction s using Sym2.ind with
  | _ a b => simp [sym2All, Sym2.mem_iff]

private lemma sym2All_beq_iff {V : Type*} [BEq V] [LawfulBEq V] (g : V → V) (r : V) (s : Sym2 V) :
    sym2All (fun v ↦ g v == g r) s = true ↔ ∀ v ∈ s, g v = g r := by
  simp [sym2All_iff]

private lemma reachable_of_mem_edge {V : Type*} {T : SimpleGraph V} {K : Set ↥T.edgeSet}
    {e : ↥T.edgeSet} (he : e ∈ K) {u v : V} (hu : u ∈ e.1) (hv : v ∈ e.1)
    (huK : u ∈ SimpleGraph.edgeIncVerts K) (hvK : v ∈ SimpleGraph.edgeIncVerts K) :
    (T.edgeInducedGraph K).Reachable ⟨u, huK⟩ ⟨v, hvK⟩ := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (SimpleGraph.edgeInducedGraph_adj.mpr ⟨_, he, rfl⟩)
    · exact SimpleGraph.Adj.reachable (SimpleGraph.edgeInducedGraph_adj.mpr ⟨_, he, Sym2.eq_swap⟩)
    · exact .refl _

private lemma mem_treeEdgeConvexity_of_central_edge {V : Type*} {T : SimpleGraph V}
    {K : Set ↥T.edgeSet} (e₀ : ↥T.edgeSet) (he₀ : e₀ ∈ K) (r : V) (hr : r ∈ e₀.1)
    (hstar : ∀ e ∈ K, ∃ v, v ∈ e₀.1 ∧ v ∈ e.1) : K ∈ T.treeEdgeConvexity := by
  have hrK : r ∈ SimpleGraph.edgeIncVerts K :=
    SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨e₀, he₀, hr⟩
  refine mem_treeEdgeConvexity_of_reachable_root r hrK fun z hz ↦ ?_
  obtain ⟨e, heK, hze⟩ := SimpleGraph.mem_edgeIncVerts_iff.mp hz
  obtain ⟨v, hve₀, hve⟩ := hstar e heK
  have hvK : v ∈ SimpleGraph.edgeIncVerts K :=
    SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨e₀, he₀, hve₀⟩
  exact (reachable_of_mem_edge he₀ hr hve₀ hrK hvK).trans
    (reachable_of_mem_edge heK hve hze hvK hz)

private lemma notMem_treeEdgeConvexity_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {K : Set ↥T.edgeSet} {u v : V} (hadj : T.Adj u v)
    (hu : u ∈ SimpleGraph.edgeIncVerts K) (hv : v ∈ SimpleGraph.edgeIncVerts K)
    (hnot : s(u, v) ∉ Subtype.val '' K) : K ∉ T.treeEdgeConvexity := by
  intro hK
  have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (fun hmem ↦ hadj.ne (by simpa using hmem))
  exact hnot (hT.edges_subset_of_mem_treeEdgeConvexity hK hu hv hp s(u, v) (by simp))

private lemma exists_endpoints_deleteEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (w : ↥T.edgeSet) :
    ∃ a b : V, w.1 = s(a, b) ∧
      (T.deleteEdges {w.1}).connectedComponentMk a ≠
        (T.deleteEdges {w.1}).connectedComponentMk b ∧
      ∀ c : (T.deleteEdges {w.1}).ConnectedComponent,
        c = (T.deleteEdges {w.1}).connectedComponentMk a ∨
        c = (T.deleteEdges {w.1}).connectedComponentMk b := by
  rcases w with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl, hT.connectedComponentMk_ne_of_adj hs,
      hT.eq_connectedComponentMk_or_of_adj hs⟩

private lemma reachable_deleteEdge_bool_eq {V : Type*} {T : SimpleGraph V}
    (e₀ : Sym2 V) (f : V → Bool)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ e₀ → f u = f v)
    {u v : V} (h : (T.deleteEdges {e₀}).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
    exact (hf _ _ hadj.1 hadj.2).trans ih

private lemma treeEdgeComponent_eq_of_bool_left {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hadj : T.Adj a b) (f : V → Bool)
    (ha : f a = true) (hb : f b = false)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ s(a, b) → f u = f v) :
    let w : ↥T.edgeSet := ⟨s(a, b), hadj⟩
    T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk a) =
      {e : ↥T.edgeSet | ∀ v ∈ e.1, f v = true} := by
  intro w
  have hcc : ∀ v : V, (T.deleteEdges {s(a, b)}).connectedComponentMk v =
      (T.deleteEdges {s(a, b)}).connectedComponentMk a ↔ f v = true := fun v ↦
    ⟨fun h ↦ ha ▸ reachable_deleteEdge_bool_eq s(a, b) f hf
        (SimpleGraph.ConnectedComponent.eq.mp h),
     fun hv ↦ (hT.eq_connectedComponentMk_or_of_adj hadj _).resolve_right fun hvb ↦
       Bool.false_ne_true (hb ▸ hv ▸ reachable_deleteEdge_bool_eq s(a, b) f hf
         (SimpleGraph.ConnectedComponent.eq.mp hvb)).symm⟩
  ext e; rw [SimpleGraph.mem_treeEdgeComponent_iff]; dsimp only [w]
  simp only [Set.mem_ofPred_eq, hcc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hew ↦
    Bool.false_ne_true (hb ▸ h b (hew ▸ by simp)), h⟩⟩

private lemma treeEdgeComponent_eq_of_bool {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hadj : T.Adj a b) (f : V → Bool)
    (ha : f a = true) (hb : f b = false)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ s(a, b) → f u = f v) :
    let w : ↥T.edgeSet := ⟨s(a, b), hadj⟩
    T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk a) =
        {e : ↥T.edgeSet | ∀ v ∈ e.1, f v = true} ∧
      T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk b) =
        {e : ↥T.edgeSet | ∀ v ∈ e.1, f v = false} := by
  refine ⟨treeEdgeComponent_eq_of_bool_left hT hadj f ha hb hf, ?_⟩
  have h2 := treeEdgeComponent_eq_of_bool_left hT hadj.symm (fun v ↦ !f v)
    (by simp [hb]) (by simp [ha]) (fun u v huv hne ↦ congrArg Bool.not
      (hf u v huv (fun h ↦ hne (h.trans Sym2.eq_swap))))
  have heq : (⟨s(b, a), hadj.symm⟩ : ↥T.edgeSet) = ⟨s(a, b), hadj⟩ := Subtype.ext Sym2.eq_swap
  rw [heq] at h2; simpa only [Bool.not_eq_true'] using h2

private lemma sdiff_treeEdgeComponent_eq_of_bool {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hadj : T.Adj a b) (f : V → Bool)
    (ha : f a = true) (hb : f b = false)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ s(a, b) → f u = f v) :
    let w : ↥T.edgeSet := ⟨s(a, b), hadj⟩
    Set.univ \ T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk a) =
      insert w {e : ↥T.edgeSet | ∀ v ∈ e.1, f v = false} := by
  intro w; rw [(treeEdgeComponent_eq_of_bool hT hadj f ha hb hf).1]
  ext e; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, true_and, Set.mem_insert_iff]
  by_cases hew : e = w
  · subst hew; exact ⟨fun _ ↦ Or.inl rfl, fun _ h ↦ Bool.false_ne_true (hb ▸ h b (by simp [w]))⟩
  · rcases e with ⟨s, hs⟩; induction s using Sym2.ind with
    | _ x y =>
      have hxy : f x = f y := hf x y hs (fun h ↦ hew (Subtype.ext h))
      simp only [hew, false_or, Sym2.mem_iff, forall_eq_or_imp, forall_eq, hxy, and_self]
      cases f y <;> decide

private lemma treeDeletedEdgesComponents_singleton_of_bool {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hadj : T.Adj a b) (f : V → Bool)
    (ha : f a = true) (hb : f b = false)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ s(a, b) → f u = f v) :
    let w : ↥T.edgeSet := ⟨s(a, b), hadj⟩
    let Ea : Set ↥T.edgeSet := {e | ∀ v ∈ e.1, f v = true}
    let Eb : Set ↥T.edgeSet := {e | ∀ v ∈ e.1, f v = false}
    T.treeDeletedEdgesComponents {w} =
      ({E | E = Ea ∧ Ea.Nonempty} ∪ {E | E = Eb ∧ Eb.Nonempty}) := by
  intro w Ea Eb
  obtain ⟨hEa, hEb⟩ := treeEdgeComponent_eq_of_bool hT hadj f ha hb hf
  change T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk a) = Ea at hEa
  change T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk b) = Eb at hEb
  ext E; rw [SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hEne, c, rfl⟩
    rcases hT.eq_connectedComponentMk_or_of_adj hadj c with rfl | rfl
    · exact Or.inl ⟨hEa, hEa ▸ hEne⟩
    · exact Or.inr ⟨hEb, hEb ▸ hEne⟩
  · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
    · exact ⟨hne, _, hEa.symm⟩
    · exact ⟨hne, _, hEb.symm⟩

private lemma prod_card_filter_eq_ncard {α : Type*} (S : Set α) (B : Finset α)
    (hB : (B : Set α) = S) (f : α → ℕ)
    [DecidablePred fun x ↦ f x = 0] [DecidablePred fun x ↦ f x = 1] :
    ({x ∈ S | f x = 0}.ncard, {x ∈ S | f x = 1}.ncard) =
      ((B.filter fun x ↦ f x = 0).card, (B.filter fun x ↦ f x = 1).card) := by
  classical
  subst hB; simp only [← Set.ncard_coe_finset]
  congr 2 <;> ext x <;> simp

private lemma pty_singleton {α : Type*} (a : α) : pty ({a} : Set α) = 1 := by
  rw [pty_def, Set.ncard_singleton]

private lemma pty_pair {α : Type*} {a b : α} (hab : a ≠ b) : pty ({a, b} : Set α) = 0 := by
  rw [pty_def, Set.ncard_insert_of_notMem (by simp [hab]), Set.ncard_singleton]

private lemma sep_singleton_of_pos {α : Type*} (a : α) (P : α → Prop) (h : P a) :
    {x ∈ ({a} : Set α) | P x} = {a} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, hx ▸ h⟩⟩

private lemma sep_singleton_of_neg {α : Type*} (a : α) (P : α → Prop) (h : ¬ P a) :
    {x ∈ ({a} : Set α) | P x} = ∅ := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl, hx⟩; exact h hx

private lemma ncard_filter_pair {α : Type*} {a b : α} (P : α → Prop) (ha : P a) (hb : ¬ P b) :
    {x ∈ ({a, b} : Set α) | P x}.ncard = 1 := by
  have h : ({x ∈ ({a, b} : Set α) | P x} : Set α) = {a} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [rfl, absurd h hb],
      by rintro rfl; exact ⟨Or.inl rfl, ha⟩⟩
  rw [h, Set.ncard_singleton]

private lemma ncard_filter_four {α : Type*} {a b c d : α} (hab : a ≠ b)
    (P : α → Prop) (ha : P a) (hb : P b) (hc : ¬ P c) (hd : ¬ P d) :
    {x ∈ ({a, b, c, d} : Set α) | P x}.ncard = 2 := by
  have h : ({x ∈ ({a, b, c, d} : Set α) | P x} : Set α) = {a, b} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, h⟩
              exacts [Or.inl rfl, Or.inr rfl, absurd h hc, absurd h hd],
      by rintro (rfl | rfl); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr (Or.inl rfl), hb⟩]⟩
  rw [h, Set.ncard_insert_of_notMem (by simp [hab]), Set.ncard_singleton]

private lemma union_singleton_comp_eq {α : Type*} (Ea Eb : Set α)
    (hEa : Ea.Nonempty) (hEb : Eb.Nonempty) :
    ({E : Set α | E = Ea ∧ Ea.Nonempty} ∪ {E | E = Eb ∧ Eb.Nonempty}) = {Ea, Eb} := by
  ext E; simp only [Set.mem_union, Set.mem_ofPred_eq, hEa, hEb, and_true, Set.mem_insert_iff,
    Set.mem_singleton_iff]

private def pathEdge (n i : ℕ) (hi : i + 1 < n) : ↥(SimpleGraph.pathGraph n).edgeSet :=
  ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩

private lemma pathEdge_inj_iff {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) :
    pathEdge n i hi = pathEdge n j hj ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hv := congrArg Subtype.val h
  simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at hv; omega

private lemma exists_eq_pathEdge {n : ℕ} (e : ↥(SimpleGraph.pathGraph n).edgeSet) :
    ∃ (i : ℕ) (hi : i + 1 < n), e = pathEdge n i hi := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hs
    rcases hs with h | h
    · exact ⟨u.1, by omega, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext h.symm⟩))⟩
    · exact ⟨v.1, by omega, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h.symm, Fin.ext rfl⟩))⟩

private lemma mem_pathEdge_iff {n i : ℕ} (hi : i + 1 < n) {v : Fin n} :
    v ∈ (pathEdge n i hi).1 ↔ v.1 = i ∨ v.1 = i + 1 := by
  simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff]

private lemma mem_pathEdge_le {n i : ℕ} (hi : i + 1 < n) {v : Fin n}
    (hv : v ∈ (pathEdge n i hi).1) : v.1 ≤ i + 1 := by
  rcases mem_pathEdge_iff hi |>.mp hv with h | h <;> omega

private lemma mem_pathEdge_ge {n i : ℕ} (hi : i + 1 < n) {v : Fin n}
    (hv : v ∈ (pathEdge n i hi).1) : i ≤ v.1 := by
  rcases mem_pathEdge_iff hi |>.mp hv with h | h <;> omega

private lemma forall_mem_pathEdge_le {n i k : ℕ} (hi : i + 1 < n) :
    (∀ v ∈ (pathEdge n i hi).1, v.1 ≤ k) ↔ i + 1 ≤ k :=
  ⟨fun h ↦ h ⟨i + 1, hi⟩ (by simp [pathEdge]), fun h _ hv ↦ (mem_pathEdge_le hi hv).trans h⟩

private lemma forall_mem_pathEdge_ge {n i k : ℕ} (hi : i + 1 < n) :
    (∀ v ∈ (pathEdge n i hi).1, k ≤ v.1) ↔ k ≤ i :=
  ⟨fun h ↦ h ⟨i, by omega⟩ (by simp [pathEdge]), fun h _ hv ↦ h.trans (mem_pathEdge_ge hi hv)⟩

private lemma pathGraph_filter_le_zero (n : ℕ) :
    ({e : ↥(SimpleGraph.pathGraph n).edgeSet | ∀ v ∈ e.1, v.1 ≤ 0} : Set _) = ∅ := by
  ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
  dsimp only [Set.mem_ofPred_eq]; rw [forall_mem_pathEdge_le]; simp

private lemma pathGraph_filter_ge_last (n : ℕ) :
    ({e : ↥(SimpleGraph.pathGraph (n + 1)).edgeSet | ∀ v ∈ e.1, n ≤ v.1} : Set _) = ∅ := by
  ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
  dsimp only [Set.mem_ofPred_eq]; rw [forall_mem_pathEdge_ge]; simp; omega

private lemma pathGraph_cut_bool_adj {n : ℕ} (k : ℕ) (hk : k + 1 < n) (u v : Fin n)
    (huv : (SimpleGraph.pathGraph n).Adj u v)
    (hne : s(u, v) ≠ (pathEdge n k hk).1) :
    decide (u.1 ≤ k) = decide (v.1 ≤ k) := by
  rw [SimpleGraph.pathGraph_adj] at huv
  have hne' : ¬ ((u.1 = k ∧ v.1 = k + 1) ∨ (u.1 = k + 1 ∧ v.1 = k)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))
    · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩))
  by_cases hu : u.1 ≤ k <;> by_cases hv : v.1 ≤ k <;>
    simp only [hu, hv, decide_true, decide_false] <;> omega

private lemma pathGraph_deletedEdges_cut_set {n : ℕ} (hT : (SimpleGraph.pathGraph n).IsTree)
    (k : ℕ) (hk : k + 1 < n) (Ea Eb : Set ↥(SimpleGraph.pathGraph n).edgeSet)
    (hEa : ({e : ↥(SimpleGraph.pathGraph n).edgeSet | ∀ v ∈ e.1, v.1 ≤ k} : Set _) = Ea)
    (hEb : ({e : ↥(SimpleGraph.pathGraph n).edgeSet | ∀ v ∈ e.1, k + 1 ≤ v.1} : Set _) = Eb) :
    (SimpleGraph.pathGraph n).treeDeletedEdgesComponents {pathEdge n k hk} =
      ({E | E = Ea ∧ Ea.Nonempty} ∪ {E | E = Eb ∧ Eb.Nonempty}) := by
  have h := treeDeletedEdgesComponents_singleton_of_bool hT (pathEdge n k hk).2
    (fun v : Fin n ↦ decide (v.1 ≤ k)) (by simp) (by simp) (pathGraph_cut_bool_adj k hk)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le, Nat.lt_iff_add_one_le] at h
  rwa [hEa, hEb] at h

end Helpers

section Definition35AndExample36

/-- For a tree `T` and an edge subset `W : Set ↥T.edgeSet`, the family `L(W)` of connected edge
components of `T \ W` (`SimpleGraph.treeDeletedEdgesComponents T W`). -/
abbrev def35_deletedEdgesComponents {V : Type*} (T : SimpleGraph V) (W : Set ↥T.edgeSet) :
    Set (Set ↥T.edgeSet) :=
  T.treeDeletedEdgesComponents W

private def ex36EdgeFinset : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(0, 5), s(5, 6), s(6, 7), s(6, 8), s(5, 9)}

/-- Ten-vertex tree graph on `Fin 10` (vertices `0` through `9`) with edges
`A=(0,1), B=(1,2), C=(2,3), D=(2,4), E=(0,5), F=(5,6), G=(6,7), H=(6,8), I=(5,9)`. -/
def example36Tree : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) ∈ ex36EdgeFinset
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance : DecidableRel example36Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ ex36EdgeFinset))

/-- The ten-vertex graph `example36Tree` is a tree. -/
theorem isTree_example36Tree : example36Tree.IsTree := by
  refine isTree_of_fin_rooted example36Tree (fun v ↦ ?_) (by decide)
  have h01 : example36Tree.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h12 : example36Tree.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
  have h05 : example36Tree.Reachable 0 5 := SimpleGraph.Adj.reachable (by decide)
  have h56 : example36Tree.Reachable 5 6 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v <;> first
    | exact .refl 0 | exact h01 | exact h01.trans h12
    | exact (h01.trans h12).trans (SimpleGraph.Adj.reachable (by decide))
    | exact h05 | exact h05.trans h56
    | exact (h05.trans h56).trans (SimpleGraph.Adj.reachable (by decide))
    | exact h05.trans (SimpleGraph.Adj.reachable (by decide))

/-- Edge `A = (0, 1)` of `example36Tree`. -/
def ex36A : ↥example36Tree.edgeSet := ⟨s(0, 1), by decide⟩
/-- Edge `B = (1, 2)` of `example36Tree`. -/
def ex36B : ↥example36Tree.edgeSet := ⟨s(1, 2), by decide⟩
/-- Edge `C = (2, 3)` of `example36Tree`. -/
def ex36C : ↥example36Tree.edgeSet := ⟨s(2, 3), by decide⟩
/-- Edge `D = (2, 4)` of `example36Tree`. -/
def ex36D : ↥example36Tree.edgeSet := ⟨s(2, 4), by decide⟩
/-- Edge `E = (0, 5)` of `example36Tree`. -/
def ex36E : ↥example36Tree.edgeSet := ⟨s(0, 5), by decide⟩
/-- Edge `F = (5, 6)` of `example36Tree`. -/
def ex36F : ↥example36Tree.edgeSet := ⟨s(5, 6), by decide⟩
/-- Edge `G = (6, 7)` of `example36Tree`. -/
def ex36G : ↥example36Tree.edgeSet := ⟨s(6, 7), by decide⟩
/-- Edge `H = (6, 8)` of `example36Tree`. -/
def ex36H : ↥example36Tree.edgeSet := ⟨s(6, 8), by decide⟩
/-- Edge `I = (5, 9)` of `example36Tree`. -/
def ex36I : ↥example36Tree.edgeSet := ⟨s(5, 9), by decide⟩

private def ex36AllEdges : Finset ↥example36Tree.edgeSet :=
  {ex36A, ex36B, ex36C, ex36D, ex36E, ex36F, ex36G, ex36H, ex36I}

private lemma ex36_mem_all (e : ↥example36Tree.edgeSet) : e ∈ ex36AllEdges := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    change s(u, v) ∈ ex36EdgeFinset at hs
    simp only [ex36AllEdges, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      ex36A, ex36B, ex36C, ex36D, ex36E, ex36F, ex36G, ex36H, ex36I]
    revert u v hs; decide

/-- The edge set `{A, B, C, D}` forms a connected subtree and hence belongs to
`example36Tree.treeEdgeConvexity`. -/
theorem example36_convex_left :
    ({ex36A, ex36B, ex36C, ex36D} : Set ↥example36Tree.edgeSet) ∈
      example36Tree.treeEdgeConvexity := by
  refine mem_treeEdgeConvexity_of_central_edge ex36B (by simp) 1 (by decide) fun e he ↦ ?_
  rcases he with rfl | rfl | rfl | rfl <;>
    first | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

/-- The edge set `{A, E, I, F}` forms a connected subtree and hence belongs to
`example36Tree.treeEdgeConvexity`. -/
theorem example36_convex_right :
    ({ex36A, ex36E, ex36I, ex36F} : Set ↥example36Tree.edgeSet) ∈
      example36Tree.treeEdgeConvexity := by
  refine mem_treeEdgeConvexity_of_central_edge ex36E (by simp) 0 (by decide) fun e he ↦ ?_
  rcases he with rfl | rfl | rfl | rfl <;>
    first | exact ⟨0, by decide, by decide⟩ | exact ⟨5, by decide, by decide⟩

/-- The disconnected edge set `{B, E, G}` does not belong to `example36Tree.treeEdgeConvexity`. -/
theorem example36_not_convex_BEG :
    ({ex36B, ex36E, ex36G} : Set ↥example36Tree.edgeSet) ∉ example36Tree.treeEdgeConvexity := by
  refine notMem_treeEdgeConvexity_of_adj isTree_example36Tree (u := 1) (v := 0) (by decide)
    (SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨ex36B, by simp, by decide⟩)
    (SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨ex36E, by simp, by decide⟩) ?_
  rintro ⟨e, he, h⟩; rcases he with rfl | rfl | rfl <;> simp [ex36B, ex36E, ex36G] at h

/-- The disconnected edge set `{A, F, G}` does not belong to `example36Tree.treeEdgeConvexity`. -/
theorem example36_not_convex_AFG :
    ({ex36A, ex36F, ex36G} : Set ↥example36Tree.edgeSet) ∉ example36Tree.treeEdgeConvexity := by
  refine notMem_treeEdgeConvexity_of_adj isTree_example36Tree (u := 0) (v := 5) (by decide)
    (SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨ex36A, by simp, by decide⟩)
    (SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨ex36F, by simp, by decide⟩) ?_
  rintro ⟨e, he, h⟩; rcases he with rfl | rfl | rfl <;> simp [ex36A, ex36F, ex36G] at h

/-- Deleting edge `A` from `example36Tree` produces the two connected edge components
`{B, C, D}` and `{E, F, G, H, I}`. -/
theorem example36_deletedEdgesComponents_A :
    example36Tree.treeDeletedEdgesComponents {ex36A} =
      {{ex36B, ex36C, ex36D}, {ex36E, ex36F, ex36G, ex36H, ex36I}} := by
  let f : Fin 10 → Bool := fun v ↦ v == 1 || v == 2 || v == 3 || v == 4
  have h := treeDeletedEdgesComponents_singleton_of_bool isTree_example36Tree
    (a := 1) (b := 0) (by decide) f (by decide) (by decide) (by decide)
  rw [(Subtype.ext Sym2.eq_swap : (⟨s(1, 0), by decide⟩ : ↥example36Tree.edgeSet) = ex36A)] at h
  have hEa : ({e : ↥example36Tree.edgeSet | ∀ v ∈ e.1, f v = true} : Set _) =
      ({ex36B, ex36C, ex36D} : Finset _) := by
    ext e
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, ← sym2All_iff] using
      (by decide : ∀ x ∈ ex36AllEdges,
        sym2All f x.1 = true ↔ x ∈ ({ex36B, ex36C, ex36D} : Finset _)) e (ex36_mem_all e)
  have hEb : ({e : ↥example36Tree.edgeSet | ∀ v ∈ e.1, f v = false} : Set _) =
      ({ex36E, ex36F, ex36G, ex36H, ex36I} : Finset _) := by
    ext e
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, ← Bool.not_eq_true', ← sym2All_iff] using
      (by decide : ∀ x ∈ ex36AllEdges,
        sym2All (fun v ↦ !f v) x.1 = true ↔
          x ∈ ({ex36E, ex36F, ex36G, ex36H, ex36I} : Finset _)) e (ex36_mem_all e)
  rw [h, hEa, hEb]
  simpa using union_singleton_comp_eq ({ex36B, ex36C, ex36D} : Set ↥example36Tree.edgeSet)
    {ex36E, ex36F, ex36G, ex36H, ex36I} ⟨ex36B, by simp⟩ ⟨ex36E, by simp⟩

private def ex36RepBAEF (v : Fin 10) : Fin 10 :=
  if v = 3 ∨ v = 4 then 2 else if v = 9 then 5 else if v = 7 ∨ v = 8 then 6 else v

/-- Deleting `{B, A, E, F}` from `example36Tree` produces the three connected edge components
`{C, D}`, `{I}`, and `{G, H}`. -/
theorem example36_deletedEdgesComponents_BAEF :
    example36Tree.treeDeletedEdgesComponents {ex36B, ex36A, ex36E, ex36F} =
      {{ex36C, ex36D}, {ex36I}, {ex36G, ex36H}} := by
  let Wf : Finset ↥example36Tree.edgeSet := {ex36B, ex36A, ex36E, ex36F}
  rw [show ({ex36B, ex36A, ex36E, ex36F} : Set ↥example36Tree.edgeSet) = Wf by simp [Wf]]
  let G' := example36Tree.deleteEdges (Subtype.val '' (Wf : Set ↥example36Tree.edgeSet))
  have hadj_iff : ∀ u v : Fin 10, G'.Adj u v ↔
      example36Tree.Adj u v ∧
        ¬ (s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(5, 6)) := by
    intro u v; rw [SimpleGraph.deleteEdges_adj]
    simp [Wf, ex36A, ex36B, ex36E, ex36F, or_assoc]
  have hreach_rep : ∀ v : Fin 10, G'.Reachable v (ex36RepBAEF v) := fun v ↦ by
    fin_cases v <;>
      first | exact .refl _ |
        exact SimpleGraph.Adj.reachable ((hadj_iff _ _).mpr ⟨by decide, by decide⟩)
  have hadj_rep : ∀ a b : Fin 10, example36Tree.Adj a b →
      ¬ (s(a, b) = s(1, 2) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 5) ∨ s(a, b) = s(5, 6)) →
      ex36RepBAEF a = ex36RepBAEF b := by decide
  have hreach_eq : ∀ {u v : Fin 10}, G'.Reachable u v → ex36RepBAEF u = ex36RepBAEF v := by
    intro u v h; obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      obtain ⟨h1, h2⟩ := (hadj_iff x y).mp hadj; exact (hadj_rep x y h1 h2).trans ih
  have hmk_eq : ∀ u v : Fin 10, G'.connectedComponentMk u = G'.connectedComponentMk v ↔
      ex36RepBAEF u = ex36RepBAEF v := fun u v ↦
    ⟨fun h ↦ hreach_eq (SimpleGraph.ConnectedComponent.eq.mp h), fun h ↦
      SimpleGraph.ConnectedComponent.eq.mpr ((hreach_rep u).trans (h ▸ (hreach_rep v).symm))⟩
  have mk_comp : ∀ (r : Fin 10) (E : Finset ↥example36Tree.edgeSet), E.Nonempty →
      (∀ e ∈ ex36AllEdges,
        e ∈ E ↔ e ∉ Wf ∧ sym2All (fun v ↦ ex36RepBAEF v == ex36RepBAEF r) e.1) →
      (E : Set ↥example36Tree.edgeSet) ∈
        example36Tree.treeDeletedEdgesComponents (Wf : Set ↥example36Tree.edgeSet) := by
    intro r E hne hE
    rw [SimpleGraph.mem_treeDeletedEdgesComponents_iff]
    refine ⟨hne, G'.connectedComponentMk r, ?_⟩
    ext e
    change e ∈ (E : Set _) ↔
      e ∉ (Wf : Set _) ∧ ∀ v ∈ e.1, G'.connectedComponentMk v = G'.connectedComponentMk r
    simp_rw [hmk_eq _ r, ← sym2All_beq_iff ex36RepBAEF r e.1]
    exact hE e (ex36_mem_all e)
  have hCD : ({ex36C, ex36D} : Set ↥example36Tree.edgeSet) ∈
      example36Tree.treeDeletedEdgesComponents (Wf : Set ↥example36Tree.edgeSet) := by
    simpa using mk_comp 2 {ex36C, ex36D} ⟨ex36C, by simp⟩ (by decide)
  have hI : ({ex36I} : Set ↥example36Tree.edgeSet) ∈
      example36Tree.treeDeletedEdgesComponents (Wf : Set ↥example36Tree.edgeSet) := by
    simpa using mk_comp 5 {ex36I} ⟨ex36I, by simp⟩ (by decide)
  have hGH : ({ex36G, ex36H} : Set ↥example36Tree.edgeSet) ∈
      example36Tree.treeDeletedEdgesComponents (Wf : Set ↥example36Tree.edgeSet) := by
    simpa using mk_comp 6 {ex36G, ex36H} ⟨ex36G, by simp⟩ (by decide)
  ext E; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hE ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, heE⟩ := (SimpleGraph.mem_treeDeletedEdgesComponents_iff.mp hE).1
    have heW : e ∉ Wf := Set.disjoint_left.mp
      (example36Tree.disjoint_of_mem_treeDeletedEdgesComponents hE) heE
    have huniq := example36Tree.existsUnique_mem_treeDeletedEdgesComponents_of_notMem heW
    have hmem : ∀ e ∈ ex36AllEdges, e ∉ Wf →
        e ∈ ({ex36C, ex36D} : Finset _) ∨ e = ex36I ∨ e ∈ ({ex36G, ex36H} : Finset _) := by decide
    rcases hmem e (ex36_mem_all e) heW with h1 | rfl | h3
    · exact Or.inl (huniq.unique ⟨hE, heE⟩ ⟨hCD, by simpa using h1⟩)
    · exact Or.inr (Or.inl (huniq.unique ⟨hE, heE⟩ ⟨hI, by simp⟩))
    · exact Or.inr (Or.inr (huniq.unique ⟨hE, heE⟩ ⟨hGH, by simpa using h3⟩))
  · rcases h with rfl | rfl | rfl; exacts [hCD, hI, hGH]

end Definition35AndExample36

section Proposition37

/-- An edge `w ∈ W` is an extreme point of `W` in the edge geometry of a tree `T` if and only if
`W \ {w}` is empty or contained in a single connected edge component of `T \ {w}`. -/
theorem prop37_mem_hullExt_treeEdgeConvexity {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (W : Set ↥T.edgeSet) {w : ↥T.edgeSet} :
    w ∈ Set.hullExt T.treeEdgeConvexity W ↔
      w ∈ W ∧ (W \ {w} = ∅ ∨ ∃ c : (T.deleteEdges {w.1}).ConnectedComponent,
        W \ {w} ⊆ T.treeEdgeComponent w c) :=
  hT.mem_hullExt_treeEdgeConvexity_iff W

private lemma pathGraph4_comp_e01 :
    ({pathEdge 4 1 (by decide), pathEdge 4 2 (by decide)} :
        Set ↥(SimpleGraph.pathGraph 4).edgeSet) ∈
      (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {pathEdge 4 0 (by decide)} := by
  have hEb : ({e : ↥(SimpleGraph.pathGraph 4).edgeSet | ∀ v ∈ e.1, 1 ≤ v.1} : Set _) =
      {pathEdge 4 1 (by decide), pathEdge 4 2 (by decide)} := by
    ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
    simp only [Set.mem_ofPred_eq, forall_mem_pathEdge_ge, Set.mem_insert_iff,
      Set.mem_singleton_iff, pathEdge_inj_iff]; omega
  rw [pathGraph_deletedEdges_cut_set SimpleGraph.isTree_pathGraph4 0 (by decide) _ _
    (pathGraph_filter_le_zero 4) hEb]
  exact Or.inr ⟨rfl, ⟨pathEdge 4 1 (by decide), by simp⟩⟩

private lemma pathGraph4_comp_e23 :
    ({pathEdge 4 0 (by decide), pathEdge 4 1 (by decide)} :
        Set ↥(SimpleGraph.pathGraph 4).edgeSet) ∈
      (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {pathEdge 4 2 (by decide)} := by
  have hEa : ({e : ↥(SimpleGraph.pathGraph 4).edgeSet | ∀ v ∈ e.1, v.1 ≤ 2} : Set _) =
      {pathEdge 4 0 (by decide), pathEdge 4 1 (by decide)} := by
    ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
    simp only [Set.mem_ofPred_eq, forall_mem_pathEdge_le, Set.mem_insert_iff,
      Set.mem_singleton_iff, pathEdge_inj_iff]; omega
  rw [pathGraph_deletedEdges_cut_set SimpleGraph.isTree_pathGraph4 2 (by decide) _ _ hEa
    (pathGraph_filter_ge_last 3)]
  exact Or.inl ⟨rfl, ⟨pathEdge 4 0 (by decide), by simp⟩⟩

private lemma pathGraph4_endpoints_cases :
    (SimpleGraph.pathGraph4Edge01 = pathEdge 4 0 (by decide) ∧
      SimpleGraph.pathGraph4Edge23 = pathEdge 4 2 (by decide)) ∨
    (SimpleGraph.pathGraph4Edge01 = pathEdge 4 2 (by decide) ∧
      SimpleGraph.pathGraph4Edge23 = pathEdge 4 0 (by decide)) := by
  let e01 := pathEdge 4 0 (by decide); let e23 := pathEdge 4 2 (by decide)
  have hext_of : ∀ (k : ℕ) (hk : k + 1 < 4) (E : Set ↥(SimpleGraph.pathGraph 4).edgeSet),
      E ∈ (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {pathEdge 4 k hk} →
      (∀ i (hi : i + 1 < 4), i ≠ k → pathEdge 4 i hi ∈ E) →
      pathEdge 4 k hk ∈ Set.hullExt (SimpleGraph.pathGraph 4).treeEdgeConvexity Set.univ := by
    intro k hk E hE hiE
    obtain ⟨_, c, hc⟩ := (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mp hE
    refine (SimpleGraph.isTree_pathGraph4.mem_hullExt_treeEdgeConvexity_iff _).mpr
      ⟨Set.mem_univ _, Or.inr ⟨c, fun e he ↦ ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
    exact hc ▸ hiE i hi fun h ↦ by subst h; exact (Set.mem_sdiff_singleton.mp he).2 rfl
  have h01_ext := hext_of 0 (by decide) {pathEdge 4 1 (by decide), e23} pathGraph4_comp_e01
    (fun i hi hne ↦ by rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp [e23])
  have h23_ext := hext_of 2 (by decide) {e01, pathEdge 4 1 (by decide)} pathGraph4_comp_e23
    (fun i hi hne ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [e01])
  rw [SimpleGraph.hullExt_treeEdgeConvexity_pathGraph4_univ] at h01_ext h23_ext
  have h0123 : e01 ≠ e23 := by simp [e01, e23, pathEdge_inj_iff]
  rcases h01_ext with h1 | h1 <;> rcases h23_ext with h2 | h2
  · exact absurd (h1.trans h2.symm) h0123
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) h0123

private lemma pathGraph4_extreme_not_comp {w other : ↥(SimpleGraph.pathGraph 4).edgeSet}
    {E : Set ↥(SimpleGraph.pathGraph 4).edgeSet} (hwo : w ≠ other)
    (hE : E ∈ (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {w})
    (hsub : {w, other} \ {w} ⊂ E) :
    w ∈ Set.hullExt (SimpleGraph.pathGraph 4).treeEdgeConvexity {w, other} ∧
      {w, other} \ {w} ∉ (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {w} ∧
      ∃ E' ∈ (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {w},
        {w, other} \ {w} ⊂ E' := by
  obtain ⟨_, c, hc⟩ := (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mp hE
  refine ⟨(SimpleGraph.isTree_pathGraph4.mem_hullExt_treeEdgeConvexity_iff _).mpr
      ⟨by simp, Or.inr ⟨c, hc ▸ hsub.subset⟩⟩, fun hmem ↦ ?_, _, hE, hsub⟩
  have hdisj := (SimpleGraph.pathGraph 4).pairwise_disjoint_treeDeletedEdgesComponents {w}
    hmem hE hsub.ne
  exact Set.disjoint_left.mp hdisj ⟨Set.mem_insert_of_mem w rfl, hwo.symm⟩
    (hsub.subset ⟨Set.mem_insert_of_mem w rfl, hwo.symm⟩)

/-- Concrete witness on `pathGraph 4` showing that `w ∈ Set.hullExt T.treeEdgeConvexity W` does
not require `W \ {w}` to equal an entire connected component of `T \ {w}`: for
`W = {pathGraph4Edge01, pathGraph4Edge23}`, `pathGraph4Edge01` is extreme in `W`, yet
`W \ {pathGraph4Edge01}` is a proper subset of a two-edge component of
`pathGraph 4 \ {pathGraph4Edge01}`. -/
theorem prop37_counterexample_literal_component :
    let W : Set ↥(SimpleGraph.pathGraph 4).edgeSet :=
      {SimpleGraph.pathGraph4Edge01, SimpleGraph.pathGraph4Edge23}
    SimpleGraph.pathGraph4Edge01 ∈
        Set.hullExt (SimpleGraph.pathGraph 4).treeEdgeConvexity W ∧
      W \ {SimpleGraph.pathGraph4Edge01} ∉
        (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents {SimpleGraph.pathGraph4Edge01} ∧
      ∃ E ∈ (SimpleGraph.pathGraph 4).treeDeletedEdgesComponents
          {SimpleGraph.pathGraph4Edge01},
        W \ {SimpleGraph.pathGraph4Edge01} ⊂ E := by
  dsimp only
  let e01 := pathEdge 4 0 (by decide); let e12 := pathEdge 4 1 (by decide)
  let e23 := pathEdge 4 2 (by decide)
  have h0123 : e01 ≠ e23 := by simp [e01, e23, pathEdge_inj_iff]
  have h1223 : e12 ≠ e23 := by simp [e12, e23, pathEdge_inj_iff]
  have h1201 : e12 ≠ e01 := by simp [e12, e01, pathEdge_inj_iff]
  rcases pathGraph4_endpoints_cases with ⟨h01, h23⟩ | ⟨h01, h23⟩
  · rw [h01, h23]
    refine pathGraph4_extreme_not_comp (w := e01) (other := e23) h0123 pathGraph4_comp_e01 ?_
    rw [Set.insert_sdiff_self_of_notMem (by simp [h0123])]
    exact ⟨by simp [e23], fun h ↦ h1223 (Set.mem_singleton_iff.mp (h (by simp [e12])))⟩
  · rw [h01, h23]
    refine pathGraph4_extreme_not_comp (w := e23) (other := e01) h0123.symm
      pathGraph4_comp_e23 ?_
    rw [Set.insert_sdiff_self_of_notMem (by simp [h0123.symm])]
    exact ⟨by simp [e01], fun h ↦ h1201 (Set.mem_singleton_iff.mp (h (by simp [e12])))⟩

end Proposition37

section Proposition38

/-- Signature `(e, o)` of a singleton edge avoidance game `(T, {w})`, counting the even-parity
(`pty E = 0`) and odd-parity (`pty E = 1`) connected edge components of `T \ {w}`. -/
noncomputable def edgeSingletonSignature {V : Type*} (T : SimpleGraph V) [Finite V]
    (w : ↥T.edgeSet) : ℕ × ℕ := by
  classical
  exact (((Set.toFinite (T.treeDeletedEdgesComponents {w})).toFinset.filter
    fun E ↦ pty E = 0).card,
    ((Set.toFinite (T.treeDeletedEdgesComponents {w})).toFinset.filter
    fun E ↦ pty E = 1).card)

/-- Cardinality expression for `edgeSingletonSignature`. -/
theorem edgeSingletonSignature_def {V : Type*} (T : SimpleGraph V) [Finite V]
    (w : ↥T.edgeSet) :
    edgeSingletonSignature T w =
      ({E ∈ T.treeDeletedEdgesComponents {w} | pty E = 0}.ncard,
       {E ∈ T.treeDeletedEdgesComponents {w} | pty E = 1}.ncard) := by
  classical
  exact (prod_card_filter_eq_ncard _ _ (Set.Finite.coe_toFinset _) pty).symm

/-- Deleting a single edge `w` from a tree `T` produces at most two nonempty edge components, so
`e + o ≤ 2`. -/
theorem edgeSingletonSignature_sum_le_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) :
    (edgeSingletonSignature T w).1 + (edgeSingletonSignature T w).2 ≤ 2 := by
  classical
  let L := (Set.toFinite (T.treeDeletedEdgesComponents {w})).toFinset
  have hnot : (L.filter fun E ↦ pty E ≠ 0) = L.filter fun E ↦ pty E = 1 := by
    ext E; simp only [Finset.mem_filter]
    rcases pty_eq_zero_or_one E with h | h <;> simp [h]
  have hsum : (edgeSingletonSignature T w).1 + (edgeSingletonSignature T w).2 = L.card := by
    change (L.filter fun E ↦ pty E = 0).card + (L.filter fun E ↦ pty E = 1).card = L.card
    rw [← hnot]
    exact Finset.card_filter_add_card_filter_not (fun E ↦ pty E = 0)
  rw [hsum, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsub : T.treeDeletedEdgesComponents {w} ⊆ Set.range (T.treeEdgeComponent w) := by
    intro E hE
    obtain ⟨_, c, rfl⟩ := (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mp hE
    exact ⟨c, rfl⟩
  have hfin : Finite (T.deleteEdges {w.1}).ConnectedComponent :=
    Finite.of_surjective (Quot.mk _) fun c ↦ Quot.induction_on c fun v ↦ ⟨v, rfl⟩
  calc
    (T.treeDeletedEdgesComponents {w}).ncard ≤ (Set.range (T.treeEdgeComponent w)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Nat.card (T.deleteEdges {w.1}).ConnectedComponent := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by rw [Set.ncard_univ])
    _ = 2 := hT.ncard_connectedComponent_deleteEdges_singleton w

private lemma isNonGenerating_treeEdgeConvexity_singleton {V : Type*} {T : SimpleGraph V}
    (w : ↥T.edgeSet) (S : Set ↥T.edgeSet) :
    IsNonGenerating T.treeEdgeConvexity {w} S ↔ w ∉ Set.convexityHull T.treeEdgeConvexity S := by
  rw [isNonGenerating_iff, Set.singleton_subset_iff]

private lemma empty_isNonGenerating_treeEdgeConvexity_singleton {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) :
    IsNonGenerating T.treeEdgeConvexity {w} ∅ := by
  rw [isNonGenerating_treeEdgeConvexity_singleton,
    hT.isAccessibleConvexGeometry_treeEdgeConvexity.convexityHull_eq_self_iff.mpr
      T.empty_mem_treeEdgeConvexity]
  exact Set.notMem_empty w

private lemma mem_convexityHull_of_ssuperset_treeEdgeComponent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {w : ↥T.edgeSet} {c : (T.deleteEdges {w.1}).ConnectedComponent}
    {N : Set ↥T.edgeSet} (hMne : (T.treeEdgeComponent w c).Nonempty)
    (hMN : T.treeEdgeComponent w c ⊂ N) : w ∈ Set.convexityHull T.treeEdgeConvexity N := by
  by_contra hwK
  have hKconv := hT.isAccessibleConvexGeometry_treeEdgeConvexity.convexityHull_mem N
  obtain ⟨e, he⟩ := hMne
  have heK : e ∈ Set.convexityHull T.treeEdgeConvexity N :=
    Set.subset_convexityHull _ _ (hMN.subset he)
  rcases T.subset_treeEdgeComponent_of_mem_treeEdgeConvexity hKconv hwK with hK0 | ⟨c', hKc'⟩
  · rw [hK0] at heK; exact Set.notMem_empty _ heK
  · have hew : e ≠ w := fun h ↦ T.notMem_treeEdgeComponent_self w c (h ▸ he)
    have hc_eq : c' = c :=
      (T.existsUnique_treeEdgeComponent_of_ne hew).unique (hKc' heK) he
    rw [hc_eq] at hKc'
    exact hMN.not_subset ((Set.subset_convexityHull T.treeEdgeConvexity N).trans hKc')

private lemma maxNonGenSets_treeEdgeConvexity_singleton_empty {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) (hEmpty : T.treeDeletedEdgesComponents {w} = ∅) :
    maxNonGenSets T.treeEdgeConvexity {w} = {∅} := by
  ext M; rw [mem_maxNonGenSets_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hMng, _⟩ ↦ ?_, ?_⟩
  · have hK := hT.isAccessibleConvexGeometry_treeEdgeConvexity.convexityHull_mem M
    rcases T.subset_treeEdgeComponent_of_mem_treeEdgeConvexity hK
        ((isNonGenerating_treeEdgeConvexity_singleton w M).mp hMng) with hK0 | ⟨c, hKc⟩
    · exact Set.eq_empty_of_subset_empty (hK0 ▸ Set.subset_convexityHull _ _)
    · by_contra hM0; obtain ⟨e, heM⟩ := Set.nonempty_iff_ne_empty.mpr hM0
      exact Set.notMem_empty _ (hEmpty ▸
        (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mpr
          ⟨⟨e, hKc (Set.subset_convexityHull _ _ heM)⟩, c, rfl⟩)
  · rintro rfl
    refine ⟨empty_isNonGenerating_treeEdgeConvexity_singleton hT w, fun N hN ↦ ?_⟩
    rw [isGenerating_iff, Set.singleton_subset_iff]
    obtain ⟨e, heN⟩ := Set.nonempty_iff_ne_empty.mpr hN.ne.symm
    by_contra hew_not
    obtain ⟨c, hc, _⟩ := T.existsUnique_treeEdgeComponent_of_ne
      (fun h : e = w ↦ hew_not (Set.subset_convexityHull _ _ (h ▸ heN)))
    exact Set.notMem_empty _ (hEmpty ▸
      (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mpr ⟨⟨e, hc⟩, c, rfl⟩)

private lemma maxNonGenSets_treeEdgeConvexity_singleton_nonempty {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) (hNe : (T.treeDeletedEdgesComponents {w}).Nonempty) :
    maxNonGenSets T.treeEdgeConvexity {w} = T.treeDeletedEdgesComponents {w} := by
  have hwHull : ∀ {S : Set ↥T.edgeSet}, S ∈ T.treeEdgeConvexity →
      (w ∉ Set.convexityHull T.treeEdgeConvexity S ↔ w ∉ S) := fun hS ↦ by
    rw [hT.isAccessibleConvexGeometry_treeEdgeConvexity.convexityHull_eq_self_iff.mpr hS]
  ext M; rw [mem_maxNonGenSets_iff]
  refine ⟨fun ⟨hMng, hMmax⟩ ↦ ?_, fun hM ↦ ?_⟩
  · have hMconv := prop9_convex_of_isAccessible hT.isAccessibleConvexGeometry_treeEdgeConvexity
      (mem_maxNonGenSets_iff.mpr ⟨hMng, hMmax⟩)
    obtain ⟨E₀, hE₀⟩ := hNe
    have hE₀ne := (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mp hE₀ |>.1
    have hE₀gen : ¬ IsGenerating T.treeEdgeConvexity {w} E₀ := by
      rw [isGenerating_iff, Set.singleton_subset_iff,
        hwHull (T.mem_treeEdgeConvexity_of_mem_treeDeletedEdgesComponents hE₀)]
      exact Set.disjoint_right.mp (T.disjoint_of_mem_treeDeletedEdgesComponents hE₀) rfl
    rcases T.subset_treeEdgeComponent_of_mem_treeEdgeConvexity hMconv
        ((hwHull hMconv).mp ((isNonGenerating_treeEdgeConvexity_singleton w M).mp hMng)) with
      rfl | ⟨c, hMc⟩
    · exact absurd (hMmax E₀ ((Set.empty_subset E₀).ssubset_of_ne hE₀ne.ne_empty.symm)) hE₀gen
    · have hEq : M = T.treeEdgeComponent w c := by_contra fun hne ↦ by
        have hgen := hMmax _ (hMc.ssubset_of_ne hne)
        rw [isGenerating_iff, Set.singleton_subset_iff] at hgen
        exact (hwHull (T.treeEdgeComponent_mem_treeEdgeConvexity w c)).mpr
          (T.notMem_treeEdgeComponent_self w c) hgen
      have hMne : M.Nonempty := by_contra fun hEmpty ↦ by
        rw [Set.not_nonempty_iff_eq_empty.mp hEmpty] at hMmax
        exact hE₀gen (hMmax E₀ ((Set.empty_subset E₀).ssubset_of_ne hE₀ne.ne_empty.symm))
      exact (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mpr ⟨hMne, c, hEq⟩
  · obtain ⟨hMne, c, rfl⟩ :=
      (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mp hM
    refine ⟨(isNonGenerating_treeEdgeConvexity_singleton w _).mpr
        ((hwHull (T.treeEdgeComponent_mem_treeEdgeConvexity w c)).mpr
          (T.notMem_treeEdgeComponent_self w c)), fun N hN ↦ ?_⟩
    rw [isGenerating_iff, Set.singleton_subset_iff]
    exact mem_convexityHull_of_ssuperset_treeEdgeComponent hT hMne hN

/-- Nim-number classification for singleton winning sets `W = {w}` in the edge geometry of a
finite tree `T`. -/
theorem prop38_avoidanceNim_singleton {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) :
    let sig := edgeSingletonSignature T w
    sig.1 + sig.2 ≤ 2 ∧
    (sig.1 = 0 ∧ sig.2 = 0 → Set.avoidanceNim T.treeEdgeConvexity {w} = 0) ∧
    (1 ≤ sig.1 ∧ sig.2 = 0 → Set.avoidanceNim T.treeEdgeConvexity {w} = 0) ∧
    (sig.1 = 0 ∧ 1 ≤ sig.2 → Set.avoidanceNim T.treeEdgeConvexity {w} = 1) ∧
    (sig.1 = 1 ∧ sig.2 = 1 → Set.avoidanceNim T.treeEdgeConvexity {w} = 2) := by
  classical
  refine ⟨edgeSingletonSignature_sum_le_two hT w, ?_⟩
  let B := (Set.toFinite (T.treeDeletedEdgesComponents {w})).toFinset
  have hB_coe : (B : Set (Set ↥T.edgeSet)) = T.treeDeletedEdgesComponents {w} :=
    Set.Finite.coe_toFinset _
  have hcases := avoidanceNim_disjointMaxNonGen_or_empty_cases
    (empty_isNonGenerating_treeEdgeConvexity_singleton hT w) B id (Set.injOn_id _)
    (fun hB ↦ maxNonGenSets_treeEdgeConvexity_singleton_empty hT w
      (by rw [← hB_coe, hB, Finset.coe_empty]))
    (fun hB ↦ by
      rw [Set.image_id, hB_coe]
      exact maxNonGenSets_treeEdgeConvexity_singleton_nonempty hT w
        (hB_coe ▸ Finset.coe_nonempty.mpr hB))
    (fun E₁ hE₁ E₂ hE₂ hne ↦ T.pairwise_disjoint_treeDeletedEdgesComponents {w}
      (hB_coe ▸ hE₁) (hB_coe ▸ hE₂) hne)
  dsimp only [id_eq] at hcases
  rw [edgeSingletonSignature_def, prod_card_filter_eq_ncard _ B hB_coe pty]
  rcases hcases with ⟨h00, h10, h01, h11⟩
  exact ⟨h00, h10, h01, fun ⟨h1, h2⟩ ↦ h11 ⟨by omega, by omega⟩⟩

/-- Counterexample on `pathGraph 5` with middle edge `w = s(1, 2)`: the singleton edge-game
signature is `(1, 1)` and the Nim-number is `2`, refuting the claimed `3`. -/
theorem prop38_counterexample_one_one :
    let w : ↥(SimpleGraph.pathGraph 5).edgeSet := ⟨s(1, 2), by simp [SimpleGraph.pathGraph_adj]⟩
    edgeSingletonSignature (SimpleGraph.pathGraph 5) w = (1, 1) ∧
      Set.avoidanceNim (SimpleGraph.pathGraph 5).treeEdgeConvexity {w} = 2 ∧
      Set.avoidanceNim (SimpleGraph.pathGraph 5).treeEdgeConvexity {w} ≠ 3 := by
  dsimp only
  let e01 := pathEdge 5 0 (by decide); let e12 := pathEdge 5 1 (by decide)
  let e23 := pathEdge 5 2 (by decide); let e34 := pathEdge 5 3 (by decide)
  have hT5 : (SimpleGraph.pathGraph 5).IsTree := SimpleGraph.isTree_pathGraph_add_one 4
  have hEa : ({e : ↥(SimpleGraph.pathGraph 5).edgeSet | ∀ v ∈ e.1, v.1 ≤ 1} : Set _) = {e01} := by
    ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
    simp only [e01, Set.mem_ofPred_eq, forall_mem_pathEdge_le, Set.mem_singleton_iff,
      pathEdge_inj_iff]; omega
  have hEb : ({e : ↥(SimpleGraph.pathGraph 5).edgeSet | ∀ v ∈ e.1, 2 ≤ v.1} : Set _) =
      {e23, e34} := by
    ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
    simp only [e23, e34, Set.mem_ofPred_eq, forall_mem_pathEdge_ge, Set.mem_insert_iff,
      Set.mem_singleton_iff, pathEdge_inj_iff]; omega
  have hcomp : (SimpleGraph.pathGraph 5).treeDeletedEdgesComponents {e12} =
      ({({e01} : Set _), {e23, e34}} : Set _) := by
    rw [pathGraph_deletedEdges_cut_set hT5 1 (by decide) _ _ hEa hEb]
    exact union_singleton_comp_eq _ _ ⟨e01, rfl⟩ ⟨e23, by simp⟩
  have hp1 : pty ({e01} : Set ↥(SimpleGraph.pathGraph 5).edgeSet) = 1 := pty_singleton e01
  have hp2 : pty ({e23, e34} : Set ↥(SimpleGraph.pathGraph 5).edgeSet) = 0 :=
    pty_pair ((pathEdge_inj_iff (by decide) (by decide)).not.mpr (by decide))
  have hsig : edgeSingletonSignature (SimpleGraph.pathGraph 5) e12 = (1, 1) := by
    rw [edgeSingletonSignature_def, hcomp]
    refine Prod.ext ?_ (ncard_filter_pair _ hp1 (by rw [hp2]; decide))
    rw [Set.pair_comm]; exact ncard_filter_pair _ hp2 (by rw [hp1]; decide)
  have hnim : Set.avoidanceNim (SimpleGraph.pathGraph 5).treeEdgeConvexity {e12} = 2 :=
    (prop38_avoidanceNim_singleton hT5 e12).2.2.2.2 ⟨congrArg Prod.fst hsig, congrArg Prod.snd hsig⟩
  exact ⟨hsig, hnim, by
    change Set.avoidanceNim (SimpleGraph.pathGraph 5).treeEdgeConvexity {e12} ≠ 3
    rw [hnim]; decide⟩

end Proposition38

section Proposition39

/-- For `w ∈ Set.hullExt T.treeEdgeConvexity W`, the unique connected edge component `M_w` of
`T \ {w}` containing `W \ {w}`. -/
noncomputable def edgeNontrivialMaxSet {V : Type*} (T : SimpleGraph V)
    (W : Set ↥T.edgeSet) (w : ↥T.edgeSet) : Set ↥T.edgeSet :=
  ⋃₀ {E ∈ T.treeDeletedEdgesComponents {w} | W \ {w} ⊆ E}

/-- Definitional equality for `edgeNontrivialMaxSet`. -/
theorem edgeNontrivialMaxSet_def {V : Type*} (T : SimpleGraph V)
    (W : Set ↥T.edgeSet) (w : ↥T.edgeSet) :
    edgeNontrivialMaxSet T W w =
      ⋃₀ {E ∈ T.treeDeletedEdgesComponents {w} | W \ {w} ⊆ E} := by rfl

/-- The complement shadow `E_w = Set.univ \ M_w` associated with
`w ∈ Set.hullExt T.treeEdgeConvexity W`. -/
noncomputable def edgeNontrivialShadow {V : Type*} (T : SimpleGraph V)
    (W : Set ↥T.edgeSet) (w : ↥T.edgeSet) : Set ↥T.edgeSet :=
  Set.univ \ edgeNontrivialMaxSet T W w

/-- Definitional equality for `edgeNontrivialShadow`. -/
theorem edgeNontrivialShadow_def {V : Type*} (T : SimpleGraph V)
    (W : Set ↥T.edgeSet) (w : ↥T.edgeSet) :
    edgeNontrivialShadow T W w = Set.univ \ edgeNontrivialMaxSet T W w := by rfl

/-- Signature `(e, o)` of a nontrivial edge game `(T, W)`, counting
`w ∈ Set.hullExt T.treeEdgeConvexity W` whose shadow `E_w` has even (`pty E_w = 0`) or odd
(`pty E_w = 1`) cardinality. -/
noncomputable def edgeNontrivialSignature {V : Type*} (T : SimpleGraph V) [Finite V]
    (W : Set ↥T.edgeSet) : ℕ × ℕ := by
  classical
  exact (((Set.toFinite (Set.hullExt T.treeEdgeConvexity W)).toFinset.filter
    fun w ↦ pty (edgeNontrivialShadow T W w) = 0).card,
    ((Set.toFinite (Set.hullExt T.treeEdgeConvexity W)).toFinset.filter
    fun w ↦ pty (edgeNontrivialShadow T W w) = 1).card)

/-- Cardinality expression for `edgeNontrivialSignature`. -/
theorem edgeNontrivialSignature_def {V : Type*} (T : SimpleGraph V) [Finite V]
    (W : Set ↥T.edgeSet) :
    edgeNontrivialSignature T W =
      ({w ∈ Set.hullExt T.treeEdgeConvexity W | pty (edgeNontrivialShadow T W w) = 0}.ncard,
       {w ∈ Set.hullExt T.treeEdgeConvexity W | pty (edgeNontrivialShadow T W w) = 1}.ncard) := by
  classical
  exact (prod_card_filter_eq_ncard _ _ (Set.Finite.coe_toFinset _)
    (fun w ↦ pty (edgeNontrivialShadow T W w))).symm

private lemma edgeNontrivialMaxSet_eq_treeEdgeComponent {V : Type*} {T : SimpleGraph V}
    (_hT : T.IsTree) {W : Set ↥T.edgeSet} (hW : W.Nontrivial) {w : ↥T.edgeSet}
    {c : (T.deleteEdges {w.1}).ConnectedComponent}
    (hc : W \ {w} ⊆ T.treeEdgeComponent w c) :
    edgeNontrivialMaxSet T W w = T.treeEdgeComponent w c := by
  obtain ⟨x, hxW, hxw⟩ := hW.exists_ne w
  have hxDiff : x ∈ W \ {w} := ⟨hxW, hxw⟩
  have hMem : T.treeEdgeComponent w c ∈ T.treeDeletedEdgesComponents {w} :=
    (SimpleGraph.mem_treeDeletedEdgesComponents_singleton_iff _ _ _).mpr ⟨⟨x, hc hxDiff⟩, c, rfl⟩
  have hSet : {E ∈ T.treeDeletedEdgesComponents {w} | W \ {w} ⊆ E} =
      {T.treeEdgeComponent w c} := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hE, hsub⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp
        (T.pairwise_disjoint_treeDeletedEdgesComponents {w} hE hMem hne)
        (hsub hxDiff) (hc hxDiff),
      fun hEq ↦ hEq ▸ ⟨hMem, hc⟩⟩
  rw [edgeNontrivialMaxSet_def, hSet, Set.sUnion_singleton]

private lemma shadow_of_bool {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hadj : T.Adj a b) (f : V → Bool)
    (ha : f a = true) (hb : f b = false)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ s(a, b) → f u = f v)
    {W : Set ↥T.edgeSet} (hW : W.Nontrivial)
    (hwW : (⟨s(a, b), hadj⟩ : ↥T.edgeSet) ∈ W)
    (hsub : ∀ e ∈ W, e ≠ ⟨s(a, b), hadj⟩ → ∀ v ∈ e.1, f v = true) :
    (⟨s(a, b), hadj⟩ : ↥T.edgeSet) ∈ Set.hullExt T.treeEdgeConvexity W ∧
      edgeNontrivialShadow T W ⟨s(a, b), hadj⟩ =
        insert ⟨s(a, b), hadj⟩ {e : ↥T.edgeSet | ∀ v ∈ e.1, f v = false} := by
  let w : ↥T.edgeSet := ⟨s(a, b), hadj⟩
  obtain ⟨hEa, _⟩ := treeEdgeComponent_eq_of_bool hT hadj f ha hb hf
  have hWsub : W \ {w} ⊆ T.treeEdgeComponent w ((T.deleteEdges {w.1}).connectedComponentMk a) := by
    intro e he; rw [hEa]; exact hsub e he.1 he.2
  rw [edgeNontrivialShadow_def, edgeNontrivialMaxSet_eq_treeEdgeComponent hT hW hWsub]
  exact ⟨(hT.mem_hullExt_treeEdgeConvexity_iff W).mpr ⟨hwW, Or.inr ⟨_, hWsub⟩⟩,
    sdiff_treeEdgeComponent_eq_of_bool hT hadj f ha hb hf⟩

private lemma insert_treeEdgeComponent_mem_treeEdgeConvexity {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) (c : (T.deleteEdges {w.1}).ConnectedComponent) :
    insert w (T.treeEdgeComponent w c) ∈ T.treeEdgeConvexity := by
  have haux : ∀ {u v : V}, w.1 = s(u, v) →
      c = (T.deleteEdges {w.1}).connectedComponentMk u →
      insert w (T.treeEdgeComponent w c) ∈ T.treeEdgeConvexity := by
    intro u v hw hc'
    let K := insert w (T.treeEdgeComponent w c)
    have hu : u ∈ SimpleGraph.edgeIncVerts K :=
      SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨w, Set.mem_insert w _, hw ▸ by simp⟩
    refine mem_treeEdgeConvexity_of_reachable_root u hu fun z hz ↦ ?_
    obtain ⟨e', he', hze'⟩ := SimpleGraph.mem_edgeIncVerts_iff.mp hz
    rcases Set.mem_insert_iff.mp he' with hwe | he'
    · rw [hwe, hw] at hze'
      exact reachable_of_mem_edge (Set.mem_insert w _) (hw ▸ by simp) (hw ▸ hze') hu hz
    · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
        (hc'.symm.trans ((SimpleGraph.mem_treeEdgeComponent_iff.mp he').2 z hze').symm)
      have hwalk : ∀ {x y : V} (q : (T.deleteEdges {w.1}).Walk x y)
          (hx : x ∈ SimpleGraph.edgeIncVerts K),
          (T.deleteEdges {w.1}).connectedComponentMk x = c →
          ∃ hy : y ∈ SimpleGraph.edgeIncVerts K,
            (T.edgeInducedGraph K).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y q; induction q with
        | nil => intro hx _; exact ⟨hx, .refl _⟩
        | @cons x x' y hadj _ ih =>
          intro hx hxc
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
          have hxx' : (T.deleteEdges {w.1}).connectedComponentMk x' = c :=
            (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr hadj)).symm).trans hxc
          have hestep : (⟨s(x, x'), hadj.1⟩ : ↥T.edgeSet) ∈ T.treeEdgeComponent w c :=
            (SimpleGraph.mem_treeEdgeComponent_iff).mpr ⟨fun h ↦ hadj.2 (congrArg Subtype.val h),
              fun t ht ↦ by rcases Sym2.mem_iff.mp ht with rfl | rfl; exacts [hxc, hxx']⟩
          have hx' : x' ∈ SimpleGraph.edgeIncVerts K :=
            SimpleGraph.mem_edgeIncVerts_iff.mpr
              ⟨_, Set.mem_insert_of_mem _ hestep, Sym2.mem_iff.mpr (Or.inr rfl)⟩
          obtain ⟨hy, hrest⟩ := ih hx' hxx'
          exact ⟨hy, (SimpleGraph.Adj.reachable (SimpleGraph.edgeInducedGraph_adj.mpr
            ⟨_, Set.mem_insert_of_mem _ hestep, rfl⟩)).trans hrest⟩
      exact (hwalk p hu hc'.symm).2
  obtain ⟨a, b, hw_eq, _, hor⟩ := exists_endpoints_deleteEdge hT w
  rcases hor c with hca | hcb
  · exact haux hw_eq hca
  · exact haux (hw_eq.trans Sym2.eq_swap) hcb

/-- For a nontrivial edge subset `W` in a tree `T`, the maximally non-generating subsets of
`T.treeEdgeConvexity` for `W` are precisely `edgeNontrivialMaxSet T W w` for
`w ∈ Set.hullExt T.treeEdgeConvexity W`. -/
theorem prop39_maxNonGenSets {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {W : Set ↥T.edgeSet} (hW : W.Nontrivial) :
    maxNonGenSets T.treeEdgeConvexity W =
      edgeNontrivialMaxSet T W '' Set.hullExt T.treeEdgeConvexity W := by
  have hSubHull : ∀ {S : Set ↥T.edgeSet}, S ∈ T.treeEdgeConvexity →
      (W ⊆ Set.convexityHull T.treeEdgeConvexity S ↔ W ⊆ S) := fun hS ↦ by
    rw [hT.isAccessibleConvexGeometry_treeEdgeConvexity.convexityHull_eq_self_iff.mpr hS]
  ext M; rw [mem_maxNonGenSets_iff]
  refine ⟨fun ⟨hMng, hMmax⟩ ↦ ?_, ?_⟩
  · have hMconv := prop9_convex_of_isAccessible hT.isAccessibleConvexGeometry_treeEdgeConvexity
      (mem_maxNonGenSets_iff.mpr ⟨hMng, hMmax⟩)
    rw [isNonGenerating_iff, hSubHull hMconv, Set.not_subset] at hMng
    obtain ⟨w, hwW, hwM⟩ := hMng
    rcases T.subset_treeEdgeComponent_of_mem_treeEdgeConvexity hMconv hwM with rfl | ⟨c, hMc⟩
    · obtain ⟨x, hxW, hxw⟩ := hW.exists_ne w
      have hgen := hMmax {x} ((Set.empty_subset {x}).ssubset_of_ne (Set.singleton_ne_empty x).symm)
      rw [isGenerating_iff, hSubHull (T.singleton_mem_treeEdgeConvexity x)] at hgen
      exact absurd (hgen hwW).symm hxw
    · have hwC := T.notMem_treeEdgeComponent_self w c
      have hEq : M = T.treeEdgeComponent w c := by_contra fun hne ↦ by
        have hgen := hMmax _ (hMc.ssubset_of_ne hne)
        rw [isGenerating_iff, hSubHull (T.treeEdgeComponent_mem_treeEdgeConvexity w c)] at hgen
        exact hwC (hgen hwW)
      have hSub : M ⊂ insert w (T.treeEdgeComponent w c) := by
        rw [hEq]; exact Set.ssubset_insert hwC
      have hInsGen := hMmax _ hSub
      rw [isGenerating_iff, hSubHull (insert_treeEdgeComponent_mem_treeEdgeConvexity hT w c)]
        at hInsGen
      have hWsub : W \ {w} ⊆ T.treeEdgeComponent w c := fun x ⟨hxW, hxw⟩ ↦
        (hInsGen hxW).resolve_left hxw
      exact ⟨w, (hT.mem_hullExt_treeEdgeConvexity_iff W).mpr ⟨hwW, Or.inr ⟨c, hWsub⟩⟩,
        (edgeNontrivialMaxSet_eq_treeEdgeComponent hT hW hWsub).trans hEq.symm⟩
  · rintro ⟨w, hwExt, rfl⟩
    obtain ⟨hwW, hcases⟩ := (hT.mem_hullExt_treeEdgeConvexity_iff W).mp hwExt
    obtain ⟨x, hxW, hxw⟩ := hW.exists_ne w
    obtain ⟨c, hWsub⟩ := hcases.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x, hxW, hxw⟩)
    rw [edgeNontrivialMaxSet_eq_treeEdgeComponent hT hW hWsub]
    refine ⟨?_, fun N hN ↦ ?_⟩
    · rw [isNonGenerating_iff, hSubHull (T.treeEdgeComponent_mem_treeEdgeConvexity w c)]
      exact fun h ↦ T.notMem_treeEdgeComponent_self w c (h hwW)
    · rw [isGenerating_iff]; intro y hyW
      by_cases hyw : y = w
      · subst hyw
        exact mem_convexityHull_of_ssuperset_treeEdgeComponent hT ⟨x, hWsub ⟨hxW, hxw⟩⟩ hN
      · exact Set.subset_convexityHull _ _ (hN.subset (hWsub ⟨hyW, hyw⟩))

/-- For a nontrivial edge subset `W` in a tree `T`, the shadow sets `edgeNontrivialShadow T W w`
(`E_w = Set.univ \ M_w`) are pairwise disjoint across `w ∈ Set.hullExt T.treeEdgeConvexity W`. -/
theorem prop39_pairwise_disjoint_shadow {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {W : Set ↥T.edgeSet} (hW : W.Nontrivial) :
    (Set.hullExt T.treeEdgeConvexity W).Pairwise fun w₁ w₂ ↦
      Disjoint (edgeNontrivialShadow T W w₁) (edgeNontrivialShadow T W w₂) := by
  intro w₁ hw₁ w₂ hw₂ hne
  obtain ⟨hw₁W, hcases₁⟩ := (hT.mem_hullExt_treeEdgeConvexity_iff W).mp hw₁
  obtain ⟨hw₂W, hcases₂⟩ := (hT.mem_hullExt_treeEdgeConvexity_iff W).mp hw₂
  obtain ⟨c₁, hc₁⟩ := hcases₁.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨w₂, hw₂W, hne.symm⟩)
  obtain ⟨c₂, hc₂⟩ := hcases₂.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨w₁, hw₁W, hne⟩)
  rw [edgeNontrivialShadow_def, edgeNontrivialShadow_def,
    edgeNontrivialMaxSet_eq_treeEdgeComponent hT hW hc₁,
    edgeNontrivialMaxSet_eq_treeEdgeComponent hT hW hc₂, Set.disjoint_left]
  intro e he₁ he₂
  simp only [Set.mem_sdiff, Set.mem_univ, true_and] at he₁ he₂
  have hw₂M₁ : w₂ ∈ T.treeEdgeComponent w₁ c₁ := hc₁ ⟨hw₂W, hne.symm⟩
  have hw₁M₂ : w₁ ∈ T.treeEdgeComponent w₂ c₂ := hc₂ ⟨hw₁W, hne⟩
  by_cases hew₁ : e = w₁
  · exact he₂ (hew₁ ▸ hw₁M₂)
  · by_cases hew₂ : e = w₂
    · exact he₁ (hew₂ ▸ hw₂M₁)
    · obtain ⟨a₁, b₁, hw₁_eq, hne_ab, hor⟩ := exists_endpoints_deleteEdge hT w₁
      obtain ⟨u, huw₁, hu_ne⟩ : ∃ u ∈ w₁.1,
          (T.deleteEdges {w₁.1}).connectedComponentMk u ≠ c₁ := by
        by_cases ha : (T.deleteEdges {w₁.1}).connectedComponentMk a₁ = c₁
        · exact ⟨b₁, hw₁_eq ▸ by simp, fun hb ↦ hne_ab (ha.trans hb.symm)⟩
        · exact ⟨a₁, hw₁_eq ▸ by simp, ha⟩
      apply he₂; rw [SimpleGraph.mem_treeEdgeComponent_iff]
      refine ⟨hew₂, fun v hv ↦ ?_⟩
      obtain ⟨cₑ, hcₑ, _⟩ := T.existsUnique_treeEdgeComponent_of_ne hew₁
      have hcₑ_ne : cₑ ≠ c₁ := fun h ↦ he₁ (h ▸ hcₑ)
      have hcu : cₑ = (T.deleteEdges {w₁.1}).connectedComponentMk u := by
        rcases hor c₁ with h1 | h1 <;> rcases hor cₑ with h2 | h2 <;>
          rcases hor ((T.deleteEdges {w₁.1}).connectedComponentMk u) with h3 | h3 <;>
          first | exact absurd (h2.trans h1.symm) hcₑ_ne |
            exact absurd (h3.trans h1.symm) hu_ne | exact h2.trans h3.symm
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
        (((SimpleGraph.mem_treeEdgeComponent_iff.mp hcₑ).2 v hv).trans hcu).symm
      have hwalk : ∀ {x y : V} (q : (T.deleteEdges {w₁.1}).Walk x y),
          (T.deleteEdges {w₁.1}).connectedComponentMk x ≠ c₁ →
          (T.deleteEdges {w₂.1}).Reachable x y := by
        intro x y q; induction q with
        | nil => intro _; exact .refl _
        | @cons x x' y hadj _ ih =>
          intro hxc
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
          exact (SimpleGraph.deleteEdges_adj.mpr ⟨hadj.1, fun (h : s(x, x') = w₂.1) ↦ hxc
            ((SimpleGraph.mem_treeEdgeComponent_iff.mp hw₂M₁).2 x
              (h ▸ (by simp : x ∈ s(x, x'))))⟩).reachable.trans
            (ih fun h ↦ hxc ((SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr hadj))).trans h))
      exact (SimpleGraph.ConnectedComponent.eq.mpr (hwalk p hu_ne)).symm.trans
        ((SimpleGraph.mem_treeEdgeComponent_iff.mp hw₁M₂).2 u huw₁)

/-- Eight-branch Nim-number classification for nontrivial winning sets `W` (`W.Nontrivial`) in the
edge geometry of a finite tree `T`. -/
theorem prop39_avoidanceNim_nontrivial {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {W : Set ↥T.edgeSet} (hW : W.Nontrivial) :
    let e := (edgeNontrivialSignature T W).1
    let o := (edgeNontrivialSignature T W).2
    (pty (Set.univ : Set ↥T.edgeSet) = 0 →
      (o > e → Set.avoidanceNim T.treeEdgeConvexity W = 1) ∧
      (o < e → Set.avoidanceNim T.treeEdgeConvexity W = 0) ∧
      (o = e ∧ o % 2 = 1 → Set.avoidanceNim T.treeEdgeConvexity W = 3) ∧
      (o = e ∧ o % 2 = 0 → Set.avoidanceNim T.treeEdgeConvexity W = 2)) ∧
    (pty (Set.univ : Set ↥T.edgeSet) = 1 →
      (o > e → Set.avoidanceNim T.treeEdgeConvexity W = 0) ∧
      (o < e → Set.avoidanceNim T.treeEdgeConvexity W = 1) ∧
      (o = e ∧ o % 2 = 1 → Set.avoidanceNim T.treeEdgeConvexity W = 2) ∧
      (o = e ∧ o % 2 = 0 → Set.avoidanceNim T.treeEdgeConvexity W = 3)) := by
  classical
  let B := (Set.toFinite (Set.hullExt T.treeEdgeConvexity W)).toFinset
  have hB_coe : (B : Set ↥T.edgeSet) = Set.hullExt T.treeEdgeConvexity W :=
    Set.Finite.coe_toFinset _
  have hB_ne : B.Nonempty := by
    rw [← Finset.coe_nonempty, hB_coe]
    exact (hT.hullExt_treeEdgeConvexity_nontrivial hW).nonempty
  have hMax : maxNonGenSets T.treeEdgeConvexity W = edgeNontrivialMaxSet T W '' ↑B := by
    rw [hB_coe]; exact prop39_maxNonGenSets hT hW
  have hDisj : ∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ →
      Disjoint (Set.univ \ edgeNontrivialMaxSet T W w₁)
        (Set.univ \ edgeNontrivialMaxSet T W w₂) := fun w₁ hw₁ w₂ hw₂ hne ↦ by
    rw [← edgeNontrivialShadow_def, ← edgeNontrivialShadow_def]
    exact prop39_pairwise_disjoint_shadow hT hW (hB_coe ▸ hw₁) (hB_coe ▸ hw₂) hne
  have hcases := avoidanceNim_disjointCompl_cases B hB_ne (edgeNontrivialMaxSet T W) hMax hDisj
  rw [edgeNontrivialSignature_def, prod_card_filter_eq_ncard _ B hB_coe
    (fun w ↦ pty (edgeNontrivialShadow T W w))]
  exact hcases

private lemma finTree_shadow {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (allEdges : Finset ↥T.edgeSet) (hall : ∀ e, e ∈ allEdges)
    (a b : V) (hadj : T.Adj a b) (f : V → Bool) (ha : f a = true) (hb : f b = false)
    (hf : ∀ u v, T.Adj u v → s(u, v) ≠ s(a, b) → f u = f v)
    (Wf S : Finset ↥T.edgeSet) (hW : (Wf : Set ↥T.edgeSet).Nontrivial)
    (hwW : (⟨s(a, b), hadj⟩ : ↥T.edgeSet) ∈ Wf)
    (hsub : ∀ e ∈ Wf, e ≠ ⟨s(a, b), hadj⟩ → sym2All f e.1 = true)
    (hS : ∀ e ∈ allEdges, sym2All (fun v ↦ !f v) e.1 = true ↔ e ∈ S)
    (p : ℕ) (hp : (insert (⟨s(a, b), hadj⟩ : ↥T.edgeSet) S).card % 2 = p) :
    (⟨s(a, b), hadj⟩ : ↥T.edgeSet) ∈ Set.hullExt T.treeEdgeConvexity (Wf : Set ↥T.edgeSet) ∧
      pty (edgeNontrivialShadow T (Wf : Set ↥T.edgeSet) ⟨s(a, b), hadj⟩) = p := by
  refine (shadow_of_bool hT hadj f ha hb hf hW hwW
    fun e heW hene ↦ (sym2All_iff f e.1).mp (hsub e heW hene)).imp id fun hsh ↦ ?_
  have hEq : ({e : ↥T.edgeSet | ∀ v ∈ e.1, f v = false} : Set ↥T.edgeSet) = S := by
    ext e; simp only [Set.mem_ofPred_eq, Finset.mem_coe, ← hS e (hall e),
      sym2All_iff, Bool.not_eq_true']
  rw [hEq] at hsh
  rw [hsh, ← Finset.coe_insert, pty_def, Set.ncard_coe_finset, hp]

/-- Counterexample on `pathGraph 4` (`pty Set.univ = 1`, `W = {e12, e23}`) showing `e = 1, o = 1`
(`o % 2 = 1`) yields Nim-number `2` rather than `3`. -/
theorem prop39_counterexample_odd_eq_odd :
    let e12 : ↥(SimpleGraph.pathGraph 4).edgeSet := ⟨s(1, 2), by simp [SimpleGraph.pathGraph_adj]⟩
    let e23 : ↥(SimpleGraph.pathGraph 4).edgeSet := ⟨s(2, 3), by simp [SimpleGraph.pathGraph_adj]⟩
    let W : Set ↥(SimpleGraph.pathGraph 4).edgeSet := {e12, e23}
    pty (Set.univ : Set ↥(SimpleGraph.pathGraph 4).edgeSet) = 1 ∧
      edgeNontrivialSignature (SimpleGraph.pathGraph 4) W = (1, 1) ∧
      Set.avoidanceNim (SimpleGraph.pathGraph 4).treeEdgeConvexity W = 2 ∧
      Set.avoidanceNim (SimpleGraph.pathGraph 4).treeEdgeConvexity W ≠ 3 := by
  dsimp only
  let e01 := pathEdge 4 0 (by decide); let e12 := pathEdge 4 1 (by decide)
  let e23 := pathEdge 4 2 (by decide)
  let Wf : Finset ↥(SimpleGraph.pathGraph 4).edgeSet := {e12, e23}
  let all4 : Finset ↥(SimpleGraph.pathGraph 4).edgeSet := {e01, e12, e23}
  have hall4 : ∀ e, e ∈ all4 := fun e ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [all4, e01, e12, e23]
  have h12 : e12 ≠ e23 := by decide
  have hW : (Wf : Set ↥(SimpleGraph.pathGraph 4).edgeSet).Nontrivial :=
    ⟨e12, by simp [Wf], e23, by simp [Wf], h12⟩
  have huniv : (Set.univ : Set ↥(SimpleGraph.pathGraph 4).edgeSet) = all4 := by
    ext e; simp [hall4 e]
  have hpty_univ : pty (Set.univ : Set ↥(SimpleGraph.pathGraph 4).edgeSet) = 1 := by
    rw [pty_def, huniv, Set.ncard_coe_finset]; decide
  have heq12 : (⟨s(2, 1), by decide⟩ : ↥(SimpleGraph.pathGraph 4).edgeSet) = e12 :=
    Subtype.ext Sym2.eq_swap
  have heq23 : (⟨s(2, 3), by decide⟩ : ↥(SimpleGraph.pathGraph 4).edgeSet) = e23 := rfl
  have hs1 := finTree_shadow SimpleGraph.isTree_pathGraph4 all4 hall4 2 1 (by decide)
    (fun v : Fin 4 ↦ !decide (v.1 ≤ 1)) (by decide) (by decide)
    (fun u v huv hne ↦ congrArg Bool.not
      (pathGraph_cut_bool_adj 1 (by decide) u v huv (fun h' ↦ hne (h'.trans Sym2.eq_swap))))
    Wf {e01} hW (by rw [heq12]; simp [Wf]) (by decide) (by decide) 0 (by decide)
  rw [heq12] at hs1
  have hs2 := finTree_shadow SimpleGraph.isTree_pathGraph4 all4 hall4 2 3 (by decide)
    (fun v : Fin 4 ↦ decide (v.1 ≤ 2)) (by decide) (by decide)
    (pathGraph_cut_bool_adj 2 (by decide))
    Wf ∅ hW (by rw [heq23]; simp [Wf]) (by decide) (by decide) 1 (by decide)
  rw [heq23] at hs2
  have hext : Set.hullExt (SimpleGraph.pathGraph 4).treeEdgeConvexity (Wf : Set _) =
      {e12, e23} := by
    ext e
    exact ⟨fun he ↦ by simpa [Wf] using
        Set.hullExt_subset (SimpleGraph.pathGraph 4).treeEdgeConvexity (Wf : Set _) he,
      by rintro (rfl | rfl); exacts [hs1.1, hs2.1]⟩
  have hsig : edgeNontrivialSignature (SimpleGraph.pathGraph 4) (Wf : Set _) = (1, 1) := by
    rw [edgeNontrivialSignature_def, hext]
    refine Prod.ext (ncard_filter_pair _ hs1.2 (by rw [hs2.2]; decide)) ?_
    rw [Set.pair_comm]; exact ncard_filter_pair _ hs2.2 (by rw [hs1.2]; decide)
  have hnim : Set.avoidanceNim (SimpleGraph.pathGraph 4).treeEdgeConvexity (Wf : Set _) = 2 :=
    ((prop39_avoidanceNim_nontrivial SimpleGraph.isTree_pathGraph4 hW).2 hpty_univ).2.2.1
      ⟨by rw [hsig], by rw [hsig]; decide⟩
  have hWeq : ({⟨s(1, 2), by decide⟩, ⟨s(2, 3), by decide⟩} :
      Set ↥(SimpleGraph.pathGraph 4).edgeSet) = (Wf : Set _) := by
    ext x; simp [Wf, e12, e23, pathEdge]
  rw [hWeq]; exact ⟨hpty_univ, hsig, hnim, by rw [hnim]; decide⟩

private def prop39EdgeFinset : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(0, 2), s(2, 3), s(0, 4), s(4, 5), s(1, 6), s(1, 7)}

/-- Eight-vertex seven-edge tree used to refute the `pty Set.univ = 1, o = e ≡ 0 (mod 2)`
branch of the nontrivial edge-game formula. -/
def prop39CounterexampleTree : SimpleGraph (Fin 8) where
  Adj u v := s(u, v) ∈ prop39EdgeFinset
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance : DecidableRel prop39CounterexampleTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ prop39EdgeFinset))

/-- The eight-vertex graph `prop39CounterexampleTree` is a tree. -/
theorem isTree_prop39CounterexampleTree : prop39CounterexampleTree.IsTree := by
  refine isTree_of_fin_rooted prop39CounterexampleTree (fun v ↦ ?_) (by decide)
  have h01 : prop39CounterexampleTree.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h02 : prop39CounterexampleTree.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
  have h04 : prop39CounterexampleTree.Reachable 0 4 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v <;> first
    | exact .refl 0 | exact h01 | exact h02
    | exact h02.trans (SimpleGraph.Adj.reachable (by decide))
    | exact h04 | exact h04.trans (SimpleGraph.Adj.reachable (by decide))
    | exact h01.trans (SimpleGraph.Adj.reachable (by decide))

private def p39AllEdges : Finset ↥prop39CounterexampleTree.edgeSet :=
  {⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(2, 3), by decide⟩, ⟨s(0, 4), by decide⟩,
   ⟨s(4, 5), by decide⟩, ⟨s(1, 6), by decide⟩, ⟨s(1, 7), by decide⟩}

private lemma prop39Tree_mem_all (e : ↥prop39CounterexampleTree.edgeSet) : e ∈ p39AllEdges := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    change s(u, v) ∈ prop39EdgeFinset at hs
    simp only [p39AllEdges, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    revert u v hs; decide

/-- Counterexample on the eight-vertex tree `prop39CounterexampleTree` (`pty Set.univ = 1`,
`W = {s(0, 2), s(0, 4), s(1, 6), s(1, 7)}`) showing `e = 2, o = 2` (`o % 2 = 0`) yields
Nim-number `3` rather than `2`. -/
theorem prop39_counterexample_odd_eq_even :
    let w₁ : ↥prop39CounterexampleTree.edgeSet := ⟨s(0, 2), by decide⟩
    let w₂ : ↥prop39CounterexampleTree.edgeSet := ⟨s(0, 4), by decide⟩
    let w₃ : ↥prop39CounterexampleTree.edgeSet := ⟨s(1, 6), by decide⟩
    let w₄ : ↥prop39CounterexampleTree.edgeSet := ⟨s(1, 7), by decide⟩
    let W : Set ↥prop39CounterexampleTree.edgeSet := {w₁, w₂, w₃, w₄}
    pty (Set.univ : Set ↥prop39CounterexampleTree.edgeSet) = 1 ∧
      edgeNontrivialSignature prop39CounterexampleTree W = (2, 2) ∧
      Set.avoidanceNim prop39CounterexampleTree.treeEdgeConvexity W = 3 ∧
      Set.avoidanceNim prop39CounterexampleTree.treeEdgeConvexity W ≠ 2 := by
  dsimp only
  let w₁ : ↥prop39CounterexampleTree.edgeSet := ⟨s(0, 2), by decide⟩
  let w₂ : ↥prop39CounterexampleTree.edgeSet := ⟨s(0, 4), by decide⟩
  let w₃ : ↥prop39CounterexampleTree.edgeSet := ⟨s(1, 6), by decide⟩
  let w₄ : ↥prop39CounterexampleTree.edgeSet := ⟨s(1, 7), by decide⟩
  let Wf : Finset ↥prop39CounterexampleTree.edgeSet := {w₁, w₂, w₃, w₄}
  have h12 : w₁ ≠ w₂ := by decide
  have h34 : w₃ ≠ w₄ := by decide
  have hW : (Wf : Set ↥prop39CounterexampleTree.edgeSet).Nontrivial :=
    ⟨w₁, by simp [Wf], w₂, by simp [Wf], h12⟩
  have huniv : (Set.univ : Set ↥prop39CounterexampleTree.edgeSet) = p39AllEdges := by
    ext e; simp [prop39Tree_mem_all e]
  have hpty_univ : pty (Set.univ : Set ↥prop39CounterexampleTree.edgeSet) = 1 := by
    rw [pty_def, huniv, Set.ncard_coe_finset]; decide
  obtain ⟨hw1, hp1⟩ := finTree_shadow isTree_prop39CounterexampleTree p39AllEdges prop39Tree_mem_all
    0 2 (by decide) (fun v : Fin 8 ↦ !(v == 2 || v == 3)) (by decide) (by decide) (by decide)
    Wf {(⟨s(2, 3), by decide⟩ : ↥prop39CounterexampleTree.edgeSet)}
    hW (by simp [Wf, w₁]) (by decide) (by decide) 0 (by decide)
  obtain ⟨hw2, hp2⟩ := finTree_shadow isTree_prop39CounterexampleTree p39AllEdges prop39Tree_mem_all
    0 4 (by decide) (fun v : Fin 8 ↦ !(v == 4 || v == 5)) (by decide) (by decide) (by decide)
    Wf {(⟨s(4, 5), by decide⟩ : ↥prop39CounterexampleTree.edgeSet)}
    hW (by simp [Wf, w₂]) (by decide) (by decide) 0 (by decide)
  obtain ⟨hw3, hp3⟩ := finTree_shadow isTree_prop39CounterexampleTree p39AllEdges prop39Tree_mem_all
    1 6 (by decide) (fun v : Fin 8 ↦ !(v == 6)) (by decide) (by decide) (by decide)
    Wf ∅ hW (by simp [Wf, w₃]) (by decide) (by decide) 1 (by decide)
  obtain ⟨hw4, hp4⟩ := finTree_shadow isTree_prop39CounterexampleTree p39AllEdges prop39Tree_mem_all
    1 7 (by decide) (fun v : Fin 8 ↦ !(v == 7)) (by decide) (by decide) (by decide)
    Wf ∅ hW (by simp [Wf, w₄]) (by decide) (by decide) 1 (by decide)
  have hext : Set.hullExt prop39CounterexampleTree.treeEdgeConvexity (Wf : Set _) =
      {w₁, w₂, w₃, w₄} := by
    ext e
    exact ⟨fun he ↦ by simpa [Wf] using
        Set.hullExt_subset prop39CounterexampleTree.treeEdgeConvexity (Wf : Set _) he,
      by rintro (rfl | rfl | rfl | rfl); exacts [hw1, hw2, hw3, hw4]⟩
  have hsig : edgeNontrivialSignature prop39CounterexampleTree (Wf : Set _) = (2, 2) := by
    rw [edgeNontrivialSignature_def, hext]
    refine Prod.ext
      (ncard_filter_four h12 _ hp1 hp2 (by rw [hp3]; decide) (by rw [hp4]; decide)) ?_
    rw [show ({w₁, w₂, w₃, w₄} : Set ↥prop39CounterexampleTree.edgeSet) = {w₃, w₄, w₁, w₂} by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    exact ncard_filter_four h34 _ hp3 hp4 (by rw [hp1]; decide) (by rw [hp2]; decide)
  have hnim : Set.avoidanceNim prop39CounterexampleTree.treeEdgeConvexity (Wf : Set _) = 3 :=
    ((prop39_avoidanceNim_nontrivial isTree_prop39CounterexampleTree hW).2 hpty_univ).2.2.2
      ⟨by rw [hsig], by rw [hsig]; decide⟩
  have hWeq : ({w₁, w₂, w₃, w₄} : Set ↥prop39CounterexampleTree.edgeSet) = (Wf : Set _) := by
    ext x; simp [Wf]
  rw [hWeq]; exact ⟨hpty_univ, hsig, hnim, by rw [hnim]; decide⟩

end Proposition39

section Corollary40AndTheorem41

private lemma treeEdge_avoidanceNim_mem_spectrum {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {W : Set ↥T.edgeSet} (hW : W.Nonempty) :
    Set.avoidanceNim T.treeEdgeConvexity W ∈ ({0, 1, 2, 3} : Set ℕ) := by
  by_cases hnt : W.Nontrivial
  · have h := prop39_avoidanceNim_nontrivial hT hnt
    set e := (edgeNontrivialSignature T W).1; set o := (edgeNontrivialSignature T W).2
    rcases pty_eq_zero_or_one (Set.univ : Set ↥T.edgeSet) with hp | hp <;>
      [obtain ⟨h1, h2, h3, h4⟩ := h.1 hp; obtain ⟨h1, h2, h3, h4⟩ := h.2 hp] <;>
      rcases lt_trichotomy o e with hlt | heq | hgt <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    all_goals first
      | (have := h2 hlt; omega)
      | (have := h1 hgt; omega)
      | (by_cases hm : o % 2 = 1 <;> [have := h3 ⟨heq, hm⟩; have := h4 ⟨heq, by omega⟩] <;> omega)
  · obtain ⟨w, hw⟩ := hW
    have hW_eq : W = {w} := by
      ext x; exact ⟨fun hx ↦ by_contra fun hne ↦ hnt ⟨x, hx, w, hw, hne⟩, fun hx ↦ hx ▸ hw⟩
    subst hW_eq
    have h := prop38_avoidanceNim_singleton hT w
    rcases Nat.eq_zero_or_pos (edgeSingletonSignature T w).1 with he0 | he1 <;>
      rcases Nat.eq_zero_or_pos (edgeSingletonSignature T w).2 with ho0 | ho1
    · rw [h.2.1 ⟨he0, ho0⟩]; simp
    · rw [h.2.2.2.1 ⟨he0, ho1⟩]; simp
    · rw [h.2.2.1 ⟨he1, ho0⟩]; simp
    · rw [h.2.2.2.2 ⟨by omega, by omega⟩]; simp

private lemma image_mapEdgeSet_treeEdgeConvexity {V₁ V₂ : Type*}
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (ψ : G ≃g H) :
    Set.image ψ.mapEdgeSet '' G.treeEdgeConvexity = H.treeEdgeConvexity := by
  have hmem : ∀ K : Set ↥G.edgeSet,
      K ∈ G.treeEdgeConvexity ↔ ψ.mapEdgeSet '' K ∈ H.treeEdgeConvexity := by
    intro K; rw [SimpleGraph.mem_treeEdgeConvexity_iff, SimpleGraph.mem_treeEdgeConvexity_iff]
    refine SimpleGraph.Iso.preconnected_iff ?_
    refine
      { toFun := fun v ↦ ⟨ψ v.1, by
          rcases SimpleGraph.mem_edgeIncVerts_iff.mp v.2 with ⟨e, he, hv⟩
          exact SimpleGraph.mem_edgeIncVerts_iff.mpr
            ⟨ψ.mapEdgeSet e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨v.1, hv, rfl⟩⟩⟩
        invFun := fun w ↦ ⟨ψ.symm w.1, by
          rcases SimpleGraph.mem_edgeIncVerts_iff.mp w.2 with ⟨_, ⟨e, he, rfl⟩, hw⟩
          rcases Sym2.mem_map.mp hw with ⟨v, hv, hvw⟩
          rw [← hvw]; simpa using SimpleGraph.mem_edgeIncVerts_iff.mpr ⟨e, he, hv⟩⟩
        left_inv := fun v ↦ by ext; simp
        right_inv := fun w ↦ by ext; simp
        map_rel_iff' := fun {u v} ↦ by
          simp only [SimpleGraph.edgeInducedGraph_adj, Set.mem_image, exists_exists_and_eq_and]
          exact ⟨fun ⟨e, he, hEq⟩ ↦ ⟨e, he, Sym2.map.injective ψ.injective hEq⟩,
            fun ⟨e, he, hEq⟩ ↦ ⟨e, he, congrArg (Sym2.map ψ) hEq⟩⟩ }
  have hLL : ∀ L : Set ↥H.edgeSet, ψ.mapEdgeSet '' (ψ.mapEdgeSet.symm '' L) = L := fun L ↦ by
    rw [← Set.image_comp, ψ.mapEdgeSet.self_comp_symm, Set.image_id]
  ext L; exact ⟨fun ⟨K, hK, hEq⟩ ↦ hEq ▸ (hmem K).mp hK,
    fun hL ↦ ⟨ψ.mapEdgeSet.symm '' L, (hmem _).mpr ((hLL L).symm ▸ hL), hLL L⟩⟩

private lemma exists_ulift_treeEdge_avoidanceNim.{u} {V₀ : Type} [Finite V₀]
    {T₀ : SimpleGraph V₀} (hT₀ : T₀.IsTree) {W₀ : Set ↥T₀.edgeSet} (hW₀ : W₀.Nonempty)
    {k : ℕ} (hnim : Set.avoidanceNim T₀.treeEdgeConvexity W₀ = k) :
    ∃ (V : Type u) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree) (W : Set ↥T.edgeSet),
      W.Nonempty ∧ Set.avoidanceNim T.treeEdgeConvexity W = k := by
  let T : SimpleGraph (ULift.{u} V₀) := T₀.comap ULift.down
  let φ : T ≃g T₀ := SimpleGraph.Iso.comap Equiv.ulift T₀
  refine ⟨ULift.{u} V₀, inferInstance, T, (SimpleGraph.Iso.isTree_iff φ).mpr hT₀,
    φ.symm.mapEdgeSet '' W₀, hW₀.image _, ?_⟩
  rw [← hnim, ← Set.avoidanceNim_congr_of_equiv T₀.treeEdgeConvexity W₀ φ.symm.mapEdgeSet,
    image_mapEdgeSet_treeEdgeConvexity φ.symm]

private lemma exists_treeEdge_avoidanceNim_of_mem.{u} {k : ℕ} (hk : k ∈ ({0, 1, 2, 3} : Set ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree) (W : Set ↥T.edgeSet),
      W.Nonempty ∧ Set.avoidanceNim T.treeEdgeConvexity W = k := by
  rcases hk with rfl | rfl | rfl | rfl
  · let w := pathEdge 2 0 (by decide)
    have hT2 : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph_add_one 1
    have hEmpty : (SimpleGraph.pathGraph 2).treeDeletedEdgesComponents {w} = ∅ := by
      rw [pathGraph_deletedEdges_cut_set hT2 0 (by decide) ∅ ∅
        (pathGraph_filter_le_zero 2) (pathGraph_filter_ge_last 1)]; simp
    have hsig : edgeSingletonSignature (SimpleGraph.pathGraph 2) w = (0, 0) := by
      rw [edgeSingletonSignature_def, hEmpty]; simp
    exact exists_ulift_treeEdge_avoidanceNim.{u} hT2 (Set.singleton_nonempty w)
      ((prop38_avoidanceNim_singleton hT2 w).2.1 ⟨congrArg Prod.fst hsig, congrArg Prod.snd hsig⟩)
  · let w := pathEdge 3 0 (by decide); let e12 := pathEdge 3 1 (by decide)
    have hT3 : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    have hEb : ({e : ↥(SimpleGraph.pathGraph 3).edgeSet | ∀ v ∈ e.1, 1 ≤ v.1} : Set _) =
        {e12} := by
      ext e; obtain ⟨i, hi, rfl⟩ := exists_eq_pathEdge e
      simp only [e12, Set.mem_ofPred_eq, forall_mem_pathEdge_ge, Set.mem_singleton_iff,
        pathEdge_inj_iff]; omega
    have hcomp : (SimpleGraph.pathGraph 3).treeDeletedEdgesComponents {w} = {({e12} : Set _)} := by
      rw [pathGraph_deletedEdges_cut_set hT3 0 (by decide) ∅ {e12} (pathGraph_filter_le_zero 3) hEb]
      ext E; simp
    have hsig : edgeSingletonSignature (SimpleGraph.pathGraph 3) w = (0, 1) := by
      have hp := pty_singleton e12
      rw [edgeSingletonSignature_def, hcomp,
        sep_singleton_of_neg _ (fun E ↦ pty E = 0) (by rw [hp]; decide),
        sep_singleton_of_pos _ (fun E ↦ pty E = 1) hp, Set.ncard_empty, Set.ncard_singleton]
    exact exists_ulift_treeEdge_avoidanceNim.{u} hT3 (Set.singleton_nonempty w)
      ((prop38_avoidanceNim_singleton hT3 w).2.2.2.1 ⟨congrArg Prod.fst hsig, by rw [hsig]⟩)
  · obtain ⟨_, _, hnim, _⟩ := prop39_counterexample_odd_eq_odd
    exact exists_ulift_treeEdge_avoidanceNim.{u} SimpleGraph.isTree_pathGraph4
      ⟨_, Set.mem_insert _ _⟩ hnim
  · obtain ⟨_, _, hnim, _⟩ := prop39_counterexample_odd_eq_even
    exact exists_ulift_treeEdge_avoidanceNim.{u} isTree_prop39CounterexampleTree
      ⟨_, Set.mem_insert _ _⟩ hnim

/-- The spectrum of Nim-numbers of nonempty avoidance games on edge geometries of finite trees is
`{0, 1, 2, 3}`. -/
theorem cor40_treeEdge_spectrum.{u} :
    {k : ℕ | ∃ (V : Type u) (_ : Finite V) (T : SimpleGraph V) (_ : T.IsTree)
      (W : Set ↥T.edgeSet), W.Nonempty ∧ Set.avoidanceNim T.treeEdgeConvexity W = k} =
      {0, 1, 2, 3} := by
  ext k; refine ⟨?_, fun hk ↦ exists_treeEdge_avoidanceNim_of_mem.{u} hk⟩
  rintro ⟨V, _, T, hT, W, hW, rfl⟩; exact treeEdge_avoidanceNim_mem_spectrum hT hW

private lemma xor_mem_zero_one_two_three {a b : ℕ}
    (ha : a ∈ ({0, 1, 2, 3} : Set ℕ)) (hb : b ∈ ({0, 1, 2, 3} : Set ℕ)) :
    a ^^^ b ∈ ({0, 1, 2, 3} : Set ℕ) := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

private lemma foldr_xor_mem_zero_one_two_three :
    ∀ (l : List ℕ), (∀ x ∈ l, x ∈ ({0, 1, 2, 3} : Set ℕ)) →
      l.foldr (· ^^^ ·) 0 ∈ ({0, 1, 2, 3} : Set ℕ)
  | [], _ => Or.inl rfl
  | x :: xs, hl => by
    simp only [List.foldr_cons]
    exact xor_mem_zero_one_two_three (hl x List.mem_cons_self)
      (foldr_xor_mem_zero_one_two_three xs fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- The spectrum of Nim-numbers of two-game disjunctive sums (`Digraph.cartSum`) of nonempty
avoidance games on edge geometries of finite trees is `{0, 1, 2, 3}`. -/
theorem thm41_treeEdge_cartSum_spectrum.{u, v} :
    {k : ℕ | ∃ (V₁ : Type u) (V₂ : Type v) (_ : Finite V₁) (_ : Finite V₂)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
      (_ : T₁.IsTree) (_ : T₂.IsTree)
      (W₁ : Set ↥T₁.edgeSet) (W₂ : Set ↥T₂.edgeSet),
      W₁.Nonempty ∧ W₂.Nonempty ∧
      ((Set.avoidanceDigraph T₁.treeEdgeConvexity W₁).cartSum
        (Set.avoidanceDigraph T₂.treeEdgeConvexity W₂)).grundy
          (Digraph.cartSum_wellFounded_flip
            (Set.wellFounded_flip_avoidanceDigraph T₁.treeEdgeConvexity W₁)
            (Set.wellFounded_flip_avoidanceDigraph T₂.treeEdgeConvexity W₂))
          ((Set.isOutLocallyFinite_avoidanceDigraph T₁.treeEdgeConvexity W₁).cartSum
            (Set.isOutLocallyFinite_avoidanceDigraph T₂.treeEdgeConvexity W₂))
          (∅, ∅) = k} = {0, 1, 2, 3} := by
  ext k; refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨V₁, V₂, _, _, T₁, T₂, hT₁, hT₂, W₁, W₂, hW₁, hW₂, rfl⟩
    rw [avoidance_bouton_xor]
    exact xor_mem_zero_one_two_three
      (treeEdge_avoidanceNim_mem_spectrum hT₁ hW₁) (treeEdge_avoidanceNim_mem_spectrum hT₂ hW₂)
  · obtain ⟨V₀, _, T₀, hT₀, W₀, hW₀, hnim₀⟩ := exists_treeEdge_avoidanceNim_of_mem.{u} (Or.inl rfl)
    obtain ⟨V₁, _, T₁, hT₁, W₁, hW₁, hnim₁⟩ := exists_treeEdge_avoidanceNim_of_mem.{v} hk
    refine ⟨V₀, V₁, inferInstance, inferInstance, T₀, T₁, hT₀, hT₁, W₀, W₁, hW₀, hW₁, ?_⟩
    rw [avoidance_bouton_xor, hnim₀, hnim₁, Nat.zero_xor]

/-- The spectrum of Nim-numbers of arbitrary nonempty finite iterated disjunctive sums
(`iterCartSumDigraph`) of nonempty avoidance games on edge geometries of finite trees is
`{0, 1, 2, 3}`. -/
theorem thm41_treeEdge_iterCartSum_spectrum.{u} :
    {k : ℕ | ∃ (n : ℕ) (V : Fin (n + 1) → Type u) (_ : ∀ i, Finite (V i))
      (T : ∀ i, SimpleGraph (V i)) (_ : ∀ i, (T i).IsTree)
      (W : ∀ i, Set ↥(T i).edgeSet),
      (∀ i, (W i).Nonempty) ∧
      iterCartSumNim (fun i ↦ (T i).treeEdgeConvexity) W = k} = {0, 1, 2, 3} := by
  ext k; refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨n, V, hfin, T, hT, W, hW, rfl⟩
    rw [iterCartSumNim_eq_foldr_xor]
    refine foldr_xor_mem_zero_one_two_three _ fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact treeEdge_avoidanceNim_mem_spectrum (hT i) (hW i)
  · obtain ⟨V₀, hfin₀, T₀, hT₀, W₀, hW₀, hnim₀⟩ := exists_treeEdge_avoidanceNim_of_mem.{u} hk
    refine ⟨0, fun _ ↦ V₀, fun _ ↦ hfin₀, fun _ ↦ T₀, fun _ ↦ hT₀, fun _ ↦ W₀, fun _ ↦ hW₀, ?_⟩
    rw [iterCartSumNim_zero]; exact hnim₀

end Corollary40AndTheorem41

section Section6

/-- Conjecture that every nonnegative integer `k : ℕ` occurs as `Set.avoidanceNim C W` for some
finite convex geometry `C` and nonempty winning set `W`. -/
abbrev conjecture_avoidanceNim_spectrum.{u} : Prop :=
  Set.AvoidanceNimSpectrumConjecture.{u}

/-- Universe invariance of `conjecture_avoidanceNim_spectrum`: truth in universe `u` is equivalent
to truth in universe `0`. -/
theorem conjecture_avoidanceNim_spectrum_iff_zero.{u} :
    conjecture_avoidanceNim_spectrum.{u} ↔ conjecture_avoidanceNim_spectrum.{0} :=
  Set.avoidanceNimSpectrumConjecture_iff_zero

/-- Explicit realizations of Nim-numbers `0, 1, 2, 3, 4, 5` for avoidance games on finite convex
geometries with nonempty winning sets. -/
theorem section6_small_nim_witnesses.{u} {k : ℕ} (hk : k ≤ 5) :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      Set.IsConvexGeometryFamily C ∧ W.Nonempty ∧ Set.avoidanceNim C W = k :=
  Set.exists_avoidanceNim_eq_of_le_five hk

end Section6

end Papers.arxiv_2512_06267
