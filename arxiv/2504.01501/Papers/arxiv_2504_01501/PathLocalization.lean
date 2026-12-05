module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01501.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Vertex-Based Localization of the Erdős–Gallai Path Theorem

This module formalizes Theorem 2.1 (`th:main:path`) and its Section 2.1 recovery of the classical
Erdős–Gallai theorem for paths (`thm:path`) from `arXiv:2504.01501`.

## Main declarations

- `Papers.arxiv_2504_01501.two_mul_card_edgeFinset_le_sum_vertexPathWeight`: integer form
  `2 * |E(G)| ≤ ∑_{v ∈ V(G)} p(v)` of the localized Erdős–Gallai path bound.
- `Papers.arxiv_2504_01501.card_edgeFinset_le_sum_vertexPathWeight_div_two`: real-valued form
  `|E(G)| ≤ ∑_{v ∈ V(G)} p(v) / 2` of Theorem 2.1.
- `Papers.arxiv_2504_01501.two_mul_card_edgeFinset_eq_sum_iff_forall_component_isClique`,
  `Papers.arxiv_2504_01501.localized_erdos_gallai_path`: complete Theorem 2.1 (`th:main:path`),
  characterizing equality by every connected component of `G` inducing a clique.
- `Papers.arxiv_2504_01501.erdos_gallai_path_of_localized`: Section 2.1 recovery of the classical
  Erdős–Gallai path bound `|E(G)| ≤ n (k - 1) / 2` for `P_k`-free simple graphs (`k ≥ 1`), with
  equality if and only if every connected component of `G` is a clique of order `k`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.01501`):
- Theorem 2.1 (`th:main:path`) and Section 2.3 (`Proof of 2.1`):
  `two_mul_card_edgeFinset_le_sum_vertexPathWeight`,
  `card_edgeFinset_le_sum_vertexPathWeight_div_two`,
  `two_mul_card_edgeFinset_eq_sum_iff_forall_component_isClique`,
  `localized_erdos_gallai_path`.
- Section 2.1 (`recover`, Theorem 1.2 `thm:path`): `erdos_gallai_path_of_localized`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_01501

open Finset SimpleGraph

@[expose] public section

section PathLocalization

variable {V : Type*}

/-- Every connected component induces a clique if and only if adjacent vertices in the same
component are always connected (equivalently `G` is a disjoint union of cliques). -/
def AllComponentsCliques (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, G.IsClique C.supp

/-- Definitional expansion of `AllComponentsCliques`. -/
lemma allComponentsCliques_def (G : SimpleGraph V) :
    AllComponentsCliques G = ∀ C : G.ConnectedComponent, G.IsClique C.supp := rfl

/-- If `G` is connected, `AllComponentsCliques G` holds if and only if `G = ⊤`. -/
theorem allComponentsCliques_iff_eq_top_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    AllComponentsCliques G ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h C a ha b hb hab ↦ ?_⟩
  · ext u v
    simp only [top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
    let C := G.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr
      (ConnectedComponent.sound (hconn u v)).symm
    exact h C hu hv huv
  · rw [h]
    exact hab

/-- In a connected component `C`, the path weight of `x : C.supp` in `G.induce C.supp` equals
its path weight in `G`. -/
private lemma vertexPathWeight_induce_component_eq [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) [Fintype C.supp] (x : C.supp) :
    vertexPathWeight (G.induce C.supp) x = vertexPathWeight G x.1 := by
  apply le_antisymm (vertexPathWeight_induce_le G C.supp x)
  obtain ⟨a, b, p, hp, hx, hlen⟩ := exists_isPath_length_eq_vertexPathWeight G x.1
  have hmem : ∀ z ∈ p.support, z ∈ C.supp := by
    intro z hz
    have hxz : G.Reachable x.1 z :=
      (Walk.reachable_of_mem_support p.start_mem_support hx).symm.trans
        (Walk.reachable_of_mem_support p.start_mem_support hz)
    exact (ConnectedComponent.mem_supp_iff C z).mpr
      ((ConnectedComponent.sound hxz).symm.trans x.2)
  let p' : (G.induce C.supp).Walk ⟨a, hmem a p.start_mem_support⟩
      ⟨b, hmem b p.end_mem_support⟩ := p.induce C.supp hmem
  have hp' : p'.IsPath := by
    apply Walk.IsPath.mk'
    have hmap : p'.support.map Subtype.val = p.support := by
      simp [p', Walk.support_induce]
    exact List.Nodup.of_map Subtype.val (hmap ▸ hp.support_nodup)
  have hx' : x ∈ p'.support := by
    rw [Walk.support_induce, List.mem_attachWith]
    exact hx
  have hlen' : p'.length = p.length := by
    have h1 := Walk.length_support p'
    have h2 := Walk.length_support p
    have hmap : p'.support.map Subtype.val = p.support := by simp [p', Walk.support_induce]
    have hlen_supp : p'.support.length = p.support.length := by
      rw [← hmap, List.length_map]
    omega
  have hle := le_vertexPathWeight hp' hx'
  rwa [hlen', hlen] at hle

/-- Edge count decomposition across connected components of a finite simple graph. -/
private lemma card_edgeFinset_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp]
    [∀ C : G.ConnectedComponent, DecidableRel (G.induce C.supp).Adj] :
    G.edgeFinset.card = ∑ C : G.ConnectedComponent, (G.induce C.supp).edgeFinset.card := by
  classical
  rw [← Finset.card_sigma]
  refine (Finset.card_bij
    (s := (Finset.univ : Finset G.ConnectedComponent).sigma fun C ↦ (G.induce C.supp).edgeFinset)
    (t := G.edgeFinset)
    (fun p _ ↦ p.2.map Subtype.val)
    ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_sigma] at hp
    rw [mem_edgeFinset]
    rcases p with ⟨C, e⟩
    rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h := mem_edgeFinset.mp hp.2
    exact h
  · intro p₁ _ p₂ _ heq
    rcases p₁ with ⟨C₁, ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩⟩
    rcases p₂ with ⟨C₂, ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩⟩
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    have hC : C₁ = C₂ := by
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ConnectedComponent.eq_of_common_vertex ha₁ ha₂
      · exact ConnectedComponent.eq_of_common_vertex ha₁ hb₂
    subst hC
    exact Sigma.ext rfl (heq_of_eq (Sym2.map.injective Subtype.val_injective
      (by simpa [Sym2.eq_iff] using heq)))
  · intro e he
    rw [mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    let C := G.connectedComponentMk a
    have ha : a ∈ C.supp := rfl
    have hb : b ∈ C.supp := (ConnectedComponent.mem_supp_iff C b).mpr
      (ConnectedComponent.sound (Adj.reachable he)).symm
    refine ⟨⟨C, s(⟨a, ha⟩, ⟨b, hb⟩)⟩, ?_, rfl⟩
    exact mem_sigma.mpr ⟨mem_univ C, mem_edgeFinset.mpr he⟩

/-- Sum of `vertexPathWeight` decomposes across connected components. -/
private lemma sum_vertexPathWeight_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ v : V, vertexPathWeight G v =
      ∑ C : G.ConnectedComponent, ∑ x : C.supp, vertexPathWeight (G.induce C.supp) x := by
  classical
  have h1 : ∑ v : V, vertexPathWeight G v =
      ∑ p : Σ C : G.ConnectedComponent, C.supp, vertexPathWeight G p.2.1 :=
    (Equiv.sum_comp (G.verticesEquivSigmaConnectedComponent).symm
      (fun v ↦ vertexPathWeight G v)).symm
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact (vertexPathWeight_induce_component_eq G C x).symm

/-- Splitting edges of `G` into edges avoiding `x` and edges incident to `x`. -/
private lemma card_edgeFinset_eq_induce_ne_add_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    [DecidableRel (G.induce {y : V | y ≠ x}).Adj] :
    G.edgeFinset.card = (G.induce {y : V | y ≠ x}).edgeFinset.card + G.degree x := by
  rw [← Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ x ∈ e), add_comm]
  congr 1
  · refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_).symm
    · intro e he
      rw [mem_edgeFinset] at he
      rw [mem_filter, mem_edgeFinset]
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨he, by simp only [Sym2.map_mk, Sym2.mem_iff, not_or]; exact ⟨ha.symm, hb.symm⟩⟩
    · intro e he
      rw [mem_filter, mem_edgeFinset] at he
      rcases e with ⟨a, b⟩
      exact ⟨s(⟨a, fun h ↦ he.2 (by simp [h])⟩, ⟨b, fun h ↦ he.2 (by simp [h])⟩),
        by simpa using he.1, rfl⟩
  · rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun y _ ↦ s(x, y))
      (fun y hy ↦ mem_filter.mpr ⟨(mem_edgeFinset.mpr ((mem_neighborFinset G x y).mp hy)), by simp⟩)
      (fun y₁ _ y₂ _ heq ↦ by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
        · exact h
        · exact h₂.trans h₁) ?_).symm
    intro e he
    rw [mem_filter, mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp he.2 with rfl | rfl
    · exact ⟨b, (mem_neighborFinset G x b).mpr he.1, rfl⟩
    · exact ⟨a, (mem_neighborFinset G x a).mpr he.1.symm, Sym2.eq_swap⟩

/-- Cross-chord dichotomy for a longest path `p` of length `L ≥ 2` in a finite graph `G`:
either `G` contains a cycle of length `L + 1` with the same support as `p`, or
`G.degree u + G.degree v ≤ L`. -/
private lemma longest_path_cycle_or_degree_sum_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hL : 2 ≤ p.length)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    (∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length = p.length + 1 ∧
      ∀ z, z ∈ c.support ↔ z ∈ p.support) ∨
    G.degree u + G.degree v ≤ p.length := by
  classical
  have mem_end_adj (x y w : V) (q : G.Walk x y) (hq : q.IsPath)
      (hqmax : ∀ ⦃a b : V⦄ (r : G.Walk a b), r.IsPath → r.length ≤ q.length)
      (hadj : G.Adj x w) : w ∈ q.support := by
    by_contra hw
    have hlen := hqmax (Walk.cons hadj.symm q) (hq.cons hw)
    rw [Walk.length_cons] at hlen
    omega
  let A : Finset ℕ := (Finset.range p.length).filter fun i ↦ G.Adj u (p.getVert (i + 1))
  let B : Finset ℕ := (Finset.range p.length).filter fun i ↦ G.Adj v (p.getVert i)
  have hdegU : G.degree u = A.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun i _ ↦ p.getVert (i + 1))
      (fun i hi ↦ (mem_neighborFinset G u _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega) ?_).symm
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_end_adj u v w p hp hmax hw)
    have hj0 : j ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show j - 1 + 1 = j by omega]⟩,
      by congr 1; omega⟩
  have hdegV : G.degree v = B.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun i _ ↦ p.getVert i)
      (fun i hi ↦ (mem_neighborFinset G v _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        exact hp.getVert_injOn (by simp; omega) (by simp; omega) heq) ?_).symm
    intro w hw
    rw [mem_neighborFinset] at hw
    have hmax_rev : ∀ ⦃a b : V⦄ (r : G.Walk a b), r.IsPath → r.length ≤ p.reverse.length :=
      fun a b r hr ↦ by simpa using hmax r hr
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      (by simpa using mem_end_adj v u w p.reverse hp.reverse hmax_rev hw)
    have hiL : i ≠ p.length := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩, rfl⟩
  by_cases hdisj : Disjoint A B
  · right
    rw [hdegU, hdegV, ← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (card_range p.length)
  · left
    obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hdisj
    simp only [A, B, mem_filter, mem_range] at hiA hiB
    obtain ⟨hiL, hadjU⟩ := hiA
    obtain ⟨_, hadjV⟩ := hiB
    let P₁ : G.Walk u (p.getVert i) := p.take i
    let P₂ : G.Walk (p.getVert (i + 1)) v := p.drop (i + 1)
    have hP₁_len : P₁.length = i := by simp [P₁, Nat.min_eq_left hiL.le]
    have hP₁_mem : ∀ z, z ∈ P₁.support ↔ ∃ j ≤ i, p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦
          ⟨j, hP₁_len ▸ hj, by rw [← h, Walk.take_getVert, min_eq_right (hP₁_len ▸ hj)]⟩,
        fun ⟨j, hji, h⟩ ↦ ⟨j, by rw [Walk.take_getVert, min_eq_right hji, h], hP₁_len.symm ▸ hji⟩⟩
    have hP₂_mem : ∀ z, z ∈ P₂.support ↔
        ∃ j, i + 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦ ⟨i + 1 + j, by omega, by rw [Walk.drop_length] at hj; omega,
          by rw [← h, Walk.drop_getVert]⟩,
        fun ⟨j, hij, hjL, h⟩ ↦ ⟨j - (i + 1),
          by rw [Walk.drop_getVert, show i + 1 + (j - (i + 1)) = j by omega, h],
          by rw [Walk.drop_length]; omega⟩⟩
    have hdisjP : P₁.support.Disjoint P₂.support := fun z hz₁ hz₂ ↦ by
      obtain ⟨j₁, hj₁, rfl⟩ := (hP₁_mem z).mp hz₁
      obtain ⟨j₂, hj₂, hj₂L, heq⟩ := (hP₂_mem _).mp hz₂
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hne_edge : s(u, p.getVert (i + 1)) ≠ s(v, p.getVert i) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv, _⟩ | ⟨hui, hvi⟩
      · have : (0 : ℕ) = p.length :=
          hp.getVert_injOn (by simp) (by simp) (by simpa using huv)
        omega
      · have h1 : (0 : ℕ) = i :=
          hp.getVert_injOn (by simp) (by simp; omega) (by simpa using hui)
        have h2 : i + 1 = p.length :=
          hp.getVert_injOn (by simp; omega) (by simp) (by simpa using hvi)
        omega
    let c : G.Walk u u := Walk.cons hadjU (P₂.append (Walk.cons hadjV P₁.reverse))
    refine ⟨u, c, (hp.take i).isCycle_cons_append_cons_reverse (hp.drop (i + 1)) hdisjP
        hadjU hadjV hne_edge, ?_, fun z ↦ ?_⟩
    · simp only [c, P₁, P₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length, Nat.min_eq_left hiL.le]; omega
    · simp only [c, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse]
      rw [hP₁_mem, hP₂_mem, Walk.mem_support_iff_exists_getVert]
      refine ⟨?_, fun ⟨j, hj, hjL⟩ ↦ if hji : j ≤ i then Or.inr (Or.inr (Or.inr ⟨j, hji, hj⟩))
        else Or.inr (Or.inl ⟨j, by omega, hjL, hj⟩)⟩
      rintro (rfl | ⟨j, _, hjL, rfl⟩ | rfl | ⟨j, hji, rfl⟩)
      · exact ⟨0, by simp, Nat.zero_le _⟩
      · exact ⟨j, rfl, hjL⟩
      · exact ⟨p.length, by simp, le_rfl⟩
      · exact ⟨j, rfl, by omega⟩

/-- In a graph whose connected components are all cliques, `2 * |E(G)| = ∑_v p(v)`. -/
theorem two_mul_card_edgeFinset_eq_sum_of_allComponentsCliques [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcl : AllComponentsCliques G) :
    2 * G.edgeFinset.card = ∑ v : V, vertexPathWeight G v := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  rw [card_edgeFinset_eq_sum_connectedComponent G, sum_vertexPathWeight_eq_sum_connectedComponent G,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hC_top : G.induce C.supp = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun h ↦ h.ne, fun hab ↦ hcl C ha hb hab⟩
  have hedges_eq : (G.induce C.supp).edgeFinset = (⊤ : SimpleGraph C.supp).edgeFinset := by
    ext e
    rcases e with ⟨x, y⟩
    simp [hC_top]
  have hedges_card : (G.induce C.supp).edgeFinset.card =
      Fintype.card C.supp * (Fintype.card C.supp - 1) / 2 := by
    rw [hedges_eq, card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
  have hweights : ∑ x : C.supp, vertexPathWeight (G.induce C.supp) x =
      Fintype.card C.supp * (Fintype.card C.supp - 1) := by
    simp only [hC_top, vertexPathWeight_top, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hedges_card, hweights]
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)

end PathLocalization

section PathLocalizationInduction

universe u

private lemma card_eq_length_add_one_of_cycle_cover {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {u v a : V} {p : G.Walk u v} {c : G.Walk a a}
    (hp : p.IsPath) (hc : c.IsCycle) (hlen : c.length = p.length + 1)
    (hsupp : ∀ z, z ∈ c.support ↔ z ∈ p.support)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    Fintype.card V = p.length + 1 := by
  classical
  have hall : ∀ w : V, w ∈ p.support := by
    intro w
    by_contra hw
    have hwc : w ∉ c.support := fun h ↦ hw ((hsupp w).mp h)
    obtain ⟨W⟩ := hconn.preconnected w a
    obtain ⟨b, B, _, _, hbF, hBF, _⟩ :=
      Walk.exists_eq_append_of_exists_mem_support c.support.toFinset W
        ⟨a, W.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
    have hbc : b ∈ c.support := List.mem_toFinset.mp hbF
    have hBne : ¬ B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
    have hadj : G.Adj B.penultimate b := B.adj_penultimate hBne
    have hxc : B.penultimate ∉ c.support := fun h ↦
      hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
        hadj.ne (List.mem_toFinset.mpr h)
    obtain ⟨z, q, hq, hqlen, hqsupp⟩ := hc.exists_isPath_from_mem_support hbc
    have hle := hmax (Walk.cons hadj q) (hq.cons fun h ↦ hxc ((hqsupp _).mp h))
    rw [Walk.length_cons, hqlen, hlen] at hle
    omega
  have hcard : p.support.toFinset = Finset.univ := by ext w; simp [hall w]
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = p.support.toFinset.card := by rw [hcard]
    _ = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
    _ = p.length + 1 := Walk.length_support p

/-- Canonical path `m → m - 1 → ... → 0` inside a clique of size `k + 1`. -/
private def cliquePathFrom {V : Type u} {G : SimpleGraph V} {k : ℕ} (g : Fin (k + 1) → V)
    (hg_adj : ∀ i j : Fin (k + 1), i ≠ j → G.Adj (g i) (g j)) :
    ∀ (m : ℕ) (hm : m < k + 1), G.Walk (g ⟨m, hm⟩) (g 0)
  | 0, _ => .nil
  | m + 1, hm =>
    Walk.cons (hg_adj ⟨m + 1, hm⟩ ⟨m, by omega⟩ (by simp [Fin.ext_iff]))
      (cliquePathFrom g hg_adj m (by omega))

private lemma cliquePathFrom_length {V : Type u} {G : SimpleGraph V} {k : ℕ} (g : Fin (k + 1) → V)
    (hg_adj : ∀ i j : Fin (k + 1), i ≠ j → G.Adj (g i) (g j)) :
    ∀ (m : ℕ) (hm : m < k + 1), (cliquePathFrom g hg_adj m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by simp [cliquePathFrom, cliquePathFrom_length g hg_adj m (by omega)]

private lemma cliquePathFrom_mem_imp {V : Type u} {G : SimpleGraph V} {k : ℕ} (g : Fin (k + 1) → V)
    (hg_adj : ∀ i j : Fin (k + 1), i ≠ j → G.Adj (g i) (g j)) :
    ∀ (m : ℕ) (hm : m < k + 1) (x : V),
      x ∈ (cliquePathFrom g hg_adj m hm).support → ∃ j ≤ m, ∃ hj : j < k + 1, g ⟨j, hj⟩ = x
  | 0, hm, x, hx => by
    rw [cliquePathFrom] at hx
    have hxeq : x = g ⟨0, hm⟩ := by
      cases hx with
      | head => rfl
      | tail _ h => cases h
    exact ⟨0, le_rfl, hm, hxeq.symm⟩
  | m + 1, hm, x, hx => by
    simp only [cliquePathFrom, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨m + 1, le_rfl, hm, rfl⟩
    · obtain ⟨j, hjm, hj, rfl⟩ := cliquePathFrom_mem_imp g hg_adj m (by omega) x hx
      exact ⟨j, by omega, hj, rfl⟩

private lemma cliquePathFrom_isPath {V : Type u} {G : SimpleGraph V} {k : ℕ} (g : Fin (k + 1) → V)
    (hg_inj : Function.Injective g)
    (hg_adj : ∀ i j : Fin (k + 1), i ≠ j → G.Adj (g i) (g j)) :
    ∀ (m : ℕ) (hm : m < k + 1), (cliquePathFrom g hg_adj m hm).IsPath
  | 0, _ => .nil
  | m + 1, hm =>
    (cliquePathFrom_isPath g hg_inj hg_adj m (by omega)).cons fun hmem ↦ by
      obtain ⟨j, hjm, hj, heq⟩ := cliquePathFrom_mem_imp g hg_adj m (by omega) _ hmem
      have := congrArg Fin.val (hg_inj heq)
      dsimp at this
      omega

/-- Core strong induction proving both `2 * |E(G)| ≤ ∑_v p(v)` and the necessity of
`AllComponentsCliques G` for equality. -/
private theorem two_mul_card_edgeFinset_le_and_eq_imp_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      2 * G.edgeFinset.card ≤ ∑ v : V, vertexPathWeight G v ∧
        (2 * G.edgeFinset.card = ∑ v : V, vertexPathWeight G v → AllComponentsCliques G) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn
    classical
    by_cases hcard1 : Fintype.card V ≤ 1
    · have hemp : G.edgeFinset = ∅ := by
        ext e
        simp only [mem_edgeFinset, Finset.notMem_empty, iff_false]
        rcases e with ⟨a, b⟩
        intro hadj
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1
        exact hadj.ne (Subsingleton.elim a b)
      have hsum0 : ∑ v : V, vertexPathWeight G v = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        apply Nat.eq_zero_of_le_zero
        have := vertexPathWeight_lt_card G v
        omega
      refine ⟨by simp [hemp, hsum0], fun _ C a ha b hb hab ↦ ?_⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1
      exact absurd (Subsingleton.elim a b) hab
    · by_cases hconn : G.Connected
      · have hne : Nonempty V := hconn.nonempty
        let k : ℕ := (Finset.univ.image (vertexPathWeight G)).max' (Finset.univ_nonempty.image _)
        have hk_ge : ∀ v : V, vertexPathWeight G v ≤ k := fun v ↦
          Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ (vertexPathWeight G)
          Finset.univ_nonempty
        have hu₀_eq : vertexPathWeight G u₀ = k :=
          le_antisymm (hk_ge u₀) (Finset.max'_le _ _ _ fun y hy ↦ by
            obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
            exact hu₀ w (Finset.mem_univ w))
        have hmax_all : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ k := fun a b q hq ↦
          (le_vertexPathWeight hq q.start_mem_support).trans (hk_ge a)
        have hk1 : 1 ≤ k := by
          obtain ⟨x⟩ := hne
          obtain ⟨y, hyx⟩ : ∃ y, y ≠ x := Fintype.exists_ne_of_one_lt_card (by omega) x
          obtain ⟨q, hq⟩ := (hconn x y).exists_isPath
          have hq1 : 1 ≤ q.length := by
            cases q with
            | nil => exact absurd rfl hyx
            | cons _ _ => simp
          exact hq1.trans (hmax_all q hq)
        by_cases hcase1 : ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = k ∧ G.Adj a b
        · -- Case 1: a path of length `k` has adjacent endpoints
          obtain ⟨a, b, p, hp, hplen, hadj⟩ := hcase1
          by_cases hk1_eq : k = 1
          · -- `k = 1` and `G` is connected: `G` is `K_2`
            have hall_ab : ∀ w : V, w = a ∨ w = b := by
              intro w
              by_contra hnot
              push Not at hnot
              obtain ⟨q, hq⟩ := (hconn w a).exists_isPath
              cases q with
              | nil => exact hnot.1 rfl
              | cons hwx q' =>
                rename_i x
                have hxb : x ≠ b := by
                  intro hxb_eq
                  subst hxb_eq
                  have hpath2 : (Walk.cons hwx (Walk.cons hadj.symm .nil)).IsPath :=
                    Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hadj.ne'])) (by
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, not_or]
                      exact ⟨hnot.2, by simp [hnot.1]⟩)
                  have hle2 := hmax_all _ hpath2
                  simp only [Walk.length_cons, Walk.length_nil] at hle2
                  omega
                cases q' with
                | nil =>
                  have hpath2 : (Walk.cons hwx (Walk.cons hadj .nil)).IsPath :=
                    Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hadj.ne])) (by
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, not_or]
                      exact ⟨hnot.1, by simp [hnot.2]⟩)
                  have hle2 := hmax_all _ hpath2
                  simp only [Walk.length_cons, Walk.length_nil] at hle2
                  omega
                | cons hxy q'' =>
                  have hlen2 : 2 ≤ (Walk.cons hwx (Walk.cons hxy q'')).length := by simp
                  have hle2 := hmax_all _ hq
                  omega
            have htop : G = ⊤ := by
              ext x y
              simp only [top_adj]
              refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
              rcases hall_ab x with rfl | rfl <;> rcases hall_ab y with rfl | rfl
              · exact absurd rfl hxy
              · exact hadj
              · exact hadj.symm
              · exact absurd rfl hxy
            have hcard2 : Fintype.card V = 2 := by
              have hsub : (Finset.univ : Finset V) = {a, b} := by
                ext w
                simp only [mem_univ, mem_insert, mem_singleton, true_iff]
                exact hall_ab w
              rw [← Finset.card_univ, hsub, Finset.card_pair hadj.ne]
            have hsum_w : ∑ v : V, vertexPathWeight G v = 2 := by
              simp [htop, vertexPathWeight_top, hcard2]
            have hcard_e : G.edgeFinset.card = 1 := by
              have hdeg : ∀ v : V, G.degree v = 1 := fun v ↦ by
                rw [← card_neighborFinset_eq_degree]
                have hnb : G.neighborFinset v = if v = a then {b} else {a} := by
                  ext z
                  rw [mem_neighborFinset]
                  split_ifs with hva
                  · subst hva
                    simp only [mem_singleton]
                    refine ⟨fun hvz ↦ (hall_ab z).resolve_left hvz.ne', fun hzb ↦ hzb ▸ hadj⟩
                  · have hvb : v = b := (hall_ab v).resolve_left hva
                    subst hvb
                    simp only [mem_singleton]
                    refine ⟨fun hbz ↦ (hall_ab z).resolve_right hbz.ne', fun hzb ↦ hzb ▸ hadj.symm⟩
                rw [hnb]
                split_ifs <;> simp
              have hsumd : ∑ v : V, G.degree v = 2 := by simp [hdeg, hcard2]
              have := G.sum_degrees_eq_twice_card_edges
              omega
            refine ⟨by omega, fun _ ↦ (allComponentsCliques_iff_eq_top_of_connected hconn).mpr htop⟩
          · -- `2 ≤ k`: `Walk.cons hadj.symm p` is a cycle of length `k + 1`
            have hk2 : 2 ≤ k := by omega
            let c : G.Walk b b := Walk.cons hadj.symm p
            have hc : c.IsCycle :=
              Walk.isCycle_iff_isPath_tail_and_le_length.mpr
                ⟨by simpa [c] using hp, by simp [c, hplen]; omega⟩
            have hcard_eq : Fintype.card V = k + 1 := by
              have := card_eq_length_add_one_of_cycle_cover hconn hp hc (by simp [c, hplen])
                (fun z ↦ by
                  simp only [c, Walk.support_cons, List.mem_cons]
                  exact ⟨fun h ↦ h.elim (fun hzb ↦ hzb ▸ p.end_mem_support) id, Or.inr⟩)
                (fun x y q hq ↦ hplen ▸ hmax_all q hq)
              omega
            have hweights_k : ∀ w : V, vertexPathWeight G w = k := by
              intro w
              apply le_antisymm (hk_ge w)
              have hall : w ∈ p.support := by
                by_contra hw
                have hwc : w ∉ c.support := by
                  simp only [c, Walk.support_cons, List.mem_cons, not_or]
                  exact ⟨fun hwb ↦ hw (hwb ▸ p.end_mem_support), hw⟩
                obtain ⟨W⟩ := hconn.preconnected w b
                obtain ⟨b', B, _, _, hbF, hBF, _⟩ :=
                  Walk.exists_eq_append_of_exists_mem_support c.support.toFinset W
                    ⟨b, W.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
                have hbc : b' ∈ c.support := List.mem_toFinset.mp hbF
                have hBne : ¬ B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
                have hadjB : G.Adj B.penultimate b' := B.adj_penultimate hBne
                have hxc : B.penultimate ∉ c.support := fun h ↦
                  hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
                    hadjB.ne (List.mem_toFinset.mpr h)
                obtain ⟨z, r, hr, hrlen, hrsupp⟩ := hc.exists_isPath_from_mem_support hbc
                have hle := hmax_all (Walk.cons hadjB r) (hr.cons fun h ↦ hxc ((hrsupp _).mp h))
                rw [Walk.length_cons, hrlen] at hle
                simp [c, hplen] at hle
              have hw_c : w ∈ c.support := List.mem_cons_of_mem b hall
              obtain ⟨x, q, hq, hqlen, _⟩ := hc.exists_isPath_from_mem_support hw_c
              have hle := le_vertexPathWeight hq q.start_mem_support
              rw [hqlen] at hle
              simp only [c, Walk.length_cons, hplen] at hle
              omega
            have hsum_k : ∑ w : V, vertexPathWeight G w = (k + 1) * k := by
              simp [hweights_k, hcard_eq]
            have hedge_le : 2 * G.edgeFinset.card ≤ (k + 1) * k := by
              rw [← G.sum_degrees_eq_twice_card_edges]
              calc ∑ w : V, G.degree w ≤ ∑ _w : V, k :=
                    Finset.sum_le_sum fun w _ ↦ by
                      have := G.degree_lt_card_verts w
                      omega
                _ = (k + 1) * k := by simp [hcard_eq]
            refine ⟨by omega, fun heq ↦ ?_⟩
            rw [allComponentsCliques_iff_eq_top_of_connected hconn]
            ext x y
            simp only [top_adj]
            refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
            by_contra hnotadj
            have hdeg_lt : G.degree x < k := by
              have hsub : G.neighborFinset x ⊆ Finset.univ.erase x ∩ Finset.univ.erase y := by
                intro z hz
                rw [mem_neighborFinset] at hz
                simp only [mem_inter, mem_erase, mem_univ, and_true]
                exact ⟨hz.ne', fun hzy ↦ hnotadj (hzy ▸ hz)⟩
              have hcard_sub : (Finset.univ.erase x ∩ Finset.univ.erase y).card = k - 1 := by
                have h1 : (Finset.univ.erase x).card = k := by simp [hcard_eq]
                have hy_mem : y ∈ Finset.univ.erase x := mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
                have heq_sdiff : Finset.univ.erase x ∩ Finset.univ.erase y =
                    (Finset.univ.erase x).erase y := by ext z; simp [and_comm]
                rw [heq_sdiff, card_erase_of_mem hy_mem, h1]
              have hle := card_le_card hsub
              rw [card_neighborFinset_eq_degree, hcard_sub] at hle
              omega
            have hsum_lt : ∑ w : V, G.degree w < (k + 1) * k := by
              calc ∑ w : V, G.degree w < ∑ _w : V, k :=
                    Finset.sum_lt_sum (fun w _ ↦ by
                      have := G.degree_lt_card_verts w; omega) ⟨x, mem_univ x, hdeg_lt⟩
                _ = (k + 1) * k := by simp [hcard_eq]
            rw [← G.sum_degrees_eq_twice_card_edges, hsum_k] at heq
            omega
        · -- Case 2: no path of length `k` has adjacent endpoints
          push Not at hcase1
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk_eq1 : k = 1 := by omega
            obtain ⟨_, _, p, hp, _, hlen⟩ := exists_isPath_length_eq_vertexPathWeight G u₀
            rw [hu₀_eq, hk_eq1] at hlen
            cases p with
            | nil => simp at hlen
            | cons hadj p' =>
              cases p' with
              | cons _ _ => simp at hlen
              | nil => exact hcase1 _ _ (Walk.cons hadj .nil) hp (by simp [hk_eq1]) hadj
          obtain ⟨a₀, b₀, p₀, hp₀, _, hp₀_len⟩ := exists_isPath_length_eq_vertexPathWeight G u₀
          rw [hu₀_eq] at hp₀_len
          obtain ⟨v₀, vk, p, hp, hplen, hdeg_le⟩ :
              ∃ (v₀ vk : V) (p : G.Walk v₀ vk), p.IsPath ∧ p.length = k ∧
                G.degree vk ≤ G.degree v₀ := by
            by_cases hdeg : G.degree b₀ ≤ G.degree a₀
            · exact ⟨a₀, b₀, p₀, hp₀, hp₀_len, hdeg⟩
            · exact ⟨b₀, a₀, p₀.reverse, hp₀.reverse, by simp [hp₀_len], by omega⟩
          have hno_cyc : ∀ (a : V) (c : G.Walk a a), c.IsCycle → c.length ≠ k + 1 := by
            intro a c hc hclen
            cases hc_eq : c with
            | nil => exact absurd hc_eq hc.ne_nil
            | cons hadj q =>
              have hq_path : q.IsPath := by
                have hc' : (Walk.cons hadj q).IsCycle := hc_eq ▸ hc
                simpa using (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc').1
              have hq_len : q.length = k := by
                have := congrArg Walk.length hc_eq
                simp [hclen] at this
                omega
              exact hcase1 _ a q hq_path hq_len hadj.symm
          have hdeg_sum : G.degree v₀ + G.degree vk ≤ k := by
            rcases longest_path_cycle_or_degree_sum_le hp (hplen ▸ hk2)
              (fun a b q hq ↦ hplen ▸ hmax_all q hq) with ⟨a, c, hc, hclen, _⟩ | hle
            · exfalso
              exact hno_cyc a c hc (hclen.trans (by omega))
            · omega
          have hdeg_vk : 2 * G.degree vk ≤ k := by omega
          let S : Set V := {y : V | y ≠ vk}
          let G₁ : SimpleGraph S := G.induce S
          have hcard_S : Fintype.card S = n - 1 := by
            have hsub : (Finset.univ : Finset S).card = (Finset.univ.erase vk).card :=
              Finset.card_bij (fun x _ ↦ x.1)
                (fun x _ ↦ mem_erase.mpr ⟨x.2, mem_univ x.1⟩)
                (fun x _ y _ h ↦ Subtype.ext h)
                (fun y hy ↦ ⟨⟨y, (mem_erase.mp hy).1⟩, mem_univ _, rfl⟩)
            rw [Finset.card_univ, Finset.card_erase_of_mem (mem_univ vk), Finset.card_univ] at hsub
            omega
          obtain ⟨hih_le, hih_eq⟩ := ih (n - 1) (by omega) G₁ hcard_S
          have hsplit_edges : 2 * G.edgeFinset.card =
              2 * G₁.edgeFinset.card + 2 * G.degree vk := by
            have := card_edgeFinset_eq_induce_ne_add_degree G vk
            change G.edgeFinset.card = G₁.edgeFinset.card + G.degree vk at this
            omega
          have hsplit_weights : ∑ v : V, vertexPathWeight G v =
              (∑ x : S, vertexPathWeight G x.1) + vertexPathWeight G vk := by
            have h1 : ∑ x : S, vertexPathWeight G x.1 =
                ∑ y ∈ Finset.univ.erase vk, vertexPathWeight G y :=
              Finset.sum_bij (fun x _ ↦ x.1)
                (fun x _ ↦ mem_erase.mpr ⟨x.2, mem_univ x.1⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun y hy ↦ ⟨⟨y, (mem_erase.mp hy).1⟩, mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [← Finset.add_sum_erase Finset.univ (fun y ↦ vertexPathWeight G y) (mem_univ vk),
              add_comm, h1]
          have hweights_mono : ∑ x : S, vertexPathWeight G₁ x ≤ ∑ x : S, vertexPathWeight G x.1 :=
            Finset.sum_le_sum fun x _ ↦ vertexPathWeight_induce_le G S x
          have hvk_weight : vertexPathWeight G vk = k :=
            le_antisymm (hk_ge vk) (hplen ▸ le_vertexPathWeight hp p.end_mem_support)
          refine ⟨by omega, fun heq ↦ ?_⟩
          exfalso
          have hih_tight : 2 * G₁.edgeFinset.card = ∑ x : S, vertexPathWeight G₁ x := by omega
          have hweights_tight : ∀ x : S, vertexPathWeight G₁ x = vertexPathWeight G x.1 := by
            intro x
            by_contra hne_w
            have hlt_w : vertexPathWeight G₁ x < vertexPathWeight G x.1 :=
              lt_of_le_of_ne (vertexPathWeight_induce_le G S x) hne_w
            have hsum_lt := Finset.sum_lt_sum (fun y _ ↦ vertexPathWeight_induce_le G S y)
              ⟨x, mem_univ x, hlt_w⟩
            change ∑ y : S, vertexPathWeight G₁ y < ∑ y : S, vertexPathWeight G y.1 at hsum_lt
            omega
          have hcl₁ : AllComponentsCliques G₁ := hih_eq hih_tight
          have hv₀_ne : v₀ ≠ vk := by
            intro h
            subst h
            rw [Walk.isPath_iff_nil] at hp
            exact absurd hp.eq (by intro h0; cases hp; simp at hplen; omega)
          let x₀ : S := ⟨v₀, hv₀_ne⟩
          have hx₀_w : vertexPathWeight G₁ x₀ = k := by
            rw [hweights_tight x₀]
            exact le_antisymm (hk_ge v₀) (hplen ▸ le_vertexPathWeight hp p.start_mem_support)
          obtain ⟨a₁, b₁, q₁, hq₁, hx₀_q₁, hq₁_len⟩ :=
            exists_isPath_length_eq_vertexPathWeight G₁ x₀
          rw [hx₀_w] at hq₁_len
          let C := G₁.connectedComponentMk x₀
          have hq₁_supp : ∀ z ∈ q₁.support, z ∈ C.supp := fun z hz ↦
            ConnectedComponent.mem_supp_of_mem_walk_support
              (hu := (ConnectedComponent.mem_supp_iff C a₁).mpr
                (ConnectedComponent.sound (Walk.reachable_of_mem_support
                  q₁.start_mem_support hx₀_q₁))) hz
          have hC_card : k + 1 ≤ C.supp.ncard := by
            have hfin : (q₁.support.toFinset : Set S) ⊆ C.supp := fun z hz ↦
              hq₁_supp z (List.mem_toFinset.mp hz)
            have hle := Set.ncard_le_ncard hfin (Set.toFinite C.supp)
            rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hq₁.support_nodup,
              Walk.length_support, hq₁_len] at hle
            exact hle
          have hfinC : C.supp.Finite := Set.toFinite C.supp
          have hfinC_card : k + 1 ≤ hfinC.toFinset.card := by
            rw [← Set.Finite.coe_toFinset hfinC, Set.ncard_coe_finset] at hC_card
            exact hC_card
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hfinC_card
          let eT : Fin (k + 1) ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T ▸ hT_card)).symm
          let g : Fin (k + 1) → V := fun i ↦ (eT i).1.1
          have hg_mem : ∀ i, (eT i).1 ∈ C.supp := fun i ↦
            hfinC.mem_toFinset.mp (hT_sub (eT i).2)
          have hg_inj : Function.Injective g := fun i j hij ↦
            eT.injective (Subtype.ext (Subtype.ext hij))
          have hg_adj : ∀ i j : Fin (k + 1), i ≠ j → G.Adj (g i) (g j) := fun i j hij ↦
            hcl₁ C (hg_mem i) (hg_mem j) (Subtype.ext_iff.not.mpr (hg_inj.ne hij))
          let r := cliquePathFrom g hg_adj k (Nat.lt_succ_self k)
          have hr_path : r.IsPath := cliquePathFrom_isPath g hg_inj hg_adj k (Nat.lt_succ_self k)
          have hr_len : r.length = k := cliquePathFrom_length g hg_adj k (Nat.lt_succ_self k)
          exact hcase1 _ _ r hr_path hr_len (hg_adj _ _ (by simp [Fin.ext_iff]; omega))
      · -- Disconnected case: sum over connected components
        have := Fintype.ofFinite G.ConnectedComponent
        have hcomp_lt : ∀ C : G.ConnectedComponent, Fintype.card C.supp < n := by
          intro C
          rw [← hn]
          by_contra hge
          apply hconn
          have hcard_eq : Fintype.card C.supp = Fintype.card V := by
            have hle : Fintype.card C.supp ≤ Fintype.card V :=
              Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            omega
          have hsub_univ : (Finset.univ.image (Subtype.val : C.supp → V)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
                hcard_eq])
          have huniv : ∀ x : V, x ∈ C.supp := fun x ↦ by
            have hx : x ∈ Finset.univ.image (Subtype.val : C.supp → V) := hsub_univ ▸ mem_univ x
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
            exact y.2
          have hneV : Nonempty V := ⟨C.nonempty_supp.some⟩
          refine Connected.mk fun a b ↦ ?_
          exact ConnectedComponent.eq.mp ((huniv a).trans (huniv b).symm)
        rw [card_edgeFinset_eq_sum_connectedComponent G,
          sum_vertexPathWeight_eq_sum_connectedComponent G, Finset.mul_sum]
        refine ⟨Finset.sum_le_sum fun C _ ↦ (ih _ (hcomp_lt C) (G.induce C.supp) rfl).1, ?_⟩
        intro heq
        have hcomp_eq : ∀ C : G.ConnectedComponent,
            2 * (G.induce C.supp).edgeFinset.card =
              ∑ x : C.supp, vertexPathWeight (G.induce C.supp) x := by
          intro C
          by_contra hne_c
          have hlt_c : 2 * (G.induce C.supp).edgeFinset.card <
              ∑ x : C.supp, vertexPathWeight (G.induce C.supp) x :=
            lt_of_le_of_ne (ih _ (hcomp_lt C) (G.induce C.supp) rfl).1 hne_c
          have hsum_lt := Finset.sum_lt_sum
            (fun D _ ↦ (ih _ (hcomp_lt D) (G.induce D.supp) rfl).1) ⟨C, mem_univ C, hlt_c⟩
          omega
        intro C a ha b hb hab
        have hclC := (ih _ (hcomp_lt C) (G.induce C.supp) rfl).2 (hcomp_eq C)
        have hconnC : (G.induce C.supp).Connected := by
          have : Nonempty C.supp := C.nonempty_supp.to_subtype
          refine Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
          have hxy : G.Reachable x y := ConnectedComponent.eq.mp (hx.trans hy.symm)
          obtain ⟨p⟩ := hxy
          exact ⟨p.induce C.supp fun z hz ↦ ConnectedComponent.mem_supp_of_mem_walk_support hx hz⟩
        have htopC := (allComponentsCliques_iff_eq_top_of_connected hconnC).mp hclC
        have hadjC : (G.induce C.supp).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          rw [htopC, top_adj]
          exact Subtype.ext_iff.not.mpr hab
        exact hadjC

section MainTheorems

variable {V : Type u}

/-- Doubled integer form of the vertex-localized Erdős–Gallai path inequality: for every finite
simple graph `G`, `2 * |E(G)| ≤ ∑_{v ∈ V(G)} p(v)`. -/
theorem two_mul_card_edgeFinset_le_sum_vertexPathWeight [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ ∑ v : V, vertexPathWeight G v :=
  (two_mul_card_edgeFinset_le_and_eq_imp_aux (Fintype.card V) G rfl).1

/-- Real-valued vertex-localized Erdős–Gallai path inequality: for every finite simple graph `G`,
`|E(G)| ≤ ∑_{v ∈ V(G)} p(v) / 2`. -/
theorem card_edgeFinset_le_sum_vertexPathWeight_div_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) ≤ ∑ v : V, (vertexPathWeight G v : ℝ) / 2 := by
  have h := two_mul_card_edgeFinset_le_sum_vertexPathWeight G
  have hreal : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((∑ v : V, vertexPathWeight G v : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hreal
  have hsum : ∑ v : V, (vertexPathWeight G v : ℝ) / 2 =
      (∑ v : V, (vertexPathWeight G v : ℝ)) / 2 :=
    (Finset.sum_div Finset.univ (fun v : V ↦ (vertexPathWeight G v : ℝ)) 2).symm
  rw [hsum, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact hreal

/-- Equality characterization for the vertex-localized Erdős–Gallai path inequality: equality
`2 * |E(G)| = ∑_{v ∈ V(G)} p(v)` holds if and only if every connected component of `G` induces a
clique. -/
theorem two_mul_card_edgeFinset_eq_sum_iff_forall_component_isClique [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ v : V, vertexPathWeight G v ↔ AllComponentsCliques G :=
  ⟨(two_mul_card_edgeFinset_le_and_eq_imp_aux (Fintype.card V) G rfl).2,
    two_mul_card_edgeFinset_eq_sum_of_allComponentsCliques G⟩

/-- Vertex-localized Erdős–Gallai path theorem: for every finite simple graph `G`,
`|E(G)| ≤ ∑_{v ∈ V(G)} p(v) / 2`, with equality if and only if every connected component of `G` is
a clique. -/
theorem localized_erdos_gallai_path [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) ≤ ∑ v : V, (vertexPathWeight G v : ℝ) / 2 ∧
      ((G.edgeFinset.card : ℝ) = ∑ v : V, (vertexPathWeight G v : ℝ) / 2 ↔
        AllComponentsCliques G) := by
  refine ⟨card_edgeFinset_le_sum_vertexPathWeight_div_two G, ?_⟩
  have hsum : ∑ v : V, (vertexPathWeight G v : ℝ) / 2 =
      (∑ v : V, (vertexPathWeight G v : ℝ)) / 2 :=
    (Finset.sum_div Finset.univ (fun v : V ↦ (vertexPathWeight G v : ℝ)) 2).symm
  rw [hsum, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm,
    ← two_mul_card_edgeFinset_eq_sum_iff_forall_component_isClique G]
  exact_mod_cast Iff.rfl

/-- Classical Erdős–Gallai path theorem recovered from the vertex-localized path bound: if `G` is a
finite `P_k`-free simple graph (`k ≥ 1`), then `|E(G)| ≤ n (k - 1) / 2`, with equality if and only
if every connected component of `G` is a clique of order `k`. -/
theorem erdos_gallai_path_of_localized [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hG : G.IsPathGraphFree k) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * ((k : ℝ) - 1) / 2 ∧
      ((G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * ((k : ℝ) - 1) / 2 ↔
        ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ C.supp.ncard = k) := by
  classical
  have hp_le : ∀ v : V, vertexPathWeight G v ≤ k - 1 := by
    intro v
    rw [vertexPathWeight_le_iff]
    intro a b p hp _
    have := hG p hp
    omega
  have hstep1 : 2 * G.edgeFinset.card ≤ ∑ v : V, vertexPathWeight G v :=
    two_mul_card_edgeFinset_le_sum_vertexPathWeight G
  have hstep2 : ∑ v : V, vertexPathWeight G v ≤ Fintype.card V * (k - 1) := by
    calc ∑ v : V, vertexPathWeight G v ≤ ∑ _v : V, (k - 1) :=
          Finset.sum_le_sum fun v _ ↦ hp_le v
      _ = Fintype.card V * (k - 1) := by simp
  have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
  have hbound : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h2 : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((Fintype.card V * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast (hstep1.trans hstep2)
    push_cast [hcast_k] at h2
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact h2
  refine ⟨hbound, ?_⟩
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  constructor
  · intro heq
    have h2 : ((2 * G.edgeFinset.card : ℕ) : ℝ) = ((Fintype.card V * (k - 1) : ℕ) : ℝ) := by
      push_cast [hcast_k]
      exact heq
    have hnat : 2 * G.edgeFinset.card = Fintype.card V * (k - 1) := by
      exact_mod_cast h2
    have hcl : AllComponentsCliques G :=
      (two_mul_card_edgeFinset_eq_sum_iff_forall_component_isClique G).mp (by omega)
    have hwp : ∀ v : V, vertexPathWeight G v = k - 1 := by
      intro v
      by_contra hne
      have hlt : vertexPathWeight G v < k - 1 := lt_of_le_of_ne (hp_le v) hne
      have hsum_lt : ∑ w : V, vertexPathWeight G w < Fintype.card V * (k - 1) := by
        calc ∑ w : V, vertexPathWeight G w < ∑ _w : V, (k - 1) :=
              Finset.sum_lt_sum (fun w _ ↦ hp_le w) ⟨v, mem_univ v, hlt⟩
          _ = Fintype.card V * (k - 1) := by simp
      omega
    intro C
    refine ⟨hcl C, ?_⟩
    obtain ⟨x, hx⟩ := C.nonempty_supp
    have htopC : G.induce C.supp = ⊤ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
      exact ⟨fun h ↦ h.ne, fun hab ↦ hcl C ha hb hab⟩
    have hx_eq : vertexPathWeight (G.induce C.supp) ⟨x, hx⟩ = k - 1 := by
      rw [vertexPathWeight_induce_component_eq G C ⟨x, hx⟩, hwp x]
    rw [htopC, vertexPathWeight_top] at hx_eq
    have hpos : 0 < Fintype.card C.supp := Fintype.card_pos_iff.mpr C.nonempty_supp.to_subtype
    have hnc : C.supp.ncard = Fintype.card C.supp := by
      have himg : Subtype.val '' (Set.univ : Set C.supp) = C.supp := by ext y; simp
      calc C.supp.ncard = (Subtype.val '' (Set.univ : Set C.supp)).ncard := by rw [himg]
        _ = (Set.univ : Set C.supp).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
        _ = Fintype.card C.supp := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  · intro hall
    have hcl : AllComponentsCliques G := fun C ↦ (hall C).1
    have hnat1 : 2 * G.edgeFinset.card = ∑ v : V, vertexPathWeight G v :=
      two_mul_card_edgeFinset_eq_sum_of_allComponentsCliques G hcl
    have hwp : ∀ v : V, vertexPathWeight G v = k - 1 := by
      intro v
      let C := G.connectedComponentMk v
      have hv : v ∈ C.supp := rfl
      have htopC : G.induce C.supp = ⊤ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
        exact ⟨fun h ↦ h.ne, fun hab ↦ hcl C ha hb hab⟩
      have hcardC : Fintype.card C.supp = k := by
        have himg : Subtype.val '' (Set.univ : Set C.supp) = C.supp := by ext y; simp
        have hnc : C.supp.ncard = Fintype.card C.supp := by
          calc C.supp.ncard = (Subtype.val '' (Set.univ : Set C.supp)).ncard := by rw [himg]
            _ = (Set.univ : Set C.supp).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
            _ = Fintype.card C.supp := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        exact hnc.symm.trans (hall C).2
      have hx_eq := vertexPathWeight_induce_component_eq G C ⟨v, hv⟩
      rw [htopC, vertexPathWeight_top, hcardC] at hx_eq
      exact hx_eq.symm
    have hnat2 : ∑ v : V, vertexPathWeight G v = Fintype.card V * (k - 1) := by
      simp [hwp]
    have h2 : ((2 * G.edgeFinset.card : ℕ) : ℝ) = ((Fintype.card V * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast (hnat1.trans hnat2)
    push_cast [hcast_k] at h2
    exact h2

end MainTheorems

end PathLocalizationInduction

end

end Papers.arxiv_2504_01501
