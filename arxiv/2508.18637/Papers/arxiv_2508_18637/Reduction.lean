module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Papers.arxiv_2508_18637.ElementConnectivity

import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith

/-!
# Element-Connectivity Preserving Reductions (Theorem 1.2, Remark 1.1, Lemma 1.2)

This module formalizes:
- **Theorem 1.2 (`thm:elem-conn-preserving-reduction`, Chekuri–Korula 2009)**: for any undirected
  graph `G = (V, E)`, terminal set `T ⊆ V`, and edge `pq` between non-terminals `p, q ∈ V \ T`,
  at least one of edge deletion `G - pq` or edge contraction `G / pq` preserves element
  connectivity `κ'_{(G, T)}(u, v)` for all distinct `u, v ∈ T`.
- **Remark 1.1**: repeated application transforms `(G, T)` into a minor `(H, T')` whose
  non-terminals form an independent set, with the same pairwise terminal element-connectivities.
- **Lemma 1.2 (`lem:deletions-later-allow-deletions-now`)**: if `(G', T')` is obtained from
  `(G, T)` by a sequence of element-connectivity preserving deletions and contractions of
  non-terminal edges, and deleting a non-terminal edge `p'q'` in `G'` preserves element
  connectivity, then deleting any corresponding edge `pq` in `G` already preserves element
  connectivity.

## Main definitions

- `Papers.arxiv_2508_18637.deleteSingleEdge`: deleting one edge `s(p, q)` from a `SimpleGraph`.
- `Papers.arxiv_2508_18637.contractTerminals`: image of terminal set `T` under `contractProj`.
- `Papers.arxiv_2508_18637.ElemConnReductionSeq`: inductive sequence of element-connectivity
  preserving deletions and contractions of non-terminal edges.

## Main results

- `Papers.arxiv_2508_18637.chekuri_korula_reduction`: Theorem 1.2
  (`thm:elem-conn-preserving-reduction`).
- `Papers.arxiv_2508_18637.exists_reductionSeq_nonTerminal_independent`: Remark 1.1.
- `Papers.arxiv_2508_18637.deletions_later_allow_deletions_now`: Lemma 1.2
  (`lem:deletions-later-allow-deletions-now`).

## References

- C. Chekuri, N. Korula, *A reduction for element-connectivity and applications*,
  APPROX/RANDOM 2009 / Algorithmica (2014).
- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Section 1.1,
  Theorem 1.2, Remark 1.1, Lemma 1.2.
-/

public section

namespace Papers.arxiv_2508_18637

open Finset SimpleGraph

section SingleEdgeOps

variable {V : Type*}

/-- Delete the single edge `s(p, q)` from a simple graph `G`. -/
@[expose] def deleteSingleEdge (G : SimpleGraph V) (p q : V) : SimpleGraph V :=
  G.deleteEdges {s(p, q)}

theorem deleteSingleEdge_adj_iff (G : SimpleGraph V) (p q x y : V) :
    (deleteSingleEdge G p q).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(p, q) := by
  simp [deleteSingleEdge]

theorem deleteSingleEdge_le (G : SimpleGraph V) (p q : V) :
    deleteSingleEdge G p q ≤ G :=
  SimpleGraph.deleteEdges_le _

theorem elemConn_deleteSingleEdge_le [Finite V] (G : SimpleGraph V) (T : Finset V)
    (p q : V) {u v : V} (huv : u ≠ v) :
    elemConn (deleteSingleEdge G p q) T u v ≤ elemConn G T u v :=
  elemConn_mono (deleteSingleEdge_le G p q) T huv

/-- The image of terminal set `T` under single-edge contraction along `s(p, q)`. -/
noncomputable def contractTerminals (T : Finset V) (p q : V) :
    Finset (Quotient (edgeSetoid s(p, q))) := by
  classical
  exact T.image (contractProj s(p, q))

theorem mem_contractTerminals_iff {T : Finset V} {p q : V}
    {c : Quotient (edgeSetoid s(p, q))} :
    c ∈ contractTerminals T p q ↔ ∃ t ∈ T, contractProj s(p, q) t = c := by
  classical
  simp [contractTerminals]

theorem contractProj_mem_contractTerminals {T : Finset V} {p q t : V} (ht : t ∈ T) :
    contractProj s(p, q) t ∈ contractTerminals T p q :=
  mem_contractTerminals_iff.2 ⟨t, ht, rfl⟩

theorem contractProj_notMem_contractTerminals_left {T : Finset V} {p q : V}
    (hp : p ∉ T) (hq : q ∉ T) : contractProj s(p, q) p ∉ contractTerminals T p q := by
  rw [mem_contractTerminals_iff]
  rintro ⟨t, ht, heq⟩
  rw [contractProj_eq_iff] at heq
  rcases heq with rfl | hpair
  · exact hp ht
  · rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hp ht
    · exact hq ht

theorem contractProj_injOn_terminals {T : Finset V} {p q : V} (hp : p ∉ T) (hq : q ∉ T)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T)
    (heq : contractProj s(p, q) u = contractProj s(p, q) v) : u = v := by
  rw [contractProj_eq_iff] at heq
  rcases heq with rfl | hpair
  · rfl
  · rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact False.elim (hp hu)
    · exact False.elim (hq hu)

/-- Key cut-pushing lemma for a single non-terminal edge contraction: if `a, b ∉ T` are adjacent
in `G` and `x, y` stay distinct after contracting `s(a, b)`, then
`κ'_{(G/ab - π(x)π(y), T')}(π u, π v) ≤ κ'_{(G - xy, T)}(u, v)`. -/
theorem elemConn_contractEdge_deleteSingleEdge_le [Finite V] (G : SimpleGraph V) (T : Finset V)
    {a b : V} (hab : G.Adj a b) (haT : a ∉ T) (hbT : b ∉ T)
    {x y : V} (hxy_ne : contractProj s(a, b) x ≠ contractProj s(a, b) y)
    {u v : V} (huv : u ≠ v) :
    elemConn (deleteSingleEdge (G.contractEdge s(a, b))
        (contractProj s(a, b) x) (contractProj s(a, b) y))
      (contractTerminals T a b) (contractProj s(a, b) u) (contractProj s(a, b) v) ≤
      elemConn (deleteSingleEdge G x y) T u v := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let π := contractProj s(a, b)
  let G' := deleteSingleEdge (G.contractEdge s(a, b)) (π x) (π y)
  let T' := contractTerminals T a b
  have hsab_ne : s(a, b) ≠ s(x, y) := fun h ↦ by
    apply hxy_ne
    rw [contractProj_eq_iff]
    exact Or.inr h.symm
  obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn (deleteSingleEdge G x y) T huv
  have hpi_notT : π a ∉ T' := contractProj_notMem_contractTerminals_left haT hbT
  have hpi_eq : π a = π b := contractProj_eq_iff.2 (Or.inr rfl)
  -- Helper: push `F` along `π`, keeping only actual edges of `G'`.
  let mapF (F₀ : Finset (Sym2 V)) : Finset (Sym2 (Quotient (edgeSetoid s(a, b)))) :=
    (F₀.image (Sym2.map π)).filter fun e ↦ e ∈ G'.edgeSet
  have hmapF_card : ∀ F₀ : Finset (Sym2 V), #(mapF F₀) ≤ #F₀ := fun F₀ ↦
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hdisj_img : ∀ X₀ : Finset V, Disjoint X₀ T → Disjoint (X₀.image π) T' := by
    intro X₀ hX₀
    rw [Finset.disjoint_left]
    intro c hcX hcT
    obtain ⟨z, hzX, rfl⟩ := Finset.mem_image.1 hcX
    obtain ⟨t, htT, htq⟩ := mem_contractTerminals_iff.1 hcT
    rw [contractProj_eq_iff] at htq
    rcases htq with rfl | hpair
    · exact Finset.disjoint_left.1 hX₀ hzX htT
    · rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact haT htT
      · exact hbT htT
  -- Helper: any walk in `G'` avoiding `π a` lifts directly to a walk in `G - xy`.
  have hlift_avoid_w : ∀ {c₁ c₂ : Quotient (edgeSetoid s(a, b))} (p : G'.Walk c₁ c₂)
      {w₁ w₂ : V}, π w₁ = c₁ → π w₂ = c₂ →
      (∀ c ∈ p.support, c ≠ π a) →
      (∀ c ∈ p.support, c ∉ X.image π) →
      (∀ e ∈ p.edges, e ∉ mapF F) →
      ∃ q : (deleteSingleEdge G x y).Walk w₁ w₂,
        (∀ z ∈ q.support, z ∉ X) ∧ (∀ e ∈ q.edges, e ∉ F) := by
    intro c₁ c₂ p
    induction p with
    | nil =>
      intro w₁ w₂ hw₁ hw₂ hnw hX _
      have heq : w₁ = w₂ := by
        have h12 : π w₁ = π w₂ := hw₁.trans hw₂.symm
        rw [contractProj_eq_iff] at h12
        rcases h12 with rfl | hpair
        · rfl
        · exfalso
          rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnw _ List.mem_cons_self hw₁.symm
          · exact hnw _ List.mem_cons_self (hpi_eq.trans hw₁).symm
      subst heq
      refine ⟨.nil, ?_, by simp⟩
      intro z hz hzX
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hX _ List.mem_cons_self (hw₁ ▸ Finset.mem_image_of_mem π hzX)
    | cons hadj rest ih =>
      rename_i c₁ c₂ c₃
      intro w₁ w₂ hw₁ hw₂ hnw hX hF
      have hne_c1 : c₁ ≠ π a := hnw c₁ List.mem_cons_self
      have hne_c2 : c₂ ≠ π a := hnw c₂ (List.mem_cons_of_mem _ rest.start_mem_support)
      have hG'adj : (G.contractEdge s(a, b)).Adj c₁ c₂ ∧ s(c₁, c₂) ≠ s(π x, π y) :=
        (deleteSingleEdge_adj_iff _ _ _ _ _).1 hadj
      obtain ⟨_, z₁, z₂, hzadj, hz₁, hz₂⟩ := contractEdge_adj_iff.1 hG'adj.1
      have hw₁z₁ : w₁ = z₁ := by
        have h1 : π w₁ = π z₁ := hw₁.trans hz₁.symm
        rw [contractProj_eq_iff] at h1
        rcases h1 with rfl | hpair
        · rfl
        · exfalso
          rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hne_c1 hw₁.symm
          · exact hne_c1 (hpi_eq.trans hw₁).symm
      subst hw₁z₁
      have hstep_adj : (deleteSingleEdge G x y).Adj w₁ z₂ := by
        rw [deleteSingleEdge_adj_iff]
        refine ⟨hzadj, fun heq ↦ hG'adj.2 ?_⟩
        have hmap : Sym2.map π s(w₁, z₂) = Sym2.map π s(x, y) := congrArg (Sym2.map π) heq
        change s(contractProj s(a, b) w₁, contractProj s(a, b) z₂) = s(π x, π y) at hmap
        rwa [hz₁, hz₂] at hmap
      have hnotF : s(w₁, z₂) ∉ F := fun hmem ↦ by
        apply hF s(c₁, c₂) List.mem_cons_self
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s(w₁, z₂), hmem, ?_⟩, hadj⟩
        change s(contractProj s(a, b) w₁, contractProj s(a, b) z₂) = s(c₁, c₂)
        rw [hz₁, hz₂]
      obtain ⟨q, hqX, hqF⟩ := ih hz₂ hw₂
        (fun c hc ↦ hnw c (List.mem_cons_of_mem _ hc))
        (fun c hc ↦ hX c (List.mem_cons_of_mem _ hc))
        (fun e he ↦ hF e (List.mem_cons_of_mem _ he))
      refine ⟨SimpleGraph.Walk.cons hstep_adj q, fun z hz ↦ ?_, fun e he ↦ ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · intro hw₁X
          exact hX c₁ List.mem_cons_self (hz₁ ▸ Finset.mem_image_of_mem π hw₁X)
        · exact hqX z hzq
      · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | heq
        · exact hnotF
        · exact hqF e heq
  by_cases habX : a ∈ X ∨ b ∈ X
  · -- Case 1: `a ∈ X` or `b ∈ X`. Then `π a ∈ X.image π`, so `X' = X.image π`, `F' = mapF F`.
    have hw_in : π a ∈ X.image π := by
      rcases habX with ha | hb
      · exact Finset.mem_image_of_mem π ha
      · exact hpi_eq ▸ Finset.mem_image_of_mem π hb
    have hcut' : IsElemCut G' T' (π u) (π v) (X.image π) (mapF F) := by
      refine ⟨hdisj_img X hcut.1, fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
      by_contra h
      push Not at h
      obtain ⟨q, hqX, hqF⟩ := hlift_avoid_w p rfl rfl
        (fun c hc hcw ↦ h.1 c hc (hcw ▸ hw_in)) h.1 h.2
      rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨e, he, heF⟩
      · exact hqX z hz hzX
      · exact hqF e he heF
    have hle := elemConn_le_of_isElemCut hcut'
    have h1 := Finset.card_image_le (f := π) (s := X)
    have h2 := hmapF_card F
    change elemConn G' T' (π u) (π v) ≤ _
    omega
  · push Not at habX
    by_cases habF : s(a, b) ∈ F
    · -- Case 2: `a, b ∉ X` and `s(a, b) ∈ F`. Replace `s(a, b)` in `F` by vertex `π a` in `X'`.
      let X' := insert (π a) (X.image π)
      let F' := mapF (F.erase s(a, b))
      have hcut' : IsElemCut G' T' (π u) (π v) X' F' := by
        refine ⟨Finset.disjoint_insert_left.2 ⟨hpi_notT, hdisj_img X hcut.1⟩,
          fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
        by_contra h
        push Not at h
        have hF_full : ∀ e ∈ p.edges, e ∉ mapF F := by
          intro e he hem
          rcases Finset.mem_filter.1 hem with ⟨himg, hedg⟩
          obtain ⟨e₀, he₀F, rfl⟩ := Finset.mem_image.1 himg
          by_cases he0 : e₀ = s(a, b)
          · subst he0
            have hdiag : (Sym2.map π s(a, b)).IsDiag := by
              change s(π a, π b).IsDiag
              rw [hpi_eq]; exact Sym2.mk_isDiag_iff.2 rfl
            exact G'.not_isDiag_of_mem_edgeSet hedg hdiag
          · exact h.2 _ he (Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨e₀, Finset.mem_erase.2 ⟨he0, he₀F⟩, rfl⟩, hedg⟩)
        obtain ⟨q, hqX, hqF⟩ := hlift_avoid_w p rfl rfl
          (fun c hc hcw ↦ h.1 c hc (hcw ▸ Finset.mem_insert_self _ _))
          (fun c hc hcX ↦ h.1 c hc (Finset.mem_insert_of_mem hcX)) hF_full
        rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨e, he, heF⟩
        · exact hqX z hz hzX
        · exact hqF e he heF
      have hle := elemConn_le_of_isElemCut hcut'
      have h1 : #X' ≤ #X + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have h2 : #F' ≤ #F - 1 := by
        have := hmapF_card (F.erase s(a, b))
        rw [Finset.card_erase_of_mem habF] at this
        exact this
      have hFpos : 1 ≤ #F := Finset.one_le_card.2 ⟨s(a, b), habF⟩
      change elemConn G' T' (π u) (π v) ≤ _
      omega
    · -- Case 3: `a, b ∉ X` and `s(a, b) ∉ F`. Bridge across `s(a, b)` inside `G - xy`!
      have hab_del : (deleteSingleEdge G x y).Adj a b :=
        (deleteSingleEdge_adj_iff G x y a b).2 ⟨hab, hsab_ne⟩
      have hbridge : ∀ {w₁ w₂ : V}, π w₁ = π w₂ → w₁ ∉ X → w₂ ∉ X →
          ∃ q : (deleteSingleEdge G x y).Walk w₁ w₂,
            (∀ z ∈ q.support, z ∉ X) ∧ (∀ e ∈ q.edges, e ∉ F) := by
        intro w₁ w₂ heq hw₁X hw₂X
        rw [contractProj_eq_iff] at heq
        rcases heq with rfl | hpair
        · exact ⟨.nil, by simp [hw₁X], by simp⟩
        · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨SimpleGraph.Walk.cons hab_del .nil, by simp [habX.1, habX.2],
              by simp [habF]⟩
          · exact ⟨SimpleGraph.Walk.cons hab_del.symm .nil, by simp [habX.1, habX.2], by
              simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                List.mem_singleton]
              rintro _ rfl
              rw [Sym2.eq_swap]; exact habF⟩
      have hlift : ∀ {c₁ c₂ : Quotient (edgeSetoid s(a, b))} (p : G'.Walk c₁ c₂)
          {w₁ w₂ : V}, π w₁ = c₁ → π w₂ = c₂ →
          (∀ c ∈ p.support, c ∉ X.image π) →
          (∀ e ∈ p.edges, e ∉ mapF F) →
          ∃ q : (deleteSingleEdge G x y).Walk w₁ w₂,
            (∀ z ∈ q.support, z ∉ X) ∧ (∀ e ∈ q.edges, e ∉ F) := by
        intro c₁ c₂ p
        induction p with
        | nil =>
          intro w₁ w₂ hw₁ hw₂ hX _
          have hw₁X : w₁ ∉ X := fun h ↦
            hX _ List.mem_cons_self (hw₁ ▸ Finset.mem_image_of_mem π h)
          have hw₂X : w₂ ∉ X := fun h ↦
            hX _ List.mem_cons_self (hw₂ ▸ Finset.mem_image_of_mem π h)
          exact hbridge (hw₁.trans hw₂.symm) hw₁X hw₂X
        | cons hadj rest ih =>
          rename_i c₁ c₂ c₃
          intro w₁ w₂ hw₁ hw₂ hX hF
          have hG'adj : (G.contractEdge s(a, b)).Adj c₁ c₂ ∧ s(c₁, c₂) ≠ s(π x, π y) :=
            (deleteSingleEdge_adj_iff _ _ _ _ _).1 hadj
          obtain ⟨_, z₁, z₂, hzadj, hz₁, hz₂⟩ := contractEdge_adj_iff.1 hG'adj.1
          have hw₁X : w₁ ∉ X := fun h ↦
            hX c₁ List.mem_cons_self (hw₁ ▸ Finset.mem_image_of_mem π h)
          have hz₁X : z₁ ∉ X := fun h ↦
            hX c₁ List.mem_cons_self (hz₁ ▸ Finset.mem_image_of_mem π h)
          have hstep_adj : (deleteSingleEdge G x y).Adj z₁ z₂ := by
            rw [deleteSingleEdge_adj_iff]
            refine ⟨hzadj, fun heq ↦ hG'adj.2 ?_⟩
            have hmap : Sym2.map π s(z₁, z₂) = Sym2.map π s(x, y) := congrArg (Sym2.map π) heq
            change s(contractProj s(a, b) z₁, contractProj s(a, b) z₂) = s(π x, π y) at hmap
            rwa [hz₁, hz₂] at hmap
          have hnotF : s(z₁, z₂) ∉ F := fun hmem ↦ by
            apply hF s(c₁, c₂) List.mem_cons_self
            refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s(z₁, z₂), hmem, ?_⟩, hadj⟩
            change s(contractProj s(a, b) z₁, contractProj s(a, b) z₂) = s(c₁, c₂)
            rw [hz₁, hz₂]
          obtain ⟨q₁, hq₁X, hq₁F⟩ := hbridge (hw₁.trans hz₁.symm) hw₁X hz₁X
          obtain ⟨q₂, hq₂X, hq₂F⟩ := ih hz₂ hw₂
            (fun c hc ↦ hX c (List.mem_cons_of_mem _ hc))
            (fun e he ↦ hF e (List.mem_cons_of_mem _ he))
          refine ⟨q₁.append (SimpleGraph.Walk.cons hstep_adj q₂), fun z hz ↦ ?_, fun e he ↦ ?_⟩
          · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
            rcases hz with h1 | h2
            · exact hq₁X z h1
            · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
              exact h2.elim (fun h ↦ h ▸ hz₁X) (hq₂X z)
          · rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
            rcases he with h1 | h2
            · exact hq₁F e h1
            · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h2
              exact h2.elim (fun h ↦ h ▸ hnotF) (hq₂F e)
      have hcut' : IsElemCut G' T' (π u) (π v) (X.image π) (mapF F) := by
        refine ⟨hdisj_img X hcut.1, fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
        by_contra h
        push Not at h
        obtain ⟨q, hqX, hqF⟩ := hlift p rfl rfl h.1 h.2
        rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨e, he, heF⟩
        · exact hqX z hz hzX
        · exact hqF e he heF
      have hle := elemConn_le_of_isElemCut hcut'
      have h1 := Finset.card_image_le (f := π) (s := X)
      have h2 := hmapF_card F
      change elemConn G' T' (π u) (π v) ≤ _
      omega

/-- Contracting a non-terminal edge `s(a, b)` never increases pairwise terminal
element-connectivity. -/
theorem elemConn_contractEdge_le [Finite V] (G : SimpleGraph V) (T : Finset V)
    {a b : V} (hab : G.Adj a b) (haT : a ∉ T) (hbT : b ∉ T)
    {u v : V} (huv : u ≠ v) :
    elemConn (G.contractEdge s(a, b)) (contractTerminals T a b)
      (contractProj s(a, b) u) (contractProj s(a, b) v) ≤ elemConn G T u v := by
  have : Fintype V := Fintype.ofFinite V
  classical
  -- Apply `elemConn_contractEdge_deleteSingleEdge_le` with `x = y = u` (wait: need `π x ≠ π y`),
  -- or lift any cut `(X, F)` directly just like `elemConn_contractEdge_deleteSingleEdge_le`!
  -- Actually even simpler: since `a, b ∉ T`, we don't delete any real edge if we take a fresh
  -- copy, or just directly prove the 15-line contraction-cut push without deleting `xy`.
  let π := contractProj s(a, b)
  let G' := G.contractEdge s(a, b)
  let T' := contractTerminals T a b
  obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn G T huv
  have hpi_notT : π a ∉ T' := contractProj_notMem_contractTerminals_left haT hbT
  have hpi_eq : π a = π b := contractProj_eq_iff.2 (Or.inr rfl)
  let mapF (F₀ : Finset (Sym2 V)) : Finset (Sym2 (Quotient (edgeSetoid s(a, b)))) :=
    (F₀.image (Sym2.map π)).filter fun e ↦ e ∈ G'.edgeSet
  have hmapF_card : ∀ F₀ : Finset (Sym2 V), #(mapF F₀) ≤ #F₀ := fun F₀ ↦
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hdisj_img : ∀ X₀ : Finset V, Disjoint X₀ T → Disjoint (X₀.image π) T' := by
    intro X₀ hX₀
    rw [Finset.disjoint_left]
    intro c hcX hcT
    obtain ⟨z, hzX, rfl⟩ := Finset.mem_image.1 hcX
    obtain ⟨t, htT, htq⟩ := mem_contractTerminals_iff.1 hcT
    rw [contractProj_eq_iff] at htq
    rcases htq with rfl | hpair
    · exact Finset.disjoint_left.1 hX₀ hzX htT
    · rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact haT htT
      · exact hbT htT
  have hlift_avoid_w : ∀ {c₁ c₂ : Quotient (edgeSetoid s(a, b))} (p : G'.Walk c₁ c₂)
      {w₁ w₂ : V}, π w₁ = c₁ → π w₂ = c₂ →
      (∀ c ∈ p.support, c ≠ π a) →
      (∀ c ∈ p.support, c ∉ X.image π) →
      (∀ e ∈ p.edges, e ∉ mapF F) →
      ∃ q : G.Walk w₁ w₂, (∀ z ∈ q.support, z ∉ X) ∧ (∀ e ∈ q.edges, e ∉ F) := by
    intro c₁ c₂ p
    induction p with
    | nil =>
      intro w₁ w₂ hw₁ hw₂ hnw hX _
      have heq : w₁ = w₂ := by
        have h12 : π w₁ = π w₂ := hw₁.trans hw₂.symm
        rw [contractProj_eq_iff] at h12
        rcases h12 with rfl | hpair
        · rfl
        · exfalso
          rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnw _ List.mem_cons_self hw₁.symm
          · exact hnw _ List.mem_cons_self (hpi_eq.trans hw₁).symm
      subst heq
      refine ⟨.nil, ?_, by simp⟩
      intro z hz hzX
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hX _ List.mem_cons_self (hw₁ ▸ Finset.mem_image_of_mem π hzX)
    | cons hadj rest ih =>
      rename_i c₁ c₂ c₃
      intro w₁ w₂ hw₁ hw₂ hnw hX hF
      have hne_c1 : c₁ ≠ π a := hnw c₁ List.mem_cons_self
      obtain ⟨_, z₁, z₂, hzadj, hz₁, hz₂⟩ := contractEdge_adj_iff.1 hadj
      have hw₁z₁ : w₁ = z₁ := by
        have h1 : π w₁ = π z₁ := hw₁.trans hz₁.symm
        rw [contractProj_eq_iff] at h1
        rcases h1 with rfl | hpair
        · rfl
        · exfalso
          rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hne_c1 hw₁.symm
          · exact hne_c1 (hpi_eq.trans hw₁).symm
      subst hw₁z₁
      have hnotF : s(w₁, z₂) ∉ F := fun hmem ↦ by
        apply hF s(c₁, c₂) List.mem_cons_self
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s(w₁, z₂), hmem, ?_⟩, hadj⟩
        change s(contractProj s(a, b) w₁, contractProj s(a, b) z₂) = s(c₁, c₂)
        rw [hz₁, hz₂]
      obtain ⟨q, hqX, hqF⟩ := ih hz₂ hw₂
        (fun c hc ↦ hnw c (List.mem_cons_of_mem _ hc))
        (fun c hc ↦ hX c (List.mem_cons_of_mem _ hc))
        (fun e he ↦ hF e (List.mem_cons_of_mem _ he))
      refine ⟨SimpleGraph.Walk.cons hzadj q, fun z hz ↦ ?_, fun e he ↦ ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ fun hw₁X ↦
          hX c₁ List.mem_cons_self (hz₁ ▸ Finset.mem_image_of_mem π hw₁X)) (hqX z)
      · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ hnotF) (hqF e)
  by_cases habX : a ∈ X ∨ b ∈ X
  · have hw_in : π a ∈ X.image π :=
      habX.elim (Finset.mem_image_of_mem π) (fun hb ↦ hpi_eq ▸ Finset.mem_image_of_mem π hb)
    have hcut' : IsElemCut G' T' (π u) (π v) (X.image π) (mapF F) := by
      refine ⟨hdisj_img X hcut.1, fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
      by_contra h; push Not at h
      obtain ⟨q, hqX, hqF⟩ := hlift_avoid_w p rfl rfl
        (fun c hc hcw ↦ h.1 c hc (hcw ▸ hw_in)) h.1 h.2
      rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨e, he, heF⟩
      · exact hqX z hz hzX
      · exact hqF e he heF
    have hle := elemConn_le_of_isElemCut hcut'
    have h1 := Finset.card_image_le (f := π) (s := X)
    have h2 := hmapF_card F
    change elemConn G' T' (π u) (π v) ≤ _
    omega
  · push Not at habX
    by_cases habF : s(a, b) ∈ F
    · let X' := insert (π a) (X.image π)
      let F' := mapF (F.erase s(a, b))
      have hcut' : IsElemCut G' T' (π u) (π v) X' F' := by
        refine ⟨Finset.disjoint_insert_left.2 ⟨hpi_notT, hdisj_img X hcut.1⟩,
          fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
        by_contra h; push Not at h
        have hF_full : ∀ e ∈ p.edges, e ∉ mapF F := by
          intro e he hem
          rcases Finset.mem_filter.1 hem with ⟨himg, hedg⟩
          obtain ⟨e₀, he₀F, rfl⟩ := Finset.mem_image.1 himg
          by_cases he0 : e₀ = s(a, b)
          · subst he0
            have hdiag : (Sym2.map π s(a, b)).IsDiag := by
              change s(π a, π b).IsDiag; rw [hpi_eq]; exact Sym2.mk_isDiag_iff.2 rfl
            exact G'.not_isDiag_of_mem_edgeSet hedg hdiag
          · exact h.2 _ he (Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨e₀, Finset.mem_erase.2 ⟨he0, he₀F⟩, rfl⟩, hedg⟩)
        obtain ⟨q, hqX, hqF⟩ := hlift_avoid_w p rfl rfl
          (fun c hc hcw ↦ h.1 c hc (hcw ▸ Finset.mem_insert_self _ _))
          (fun c hc hcX ↦ h.1 c hc (Finset.mem_insert_of_mem hcX)) hF_full
        rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨e, he, heF⟩
        · exact hqX z hz hzX
        · exact hqF e he heF
      have hle := elemConn_le_of_isElemCut hcut'
      have h1 : #X' ≤ #X + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have h2 : #F' ≤ #F - 1 := by
        have := hmapF_card (F.erase s(a, b))
        rw [Finset.card_erase_of_mem habF] at this; exact this
      have hFpos : 1 ≤ #F := Finset.one_le_card.2 ⟨s(a, b), habF⟩
      change elemConn G' T' (π u) (π v) ≤ _
      omega
    · have hbridge : ∀ {w₁ w₂ : V}, π w₁ = π w₂ → w₁ ∉ X → w₂ ∉ X →
          ∃ q : G.Walk w₁ w₂, (∀ z ∈ q.support, z ∉ X) ∧ (∀ e ∈ q.edges, e ∉ F) := by
        intro w₁ w₂ heq hw₁X hw₂X
        rw [contractProj_eq_iff] at heq
        rcases heq with rfl | hpair
        · exact ⟨.nil, by simp [hw₁X], by simp⟩
        · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨SimpleGraph.Walk.cons hab .nil, by simp [habX.1, habX.2], by simp [habF]⟩
          · exact ⟨SimpleGraph.Walk.cons hab.symm .nil, by simp [habX.1, habX.2], by
              simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                List.mem_singleton]
              rintro _ rfl
              rw [Sym2.eq_swap]; exact habF⟩
      have hlift : ∀ {c₁ c₂ : Quotient (edgeSetoid s(a, b))} (p : G'.Walk c₁ c₂)
          {w₁ w₂ : V}, π w₁ = c₁ → π w₂ = c₂ →
          (∀ c ∈ p.support, c ∉ X.image π) →
          (∀ e ∈ p.edges, e ∉ mapF F) →
          ∃ q : G.Walk w₁ w₂, (∀ z ∈ q.support, z ∉ X) ∧ (∀ e ∈ q.edges, e ∉ F) := by
        intro c₁ c₂ p
        induction p with
        | nil =>
          intro w₁ w₂ hw₁ hw₂ hX _
          exact hbridge (hw₁.trans hw₂.symm)
            (fun h ↦ hX _ List.mem_cons_self (hw₁ ▸ Finset.mem_image_of_mem π h))
            (fun h ↦ hX _ List.mem_cons_self (hw₂ ▸ Finset.mem_image_of_mem π h))
        | cons hadj rest ih =>
          rename_i c₁ c₂ c₃
          intro w₁ w₂ hw₁ hw₂ hX hF
          obtain ⟨_, z₁, z₂, hzadj, hz₁, hz₂⟩ := contractEdge_adj_iff.1 hadj
          have hw₁X : w₁ ∉ X := fun h ↦
            hX c₁ List.mem_cons_self (hw₁ ▸ Finset.mem_image_of_mem π h)
          have hz₁X : z₁ ∉ X := fun h ↦
            hX c₁ List.mem_cons_self (hz₁ ▸ Finset.mem_image_of_mem π h)
          have hnotF : s(z₁, z₂) ∉ F := fun hmem ↦ by
            apply hF s(c₁, c₂) List.mem_cons_self
            refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s(z₁, z₂), hmem, ?_⟩, hadj⟩
            change s(contractProj s(a, b) z₁, contractProj s(a, b) z₂) = s(c₁, c₂)
            rw [hz₁, hz₂]
          obtain ⟨q₁, hq₁X, hq₁F⟩ := hbridge (hw₁.trans hz₁.symm) hw₁X hz₁X
          obtain ⟨q₂, hq₂X, hq₂F⟩ := ih hz₂ hw₂
            (fun c hc ↦ hX c (List.mem_cons_of_mem _ hc))
            (fun e he ↦ hF e (List.mem_cons_of_mem _ he))
          refine ⟨q₁.append (SimpleGraph.Walk.cons hzadj q₂), fun z hz ↦ ?_, fun e he ↦ ?_⟩
          · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
            rcases hz with h1 | h2
            · exact hq₁X z h1
            · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
              exact h2.elim (fun h ↦ h ▸ hz₁X) (hq₂X z)
          · rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
            rcases he with h1 | h2
            · exact hq₁F e h1
            · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h2
              exact h2.elim (fun h ↦ h ▸ hnotF) (hq₂F e)
      have hcut' : IsElemCut G' T' (π u) (π v) (X.image π) (mapF F) := by
        refine ⟨hdisj_img X hcut.1, fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
        by_contra h; push Not at h
        obtain ⟨q, hqX, hqF⟩ := hlift p rfl rfl h.1 h.2
        rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨e, he, heF⟩
        · exact hqX z hz hzX
        · exact hqF e he heF
      have hle := elemConn_le_of_isElemCut hcut'
      have h1 := Finset.card_image_le (f := π) (s := X)
      have h2 := hmapF_card F
      change elemConn G' T' (π u) (π v) ≤ _
      omega

end SingleEdgeOps

/-! ### Theorem 1.2 (Chekuri–Korula 2009) -/

section ChekuriKorula

variable {V : Type*}

/-- **Theorem 1.2 (`thm:elem-conn-preserving-reduction`, Chekuri–Korula 2009).**
Let `G = (V, E)` be a finite undirected graph, `T ⊆ V` be a set of terminals, and `pq` be an
edge between two non-terminals `p, q ∈ V \ T`. Then either deleting `pq` or contracting `pq`
preserves `κ'_{(G, T)}(u, v)` for all distinct `u, v ∈ T`. -/
theorem chekuri_korula_reduction [Finite V] (G : SimpleGraph V) (T : Finset V)
    {p q : V} (hpq : G.Adj p q) (hpT : p ∉ T) (hqT : q ∉ T) :
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      elemConn (deleteSingleEdge G p q) T u v = elemConn G T u v) ∨
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      elemConn (G.contractEdge s(p, q)) (contractTerminals T p q)
        (contractProj s(p, q) u) (contractProj s(p, q) v) = elemConn G T u v) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let G₁ := deleteSingleEdge G p q
  let G₂ := G.contractEdge s(p, q)
  let π := contractProj s(p, q)
  let T₂ := contractTerminals T p q
  let w := π p
  have hpi_eq : π q = w := (contractProj_eq_iff.2 (Or.inr Sym2.eq_swap))
  have hwT : w ∉ T₂ := contractProj_notMem_contractTerminals_left hpT hqT
  have hpq_ne : p ≠ q := hpq.ne
  by_contra h
  push Not at h
  rcases h with ⟨⟨u₁, hu₁T, v₁, hv₁T, hne₁, hlt₁⟩, ⟨u₂, hu₂T, v₂, hv₂T, hne₂, hlt₂⟩⟩
  have hle₁ := elemConn_deleteSingleEdge_le G T p q hne₁
  have hle₂ := elemConn_contractEdge_le G T hpq hpT hqT hne₂
  have hstrict₁ : elemConn G₁ T u₁ v₁ < elemConn G T u₁ v₁ := lt_of_le_of_ne hle₁ hlt₁
  have hstrict₂ : elemConn G₂ T₂ (π u₂) (π v₂) < elemConn G T u₂ v₂ := lt_of_le_of_ne hle₂ hlt₂
  -- Step 1: Extract a witness biset `(A, A⁺)` in `G` with `p ∈ A`, `q ∉ A⁺`,
  -- separating `(u₁', v₁')` (either `(u₁, v₁)` or `(v₁, u₁)`) with `val = κ'_G(u₁', v₁')`.
  obtain ⟨A₀, A₀p, hA₀B, hu₁A₀, hv₁A₀, hA₀val⟩ :=
    exists_isElemBiset_val_eq_elemConn G₁ T hu₁T hv₁T hne₁
  have hA₀_edges : elemBisetEdges G₁ A₀ A₀p = (elemBisetEdges G A₀ A₀p).erase s(p, q) := by
    ext e
    simp only [mem_elemBisetEdges_iff, Finset.mem_erase, G₁, deleteSingleEdge,
      SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hpq_in_A₀ : s(p, q) ∈ elemBisetEdges G A₀ A₀p := by
    by_contra hnot
    have heq : elemBisetEdges G₁ A₀ A₀p = elemBisetEdges G A₀ A₀p := by
      rw [hA₀_edges, Finset.erase_eq_of_notMem hnot]
    have hv : elemBisetVal G A₀ A₀p = elemBisetVal G₁ A₀ A₀p := by
      simp [elemBisetVal_eq, heq]
    have := elemConn_le_elemBisetVal (G := G) hA₀B hu₁A₀ hv₁A₀
    omega
  have hA₀_Gval : elemBisetVal G A₀ A₀p = elemConn G T u₁ v₁ := by
    have h1 : elemBisetVal G₁ A₀ A₀p + 1 = elemBisetVal G A₀ A₀p := by
      rw [elemBisetVal_eq, elemBisetVal_eq, hA₀_edges, Finset.card_erase_of_mem hpq_in_A₀]
      have hpos : 1 ≤ #(elemBisetEdges G A₀ A₀p) := Finset.one_le_card.2 ⟨s(p, q), hpq_in_A₀⟩
      omega
    have h2 := elemConn_le_elemBisetVal (G := G) hA₀B hu₁A₀ hv₁A₀
    omega
  -- Orient `(A₀, A₀⁺)` so that `p ∈ A` and `q ∉ A⁺`.
  obtain ⟨A, Ap, x₁, y₁, hx₁T, hy₁T, hAB, hx₁A, hy₁A, hpA, hqA, hAval⟩ :
      ∃ A Ap x₁ y₁, x₁ ∈ T ∧ y₁ ∈ T ∧ IsElemBiset T A Ap ∧ x₁ ∈ A ∧ y₁ ∉ Ap ∧
        p ∈ A ∧ q ∉ Ap ∧ elemBisetVal G A Ap = elemConn G T x₁ y₁ := by
    rcases (mem_elemBisetEdges_mk hpq).1 hpq_in_A₀ with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact ⟨A₀, A₀p, u₁, v₁, hu₁T, hv₁T, hA₀B, hu₁A₀, hv₁A₀, hp, hq, hA₀_Gval⟩
    · exact ⟨A₀pᶜ, A₀ᶜ, v₁, u₁, hv₁T, hu₁T, isElemBiset_compl hA₀B, by simp [hv₁A₀],
        by simp [hu₁A₀], by simp [hp], by simp [hq],
        by rw [elemBisetVal_compl, hA₀_Gval, elemConn_comm]⟩
  -- Step 2: Extract a witness biset `(B, B⁺)` in `G` with `p, q ∈ B⁺ \ B`
  -- separating `(u₂, v₂)` with `val = κ'_G(u₂, v₂)`.
  have hne₂' : π u₂ ≠ π v₂ := fun heq ↦ hne₂ (contractProj_injOn_terminals hpT hqT hu₂T hv₂T heq)
  obtain ⟨B₀', B₀'p, hB₀B, hu₂B₀, hv₂B₀, hB₀val⟩ := exists_isElemBiset_val_eq_elemConn G₂ T₂
    (u := π u₂) (v := π v₂)
    (contractProj_mem_contractTerminals hu₂T) (contractProj_mem_contractTerminals hv₂T) hne₂'
  -- Ensure `w ∈ B'⁺ \ B'` by shifting `w` into the boundary if needed.
  obtain ⟨B', B'p, hB'B, hu₂B', hv₂B', hw_bd, hB'val⟩ :
      ∃ B' B'p, IsElemBiset T₂ B' B'p ∧ π u₂ ∈ B' ∧ π v₂ ∉ B'p ∧ w ∈ B'p \ B' ∧
        elemBisetVal G₂ B' B'p ≤ elemConn G₂ T₂ (π u₂) (π v₂) := by
    by_cases hw_in : w ∈ B₀'
    · by_cases hnbr : ∃ z ∉ B₀'p, G₂.Adj w z
      · -- Move `w` from `B₀'` into the boundary `B₀'p \ (B₀'.erase w)`: `+1` vertex, `-≥1` edges.
        obtain ⟨z, hzP, hwz⟩ := hnbr
        let B₁ := B₀'.erase w
        have hsub : B₁ ⊆ B₀'p := (Finset.erase_subset w B₀').trans hB₀B.1
        have hB₁B : IsElemBiset T₂ B₁ B₀'p := by
          refine ⟨hsub, ?_⟩
          rw [Finset.disjoint_left]
          intro c hc hcT
          rcases Finset.mem_sdiff.1 hc with ⟨hcP, hcnot⟩
          by_cases hcw : c = w
          · exact hwT (hcw ▸ hcT)
          · have hc0 : c ∉ B₀' := fun h ↦ hcnot (Finset.mem_erase.2 ⟨hcw, h⟩)
            exact Finset.disjoint_left.1 hB₀B.2 (Finset.mem_sdiff.2 ⟨hcP, hc0⟩) hcT
        have hsdiff_eq : B₀'p \ B₁ = insert w (B₀'p \ B₀') := by
          ext c
          simp only [B₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_and]
          exact ⟨fun ⟨h1, h2⟩ ↦ by
            by_cases hcw : c = w
            · exact Or.inl hcw
            · exact Or.inr ⟨h1, h2 hcw⟩,
            fun h ↦ h.elim (fun hcw ↦ ⟨hcw ▸ hB₀B.1 hw_in, fun h ↦ (h hcw).elim⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩)⟩
        have hedge_sub :
            elemBisetEdges G₂ B₁ B₀'p ⊆ (elemBisetEdges G₂ B₀' B₀'p).erase s(w, z) := by
          intro e he
          obtain ⟨heG, a, haB1, b, hbP, rfl⟩ := mem_elemBisetEdges_iff.1 he
          rcases Finset.mem_erase.1 haB1 with ⟨haw, ha0⟩
          refine Finset.mem_erase.2 ⟨fun heq ↦ ?_,
            mem_elemBisetEdges_iff.2 ⟨heG, a, ha0, b, hbP, rfl⟩⟩
          rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact haw rfl
          · exact hbP (hB₀B.1 hw_in)
        have hwz_mem : s(w, z) ∈ elemBisetEdges G₂ B₀' B₀'p :=
          (mem_elemBisetEdges_mk hwz).2 (Or.inl ⟨hw_in, hzP⟩)
        have hval_le : elemBisetVal G₂ B₁ B₀'p ≤ elemBisetVal G₂ B₀' B₀'p := by
          rw [elemBisetVal_eq, elemBisetVal_eq, hsdiff_eq]
          have h1 : #(insert w (B₀'p \ B₀')) ≤ #(B₀'p \ B₀') + 1 := Finset.card_insert_le _ _
          have h2 : #(elemBisetEdges G₂ B₁ B₀'p) ≤ #(elemBisetEdges G₂ B₀' B₀'p) - 1 := by
            have := Finset.card_le_card hedge_sub
            rwa [Finset.card_erase_of_mem hwz_mem] at this
          have hpos : 1 ≤ #(elemBisetEdges G₂ B₀' B₀'p) :=
            Finset.one_le_card.2 ⟨s(w, z), hwz_mem⟩
          omega
        have hu₂_ne_w : π u₂ ≠ w := fun h ↦ hwT (h ▸ contractProj_mem_contractTerminals hu₂T)
        exact ⟨B₁, B₀'p, hB₁B, Finset.mem_erase.2 ⟨hu₂_ne_w, hu₂B₀⟩, hv₂B₀,
          Finset.mem_sdiff.2 ⟨hB₀B.1 hw_in, Finset.notMem_erase w B₀'⟩,
          hval_le.trans hB₀val.le⟩
      · -- No neighbor of `w` outside `B₀'p`: lift `(B₀', B₀'p)` directly to `G` for contradiction!
        exfalso
        push Not at hnbr
        let B := Finset.univ.filter fun x : V ↦ π x ∈ B₀'
        let Bp := Finset.univ.filter fun x : V ↦ π x ∈ B₀'p
        have hBB : IsElemBiset T B Bp := by
          refine ⟨fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
            hB₀B.1 (Finset.mem_filter.1 hx).2⟩, ?_⟩
          rw [Finset.disjoint_left]
          intro x hx hxT
          rcases Finset.mem_sdiff.1 hx with ⟨hxP, hxB⟩
          have h1 : π x ∈ B₀'p \ B₀' := Finset.mem_sdiff.2
            ⟨(Finset.mem_filter.1 hxP).2, fun h ↦ hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
          exact Finset.disjoint_left.1 hB₀B.2 h1 (contractProj_mem_contractTerminals hxT)
        have hsdiff_card : #(Bp \ B) ≤ #(B₀'p \ B₀') := by
          refine Finset.card_le_card_of_injOn π (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
          · rcases Finset.mem_sdiff.1 hx with ⟨hxP, hxB⟩
            exact Finset.mem_sdiff.2
              ⟨(Finset.mem_filter.1 hxP).2,
                fun h ↦ hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
          · rw [contractProj_eq_iff] at heq
            rcases heq with rfl | hpair
            · rfl
            · exfalso
              have hxB : π x ∉ B₀' := fun h ↦
                (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hxB hw_in
              · exact hxB (hpi_eq.symm ▸ hw_in)
        have hedge_card : #(elemBisetEdges G B Bp) ≤ #(elemBisetEdges G₂ B₀' B₀'p) := by
          refine Finset.card_le_card_of_injOn (Sym2.map π) (fun e he ↦ ?_)
            (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
          · obtain ⟨heG, x, hxB, y, hyP, rfl⟩ := mem_elemBisetEdges_iff.1 he
            have hx0 : π x ∈ B₀' := (Finset.mem_filter.1 hxB).2
            have hy0 : π y ∉ B₀'p := fun h ↦ hyP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            have hne : π x ≠ π y := fun h ↦ hy0 (h ▸ hB₀B.1 hx0)
            have hadj2 : G₂.Adj (π x) (π y) := contractEdge_adj_iff.2 ⟨hne, x, y, heG, rfl, rfl⟩
            exact (mem_elemBisetEdges_mk hadj2).2 (Or.inl ⟨hx0, hy0⟩)
          · obtain ⟨he₁G, x₁, hx₁, y₁, hy₁, rfl⟩ := mem_elemBisetEdges_iff.1 he₁
            obtain ⟨he₂G, x₂, hx₂, y₂, hy₂, rfl⟩ := mem_elemBisetEdges_iff.1 he₂
            have hnw : ∀ z : V, z ∈ B → (∃ t ∉ Bp, G.Adj z t) → π z ≠ w := by
              intro z hzB ⟨t, htP, hzt⟩ hzw
              have ht0 : π t ∉ B₀'p := fun h ↦ htP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              have hne : w ≠ π t := fun h ↦ ht0 (h ▸ hB₀B.1 hw_in)
              exact hnbr (π t) ht0 (contractEdge_adj_iff.2 ⟨hne, z, t, hzt, hzw, rfl⟩)
            have hx₁w : π x₁ ≠ w := hnw x₁ hx₁ ⟨y₁, hy₁, he₁G⟩
            have hx₂w : π x₂ ≠ w := hnw x₂ hx₂ ⟨y₂, hy₂, he₂G⟩
            have hy₁w : π y₁ ≠ w := fun h ↦
              hy₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm ▸ hB₀B.1 hw_in⟩)
            have hinj_ne : ∀ z₁ z₂ : V, π z₁ = π z₂ → π z₁ ≠ w → z₁ = z₂ := by
              intro z₁ z₂ h12 hnw'
              rw [contractProj_eq_iff] at h12
              rcases h12 with rfl | hpair
              · rfl
              · exfalso
                rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hnw' rfl
                · exact hnw' hpi_eq
            rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hinj_ne x₁ x₂ h1 hx₁w, hinj_ne y₁ y₂ h2 hy₁w]
            · rw [hinj_ne x₁ y₂ h1 hx₁w, hinj_ne y₁ x₂ h2 hy₁w, Sym2.eq_swap]
        have hle := elemConn_le_elemBisetVal (G := G) hBB
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₂B₀⟩)
          (fun h ↦ hv₂B₀ (Finset.mem_filter.1 h).2)
        rw [elemBisetVal_eq] at hle
        rw [elemBisetVal_eq] at hB₀val
        omega
    · by_cases hw_inP : w ∈ B₀'p
      · exact ⟨B₀', B₀'p, hB₀B, hu₂B₀, hv₂B₀, Finset.mem_sdiff.2 ⟨hw_inP, hw_in⟩, hB₀val.le⟩
      · -- `w ∉ B₀'p`: symmetrically shift `w` into `B₀'p` if `w` has a neighbor in `B₀'`.
        by_cases hnbr : ∃ z ∈ B₀', G₂.Adj z w
        · obtain ⟨z, hz0, hzw⟩ := hnbr
          let B₁p := insert w B₀'p
          have hsub : B₀' ⊆ B₁p := hB₀B.1.trans (Finset.subset_insert w B₀'p)
          have hB₁B : IsElemBiset T₂ B₀' B₁p := by
            refine ⟨hsub, ?_⟩
            rw [Finset.disjoint_left]
            intro c hc hcT
            rcases Finset.mem_sdiff.1 hc with ⟨hcP, hcnot⟩
            rcases Finset.mem_insert.1 hcP with rfl | hcP0
            · exact hwT hcT
            · exact Finset.disjoint_left.1 hB₀B.2 (Finset.mem_sdiff.2 ⟨hcP0, hcnot⟩) hcT
          have hsdiff_eq : B₁p \ B₀' = insert w (B₀'p \ B₀') := by
            ext c
            simp only [B₁p, Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id (fun hc ↦ ⟨hc, h2⟩),
              fun h ↦ h.elim (fun hcw ↦ ⟨Or.inl hcw, hcw ▸ hw_in⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
          have hedge_sub :
              elemBisetEdges G₂ B₀' B₁p ⊆ (elemBisetEdges G₂ B₀' B₀'p).erase s(z, w) := by
            intro e he
            obtain ⟨heG, a, ha0, b, hbP1, rfl⟩ := mem_elemBisetEdges_iff.1 he
            have hbw : b ≠ w := fun h ↦ hbP1 (h ▸ Finset.mem_insert_self w B₀'p)
            have hbP0 : b ∉ B₀'p := fun h ↦ hbP1 (Finset.mem_insert_of_mem h)
            refine Finset.mem_erase.2 ⟨fun heq ↦ ?_,
              mem_elemBisetEdges_iff.2 ⟨heG, a, ha0, b, hbP0, rfl⟩⟩
            rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hbw rfl
            · exact hw_in ha0
          have hzw_mem : s(z, w) ∈ elemBisetEdges G₂ B₀' B₀'p :=
            (mem_elemBisetEdges_mk hzw).2 (Or.inl ⟨hz0, hw_inP⟩)
          have hval_le : elemBisetVal G₂ B₀' B₁p ≤ elemBisetVal G₂ B₀' B₀'p := by
            rw [elemBisetVal_eq, elemBisetVal_eq, hsdiff_eq]
            have h1 : #(insert w (B₀'p \ B₀')) ≤ #(B₀'p \ B₀') + 1 := Finset.card_insert_le _ _
            have h2 : #(elemBisetEdges G₂ B₀' B₁p) ≤ #(elemBisetEdges G₂ B₀' B₀'p) - 1 := by
              have := Finset.card_le_card hedge_sub
              rwa [Finset.card_erase_of_mem hzw_mem] at this
            have hpos : 1 ≤ #(elemBisetEdges G₂ B₀' B₀'p) :=
              Finset.one_le_card.2 ⟨s(z, w), hzw_mem⟩
            omega
          have hv₂_ne_w : π v₂ ≠ w := fun h ↦ hwT (h ▸ contractProj_mem_contractTerminals hv₂T)
          exact ⟨B₀', B₁p, hB₁B, hu₂B₀, by simp [B₁p, hv₂_ne_w, hv₂B₀],
            Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, hw_in⟩, hval_le.trans hB₀val.le⟩
        · exfalso
          push Not at hnbr
          let B := Finset.univ.filter fun x : V ↦ π x ∈ B₀'
          let Bp := Finset.univ.filter fun x : V ↦ π x ∈ B₀'p
          have hBB : IsElemBiset T B Bp := by
            refine ⟨fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              hB₀B.1 (Finset.mem_filter.1 hx).2⟩, ?_⟩
            rw [Finset.disjoint_left]
            intro x hx hxT
            rcases Finset.mem_sdiff.1 hx with ⟨hxP, hxB⟩
            have h1 : π x ∈ B₀'p \ B₀' := Finset.mem_sdiff.2
              ⟨(Finset.mem_filter.1 hxP).2,
                fun h ↦ hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
            exact Finset.disjoint_left.1 hB₀B.2 h1 (contractProj_mem_contractTerminals hxT)
          have hsdiff_card : #(Bp \ B) ≤ #(B₀'p \ B₀') := by
            refine Finset.card_le_card_of_injOn π (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
            · rcases Finset.mem_sdiff.1 hx with ⟨hxP, hxB⟩
              exact Finset.mem_sdiff.2
                ⟨(Finset.mem_filter.1 hxP).2,
                fun h ↦ hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
            · rw [contractProj_eq_iff] at heq
              rcases heq with rfl | hpair
              · rfl
              · exfalso
                have hxP : π x ∈ B₀'p := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
                rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hw_inP hxP
                · exact hw_inP (hpi_eq.symm ▸ hxP)
          have hedge_card : #(elemBisetEdges G B Bp) ≤ #(elemBisetEdges G₂ B₀' B₀'p) := by
            refine Finset.card_le_card_of_injOn (Sym2.map π) (fun e he ↦ ?_)
              (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
            · obtain ⟨heG, x, hxB, y, hyP, rfl⟩ := mem_elemBisetEdges_iff.1 he
              have hx0 : π x ∈ B₀' := (Finset.mem_filter.1 hxB).2
              have hy0 : π y ∉ B₀'p := fun h ↦ hyP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              have hne : π x ≠ π y := fun h ↦ hy0 (h ▸ hB₀B.1 hx0)
              have hadj2 : G₂.Adj (π x) (π y) := contractEdge_adj_iff.2 ⟨hne, x, y, heG, rfl, rfl⟩
              exact (mem_elemBisetEdges_mk hadj2).2 (Or.inl ⟨hx0, hy0⟩)
            · obtain ⟨he₁G, x₁, hx₁, y₁, hy₁, rfl⟩ := mem_elemBisetEdges_iff.1 he₁
              obtain ⟨he₂G, x₂, hx₂, y₂, hy₂, rfl⟩ := mem_elemBisetEdges_iff.1 he₂
              have hnw : ∀ z : V, z ∉ Bp → (∃ t ∈ B, G.Adj t z) → π z ≠ w := by
                intro z hzP ⟨t, htB, htz⟩ hzw
                have ht0 : π t ∈ B₀' := (Finset.mem_filter.1 htB).2
                have hne : π t ≠ w := fun h ↦ hw_in (h ▸ ht0)
                exact hnbr (π t) ht0 (contractEdge_adj_iff.2 ⟨hne, t, z, htz, rfl, hzw⟩)
              have hy₁w : π y₁ ≠ w := hnw y₁ hy₁ ⟨x₁, hx₁, he₁G⟩
              have hx₁w : π x₁ ≠ w := fun h ↦ hw_in (h ▸ (Finset.mem_filter.1 hx₁).2)
              have hinj_ne : ∀ z₁ z₂ : V, π z₁ = π z₂ → π z₁ ≠ w → z₁ = z₂ := by
                intro z₁ z₂ h12 hnw'
                rw [contractProj_eq_iff] at h12
                rcases h12 with rfl | hpair
                · rfl
                · exfalso
                  rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hnw' rfl
                  · exact hnw' hpi_eq
              rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [hinj_ne x₁ x₂ h1 hx₁w, hinj_ne y₁ y₂ h2 hy₁w]
              · rw [hinj_ne x₁ y₂ h1 hx₁w, hinj_ne y₁ x₂ h2 hy₁w, Sym2.eq_swap]
          have hle := elemConn_le_elemBisetVal (G := G) hBB
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₂B₀⟩)
            (fun h ↦ hv₂B₀ (Finset.mem_filter.1 h).2)
          rw [elemBisetVal_eq] at hle hB₀val
          omega
  -- Lift `(B', B'⁺)` (with `w ∈ B'⁺ \ B'`) back to `G`: `p, q ∈ B⁺ \ B` and `val_G = val_{G₂} + 1`.
  let B : Finset V := Finset.univ.filter fun x : V ↦ π x ∈ B'
  let Bp : Finset V := Finset.univ.filter fun x : V ↦ π x ∈ B'p
  have hw_notB' : w ∉ B' := (Finset.mem_sdiff.1 hw_bd).2
  have hw_inB'p : w ∈ B'p := (Finset.mem_sdiff.1 hw_bd).1
  have hpB : p ∈ Bp \ B := Finset.mem_sdiff.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hw_inB'p⟩,
     fun h ↦ hw_notB' (Finset.mem_filter.1 h).2⟩
  have hqB : q ∈ Bp \ B := Finset.mem_sdiff.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hpi_eq.symm ▸ hw_inB'p⟩,
     fun h ↦ hw_notB' (hpi_eq ▸ (Finset.mem_filter.1 h).2)⟩
  have hBB : IsElemBiset T B Bp := by
    refine ⟨fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hB'B.1 (Finset.mem_filter.1 hx).2⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxT
    rcases Finset.mem_sdiff.1 hx with ⟨hxP, hxB⟩
    exact Finset.disjoint_left.1 hB'B.2
      (Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hxP).2,
        fun h ↦ hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩)
      (contractProj_mem_contractTerminals hxT)
  have hu₂B : u₂ ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₂B'⟩
  have hv₂Bp : v₂ ∉ Bp := fun h ↦ hv₂B' (Finset.mem_filter.1 h).2
  have hB_sdiff_card : #(Bp \ B) ≤ #(B'p \ B') + 1 := by
    have h1 : #((Bp \ B).erase q) ≤ #(B'p \ B') := by
      refine Finset.card_le_card_of_injOn π (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
      · rcases Finset.mem_sdiff.1 (Finset.mem_erase.1 hx).2 with ⟨hxP, hxB⟩
        exact Finset.mem_sdiff.2
          ⟨(Finset.mem_filter.1 hxP).2, fun h ↦ hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
      · rw [contractProj_eq_iff] at heq
        rcases heq with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim ((Finset.mem_erase.1 hy).1 rfl)
          · exact False.elim ((Finset.mem_erase.1 hx).1 rfl)
    rw [Finset.card_erase_of_mem hqB] at h1
    have hpos : 1 ≤ #(Bp \ B) := Finset.one_le_card.2 ⟨q, hqB⟩
    omega
  have hB_edges_card : #(elemBisetEdges G B Bp) ≤ #(elemBisetEdges G₂ B' B'p) := by
    refine Finset.card_le_card_of_injOn (Sym2.map π) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · obtain ⟨heG, x, hxB, y, hyP, rfl⟩ := mem_elemBisetEdges_iff.1 he
      have hx0 : π x ∈ B' := (Finset.mem_filter.1 hxB).2
      have hy0 : π y ∉ B'p := fun h ↦ hyP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hne : π x ≠ π y := fun h ↦ hy0 (h ▸ hB'B.1 hx0)
      have hadj2 : G₂.Adj (π x) (π y) := contractEdge_adj_iff.2 ⟨hne, x, y, heG, rfl, rfl⟩
      exact (mem_elemBisetEdges_mk hadj2).2 (Or.inl ⟨hx0, hy0⟩)
    · obtain ⟨_, x₁, hx₁, y₁, hy₁, rfl⟩ := mem_elemBisetEdges_iff.1 he₁
      obtain ⟨_, x₂, hx₂, y₂, hy₂, rfl⟩ := mem_elemBisetEdges_iff.1 he₂
      have hx₁w : π x₁ ≠ w := fun h ↦ hw_notB' (h ▸ (Finset.mem_filter.1 hx₁).2)
      have hy₁w : π y₁ ≠ w := fun h ↦
        hy₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm ▸ hw_inB'p⟩)
      have hinj_ne : ∀ z₁ z₂ : V, π z₁ = π z₂ → π z₁ ≠ w → z₁ = z₂ := by
        intro z₁ z₂ h12 hnw'
        rw [contractProj_eq_iff] at h12
        rcases h12 with rfl | hpair
        · rfl
        · exfalso
          rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnw' rfl
          · exact hnw' hpi_eq
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hinj_ne x₁ x₂ h1 hx₁w, hinj_ne y₁ y₂ h2 hy₁w]
      · rw [hinj_ne x₁ y₂ h1 hx₁w, hinj_ne y₁ x₂ h2 hy₁w, Sym2.eq_swap]
  have hBval : elemBisetVal G B Bp = elemConn G T u₂ v₂ := by
    have hle1 := elemConn_le_elemBisetVal (G := G) hBB hu₂B hv₂Bp
    rw [elemBisetVal_eq] at hB'val hle1 ⊢
    omega
  -- Step 3: Strict submodularity on `(A, A⁺)` with `(B, B⁺)` and with `(B⁺ᶜ, Bᶜ)`.
  have hstrict_pos := elemBisetVal_union_add_inter_add_one_le G hAB.1 hBB.1 hpq hpA hqA hpB hqB
  have hBBc := isElemBiset_compl hBB
  have hpBc : p ∈ Bᶜ \ Bpᶜ := by
    rcases Finset.mem_sdiff.1 hpB with ⟨h1, h2⟩; simp [h1, h2]
  have hqBc : q ∈ Bᶜ \ Bpᶜ := by
    rcases Finset.mem_sdiff.1 hqB with ⟨h1, h2⟩; simp [h1, h2]
  have hstrict_neg := elemBisetVal_union_add_inter_add_one_le G hAB.1 hBBc.1 hpq hpA hqA hpBc hqBc
  rw [elemBisetVal_compl] at hstrict_neg
  -- Union & intersection of bisets are bisets!
  have hbiset_union : ∀ C Cp D Dp : Finset V, IsElemBiset T C Cp → IsElemBiset T D Dp →
      IsElemBiset T (C ∪ D) (Cp ∪ Dp) := by
    intro C Cp D Dp hC hD
    refine ⟨Finset.union_subset_union hC.1 hD.1, ?_⟩
    rw [Finset.disjoint_left]
    intro t ht htT
    rcases Finset.mem_sdiff.1 ht with ⟨htU, htnot⟩
    rcases Finset.mem_union.1 htU with htC | htD
    · exact Finset.disjoint_left.1 hC.2
        (Finset.mem_sdiff.2 ⟨htC, fun h ↦ htnot (Finset.mem_union_left D h)⟩) htT
    · exact Finset.disjoint_left.1 hD.2
        (Finset.mem_sdiff.2 ⟨htD, fun h ↦ htnot (Finset.mem_union_right C h)⟩) htT
  have hbiset_inter : ∀ C Cp D Dp : Finset V, IsElemBiset T C Cp → IsElemBiset T D Dp →
      IsElemBiset T (C ∩ D) (Cp ∩ Dp) := by
    intro C Cp D Dp hC hD
    refine ⟨Finset.inter_subset_inter hC.1 hD.1, ?_⟩
    rw [Finset.disjoint_left]
    intro t ht htT
    rcases Finset.mem_sdiff.1 ht with ⟨htI, htnot⟩
    rcases Finset.mem_inter.1 htI with ⟨htC, htD⟩
    by_cases h1 : t ∈ C
    · exact Finset.disjoint_left.1 hD.2
        (Finset.mem_sdiff.2 ⟨htD, fun h2 ↦ htnot (Finset.mem_inter.2 ⟨h1, h2⟩)⟩) htT
    · exact Finset.disjoint_left.1 hC.2 (Finset.mem_sdiff.2 ⟨htC, h1⟩) htT
  -- On terminals, `t ∈ A ↔ t ∈ A⁺` and `t ∈ B ↔ t ∈ B⁺`.
  have htermA : ∀ t ∈ T, t ∈ Ap ↔ t ∈ A := fun t ht ↦
    ⟨fun h ↦ by_contra fun hn ↦ Finset.disjoint_left.1 hAB.2 (Finset.mem_sdiff.2 ⟨h, hn⟩) ht,
     fun h ↦ hAB.1 h⟩
  have htermB : ∀ t ∈ T, t ∈ Bp ↔ t ∈ B := fun t ht ↦
    ⟨fun h ↦ by_contra fun hn ↦ Finset.disjoint_left.1 hBB.2 (Finset.mem_sdiff.2 ⟨h, hn⟩) ht,
     fun h ↦ hBB.1 h⟩
  have hAB_u := hbiset_union A Ap B Bp hAB hBB
  have hAB_i := hbiset_inter A Ap B Bp hAB hBB
  have hABc_u := hbiset_union A Ap Bpᶜ Bᶜ hAB hBBc
  have hABc_i := hbiset_inter A Ap Bpᶜ Bᶜ hAB hBBc
  -- Step 4: Exhaust the 16 boolean cases on `(x₁ ∈ B, y₁ ∈ B, u₂ ∈ A, v₂ ∈ A)`.
  have hle_u1_u : y₁ ∉ B → elemBisetVal G A Ap ≤ elemBisetVal G (A ∪ B) (Ap ∪ Bp) := fun hyB ↦ by
    rw [hAval]
    exact elemConn_le_elemBisetVal hAB_u (Finset.mem_union_left B hx₁A)
      (by simp [hy₁A, (htermB y₁ hy₁T).not.2 hyB])
  have hle_u1_i : x₁ ∈ B → elemBisetVal G A Ap ≤ elemBisetVal G (A ∩ B) (Ap ∩ Bp) := fun hxB ↦ by
    rw [hAval]
    exact elemConn_le_elemBisetVal hAB_i (Finset.mem_inter.2 ⟨hx₁A, hxB⟩)
      (by simp [hy₁A])
  have hle_u2_u : v₂ ∉ A → elemBisetVal G B Bp ≤ elemBisetVal G (A ∪ B) (Ap ∪ Bp) := fun hvA ↦ by
    rw [hBval]
    exact elemConn_le_elemBisetVal hAB_u (Finset.mem_union_right A hu₂B)
      (by simp [(htermA v₂ hv₂T).not.2 hvA, hv₂Bp])
  have hle_u2_i : u₂ ∈ A → elemBisetVal G B Bp ≤ elemBisetVal G (A ∩ B) (Ap ∩ Bp) := fun huA ↦ by
    rw [hBval]
    exact elemConn_le_elemBisetVal hAB_i (Finset.mem_inter.2 ⟨huA, hu₂B⟩)
      (by simp [hv₂Bp])
  have hle_u1_cu : y₁ ∈ B → elemBisetVal G A Ap ≤ elemBisetVal G (A ∪ Bpᶜ) (Ap ∪ Bᶜ) :=
    fun hyB ↦ by
      rw [hAval]
      exact elemConn_le_elemBisetVal hABc_u (Finset.mem_union_left _ hx₁A)
        (by simp [hy₁A, hyB])
  have hle_u1_ci : x₁ ∉ B → elemBisetVal G A Ap ≤ elemBisetVal G (A ∩ Bpᶜ) (Ap ∩ Bᶜ) :=
    fun hxB ↦ by
      rw [hAval]
      exact elemConn_le_elemBisetVal hABc_i
        (Finset.mem_inter.2 ⟨hx₁A, by simp [(htermB x₁ hx₁T).not.2 hxB]⟩)
        (by simp [hy₁A])
  have hle_u2_cu : u₂ ∉ A → elemBisetVal G B Bp ≤ elemBisetVal G (A ∪ Bpᶜ) (Ap ∪ Bᶜ) :=
    fun huA ↦ by
      rw [hBval, elemConn_comm]
      exact elemConn_le_elemBisetVal hABc_u
        (Finset.mem_union_right A (by simp [hv₂Bp]))
        (by simp [(htermA u₂ hu₂T).not.2 huA, hu₂B])
  have hle_u2_ci : v₂ ∈ A → elemBisetVal G B Bp ≤ elemBisetVal G (A ∩ Bpᶜ) (Ap ∩ Bᶜ) :=
    fun hvA ↦ by
      rw [hBval, elemConn_comm]
      exact elemConn_le_elemBisetVal hABc_i
        (Finset.mem_inter.2 ⟨hvA, by simp [hv₂Bp]⟩)
        (by simp [hu₂B])
  by_cases h1 : x₁ ∈ B <;> by_cases h2 : y₁ ∈ B <;>
    by_cases h3 : u₂ ∈ A <;> by_cases h4 : v₂ ∈ A
  · have := hle_u1_cu h2; have := hle_u2_ci h4; omega
  · have := hle_u1_i h1; have := hle_u2_u h4; omega
  · have := hle_u1_cu h2; have := hle_u2_ci h4; omega
  · have := hle_u1_i h1; have := hle_u2_u h4; omega
  · have := hle_u1_u h2; have := hle_u2_i h3; omega
  · have := hle_u1_u h2; have := hle_u2_i h3; omega
  · -- `(x₁ ∈ B, y₁ ∉ B, u₂ ∉ A, v₂ ∈ A)`
    have := hle_u1_u h2; have := hle_u1_i h1
    have := hle_u2_cu h3; have := hle_u2_ci h4; omega
  · have := hle_u1_i h1; have := hle_u2_u h4; omega
  · have := hle_u1_cu h2; have := hle_u2_ci h4; omega
  · -- `(x₁ ∉ B, y₁ ∈ B, u₂ ∈ A, v₂ ∉ A)`
    have := hle_u2_u h4; have := hle_u2_i h3
    have := hle_u1_cu h2; have := hle_u1_ci h1; omega
  · have := hle_u1_cu h2; have := hle_u2_ci h4; omega
  · have := hle_u1_ci h1; have := hle_u2_cu h3; omega
  · have := hle_u1_u h2; have := hle_u2_i h3; omega
  · have := hle_u1_u h2; have := hle_u2_i h3; omega
  · have := hle_u1_ci h1; have := hle_u2_cu h3; omega
  · have := hle_u1_ci h1; have := hle_u2_cu h3; omega

end ChekuriKorula

/-! ### Reduction Sequences, Lemma 1.2, and Remark 1.1 -/

section ReductionSeq

universe u

/-- A sequence of element-connectivity preserving operations (deleting or contracting an edge
between two non-terminals), tracking the vertex projection `φ : V → W`. -/
inductive ElemConnReductionSeq :
    ∀ {V W : Type u} [Fintype V] [Fintype W],
      SimpleGraph V → Finset V → SimpleGraph W → Finset W → (V → W) → Prop
  | refl {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
      ElemConnReductionSeq G T G T id
  | delete {V W : Type u} [Fintype V] [Fintype W]
      {G : SimpleGraph V} {T : Finset V} {H : SimpleGraph W} {T' : Finset W}
      {φ : V → W} (hseq : ElemConnReductionSeq G T H T' φ)
      {a b : W} (hab : H.Adj a b) (ha : a ∉ T') (hb : b ∉ T')
      (hpres : ∀ x ∈ T', ∀ y ∈ T', x ≠ y →
        elemConn (deleteSingleEdge H a b) T' x y = elemConn H T' x y) :
      ElemConnReductionSeq G T (deleteSingleEdge H a b) T' φ
  | contract {V W : Type u} [Fintype V] [Fintype W]
      {G : SimpleGraph V} {T : Finset V} {H : SimpleGraph W} {T' : Finset W}
      {φ : V → W} (hseq : ElemConnReductionSeq G T H T' φ)
      {a b : W} (hab : H.Adj a b) (ha : a ∉ T') (hb : b ∉ T')
      [Fintype (Quotient (edgeSetoid s(a, b)))]
      (hpres : ∀ x ∈ T', ∀ y ∈ T', x ≠ y →
        elemConn (H.contractEdge s(a, b)) (contractTerminals T' a b)
          (contractProj s(a, b) x) (contractProj s(a, b) y) = elemConn H T' x y) :
      ElemConnReductionSeq G T (H.contractEdge s(a, b)) (contractTerminals T' a b)
        (contractProj s(a, b) ∘ φ)

theorem ElemConnReductionSeq.isMinor {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : Finset V} {G' : SimpleGraph W} {T' : Finset W}
    {φ : V → W} (hseq : ElemConnReductionSeq G T G' T' φ) :
    SimpleGraph.IsMinor G' G := by
  induction hseq with
  | refl => exact SimpleGraph.IsMinor.refl _
  | delete _ _ _ _ _ ih => exact (SimpleGraph.IsMinor.of_le (deleteSingleEdge_le _ _ _)).trans ih
  | contract _ hab _ _ _ ih => exact (hab.isMinor_contractEdge).trans ih

theorem ElemConnReductionSeq.mem_terminals {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : Finset V} {G' : SimpleGraph W} {T' : Finset W}
    {φ : V → W} (hseq : ElemConnReductionSeq G T G' T' φ) {x : V} (hx : x ∈ T) :
    φ x ∈ T' := by
  induction hseq with
  | refl => exact hx
  | delete _ _ _ _ _ ih => exact ih hx
  | contract _ _ _ _ _ ih => exact contractProj_mem_contractTerminals (ih hx)

theorem ElemConnReductionSeq.injOn_terminals {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : Finset V} {G' : SimpleGraph W} {T' : Finset W}
    {φ : V → W} (hseq : ElemConnReductionSeq G T G' T' φ)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (heq : φ x = φ y) : x = y := by
  induction hseq with
  | refl => exact heq
  | delete _ _ _ _ _ ih => exact ih hx hy heq
  | contract hprev _ ha hb _ ih =>
    exact ih hx hy (contractProj_injOn_terminals ha hb (hprev.mem_terminals hx)
      (hprev.mem_terminals hy) heq)

theorem ElemConnReductionSeq.preserves_elemConn {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : Finset V} {G' : SimpleGraph W} {T' : Finset W}
    {φ : V → W} (hseq : ElemConnReductionSeq G T G' T' φ)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    elemConn G' T' (φ x) (φ y) = elemConn G T x y := by
  induction hseq with
  | refl => rfl
  | delete hprev _ _ _ hpres ih =>
    have hne : _ ≠ _ := fun h ↦ hxy (hprev.injOn_terminals hx hy h)
    exact (hpres _ (hprev.mem_terminals hx) _ (hprev.mem_terminals hy) hne).trans (ih hx hy)
  | contract hprev _ _ _ hpres ih =>
    have hne : _ ≠ _ := fun h ↦ hxy (hprev.injOn_terminals hx hy h)
    exact (hpres _ (hprev.mem_terminals hx) _ (hprev.mem_terminals hy) hne).trans (ih hx hy)

/-- Core monotonicity along a reduction sequence for deleting a surviving edge `pq`. -/
private theorem ElemConnReductionSeq.elemConn_delete_le {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : Finset V} {G' : SimpleGraph W} {T' : Finset W}
    {φ : V → W} (hseq : ElemConnReductionSeq G T G' T' φ)
    {p q : V} (hpq_ne : φ p ≠ φ q)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    elemConn (deleteSingleEdge G' (φ p) (φ q)) T' (φ x) (φ y) ≤
      elemConn (deleteSingleEdge G p q) T x y := by
  induction hseq with
  | refl => exact le_rfl
  | @delete _ _ _ _ _ H' T'' φ' hprev a b _ _ _ _ ih =>
    have hle_graph : deleteSingleEdge (deleteSingleEdge H' a b) (φ' p) (φ' q) ≤
        deleteSingleEdge H' (φ' p) (φ' q) := by
      intro w z hwz
      rw [deleteSingleEdge_adj_iff, deleteSingleEdge_adj_iff] at hwz
      exact (deleteSingleEdge_adj_iff H' (φ' p) (φ' q) w z).2 ⟨hwz.1.1, hwz.2⟩
    have hne : φ' x ≠ φ' y := fun h ↦ hxy (hprev.injOn_terminals hx hy h)
    exact (elemConn_mono hle_graph T'' hne).trans (ih hpq_ne hx hy)
  | @contract _ _ _ _ _ H' T'' φ' hprev a b hab ha hb _ _ ih =>
    have hpq_prev : φ' p ≠ φ' q := fun h ↦ hpq_ne (congrArg (contractProj s(a, b)) h)
    have hne : φ' x ≠ φ' y := fun h ↦ hxy (hprev.injOn_terminals hx hy h)
    exact (elemConn_contractEdge_deleteSingleEdge_le H' T'' hab ha hb hpq_ne hne).trans
      (ih hpq_prev hx hy)

/-- **Lemma 1.2 (`lem:deletions-later-allow-deletions-now`).** Let `G'` be a minor of `(G, T)`
obtained by a sequence of element-connectivity preserving operations (`ElemConnReductionSeq`),
and suppose deleting the edge `φ(p)φ(q)` between two non-terminals in `G'` preserves all
pairwise terminal element-connectivities. Then deleting the corresponding edge `pq` in `G`
already preserves all pairwise terminal element-connectivities. -/
theorem deletions_later_allow_deletions_now {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : Finset V} {G' : SimpleGraph W} {T' : Finset W}
    {φ : V → W} (hseq : ElemConnReductionSeq G T G' T' φ)
    {p q : V} (hpq_img : G'.Adj (φ p) (φ q))
    (hdel' : ∀ x ∈ T', ∀ y ∈ T', x ≠ y →
      elemConn (deleteSingleEdge G' (φ p) (φ q)) T' x y = elemConn G' T' x y) :
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      elemConn (deleteSingleEdge G p q) T x y = elemConn G T x y := by
  intro x hx y hy hxy
  have hne' : φ x ≠ φ y := fun h ↦ hxy (hseq.injOn_terminals hx hy h)
  have hle1 := elemConn_deleteSingleEdge_le G T p q hxy
  have hle2 := hseq.elemConn_delete_le hpq_img.ne hx hy hxy
  rw [hdel' _ (hseq.mem_terminals hx) _ (hseq.mem_terminals hy) hne',
    hseq.preserves_elemConn hx hy hxy] at hle2
  exact le_antisymm hle1 hle2

/-- Helper composing two reduction sequences. -/
theorem ElemConnReductionSeq.trans {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {G₁ : SimpleGraph V₁} {T₁ : Finset V₁} {G₂ : SimpleGraph V₂} {T₂ : Finset V₂}
    {G₃ : SimpleGraph V₃} {T₃ : Finset V₃} {φ₁ : V₁ → V₂} {φ₂ : V₂ → V₃}
    (h₁ : ElemConnReductionSeq G₁ T₁ G₂ T₂ φ₁) (h₂ : ElemConnReductionSeq G₂ T₂ G₃ T₃ φ₂) :
    ElemConnReductionSeq G₁ T₁ G₃ T₃ (φ₂ ∘ φ₁) := by
  induction h₂ with
  | refl => exact h₁
  | delete _ hab ha hb hpres ih => exact ElemConnReductionSeq.delete (ih h₁) hab ha hb hpres
  | contract _ hab ha hb hpres ih => exact ElemConnReductionSeq.contract (ih h₁) hab ha hb hpres

/-- **Remark 1.1 (non-terminal independent minor).** By repeatedly applying Theorem 1.2
(`chekuri_korula_reduction`), every finite element-connectivity instance `(G, T)` reduces via
element-connectivity preserving operations to a minor `(H, T')` in which the non-terminals form
an independent set (no edge between two non-terminals). -/
theorem exists_reductionSeq_nonTerminal_independent {V : Type u} [Fintype V]
    (G : SimpleGraph V) (T : Finset V) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (T' : Finset W) (φ : V → W),
      ElemConnReductionSeq G T H T' φ ∧
        SimpleGraph.IsMinor H G ∧
        ∀ x y : W, x ∉ T' → y ∉ T' → ¬ H.Adj x y := by
  classical
  suffices ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V),
      G.edgeSet.ncard = n →
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (T' : Finset W) (φ : V → W),
        ElemConnReductionSeq G T H T' φ ∧
          SimpleGraph.IsMinor H G ∧
          ∀ x y : W, x ∉ T' → y ∉ T' → ¬ H.Adj x y from
    this G.edgeSet.ncard G T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G T hn
    by_cases hex : ∃ p q : V, p ∉ T ∧ q ∉ T ∧ G.Adj p q
    · obtain ⟨p, q, hpT, hqT, hpq⟩ := hex
      rcases chekuri_korula_reduction G T hpq hpT hqT with hdel | hcon
      · have hlt : (deleteSingleEdge G p q).edgeSet.ncard < n := by
          rw [← hn]
          have hfin : G.edgeSet.Finite := Set.toFinite _
          have hsub : (deleteSingleEdge G p q).edgeSet ⊂ G.edgeSet := by
            refine Set.ssubset_iff_subset_ne.2
              ⟨SimpleGraph.edgeSet_mono (deleteSingleEdge_le _ _ _),
              fun heq ↦ ?_⟩
            have hmem : s(p, q) ∈ (deleteSingleEdge G p q).edgeSet := heq ▸ G.mem_edgeSet.2 hpq
            simp [deleteSingleEdge] at hmem
          exact Set.ncard_lt_ncard hsub hfin
        obtain ⟨W, hFW, H, T', φ, hseq, _, hind⟩ :=
          ih _ hlt (deleteSingleEdge G p q) T rfl
        have hstep : ElemConnReductionSeq G T (deleteSingleEdge G p q) T id :=
          ElemConnReductionSeq.delete (ElemConnReductionSeq.refl G T) hpq hpT hqT hdel
        have hfull := hstep.trans hseq
        exact ⟨W, hFW, H, T', φ ∘ id, hfull, hfull.isMinor, hind⟩
      · have hlt : (G.contractEdge s(p, q)).edgeSet.ncard < n := by
          rw [← hn]
          have h1 := hpq.ncard_edgeSet_contractEdge_add_one_le
          omega
        let _ : Fintype (Quotient (edgeSetoid s(p, q))) := Quotient.fintype (edgeSetoid s(p, q))
        obtain ⟨W, hFW, H, T', φ, hseq, _, hind⟩ :=
          ih _ hlt (G.contractEdge s(p, q)) (contractTerminals T p q) rfl
        have hstep : ElemConnReductionSeq G T (G.contractEdge s(p, q)) (contractTerminals T p q)
            (contractProj s(p, q) ∘ id) :=
          ElemConnReductionSeq.contract (ElemConnReductionSeq.refl G T) hpq hpT hqT hcon
        have hfull := hstep.trans hseq
        exact ⟨W, hFW, H, T', φ ∘ (contractProj s(p, q) ∘ id), hfull, hfull.isMinor, hind⟩
    · push Not at hex
      exact ⟨V, inferInstance, G, T, id, ElemConnReductionSeq.refl G T,
        SimpleGraph.IsMinor.refl G, fun x y hx hy ↦ hex x y hx hy⟩

end ReductionSeq

end Papers.arxiv_2508_18637
