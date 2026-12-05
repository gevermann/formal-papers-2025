module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.RankThreeReduced

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Elementary Rank-3 Linear Hypergraphs and Shortest Chains

`ab`-chains, nunchakus, hypergraph cycles, prisms, Lemma `\ref{lem:chains}`, and the shortest
chain characterization of `Hypergraph.dist` for Section 4 of `arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.RepresentsABChain`, `Papers.arxiv_2503_21672.IsABChain`,
  `Papers.arxiv_2503_21672.IsChain`
- `Papers.arxiv_2503_21672.IsNunchaku`, `Papers.arxiv_2503_21672.IsHypergraphCycle`,
  `Papers.arxiv_2503_21672.IsPrism`
- `Papers.arxiv_2503_21672.lem_chains`,
  `Papers.arxiv_2503_21672.dist_le_representsABChain_length`,
  `Papers.arxiv_2503_21672.exists_shortest_abChain`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 643–675): elementary
  linear hypergraphs of rank `3` (chains, nunchakus, cycles, prisms), `dist_H`, and Lemma
  `\ref{lem:chains}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section ElementaryRankThree

variable {V W : Type*}

private lemma list_map_const_sum {α : Type*} {l : List α} {g : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ l, g x = c) : (l.map g).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp [h a List.mem_cons_self, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx)),
      Nat.mul_add, Nat.add_comm]

/-- A list `es` of `3`-edges *represents* `P` as an `ab`-chain. -/
def RepresentsABChain (P : Hypergraph V) (a b : V) (es : List (Set V)) : Prop :=
  ∃ _ : 0 < es.length, a ≠ b ∧ FormsLinearSimpleWalk P es ∧ (∀ e ∈ es, e.ncard = 3) ∧
    a ∈ es[0] ∧ (∀ i (hi : i < es.length), a ∈ es[i] → i = 0) ∧
    b ∈ es[es.length - 1] ∧ (∀ i (hi : i < es.length), b ∈ es[i] → i = es.length - 1)

lemma representsABChain_def (P : Hypergraph V) (a b : V) (es : List (Set V)) :
    RepresentsABChain P a b es ↔
      ∃ _ : 0 < es.length, a ≠ b ∧ FormsLinearSimpleWalk P es ∧ (∀ e ∈ es, e.ncard = 3) ∧
        a ∈ es[0] ∧ (∀ i (hi : i < es.length), a ∈ es[i] → i = 0) ∧
        b ∈ es[es.length - 1] ∧ (∀ i (hi : i < es.length), b ∈ es[i] → i = es.length - 1) := by
  exact Iff.rfl

theorem RepresentsABChain.symm {P : Hypergraph V} {a b : V} {es : List (Set V)}
    (h : RepresentsABChain P a b es) : RepresentsABChain P b a es.reverse := by
  rcases h with ⟨hpos, hab, hw, h3, ha0, ha_only, hbl, hb_only⟩
  refine ⟨by simpa using hpos, hab.symm, hw.reverse, fun e he ↦ h3 e (List.mem_reverse.mp he),
    by simpa using hbl, fun i hi hbi ↦ ?_, by simpa using ha0, fun i hi hai ↦ ?_⟩
  · rw [List.length_reverse] at hi; rw [List.getElem_reverse] at hbi
    have := hb_only (es.length - 1 - i) (by omega) hbi; omega
  · rw [List.length_reverse] at hi ⊢; rw [List.getElem_reverse] at hai
    have := ha_only (es.length - 1 - i) (by omega) hai; omega

private lemma representsABChain_order {P : Hypergraph V} {a b : V} {es : List (Set V)}
    (h : RepresentsABChain P a b es) : P.order = 2 * es.length + 1 := by
  rcases h with ⟨hpos, _, hw, h3, -⟩
  have hord := formsLinearSimpleWalk_order_add_length_sub_one hw
  rw [list_map_const_sum h3] at hord; omega

/-- `P` is an *`ab`-chain* if a linear simple walk of `3`-edges represents `P` from `a` to `b`. -/
def IsABChain (P : Hypergraph V) (a b : V) : Prop := ∃ es, RepresentsABChain P a b es

lemma isABChain_def (P : Hypergraph V) (a b : V) :
    IsABChain P a b ↔ ∃ es, RepresentsABChain P a b es := by exact Iff.rfl

theorem IsABChain.symm {P : Hypergraph V} {a b : V} (h : IsABChain P a b) : IsABChain P b a :=
  let ⟨_, hrep⟩ := h; ⟨_, hrep.symm⟩

/-- `P` is a *chain* if it is an `ab`-chain for some vertices `a` and `b`. -/
def IsChain (P : Hypergraph V) : Prop := ∃ a b, IsABChain P a b

lemma isChain_def (P : Hypergraph V) : IsChain P ↔ ∃ a b, IsABChain P a b := by exact Iff.rfl

private lemma representsABChain_image {P : Hypergraph V} {a b : V} {es : List (Set V)}
    (h : RepresentsABChain P a b es) {f : V → W} (hf : Set.InjOn f V(P)) :
    RepresentsABChain (P.image f) (f a) (f b) (es.map (Set.image f)) := by
  rcases h with ⟨hpos, hab, hw, h3, ha0, ha_only, hbl, hb_only⟩
  have heV : ∀ e ∈ es, e ⊆ V(P) :=
    fun e he ↦ P.subset_vertexSet_of_mem_edgeSet (hw.edgeSet_eq ▸ he)
  have haV : a ∈ V(P) := heV es[0] (List.getElem_mem hpos) ha0
  have hbV : b ∈ V(P) := heV es[es.length - 1] (List.getElem_mem (by omega)) hbl
  refine ⟨by simpa using hpos, fun h ↦ hab (hf haV hbV h), formsLinearSimpleWalk_image hw hf,
    fun g hg ↦ ?_, by simpa only [List.getElem_map] using Set.mem_image_of_mem f ha0,
    fun i hi hai ↦ ?_, by simpa only [List.length_map, List.getElem_map] using
      Set.mem_image_of_mem f hbl, fun i hi hbi ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    rw [(hf.mono (heV e he)).ncard_image]; exact h3 e he
  · rw [List.length_map] at hi; rw [List.getElem_map] at hai
    obtain ⟨x, hxi, hfx⟩ := hai
    exact ha_only i hi (hf (heV es[i] (List.getElem_mem hi) hxi) haV hfx ▸ hxi)
  · rw [List.length_map] at hi ⊢; rw [List.getElem_map] at hbi
    obtain ⟨x, hxi, hfx⟩ := hbi
    exact hb_only i hi (hf (heV es[i] (List.getElem_mem hi) hxi) hbV hfx ▸ hxi)

private lemma iso_isChain_imp {A : Type*} {B : Type*} {K₁ : Hypergraph A} {K₂ : Hypergraph B}
    (ψ : K₁.Iso K₂) (hK : IsChain K₁) : IsChain K₂ := by
  obtain ⟨a, b, es, hrep⟩ := hK
  obtain ⟨f, hf, rfl⟩ := exists_eq_image_of_iso ψ
    ((Hypergraph.isConnected_def _).mp hrep.2.2.1.isConnected).1
  exact ⟨f a, f b, es.map (Set.image f), representsABChain_image hrep hf⟩

theorem iso_isChain_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsChain G ↔ IsChain H :=
  ⟨iso_isChain_imp φ, iso_isChain_imp φ.symm⟩

/-- A *nunchaku* is a hypergraph formed by a linear simple walk `(e₁, …, e_ℓ)` (`ℓ ≥ 2`) with
`|e₁| = |e_ℓ| = 2` and `|e_i| = 3` for `2 ≤ i ≤ ℓ - 1`. -/
def IsNunchaku (N : Hypergraph V) : Prop :=
  ∃ (es : List (Set V)) (_ : 2 ≤ es.length),
    FormsLinearSimpleWalk N es ∧ es[0].ncard = 2 ∧ es[es.length - 1].ncard = 2 ∧
      ∀ i (hi : i < es.length), 0 < i → i < es.length - 1 → es[i].ncard = 3

lemma isNunchaku_def (N : Hypergraph V) :
    IsNunchaku N ↔ ∃ (es : List (Set V)) (_ : 2 ≤ es.length),
      FormsLinearSimpleWalk N es ∧ es[0].ncard = 2 ∧ es[es.length - 1].ncard = 2 ∧
        ∀ i (hi : i < es.length), 0 < i → i < es.length - 1 → es[i].ncard = 3 := by
  exact Iff.rfl

theorem IsNunchaku.isOdd {N : Hypergraph V} (h : IsNunchaku N) : IsOdd N := by
  rcases h with ⟨es, h2, hw, hc0, hcl, hmid⟩
  rw [isOdd_def]; refine ⟨hw.finite_vertexSet, ?_⟩
  have hord := formsLinearSimpleWalk_order_add_length_sub_one hw
  rcases es with _ | ⟨e₀, rest⟩; · simp at h2
  rcases hrev : rest.reverse with _ | ⟨e_last, rmid⟩
  · have hlen0 := congrArg List.length hrev; simp at hlen0; simp [hlen0] at h2
  have hrest : rest = rmid.reverse ++ [e_last] := by simpa using congrArg List.reverse hrev
  subst hrest
  have h0' : e₀.ncard = 2 := hc0
  have hl' : e_last.ncard = 2 := by simpa using hcl
  have hm' : ∀ e ∈ rmid.reverse, e.ncard = 3 := fun e he ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have hk' : k < rmid.reverse.length := hk
    have hlt1 : k + 1 < (e₀ :: (rmid.reverse ++ [e_last])).length := by
      simp only [List.length_cons, List.length_append]; omega
    have hlt2 : k + 1 < (e₀ :: (rmid.reverse ++ [e_last])).length - 1 := by
      simp only [List.length_cons, List.length_append]; omega
    have h3 := hmid (k + 1) hlt1 (by omega) hlt2
    simpa only [List.getElem_cons_succ, List.getElem_append_left hk'] using h3
  have hsum : (List.map Set.ncard (e₀ :: (rmid.reverse ++ [e_last]))).sum =
      2 + (3 * rmid.reverse.length + 2) := by
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, h0', hl',
      list_map_const_sum hm']
    simp
  have hlen : (e₀ :: (rmid.reverse ++ [e_last])).length = rmid.reverse.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  rw [hsum, hlen] at hord
  exact ⟨rmid.reverse.length + 1, by omega⟩

theorem IsNunchaku.isLinear {N : Hypergraph V} (h : IsNunchaku N) : N.IsLinear :=
  let ⟨_, _, hw, _⟩ := h; hw.isLinear

theorem IsNunchaku.isBounded_three {N : Hypergraph V} (h : IsNunchaku N) : N.IsBounded 3 := by
  rcases h with ⟨es, h2, hw, hc0, hcl, hmid⟩
  rw [Hypergraph.isBounded_def]; intro e he
  rw [hw.edgeSet_eq] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨(hw.finite_nonempty es[i] (List.getElem_mem hi)).1, ?_⟩
  by_cases hi0 : i = 0; · subst hi0; omega
  by_cases hil : i = es.length - 1; · subst hil; omega
  have := hmid i hi (by omega) (by omega); omega

private lemma iso_isNunchaku {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsNunchaku G) : IsNunchaku H := by
  rcases hG with ⟨es, h2, hw, hc0, hcl, hmid⟩
  obtain ⟨f, hf, rfl⟩ := exists_eq_image_of_iso φ
    ((Hypergraph.isConnected_def _).mp hw.isConnected).1
  have heV : ∀ e ∈ es, e ⊆ V(G) :=
    fun e he ↦ G.subset_vertexSet_of_mem_edgeSet (hw.edgeSet_eq ▸ he)
  refine ⟨es.map (Set.image f), by simpa using h2, formsLinearSimpleWalk_image hw hf, ?_, ?_,
    fun i hi h0 hl ↦ ?_⟩
  · simp only [List.getElem_map]
    rw [(hf.mono (heV _ (List.getElem_mem (by omega)))).ncard_image]; exact hc0
  · simp only [List.length_map, List.getElem_map]
    rw [(hf.mono (heV _ (List.getElem_mem (by omega)))).ncard_image]; exact hcl
  · rw [List.length_map] at hi hl
    simp only [List.getElem_map]
    rw [(hf.mono (heV _ (List.getElem_mem hi))).ncard_image]; exact hmid i hi h0 hl

theorem iso_isNunchaku_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsNunchaku G ↔ IsNunchaku H := ⟨iso_isNunchaku φ, iso_isNunchaku φ.symm⟩

/-- A *hypergraph cycle* `C` is obtained from an `ab`-chain `P` of length at least `2` by adding a
`3`-edge `{a, b, c}` where `c ∉ V(P)`. -/
def IsHypergraphCycle (C : Hypergraph V) : Prop :=
  ∃ (P : Hypergraph V) (a b c : V) (es : List (Set V)),
    2 ≤ es.length ∧ RepresentsABChain P a b es ∧ c ∉ V(P) ∧
      V(C) = insert c V(P) ∧ E(C) = insert {a, b, c} E(P)

lemma isHypergraphCycle_def (C : Hypergraph V) :
    IsHypergraphCycle C ↔ ∃ (P : Hypergraph V) (a b c : V) (es : List (Set V)),
      2 ≤ es.length ∧ RepresentsABChain P a b es ∧ c ∉ V(P) ∧
        V(C) = insert c V(P) ∧ E(C) = insert {a, b, c} E(P) := by exact Iff.rfl

private lemma cycle_size_and_order {C P : Hypergraph V} {a b c : V} {es : List (Set V)}
    (hrep : RepresentsABChain P a b es) (hcP : c ∉ V(P)) (hVC : V(C) = insert c V(P))
    (hEC : E(C) = insert {a, b, c} E(P)) :
    V(C).Finite ∧ C.order = 2 * es.length + 2 ∧ C.size = es.length + 1 ∧
      ({a, b, c} : Set V) ∉ E(P) := by
  have hVP := hrep.2.2.1.finite_vertexSet
  have hnotE : ({a, b, c} : Set V) ∉ E(P) := fun h ↦
    hcP (P.mem_vertexSet_of_mem_edgeSet h (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)))
  refine ⟨hVC ▸ hVP.insert c, ?_, ?_, hnotE⟩
  · rw [Hypergraph.order_def, hVC, Set.ncard_insert_of_notMem hcP hVP, ← Hypergraph.order_def,
      representsABChain_order hrep]
  · rw [Hypergraph.size_def, hEC, Set.ncard_insert_of_notMem hnotE
      (P.finite_edgeSet_of_finite_vertexSet hVP), ← Hypergraph.size_def,
      hrep.2.2.1.size_eq_length]

theorem IsHypergraphCycle.isEven {C : Hypergraph V} (h : IsHypergraphCycle C) : IsEven C := by
  rcases h with ⟨P, a, b, c, es, _, hrep, hcP, hVC, hEC⟩
  obtain ⟨hfin, hord, -⟩ := cycle_size_and_order hrep hcP hVC hEC
  rw [isEven_def]; exact ⟨hfin, ⟨es.length + 1, by omega⟩⟩

theorem IsHypergraphCycle.isUniform_three {C : Hypergraph V} (h : IsHypergraphCycle C) :
    C.IsUniform 3 := by
  rcases h with ⟨P, a, b, c, es, _, hrep, hcP, _, hEC⟩
  rcases hrep with ⟨hpos, hab, hw, h3, ha0, _, hbl, _⟩
  have haP := P.mem_vertexSet_of_mem_edgeSet (hw.edgeSet_eq ▸ List.getElem_mem hpos) ha0
  have hbP := P.mem_vertexSet_of_mem_edgeSet (hw.edgeSet_eq ▸ List.getElem_mem (by omega)) hbl
  rw [Hypergraph.isUniform_def]; intro f hf; rcases hEC ▸ hf with rfl | hfP
  · refine ⟨((Set.finite_singleton c).insert b).insert a, ?_⟩
    have hac : a ∉ ({b, c} : Set V) := fun h ↦ h.elim (fun h1 ↦ hab h1)
      fun h1 ↦ hcP ((Set.mem_singleton_iff.mp h1) ▸ haP)
    have hbc : b ≠ c := fun h ↦ hcP (h ▸ hbP)
    rw [Set.ncard_insert_of_notMem hac ((Set.finite_singleton c).insert b), Set.ncard_pair hbc]
  · have hfe : f ∈ es := by rw [hw.edgeSet_eq] at hfP; exact hfP
    exact ⟨(hw.finite_nonempty f hfe).1, h3 f hfe⟩

theorem IsHypergraphCycle.isLinear {C : Hypergraph V} (h : IsHypergraphCycle C) : C.IsLinear := by
  rcases h with ⟨P, a, b, c, es, h2, hrep, hcP, _, hEC⟩
  rcases hrep with ⟨_, _, hw, _, _, ha_only, _, hb_only⟩
  have hsub : ∀ f ∈ E(P), (({a, b, c} : Set V) ∩ f).Subsingleton := fun f hf z₁ hz₁ z₂ hz₂ ↦ by
    have hf' : f ∈ es := by rw [hw.edgeSet_eq] at hf; exact hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf'
    have hnotc : ∀ z ∈ es[i], z ≠ c := fun z hz hzc ↦
      hcP (P.mem_vertexSet_of_mem_edgeSet hf (hzc ▸ hz))
    rcases hz₁.1 with rfl | rfl | h1 <;> rcases hz₂.1 with rfl | rfl | h2'
    · rfl
    · have := ha_only i hi hz₁.2; have := hb_only i hi hz₂.2; omega
    · exact False.elim (hnotc z₂ hz₂.2 (Set.mem_singleton_iff.mp h2'))
    · have := hb_only i hi hz₁.2; have := ha_only i hi hz₂.2; omega
    · rfl
    · exact False.elim (hnotc z₂ hz₂.2 (Set.mem_singleton_iff.mp h2'))
    · exact False.elim (hnotc z₁ hz₁.2 (Set.mem_singleton_iff.mp h1))
    · exact False.elim (hnotc z₁ hz₁.2 (Set.mem_singleton_iff.mp h1))
    · exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2').symm
  rw [Hypergraph.isLinear_def]; intro f₁ hf₁ f₂ hf₂ hne
  rcases hEC ▸ hf₁ with rfl | h₁ <;> rcases hEC ▸ hf₂ with rfl | h₂
  · exact False.elim (hne rfl)
  · exact hsub f₂ h₂
  · exact Set.inter_comm f₁ {a, b, c} ▸ hsub f₁ h₁
  · exact hw.isLinear.inter_subsingleton h₁ h₂ hne

theorem IsHypergraphCycle.isConnected {C : Hypergraph V} (h : IsHypergraphCycle C) :
    C.IsConnected := by
  rcases h with ⟨P, a, b, c, es, _, hrep, _, hVC, hEC⟩
  have hsub : P.IsSubhypergraph C := ⟨hVC.symm ▸ Set.subset_insert c V(P),
    hEC.symm ▸ Set.subset_insert _ E(P)⟩
  have haP : a ∈ V(P) := P.mem_vertexSet_of_mem_edgeSet
    (hrep.2.2.1.edgeSet_eq ▸ List.getElem_mem hrep.1) hrep.2.2.2.2.1
  have habc : ({a, b, c} : Set V) ∈ E(C) := hEC ▸ Set.mem_insert _ _
  have hto_a : ∀ u ∈ V(C), C.VertReachable u a := fun u hu ↦ by
    rcases hVC ▸ hu with rfl | huP
    · exact Hypergraph.VertReachable.of_mem_edgeSet habc
        (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)) (Set.mem_insert a _)
    · exact (((Hypergraph.isConnected_def P).mp hrep.2.2.1.isConnected).2
        huP haP).of_isSubhypergraph hsub
  rw [Hypergraph.isConnected_def]
  exact ⟨⟨c, hVC ▸ Set.mem_insert c V(P)⟩,
    fun u hu v hv ↦ (hto_a u hu).trans (hto_a v hv).symm⟩

private lemma cycle_no_leafEdge {C : Hypergraph V} (h : IsHypergraphCycle C) :
    ∀ f, ¬ IsLeafEdge C f := by
  rcases h with ⟨P, a, b, c, es, h2, hrep, hcP, hVC, hEC⟩
  obtain ⟨hfinC, _, _, hnotE⟩ := cycle_size_and_order hrep hcP hVC hEC
  rcases hrep with ⟨hpos, hab, hw, _, ha0, ha_only, hbl, hb_only⟩
  have deg2 : ∀ {e₁ e₂ : Set V} {v : V}, e₁ ∈ E(C) → e₂ ∈ E(C) → e₁ ≠ e₂ → v ∈ e₁ → v ∈ e₂ →
      1 < C.degree v := fun {e₁ e₂ v} h₁ h₂ hne hv₁ hv₂ ↦ by
    have hsub : ({e₁, e₂} : Set (Set V)) ⊆ C.incEdges v := Set.insert_subset
      (Hypergraph.mem_incEdges_iff.mpr ⟨h₁, hv₁⟩)
      (Set.singleton_subset_iff.mpr (Hypergraph.mem_incEdges_iff.mpr ⟨h₂, hv₂⟩))
    have := Set.ncard_le_ncard hsub (C.finite_incEdges hfinC v)
    rw [Set.ncard_pair hne, ← Hypergraph.degree_def] at this; omega
  have heC : ∀ i (hi : i < es.length), es[i] ∈ E(C) := fun i hi ↦
    hEC ▸ Set.mem_insert_of_mem _ (hw.edgeSet_eq ▸ List.getElem_mem hi)
  have habcC : ({a, b, c} : Set V) ∈ E(C) := hEC ▸ Set.mem_insert _ _
  have hda : 1 < C.degree a := deg2 habcC (heC 0 hpos)
    (fun h ↦ hnotE (h ▸ hw.edgeSet_eq ▸ List.getElem_mem hpos)) (Set.mem_insert a _) ha0
  have hlast_mem : es[es.length - 1]'(by omega) ∈ E(P) :=
    hw.edgeSet_eq ▸ List.getElem_mem (by omega)
  have hdb : 1 < C.degree b := deg2 habcC (heC (es.length - 1) (by omega))
    (fun h ↦ hnotE (h ▸ hlast_mem))
    (Set.mem_insert_of_mem a (Set.mem_insert b _)) hbl
  intro f hfL
  rcases hEC ▸ hfL.mem with rfl | hfP
  · exact hab (hfL.sub ⟨Set.mem_insert a _, hda⟩
      ⟨Set.mem_insert_of_mem a (Set.mem_insert b _), hdb⟩)
  · have hfP' : f ∈ es := by rw [hw.edgeSet_eq] at hfP; exact hfP
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfP'
    by_cases hi0 : i = 0
    · subst hi0; obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one 0 (by omega))
      have hxm : x ∈ es[0] ∧ x ∈ es[1] := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
      have hdx := deg2 (heC 0 hpos) (heC 1 (by omega))
        (fun h ↦ (by omega : 0 ≠ 1) ((List.Nodup.getElem_inj_iff hw.nodup).mp h)) hxm.1 hxm.2
      have hxa : x ≠ a := fun hxa ↦ by have := ha_only 1 (by omega) (hxa ▸ hxm.2); omega
      exact hxa (hfL.sub ⟨hxm.1, hdx⟩ ⟨ha0, hda⟩)
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one (i - 1) (by omega))
      have hxm : x ∈ es[i - 1] ∧ x ∈ es[i - 1 + 1] :=
        (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
      have hxi : x ∈ es[i] := (by congr 1; omega : es[i - 1 + 1] = es[i]) ▸ hxm.2
      have hdx := deg2 (heC (i - 1) (by omega)) (heC i hi)
        (fun h ↦ (by omega : i - 1 ≠ i) ((List.Nodup.getElem_inj_iff hw.nodup).mp h)) hxm.1 hxi
      by_cases hil : i = es.length - 1
      · subst hil
        have hxb : x ≠ b := fun hxb ↦ by
          have := hb_only (es.length - 1 - 1) (by omega) (hxb ▸ hxm.1); omega
        exact hxb (hfL.sub ⟨hxi, hdx⟩ ⟨hbl, hdb⟩)
      · obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one i (by omega))
        have hym : y ∈ es[i] ∧ y ∈ es[i + 1] :=
          (Set.mem_inter_iff _ _ _).mp (hy ▸ Set.mem_singleton y)
        have hdy := deg2 (heC i hi) (heC (i + 1) (by omega))
          (fun h ↦ (by omega : i ≠ i + 1) ((List.Nodup.getElem_inj_iff hw.nodup).mp h)) hym.1 hym.2
        have hxy : x ≠ y := fun hxy ↦ Set.disjoint_left.mp
          (hw.disjoint_of_add_two_le (i - 1) (i + 1) (by omega) (by omega) (by omega))
          hxm.1 (hxy.symm ▸ hym.2)
        exact hxy (hfL.sub ⟨hxi, hdx⟩ ⟨hym.1, hdy⟩)

theorem IsHypergraphCycle.isReduced {C : Hypergraph V} (h : IsHypergraphCycle C) : IsReduced C :=
  isReduced_iff.mpr fun e he _ ↦ cycle_no_leafEdge h e he

private lemma iso_isHypergraphCycle {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsHypergraphCycle G) : IsHypergraphCycle H := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_image_of_iso φ
    ((Hypergraph.isConnected_def G).mp hG.isConnected).1
  rcases hG with ⟨P, a, b, c, es, h2, hrep, hcP, hVG, hEG⟩
  have hVP_sub : V(P) ⊆ V(G) := hVG.symm ▸ Set.subset_insert c V(P)
  have hcG : c ∈ V(G) := hVG ▸ Set.mem_insert c V(P)
  refine ⟨P.image f, f a, f b, f c, es.map (Set.image f), by simpa using h2,
    representsABChain_image hrep (hf.mono hVP_sub),
    fun ⟨x, hxP, hfx⟩ ↦ hcP (hf (hVP_sub hxP) hcG hfx ▸ hxP),
    by simp [hVG], by ext g; simp [hEG]⟩

theorem iso_isHypergraphCycle_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsHypergraphCycle G ↔ IsHypergraphCycle H :=
  ⟨iso_isHypergraphCycle φ, iso_isHypergraphCycle φ.symm⟩

/-- The *prism* is obtained from a cycle `C` of length `3` by adding the `3`-edge consisting of
all vertices of degree `1` in `C`. -/
def IsPrism (H : Hypergraph V) : Prop :=
  ∃ C : Hypergraph V, IsHypergraphCycle C ∧ C.size = 3 ∧
    V(H) = V(C) ∧ E(H) = insert {v ∈ V(C) | C.degree v = 1} E(C)

lemma isPrism_def (H : Hypergraph V) :
    IsPrism H ↔ ∃ C : Hypergraph V, IsHypergraphCycle C ∧ C.size = 3 ∧
      V(H) = V(C) ∧ E(H) = insert {v ∈ V(C) | C.degree v = 1} E(C) := by exact Iff.rfl

private lemma prism_cycle_props {C : Hypergraph V} (hC : IsHypergraphCycle C) (hs3 : C.size = 3) :
    let d₁ := {v ∈ V(C) | C.degree v = 1}
    V(C).Finite ∧ C.order = 6 ∧ d₁.Finite ∧ d₁.ncard = 3 ∧ d₁ ∉ E(C) ∧
      (∀ v ∈ V(C), C.degree v = 1 ∨ C.degree v = 2) ∧
      (∀ f ∈ E(C), (d₁ ∩ f).Subsingleton) := by
  intro d₁; obtain ⟨P, a, b, c, es, h2, hrep, hcP, hVC, hEC⟩ := hC
  obtain ⟨hfinC, hordC, hsizeC, -⟩ := cycle_size_and_order hrep hcP hVC hEC
  have hlen2 : es.length = 2 := by omega
  have hord6 : C.order = 6 := by omega
  have hd₁_fin : d₁.Finite := hfinC.subset fun _ h ↦ h.1
  have hdeg12 : ∀ v ∈ V(C), C.degree v = 1 ∨ C.degree v = 2 := fun v hvC ↦ by
    have hpos : 1 ≤ C.degree v := by
      rcases hVC ▸ hvC with hvc | hvP
      · exact (Set.ncard_pos (C.finite_incEdges hfinC _)).mpr ⟨({a, b, c} : Set V),
          Hypergraph.mem_incEdges_iff.mpr ⟨hEC ▸ Set.mem_insert _ _,
            hvc ▸ Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)⟩⟩
      · obtain ⟨e, he, hve⟩ := Set.mem_sUnion.mp (hrep.2.2.1.vertexSet_eq ▸ hvP)
        exact (Set.ncard_pos (C.finite_incEdges hfinC v)).mpr ⟨e,
          Hypergraph.mem_incEdges_iff.mpr ⟨hEC ▸ Set.mem_insert_of_mem _
            (hrep.2.2.1.edgeSet_eq ▸ he), hve⟩⟩
    have hle3 : C.degree v ≤ 3 := hs3 ▸ Set.ncard_le_ncard (C.incEdges_subset_edgeSet v)
      (C.finite_edgeSet_of_finite_vertexSet hfinC)
    have hne3 : C.degree v ≠ 3 := fun h3 ↦ by
      have hall : C.incEdges v = E(C) := Set.eq_of_subset_of_ncard_le (C.incEdges_subset_edgeSet v)
        (by rw [← Hypergraph.size_def, hs3, ← Hypergraph.degree_def, h3])
        (C.finite_edgeSet_of_finite_vertexSet hfinC)
      have hv_abc : v ∈ ({a, b, c} : Set V) :=
        (Hypergraph.mem_incEdges_iff.mp (hall.symm ▸ hEC ▸ Set.mem_insert ({a, b, c} : Set V) _)).2
      have h0e : es[0]'(by omega) ∈ E(P) :=
        hrep.2.2.1.edgeSet_eq ▸ List.getElem_mem (by omega)
      have h1e : es[1]'(by omega) ∈ E(P) :=
        hrep.2.2.1.edgeSet_eq ▸ List.getElem_mem (by omega)
      have hv0 : v ∈ es[0]'(by omega) :=
        (Hypergraph.mem_incEdges_iff.mp (hall.symm ▸ hEC ▸ Set.mem_insert_of_mem _ h0e)).2
      have hv1 : v ∈ es[1]'(by omega) :=
        (Hypergraph.mem_incEdges_iff.mp (hall.symm ▸ hEC ▸ Set.mem_insert_of_mem _ h1e)).2
      rcases hv_abc with rfl | rfl | hvc
      · exact absurd (hrep.2.2.2.2.2.1 1 (by omega) hv1) (by omega)
      · exact absurd (hrep.2.2.2.2.2.2.2 0 (by omega) hv0) (by omega)
      · exact hcP ((Set.mem_singleton_iff.mp hvc) ▸ P.mem_vertexSet_of_mem_edgeSet h0e hv0)
    omega
  have hC_unif : C.IsUniform 3 :=
    IsHypergraphCycle.isUniform_three ⟨P, a, b, c, es, h2, hrep, hcP, hVC, hEC⟩
  have hd₁_card : d₁.ncard = 3 := by
    classical
    have hsum := hC_unif.sum_degree_eq_mul_size hfinC
    have hsum1 : ∑ v ∈ hfinC.toFinset, (if C.degree v = 1 then 1 else 0) = d₁.ncard := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (hfinC.toFinset.filter fun v ↦ C.degree v = 1) = hd₁_fin.toFinset := by
        ext v; simp [d₁]
      rw [hfilt, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hsum2 : ∑ v ∈ hfinC.toFinset, (C.degree v + if C.degree v = 1 then 1 else 0) =
        ∑ _ ∈ hfinC.toFinset, 2 := Finset.sum_congr rfl fun v hv ↦ by
      rcases hdeg12 v (hfinC.mem_toFinset.mp hv) with h | h <;> simp [h]
    rw [Finset.sum_add_distrib, hsum, hsum1, Finset.sum_const, smul_eq_mul] at hsum2
    have hcardV : hfinC.toFinset.card = C.order := by
      rw [Hypergraph.order_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    omega
  have hnoleaf := cycle_no_leafEdge ⟨P, a, b, c, es, h2, hrep, hcP, hVC, hEC⟩
  have hd₁_notE : d₁ ∉ E(C) := fun h ↦ hnoleaf d₁ ((isLeafEdge_def C d₁).mpr ⟨h, by
    have hemp : {v ∈ d₁ | 1 < C.degree v} = ∅ := by ext v; simp [d₁]; omega
    rw [hemp]; exact Set.subsingleton_empty⟩)
  have hsub_inter : ∀ f ∈ E(C), (d₁ ∩ f).Subsingleton := fun f hf ↦ by
    have hns : ¬ {v ∈ f | 1 < C.degree v}.Subsingleton := fun hs ↦
      hnoleaf f ((isLeafEdge_def C f).mpr ⟨hf, hs⟩)
    obtain ⟨u, hu, w, hw, huw⟩ := Set.not_subsingleton_iff.mp hns
    have hpair : ({u, w} : Set V) ⊆ f := Set.insert_subset hu.1 (Set.singleton_subset_iff.mpr hw.1)
    have h1 : (f \ {u, w}).ncard = 1 := by
      rw [Set.ncard_sdiff hpair, hC_unif.ncard_eq hf, Set.ncard_pair huw]
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
    refine (Set.subsingleton_singleton (a := z)).anti fun v ⟨hvd₁, hvf⟩ ↦ ?_
    refine Set.mem_singleton_iff.mp (hz ▸ ⟨hvf, fun h ↦ ?_⟩)
    rcases h with rfl | hvw
    · have := hvd₁.2; have := hu.2; omega
    · have := hvd₁.2; have := hw.2; rw [Set.mem_singleton_iff.mp hvw] at *; omega
  exact ⟨hfinC, hord6, hd₁_fin, hd₁_card, hd₁_notE, hdeg12, hsub_inter⟩

theorem IsPrism.order_eq_six {H : Hypergraph V} (h : IsPrism H) : H.order = 6 := by
  rcases h with ⟨C, hC, hs3, hVH, -⟩
  rw [Hypergraph.order_def, hVH, ← Hypergraph.order_def, (prism_cycle_props hC hs3).2.1]

theorem IsPrism.isEven {H : Hypergraph V} (h : IsPrism H) : IsEven H := by
  have h6 := h.order_eq_six
  rcases h with ⟨C, hC, hs3, hVH, -⟩
  rw [isEven_def]; exact ⟨hVH ▸ (prism_cycle_props hC hs3).1, h6 ▸ by decide⟩

theorem IsPrism.size_eq_four {H : Hypergraph V} (h : IsPrism H) : H.size = 4 := by
  rcases h with ⟨C, hC, hs3, _, hEH⟩
  obtain ⟨hfinC, _, _, _, hd₁_notE, -⟩ := prism_cycle_props hC hs3
  rw [Hypergraph.size_def, hEH,
    Set.ncard_insert_of_notMem hd₁_notE (C.finite_edgeSet_of_finite_vertexSet hfinC),
    ← Hypergraph.size_def, hs3]

theorem IsPrism.isUniform_three {H : Hypergraph V} (h : IsPrism H) : H.IsUniform 3 := by
  rcases h with ⟨C, hC, hs3, _, hEH⟩
  obtain ⟨_, _, hd₁_fin, hd₁_card, -⟩ := prism_cycle_props hC hs3
  rw [Hypergraph.isUniform_def]; intro f hf; rcases hEH ▸ hf with rfl | hfC
  · exact ⟨hd₁_fin, hd₁_card⟩
  · exact hC.isUniform_three f hfC

theorem IsPrism.isLinear {H : Hypergraph V} (h : IsPrism H) : H.IsLinear := by
  rcases h with ⟨C, hC, hs3, _, hEH⟩
  have hsub := (prism_cycle_props hC hs3).2.2.2.2.2.2
  rw [Hypergraph.isLinear_def]; intro f₁ hf₁ f₂ hf₂ hne
  rcases hEH ▸ hf₁ with rfl | h₁ <;> rcases hEH ▸ hf₂ with rfl | h₂
  · exact False.elim (hne rfl)
  · exact hsub f₂ h₂
  · exact Set.inter_comm f₁ _ ▸ hsub f₁ h₁
  · exact hC.isLinear.inter_subsingleton h₁ h₂ hne

theorem IsPrism.isConnected {H : Hypergraph V} (h : IsPrism H) : H.IsConnected := by
  rcases h with ⟨C, hC, _, hVH, hEH⟩
  have hsub : C.IsSubhypergraph H := ⟨hVH.symm.subset, hEH.symm ▸ Set.subset_insert _ E(C)⟩
  obtain ⟨hne, hreach⟩ := (Hypergraph.isConnected_def C).mp hC.isConnected
  exact (Hypergraph.isConnected_def H).mpr ⟨hVH ▸ hne,
    fun _ hu _ hv ↦ (hreach (hVH ▸ hu) (hVH ▸ hv)).of_isSubhypergraph hsub⟩

theorem IsPrism.degree_eq_two {H : Hypergraph V} (h : IsPrism H) :
    ∀ v ∈ V(H), H.degree v = 2 := by
  rcases h with ⟨C, hC, hs3, hVH, hEH⟩
  obtain ⟨hfinC, _, _, _, hd₁_notE, hdeg12, -⟩ := prism_cycle_props hC hs3
  have hHeq : H = addTreeEdge C {v ∈ V(C) | C.degree v = 1} := by
    refine Hypergraph.ext ?_ ?_
    · rw [hVH, addTreeEdge_vertexSet]
      have hsub : {v ∈ V(C) | C.degree v = 1} ⊆ V(C) := fun _ hv ↦ hv.1
      rw [Set.union_eq_self_of_subset_right hsub]
    · rw [hEH, addTreeEdge_edgeSet]
  have hdeg := addTreeEdge_degree hfinC hd₁_notE
  intro v hvH; rw [hHeq]; have hvC : v ∈ V(C) := hVH ▸ hvH
  rcases hdeg12 v hvC with h1 | h2
  · rw [hdeg.1 v ⟨hvC, h1⟩, h1]
  · rw [hdeg.2 v (fun h ↦ by have := h.2; omega), h2]

theorem IsPrism.isReduced {H : Hypergraph V} (h : IsPrism H) : IsReduced H := by
  rw [isReduced_iff]; intro e he hc3
  have heq : {v ∈ e | 1 < H.degree v} = e := by
    ext v; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro hve
    rw [h.degree_eq_two v (H.mem_vertexSet_of_mem_edgeSet he.mem hve)]; omega
  have hsub : e.Subsingleton := heq ▸ he.sub
  rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
  · simp [h0] at hc3
  · simp [hx] at hc3

private lemma iso_isPrism {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsPrism G) : IsPrism H := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_image_of_iso φ
    ((Hypergraph.isConnected_def G).mp hG.isConnected).1
  rcases hG with ⟨C, hC, hs3, hVG, hEG⟩
  have hfC : Set.InjOn f V(C) := hVG ▸ hf
  have hisoC : C.Iso (C.image f) := iso_of_image_injOn hfC
  have hd₁_img : f '' {v ∈ V(C) | C.degree v = 1} =
      {w ∈ V(C.image f) | (C.image f).degree w = 1} := by
    ext w; simp only [Hypergraph.image_vertexSet, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, ⟨hvC, hd1⟩, hfv⟩ ↦ ⟨⟨v, hvC, hfv⟩,
        hfv ▸ (degree_image_of_injOn hfC hvC).trans hd1⟩,
      fun ⟨⟨v, hvC, hfv⟩, hd1⟩ ↦ ⟨v, ⟨hvC,
        (degree_image_of_injOn hfC hvC).symm.trans (hfv ▸ hd1)⟩, hfv⟩⟩
  exact ⟨C.image f, (iso_isHypergraphCycle_iff hisoC).mp hC, hisoC.size_eq.symm.trans hs3,
    by simp [hVG], by ext g; simp [hEG, hd₁_img]⟩

theorem iso_isPrism_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsPrism G ↔ IsPrism H := ⟨iso_isPrism φ, iso_isPrism φ.symm⟩

private lemma chain_prefix_of_mem {P : Hypergraph V} {a b c : V} {es : List (Set V)}
    (hac : a ≠ c) (hrep : RepresentsABChain P a b es) (hcP : c ∈ V(P)) :
    ∃ Q : Hypergraph V, Q.IsSubhypergraph P ∧ IsABChain Q a c := by
  classical
  rcases hrep with ⟨hpos, _, hw, h3, ha0, ha_only, -⟩
  have hex : ∃ k, ∃ _ : k < es.length, c ∈ es[k] := by
    rw [hw.vertexSet_eq] at hcP
    obtain ⟨e, he, hce⟩ := Set.mem_sUnion.mp hcP
    have he' : e ∈ es := he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he'; exact ⟨k, hk, hce⟩
  let i := Nat.find hex
  have hi : i < es.length := (Nat.find_spec hex).1
  have hci : c ∈ es[i] := (Nat.find_spec hex).2
  let qs := es.take (i + 1)
  have hqs_len : qs.length = i + 1 := List.length_take_of_le (by omega)
  have hQsub : (walkHypergraph qs).IsSubhypergraph P :=
    ⟨fun _ h ↦ hw.vertexSet_eq ▸ Set.sUnion_mono (fun _ h' ↦
        List.mem_of_mem_take h') (walkHypergraph_vertexSet qs ▸ h),
      fun _ h ↦ hw.edgeSet_eq ▸ List.mem_of_mem_take (walkHypergraph_edgeSet qs ▸ h)⟩
  refine ⟨walkHypergraph qs, hQsub, qs, ⟨hqs_len ▸ Nat.succ_pos i, hac,
    formsLinearSimpleWalk_take hw (by omega) (by omega),
    fun e he ↦ h3 e (List.mem_of_mem_take he), ?_, fun r hr har ↦ ?_, ?_, fun r hr hcr ↦ ?_⟩⟩
  · have : qs[0]'(hqs_len ▸ Nat.succ_pos i) = es[0] := List.getElem_take
    rwa [this]
  · have hr' : r < i + 1 := hqs_len ▸ hr
    have : qs[r] = es[r] := List.getElem_take
    rw [this] at har; exact ha_only r (by omega) har
  · have hq0 : qs[qs.length - 1]'(hqs_len ▸ Nat.sub_lt (Nat.succ_pos i) Nat.one_pos) = es[i] := by
      rw [List.getElem_take]; congr 1; omega
    rwa [hq0]
  · have hr' : r < i + 1 := hqs_len ▸ hr
    have : qs[r] = es[r] := List.getElem_take
    rw [this] at hcr
    have hge := Nat.find_min' hex ⟨by omega, hcr⟩
    omega

/-- Lemma `\ref{lem:chains}`: in a linear hypergraph `H`, the union of an `ab`-chain `P` and a
`bc`-chain `P'` (`a, b, c` pairwise distinct) contains an `ac`-chain. -/
theorem lem_chains {H P P' : Hypergraph V} (hlin : H.IsLinear) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hPsub : P.IsSubhypergraph H) (hP'sub : P'.IsSubhypergraph H)
    (hP : IsABChain P a b) (hP' : IsABChain P' b c) :
    ∃ Q : Hypergraph V, Q.IsSubhypergraph (hypergraphUnion P P') ∧ IsABChain Q a c := by
  classical
  have _ := And.intro hab hbc
  by_cases hcP : c ∈ V(P)
  · obtain ⟨es, hrep⟩ := hP
    obtain ⟨Q, hQ, hacQ⟩ := chain_prefix_of_mem hac hrep hcP
    exact ⟨Q, hQ.trans (isSubhypergraph_hypergraphUnion_left P P'), hacQ⟩
  by_cases haP' : a ∈ V(P')
  · obtain ⟨es', hrep'⟩ := hP'
    obtain ⟨Q, hQ, hcaQ⟩ := chain_prefix_of_mem hac.symm hrep'.symm haP'
    exact ⟨Q, hQ.trans (isSubhypergraph_hypergraphUnion_right P P'), hcaQ.symm⟩
  obtain ⟨es, hpos, _, hw, h3, ha0, ha_only, hbl, -⟩ := hP
  obtain ⟨es', hpos', _, hw', h3', hb0', _, hcl', hc_only'⟩ := hP'
  have hbP' : b ∈ V(P') := P'.mem_vertexSet_of_mem_edgeSet
    (hw'.edgeSet_eq ▸ List.getElem_mem hpos') hb0'
  have hex_i : ∃ k, ∃ _ : k < es.length, (es[k] ∩ V(P')).Nonempty :=
    ⟨es.length - 1, by omega, b, hbl, hbP'⟩
  let i := Nat.find hex_i
  have hi : i < es.length := (Nat.find_spec hex_i).1
  have hmin_i : ∀ k (hk : k < i), Disjoint (es[k]'(by omega)) V(P') := fun k hk ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne ↦ absurd (Nat.find_min' hex_i ⟨by omega, hne⟩) (by omega)
  have hex_r : ∃ r, ∃ _ : r < es'.reverse.length, (es[i] ∩ es'.reverse[r]).Nonempty := by
    obtain ⟨x, hxi, hxP'⟩ := (Nat.find_spec hex_i).2
    rw [hw'.vertexSet_eq] at hxP'
    obtain ⟨e', he', hxe'⟩ := Set.mem_sUnion.mp hxP'
    have he'' : e' ∈ es'.reverse := List.mem_reverse.mpr he'
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he''
    exact ⟨r, hr, x, hxi, hxe'⟩
  let r := Nat.find hex_r
  have hr : r < es'.length := by
    have hr' : r < es'.reverse.length := (Nat.find_spec hex_r).1
    exact List.length_reverse ▸ hr'
  let j := es'.length - 1 - r
  have hj : j < es'.length := by omega
  have hij_ne : (es[i] ∩ es'[j]).Nonempty := by
    have hspec := (Nat.find_spec hex_r).2
    rwa [List.getElem_reverse] at hspec
  have hmax_j : ∀ s (hs : s < es'.length), j < s → Disjoint es[i] es'[s] := fun s hs hjs ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    have hrev_eq : es'.reverse[es'.length - 1 - s]'(by simp; omega) = es'[s] := by
      rw [List.getElem_reverse]; congr 1; omega
    have := Nat.find_min' hex_r ⟨by simp; omega, hrev_eq.symm ▸ hne⟩; omega
  have hne_ij : es[i] ≠ es'[j] := fun heq ↦ by
    have hsubP' : es'[j] ⊆ V(P') := P'.subset_vertexSet_of_mem_edgeSet
      (hw'.edgeSet_eq ▸ List.getElem_mem hj)
    by_cases hi0 : i = 0
    · have ha_i : a ∈ es[i] := by simp only [hi0]; exact ha0
      exact haP' (hsubP' (heq ▸ ha_i))
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one (i - 1) (by omega))
      have hxm : x ∈ es[i - 1] ∧ x ∈ es[i - 1 + 1] := by
        have hmem : x ∈ ({x} : Set V) := Set.mem_singleton x
        rw [← hx] at hmem; exact hmem
      have hxi : x ∈ es[i] := (by congr 1; omega : es[i - 1 + 1] = es[i]) ▸ hxm.2
      exact Set.disjoint_left.mp (hmin_i (i - 1) (by omega)) hxm.1 (hsubP' (heq ▸ hxi))
  have hadj_ij : (es[i] ∩ es'[j]).ncard = 1 := by
    have hsub := hlin.inter_subsingleton (hPsub.2 (hw.edgeSet_eq ▸ List.getElem_mem hi))
      (hP'sub.2 (hw'.edgeSet_eq ▸ List.getElem_mem hj)) hne_ij
    obtain ⟨x, hx⟩ := hij_ne
    have heq : es[i] ∩ es'[j] = {x} := Set.Subset.antisymm (fun y hy ↦ hsub hy hx)
      (Set.singleton_subset_iff.mpr hx)
    rw [heq, Set.ncard_singleton]
  let es₁ := es.take (i + 1)
  let es₂ := (es'.reverse.take (r + 1)).reverse
  have hes₁_len : es₁.length = i + 1 := List.length_take_of_le (by omega)
  have htake_rev_len : (es'.reverse.take (r + 1)).length = r + 1 :=
    List.length_take_of_le (by simp; omega)
  have hes₂_len : es₂.length = r + 1 := by simp [es₂, htake_rev_len]
  have hw₁ := formsLinearSimpleWalk_take hw (by omega) (by omega : i + 1 ≤ es.length)
  have hw₂ := (formsLinearSimpleWalk_take hw'.reverse (by omega)
    (by simp; omega : r + 1 ≤ es'.reverse.length)).reverse
  have hes₁_get : ∀ p (hp : p < i + 1), es₁[p]'(hes₁_len ▸ hp) = es[p]'(by omega) :=
    fun p hp ↦ List.getElem_take
  have hes₂_get : ∀ t (ht : t < r + 1),
      es₂[t]'(hes₂_len ▸ ht) = es'[j + t]'(by omega) := fun t ht ↦ by
    simp only [es₂, List.getElem_reverse]
    have hidx : (es'.reverse.take (r + 1)).length - 1 - t = r - t := by
      rw [htake_rev_len]; omega
    have hlt : (es'.reverse.take (r + 1)).length - 1 - t < (es'.reverse.take (r + 1)).length := by
      rw [htake_rev_len]; omega
    have heq : (es'.reverse.take (r + 1))[(es'.reverse.take (r + 1)).length - 1 - t]'hlt =
        es'.reverse[r - t]'(by simp; omega) := by
      rw [List.getElem_take]; congr 1
    rw [heq, List.getElem_reverse]; congr 1; omega
  let qs := es₁ ++ es₂
  have hqs_len : qs.length = i + r + 2 := by simp [qs, hes₁_len, hes₂_len]; omega
  let Q := walkHypergraph qs
  have hQwalk : FormsLinearSimpleWalk Q qs := formsLinearSimpleWalk_append hw₁ hw₂
    (walkHypergraph_vertexSet qs) (walkHypergraph_edgeSet qs)
    (by rw [show es₁[es₁.length - 1]'(by omega) = es₁[i]'(by omega) by congr 1; omega,
          hes₁_get i (by omega), show es₂[0]'(by omega) = es'[j + 0] from hes₂_get 0 (by omega)]
        exact hne_ij)
    (by rw [show es₁[es₁.length - 1]'(by omega) = es₁[i]'(by omega) by congr 1; omega,
          hes₁_get i (by omega), show es₂[0]'(by omega) = es'[j + 0] from hes₂_get 0 (by omega)]
        exact hadj_ij)
    (fun p q hp hq hpq ↦ by
      have hp' : p < i + 1 := hes₁_len ▸ hp
      have hq' : q < r + 1 := hes₂_len ▸ hq
      rw [hes₁_get p hp', hes₂_get q hq']
      by_cases hpi : p < i
      · exact (hmin_i p hpi).mono_right (P'.subset_vertexSet_of_mem_edgeSet
          (hw'.edgeSet_eq ▸ List.getElem_mem (by omega)))
      · obtain rfl : p = i := by omega
        have hq0 : q ≠ 0 := fun hq0 ↦ hpq ⟨by omega, hq0⟩
        exact hmax_j (j + q) (by omega) (by omega))
  have hQsub : Q.IsSubhypergraph (hypergraphUnion P P') := by
    have hEsub : E(Q) ⊆ E(P) ∪ E(P') := by
      rintro e he
      rw [walkHypergraph_edgeSet] at he
      rcases List.mem_append.mp he with h1 | h2
      · exact Or.inl (hw.edgeSet_eq ▸ List.mem_of_mem_take h1)
      · exact Or.inr (hw'.edgeSet_eq ▸ List.mem_reverse.mp
          (List.mem_of_mem_take (List.mem_reverse.mp h2)))
    refine ⟨fun x hx ↦ ?_, fun e he ↦ (hypergraphUnion_edgeSet P P').symm ▸ hEsub he⟩
    rw [walkHypergraph_vertexSet] at hx
    obtain ⟨e, he, hxe⟩ := Set.mem_sUnion.mp hx
    rw [hypergraphUnion_vertexSet]
    exact (hEsub (walkHypergraph_edgeSet qs ▸ he)).elim
      (fun h ↦ Or.inl (P.mem_vertexSet_of_mem_edgeSet h hxe))
      fun h ↦ Or.inr (P'.mem_vertexSet_of_mem_edgeSet h hxe)
  refine ⟨Q, hQsub, qs, ⟨by omega, hac, hQwalk,
    fun e he ↦ (List.mem_append.mp he).elim (fun h ↦ h3 e (List.mem_of_mem_take h))
      (fun h ↦ h3' e (List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp h)))),
    ?_, fun p hp hap ↦ ?_, ?_, fun p hp hcp ↦ ?_⟩⟩
  · rw [List.getElem_append_left (by omega), hes₁_get 0 (by omega)]; exact ha0
  · by_cases hp1 : p < es₁.length
    · rw [List.getElem_append_left hp1, hes₁_get p (hes₁_len ▸ hp1)] at hap
      exact ha_only p (by omega) hap
    · rw [List.getElem_append_right (by omega), hes₂_get (p - es₁.length) (by omega)] at hap
      exact False.elim (haP' (P'.mem_vertexSet_of_mem_edgeSet
        (hw'.edgeSet_eq ▸ List.getElem_mem (by omega)) hap))
  · have hget : qs[qs.length - 1]'(by omega) = es'[es'.length - 1] := by
      rw [List.getElem_append_right (by omega)]
      have heq : es₂[qs.length - 1 - es₁.length]'(by omega) = es₂[r]'(by omega) := by
        congr 1; omega
      rw [heq, hes₂_get r (by omega)]; congr 1; omega
    rwa [hget]
  · by_cases hp1 : p < es₁.length
    · rw [List.getElem_append_left hp1, hes₁_get p (hes₁_len ▸ hp1)] at hcp
      exact False.elim (hcP (P.mem_vertexSet_of_mem_edgeSet
        (hw.edgeSet_eq ▸ List.getElem_mem (by omega)) hcp))
    · rw [List.getElem_append_right (by omega), hes₂_get (p - es₁.length) (by omega)] at hcp
      have := hc_only' (j + (p - es₁.length)) (by omega) hcp
      omega

private lemma dist_le_one_of_mem_edge {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : H.VertReachable u v ∧ H.dist u v ≤ 1 := by
  refine ⟨Hypergraph.VertReachable.of_mem_edgeSet he hu hv, ?_⟩
  by_cases huv : u = v; · subst huv; simp [Hypergraph.dist_self]
  · exact (Hypergraph.dist_eq_one_iff.mpr ⟨huv, e, he, hu, hv⟩).le

/-- The hypergraph distance `H.dist a b` is at most the length of any `ab`-chain in `H`. -/
theorem dist_le_representsABChain_length {H P : Hypergraph V} (hsub : P.IsSubhypergraph H)
    {a b : V} {es : List (Set V)} (hrep : RepresentsABChain P a b es) :
    H.dist a b ≤ es.length := by
  rcases hrep with ⟨hpos, _, hw, _, ha0, _, hbl, -⟩
  have hstep : ∀ k (hk : k < es.length), ∀ v ∈ es[k], H.VertReachable a v ∧ H.dist a v ≤ k + 1 := by
    intro k; induction k with
    | zero =>
      intro hk v hv
      exact dist_le_one_of_mem_edge (hsub.2 (hw.edgeSet_eq ▸ List.getElem_mem hk)) ha0 hv
    | succ k ih =>
      intro hk v hv
      obtain ⟨w, hw_int⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one k hk)
      have hwm : w ∈ es[k] ∧ w ∈ es[k + 1] := by
        have hmem : w ∈ ({w} : Set V) := Set.mem_singleton w
        rw [← hw_int] at hmem; exact hmem
      obtain ⟨hraw, hdaw⟩ := ih (by omega) w hwm.1
      obtain ⟨hrwv, hdwv⟩ := dist_le_one_of_mem_edge
        (hsub.2 (hw.edgeSet_eq ▸ List.getElem_mem hk)) hwm.2 hv
      exact ⟨hraw.trans hrwv, (Hypergraph.dist_triangle_of_vertReachable hraw hrwv).trans
        (by omega)⟩
  have hb := (hstep (es.length - 1) (by omega) b hbl).2
  omega

private lemma walk_getVert_props {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    w.getVert w.length = v ∧
      (∀ k (hk : k < w.length),
        w.getVert k ∈ w.edges[k]'(w.length_edges.symm ▸ hk) ∧
          w.getVert (k + 1) ∈ w.edges[k]'(w.length_edges.symm ▸ hk)) ∧
      (∀ k, k ≤ w.length → H.dist u (w.getVert k) ≤ k ∧ H.dist (w.getVert k) v ≤ w.length - k) := by
  induction w with
  | nil hu => simp [Hypergraph.dist_self]
  | @cons u x v e he hux hxe _ p ih =>
    refine ⟨by simpa using ih.1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · cases k with
      | zero => simp [hux, hxe]
      | succ k => simpa using ih.2.1 k (by simpa using hk)
    · cases k with
      | zero => exact ⟨by simp [Hypergraph.dist_self], Hypergraph.dist_le_walk_length _⟩
      | succ k =>
        have hk' : k ≤ p.length := by simpa using hk
        obtain ⟨hd1, hd2⟩ := ih.2.2 k hk'
        obtain ⟨hr_ux, hd_ux⟩ := dist_le_one_of_mem_edge he hux hxe
        have hr_xk := (p.take k hk').vertReachable
        have htri := (Hypergraph.dist_triangle_of_vertReachable hr_ux hr_xk).trans
          (Nat.add_le_add hd_ux hd1)
        refine ⟨?_, by simpa using hd2⟩
        simpa [Nat.add_comm] using htri

/-- In a connected linear `3`-uniform hypergraph `H`, any two distinct vertices `a, b ∈ V(H)` are
connected by a shortest `ab`-chain of length `H.dist a b`. -/
theorem exists_shortest_abChain {H : Hypergraph V} (hc : H.IsConnected) (hlin : H.IsLinear)
    (hu : H.IsUniform 3) {a b : V} (ha : a ∈ V(H)) (hb : b ∈ V(H)) (hab : a ≠ b) :
    ∃ (P : Hypergraph V) (es : List (Set V)),
      P.IsSubhypergraph H ∧ RepresentsABChain P a b es ∧ es.length = H.dist a b := by
  obtain ⟨p, hp, hlen⟩ := hc.exists_isPath_length_eq_dist ha hb
  obtain ⟨hend, hmem, hdist⟩ := walk_getVert_props p
  let es := p.edges
  have hes_len : es.length = p.length := p.length_edges
  have hpos : 0 < es.length := hes_len ▸ p.length_pos_of_ne hab
  have hnd : es.Nodup := (Hypergraph.Walk.isPath_iff.mp hp).2
  have heH : ∀ e ∈ es, e ∈ E(H) := fun e he ↦ p.mem_edgeSet_of_mem_edges he
  let P := walkHypergraph es
  have hPsub : P.IsSubhypergraph H := by
    refine ⟨fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · rw [walkHypergraph_vertexSet] at hx
      obtain ⟨e, he, hxe⟩ := Set.mem_sUnion.mp hx
      exact H.mem_vertexSet_of_mem_edgeSet (heH e he) hxe
    · rw [walkHypergraph_edgeSet] at he; exact heH e he
  have hwalk : FormsLinearSimpleWalk P es := by
    refine formsLinearSimpleWalk_mk (List.length_pos_iff.mp hpos) hnd
      (fun e he ↦ ⟨hu.finite_of_mem (heH e he), ?_⟩)
      (walkHypergraph_vertexSet es) (walkHypergraph_edgeSet es)
      (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · obtain ⟨_, _, _, _, _, hxe, -⟩ := p.exists_mem_vertices_of_mem_edges he; exact ⟨_, hxe⟩
    · have hi' : i + 1 < p.length := hes_len ▸ hi
      have hx_in : p.getVert (i + 1) ∈ es[i] ∩ es[i + 1] :=
        ⟨(hmem i (by omega)).2, (hmem (i + 1) hi').1⟩
      have hne_e : es[i] ≠ es[i + 1] := fun h ↦
        (by omega : i ≠ i + 1) ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hsub := hlin.inter_subsingleton (heH _ (List.getElem_mem (by omega)))
        (heH _ (List.getElem_mem hi)) hne_e
      have heq : es[i] ∩ es[i + 1] = {p.getVert (i + 1)} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hx_in) (Set.singleton_subset_iff.mpr hx_in)
      rw [heq, Set.ncard_singleton]
    · rw [Set.disjoint_left]; intro z hzi hzj
      have hd1 := (dist_le_one_of_mem_edge (heH _ (List.getElem_mem hi))
        (hmem i (hes_len ▸ hi)).1 hzi).2
      have hd2 := (dist_le_one_of_mem_edge (heH _ (List.getElem_mem hj)) hzj
        (hmem j (hes_len ▸ hj)).2).2
      have hzV := H.mem_vertexSet_of_mem_edgeSet (heH _ (List.getElem_mem hi)) hzi
      have htri1 := hc.dist_triangle ha (p.getVert_mem_vertexSet i) hzV
      have htri2 := hc.dist_triangle ha hzV (p.getVert_mem_vertexSet (j + 1))
      have htri3 := hc.dist_triangle ha (p.getVert_mem_vertexSet (j + 1)) hb
      have hdi := (hdist i (by omega)).1
      have hdj := (hdist (j + 1) (by omega)).2
      omega
  refine ⟨P, es, hPsub, ⟨hpos, hab, hwalk, fun e he ↦ hu.ncard_eq (heH e he),
    by simpa using (hmem 0 (hes_len ▸ hpos)).1, fun i hi hai ↦ ?_, ?_, fun i hi hbi ↦ ?_⟩,
    hes_len.trans hlen⟩
  · by_contra hi0
    have hd1 := (dist_le_one_of_mem_edge (heH _ (List.getElem_mem hi)) hai
      (hmem i (hes_len ▸ hi)).2).2
    have htri := hc.dist_triangle ha (p.getVert_mem_vertexSet (i + 1)) hb
    have hdi := (hdist (i + 1) (by omega)).2
    omega
  · have hb_in := (hmem (p.length - 1) (by omega)).2
    rw [Nat.sub_add_cancel (hes_len ▸ hpos), hend] at hb_in
    have heq : p.edges[p.length - 1]'(p.length_edges ▸ Nat.sub_lt (hes_len ▸ hpos) Nat.one_pos) =
        es[es.length - 1] := by congr 1; simp [es, hes_len]
    exact heq ▸ hb_in
  · by_contra hil
    have hd1 := (dist_le_one_of_mem_edge (heH _ (List.getElem_mem hi))
      (hmem i (hes_len ▸ hi)).1 hbi).2
    have htri := hc.dist_triangle ha (p.getVert_mem_vertexSet i) hb
    have hdi := (hdist i (by omega)).1
    omega

end ElementaryRankThree

end Papers.arxiv_2503_21672
