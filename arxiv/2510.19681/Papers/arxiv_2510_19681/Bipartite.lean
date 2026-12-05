module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19681.BipartiteConstructions
public import Papers.arxiv_2510_19681.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Cherry Counting in Bipartite Graphs

Bipartite Ahlswede--Katona theorem and foundational structural reductions for degree-constrained
bipartite cherry counting on $r \times s$ bipartite graphs, formalized under standard Lean axioms.

## Main declarations

* **Constrained and extremal bipartite families**: `bipartiteLeftFinset`, `bipartiteRightFinset`,
  `constrainedBipartiteFamily`, `maxConstrainedBipartiteZagreb`, `extremalBipartiteFamily`.
* **Bipartite structural and comap helpers**: `firstZagrebIndex_congr_decidable`,
  `degree_congr_eq`, `card_edgeFinset_congr_eq`, `firstZagrebIndex_congr_eq`,
  `isBipartiteWith_of_no_same_side`, `sum_left_degrees_eq_edges`, `exists_sorted_bipartite`.
* **Extremal bipartite reductions**: `extremalBipartiteFamily_adj_of_le_right`,
  `extremalBipartiteFamily_neighborFinset_inr_antitone`, `ferrers_adj_iff`,
  `maxDegreeLeft_eq_zero_idx`, `maxDegreeRight_eq_zero_idx`,
  `exists_mem_extremalBipartiteFamily_maxDegreeLeft_le_maxDegreeRight`, `graftRightStar`,
  `graftRightStar_props`, `rightStarRemainder`, `rightStarRemainder_props`,
  `exists_higher_maxDegreeRight_of_lt`, `exists_max_right_extremal_sorted`.
* **Bipartite Ahlswede--Katona theorem**: `firstZagrebIndex_le_bipartiteQuasiStar`,
  `copyCount_cherryGraph_le_bipartiteQuasiStar`.

## Source correspondence

Corresponds to Sections 1.2 and 3 (`Star_main_revision.tex`,
lines 273--294, 418--601, and 645--684): `\label{Sec:note-bipartite}`, and
`\label{CLAIM:dw1>=du1}`, together with the star-grafting remainder and right-degree-raising
reductions used in `\label{THM-bi-degree-du1}` (`arXiv:2510.19681`).

## Formalization Notes

None in the bipartite theorems and claims formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Bipartite Families and Degree-Ordering Helpers -/

/-- The left vertex part `Finset.univ.map Function.Embedding.inl` of `Fin r ⊕ Fin s`. -/
def bipartiteLeftFinset (r s : ℕ) : Finset (Fin r ⊕ Fin s) :=
  Finset.univ.map Function.Embedding.inl

/-- Definitional unfolding of `bipartiteLeftFinset`. -/
theorem bipartiteLeftFinset_def (r s : ℕ) :
    bipartiteLeftFinset r s = Finset.univ.map Function.Embedding.inl := by rfl

/-- The right vertex part `Finset.univ.map Function.Embedding.inr` of `Fin r ⊕ Fin s`. -/
def bipartiteRightFinset (r s : ℕ) : Finset (Fin r ⊕ Fin s) :=
  Finset.univ.map Function.Embedding.inr

/-- Definitional unfolding of `bipartiteRightFinset`. -/
theorem bipartiteRightFinset_def (r s : ℕ) :
    bipartiteRightFinset r s = Finset.univ.map Function.Embedding.inr := by rfl

@[simp, grind =] theorem mem_bipartiteLeftFinset_iff {r s : ℕ} {v : Fin r ⊕ Fin s} :
    v ∈ bipartiteLeftFinset r s ↔ ∃ i : Fin r, v = .inl i := by
  simp [bipartiteLeftFinset_def, eq_comm]

@[simp, grind =] theorem mem_bipartiteRightFinset_iff {r s : ℕ} {v : Fin r ⊕ Fin s} :
    v ∈ bipartiteRightFinset r s ↔ ∃ j : Fin s, v = .inr j := by
  simp [bipartiteRightFinset_def, eq_comm]

/-- The family $\mathcal{B}(r, s, \ell, k, m)$ of bipartite graphs on `Fin r ⊕ Fin s` with `m`
edges containing a subset `I ⊆ Fin r` of size `l` whose vertices have degree at least `k`. -/
def constrainedBipartiteFamily (r s l k m : ℕ) : Set (SimpleGraph (Fin r ⊕ Fin s)) :=
  {G | G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.edgeSet.ncard = m ∧
    ∃ I : Finset (Fin r), #I = l ∧ (k : WithTop ℕ) ≤ minDegreeOn G (I.map Function.Embedding.inl)}

/-- Definitional unfolding of `constrainedBipartiteFamily`. -/
theorem constrainedBipartiteFamily_def (r s l k m : ℕ) :
    constrainedBipartiteFamily r s l k m =
      {G | G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.edgeSet.ncard = m ∧
        ∃ I : Finset (Fin r), #I = l ∧
          (k : WithTop ℕ) ≤ minDegreeOn G (I.map Function.Embedding.inl)} := by rfl

@[simp, grind =] theorem mem_constrainedBipartiteFamily_iff {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} :
    G ∈ constrainedBipartiteFamily r s l k m ↔
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.edgeSet.ncard = m ∧
        ∃ I : Finset (Fin r), #I = l ∧
          (k : WithTop ℕ) ≤ minDegreeOn G (I.map Function.Embedding.inl) := by rfl

/-- Characterization of `constrainedBipartiteFamily` via `#G.edgeFinset` and vertex degrees. -/
theorem mem_constrainedBipartiteFamily_iff_degree {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] :
    G ∈ constrainedBipartiteFamily r s l k m ↔
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ #G.edgeFinset = m ∧
        ∃ I : Finset (Fin r), #I = l ∧ ∀ i ∈ I, k ≤ G.degree (.inl i) := by
  rw [mem_constrainedBipartiteFamily_iff, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  simp only [le_minDegreeOn_iff, Finset.mem_map, Function.Embedding.inl_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Maximum first Zagreb index $\phi(r, s, \ell, k, m) = \max\{Z_1(G) : G \in
\mathcal{B}(r, s, \ell, k, m)\}$ (`0` if empty). -/
noncomputable def maxConstrainedBipartiteZagreb (r s l k m : ℕ) : ℝ :=
  sSup ((fun G ↦ @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj)) ''
    constrainedBipartiteFamily r s l k m)

/-- Definitional unfolding of `maxConstrainedBipartiteZagreb`. -/
theorem maxConstrainedBipartiteZagreb_def (r s l k m : ℕ) :
    maxConstrainedBipartiteZagreb r s l k m =
      sSup ((fun G ↦ @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj)) ''
        constrainedBipartiteFamily r s l k m) := by rfl

/-- `firstZagrebIndex` is independent of the choice of `DecidableRel G.Adj` instance. -/
theorem firstZagrebIndex_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.firstZagrebIndex V _ G d₁ = @SimpleGraph.firstZagrebIndex V _ G d₂ := by
  rw [Subsingleton.elim d₁ d₂]

/-- Every graph in `constrainedBipartiteFamily` has first Zagreb index at most
`maxConstrainedBipartiteZagreb`. -/
theorem firstZagrebIndex_le_maxConstrainedBipartiteZagreb {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ constrainedBipartiteFamily r s l k m) :
    G.firstZagrebIndex ≤ maxConstrainedBipartiteZagreb r s l k m := by
  rw [firstZagrebIndex_congr_decidable G _ (Classical.decRel G.Adj)]
  exact le_csSup ((Set.toFinite _).image _).bddAbove (Set.mem_image_of_mem _ hG)

/-- The extremal subfamily $\Phi(r, s, \ell, k, m) = \{G \in \mathcal{B}(r, s, \ell, k, m) :
Z_1(G) = \phi(r, s, \ell, k, m)\}$. -/
def extremalBipartiteFamily (r s l k m : ℕ) : Set (SimpleGraph (Fin r ⊕ Fin s)) :=
  {G ∈ constrainedBipartiteFamily r s l k m |
    @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj) =
      maxConstrainedBipartiteZagreb r s l k m}

/-- Definitional unfolding of `extremalBipartiteFamily`. -/
theorem extremalBipartiteFamily_def (r s l k m : ℕ) :
    extremalBipartiteFamily r s l k m =
      {G ∈ constrainedBipartiteFamily r s l k m |
        @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj) =
          maxConstrainedBipartiteZagreb r s l k m} := by rfl

@[simp, grind =] theorem mem_extremalBipartiteFamily_iff {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] :
    G ∈ extremalBipartiteFamily r s l k m ↔
      G ∈ constrainedBipartiteFamily r s l k m ∧
        G.firstZagrebIndex = maxConstrainedBipartiteZagreb r s l k m := by
  rw [extremalBipartiteFamily_def, Set.mem_ofPred_eq,
    firstZagrebIndex_congr_decidable G (Classical.decRel G.Adj) _]

/-- Whenever `constrainedBipartiteFamily r s l k m` is nonempty, `extremalBipartiteFamily` is
nonempty. -/
theorem extremalBipartiteFamily_nonempty {r s l k m : ℕ}
    (hne : (constrainedBipartiteFamily r s l k m).Nonempty) :
    (extremalBipartiteFamily r s l k m).Nonempty := by
  obtain ⟨G, hG, hEq⟩ := (Set.mem_image _ _ _).mp <|
    (hne.image (fun H : SimpleGraph (Fin r ⊕ Fin s) ↦
      @SimpleGraph.firstZagrebIndex _ _ H (Classical.decRel H.Adj))).csSup_mem
      ((Set.toFinite _).image _)
  exact ⟨G, hG, hEq⟩

/-- A graph in `constrainedBipartiteFamily` whose first Zagreb index is at least that of an
extremal graph is itself in `extremalBipartiteFamily`. -/
theorem mem_extremalBipartiteFamily_of_ge {r s l k m : ℕ}
    {G H : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G ∈ extremalBipartiteFamily r s l k m) (hH : H ∈ constrainedBipartiteFamily r s l k m)
    (hle : G.firstZagrebIndex ≤ H.firstZagrebIndex) :
    H ∈ extremalBipartiteFamily r s l k m := by
  rw [mem_extremalBipartiteFamily_iff] at hG ⊢
  exact ⟨hH, le_antisymm (firstZagrebIndex_le_maxConstrainedBipartiteZagreb hH) (hG.2 ▸ hle)⟩

/-- No two left vertices are adjacent in a graph bipartite across `Sum.inl` and `Sum.inr`. -/
theorem not_adj_inl_inl {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (a₁ a₂ : α) :
    ¬ G.Adj (.inl a₁) (.inl a₂) := fun hadj ↦ by
  rcases hbip.mem_of_adj hadj with ⟨_, ⟨b, hb⟩⟩ | ⟨⟨b, hb⟩, _⟩ <;> cases hb

/-- No two right vertices are adjacent in a graph bipartite across `Sum.inl` and `Sum.inr`. -/
theorem not_adj_inr_inr {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (b₁ b₂ : β) :
    ¬ G.Adj (.inr b₁) (.inr b₂) := fun hadj ↦ by
  rcases hbip.mem_of_adj hadj with ⟨⟨a, ha⟩, _⟩ | ⟨_, ⟨a, ha⟩⟩ <;> cases ha

/-- A graph on `α ⊕ β` with no internal edges in either summand is bipartite across
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_of_no_same_side {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hl : ∀ a₁ a₂ : α, ¬ G.Adj (.inl a₁) (.inl a₂))
    (hr : ∀ b₁ b₂ : β, ¬ G.Adj (.inr b₁) (.inr b₂)) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
  mem_of_adj u v huv := by
    rcases u with a | b <;> rcases v with a' | b'
    · exact absurd huv (hl a a')
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
    · exact absurd huv (hr b b')

private lemma degree_inl_eq_card_filter {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (a : α) :
    G.degree (.inl a) = #(Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inl a) =
      (Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inr by
    ext v; cases v <;> simp [not_adj_inl_inl hbip a _], Finset.card_map]

private lemma degree_inr_eq_card_filter {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (b : β) :
    G.degree (.inr b) = #(Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inr b) =
      (Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inl by
    ext v; cases v <;> simp [G.adj_comm, not_adj_inr_inr hbip b _], Finset.card_map]

/-- Every left vertex of a bipartite graph on `Fin r ⊕ Fin s` has degree at most `s`. -/
theorem degree_inl_le_right {r s : ℕ} {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (i : Fin r) :
    G.degree (.inl i) ≤ s :=
  degree_inl_eq_card_filter hbip i ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_fin s)

/-- Every right vertex of a bipartite graph on `Fin r ⊕ Fin s` has degree at most `r`. -/
theorem degree_inr_le_left {r s : ℕ} {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (j : Fin s) :
    G.degree (.inr j) ≤ r :=
  degree_inr_eq_card_filter hbip j ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)

/-- The sum of left-part degrees of a bipartite graph on `α ⊕ β` equals `#G.edgeFinset`. -/
theorem sum_left_degrees_eq_edges {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∑ a : α, G.degree (.inl a) = #G.edgeFinset := by
  have h := G.isBipartiteWith_sum_degrees_eq_card_edges
    (s := Finset.univ.map Function.Embedding.inl) (t := Finset.univ.map Function.Embedding.inr)
    (by simpa using hbip)
  rwa [Finset.sum_map] at h

/-- The sum of right-part degrees of a bipartite graph on `α ⊕ β` equals `#G.edgeFinset`. -/
theorem sum_right_degrees_eq_edges {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∑ b : β, G.degree (.inr b) = #G.edgeFinset := by
  have h := G.isBipartiteWith_sum_degrees_eq_card_edges'
    (s := Finset.univ.map Function.Embedding.inl) (t := Finset.univ.map Function.Embedding.inr)
    (by simpa using hbip)
  rwa [Finset.sum_map] at h

/-- Any bipartite graph on `Fin r ⊕ Fin s` has at most `r * s` edges. -/
theorem card_edgeFinset_le_mul {r s : ℕ} {G : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel G.Adj] (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    #G.edgeFinset ≤ r * s := by
  rw [← sum_left_degrees_eq_edges hbip]
  exact (Finset.sum_le_sum fun i _ ↦ degree_inl_le_right hbip i).trans_eq (by simp)

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  rw [show (Finset.univ.filter fun u : Fin n ↦ u.1 < a) = Finset.univ.map (Fin.castLEEmb ha) by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩, Finset.card_map, Finset.card_fin]

private lemma mem_iff_val_lt_card_of_isLower {n : ℕ} {S : Finset (Fin n)}
    (hlow : ∀ x ∈ S, ∀ y : Fin n, y ≤ x → y ∈ S) (x : Fin n) :
    x ∈ S ↔ x.1 < #S := by
  refine ⟨fun hx ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : (Finset.univ.filter fun y : Fin n ↦ y.1 < x.1 + 1) ⊆ S := fun y hy ↦
      hlow x hx y (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hy).2; omega))
    have hc := (card_fin_lt (by omega : x.1 + 1 ≤ n)) ▸ Finset.card_le_card hsub; omega
  · by_contra hx
    have hsub : S ⊆ Finset.univ.filter fun y : Fin n ↦ y.1 < x.1 := fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by by_contra hge; exact hx (hlow z hz x (Fin.le_def.mpr (by omega)))⟩
    have hc := (card_fin_lt x.isLt.le) ▸ Finset.card_le_card hsub; omega

/-- Characterization of `maxDegreeLeft` on `Fin r ⊕ Fin s` in terms of left-part degrees. -/
theorem maxDegreeLeft_bipartite_le_iff {r s d : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] :
    maxDegreeLeft G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤ d ↔
      ∀ i : Fin r, G.degree (.inl i) ≤ d := by simp [maxDegreeLeft_le_iff]

/-- Characterization of `maxDegreeRight` on `Fin r ⊕ Fin s` in terms of right-part degrees. -/
theorem maxDegreeRight_bipartite_le_iff {r s d : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] :
    maxDegreeRight G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤ d ↔
      ∀ j : Fin s, G.degree (.inr j) ≤ d := by simp [maxDegreeRight_le_iff]

/-- Every left-part vertex degree is bounded by `maxDegreeLeft`. -/
theorem degree_inl_le_maxDegreeLeft_bipartite {r s : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] (i : Fin r) :
    G.degree (.inl i) ≤ maxDegreeLeft G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) :=
  degree_le_maxDegreeLeft (mem_bipartiteLeftFinset_iff.mpr ⟨i, rfl⟩)

/-- Every right-part vertex degree is bounded by `maxDegreeRight`. -/
theorem degree_inr_le_maxDegreeRight_bipartite {r s : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] (j : Fin s) :
    G.degree (.inr j) ≤ maxDegreeRight G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) :=
  degree_le_maxDegreeRight (mem_bipartiteRightFinset_iff.mpr ⟨j, rfl⟩)

/-- Every graph `G ∈ constrainedBipartiteFamily r s l k m` is isomorphic via part-preserving
vertex relabeling to a graph `H` with antitone left and right degree sequences and `k ≤ d_H(u_i)`
on the prefix `i < l`. -/
theorem exists_sorted_bipartite {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ constrainedBipartiteFamily r s l k m) :
    ∃ (H : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel H.Adj),
      H ∈ constrainedBipartiteFamily r s l k m ∧ H.firstZagrebIndex = G.firstZagrebIndex ∧
      maxDegreeLeft H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) =
        maxDegreeLeft G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ∧
      maxDegreeRight H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) =
        maxDegreeRight G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ∧
      Antitone (fun i : Fin r ↦ H.degree (.inl i)) ∧
      Antitone (fun j : Fin s ↦ H.degree (.inr j)) ∧
      (∀ i : Fin r, i.1 < l → k ≤ H.degree (.inl i)) := by
  let σ := Tuple.sortDesc fun i : Fin r ↦ G.degree (.inl i)
  let τ := Tuple.sortDesc fun j : Fin s ↦ G.degree (.inr j)
  let e := Equiv.sumCongr σ τ; let H : SimpleGraph (Fin r ⊕ Fin s) := G.comap e
  rcases mem_constrainedBipartiteFamily_iff_degree.mp hG with ⟨hbip, hm, I, hIcard, hIdeg⟩
  have hdegL : ∀ i : Fin r, H.degree (.inl i) = G.degree (.inl (σ i)) :=
    fun i ↦ degree_comap_equiv G e (.inl i)
  have hdegR : ∀ j : Fin s, H.degree (.inr j) = G.degree (.inr (τ j)) :=
    fun j ↦ degree_comap_equiv G e (.inr j)
  have hantiL : Antitone (fun i : Fin r ↦ H.degree (.inl i)) := fun a b hab ↦ by
    dsimp only; rw [hdegL a, hdegL b]
    exact Tuple.antitone_sortDesc (fun i : Fin r ↦ G.degree (.inl i)) hab
  have hantiR : Antitone (fun j : Fin s ↦ H.degree (.inr j)) := fun a b hab ↦ by
    dsimp only; rw [hdegR a, hdegR b]
    exact Tuple.antitone_sortDesc (fun j : Fin s ↦ G.degree (.inr j)) hab
  have hprefix : ∀ i : Fin r, i.1 < l → k ≤ H.degree (.inl i) := fun i hi ↦ by
    rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hantiL]
    have hsub : I.map σ.symm.toEmbedding ⊆
        Finset.univ.filter fun x : Fin r ↦ k ≤ H.degree (.inl x) := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change k ≤ H.degree (.inl (σ.symm y)); rw [hdegL, σ.apply_symm_apply]; exact hIdeg y hy
    have hle := Finset.card_le_card hsub; rw [Finset.card_map, hIcard] at hle
    exact hi.trans_le hle
  have hbipH : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side (fun a₁ a₂ ↦ not_adj_inl_inl hbip (σ a₁) (σ a₂))
      (fun b₁ b₂ ↦ not_adj_inr_inr hbip (τ b₁) (τ b₂))
  have hlr : l ≤ r := hIcard ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin r)
  have hmemH : H ∈ constrainedBipartiteFamily r s l k m :=
    mem_constrainedBipartiteFamily_iff_degree.mpr
      ⟨hbipH, (card_edgeFinset_comap_equiv G e).trans hm,
        Finset.univ.filter fun i : Fin r ↦ i.1 < l, card_fin_lt hlr,
        fun i hi ↦ hprefix i (Finset.mem_filter.mp hi).2⟩
  have hmaxL := le_antisymm
    (maxDegreeLeft_bipartite_le_iff.mpr fun i ↦
      hdegL i ▸ degree_inl_le_maxDegreeLeft_bipartite (σ i))
    (maxDegreeLeft_bipartite_le_iff.mpr fun i ↦ by
      rw [← σ.apply_symm_apply i, ← hdegL]
      exact degree_inl_le_maxDegreeLeft_bipartite (G := H) (σ.symm i))
  have hmaxR := le_antisymm
    (maxDegreeRight_bipartite_le_iff.mpr fun j ↦
      hdegR j ▸ degree_inr_le_maxDegreeRight_bipartite (τ j))
    (maxDegreeRight_bipartite_le_iff.mpr fun j ↦ by
      rw [← τ.apply_symm_apply j, ← hdegR]
      exact degree_inr_le_maxDegreeRight_bipartite (G := H) (τ.symm j))
  exact ⟨H, inferInstance, hmemH, firstZagrebIndex_comap_equiv G e, hmaxL, hmaxR,
    hantiL, hantiR, hprefix⟩

/-! ### 2. Ferrers Shifting and Partwise Maximum Degree Comparison -/

/-- In a right-degree-ordered graph in `extremalBipartiteFamily`, every left vertex is adjacent
to a prefix of right vertices: if `j' ≤ j` and `G.Adj (.inl i) (.inr j)`, then
`G.Adj (.inl i) (.inr j')`. -/
theorem extremalBipartiteFamily_adj_of_le_right {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ extremalBipartiteFamily r s l k m)
    (hantiR : Antitone (fun j : Fin s ↦ G.degree (.inr j)))
    {i : Fin r} {j j' : Fin s} (hjj' : j' ≤ j) (hadj : G.Adj (.inl i) (.inr j)) :
    G.Adj (.inl i) (.inr j') := by
  by_contra hnot
  rcases mem_extremalBipartiteFamily_iff.mp hG with ⟨hmem, hmax⟩
  rcases mem_constrainedBipartiteFamily_iff_degree.mp hmem with ⟨hbip, hm, I, hIcard, hIdeg⟩
  let H := edgeSwapGraph G (.inl i) (.inr j) (.inl i) (.inr j')
  have hij'_ne : (Sum.inl i : Fin r ⊕ Fin s) ≠ .inr j' := by simp
  have hinter : ({(Sum.inl i : Fin r ⊕ Fin s), .inr j} : Set (Fin r ⊕ Fin s)) ∩
      {.inl i, .inr j'} ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨.inl i, by simp⟩
  have hdiff := firstZagrebIndex_edgeSwapGraph_of_not_disjoint G hadj hij'_ne hnot hinter
  have hdeg_le : (G.degree (.inr j) : ℝ) ≤ G.degree (.inr j') := mod_cast hantiR hjj'
  have hbipH : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine isBipartiteWith_of_no_same_side (fun a₁ a₂ ha ↦ ?_) (fun b₁ b₂ hb ↦ ?_)
    · rcases edgeSwapGraph_adj.mp ha with ⟨ha, _⟩ | ⟨heq, _⟩
      exacts [not_adj_inl_inl hbip a₁ a₂ ha,
        by rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h]
    · rcases edgeSwapGraph_adj.mp hb with ⟨hb, _⟩ | ⟨heq, _⟩
      exacts [not_adj_inr_inr hbip b₁ b₂ hb,
        by rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h]
  have hHmem : H ∈ constrainedBipartiteFamily r s l k m :=
    mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbipH,
      (card_edgeFinset_edgeSwapGraph G hadj hij'_ne hnot).trans hm, I, hIcard, fun x hx ↦
        (degree_edgeSwapGraph_pivot_of_ne G hadj hij'_ne hnot (w := .inl x) (by simp) (by simp)) ▸
          hIdeg x hx⟩
  linarith [firstZagrebIndex_le_maxConstrainedBipartiteZagreb hHmem]

/-- Right-neighborhood inclusion chain $N_G(w_1) \supseteq \cdots \supseteq N_G(w_s)$ for a
right-degree-ordered graph in `extremalBipartiteFamily`. -/
theorem extremalBipartiteFamily_neighborFinset_inr_antitone {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ extremalBipartiteFamily r s l k m)
    (hantiR : Antitone (fun j : Fin s ↦ G.degree (.inr j))) :
    Antitone (fun j : Fin s ↦ G.neighborFinset (.inr j)) := by
  intro j' j hjj' v hv; rw [SimpleGraph.mem_neighborFinset] at hv ⊢
  have hbip := (mem_constrainedBipartiteFamily_iff.mp (mem_extremalBipartiteFamily_iff.mp hG).1).1
  cases v with
  | inl i => exact (extremalBipartiteFamily_adj_of_le_right hG hantiR hjj' hv.symm).symm
  | inr b => exact absurd hv (not_adj_inr_inr hbip j b)

/-- Ferrers-matrix characterization of adjacency in a doubly degree-ordered extremal bipartite
graph: `(inl i)` is adjacent to `(inr j)` iff `j < d_G(inl i)` iff `i < d_G(inr j)`. -/
theorem ferrers_adj_iff {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ extremalBipartiteFamily r s l k m)
    (hantiL : Antitone (fun i : Fin r ↦ G.degree (.inl i)))
    (hantiR : Antitone (fun j : Fin s ↦ G.degree (.inr j))) (i : Fin r) (j : Fin s) :
    (G.Adj (.inl i) (.inr j) ↔ j.1 < G.degree (.inl i)) ∧
      (G.Adj (.inl i) (.inr j) ↔ i.1 < G.degree (.inr j)) := by
  have hbip := (mem_constrainedBipartiteFamily_iff.mp (mem_extremalBipartiteFamily_iff.mp hG).1).1
  have hL_all : ∀ (a : Fin r) (b : Fin s), G.Adj (.inl a) (.inr b) ↔ b.1 < G.degree (.inl a) :=
    fun a b ↦ by
      have hlow : ∀ x ∈ Finset.univ.filter (fun c : Fin s ↦ G.Adj (.inl a) (.inr c)),
          ∀ y : Fin s, y ≤ x → y ∈ Finset.univ.filter (fun c : Fin s ↦ G.Adj (.inl a) (.inr c)) :=
        fun x hx y hyx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          extremalBipartiteFamily_adj_of_le_right hG hantiR hyx (Finset.mem_filter.mp hx).2⟩
      simpa [← degree_inl_eq_card_filter hbip a] using mem_iff_val_lt_card_of_isLower hlow b
  refine ⟨hL_all i j, ?_⟩
  have hlowR : ∀ x ∈ Finset.univ.filter (fun a : Fin r ↦ G.Adj (.inl a) (.inr j)),
      ∀ y : Fin r, y ≤ x → y ∈ Finset.univ.filter (fun a : Fin r ↦ G.Adj (.inl a) (.inr j)) :=
    fun x hx y hyx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hL_all y j).mpr (((hL_all x j).mp (Finset.mem_filter.mp hx).2).trans_le (hantiL hyx))⟩
  simpa [← degree_inr_eq_card_filter hbip j] using mem_iff_val_lt_card_of_isLower hlowR i

/-- When `0 < r` and left degrees are antitone, `maxDegreeLeft` equals the degree of `inl 0`. -/
theorem maxDegreeLeft_eq_zero_idx {r s : ℕ} (hr : 0 < r)
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hantiL : Antitone (fun i : Fin r ↦ G.degree (.inl i))) :
    maxDegreeLeft G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) =
      G.degree (.inl ⟨0, hr⟩) :=
  le_antisymm (maxDegreeLeft_bipartite_le_iff.mpr fun _ ↦ hantiL (Fin.le_def.mpr (Nat.zero_le _)))
    (degree_inl_le_maxDegreeLeft_bipartite ⟨0, hr⟩)

/-- When `0 < s` and right degrees are antitone, `maxDegreeRight` equals the degree of `inr 0`. -/
theorem maxDegreeRight_eq_zero_idx {r s : ℕ} (hs : 0 < s)
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hantiR : Antitone (fun j : Fin s ↦ G.degree (.inr j))) :
    maxDegreeRight G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) =
      G.degree (.inr ⟨0, hs⟩) :=
  le_antisymm
    (maxDegreeRight_bipartite_le_iff.mpr fun _ ↦ hantiR (Fin.le_def.mpr (Nat.zero_le _)))
    (degree_inr_le_maxDegreeRight_bipartite ⟨0, hs⟩)

private lemma sum_fin_prefix_of_eq_zero {r s : ℕ} (hsr : s ≤ r) {f : Fin r → ℝ}
    (hf : ∀ i : Fin r, s ≤ i.1 → f i = 0) :
    ∑ i : Fin r, f i = ∑ b : Fin s, f ⟨b.1, b.isLt.trans_le hsr⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hsr))),
    Finset.sum_map]
  · rfl
  · exact fun i _ hnot ↦ hf i (by
      by_contra hlt
      exact hnot (Finset.mem_map.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩))

/-- Existence of an extremal graph $G^* \in \Phi(r, s, \ell, k, m)$ whose right-part maximum
degree is at least its left-part maximum degree. -/
theorem exists_mem_extremalBipartiteFamily_maxDegreeLeft_le_maxDegreeRight
    {r s l k m : ℕ} (hsr : s ≤ r) (hkl : k ≤ l)
    (hne : (constrainedBipartiteFamily r s l k m).Nonempty) :
    ∃ (G : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel G.Adj),
      G ∈ extremalBipartiteFamily r s l k m ∧
      maxDegreeLeft G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤
        maxDegreeRight G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) := by
  obtain ⟨G₀, hG₀⟩ := extremalBipartiteFamily_nonempty hne
  let _ : DecidableRel G₀.Adj := Classical.decRel G₀.Adj
  obtain ⟨G, _, hG_mem, hG_zag, _, _, hantiL, hantiR, hprefix⟩ :=
    exists_sorted_bipartite (mem_extremalBipartiteFamily_iff.mp hG₀).1
  have hG_ext := mem_extremalBipartiteFamily_of_ge hG₀ hG_mem hG_zag.symm.le
  by_cases hle : maxDegreeLeft G (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤
      maxDegreeRight G (bipartiteLeftFinset r s) (bipartiteRightFinset r s)
  · exact ⟨G, inferInstance, hG_ext, hle⟩
  · push Not at hle
    rcases mem_constrainedBipartiteFamily_iff_degree.mp hG_mem with ⟨hbip, hm, I, hIc, _⟩
    have hlr : l ≤ r := hIc ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin r)
    have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
      subst hr0
      have := maxDegreeLeft_bipartite_le_iff (G := G) (d := 0) |>.mpr fun i ↦ i.elim0; omega
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by
      subst hs0; have := maxDegreeLeft_bipartite_le_iff (G := G) (d := 0) |>.mpr
        (degree_inl_le_right hbip); omega
    rw [maxDegreeLeft_eq_zero_idx hr hantiL, maxDegreeRight_eq_zero_idx hs hantiR] at hle
    have hfer := ferrers_adj_iff hG_ext hantiL hantiR
    have hiso_ge_s : ∀ (i : Fin r) (j : Fin s), s ≤ i.1 → ¬ G.Adj (.inl i) (.inr j) :=
      fun i j his hadj ↦ by
        have h1 := (hfer i j).2.mp hadj
        have h2 : G.degree (.inr j) ≤ G.degree (.inr ⟨0, hs⟩) :=
          hantiR (Fin.le_def.mpr (Nat.zero_le _))
        have h3 := degree_inl_le_right hbip ⟨0, hr⟩; omega
    have hdeg_ge_s : ∀ i : Fin r, s ≤ i.1 → G.degree (.inl i) = 0 := fun i his ↦ by
      rw [degree_inl_eq_card_filter hbip, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun j hj ↦ hiso_ge_s i j his (Finset.mem_filter.mp hj).2
    by_cases hcaseA : k = 0 ∨ ∃ hk_lt : k - 1 < r, l ≤ G.degree (.inl ⟨k - 1, hk_lt⟩)
    · let φ_fn (v : Fin r ⊕ Fin s) : Fin r ⊕ Fin s := match v with
        | .inl i => if hi : i.1 < s then .inr ⟨i.1, hi⟩ else .inl i
        | .inr j => .inl ⟨j.1, j.isLt.trans_le hsr⟩
      have hφ_inv : ∀ v, φ_fn (φ_fn v) = v := fun v ↦ by
        cases v with
        | inl i => by_cases hi : i.1 < s <;> simp [φ_fn, hi]
        | inr j => simp [φ_fn, j.isLt]
      let φ : Fin r ⊕ Fin s ≃ Fin r ⊕ Fin s := ⟨φ_fn, φ_fn, hφ_inv, hφ_inv⟩
      let G' : SimpleGraph (Fin r ⊕ Fin s) := G.comap φ
      have hbip' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
        refine isBipartiteWith_of_no_same_side (fun a₁ a₂ ha ↦ ?_)
          (fun b₁ b₂ hb ↦ not_adj_inl_inl hbip _ _ hb)
        change G.Adj (φ_fn (.inl a₁)) (φ_fn (.inl a₂)) at ha
        by_cases h1 : a₁.1 < s <;> by_cases h2 : a₂.1 < s <;>
          simp only [φ_fn, h1, h2, ↓reduceDIte] at ha
        exacts [not_adj_inr_inr hbip _ _ ha, hiso_ge_s a₂ ⟨a₁.1, h1⟩ (by omega) ha.symm,
          hiso_ge_s a₁ ⟨a₂.1, h2⟩ (by omega) ha, not_adj_inl_inl hbip a₁ a₂ ha]
      have hmem' : G' ∈ constrainedBipartiteFamily r s l k m := by
        refine mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip',
          (card_edgeFinset_comap_equiv G φ).trans hm,
          Finset.univ.filter fun i : Fin r ↦ i.1 < l, card_fin_lt hlr, fun i hi ↦ ?_⟩
        have hil : i.1 < l := (Finset.mem_filter.mp hi).2
        rcases hcaseA with rfl | ⟨hk_lt, hldeg⟩
        · exact Nat.zero_le _
        · have his : i.1 < s :=
            hil.trans_le (hldeg.trans (degree_inl_le_right hbip ⟨k - 1, hk_lt⟩))
          have hd := degree_comap_equiv G φ (.inl i)
          change G'.degree (.inl i) =
            G.degree (if hi : i.1 < s then .inr ⟨i.1, hi⟩ else .inl i) at hd
          rw [dite_eq_left his] at hd; rw [hd, degree_inr_eq_card_filter hbip]
          have hsub : (Finset.univ.filter fun a : Fin r ↦ a.1 < k) ⊆
              Finset.univ.filter fun a : Fin r ↦ G.Adj (.inl a) (.inr ⟨i.1, his⟩) := fun a ha ↦ by
            have hak : a.1 < k := (Finset.mem_filter.mp ha).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hfer a ⟨i.1, his⟩).1]
            have : G.degree (.inl ⟨k - 1, hk_lt⟩) ≤ G.degree (.inl a) :=
              hantiL (Fin.le_def.mpr (by dsimp; omega))
            omega
          exact (card_fin_lt (hkl.trans hlr)) ▸ Finset.card_le_card hsub
      refine ⟨G', inferInstance, mem_extremalBipartiteFamily_of_ge hG_ext hmem'
        (firstZagrebIndex_comap_equiv G φ).symm.le, ?_⟩
      have h0 : G'.degree (.inr ⟨0, hs⟩) = G.degree (.inl ⟨0, hr⟩) := by
        simpa [G', φ, φ_fn] using degree_comap_equiv G φ (.inr ⟨0, hs⟩)
      have hmaxR' := h0 ▸ degree_inr_le_maxDegreeRight_bipartite (G := G') ⟨0, hs⟩
      rw [maxDegreeLeft_bipartite_le_iff]; intro i
      have hd := degree_comap_equiv G φ (.inl i)
      change G'.degree (.inl i) = G.degree (if hi : i.1 < s then .inr ⟨i.1, hi⟩ else .inl i) at hd
      have hdeg_i : G'.degree (.inl i) ≤ G.degree (.inr ⟨0, hs⟩) := by
        by_cases his : i.1 < s
        · rw [dite_eq_left his] at hd; exact hd ▸ hantiR (Fin.le_def.mpr (Nat.zero_le _))
        · rw [dite_eq_right his] at hd; rw [hd, hdeg_ge_s i (by omega)]; exact Nat.zero_le _
      exact hdeg_i.trans (hle.le.trans hmaxR')
    · push Not at hcaseA; rcases hcaseA with ⟨hk0, hdeg_lt_l⟩
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkr : k ≤ r := hkl.trans hlr
      have hks : k ≤ s :=
        (hprefix ⟨0, hr⟩ (hkpos.trans_le hkl)).trans (degree_inl_le_right hbip ⟨0, hr⟩)
      have hd_wk_ge_l : ∀ j : Fin s, j.1 < k → l ≤ G.degree (.inr j) := fun j hjk ↦ by
        rw [degree_inr_eq_card_filter hbip]
        exact (card_fin_lt hlr) ▸ Finset.card_le_card (s := Finset.univ.filter fun i : Fin r ↦
          i.1 < l) fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hfer i j).1.mpr (hjk.trans_le (hprefix i (Finset.mem_filter.mp hi).2))⟩
      let S_idx : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦
        G.degree (.inl ⟨x.1, x.isLt.trans_le hkr⟩) ≤ G.degree (.inr ⟨x.1, x.isLt.trans_le hks⟩)
      have hS_ne : S_idx.Nonempty := ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hdeg_lt_l (by omega)).le.trans (hd_wk_ge_l ⟨k - 1, by omega⟩ (by dsimp; omega))⟩⟩
      let t₀ : Fin k := S_idx.min' hS_ne; let t : ℕ := t₀.1
      have ht_le : G.degree (.inl ⟨t, t₀.isLt.trans_le hkr⟩) ≤
          G.degree (.inr ⟨t, t₀.isLt.trans_le hks⟩) :=
        (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
      have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht_eq ↦ by
        rw [show (⟨t, t₀.isLt.trans_le hkr⟩ : Fin r) = ⟨0, hr⟩ from Fin.ext ht_eq,
          show (⟨t, t₀.isLt.trans_le hks⟩ : Fin s) = ⟨0, hs⟩ from Fin.ext ht_eq] at ht_le; omega
      have ht_min : ∀ a : ℕ, (ha : a < t) →
          G.degree (.inr ⟨a, ha.trans (t₀.isLt.trans_le hks)⟩) <
            G.degree (.inl ⟨a, ha.trans (t₀.isLt.trans_le hkr)⟩) := fun a ha ↦ by
        by_contra hge
        have hmin := Fin.le_def.mp (Finset.min'_le S_idx ⟨a, ha.trans t₀.isLt⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩))
        dsimp at hmin; omega
      let T : ℕ := G.degree (.inr ⟨t, t₀.isLt.trans_le hks⟩)
      have hl_le_T : l ≤ T := hd_wk_ge_l ⟨t, t₀.isLt.trans_le hks⟩ t₀.isLt
      have hT_lt_dL_pred : T < G.degree (.inl ⟨t - 1, by omega⟩) := (hantiR (Fin.le_def.mpr
        (by dsimp; omega) : (⟨t - 1, by omega⟩ : Fin s) ≤ ⟨t, t₀.isLt.trans_le hks⟩)).trans_lt
        (ht_min (t - 1) (by omega))
      have hT_lt_s : T < s := hT_lt_dL_pred.trans_le (degree_inl_le_right hbip ⟨t - 1, by omega⟩)
      have hmid_swap : ∀ (a b : Fin s), (t ≤ a.1 ∧ a.1 < T) → ¬ (t ≤ b.1 ∧ b.1 < T) →
          (G.Adj (.inl ⟨a.1, a.isLt.trans_le hsr⟩) (.inr b) ↔
            G.Adj (.inl ⟨b.1, b.isLt.trans_le hsr⟩) (.inr a)) := fun a b haT hbT ↦ by
        rcases lt_or_ge b.1 t with hbt | hbge
        · refine iff_of_true ((hfer _ _).2.mpr ?_) ((hfer _ _).1.mpr ?_)
          · have : T ≤ G.degree (.inr b) := hantiR (Fin.le_def.mpr hbt.le); dsimp; omega
          · have : G.degree (.inl ⟨t - 1, by omega⟩) ≤
                G.degree (.inl ⟨b.1, b.isLt.trans_le hsr⟩) :=
              hantiL (Fin.le_def.mpr (by dsimp; omega))
            omega
        · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
          · have h1 := (hfer _ _).1.mp h
            have : G.degree (.inl ⟨a.1, a.isLt.trans_le hsr⟩) ≤
                G.degree (.inl ⟨t, t₀.isLt.trans_le hkr⟩) := hantiL (Fin.le_def.mpr haT.1)
            omega
          · have h1 := (hfer _ _).2.mp h
            have : G.degree (.inr a) ≤ T := hantiR (Fin.le_def.mpr haT.1); dsimp at h1; omega
      let G' : SimpleGraph (Fin r ⊕ Fin s) := SimpleGraph.fromRel fun u v ↦ match u, v with
        | .inl i, .inr j =>
            if t ≤ i.1 ∧ i.1 < T ∧ t ≤ j.1 ∧ j.1 < T then G.Adj (.inl i) (.inr j)
            else ∃ hi : i.1 < s, G.Adj (.inl ⟨j.1, j.isLt.trans_le hsr⟩) (.inr ⟨i.1, hi⟩)
        | _, _ => False
      let _ := Classical.decRel G'.Adj
      have hG'_adj : ∀ (i : Fin r) (j : Fin s), G'.Adj (.inl i) (.inr j) ↔
          (if t ≤ i.1 ∧ i.1 < T ∧ t ≤ j.1 ∧ j.1 < T then G.Adj (.inl i) (.inr j)
           else ∃ hi : i.1 < s, G.Adj (.inl ⟨j.1, j.isLt.trans_le hsr⟩) (.inr ⟨i.1, hi⟩)) :=
        fun i j ↦ by simp [G']
      have hbip' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
        isBipartiteWith_of_no_same_side (by simp [G']) (by simp [G'])
      have hdegR_fin_s (z : Fin s) : G.degree (.inr z) = #(Finset.univ.filter fun b : Fin s ↦
          G.Adj (.inl ⟨b.1, b.isLt.trans_le hsr⟩) (.inr z)) := by
        rw [degree_inr_eq_card_filter hbip, show (Finset.univ.filter fun i : Fin r ↦
              G.Adj (.inl i) (.inr z)) = (Finset.univ.filter fun b : Fin s ↦
                G.Adj (.inl ⟨b.1, b.isLt.trans_le hsr⟩) (.inr z)).map (Fin.castLEEmb hsr) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hadj ↦ ⟨⟨i.1, by by_contra hge; exact hiso_ge_s i z (by omega) hadj⟩,
            hadj, rfl⟩, fun ⟨b, hb, hbeq⟩ ↦ by
              rwa [show (⟨b.1, b.isLt.trans_le hsr⟩ : Fin r) = i from Fin.ext hbeq] at hb⟩,
          Finset.card_map]
      have hdegL' : ∀ i : Fin r, G'.degree (.inl i) =
          if hi : i.1 < s then
            if t ≤ i.1 ∧ i.1 < T then G.degree (.inl i) else G.degree (.inr ⟨i.1, hi⟩)
          else 0 := fun i ↦ by
        rw [degree_inl_eq_card_filter hbip']
        by_cases his : i.1 < s
        · rw [dite_eq_left his]
          by_cases hiT : t ≤ i.1 ∧ i.1 < T
          · rw [ite_eq_left hiT, degree_inl_eq_card_filter hbip]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG'_adj]
            by_cases hjT : t ≤ j.1 ∧ j.1 < T
            · rw [ite_eq_left ⟨hiT.1, hiT.2, hjT.1, hjT.2⟩]
            · rw [ite_eq_right (fun h ↦ hjT ⟨h.2.2.1, h.2.2.2⟩)]
              exact ⟨fun ⟨_, h⟩ ↦ (hmid_swap ⟨i.1, his⟩ j hiT hjT).mpr h,
                fun h ↦ ⟨his, (hmid_swap ⟨i.1, his⟩ j hiT hjT).mp h⟩⟩
          · rw [ite_eq_right hiT, hdegR_fin_s ⟨i.1, his⟩]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG'_adj,
              ite_eq_right (fun h : t ≤ i.1 ∧ i.1 < T ∧ t ≤ j.1 ∧ j.1 < T ↦ hiT ⟨h.1, h.2.1⟩)]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨his, h⟩⟩
        · rw [dite_eq_right his, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj; have hj' := (hG'_adj i j).mp (Finset.mem_filter.mp hj).2
          rw [ite_eq_right (fun h ↦ his (h.2.1.trans hT_lt_s))] at hj'; exact his hj'.1
      have hdegR' : ∀ j : Fin s, G'.degree (.inr j) =
          if t ≤ j.1 ∧ j.1 < T then G.degree (.inr j)
          else G.degree (.inl ⟨j.1, j.isLt.trans_le hsr⟩) := fun j ↦ by
        rw [degree_inr_eq_card_filter hbip']
        by_cases hjT : t ≤ j.1 ∧ j.1 < T
        · rw [ite_eq_left hjT, degree_inr_eq_card_filter hbip]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG'_adj]
          by_cases hiT : t ≤ i.1 ∧ i.1 < T
          · rw [ite_eq_left ⟨hiT.1, hiT.2, hjT.1, hjT.2⟩]
          · rw [ite_eq_right (fun h ↦ hiT ⟨h.1, h.2.1⟩)]
            by_cases his : i.1 < s
            · exact ⟨fun ⟨_, h⟩ ↦ (hmid_swap j ⟨i.1, his⟩ hjT hiT).mp h,
                fun h ↦ ⟨his, (hmid_swap j ⟨i.1, his⟩ hjT hiT).mpr h⟩⟩
            · exact iff_of_false (fun ⟨h, _⟩ ↦ his h) (hiso_ge_s i j (by omega))
        · rw [ite_eq_right hjT, degree_inl_eq_card_filter hbip ⟨j.1, j.isLt.trans_le hsr⟩,
            show (Finset.univ.filter fun i : Fin r ↦ G'.Adj (.inl i) (.inr j)) =
              (Finset.univ.filter fun b : Fin s ↦
                G.Adj (.inl ⟨j.1, j.isLt.trans_le hsr⟩) (.inr b)).map (Fin.castLEEmb hsr) by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG'_adj,
                Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE,
                ite_eq_right (fun h : t ≤ i.1 ∧ i.1 < T ∧ t ≤ j.1 ∧ j.1 < T ↦
                  hjT ⟨h.2.2.1, h.2.2.2⟩)]
              exact ⟨fun ⟨his, hadj⟩ ↦ ⟨⟨i.1, his⟩, hadj, rfl⟩,
                fun ⟨b, hb, hbeq⟩ ↦ ⟨hbeq ▸ b.isLt,
                  by rwa [show (⟨i.1, hbeq ▸ b.isLt⟩ : Fin s) = b from Fin.ext hbeq.symm]⟩⟩,
            Finset.card_map]
      have hsum_eq : ∀ f : ℕ → ℝ, f 0 = 0 →
          (∑ i : Fin r, f (G'.degree (.inl i))) + (∑ j : Fin s, f (G'.degree (.inr j))) =
            (∑ i : Fin r, f (G.degree (.inl i))) + ∑ j : Fin s, f (G.degree (.inr j)) :=
        fun f hf0 ↦ by
          rw [sum_fin_prefix_of_eq_zero hsr
              fun i his ↦ by rw [hdegL' i, dite_eq_right (by omega), hf0],
            sum_fin_prefix_of_eq_zero hsr fun i his ↦ by rw [hdeg_ge_s i his, hf0],
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hbL := hdegL' ⟨b.1, b.isLt.trans_le hsr⟩
          rw [dite_eq_left b.isLt] at hbL; rw [hbL, hdegR' b]
          by_cases hbT : t ≤ b.1 ∧ b.1 < T <;> simp [hbT]; ring
      have hm' : #G'.edgeFinset = m := by
        have hR := hsum_eq (fun d ↦ (d : ℝ)) (by simp)
        simp only [← Nat.cast_sum, sum_left_degrees_eq_edges hbip',
          sum_right_degrees_eq_edges hbip', sum_left_degrees_eq_edges hbip,
          sum_right_degrees_eq_edges hbip, hm] at hR
        have hN : #G'.edgeFinset + #G'.edgeFinset = m + m := by exact_mod_cast hR
        omega
      have hzag' : G'.firstZagrebIndex = G.firstZagrebIndex := by
        rw [G'.firstZagrebIndex_eq_sum_degree_sq, G.firstZagrebIndex_eq_sum_degree_sq,
          Fintype.sum_sum_type, Fintype.sum_sum_type]
        exact hsum_eq (fun d ↦ (d : ℝ) ^ 2) (by simp)
      have hmem' : G' ∈ constrainedBipartiteFamily r s l k m := by
        refine mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip', hm',
          Finset.univ.filter fun i : Fin r ↦ i.1 < l, card_fin_lt hlr, fun i hi ↦ ?_⟩
        have hil : i.1 < l := (Finset.mem_filter.mp hi).2
        have his : i.1 < s := hil.trans_le (hl_le_T.trans hT_lt_s.le)
        rw [hdegL' i, dite_eq_left his]
        by_cases hit : t ≤ i.1
        · rw [ite_eq_left ⟨hit, hil.trans_le hl_le_T⟩]; exact hprefix i hil
        · rw [ite_eq_right (by omega : ¬ (t ≤ i.1 ∧ i.1 < T))]
          have : T ≤ G.degree (.inr ⟨i.1, his⟩) := hantiR (Fin.le_def.mpr (by dsimp; omega))
          omega
      refine ⟨G', inferInstance, mem_extremalBipartiteFamily_of_ge hG_ext hmem' hzag'.symm.le, ?_⟩
      have h0 : G'.degree (.inr ⟨0, hs⟩) = G.degree (.inl ⟨0, hr⟩) := by
        rw [hdegR' ⟨0, hs⟩, ite_eq_right (by dsimp; omega)]
      have hmaxR' := h0 ▸ degree_inr_le_maxDegreeRight_bipartite (G := G') ⟨0, hs⟩
      rw [maxDegreeLeft_bipartite_le_iff]; intro i
      refine le_trans ?_ (hle.le.trans hmaxR')
      rw [hdegL' i]; split_ifs with his hiT
      · have : G.degree (.inl i) ≤ G.degree (.inl ⟨t, t₀.isLt.trans_le hkr⟩) :=
          hantiL (Fin.le_def.mpr hiT.1)
        have : G.degree (.inr ⟨t, t₀.isLt.trans_le hks⟩) ≤ G.degree (.inr ⟨0, hs⟩) :=
          hantiR (Fin.le_def.mpr (Nat.zero_le _))
        omega
      · exact hantiR (Fin.le_def.mpr (Nat.zero_le _))
      · exact Nat.zero_le _

/-! ### 3. Star-Grafting Decomposition and Right-Degree-Increasing Rearrangement -/

/-- Equal graphs on the same vertex type have equal degrees regardless of `DecidableRel`
instances. -/
theorem degree_congr_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [d₁ : DecidableRel G.Adj] [d₂ : DecidableRel H.Adj] (h : G = H) (v : V) :
    G.degree v = H.degree v := by subst h; rw [Subsingleton.elim d₁ d₂]

/-- Equal graphs on the same vertex type have equal `#edgeFinset` regardless of `DecidableRel`
instances. -/
theorem card_edgeFinset_congr_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [d₁ : DecidableRel G.Adj] [d₂ : DecidableRel H.Adj] (h : G = H) :
    #G.edgeFinset = #H.edgeFinset := by subst h; rw [Subsingleton.elim d₁ d₂]

/-- Equal graphs on the same vertex type have equal `firstZagrebIndex` regardless of
`DecidableRel` instances. -/
theorem firstZagrebIndex_congr_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    G.firstZagrebIndex = H.firstZagrebIndex := by
  subst h; exact firstZagrebIndex_congr_decidable G _ _

private lemma card_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) = b - a := by
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.1 < a)
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) := by
    rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have hunion : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) ∪
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) =
        Finset.univ.filter fun u : Fin n ↦ u.1 < b := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_fin_lt (hab.trans hb), card_fin_lt hb] at hc; omega

private lemma sum_fin_two_steps {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {M : Type*} [AddCommMonoid M] (v₁ v₂ : M) :
    ∑ x : Fin n, (if x.1 < a then v₁ else if x.1 < b then v₂ else 0) =
      a • v₁ + (b - a) • v₂ := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ x.1 < a
  let S₂ : Finset (Fin n) := Finset.univ.filter fun x ↦ a ≤ x.1 ∧ x.1 < b
  let S₃ : Finset (Fin n) := Finset.univ.filter fun x ↦ b ≤ x.1
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have h123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun x hx h3 ↦ by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx h3; omega
  have huniv : (S₁ ∪ S₂) ∪ S₃ = Finset.univ := by
    ext x; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hS₁ : ∑ x ∈ S₁, (if x.1 < a then v₁ else if x.1 < b then v₂ else 0) = ∑ _ ∈ S₁, v₁ :=
    Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_filter.mp hx).2 h
  have hS₂ : ∑ x ∈ S₂, (if x.1 < a then v₁ else if x.1 < b then v₂ else 0) = ∑ _ ∈ S₂, v₂ :=
    Finset.sum_congr rfl fun x hx ↦ by
      have := (Finset.mem_filter.mp hx).2
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have hS₃ : ∑ x ∈ S₃, (if x.1 < a then v₁ else if x.1 < b then v₂ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have := (Finset.mem_filter.mp hx).2
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [← huniv, Finset.sum_union h123, Finset.sum_union h12, hS₁, hS₂, hS₃, add_zero,
    Finset.sum_const, card_fin_lt (hab.trans hbn), Finset.sum_const, card_fin_Ico hab hbn]

private lemma degree_inl_of_adj_lt {r s : ℕ} {G : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel G.Adj] (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (d : Fin r → ℕ) (hd : ∀ i, d i ≤ s)
    (hadj : ∀ (i : Fin r) (j : Fin s), G.Adj (.inl i) (.inr j) ↔ j.1 < d i) (i : Fin r) :
    G.degree (.inl i) = d i := by
  rw [degree_inl_eq_card_filter hbip,
    show (Finset.univ.filter fun j : Fin s ↦ G.Adj (.inl i) (.inr j)) =
      Finset.univ.filter fun j : Fin s ↦ j.1 < d i by ext j; simp [hadj i j],
    card_fin_lt (hd i)]

private lemma degree_inr_of_adj_lt {r s : ℕ} {G : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel G.Adj] (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (d : Fin s → ℕ) (hd : ∀ j, d j ≤ r)
    (hadj : ∀ (i : Fin r) (j : Fin s), G.Adj (.inl i) (.inr j) ↔ i.1 < d j) (j : Fin s) :
    G.degree (.inr j) = d j := by
  rw [degree_inr_eq_card_filter hbip,
    show (Finset.univ.filter fun i : Fin r ↦ G.Adj (.inl i) (.inr j)) =
      Finset.univ.filter fun i : Fin r ↦ i.1 < d j by ext i; simp [hadj i j],
    card_fin_lt (hd j)]

/-- Bipartite graph on `Fin r ⊕ Fin s` obtained by grafting a star from `inr 0` to the first `r'`
left vertices onto `H₁ : SimpleGraph (Fin r' ⊕ Fin s')` shifted to right indices `[1, 1 + s')`. -/
def graftRightStar {r s r' s' : ℕ} (_hr' : r' ≤ r) (_hs' : 1 + s' ≤ s)
    (H₁ : SimpleGraph (Fin r' ⊕ Fin s')) : SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | .inl i, .inr j => ∃ hi : i.1 < r', j.1 = 0 ∨
        ∃ _ : 1 ≤ j.1 ∧ j.1 < 1 + s', H₁.Adj (.inl ⟨i.1, hi⟩) (.inr ⟨j.1 - 1, by omega⟩)
    | _, _ => False

/-- Definitional unfolding of `graftRightStar`. -/
theorem graftRightStar_def {r s r' s' : ℕ} (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    (H₁ : SimpleGraph (Fin r' ⊕ Fin s')) :
    graftRightStar hr' hs' H₁ =
      SimpleGraph.fromRel fun u v ↦ match u, v with
        | .inl i, .inr j => ∃ hi : i.1 < r', j.1 = 0 ∨
            ∃ _ : 1 ≤ j.1 ∧ j.1 < 1 + s', H₁.Adj (.inl ⟨i.1, hi⟩) (.inr ⟨j.1 - 1, by omega⟩)
        | _, _ => False := by rfl

/-- Left-to-right adjacency characterization of `graftRightStar`. -/
@[simp, grind =] theorem graftRightStar_adj_inl_inr {r s r' s' : ℕ} {hr' : r' ≤ r}
    {hs' : 1 + s' ≤ s} {H₁ : SimpleGraph (Fin r' ⊕ Fin s')} {i : Fin r} {j : Fin s} :
    (graftRightStar hr' hs' H₁).Adj (.inl i) (.inr j) ↔
      ∃ hi : i.1 < r', j.1 = 0 ∨
        ∃ _ : 1 ≤ j.1 ∧ j.1 < 1 + s', H₁.Adj (.inl ⟨i.1, hi⟩) (.inr ⟨j.1 - 1, by omega⟩) := by
  rw [graftRightStar_def]; simp

/-- Right-to-left adjacency characterization of `graftRightStar`. -/
@[simp, grind =] theorem graftRightStar_adj_inr_inl {r s r' s' : ℕ} {hr' : r' ≤ r}
    {hs' : 1 + s' ≤ s} {H₁ : SimpleGraph (Fin r' ⊕ Fin s')} {i : Fin r} {j : Fin s} :
    (graftRightStar hr' hs' H₁).Adj (.inr j) (.inl i) ↔
      ∃ hi : i.1 < r', j.1 = 0 ∨
        ∃ _ : 1 ≤ j.1 ∧ j.1 < 1 + s', H₁.Adj (.inl ⟨i.1, hi⟩) (.inr ⟨j.1 - 1, by omega⟩) := by
  rw [graftRightStar_def]; simp

/-- No two left vertices are adjacent in `graftRightStar`. -/
@[simp] theorem not_graftRightStar_adj_inl_inl {r s r' s' : ℕ} {hr' : r' ≤ r} {hs' : 1 + s' ≤ s}
    {H₁ : SimpleGraph (Fin r' ⊕ Fin s')} {i₁ i₂ : Fin r} :
    ¬ (graftRightStar hr' hs' H₁).Adj (.inl i₁) (.inl i₂) := by rw [graftRightStar_def]; simp

/-- No two right vertices are adjacent in `graftRightStar`. -/
@[simp] theorem not_graftRightStar_adj_inr_inr {r s r' s' : ℕ} {hr' : r' ≤ r} {hs' : 1 + s' ≤ s}
    {H₁ : SimpleGraph (Fin r' ⊕ Fin s')} {j₁ j₂ : Fin s} :
    ¬ (graftRightStar hr' hs' H₁).Adj (.inr j₁) (.inr j₂) := by rw [graftRightStar_def]; simp

instance instDecidableRelGraftRightStarAdj {r s r' s' : ℕ} (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    (H₁ : SimpleGraph (Fin r' ⊕ Fin s')) [DecidableRel H₁.Adj] :
    DecidableRel (graftRightStar hr' hs' H₁).Adj :=
  let dec (i : Fin r) (j : Fin s) : Decidable (∃ hi : i.1 < r', j.1 = 0 ∨
      ∃ _ : 1 ≤ j.1 ∧ j.1 < 1 + s', H₁.Adj (.inl ⟨i.1, hi⟩) (.inr ⟨j.1 - 1, by omega⟩)) :=
    if hi : i.1 < r' then
      if hj0 : j.1 = 0 then isTrue ⟨hi, Or.inl hj0⟩
      else if hj : 1 ≤ j.1 ∧ j.1 < 1 + s' then
        decidable_of_iff (H₁.Adj (.inl ⟨i.1, hi⟩) (.inr ⟨j.1 - 1, by omega⟩))
          ⟨fun h ↦ ⟨hi, Or.inr ⟨hj, h⟩⟩, fun ⟨_, h⟩ ↦ h.elim (absurd · hj0) (·.2)⟩
      else isFalse fun ⟨_, h⟩ ↦ by rcases h with h0 | ⟨hj', _⟩; exacts [hj0 h0, hj hj']
    else isFalse fun ⟨hi', _⟩ ↦ hi hi'
  fun u v ↦ match u, v with
    | .inl _, .inl _ => isFalse not_graftRightStar_adj_inl_inl
    | .inl i, .inr j => @decidable_of_iff _ _ graftRightStar_adj_inl_inr.symm (dec i j)
    | .inr j, .inl i => @decidable_of_iff _ _ graftRightStar_adj_inr_inl.symm (dec i j)
    | .inr _, .inr _ => isFalse not_graftRightStar_adj_inr_inr

/-- Bipartiteness, vertex degrees, edge count, and first Zagreb index formula for
`graftRightStar hr' hs' H₁`. -/
theorem graftRightStar_props {r s r' s' : ℕ} (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    {H₁ : SimpleGraph (Fin r' ⊕ Fin s')} [DecidableRel H₁.Adj]
    (hbip₁ : H₁.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    [DecidableRel (graftRightStar hr' hs' H₁).Adj] :
    let G' := graftRightStar hr' hs' H₁
    G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ i : Fin r, G'.degree (.inl i) =
        if hi : i.1 < r' then 1 + H₁.degree (.inl ⟨i.1, hi⟩) else 0) ∧
      (∀ j : Fin s, G'.degree (.inr j) =
        if j.1 = 0 then r'
        else if _ : 1 ≤ j.1 ∧ j.1 < 1 + s' then H₁.degree (.inr ⟨j.1 - 1, by omega⟩) else 0) ∧
      #G'.edgeFinset = r' + #H₁.edgeFinset ∧
      G'.firstZagrebIndex =
        H₁.firstZagrebIndex + 2 * (#H₁.edgeFinset : ℝ) + (r' : ℝ) ^ 2 + r' := by
  intro G'
  have hbip' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side (fun _ _ ↦ not_graftRightStar_adj_inl_inl)
      (fun _ _ ↦ not_graftRightStar_adj_inr_inr)
  have hs_pos : 0 < s := by omega
  let shiftR : Fin s' ↪ Fin s := ⟨fun j' ↦ ⟨1 + j'.1, by omega⟩, fun a b h ↦ by
    have := congrArg Fin.val h; dsimp at this; ext; omega⟩
  have hshift_val : ∀ j' : Fin s', (shiftR j').1 = 1 + j'.1 := fun _ ↦ rfl
  have hdegL : ∀ i : Fin r, G'.degree (.inl i) =
      if hi : i.1 < r' then 1 + H₁.degree (.inl ⟨i.1, hi⟩) else 0 := fun i ↦ by
    rw [degree_inl_eq_card_filter hbip']
    by_cases hi : i.1 < r'
    · rw [dite_eq_left hi, degree_inl_eq_card_filter hbip₁]
      let T_set := (Finset.univ.filter fun j' : Fin s' ↦
        H₁.Adj (.inl ⟨i.1, hi⟩) (.inr j')).map shiftR
      have h0_not : (⟨0, hs_pos⟩ : Fin s) ∉ T_set := by simp [T_set, hshift_val, Fin.ext_iff]
      have heq : (Finset.univ.filter fun j : Fin s ↦ G'.Adj (.inl i) (.inr j)) =
          insert ⟨0, hs_pos⟩ T_set := by
        ext j; simp only [G', Finset.mem_filter, Finset.mem_univ, true_and,
          graftRightStar_adj_inl_inr, hi, exists_true_left, Finset.mem_insert, T_set,
          Finset.mem_map, Fin.ext_iff, hshift_val]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with hj0 | ⟨_, hadj₁⟩
          exacts [Or.inl hj0, Or.inr ⟨⟨j.1 - 1, by omega⟩, hadj₁, by dsimp; omega⟩]
        · rcases h with hj0 | ⟨j', hadj₁, hjeq⟩
          exacts [Or.inl hj0, Or.inr ⟨⟨by omega, by omega⟩,
            by rwa [show (⟨j.1 - 1, by omega⟩ : Fin s') = j' by ext; dsimp; omega]⟩]
      rw [heq, Finset.card_insert_of_notMem h0_not, Finset.card_map, add_comm]
    · rw [dite_eq_right hi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun j hj ↦ hi (graftRightStar_adj_inl_inr.mp (Finset.mem_filter.mp hj).2).1
  have hdegR : ∀ j : Fin s, G'.degree (.inr j) = if j.1 = 0 then r'
      else if _ : 1 ≤ j.1 ∧ j.1 < 1 + s' then H₁.degree (.inr ⟨j.1 - 1, by omega⟩) else 0 :=
    fun j ↦ by
      rw [degree_inr_eq_card_filter hbip']
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, show (Finset.univ.filter fun i : Fin r ↦ G'.Adj (.inl i) (.inr j)) =
          Finset.univ.filter fun i : Fin r ↦ i.1 < r' by
            ext i; simp [G', graftRightStar_adj_inl_inr, hj0], card_fin_lt hr']
      · rw [ite_eq_right hj0]
        by_cases hj : 1 ≤ j.1 ∧ j.1 < 1 + s'
        · rw [dite_eq_left hj, degree_inr_eq_card_filter hbip₁,
            show (Finset.univ.filter fun i : Fin r ↦ G'.Adj (.inl i) (.inr j)) =
              (Finset.univ.filter fun i' : Fin r' ↦
                H₁.Adj (.inl i') (.inr ⟨j.1 - 1, by omega⟩)).map (Fin.castLEEmb hr') by
              ext i; simp only [G', Finset.mem_filter, Finset.mem_univ, true_and,
                graftRightStar_adj_inl_inr, hj0, false_or, hj, exists_true_left, Finset.mem_map,
                Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
              exact ⟨fun ⟨hi, h⟩ ↦ ⟨⟨i.1, hi⟩, h, rfl⟩, fun ⟨i', h, hieq⟩ ↦ ⟨hieq ▸ i'.isLt,
                by rwa [show (⟨i.1, hieq ▸ i'.isLt⟩ : Fin r') = i' from Fin.ext hieq.symm]⟩⟩,
            Finset.card_map]
        · rw [dite_eq_right hj, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi; rcases
            (graftRightStar_adj_inl_inr.mp (Finset.mem_filter.mp hi).2).2 with
            h0 | ⟨hj', _⟩
          exacts [hj0 h0, hj hj']
  have hsumL : ∀ (f : ℕ → ℝ), f 0 = 0 →
      (∑ i : Fin r, f (G'.degree (.inl i))) = ∑ i' : Fin r', f (1 + H₁.degree (.inl i')) :=
    fun f hf0 ↦ by
      rw [sum_fin_prefix_of_eq_zero hr' fun i hi ↦ by rw [hdegL i, dite_eq_right (by omega), hf0]]
      exact Finset.sum_congr rfl fun i' _ ↦ by
        rw [hdegL ⟨i'.1, i'.isLt.trans_le hr'⟩, dite_eq_left i'.isLt]
  have hedges : #G'.edgeFinset = r' + #H₁.edgeFinset := by
    exact_mod_cast show (#G'.edgeFinset : ℝ) = (r' + #H₁.edgeFinset : ℕ) by
      rw [← sum_left_degrees_eq_edges hbip', Nat.cast_sum, hsumL (fun d ↦ (d : ℝ)) (by simp)]
      simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, sum_left_degrees_eq_edges hbip₁]
  have hsumR_sq : ∑ j : Fin s, (G'.degree (.inr j) : ℝ) ^ 2 =
      (r' : ℝ) ^ 2 + ∑ j' : Fin s', (H₁.degree (.inr j') : ℝ) ^ 2 := by
    let S_sub : Finset (Fin s) := insert ⟨0, hs_pos⟩ (Finset.univ.map shiftR)
    have h0_not : (⟨0, hs_pos⟩ : Fin s) ∉ Finset.univ.map shiftR := by
      simp [hshift_val, Fin.ext_iff]
    rw [← Finset.sum_subset (Finset.subset_univ S_sub), Finset.sum_insert h0_not, Finset.sum_map]
    · rw [hdegR ⟨0, hs_pos⟩, ite_eq_left rfl]; congr 1
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hj0 : (shiftR j').1 ≠ 0 := by rw [hshift_val]; omega
      have hj1 : 1 ≤ (shiftR j').1 ∧ (shiftR j').1 < 1 + s' := by rw [hshift_val]; omega
      rw [hdegR (shiftR j'), ite_eq_right hj0, dite_eq_left hj1,
        show (⟨(shiftR j').1 - 1, by omega⟩ : Fin s') = j' by
          ext; rw [Fin.val_mk, hshift_val]; omega]
    · intro j _ hnot
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
      have hj1 : ¬ (1 ≤ j.1 ∧ j.1 < 1 + s') := fun hj ↦ hnot (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_map.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _,
          by ext; rw [hshift_val, Fin.val_mk]; omega⟩)))
      rw [hdegR j, ite_eq_right hj0, dite_eq_right hj1]; simp
  refine ⟨hbip', hdegL, hdegR, hedges, ?_⟩
  rw [G'.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
    hsumL (fun d ↦ (d : ℝ) ^ 2) (by simp), hsumR_sq,
    H₁.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type]
  have hterm (i' : Fin r') : ((1 + H₁.degree (.inl i') : ℕ) : ℝ) ^ 2 =
      1 + 2 * (H₁.degree (.inl i') : ℝ) + (H₁.degree (.inl i') : ℝ) ^ 2 := by push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, ← Nat.cast_sum, sum_left_degrees_eq_edges hbip₁]; ring

/-- The induced subgraph of `G` on the first `r'` left vertices and right vertices `[1, 1 + s')`,
formed as the remainder after removing the star at `inr 0`. -/
def rightStarRemainder {r s r' s' : ℕ} (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    (G : SimpleGraph (Fin r ⊕ Fin s)) : SimpleGraph (Fin r' ⊕ Fin s') :=
  G.comap (Sum.map (Fin.castLE hr') (fun j' : Fin s' ↦ ⟨1 + j'.1, by omega⟩))

/-- Definitional unfolding of `rightStarRemainder`. -/
theorem rightStarRemainder_def {r s r' s' : ℕ} (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    (G : SimpleGraph (Fin r ⊕ Fin s)) :
    rightStarRemainder hr' hs' G =
      G.comap (Sum.map (Fin.castLE hr') (fun j' : Fin s' ↦ ⟨1 + j'.1, by omega⟩)) := by rfl

/-- Adjacency characterization of `rightStarRemainder`. -/
@[simp, grind =] theorem rightStarRemainder_adj {r s r' s' : ℕ} {hr' : r' ≤ r} {hs' : 1 + s' ≤ s}
    {G : SimpleGraph (Fin r ⊕ Fin s)} {u v : Fin r' ⊕ Fin s'} :
    (rightStarRemainder hr' hs' G).Adj u v ↔
      G.Adj (Sum.map (Fin.castLE hr') (fun j' : Fin s' ↦ ⟨1 + j'.1, by omega⟩) u)
        (Sum.map (Fin.castLE hr') (fun j' : Fin s' ↦ ⟨1 + j'.1, by omega⟩) v) := by
  rw [rightStarRemainder_def]; rfl

instance instDecidableRelRightStarRemainderAdj {r s r' s' : ℕ} (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    (G : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel G.Adj] :
    DecidableRel (rightStarRemainder hr' hs' G).Adj :=
  fun _ _ ↦ decidable_of_iff _ rightStarRemainder_adj.symm

/-- Structural properties of `rightStarRemainder` and Zagreb-index comparison upon replacing the
remainder with any bipartite graph `K₁` of the same edge count via `graftRightStar`. -/
theorem rightStarRemainder_props {r s r' s' : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hr' : r' ≤ r) (hs' : 1 + s' ≤ s)
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hantiL : Antitone (fun i : Fin r ↦ G.degree (.inl i)))
    (hantiR : Antitone (fun j : Fin s ↦ G.degree (.inr j)))
    (hfer : ∀ (i : Fin r) (j : Fin s),
      (G.Adj (.inl i) (.inr j) ↔ j.1 < G.degree (.inl i)) ∧
        (G.Adj (.inl i) (.inr j) ↔ i.1 < G.degree (.inr j)))
    (hdr' : G.degree (.inr ⟨0, hs⟩) = r') (hds' : G.degree (.inl ⟨0, hr⟩) ≤ 1 + s') :
    let G₁ := rightStarRemainder hr' hs' G
    let _ : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
    G₁.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      r' ≤ #G.edgeFinset ∧ #G₁.edgeFinset = #G.edgeFinset - r' ∧
      (∀ i' : Fin r', 1 + G₁.degree (.inl i') = G.degree (.inl ⟨i'.1, i'.isLt.trans_le hr'⟩)) ∧
      ∀ (K₁ : SimpleGraph (Fin r' ⊕ Fin s')) [DecidableRel K₁.Adj],
        K₁.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
        #K₁.edgeFinset = #G.edgeFinset - r' → G₁.firstZagrebIndex ≤ K₁.firstZagrebIndex →
        ∀ [DecidableRel (graftRightStar hr' hs' K₁).Adj],
          G.firstZagrebIndex ≤ (graftRightStar hr' hs' K₁).firstZagrebIndex := by
  intro G₁ _
  have hbip₁ : G₁.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side (fun _ _ ↦ not_adj_inl_inl hbip _ _)
      (fun _ _ ↦ not_adj_inr_inr hbip _ _)
  have hG_eq : G = graftRightStar hr' hs' G₁ := by
    have hsymm (i : Fin r) (j : Fin s) :
        G.Adj (.inl i) (.inr j) ↔ (graftRightStar hr' hs' G₁).Adj (.inl i) (.inr j) := by
      simp only [graftRightStar_adj_inl_inr]; refine ⟨fun hadj ↦ ?_, fun ⟨hi, h⟩ ↦ ?_⟩
      · have hi : i.1 < r' := by
          have := (hfer i j).2.mp hadj
          have : G.degree (.inr j) ≤ G.degree (.inr ⟨0, hs⟩) :=
            hantiR (Fin.le_def.mpr (Nat.zero_le _))
          omega
        refine ⟨hi, ?_⟩
        by_cases hj0 : j.1 = 0
        · exact Or.inl hj0
        · have hj_lt : j.1 < 1 + s' := by
            have := (hfer i j).1.mp hadj
            have : G.degree (.inl i) ≤ G.degree (.inl ⟨0, hr⟩) :=
              hantiL (Fin.le_def.mpr (Nat.zero_le _))
            omega
          refine Or.inr ⟨⟨by omega, hj_lt⟩, ?_⟩
          change G.Adj (.inl ⟨i.1, _⟩) (.inr ⟨1 + (j.1 - 1), _⟩)
          convert hadj using 2; ext; dsimp; omega
      · rcases h with hj0 | ⟨_, hadj₁⟩
        · rw [(hfer i j).2, show j = ⟨0, hs⟩ from Fin.ext hj0, hdr']; exact hi
        · change G.Adj (.inl ⟨i.1, _⟩) (.inr ⟨1 + (j.1 - 1), _⟩) at hadj₁
          convert hadj₁ using 2; ext; dsimp; omega
    ext u v; rcases u with i | j <;> rcases v with i' | j'
    · simp [not_adj_inl_inl hbip i i']
    · exact hsymm i j'
    · rw [G.adj_comm, (graftRightStar hr' hs' G₁).adj_comm]; exact hsymm i' j
    · simp [not_adj_inr_inr hbip j j']
  let _ := Classical.decRel (graftRightStar hr' hs' G₁).Adj
  obtain ⟨_, hdegL_g, _, hedges_g, hzag_g⟩ := graftRightStar_props hr' hs' hbip₁
  have hm_eq : #G.edgeFinset = r' + #G₁.edgeFinset :=
    (card_edgeFinset_congr_eq hG_eq).trans hedges_g
  refine ⟨hbip₁, by omega, by omega, fun i' ↦ ?_, fun K₁ _ hbipK hmK hleK _ ↦ ?_⟩
  · have hd := (degree_congr_eq hG_eq (.inl ⟨i'.1, i'.isLt.trans_le hr'⟩)).trans
      (hdegL_g ⟨i'.1, i'.isLt.trans_le hr'⟩)
    rw [dite_eq_left i'.isLt] at hd; exact hd.symm
  · obtain ⟨_, _, _, _, hzag_K⟩ := graftRightStar_props hr' hs' hbipK
    rw [firstZagrebIndex_congr_eq hG_eq, hzag_g, hzag_K,
      show #G₁.edgeFinset = #G.edgeFinset - r' by omega, hmK]; linarith

private lemma graftRightStar_bipartiteQuasiStar_eq {r s m : ℕ}
    (hr : 0 < r) (hs : 1 ≤ s) (hm_ge : r ≤ m) :
    graftRightStar le_rfl (by omega : 1 + (s - 1) ≤ s)
      (bipartiteQuasiStar r (s - 1) (m - r)) = bipartiteQuasiStar r s m := by
  have hdiv : m / r = (m - r) / r + 1 := by
    conv_lhs => rw [show m = (m - r) + r by omega]; exact Nat.add_div_right (m - r) hr
  have hmod : m % r = (m - r) % r := by
    conv_lhs => rw [show m = (m - r) + r by omega]; exact Nat.add_mod_right (m - r) r
  have hsymm : ∀ (i : Fin r) (j : Fin s),
      (graftRightStar le_rfl (by omega : 1 + (s - 1) ≤ s)
        (bipartiteQuasiStar r (s - 1) (m - r))).Adj (.inl i) (.inr j) ↔
        (bipartiteQuasiStar r s m).Adj (.inl i) (.inr j) := fun i j ↦ by
    simp only [graftRightStar_adj_inl_inr, i.isLt, exists_true_left,
      bipartiteQuasiStar_adj_inl_inr, hdiv, hmod]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hj0 | ⟨_, hq⟩
      exacts [Or.inl (hj0 ▸ Nat.zero_lt_succ _), by rw [Fin.val_mk] at hq; omega]
    · by_cases hj0 : j.1 = 0
      · exact Or.inl hj0
      · refine Or.inr ⟨⟨by omega, by have := j.isLt; omega⟩, ?_⟩
        rw [Fin.val_mk]; omega
  ext u v; rcases u with i | j <;> rcases v with i' | j'
  · simp
  · exact hsymm i j'
  · rw [(graftRightStar _ _ _).adj_comm, (bipartiteQuasiStar r s m).adj_comm]; exact hsymm i' j
  · simp

private def twoStepBipartite (r s a b c₁ c₂ : ℕ) : SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | .inl i, .inr j => j.1 < if i.1 < a then c₁ else if i.1 < b then c₂ else 0
    | _, _ => False

private lemma twoStepBipartite_props {r s a b c₁ c₂ : ℕ}
    (hab : a ≤ b) (hbr : b ≤ r) (hc : c₂ ≤ c₁) (hc₁s : c₁ ≤ s)
    [DecidableRel (twoStepBipartite r s a b c₁ c₂).Adj] :
    let H := twoStepBipartite r s a b c₁ c₂
    H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ i : Fin r, H.degree (.inl i) = if i.1 < a then c₁ else if i.1 < b then c₂ else 0) ∧
      #H.edgeFinset = a * c₁ + (b - a) * c₂ ∧
      H.firstZagrebIndex =
        (a : ℝ) * c₁ ^ 2 + ((b - a : ℕ) : ℝ) * c₂ ^ 2 +
          ((c₂ : ℝ) * b ^ 2 + ((c₁ - c₂ : ℕ) : ℝ) * a ^ 2) ∧
      (0 < c₂ → maxDegreeRight H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) = b) ∧
      maxDegreeLeft H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤ c₁ := by
  intro H
  have hbip : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side
      (by simp [H, twoStepBipartite]) (by simp [H, twoStepBipartite])
  have hadj (i : Fin r) (j : Fin s) : H.Adj (.inl i) (.inr j) ↔
      j.1 < if i.1 < a then c₁ else if i.1 < b then c₂ else 0 := by simp [H, twoStepBipartite]
  have hdegL := degree_inl_of_adj_lt hbip
    (fun i : Fin r ↦ if i.1 < a then c₁ else if i.1 < b then c₂ else 0)
    (fun _ ↦ by split_ifs <;> omega) hadj
  have hdegR := degree_inr_of_adj_lt hbip
    (fun j : Fin s ↦ if j.1 < c₂ then b else if j.1 < c₁ then a else 0)
    (fun _ ↦ by split_ifs <;> omega) (fun i j ↦ by rw [hadj]; split_ifs <;> omega)
  have hsq : ∀ {n x y : ℕ} (hxy : x ≤ y) (hyn : y ≤ n) (v₁ v₂ : ℕ),
      ∑ u : Fin n, ((if u.1 < x then v₁ else if u.1 < y then v₂ else 0 : ℕ) : ℝ) ^ 2 =
        (x : ℝ) * v₁ ^ 2 + ((y - x : ℕ) : ℝ) * v₂ ^ 2 := fun {n x y} hxy hyn v₁ v₂ ↦ by
    have hcongr (u : Fin n) : ((if u.1 < x then v₁ else if u.1 < y then v₂ else 0 : ℕ) : ℝ) ^ 2 =
        if u.1 < x then (v₁ : ℝ) ^ 2 else if u.1 < y then (v₂ : ℝ) ^ 2 else 0 := by
      by_cases h1 : u.1 < x <;> by_cases h2 : u.1 < y <;> simp [h1, h2]
    simp_rw [hcongr, sum_fin_two_steps hxy hyn, nsmul_eq_mul]
  refine ⟨hbip, hdegL, ?_, ?_, fun hc₂ ↦ ?_,
    maxDegreeLeft_bipartite_le_iff.mpr fun i ↦ by rw [hdegL i]; split_ifs <;> omega⟩
  · rw [← sum_left_degrees_eq_edges hbip]; simp_rw [hdegL, sum_fin_two_steps hab hbr, smul_eq_mul]
  · rw [H.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type]
    simp_rw [hdegL, hdegR]; rw [hsq hab hbr, hsq hc hc₁s]
  · refine le_antisymm (maxDegreeRight_bipartite_le_iff.mpr fun j ↦ by
      rw [hdegR j]; split_ifs <;> omega) <| (by rw [hdegR ⟨0, by omega⟩, ite_eq_left hc₂] :
      H.degree (.inr ⟨0, by omega⟩) = b) ▸ degree_inr_le_maxDegreeRight_bipartite ⟨0, by omega⟩

/-- Right-degree-increasing replacement for a grafted bipartite quasi-star: whenever `r' < r`
and `0 < m' ≤ r' * s'` with `s' < r'`, there exists a constrained graph `G_hat` with the same
edge count, no smaller first Zagreb index, `maxDegreeLeft ≤ maxDegreeRight`, and
`maxDegreeRight = r' + 1`. -/
theorem exists_higher_maxDegreeRight_of_lt {r s r' s' l k m' : ℕ}
    (hr'_pos : 0 < r') (hr'_lt : r' < r) (hs'_lt : s' < r') (hs' : 1 + s' ≤ s)
    (hm'_pos : 0 < m') (hm'_le : m' ≤ r' * s') (hl_le : l ≤ r')
    (hk_le : k ≤ (m' - 1) / r' + 1) :
    let G_star := graftRightStar hr'_lt.le hs' (bipartiteQuasiStar r' s' m')
    let _ : DecidableRel G_star.Adj := Classical.decRel G_star.Adj
    ∃ (G_hat : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel G_hat.Adj),
      G_hat ∈ constrainedBipartiteFamily r s l k (r' + m') ∧
      G_star.firstZagrebIndex ≤ G_hat.firstZagrebIndex ∧
      maxDegreeLeft G_hat (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤
        maxDegreeRight G_hat (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ∧
      maxDegreeRight G_hat (bipartiteLeftFinset r s) (bipartiteRightFinset r s) = r' + 1 := by
  intro G_star _
  obtain ⟨p, hp_def⟩ : ∃ p, p = (m' - 1) / r' := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = (m' - 1) % r' + 1 := ⟨_, rfl⟩
  have hq_pos : 1 ≤ q := hq_def ▸ Nat.le_add_left 1 _
  have hq_le : q ≤ r' := hq_def ▸ Nat.add_one_le_of_lt (Nat.mod_lt _ hr'_pos)
  have hpq_eq : r' * p + q = m' := by
    have hd := Nat.div_add_mod (m' - 1) r'; rw [← hp_def] at hd; omega
  have hp_lt_s' : p < s' :=
    hp_def ▸ Nat.div_lt_of_lt_mul ((Nat.sub_one_lt_of_lt hm'_pos).trans_le hm'_le)
  have hp2_le_s : p + 2 ≤ s := (by omega); have hk_le_p1 : k ≤ p + 1 := hp_def ▸ hk_le
  have hqs_adj (i' : Fin r') (j' : Fin s') : (bipartiteQuasiStar r' s' m').Adj (.inl i')
      (.inr j') ↔ j'.1 < p ∨ (j'.1 = p ∧ i'.1 < q) := by
    rw [bipartiteQuasiStar_adj_inl_inr]
    rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · rw [show m' = (p + 1) * r' by nlinarith, Nat.mul_div_left (p + 1) hr'_pos,
        Nat.mul_mod_left (p + 1) r']
      have := i'.isLt; omega
    · rw [show m' = q + r' * p by linarith, Nat.add_mul_div_left q p hr'_pos,
        Nat.div_eq_of_lt hq_lt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_lt]
  have hstar_eq : G_star = twoStepBipartite r s q r' (p + 2) (p + 1) := by
    have hsymm : ∀ (i : Fin r) (j : Fin s), G_star.Adj (.inl i) (.inr j) ↔
        (twoStepBipartite r s q r' (p + 2) (p + 1)).Adj (.inl i) (.inr j) := fun i j ↦ by
      simp only [G_star, graftRightStar_adj_inl_inr, twoStepBipartite, SimpleGraph.fromRel_adj,
        ne_eq, reduceCtorEq, not_false_eq_true, true_and, or_false]
      refine ⟨fun ⟨hi, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h with hj0 | ⟨_, hadj⟩
        · split_ifs <;> omega
        · rw [hqs_adj] at hadj; change j.1 - 1 < p ∨ j.1 - 1 = p ∧ i.1 < q at hadj
          split_ifs <;> omega
      · refine ⟨by split_ifs at h <;> omega, ?_⟩
        by_cases hj0 : j.1 = 0
        · exact Or.inl hj0
        · refine Or.inr ⟨⟨by omega, by split_ifs at h <;> omega⟩, ?_⟩
          rw [hqs_adj]; change j.1 - 1 < p ∨ j.1 - 1 = p ∧ i.1 < q; split_ifs at h <;> omega
    ext u v; rcases u with i | j <;> rcases v with i' | j'
    · simp [G_star, twoStepBipartite]
    · exact hsymm i j'
    · rw [G_star.adj_comm, (twoStepBipartite _ _ _ _ _ _).adj_comm]; exact hsymm i' j
    · simp [G_star, twoStepBipartite]
  let _ := Classical.decRel (twoStepBipartite r s q r' (p + 2) (p + 1)).Adj
  obtain ⟨_, _, _, hzag_s0, _, _⟩ :=
    twoStepBipartite_props hq_le hr'_lt.le (by omega : p + 1 ≤ p + 2) hp2_le_s
  have hzag_star := (firstZagrebIndex_congr_eq hstar_eq).trans hzag_s0
  rcases le_or_gt (p + 1) q with hpq | hpq
  · let G_hat := twoStepBipartite r s (q - (p + 1)) (r' + 1) (p + 2) (p + 1)
    let _ := Classical.decRel G_hat.Adj
    obtain ⟨hbip_h, hdegL_h, hedges_h, hzag_h, hmaxR_h, hmaxL_h⟩ :=
      twoStepBipartite_props (by omega : q - (p + 1) ≤ r' + 1) hr'_lt (by omega : p + 1 ≤ p + 2)
        hp2_le_s
    have hm_h : #G_hat.edgeFinset = r' + m' := by
      rw [hedges_h]; zify [show q - (p + 1) ≤ r' + 1 by omega, hpq]
      linarith [show (r' : ℤ) * p + q = m' from mod_cast hpq_eq]
    have hmem_h : G_hat ∈ constrainedBipartiteFamily r s l k (r' + m') :=
      mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip_h, hm_h,
        Finset.univ.filter fun i : Fin r ↦ i.1 < l, card_fin_lt (hl_le.trans hr'_lt.le),
        fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; rw [hdegL_h i]; split_ifs <;> omega⟩
    have hzag_le : G_star.firstZagrebIndex ≤ G_hat.firstZagrebIndex := by
      rw [hzag_star, hzag_h, Nat.cast_sub hq_le, Nat.cast_sub (by omega : q - (p + 1) ≤ r' + 1),
        Nat.cast_sub hpq, show p + 2 - (p + 1) = 1 by omega]; push_cast
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)
        (sub_nonneg.mpr (mod_cast hq_le : (q : ℝ) ≤ r'))]
    exact ⟨G_hat, inferInstance, hmem_h, hzag_le,
      hmaxL_h.trans (by rw [hmaxR_h (Nat.zero_lt_succ p)]; omega), hmaxR_h (Nat.zero_lt_succ p)⟩
  · let G_hat := twoStepBipartite r s r' (r' + 1) (p + 1) q
    let _ := Classical.decRel G_hat.Adj
    obtain ⟨hbip_h, hdegL_h, hedges_h, hzag_h, hmaxR_h, hmaxL_h⟩ :=
      twoStepBipartite_props (by omega : r' ≤ r' + 1) hr'_lt (by omega : q ≤ p + 1)
        (by omega : p + 1 ≤ s)
    have hm_h : #G_hat.edgeFinset = r' + m' := by
      rw [hedges_h, show r' + 1 - r' = 1 by omega, show r' * (p + 1) = r' * p + r' by ring]; omega
    have hmem_h : G_hat ∈ constrainedBipartiteFamily r s l k (r' + m') :=
      mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip_h, hm_h,
        Finset.univ.filter fun i : Fin r ↦ i.1 < l, card_fin_lt (hl_le.trans hr'_lt.le),
        fun i hi ↦ by
          rw [hdegL_h i, ite_eq_left (((Finset.mem_filter.mp hi).2).trans_le hl_le)]
          exact hk_le_p1⟩
    have hzag_le : G_star.firstZagrebIndex ≤ G_hat.firstZagrebIndex := by
      rw [hzag_star, hzag_h, Nat.cast_sub hq_le, Nat.cast_sub (by omega : q ≤ p + 1),
        show p + 2 - (p + 1) = 1 by omega, show r' + 1 - r' = 1 by omega]; push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
        (sub_nonneg.mpr (mod_cast (by omega : p + 1 ≤ r') : (p : ℝ) + 1 ≤ r'))]
    exact ⟨G_hat, inferInstance, hmem_h, hzag_le,
      hmaxL_h.trans (by rw [hmaxR_h hq_pos]; omega), hmaxR_h hq_pos⟩

/-- Existence of a doubly degree-ordered extremal graph `G₀ ∈ extremalBipartiteFamily r s l k m`
with `k ≤ d_{G₀}(inl i)` on `i < l`, `maxDegreeLeft ≤ maxDegreeRight`, and maximal
`maxDegreeRight` among all extremal graphs satisfying `maxDegreeLeft ≤ maxDegreeRight`. -/
theorem exists_max_right_extremal_sorted {r s l k m : ℕ}
    (hsr : s ≤ r) (hkl : k ≤ l) (hne : (constrainedBipartiteFamily r s l k m).Nonempty) :
    ∃ (G₀ : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel G₀.Adj),
      G₀ ∈ extremalBipartiteFamily r s l k m ∧
      maxDegreeLeft G₀ (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤
        maxDegreeRight G₀ (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ∧
      Antitone (fun i : Fin r ↦ G₀.degree (.inl i)) ∧
      Antitone (fun j : Fin s ↦ G₀.degree (.inr j)) ∧
      (∀ i : Fin r, i.1 < l → k ≤ G₀.degree (.inl i)) ∧
      ∀ (H : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel H.Adj],
        H ∈ extremalBipartiteFamily r s l k m →
        maxDegreeLeft H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤
          maxDegreeRight H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) →
        maxDegreeRight H (bipartiteLeftFinset r s) (bipartiteRightFinset r s) ≤
          maxDegreeRight G₀ (bipartiteLeftFinset r s) (bipartiteRightFinset r s) := by
  let S_good : Set (SimpleGraph (Fin r ⊕ Fin s)) := {H ∈ extremalBipartiteFamily r s l k m |
    @maxDegreeLeft _ _ H (Classical.decRel H.Adj) (bipartiteLeftFinset r s)
        (bipartiteRightFinset r s) ≤ @maxDegreeRight _ _ H (Classical.decRel H.Adj)
        (bipartiteLeftFinset r s) (bipartiteRightFinset r s)}
  have hS_good_ne : S_good.Nonempty := by
    obtain ⟨H, instH, hH_ext, hH_le⟩ :=
      exists_mem_extremalBipartiteFamily_maxDegreeLeft_le_maxDegreeRight hsr hkl hne
    exact ⟨H, hH_ext, by rwa [Subsingleton.elim (Classical.decRel H.Adj) instH]⟩
  let f_right (H : SimpleGraph (Fin r ⊕ Fin s)) : ℕ := @maxDegreeRight _ _ H
    (Classical.decRel H.Adj) (bipartiteLeftFinset r s) (bipartiteRightFinset r s)
  obtain ⟨H₀, hH₀_good, hH₀_max_eq⟩ := (Set.mem_image _ _ _).mp <|
    (hS_good_ne.image f_right).csSup_mem ((Set.toFinite S_good).image f_right)
  let _ := Classical.decRel H₀.Adj
  obtain ⟨G₀, instG₀, hG₀_mem, hG₀_zag, hG₀_maxL, hG₀_maxR, hantiL, hantiR, hprefix⟩ :=
    exists_sorted_bipartite (mem_extremalBipartiteFamily_iff.mp hH₀_good.1).1
  have hG₀_ext := mem_extremalBipartiteFamily_of_ge hH₀_good.1 hG₀_mem hG₀_zag.symm.le
  refine ⟨G₀, instG₀, hG₀_ext, hG₀_maxL.symm ▸ hG₀_maxR.symm ▸ hH₀_good.2,
    hantiL, hantiR, hprefix, fun H instH hH_ext hH_le ↦ ?_⟩
  have hH_good : H ∈ S_good := ⟨hH_ext, Subsingleton.elim instH (Classical.decRel H.Adj) ▸ hH_le⟩
  have hbound : f_right H ≤ f_right H₀ := hH₀_max_eq ▸ le_csSup
    ((Set.toFinite S_good).image f_right).bddAbove (Set.mem_image_of_mem f_right hH_good)
  dsimp [f_right] at hbound
  rwa [Subsingleton.elim (Classical.decRel H.Adj) instH, ← hG₀_maxR] at hbound

/-! ### 4. Bipartite Ahlswede--Katona Bound -/

private lemma degree_add_degree_le_edges_succ {r s : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {u v : Fin r ⊕ Fin s} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ #G.edgeFinset + 1 := by
  have haux : ∀ (i : Fin r) (j : Fin s),
      G.degree (.inl i) + G.degree (.inr j) ≤ #G.edgeFinset + 1 := fun i j ↦ by
    let E₁ : Finset (Sym2 (Fin r ⊕ Fin s)) :=
      (Finset.univ.filter fun b : Fin s ↦ G.Adj (.inl i) (.inr b)).map
        ⟨fun b ↦ s(.inl i, .inr b), fun b₁ b₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [Sum.inr.inj h2, by simp at h1]⟩
    let E₂ : Finset (Sym2 (Fin r ⊕ Fin s)) :=
      (Finset.univ.filter fun a : Fin r ↦ G.Adj (.inl a) (.inr j)).map
        ⟨fun a ↦ s(.inl a, .inr j), fun a₁ a₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [Sum.inl.inj h1, by simp at h2]⟩
    have hsub : E₁ ∪ E₂ ⊆ G.edgeFinset := fun e he ↦ by
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h1
        exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hb).2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h2
        exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp ha).2
    have hsub_inter : E₁ ∩ E₂ ⊆ {s(.inl i, .inr j)} := fun e he ↦ by
      rcases Finset.mem_inter.mp he with ⟨h1, h2⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨a, _, heq⟩ := Finset.mem_map.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨_, hbj⟩ | ⟨h1', _⟩
      · change (s(.inl i, .inr b) : Sym2 (Fin r ⊕ Fin s)) ∈ ({s(.inl i, .inr j)} : Finset _)
        rw [Finset.mem_singleton, Sum.inr.inj hbj]
      · simp at h1'
    have hc_inter : #(E₁ ∩ E₂) ≤ 1 :=
      (Finset.card_le_card hsub_inter).trans_eq (Finset.card_singleton _)
    have := Finset.card_le_card hsub; have hcard := Finset.card_union_add_card_inter E₁ E₂
    rw [Finset.card_map, ← degree_inl_eq_card_filter hbip,
      Finset.card_map, ← degree_inr_eq_card_filter hbip] at hcard
    omega
  rcases u with i | j <;> rcases v with i' | j'
  · exact absurd huv (not_adj_inl_inl hbip i i')
  · exact haux i j'
  · rw [add_comm]; exact haux i' j
  · exact absurd huv (not_adj_inr_inr hbip j j')

private lemma firstZagrebIndex_bipartiteQuasiStar_of_le_left {r s m : ℕ}
    (hm_r : m ≤ r) (hm_rs : m ≤ r * s) :
    (bipartiteQuasiStar r s m).firstZagrebIndex = (m : ℝ) * (m + 1) := by
  rw [firstZagrebIndex_bipartiteQuasiStar hm_rs]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · rcases eq_or_lt_of_le hm_r with rfl | hlt
    · rw [Nat.div_self hm_pos, Nat.mod_self, Nat.sub_zero]; push_cast; ring
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; push_cast; ring

/-- Among all bipartite graphs on `Fin r ⊕ Fin s` (`s ≤ r`) with `m` edges, the bipartite
quasi-star `bipartiteQuasiStar r s m` maximizes the first Zagreb index. -/
theorem firstZagrebIndex_le_bipartiteQuasiStar {r s m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hsr : s ≤ r) (hm : #G.edgeFinset = m) :
    G.firstZagrebIndex ≤ (bipartiteQuasiStar r s m).firstZagrebIndex := by
  induction m using Nat.strong_induction_on generalizing r s G with
  | ind m ih =>
    have hm_rs : m ≤ r * s := hm ▸ card_edgeFinset_le_mul hbip
    rcases le_or_gt m r with hm_r | hm_gt_r
    · rw [G.firstZagrebIndex_def, firstZagrebIndex_bipartiteQuasiStar_of_le_left hm_r hm_rs, ← hm]
      exact G.edgeDegreeSum_le_card_mul (fun _ _ ↦ add_comm _ _) fun u v huv ↦ by
        exact_mod_cast degree_add_degree_le_edges_succ hbip huv
    · have hr_pos : 0 < r := by by_contra hr0; simp [Nat.eq_zero_of_not_pos hr0] at hm_rs; omega
      have hs_ge2 : 2 ≤ s := by
        by_contra hs2; have : r * s ≤ r * 1 := Nat.mul_le_mul_left r (by omega); omega
      have hs_pos : 0 < s := by omega
      have hG_mem : G ∈ constrainedBipartiteFamily r s 0 0 m :=
        mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip, hm, ∅, rfl, by simp⟩
      obtain ⟨G₀, _, hG₀_ext, hG₀_le_max, hantiL, hantiR, _, hG₀_maxR_opt⟩ :=
        exists_max_right_extremal_sorted hsr le_rfl ⟨G, hG_mem⟩
      have hfer := ferrers_adj_iff hG₀_ext hantiL hantiR
      rcases mem_constrainedBipartiteFamily_iff_degree.mp
        (mem_extremalBipartiteFamily_iff.mp hG₀_ext).1 with ⟨hbip₀, hm₀, _⟩
      let r' : ℕ := G₀.degree (.inr ⟨0, hs_pos⟩)
      let s_left : ℕ := G₀.degree (.inl ⟨0, hr_pos⟩)
      have hr'_eq_max := maxDegreeRight_eq_zero_idx hs_pos hantiR
      have hs_left_eq_max := maxDegreeLeft_eq_zero_idx hr_pos hantiL
      have hs_left_le_r' : s_left ≤ r' := by linarith [hs_left_eq_max, hr'_eq_max, hG₀_le_max]
      have hs_left_pos : 1 ≤ s_left := by
        by_contra h0
        have hsum0 : ∑ i : Fin r, G₀.degree (.inl i) = 0 := Finset.sum_eq_zero fun i _ ↦
          Nat.eq_zero_of_le_zero ((degree_inl_le_maxDegreeLeft_bipartite i).trans (by omega))
        rw [sum_left_degrees_eq_edges hbip₀, hm₀] at hsum0; omega
      have hr'_le_r : r' ≤ r := degree_inr_le_left hbip₀ ⟨0, hs_pos⟩
      have hs_left_le_s : s_left ≤ s := degree_inl_le_right hbip₀ ⟨0, hr_pos⟩
      have hr'_eq_r : r' = r := by
        by_contra hne_r
        have hr'_lt_r : r' < r := lt_of_le_of_ne hr'_le_r hne_r; let s' : ℕ := s_left - 1
        have hs'_lt_r' : s' < r' := by omega
        have hs'_le_s : 1 + s' ≤ s := by omega
        let _ := Classical.decRel (rightStarRemainder hr'_lt_r.le hs'_le_s G₀).Adj
        obtain ⟨hbip₁, _, hm₁, _, hstep⟩ := rightStarRemainder_props hr_pos hs_pos hr'_lt_r.le
          hs'_le_s hbip₀ hantiL hantiR hfer rfl (by omega)
        rw [hm₀] at hm₁ hstep
        have hm₁_rs : m - r' ≤ r' * s' := hm₁ ▸ card_edgeFinset_le_mul hbip₁
        let _ := Classical.decRel
          (graftRightStar hr'_lt_r.le hs'_le_s (bipartiteQuasiStar r' s' (m - r'))).Adj
        have hG₀_le_star := hstep (bipartiteQuasiStar r' s' (m - r'))
          (isBipartiteWith_bipartiteQuasiStar r' s' (m - r'))
          (card_edgeFinset_bipartiteQuasiStar hm₁_rs)
          (ih (m - r') (by omega) hbip₁ hs'_lt_r'.le hm₁)
        obtain ⟨G_hat, _, hmem_hat, hstar_le_hat, hhat_le_max, hhat_maxR⟩ :=
          exists_higher_maxDegreeRight_of_lt (by omega : 0 < r') hr'_lt_r hs'_lt_r' hs'_le_s
            (by omega) hm₁_rs (Nat.zero_le _) (Nat.zero_le _)
        rw [show r' + (m - r') = m by omega] at hmem_hat
        have := hG₀_maxR_opt G_hat (mem_extremalBipartiteFamily_of_ge hG₀_ext hmem_hat
          (hG₀_le_star.trans hstar_le_hat)) hhat_le_max; omega
      have hs1_le_s : 1 + (s - 1) ≤ s := by omega
      let _ := Classical.decRel (rightStarRemainder le_rfl hs1_le_s G₀).Adj
      obtain ⟨hbip₁, _, hm₁, _, hstep⟩ := rightStarRemainder_props hr_pos hs_pos le_rfl
        hs1_le_s hbip₀ hantiL hantiR hfer hr'_eq_r (by omega)
      rw [hm₀] at hm₁ hstep
      have hm₁_rs : m - r ≤ r * (s - 1) := hm₁ ▸ card_edgeFinset_le_mul hbip₁
      let _ := Classical.decRel
        (graftRightStar le_rfl hs1_le_s (bipartiteQuasiStar r (s - 1) (m - r))).Adj
      exact (firstZagrebIndex_le_maxConstrainedBipartiteZagreb hG_mem).trans <|
        (mem_extremalBipartiteFamily_iff.mp hG₀_ext).2 ▸
        ((hstep (bipartiteQuasiStar r (s - 1) (m - r))
          (isBipartiteWith_bipartiteQuasiStar r (s - 1) (m - r))
          (card_edgeFinset_bipartiteQuasiStar hm₁_rs)
          (ih (m - r) (by omega) hbip₁ (by omega) hm₁)).trans_eq (firstZagrebIndex_congr_eq
            (graftRightStar_bipartiteQuasiStar_eq hr_pos (by omega) hm_gt_r.le)))

/-- Ahlswede--Katona bipartite theorem: among all bipartite graphs on `Fin r ⊕ Fin s` (`s ≤ r`)
with `m` edges, `bipartiteQuasiStar r s m` maximizes the number of cherry (`S₂`) copies. -/
theorem copyCount_cherryGraph_le_bipartiteQuasiStar {r s m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hsr : s ≤ r) (hm : #G.edgeFinset = m) :
    G.copyCount cherryGraph ≤ (bipartiteQuasiStar r s m).copyCount cherryGraph := by
  rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
    (hm.trans (card_edgeFinset_bipartiteQuasiStar (hm ▸ card_edgeFinset_le_mul hbip)).symm)]
  exact firstZagrebIndex_le_bipartiteQuasiStar hbip hsr hm

end Papers.arxiv_2510_19681
